// Single-threaded WebAssembly replacements for the parts of Lean's runtime that
// need threads, an operating system or an interpreter. The core only allocates,
// computes and returns an array, so these are small; anything that cannot be
// reached from the core traps rather than pretending to work.
#include <stdint.h>
#include <stdlib.h>

#include <lean/lean.h>

#ifdef __wasm__
#include <wasi/api.h>
#else
// A native build of this same runtime configuration, for heap profiling.
#include <chrono>
#include <fstream>
#endif

#include "runtime/alloc.h"
#include "runtime/io.h"
#include "runtime/object.h"

#if defined(__wasm_atomics__)
#error "These shims require a single-threaded WebAssembly build"
#endif

namespace {
uint64_t monotonic_nanos() {
#ifdef __wasm__
    __wasi_timestamp_t nanos;
    if (__wasi_clock_time_get(__WASI_CLOCKID_MONOTONIC, 1, &nanos) != 0) {
        lean_internal_panic("monotonic clock unavailable");
    }
    return nanos;
#else
    return std::chrono::duration_cast<std::chrono::nanoseconds>(
        std::chrono::steady_clock::now().time_since_epoch()).count();
#endif
}

bool fill_random(uint8_t * target, size_t count) {
#ifdef __wasm__
    return __wasi_random_get(target, count) == 0;
#else
    std::ifstream source("/dev/urandom", std::ios::binary);
    return static_cast<bool>(source.read(reinterpret_cast<char *>(target), count));
#endif
}
}

namespace lean {
void initialize_alloc();
void initialize_object();
}

// Lean's runtime start-up without threads, processes, libuv or the SAT solver.
extern "C" void lean_initialize_runtime_module() {
    static bool initialized = false;
    if (initialized) return;
    initialized = true;
    lean::initialize_alloc();
    lean::initialize_object();
}

// ---------------------------------------------------------------- lazy constants

namespace {
template <class T> void persist(T) {}
void persist(lean_object * value) { lean_mark_persistent(value); }

// Lean's lazy constants take an atomic wait even for an uncontended lock. With
// one thread there is nothing to wait for; re-entering a cell that is already
// being initialised can never finish, so trap instead of hanging.
template <class T> T once(T * location, lean_once_cell_t * token, T (*init)()) {
    if (token->state.load() != 1) {
        if (token->lock.exchange(1) != 0) __builtin_trap();
        *location = init();
        persist(*location);
        token->state.store(1);
        token->lock.store(0);
    }
    return *location;
}
}

#define TESSELLA_ONCE(name, type) \
    extern "C" type lean_##name##_once_cold( \
        type * location, lean_once_cell_t * token, type (*init)()) { \
        return once(location, token, init); \
    }

TESSELLA_ONCE(obj, lean_object *)
TESSELLA_ONCE(uint8, uint8_t)
TESSELLA_ONCE(uint16, uint16_t)
TESSELLA_ONCE(uint32, uint32_t)
TESSELLA_ONCE(uint64, uint64_t)
TESSELLA_ONCE(usize, size_t)
TESSELLA_ONCE(float32, float)
TESSELLA_ONCE(float, double)

#undef TESSELLA_ONCE

// ------------------------------------------------------------------- execution

namespace lean {
void check_system(char const *, bool) {}
void reset_heartbeat() {}
void save_stack_info(bool) {}
}

// ------------------------------------------------------------------------- I/O

static uint8_t tessella_io_initializing = 1;

extern "C" uint8_t lean_io_initializing(void) { return tessella_io_initializing; }

extern "C" lean_obj_res lean_io_mono_nanos_now() {
    return lean_uint64_to_nat(monotonic_nanos());
}

extern "C" lean_obj_res lean_io_mono_ms_now() {
    return lean_uint64_to_nat(monotonic_nanos() / 1000000);
}

// Single-threaded `ST` references, as used by module initializers.
extern "C" lean_obj_res lean_st_mk_ref(lean_obj_arg value) {
    lean_ref_object * ref = reinterpret_cast<lean_ref_object *>(
        lean_alloc_small_object(sizeof(lean_ref_object)));
    lean_set_st_header(reinterpret_cast<lean_object *>(ref), LeanRef, 0);
    ref->m_value = value;
    return reinterpret_cast<lean_object *>(ref);
}

extern "C" lean_obj_res lean_st_ref_get(b_lean_obj_arg ref) {
    lean_object * value = lean_to_ref(ref)->m_value;
    if (value == nullptr) lean_internal_panic("null reference read");
    lean_inc(value);
    return value;
}

extern "C" lean_obj_res lean_st_ref_swap(b_lean_obj_arg ref, lean_obj_arg value) {
    lean_ref_object * object = lean_to_ref(ref);
    lean_object * old = object->m_value;
    if (old == nullptr) lean_internal_panic("null reference read");
    object->m_value = value;
    return old;
}

extern "C" lean_obj_res lean_st_ref_put(b_lean_obj_arg ref, lean_obj_arg value) {
    lean_ref_object * object = lean_to_ref(ref);
    lean_object * old = object->m_value;
    object->m_value = value;
    if (old != nullptr) lean_dec(old);
    return lean_box(0);
}

extern "C" lean_obj_res lean_st_ref_take(b_lean_obj_arg ref) {
    lean_ref_object * object = lean_to_ref(ref);
    lean_object * value = object->m_value;
    if (value == nullptr) lean_internal_panic("null reference read");
    object->m_value = nullptr;
    return value;
}

// Initialisation ends once the host has run every module initializer.
extern "C" void lean_io_mark_end_initialization() { tessella_io_initializing = 0; }

// Errors from initializers are reported by the bridge's return code.
extern "C" void lean_io_result_show_error(b_lean_obj_arg) {}

// `Init` seeds its random generator while initialising, so this one really runs.
extern "C" lean_obj_res lean_io_get_random_bytes(size_t count) {
    lean_object * bytes = lean_alloc_sarray(1, count, count);
    if (!fill_random(lean_sarray_cptr(bytes), count)) {
        lean_internal_panic("random bytes are unavailable");
    }
    return lean_io_result_mk_ok(bytes);
}

// Standard streams are referenced by Init's printing functions, which the core
// never calls.
extern "C" lean_obj_res lean_get_stderr() {
    lean_internal_panic("standard streams are unavailable");
}

// -------------------------------------------------------------- C++ exceptions

#ifdef __wasm__
// The runtime throws C++ exceptions for unrecoverable conditions (out of memory,
// deep recursion). WebAssembly has no unwinder here, so reaching one is fatal.
extern "C" void * __cxa_allocate_exception(size_t) { __builtin_trap(); }

extern "C" void __cxa_throw(void *, void *, void (*)(void *)) { __builtin_trap(); }
#endif
