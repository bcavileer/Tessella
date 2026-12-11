/*
 * C bridge between a host (JavaScript over WebAssembly, or a native test) and
 * the exact Lean generators in proofs/TessellaNative/Entry.lean.
 *
 * The host calls tessella_init once, then a generator function. Each generator
 * returns the number of doubles written, -1 if initialisation failed, or -2
 * for a rejected periodic or Ammann–Beenker request, and keeps the output
 * alive until the next generator call or tessella_release.
 * tessella_result gives a pointer to the doubles, laid out as
 * [kind, vertexCount, x0, y0, ..., xN, yN] per tile. Under WebAssembly the
 * pointer is an offset into linear memory; copy or view it before calling
 * anything that can grow the memory.
 */
#include <lean/lean.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __wasm__
#define TESSELLA_EXPORT(name) __attribute__((export_name(#name)))
#else
#define TESSELLA_EXPORT(name) __attribute__((visibility("default")))
#endif

lean_object *initialize_tessellaProofs_TessellaNative_Entry(uint8_t builtin);
void lean_initialize_runtime_module(void);
lean_object *tessella_rhombitrihexagonal(double, double, double, double, double);
lean_object *tessella_periodic(uint32_t, uint32_t, double, double, double,
                               double, double, double);
lean_object *tessella_ammann_beenker(double, double, double, double, double);
lean_object *tessella_penrose_p2(double, uint32_t, uint32_t, double, double,
                                 double, double);
lean_object *tessella_penrose_p3(double, uint32_t, uint32_t, double, double,
                                 double, double);

static int tessella_ready = 0;
static lean_object *tessella_result_object = NULL;

void tessella_release(void);

/* Initialise the Lean runtime and the generator modules. Returns 0 on success. */
TESSELLA_EXPORT(tessella_init)
int tessella_init(void) {
  if (tessella_ready) return 0;
  lean_initialize_runtime_module();
  lean_set_panic_messages(false);
  lean_object *res = initialize_tessellaProofs_TessellaNative_Entry(1);
  lean_set_panic_messages(true);
  if (lean_io_result_is_error(res)) {
    lean_io_result_show_error(res);
    lean_dec_ref(res);
    return 1;
  }
  lean_dec_ref(res);
  lean_io_mark_end_initialization();
  tessella_ready = 1;
  return 0;
}

static int32_t tessella_keep(lean_object *array) {
  if (tessella_result_object != NULL) lean_dec_ref(tessella_result_object);
  tessella_result_object = array;
  return (int32_t)lean_sarray_size(array);
}

TESSELLA_EXPORT(tessella_run_rhombitrihexagonal)
int32_t tessella_run_rhombitrihexagonal(double min_x, double min_y, double max_x,
                                        double max_y, double tile_size) {
  if (tessella_init() != 0) return -1;
  return tessella_keep(
      tessella_rhombitrihexagonal(min_x, min_y, max_x, max_y, tile_size));
}

static int parse_u32_in_range(double value, uint32_t max_value, uint32_t *out) {
  if (!(value >= 0.0 && value <= (double)max_value)) return 0;
  uint32_t parsed = (uint32_t)value;
  if ((double)parsed != value) return 0;
  *out = parsed;
  return 1;
}

/* -2 means an invalid, ambiguous or resource-limited multigrid request. */
TESSELLA_EXPORT(tessella_run_ammann_beenker)
int32_t tessella_run_ammann_beenker(double min_x, double min_y, double max_x,
                                     double max_y, double tile_size) {
  if (tessella_init() != 0) return -1;
  lean_object *result = tessella_ammann_beenker(min_x, min_y, max_x, max_y,
                                                 tile_size);
  if (lean_is_scalar(result)) {
    tessella_release();
    return -2;
  }
  lean_object *array = lean_ctor_get(result, 0);
  lean_inc_ref(array);
  lean_dec_ref(result);
  return tessella_keep(array);
}

/* -2 means an invalid or resource-limited periodic request. */
TESSELLA_EXPORT(tessella_run_periodic)
int32_t tessella_run_periodic(double tiling, double variant, double param,
                              double min_x, double min_y, double max_x,
                              double max_y, double tile_size) {
  if (tessella_init() != 0) return -1;
  uint32_t parsed_tiling = 0;
  uint32_t parsed_variant = 0;
  if (!parse_u32_in_range(tiling, 9, &parsed_tiling) ||
      !parse_u32_in_range(variant, 2, &parsed_variant)) {
    tessella_release();
    return -2;
  }
  lean_object *array = tessella_periodic(parsed_tiling, parsed_variant, param,
                                         min_x, min_y, max_x, max_y, tile_size);
  if (lean_sarray_size(array) == 0) {
    lean_dec_ref(array);
    tessella_release();
    return -2;
  }
  return tessella_keep(array);
}

TESSELLA_EXPORT(tessella_run_penrose_p2)
int32_t tessella_run_penrose_p2(double scale, double rotation_steps, double depth,
                                double min_x, double min_y, double max_x,
                                double max_y) {
  if (tessella_init() != 0) return -1;
  uint32_t parsed_rotation = 0;
  uint32_t parsed_depth = 0;
  if (!parse_u32_in_range(rotation_steps, 9, &parsed_rotation) ||
      !parse_u32_in_range(depth, 16, &parsed_depth)) {
    if (tessella_result_object != NULL) {
      lean_dec_ref(tessella_result_object);
      tessella_result_object = NULL;
    }
    return 0;
  }
  return tessella_keep(tessella_penrose_p2(scale, parsed_rotation, parsed_depth,
                                           min_x, min_y, max_x, max_y));
}

TESSELLA_EXPORT(tessella_run_penrose_p3)
int32_t tessella_run_penrose_p3(double scale, double rotation_steps, double depth,
                                double min_x, double min_y, double max_x,
                                double max_y) {
  if (tessella_init() != 0) return -1;
  uint32_t parsed_rotation = 0;
  uint32_t parsed_depth = 0;
  if (!parse_u32_in_range(rotation_steps, 9, &parsed_rotation) ||
      !parse_u32_in_range(depth, 16, &parsed_depth)) {
    if (tessella_result_object != NULL) {
      lean_dec_ref(tessella_result_object);
      tessella_result_object = NULL;
    }
    return 0;
  }
  return tessella_keep(tessella_penrose_p3(scale, parsed_rotation, parsed_depth,
                                           min_x, min_y, max_x, max_y));
}

/* Pointer to the doubles of the most recent result, or NULL if there is none. */
TESSELLA_EXPORT(tessella_result)
const double *tessella_result(void) {
  if (tessella_result_object == NULL) return NULL;
  return lean_float_array_cptr(tessella_result_object);
}

TESSELLA_EXPORT(tessella_release)
void tessella_release(void) {
  if (tessella_result_object != NULL) {
    lean_dec_ref(tessella_result_object);
    tessella_result_object = NULL;
  }
}
