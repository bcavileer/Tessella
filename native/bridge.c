/*
 * C bridge between a host (JavaScript over WebAssembly, or a native test) and
 * the exact Lean generators in proofs/Tessella/Native/Entry.lean.
 *
 * The host calls tessella_init once, then a generator function. Each generator
 * returns the number of doubles written, -1 if initialisation failed, or -2
 * for a rejected request where applicable, and keeps the output alive until
 * the next generator call or tessella_release. tessella_result points to the
 * latest generator-specific payload; each layout is documented by its Lean
 * native module. Under WebAssembly the pointer is an offset into linear memory;
 * copy or view it before calling anything that can grow the memory.
 */
#include <lean/lean.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __wasm__
#define TESSELLA_EXPORT(name) __attribute__((export_name(#name)))
#else
#define TESSELLA_EXPORT(name) __attribute__((visibility("default")))
#endif

lean_object *initialize_tessella_Tessella_Native_Entry(uint8_t builtin);
void lean_initialize_runtime_module(void);
lean_object *tessella_periodic(uint32_t, uint32_t, uint32_t, double, double, double,
                               double, double, double);
lean_object *tessella_ammann_beenker(double, double, double, double, double);
lean_object *tessella_ammann_beenker_window(double, double, double, double, double,
                                            uint32_t, uint32_t, uint32_t, uint32_t);
lean_object *tessella_penrose_p1(double, uint32_t, double, double, double, double);
lean_object *tessella_penrose_p2(double, uint32_t, uint32_t, double, double,
                                 double, double);
lean_object *tessella_penrose_p3(double, uint32_t, uint32_t, double, double,
                                 double, double);
lean_object *tessella_e8_graph(lean_object *);
lean_object *tessella_cell600(lean_object *);

static int tessella_ready = 0;
static lean_object *tessella_result_object = NULL;

void tessella_release(void);

/* Initialise the Lean runtime and the generator modules. Returns 0 on success. */
TESSELLA_EXPORT(tessella_init)
int tessella_init(void) {
  if (tessella_ready) return 0;
  lean_initialize_runtime_module();
  lean_set_panic_messages(false);
  lean_object *res = initialize_tessella_Tessella_Native_Entry(1);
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
  if (lean_sarray_size(array) > INT32_MAX) {
    lean_dec_ref(array);
    tessella_release();
    return -2;
  }
  if (tessella_result_object != NULL) lean_dec_ref(tessella_result_object);
  tessella_result_object = array;
  return (int32_t)lean_sarray_size(array);
}

static int parse_u32_in_range(double value, uint32_t max_value, uint32_t *out) {
  if (!(value >= 0.0 && value <= (double)max_value)) return 0;
  uint32_t parsed = (uint32_t)value;
  if ((double)parsed != value) return 0;
  *out = parsed;
  return 1;
}

static int parse_window_shift(double value, int32_t *out) {
  if (!(value >= -2000000000.0 && value <= 2000000000.0)) return 0;
  int32_t parsed = (int32_t)value;
  if ((double)parsed != value) return 0;
  *out = parsed;
  return 1;
}

TESSELLA_EXPORT(tessella_run_e8_graph)
int32_t tessella_run_e8_graph(void) {
  if (tessella_init() != 0) return -1;
  return tessella_keep(tessella_e8_graph(lean_box(0)));
}

TESSELLA_EXPORT(tessella_run_cell600)
int32_t tessella_run_cell600(void) {
  if (tessella_init() != 0) return -1;
  return tessella_keep(tessella_cell600(lean_box(0)));
}

TESSELLA_EXPORT(tessella_run_penrose_p1)
int32_t tessella_run_penrose_p1(double edge, double depth, double min_x,
                                 double min_y, double max_x, double max_y) {
  if (tessella_init() != 0) return -1;
  uint32_t parsed_depth;
  if (!parse_u32_in_range(depth, 24, &parsed_depth) || parsed_depth == 0) {
    tessella_release();
    return -2;
  }
  lean_object *result = tessella_penrose_p1(edge, parsed_depth, min_x, min_y,
                                            max_x, max_y);
  if (lean_is_scalar(result)) {
    tessella_release();
    return -2;
  }
  lean_object *array = lean_ctor_get(result, 0);
  lean_inc_ref(array);
  lean_dec_ref(result);
  return tessella_keep(array);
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

TESSELLA_EXPORT(tessella_run_ammann_beenker_window)
int32_t tessella_run_ammann_beenker_window(double min_x, double min_y, double max_x,
                                            double max_y, double tile_size,
                                            double s0, double s1, double s2, double s3) {
  if (tessella_init() != 0) return -1;
  int32_t shift0, shift1, shift2, shift3;
  if (!parse_window_shift(s0, &shift0) || !parse_window_shift(s1, &shift1) ||
      !parse_window_shift(s2, &shift2) || !parse_window_shift(s3, &shift3)) {
    tessella_release();
    return -2;
  }
  lean_object *result = tessella_ammann_beenker_window(min_x, min_y, max_x, max_y,
    tile_size, (uint32_t)shift0, (uint32_t)shift1, (uint32_t)shift2, (uint32_t)shift3);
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
                              double max_y, double tile_size, double max_cells) {
  if (tessella_init() != 0) return -1;
  uint32_t parsed_tiling = 0;
  uint32_t parsed_variant = 0;
  uint32_t parsed_max_cells = 0;
  if (!parse_u32_in_range(tiling, 10, &parsed_tiling) ||
      !parse_u32_in_range(variant, 2, &parsed_variant) ||
      !parse_u32_in_range(max_cells, UINT32_MAX, &parsed_max_cells) ||
      parsed_max_cells == 0) {
    tessella_release();
    return -2;
  }
  lean_object *result = tessella_periodic(parsed_tiling, parsed_variant, parsed_max_cells,
                                          param, min_x, min_y, max_x, max_y, tile_size);
  if (lean_is_scalar(result)) {
    tessella_release();
    return -2;
  }
  lean_object *array = lean_ctor_get(result, 0);
  lean_inc_ref(array);
  lean_dec_ref(result);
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
      !parse_u32_in_range(depth, 48, &parsed_depth)) {
    tessella_release();
    return -2;
  }
  lean_object *result = tessella_penrose_p2(scale, parsed_rotation, parsed_depth,
                                             min_x, min_y, max_x, max_y);
  if (lean_is_scalar(result)) {
    tessella_release();
    return -2;
  }
  lean_object *array = lean_ctor_get(result, 0);
  lean_inc_ref(array);
  lean_dec_ref(result);
  return tessella_keep(array);
}

TESSELLA_EXPORT(tessella_run_penrose_p3)
int32_t tessella_run_penrose_p3(double scale, double rotation_steps, double depth,
                                double min_x, double min_y, double max_x,
                                double max_y) {
  if (tessella_init() != 0) return -1;
  uint32_t parsed_rotation = 0;
  uint32_t parsed_depth = 0;
  if (!parse_u32_in_range(rotation_steps, 9, &parsed_rotation) ||
      !parse_u32_in_range(depth, 48, &parsed_depth)) {
    tessella_release();
    return -2;
  }
  lean_object *result = tessella_penrose_p3(scale, parsed_rotation, parsed_depth,
                                             min_x, min_y, max_x, max_y);
  if (lean_is_scalar(result)) {
    tessella_release();
    return -2;
  }
  lean_object *array = lean_ctor_get(result, 0);
  lean_inc_ref(array);
  lean_dec_ref(result);
  return tessella_keep(array);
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
