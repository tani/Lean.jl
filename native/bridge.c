// Lean 4.36.0. Keep all Lean RC operations and initialization on a single
// native thread with a large stack, independent of Julia task migration.
#include <lean/lean.h>
#include <pthread.h>
#include <stdlib.h>
#include <string.h>

extern lean_object *initialize_JuliaLean(uint8_t);
extern lean_object *julia_lean_request(lean_object *, lean_object *, lean_object *,
                                       lean_object *, lean_object *);

struct reply {
    lean_object *snapshot;
    char *data;
    size_t size;
};

struct request {
    const char *op, *arg, *source;
    lean_object *base, *old;
    struct reply *out;
    int status;
};

static pthread_once_t once = PTHREAD_ONCE_INIT;
static pthread_mutex_t mutex = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t ready = PTHREAD_COND_INITIALIZER;
static pthread_cond_t done = PTHREAD_COND_INITIALIZER;
static struct request *pending;
static int started;

static lean_object *borrow(lean_object *snapshot) {
    if (!snapshot) return lean_box(0); // Option.none
    lean_inc(snapshot);
    return snapshot;
}

static int execute(struct request *r) {
    lean_object *io = julia_lean_request(lean_mk_string(r->op), borrow(r->base),
        borrow(r->old), lean_mk_string(r->arg), lean_mk_string(r->source));
    if (lean_io_result_is_error(io)) {
        lean_dec(io);
        return -1;
    }
    lean_object *result = lean_io_result_get_value(io);
    int ok = lean_obj_tag(result) == 1; // Except.ok (snapshot?, text) or Except.error text
    lean_object *value = lean_ctor_get(result, 0);
    lean_object *text = ok ? lean_ctor_get(value, 1) : value;
    size_t len = lean_string_size(text) - 1;
    char *data = malloc(len + 1);
    if (!data) {
        lean_dec(io);
        return -1;
    }
    memcpy(data, lean_string_cstr(text), len + 1);
    lean_object *snapshot = ok ? lean_ctor_get(value, 0) : lean_box(0);
    lean_inc(snapshot);
    *r->out = (struct reply){lean_is_scalar(snapshot) ? NULL : snapshot, data, len};
    lean_dec(io);
    return ok ? 0 : 1;
}

static _Noreturn void *serve(void *unused) {
    (void)unused;
    lean_object *init = initialize_JuliaLean(1);
    lean_io_mark_end_initialization();
    int ok = lean_io_result_is_ok(init);
    lean_dec(init);
    if (ok) lean_init_task_manager();
    pthread_mutex_lock(&mutex);
    for (;;) {
        while (!pending) pthread_cond_wait(&ready, &mutex);
        if (!pending->op) lean_dec(pending->base);
        else pending->status = ok ? execute(pending) : -1;
        pending = NULL;
        pthread_cond_broadcast(&done);
    }
}

static void start_worker(void) {
    pthread_t thread;
    pthread_attr_t attr;
    if (pthread_attr_init(&attr)) return;
    if (!pthread_attr_setstacksize(&attr, 32 * 1024 * 1024) &&
        !pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED) &&
        !pthread_create(&thread, &attr, serve, NULL)) started = 1;
    pthread_attr_destroy(&attr);
}

// All borrowed Julia strings remain rooted until the synchronous call returns.
LEAN_EXPORT int jllean_call(const char *op, lean_object *base, lean_object *old,
                            const char *arg, const char *source, struct reply *out) {
    pthread_once(&once, start_worker);
    if (!started) return -1;
    struct request r = {op, arg, source, base, old, out, 0};
    pthread_mutex_lock(&mutex);
    while (pending) pthread_cond_wait(&done, &mutex);
    pending = &r;
    pthread_cond_signal(&ready);
    while (pending == &r) pthread_cond_wait(&done, &mutex);
    pthread_mutex_unlock(&mutex);
    return r.status;
}
