#include "abra_runtime.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static AbraString* alloc_string(uint64_t len) {
    if (len > SIZE_MAX - sizeof(AbraString)) {
        fputs("String allocation is too large\n", stderr);
        exit(EXIT_FAILURE);
    }
    // TODO: garbage collection
    AbraString* s = malloc(sizeof(AbraString) + len);
    if (s == NULL) {
        fputs("Could not allocate string\n", stderr);
        exit(EXIT_FAILURE);
    }
    s->len = len;
    return s;
}

void print_string(const AbraString* s) {
    fwrite(s->data, 1, s->len, stdout);
}

AbraString* concat_strings(const AbraString* left, const AbraString* right) {
    if (left->len > UINT64_MAX - right->len) {
        fputs("Concatenated string is too large\n", stderr);
        exit(EXIT_FAILURE);
    }
    AbraString* result = alloc_string(left->len + right->len);
    memcpy(result->data, left->data, left->len);
    memcpy(result->data + left->len, right->data, right->len);
    return result;
}

AbraString* string_from_int(int64_t value) {
    char buffer[21];
    int len = snprintf(buffer, sizeof(buffer), "%" PRId64, value);
    AbraString* result = alloc_string(len);
    memcpy(result->data, buffer, len);
    return result;
}

AbraString* string_from_float(double value) {
    char buffer[32];
    // TODO: %g formatting differs from the VM's f64::to_string().
    int len = snprintf(buffer, sizeof(buffer), "%g", value);
    AbraString* result = alloc_string(len);
    memcpy(result->data, buffer, len);
    return result;
}
