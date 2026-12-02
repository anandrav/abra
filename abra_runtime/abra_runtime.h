#ifndef ABRA_RUNTIME_H
#define ABRA_RUNTIME_H

#include <stdint.h>

typedef struct {
    uint64_t len;
    char data[];
} AbraString;

void print_string(const AbraString*);
AbraString* concat_strings(const AbraString*, const AbraString*);
AbraString* string_from_int(int64_t);
AbraString* string_from_float(double);

#endif
