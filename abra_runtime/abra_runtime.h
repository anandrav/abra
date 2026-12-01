#ifndef ABRA_RUNTIME_H
#define ABRA_RUNTIME_H

#include <stdint.h>

typedef struct {
    uint64_t len;
    char data[];
} AbraString;

void print_string(char*);

void print_string2(const AbraString*);

#endif
