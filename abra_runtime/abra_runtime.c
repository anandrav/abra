#include "abra_runtime.h"

#include <stdio.h>

void print_string(char* s) {
    printf("%s", s);
}

void print_string2(const AbraString* s) {
    fwrite(s->data, 1, s->len, stdout);
}
