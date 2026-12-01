#include "abra_runtime.h"

#include <stdio.h>

void print_string(const AbraString* s) {
    fwrite(s->data, 1, s->len, stdout);
}
