/* A host to run extraction/example/add.fpy on this computer. From the project's folder:

     ./fpyc -c extraction/example/channels.txt extraction/example/add.fpy -o add.ll
     clang -c -Wno-override-module add.ll -o add.o
     objcopy --redefine-sym main=fpy_main add.o     # the program's entry point is @main
     clang add.o extraction/example/host.c -o add
     ./add 10                                       # channel 7 reads 10; prints 268

   The first line of add.ll says what @main returns, here I64. */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int64_t fpy_main(void);

static int64_t channel_7;

/* What a compiled program needs from its host */

void panic(int32_t code) {
    printf("panic %d\n", code);
    exit(1);
}

int64_t tlm_i64(int64_t channel) {
    if (channel == 7) return channel_7;
    printf("no channel %ld\n", (long)channel);
    exit(1);
}

uint64_t tlm_u64(int64_t channel) { return tlm_i64(channel); }

_Bool tlm_bool(int64_t channel) { return tlm_i64(channel); }

double tlm_f64(int64_t channel) { return tlm_i64(channel); }

int main(int argc, char **argv) {
    channel_7 = argc > 1 ? atoll(argv[1]) : 0;
    printf("%ld\n", (long)fpy_main());
    return 0;
}
