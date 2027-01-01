/* A host to run extraction/example/add.fpy on this computer. From the project's folder:

     ./fpyc -c extraction/example/channels.txt extraction/example/add.fpy -o add.ll
     clang -c -Wno-override-module add.ll -o add.o
     objcopy --redefine-sym main=fpy_entry add.o    # @main is for WasmSequencer; this host has its own
     clang add.o extraction/example/host.c -o add
     ./add 10                                       # channel 7 reads 10; prints 268

   The first line of add.ll says what @fpy_main returns, here I64. */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int64_t fpy_main(void);

static int64_t channel_7;

/* What a compiled program needs from its host: the two functions which WasmSequencer
   gives a sequence as fprime_v1.panic and fprime_v1.tlm */

void panic(int32_t code) {
    printf("panic %d\n", code);
    exit(1);
}

/* Writes the channel's time and its value, serialized as F Prime does (big-endian).
   Returns 0 if the channel has a value. */
int32_t tlm(int64_t channel, uint8_t *time, int32_t time_size, uint8_t *value, int32_t value_size) {
    if (channel != 7 || value_size != 8) return 1;
    for (int i = 0; i < time_size; i++) time[i] = 0;
    for (int i = 0; i < 8; i++) value[i] = (uint8_t)((uint64_t)channel_7 >> (8 * (7 - i)));
    return 0;
}

int main(int argc, char **argv) {
    channel_7 = argc > 1 ? atoll(argv[1]) : 0;
    printf("%ld\n", (long)fpy_main());
    return 0;
}
