/* Exhaustive search: is AND_m = Q2 XOR h with deg_F2(Q2) <= D and h Boolean with deg_F3(h) <= E ?
   Points of {0,1}^m are bitmasks T < 2^m; truth tables are 2^m-bit vectors (m <= 8: four 64-bit words).
   h = Q2 xor AND_m, so h(T) = Q2(T) for T != full, h(full) = 1 - Q2(full).
   deg_F3(h) <= E  iff  for every S with |S| > E:  c_S = sum_{T subset S} (-1)^{|S|-|T|} h(T) = 0 mod 3.
   Usage: xorsearch m D E part nparts   (splits the Gray-code range into nparts slices; prints solutions) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef struct { uint64_t w[4]; } TT;
static int m, D, E, NW;
static TT mono[512]; static int nmono = 0;
static TT same[256], diff[256]; static int nchk = 0; static int chkS[256];
static int pc(uint64_t x) { return __builtin_popcountll(x); }
static int coef(const TT *q, int k, int full) {
  /* c_S mod 3 for S = chkS[k], with h = q except flipped at full */
  int S = chkS[k]; int a = 0, b = 0;
  for (int i = 0; i < NW; i++) { a += pc(q->w[i] & same[k].w[i]); b += pc(q->w[i] & diff[k].w[i]); }
  int r = a - b;
  if (S == full) { /* flip at T = full: h(full) = 1 - q(full); T = S has |S|-|T| = 0 -> in 'same' */
    int qf = (q->w[full >> 6] >> (full & 63)) & 1;
    r += (1 - qf) - qf;
  }
  r %= 3; if (r < 0) r += 3; return r;
}
int main(int argc, char **argv) {
  m = atoi(argv[1]); D = atoi(argv[2]); E = atoi(argv[3]);
  long part = atol(argv[4]), nparts = atol(argv[5]);
  int N = 1 << m; NW = (N + 63) / 64; int full = N - 1;
  for (int S = 0; S < N; S++) if (__builtin_popcount(S) <= D) {
    TT t; memset(&t, 0, sizeof t);
    for (int T = 0; T < N; T++) if ((T & S) == S) t.w[T >> 6] |= 1ULL << (T & 63);
    mono[nmono++] = t;
  }
  /* checks: all S with |S| > E, the full set last-but-checked-first for early rejection order: largest first */
  for (int sz = m; sz > E; sz--) for (int S = 0; S < N; S++) if (__builtin_popcount(S) == sz) {
    TT s1, d1; memset(&s1, 0, sizeof s1); memset(&d1, 0, sizeof d1);
    for (int T = 0; T < N; T++) if ((T & S) == T) {
      if (((__builtin_popcount(S) - __builtin_popcount(T)) & 1) == 0) s1.w[T >> 6] |= 1ULL << (T & 63);
      else d1.w[T >> 6] |= 1ULL << (T & 63);
    }
    same[nchk] = s1; diff[nchk] = d1; chkS[nchk] = S; nchk++;
  }
  uint64_t total = 1ULL << nmono;
  uint64_t lo = total / nparts * part, hi = (part == nparts - 1) ? total : total / nparts * (part + 1);
  /* Gray code: g(i) = i ^ (i >> 1); start at g(lo) */
  TT q; memset(&q, 0, sizeof q);
  uint64_t g0 = lo ^ (lo >> 1);
  for (int j = 0; j < nmono; j++) if ((g0 >> j) & 1) for (int i = 0; i < NW; i++) q.w[i] ^= mono[j].w[i];
  /* mask truth table to N bits */
  uint64_t found = 0;
  for (uint64_t i = lo; i < hi; i++) {
    if (i > lo) { int j = __builtin_ctzll(i); for (int t = 0; t < NW; t++) q.w[t] ^= mono[j].w[t]; }
    int ok = 1;
    for (int k = 0; k < nchk; k++) if (coef(&q, k, full) != 0) { ok = 0; break; }
    if (ok) {
      found++;
      if (found <= 3) {
        uint64_t g = i ^ (i >> 1);
        printf("SOLUTION m=%d D=%d E=%d graycode=%llu monomial-mask=%llx\n", m, D, E, (unsigned long long)i, (unsigned long long)g);
      }
    }
  }
  printf("DONE m=%d D=%d E=%d part=%ld/%ld candidates=%llu solutions=%llu\n", m, D, E, part, nparts,
         (unsigned long long)(hi - lo), (unsigned long long)found);
  return 0;
}
