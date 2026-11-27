/* Search cyclically invariant F2-polynomials R of degree <= D on m <= 12 variables for the XOR-type condition
   with radius r:  U(S) = sum_{x superset S} (-1)^{R(x)} == -(-1)^{R(1...1)}  (mod 3)  for all |S| <= r.
   (Equivalent to deg_F3(Q xor AND_m) <= E = m-r-1 for Q = R + sum x_i, a verified reformulation.)
   Usage: cycsearch m D r   -> prints number of solutions and the first few orbit masks. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define MAXW 64
static int m, D, r, N, NW;
typedef struct { uint64_t w[MAXW]; } TT;
static int rot(int S) { return ((S << 1) | (S >> (m - 1))) & (N - 1); }
static int canon(int S) { int best = S, T = S; for (int i = 1; i < m; i++) { T = rot(T); if (T < best) best = T; } return best; }
static TT orb[256]; static int norb = 0;
static TT up[256]; static int upsz[256]; static int nup = 0;
int main(int argc, char **argv) {
  m = atoi(argv[1]); D = atoi(argv[2]); r = atoi(argv[3]); N = 1 << m; NW = (N + 63) / 64;
  /* monomial orbits of degree <= D: truth table = XOR of monomial tables over the orbit */
  for (int S = 0; S < N; S++) if (__builtin_popcount(S) <= D && canon(S) == S) {
    TT t; memset(&t, 0, sizeof t);
    int seen[4096] = {0}; int T = S;
    for (int i = 0; i < m; i++) { if (!seen[T]) { seen[T] = 1;
        for (int x = 0; x < N; x++) if ((x & T) == T) t.w[x >> 6] ^= 1ULL << (x & 63); }
      T = rot(T); }
    orb[norb++] = t;
  }
  /* upper-subcube masks for orbit representatives S with |S| <= r */
  for (int S = 0; S < N; S++) if (__builtin_popcount(S) <= r && canon(S) == S) {
    TT t; memset(&t, 0, sizeof t);
    for (int x = 0; x < N; x++) if ((x & S) == S) t.w[x >> 6] |= 1ULL << (x & 63);
    up[nup] = t; upsz[nup] = m - __builtin_popcount(S); nup++;
  }
  fprintf(stderr, "m=%d D=%d r=%d: %d monomial orbits, %d test sets\n", m, D, r, norb, nup);
  uint64_t total = 1ULL << norb, sol = 0; TT R; memset(&R, 0, sizeof R);
  for (uint64_t i = 0; i < total; i++) {
    if (i > 0) { int j = __builtin_ctzll(i); for (int u = 0; u < NW; u++) R.w[u] ^= orb[j].w[u]; }
    int top = (R.w[(N - 1) >> 6] >> ((N - 1) & 63)) & 1;
    int c = top ? 1 : 2;   /* -(-1)^{R(1)} mod 3 */
    int ok = 1;
    for (int k = 0; k < nup; k++) {
      int ones = 0; for (int u = 0; u < NW; u++) ones += __builtin_popcountll(R.w[u] & up[k].w[u]);
      long val = (1L << upsz[k]) - 2L * ones; int v = (int)(val % 3); if (v < 0) v += 3;
      if (v != c) { ok = 0; break; }
    }
    if (ok) { sol++; if (sol <= 3) printf("SOL m=%d D=%d r=%d graycode=%llu\n", m, D, r, (unsigned long long)i); }
  }
  printf("DONE cyclic m=%d D=%d r=%d (E=%d): candidates=%llu solutions=%llu\n", m, D, r, m - r - 1, (unsigned long long)total, (unsigned long long)sol);
  return 0;
}
