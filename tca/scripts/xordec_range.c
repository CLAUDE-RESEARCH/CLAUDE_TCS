/* Decomposition search for XOR-type AND_m:  Q2 = g0 + x_m * d  (over F2), deg g0 <= D, deg d <= D-1, on k = m-1 vars.
   Conditions (c_S = F3-Moebius coefficient):  c_S(g0) = 0 for S in [k], |S| > E;
   c_{S'}(g1) = c_{S'}(g0) for S' in [k], E <= |S'| <= k-1, where g1 = g0 xor d;
   c_{[k]}(g1) - c_{[k]}(g0) = -(1 + g1(full)) mod 3.
   Each Q2 is visited exactly once.  Usage: xordec m D E part nparts */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef struct { uint64_t w[4]; } TT;
static int k, D, E, NW, full;
static TT monoA[512]; static int nA = 0;   /* degree <= D monomials on k vars */
static TT monoB[512]; static int nB = 0;   /* degree <= D-1 */
static TT sameM[256], diffM[256]; static int setS[256]; static int nS = 0;
static int pc(uint64_t x) { return __builtin_popcountll(x); }
static int cS(const TT *q, int j) { int a = 0, b = 0;
  for (int i = 0; i < NW; i++) { a += pc(q->w[i] & sameM[j].w[i]); b += pc(q->w[i] & diffM[j].w[i]); }
  int r = (a - b) % 3; if (r < 0) r += 3; return r; }
int main(int argc, char **argv) {
  int m = atoi(argv[1]); D = atoi(argv[2]); E = atoi(argv[3]); long part = atol(argv[4]), nparts = atol(argv[5]);
  k = m - 1; int N = 1 << k; NW = (N + 63) / 64; full = N - 1;
  for (int S = 0; S < N; S++) {
    int w = __builtin_popcount(S);
    if (w <= D || w <= D - 1) {
      TT t; memset(&t, 0, sizeof t);
      for (int T = 0; T < N; T++) if ((T & S) == S) t.w[T >> 6] |= 1ULL << (T & 63);
      if (w <= D) monoA[nA++] = t;
      if (w <= D - 1) monoB[nB++] = t;
    }
  }
  /* index sets: all S in [k] with |S| >= E (largest first), with masks */
  for (int sz = k; sz >= E && sz >= 0; sz--) for (int S = 0; S < N; S++) if (__builtin_popcount(S) == sz) {
    TT s1, d1; memset(&s1, 0, sizeof s1); memset(&d1, 0, sizeof d1);
    for (int T = 0; T < N; T++) if ((T & S) == T) {
      if (((sz - __builtin_popcount(T)) & 1) == 0) s1.w[T >> 6] |= 1ULL << (T & 63); else d1.w[T >> 6] |= 1ULL << (T & 63);
    }
    sameM[nS] = s1; diffM[nS] = d1; setS[nS] = S; nS++;
  }
  uint64_t totA = 1ULL << nA, totB = 1ULL << nB;
  uint64_t lo = totA / nparts * part, hi = (part == nparts - 1) ? totA : totA / nparts * (part + 1);
  if (getenv("LO")) lo = strtoull(getenv("LO"), 0, 10);
  if (getenv("HI")) hi = strtoull(getenv("HI"), 0, 10);
  TT g0; memset(&g0, 0, sizeof g0);
  uint64_t gg = lo ^ (lo >> 1);
  for (int j = 0; j < nA; j++) if ((gg >> j) & 1) for (int i = 0; i < NW; i++) g0.w[i] ^= monoA[j].w[i];
  uint64_t nL = 0, sol = 0;
  int c0[256];
  for (uint64_t i = lo; i < hi; i++) {
    if (i > lo) { int j = __builtin_ctzll(i); for (int t = 0; t < NW; t++) g0.w[t] ^= monoA[j].w[t]; }
    /* phase 1: c_S(g0) = 0 for |S| > E */
    int ok = 1;
    for (int j = 0; j < nS; j++) { int sz = __builtin_popcount(setS[j]); if (sz > E) { if (cS(&g0, j) != 0) { ok = 0; break; } } }
    if (!ok) continue;
    nL++;
    for (int j = 0; j < nS; j++) c0[j] = cS(&g0, j);
    /* phase 2 */
    TT g1 = g0;
    for (uint64_t t = 0; t < totB; t++) {
      if (t > 0) { int j = __builtin_ctzll(t); for (int u = 0; u < NW; u++) g1.w[u] ^= monoB[j].w[u]; }
      int ok2 = 1;
      for (int j = 0; j < nS; j++) {
        int S = setS[j]; int c1 = cS(&g1, j);
        if (S == full) {
          int gf = (g1.w[full >> 6] >> (full & 63)) & 1;
          int need = (c0[j] - (1 + gf)) % 3; if (need < 0) need += 3;   /* c1 - c0 = -(1+gf) */
          if (c1 != need) { ok2 = 0; break; }
        } else {
          if (c1 != c0[j]) { ok2 = 0; break; }
        }
      }
      if (ok2) sol++;
    }
  }
  printf("DONE m=%d D=%d E=%d part=%ld/%ld g0range=%llu L=%llu solutions=%llu\n", m, D, E, part, nparts,
         (unsigned long long)(hi - lo), (unsigned long long)nL, (unsigned long long)sol);
  return 0;
}
