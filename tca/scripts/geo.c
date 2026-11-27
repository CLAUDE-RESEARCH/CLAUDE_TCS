// TCA constancy-form test for cubics invariant under a 2-transitive Steiner triple system:
//   PG(t-1,2) (points = nonzero vectors of F_2^t, lines {u,v,u^v}) or AG(t,3) (lines {u,v,-u-v}).
// Invariant cubics: R = c1 e1 + c2 e2 + c3 e3 + cL L, L(X) = #lines inside X (mod 2).
// Orbit reps of |alpha|<=3: {}, {p0}, {p0,p1}, line {p0,p1,p2}, non-line {p0,p1,p3}.
// TCA counterexample: W_R(alpha) == 2 (mod 3) on all reps (R(0)=0). TCA': all equal, nonzero.
// usage: geo pg t   |   geo ag t
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int m, nl;
static int L3[400][3];
static uint32_t pairs[32][32]; static int np[32];
static int add3(int u, int v, int t) { int w = 0, pw = 1; for (int i = 0; i < t; i++) { int a = u % 3, b = v % 3; u /= 3; v /= 3; w += ((6 - a - b) % 3) * pw; pw *= 3; } return w; }
int main(int argc, char **argv) {
  int t = atoi(argv[2]);
  if (!strcmp(argv[1], "pg")) {
    m = (1 << t) - 1;
    for (int u = 1; u < (1 << t); u++) for (int v = u + 1; v < (1 << t); v++) { int w = u ^ v; if (w > v) { L3[nl][0] = u - 1; L3[nl][1] = v - 1; L3[nl][2] = w - 1; nl++; } }
  } else {
    m = 1; for (int i = 0; i < t; i++) m *= 3;
    for (int u = 0; u < m; u++) for (int v = u + 1; v < m; v++) { int w = add3(u, v, t); if (w > v) { L3[nl][0] = u; L3[nl][1] = v; L3[nl][2] = w; nl++; } }
  }
  if (m > 31) { printf("m too large\n"); return 1; }
  for (int l = 0; l < nl; l++) for (int k = 0; k < 3; k++) { int p = L3[l][k]; uint32_t mk = 0; for (int j = 0; j < 3; j++) if (j != k) mk |= 1u << L3[l][j]; pairs[p][np[p]++] = mk; }
  // reps
  int p0 = L3[0][0], p1 = L3[0][1], p2 = L3[0][2], p3 = -1;
  for (int p = 0; p < m && p3 < 0; p++) if (p != p0 && p != p1 && p != p2) p3 = p;
  uint32_t al[5] = {0, 1u << p0, (1u << p0) | (1u << p1), (1u << p0) | (1u << p1) | (1u << p2), (1u << p0) | (1u << p1) | (1u << p3)};
  static long long cnt[5][4][2][2];
  uint32_t X = 0; int s = 0, B = 0;
  uint64_t N = 1ull << m;
  for (uint64_t g = 0; g < N; g++) {
    if (g) { int p = __builtin_ctzll(g); uint32_t bit = 1u << p; int d = 0; for (int k = 0; k < np[p]; k++) d ^= ((X & pairs[p][k]) == pairs[p][k]); B ^= d; X ^= bit; s += (X & bit) ? 1 : -1; }
    for (int a = 0; a < 5; a++) cnt[a][s & 3][B][__builtin_popcount(X & al[a]) & 1]++;
  }
  int sols = 0, sols2 = 0;
  for (int c = 0; c < 16; c++) {
    int c1 = c & 1, c2 = (c >> 1) & 1, c3 = (c >> 2) & 1, cL = (c >> 3) & 1; int w[5];
    for (int a = 0; a < 5; a++) {
      long long W = 0;
      for (int s4 = 0; s4 < 4; s4++) for (int b = 0; b < 2; b++) for (int q = 0; q < 2; q++) {
        int R = (c1 & (s4 & 1)) ^ (c2 & ((s4 * (s4 - 1) / 2) & 1)) ^ (c3 & ((s4 * (s4 - 1) * (s4 - 2) / 6) & 1)) ^ (cL & b);
        W += ((R ^ q) ? -1 : 1) * cnt[a][s4][b][q];
      }
      w[a] = (int)(((W % 3) + 3) % 3);
    }
    int all2 = 1, eq = (w[0] != 0); for (int a = 0; a < 5; a++) { if (w[a] != 2) all2 = 0; if (w[a] != w[0]) eq = 0; }
    printf("c1c2c3cL=%d%d%d%d  W mod3 = %d %d %d %d %d%s\n", c1, c2, c3, cL, w[0], w[1], w[2], w[3], w[4], eq ? (all2 ? "   <-- TCA COUNTEREXAMPLE" : "   <-- TCA' (sign-free) solution") : "");
    sols += all2; sols2 += eq;
  }
  printf("%s t=%d m=%d lines=%d: TCA solutions=%d, TCA' solutions=%d\n", argv[1], t, m, nl, sols, sols2);
  return 0;
}
