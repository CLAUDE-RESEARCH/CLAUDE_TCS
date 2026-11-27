// TCA2 test for three-block symmetric polynomials, D = 3, m = 3D+1 = 10 (a violation at any m restricts to m = 10).
// R(x,y,z) = sum_{i+j+k<=3, (i,j,k)!=0} c_ijk e_i(x) e_j(y) e_k(z) over blocks of sizes a<=b<=c, a+b+c = 10.
// Constancy form at r = D = 3: W_R(alpha) == 2 (mod 3) [TCA, R(0)=0] or == w != 0 (TCA') for all |alpha| <= 3;
// W depends on alpha via (i0,j0,k0) = block weights: W = sum_{s,t,u} (-1)^R(s,t,u) K_s(i0;a) K_t(j0;b) K_u(k0;c).
#include <stdio.h>
#include <stdlib.h>
#define P 4
static int A[11][4][P]; // A[a][i][sigma] = sum_{s = sigma mod 4} K_s(i;a) mod 3
static int b2(int n, int k) { return (k >= 0 && k <= n && ((n & k) == k)) ? 1 : 0; }
int main(void) {
  for (int a = 0; a <= 10; a++) for (int i = 0; i <= 3 && i <= a; i++) {
    int pw[12] = {0}; pw[0] = 1;
    for (int k = 0; k < a - i; k++) for (int s = a; s >= 1; s--) pw[s] = (pw[s] + pw[s - 1]) % 3;
    for (int k = 0; k < i; k++) for (int s = a; s >= 1; s--) pw[s] = (pw[s] - pw[s - 1] + 3) % 3;
    for (int s = 0; s <= a; s++) A[a][i][s % P] = (A[a][i][s % P] + pw[s]) % 3;
  }
  int ti[32], tj[32], tk[32], nt = 0;
  for (int i = 0; i <= 3; i++) for (int j = 0; i + j <= 3; j++) for (int k = 0; i + j + k <= 3; k++) if (i || j || k) { ti[nt] = i; tj[nt] = j; tk[nt] = k; nt++; }
  static unsigned char mono[32][P][P][P];
  for (int q = 0; q < nt; q++) for (int s = 0; s < P; s++) for (int t = 0; t < P; t++) for (int u = 0; u < P; u++)
    mono[q][s][t][u] = b2(s, ti[q]) & b2(t, tj[q]) & b2(u, tk[q]);
  long tot1 = 0, tot2 = 0; int splits = 0;
  for (int a = 0; a <= 10; a++) for (int b = a; b <= 10; b++) { int c = 10 - a - b; if (c < b) continue; splits++;
    int Q[32][3], nQ = 0; // test types valid for these block sizes, all of weight <= 3 (including 0)
    for (int i = 0; i <= 3; i++) for (int j = 0; i + j <= 3; j++) for (int k = 0; i + j + k <= 3; k++) if (i <= a && j <= b && k <= c) { Q[nQ][0] = i; Q[nQ][1] = j; Q[nQ][2] = k; nQ++; }
    signed char sg[P][P][P]; for (int s = 0; s < P; s++) for (int t = 0; t < P; t++) for (int u = 0; u < P; u++) sg[s][t][u] = 1;
    long nR = 1L << nt;
    for (long G = 0; G < nR; G++) {
      if (G) { int q = __builtin_ctzl(G); for (int s = 0; s < P; s++) for (int t = 0; t < P; t++) for (int u = 0; u < P; u++) if (mono[q][s][t][u]) sg[s][t][u] = -sg[s][t][u]; }
      int w = -1, ok = 1;
      for (int v = 0; v < nQ && ok; v++) { int acc = 0;
        for (int s = 0; s < P; s++) for (int t = 0; t < P; t++) for (int u = 0; u < P; u++)
          acc += sg[s][t][u] * A[a][Q[v][0]][s] * A[b][Q[v][1]][t] * A[c][Q[v][2]][u];
        int m3 = ((acc % 3) + 3) % 3; if (v == 0) { if (!m3) ok = 0; w = m3; } else if (m3 != w) ok = 0; }
      if (ok) { tot2++; if (w == 2) tot1++; printf("solution a=%d b=%d c=%d w=%d G=%ld\n", a, b, c, w, G); }
    }
  }
  printf("three-block D=3 m=10: %d splits, TCA2 violations=%ld, sign-free=%ld\n", splits, tot1, tot2);
  return 0;
}
