// Two-block symmetric test of the TCA constancy form.
// R(x,y) = sum_{i+j<=D,(i,j)!=(0,0)} c_ij e_i(x) e_j(y) mod 2 on x in {0,1}^a, y in {0,1}^b.
// TCA  counterexample: W_R(alpha) == 2 (mod 3) [= -(-1)^{R(0)}, R(0)=0] for all |alpha| <= r.
// TCA' counterexample: W_R(alpha) == w != 0 (mod 3), same w, for all |alpha| <= r.
// W_R(alpha) depends only on (|alpha_x|,|alpha_y|) = (i0,j0):
//   W = sum_{s,t} (-1)^{R(s,t)} K_s(i0;a) K_t(j0;b),  R(s,t) depends on (s mod P, t mod P).
// usage: twoblock D r amin amax
#include <stdio.h>
#include <stdlib.h>
#define MAXA 400
#define MAXP 8
static int D, r, P, amin, amax;
static int A[MAXA + 1][MAXP][MAXP]; // A[a][i][sigma] = sum_{s=sigma mod P} K_s(i;a) mod 3
static int binom2(int n, int k) { return (k >= 0 && k <= n && ((n & k) == k)) ? 1 : 0; } // C(n,k) mod 2 (Lucas)
int main(int argc, char **argv) {
  D = atoi(argv[1]); r = atoi(argv[2]); amin = atoi(argv[3]); amax = atoi(argv[4]);
  P = 1; while (P <= D) P *= 2;
  // K tables mod 3
  static int pw[MAXA + 2], tmp[MAXA + 2];
  for (int a = 0; a <= amax; a++)
    for (int i = 0; i <= D && i <= a; i++) {
      for (int s = 0; s <= a; s++) pw[s] = 0;
      pw[0] = 1;
      for (int k = 0; k < a - i; k++) { for (int s = a; s >= 1; s--) pw[s] = (pw[s] + pw[s - 1]) % 3; }      // (1+z)^(a-i)
      for (int k = 0; k < i; k++) { for (int s = a; s >= 1; s--) pw[s] = (pw[s] - pw[s - 1] + 3) % 3; }      // (1-z)^i
      for (int s = 0; s < P; s++) A[a][i][s] = 0;
      for (int s = 0; s <= a; s++) A[a][i][s % P] = (A[a][i][s % P] + pw[s]) % 3;
      (void)tmp;
    }
  int ti[64], tj[64], nt = 0;
  for (int i = 0; i <= D; i++) for (int j = 0; i + j <= D; j++) if (i || j) { ti[nt] = i; tj[nt] = j; nt++; }
  int qi[64], qj[64], nq = 0;
  for (int i = 0; i <= r; i++) for (int j = 0; i + j <= r; j++) { qi[nq] = i; qj[nq] = j; nq++; }
  long nR = 1L << nt;
  // mono[k][sigma][tau] = C(sigma,ti)C(tau,tj) mod 2
  static unsigned char mono[64][MAXP][MAXP];
  for (int k = 0; k < nt; k++) for (int s = 0; s < P; s++) for (int t = 0; t < P; t++) mono[k][s][t] = binom2(s, ti[k]) & binom2(t, tj[k]);
  long tot1 = 0, tot2 = 0, printed = 0;
  signed char sg[MAXP][MAXP];
  for (int a = amin; a <= amax; a++)
    for (int b = a; b <= amax; b++) { if (getenv("MSUM") && a + b != atoi(getenv("MSUM"))) continue;
      if (a + b < D + 1) continue;
      int Q[64], nQ = 0;
      for (int k = 0; k < nq; k++) if (qi[k] <= a && qj[k] <= b) Q[nQ++] = k;
      long c1 = 0, c2 = 0;
      for (int s = 0; s < P; s++) for (int t = 0; t < P; t++) sg[s][t] = 1;
      for (long G = 0; G < nR; G++) {
        long R = G ^ (G >> 1);
        if (G) { int k = __builtin_ctzl(G); for (int s = 0; s < P; s++) for (int t = 0; t < P; t++) if (mono[k][s][t]) sg[s][t] = -sg[s][t]; }
        int w = -1, ok = 1;
        for (int u = 0; u < nQ && ok; u++) {
          int i0 = qi[Q[u]], j0 = qj[Q[u]]; int acc = 0;
          for (int s = 0; s < P; s++) { int inner = 0; for (int t = 0; t < P; t++) inner += sg[s][t] * A[b][j0][t]; acc += A[a][i0][s] * inner; }
          int m3 = ((acc % 3) + 3) % 3;
          if (u == 0) { if (m3 == 0) ok = 0; w = m3; } else if (m3 != w) ok = 0;
        }
        if (ok) { c2++; if (w == 2) c1++;
          if (printed < 20) { printed++; printf("sol a=%d b=%d w=%d R=", a, b, w); for (int k = 0; k < nt; k++) if ((R >> k) & 1) printf("(%d,%d)", ti[k], tj[k]); printf("\n"); } }
      }
      tot1 += c1; tot2 += c2;
    }
  printf("D=%d r=%d a in [%d,%d], b in [a,%d]: TCA solutions=%ld  TCA' solutions=%ld\n", D, r, amin, amax, amax, tot1, tot2);
  return 0;
}
