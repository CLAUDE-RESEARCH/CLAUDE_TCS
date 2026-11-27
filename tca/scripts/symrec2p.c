// Symmetric TCA scan via the recurrence ((1+z)^P - 1)/z for g(j), j >= 1 (P = 2^u > D), over one full period 3^t - 1.
// Reports: TCA counterexamples (with sign), sign-free ones, longest zero-run of g (j >= 1) among nonzero g, and the I attaining it.
#include <stdio.h>
#include <stdlib.h>
static int binom3(long n, long k) { // C(n,k) mod 3 by Lucas
  int r = 1; while (n || k) { int a = n % 3, b = k % 3; if (b > a) return 0; int c = (a == 2 && b == 1) ? 2 : 1; r = (r * c) % 3; n /= 3; k /= 3; } return r; }
int main(int argc, char **argv) {
  int D0 = atoi(argv[1]), D1 = atoi(argv[2]); long CH = argc > 3 ? atol(argv[3]) : 0, NCH = argc > 4 ? atol(argv[4]) : 1;
  for (int D = D0; D <= D1; D++) {
    int P = 1; while (P <= D) P *= 2;
    int t = 1; { long x = 3 % P; while (x != 1) { x = (x * 3) % P; t++; } }
    long per = 1; for (int i = 0; i < t; i++) per *= 3; per -= 1;
    long L = per + D + 2 + P;
    int *g = malloc(sizeof(int) * (L + 1)); int cP[64]; for (int i = 0; i <= P; i++) cP[i] = binom3(P, i);
    long tca = 0, tca2 = 0; int worst = -1; long worstMask = 0; int violMax = -1000; long vMask = 0, vM = 0; int vE = 0, vMaxI = 0;
    for (long mask = 1 + CH; mask < (1L << D); mask += NCH) {
      int f[64]; for (int k = 0; k < P; k++) { int v = 0; for (int i = 1; i <= D; i++) if ((mask >> (i - 1)) & 1) v ^= ((k & i) == i); f[k] = v; }
      // g(j) for j = 1..P-1 by binomial transform
      for (int j = 1; j < P; j++) { int s = 0; for (int k = 0; k <= j; k++) { int c = binom3(j, k); if ((j - k) & 1) c = (3 - c) % 3; s += c * f[k]; } g[j] = s % 3; }
      for (long j = P; j <= L; j++) { int s = 0; for (int i = 1; i < P; i++) s += cP[i] * g[j - P + i]; g[j] = (3 - s % 3) % 3; } // sum_{i=1}^{P} C(P,i) g(j-P+i) = 0, C(P,P)=1
      int nz = 0; for (long j = 1; j <= L; j++) if (g[j]) { nz = 1; break; }
      if (!nz) continue;
      int run = 0, best = 0; for (long j = 1; j <= L; j++) { run = g[j] ? 0 : run + 1; if (run > best) best = run; }
      if (best > worst) { worst = best; worstMask = mask; }
      for (long m = D + 1; m <= per + D + 1; m++) {
        if (!g[m]) continue; int ok = 1; for (long j = m - D; j < m; j++) if (g[j]) { ok = 0; break; }
        if (ok) { tca2++; int fm = f[m % P]; if (g[m] == ((2 * fm - 1) % 3 + 3) % 3) { tca++;
            long j = m - 1; while (j >= 1 && g[j] == 0) j--; int E = (int)j; int maxI = 0; for (int i = 1; i <= D; i++) if ((mask >> (i - 1)) & 1) maxI = i;
            int v = (int)(m - maxI - E); if (v > violMax) { violMax = v; vMask = mask; vM = m; vE = E; vMaxI = maxI; } } }
      }
    }
    printf("D=%d: TCA counterexamples=%ld; best excess m-(maxI+E)=%d at I-mask=0x%lx m=%ld maxI=%d E=%d\n", D, tca, violMax, vMask, vM, vMaxI, vE);
    fflush(stdout); free(g);
  }
  return 0;
}
