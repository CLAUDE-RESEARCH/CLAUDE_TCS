// Symmetric TCA scan in C: Q = XOR_{i in I} C(|x|,i) mod 2, I subset [1..D]; g(j) = j-th difference of f at 0 mod 3.
// Counterexample at m (D+1 <= m <= N): g(m-D..m-1) = 0, g(m) != 0 (TCA'), and g(m) == 2 f(m) - 1 mod 3 (TCA).
// Also reports the longest zero-run of g(j), j >= 1, over nonzero sequences, and whether e_D attains it.
#include <stdio.h>
#include <stdlib.h>
#define N 200
int main(int argc, char **argv) {
  int D0 = atoi(argv[1]), D1 = atoi(argv[2]);
  for (int D = D0; D <= D1; D++) {
    long tca = 0, tca2 = 0; int worst = -1, worstIsED = 0;
    for (long mask = 1; mask < (1L << D); mask++) {
      int f[N + 1], row[N + 1], g[N + 1];
      for (int k = 0; k <= N; k++) { int v = 0; for (int i = 1; i <= D; i++) if ((mask >> (i - 1)) & 1) v ^= ((k & i) == i); f[k] = v; row[k] = v; }
      g[0] = row[0];
      for (int j = 1; j <= N; j++) { for (int k = 0; k + j <= N; k++) row[k] = ((row[k + 1] - row[k]) % 3 + 3) % 3; g[j] = row[0]; }
      int nz = 0; for (int j = 1; j <= N; j++) if (g[j]) nz = 1;
      if (nz) { int run = 0, best = 0; for (int j = 1; j <= N; j++) { run = g[j] ? 0 : run + 1; if (run > best) best = run; }
        if (best > worst) { worst = best; worstIsED = (mask == (1L << (D - 1))); } else if (best == worst && mask == (1L << (D - 1))) worstIsED = 1; }
      for (int m = D + 1; m <= N; m++) {
        int ok = g[m] != 0; for (int j = m - D; j < m && ok; j++) if (g[j]) ok = 0;
        if (ok) { tca2++; if (g[m] == ((2 * f[m] - 1) % 3 + 3) % 3) tca++; }
      }
    }
    printf("D=%d: TCA counterexamples=%ld, sign-free=%ld, longest zero-run=%d (e_D attains: %s)\n", D, tca, tca2, worst, worstIsED ? "yes" : "no");
    fflush(stdout);
  }
  return 0;
}
