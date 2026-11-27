// Symmetric TCA2 check: for each I subset [1..D], Q = XOR_{i in I} C(|x|,i) mod 2. A TCA2 violation exists iff one exists at
// m = 3D+1 (setting variables to 1 keeps symmetry and the degree bounds), i.e. g(j) = 0 for 2D < j <= 3D and
// g(3D+1) == 2 f(3D+1) - 1 (mod 3), where g(j) is the j-th difference of f at 0 mod 3.
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
  int D0 = atoi(argv[1]), D1 = atoi(argv[2]); long CH = argc > 3 ? atol(argv[3]) : 0, NCH = argc > 4 ? atol(argv[4]) : 1;
  for (int D = D0; D <= D1; D++) {
    int M = 3 * D + 1; long viol = 0; long ex = -1;
    for (long mask = 1 + CH; mask < (1L << D); mask += NCH) {
      int row[128], f[128], g[128];
      for (int k = 0; k <= M; k++) { int v = 0; for (int i = 1; i <= D; i++) if (((mask >> (i - 1)) & 1) && ((k & i) == i)) v ^= 1; f[k] = v; row[k] = v; }
      g[0] = row[0];
      int ok = 1;
      for (int j = 1; j <= M && ok; j++) {
        for (int k = 0; k + j <= M; k++) { int d = row[k + 1] - row[k]; d %= 3; if (d < 0) d += 3; row[k] = d; }
        g[j] = row[0];
        if (j > 2 * D && j < M && g[j] != 0) ok = 0;
      }
      if (ok && g[M] == ((2 * f[M] - 1) % 3 + 3) % 3) { viol++; if (ex < 0) ex = mask; }
    }
    printf("D=%d chunk %ld/%ld: violations %ld\n", D, CH, NCH, viol);
    if (ex >= 0) printf("   I-mask=0x%lx\n", ex);
    fflush(stdout);
  }
  return 0;
}
