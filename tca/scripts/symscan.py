# Symmetric TCA / TCA' scan: Q = XOR_{i in I} C(|x|,i) mod 2, I subset [1..D].
# g(j) = F3 coefficient of a j-set = j-th forward difference of f at 0 (mod 3).
# Counterexample at m: g(j)=0 for m-D<=j<=m-1, g(m)!=0 (TCA'), and g(m)==2f(m)-1 (TCA).
import sys
from math import comb
D0, D1, N = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
for D in range(D0, D1 + 1):
    t1 = t2 = 0; ex = None
    for mask in range(1, 1 << D):
        I = [i + 1 for i in range(D) if (mask >> i) & 1]
        f = [sum(comb(k, i) & 1 for i in I) & 1 for k in range(N + 1)]
        row = [v % 3 for v in f]; g = [row[0]]
        for j in range(1, N + 1):
            row = [(row[k + 1] - row[k]) % 3 for k in range(len(row) - 1)]; g.append(row[0])
        for m in range(D + 1, N + 1):
            if g[m] and all(g[j] == 0 for j in range(m - D, m)):
                t2 += 1
                if g[m] == (2 * f[m] - 1) % 3: t1 += 1; ex = ex or (I, m)
    print(f"D={D} m<={N}: symmetric TCA solutions={t1}, TCA' solutions={t2}, example={ex}", flush=True)
