# For symmetric Q of F2-degree <= D: f(k) = XOR_{i in I} C(k,i) mod 2  (I subset of [1..D]).
# g(j) = sum_k (-1)^{j-k} C(j,k) f(k)  mod 3  is the F3 coefficient of any j-set in Q.
# Claim to test: the sequence (g(j))_{j>=1} has F3-linear complexity L_eff <= D.
# If true, D consecutive zeros of g force g = 0 for all j >= 1, so symmetric TCA' holds for every D.
import sys
from math import comb

def bm(s):  # Berlekamp-Massey over F3; returns linear complexity
    C = [1]; B = [1]; L = 0; m = 1; b = 1
    for n in range(len(s)):
        d = s[n]
        for i in range(1, L + 1):
            d = (d + C[i] * s[n - i]) % 3
        if d == 0:
            m += 1; continue
        coef = (d * pow(b, -1, 3)) % 3
        T = C[:]
        C = C + [0] * (len(B) + m - len(C))
        for i in range(len(B)):
            C[i + m] = (C[i + m] - coef * B[i]) % 3
        if 2 * L <= n:
            L = n + 1 - L; B = T; b = d; m = 1
        else:
            m += 1
    return L

Dmax = int(sys.argv[1])
for D in range(1, Dmax + 1):
    P = 1
    while P <= D: P *= 2
    N = 6 * P + 12
    worst = 0; arg = None
    for mask in range(1, 1 << D):
        I = [i + 1 for i in range(D) if (mask >> i) & 1]
        f = [sum(comb(k, i) & 1 for i in I) & 1 for k in range(N + 1)]
        g = [sum((-1) ** (j - k) * comb(j, k) * f[k] for k in range(j + 1)) % 3 for j in range(1, N + 1)]
        L = bm(g)
        if L > worst: worst, arg = L, I
    print(f"D={D}  P={P}  max L_eff={worst}  {'OK' if worst <= D else 'EXCEEDS D'}  argmax I={arg}", flush=True)
