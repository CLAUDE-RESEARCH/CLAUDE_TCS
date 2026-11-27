# nonclassical degree of phi(x) = |x|/p^k mod 1 on F_p, |x| in {0..p-1}
# degree = least d with D_{h1}...D_{h_{d+1}} phi == 0 for all h; values stored as integers mod p^k
import itertools
def degree(p, k):
    M = p ** k
    phi = [x % M for x in range(p)]           # |x|/p^k  ~  |x| (mod p^k)
    funcs = [phi]
    d = 0
    while True:
        new = []
        for f in funcs:
            for h in range(p):
                g = [(f[(x + h) % p] - f[x]) % M for x in range(p)]
                new.append(tuple(g))
        new = list(set(new))
        if all(all(v == 0 for v in g) for g in new):
            return d
        funcs = [list(g) for g in new]
        d += 1
for p in (2, 3):
    print(p, [degree(p, k) for k in range(1, 6)], 'expected', [1 + (p - 1) * (k - 1) for k in range(1, 6)])
