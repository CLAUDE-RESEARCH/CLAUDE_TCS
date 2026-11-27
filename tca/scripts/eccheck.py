"""Check the edge-cover formulation of s(D, E).

Claim: AND_m = q xor h with deg_2(q) <= D, deg_3(h) <= E  <=>  the hypergraph H of
monomials of q*(y) = q(1 - y) (complemented so that q*(0) = 0) satisfies
ec(H[T]) == -(-1)^{|T|} (mod 3) for every T with |T| > E.

Also checks the period lemma: if q(x xor v) = q(x) for some v != 0 then deg_3(q xor AND) >= m - 1.
"""
import itertools, random, sys
from math import comb

def anf2(vals, m):
    a = list(vals)
    for i in range(m):
        for x in range(1 << m):
            if x >> i & 1:
                a[x] ^= a[x ^ (1 << i)]
    return a

def mob3(vals, m):
    a = [v % 3 for v in vals]
    for i in range(m):
        for x in range(1 << m):
            if x >> i & 1:
                a[x] = (a[x] - a[x ^ (1 << i)]) % 3
    return a

def deg3(vals, m):
    c = mob3(vals, m)
    return max([bin(x).count('1') for x in range(1 << m) if c[x]], default=0)

def ec(edges, T):
    # number of subfamilies of edges inside T whose union is exactly T
    inside = [e for e in edges if e & ~T == 0]
    # inclusion-exclusion over uncovered vertices: sum_{S subset T} (-1)^{|T \ S|} 2^{#edges inside S}
    tot = 0
    S = T
    while True:
        k = sum(1 for e in inside if e & ~S == 0)
        tot += (-1) ** (bin(T).count('1') - bin(S).count('1')) * (1 << k)
        if S == 0:
            break
        S = (S - 1) & T
    return tot

def check_random(trials=3000, mmax=6):
    bad = 0
    for _ in range(trials):
        m = random.randint(1, mmax)
        N = 1 << m
        full = N - 1
        q = [random.randint(0, 1) for _ in range(N)]
        h = [q[x] ^ (1 if x == full else 0) for x in range(N)]
        d3 = deg3(h, m)
        # 0-anchored version
        qs = [q[full ^ y] for y in range(N)]
        if qs[0] == 1:
            qs = [1 - v for v in qs]
        a = anf2(qs, m)
        edges = [y for y in range(1, N) if a[y]]
        # smallest E for which the hypergraph condition holds for all |T| > E
        Emin = 0
        for T in range(1, N):
            t = bin(T).count('1')
            if (ec(edges, T) + (-1) ** t) % 3 != 0:
                Emin = max(Emin, t)
        if Emin != d3:
            bad += 1
            print('MISMATCH', m, q, d3, Emin)
            if bad > 5:
                return False
    return bad == 0

def check_period(trials=2000, mmax=7):
    for _ in range(trials):
        m = random.randint(2, mmax)
        N = 1 << m
        v = random.randint(1, N - 1)
        # random q with period v: choose values on coset representatives
        q = [None] * N
        for x in range(N):
            if q[x] is None:
                b = random.randint(0, 1)
                q[x] = b
                q[x ^ v] = b
        h = [q[x] ^ (1 if x == N - 1 else 0) for x in range(N)]
        if deg3(h, m) < m - 1:
            print('PERIOD COUNTEREXAMPLE', m, v, q)
            return False
    return True

def check_sym_counterexample():
    # Q = xor_{i in I} e_i on m = 54 variables: deg_2 = 12, deg_3(Q xor AND) = 41
    I = [2, 3, 4, 6, 7, 9, 11, 12]
    m = 54
    f = [sum(comb(w, i) for i in I) % 2 for w in range(m + 1)]   # Q as a function of the weight
    g = [f[m - w] for w in range(m + 1)]                          # q*(y) = Q(1 - y)
    if g[0] == 1:
        g = [1 - v for v in g]
    # ANF of a symmetric function: a_j = xor_{w <= j} C(j, w) g(w)
    a = [sum(comb(j, w) * g[w] for w in range(j + 1)) % 2 for j in range(m + 1)]
    J = [j for j in range(1, m + 1) if a[j]]
    assert max(J) <= 12, J
    def e(s):
        return sum(comb(s, j) for j in J)
    ok = []
    for t in range(m + 1):
        val = sum((-1) ** (t - s) * (comb(t, s) % 3) * (-1) ** (e(s) % 2) for s in range(t + 1)) % 3
        ok.append((val + (-1) ** t) % 3 == 0)
    first_bad_from_top = max([t for t in range(m + 1) if not ok[t]], default=-1)
    return J, first_bad_from_top

if __name__ == '__main__':
    random.seed(1)
    print('random equivalence check:', check_random())
    print('period lemma check:', check_period())
    J, t = check_sym_counterexample()
    print('D=12 example: edge sizes', J, ' largest |T| violating the condition:', t, '(expect 41)')
