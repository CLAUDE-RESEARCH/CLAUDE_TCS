import random, sys
sys.path.insert(0, '.')
from eccheck import anf2, mob3, deg3, ec
random.seed(7)
# 1) identity: for q* with q*(0)=0, F3-Mobius coefficient at T != 0 equals ec(H[T]) mod 3
bad = 0
for trial in range(400):
    m = random.randint(1, 7); N = 1 << m
    qs = [0] + [random.randint(0, 1) for _ in range(N - 1)]
    a = anf2(qs, m); edges = [y for y in range(1, N) if a[y]]
    c = mob3(qs, m)
    for T in range(1, N):
        if (ec(edges, T) - c[T]) % 3:
            bad += 1
print('identity mismatches:', bad)
# 2) exhaustive m <= 4: smallest E from the hypergraph condition equals deg_3(q xor AND)
from collections import Counter
for m in range(1, 5):
    N = 1 << m; full = N - 1; cnt = Counter(); bad = 0
    for code in range(1 << N):
        q = [(code >> x) & 1 for x in range(N)]
        h = [q[x] ^ (x == full) for x in range(N)]
        d3 = deg3(h, m)
        qs = [q[full ^ y] for y in range(N)]
        if qs[0]: qs = [1 - v for v in qs]
        a = anf2(qs, m); edges = [y for y in range(1, N) if a[y]]
        Emin = max([bin(T).count('1') for T in range(1, N) if (ec(edges, T) + (-1) ** bin(T).count('1')) % 3], default=0)
        cnt[d3] += 1
        bad += (Emin != d3)
    print('m =', m, 'mismatches:', bad, ' distribution of deg_3(q xor AND):', dict(sorted(cnt.items())))
