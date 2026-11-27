# Exact verification of symmetric TCA violations: binomials mod 3 by Lucas, mod 2 by bit test.
import sys
def c3(n,k):
    r=1
    while n or k:
        a,b=n%3,k%3
        if b>a: return 0
        r=r*(2 if (a==2 and b==1) else 1)%3; n//=3; k//=3
    return r
def run(I, D, Nmax):
    f=lambda k: sum(1 for i in I if (k & i)==i) & 1
    g=lambda j: sum(((-1)**(j-k))*c3(j,k)*f(k) for k in range(j+1)) % 3
    G=[g(j) for j in range(Nmax+1)]
    best=None
    for m in range(D+1, Nmax+1):
        if G[m]==0: continue
        L=0
        while m-1-L >= 1 and G[m-1-L]==0: L+=1
        if L >= D and G[m]==(2*f(m)-1)%3:
            E=m-L-1; best=(m,E,L)
            break
    return best, f, G
for I,D in [([1,5,7,11,12,13,14,15,16,17],17), ([3,4,5,7,19],19)]:
    best,f,G=run(I,D,1500)
    if not best: print(I,"no violation with m <= 1500"); continue
    m,E,L=best
    # exact check of the F3 coefficients of h = q xor AND_m at j = E+1 .. m (h differs from q only at weight m)
    eta=lambda k: f(k) if k<m else 1-f(k)
    coef=lambda j: sum(((-1)**(j-k))*c3(j,k)*eta(k) for k in range(j+1)) % 3
    zero=all(coef(j)==0 for j in range(E+1,m+1)); top=coef(E)
    print(f"I={I}: m={m}, deg_F2(q)={max(I)}, deg_F3(q xor AND_m) <= {E} (coefficients j=E+1..m all 0: {zero}; coefficient at E = {top}); D+E={max(I)+E} < m by {m-max(I)-E}")
