# Sharpness of TCA for D = 2 at even m = 2t: q = alternating quadratic (no linear/diagonal terms), bent,
# Arf(q) = t+1 mod 2; R' = dual of q; Q(x) = R'(x xor 1) + sum x_i. Check deg_2 Q <= 2 and deg_3(Q xor AND_m) = m - 2.
import sys, itertools
def walsh(f, m):
    W=list(f); W=[1-2*v for v in W]; h=1
    while h < (1<<m):
        for i in range(0,1<<m,2*h):
            for j in range(i,i+h): W[j],W[j+h]=W[j]+W[j+h],W[j]-W[j+h]
        h*=2
    return W
def mobius(vals, m, p):
    c=list(vals)
    for i in range(m):
        for x in range(1<<m):
            if x>>i & 1: c[x]=(c[x]-c[x^(1<<i)])%p
    return c
def deg(vals,m,p):
    c=mobius(vals,m,p); return max([bin(x).count('1') for x in range(1<<m) if c[x]%p] or [-1])
def quad(pairs, m):
    return [sum((x>>i&1)*(x>>j&1) for i,j in pairs)&1 for x in range(1<<m)]
# block K on 4 variables: search alternating quadratics with Arf 1 (W(0) = -4), bent
K=None
P4=[(i,j) for i in range(4) for j in range(i+1,4)]
for mask in range(1<<6):
    pr=[P4[b] for b in range(6) if mask>>b&1]
    W=walsh(quad(pr,4),4)
    if all(abs(w)==4 for w in W) and W[0]==-4: K=pr; break
print("K (4 vars, Arf 1, no diagonal terms):", K)
for t in range(1,6):
    m=2*t
    pairs=[]
    if t%2==1: pairs=[(2*i,2*i+1) for i in range(t)]                     # Arf 0 = t+1 mod 2
    else: pairs=list(K)+[(2*i,2*i+1) for i in range(2,t)]                # Arf 1 = t+1 mod 2
    q=quad(pairs,m); W=walsh(q,m)
    assert all(abs(w)==2**t for w in W)
    Rd=[0 if w>0 else 1 for w in W]                                       # dual R'
    Q=[(Rd[x^((1<<m)-1)] + bin(x).count('1'))&1 for x in range(1<<m)]
    h=[Q[x]^(1 if x==(1<<m)-1 else 0) for x in range(1<<m)]
    print(f"m={m}: deg2(Q)={deg(Q,m,2)}  deg3(Q xor AND)={deg(h,m,3)}  (target m-2={m-2})")
