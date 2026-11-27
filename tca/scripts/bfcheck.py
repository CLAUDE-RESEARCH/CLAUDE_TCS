# brute-force Walsh check of a two-block solution: args a b r terms like "1,0 2,1"
import sys
from math import comb
from itertools import combinations
a,b,r=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); terms=[tuple(map(int,t.split(','))) for t in sys.argv[4:]]
m=a+b
def R(x):
    s=bin(x&((1<<a)-1)).count('1'); t=bin(x>>a).count('1')
    return sum(comb(s,i)*comb(t,j) for i,j in terms)&1
vals=[R(x) for x in range(1<<m)]
res=set()
for k in range(r+1):
    for al in combinations(range(m),k):
        am=sum(1<<i for i in al)
        W=sum((-1)**(vals[x]^(bin(x&am).count('1')&1)) for x in range(1<<m))
        res.add(W%3)
print("R(0)=",vals[0]," W mod 3 over B(0,r):",res)
