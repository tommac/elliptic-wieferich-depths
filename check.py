"""Exact checks for the frame law. Python >=3.9, standard library only."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, prod

def check(b, who):
    if not b:
        raise ValueError(who)

def prime(p):
    return p>=2 and all(p%k for k in range(2,isqrt(p)+1))

def v(n,p):
    check(n!=0, "valuation of zero")
    i=0
    while n%p==0:
        n//=p
        i+=1
    return i

def sq(n):
    return n>0 and n==isqrt(n)**2

def add(P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P
    a,b=Q
    if x==a and y==-b: return None
    t=(3*x*x-34**2)/(2*y) if x==a else (b-y)/(a-x)
    u=t*t-x-a
    return u,t*(x-u)-y

def mul(k,P):
    if k<0: return mul(-k,(P[0],-P[1]))
    if k==0: return None
    if k==1: return P
    return add(P if k%2 else None,mul(k//2,add(P,P)))

def depth(P,N,p):
    x,y=mul(N,P)
    check(y*y==x**3-34**2*x, "off curve")
    z=-x/y
    t=v(z.numerator,p)-v(z.denominator,p)
    check(t>0 and v(x.denominator,p)==2*t,"wrong depth")
    return t

def elliptic(B=3):
    P,Q=(F(-16),F(120)),(F(-2),F(48))
    # x and x+34, with the derivative value at the corresponding root.
    descent=[(-34,2*34**2),(-34**2,34),(-16,18),(-2,32)]
    for m in range(1,16):
        check(not all(sq(prod(d[i] for j,d in enumerate(descent) if m>>j&1))
                      for i in (0,1)), "descent")
    primes=[p for p in range(3,2*B*B+1) if prime(p) and 34%p]
    orders={p:1+sum((y*y-x**3+34**2*x)%p==0
               for x,y in product(range(p),repeat=2)) for p in primes}
    depths={}
    for u in product(range(-B,B+1),repeat=2):
        a,b=u
        if (a,b)==(0,0): continue
        R=add(mul(a,P),mul(b,Q))
        depths[u]={p:depth(R,N,p) for p,N in orders.items()}
    base={p:min(depths[(1,0)][p],depths[(0,1)][p]) for p in primes}
    hist=Counter()
    for u,w in product(depths,repeat=2):
        det=abs(u[0]*w[1]-u[1]*w[0])
        if not det: continue
        D=prod(p**(min(depths[u][p],depths[w][p])-base[p]) for p in primes)
        check(det%D==0,"index bound")
        hist[D]+=1
    print("Group orders",orders,"baseline",base)
    print("All ordered independent pairs",sum(hist.values()),"histogram",sorted(hist.items()))
    print("Formal depths",len(depths)*len(primes))
    return hist

def kernels():
    # All primitive linear rows over Z/nZ, including composite moduli.
    tests=0
    for B in range(1,5):
        points=list(product(range(-B,B+1),repeat=2))
        for n in range(1,2*B**2+6):
            for a,b in product(range(n),repeat=2):
                if gcd(n,a,b)!=1: continue
                S=[(x,y) for x,y in points if (x*a+y*b)%n==0]
                pairs=0
                for (x,y),(z,w) in product(S,repeat=2):
                    det=x*w-y*z
                    if det==0: continue
                    pairs+=1
                    check(det%n==0,"determinant")
                if pairs:
                    check(n*len(S)<=(6*B+1)**2,"box count")
                    check(n**2*pairs<=(6*B+1)**4,"frame count")
                tests+=1
    print("Primitive rows and boxes",tests)

if __name__=="__main__":
    hist=elliptic()
    kernels()
    print("PASS")

