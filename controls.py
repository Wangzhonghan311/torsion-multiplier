#!/usr/bin/env python3
"""Feng–Kang–Kölsch–Schmidt–Xiang v2, §2, Rem. 6.5 and 7.8.
Standalone Python 3.10+. Integer operations only, even under python -O.
Use --data to print the full inputs, scaled U and the nonintegrality witnesses.
"""
from collections import Counter
from functools import cache
from itertools import product
from math import gcd, isqrt, lcm, prod
import sys
import json

def require(ok, why):
    if not ok:
        raise ValueError(why)

def valid_group(M):
    require(type(M) is tuple and M and all(type(m) is int and m >= 2 for m in M), 'group')
    return prod(M)

def group(M):
    valid_group(M)
    return product(*(range(m) for m in M))

def validate(M, a, binary=False):
    valid_group(M)
    for g, c in a.items():
        require(type(g) is tuple and len(g) == len(M) and
                all(type(x) is int and 0 <= x < m for x, m in zip(g, M)), 'element')
        require(type(c) is int and (not binary or c in (0, 1)), 'coefficient')

def eligible(M, n, p):
    v = valid_group(M)
    require(type(n) is int and n > 0 and type(p) is int and p >= 2
            and all(p % i for i in range(2, isqrt(p)+1))
            and n % p == 0 and v % p != 0, 'ineligible prime')

def conv(M, a, b, u=1, w=1):
    # a^(u) b^(w), sparse integer group ring
    C = Counter()
    for g, x in a.items():
        for h, y in b.items():
            C[tuple((u*i+w*j) % m for i,j,m in zip(g,h,M))] += x*y
    return Counter({g:c for g,c in C.items() if c})

def correlation(M, a, n, lam, binary):
    validate(M, a, binary)
    k = sum(a.values())
    v = prod(M)
    require(type(n) is int and n>0 and type(lam) is int and k>0
            and k*k == n+v*lam, 'augmentation')
    if binary:
        require(k<v and n+lam==k and k*(k-1)==(v-1)*lam, 'parameters')
    dd = conv(M, a, a, 1, -1)
    require(all(dd[g]==lam+n*(not any(g)) for g in group(M)), 'correlation')
    return k

def numerator(M, a, p, n, lam):
    eligible(M,n,p)
    I=conv(M,a,a,p,-1)
    C=Counter({g:I[g]-lam for g in group(M) if I[g]!=lam})
    require(sum(C.values())==n and sum(x*x for x in C.values())==n*n, 'unit moments')
    require(conv(M,C,a)==Counter({tuple(p*i%m for i,m in zip(g,M)):n*x
                                   for g,x in a.items()}), 'C a = n a^(p)')
    return I,C

def order_of_character(M,w,d):
    valid_group(M)
    require(type(d) is int and d>=1 and type(w) is tuple and len(M)==len(w)
            and all(type(x) is int and (x*m)%d==0 for x,m in zip(w,M)), 'character')
    e=d//gcd(d,*w)
    require(e==d, 'wrong exact order')
    return e

def characters(M):
    for a in group(M):
        d=lcm(*(m//gcd(j,m) for j,m in zip(a,M)))
        w=tuple(j*d//m for j,m in zip(a,M))
        yield w, order_of_character(M,w,d)

@cache
def phi(d):
    # Divide T^d-1 by all the proper cyclotomic factors.
    P=[-1]+[0]*(d-1)+[1]
    for a in range(1,d):
        if d%a: continue
        F=phi(a)
        Q=[0]*(len(P)-len(F)+1)
        for i in reversed(range(len(Q))):
            Q[i]=P[i+len(F)-1]
            for j,y in enumerate(F):
                P[i+j]-=Q[i]*y
        require(not any(P),'cyclotomic division')
        P=Q
    return tuple(P)

def rem(P,d):
    C=list(P)
    F=phi(d)
    for i in reversed(range(len(C)-len(F)+1)):
        k=C[i+len(F)-1]
        if k:
            for j,x in enumerate(F):
                C[i+j]-=k*x
    return (C+[0]*len(F))[:len(F)-1]

def mul(A,B,d):
    P=[0]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        if x:
            for j,y in enumerate(B):
                P[i+j]+=x*y
    return rem(P,d)

def spectral(M,a,n,p,w,d):
    eligible(M,n,p)
    order_of_character(M,w,d)
    if d==1: # ratio is 1 regardless of k; the squared modulus is k^2 here.
        require(sum(a.values())!=0, 'zero augmentation')
        return [1],1
    s=[0]*d
    for g,c in a.items():
        s[sum(x*y for x,y in zip(w,g))%d]+=c
    def ev(t):
        r=[0]*d
        for i,x in enumerate(s):
            r[(i*t)%d]+=x
        return rem(r,d)
    X,barX=ev(1),ev(-1)
    require(mul(X,barX,d)==[n]+[0]*(len(X)-1), 'character norm')
    return mul(ev(p),barX,d),n

def all_ratios(M,a,n,p):
    # Coefficients of sigma_p(X) conjugate(X) in the power basis.
    ok,bad=Counter(),Counter()
    first={}
    for w,d in characters(M):
        R,den=spectral(M,a,n,p,w,d)
        j=next((j for j,c in enumerate(R) if c%den),None)
        if j is None:
            ok[d]+=1
        else:
            bad[d]+=1
            first.setdefault(d,dict(weights=w,exponent=j,coefficient=R[j],denominator=den))
    require(sum(ok.values())+sum(bad.values())==prod(M) and ok[1]==1, 'coverage')
    return dict(integral=dict(ok), nonintegral=dict(bad), witness=first)

def positive():
    M=(3,3,85)
    L={(a*2**i)%255 for a in (7,111) for i in range(8)}
    require(len(L)==16 and len({j%17 for j in L})==16,'trace support')
    lines=((0,1),(1,0),(1,1),(1,2))
    D=Counter((x,y,(j+17*t)%85) for t,(a,b) in enumerate(lines) for j in L
              for x,y in product(range(3), repeat=2) if (a*x+b*y-j)%3==0)
    require(correlation(M,D,144,48,True)==192, 'number of points')
    I,C=numerator(M,D,2,144,48)
    hist=Counter(I[g] for g in group(M))
    require(set(hist)=={32,48,64,80} and max(hist)<192,'intersection/translate')
    require({C[g] for g in group(M)}=={-16,0,16,32},'9U coefficients')
    T=Counter({g:x//16 for g,x in C.items()})
    P=Counter({(0,0,0):1})
    for j in range(1,6):
        P=conv(M,P,T)
        require((P=={(0,0,0):9**j})==(j==5), 'order')
    # Independent inversion of the idempotents in Remark 6.5.
    formula=Counter()
    for x,y in product(range(3),repeat=2):
        formula[x,y,68]=1
        for t,(a,b) in enumerate(lines):
            formula[x,y,17*t]=3*int((a*x+b*y)%3==0)-1
    require(T==formula, 'fixed normalization')
    checks=all_ratios(M,D,144,2)
    require(not checks['nonintegral'], 'positive control')
    res=dict(group=M,k=192,n=144,lam=48,p=2,intersection_counts=dict(hist),
             classical=False, order_U=5, **checks)
    if '--data' in sys.argv:
        res.update(D=sorted(D),nine_U=sorted(T.items()))
    return res

def negative():
    M=(7,13)
    A=Counter({(i,0):1 if i else -1 for i in (0,1,2,4)})
    B=Counter({(0,j):1 if j in (1,3,9,4,10,12) else -1
               for j in (1,3,9,4,10,12,7,8,11)})
    F=conv(M,A,B)
    for T,z in ((A,4),(B,9),(F,36)):
        require(conv(M,T,T,1,-1)=={(0,0):z}, 'weighing matrix')
    X=Counter({g:F[g]+1 for g in group(M)})
    require(correlation(M,X,36,103,False)==97 and set(X.values())=={0,1,2}, 'input')
    out=dict(group=M,augmentation=97,n=36,lam=103,histogram=dict(Counter(X.values())))
    for p in (2,3):
        _,C=numerator(M,X,p,36,103)
        r=all_ratios(M,X,36,p)
        require(91 in r['nonintegral'] and any(c%36 for c in C.values()), 'negative control')
        out[str(p)]=r
    if '--data' in sys.argv:
        out['X']=sorted(X.items())
    return out

def malformed_tests():
    M=(7,13)
    for f,args in [(order_of_character,(M,(1,1),91)),
                   (order_of_character,(M,(0,7),91)),
                   (order_of_character,(M,(13,),91)),
                   (eligible,(M,36,6)),(eligible,(M,36,5)),(eligible,(M,7,7)),
                   (correlation,((7,),Counter({(0,):2}),4,0,True)),
                   (correlation,((7,),Counter([(0,),(1,),(2,)]),2,1,True)),
                   (correlation,((7,),Counter([(1,),(2,),(7,)]),2,1,True))]:
        try: f(*args)
        except ValueError: continue
        raise ArithmeticError('invalid input accepted')
    require(order_of_character(M,(13,7),91)==91, 'primitive')
    require(order_of_character(M,(0,0),1)==1,'principal')

if __name__ == '__main__':
    malformed_tests()
    print(json.dumps(dict(positive=positive(),negative=negative()),indent=2))
