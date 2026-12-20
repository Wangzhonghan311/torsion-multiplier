#!/usr/bin/env python3
"""Standalone verifier. Python 3.9+, standard library, no input files.
    python3 -I -S verify.py [--rows FILE] [--relative FILE]
All counts are integers. The optional binary output has 11 bytes per cyclic
coordinate, little-endian, with bit 27*x0+9*x1+3*x2+x3 marking membership.
"""
from collections import Counter
from itertools import product
from math import gcd, isqrt
import argparse
import hashlib

p, Q, h, m, L = 79, 6241, 6242, 249680, 749040
v, k, lam, n = 20224080, 13312053, 8762364, 4549689
V = list(product(range(3), repeat=4))
vectors = ((1,1),(-1,1),(0,-1),(-1,0))
kernel = (1,1,0,1,2,-1,0,-1)   # 3 times the switching operator

def check(test, message):
    if not test:
        raise ValueError(message)

def prime(x):
    return x > 1 and all(x%j for j in range(2,isqrt(x)+1))

def params():
    check(prime(p) and (Q,h,m,L)==(p*p,Q+1,40*h,3*m), "field parameters")
    check(gcd(m,3)==1 and (Q-1)==52*120, "CRT/subgroup")
    check((v,k,lam,n)==(81*m,2133*Q,1404*Q,729*Q), "lift parameters")
    check(n==k-lam and 0<k<v and k*(k-1)==lam*(v-1), "design equations")
    check(n%p==0 and v%p!=0 and gcd(n,v)==81, "eligible prime")
    check(2133**2==729*Q, "base scale")

# In F_79[u]/(u^4-u-11), coefficients are in increasing degree.
one=(1,0,0,0)
def times_u(x):
    a,b,c,d=x
    return (11*d%p,(a+d)%p,b,c)

def mul(x,y):
    rows=[x]
    for _ in range(3):
        rows.append(times_u(rows[-1]))
    return tuple(sum(a*b for a,b in zip(t,y))%p for t in zip(*rows))

def power(e):
    z=one
    for b in bin(e)[2:]:
        z=mul(z,z)
        if b=='1':
            z=times_u(z)
    return z

def relative_set():
    total=Q*Q-1
    factors=(2,3,5,13,3121)
    check(total==2**6*3*5*13*3121==52*L and all(map(prime,factors)), "factorization")
    check(power(total)==one and all(power(total//r)!=one for r in factors), "generator")
    subgroup={power(L*i) for i in range(52)}
    check(len(subgroup)==52, "trace subgroup")
    # Tr(u^j) for 0<=j<=3. Tr is linear over the prime field.
    col=[tuple((a+b)%p for a,b in zip(power(j),power(j*Q))) for j in range(4)]
    mat=list(zip(*col))
    R=[]
    x=one
    for t in range(L):
        a,b,c,d=x
        tr=tuple((i*a+j*b+k0*c+l*d)%p for i,j,k0,l in mat)
        if tr in subgroup:
            R.append(t)
        x=times_u(x)
    return R

def check_relative(R):
    check(len(R)==len(set(R))==Q and all(type(i) is int and 0<=i<L for i in R), "R size")
    check(len({i%h for i in R})==Q, "R cosets")
    check({p*i%L for i in R}==set(R), "R Frobenius")
    # Python negative indices implement reduction modulo L here.
    counts=[0]*L
    for a in R:
        for b in R:
            counts[a-b]+=1
    check(counts[0]==Q and all(counts[j]==(52 if j%h else 0) for j in range(1,L)),
          "R difference profile")
    print("R differences", sorted(Counter(counts).items()), flush=True)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))%3

def directions():
    normal=[x for x in V if any(x) and next(a for a in x if a)==1]
    chosen=[(1,s*i%3,s*j%3,0) for s in (1,-1) for i,j in vectors]
    other=iter(x for x in normal if x not in chosen)
    rows=[chosen[t//5] if t%5==0 else next(other) for t in range(40)]
    check(len(normal)==len(set(rows))==40 and set(rows)==set(normal), "directions")
    return rows

def blocks():
    normal=directions()
    pivot=[next(i for i,a in enumerate(d) if a) for d in normal]
    base=[{x for x in V if (dot(x,d)==0)==(t==1)} for t,d in enumerate(normal)]
    B=base.copy()
    for i in range(8):
        row=set()
        for x in V:
            r=sum(kernel[j]*int(x in base[5*((i-j)%8)]) for j in range(8))
            check(r in (0,3), "nonbinary switch")
            if r: row.add(x)
        B[5*i]=row
    check(sum(len(a^b) for a,b in zip(B,base))==192, "switch distance")
    return B,pivot

def check_base(B,pivot):
    check(len(B)==len(pivot)==40 and all(row<=set(V) for row in B), "block domain")
    check([len(row) for row in B]==[54,27]+[54]*38, "sizes")
    # For every nontrivial character of V, check the active blocks have
    # a common translation direction on which that character is nontrivial.
    support=Counter()
    for f in V[1:]:
        used=[]
        for t,row in enumerate(B):
            a,b,c=(sum(dot(f,x)==j for x in row) for j in range(3))
            if a!=b or b!=c: used.append(t)
        support[len(used)]+=1
        shifts={pivot[t] for t in used}
        check(len(shifts)==1 and f[next(iter(shifts))]!=0, "incompatible shift")
    # Enumerate the entire base difference multiset, without its Fourier proof.
    idx={x:i for i,x in enumerate(V)}
    diff=[[40*idx[tuple((a-b)%3 for a,b in zip(x,y))] for y in V] for x in V]
    D0=[(idx[x],t) for t,row in enumerate(B) for x in row]
    c=[0]*3240
    for i,t in D0:
        sub=diff[i]
        for j,u in D0:
            c[sub[j]+(t-u)%40]+=1
    check(len(D0)==2133 and c==[2133]+[1404]*3239, "base correlation")
    print("Base differences", sorted(Counter(c).items()), "active block counts",
          sorted(support.items()), flush=True)

def lift(B,pivot,R):
    # All cyclic fibers of D, in increasing cyclic coordinate.
    fibers={}
    for t,row in enumerate(B):
        for sigma in range(3):
            mask=0
            for x in row:
                y=list(x)
                y[pivot[t]]=(y[pivot[t]]+sigma)%3
                mask |= 1 << (27*y[0]+9*y[1]+3*y[2]+y[3])
            check(bin(mask).count('1')==len(row), "shift collision")
            fibers[t,sigma]=mask
    D=[0]*m
    for r in R:
        for t in range(40):
            c=(r+h*t)%m
            check(D[c]==0, "fiber overlap")
            D[c]=fibers[t,r%3]
    return D

def reduce48(poly):
    # Phi_48(T) = T^16 - T^8 + 1.
    a=list(poly)+[0]*16
    for i in range(len(a)-1,15,-1):
        a[i-8]+=a[i]
        a[i-16]-=a[i]
    return a[:16]

def witness(D):
    w=(16,16,16,0,15)
    moduli=(3,3,3,3,m)
    check(len(w)==len(moduli) and all(a*b%48==0 for a,b in zip(w,moduli))
          and gcd(48,*w)==1, "character not of order 48")
    phases=[0]*48
    part={}
    for c,mask in enumerate(D):
        if mask not in part:
            part[mask]=Counter(sum(V[i][:3])%3 for i in range(81) if mask>>i&1)
        for a,b in part[mask].items():
            phases[(16*a+15*c)%48]+=b
    check(sum(phases)==k, "D cardinality")
    def corr(t):
        z=[0]*48
        for i,a in enumerate(phases):
            for j,b in enumerate(phases):
                z[(t*i-j)%48]+=a*b
        return reduce48(z)
    check(corr(1)==[n]+[0]*15, "witness norm")
    H=corr(p)
    target=[-7,0,-4,0,0,0,4,0,0,0,4,0,0,0,0,0]
    check([9*y for y in H]==[n*y for y in target] and any(x%n for x in H),
          "nonintegrality certificate")
    print("48-fiber counts", phases)
    print("chi(D) in the power basis",reduce48(phases))
    print("sigma_79(chi(D)) times conjugate(chi(D))",H)
    print("9 times the character quotient", target)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rows')
    parser.add_argument('--relative')
    args=parser.parse_args()
    params()
    R=relative_set()
    check_relative(R)
    B,pivot=blocks()
    check_base(B,pivot)
    # Lift certificate. For nonzero V-frequency the sum is the base sum
    # times one R-value nontrivial on the forbidden subgroup. With trivial
    # V-frequency the factor is common too. If the restricted C_40 frequency
    # is trivial, the nonprincipal R-value has squared modulus 1.
    high=Q
    low=Q-120*52
    check(729*high==2133**2*low==n and k*k==n+lam*v, "lifted norm")
    D=lift(B,pivot,R)
    check(len(D)==m and all(0<=row<2**81 for row in D), "D domain")
    raw=b''.join(row.to_bytes(11,'little') for row in D)
    print("D rows SHA256",hashlib.sha256(raw).hexdigest())
    print("Lifted differences (multiplicity, number of shifts)", [(lam,v-1),(k,1)])
    witness(D)
    if args.rows:
        with open(args.rows,'xb') as f: f.write(raw)
    if args.relative:
        with open(args.relative,'x',encoding='ascii') as f:
            f.write(''.join(str(t)+'\n' for t in R))
    print("PASS: binary difference set, p=79, infinite-order quotient.")

if __name__=='__main__':
    main()
