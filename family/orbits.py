"""Exact orbit enumeration for unions of disjoint punctured affine planes."""
from itertools import product, combinations
from collections import Counter, defaultdict

def vec(n):
    return list(product(range(3), repeat=n))
def unit(x):
    c=next(a for a in x if a)
    return tuple((c*a)%3 for a in x)
V=vec(4)
P=[x for x in V[1:] if unit(x)==x]
idx={x:i for i,x in enumerate(P)}
def combine(x,y,a=1):
    return tuple((u+a*v)%3 for u,v in zip(x,y))
def mask(S):
    return sum(1<<i for i in set(S))
def members(S):
    while S:
        bit=S & -S
        yield bit.bit_length()-1
        S^=bit
def line(i,j):
    return mask([i,j]+[idx[unit(combine(P[i],P[j],a))] for a in (1,2)])
L=sorted({line(i,j) for i,j in combinations(range(40),2)})
H=[mask(i for i,x in enumerate(P) if sum(a*b for a,b in zip(x,f))%3==0) for f in P]
def patches():
    for plane in H:
        for horizon in L:
            if horizon & plane==horizon:
                for hole in members(plane ^ horizon):
                    yield plane ^ horizon ^ (1<<hole),(plane,horizon,hole)
A=dict(patches())
def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def profiles(S):
    sizes={s:(s&S).bit_count() for s in L+H}
    return [((S>>i)&1,tuple(sorted(sizes[s] for s in L if s>>i&1)),
             tuple(sorted(sizes[s] for s in H if s>>i&1))) for i in range(40)]

NEG=[tuple(-a%3 for a in x) for x in V]
def code(x):
    a,b,c,d=x
    return 27*a+9*b+3*c+d
add=[[code(combine(x,y)) for y in V] for x in V]
neg=[code(z) for z in NEG]
pt=[idx[unit(x)] if any(x) else -1 for x in V]
raw=[code(x) for x in P]

def transport(src,dst):
    """Find a linear map via a basis, pruning only on necessary invariants."""
    count=Counter(src)
    order=sorted(range(40),key=lambda i:count[src[i]])
    rows=[0]
    steps=[]
    for i in order:
        b=raw[i]
        if b in rows:
            continue
        cols=[raw[j] for j in range(40) if dst[j]==src[i]]
        x1=[add[b][j] for j in rows]
        steps.append((cols,[src[pt[z]] for z in x1]))
        rows+=x1+[add[neg[b]][j] for j in rows]
    require(len(steps)==4,'basis')
    def search(d,images):
        if d==4:
            return dict(zip(rows,images))
        cols,desired=steps[d]
        for a in cols:
            if a in images:
                continue
            for c in ([a] if not d else [a,neg[a]]):
                nxt=[add[c][j] for j in images]
                if all(dst[pt[z]]==p for z,p in zip(nxt,desired)):
                    result=search(d+1,images+nxt+[add[neg[c]][j] for j in images])
                    if result:
                        return result
        return None
    return search(0,[0])

def confirm(T,S,U):
    require(T and len(set(T.values()))==81,'invertibility')
    cols=[T[i] for i in (27,9,3,1)]
    for i,x in enumerate(V):
        y=0
        for a,c in zip(x,cols):
            y=add[y][(0,c,neg[c])[a]]
        require(T[i]==y,'linearity')
    require(mask(pt[T[raw[j]]] for j in members(S))==U,'transport')

def enumerate_orbits():
    require((len(P),len(L),len(H),len(A))==(40,130,40,4680),'geometry')
    require(all(p.bit_count()==8 for p in A),'patch size')
    # Transitivity on one patch follows by extending a flag basis.
    reps=[(next(iter(A)),)]
    stages=[reps]
    for r in range(2,5):
        by_type={}
        counts=Counter()
        for t in reps:
            s=sum(t)
            for a in A:
                if s&a:
                    continue
                u=s|a
                prof=profiles(u)
                key=tuple(sorted(prof))
                if key not in by_type:
                    by_type[key]=(t+(a,),prof)
                else:
                    tr,ref=by_type[key]
                    confirm(transport(prof,ref),u,sum(tr))
                counts[key]+=1
        reps=[tr for tr,_ in by_type.values()]
        print('size, extensions, profiles, transports:',r,sum(counts.values()),len(reps),sum(counts.values())-len(reps))
        stages.append(reps)
    require([len(x) for x in stages]==[1,4,17,12],'orbit totals')
    return [r for layer in stages for r in layer]

def certificate():
    return ''.join(' '.join('%010x'%a for a in r)+'\n' for r in enumerate_orbits())

if __name__=='__main__':
    import sys
    from pathlib import Path
    data=certificate()
    if sys.argv[1:]==['--print']:
        print(data,end='')
    else:
        require(data==Path(__file__).with_name('representatives.txt').read_text('ascii'),'representatives')
        print('All 34 labelled representatives match.')
