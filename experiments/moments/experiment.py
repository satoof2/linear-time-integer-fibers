from fractions import Fraction as Q
from itertools import combinations, product
from collections import Counter
from pathlib import Path
import json, random

def solve(cols,b):
    a=[[Q(cols[j][i]) for j in range(3)]+[Q(b[i])] for i in range(3)]
    for k in range(3):
        p=next(i for i in range(k,3) if a[i][k]); a[k],a[p]=a[p],a[k]
        t=a[k][k]; a[k]=[v/t for v in a[k]]
        for i in range(3):
            if i!=k:
                t=a[i][k]; a[i]=[u-t*v for u,v in zip(a[i],a[k])]
    return [a[i][3] for i in range(3)]

def compositions(n,m):
    if m==1:
        yield (n,); return
    for k in range(n+1):
        for tail in compositions(n-k,m-1): yield (k,)+tail

def run(support,b,trials=10000):
    cols=[(1,i,i*i) for i in support]; m=len(cols)
    vertices=[]
    for piv in combinations(range(m),3):
        z=solve([cols[j] for j in piv],b)
        if min(z)>=0:
            x=[Q(0)]*m
            for j,v in zip(piv,z): x[j]=v
            vertices.append(x)
    exact={x for x in compositions(b[0],m) if all(sum(c[r]*v for c,v in zip(cols,x))==b[r] for r in range(3))}
    if not vertices:
        assert not exact
        return dict(support=support,b=b,count=0,real_empty=True)
    bounds=[int(max(x[j] for x in vertices)) for j in range(m)]
    # Fixed pivot emphasizes non-unimodular congruences; no adaptive branching.
    piv=(0,2,4); free=tuple(j for j in range(m) if j not in piv)
    def decode(y):
        rhs=[b[r]-sum(cols[j][r]*v for j,v in zip(free,y)) for r in range(3)]
        z=solve([cols[j] for j in piv],rhs)
        if any(v.denominator!=1 for v in z): return None,'congruence'
        if min(z)<0: return None,'negative'
        x=[0]*m
        for j,v in zip(free,y): x[j]=v
        for j,v in zip(piv,z): x[j]=int(v)
        return tuple(x),'accepted'
    candidates=list(product(*(range(bounds[j]+1) for j in free)))
    counts=Counter(); decoded=[]
    for y in candidates:
        x,status=decode(y); counts[status]+=1
        if x is not None: decoded.append(x)
    assert len(decoded)==len(set(decoded)) and set(decoded)==exact
    rng=random.Random(7007); observed=Counter(); rejects=Counter()
    # Unbiased range sampling via getrandbits rejection, reproducibly simulated.
    def uniform(n):
        k=(n-1).bit_length()
        while True:
            v=rng.getrandbits(k)
            if v<n:return v
    for _ in range(trials):
        y=tuple(uniform(bounds[j]+1) for j in free)
        x,status=decode(y); rejects[status]+=1
        if x is not None: observed[x]+=1
    return dict(support=support,b=b,count=len(exact),bounds=bounds,box=len(candidates),exact_status=dict(counts),acceptance=str(Q(len(exact),len(candidates))),trials=trials,observed_status=dict(rejects),frequencies={','.join(map(str,x)):observed[x] for x in sorted(exact)})

cases=[([0,1,2,3,4],b) for b in [(10,20,60),(20,40,120),(10,0,0),(10,20,40),(10,1,1),(10,20,61),(10,20,41),(10,50,250)]]
cases += [([0,2,4,6,8],b) for b in [(10,40,240),(10,41,240),(10,40,242)]]
results=[run(s,b) for s,b in cases]
# Exhaust all attainable right-hand sides for N <= 5, compare independently.
checks=0
for n in range(6):
    rhs={(n,sum(i*v for i,v in enumerate(x)),sum(i*i*v for i,v in enumerate(x))) for x in compositions(n,5)}
    for b in sorted(rhs):run([0,1,2,3,4],b,0);checks+=1
out=dict(seed=7007,exhaustive_rhs_checks=checks,cases=results)
Path(__file__).with_name('results.json').write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
print('exhaustive RHS checks:',checks)
for r in results: print(r['support'],r['b'],r['count'],r.get('acceptance','real empty'),r.get('observed_status'))
