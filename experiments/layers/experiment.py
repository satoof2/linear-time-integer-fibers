import itertools, random, json, math
from pathlib import Path

def setup(t):
    a,b=t
    caps=[[a[j][k]+b[j][k] for k in range(3)] for j in range(3)]
    r=list(map(sum,a)); c=[sum(a[j][k] for j in range(3)) for k in range(3)]
    bounds=[min(caps[j][k],r[j],c[k]) for j,k in itertools.product(range(2),repeat=2)]
    def restore(y):
        x=[[0]*3 for _ in range(3)]
        for (j,k),v in zip(itertools.product(range(2),repeat=2),y): x[j][k]=v
        for j in range(2): x[j][2]=r[j]-sum(x[j][:2])
        for k in range(3): x[2][k]=c[k]-x[0][k]-x[1][k]
        return x if all(0<=x[j][k]<=caps[j][k] for j,k in itertools.product(range(3),repeat=2)) and sum(x[2])==r[2] else None
    return bounds,restore

def independent(t):
    a,b=t; caps=[[a[j][k]+b[j][k] for k in range(3)] for j in range(3)]
    rows=[list(v for v in itertools.product(*(range(u+1) for u in caps[j])) if sum(v)==sum(a[j])) for j in range(3)]
    c=[sum(a[j][k] for j in range(3)) for k in range(3)]
    return sum(all(sum(v[j][k] for j in range(3))==c[k] for k in range(3)) for v in itertools.product(*rows))

out=[]
for kind in ['internal','thin','degenerate']:
 for n in [1,2,4,8]:
    a=[[n]*3 for _ in range(3)]
    if kind=='thin': a[0]=[1]*3
    if kind=='degenerate': a[0]=[0]*3
    t=[a,[row[:] for row in a]]
    bounds,f=setup(t); sizes=[1<<u.bit_length() for u in bounds]; q=math.prod(sizes)
    count=sum(f(y) is not None for y in itertools.product(*(range(u+1) for u in bounds)))
    if n<=2: assert count==independent(t)
    rng=random.Random(8000+len(out)); trials=100000
    hits=sum(f([rng.getrandbits(s.bit_length()-1) for s in sizes]) is not None for _ in range(trials))
    # Expanded-box points must also satisfy the original coordinate bounds.
    # restore enforces cell caps and margins, hence implies those bounds.
    p=count/q; se=math.sqrt(p*(1-p)/trials)
    assert abs(hits/trials-p)<=6*se+1/trials
    out.append(dict(kind=kind,n=n,bounds=bounds,fiber=count,expanded_box=q,exact_rate=p,hits=hits,trials=trials,observed=hits/trials,se=se))
Path(__file__).with_name('results.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))

def sample_nonempty(t, rng):
    """Requires a nonempty fiber; use SystemRandom for system randomness."""
    bounds,restore=setup(t)
    while True:
        x=restore([rng.getrandbits(u.bit_length()) for u in bounds])
        if x is not None:
            return [x, [[t[0][j][k]+t[1][j][k]-x[j][k] for k in range(3)] for j in range(3)]]
