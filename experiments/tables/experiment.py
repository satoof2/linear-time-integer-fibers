import random,time,json,math,platform
from functools import lru_cache
from pathlib import Path

def connected(edges,n):
    seen={0}
    while True:
        new=seen|{v for a,b in edges for u,v in ((a,n+b),(n+b,a)) if u in seen}
        if new==seen:return len(seen)==2*n
        seen=new

def prepare(r,c,mode):
    n=len(r); edges=[(i,j) for i in range(n) for j in range(n)]
    if mode=='fixed': free=[(i,j) for i in range(n-1) for j in range(n-1)]
    else:
        tree=set(edges);free=[]
        for e in sorted(edges,key=lambda e:(min(r[e[0]],c[e[1]]),e)):
            if connected(tree-{e},n):tree.remove(e);free.append(e)
    tree=set(edges)-set(free); order=[]
    while tree:
        for v in range(2*n):
            incident=[e for e in tree if (e[0]==v if v<n else e[1]==v-n)]
            if len(incident)==1:
                e=incident[0];order.append((v,e));tree.remove(e);break
    return free,order,[min(r[i],c[j])+1 for i,j in free]

def decode(r,c,free,order,y):
    rr=list(r);cc=list(c);x={}
    for (i,j),v in zip(free,y):x[i,j]=v;rr[i]-=v;cc[j]-=v
    for v,(i,j) in order:
        z=rr[i] if v<len(r) else cc[j]
        if z<0:return None
        x[i,j]=z;rr[i]-=z;cc[j]-=z
    if any(rr) or any(cc):return None
    return tuple(x[i,j] for i in range(len(r)) for j in range(len(c)))

def sample(r,c,prepared,rng):
    """Repeat box proposals; rng.randrange must be unbiased for exactness."""
    free,order,width=prepared
    while True:
        x=decode(r,c,free,order,[rng.randrange(w) for w in width])
        if x is not None:return x

def count(r,c):
    @lru_cache(None)
    def f(k,cols):
        if k==len(r)-1:return int(sum(cols)==r[k])
        def row(j,left,rest):
            if j==len(cols)-1:
                return f(k+1,tuple(rest+[cols[j]-left])) if 0<=left<=cols[j] else 0
            return sum(row(j+1,left-v,rest+[cols[j]-v]) for v in range(min(left,cols[j])+1))
        return row(0,r[k],[])
    return f(0,tuple(c))

def main():
    out=[]
    for n in (3,4):
      for scale in (1,3):
       cases={'balanced':([3*scale]*n,[3*scale]*n),'skew_first':([3*n*scale-(n-1)]+[1]*(n-1),[3*n*scale-(n-1)]+[1]*(n-1)), 'skew_last':([1]*(n-1)+[3*n*scale-(n-1)],[1]*(n-1)+[3*n*scale-(n-1)]),'zero':([0]+[3*scale]*(n-1),[3*scale]*(n-1)+[0])}
       for name,(r,c) in cases.items():
        t=time.perf_counter();cnt=count(r,c);ct=time.perf_counter()-t
        for mode in ('fixed','greedy'):
            ts=[]
            for _ in range(30):
                t=time.perf_counter();free,order,width=prepare(r,c,mode);ts.append(time.perf_counter()-t)
            rng=random.Random(7000+len(out)); accepted=0; attempts=100000
            t=time.perf_counter()
            for _ in range(attempts):
                x=decode(r,c,free,order,[rng.randrange(w) for w in width])
                if x is not None:
                    accepted+=1
                    assert all(sum(x[i*n+j] for j in range(n))==r[i] for i in range(n))
                    assert all(sum(x[i*n+j] for i in range(n))==c[j] for j in range(n))
            elapsed=time.perf_counter()-t
            volume=math.prod(width)
            out.append(dict(n=n,scale=scale,case=name,r=r,c=c,mode=mode,free=free,width=width,count=cnt,volume=volume,accept_exact=cnt/volume,accepted=accepted,attempts=attempts,accept_observed=accepted/attempts,prepare_seconds=sum(ts)/len(ts),draw_seconds=elapsed,seconds_per_attempt=elapsed/attempts,estimated_seconds_per_output=elapsed/attempts/(cnt/volume),count_seconds=ct))
    Path(__file__).with_name('results.json').write_text(json.dumps(dict(python=platform.python_version(),platform=platform.platform(),rows=out),indent=2))
if __name__=='__main__':main()
