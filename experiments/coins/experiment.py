import random, math, time, json, itertools, pathlib
R=random.Random(9)
def dp(a,b):
    t=[[0]*(b+1) for _ in range(len(a)+1)]; t[-1][0]=1
    for i in range(len(a)-1,-1,-1):
        for n in range(b+1): t[i][n]=t[i+1][n]+(t[i][n-a[i]] if n>=a[i] else 0)
    return t
def unrank(a,b,t,r):
    out=[]
    for i,c in enumerate(a):
        for x in range(b//c+1):
            w=t[i+1][b-c*x]
            if r<w: out.append(x); b-=c*x; break
            r-=w
    return tuple(out)
class Sampler:
    def __init__(self,a):
        if any(c<=0 for c in a): raise ValueError('positive coefficients required')
        self.g=math.gcd(*a) if a else 1; self.a=tuple(c//self.g for c in a)
        self.T=2*self.a[-1]*sum(self.a[:-1]) if len(a)>1 else 0
        self.tab=dp(self.a,self.T)
    def sample(self,b):
        if b<0 or b%self.g: return None,0
        b//=self.g; a=self.a
        if not a: return (() if b==0 else None),0
        if len(a)==1: return ((b,),0)
        if b<=self.T:
            w=self.tab[0][b]
            return (unrank(a,b,self.tab,R.randrange(w)) if w else None),0
        tries=0
        while True:
            tries+=1; x=tuple(R.randrange(b//c+1) for c in a[:-1]); rem=b-sum(c*v for c,v in zip(a,x))
            if rem>=0 and rem%a[-1]==0: return x+(rem//a[-1],),tries
checks=0
for a in [(),(4,),(4,6),(6,10,14),(2,3,5),(3,3,7)]:
    s=Sampler(a)
    for b in range(101):
        t=dp(a,b); points=list(itertools.product(*(range(b//c+1) for c in a)))
        exact={x for x in points if sum(c*v for c,v in zip(a,x))==b}
        assert t[0][b]==len(exact)
        assert {unrank(a,b,t,r) for r in range(t[0][b])}==exact
        for _ in range(5):
            x,_=s.sample(b); assert (x in exact) if exact else x is None
        checks+=1
rows=[]
for a in [(2,3,5),(6,10,14)]:
    start=time.perf_counter(); s=Sampler(a); prep=time.perf_counter()-start
    for b in [100,1000,10000,100000,2**64,2**256,2**1024]:
        start=time.perf_counter(); trials=0
        for _ in range(1000):
            x,k=s.sample(b); trials+=k
            assert x is not None and sum(c*v for c,v in zip(a,x))==b
        elapsed=time.perf_counter()-start
        row=dict(a=a,b=str(b),bits=b.bit_length(),fixed_prep_s=prep,sample_us=elapsed*1000,trials=trials)
        if b<=100000:
            start=time.perf_counter(); t=dp(a,b); row['dp_prep_s']=time.perf_counter()-start
            start=time.perf_counter()
            for _ in range(100): unrank(a,b,t,R.randrange(t[0][b]))
            row['dp_sample_us']=(time.perf_counter()-start)*10000
            row['count']=t[0][b]
            bn=b//s.g
            row['box_acceptance']=t[0][b]/math.prod(bn//c+1 for c in s.a[:-1])
        rows.append(row)
pathlib.Path(__file__).with_name('results.json').write_text(json.dumps(dict(seed=9,checks=checks,samples_per_row=1000,rows=rows),indent=2))
print(json.dumps(dict(checks=checks,rows=rows),indent=2))
