import itertools, random, json, math
from pathlib import Path
cells=list(itertools.product(range(2),repeat=3))
def valid(x,q):
 return all(sum(x[i] for i,c in enumerate(cells) if (c[a],c[b])==v)==q for a,b in itertools.combinations(range(3),2) for v in itertools.product(range(2),repeat=2))
rng=random.Random(808)
out=[]
for q in [0,1,2,3,4]:
 exact=[x for x in itertools.product(range(q+1),repeat=8) if valid(x,q)]
 formula=[tuple(k if sum(c)%2==0 else q-k for c in cells) for k in range(q+1)]
 assert set(exact)==set(formula)
 hist=[0]*(q+1); trials=0
 for _ in range(20000):
  while True:
   trials+=1; k=rng.getrandbits(q.bit_length())
   if k<=q: break
  hist[k]+=1
 weights=[math.factorial(4*q)//(math.factorial(k)**4*math.factorial(q-k)**4) for k in range(q+1)]
 out.append(dict(q=q,N=4*q,count=len(exact),histogram=hist,trials=trials,acceptance_exact=(q+1)/2**q.bit_length(),ordered_array_weights=weights))
Path(__file__).with_name('results.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
