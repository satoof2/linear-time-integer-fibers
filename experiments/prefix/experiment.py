"""Exhaustive checks for Appendix A. Each row is (coefficients, threshold)."""
from itertools import product
from collections import Counter
from pathlib import Path
import json


def check(widths, rows):
    counts = Counter()
    hits = 0
    paid = 0
    comparisons = 0
    words = 1 << sum(widths)
    for word in product(*(range(1 << k) for k in widths)):
        valid = all(sum(a*x for a, x in zip(row, word)) <= b for row, b in rows)
        hits += valid
        for r in range(max(widths, default=0) + 1):
            comparisons += 1
            free = [max(0, k-r) for k in widths]
            lo = [(x >> n) << n for x, n in zip(word, free)]
            hi = [l + (1 << n)-1 for l, n in zip(lo, free)]
            low = [sum(a*(l if a >= 0 else u) for a,l,u in zip(row,lo,hi)) - b
                   for row,b in rows]
            high = [sum(a*(u if a >= 0 else l) for a,l,u in zip(row,lo,hi)) - b
                    for row,b in rows]
            reject = any(v > 0 for v in low)
            accept = all(v <= 0 for v in high)
            if reject or accept:
                assert accept == valid and reject != accept
                counts[(r, valid)] += 1
                paid += sum(widths) if valid else sum(widths)-sum(free)
                break
        else:
            raise AssertionError("Decision not reached")
    return dict(widths=widths, rows=rows, words=words, hits=hits,
                bits_per_output=paid/hits if hits else None,
                comparisons_per_trial=comparisons/words,
                decisions=[[r,valid,n] for (r,valid),n in sorted(counts.items())])


cases = [
    ([3,3], [([1,1],7)]),
    ([0,5,8], [([3,2,-1],-3), ([-2,-4,1],9)]),
    ([2,7], [([1,0],2), ([0,1],87), ([5,-1],0)]),
    ([3,2], [([1,-1],0), ([-1,1],0)]),
    ([4], [([0],-1)]), ([], []),
]
out = [check(*c) for c in cases]
raw, recoded = set(), set()
for i, y in product(range(4), range(512)):
    b = 1025 - 5*i
    if i < 3 and b >= 3*y and (b-3*y) % 2 == 0:
        raw.add(((b-3*y)//2,y,i,2-i))
for i, u in product(range(4), range(256)):
    b = 1025 - 5*i
    y = 2*u + b % 2
    if i < 3 and 3*y <= b:
        recoded.add(((b-3*y)//2,y,i,2-i))
assert raw == recoded and len(raw) == 511
assert [sum(z[2] == j for z in raw) for j in range(3)] == [171,171,169]
Path(__file__).with_name("results.json").write_text(json.dumps(out, indent=2)+"\n")
print([(z["words"],z["hits"]) for z in out])
