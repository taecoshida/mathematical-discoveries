"""Independent finite all-pairs shortest-path check for the pair-cut theorem.

Run: python check_pair_cuts.py
No external dependencies. The reference algorithm uses progressive APSP,
not the Dijkstra searches or the original unpublished faster formula.
"""
from fractions import Fraction
from itertools import combinations, product
from math import inf, lcm
from random import Random
import json
from pair_cuts import pair_cuts

def oracle(data):
    scale = lcm(*(Fraction(w).denominator for _, w in data))
    steps = sorted((s, int(Fraction(w)*scale)) for s,w in data)
    M = max(s for s,_ in steps)
    D = [[0]]
    snapshots = [D]
    for n in range(1, 2*M):
        neighbors = [(n-s,w) for s,w in steps if s <= n]
        v = [min((D[i][j]+w for j,w in neighbors), default=inf)
             for i in range(n)]
        D = [[min(D[i][j], v[i]+v[j]) for j in range(n)]+[v[i]]
             for i in range(n)] + [v+[0]]
        snapshots.append(D)
    F = [n for n,A in enumerate(snapshots,1)
         if any(A[i][j] != D[i][j] for i in range(n) for j in range(i))]
    cuts, B = [], set()
    for (q,wq),(p,wp) in combinations(steps,2):
        m = next(n for n in range(p,p+q+1)
                 if snapshots[n-1][q-1][p-1] <= wq+wp)
        cuts.append((q,p,m))
        B.update(range(p,m))
    T = 1+max(F, default=0)
    assert T == 1+max(B, default=0)
    return T,cuts,sorted(B)

def check(data):
    observed = pair_cuts(data)
    expected = oracle(data)
    assert observed == expected, (data, observed, expected)
    return observed

def main():
    exhaustive = random_rational = 0
    for weights in product((-1,0,1,2), repeat=6):
        data = [(s,w) for s,w in enumerate(weights,1) if w >= 0]
        if data:
            check(data)
            exhaustive += 1
    rng = Random(20261217)
    for _ in range(1000):
        data = [(s,Fraction(rng.randrange(0,11),rng.randrange(1,6)))
                for s in sorted(rng.sample(range(1,26),rng.randrange(1,10)))]
        check(data)
        random_rational += 1
    print(json.dumps(dict(status="PASS", exhaustive=exhaustive,
                          random_rational=random_rational,
                          total=exhaustive+random_rational, disagreements=0),
                     indent=2))

if __name__ == "__main__":
    main()

