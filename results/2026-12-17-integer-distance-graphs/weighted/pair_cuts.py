"""Reference algorithm for the weighted pair-cut theorem.

Uses exact integer/rational weights and independent Dijkstra searches.
This Python program is tested separately; it is not extracted from Lean.
"""
from fractions import Fraction
from functools import reduce
from heapq import heappop, heappush
from itertools import combinations
from math import lcm


def normalize(data):
    pairs = sorted((s, Fraction(w)) for s, w in data)
    if any(type(s) is not int or s <= 0 or w < 0 for s, w in pairs):
        raise ValueError("require positive integer steps and nonnegative weights")
    if len({s for s, _ in pairs}) != len(pairs):
        raise ValueError("steps must be distinct")
    scale = reduce(lcm, (w.denominator for _, w in pairs), 1)
    return [(s, int(w * scale)) for s, w in pairs]


def reachable(n, q, p, steps, budget):
    """Is D_n(q,p) <= budget in the induced graph on 1,...,n?"""
    dist = {q: 0}
    heap = [(0, q)]
    while heap:
        cost, u = heappop(heap)
        if cost != dist[u]:
            continue
        if u == p:
            return True
        for s, w in steps:
            cost2 = cost + w
            if cost2 > budget:
                continue
            for v in (u-s, u+s):
                if 1 <= v <= n and cost2 < dist.get(v, budget+1):
                    dist[v] = cost2
                    heappush(heap, (cost2, v))
    return False


def pair_cuts(data):
    """Return exact T and all per-pair cuts, not all global bad lengths."""
    steps = normalize(data)
    cuts = []
    failed_lengths = set()
    for (q, wq), (p, wp) in combinations(steps, 2):
        lo, hi = p, p+q
        budget = wq+wp
        # The high end always succeeds, by q -> q+p -> p.
        while lo < hi:
            mid = (lo+hi)//2
            if reachable(mid, q, p, steps, budget):
                hi = mid
            else:
                lo = mid+1
        m = lo
        cuts.append((q, p, m))
        failed_lengths.update(range(p,m))
    return (1+max(failed_lengths, default=0), cuts, sorted(failed_lengths))


if __name__ == "__main__":
    import sys, json
    data = [(int(a), Fraction(b)) for a,b in
            (entry.split(":") for entry in sys.argv[1:])]
    T,cuts,B = pair_cuts(data)
    print(json.dumps({"threshold":T, "pair_cuts":cuts,
                      "one_point_failure_lengths":B}))
