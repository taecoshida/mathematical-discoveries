"""Inspect saved direct collision witnesses; no grid enumeration or proof search.

Run in a research-note directory: python verify.py [--full].
This is a finite witness checker, not a proof of the universal lower bound.
"""
import argparse
import copy
import json
from pathlib import Path


def require(ok, why):
    if not ok:
        raise ValueError(why)


def factor(rows, u, h):
    n = len(rows) // 2
    require(n >= 1 and len(rows) == 2*n and len(u) == 2*n+1, "factor dimensions")
    require(u[-1] == 1 and max(map(abs, u)) == h, "primitive height witness")
    for i in range(n):
        require(rows[i] == [i, n+i], "paired rows")
        row = rows[n+i]
        require(row[:2] == [2*n, n+i] and len(set(row)) == len(row)
                and all(0 <= j < i for j in row[2:]), "triangular elimination")
    require(all(sum(u[i] for i in row) == 0 for row in rows), "factor kernel")
    # The paired rows and triangular elimination force every solution to be u*z.


def verify(w, square=False):
    a,b,u,v = (w[k] for k in ("A_sparse_rows", "B_sparse_rows", "kernel_A", "kernel_B"))
    h,j,d = (w[k] for k in ("H", "J", "height"))
    factor(a,u,h)
    factor(b,v,j)
    require(w['shape'] == [len(a),len(u),len(b),len(v)], "shape")
    if square:
        require(a == b and u == v and h == j and 1 <= d <= h//2, "square scope")
    else:
        require(1 <= h <= j and all(len(row) <= 3 for row in a+b), "mixed sparsity")
        l = j//2
        exceptional = h >= 2 and j%2 == 0 and j <= 2*h and ((l%2 == 1 and 4*h <= 5*l) or (l%3 == 0 and h == l))
        require(d == (1 if h == 1 else min(h,j//2)-int(exceptional)), "formula comparison")
    p,q = w['input_positive'],w['input_negative']
    for t in (p,q):
        require(len(t)==len(u) and all(len(row)==len(v) for row in t), "input shape")
        require(all(isinstance(x,int) and 0<=x<=d for row in t for x in row), "alphabet")
    require(p!=q and max(abs(x-y) for r,s in zip(p,q) for x,y in zip(r,s))==d, "nonzero collision")
    n=0
    for I in a:
        for J in b:
            x=sum(p[i][j] for i in I for j in J)
            y=sum(q[i][j] for i in I for j in J)
            require(x==y==w['common_output'][n], "collision/common output mismatch")
            n+=1
    require(n==w['measurement_rows']==len(w['common_output']), "output length")
    return n


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true',help='inspect every stored witness (no search)')
    args=parser.parse_args()
    data=json.loads(Path(__file__).with_name('IT_A2_Constructive_Certificates_R7.json').read_text(encoding='utf-8'))
    require(len(data['mixed'])==data['mixed_cases'] and len(data['square'])==data['square_cases'], 'stored counts')
    if args.full:
        mixed,square=data['mixed'],data['square']
    else:
        # One small witness per mixed branch plus one square-spectrum witness.
        by_branch={}
        for w in data['mixed']:
            by_branch.setdefault(w['branch'], w)
        mixed,square=list(by_branch.values()),data['square'][:1]
    rows=sum(verify(w) for w in mixed)+sum(verify(w,True) for w in square)
    if args.full:
        require(rows==data['measurement_equalities'], 'stored measurement count')
    broken=copy.deepcopy(mixed[0]);broken['common_output'][0]+=1
    try:
        verify(broken)
    except ValueError:
        rejected=True
    else:
        raise RuntimeError('negative control was accepted')
    print(json.dumps({'mode':'all stored witnesses' if args.full else 'small smoke test','mixed_checked':len(mixed),'square_checked':len(square),'row_equalities_checked':rows,'corrupt_control_rejected':rejected,'scope':'explicit collisions and factor-height certificate only; no proof of tensor lower bound or universal formula'},indent=2))


if __name__=='__main__':
    main()
