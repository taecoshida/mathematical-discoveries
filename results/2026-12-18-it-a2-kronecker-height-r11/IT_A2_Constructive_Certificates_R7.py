"""Explicit binary factors and collision witnesses for the manuscript theorems.
Checks actual sparse matrix row equations, not the previously tested grid.
No third-party dependencies. Lower bounds are the paper theorems, not proved
by these finite checks. Run: python IT_A2_Constructive_Certificates_R7.py
"""
import json

def factor(N,K=None):
    # Coordinate order P1..PN, Q1..QN, Z. Rows are lists of column indices.
    assert N>=1
    assert K is None or 1<=K<=N//2
    z=2*N
    vals=list(range(1,N+1)) if K is None else [1 if i<N-K else i for i in range(1,N+1)]
    rows=[[i,N+i] for i in range(N)]
    for i in range(1,N+1):
        if K is None:
            inserted=[] if i==1 else [i-2]
        else:
            ell=N-K
            inserted=[] if i<ell else list(range(ell-1)) if i==ell else [i-2]
        rows.append([z,N+i-1]+inserted)
    u=vals+[-a for a in vals]+[1]
    assert len(rows)==2*N and all(len(set(row))==len(row) for row in rows)
    assert all(sum(u[i] for i in row)==0 for row in rows) and max(map(abs,u))==N
    # Elimination: first N rows force Q=-P, each remaining row
    # expresses P_i in Z and earlier P_j. Z is unrestricted.
    assert all(rows[N+i]==[z,N+i]+rows[N+i][2:] and all(j<i for j in rows[N+i][2:]) for i in range(N))
    return rows,u

def odd(x,fun): return (-1 if x<0 else 1)*fun(abs(x)) if x else 0

def mixed(H,J):
    assert 1<=H<=J
    A,u=factor(H);B,v=factor(J)
    U=min(H,J//2) if H>=2 else 1
    L=J//2
    exceptional=H>=2 and J%2==0 and J<=2*H and ((L%2 and 4*H<=5*L) or (L%3==0 and H==L))
    expected=U-int(bool(exceptional))
    if exceptional and L%2 and 4*H<=5*L:
        k=(L-1)//2
        g=lambda y:odd(y,lambda w: 0 if w<=k else 1 if w<=L+k else 2)
        f=lambda x:odd(x,lambda w: int(w>k))
        branch="odd exceptional band"
    elif exceptional:
        f=g=lambda x:odd(x,lambda w:(w+1)//3)
        branch="divisible-by-three exceptional"
    elif U==H:
        X=[[x if j==0 else 0 for j in range(len(v))] for x in u]
        branch="single-column"
    else:
        f=g=lambda x:odd(x,lambda w:w//2)
        branch="half rounding"
    if branch!="single-column":
        X=[[x*g(y)-f(x)*y for y in v] for x in u]
    return record(A,B,u,v,X,expected,branch)

def square(H,K):
    A,u=factor(H,K)
    vals=[int(i>=H-K) for i in range(1,H+1)]
    v=vals+[-x for x in vals]+[0]
    X=[[x*v[j]-v[i]*y for j,y in enumerate(u)] for i,x in enumerate(u)]
    return record(A,A,u,u,X,K,"square spectrum")

def record(A,B,u,v,X,d,branch):
    assert max(abs(x) for row in X for x in row)==d
    P=[[max(x,0) for x in row] for row in X]
    Q=[[max(-x,0) for x in row] for row in X]
    assert P!=Q and all(0<=x<=d for T in [P,Q] for row in T for x in row)
    # Directly evaluate every row of A tensor B using sparse coordinates.
    # Compare two distinct inputs in the alphabet {0,...,d}.
    def measured(T):
        return [sum(T[i][j] for i in I for j in J) for I in A for J in B]
    EP,EQ=measured(P),measured(Q)
    assert EP==EQ and all(a-b==0 for a,b in zip(EP,EQ))
    return {"H":max(map(abs,u)),"J":max(map(abs,v)),"height":d,"branch":branch,
        "shape":[len(A),len(u),len(B),len(v)],"measurement_rows":len(EP),
        "A_sparse_rows":A,"B_sparse_rows":B,"kernel_A":u,"kernel_B":v,
        "input_positive":P,"input_negative":Q,"common_output":EP}

if __name__=="__main__":
    # Specific boundaries and distinct cases, not a repeated grid scan.
    pairs=[(1,1),(1,7),(2,2),(2,3),(2,4),(3,6),(4,8),(6,12),
           (5,10),(6,10),(7,10),(9,18),(10,18),(11,18),(5,11),(6,13),
           (12,24),(15,30),(18,36),(19,38),(23,38),(24,38)]
    m=[mixed(h,j) for h,j in pairs]
    s=[square(h,k) for h in range(2,22) for k in range(1,h//2+1)]
    out={"mixed_cases":len(m),"square_cases":len(s),
        "measurement_equalities":sum(x["measurement_rows"] for x in m+s),
        "mixed":m,"square":s}
    print(json.dumps(out,separators=(",",":")))
