"""Independent synthetic fixtures for public mathematical notes; Python 3.11+.
No dependency or original research source is bundled. Run from this directory.
All checks finite; do not treat them as proofs of general theorems.
"""
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
from pathlib import Path
import heapq, json, random

HERE = Path(__file__).parent
OUT = HERE / "fixtures"
OUT.mkdir(exist_ok=True)
def save(name, data):
    (OUT / name).write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")

def paths(n, weights):
    adj = [[] for _ in range(n)]
    for s,c in weights.items():
        for i in range(n-s):
            adj[i].append((i+s,c)); adj[i+s].append((i,c))
    rows = []
    for i in range(n):
        d = {i:0}; heap = [(0,i)]
        while heap:
            c,u = heapq.heappop(heap)
            if c != d[u]: continue
            for v,w in adj[u]:
                z = c+w
                if v not in d or z<d[v]:
                    d[v]=z; heapq.heappush(heap,(z,v))
        rows.append(d)
    return rows

def graph_case(weights):
    M=max(weights, default=1)
    mats={n:paths(n,weights) for n in range(1,2*M+1)}
    ref=paths(4*M,weights)
    failures=[n for n,d in mats.items() if any(d[i].get(j)!=ref[i+M].get(j+M)
                                             for i in range(n) for j in range(n))]
    cut=max([1]+[next(n for n in range(p,p+q+1) if
                       mats[n][q-1].get(p-1,float('inf'))<=weights[p]+weights[q])
                 for q,p in combinations(sorted(weights),2)
                 if mats[p][q-1].get(p-1,float('inf'))>weights[p]+weights[q]])
    assert cut==max(failures,default=0)+1
    return {"weights":{str(s):str(c) for s,c in weights.items()},
            "threshold":cut,"finite_reference_size":4*M,"bad_sizes":failures}

def graphs():
    unit=[]
    for bits in product([0,1],repeat=6):
        S=[i+1 for i,b in enumerate(bits) if b]; d={}
        for p in S:
            for q in S:
                if p>q and p-q not in S and p-q not in {a+b for a in S for b in S}:
                    d[p-q]=min(d.get(p-q,1000),p+q)
        r=graph_case({s:1 for s in S})
        assert r["threshold"]==max([1]+list(d.values())); unit.append(r)
    weighted=[graph_case(w) for w in [{2:0,3:1},{5:1,8:1},
                {1:2,3:1,6:1},{2:Fraction(1,3),5:Fraction(2,3)},
                {4:0,6:0,9:2},{2:0,4:1}]]
    assert [r["threshold"] for r in weighted]==[4,13,7,7,10,1]
    save("graph_fixtures.json",{"unit":unit,"weighted":weighted})
    return {"unit":len(unit),"weighted":len(weighted),"thresholds":[r["threshold"] for r in weighted]}

class Field:
    """GF(2), GF(3), GF(4)=GF(2)[x]/(x*x+x+1), symbols 0..q-1."""
    def __init__(self,q): self.q=q
    def add(self,a,b): return a^b if self.q==4 else (a+b)%self.q
    def sub(self,a,b): return a^b if self.q==4 else (a-b)%self.q
    def mul(self,a,b):
        if self.q!=4: return a*b%self.q
        v=(a if b&1 else 0)^((a<<1) if b&2 else 0)
        return v^7 if v&4 else v
    def div(self,a,b):
        assert b
        return next(x for x in range(self.q) if self.mul(x,b)==a)
    def dot(self,a,b):
        v=0
        for x,y in zip(a,b): v=self.add(v,self.mul(x,y))
        return v

def rank_threshold(query, m,n,t,F):
    """Client sees only scalar oracle answers, not the input matrix.
    query(row, coeff) returns a linear scalar answer over F.
    """
    if not 0<=t<=min(m,n)+1: raise ValueError("threshold range")
    basis=[tuple(int(i==j) for i in range(n)) for j in range(n)]
    for i in range(m):
        if t==0: return True
        if t>min(m-i,len(basis)): return False
        vals=[query(i,v) for v in basis]
        p=next((j for j,v in enumerate(vals) if v),None)
        if p is not None:
            pivot=basis[p]
            basis=[tuple(F.sub(x,F.mul(F.div(vals[j],vals[p]),y))
                         for x,y in zip(v,pivot)) for j,v in enumerate(basis) if j!=p]
            t-=1
    return t==0

def independent_rank(rows,F):
    # Count the entire column span by enumerating coefficient vectors.
    m=len(rows); n=len(rows[0]); span=set()
    for v in product(range(F.q),repeat=n):
        span.add(tuple(F.dot(row,v) for row in rows))
    r=0
    while F.q**r<len(span):r+=1
    assert F.q**r==len(span)
    return r

def ranks():
    out=[]
    for q,m,n,expected in [(2,3,3,[9,8,6]),(3,2,3,[6,5]),(4,2,2,[4,3])]:
        F=Field(q); costs=[0]*min(m,n); dist=Counter(); decisions=0
        for xs in product(range(q),repeat=m*n):
            rows=[xs[i*n:(i+1)*n] for i in range(m)]
            r=independent_rank(rows,F); dist[r]+=1
            for t in range(1,min(m,n)+1):
                trace=[]
                def query(i,v):
                    assert 0<=i<m and len(v)==n
                    ans=F.dot(rows[i],v); trace.append((i,v,ans)); return ans
                assert rank_threshold(query,m,n,t,F)==(r>=t)
                costs[t-1]=max(costs[t-1],len(trace)); decisions+=1
        assert costs==expected==[m*n-t*(t-1)//2 for t in range(1,min(m,n)+1)]
        row={"q":q,"m":m,"n":n,"input_count":q**(m*n),"decision_count":decisions,
             "rank_distribution":dict(dist),"max_query_counts":costs}
        out.append(row)
    save("rank_fixtures.json",out)
    return out

def op(name,*a): return {"op":name,"args":list(a)}
def cyclic():
    # Cloud independently ran the same public synthetic seed with Sage GLPK.
    rng=random.Random(617); out=[]; claims={}
    expected=[(2,[(1,3),(2,5)]),(2,[(2,5),(10,11)]),(1,[(1,9)]),
              (3,[(1,7),(5,8),(8,9)]),(2,[(3,15),(11,14)]),(2,[(2,14),(15,21)])]
    for n,P in [(8,12),(10,16)]:
        pool=list(combinations(range(n),n//2)); pairs=[]
        while len(pairs)<P:
            a,b=rng.sample(pool,2)
            if any({(i+d)%n for i in a}==set(b) for d in range(n)):continue
            pairs.append((a,b))
        for dilation in [1,2,3]:
            N=n*dilation
            words=[({dilation*i+s for i in a for s in range(dilation)},
                    {dilation*i+s for i in b for s in range(dilation)}) for a,b in pairs]
            lags=list(combinations(range(1,N),2))
            # independent implementation: scan every origin instead of support points
            def corr(w,i,j):return sum(x in w and (x+i)%N in w and (x+j)%N in w for x in range(N))
            edges=[[k+1 for k,(i,j) in enumerate(lags) if corr(a,i,j)!=corr(b,i,j)] for a,b in words]
            assert all(edges)
            masks={sum(1<<p for p,row in enumerate(edges) if k in row):k for k in range(1,len(lags)+1)}
            goal=(1<<P)-1
            rep={a:k for a,k in masks.items() if a}
            def union(z):
                r=0
                for a in z:r|=a
                return r
            opt=next(k for k in range(1,P+1) if any(union(z)==goal for z in combinations(rep,k)))
            eo,glpk=expected[len(out)]; assert opt==eo
            chosen=[lags.index(l)+1 for l in glpk]; assert len(chosen)==opt
            assert all(set(chosen)&set(e) for e in edges)
            name=f"cyclic_{n}_{P}_b{dilation}"
            hgr=(f"p hs {len(lags)} {P}\n"+"\n".join(" ".join(map(str,e)) for e in edges)+"\n")
            sol=f"{opt}\n"+"\n".join(map(str,chosen))+"\n"
            (OUT/(name+".hgr")).write_bytes(hgr.encode())
            (OUT/(name+".sol")).write_bytes(sol.encode())
            # roundtrip and verify explicit optimum without solver code
            lines=(OUT/(name+".hgr")).read_text().splitlines()
            assert lines[0].split()==["p","hs",str(len(lags)),str(P)]
            parsed=[list(map(int,l.split())) for l in lines[1:]]
            k,*ids=map(int,(OUT/(name+".sol")).read_text().splitlines())
            assert len(parsed)==P and all(e and all(1<=j<=len(lags) for j in e) for e in parsed)
            assert k==len(set(ids))==opt and all(set(ids)&set(e) for e in parsed)
            # Compact SoftLean certificate: unions of opt-1 distinct supports, incl. empty padding.
            # If any smaller cover existed, it could be padded to opt-1 distinct supports.
            allsup=sorted(masks); small=[union(z) for z in combinations(allsup,opt-1)]
            aslist=lambda a:[p for p in range(P) if a>>p&1]
            claims[name+".lower"]={"forall":[["s",[aslist(a) for a in small]]],
                "assert":op("not",op("subset",list(range(P)),{"var":"s"})),
                "argument":"Complete unions of opt-1 distinct supports, generated by transfer_suite.py."}
            chosen_supports=[aslist(sum(1<<p for p,row in enumerate(edges) if k in row)) for k in chosen]
            cover_expr=chosen_supports[0]
            for s in chosen_supports[1:]:cover_expr=op("union",cover_expr,s)
            claims[name+".upper"]={"forall":[["dummy",[0]]],
                "assert":op("subset",list(range(P)),cover_expr),
                "argument":"Union of the GLPK witness supports; checked independently against every generated edge."}
            out.append({"name":name,"base_n":n,"pair_count":P,"dilation":dilation,"pairs":pairs,
                "probe_count":len(lags),"distinct_support_count":len(masks),
                "optimum":opt,"glpk_witness_lags":glpk,"solution_ids":chosen,"probe_ids":lags})
    # Deliberately false control to guard against a pass-only test harness.
    claims["control.false"]={"forall":[["s",[[]]]],"assert":op("subset",[0],{"var":"s"}),
        "argument":"Intentional false statement."}
    save("cyclic_certificate.json",{"claims":claims})
    save("cyclic_map.json",out)
    return [{k:v for k,v in row.items() if k not in ["pairs","probe_ids"]} for row in out]

if __name__=="__main__":
    result={"graph":graphs(),"rank":ranks(),"cyclic":cyclic()}
    save("local_result.json",result)
    print(json.dumps(result,indent=2))
