from itertools import product, combinations
from collections import Counter
from fractions import Fraction
import networkx as nx
import random
print('ENV', version(), 'networkx', nx.__version__)
def threshold(w):
    M=max(w,default=1)
    def ds(n):
        g=nx.Graph(); g.add_nodes_from(range(n))
        g.add_weighted_edges_from((i,i+s,c) for s,c in w.items() for i in range(n-s))
        return dict(nx.all_pairs_dijkstra_path_length(g))
    big=ds(4*M); bad=[]
    for n in range(1,2*M+1):
        small=ds(n)
        if any(small[i].get(j)!=big[i+M].get(j+M) for i in range(n) for j in range(n)): bad.append(n)
    return max(bad,default=0)+1
u=0; examples=[]
for bits in product([0,1],repeat=6):
    S=[i+1 for i,b in enumerate(bits) if b]; d={}
    for a in S:
        for b in S:
            if a>b and a-b not in S and a-b not in [x+y for x in S for y in S]: d[a-b]=min(d.get(a-b,1000),a+b)
    assert threshold({s:1 for s in S})==max([1]+list(d.values())); u+=1
for w in [{2:0,3:1},{5:1,8:1},{1:2,3:1,6:1},{2:Fraction(int(1),int(3)),5:Fraction(int(2),int(3))},{4:0,6:0,9:2},{2:0,4:1}]: examples.append((str(w),threshold(w)))
print('GRAPH',u,examples)
def decide(A,t):
    m=A.nrows(); n=A.ncols()
    if t<=0: return True,0
    if t>min(m,n): return False,0
    row=A[0]; p=next((i for i in range(n) if row[i]),None); K=A.base_ring()
    if p is None: B=matrix(K,m-1,n,[A[i,j] for i in range(1,m) for j in range(n)]); ans,c=decide(B,t)
    else: B=matrix(K,m-1,n-1,[A[i,j]-A[i,p]*row[j]/row[p] for i in range(1,m) for j in range(n) if j!=p]); ans,c=decide(B,t-1)
    return ans,n+c
for q,m,n in [(2,3,3),(3,2,3),(4,2,2)]:
    K=GF(q,'a'); dist=Counter(); costs=[0]*min(m,n); total=0
    for xs in product(list(K),repeat=m*n):
        A=matrix(K,m,n,xs); rank=A.rank(); dist[rank]+=1; total+=1
        for t in range(1,min(m,n)+1):
            ans,c=decide(A,t); assert ans==(rank>=t); costs[t-1]=max(costs[t-1],c)
    assert costs==[m*n-t*(t-1)//2 for t in range(1,min(m,n)+1)]
    print('RANK',q,m,n,total,sorted(dist.items()),costs)
rng=random.Random(int(617))
for n,P in [(8,12),(10,16)]:
    pool=list(combinations(range(n),n//2)); pairs=[]
    while len(pairs)<P:
        a,b=rng.sample(pool,2)
        if any(set((i+d)%n for i in a)==set(b) for d in range(n)): continue
        pairs.append((a,b))
    for dilation in [1,2,3]:
        N=n*dilation; rows=[]; words=[(set(dilation*i+s for i in a for s in range(dilation)),set(dilation*i+s for i in b for s in range(dilation))) for a,b in pairs]
        def corr(w,i,j): return sum((x+i)%N in w and (x+j)%N in w for x in w)
        lags=list(combinations(range(1,N),2))
        for a,b in words: rows.append([k for k,(i,j) in enumerate(lags) if corr(a,i,j)!=corr(b,i,j)])
        if any(not row for row in rows): print('COVER UNSEPARABLE',n,P,dilation); continue
        model=MixedIntegerLinearProgram(maximization=False,solver='GLPK'); x=model.new_variable(binary=True); model.set_objective(sum(x[k] for k in range(len(lags))))
        for row in rows: model.add_constraint(sum(x[k] for k in row)>=1)
        optimum=round(model.solve()); sol=[k for k,v in model.get_values(x).items() if v>0.5]; assert len(sol)==optimum and all(set(sol).intersection(row) for row in rows)
        masks=set(sum(1<<p for p,row in enumerate(rows) if k in row) for k in range(len(lags))); goal=(1<<P)-1; reach={0}; depth=0
        while goal not in reach: reach={s|a for s in reach for a in masks}; depth+=1
        assert depth==optimum
        print('COVER',n,P,dilation,len(lags),len(masks),optimum,[lags[k] for k in sol])
print('ALL CHECKS PASS')
