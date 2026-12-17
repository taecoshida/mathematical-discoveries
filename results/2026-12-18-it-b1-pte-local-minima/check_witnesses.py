"""Offline audit. Run with Python 3.10+ in the extracted evidence directory."""
from pathlib import Path
from itertools import combinations
import json, math, re, hashlib
root=Path(__file__).resolve().parent
def get(pattern): return next(root.rglob(pattern))
def load(pattern):return json.loads(get(pattern).read_bytes())
def vp(x,p):
    assert x
    v=0
    while x%p==0: x//=p; v+=1
    return v
def coeffs(A,C):
    z=[1]
    for a in A:
        z=[u-a*v for u,v in zip([0]+z,z+[0])]
    z[0]-=C
    return z
def horner(x,z):
    t=0
    for a in z[::-1]:t=t*x+a
    return t
def verify(z,dz,rows,p):
    r,w,d=rows
    assert len(r)==len(w)==len(d)==11
    for a,b,c in zip(r,w,d):
        assert vp(horner(a,z),p)==b and vp(horner(a,dz),p)==c and b>2*c
    for i,j in combinations(range(11),2):
        assert (r[i]-r[j])%p**(min(d[i],d[j])+1)
def extract(s,p):
    part=s.split('p='+str(p)+r':\quad\begin{array}')[1].split(r'\end{array}')[0]
    rows=[[int(x) for x in re.findall(r'\d+',t)] for t in part.split('\\\\')]
    A=list(map(int,re.search(r'^'+str(p)+r'&([0-9,]+)',s,re.M)[1].split(',')))
    return A,rows
if not __debug__:raise RuntimeError('Run without -O')
new=get('*R9.tex').read_text(encoding='utf8')
lean=get('IT_B1*R6.lean').read_text(encoding='utf8')
data=load('*Extension_R2.json')
exps={2:11,3:6,5:3,7:2,11:1,13:1,17:1,19:1}
M=math.prod(p**e for p,e in exps.items())
assert M==422378820864000==data['constant'] and M//72==2**8*3**4*5**3*7**2*11*13*17*19
out=dict(M=M,centers=0,disjoint_pairs=0,small={},finite=[],negative_controls=0)
for p,e in list(exps.items())[:4]:
    A,rows=extract(new,p)
    t=data['individual'][str(p)]
    assert A==t['A'] and t['C']==p**e
    assert rows==[[c[k] for c in t['certificates']] for k in ['r','v_f','v_df']]
    assert f'localA{p} : List Int := {A}' in lean
    assert f':= {list(zip(rows[0],rows[2]))}' in lean
    assert f'allCerts {p} localA{p} {p**e} localR{p}' in lean
    z=coeffs(A,p**e)
    dz=[i*v for i,v in enumerate(z) if i]
    verify(z,dz,rows,p)
    for single in [True,False]:
        bad=[r.copy() for r in rows]
        if single:bad[2][0]+=1
        else:
            for row in bad:row[0]=row[1]
        try:verify(z,dz,bad,p)
        except AssertionError:out['negative_controls']+=1
        else:raise AssertionError('negative control accepted')
    K=1+max(e,2*max(rows[2]))
    phi=(p-1)*p**(K-e-1)
    assert math.gcd(phi,11)==1
    D=[sum(vp(i-j,p) for j in range(11) if i!=j) for i in range(11)]
    dt=[max(vp(i-j,p) for j in range(11) if i!=j) for i in range(11)]
    assert max(D)==vp(math.factorial(10),p) and max(D)+max(dt)==e==max(a+b for a,b in zip(D,dt))
    out['small'][p]=dict(minimum=e,lowest_margin=min(a-2*b for a,b in zip(*rows[1:])),K=K,phi=phi,inverse=pow(11,-1,phi),D=D,delta=dt)
    out['centers']+=11
    out['disjoint_pairs']+=55
for t in load('*Multiplicity*R2.json'):
    p,d=t['p'],t['degree']
    assert d==p-12 and math.gcd(d,p-1)==1 and t['enumerated']==p**(d-1)
    ys=[horner(x,t['example_coeff_asc'])%p for x in range(p)]
    score=sum(min(y,p-y) for y in ys)
    assert score==t['minimum']>22
    out['finite'].append([p,d,p**(d-1),score])
out['finite_note']='Only exemplars and normalization counts. Lower bounds for 17 and 19 use Caley Table 4.2 and audited existing code. Enumeration not rerun.'
assert len(re.findall(r'^#print axioms',lean,re.M))==12
assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b',lean)
assert sorted(re.findall(r'\\ref\{(.*?)\}',new))
assert set(re.findall(r'\\ref\{(.*?)\}',new))<=set(re.findall(r'\\label\{(.*?)\}',new))
assert set(re.findall(r'\\cite(?:\[.*?\])?\{(.*?)\}',new))==set(re.findall(r'\\bibitem\{(.*?)\}',new))
print(json.dumps(out,indent=2))

