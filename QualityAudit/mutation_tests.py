from fractions import Fraction as F
from itertools import product, permutations
from math import gcd
# Independent Python checks of small mathematical models. Not Lean verification.
pts=range(4)
def rectangle(d):
 return all(d(x,y)<=d(x,u)+d(u,v)+d(v,y) for x,y,u,v in product(pts,repeat=4) if u not in (x,y) and v not in (x,y) and u!=v)
def metric(weight):return lambda x,y:0 if x==y else weight if {x,y}=={0,2} else 1
D=metric(3);assert rectangle(D) and D(0,2)>D(0,1)+D(1,2);assert not rectangle(metric(4));print('PASS rectangular four-point witness and 3→4 mutation')
def su(c):
 return all((c(x,y) is None)==(x==y) and c(x,y)==c(y,x) for x,y in product(pts,repeat=2)) and all(len({c(x,y),c(x,z),c(y,z)})<=2 for x,y,z in product(pts,repeat=3)) and all(not(c(x,y)==c(y,u)==c(u,v) and c(x,u)==c(x,v)==c(y,v)) or c(x,y)==c(x,u) for x,y,u,v in permutations(pts))
assert su(lambda x,y:None if x==y else (x<2)==(y<2));assert not su(lambda x,y:None if x==y else abs(x-y)==1);print('PASS symbolic ultrametric model and induced-P4 mutation')
rows=[[int(j==1) for j in range(21)]]
for i in range(19):rows.append([0]+[rows[-1][j]^rows[-1][j+1] for j in range(20)])
assert sum(map(sum,rows))==99 and rows[0][0]==0; mutated=[r[:] for r in rows];mutated[0][0]=1;assert not all(r[0]==0 for r in mutated);print('PASS Crux grid 99 and conflicting boundary mutation')
def valid(p,q,x):return 0<p<1 and 0<q<1 and 0<=x<=min(p,q) and 1-p-q+x>=0
def dprime(p,q,x,mut=False):
 d=x-p*q; pos=min(p*(1-q),q*(1-p));neg=min(p*q,(1-p)*(1-q));return d/(pos if d>=0 or mut else neg)
count=0
for p,q,x in product([F(i,4) for i in range(1,4)],[F(i,4) for i in range(1,4)],[F(i,4) for i in range(5)]):
 if valid(p,q,x):assert -1<=dprime(p,q,x)<=1;count+=1
assert valid(F(1,2),F(1,2),0) and dprime(F(1,2),F(1,2),0)==-1
assert valid(F(1,4),F(3,4),0) and dprime(F(1,4),F(3,4),0,True)==-3
print('PASS Lewontin grid',count,'valid tables; denominator mutation −3')
assert [h for h in range(11) if 25-(h-5)**2==F(10-h,2)**2]==[2,10];assert 25-(10-5)**2==0;print('PASS Hypatia equal slices, collapsed endpoint distinct')
p=5;r=1;assert [k for k in range(p) if (r+k*p-1)%p**2==0]==[0];assert len([k for k in range(p) if (r+k*p-1)**2%p**2==0])==p;print('PASS unique regular lift, singular mutation 5 lifts')
def den(p,r,s):return s*s-p*r*s-r*r
def A(a,b,p,r,s):return F(a*s*s-a*p*r*s+b*r*s,den(p,r,s))
a,b,p,r,s=2,1,1,1,3;D=den(p,r,s);assert D==5 and (b*s+a*r)%D==0 and gcd(s,D)==1
assert (A(a,b,p,s,r+p*s),A(a,b,p,s-p*r,r))==(-4,0)
assert (b*s+1*r)%D!=0 and A(1,b,p,s,r+p*s).denominator!=1
print('PASS integer generating-function orbit and omitted-congruence mutation')
assert (0**4+0==0**4+0**3) and (0**4+2!=0**4+0**3);print('PASS COMC constant-zero functions satisfy +2→0 mutant, not original; no-model proof is separate natural argument')
print('ALL 8 INDEPENDENT FINITE/EXACT CHECK GROUPS PASS; no Lean compile claimed.')
