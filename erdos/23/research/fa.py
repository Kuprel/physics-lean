import os,time,sys,math,itertools,functools
from functools import lru_cache as cache
import numpy as np, scipy.sparse as sp,scipy.linalg as la
import fg
from math import comb
raw=cache(None)(fg.raw)
def size(n):return len(raw(n))
def mat(x,shape=None):
 a,b,c=x;return sp.csr_matrix((c.astype(float),(a,b)),shape=shape)
def graphs(n):
 h=raw(n);A=np.zeros((len(h),n,n),np.int8)
 i,j=np.tril_indices(n,-1)
 A[:,i,j]=A[:,j,i]=(h[:,None]>>np.arange(len(i),dtype='uint64'))&1
 return A
@cache(None)
def lift(k,n):
 assert k<=n
 if k==n:return sp.eye(size(n),format='csr')
 return (lift(k,n-1)@(mat(fg.down(n))/n)).tocsr()
def comb2(r):return comb(r,2)
def mult(M,v):
 return sp.csr_matrix((M.data*v[M.indices],M.indices,M.indptr),shape=M.shape,copy=False)
def rowmult(M,v):
 return sp.csr_matrix((M.data*np.repeat(v,np.diff(M.indptr)),M.indices,M.indptr),shape=M.shape,copy=False)
class Pair:
 def __init__(self,r,h,info,arr):
  self.r=r;self.h=h
  labels,ii,jj,sz=info
  self.labels=labels;self.m=m=len(labels); self.ii=ii;self.jj=jj;self.sz=sz
  cols,vals=arr
  self.cols=cols;self.vals=vals
  self.p=ii//(m*m);self.x=ii//m%m;self.y=ii%m
  self.weights=vals/sz
  self.ej=self.p.astype(bool)
  self.Eorb=np.bincount(jj,weights=self.p)/sz
 def eval(self,x):
  m=self.m
  A=np.zeros(2*m*m)
  A[self.ii]=(x[self.cols]*self.weights)[self.jj]
  A=A.reshape(2,m,m)
  return A[1],A[0]+A[1]
 def cost(self,z,b):
  w=(z==2).astype(float);s=z-w*2
  a=s[self.x]*s[self.y];c=w[self.x]*w[self.y]
  return np.bincount(self.jj,weights=self.p*.5*(1+a-c)+b*(c-1))/self.sz
 def row(self,vec):
  return np.bincount(self.cols,weights=self.vals*vec,minlength=size(self.r+2))
 def domain(self):return self.row(1)
 def den(self):return self.row(self.Eorb)
 def orig(self,X):# X either m*m or 2*m*m
  return np.bincount(self.jj,weights=X.reshape(-1)[self.ii%X.size])/self.sz
 def price(self,x,b=.08,its=64,rec=True,seed=0):
  E,P=self.eval(x)
  s=P.sum()
  if s<1e-16:return 1.,None
  E/=s;P/=s
  v,z=fg.price(E,P,b,its,rec,seed)
  return (E.sum()+v)*.5-b,z
@cache(None)
def pairs(r):
 ((a,b,c),L)=fg.joint(r)
 assert (a==np.arange(len(a))).all()
 t=0;R=[]
 for h,info in enumerate(L):
  u=t+len(info[-1]);R.append(Pair(r,h,info,(b[t:u],c[t:u]/comb2(r+2))));t=u
 return R
def dens(n):
 return lift(2,n).toarray()[1]
def fixes(k,n,lo,hi):
 M=sp.csr_matrix(np.array([v.den() for v in pairs(k)]))@lift(k+2,n)
 L=lift(k,n)
 if lo==hi:return (M-lo*L).tocsr()
 return sp.vstack([M-lo*L,hi*L-M],format='csr')
def deg(k,n,lo=.16,hi=.6):
 d=[];e=[]
 for v in pairs(k):
  for i in range(k):
   p=v.orig((v.labels[:,None]>>i&1)*np.ones(v.m))
   d.append(v.row(p));e.append(v.domain())
 d=sp.csr_matrix(d)@lift(k+2,n);e=sp.csr_matrix(e)@lift(k+2,n)
 return sp.vstack([d-lo*e,hi*e-d],format='csr')
def vectors(gen,oi,invariant=False,seed=1):
 # Find orthogonal components of the orbits. Symmetric group-algebra element commutes with invariant moment matrices.
 d=round(np.sqrt(len(oi)))
 if not gen.size:return [sp.eye(d,format='csr')]
 rng=np.random.default_rng(seed)
 rng.normal(size=oi.max()+1)
 I=np.arange(d)
 orbits=[]
 seen=np.zeros(d,bool)
 for i in I:
  if seen[i]:continue
  tags={i};q=[i]
  for j in q:
   for k in gen[:,j]:
    if k not in tags:tags.add(k);q.append(k)
  idx=np.array(sorted(tags))
  orbits.append(idx);seen[idx]=True
 if invariant:
  return [sp.csr_matrix((np.repeat([1/np.sqrt(len(o)) for o in orbits],list(map(len,orbits))),
    (np.repeat(np.arange(len(orbits)),list(map(len,orbits))),np.concatenate(orbits))),shape=(len(orbits),d))]
 perms=[p for p in gen];idx=I
 for i in range(max(len(gen)*2,40)):
  idx=idx[gen[rng.integers(len(gen))]];perms.append(idx)
 X=np.zeros((d,d))
 for p in perms:X[I,p]+=rng.normal()
 X=X+X.T
 A=np.zeros((d,d));D=np.zeros(d)
 for o in orbits:D[o],A[np.ix_(o,o)]=np.linalg.eigh(X[np.ix_(o,o)])
 p=np.argsort(D);z=np.where(np.abs(np.diff(D[p]))>1e-7)[0]+1
 V=[A[:,j] for j in np.split(p,z)]
 # instead use group products to detect equivalences between spaces in the representation
 classes=[]
 for W in sorted(V,key=lambda X:-X.shape[1]):
  if any(U.shape[1]==W.shape[1] and any(abs(U[:,0]@W[p]).max()>1e-7 for p in perms) for U in classes):continue
  classes.append(W)
 s=sum(comb(W.shape[1]+1,2) for W in classes)
 if s!=oi.max()+1:
  if s<oi.max()+1:raise RuntimeError((s,oi.max()+1))
  print('redundancy',s,oi.max()+1)
 return [sp.csr_matrix(np.where(abs(W.T)>1e-10,W.T,0.)) for W in classes]
def blocks(n,invariant=False,show=False):
 for l in range(1,n//2+1):
  r=n-2*l
  for h,(fs,gen,oi,ia,ib) in enumerate(fg.flags(r,l)):
   m=len(fs);u=np.bincount(oi)
   A=sp.csr_matrix((np.ones(len(ia)),(ia,ib)),shape=(len(u),size(n)))
   A=rowmult(A,2/(comb(n,r)*comb(2*l,l)*u))
   V=vectors(gen,oi,invariant)
   if show:print(r,h,m,[v.shape[0] for v in V])
   # matrix A on orbit values, project onto subspaces
   S=sp.csr_matrix((np.ones(m*m),(np.arange(m*m),oi)),shape=(m*m,len(u)))
   for i,v in enumerate(V):
    d=v.shape[0]
    # compute B_ij for i<=j
    tri=np.triu_indices(d)
    if v.nnz**2<5e6:
     b=sp.kron(v,v,format='csr')[tri[0]*d+tri[1]]@S
    else:
     out=[]
     seg=max(1,int(3e6*d/(v.nnz**2)))
     for a in range(0,d,seg):
      z=sp.kron(v[a:a+seg],v,format='csr')
      mask=(tri[0]>=a)&(tri[0]<a+seg)
      y=z[(tri[0][mask]-a)*d+tri[1][mask]]@S
      y.data[abs(y.data)<1e-11]=0;y.eliminate_zeros()
      out.append(y)
     b=sp.vstack(out,format='csr')
    b.data[abs(b.data)<1e-11]=0;b.eliminate_zeros()
    B=b@A
    B.eliminate_zeros()
    yield (r,h,i),d,B,v
if __name__=='__main__':
 for n in (7,8,9):
  t=time.perf_counter()
  print(n,flush=True)
  for r in range(n-1):
   p=np.array([x.domain() for x in pairs(r)])
   assert abs(p-lift(r,r+2)).max()<1e-12
   assert abs(np.array([x.den() for x in pairs(r)]).sum(axis=0)-dens(r+2)).max()<1e-12
  B=list(blocks(n))
  print('stat',len(B),max(d for _,d,b,v in B),sum(d*d for _,d,b,v in B),sum(b.nnz for _,d,b,v in B),round(time.perf_counter()-t,3))

