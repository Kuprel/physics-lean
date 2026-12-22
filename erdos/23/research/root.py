from fa import *
import scipy.optimize as so
from math import factorial
def adj(X,n):
 A=np.zeros((len(X),n,n),np.int8)
 i,j=np.tril_indices(n,-1)
 A[:,i,j]=A[:,j,i]=(X[:,None]>>np.arange(len(i),dtype='uint64'))&1
 return A
def code(X):
 n=X.shape[1]
 i,j=np.tril_indices(n,-1)
 return X[:,i,j].astype(np.uint64)@(np.uint64(1)<<np.arange(len(i),dtype=np.uint64))
def select(A,L):return A[:,L,:][:,:,L]
class Root:
 def __init__(self,r,l,typ):
  self.r=r;self.l=l;self.n=r+l;self.typ=typ
  self.g=fg.Rooted(r,l,typ)
  self.fs=self.g.fs();self.m=len(self.fs)
  self.a=adj(self.fs,self.n)
  H=self.g.unlab()
  self.h=H
  c=self.g.mult()*fg.aut(self.n)[H]/factorial(self.n)
  self.L=sp.csr_matrix((c,(np.arange(self.m),H)),shape=(self.m,size(self.n)))
 def proj(self,g,pos):
  return mat(self.g.proj(g.g,pos),(g.m,self.m))/len(pos)
 def add(self,g,qpos):
  out=None
  for cols,f in qpos:
   p=self.proj(g,[cols])
   p=mult(p,f)
   out=p if out is None else out+p
  return out/len(qpos)
 def mom(self,q=0):
  # q extra labels fixed, l-q=2k, grouped up to permutation on q extra labels
  assert (self.l-q)%2==0
  k=(self.l-q)//2;r=self.r+q
  U=rt(self.r,q,self.typ)
  perms=[]
  for Z in itertools.permutations(range(self.r,self.n),q):
   J=sorted(set(range(self.r,self.n))-set(Z))
   for X in itertools.combinations(J,k):
    p=list(range(self.r))+list(Z)
    perms.append((p,p+list(X),p+sorted(set(J)-set(X))))
  for s,t in enumerate(U.fs):
   V=rt(r,k,int(t));d=V.m
   a=[];b=[]
   # for q>0, expensive loop
   for w,x,y in perms:
    j=np.nonzero(code(select(self.a,w))==t)[0]
    if len(j)==0:continue
    h=self.a[j]
    i1=V.g.ix(code(select(h,x)))
    i2=V.g.ix(code(select(h,y)))
    assert min(i1.min(),i2.min())>=0
    i=np.minimum(i1,i2); l=np.maximum(i1,i2)
    a.append(i*d-i*(i+1)//2+l)
    b.append(j)
   a=np.concatenate(a);b=np.concatenate(b)
   D=sp.csr_matrix((np.ones(len(a))/len(perms),(a,b)),shape=(d*(d+1)//2,self.m))
   i,j=np.triu_indices(d)
   D=rowmult(D,np.where(i==j,1.,.5))
   yield d,D,V
 def down(self,l):
  return self.proj(rt(self.r,l,self.typ),[list(range(self.r))+list(t) for t in itertools.combinations(range(self.r,self.n),l)])
 def __repr__(self):return str((self.r,self.l,int(self.typ),self.m))
rt=cache(None)(Root)
def orbit(R,perm):
 t=R.g.ix(code(select(R.a,perm+list(range(R.r,R.n)))))
 assert (t>=0).all() and (t[t]==np.arange(R.m)).all()
 key=np.minimum(t,np.arange(R.m))
 uniq,ix=np.unique(key,return_inverse=True)
 return sp.csr_matrix((np.ones(R.m),(np.arange(R.m),ix)),shape=(R.m,len(uniq)))
def halfsel(O):
 return rowmult(O.T.tocsr(),1/np.array(O.sum(axis=0)).ravel())
def flow(e,l,b=.08,slack=False):
 # uvxy index root3: ux, (uv). root4 adds yv and xy edges
 L=rt(4,l,2+e+16+32)
 K=rt(3,l,2+e)
 H=rt(2,l,e)
 n=l+4
 # y concentration: oriented path flows with reversal symmetry. 
 O=orbit(L,[1,0,3,2]);m=O.shape[1]
 y=sp.hstack([sp.csr_matrix((m,size(n))),sp.eye(m)],format='csr')
 x=sp.hstack([sp.eye(size(n)),sp.csr_matrix((size(n),m))],format='csr')
 M=O@y
 proj3=L.proj(K,[[0,1,2]+list(range(4,n))])
 proj2=L.proj(H,[[0,1]+list(range(4,n))])
 J=rt(3,l+1,2+e)
 rhs3=J.add(K,[([i for i in range(n) if i!=j],J.a[:,2,j]*.5) for j in range(3,n)])@J.L
 I=rt(2,l+2,e)
 def weight(i,j):
  g=I.a[:,0,i];h=I.a[:,1,i]
  return ((g+h-g*h)-.5)*I.a[:,i,j]+b*.5
 # need total flow >= ((Tu+Tv-C) -(p-b)/2)/2 
 rhs2=.5*I.add(H,[([h for h in range(n) if h not in (i,j)],weight(i,j))for i,j in itertools.permutations(range(2,n),2)])@I.L
 # unknowns: x (uncoloured), y (flow values).
 return [(L,M),(L,L.L@x-M),(K,rhs3@x-proj3@M),(H,proj2@M-rhs2@x)]
def comp(d,v):
 i,j=np.triu_indices(d)
 A=np.zeros((d,d))
 A[i,j]=A[j,i]=v
 return A
def vec(y):
 i,j=np.triu_indices(len(y))
 return y[i]*y[j]*np.where(i==j,1.,2.)
def cols(e=0,l=4,b=.08,ext=True):
 L=flow(e,l,b)
 A=sp.vstack([M for R,M in L],format='csr')
 B=[]
 for R,M in L:
  for q in ([l%2,2+l%2] if ext and l>=4 else [l%2]):
   for d,P,V in R.mom(q):
    B.append((d,P@M))
 return A,B
if __name__=='__main__':
 for e in [0,1]:
  t=time.time()
  A,B=cols(e,l=4,ext=False)
  print(e,A.shape,A.nnz,len(B),sum(p.nnz for _,p in B),time.time()-t)
  for fn in ['base8/x4','base85/x3']:
   x=np.load(fn+'.npy');x/=x.sum()
   n=len(x)
   u=A[:,n:]
   h=A[:,:n]@x
   s=so.linprog(np.zeros(u.shape[1]),A_ub=-u,b_ub=h,bounds=(0,None),options={'primal_feasibility_tolerance':1.e-10})
   print(fn,s.message)
   if s.success:
    for d,p in B:
     Y=comp(d,p@np.r_[x,s.x])
     ev=np.linalg.eigvalsh(Y)
     print('  ',d,'neg',sum(ev<0), 'massneg',round(-ev[ev<0].sum()/Y.sum(),5),'mass',Y.sum())

