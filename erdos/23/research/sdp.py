from fa import *
import subprocess,tempfile,pathlib,pickle
csdp=os.path.abspath('Csdp-master/solver/csdp')
def trad(L,d,A): # for each
 a=A.tocoo()
 r,c=np.triu_indices(d)
 return (a.col+1,np.full(a.nnz,L),r[a.row]+1,c[a.row]+1,a.data)
def legacy(M,D,t,c,b,save='tmp',eps=1e-7,seconds=300,pr=False,loaddual=False,maxiter=75):
 # min c^T x s.t M x >= b, PSD blocks B@(x[:len]-subset)
 os.makedirs(save,exist_ok=True)
 def f(x):return save+'/'+x
 dm=[-M.shape[0]]+[d for _,d,B,v in D]
 with open(f('fa.dat-s'),'w') as fo:
  print(len(c),len(dm),sep='\n',file=fo)
  print(*dm,file=fo);print(*c,file=fo)
  def write(a):
   # brute python output
   fo.writelines('%d %d %d %d %.14g\n'%e for e in zip(*a))
  for j in np.nonzero(b)[0]:print(0,1,j+1,j+1,b[j],file=fo)
  u=M.tocoo()
  write((u.col+1,np.ones(u.nnz,int),u.row+1,u.row+1,u.data))
  for i,(_,d,B,v) in enumerate(D):
   write(trad(i+2,d,B))
 with open(f('param.csdp'),'w') as o:
  for a,val in dict(axtol=eps,atytol=eps,objtol=eps,perturbobj=0,maxiter=maxiter,printlevel=1).items():print(a+'='+str(val),file=o)
 with open(f('res'),'w') as fo:
  cp=subprocess.run([csdp,'fa.dat-s','fa.sol'],cwd=save,stdout=fo,stderr=subprocess.STDOUT,timeout=seconds)
 if cp.returncode!=0 or pr:print('  '+' '.join(open(f('res')).read().strip().split('\n')[-10:-4]))
 with open(f('fa.sol')) as inp:
  x=np.fromstring(inp.readline(),sep=' ')
  dual=None
  if loaddual:
   dual=[np.zeros(M.shape[0])]+[np.zeros((d,d)) for d in dm[1:]]
   for line in inp:
    typ,idx,i,j,v=line.split()
    if typ!='2':continue
    k,i,j=int(idx)-1,int(i)-1,int(j)-1
    if k==0:dual[0][i]=float(v)
    else:dual[k][i,j]=dual[k][j,i]=float(v)
 return x,dual
def Blist(n,invariant=False):
 out=[]
 for name,d,B,v in blocks(n,invariant):
  # scale by average trace per dim
  r,h,i=name
  idx=(np.arange(d)*(2*d+1-np.arange(d)))//2
  sc=(B[idx]@np.ones(size(n))).sum()/d
  out.append((name,d,B/max(sc,1e-6),v))
 return out
class Model:
 def __init__(self,n,lo=None,hi=None,b=.08,rec=True,md=False,invar=False,build=True):
  self.n=n;self.lo=lo;self.hi=hi;self.b=b;self.rec=rec;self.md=md
  self.m=size(n)
  self.D=Blist(n,invar) if build else []
  self.fixed=[]
  if lo is not None:self.fixed.append(fixes(n-2,n,lo,hi))
  if md:self.fixed.append(deg(n-2,n))
  self.cuts={};self.cutmeta={}
  self.addcut(1,0,np.array([1,-1]))
  self.addcut(2,1,np.array([0,-1,1]))
  for r in range(2,min(5,n-1)):
   for h,p in enumerate(pairs(r)):
    # all independent-profile cuts
    for i in range(r):
     for j in range(i):
      a=(p.labels>>i)&1;d=(p.labels>>j)&1
      self.addcut(r,h,np.where((a+d)>0.,1.,-1.))
      if a@d==0:
       self.addcut(r,h,(a-d)*1.)
       if rec:self.addcut(r,h,np.where((a+d)==0,2.,(a-d)*1.))
 def addcut(self,r,h,z):
  p=pairs(r)[h]
  u=p.cost(z,self.b)
  key=(r,h,hash(np.round(u*1e8).astype(np.int32).tobytes()))
  if abs(u).max()<1e-10 or key in self.cuts:return False
  self.cuts[key]=sp.csr_matrix(p.row(u))@lift(r+2,self.n)
  self.cutmeta[key]=(r,h,z)
  return True
 def pricing(self,x,its=64,epsilon=1e-5,seed=1):
  out=[];new=0
  for r in range(1,self.n-1):
   q=lift(r+2,self.n)@x
   cnt=0;worst=(10,None);mass=0.;absbad=0
   for h,p in enumerate(pairs(r)):
    v,z=p.price(q,self.b,its,self.rec,h+seed*1009)
    if v<worst[0]:worst=v,h
    if v<epsilon:
     if v<0:cnt+=1
     if self.addcut(r,h,z):new+=1
     w=p.vals@q[p.cols];mass+=w;absbad+=max(0,-v)*w
   out.append((cnt,round(worst[0],6),worst[1],round(mass,5),round(absbad,7)))
  return new,out
 def solve(self,**kw):
  m=self.m
  # solve max t where each conditional gap >= t * avg scale 
  A=sp.vstack([sp.eye(m),np.ones(m),-np.ones(m)]+self.fixed,format='csr')
  C=sp.vstack(list(self.cuts.values()),format='csr')
  scale=np.array(abs(C).sum(axis=1)).ravel()/m
  C=rowmult(C,1/np.maximum(1e-12,scale*m))
  R=sp.vstack([A,C],format='csr')
  M=sp.hstack([R,np.r_[np.zeros(A.shape[0]),-np.ones(C.shape[0])][:,None]],format='csr')
  b=np.zeros(M.shape[0]);b[m:m+2]=[.99999,-1]
  c=np.r_[np.zeros(m),-1.]
  # Normalize
  M=sp.hstack([M[:,:m],M[:,m:]/m],format='csr')
  z,dual=legacy(M,self.D,None,c,b,**kw)
  return z[:-1],z[-1],dual
 def go(self,it=8,its=120,save='tmp',**kw):
  start=time.time()
  for step in range(it):
   x,v,d=self.solve(save=save,**kw)
   np.save(save+'/x%d'%step,x)
   print(step,'t %.2f'%(time.time()-start),'cuts',len(self.cuts),'sum %.6g'%x.sum(),'den %.7g'%(dens(self.n)@x),'slack %.7g'%v,flush=True)
   if v< -1e-6:break
   new,status=self.pricing(x,its=its,seed=step+1)
   print('new',new,status[-3:],flush=True)
   if new==0:break
  return x,v
if __name__=='__main__':
 n=int(sys.argv[1]);m=Model(n,.2799,.2801,b=.08,rec=True,md=True)
 m.go(it=12,save='base'+str(n),eps=2e-8)

