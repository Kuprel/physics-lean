#include "g.hpp"
struct FlagSet{
 int r,l,n,h;
 vector<u64>fs;unordered_map<u64,int>ix;vector<vector<int>> gen;
 int m;
 vector<int> oi;
 vector<vector<int>> orbs;
 vector<int> ia,ib,ic;
 u64 reorder(u64 x,const Perm &p)const{
  u64 z=0;FOR(i,n)for(int j=0;j<i;j++){
   if((x>>(i*(i-1)/2+j))&1){int a=p[i],b=p[j];if(b>a)swap(a,b);z|=u64(1)<<(a*(a-1)/2+b);}
  }
  return z;
 }
 void extend(Graph&g,Perm p){
  if(g.n==n){
   u64 s=g.raw();if(ix.count(s))return;
   int k=fs.size();fs.push_back(s);
   do{ix[reorder(s,p)]=k;}while(next_permutation(p.begin()+r,p.begin()+n));
   return;
  }
  FOR(S,bit(g.n))if(g.independent(S)){Graph a(g,S);extend(a,p);}
 }
 FlagSet(int r,int l,int h):r(r),l(l),n(r+l),h(h){
  auto&g=G[r][h];
  extend(g,identperm());
  m=fs.size();
  for(auto&p:g.gen){vector<int>perm;
   for(auto f:fs)perm.push_back(ix.at(reorder(f,p)));
   gen.push_back(std::move(perm));}
  oi.assign(m*m,-1);
  FOR(i,m)FOR(j,i+1)if(oi[i*m+j]<0){
   int k=orbs.size();orbs.push_back({i*m+j});auto&Q=orbs.back();oi[i*m+j]=k;
   auto add=[&](int u){if(oi[u]<0){oi[u]=k;Q.push_back(u);}};
   FOR(t,Q.size()){
    int c=Q[t]/m,d=Q[t]%m;
    add(d*m+c);for(auto&p:gen)add(p[c]*m+p[d]);
   }
  }
 }
 int find(const Graph &g,const ID&d,int M,int A){
  int s=r;u64 z=G[r][h].raw();
  auto p=d.p;
  EACH(i,A){
   z|=u64(image(M&g.a[i],p))<<(s*(s-1)/2);
   p[i]=s++;M|=bit(i);
  }
  return ix.at(z);
 }
};
int comb(int n,int k){int x=1;FOR(i,k)x=x*(n-i)/(i+1);return x;}
vector<FlagSet> makeFlags(int r,int l){
 int N=r+2*l;generate(N);
 vector<FlagSet> all;
 FOR(h,G[r].size())all.emplace_back(r,l,h);
 vector<vector<int>> sub(bit(N));
 FOR(M,bit(N))if(__builtin_popcount(M)==r){
  int T=bit(N)-1-M;
  for(int A=T;A;A=(A-1)&T)if(__builtin_popcount(A)==l&&A<T-A)sub[M].push_back(A);
 }
 FOR(j,G[N].size()){
  auto &g=G[N][j];
  FOR(M,bit(N))if(!sub[M].empty()){
   ID d=induced(g,M);auto &F=all[d.h];int u=bit(N)-1-M;
   for(int A:sub[M]){
    int a=F.find(g,d,M,A),b=F.find(g,d,M,u-A);
    F.ia.push_back(F.oi[a*F.m+b]);F.ib.push_back(j);
   }
  }
 }
 return all;
}

