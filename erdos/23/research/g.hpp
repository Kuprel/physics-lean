#include <array>
#include <cstdint>
#include <algorithm>
#include <unordered_map>
#include <vector>
#include <set>
#include <cassert>
#include <numeric>
#include <iostream>
#include <cmath>
#include <map>
#include <tuple>
using namespace std;
using u64=uint64_t;
using ui=unsigned;
constexpr int K=12;
using Perm=array<unsigned char,K>;
constexpr int bit(int i){return 1<<i;}
#define FOR(i,n) for(int i=0;i<(int)(n);i++)
#define EACH(i,S) for(int i##_s=(S),i;i##_s&&(i=__builtin_ctz(i##_s),true);i##_s&=i##_s-1)
int image(int S,const Perm &p){int z=0; EACH(i,S) z|=bit(p[i]); return z;}
Perm compose(const Perm&a,const Perm&b,int k){Perm z{};iota(z.begin(),z.end(),0);FOR(i,k) z[i]=a[b[i]];return z;}
Perm inv(const Perm&a,int k){Perm z{};iota(z.begin(),z.end(),0);FOR(i,k)z[a[i]]=i;return z;}
Perm identperm(){Perm a{};iota(a.begin(),a.end(),0);return a;}
struct ID {int h=-1; Perm p{};}; // p: input -> canonical
struct Graph{
 int n=0; Perm dummy{};
 array<int,K> a{};
 vector<int> inds;
 vector<Perm> gen;
 vector<ID> ext; // h ID at n+1, p perm from n+1 original to canonical
 vector<ID> sub; // index by mask removed one
 long aut=1;
 int ned=0;
 Graph()=default;
 Graph(const Graph&g,int S):n(g.n+1),a(g.a),ned(g.ned+__builtin_popcount(S)){
  a[g.n]=S;EACH(i,S)a[i]|=bit(g.n);
 }
 void independent(){
  inds={0};
  FOR(i,n) {int m=inds.size(); FOR(j,m) if(!(a[i]&inds[j])) inds.push_back(inds[j]+bit(i));}
  ext.resize(bit(n));
 }
 bool independent(int s)const{EACH(i,s) if(a[i]&s)return false;return true;}
 u64 raw()const{u64 z=0;FOR(i,n)z|=u64(a[i]&(bit(i)-1))<<(i*(i-1)/2);return z;}
 void group(vector<Perm>&all)const{
  all={identperm()}; if(!gen.size())return;
  set<Perm> seen;seen.insert(all.front());
  for(int i=0;i<all.size();i++)for(auto&g:gen){auto p=compose(g,all[i],n);if(seen.insert(p).second) all.push_back(p);}
  assert(all.size()==aut);
 }
};
using Graphs=vector<Graph>;
Graphs G[K+1];
int maxn=0;
ID induced(const Graph &g,int M){
 ID z{0,identperm()};
 int t=0,S=0;
 EACH(i,M){
  auto &e=G[t][z.h].ext[image(S&g.a[i],z.p)];
  EACH(j,S)z.p[j]=e.p[z.p[j]];
  z.p[i]=e.p[t];
  z.h=e.h; t++; S|=bit(i);
 }
 return z;
}
// Add vertices, identify graph by every possible deletion. Generate stabilizer from canonical last vertex and a transversal.
void generate(int N){
 if(G[0].empty())G[0].emplace_back();
 for(int n=maxn;n<N;n++){
  auto&gs=G[n];auto&out=G[n+1];
  vector<vector<Perm>> fix;
  for(auto&g:gs)g.independent();
  FOR(j,gs.size()){
   auto&g=gs[j];
   for(int S:g.inds) if(g.ext[S].h<0) {
    int id=out.size();out.emplace_back(g,S);Graph&h=out.back();
    vector<ID> D(n+1);
    FOR(i,n)D[i]=induced(h,(bit(n+1)-1)^bit(i));
    D[n]={j,identperm()};h.sub=D;
    // orbit of distinguished vertex; for stabilizer use Schreier gens
    int orb=0,st=0;
    for(int i=n;i>=0;i--){
     auto d=D[i]; auto&f=gs[d.h];
     int X=image(h.a[i],d.p);
     auto &r=f.ext[X]; Perm t=d.p;t[i]=n;
     if(r.h!=-1) {
      assert(r.h==id);if(r.p[n]==n)orb++;
      h.gen.push_back(compose(r.p,t,n+1));
      continue;
     }
     r.h=id;r.p=inv(t,n+1);
     vector<int> Q{X};set<Perm> stabilizer;
     FOR(l,Q.size())for(auto &gen:f.gen){
      int U=Q[l],V=image(U,gen);auto&ru=f.ext[U];auto&rv=f.ext[V];
      if(rv.h<0){rv.h=id;rv.p=compose(ru.p,inv(gen,n),n);rv.p[n]=ru.p[n];Q.push_back(V);}
      else if(i==n){auto a=compose(rv.p,gen,n);a[n]=n;
       auto b=compose(a,inv(ru.p,n+1),n+1);if(b!=identperm())stabilizer.insert(b);}
     }
     if(i==n){st=f.aut/Q.size();orb++;for(auto&b:stabilizer)h.gen.push_back(b);}
    }
    h.aut=orb*st;
   }
  }
  maxn=n+1;
 }
}
struct Trip{
 vector<int> a,b,c;
 void add(int i,int j,int z=1){a.push_back(i);b.push_back(j);c.push_back(z);}
};
struct Orbit{
 int n; vector<int> labels;
 vector<vector<int>> orb;vector<int> ix;
 // classify profiles of ordered pair of vertices modulo root automorphisms, and swapping vertices
 Orbit(const Graph& g):n(g.n),labels(g.inds),ix(bit(n*2+1),-1){
  for(int a:labels)for(int b:labels)if(b<=a){
   for(int e=0;e<2&&(!e||!(a&b));e++){
    int f=(a<<n)+b+(e<<(2*n));if(ix[f]>=0)continue;
    int k=orb.size();orb.push_back({f});auto&Q=orb.back();ix[f]=k;
    auto add=[&](int u){if(ix[u]<0){ix[u]=k;Q.push_back(u);}};
    FOR(i,Q.size()){
     int c=(Q[i]>>n)&(bit(n)-1),d=Q[i]&(bit(n)-1);
     add((d<<n)+c+(e<<(2*n))); 
     for(auto&p:g.gen)add((image(c,p)<<n)+image(d,p)+(e<<(2*n)));
    }
    sort(Q.begin(),Q.end());
   }
  }
 }
};
// density map joint pair profile distributions for n roots and 2 free vertices
Trip joints(int n,vector<vector<vector<int>>> &O){
 generate(n+2);Trip ret;int off=0;auto&big=G[n+2];
 FOR(h,G[n].size()){
  auto &g=G[n][h];Orbit o(g);
  // build extension map forward using orbit reps and count labelled graphs
  FOR(j,o.orb.size()){
   int f=o.orb[j][0]; int a=(f>>n)&(bit(n)-1),b=f&(bit(n)-1),e=f>>(2*n);
   ID i=g.ext[a];int k=G[n+1][i.h].ext[image(b,i.p)+(e<<i.p[n])].h;
   // conditional count unordered pairs in bigger graph = aut_big * size/(aut_small * 2)
   long c=big[k].aut*o.orb[j].size();
   if(c%(2*g.aut)){cerr<<"n "<<n<<" h "<<h<<" gx "<<g.raw()<<" a "<<a<<" b "<<b<<" e "<<e<<" k "<<k<<" raw "<<big[k].raw()<<" size "<<o.orb[j].size()<<" big.aut "<<big[k].aut<<" g.aut "<<g.aut<<endl; }
   assert(c%(2*g.aut)==0); ret.add(off+j,k,c/(2*g.aut));
  }
  off+=o.orb.size();O.push_back(std::move(o.orb));
 }
 vector<int> cnt(big.size());
 FOR(i,ret.b.size())cnt[ret.b[i]]+=ret.c[i];
 for(auto c:cnt)assert(c==(n+2)*(n+1)/2);
 return ret;
}

