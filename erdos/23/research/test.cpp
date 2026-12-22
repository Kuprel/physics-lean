#include "g.hpp"
int main(){
 for(int n=1;n<=11;n++){
  generate(n);
  long cnt=0,fac=1;
  FOR(i,n)fac*=i+1;
  int maxgen=0;
  for(auto&h:G[n]){
   for(auto&g:h.gen)FOR(i,n)assert(image(h.a[i],g)==h.a[g[i]]);
   maxgen=max(maxgen,(int)h.gen.size());
   if(n<5)cerr<<" r "<<h.raw()<<" a "<<h.aut<<" ned "<<h.ned<<endl;
   cnt+=fac/h.aut;
  }
  cerr<<n<<' '<<G[n].size()<<' '<<cnt<<' '<<maxgen<<' '<<double(clock())/CLOCKS_PER_SEC<<endl;
  if(n>=2){
   vector<vector<vector<int>>> O;auto q=joints(n-2,O);cerr<<"pairs "<<q.a.size()<<' '<<double(clock())/CLOCKS_PER_SEC<<endl;
  }
 }
}
