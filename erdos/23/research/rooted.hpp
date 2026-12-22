struct Rooted{
 int r,l,n;u64 type;
 vector<u64>fs;unordered_map<u64,int>ix;vector<int>pH,mult;
 u64 reorder(u64 x,const Perm &p)const{
  u64 z=0;FOR(i,n)for(int j=0;j<i;j++){
   if((x>>(i*(i-1)/2+j))&1){int a=p[i],b=p[j];if(b>a)swap(a,b);z|=u64(1)<<(a*(a-1)/2+b);}
  }
  return z;
 }
 void extend(Graph&g,Perm p){
  if(g.n==n){
   u64 s=g.raw();if(ix.count(s))return;
   int k=fs.size();fs.push_back(s); int cnt=ix.size();
   do{ix[reorder(s,p)]=k;}while(next_permutation(p.begin()+r,p.begin()+n));
   mult.push_back(ix.size()-cnt);
   pH.push_back(induced(g,bit(n)-1).h);
   return;
  }
  FOR(S,bit(g.n))if(g.independent(S)){Graph a(g,S);extend(a,p);}
 }
 Rooted(int r,int l,u64 typ):r(r),l(l),n(r+l),type(typ){
  generate(n); Graph g;g.n=r;
  FOR(i,r)FOR(j,i) if((typ>>(i*(i-1)/2+j))&1) g.a[i]|=bit(j),g.a[j]|=bit(i);
  extend(g,identperm());
 }
};
static int bitex(u64 x,int a,int b){
 if(b>a)swap(a,b);
 return a==b?0:(x>>(a*(a-1)/2+b))&1;
}
u64 selectg(u64 x,const vector<int>&p){
 u64 s=0;FOR(i,p.size())FOR(j,i)if(bitex(x,p[i],p[j])) s|=u64(1)<<(i*(i-1)/2+j);
 return s;
}
void bindrt(py::module_&m){
 py::class_<Rooted>(m,"Rooted")
 .def(py::init<int,int,u64>())
 .def("fs",[](Rooted&g){return av(g.fs);})
 .def("mult",[](Rooted&g){return av(g.mult);})
 .def("unlab",[](Rooted&g){return av(g.pH);})
 .def("ix",[](Rooted&g,py::array_t<u64,py::array::c_style|py::array::forcecast> a){
  py::array_t<int> z(a.size());FOR(i,a.size()){auto u=g.ix.find(a.data()[i]);z.mutable_data()[i]=(u==g.ix.end()?-1:u->second);}
  return z;
 })
 .def("proj",[](Rooted&g,Rooted&h,vector<vector<int>> perms){
  Trip t; FOR(i,g.fs.size())for(auto&p:perms){auto q=h.ix.find(selectg(g.fs[i],p));if(q!=h.ix.end())t.add(q->second,i);}
  return tr(t);
 });
}

