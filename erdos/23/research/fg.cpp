#include "flag.hpp"
#include "prices.hpp"
#include <pybind11/pybind11.h>
#include <pybind11/numpy.h>
#include <pybind11/stl.h>
namespace py=pybind11;
template<typename T> py::array_t<T> av(const vector<T>&v){return py::array_t<T>(v.size(),v.data());}
template<typename T> py::array_t<T> ma(const vector<vector<T>>&vs){int n=vs.size(),m=n?vs[0].size():0;
 py::array_t<T> a({n,m});FOR(i,n)copy(vs[i].begin(),vs[i].end(),a.mutable_data(i));return a;}
py::tuple tr(const Trip&t){return py::make_tuple(av(t.a),av(t.b),av(t.c));}
using arr=py::array_t<double,py::array::c_style|py::array::forcecast>;
#include "rooted.hpp"
PYBIND11_MODULE(fg,m){
 bindrt(m);
 m.def("raw",[](int n){generate(n);vector<u64>x;for(auto&g:G[n])x.push_back(g.raw());return av(x);});
 m.def("aut",[](int n){generate(n);vector<int>x;for(auto&g:G[n])x.push_back(g.aut);return av(x);});
 m.def("gen",[](int n,int h){generate(n);return G[n][h].gen;});
 m.def("down",[](int n){generate(n);Trip t;
  FOR(i,G[n].size())for(auto&d:G[n][i].sub)t.add(d.h,i);return tr(t);
 });
 m.def("joint",[](int r){vector<vector<vector<int>>>O;auto t=joints(r,O);py::list L;
  FOR(h,O.size()){
   auto&g=G[r][h];auto&o=O[h];int m=g.inds.size();
   vector<int> id(bit(r));FOR(i,m)id[g.inds[i]]=i;
   Trip R;vector<int> sz;
   FOR(j,o.size()){sz.push_back(o[j].size());
    for(int c:o[j]){
     int x=id[(c>>r)&(bit(r)-1)],y=id[c&(bit(r)-1)],e=c>>(2*r);
     R.add((e*m+x)*m+y,j);
    }
   }
   L.append(py::make_tuple(av(g.inds),av(R.a),av(R.b),av(sz)));
  }return py::make_tuple(tr(t),L);
 });
 m.def("flags",[](int r,int l){auto F=makeFlags(r,l);py::list L;
  for(auto&f:F)L.append(py::make_tuple(av(f.fs),ma(f.gen),av(f.oi),av(f.ia),av(f.ib)));
  return L;
 });
 m.def("price",[](arr E,arr P,double b,int its,bool rec,int seed){
  int n=E.shape(0);if(E.size()!=n*n||P.size()!=n*n)throw invalid_argument("wrong size");
  Price a(n,b,E.data(),P.data(),seed);auto [x,z]=a.solve(its,rec,0);return py::make_tuple(x,av(z));
 });
}
