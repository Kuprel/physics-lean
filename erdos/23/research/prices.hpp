#include <random>
struct Price{
 int n;double b;const double*E,*P; mt19937 gen;
 vector<int> ix;
 Price(int n,double b,const double*E,const double*P,int seed):n(n),b(b),E(E),P(P),gen(seed),ix(n){iota(ix.begin(),ix.end(),0);}
 // 2 Q = sum E z_i z_j + (2b P - E) u_i u_j, u_i = (z_i == 2). z_0 can be in [-1,1].
 pair<double,vector<double>> solve(int its,bool rec,int ranks){
  vector<double>D(n*n),z(n),u(n),R(n),S(n);
  FOR(j,n*n) D[j]=2*b*P[j]-E[j];
  pair<double,vector<double>>best{1e30,{}};
  FOR(t,its){
   bool rec0=rec&&(t%2==0);
   fill(R.begin(),R.end(),0);fill(S.begin(),S.end(),0);
   FOR(i,n){
    z[i]=(gen()&1)?1:-1;u[i]=0;
    if(rec0&&((t%8==2&&i==0)||t%8==4||((t%8==6)&&(gen()%3==0))))u[i]=1,z[i]=0;
    FOR(j,n)R[j]+=z[i]*E[i*n+j],S[j]+=u[i]*D[i*n+j];
   }
   FOR(q,50){
    bool move=false;shuffle(ix.begin(),ix.end(),gen);
    for(int i:ix){
     double a=E[i*n+i],d=D[i*n+i],r=R[i]-a*z[i],s=S[i]-d*u[i];
     double y=a>1e-15?clamp(-r/a,-1.,1.):(r<0?1.:-1.);
     double w=0,v=y*(a*y+2*r);
     if(rec0&&2*s+d<v-1e-14)v=2*s+d,y=0,w=1;
     if(z[i]*(a*z[i]+2*r)+u[i]*(d+2*s)>v+1e-14){
      move=true;double dz=y-z[i],du=w-u[i];z[i]=y;u[i]=w;
      if(dz)FOR(j,n)R[j]+=dz*E[i*n+j];
      if(du)FOR(j,n)S[j]+=du*D[i*n+j];
     }
    }
    if(!move)break;
   }
   double val=inner_product(R.begin(),R.end(),z.begin(),0.)+inner_product(S.begin(),S.end(),u.begin(),0.);
   if(val<best.first){best.first=val;best.second=z;FOR(i,n)if(u[i])best.second[i]=2;}
  }
  return best;
 }
};

