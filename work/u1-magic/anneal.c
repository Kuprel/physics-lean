/* Simulated annealing for U1 at larger n.  State: graph on N vertices with
 * reference vertex 0, and a reflection pattern r on the inputs 1..N-1.
 * Score: max over syndromes y of (|W_X|+|W_Y|+|W_Z|)/W_I (doubles).
 * Moves: toggle an edge, or toggle a reflection bit.
 * Usage: anneal N iters seed [T0]
 * Prints improvements and any state with score > 3t - 1e-9 for exact checking.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>

#define MAXV 20
static int N,n,L; static double tpow[MAXV+1];
static double P[4][1<<18];

static uint64_t rs=88172645463325252ULL;
static uint64_t rnd(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static double urand(void){return (rnd()>>11)*(1.0/9007199254740992.0);}

static void wht(double *v,int L){
  for(int h=1;h<L;h<<=1) for(int i=0;i<L;i+=2*h) for(int j=i;j<i+h;j++){ double x=v[j],y=v[j+h]; v[j]=x+y; v[j+h]=x-y; }
}

static int connected(const unsigned *adj){ unsigned seen=1,fr=1; while(fr){unsigned nf=0; for(int v=0;v<N;v++) if(fr>>v&1) nf|=adj[v]; nf&=~seen; seen|=nf; fr=nf;} return seen==((1u<<N)-1); }
/* returns best score; ref = vertex 0 */
static double score(const unsigned *adj,unsigned r,int *besty){
  if(!adj[0]) return -1;
  int w=__builtin_ctz(adj[0]);
  unsigned basis[MAXV]; int nb=0;
  for(int v=1;v<N;v++){ if(v==w) continue; basis[nb++]=(adj[0]>>v&1)?((1u<<v)|(1u<<w)):(1u<<v); }
  unsigned inmask=((1u<<N)-1)&~1u;
  unsigned ell[4]={0u,1u,1u|(1u<<w),1u<<w};
  unsigned rm=r<<1; /* reflection bits on vertices 1..N-1 */
  for(int q=0;q<4;q++){
    unsigned a=ell[q]; unsigned z=0; for(int v=0;v<N;v++) if(a>>v&1) z^=adj[v];
    /* Gray-code walk over x */
    for(int x=0;x<L;x++){
      if(x){ int b=__builtin_ctz(x); a^=basis[b]; unsigned bb=basis[b]; for(int v=0;v<N;v++) if(bb>>v&1) z^=adj[v]; }
      /* note: Gray code index g = x ^ (x>>1) */
      int e2=0,odd=0; for(int v=0;v<N;v++) if(a>>v&1){ int d=__builtin_popcount(adj[v]&a); e2+=d; odd+=d&1; }
      int sign=(((e2/2)+(odd/2))&1)?-1:1;
      unsigned zm=(z&~a)&inmask; if(__builtin_popcount(zm&rm)&1) sign=-sign;
      int k=__builtin_popcount((a|z)&inmask);
      int g=x^(x>>1);
      P[q][g]=sign*tpow[k];
    }
    wht(P[q],L);
  }
  double best=-1; int by=-1;
  for(int y=0;y<L;y++){
    double wi=P[0][y]; if(wi<1e-12) continue;
    double F=(fabs(P[1][y])+fabs(P[2][y])+fabs(P[3][y]))/wi;
    if(F>best){best=F;by=y;}
  }
  if(besty) *besty=by;
  return best;
}

int main(int argc,char**argv){
  N=atoi(argv[1]); long iters=atol(argv[2]); rs^=(uint64_t)atoll(argv[3])*0x9e3779b97f4a7c15ULL; for(int i=0;i<20;i++) rnd();
  double T0=argc>4?atof(argv[4]):0.01;
  n=N-1; L=1<<(N-2);
  for(int k=0;k<=MAXV;k++) tpow[k]=pow(1/sqrt(7.0),k);
  double thr=3/sqrt(7.0);
  unsigned adj[MAXV]={0};
  for(int u=0;u<N;u++) for(int v=u+1;v<N;v++) if(urand()<0.5){adj[u]|=1u<<v;adj[v]|=1u<<u;}
  for(int v=1;v<N;v++){adj[v-1]|=1u<<v;adj[v]|=1u<<(v-1);} /* add a path: connected start */
  unsigned r=rnd()&((1u<<n)-1);
  double cur=score(adj,r,NULL), best=cur; unsigned badj[MAXV]; memcpy(badj,adj,sizeof adj); unsigned br=r;
  for(long it=0;it<iters;it++){
    double T=T0*(1.0-(double)it/iters)+1e-6;
    unsigned nadj[MAXV]; memcpy(nadj,adj,sizeof adj); unsigned nr=r;
    if(urand()<0.8){ int u=rnd()%N, v=rnd()%N; if(u==v) continue; nadj[u]^=1u<<v; nadj[v]^=1u<<u; }
    else nr^=1u<<(rnd()%n);
    if(!connected(nadj)) continue;
    double s=score(nadj,nr,NULL); if(s<0) continue;
    if(s>=cur || urand()<exp((s-cur)/T)){ memcpy(adj,nadj,sizeof adj); r=nr; cur=s; }
    if(cur>best+1e-12){ best=cur; memcpy(badj,adj,sizeof adj); br=r;
      if(best>thr-1e-9){ printf("NEAR N=%d F=%.12f r=%x rows:",N,best,br); for(int i=0;i<N;i++) printf(" %x",badj[i]); printf("\n"); fflush(stdout);} }
    /* occasional restart from best */
    if(it%200000==199999){ memcpy(adj,badj,sizeof adj); r=br; cur=best; }
  }
  int y; double s=score(badj,br,&y);
  printf("FINAL N=%d best=%.12f (3t=%.12f) r=%x y=%x rows:",N,s,thr,br,y); for(int i=0;i<N;i++) printf(" %x",badj[i]); printf("\n");
  return 0;
}
