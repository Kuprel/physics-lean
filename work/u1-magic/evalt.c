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
  /* evalt t hexrows... : ref = vertex 0, max over all r and y */
  double t=atof(argv[1]); N=argc-2; n=N-1; L=1<<(N-2);
  unsigned adj[MAXV]={0}; for(int i=0;i<N;i++) adj[i]=strtoul(argv[2+i],0,16);
  for(int k=0;k<=MAXV;k++) tpow[k]=pow(t,k);
  double best=-1; unsigned br=0; int by=0;
  for(unsigned r=0;r<(1u<<n);r++){ int y; double s=score(adj,r,&y); if(s>best){best=s;br=r;by=y;} }
  printf("t=%.4f best=%.10f r=%x y=%x\n",t,best,br,by); return 0;
}
