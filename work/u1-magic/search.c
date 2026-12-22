/* Exhaustive U1 search over graph states (one per LC orbit), every choice of
 * output (reference) vertex, every reflection pattern and every syndrome.
 *
 * Input qubits carry corner states (I + t(sx X + sy Y + sz Z))/2, t = 1/sqrt 7.
 * Every corner is a Pauli conjugate of T = (+,+,+) or T' = (+,+,-); the
 * reflection pattern r chooses T or T' per input, the syndrome (a character
 * of the code stabiliser group) supplies the Pauli part.  The protocol beats
 * the five-qubit threshold iff |W_X|+|W_Y|+|W_Z| > 3t W_I with W_I > 0.
 *
 * Arithmetic is exact: W * 7^(n/2) = P + Q sqrt 7 with integers P, Q.
 *
 * Usage: search <graphfile> [mode]
 *   mode 0 (default): lines "<N> <size> <hex rows>" (output of lcgen)
 *   mode 1: argument is N; enumerate ALL labelled connected graphs on N
 *           vertices (validation of the LC reduction, small N only)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>

typedef int64_t i64; typedef __int128 i128;
#define MAXV 16

static double gbest=-1; static long long nstrict=0, nequal=0, nevals=0;
static unsigned gbest_adj[MAXV]; static int gbest_N, gbest_ref; static unsigned gbest_r; static unsigned gbest_y;

/* sign of a + b sqrt7 */
static int sgn7(i64 a,i64 b){
  if(a>=0&&b>=0) return (a||b)?1:0;
  if(a<=0&&b<=0) return -1;
  i128 A=(i128)a*a, B=(i128)7*b*b;
  if(a>0) return A>B?1:(A<B?-1:0);
  return B>A?1:(B<A?-1:0);
}

static void wht(i64 *v,int L){
  for(int h=1;h<L;h<<=1) for(int i=0;i<L;i+=2*h) for(int j=i;j<i+h;j++){ i64 x=v[j],y=v[j+h]; v[j]=x+y; v[j+h]=x-y; }
}

static i64 pow7[40];

static void evaluate(const unsigned *adj,int N,int ref){
  int n=N-1; unsigned all=(N==32)?~0u:((1u<<N)-1); unsigned inmask=all&~(1u<<ref);
  if(!adj[ref]) return;
  int w=__builtin_ctz(adj[ref]);
  /* basis of the code stabiliser group G_I in subset space */
  unsigned basis[MAXV]; int nb=0;
  for(int v=0;v<N;v++){ if(v==ref||v==w) continue; basis[nb++]= (adj[ref]>>v&1) ? ((1u<<v)|(1u<<w)) : (1u<<v); }
  int L=1<<nb; /* nb = N-2 */
  unsigned ell[4]={0u,1u<<ref,(1u<<ref)|(1u<<w),1u<<w}; /* I, X, Y, Z */
  /* per coset and element: sign c, weight k, zmask */
  static int C[4][1<<14], K[4][1<<14]; static unsigned ZM[4][1<<14];
  for(int q=0;q<4;q++){
    unsigned a=ell[q];
    for(int x=0;x<L;x++){
      if(x){ int b=__builtin_ctz(x); (void)b; }
      unsigned aa=ell[q]; for(int b=0;b<nb;b++) if(x>>b&1) aa^=basis[b];
      a=aa;
      unsigned z=0; int e2=0,odd=0;
      for(int v=0;v<N;v++) if(a>>v&1){ z^=adj[v]; int d=__builtin_popcount(adj[v]&a); e2+=d; odd+=d&1; }
      int sign=(((e2/2)+(odd/2))&1)?-1:1;
      /* sanity: reference label must match the coset */
      int xr=a>>ref&1, zr=z>>ref&1; int lab = xr? (zr?2:1) : (zr?3:0);
      if(lab!=q){ fprintf(stderr,"coset bug\n"); exit(2); }
      C[q][x]=sign; K[q][x]=__builtin_popcount((a|z)&inmask); ZM[q][x]=(z&~a)&inmask;
    }
  }
  /* inputs in increasing vertex order: map reflection bits to vertex masks */
  int inv_[MAXV]; int ni=0; for(int v=0;v<N;v++) if(v!=ref) inv_[ni++]=v;
  static i64 P[4][1<<14], Q[4][1<<14];
  for(unsigned r=0;r<(1u<<n);r++){
    unsigned rm=0; for(int i=0;i<n;i++) if(r>>i&1) rm|=1u<<inv_[i];
    for(int q=0;q<4;q++){
      for(int x=0;x<L;x++){
        int s=C[q][x]*((__builtin_popcount(rm&ZM[q][x])&1)?-1:1);
        int k=K[q][x]; int d=n-k;
        if(d%2==0){ P[q][x]=s*pow7[d/2]; Q[q][x]=0; } else { P[q][x]=0; Q[q][x]=s*pow7[(d-1)/2]; }
      }
      wht(P[q],L); wht(Q[q],L);
    }
    for(int y=0;y<L;y++){
      nevals++;
      if(sgn7(P[0][y],Q[0][y])<=0) continue; /* need positive acceptance */
      i64 sp=0,sq=0;
      for(int q=1;q<4;q++){ int s=sgn7(P[q][y],Q[q][y]); sp+=s*P[q][y]; sq+=s*Q[q][y]; }
      /* 7(sp + sq sqrt7) vs 3 sqrt7 (P0 + Q0 sqrt7) = 21 Q0 + 3 P0 sqrt7 */
      i64 alpha=7*sp-21*Q[0][y], beta=7*sq-3*P[0][y];
      int c=sgn7(alpha,beta);
      double s7=sqrt(7.0);
      double F=(double)(sp+sq*s7)/(double)(P[0][y]+Q[0][y]*s7);
      if(F>gbest){ gbest=F; memcpy(gbest_adj,adj,sizeof(unsigned)*N); gbest_N=N; gbest_ref=ref; gbest_r=r; gbest_y=y; }
      if(c>0){ nstrict++; if(nstrict<=20){ printf("STRICT N=%d ref=%d r=%x y=%x F=%.12f rows:",N,ref,r,y,F); for(int i=0;i<N;i++) printf(" %x",adj[i]); printf("\n"); fflush(stdout);} }
      else if(c==0) nequal++;
    }
  }
}

static int connected(const unsigned *adj,int N){
  unsigned seen=1, fr=1; while(fr){ unsigned nf=0; for(int v=0;v<N;v++) if(fr>>v&1) nf|=adj[v]; nf&=~seen; seen|=nf; fr=nf; }
  return seen==((1u<<N)-1);
}

int main(int argc,char**argv){
  pow7[0]=1; for(int i=1;i<40;i++) pow7[i]=pow7[i-1]*7;
  int mode=argc>2?atoi(argv[2]):0;
  long long ngraphs=0;
  if(mode==0){
    FILE*f=fopen(argv[1],"r"); if(!f){perror("open");return 1;}
    int N; unsigned long long size;
    while(fscanf(f,"%d %llu",&N,&size)==2){
      unsigned adj[MAXV]; for(int i=0;i<N;i++) if(fscanf(f,"%x",&adj[i])!=1) return 3;
      int only=argc>3?atoi(argv[3]):-1;
      for(int ref=0;ref<N;ref++) if(only<0||ref==only) evaluate(adj,N,ref);
      ngraphs++;
    }
  } else {
    int N=atoi(argv[1]); int E=N*(N-1)/2;
    for(unsigned long long m=0;m<(1ULL<<E);m++){
      unsigned adj[MAXV]={0}; int b=0;
      for(int i=0;i<N;i++) for(int j=i+1;j<N;j++){ if(m>>b&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} b++; }
      if(!connected(adj,N)) continue;
      ngraphs++;
      for(int ref=0;ref<N;ref++) evaluate(adj,N,ref);
    }
  }
  printf("graphs=%lld evals=%lld best F=%.15f (3t=%.15f) strict=%lld equal=%lld\n",ngraphs,nevals,gbest,3/sqrt(7.0),nstrict,nequal);
  printf("best at N=%d ref=%d r=%x y=%x rows:",gbest_N,gbest_ref,gbest_r,gbest_y); for(int i=0;i<gbest_N;i++) printf(" %x",gbest_adj[i]); printf("\n");
  return 0;
}
