/* Representatives of the local-complementation (LC) orbits of connected
 * graphs on N <= 11 vertices, up to isomorphism.  No external libraries.
 *
 * Level N is built from the representatives of level N-1: every connected
 * graph G has a vertex v with G-v connected, and (G*u)-v = (G-v)*u for
 * u != v, so every LC orbit on N vertices contains rep(H) + v for some
 * representative H on N-1 vertices and some nonempty neighbourhood of v.
 *
 * Membership of a graph in the set of graphs seen so far is decided up to
 * isomorphism: colour refinement gives a hash; graphs with equal hash are
 * compared by an exact backtracking isomorphism test.
 *
 * Output per level: lines  "<N> <orbit size> <row masks in hex>".
 * Usage: lcgen Nmax outprefix
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef uint64_t u64;
#define MAXV 16

static u64 mix(u64 x){x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;x^=x>>33;return x;}

static u64 pack(const unsigned *adj,int n){
  u64 c=0; int b=0;
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ if(adj[i]>>j&1) c|=1ULL<<b; b++; }
  return c;
}
static void unpack(u64 c,int n,unsigned *adj){
  int b=0; for(int i=0;i<n;i++) adj[i]=0;
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){ if(c>>b&1){adj[i]|=1u<<j;adj[j]|=1u<<i;} b++; }
}

/* colour refinement until the number of distinct colours is stable */
static int ndistinct(const u64 *col,int n){
  u64 s[MAXV]; memcpy(s,col,n*8);
  for(int i=1;i<n;i++){u64 k=s[i];int j=i-1;while(j>=0&&s[j]>k){s[j+1]=s[j];j--;}s[j+1]=k;}
  int d=1; for(int i=1;i<n;i++) if(s[i]!=s[i-1]) d++; return d;
}
static void refine(const unsigned *adj,int n,u64 *col){
  int d=ndistinct(col,n);
  for(int round=0;round<n;round++){
    u64 nw[MAXV];
    for(int v=0;v<n;v++){ u64 s=0,s2=0; for(int u=0;u<n;u++) if(adj[v]>>u&1){ s+=mix(col[u]); s2+=mix(col[u]^0x9e3779b97f4a7c15ULL);} nw[v]=mix(col[v]*0x100000001b3ULL ^ s ^ mix(s2+1)); }
    memcpy(col,nw,n*8);
    int d2=ndistinct(col,n); if(d2==d) break; d=d2;
  }
}
static void initcol(const unsigned *adj,int n,u64 *col){
  for(int v=0;v<n;v++){ int deg=__builtin_popcount(adj[v]); int tri=0;
    for(int u=0;u<n;u++) if(adj[v]>>u&1) tri+=__builtin_popcount(adj[u]&adj[v]);
    col[v]=mix((u64)deg*1000003ULL+tri+7); }
}
static u64 multiset_hash(const u64 *col,int n){ u64 s=0; for(int v=0;v<n;v++) s+=mix(col[v]^0x1234567ULL); return mix(s^n); }
static int same_multiset(const u64 *a,const u64 *b,int n){
  u64 s[MAXV],t[MAXV]; memcpy(s,a,n*8); memcpy(t,b,n*8);
  for(int i=1;i<n;i++){u64 k=s[i];int j=i-1;while(j>=0&&s[j]>k){s[j+1]=s[j];j--;}s[j+1]=k;}
  for(int i=1;i<n;i++){u64 k=t[i];int j=i-1;while(j>=0&&t[j]>k){t[j+1]=t[j];j--;}t[j+1]=k;}
  return memcmp(s,t,n*8)==0;
}

static int iso_rec(const unsigned *g,const unsigned *h,int n,const u64 *cg,const u64 *ch,int depth){
  /* discrete? */
  if(ndistinct(cg,n)==n){
    int map[MAXV];
    for(int v=0;v<n;v++){ map[v]=-1; for(int w=0;w<n;w++) if(ch[w]==cg[v]){map[v]=w;break;} if(map[v]<0) return 0; }
    for(int v=0;v<n;v++){ unsigned img=0; for(int u=0;u<n;u++) if(g[v]>>u&1) img|=1u<<map[u]; if(img!=h[map[v]]) return 0; }
    return 1;
  }
  /* choose a vertex of g in a non-singleton class (smallest class, ties by colour) */
  int best=-1,bsz=1<<30;
  for(int v=0;v<n;v++){ int sz=0; for(int u=0;u<n;u++) if(cg[u]==cg[v]) sz++; if(sz>1&&(best<0||sz<bsz)){bsz=sz;best=v;} }
  u64 mark=mix(0xabcdefULL+depth*7919ULL);
  for(int w=0;w<n;w++) if(ch[w]==cg[best]){
    u64 a[MAXV],b[MAXV]; memcpy(a,cg,n*8); memcpy(b,ch,n*8);
    a[best]=mark; b[w]=mark; refine(g,n,a); refine(h,n,b);
    if(!same_multiset(a,b,n)) continue;
    if(iso_rec(g,h,n,a,b,depth+1)) return 1;
  }
  return 0;
}
static int isomorphic(const unsigned *g,const unsigned *h,int n){
  u64 a[MAXV],b[MAXV]; initcol(g,n,a); initcol(h,n,b); refine(g,n,a); refine(h,n,b);
  if(!same_multiset(a,b,n)) return 0;
  return iso_rec(g,h,n,a,b,0);
}
static u64 invariant(const unsigned *g,int n){ u64 a[MAXV]; initcol(g,n,a); refine(g,n,a); return multiset_hash(a,n); }

/* hash table of (invariant, packed graph) */
typedef struct { u64 inv, key; } ent;
static ent *tab; static u64 cap,cnt; static int curN;
static void tinit(u64 c){cap=c;cnt=0;tab=calloc(cap,sizeof(ent));if(!tab){fprintf(stderr,"oom\n");exit(1);}}
static void tins_raw(u64 inv,u64 key){ u64 h=mix(inv)&(cap-1); while(tab[h].inv) h=(h+1)&(cap-1); tab[h].inv=inv; tab[h].key=key; cnt++; }
static void tgrow(void){ u64 oc=cap; ent*ot=tab; tinit(oc*2); for(u64 i=0;i<oc;i++) if(ot[i].inv) tins_raw(ot[i].inv,ot[i].key); free(ot); }
/* returns 1 if g was new (and inserts it) */
static int tadd(const unsigned *g){
  u64 inv=invariant(g,curN)|1; /* nonzero */
  u64 h=mix(inv)&(cap-1);
  while(tab[h].inv){
    if(tab[h].inv==inv){ unsigned s[MAXV]; unpack(tab[h].key,curN,s); if(isomorphic(g,s,curN)) return 0; }
    h=(h+1)&(cap-1);
  }
  if(2*(cnt+1)>cap){ tgrow(); return tadd(g); }
  tab[h].inv=inv; tab[h].key=pack(g,curN); cnt++; return 1;
}

static void lc(unsigned *adj,int n,int u){ unsigned nb=adj[u]; for(int i=0;i<n;i++) if(nb>>i&1) adj[i]^=nb&~(1u<<i); }

int main(int argc,char**argv){
  if(argc<3){fprintf(stderr,"usage: lcgen Nmax outprefix\n");return 1;}
  int Nmax=atoi(argv[1]);
  u64 *reps=malloc(8); int nrep=1; { unsigned a[2]={2,1}; reps[0]=pack(a,2); }
  { char fn[512]; snprintf(fn,sizeof fn,"%s%d.txt",argv[2],2); FILE*f=fopen(fn,"w"); fprintf(f,"2 1 2 1\n"); fclose(f);}
  for(int N=3;N<=Nmax;N++){
    curN=N; tinit(1<<16);
    u64 *nr=NULL; int nnr=0,cnr=0; u64 total=0; u64 *q=NULL; u64 qcap=1<<16; q=malloc(qcap*8);
    char fn[512]; snprintf(fn,sizeof fn,"%s%d.txt",argv[2],N); FILE*f=fopen(fn,"w");
    for(int r=0;r<nrep;r++){
      unsigned hh[MAXV]; unpack(reps[r],N-1,hh);
      for(unsigned S=1;S<(1u<<(N-1));S++){
        unsigned a[MAXV]; for(int i=0;i<N-1;i++) a[i]=hh[i]|((S>>i&1)?1u<<(N-1):0); a[N-1]=S;
        if(!tadd(a)) continue;
        u64 qh=0,qt=0; q[qt++]=pack(a,N); u64 size=1;
        while(qh<qt){
          unsigned b[MAXV]; unpack(q[qh++],N,b);
          for(int u=0;u<N;u++){ unsigned d[MAXV]; memcpy(d,b,sizeof(unsigned)*N); lc(d,N,u);
            if(tadd(d)){ if(qt==qcap){qcap*=2;q=realloc(q,qcap*8);} q[qt++]=pack(d,N); size++; } }
        }
        total+=size;
        if(nnr==cnr){cnr=cnr?2*cnr:1024;nr=realloc(nr,cnr*8);} nr[nnr++]=pack(a,N);
        fprintf(f,"%d %llu",N,(unsigned long long)size); for(int i=0;i<N;i++) fprintf(f," %x",a[i]); fprintf(f,"\n");
      }
    }
    fclose(f); free(q);
    fprintf(stderr,"N=%d orbits=%d connected graphs=%llu\n",N,nnr,(unsigned long long)total);
    free(tab); free(reps); reps=nr; nrep=nnr;
  }
  return 0;
}
