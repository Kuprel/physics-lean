// f(n) = min_{1<k<=n/2} gcd(n, C(n,k)) via Kummer digit sums, pruned by gcd(n,C(n,k)) >= n/gcd(n,k).
// usage: fn N mode   mode 0: records of f(n) log(n)^A / n for A=1.5,2,2.5,3 over n with Q(n) <= log(n)^3
//                    mode 1: for n with Q(n)=P(n) (non prime power): print hits f(n)=n/P(n), summary by omega
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
static int spf[4000001];
static int sdig(long x,int p){int s=0;while(x){s+=x%p;x/=p;}return s;}
int np; int pr[32], ex[32]; long pe[32]; int sn[32];
long gcdl(long a,long b){while(b){long t=a%b;a=b;b=t;}return a;}
long gcdnC(long n,long k,long cap){ long g=1; for(int i=0;i<np;i++){int p=pr[i]; int v=(sdig(k,p)+sdig(n-k,p)-sn[i])/(p-1); int e=v<ex[i]?v:ex[i]; for(int j=0;j<e;j++) g*=p; if(g>=cap) return g;} return g; }
long divs[20000]; int nd;
int cmpd(const void*a,const void*b){long x=*(long*)a,y=*(long*)b;return x<y?1:(x>y?-1:0);}
long fval(long n,long start){ // start: an upper bound (achieved) e.g. n/Q
  nd=0; divs[nd++]=1;
  for(int i=0;i<np;i++){int c=nd; long m=1; for(int j=1;j<=ex[i];j++){m*=pr[i]; for(int t=0;t<c;t++) divs[nd++]=divs[t]*m;}}
  qsort(divs,nd,sizeof(long),cmpd);
  long B=start;
  for(int t=0;t<nd;t++){ long g=divs[t]; if(g==n) continue; if(n/g>=B) continue; // need n/g < B
     for(long k=g;k<=n/2;k+=g){ if(gcdl(k,n)!=g) continue; long v=gcdnC(n,k,B); if(v<B){B=v; if(n/g>=B) break;} } }
  return B;
}
int main(int argc,char**argv){ long N=atol(argv[1]); int mode=atoi(argv[2]);
  for(long i=2;i<=N;i++) if(!spf[i]) for(long j=i;j<=N;j+=i) if(!spf[j]) spf[j]=i;
  double rec[4]={0,0,0,0}; double As[4]={1.5,2,2.5,3};
  long hits_by_omega[16]={0}, cand_by_omega[16]={0};
  for(long n=4;n<=N;n++){ if(spf[n]==n) continue; long x=n; np=0; while(x>1){int p=spf[x]; int e=0; long q=1; while(x%p==0){x/=p;e++;q*=p;} pr[np]=p;ex[np]=e;pe[np]=q;sn[np]=sdig(n,p);np++;}
    long Q=0; int P=0; for(int i=0;i<np;i++){ if(pe[i]>Q)Q=pe[i]; if(pr[i]>P)P=pr[i]; }
    double L=log((double)n);
    if(np==1){ // prime power: f = p
      continue; }
    if(mode==0){ if((double)Q>L*L*L) continue; long f=fval(n,n/Q);
       for(int a=0;a<4;a++){ double v=f*pow(L,As[a])/n; if(v>rec[a]){rec[a]=v; printf("A=%.1f record %.4f at n=%ld f=%ld Q=%ld omega=%d\n",As[a],v,n,f,Q,np);} } }
    else { if(Q!=P) continue; cand_by_omega[np]++; long f=fval(n,n/Q); if(f==n/P){ hits_by_omega[np]++; if(np>=4) printf("hit n=%ld omega=%d P=%d n/P=%ld\n",n,np,P,n/P);} }
  }
  if(mode==1) for(int w=2;w<16;w++) if(cand_by_omega[w]) printf("omega=%d: %ld hits of %ld candidates with Q=P\n",w,hits_by_omega[w],cand_by_omega[w]);
  return 0; }
