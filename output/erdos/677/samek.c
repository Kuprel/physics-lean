// same-length collisions M(n,k)=M(m,k), m>=n+k, for 3<=k<=K, 0<=n<=N, via exact residues of M mod two 61-bit primes.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static int *spf;
static const u64 P1=2305843009213693951ULL, P2=4611686018427387847ULL; // 2^61-1 and a 62-bit prime
u64 mulm(u64 a,u64 b,u64 m){return (u64)((u128)a*b%m);}
typedef struct{u64 h1,h2; long n;} E;
int cmpE(const void*a,const void*b){const E*x=a,*y=b; if(x->h1!=y->h1) return x->h1<y->h1?-1:1; if(x->h2!=y->h2) return x->h2<y->h2?-1:1; return x->n<y->n?-1:(x->n>y->n);}
int main(int argc,char**argv){ int K=atoi(argv[1]); long N=atol(argv[2]); long LIM=N+K+2;
 spf=calloc(LIM+1,sizeof(int)); for(long i=2;i<=LIM;i++) if(!spf[i]) for(long j=i;j<=LIM;j+=i) if(!spf[j]) spf[j]=i;
 E*arr=malloc(sizeof(E)*(N+1)); int pp[4096]; int pe[4096]; long pq[4096];
 for(int k=3;k<=K;k++){
  for(long n=0;n<=N;n++){ int np=0;
    for(int i=1;i<=k;i++){ long x=n+i; while(x>1){ int p=spf[x]; int e=0; long q=1; while(x%p==0){x/=p;e++;q*=p;}
        int f=-1; for(int t=0;t<np;t++) if(pp[t]==p){f=t;break;} if(f<0){pp[np]=p;pe[np]=e;pq[np]=q;np++;} else if(e>pe[f]){pe[f]=e;pq[f]=q;} } }
    u64 h1=1,h2=1; for(int t=0;t<np;t++){ h1=mulm(h1,(u64)pq[t]%P1,P1); h2=mulm(h2,(u64)pq[t]%P2,P2);} arr[n].h1=h1;arr[n].h2=h2;arr[n].n=n; }
  qsort(arr,N+1,sizeof(E),cmpE); long hits=0;
  for(long i=0;i<N;){ long j=i; while(j+1<=N && arr[j+1].h1==arr[i].h1 && arr[j+1].h2==arr[i].h2) j++;
     if(j>i){ for(long a=i;a<=j;a++) for(long b=a+1;b<=j;b++){ long n1=arr[a].n,n2=arr[b].n; long lo=n1<n2?n1:n2, hi=n1<n2?n2:n1; printf("k=%d collision n=%ld m=%ld %s\n",k,lo,hi, hi>=lo+k?"DISJOINT":"overlap"); hits++; } }
     i=j+1; }
  fprintf(stderr,"k=%d done, %ld collisions\n",k,hits); }
}
