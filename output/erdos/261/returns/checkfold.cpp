// Check the coalescence and the first later zero using ordinary positive remainders.
// We test all residuals r=1,...,N+1 at N.  Keep the interior successor at equality.
// If r and N+2-r are both present, symmetry lets us retain only the smaller one.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <string>
using U=std::uint64_t;
constexpr size_t block=8192;
static void move_states(U *states,size_t count,U t,U to){
    for(size_t k=0;k<count;k+=block){
        size_t last=std::min(k+block,count);
        for(U j=t+1;j<=to;++j)for(size_t i=k;i<last;++i){
            U a=2*states[i];
            states[i]=a>j?a-j:a;
        }
        for(size_t i=k;i<last;++i)
            states[i]=std::min(states[i],to+2-states[i]);
    }
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    U N=std::stoull(argv[1]),K=std::stoull(argv[2]),T=std::stoull(argv[3]);
    if(N<2||N>2000000000ULL||K<=N+512||T<K||T>(U(1)<<60))return 2;
    U t=N+256, a[block];
    std::vector<U> v;
    std::vector<bool> seen(t/2+2);
    for(U lo=1;lo<=(N+2)/2;lo+=block){
        size_t n=std::min<U>(block,(N+2)/2+1-lo);
        for(size_t i=0;i<n;++i)a[i]=lo+i;
        move_states(a,n,N,t);
        for(size_t i=0;i<n;++i){
            if(!a[i]||a[i]>(t+2)/2)return 3;
            if(!seen.at(a[i])){seen[a[i]]=true;v.push_back(a[i]);}
        }
    }
    std::cout<<"initial reduction "<<t<<" states "<<v.size()<<std::endl;
    while(t<K){
        U to=t+std::min(K-t,std::min<U>((t-N)/3,8388608));
        move_states(v.data(),v.size(),t,to);
        std::sort(v.begin(),v.end());
        v.erase(std::unique(v.begin(),v.end()),v.end());
        t=to;
    }
    std::cout<<"at "<<t<<" states "<<v.size()<<" r "<<v.front()<<" folded "<<t+2-2*v.front()<<std::endl;
    if(v.size()!=1)return 1;
    U x=v.front();
    for(U j=t+1;j<=T;++j) {
        U y=2*x;
        x=y>j?y-j:y;
        if(2*x>=j+1&&2*x<=j+3)std::cout<<j<<" r "<<x<<std::endl;
    }
    if(2*x!=T+2)return 1;
    std::cout<<"CENTER "<<T<<" ALL INTERIOR STARTS AT "<<N<<std::endl;
}
