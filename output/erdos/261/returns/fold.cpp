// Synchronous coalescence check for the continuing folded recurrence.
// At time N start every u with 0 <= u <= N and u = N (mod 2).
// The first output time with one state is an upper bound for coalescence.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using I=std::int64_t;
constexpr size_t block_size=4096;
constexpr I stride=160;
static void advance(I *a,size_t n,I t,I stop){
    for(size_t b=0;b<n;b+=block_size){
        size_t e=std::min(n,b+block_size);
        for(I j=t+1;j<=stop;++j)
            for(size_t i=b;i<e;++i)a[i]=std::abs(2*a[i]-j);
    }
}
int main(int argc,char **argv){
    if(argc!=3)return 2;
    const I N=std::stoll(argv[1]), cap=std::stoll(argv[2]);
    if(N<2||N>2000000000LL||cap<N+stride||cap>(I(1)<<60))return 2;
    I t=N+stride;
    std::vector<I> states;
    std::vector<bool> seen(t/2+1,false);
    I a[block_size];
    for(I lo=N%2;lo<=N;lo+=2*block_size){
        size_t count=std::min<size_t>((N-lo)/2+1,block_size);
        for(size_t i=0;i<count;++i)a[i]=lo+2*static_cast<I>(i);
        advance(a,count,N,t);
        for(size_t i=0;i<count;++i){
            const I x=a[i];
            if(x<0||x>t||x%2!=t%2)return 3;
            if(!seen.at(x/2)){
                seen[x/2]=true;
                states.push_back(x);
            }
        }
    }
    auto report=[&](){
        std::cout<<"index "<<t<<" states "<<states.size();
        if(states.size()<=10)for(I x:states)std::cout<<" "<<x;
        std::cout<<std::endl;
    };
    report();
    size_t prev=states.size();
    while(states.size()>1&&t<cap) {
        I step=std::min(cap-t,std::min<I>((t-N)/5,4194304));
        if(states.size()==2){
            I x=states[0],y=states[1];
            for(I j=t+1;j<=t+step;++j){
                x=std::abs(2*x-j);
                y=std::abs(2*y-j);
                if(x==y){step=j-t;break;}
            }
            states[0]=x;states[1]=y;
        } else advance(states.data(),states.size(),t,t+step);
        t+=step;
        std::sort(states.begin(),states.end());
        states.erase(std::unique(states.begin(),states.end()),states.end());
        if(states.size()*2<=prev||(states.size()<prev&&states.size()<=10)||t==cap){
            report();
            prev=states.size();
        }
    }
    if(states.size()!=1){std::cout<<"INCONCLUSIVE\n";return 1;}
    std::cout<<"COALESCED N="<<N<<" by "<<t<<" value "<<states[0]<<std::endl;
}
