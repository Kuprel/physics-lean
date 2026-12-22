// Independent sufficient check for Erdos 261(ii). Compile with C++17.
// The first pass uses an overestimate obtained from the last h binary digits.
// Thereafter track signed discrepancies s=2*r-(j+2), after index j.
// For s=-1 the next step finishes. For s>=0 choose the next term.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <ctime>
using namespace std;
using S=int64_t;
constexpr S H=20;
constexpr S M=S(1)<<H;
constexpr size_t B=8192;

static void advance_all(S* a,size_t len,S start,S count) {
    for(size_t block=0;block<len;block+=B){
        size_t last=min(block+B,len);
        for(S j=start+1;j<=start+count;++j)
            for(size_t i=block;i<last;++i){
                S v=a[i];
                a[i]=2*v+(v>=-1?-j:j);
            }
    }
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    const S N=stoll(argv[1]),end=stoll(argv[2]);
    if(N<=H||N>2000000000LL||end<=N||end>(S(1)<<60))return 2;
    // At cutoff N all earlier starts have residuals in [0,N).
    vector<S> res(1,0);
    for(S j=N-H+1;j<=N;++j){
        S m=S(1)<<(j-(N-H));
        vector<S> tmp;
        for(S x:res){
            tmp.push_back(2*x);
            tmp.push_back((2*x-j%m+m)%m);
        }
        sort(tmp.begin(),tmp.end());
        tmp.erase(unique(tmp.begin(),tmp.end()),tmp.end());
        res.swap(tmp);
    }
    cout<<"cutoff "<<N<<" residues "<<res.size()<<"/"<<M<<endl;
    vector<S> v; S a[B];size_t len=0;
    S span=min<S>(end-N, max<S>(80,N/3000000));
    S t=N+span;
    size_t trigger=1500000;
    auto flush=[&](){
        advance_all(a,len,N,span);
        for(size_t i=0;i<len;i++)if(a[i]!=-t-2)v.push_back(a[i]);
        len=0;
        if(v.size()>=trigger){
            sort(v.begin(),v.end());
            v.erase(unique(v.begin(),v.end()),v.end());
            trigger=v.size()+max<size_t>(v.size(),1500000);
        }
    };
    S candidates=0;
    for(S block=0;block<N;block+=M)for(S x:res){
        S r=block+x;
        if(r==0||r>=N)continue;
        a[len++]=2*r-N-2;
        ++candidates;
        if(len==B)flush();
    }
    flush();
    sort(v.begin(),v.end());
    v.erase(unique(v.begin(),v.end()),v.end());
    cout<<"candidates "<<candidates<<", live "<<v.size()<<" at "<<t<<endl;
    size_t lastsize=v.size();
    while(!v.empty()&&t<end){
        S step=min(end-t,min<S>(5000000,(t-N)/3+1));
        if(v.size()==1){
            S x=v[0];
            for(S j=t+1;j<=t+step;++j){
                if(x==-1){step=j-t; x= -j-2; break;}
                x=2*x+(x<0?j:-j);
            }
            v[0]=x;
        }else advance_all(v.data(),v.size(),t,step);
        t+=step;
        sort(v.begin(),v.end());
        v.erase(unique(v.begin(),v.end()),v.end());
        if(!v.empty()&&v.front()==-t-2)v.erase(v.begin());
        if(!v.empty()&&(v.front() < -t||v.back()>t)){cerr<<"bad range\n";return 3;}
        if(v.size()*4<=lastsize||(v.size()<=5&&v.size()<lastsize)){
            cout<<"index "<<t<<" live "<<v.size();
            if(v.size()<=5)for(auto s:v)cout<<" "<<s;
            cout<<" CPU "<<double(clock())/CLOCKS_PER_SEC<<endl;
            lastsize=v.size();
        }
    }
    if(!v.empty()){cout<<"INCONCLUSIVE "<<N<<endl;return 1;}
    cout<<"PASS all starts up to "<<N-H<<" by index "<<t<<endl;
}
