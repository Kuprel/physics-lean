// Signed interior orbit starting on the positive sheet at a given time.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
int main(int argc,char**argv){
    using I=std::int64_t;
    if(argc!=4)return 2;
    I t=std::stoll(argv[1]), s=std::stoll(argv[2]), cap=std::stoll(argv[3]);
    if(t<0||t>=cap||cap>(I(1)<<60)||s<0||s>t||(t-s)%2!=0)return 2;
    for(I j=t+1;j<=cap;++j){
        s=2*s+(s>=0?-j:j);
        if(std::abs(s)<=1)std::cout<<j<<" "<<s<<std::endl;
    }
    std::cout<<"cutoff "<<cap<<" final "<<s<<std::endl;
}
