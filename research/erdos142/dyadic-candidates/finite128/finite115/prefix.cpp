// Independently certify successive upper bounds for r_5, with no external premises.
// Any numeric proposal is checked by a complete exclude-the-next-size search.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using Bits = unsigned __int128;
using U64 = std::uint64_t;
int count(Bits w) { return std::popcount(U64(w)) + std::popcount(U64(w>>64)); }
Bits one(int i) { return Bits(1)<<i; }
Bits low(int length) {return length==128 ? ~Bits(0) : one(length)-1;}
struct Cert {
    int n=0, target=0;
    std::array<int,129> cap{};
    std::array<std::vector<int>,128> steps;
    std::array<unsigned char,1<<16> local_rank{};
    std::uint64_t nodes=0;
    Cert() {
        for (unsigned shape=1;shape<local_rank.size();++shape) {
            int best=std::popcount(shape);
            for(int d=1;4*d<16;++d) {
                unsigned hit=shape&(shape>>d)&(shape>>(2*d))&(shape>>(3*d))&(shape>>(4*d));
                if (!hit) continue;
                hit&=-hit; best=0;
                for(int j=0;j<5;++j)best=std::max(best,int(local_rank[shape^(hit<<(j*d))]));
                break;
            }
            local_rank[shape]=best;
        }
    }
    int chunks(Bits sites,int len) {
        int v=0;
        while(len>0){v+=local_rank[std::uint16_t(sites)];sites>>=16;len-=16;}
        return v;
    }
    bool dfs(int i,int used,Bits past,Bits blocked) {
        ++nodes;
        if (used>=target) return true;
        while(i<n && (one(i)&blocked))++i;
        if(i==n || (i>0 && used+cap[n-i]<target))return false;
        Bits free=(~blocked>>i)&low(n-i);
        int need=target-used;
        if(count(free)<need || chunks(free,n-i)<need)return false;
        if(n-i>=24 && local_rank[std::uint8_t(free)]+chunks(free>>8,n-i-8)<need)return false;
        Bits chosen=past|one(i), new_blocked=blocked;
        for(int d:steps[i]) {
            if((chosen&one(i-d)) && (chosen&one(i-2*d)) && (chosen&one(i-3*d)))
                new_blocked|=one(i+d);
        }
        if(!(new_blocked&one(n-1)) && dfs(i+1,used+1,chosen,new_blocked))return true;
        return i!=0 && i!=n-1 && dfs(i+1,used,past,blocked);
    }
    bool check(int length,int candidate) {
        n=length;target=candidate+1;nodes=0;
        if(cap[n-1]+1<candidate)return false;
        if(cap[n-1]+1==candidate){cap[n]=candidate;return true;}
        if(candidate!=cap[n-1])return false;
        for(int i=0;i<n;i++){
            steps[i].clear();
            for(int d=1;3*d<=i && i+d<n;d++)steps[i].push_back(d);
        }
        if(dfs(0,0,0,0))return false;
        cap[n]=candidate;return true;
    }
};
int main(int argc,char**argv){
    int max=argc>1?std::stoi(argv[1]):115, n, v;Cert cert;int next=1;
    if(max<1 || max>128)return 2;
    while(std::cin>>n>>v && n<=max){
        auto start=std::chrono::steady_clock::now();
        if(n!=next++ || !cert.check(n,v)){std::cerr<<"Failed "<<n<<std::endl;return 1;}
        std::chrono::duration<double> elapsed=std::chrono::steady_clock::now()-start;
        std::cout<<n<<" "<<v<<" nodes="<<cert.nodes<<" elapsed="<<elapsed.count()<<std::endl;
    }
    return next-1==max?0:2;
}
