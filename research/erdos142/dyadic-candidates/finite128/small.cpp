#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <vector>

using Mask=std::uint64_t;
std::array<int,52> cap{};
std::array<std::vector<Mask>,52> endings;
std::uint64_t nodes;
int n, target;

bool possible(int i, int used, Mask mask) {
    ++nodes;
    if (used >= target) return true;
    if (i == n) return false;
    if (i && used + cap[n-i] < target) return false;
    Mask bit=Mask(1)<<i;
    // The rightmost point n-1 can be assumed present, since this
    // search runs only when target exceeds the proven bound for n-1.
    if (i != n-1 && i && possible(i+1,used,mask)) return true;
    for (Mask rest:endings[i])
        if ((mask & rest)==rest) return false;
    Mask after=mask|bit;
    // Any occupied suffix of [0,i] obeys its own previously proved bound.
    for (int l=1;l<=i+1 && l<n;l++) {
        Mask segment = ((Mask(1)<<l)-1)<<(i+1-l);
        if (std::popcount(after & segment)>cap[l]) return false;
    }
    return possible(i+1,used+1,after);
}

int main() {
    const std::array<int,52> proposed={
        0,1,2,3,4,4,5,6,7,8,8,9,10,11,12,12,13,14,15,16,16,16,16,16,17,18,18,19,20,21,21,22,22,23,24,24,25,26,27,28,28,29,30,31,32,32,32,32,32,33,33,34
    };
    for(int last=0;last<=50;++last)
        for(int d=1;4*d<=last;++d) {
            Mask rest=0;
            for(int k=1;k<=4;++k) rest|=Mask(1)<<(last-k*d);
            endings[last].push_back(rest);
        }
    for(n=1;n<=51;n++) {
        cap[n]=cap[n-1]+1;
        if (cap[n]>proposed[n]) {
            target=proposed[n]+1; nodes=0;
            if (possible(0,0,0)) {
                std::printf("failed n=%d upper=%d\n",n,proposed[n]);
                return 1;
            }
            cap[n]=proposed[n];
            std::printf("derived n=%d upper=%d nodes=%llu\n",n,cap[n],
                (unsigned long long)nodes);
        }
        if(cap[n]!=proposed[n]) return 2;
    }
    std::puts("all 51 upper bounds verified from the five-term constraints");
}
