// List every k-AP-free L-subset of {0,...,n-1}, n<=32, once.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using Mask = uint32_t;
int n, k, target;
std::vector<Mask> new_edges[32];
void search(int pos, Mask chosen, int left) {
    if (!left) { std::cout << chosen << '\n'; return; }
    if (n-pos < left) return;
    for (int i=pos; i<=n-left; ++i) {
        const bool bad = std::any_of(new_edges[i].begin(),new_edges[i].end(),
            [=](Mask edge){ return (chosen & edge)==edge; });
        if (!bad) search(i+1,chosen | (Mask(1)<<i),left-1);
    }
}
int main(int argc, char** argv) {
    if (argc!=4) return 1;
    n=std::atoi(argv[1]); k=std::atoi(argv[2]); target=std::atoi(argv[3]);
    if (n<1 || n>32 || k<3 || target<0 || target>n) return 1;
    for (int end=0; end<n; ++end)
        for (int d=1; (k-1)*d<=end; ++d) {
            Mask tail=0;
            for (int j=1; j<k; ++j) tail |= Mask(1)<<(end-j*d);
            new_edges[end].push_back(tail);
        }
    search(0,0,target);
}
