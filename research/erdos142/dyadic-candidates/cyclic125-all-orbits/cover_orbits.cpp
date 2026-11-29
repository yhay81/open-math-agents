// Independently enumerate all saturated-cell supports in Z/25 that can
// accommodate 65 sites after imposing the five cyclic row bounds.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>

using Mask = uint32_t;
constexpr Mask full = (Mask(1) << 25) - 1;
constexpr Mask bit(int i) { return Mask(1) << i; }

int main() {
    std::array<std::set<Mask>,25> ending;
    for (int a=0;a<25;++a) for (int step=1;step<25;++step) {
        Mask ap=0;
        for (int i=0;i<5;++i) ap |= bit((a+i*step)%25);
        const int last=std::bit_width(ap)-1;
        ending[last].insert(ap^bit(last));
    }
    std::array<Mask,5> columns{};
    for (int x=0;x<25;++x) columns[x%5] |= bit(x);
    std::vector<uint8_t> free(full+1),visited(full+1);
    free[0]=1;
    // best[h][s] is initially the exact-support maximum, then the maximum
    // with heavy cells precisely h and occupied cells contained in s.
    int best[32][32];
    for (auto& row:best) std::fill(std::begin(row),std::end(row),-1000);
    best[0][0]=0;
    for (Mask m=1;m<=full;++m) {
        const int last=std::bit_width(m)-1;
        const Mask rest=m^bit(last);
        if (!free[rest]) continue;
        const bool bad=std::any_of(ending[last].begin(),ending[last].end(),
                                  [&](Mask e){ return (rest&e)==e; });
        if (bad) continue;
        free[m]=1;
        int h=0,s=0;
        for (int i=0;i<5;++i) {
            const int n=std::popcount(m&columns[i]);
            assert(n<=4);
            if (n==4) h|=1<<i;
            if (n>0) s|=1<<i;
        }
        // This observation is optional; the subsequent orbit enumeration
        // also processes supports smaller than five.
        assert(std::popcount(m)<=12+std::popcount(static_cast<unsigned>(h)));
        best[h][s]=std::max(best[h][s],std::popcount(m));
    }
    for (int s=0;s<32;++s) for (int h=0;h<32;++h)
        for (int i=0;i<5;++i) if (s&(1<<i))
            best[h][s]=std::max(best[h][s],best[h][s^(1<<i)]);
    std::vector<std::array<Mask,25>> maps;
    for (int t=0;t<25;++t) for (int u=1;u<25;++u) if (u%5) {
        auto& map=maps.emplace_back();
        for (int z=0;z<25;++z) map[z]=bit((u*z+t)%25);
    }
    int representatives=0;
    for (Mask h=0;h<=full;++h) {
        if (!free[h] || visited[h]) continue;
        Mask allowed=h;
        for (Mask v=full^h;v;v&=v-1) {
            const Mask next=v & -v;
            if (free[h|next]) allowed|=next;
        }
        std::array<int,5> cap{};
        for (int g=0;g<5;++g) {
            int heavies=0,support=0;
            for (int i=0;i<5;++i) {
                if (h&bit(g+5*i)) heavies|=1<<i;
                if (allowed&bit(g+5*i)) support|=1<<i;
            }
            cap[g]=best[heavies][support];
        }
        int total=0;
        for (int v:cap) total+=v;
        if (total<65) continue;
        for (const auto& map:maps) {
            Mask image=0;
            for (Mask v=h;v;v&=v-1) image|=map[std::countr_zero(v)];
            visited[image]=1;
        }
        std::cout<<h<<' '<<allowed;
        for (int v:cap) std::cout<<' '<<v;
        std::cout<<'\n';
        ++representatives;
    }
    std::cerr<<"eligible affine orbits "<<representatives<<'\n';
}
