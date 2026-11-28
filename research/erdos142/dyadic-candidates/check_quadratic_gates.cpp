// Exact finite check of the quadratic cells and two prescribed cross-colour shifts.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    constexpr int p = 1000003;
    constexpr std::array<int,4> centers{0,1,5,6};
    for (int d=2; d*d<=p; ++d) assert(p%d!=0);
    int four=0, five=0;
    for (int a:centers) for (int b:centers) for (int c:centers) for (int d:centers) {
        if ((a-3*b+3*c-d)%25!=0) continue;
        ++four;
        assert(a==d && b==c);
        for (int e:centers) {
            if ((b-3*c+3*d-e)%25!=0) continue;
            ++five;
            assert(a==b && a==c && a==d && a==e);
        }
    }
    std::array<std::vector<int>,4> cells;
    for (int x=0; x<p; ++x) {
        std::int64_t q=std::int64_t(x)*x%p;
        for (int i=0; i<4; ++i) {
            auto t=std::abs(25*q-std::int64_t(centers[i])*p);
            auto dist=std::min<std::int64_t>(t,25LL*p-t);
            if (16*dist<p) cells[i].push_back(x);
        }
    }
    std::cout<<"Prime "<<p<<"; four-cell words "<<four<<"; five-cell words "<<five<<"\n";
    for (const auto& cell:cells) std::cout<<cell.size()<<" ";
    std::cout<<"\n";
    for (int i:{0,2}) {
        std::vector<int> hits(p);
        for (int x:cells[i]) for (int y:cells[i+1]) {
            int h=y-x;
            if (h<0) h+=p;
            ++hits[h];
        }
        auto it=std::min_element(hits.begin()+1,hits.end());
        auto mx=*std::max_element(hits.begin()+1,hits.end());
        std::cout<<"Pair "<<centers[i]<<" -> "<<centers[i+1]
                 <<"; nonzero minimum "<<*it<<" at "<<it-hits.begin()
                 <<"; maximum "<<mx<<"\n";
        assert(*it>0 && hits[0]==0);
    }
}
