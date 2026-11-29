// Independent cardinality counts of each projected quarter. Inputs are
// its sites and forbidden edges. The search follows optional points in
// decreasing coordinate order and forbids forming any completed edge.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Mask=std::uint32_t;
struct Enumerator {
    std::array<std::vector<Mask>,32> first;
    std::array<std::uint64_t,33> counts{};
    int minimum;
    void visit(Mask optional,Mask chosen) {
        if(std::popcount(optional|chosen)<minimum)return;
        if(!optional){++counts[std::popcount(chosen)];return;}
        int index=31-std::countl_zero(optional);
        Mask slot=Mask{1}<<index;
        optional^=slot;
        visit(optional,chosen);
        if(std::none_of(first[index].begin(),first[index].end(),
             [chosen](Mask rest){return (chosen&rest)==rest;}))
            visit(optional,chosen|slot);
    }
};
int main(){
    Mask fixed,optional;
    int minimum,number;
    while(std::cin>>minimum>>fixed>>optional>>number){
        Enumerator e;
        e.minimum=minimum;
        bool impossible=false;
        for(int i=0;i<number;++i){
            Mask edge;std::cin>>edge;
            edge&=~fixed;
            if(edge&~optional) return 2;
            if(!edge){impossible=true;continue;}
            int first=std::countr_zero(edge);
            e.first[first].push_back(edge^(Mask{1}<<first));
        }
        if(!impossible)e.visit(optional,fixed);
        for(auto c:e.counts)std::cout<<c<<' ';
        std::cout<<'\n';
    }
}
