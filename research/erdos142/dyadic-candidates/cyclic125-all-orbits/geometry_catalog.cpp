// Build the downward-closed sets of size profiles by enumerating local
// configurations through a hereditary search tree, checking edges directly.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
using Mask=uint32_t;
using Row=std::array<int,5>;
constexpr Mask bit(int x){return Mask(1)<<x;}
struct Profiles {
    std::array<std::set<Mask>,25> tails;
    std::array<bool,3125> seen{};
    void edge(Mask m) {
        int end=std::bit_width(m)-1;tails[end].insert(m^bit(end));
    }
    void visit(int start,Mask mask,int code) {
        seen[code]=true;
        constexpr int powers[]={1,5,25,125,625};
        for(int i=start;i<25;++i){
            bool can=true;
            for(auto other:tails[i])if((mask&other)==other){can=false;break;}
            if(can)visit(i+1,mask|bit(i),code+powers[i%5]);
        }
    }
};
int main() {
    Profiles cycle,plane;
    for(int a=0;a<25;++a)for(int d=1;d<25;++d){
        Mask m=0;for(int i=0;i<5;++i)m|=bit((a+i*d)%25);cycle.edge(m);
    }
    for(int i=0;i<5;++i){
        Mask v=0;for(int y=0;y<5;++y)v|=bit(i+5*y);plane.edge(v);
        for(int s=0;s<5;++s){
            Mask line=0;for(int x=0;x<5;++x)line|=bit(x+5*((i+s*x)%5));plane.edge(line);
        }
    }
    cycle.visit(0,0,0);plane.visit(0,0,0);
    for(int i=0;i<3125;++i)std::cout<<i<<" "<<cycle.seen[i]<<" "<<plane.seen[i]<<"\n";
}
