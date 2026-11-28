// Positive control for verify.cpp using the public 73-point set in [1,127].
// Compile with c++ -O3 -std=c++20 positive.cpp -o positive
#define main verify76_entry
#include "verify.cpp"
#undef main

int main() {
    constexpr Board witness=(Board(0x7bd8f1ec030308f7ULL)<<64)|0x8dec7bc6f63de37bULL;
    if(count_board(witness)!=73) return 1;
    for(int d=1;4*d<128;++d)
        if(witness&(witness>>d)&(witness>>(2*d))&(witness>>(3*d))&(witness>>(4*d)))return 2;
    prepare_local_ranks(); build21(); fiber::prepare_fiber_projection();
    Board ends=(board_bit(13)-1)|((board_bit(13)-1)<<115);
    for(int p=0;p<2;++p){
        Board opposite=0;
        Mask dense=0,second=0;
        std::array<B,2> quarter_mask{};
        for(int i=0;i<128;++i){
            if((i&1)!=p)opposite|=board_bit(i);
            if(!(witness&board_bit(i)))continue;
            if((i&1)==p){dense|=bit(i/2);quarter_mask[(i/2)%2]|=B(1)<<(i/4);}
            else second|=bit(i/2);
        }
        Board fixed=witness&ends,absent=(~witness)&(ends|opposite);
        Quarter outer(p,fixed,absent),inner(p+2,fixed,absent);
        for(int q=0;q<2;++q){
            auto& list=(q?inner:outer).groups[std::popcount(quarter_mask[q])];
            if(std::find(list.begin(),list.end(),quarter_mask[q])==list.end())return 3;
        }
        for(auto& [partner,first]:conditions(p,0,fixed,absent))
            if((partner&quarter_mask[1])==partner)
                for(auto a:first)if((a&quarter_mask[0])==a)return 4;
        Search s(fixed,absent,p);
        int need=std::popcount(second);
        if(quick_opposite(dense,p,s.yes[1-p],s.no[1-p],need))return 5;
        if(s.exclude_other(dense,need)||s.completion!=second)return 6;
        std::cout<<"Verified "<<std::popcount(dense)<<" primary and "<<need<<" complementary points in parity "<<p<<".\n";
    }
}
