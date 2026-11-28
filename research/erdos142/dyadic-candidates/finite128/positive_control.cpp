// Check the certificate machinery against 400 independently constructed legal sets.
// c++ -O3 -std=c++20 positive_control.cpp -o positive_control && ./positive_control
#define main verify_upper128_entry
#include "verify_upper128.cpp"
#undef main
#include <numeric>
#include <random>

bool has_progression(Board s) {
    for (int d=1; 4*d<128; ++d)
        if (s & (s>>d) & (s>>(2*d)) & (s>>(3*d)) & (s>>(4*d))) return true;
    return false;
}

int main() {
    prepare_local_ranks();
    std::mt19937 gen(128005);
    int checked=0, greatest=0;
    for (auto [fixed,absent]:boundary_cases()) {
        for (int p=0;p<2;++p) {
            Search s(fixed,absent,p);
            for (int sample=0;sample<100;++sample) {
                std::array<int,128> positions;
                std::iota(positions.begin(),positions.end(),0);
                std::shuffle(positions.begin(),positions.end(),gen);
                Board a=fixed;
                for (int i:positions) if (!(board_bit(i)&absent) && !has_progression(a|board_bit(i))) a|=board_bit(i);
                if (has_progression(a)) return 1;
                Mask exact[2]{};
                for (int i=0;i<128;++i) if (a&board_bit(i)) exact[i%2]|=bit(i/2);
                Mask chosen=0, blocked=s.initial_block;
                int n=std::popcount(s.yes[p]), need=std::popcount(exact[p]);
                for (int i=0;i<int(s.variables.size());++i) {
                    Mask available=s.remaining[i]&~blocked;
                    if (n+s.remaining_cap[i]<need || n+four_chunk_bound(available)<need) return 2;
                    Mask v=bit(s.variables[i]);
                    if (v&exact[p]) {
                        if (v&blocked) return 3;
                        for (auto [condition,last]:s.closing[i]) if ((chosen&condition)==condition) blocked|=last;
                        chosen|=v;
                        ++n;
                    }
                }
                if (n!=need || s.exclude_other(chosen,std::popcount(exact[1-p]))) return 4;
                greatest=std::max(greatest,n+std::popcount(exact[1-p]));
                ++checked;
            }
        }
    }
    std::cout<<checked<<" compatible legal sets survived both the primary and complementary bounds; largest size "<<greatest<<"\n";
}
