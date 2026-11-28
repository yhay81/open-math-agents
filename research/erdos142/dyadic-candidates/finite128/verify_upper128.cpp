// Exhaustive finite upper bound for five-term-progression-free subsets of [1,128].
// c++ -O3 -std=c++20 verify_upper128.cpp -o verify_upper128 && ./verify_upper128
// Sole external numerical input after replaying small.cpp: r5(115) <= 67 (OEIS A003004).
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using Mask = std::uint64_t;
using Board = unsigned __int128;
using Clause = std::pair<Mask, Mask>;
constexpr int target = 78;
constexpr int ranks[65] = {0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 8, 9, 10, 11, 12, 12, 13, 14, 15, 16, 16, 16, 16, 16, 17, 18, 18, 19, 20, 21, 21, 22, 22, 23, 24, 24, 25, 26, 27, 28, 28, 29, 30, 31, 32, 32, 32, 32, 32, 33, 33, 34, 35, 35, 36, 36, 37, 38, 39, 40, 40, 41, 42, 43, 44};
std::array<unsigned char, 65536> local_rank{};

Mask bit(int position) { return Mask(1) << position; }
Board board_bit(int position) { return Board(1) << position; }
int lo(Mask m) { return std::countr_zero(m); }
int hi(Mask m) { return 63 - std::countl_zero(m); }

void prepare_local_ranks() {
    std::vector<unsigned> aps;
    for (int d = 1; 4*d < 16; ++d)
        for (int a = 0; a+4*d < 16; ++a)
            aps.push_back((1u | 1u<<d | 1u<<(2*d) | 1u<<(3*d) | 1u<<(4*d)) << a);
    for (unsigned m = 1; m < local_rank.size(); ++m) {
        local_rank[m] = std::popcount(m);
        for (unsigned e : aps) if ((m & e) == e) {
            unsigned char cap = 0;
            for (unsigned rest = e; rest; rest &= rest-1)
                cap = std::max(cap, local_rank[m ^ (rest & -rest)]);
            local_rank[m] = cap;
            break;
        }
    }
}

int four_chunk_bound(Mask m) {
    return local_rank[m & 65535] + local_rank[(m>>16) & 65535]
        + local_rank[(m>>32) & 65535] + local_rank[m>>48];
}

// Check all 78/128 endpoint possibilities directly in one-based coordinates.
std::vector<std::pair<Board, Board>> boundary_cases() {
    std::vector<unsigned> patterns;
    for (unsigned m = 0; m < (1u<<13); ++m) {
        if (std::popcount(m) != 11) continue;
        bool legal = true;
        for (int d = 1; 4*d < 13; ++d)
            if (m & (m>>d) & (m>>(2*d)) & (m>>(3*d)) & (m>>(4*d))) legal = false;
        if (legal) patterns.push_back(m);
    }
    if (patterns.size() != 2) throw std::logic_error("boundary pattern count");
    std::vector<std::pair<Board, Board>> cases;
    for (size_t i = 0; i < patterns.size(); ++i)
        for (size_t j = i; j < patterns.size(); ++j) {
            Board yes = 0, no = 0;
            for (int q = 0; q < 13; ++q) {
                ((patterns[i] >> q) & 1 ? yes : no) |= board_bit(q);
                ((patterns[j] >> q) & 1 ? yes : no) |= board_bit(127-q);
            }
            // Every translate of 115 sites contains at most 67 points.
            bool possible = true;
            for (int start=0; start+115<=128; ++start) {
                int outside = 0;
                for (int q=0; q<128; ++q)
                    outside += (q<start || q>=start+115) && !(no & board_bit(q));
                if (outside+67<target) possible = false;
            }
            if (!possible) continue;
            for (int d=1; 4*d<128; ++d) for (int a=0; a+4*d<128; ++a) {
                int count=0;
                Board e=0;
                for (int t=0; t<5; ++t) {auto b=board_bit(a+t*d); e|=b; count+=bool(yes&b);}
                if (count==5) throw std::logic_error("infeasible boundary");
                if (count==4) no |= e & ~yes;
            }
            if (yes & no) throw std::logic_error("inconsistent boundary");
            cases.push_back({yes,no});
        }
    if (cases.size()!=2) throw std::logic_error("endpoint case count");
    return cases;
}

struct Search {
    int parity;
    Mask yes[2]{}, no[2]{};
    std::vector<int> variables;
    std::array<int,64> order{};
    std::array<std::vector<Clause>,64> closing;
    std::array<Mask,65> remaining{};
    std::array<int,65> remaining_cap{};
    Mask initial_block = 0;
    std::vector<Clause> units, pairs;
    std::array<std::uint64_t,65> counts{};
    std::uint64_t undecided = 0;

    Search(Board fixed, Board absent, int p) : parity(p) {
        for (int pos=0; pos<128; ++pos) {
            if (fixed & board_bit(pos)) yes[pos%2] |= bit(pos/2);
            if (absent & board_bit(pos)) no[pos%2] |= bit(pos/2);
        }
        const Mask given = yes[p] | no[p];
        for (int l=0, r=63; l<=r;) {
            if (!(given & bit(l))) variables.push_back(l);
            ++l;
            while (l<=r && (given & bit(r))) --r;
            if (l<=r) variables.push_back(r--);
        }
        if (variables.size() != 64-size_t(std::popcount(given)))
            throw std::logic_error("incomplete enumeration order");
        order.fill(-1);
        for (int i=0; i<int(variables.size()); ++i) order[variables[i]]=i;
        for (int d=1; 4*d<128; ++d) for (int a=0; a+4*d<128; ++a) {
            Mask layer[2]{};
            for (int t=0; t<5; ++t) {
                int pos=a+t*d;
                layer[pos%2] |= bit(pos/2);
            }
            if ((layer[0]&no[0]) || (layer[1]&no[1])) continue;
            Mask primary=layer[p]&~yes[p], other=layer[1-p]&~yes[1-p];
            if (!other) {
                forbid_primary(primary);
            } else if (std::has_single_bit(other)) {
                units.push_back({primary,other});
            } else if (std::popcount(other)==2 && ((lo(other)^hi(other))&1)) {
                pairs.push_back({primary,other});
            }
        }
        for (int i=int(variables.size())-1; i>=0; --i) {
            Mask m=remaining[i+1] | bit(variables[i]);
            remaining[i]=m;
            int l=lo(m), r=hi(m);
            Mask hull=(~Mask(0)<<l) & (~Mask(0)>>(63-r));
            if (r-l+1 > 51) throw std::logic_error("uncertified small rank");
            remaining_cap[i]=std::min(std::popcount(m),ranks[r-l+1]-std::popcount(yes[p]&hull));
        }
    }

    void forbid_primary(Mask m) {
        if (!m) throw std::logic_error("known five-term progression");
        if (std::has_single_bit(m)) { initial_block|=m; return; }
        int last=-1, second=-1;
        for (Mask bits=m; bits; bits&=bits-1) {
            int i=order[lo(bits)];
            if (i<0) throw std::logic_error("missing free variable");
            if (i>last) {second=last; last=i;}
            else if (i>second) second=i;
        }
        Mask last_bit=bit(variables[last]);
        Mask earlier=m ^ last_bit ^ bit(variables[second]);
        closing[second].push_back({earlier,last_bit});
    }

    bool augment(int l, const std::array<Mask,64>& adjacency, Mask& seen,
                 std::array<int,64>& partner) const {
        for (Mask m=adjacency[l]; m; m&=m-1) {
            int r=lo(m);
            if (seen & bit(r)) continue;
            seen |= bit(r);
            if (partner[r]<0 || augment(partner[r],adjacency,seen,partner)) {
                partner[r]=l;
                return true;
            }
        }
        return false;
    }

    bool exclude_other(Mask chosen, int need) const {
        Mask unavailable=no[1-parity];
        for (auto [condition, point]:units)
            if ((chosen&condition)==condition) unavailable|=point;
        Mask available=~unavailable;
        int capacity=std::popcount(available);
        if (capacity<need || four_chunk_bound(available)<need) return true;
        std::array<Mask,64> adjacency{};
        Mask used=unavailable;
        int greedy=0;
        for (auto [condition, edge]:pairs) {
            if ((edge&unavailable) || (chosen&condition)!=condition) continue;
            if (!(used&edge)) {
                used|=edge;
                if (capacity-++greedy<need) return true;
            }
            int l=lo(edge),r=hi(edge);
            if (l&1) std::swap(l,r);
            adjacency[l]|=bit(r);
        }
        std::array<int,64> partner;
        partner.fill(-1);
        for (int l=0; l<64; l+=2) {
            Mask seen=0;
            if (augment(l,adjacency,seen,partner) && --capacity<need) return true;
        }
        return false;
    }

    void enumerate(int i,Mask chosen,int count,Mask blocked) {
        if (count+remaining_cap[i] < target/2) return;
        if (i==int(variables.size())) {
            ++counts[count];
            if (!exclude_other(chosen,target-count)) ++undecided;
            return;
        }
        Mask available=remaining[i]&~blocked;
        if (count+std::popcount(available)<target/2 || count+four_chunk_bound(available)<target/2) return;
        Mask x=bit(variables[i]);
        if (!(blocked&x)) {
            Mask more=blocked;
            for (auto [condition,last]:closing[i])
                if ((chosen&condition)==condition) more |= last;
            enumerate(i+1,chosen|x,count+1,more);
        }
        enumerate(i+1,chosen,count,blocked);
    }
};

int main() {
    prepare_local_ranks();
    auto cases=boundary_cases();
    std::uint64_t failed=0;
    for (size_t c=0; c<cases.size(); ++c) for (int p=0; p<2; ++p) {
        Search s(cases[c].first,cases[c].second,p);
        s.enumerate(0,0,std::popcount(s.yes[p]),s.initial_block);
        std::cout << "Case " << c+1 << ", " << (p==0?"odd":"even") << " positions:";
        for (int n=39;n<=64;++n) if (s.counts[n]) std::cout << " " << n << "=" << s.counts[n];
        std::cout << ", unresolved=" << s.undecided << std::endl;
        failed+=s.undecided;
    }
    if (failed) return EXIT_FAILURE;
    std::cout << "Certified r_5(128) <= 77, conditional on the cited interval bounds.\n";
    return EXIT_SUCCESS;
}
