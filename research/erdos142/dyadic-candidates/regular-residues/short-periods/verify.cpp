#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

using Mask = std::uint64_t;
Mask bit(int i) { return Mask{1} << i; }

struct IndependentSetSearch {
    int n, target;
    std::vector<Mask> edges;
    std::uint64_t nodes = 0;

    IndependentSetSearch(int n, int target, bool cyclic, int shorter_unit_run)
        : n(n), target(target) {
        std::set<Mask> distinct;
        auto append = [&](int length, bool unit_only) {
            for (int step = 1; step < n; ++step) {
                if (unit_only && std::gcd(step, n) != 1) continue;
                for (int start = 0; start < n; ++start) {
                    if (!cyclic && start + (length - 1) * step >= n) continue;
                    Mask edge = 0;
                    for (int j = 0; j < length; ++j) edge |= bit((start + j * step) % n);
                    distinct.insert(edge);
                }
            }
        };
        append(5, false);
        if (shorter_unit_run != 0) append(shorter_unit_run, true);
        edges.assign(distinct.begin(), distinct.end());
    }

    bool contains(Mask selected, Mask candidates) {
        ++nodes;
        int need = target - std::popcount(selected);
        if (std::popcount(candidates) < need) return false;
        std::array<Mask,64> neighbors{};
        std::array<int,64> activity{};
        Mask unavailable = 0, usable = selected | candidates;
        for (Mask edge : edges) {
            if (edge & ~usable) continue;
            Mask free_sites = edge & candidates;
            if (free_sites == 0) return false;
            const int size = std::popcount(free_sites);
            if (size == 1) { unavailable |= free_sites; continue; }
            if (size == 2) {
                int i = std::countr_zero(free_sites);
                int j = std::countr_zero(free_sites & (free_sites-1));
                neighbors[i] |= bit(j);
                neighbors[j] |= bit(i);
            }
            for (Mask rest=free_sites; rest; rest &= rest-1)
                activity[std::countr_zero(rest)] += 24 / size;
        }
        if (need <= 0) return true;
        candidates &= ~unavailable;
        if (std::popcount(candidates) < need) return false;
        int branch = -1, best = -1;
        for (Mask rest=candidates; rest; rest &= rest-1) {
            int i = std::countr_zero(rest);
            int score = 64*std::popcount(neighbors[i] & candidates) + activity[i];
            if (score > best) { best = score; branch = i; }
        }
        // Remaining independent vertices use at most one place in each clique.
        Mask uncovered = candidates;
        int count = 0;
        while (uncovered) {
            int i = std::countr_zero(uncovered);
            uncovered ^= bit(i);
            Mask common = neighbors[i] & uncovered;
            while (common) {
                i = std::countr_zero(common);
                uncovered ^= bit(i);
                common &= neighbors[i] & uncovered;
            }
            ++count;
            if (count + std::popcount(uncovered) < need) return false;
        }
        candidates ^= bit(branch);
        return contains(selected | bit(branch), candidates & ~neighbors[branch])
            || contains(selected, candidates);
    }
};

int elementary(int length) { return length - length/5; }
int host_upper(int modulus, int occupied) {
    const int q = 128/modulus, t = 128%modulus;
    return occupied*elementary(q)
        + (elementary(q+1)-elementary(q))*std::min(occupied,elementary(t));
}
void check(bool ok) { if (!ok) throw std::runtime_error("verification failed"); }

int main() {
    for (auto [n,h] : {std::pair{24,18},std::pair{26,19}}) {
        IndependentSetSearch search(n,h,false,0);
        check(!search.contains(0,bit(n)-1));
        std::cout << "ordinary " << n << " cap " << h-1 << '\n';
    }
    for (int m=2; m<=46; ++m) {
        if (m==5) continue;
        if (m%2==0) {
            check(host_upper(m,m/2) <= 71);
            continue;
        }
        int forbidden_size=1;
        while (host_upper(m,forbidden_size) <= 71) ++forbidden_size;
        std::uint64_t nodes = 0;
        if (m==3) {
            IndependentSetSearch search(m,forbidden_size,true,0);
            check(!search.contains(0,bit(m)-1)); nodes=search.nodes;
        } else {
            // A triple of consecutive sites has all three differences units (m odd).
            // More than ceil(m/3) sites therefore contain a unit-step pair.
            check(forbidden_size > (m+2)/3);
            for (int longest=2; longest<=4; ++longest) {
                IndependentSetSearch search(m,forbidden_size,true,longest==4 ? 0 : longest+1);
                Mask fixed=bit(longest)-1;
                check(!search.contains(fixed,(bit(m)-1)^fixed)); nodes+=search.nodes;
            }
        }
        std::cout << "cyclic " << m << " cap " << forbidden_size-1
                  << " lift <= " << host_upper(m,forbidden_size-1)
                  << " nodes " << nodes << '\n';
    }
    std::cout << "Every modulus from 2 through 46 except 5 has lift size at most 71.\n";
}
