// If a 96-element 6-AP-free subset of [148] exists, both 1 and 148 occur,
// since the published value of r_6(147) is 95. This standalone program tests
// whether such a set can have a residue class modulo 5 of size at most 6.
// Build: c++ -O3 -std=c++17 Sparse148.cpp -o sparse148
// Run: ./sparse148 6
// Positive control with a known attainable target: ./sparse148 4 95
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Mask = std::uint32_t;
using Word = std::uint64_t;
using Classes = std::array<Mask, 5>;
constexpr int N = 148;
constexpr int cap = 23;
constexpr std::array<int, 5> lengths = {30, 30, 30, 29, 29};

int size(Mask mask) { return __builtin_popcount(mask); }
Mask bit(int index) { return Mask(1) << index; }

std::vector<Classes> progressions() {
    std::vector<Classes> result;
    for (int step = 1; 5 * step < N; ++step) {
        for (int start = 0; start + 5 * step < N; ++start) {
            Classes edge{};
            for (int j = 0; j < 6; ++j) {
                int index = start + j * step;
                edge[index % 5] |= bit(index / 5);
            }
            result.push_back(edge);
        }
    }
    return result;
}

// The DFS generates every progression-free subset of the given interval
// of size at least minimum. Its maximum is checked separately for each length.
std::vector<Mask> local_sets(int length, int minimum) {
    std::array<std::vector<Mask>, 30> forbidden;
    for (int last = 0; last < length; ++last) {
        for (int step = 1; last >= 5 * step; ++step) {
            Mask previous = 0;
            for (int j = 1; j <= 5; ++j) previous |= bit(last - j * step);
            forbidden[last].push_back(previous);
        }
    }
    std::vector<Mask> result;
    auto visit = [&](auto& self, int next, Mask used) -> void {
        if (size(used) + length - next < minimum) return;
        if (next == length) { result.push_back(used); return; }
        self(self, next + 1, used);
        for (Mask previous : forbidden[next]) {
            if ((used & previous) == previous) return;
        }
        self(self, next + 1, used | bit(next));
    };
    visit(visit, 0, 0);
    std::sort(result.begin(), result.end(), [](Mask a, Mask b) { return size(a) > size(b); });
    assert(!result.empty() && size(result.front()) == cap);
    return result;
}

struct Candidate {
    Mask mask;
    int count;
    // For sparse coordinate q, hit[q] records the progressions whose unique
    // sparse entry is q and whose entries in this dense class are all present.
    std::array<std::array<Word, 2>, 30> hit{};
};

struct Search {
    int sparse;
    int sparse_limit;
    const std::vector<Classes>& edges;
    std::array<int, 4> dense{};
    std::array<std::vector<Candidate>, 4> candidates;
    std::array<const Candidate*, 4> chosen{};
    std::array<std::array<Word, 2>, 30> first_three{};
    std::uint64_t tuples = 0;
    std::uint64_t need_exact_test = 0;

    Search(int s, int limit, const std::vector<Classes>& all_edges,
           const std::array<std::vector<Mask>, 2>& domains)
        : sparse(s), sparse_limit(limit), edges(all_edges) {
        std::array<std::vector<Classes>, 30> singles;
        for (const Classes& edge : edges) {
            Mask q = edge[sparse];
            if (size(q) == 1) singles[__builtin_ctz(q)].push_back(edge);
        }
        int slot = 0;
        for (int r = 0; r < 5; ++r) {
            if (r == sparse) continue;
            dense[slot] = r;
            for (Mask mask : domains[lengths[r] - 29]) {
                if (r == 0 && !(mask & bit(0))) continue;
                if (r == 2 && !(mask & bit(29))) continue;
                Candidate item{mask, size(mask)};
                for (int q = 0; q < lengths[sparse]; ++q) {
                    assert(singles[q].size() <= 128);
                    for (size_t i = 0; i < singles[q].size(); ++i) {
                        Mask required = singles[q][i][r];
                        if ((mask & required) == required) item.hit[q][i / 64] |= Word(1) << (i % 64);
                    }
                }
                candidates[slot].push_back(item);
            }
            ++slot;
        }
    }

    bool eligible(int q) const {
        for (int word = 0; word < 2; ++word) {
            if (first_three[q][word] & chosen[3]->hit[q][word]) return false;
        }
        return true;
    }

    void test(int required) {
        ++tuples;
        if ((sparse == 0 && !eligible(0)) || (sparse == 2 && !eligible(29))) return;
        int count = 0;
        for (int q = 0; q < lengths[sparse]; ++q) {
            const auto& a = first_three[q];
            const auto& b = chosen[3]->hit[q];
            count += ((a[0] & b[0]) | (a[1] & b[1])) == 0;
        }
        if (count < required) return;
        Mask allowed = 0;
        for (int q = 0; q < lengths[sparse]; ++q) if (eligible(q)) allowed |= bit(q);
        ++need_exact_test;

        Classes numbers{};
        for (int i = 0; i < 4; ++i) numbers[dense[i]] = chosen[i]->mask;
        for (Mask selected = allowed; selected; selected = (selected - 1) & allowed) {
            if (size(selected) != required) continue;
            numbers[sparse] = selected;
            if (!(numbers[0] & bit(0)) || !(numbers[2] & bit(29))) continue;
            bool valid = true;
            for (const Classes& edge : edges) {
                bool inside = true;
                for (int r = 0; r < 5; ++r) if ((numbers[r] & edge[r]) != edge[r]) inside = false;
                if (inside) { valid = false; break; }
            }
            if (valid) {
                std::cout << "FOUND";
                for (int i = 0; i < N; ++i) if (numbers[i % 5] & bit(i / 5)) std::cout << ' ' << i+1;
                std::cout << std::endl;
                std::exit(2);
            }
        }
    }

    void choose(int slot, int required) {
        if (slot == 4) { test(required); return; }
        for (const Candidate& item : candidates[slot]) {
            int rest = required - item.count;
            if (rest > sparse_limit + (3-slot)*cap) break;
            chosen[slot] = &item;
            if (slot == 2) {
                for (int q = 0; q < lengths[sparse]; ++q) {
                    for (int w = 0; w < 2; ++w) {
                        first_three[q][w] = chosen[0]->hit[q][w] & chosen[1]->hit[q][w] & item.hit[q][w];
                    }
                }
            }
            choose(slot+1, rest);
        }
    }
};

int main(int argc, char** argv) {
    int limit = argc > 1 ? std::atoi(argv[1]) : 6;
    int target = argc > 2 ? std::atoi(argv[2]) : 96;
    if (target != 95 && target != 96) return 1;
    if (limit < 4 || limit > 6) return 1;
    const std::vector<Classes> edges = progressions();
    int minimum_dense = target - limit - 3*cap;
    std::array<std::vector<Mask>, 2> domains = {local_sets(29, minimum_dense), local_sets(30, minimum_dense)};
    // In zero-based coordinates reflection is i -> 147-i, hence residue
    // classes have the three orbits {0,2}, {1}, and {3,4}.
    for (int s : {1, 0, 3}) {
        Search search(s, limit, edges, domains);
        search.choose(0, target);
        std::cout << "residue0=" << s << " tuples=" << search.tuples
                  << " exact_tests=" << search.need_exact_test << std::endl;
    }
    std::cout << "All branches excluded for minimum residue size <= " << limit << std::endl;
}
