#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Mask = std::uint32_t;
constexpr Mask limit = Mask{1} << 25;

int main() {
    std::vector<Mask> edges;
    for (int start = 0; start < 25; ++start) {
        for (int step = 1; step < 25; ++step) {
            Mask edge = 0;
            for (int i = 0; i < 5; ++i)
                edge |= Mask{1} << ((start + i * step) % 25);
            if (std::popcount(edge) != 5) throw std::logic_error("repeated point");
            edges.push_back(edge);
        }
    }
    std::sort(edges.begin(), edges.end());
    edges.erase(std::unique(edges.begin(), edges.end()), edges.end());
    for (int size : {16, 17}) {
        int total = 0, free = 0;
        for (Mask set = (Mask{1} << size) - 1; set < limit;) {
            ++total;
            bool ok = std::none_of(edges.begin(), edges.end(),
                                   [set](Mask edge) { return (set & edge) == edge; });
            if (ok) {
                ++free;
                std::array<int, 5> counts{};
                for (int x = 0; x < 25; ++x)
                    if ((set >> x) & 1) ++counts[x % 5];
                std::sort(counts.begin(), counts.end());
                if (size != 16 || counts != std::array<int, 5>{0, 4, 4, 4, 4})
                    throw std::logic_error("unexpected free set");
            }
            Mask first = set & (0 - set);
            Mask carry = set + first;
            set = carry | (((set ^ carry) / first) >> 2);
        }
        if (total != (size == 16 ? 2042975 : 1081575) || free != (size == 16 ? 3125 : 0))
            throw std::logic_error("unexpected count");
        std::cout << "size " << size << ", tested " << total << ", free " << free << '\n';
    }
}
