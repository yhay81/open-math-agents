#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Mask = std::uint64_t;

class HalfIntervals {
  std::array<int, 65> rank{};
  std::array<std::vector<Mask>, 64> predecessors;
  std::vector<Mask> solutions;

  bool extend(int pos, int count, Mask chosen, int length, int target,
              bool once) {
    if (pos && count + rank[length - pos] < target)
      return false;
    if (pos == length) {
      if (count != target)
        return false;
      solutions.push_back(chosen);
      return once;
    }
    if (count < target) {
      bool allowed = true;
      for (Mask required : predecessors[pos]) {
        if ((chosen & required) == required) {
          allowed = false;
          break;
        }
      }
      if (allowed && extend(pos + 1, count + 1, chosen | (Mask(1) << pos),
                            length, target, once))
        return true;
    }
    return extend(pos + 1, count, chosen, length, target, once);
  }

public:
  HalfIntervals() {
    for (int pos = 0; pos < 64; ++pos) {
      for (int d = 1; 6 * d <= pos; ++d) {
        Mask m = 0;
        for (int j = 1; j <= 6; ++j)
          m |= Mask(1) << (pos - j * d);
        predecessors[pos].push_back(m);
      }
    }
    for (int n = 1; n <= 64; ++n) {
      solutions.clear();
      rank[n] = rank[n - 1] + extend(0, 0, 0, n, rank[n - 1] + 1, true);
    }
    if (rank[64] != 50)
      std::abort();
  }

  std::vector<Mask> catalogue(int k) {
    solutions.clear();
    extend(0, 0, 0, 64, k, false);
    return solutions;
  }
};

bool free7(const std::bitset<128> &s) {
  for (int d = 1; 6 * d <= 127; ++d) {
    auto starts = s;
    for (int j = 1; j <= 6; ++j)
      starts &= s >> (j * d);
    if (starts.any())
      return false;
  }
  return true;
}

int main() {
  std::bitset<128> lower;
  for (int x = 0; x < 128; ++x)
    if (x % 7 != 6 && x / 7 % 7 != 6)
      lower.set(x);
  if (lower.count() != 98 || !free7(lower))
    std::abort();
  HalfIntervals halves;
  const auto full = halves.catalogue(50), near = halves.catalogue(49);
  if (full.size() != 14 || near.size() != 92694)
    std::abort();
  std::uint64_t pairs = 0;
  for (Mask a : full) {
    for (const auto *rights : {&full, &near}) {
      for (Mask b : *rights) {
        ++pairs;
        auto both = std::bitset<128>(a) | (std::bitset<128>(b) << 64);
        if (free7(both))
          std::abort();
      }
    }
  }
  if (pairs != 1297912)
    std::abort();
  std::cout << "r7(64)=50; half catalogues 14 and 92694; incompatible pairs "
            << pairs << "; r7(128)=98\n";
}
