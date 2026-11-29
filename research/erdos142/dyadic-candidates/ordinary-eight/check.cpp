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
      for (int d = 1; 7 * d <= pos; ++d) {
        Mask m = 0;
        for (int j = 1; j <= 7; ++j)
          m |= Mask(1) << (pos - j * d);
        predecessors[pos].push_back(m);
      }
    }
    for (int n = 1; n <= 64; ++n) {
      solutions.clear();
      rank[n] = rank[n - 1] + extend(0, 0, 0, n, rank[n - 1] + 1, true);
    }
    if (rank[64] != 51)
      std::abort();
  }

  const std::array<int, 65> &ranks() const { return rank; }

  std::vector<Mask> catalogue(int k) {
    solutions.clear();
    extend(0, 0, 0, 64, k, false);
    return solutions;
  }
};

// The last seven predecessors of a right-half site are split between the fixed
// left half and the already decided part of the right half.
struct RightHalf {
  const std::array<int, 65> &rank;
  std::array<std::vector<Mask>, 64> required;

  long long nodes = 0;
  int target;

  RightHalf(const std::array<int, 65> &rank, int target)
      : rank(rank), target(target) {}

  bool complete(int pos, int count, Mask chosen, Mask remaining) {
    ++nodes;
    if (count + rank[64 - pos] < target ||
        count + std::popcount(remaining) < target)
      return false;
    if (pos == 64)
      return count == target;
    Mask here = Mask(1) << pos;
    if (!(remaining & here))
      return complete(pos + 1, count, chosen, remaining);
    remaining ^= here;
    bool take = count < target;
    for (Mask pred : required[pos])
      if ((chosen & pred) == pred) {
        take = false;
        break;
      }
    return (take && complete(pos + 1, count + 1, chosen | here, remaining)) ||
           complete(pos + 1, count, chosen, remaining);
  }

  bool possible(Mask left) {
    Mask remaining = ~Mask(0);
    for (int i = 0; i < 64; ++i) {
      required[i].clear();
      for (int d = 1; 7 * d <= 64 + i; ++d) {
        Mask lp = 0, rp = 0;
        for (int j = 1; j <= 7; ++j) {
          int x = 64 + i - j * d;
          if (x < 64)
            lp |= Mask(1) << x;
          else
            rp |= Mask(1) << (x - 64);
        }
        if ((lp & left) != lp)
          continue;
        if (!rp) {
          remaining ^= Mask(1) << i;
          required[i].clear();
          break;
        }
        required[i].push_back(rp);
      }
    }
    return complete(0, 0, 0, remaining);
  }
};
int main() {
  HalfIntervals halves;
  auto full = halves.catalogue(51), near = halves.catalogue(50);
  if (full.size() != 3704 || near.size() != 1083196)
    std::abort();
  RightHalf a(halves.ranks(), 49), b(halves.ranks(), 50);
  for (Mask x : full)
    if (a.possible(x))
      std::abort();
  for (Mask x : near)
    if (b.possible(x))
      std::abort();
  std::bitset<128> witness;
  Mask lo = 9179870919888191359ULL, hi = 17257509943329525423ULL;
  for (int i = 0; i < 64; i++) {
    if (lo >> i & 1)
      witness.set(i);
    if (hi >> i & 1)
      witness.set(i + 64);
  }
  if (witness.count() != 99)
    std::abort();
  for (int d = 1; 7 * d <= 127; d++) {
    auto starts = witness;
    for (int j = 1; j <= 7; j++)
      starts &= witness >> (j * d);
    if (starts.any())
      std::abort();
  }
  std::cout << "r8(64)=51; 51+49 checked " << full.size()
            << " halves; 50+50 checked " << near.size()
            << " halves; r8(128)=99\n";
  std::cout << "Right-half DFS nodes " << a.nodes << " and " << b.nodes << "\n";
}
