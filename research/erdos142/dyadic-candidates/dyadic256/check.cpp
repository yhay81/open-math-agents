#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Mask = std::uint64_t;
using U = Mask;
using W = __uint128_t;

U bit(int i) { return U(1) << i; }
W bit128(int i) { return W(1) << i; }
int pop(W x) { return std::popcount(U(x)) + std::popcount(U(x >> 64)); }

U reverse64(U x) {
  x = ((x >> 1) & 0x5555555555555555ULL) | ((x & 0x5555555555555555ULL) << 1);
  x = ((x >> 2) & 0x3333333333333333ULL) | ((x & 0x3333333333333333ULL) << 2);
  x = ((x >> 4) & 0x0f0f0f0f0f0f0f0fULL) | ((x & 0x0f0f0f0f0f0f0f0fULL) << 4);
  return __builtin_bswap64(x);
}
W reverse128(W x) {
  return W(reverse64(U(x >> 64))) | (W(reverse64(U(x))) << 64);
}

#include "extensions128.hpp"
#include "extensions64.hpp"
#include "halves.hpp"

std::vector<W> classify(int k, int weight, HalfIntervals &small) {
  int max = small.ranks()[64];
  std::vector<W> answer;
  for (int a = (weight + 1) / 2; a <= max; ++a) {
    auto left = small.catalogue(a);
    Check search(k, weight - a, small.ranks(), a != weight - a);
    for (U mask : left)
      search.fixed(mask);
    answer.insert(answer.end(), search.output.begin(), search.output.end());
    std::cout << k << " terms, 128 split " << a << "+" << weight - a << ": "
              << search.output.size() << " oriented masks" << std::endl;
  }
  return answer;
}
bool free128(W m, int k) {
  for (int d = 1; (k - 1) * d < 128; d++) {
    W starts = m;
    for (int j = 1; j < k; j++)
      starts &= m >> (j * d);
    if (starts)
      return false;
  }
  return true;
}
void certify_maximum(const std::vector<W> &family, int k, int target) {
  if (family.empty())
    std::abort();
  for (W mask : family) {
    if (pop(mask) != target || !free128(mask, k))
      std::abort();
    for (W holes = ~mask; holes; holes &= holes - 1)
      if (free128(mask | (holes & -holes), k))
        std::abort();
  }
}
void exclude(int k, int opposite, const std::vector<W> &left,
             const HalfIntervals &small, int maximum) {
  Solver search(k, opposite, small.ranks(), maximum);
  for (W m : left)
    if (search.fixed(m))
      std::abort();
  std::cout << k << " terms, 256 split " << pop(left.front()) << "+" << opposite
            << ": " << left.size() << " left masks, zero completions"
            << std::endl;
}
void lower(int k) {
  std::bitset<256> mask;
  if (k == 7) {
    for (int i = 0; i < 256; i++)
      if (i % 7 != 6 && i / 7 % 7 != 6)
        mask.set(i);
  } else {
    const U limbs[4] = {2218581333748191215ULL, 13654418825963101887ULL,
                        16122740415826227167ULL, 18347593958944208463ULL};
    for (int i = 0; i < 256; i++)
      if ((limbs[i / 64] >> (i % 64)) & 1)
        mask.set(i);
  }
  if (mask.count() != (k == 7 ? 190 : 192))
    std::abort();
  for (int d = 1; (k - 1) * d < 256; d++) {
    auto starts = mask;
    for (int j = 1; j < k; j++)
      starts &= mask >> (j * d);
    if (starts.any())
      std::abort();
  }
}
void check_seven_profiles(const std::vector<W> &family,
                          const std::vector<W> &near) {
  std::array<W, 7> cells{};
  for (int i = 0; i < 128; i++)
    cells[i % 7] |= bit128(i);
  auto profile = [&](W mask) {
    std::array<int, 7> counts{};
    for (int r = 0; r < 7; r++)
      counts[r] = pop(mask & cells[r]);
    std::sort(counts.begin(), counts.end());
    return counts;
  };
  for (W mask : family) {
    if (profile(mask) != std::array<int, 7>{0, 16, 16, 16, 16, 17, 17})
      std::abort();
  }
  unsigned long long exceptions = 0;
  for (W mask : near) {
    auto counts = profile(mask);
    if (counts.front()) {
      if (counts != std::array<int, 7>{1, 15, 15, 16, 16, 17, 17})
        std::abort();
      exceptions++;
    }
  }
  if (exceptions != 8)
    std::abort();
  std::cout << "All 5120 maxima omit a residue modulo seven. At size 97, "
            << exceptions << " exceptions have smallest fiber size one."
            << std::endl;
}
int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  int k = std::atoi(argv[1]);
  if (k != 7 && k != 8)
    return 2;
  lower(k);
  HalfIntervals small(k);
  int maximum = k == 7 ? 98 : 99;
  auto family = classify(k, maximum, small);
  if (family.size() != (k == 7 ? 5120u : 4u))
    std::abort();
  certify_maximum(family, k, maximum);
  if (k == 7) {
    auto near = classify(k, 97, small);
    if (near.size() != 920584)
      std::abort();
    check_seven_profiles(family, near);
    exclude(k, 95, family, small, maximum);
    exclude(k, 96, near, small, maximum);
  } else {
    exclude(k, 90, family, small, maximum);
  }
  std::cout << (k == 7 ? "190 <= r7(256) <= 192" : "192 <= r8(256) <= 196")
            << std::endl;
}
