#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using U = uint64_t;
using H = unsigned __int128;
H read(const std::string &s) {
  H v = 0;
  for (char c : s)
    v = v * 10 + c - '0';
  return v;
}
int pc(U x) { return std::popcount(x); }
int lo(U x) { return std::countr_zero(x); }
struct Edge {
  U first, second;
};
std::array<std::vector<Edge>, 2> patterns;
std::vector<U> event[64];
U adj[64], solution, preferred;
long long steps = 0;
int target;
std::array<unsigned char, 65536> rank16{};
int cap(U mask) {
  int sum = 0;
  for (int k = 0; k < 4; k++) {
    sum += rank16[mask & 65535];
    mask >>= 16;
  }
  return sum;
}
void prepare_ranks() {
  for (unsigned m = 1; m < 65536; m++) {
    rank16[m] = std::popcount(m);
    for (int d = 1; 4 * d < 16; d++) {
      unsigned e =
          m & (m >> d) & (m >> (2 * d)) & (m >> (3 * d)) & (m >> (4 * d));
      if (!e)
        continue;
      unsigned b = e & -e;
      rank16[m] = 0;
      for (int j = 0; j < 5; j++)
        rank16[m] = std::max(rank16[m], rank16[m ^ (b << (j * d))]);
      break;
    }
  }
}
bool clique(U can, U cur, int n) {
  if (n == target) {
    solution = cur;
    return true;
  }
  if (n + pc(can) < target)
    return false;
  ++steps;
  if (n % 3 == 0 && cap(can | cur) < target)
    return false;
  int idx[64], bound[64], size = 0, colors = 0;
  U rem = can;
  while (rem) {
    U color = rem;
    ++colors;
    while (color) {
      U pos = color & ~preferred;
      int v = lo(pos ? pos : color);
      U b = U(1) << v;
      idx[size] = v;
      bound[size++] = colors;
      rem ^= b;
      color &= ~b;
      color &= ~adj[v];
    }
  }
  for (int i = size - 1; i >= 0; i--) {
    if (n + bound[i] < target)
      return false;
    int v = idx[i];
    U bit = U(1) << v;
    U child = can & adj[v], next = cur | bit;
    bool ok = true;
    int from[512], to[512], ln = 0;
    for (U e : event[v]) {
      U miss = e & ~next;
      if (miss == 0) {
        ok = false;
        break;
      }
      if (std::has_single_bit(miss))
        child &= ~miss;
      else if ((child & miss) == miss && pc(miss) == 2) {
        int a = lo(miss), b = 63 - std::countl_zero(miss);
        if ((adj[a] >> b) & 1) {
          from[ln] = a;
          to[ln++] = b;
          adj[a] &= ~(U(1) << b);
          adj[b] &= ~(U(1) << a);
        }
      }
    }
    bool solved = ok && clique(child, next, n + 1);
    while (ln) {
      --ln;
      int a = from[ln], b = to[ln];
      adj[a] |= U(1) << b;
      adj[b] |= U(1) << a;
    }
    if (solved)
      return true;
    can &= ~bit;
  }
  return false;
}
bool run(U fixed, int p, int goal, U hint) {
  for (auto &v : event)
    v.clear();
  for (int i = 0; i < 64; i++)
    adj[i] = ~(U(1) << i);
  for (auto e : patterns[p])
    if ((fixed & e.first) == e.first) {
      U s = e.second;
      int w = pc(s);
      if (w == 2) {
        int a = lo(s);
        s &= s - 1;
        int b = lo(s);
        adj[a] &= ~s;
        adj[b] &= ~(U(1) << a);
      } else {
        while (s) {
          int a = lo(s);
          s &= s - 1;
          event[a].push_back(e.second);
        }
      }
    }
  target = goal - pc(fixed);
  preferred = hint;
  steps = 0;
  return clique(~U(0), 0, 0);
}

std::array<std::vector<uint32_t>, 32> periodic_rows, ordinary_rows;
long long counts[33]{}, seen = 0, total_steps = 0;
int side = 0;
bool rank_check(unsigned m, int pos, int size) {
  if (size == 23)
    return true;
  if (size + 32 - pos < 23)
    return false;
  bool allow = true;
  for (auto e : ordinary_rows[pos])
    if ((m & e) == e) {
      allow = false;
      break;
    }
  return (allow && rank_check(m | (1u << pos), pos + 1, size + 1)) ||
         rank_check(m, pos + 1, size);
}
void combinations(uint32_t m, int pos, int n, bool count_only) {
  if (n + 32 - pos < 15)
    return;
  if (pos == 32) {
    counts[n]++;
    seen++;
    if (count_only)
      return;
    U fixed = U(m) | (U(m) << 32);
    if (run(fixed, side, 74, 0)) {
      std::ofstream o("found.txt");
      H x = 0;
      for (int j = 0; j < 128; j++)
        if (((j % 2 == side ? fixed : solution) >> (j / 2)) & 1) {
          x |= H(1) << j;
          o << j + 1 << " ";
        }
      o << std::endl;
      for (int d = 1; 4 * d < 128; d++)
        if (x & (x >> d) & (x >> (2 * d)) & (x >> (3 * d)) & (x >> (4 * d)))
          throw 8;
      if (std::popcount(uint64_t(x)) + std::popcount(uint64_t(x >> 64)) != 74)
        throw 9;
      std::cout << "YES" << std::endl;
      std::exit(1);
    }
    total_steps += steps;
    return;
  }
  bool ok = true;
  for (auto e : periodic_rows[pos])
    if ((m & e) == e) {
      ok = false;
      break;
    }
  if (ok)
    combinations(m | (1u << pos), pos + 1, n + 1, count_only);
  combinations(m, pos + 1, n, count_only);
}
int main() {
  prepare_ranks();
  for (int n : {32, 64})
    for (int d = 1; 4 * d < n; d++)
      for (int a = 0; a + 4 * d < n; a++) {
        uint32_t v = 0;
        for (int j = 0; j < 5; j++)
          v |= 1u << ((a + j * d) % 32);
        int top = 31 - std::countl_zero(v);
        auto &tbl = n == 32 ? ordinary_rows : periodic_rows;
        tbl[top].push_back(v ^ (1u << top));
      }
  for (int top = 0; top < 32; top++) {
    auto &z = periodic_rows[top];
    std::sort(z.begin(), z.end());
    z.erase(std::unique(z.begin(), z.end()), z.end());
  }
  if (rank_check(0, 0, 0))
    throw 3;
  for (int d = 1; d <= 31; d++)
    for (int a = 0; a + 4 * d < 128; a++) {
      U v[2] = {};
      for (int j = 0; j < 5; j++) {
        int x = a + j * d;
        v[x % 2] |= U(1) << (x / 2);
      }
      if (v[1])
        patterns[0].push_back({v[0], v[1]});
    }
  combinations(0, 0, 0, false);
  for (int i = 0; i < 33; i++)
    if (counts[i])
      std::cout << "size " << 2 * i << " masks " << counts[i] << std::endl;
  std::cout << "total " << seen << " nodes " << total_steps << std::endl;
}
