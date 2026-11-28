// Enumerate a periodic or reflected fixed parity, with all 64 opposite sites
// free.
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
using Small = uint32_t;
std::array<std::array<std::array<H, 256>, 8>, 2> fiber_pack;
std::array<Small, 8192> dilate;
std::array<std::array<std::vector<unsigned char>, 8192>, 4> fiber_cache;
std::array<const unsigned char *, 5> fiber_rank;
std::array<int, 5> fiber_min;
int opposite_parity;
void prepare_fiber_projection() {
  for (Small i = 1; i < 8192; i++)
    dilate[i] = dilate[i & (i - 1)] | (Small(1) << (2 * std::countr_zero(i)));
  for (int p = 0; p < 2; p++)
    for (int i = 0; i < 64; i++) {
      int s = 2 * i + p, r = s % 5, j = (s / 5) / 2;
      for (int b = 0; b < 256; b++)
        if ((b >> (i % 8)) & 1)
          fiber_pack[p][i / 8][b] |= H(1) << (16 * r + j);
    }
}
H project(U sites, int parity) {
  H out = 0;
  for (int i = 0; i < 8; i++) {
    out |= fiber_pack[parity][i][sites & 255];
    sites >>= 8;
  }
  return out;
}
const unsigned char *ranks_for(Small f, int len, int p) {
  auto &rank = fiber_cache[2 * (len - 25) + p][f];
  if (!rank.empty())
    return rank.data();
  int n = 1 << ((len + p) / 2);
  rank.resize(n);
  Small fixed = dilate[f] << p;
  for (Small v = 1; v < (Small)n; v++) {
    Small both = fixed | (dilate[v] << (1 - p));
    int result = std::popcount(v);
    for (int d = 1; 4 * d < len; d++) {
      Small bad = both & (both >> d) & (both >> (2 * d)) & (both >> (3 * d)) &
                  (both >> (4 * d));
      if (!bad)
        continue;
      int a = std::countr_zero(bad);
      result = 0;
      for (int j = 0; j < 5; j++) {
        int pos = a + j * d;
        if ((pos % 2) != p)
          result = std::max(result, int(rank[v ^ (1u << (pos / 2))]));
      }
      break;
    }
    rank[v] = result;
  }
  return rank.data();
}
void set_fibers(U fixed, int p, int lower) {
  H f = project(fixed, p);
  opposite_parity = 1 - p;
  for (int r = 0; r < 5; r++) {
    Small sub = Small(f) & 8191;
    int width = 1 + (127 - r) / 5;
    fiber_rank[r] = ranks_for(sub, width, p ^ (r & 1));
    fiber_min[r] = lower - std::popcount(sub);
    f >>= 16;
  }
}
bool fiber_possible(U available, int goal) {
  H v = project(available, opposite_parity);
  int cap = 0;
  for (int r = 0; r < 5; r++) {
    int rank = fiber_rank[r][Small(v) & 8191];
    if (rank < fiber_min[r])
      return false;
    cap += rank;
    v >>= 16;
  }
  return cap >= goal;
}

bool color_fiber_possible(U cur, U can, int wanted, int *idx, int *bound,
                          int size, int colors) {
  int freq[32]{}, cap[32]{}, place[64]{};
  int curclass[5]{}, limit[5]{};
  H avail = project(cur | can, opposite_parity);
  for (U m = cur; m; m &= m - 1)
    curclass[(2 * lo(m) + opposite_parity) % 5]++;
  for (int r = 0; r < 5; r++) {
    int k = fiber_rank[r][Small(avail) & 8191];
    if (k < fiber_min[r])
      return false;
    limit[r] = k - curclass[r];
    avail >>= 16;
  }
  for (int i = 0; i < size; i++)
    place[bound[i] - 1] |= 1 << ((2 * idx[i] + opposite_parity) % 5);
  for (int i = 0; i < colors; i++)
    freq[place[i]]++;
  for (int j = 0; j < 5; j++)
    for (int x = 0; x < 32; x++)
      if (x & (1 << j))
        freq[x] += freq[x ^ (1 << j)];
  for (int x = 1; x < 32; x++) {
    int q = std::countr_zero((unsigned)x);
    cap[x] = cap[x & (x - 1)] + limit[q];
    if (colors - freq[x] + cap[x] < wanted)
      return false;
  }
  return true;
}
struct Edge {
  U first, second;
};
std::array<std::vector<Edge>, 2> patterns;
std::vector<U> event[64];
U adj[64], solution, preferred;
long long steps = 0;
int target;
bool limited = false;
bool clique(U can, U cur, int n) {
  if (n == target) {
    if (!fiber_possible(cur, target))
      return false;
    solution = cur;
    return true;
  }
  if (n + pc(can) < target)
    return false;
  if (n % 3 == 0 && !fiber_possible(can | cur, target))
    return false;
  ++steps;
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
  if (n % 3 == 0 && colors <= target - n + 6 &&
      !color_fiber_possible(cur, can, target - n, idx, bound, size, colors))
    return false;
  for (int i = size - 1; i >= 0; i--) {
    if (n + bound[i] < target || limited)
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
  set_fibers(fixed, p, 0);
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
  limited = false;
  return clique(~U(0), 0, 0);
}

struct Orbit {
  U bitmap;
  int weight;
};
int axis, mode, low = 34, high = 40;
std::vector<Orbit> orbits;
std::array<std::vector<uint32_t>, 32> pure;
std::array<int, 34> suffix{};
long long totals[65]{}, handled = 0, nodes = 0;
bool count_only;
U fixed_always = 0, never = 0;
void accept(U f) {
  int n = pc(f);
  if (n < low || n > high)
    return;
  ++totals[n];
  ++handled;
  if (count_only)
    return;
  if (run(f, 0, 74, 0)) {
    H x = 0;
    for (int i = 0; i < 128; i++)
      if (((i % 2 ? solution : f) >> (i / 2)) & 1)
        x |= H(1) << i;
    if (std::popcount(U(x)) + std::popcount(U(x >> 64)) != 74)
      throw 5;
    for (int d = 1; 4 * d < 128; d++)
      if (x & (x >> d) & (x >> (2 * d)) & (x >> (3 * d)) & (x >> (4 * d)))
        throw 6;
    std::ofstream file("found.txt");
    for (int i = 0; i < 128; i++)
      if (x >> i & 1)
        file << i + 1 << " ";
    file << std::endl;
    std::exit(0);
  }
  nodes += steps;
}
void walk(int j, uint32_t chosen, U f, int n) {
  if (n + suffix[j] < low || n > high)
    return;
  if (j == (int)orbits.size()) {
    accept(f);
    return;
  }
  bool ok = true;
  for (auto e : pure[j])
    if ((e & chosen) == e) {
      ok = false;
      break;
    }
  if (ok)
    walk(j + 1, chosen | (1u << j), f | orbits[j].bitmap, n + 2);
  walk(j + 1, chosen, f, n);
}
int main(int argc, char **argv) {
  if (argc < 3 || argc > 4)
    return 2;
  axis = std::stoi(argv[1]);
  mode = std::stoi(argv[2]);
  count_only = argc > 3;
  if (axis < -1 || axis >= 64 || mode < 0 || mode > 3 || ((axis % 2) && mode))
    return 2;
  int v[64];
  std::fill(v, v + 64, -1);
  int s = 0;
  for (int i = 0; i < 64; i++) {
    int j = axis == -1 ? (i + 32) % 64 : (axis + 64 - i) % 64;
    if (i > j)
      continue;
    if (i == j) {
      if ((mode >> s++) & 1)
        fixed_always |= U(1) << i;
      else
        never |= U(1) << i;
    } else {
      v[i] = v[j] = orbits.size();
      orbits.push_back({(U(1) << i) | (U(1) << j), 2});
    }
  }
  for (int a = 0; a < 64; a++)
    for (int d = 1; a + 4 * d < 64; d++) {
      uint32_t r = 0;
      bool gone = false;
      for (int k = 0; k < 5; k++) {
        int i = a + k * d;
        if ((never >> i) & 1)
          gone = true;
        else if (v[i] >= 0)
          r |= 1u << v[i];
      }
      if (gone)
        continue;
      if (!r)
        throw 7;
      int top = 31 - std::countl_zero(r);
      pure[top].push_back(r ^ (1u << top));
    }
  for (auto &row : pure) {
    std::sort(row.begin(), row.end());
    row.erase(std::unique(row.begin(), row.end()), row.end());
  }
  for (int j = orbits.size() - 1; j >= 0; j--)
    suffix[j] = suffix[j + 1] + 2;
  if (!count_only) {
    prepare_fiber_projection();
    for (int d = 1; d < 32; d++)
      for (int a = 0; a + 4 * d < 128; a++) {
        U e[2]{};
        for (int k = 0; k < 5; k++) {
          int x = a + k * d;
          e[x % 2] |= U(1) << (x / 2);
        }
        if (e[1])
          patterns[0].push_back({e[0], e[1]});
      }
  }
  walk(0, 0, fixed_always, pc(fixed_always));
  std::cout << "axis " << axis << " fixed " << mode << " rows " << handled
            << " nodes " << nodes;
  for (int n = 34; n <= 40; n++)
    std::cout << " " << totals[n];
  std::cout << std::endl;
}
