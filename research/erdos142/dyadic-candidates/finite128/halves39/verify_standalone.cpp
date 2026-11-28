// Self-contained consecutive-half certificate. The rank-proposal auditor
// follows the independent small-sequence verifier.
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
U bit(int i) { return U(1) << i; }
int pc(U x) { return std::popcount(x); }
int hi(U x) { return 63 - std::countl_zero(x); }
int lo(U x) { return std::countr_zero(x); }
U low(int n) { return n == 64 ? ~U(0) : bit(n) - 1; }
bool safe(U x, int length) {
  for (int d = 1; 4 * d < length; d++)
    if (x & (x >> d) & (x >> (2 * d)) & (x >> (3 * d)) & (x >> (4 * d)))
      return false;
  return true;
}
std::array<int, 129> ranks{};
std::array<uint8_t, 1 << 16> exact16{};
int chunk(U x) {
  return exact16[x & 65535] + exact16[(x >> 16) & 65535] +
         exact16[(x >> 32) & 65535] + exact16[x >> 48];
}
struct Row {
  U first, second;
};
std::vector<Row> rows;
constexpr int goal = 74;
namespace local_cert {
using Bits = unsigned __int128;
using U64 = std::uint64_t;
int count(Bits w) {
  return std::popcount(U64(w)) + std::popcount(U64(w >> 64));
}
Bits one(int i) { return Bits(1) << i; }
Bits low(int length) { return length == 128 ? ~Bits(0) : one(length) - 1; }
struct Cert {
  int n = 0, target = 0;
  std::array<int, 129> cap{};
  std::array<std::vector<int>, 128> steps;
  std::array<unsigned char, 1 << 16> local_rank{};
  std::uint64_t nodes = 0;
  Cert() {
    for (unsigned shape = 1; shape < local_rank.size(); ++shape) {
      int best = std::popcount(shape);
      for (int d = 1; 4 * d < 16; ++d) {
        unsigned hit = shape & (shape >> d) & (shape >> (2 * d)) &
                       (shape >> (3 * d)) & (shape >> (4 * d));
        if (!hit)
          continue;
        hit &= -hit;
        best = 0;
        for (int j = 0; j < 5; ++j)
          best = std::max(best, int(local_rank[shape ^ (hit << (j * d))]));
        break;
      }
      local_rank[shape] = best;
    }
  }
  int chunks(Bits sites, int len) {
    int v = 0;
    while (len > 0) {
      v += local_rank[std::uint16_t(sites)];
      sites >>= 16;
      len -= 16;
    }
    return v;
  }
  bool dfs(int i, int used, Bits past, Bits blocked) {
    ++nodes;
    if (used >= target)
      return true;
    while (i < n && (one(i) & blocked))
      ++i;
    if (i == n || (i > 0 && used + cap[n - i] < target))
      return false;
    Bits free = (~blocked >> i) & low(n - i);
    int need = target - used;
    if (count(free) < need || chunks(free, n - i) < need)
      return false;
    if (n - i >= 24 &&
        local_rank[std::uint8_t(free)] + chunks(free >> 8, n - i - 8) < need)
      return false;
    Bits chosen = past | one(i), new_blocked = blocked;
    for (int d : steps[i]) {
      if ((chosen & one(i - d)) && (chosen & one(i - 2 * d)) &&
          (chosen & one(i - 3 * d)))
        new_blocked |= one(i + d);
    }
    if (!(new_blocked & one(n - 1)) &&
        dfs(i + 1, used + 1, chosen, new_blocked))
      return true;
    return i != 0 && i != n - 1 && dfs(i + 1, used, past, blocked);
  }
  bool check(int length, int candidate) {
    n = length;
    target = candidate + 1;
    nodes = 0;
    if (cap[n - 1] + 1 < candidate)
      return false;
    if (cap[n - 1] + 1 == candidate) {
      cap[n] = candidate;
      return true;
    }
    if (candidate != cap[n - 1])
      return false;
    for (int i = 0; i < n; i++) {
      steps[i].clear();
      for (int d = 1; 3 * d <= i && i + d < n; d++)
        steps[i].push_back(d);
    }
    if (dfs(0, 0, 0, 0))
      return false;
    cap[n] = candidate;
    return true;
  }
};
} // namespace local_cert
void prepare() {
  constexpr int proposed[] = {
      0,  1,  2,  3,  4,  4,  5,  6,  7,  8,  8,  9,  10, 11, 12, 12,
      13, 14, 15, 16, 16, 16, 16, 16, 17, 18, 18, 19, 20, 21, 21, 22,
      22, 23, 24, 24, 25, 26, 27, 28, 28, 29, 30, 31, 32, 32, 32, 32,
      32, 33, 33, 34, 35, 35, 36, 36, 37, 38, 39, 40, 40, 41, 42, 43,
      44, 44, 45, 46, 47, 48, 48, 48, 48, 48, 48, 48};
  local_cert::Cert cert;
  for (int i = 1; i <= 75; i++) {
    if (!cert.check(i, proposed[i]))
      throw 15;
    ranks[i] = proposed[i];
  }
  for (int i = 76; i <= 128; i++) {
    ranks[i] = i;
    for (int j = 1; j < i; j++)
      ranks[i] = std::min(ranks[i], ranks[j] + ranks[i - j]);
  }
  for (int i = 1; i < 65536; i++) {
    exact16[i] = pc(i);
    for (int d = 1; d <= 3; d++) {
      int s = i & (i >> d) & (i >> (2 * d)) & (i >> (3 * d)) & (i >> (4 * d));
      if (!s)
        continue;
      int a = lo(s), m = 0;
      for (int t = 0; t < 5; t++)
        m = std::max(m, int(exact16[i ^ (1 << (a + t * d))]));
      exact16[i] = m;
      break;
    }
  }
  for (int d = 1; 4 * d < 128; d++)
    for (int a = 0; a + 4 * d < 128; a++) {
      U m[2] = {};
      for (int j = 0; j < 5; j++) {
        int pos = a + j * d;
        m[pos / 64] |= bit(pos % 64);
      }
      if (m[1])
        rows.push_back({m[0], m[1]});
    }
}

std::array<std::array<std::array<H, 256>, 8>, 2> sep_packs;
std::array<std::array<std::vector<uint8_t>, 8192>, 4> sep_tables;
void sep_init() {
  for (int side = 0; side < 2; side++)
    for (int i = 0; i < 64; i++) {
      int z = 64 * side + i, r = z % 5, first = (63 - r) / 5 + 1,
          pos = z / 5 - (side ? first : 0);
      for (int b = 0; b < 256; b++)
        if ((b >> (i % 8)) & 1)
          sep_packs[side][i / 8][b] |= H(1) << (16 * r + pos);
    }
}
H sep_pack(U z, int side) {
  H p = 0;
  for (int i = 0; i < 8; i++) {
    p |= sep_packs[side][i][z & 255];
    z >>= 8;
  }
  return p;
}
const uint8_t *sep_ranks(unsigned f, int left, int right) {
  auto &tab = sep_tables[2 * (left - 12) + (right - 12)][f];
  if (!tab.empty())
    return tab.data();
  int width = left + right;
  tab.resize(1u << right);
  for (unsigned v = 1; v < tab.size(); v++) {
    unsigned m = f | (v << left);
    int w = pc(v);
    for (int d = 1; 4 * d < width; d++) {
      unsigned b =
          m & (m >> d) & (m >> (2 * d)) & (m >> (3 * d)) & (m >> (4 * d));
      if (!b)
        continue;
      int a = lo(b);
      w = 0;
      for (int k = 0; k < 5; k++) {
        int i = a + k * d - left;
        if (i >= 0)
          w = std::max(w, int(tab[v ^ (1u << i)]));
      }
      break;
    }
    tab[v] = w;
  }
  return tab.data();
}

struct Geometry {
  std::array<const uint8_t *, 5> tab;
  Geometry(U f) {
    H packed = sep_pack(f, 0);
    for (int r = 0; r < 5; r++) {
      int l = (63 - r) / 5 + 1, tot = (127 - r) / 5 + 1;
      unsigned sub = unsigned(packed) & 8191;
      tab[r] = sep_ranks(sub, l, tot - l);
      packed >>= 16;
    }
  }
  bool possible(U chosen, U avail, int wanted) {
    H packed = sep_pack(chosen | avail, 1);
    int w = 0;
    for (int r = 0; r < 5; r++) {
      w += tab[r][unsigned(packed) & 8191];
      packed >>= 16;
    }
    return w >= wanted;
  }
};
// At a forward decision node, three already chosen consecutive members of
// an arithmetic progression forbid taking both of its two final positions.
std::array<U, 32> even_run{};
void pair_init() {
  for (int d = 1; d <= 31; ++d)
    for (int j = 0; j < 64; ++j)
      if ((j / d) % 2 == 0)
        even_run[d] |= bit(j);
}
struct PairCover {
  U fixed;
  explicit PairCover(U f) : fixed(f) {}
  bool possible(const Geometry &g, U chosen, U available, int wanted) const {
    H x = fixed | (H(chosen) << 64);
    U free = available;
    int held = 0;
    for (int d = 1; d <= 31; ++d) {
      U starts = U(((x << d) & (x << (2 * d)) & (x << (3 * d))) >> 64);
      U edges = starts & free & (free >> d);
      U a = edges & even_run[d];
      free &= ~(a | (a << d));
      U b = edges & free & (free >> d);
      free &= ~(b | (b << d));
      held += pc(a | b);
    }
    if (held + chunk(free) + pc(chosen) < wanted)
      return false;
    int best = held;
    H y = sep_pack(free | chosen, 1);
    for (int r = 0; r < 5; ++r) {
      best += g.tab[r][unsigned(y) & 8191];
      y >>= 16;
    }
    return best >= wanted;
  }
};
struct Search {
  Geometry geom;
  PairCover pairs;
  std::array<std::vector<std::pair<U, U>>, 64> trigger;
  std::array<int, 65> prefix;
  U blocked = 0, witness = 0;
  int want;
  long long nodes = 0;
  Search(U f) : geom(f), pairs(f), want(goal - pc(f)) {
    for (int i = 0; i <= 64; i++) {
      prefix[i] = ranks[i];
      for (int a = 0; a < 64; a++)
        prefix[i] = std::min(prefix[i], ranks[64 + i - a] - pc(f & ~low(a)));
    }
    for (auto [condition, e] : rows)
      if ((f & condition) == condition) {
        int j = hi(e);
        U b = bit(j);
        U rest = e ^ b;
        if (!rest)
          blocked |= b;
        else {
          int i = hi(rest);
          trigger[i].push_back({rest ^ bit(i), b});
        }
      }
  }
  bool dfs(int i, U chosen, int n, U off) {
    if (n == want) {
      if (!geom.possible(chosen, 0, want))
        return false;
      witness = chosen;
      return true;
    }
    if (i == 64 || n > prefix[i] || n + ranks[64 - i] < want)
      return false;
    U avail = ~(off | low(i));
    if (pc(avail) < want - n || chunk(avail) < want - n)
      return false;
    if (i % 4 == 0 && !geom.possible(chosen, avail, want))
      return false;
    if (i % 8 == 0 && chunk(avail >> i) < want - n)
      return false;
    if (i % 8 == 0 && i <= 32 && !pairs.possible(geom, chosen, avail, want))
      return false;
    ++nodes;
    if (!(off & bit(i)) && n < prefix[i + 1]) {
      U bad = off;
      for (auto [a, b] : trigger[i])
        if ((chosen & a) == a)
          bad |= b;
      if (dfs(i + 1, chosen | bit(i), n + 1, bad))
        return true;
    }
    return dfs(i + 1, chosen, n, off);
  }
};
long long masks = 0, nodes_total = 0, generator_nodes = 0;
int density = 41;
void cover_fixed(U f) {
  if (!safe(f, 64) || pc(f) != density)
    throw 10;
  Search search(f);
  if (search.dfs(0, 0, 0, search.blocked)) {
    std::ofstream o("counterexample.txt");
    H x = f | (H(search.witness) << 64);
    for (int d = 1; 4 * d < 128; d++)
      if (x & (x >> d) & (x >> (2 * d)) & (x >> (3 * d)) & (x >> (4 * d)))
        throw 11;
    for (int j = 0; j < 128; j++)
      if (x >> j & 1)
        o << j + 1 << " ";
    o << std::endl;
    std::exit(1);
  }
  ++masks;
  nodes_total += search.nodes;
  if (masks % 100000 == 0)
    std::cout << "progress " << masks << " nodes " << nodes_total << std::endl;
}
void enumerate(int i, int n, U mask, U off) {
  if (n == density) {
    cover_fixed(mask);
    return;
  }
  if (i == 64 || n + ranks[64 - i] < density)
    return;
  U avail = (~off) >> i;
  if (n + pc(avail) < density || n + chunk(avail) < density)
    return;
  ++generator_nodes;
  U b = bit(i);
  if (!(b & off)) {
    U newoff = off;
    for (int d = 1; 3 * d <= i && i + d < 64; d++)
      if (((mask >> (i - d)) & (mask >> (i - 2 * d)) & (mask >> (i - 3 * d))) &
          1)
        newoff |= bit(i + d);
    enumerate(i + 1, n + 1, mask | b, newoff);
  }
  enumerate(i + 1, n, mask, off);
}
int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  density = std::stoi(argv[1]);
  if (density < 40 || density > 44)
    return 2;
  prepare();
  sep_init();
  pair_init();
  if (ranks[32] != 22 || ranks[64] > 44)
    throw 55;
  enumerate(0, 0, 0, 0);
  const std::array<long long, 5> expected{14333199, 891908, 40043, 1152, 16};
  if (masks != expected[density - 40])
    return 3;
  std::cout << "NO 74, half size " << density << " masks " << masks
            << " generator nodes " << generator_nodes << " completion nodes "
            << nodes_total << std::endl;
}
