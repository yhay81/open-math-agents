// Rule out a 77-point five-term-progression-free subset of [1,128].
// Build with clang++ or g++, -std=c++20 -O3. No libraries or data files.
// The only external numerical premise is r_5(115) <= 67, from OEIS A003004.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using Mask = std::uint64_t;
using Board = unsigned __int128;
using Clause = std::pair<Mask, Mask>;
constexpr int target = 77;
constexpr int ranks[65] = {0,  1,  2,  3,  4,  4,  5,  6,  7,  8,  8,  9,  10,
                           11, 12, 12, 13, 14, 15, 16, 16, 16, 16, 16, 17, 18,
                           18, 19, 20, 21, 21, 22, 22, 23, 24, 24, 25, 26, 27,
                           28, 28, 29, 30, 31, 32, 32, 32, 32, 32, 33, 33, 34,
                           35, 35, 36, 36, 37, 38, 39, 40, 40, 41, 42, 43, 44};
std::array<unsigned char, 65536> local_rank{};

Mask bit(int position) { return Mask(1) << position; }
Board board_bit(int position) { return Board(1) << position; }
int lo(Mask m) { return std::countr_zero(m); }
int hi(Mask m) { return 63 - std::countl_zero(m); }

void prepare_local_ranks() {
  std::vector<unsigned> aps;
  for (int d = 1; 4 * d < 16; ++d)
    for (int a = 0; a + 4 * d < 16; ++a)
      aps.push_back(
          (1u | 1u << d | 1u << (2 * d) | 1u << (3 * d) | 1u << (4 * d)) << a);
  for (unsigned m = 1; m < local_rank.size(); ++m) {
    local_rank[m] = std::popcount(m);
    for (unsigned e : aps)
      if ((m & e) == e) {
        unsigned char cap = 0;
        for (unsigned rest = e; rest; rest &= rest - 1)
          cap = std::max(cap, local_rank[m ^ (rest & -rest)]);
        local_rank[m] = cap;
        break;
      }
  }
}

int four_chunk_bound(Mask m) {
  return local_rank[m & 65535] + local_rank[(m >> 16) & 65535] +
         local_rank[(m >> 32) & 65535] + local_rank[m >> 48];
}

namespace small_cert {
using Mask = std::uint64_t;
std::array<int, 52> cap{};
std::array<std::vector<Mask>, 52> endings;
std::uint64_t nodes;
int n, target;

bool possible(int i, int used, Mask mask) {
  ++nodes;
  if (used >= target)
    return true;
  if (i == n)
    return false;
  if (i && used + cap[n - i] < target)
    return false;
  Mask bit = Mask(1) << i;
  // The rightmost point n-1 can be assumed present, since this
  // search runs only when target exceeds the proven bound for n-1.
  if (i != n - 1 && i && possible(i + 1, used, mask))
    return true;
  for (Mask rest : endings[i])
    if ((mask & rest) == rest)
      return false;
  Mask after = mask | bit;
  // Any occupied suffix of [0,i] obeys its own previously proved bound.
  for (int l = 1; l <= i + 1 && l < n; l++) {
    Mask segment = ((Mask(1) << l) - 1) << (i + 1 - l);
    if (std::popcount(after & segment) > cap[l])
      return false;
  }
  return possible(i + 1, used + 1, after);
}

int verify() {
  const std::array<int, 52> proposed = {
      0,  1,  2,  3,  4,  4,  5,  6,  7,  8,  8,  9,  10, 11, 12, 12, 13, 14,
      15, 16, 16, 16, 16, 16, 17, 18, 18, 19, 20, 21, 21, 22, 22, 23, 24, 24,
      25, 26, 27, 28, 28, 29, 30, 31, 32, 32, 32, 32, 32, 33, 33, 34};
  if (!std::equal(proposed.begin(), proposed.end(), ranks))
    return 3;
  for (int last = 0; last <= 50; ++last)
    for (int d = 1; 4 * d <= last; ++d) {
      Mask rest = 0;
      for (int k = 1; k <= 4; ++k)
        rest |= Mask(1) << (last - k * d);
      endings[last].push_back(rest);
    }
  for (n = 1; n <= 51; n++) {
    cap[n] = cap[n - 1] + 1;
    if (cap[n] > proposed[n]) {
      target = proposed[n] + 1;
      nodes = 0;
      if (possible(0, 0, 0)) {
        std::printf("failed n=%d upper=%d\n", n, proposed[n]);
        return 1;
      }
      cap[n] = proposed[n];
    }
    if (cap[n] != proposed[n])
      return 2;
  }
  return 0;
}

} // namespace small_cert

int count_board(Board x) {
  return std::popcount(Mask(x)) + std::popcount(Mask(x >> 64));
}
struct EndCase {
  int left, right;
  Board yes, no;
};
std::vector<EndCase> end_cases() {
  std::vector<unsigned> patterns;
  for (unsigned m = 0; m < (1u << 13); m++) {
    if (std::popcount(m) < 10)
      continue;
    bool good = true;
    for (int d = 1; 4 * d < 13; d++)
      if (m & (m >> d) & (m >> (2 * d)) & (m >> (3 * d)) & (m >> (4 * d)))
        good = false;
    if (good)
      patterns.push_back(m);
  }
  if (patterns.size() != 34)
    throw std::logic_error("end-pattern count");
  std::vector<std::pair<Board, int>> windows;
  for (int k = 5; k <= 115; k++) {
    if (k > 51 && k != 115)
      continue;
    int upper = (k == 115 ? 67 : ranks[k]);
    bool decomposable = false;
    if (k != 115)
      for (int t = 1; 2 * t <= k; t++)
        if (ranks[t] + ranks[k - t] <= upper)
          decomposable = true;
    if (decomposable)
      continue;
    for (int d = 1; (k - 1) * d < 128; d++) {
      Board shape = 0;
      for (int z = 0; z < k; z++)
        shape |= board_bit(z * d);
      for (int a = 0; a + (k - 1) * d < 128; a++)
        windows.push_back({shape << a, upper});
    }
  }
  std::vector<EndCase> cases;
  for (size_t l = 0; l < patterns.size(); l++)
    for (size_t r = l; r < patterns.size(); r++) {
      Board yes = 0, no = 0;
      for (int i = 0; i < 13; i++) {
        ((patterns[l] >> i) & 1 ? yes : no) |= board_bit(i);
        ((patterns[r] >> i) & 1 ? yes : no) |= board_bit(127 - i);
      }
      bool possible = true;
      while (possible) {
        Board old = yes | no;
        for (auto [w, upper] : windows) {
          int present = count_board(yes & w), outside = count_board(~(w | no));
          if (present > upper || outside < target - upper) {
            possible = false;
            break;
          }
          if (present == upper)
            no |= w & ~yes;
          if (outside == target - upper)
            yes |= ~(w | no);
          if (yes & no) {
            possible = false;
            break;
          }
        }
        if (old == (yes | no))
          break;
      }
      if (possible)
        cases.push_back({int(l), int(r), yes, no});
    }
  if (cases.size() != 264)
    throw std::logic_error("surviving end count");
  return cases;
}
struct Search {
  int parity;
  Mask yes[2]{}, no[2]{}, completion = 0;
  std::vector<Clause> units, pairs, all_edges;
  std::uint64_t leaves = 0, extra = 0, exact_nodes = 0, undecided = 0;
  Search(Board given, Board zeros, int p) : parity(p) {
    for (int i = 0; i < 128; i++) {
      if (given & board_bit(i))
        yes[i % 2] |= bit(i / 2);
      if (zeros & board_bit(i))
        no[i % 2] |= bit(i / 2);
    }
    for (int d = 1; 4 * d < 128; d++)
      for (int a = 0; a + 4 * d < 128; a++) {
        Mask layer[2]{};
        for (int j = 0; j < 5; j++) {
          int pos = a + j * d;
          layer[pos % 2] |= bit(pos / 2);
        }
        if ((layer[0] & no[0]) || (layer[1] & no[1]))
          continue;
        Mask primary = layer[p] & ~yes[p], other = layer[1 - p] & ~yes[1 - p];
        if (!other)
          continue; // The primary lists and their join already enforce this
                    // row.
        all_edges.push_back({primary, other});
        if (std::has_single_bit(other))
          units.push_back({primary, other});
        if (std::popcount(other) == 2 && ((lo(other) ^ hi(other)) & 1))
          pairs.push_back({primary, other});
      }
  }
  bool augment(int l, const std::array<Mask, 64> &adjacency, Mask &seen,
               std::array<int, 64> &partner) const {
    for (Mask m = adjacency[l]; m; m &= m - 1) {
      int r = lo(m);
      if (seen & bit(r))
        continue;
      seen |= bit(r);
      if (partner[r] < 0 || augment(partner[r], adjacency, seen, partner)) {
        partner[r] = l;
        return true;
      }
    }
    return false;
  }

  bool exclude_other(Mask chosen, int need) {
    Mask unavailable = no[1 - parity];
    for (auto [condition, point] : units)
      if ((chosen & condition) == condition)
        unavailable |= point;
    Mask available = ~unavailable;
    int capacity = std::popcount(available);
    if (capacity < need || four_chunk_bound(available) < need)
      return true;
    std::array<Mask, 64> adjacency{};
    Mask used = unavailable;
    int greedy = 0;
    for (auto [condition, edge] : pairs) {
      if ((edge & unavailable) || (chosen & condition) != condition)
        continue;
      if (!(used & edge)) {
        used |= edge;
        if (capacity - ++greedy < need)
          return true;
      }
      int l = lo(edge), r = hi(edge);
      if (l & 1)
        std::swap(l, r);
      adjacency[l] |= bit(r);
    }
    std::array<int, 64> partner;
    partner.fill(-1);
    for (int l = 0; l < 64; l += 2) {
      Mask seen = 0;
      if (augment(l, adjacency, seen, partner) && --capacity < need)
        return true;
    }
    ++extra;
    std::array<std::vector<Mask>, 6> forbidden;
    for (auto [cond, edge] : all_edges)
      if (!(edge & unavailable) && (chosen & cond) == cond)
        forbidden[std::popcount(edge)].push_back(edge);
    return !exact_second(available, forbidden, need);
  }

  bool exact_second(Mask allowed, const std::array<std::vector<Mask>, 6> &edges,
                    int need) {
    ++exact_nodes;
    int n = std::popcount(allowed);
    if (n < need || four_chunk_bound(allowed) < need)
      return false;
    Mask packed = 0, branch = 0;
    int holes = 0;
    for (int k = 1; k <= 5; k++)
      for (auto e : edges[k])
        if ((allowed & e) == e) {
          if (!branch)
            branch = e;
          if (!(packed & e)) {
            packed |= e;
            if (n - ++holes < need)
              return false;
          }
        }
    if (!branch) {
      completion = allowed;
      return true;
    }
    for (Mask v = branch; v; v &= v - 1)
      if (exact_second(allowed ^ (v & -v), edges, need))
        return true;
    return false;
  }
};
using B = uint32_t;
using H = unsigned __int128;
constexpr int caps[33] = {0,  1,  2,  3,  4,  4,  5,  6,  7,  8,  8,
                          9,  10, 11, 12, 12, 13, 14, 15, 16, 16, 16,
                          16, 16, 17, 18, 18, 19, 20, 21, 21, 22, 22};
struct Quarter {
  B on = 0, off = 0;
  std::vector<B> endings[32], groups[33];
  void generate(int x, B chosen, int count) {
    if (x == 32) {
      if (count >= 17)
        groups[count].push_back(chosen);
      return;
    }
    if (count + caps[32 - x] < 17)
      return;
    B b = B(1) << x;
    if (!(on & b))
      generate(x + 1, chosen, count);
    if (off & b)
      return;
    for (B e : endings[x])
      if ((chosen & e) == e)
        return;
    generate(x + 1, chosen | b, count + 1);
  }
  Quarter(int p, H fixed, H absent) {
    H layer = 0;
    for (int i = 0; i < 32; i++) {
      H v = H(1) << (4 * i + p);
      layer |= v;
      if (v & fixed)
        on |= B(1) << i;
      if (v & absent)
        off |= B(1) << i;
    }
    for (int d = 1; 4 * d < 128; d++)
      for (int a = 0; a + 4 * d < 128; a++) {
        H e = 0;
        for (int j = 0; j < 5; j++)
          e |= H(1) << (a + j * d);
        if ((e & absent) || (e & ~(layer | fixed)))
          continue;
        B required = 0;
        for (int i = 0; i < 32; i++)
          if (e & (H(1) << (4 * i + p)))
            required |= B(1) << i;
        if (!required)
          throw std::logic_error("infeasible fixed input");
        int last = 31 - std::countl_zero(required);
        endings[last].push_back(required ^ (B(1) << last));
      }
    generate(0, 0, 0);
  }
};
std::uint64_t spread(B x) {
  uint64_t v = x;
  v = (v | (v << 16)) & 0x0000ffff0000ffffULL;
  v = (v | (v << 8)) & 0x00ff00ff00ff00ffULL;
  v = (v | (v << 4)) & 0x0f0f0f0f0f0f0f0fULL;
  v = (v | (v << 2)) & 0x3333333333333333ULL;
  return (v | (v << 1)) & 0x5555555555555555ULL;
}
using Conditions = std::vector<std::pair<B, std::vector<B>>>;
Conditions conditions(int p, int pq, H fixed, H absent) {
  std::unordered_map<B, std::vector<B>> bad;
  for (int d = 1; 4 * d < 128; d++)
    for (int x = 0; x + 4 * d < 128; x++) {
      B local[2]{};
      bool valid = true;
      for (int j = 0; j < 5; j++) {
        int v = x + j * d;
        if (fixed & (H(1) << v))
          continue;
        if ((v & 1) != p || (absent & (H(1) << v))) {
          valid = false;
          break;
        }
        local[(v >> 1) & 1] |= B(1) << (v / 4);
      }
      if (valid && local[0] && local[1])
        bad[local[1 - pq]].push_back(local[pq]);
    }
  Conditions out(bad.begin(), bad.end());
  std::sort(out.begin(), out.end(), [](const auto &a, const auto &b) {
    return std::popcount(a.first) < std::popcount(b.first);
  });
  return out;
}
// A direct bit-parallel packing of the forced holes and disjoint pairs in
// the opposite parity. All indices here are compressed to a 64-site line.
bool quick_opposite(Mask selected, int p, Mask mandatory, Mask absent,
                    int need) {
  Mask edges[16], blocked = absent;
  for (int t = 0; t < 16; t++) {
    const int d = 2 * t + 1;
    Mask neighbor = selected & (selected >> d);
    Mask pair = (neighbor & (selected >> (2 * d))) << (t + p);
    // The progressions beginning on the other parity have three
    // opposite sites b,b+d,b+2d and two selected sites between them.
    Mask triple = neighbor >> (t + 1 - p);
    Mask h0 = mandatory, h1 = h0 >> d, h2 = h0 >> (2 * d);
    blocked |= (pair & (h0 >> d)) | ((pair & h0) << d);
    blocked |= (triple & h1 & h2) | ((triple & h0 & h2) << d) |
               ((triple & h0 & h1) << (2 * d));
    edges[t] = pair | (triple & h2) | ((triple & h0) << d);
  }
  Mask free = ~blocked;
  int bound = std::popcount(free);
  if (bound < need || four_chunk_bound(free) < need)
    return true;
  constexpr Mask even = 0x5555555555555555ull;
  for (int t = 0; t < 16; t++) {
    const int d = 2 * t + 1;
    Mask left = edges[t] & free & (free >> d) & even;
    free &= ~(left | (left << d));
    Mask other = edges[t] & free & (free >> d) & ~even;
    free &= ~(other | (other << d));
    bound -= std::popcount(left | other);
    if (bound < need)
      return true;
  }
  return false;
}
void combine(Search &S, int p, int q, const std::vector<B> &a,
             const std::vector<B> &b, int total, const Conditions &forbid,
             int depth, unsigned residue) {
  if (a.empty() || b.empty())
    return;
  const size_t words = (b.size() + 63) / 64, rows = forbid.size();
  std::vector<uint64_t> table(words * rows);
  for (size_t w = 0; w < words; w++)
    for (size_t r = 0; r < rows; r++) {
      uint64_t mask = 0;
      auto e = forbid[r].first;
      for (size_t j = w * 64; j < std::min(b.size(), (w + 1) * 64); j++)
        if ((b[j] & e) == e)
          mask |= bit(j % 64);
      table[w * rows + r] = mask;
    }
  std::vector<unsigned> active;
  for (size_t i = residue; i < a.size(); i += 1u << depth) {
    B A = a[i];
    active.clear();
    for (unsigned r = 0; r < rows; r++)
      for (auto e : forbid[r].second)
        if ((e & A) == e) {
          active.push_back(r);
          break;
        }
    uint64_t seed = spread(A) << q;
    for (size_t w = 0; w < words; w++) {
      uint64_t ok = (w + 1 < words || b.size() % 64 == 0)
                        ? ~Mask(0)
                        : (bit(b.size() % 64) - 1);
      auto row = table.data() + w * rows;
      for (auto r : active) {
        ok &= ~row[r];
        if (!ok)
          break;
      }
      while (ok) {
        B bmask = b[w * 64 + lo(ok)];
        ok &= ok - 1;
        uint64_t dense = seed | (spread(bmask) << (1 - q));
        ++S.leaves;
        if (!quick_opposite(dense, p, S.yes[1 - p], S.no[1 - p], 77 - total) &&
            !S.exclude_other(dense, 77 - total)) {
          Board witness = 0;
          for (int j = 0; j < 64; j++) {
            if (dense & bit(j))
              witness |= board_bit(2 * j + p);
            if (S.completion & bit(j))
              witness |= board_bit(2 * j + 1 - p);
          }
          for (int d = 1; 4 * d < 128; d++)
            if (witness & (witness >> d) & (witness >> (2 * d)) &
                (witness >> (3 * d)) & (witness >> (4 * d)))
              throw std::logic_error("bad witness");
          if (count_board(witness) < target)
            throw std::logic_error("short witness");
          std::cout << "WITNESS";
          for (int j = 0; j < 128; j++)
            if (witness & board_bit(j))
              std::cout << ' ' << j + 1;
          std::cout << std::endl;
          std::exit(1);
        }
      }
    }
  }
}

int main(int argc, char **argv) {
  prepare_local_ranks();
  if (small_cert::verify() != 0)
    throw std::logic_error("small-interval verification failed");
  if (!std::equal(caps, caps + 33, ranks))
    throw std::logic_error("quarter ranks differ");
  auto cases = end_cases();
  if (argc == 3 && std::string(argv[1]) == "--rotate") {
    int start = std::stoi(argv[2]);
    if (start < 0 || start >= int(cases.size()))
      return 2;
    std::rotate(cases.begin(), cases.begin() + start, cases.end());
    argc = 1;
  }
  if (argc == 2 && std::string(argv[1]) == "--cases") {
    auto print = [](Board x) {
      const char *h = "0123456789abcdef";
      for (int i = 31; i >= 0; i--)
        std::cout << h[unsigned((x >> (4 * i)) & 15)];
    };
    for (auto c : cases) {
      std::cout << c.left << ':' << c.right << ' ';
      print(c.yes);
      std::cout << ' ';
      print(c.no);
      std::cout << std::endl;
    }
    return 0;
  }
  if (argc != 1 && argc != 3)
    return 2;
  unsigned done = 0;
  for (auto c : cases)
    for (int p = 0; p < (c.left == c.right ? 1 : 2); p++) {
      std::string key = std::to_string(c.left) + ":" + std::to_string(c.right);
      if (argc == 3 && (key != argv[1] || p != std::stoi(argv[2])))
        continue;
      Search cert(c.yes, c.no, p);
      Quarter left(p, c.yes, c.no), right(p + 2, c.yes, c.no);
      auto forward = conditions(p, 0, c.yes, c.no),
           reverse = conditions(p, 1, c.yes, c.no);
      for (int i = 17; i <= 22; i++)
        for (int j = 17; j <= 22; j++)
          if (i + j >= 39) {
            if (left.groups[i].size() <= right.groups[j].size())
              combine(cert, p, 0, left.groups[i], right.groups[j], i + j,
                      forward, 0, 0);
            else
              combine(cert, p, 1, right.groups[j], left.groups[i], i + j,
                      reverse, 0, 0);
          }
      ++done;
      std::cout << key << ' ' << p << " primary=" << cert.leaves
                << " exact-searches=" << cert.extra
                << " exact-nodes=" << cert.exact_nodes
                << " unresolved=" << cert.undecided << std::endl;
      if (cert.undecided)
        return 1;
    }
  if (argc == 3)
    return done == 1 ? 0 : 2;
  if (done != 510)
    throw std::logic_error("incomplete proof branches");
  std::cout << "All 510 branches excluded a 77-point set; r_5(128) <= 76."
            << std::endl;
  return 0;
}
