#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using T = uint64_t;
struct FastNegative {
  using T = uint64_t;
  using W = __uint128_t;
  std::array<std::vector<T>, 3> opts[2];
  std::array<std::vector<int8_t>, 4> cache;
  FastNegative() {
    for (int n : {18, 19}) {
      for (int loss = 0; loss <= 2; loss++) {
        int h = 2 + loss;
        for (T m = (T(1) << h) - 1; m < T(1) << n;) {
          T f = (T(1) << n) - 1 - m;
          bool yes = true;
          for (int d = 1; 6 * d < n && yes; d++) {
            T v = f;
            for (int j = 1; j < 7; j++)
              v &= f >> (j * d);
            yes = !v;
          }
          if (yes)
            opts[n - 18][loss].push_back(f);
          T z = m & -m, y = m + z;
          m = y + ((y ^ m) / z >> 2);
        }
      }
    }
    for (int i = 0; i < 4; i++)
      cache[i].assign(1u << (22 + i / 2), -1);
  }
  static bool freePair(T l, T r, int nl, int nr) {
    T v = l | (r << nl);
    for (int d = 1; 6 * d < nl + nr; d++) {
      T a = v & (v >> d), b = a & (a >> (2 * d)),
        run = b & (v >> (4 * d)) & (a >> (5 * d));
      if (run)
        return false;
    }
    return true;
  }
  int get(unsigned l, unsigned b, int nl, int nr) {
    auto &val = cache[(nl - 18) * 2 + nr - 18][(l << 4) | b];
    if (val >= 0)
      return val;
    int c = std::min(nr - 2, nl + nr - 5 - std::popcount(l));
    for (; c >= nr - 4; c--) {
      for (T m : opts[nr - 18][nr - 2 - c])
        if (!(m & b) && freePair(l, m, nl, nr)) {
          val = c;
          return c;
        }
    }
    val = c;
    return c;
  }
  bool allowed(const std::array<unsigned, 7> &l, unsigned ban) {
    int total = 0, least = 25;
    for (int r = 0; r < 7; r++) {
      int nl = (127 - r) / 7 + 1, nr = (255 - r) / 7 + 1 - nl;
      int c = get(l[r], (ban >> (4 * r)) & 15u, nl, nr);
      total += c;
      least = std::min(least, c);
    }
    return total - least >= 96;
  }
};

namespace scanner {
struct Imp {
  T req;
  T off;
};
struct Ban {
  T req;
  unsigned ban;
  unsigned row;
};
struct Scan {
  int target;
  int ranks[65]{};
  std::array<std::vector<Imp>, 64> edges;
  std::array<std::vector<Ban>, 64> crossing;
  FastNegative profile;
  std::array<unsigned, 7> cells{};
  std::array<int, 7> values{}, nl{}, nr{};
  std::array<unsigned char, 65536> small{};
  std::ofstream out;
  uint64_t found = 0, nodes = 0, blocked = 0;
  int initial = 0, minimum = 30;
  Scan(int t, const char *file) : target(t), out(file, std::ios::binary) {
    std::ifstream f("ranks.log");
    std::string s;
    while (std::getline(f, s)) {
      int i, r;
      if (std::sscanf(s.c_str(), "rank %d %d", &i, &r) == 2)
        ranks[i] = r;
    }
    if (ranks[64] != 50)
      std::abort();
    std::vector<int> tiny;
    for (int d = 1; 6 * d < 16; d++)
      for (int a = 0; a + 6 * d < 16; a++) {
        int e = 0;
        for (int j = 0; j < 7; j++)
          e |= 1 << (a + j * d);
        tiny.push_back(e);
      }
    for (unsigned v = 1; v < 65536; v++) {
      unsigned b = 0;
      for (int e : tiny)
        if ((v & e) == (unsigned)e) {
          b = e;
          break;
        }
      if (!b)
        small[v] = std::popcount(v);
      else
        for (unsigned m = b; m; m &= m - 1)
          small[v] = std::max(small[v], small[v ^ (m & -m)]);
    }
    for (int i = 0; i < 64; i++) {
      for (int d = 1; i - d >= 0 && i + 5 * d < 64; d++) {
        T req = 0;
        for (int j = 1; j < 6; j++)
          req |= T(1) << (i + j * d);
        edges[i].push_back({req, T(1) << (i - d)});
      }
      for (int d = 1; i + 5 * d < 64; d++)
        if (i + 6 * d >= 64) {
          T req = 0;
          for (int j = 1; j < 6; j++)
            req |= T(1) << (i + j * d);
          int v = i + 6 * d - 64, r = (128 + v) % 7, b = (v - (r + 5) % 7) / 7;
          crossing[i].push_back({req, 1u << (4 * r + b), 1u << r});
        }
    }
    for (int r = 0; r < 7; r++) {
      nl[r] = (127 - r) / 7 + 1;
      nr[r] = (255 - r) / 7 + 1 - nl[r];
      values[r] = profile.get(0, 0, nl[r], nr[r]);
      initial += values[r];
      minimum = std::min(minimum, values[r]);
    }
  }
  void dfs(T chosen, T rem, int need, unsigned bans, int sum, int least, T must,
           T skip) {
    nodes++;
    if (!need) {
      if (must)
        return;
      out.write((char *)&chosen, 8);
      found++;
      return;
    }
    if (std::popcount(rem) < need || (must & ~rem))
      return;
    int i = 63 - std::countl_zero(rem);
    if (ranks[i + 1] < need)
      return;
    if (small[rem & 65535] + small[(rem >> 16) & 65535] +
            small[(rem >> 32) & 65535] + small[rem >> 48] <
        need)
      return;
    T v = T(1) << i;
    rem ^= v;
    if (!(v & skip)) {
      int r = (64 + i) % 7;
      unsigned digit = 1u << ((64 + i) / 7);
      cells[r] ^= digit;
      unsigned next = bans, changes = 1u << r;
      for (auto e : crossing[i])
        if (!(e.req & ~chosen) && !(e.ban & next)) {
          next |= e.ban;
          changes |= e.row;
        }
      std::array<int, 7> old{};
      int ns = sum, nm = least;
      for (unsigned b = changes; b; b &= b - 1) {
        int c = std::countr_zero(b);
        old[c] = values[c];
        values[c] = profile.get(cells[c], (next >> (4 * c)) & 15, nl[c], nr[c]);
        ns += values[c] - old[c];
        nm = std::min(nm, values[c]);
      }
      if (ns - nm >= 96) {
        T a = rem;
        for (auto e : edges[i])
          if (!(e.req & ~chosen))
            a &= ~e.off;
        dfs(chosen | v, a, need - 1, next, ns, nm, must & ~v, skip);
      } else
        blocked++;
      for (unsigned b = changes; b; b &= b - 1) {
        int c = std::countr_zero(b);
        values[c] = old[c];
      }
      cells[r] ^= digit;
    }
    if (!(v & must))
      dfs(chosen, rem, need, bans, sum, least, must, skip);
  }
};
} // namespace scanner
namespace joiner {
T bit(int i) { return T(1) << i; }
T reverse64(T x) {
  x = ((x >> 1) & 0x5555555555555555ull) | ((x & 0x5555555555555555ull) << 1);
  x = ((x >> 2) & 0x3333333333333333ull) | ((x & 0x3333333333333333ull) << 2);
  x = ((x >> 4) & 0x0f0f0f0f0f0f0f0full) | ((x & 0x0f0f0f0f0f0f0f0full) << 4);
  return __builtin_bswap64(x);
}
struct Rule {
  T l, r;
};
struct Pair {
  T req, off;
};
struct Ban {
  T req;
  unsigned b, row;
};
struct Raw {
  T far, near;
  unsigned b, row;
};
struct Join {
  int k = 7, target;
  int rank[65]{};
  unsigned char small[65536]{};
  std::array<std::vector<Rule>, 64> all;
  std::array<std::vector<Pair>, 64> fire;
  std::array<std::vector<Raw>, 128> raws;
  std::array<std::vector<Ban>, 64> update;
  std::array<T, 64> one{};
  FastNegative prof;
  std::array<unsigned, 7> cells{};
  std::array<int, 7> val{}, nl{}, nr{};
  T near;
  std::ofstream out;
  uint64_t nodes = 0, found = 0, blocked = 0, examined = 0;
  Join(int t, const char *file) : target(t), out(file, std::ios::binary) {
    std::ifstream f("ranks.log");
    std::string s;
    while (std::getline(f, s)) {
      int n, r;
      if (std::sscanf(s.c_str(), "rank %d %d", &n, &r) == 2)
        rank[n] = r;
    }
    if (rank[64] != 50)
      std::abort();
    std::vector<int> es;
    for (int d = 1; 6 * d < 16; d++)
      for (int a = 0; a + 6 * d < 16; a++) {
        int e = 0;
        for (int j = 0; j < 7; j++)
          e |= 1 << (a + j * d);
        es.push_back(e);
      }
    for (unsigned m = 1; m < 65536; m++) {
      unsigned e = 0;
      for (int a : es)
        if ((m & a) == (unsigned)a) {
          e = a;
          break;
        }
      if (!e)
        small[m] = std::popcount(m);
      else
        for (unsigned q = e; q; q &= q - 1)
          small[m] = std::max(small[m], small[m ^ (q & -q)]);
    }
    for (int i = 0; i < 64; i++)
      for (int d = 1; 6 * d <= 64 + i; d++) {
        Rule e{};
        for (int j = 1; j < 7; j++) {
          int x = 64 + i - j * d;
          if (x < 64)
            e.l |= bit(x);
          else
            e.r |= bit(x - 64);
        }
        all[i].push_back(e);
      }
    for (int x = 0; x < 128; x++)
      for (int d = 1; x + 5 * d < 128; d++)
        if (x + 6 * d >= 128) {
          Raw e{};
          for (int j = 1; j < 6; j++) {
            int a = x + j * d;
            if (a < 64)
              e.far |= bit(63 - a);
            else
              e.near |= bit(a - 64);
          }
          int z = x + 6 * d, r = z % 7, j = (z - (128 + (r + 5) % 7)) / 7;
          e.b = 1u << (4 * r + j);
          e.row = 1u << r;
          raws[x].push_back(e);
        }
    for (int r = 0; r < 7; r++) {
      nl[r] = (127 - r) / 7 + 1;
      nr[r] = (255 - r) / 7 + 1 - nl[r];
    }
  }
  void rec(T chosen, T rem, int need, unsigned bans, int sum, int least) {
    nodes++;
    if (!need) {
      for (unsigned n : cells)
        if (!n)
          return;
      T far = reverse64(chosen);
      out.write((char *)&far, 8);
      out.write((char *)&near, 8);
      found++;
      return;
    }
    if (std::popcount(rem) < need ||
        small[rem & 65535] + small[(rem >> 16) & 65535] +
                small[(rem >> 32) & 65535] + small[rem >> 48] <
            need)
      return;
    int i = std::countr_zero(rem);
    if (rank[64 - i] < need)
      return;
    T here = bit(i);
    rem ^= here;
    int x = 63 - i, r = x % 7;
    unsigned v = 1u << (x / 7), changes = 1u << r, nb = bans;
    cells[r] ^= v;
    for (auto e : update[i])
      if (!(e.req & ~chosen) && !(nb & e.b)) {
        nb |= e.b;
        changes |= e.row;
      }
    int ns = sum, nm = least;
    std::array<int, 7> old{};
    for (unsigned q = changes; q; q &= q - 1) {
      int c = std::countr_zero(q);
      old[c] = val[c];
      val[c] = prof.get(cells[c], (nb >> (4 * c)) & 15, nl[c], nr[c]);
      ns += val[c] - old[c];
      nm = std::min(nm, val[c]);
    }
    if (ns - nm >= 96) {
      T a = rem & ~one[i];
      for (auto e : fire[i])
        if (!(e.req & ~chosen))
          a &= ~e.off;
      rec(chosen | here, a, need - 1, nb, ns, nm);
    } else
      blocked++;
    for (unsigned q = changes; q; q &= q - 1) {
      int c = std::countr_zero(q);
      val[c] = old[c];
    }
    cells[r] ^= v;
    rec(chosen, rem, need, bans, sum, least);
  }
  void fix(T w) {
    examined++;
    near = w;
    T left = reverse64(w), available = ~T(0);
    unsigned bans = 0;
    cells.fill(0);
    for (int x = 0; x < 128; x++) {
      if (x < 64) {
        int i = 63 - x;
        update[i].clear();
        for (auto e : raws[x])
          if (!(e.near & ~w))
            update[i].push_back({e.far, e.b, e.row});
      } else if (w & bit(x - 64)) {
        cells[x % 7] |= 1u << (x / 7);
        for (auto e : raws[x])
          if (!(e.near & ~w))
            bans |= e.b;
      }
    }
    int sum = 0, least = 32;
    for (int r = 0; r < 7; r++) {
      val[r] = prof.get(cells[r], (bans >> (4 * r)) & 15, nl[r], nr[r]);
      sum += val[r];
      least = std::min(least, val[r]);
    }
    if (sum - least < 96)
      return;
    for (int i = 0; i < 64; i++) {
      one[i] = 0;
      fire[i].clear();
      for (auto e : all[i])
        if (!e.r && !(e.l & ~left)) {
          available ^= bit(i);
          break;
        }
    }
    std::array<std::vector<T>, 8> acts;
    for (int i = 0; i < 64; i++)
      if (available & bit(i))
        for (auto e : all[i])
          if (e.r && !(e.l & ~left) && !(e.r & ~available)) {
            T q = e.r | bit(i);
            acts[std::popcount(q)].push_back(q);
            int j = 63 - std::countl_zero(e.r);
            T old = e.r ^ bit(j);
            if (!old)
              one[j] |= bit(i);
            else
              fire[j].push_back({old, bit(i)});
          }
    for (int z = 0; z < 2; z++) {
      T used = ~available;
      int holes = std::popcount(used);
      for (int len = 2; len <= 7; len++) {
        auto &es = acts[len];
        if (z)
          std::reverse(es.begin(), es.end());
        for (T e : es)
          if (!(e & used)) {
            used |= e;
            holes++;
          }
      }
      if (64 - holes < target)
        return;
    }
    rec(0, available, target, bans, sum, least);
  }
};
} // namespace joiner

// Independent checks use ordinary loops over start points and distances.
bool directFree(T mask, int width) {
  for (int d = 1; 6 * d < width; ++d)
    for (int x = 0; x + 6 * d < width; ++x) {
      bool all = true;
      for (int j = 0; j < 7; ++j)
        all &= bool(mask & (T(1) << (x + j * d)));
      if (all)
        return false;
    }
  return true;
}
void checkProfiles() {
  FastNegative profile;
  T seed = 12345678901234567ULL;
  auto randomWord = [&]() {
    seed ^= seed << 13;
    seed ^= seed >> 7;
    seed ^= seed << 17;
    return seed;
  };
  for (int nl : {18, 19})
    for (int nr : {18, 19})
      for (int trial = 0; trial < 4; ++trial) {
        unsigned left = 0, bans = unsigned(randomWord() & 15);
        do
          left = randomWord() & ((1u << nl) - 1);
        while (!directFree(left, nl));
        int exact = 0;
        for (unsigned r = 0; r < (1u << nr); ++r)
          if (!(r & bans) && std::popcount(r) > exact) {
            T combined = left | (T(r) << nl);
            if (directFree(combined, nl + nr))
              exact = std::popcount(r);
          }
        int fallback = std::min(nr - 5, nl + nr - 5 - std::popcount(left));
        if (profile.get(left, bans, nl, nr) != std::max(exact, fallback))
          std::abort();
      }
  int controls = 0;
  for (int a = 1; a < 49; ++a)
    if (a % 7)
      for (int b = 0; b < 49; ++b) {
        std::array<bool, 256> chosen{};
        int size = 0;
        for (int i = 0; i < 256; ++i) {
          int d = (a * i + b) % 49;
          chosen[i] = (d % 7 < 6 && d / 7 < 6);
          if (i >= 128)
            size += chosen[i];
        }
        if (size < 96)
          continue;
        ++controls;
        for (int first : {0, 64, 96}) {
          std::array<unsigned, 7> cells{};
          unsigned bans = 0;
          for (int x = first; x < 128; ++x)
            if (chosen[x])
              cells[x % 7] |= 1u << (x / 7);
          for (int d = 1; d <= 42; ++d)
            for (int x = first; x + 5 * d < 128; ++x)
              if (x + 6 * d >= 128) {
                bool full = true;
                for (int j = 0; j < 6; ++j)
                  full &= chosen[x + j * d];
                if (full) {
                  int y = x + 6 * d;
                  if (chosen[y])
                    std::abort();
                  int r = y % 7, j = (y - (128 + (r + 5) % 7)) / 7;
                  if (j < 0 || j >= 4)
                    std::abort();
                  bans |= 1u << (4 * r + j);
                }
              }
          if (!profile.allowed(cells, bans))
            std::abort();
        }
      }
  if (controls != 170)
    std::abort();
  std::cout << "16 direct row maxima and " << controls
            << " affine controls passed" << std::endl;
}
int main(int argc, char **argv) {
  if (argc == 2 && std::string(argv[1]) == "audit") {
    checkProfiles();
    return 0;
  }
  if (argc != 3)
    return 2;
  int weight = std::stoi(argv[1]), prefix = std::stoi(argv[2]);
  if ((weight != 47 && weight != 48) || prefix < 0 || prefix >= 16)
    return 2;
  auto name = std::to_string(weight) + "-" + std::to_string(prefix);
  auto candidates = "adjacent-" + name + ".bin";
  std::uint64_t expected = 0;
  {
    scanner::Scan scan(weight, candidates.c_str());
    if (!scan.out)
      return 3;
    T mask = T(15) << 60, must = T(prefix) << 60;
    scan.dfs(0, ~T(0), weight, 0, scan.initial, scan.minimum, must,
             mask ^ must);
    expected = scan.found;
    scan.out.close();
    if (!scan.out)
      return 3;
  }
  std::ifstream in(candidates, std::ios::binary);
  if (!in)
    return 3;
  auto result = "survivors-" + name + ".bin";
  joiner::Join join(95 - weight, result.c_str());
  if (!join.out)
    return 3;
  T w;
  while (in.read((char *)&w, sizeof w)) {
    if (std::popcount(w) != weight || int(w >> 60) != prefix)
      std::abort();
    join.fix(w);
  }
  if (!in.eof() || in.gcount() != 0 || join.examined != expected)
    return 3;
  join.out.close();
  if (!join.out)
    return 3;
  std::cout << "adjacent weight " << weight << ", four-bit prefix " << prefix
            << ", kept " << join.examined
            << ", complete compatible positive halves " << join.found
            << std::endl;
  if (join.found)
    return 5;
}
