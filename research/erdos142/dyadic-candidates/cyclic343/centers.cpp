#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using U = uint64_t;
using V = std::array<int, 7>;
constexpr U full = (U(1) << 49) - 1;
int inv[] = {0, 1, 4, 5, 2, 3, 6};
template <int N> struct Space {
  using Vec = std::array<int, N>;
  std::array<Vec, N> basis{};
  int rank = 0;
  void add(Vec v) {
    for (int i = 0; i < N; i++)
      if (v[i]) {
        if (!basis[i][i]) {
          int t = inv[v[i]];
          for (int &x : v)
            x = x * t % 7;
          basis[i] = v;
          rank++;
          return;
        }
        int t = 7 - v[i];
        for (int j = i; j < N; j++)
          v[j] = (v[j] + t * basis[i][j]) % 7;
      }
  }
};
struct Section {
  V e, carry;
};
using Eq = Space<8>::Vec;
int main() {
  constexpr int budget = 3;
  std::array<std::array<U, 128>, 7> cover{};
  for (int i = 0; i < 7; i++)
    for (int m = 0; m < 128; m++)
      for (int s = 0; s < 7; s++)
        for (int y = 0; y < 7; y++)
          if (m & (1 << y))
            cover[i][m] |= U(1) << (7 * s + (y + 49 - s * i) % 7);
  std::vector<int> ho;
  std::array<int, 128> c4{};
  for (int m = 0; m < 128; m++)
    if (std::popcount((unsigned)m) == 3) {
      int z = 0;
      for (int y = 0; y < 7; y++)
        if (m & (1 << y))
          z += y;
      c4[m] = 5 * z % 7;
      ho.push_back(m);
    }
  std::map<V, V> r;
  for (int a = 0; a < 49; a++)
    for (int d = 1; d < 49; d++)
      if (d % 7) {
        V e{}, c{};
        for (int i = 0; i < 7; i++) {
          int w = a + i * d, x = w % 49;
          e[x % 7] = x;
          c[x % 7] = (w / 49) % 7;
        }
        r[e] = c;
      }
  if (r.size() != 1029)
    std::abort();
  long long countTotal = 0;
  long long cases = 0, survivors = 0;
  for (unsigned mask = 0; mask < 128; mask++)
    if (std::popcount(mask) == 4) {
      bool canonical = true;
      for (int a = 0; a < 7; a++)
        for (int d = 1; d < 7; d++) {
          unsigned alt = 0;
          for (int i = 0; i < 7; i++)
            if (mask & (1 << i))
              alt |= 1u << ((a + d * i) % 7);
          if (alt < mask)
            canonical = false;
        }
      if (!canonical)
        continue;
      std::vector<int> big, small;
      for (int g = 0; g < 7; g++)
        (mask & (1 << g) ? big : small).push_back(g);
      Space<8> span;
      Eq shift{}, shear{};
      for (int g = 0; g < 7; g++) {
        shift[g] = 1;
        shear[g] = g;
      }
      span.add(shift);
      span.add(shear);
      long freq = 0;
      Eq z{};
      z[7] = 1;
      U base = cover[big[0]][1] | cover[big[1]][1];
      for (int a = 0; a < 7; a++)
        for (int b = 0; b < 7; b++) {
          z[big[2]] = a;
          z[big[3]] = b;
          U k = base | cover[big[2]][1 << a] | cover[big[3]][1 << b];
          for (int m : ho) {
            U kz = k | cover[small[0]][m];
            z[small[0]] = c4[m];
            for (int n : ho) {
              U kr = kz | cover[small[1]][n];
              z[small[1]] = c4[n];
              for (int j : ho)
                if ((kr | cover[small[2]][j]) == full) {
                  freq++;
                  z[small[2]] = c4[j];
                  span.add(z);
                }
            }
          }
        }
      if (!freq)
        std::abort();
      countTotal += freq;
      std::vector<Eq> annihilator;
      for (int free = 0; free < 8; free++)
        if (!span.basis[free][free]) {
          Eq v{};
          v[free] = 1;
          for (int i = 7; i >= 0; i--)
            if (span.basis[i][i]) {
              int s = 0;
              for (int j = i + 1; j < 8; j++)
                s += span.basis[i][j] * v[j];
              v[i] = (7 - s % 7) % 7;
            }
          annihilator.push_back(v);
        }
      for (int p = 0; p < 7; p++)
        for (int q = 0; q < 7; q++) {
          V gaps{};
          gaps[big[2]] = p;
          gaps[big[3]] = q;
          std::vector<std::pair<U, Space<50>::Vec>> equations;
          for (const auto &[edges, ca] : r) {
            U sites = 0;
            bool ok = true;
            for (int g : big)
              if (edges[g] / 7 == gaps[g]) {
                ok = false;
                break;
              }
            if (!ok)
              continue;
            for (int x : edges)
              sites |= U(1) << x;
            for (auto f : annihilator) {
              Space<50>::Vec v{};
              int c = f[7];
              for (int i = 0; i < 7; i++) {
                v[edges[i]] = f[i];
                c += 49 - f[i] * ca[i];
              }
              v[49] = c % 7;
              equations.push_back({sites, v});
            }
          }
          U live = full;
          for (int g : big)
            live ^= U(1) << (g + 7 * gaps[g]);
          auto test = [&](U erased) {
            Space<50> system;
            for (const auto &[sites, row] : equations) {
              if (sites & erased)
                continue;
              system.add(row);
              if (system.basis[49][49])
                break;
            }
            cases++;
            if (!system.basis[49][49]) {
              survivors++;
              if (survivors < 6)
                std::cout << "PASS " << mask << " " << p << " " << q << " "
                          << erased << std::endl;
            }
          };
          auto choose = [&](auto &&self, U options, U taken, int left) -> void {
            if (!left) {
              test(taken);
              return;
            }
            for (; options; options &= options - 1) {
              U z = options & -options;
              self(self, options ^ z, taken | z, left - 1);
            }
          };
          choose(choose, live, 0, budget);
        }
      std::cout << mask << " normalized plane models " << freq
                << " centroid rank " << span.rank << " cumulative compatible "
                << survivors << std::endl;
    }
  if (cases != 1390620 || survivors != 0 || countTotal != 752)
    std::abort();
  std::cout << "cases " << cases << " affine centroid compatible " << survivors
            << " plane checks " << countTotal << std::endl;
}
