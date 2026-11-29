#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U = uint32_t;
using V = std::array<int, 5>;
constexpr U full = (1u << 25) - 1;
int p5[] = {1, 5, 25, 125, 625};
int inv[] = {0, 1, 3, 2, 4};
U bit(int i) { return U(1) << i; }
void subsets(std::vector<unsigned char> &f) {
  for (int i = 0; i < 25; i++) {
    U t = bit(i);
    for (U j = 0; j <= full; j += 2 * t)
      for (U k = 0; k < t; k++)
        f[j + t + k] &= f[j + k];
  }
}
template <int N> struct Space {
  using Vec = std::array<int, N>;
  std::array<Vec, N> rows{};
  int rank = 0;
  void add(Vec v) {
    for (int i = 0; i < N; i++)
      if (v[i]) {
        if (!rows[i][i]) {
          int z = inv[v[i]];
          for (auto &c : v)
            c = c * z % 5;
          rows[i] = v;
          rank++;
          return;
        }
        int z = 5 - v[i];
        for (int j = i; j < N; j++)
          v[j] = (v[j] + z * rows[i][j]) % 5;
      }
  }
};
struct Form {
  V c;
  int rhs;
};
struct Section {
  V e, carry;
};
int main() {
  std::vector<unsigned char> cyclic(full + 1, 1), plane(full + 1, 1);
  std::map<V, V> transverse;
  std::vector<Section> sections;
  for (int a = 0; a < 25; a++)
    for (int d = 1; d < 25; d++) {
      U e = 0;
      V v{}, carry{};
      for (int i = 0; i < 5; i++) {
        int w = a + i * d, r = w % 25;
        e |= bit(r);
        v[r % 5] = r;
        carry[r % 5] = (w / 25) % 5;
      }
      cyclic[e] = 0;
      if (d % 5)
        transverse[v] = carry;
    }
  for (int t = 0; t < 5; t++) {
    U v = 0;
    V in{};
    for (int i = 0; i < 5; i++) {
      v |= bit(t + 5 * i);
      in[i] = t + 5 * i;
    }
    plane[v] = 0;
    sections.push_back({in, {}});
    for (int s = 0; s < 5; s++) {
      U e = 0;
      for (int x = 0; x < 5; x++)
        e |= bit(x + 5 * ((s * x + t) % 5));
      plane[e] = 0;
    }
  }
  if (transverse.size() != 250)
    std::abort();
  for (auto [v, c] : transverse)
    sections.push_back({v, c});
  subsets(cyclic);
  subsets(plane);
  std::array<std::array<Space<6>, 3125>, 2> spans{};
  std::array<std::array<std::vector<Form>, 3125>, 2> rules;
  std::array<std::array<unsigned char, 8192>, 5> lo{}, hi{};
  for (int g = 0; g < 5; g++)
    for (int x = 0; x < 8192; x++)
      for (int i = 0; i < 5; i++) {
        int pos = g + 5 * i;
        if (pos < 13) {
          if (x & bit(pos))
            lo[g][x] |= bit(i);
        } else if (x & bit(pos - 13))
          hi[g][x] |= bit(i);
      }
  std::array<int, 32> center{};
  for (int s = 1; s < 31; s++) {
    int z = 0;
    for (int i = 0; i < 5; i++)
      if (s & bit(i))
        z += i;
    center[s] = z * inv[std::popcount((unsigned)s)] % 5;
  }
  for (U m = 0; m <= full; m++)
    if (cyclic[m] || plane[m]) {
      int code = 0, possible = 1;
      Space<6>::Vec v{};
      v[5] = 1;
      for (int i = 0; i < 5; i++) {
        int s = lo[i][m & 8191] | hi[i][m >> 13];
        code += p5[i] * std::popcount((unsigned)s);
        v[i] = center[s];
        if (s)
          possible++;
      }
      if (cyclic[m] && spans[0][code].rank < possible)
        spans[0][code].add(v);
      if (plane[m] && spans[1][code].rank < possible)
        spans[1][code].add(v);
    }
  for (int t = 0; t < 2; t++)
    for (int code = 0; code < 3125; code++) {
      auto &s = spans[t][code];
      if (!s.rank)
        continue;
      for (int free = 0; free < 6; free++)
        if (!s.rows[free][free]) {
          if (free < 5 && code / p5[free] % 5 == 0)
            continue;
          Space<6>::Vec f{};
          f[free] = 1;
          for (int i = 5; i >= 0; i--)
            if (s.rows[i][i]) {
              int z = 0;
              for (int j = i + 1; j < 6; j++)
                z += s.rows[i][j] * f[j];
              f[i] = (5 - z % 5) % 5;
            }
          V coeff;
          std::copy(f.begin(), f.begin() + 5, coeff.begin());
          rules[t][code].push_back({coeff, (5 - f[5]) % 5});
        }
    }
  std::ifstream in("all-matrices.tsv");
  std::ofstream out("centroid-survivors.tsv");
  int h;
  V codes;
  long seen = 0, pass = 0;
  while (in >> h >> codes[0] >> codes[1] >> codes[2] >> codes[3] >> codes[4]) {
    seen++;
    std::array<int, 25> n;
    for (int i = 0; i < 25; i++)
      n[i] = codes[i % 5] / p5[i / 5] % 5;
    Space<26> sys;
    for (int k = 0; k < int(sections.size()); k++) {
      auto sec = sections[k];
      int code = 0;
      for (int i = 0; i < 5; i++)
        code += p5[i] * n[sec.e[i]];
      for (auto f : rules[k >= 5][code]) {
        Space<26>::Vec v{};
        int rhs = f.rhs;
        for (int i = 0; i < 5; i++) {
          v[sec.e[i]] = f.c[i];
          rhs += f.c[i] * sec.carry[i];
        }
        v[25] = (5 - rhs % 5) % 5;
        sys.add(v);
      }
      if (sys.rows[25][25])
        break;
    }
    if (!sys.rows[25][25]) {
      pass++;
      out << h;
      for (int c : codes)
        out << ' ' << c;
      out << '\n';
    }
  }
  if (!in.eof() || !out || seen != 32655 || pass != 31)
    std::abort();
  std::cout << "matrices " << seen << " affine centroid compatible " << pass
            << std::endl;
}
