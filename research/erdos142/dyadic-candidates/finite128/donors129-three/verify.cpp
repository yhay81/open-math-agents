#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using H = unsigned __int128;
using U = uint32_t;
using W = uint64_t;
struct Hash {
  size_t operator()(H x) const {
    return W(x) ^ W(x >> 64) * 0x9e3779b97f4a7c15ULL;
  }
};
int width(int r) { return 1 + (128 - r) / 5; }
std::unordered_set<H, Hash> seen;
std::array<std::array<std::vector<U>, 19>, 2> shapes;
std::array<std::array<std::array<W, 5>, 256>, 4> last{};
std::array<std::array<std::array<U, 64>, 5>, 26> mat{};
std::array<std::array<U, 26>, 26> graph{};
std::string num(H x) {
  std::string s;
  for (; x; x /= 10)
    s += '0' + int(x % 10);
  std::reverse(s.begin(), s.end());
  return s;
}
H ipat(int r, U e) {
  H x = 0;
  for (; e; e &= e - 1) {
    int p = r + 5 * std::countr_zero(e);
    if (p < 128)
      x |= H(1) << p;
  }
  return x;
}
U reverse(U x, int w) {
  U y = 0;
  for (int j = 0; j < w; j++)
    y |= ((x >> j) & 1) << (w - 1 - j);
  return y;
}
void emit(std::array<U, 5> col) {
  for (int mirror = 0; mirror < 2; mirror++) {
    H x = 0;
    for (int r = 0; r < 5; r++)
      x |= ipat(r, col[r]);
    bool right = (col[3] >> (128 / 5)) & 1;
    bool left = x & 1;
    if (!(left && right))
      throw 57;
    if (seen.insert(x).second) {
      static std::ofstream o("donors-three129.txt");
      o << num(x) << std::endl;
    }
    auto flip = col;
    for (int r = 0; r < 5; r++)
      flip[(128 - r) % 5] = reverse(col[r], width(r));
    col = flip;
  }
}
struct E {
  U a, b, d;
  int c, s;
};
void search(int s, int weak) {
  std::array<int, 4> order{};
  int k = 0;
  for (int r = 0; r < 5; r++)
    if (r != s)
      order[k++] = r;

  auto domain = [&](int t) -> const std::vector<U> & {
    return shapes[width(t) - 25][t == weak ? 17 : 18];
  };
  std::sort(order.begin(), order.end(),
            [&](int a, int b) { return domain(a).size() < domain(b).size(); });
  std::swap(order[2],
            order[3]); // D stays at 270 or fewer. C has the largest domain.
  const auto &A = domain(order[0]);
  const auto &B = domain(order[1]);
  const auto &C = domain(order[2]);
  const auto &D = domain(order[3]);
  if (D.size() > 320)
    throw 2;
  std::vector<E> all;
  for (int d = 1; 4 * d < 129; d++)
    if (d % 5)
      for (int t = 0; t + 4 * d < 129; t++) {
        int p[5]{};
        for (int j = 0; j < 5; j++) {
          int x = t + j * d;
          p[x % 5] = x / 5;
        }
        all.push_back({U(1) << p[order[0]], U(1) << p[order[1]],
                       U(1) << p[order[3]], p[order[2]], p[s]});
      }
  for (int i = 0; i < 4; i++)
    for (int v = 0; v < 256; v++) {
      last[i][v].fill(0);
      for (int k = 0; k < (int)D.size(); k++)
        if (!((D[k] >> (8 * i)) & v))
          last[i][v][k / 64] |= W(1) << (k % 64);
    }
  long long pairs = 0, three = 0, valid1 = 0;
  for (U a : A)
    for (U b : B) {
      ++pairs;
      for (auto &row : graph)
        row.fill(0);
      for (auto e : all)
        if ((a & e.a) && (b & e.b))
          graph[e.s][e.c] |= e.d;
      for (int t = 0; t < width(s); t++)
        for (int i = 0; i < 5; i++) {
          auto &table = mat[t][i];
          int n = 1 << std::clamp(width(order[2]) - 6 * i, 0, 6);
          for (int j = 1; j < n; j++)
            table[j] = table[j & (j - 1)] |
                       graph[t][i * 6 + std::countr_zero(unsigned(j))];
        }
      for (U c : C) {
        ++three;
        U partial[320]{};
        for (int t = 0; t < width(s); t++) {
          auto &L = mat[t];
          U g = L[0][c & 63] | L[1][(c >> 6) & 63] | L[2][(c >> 12) & 63] |
                L[3][(c >> 18) & 63] | L[4][c >> 24];
          if (std::popcount(g) > width(order[3]) - (order[3] == weak ? 17 : 18))
            continue;
          const auto &v0 = last[0][g & 255];
          const auto &v1 = last[1][(g >> 8) & 255];
          const auto &v2 = last[2][(g >> 16) & 255];
          const auto &v3 = last[3][g >> 24];
          for (int w = 0; w < 5; w++) {
            W match = v0[w] & v1[w] & v2[w] & v3[w];
            for (; match; match &= match - 1) {
              ++valid1;
              int d = w * 64 + std::countr_zero(match);
              U bit = 1u << t;
              for (U prev = partial[d]; prev; prev &= prev - 1)
                for (U rest = prev & (prev - 1); rest; rest &= rest - 1) {
                  std::array<U, 5> col;
                  col[s] = bit | (prev & -prev) | (rest & -rest);
                  col[order[0]] = a;
                  col[order[1]] = b;
                  col[order[2]] = c;
                  col[order[3]] = D[d];
                  emit(col);
                }
              partial[d] |= bit;
            }
          }
        }
      }
    }
  std::cout << "sparse residue zero-based " << s << " deficient " << weak
            << " pairs " << pairs << " triples " << three
            << " usable positions " << valid1 << " distinct total "
            << seen.size() << std::endl;
}

std::vector<U> all_of_size(int width, int size) {
  const U ceiling = U(1) << width;
  std::vector<U> valid;
  // Gosper's successor for the holes of a prescribed cardinality.
  for (U holes = (U(1) << (width - size)) - 1; holes < ceiling;) {
    U x = (ceiling - 1) ^ holes;
    bool good = true;
    for (int d = 1; 4 * d < width; d++)
      if (x & (x >> d) & (x >> (2 * d)) & (x >> (3 * d)) & (x >> (4 * d))) {
        good = false;
        break;
      }
    if (good)
      valid.push_back(x);
    U low = holes & -holes, raised = holes + low;
    holes = raised | ((raised ^ holes) >> 2) / low;
  }
  return valid;
}

int main() {
  for (int n : {25, 26}) {
    for (int k : {17, 18})
      shapes[n - 25][k] = all_of_size(n, k);
    if (!all_of_size(n, 19).empty())
      throw 45;
  }
  if (shapes[0][17].size() != 893 || shapes[0][18].size() != 2 ||
      shapes[1][17].size() != 11570 || shapes[1][18].size() != 270)
    throw 56;
  for (auto [s, t] : std::array<std::pair<int, int>, 10>{{{0, 1},
                                                          {0, 2},
                                                          {0, 3},
                                                          {1, 0},
                                                          {1, 2},
                                                          {1, 3},
                                                          {0, 4},
                                                          {1, 4},
                                                          {4, 0},
                                                          {4, 1}}})
    search(s, t);
  if (seen.size() != 24)
    throw 57;
}
