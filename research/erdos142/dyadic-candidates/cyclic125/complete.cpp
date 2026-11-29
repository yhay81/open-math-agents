#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using U = uint32_t;
using V = std::array<int, 5>;
constexpr U full = (1u << 25) - 1;
int p5[] = {1, 5, 25, 125, 625};
U bit(int i) { return U(1) << i; }
struct Last {
  std::vector<V> input, rows;
  std::array<std::vector<U>, 3125> domain;
  std::array<U, 5> cols{};
  long long tests = 0, passed = 0;
  Last() {
    std::ifstream in("centroid-survivors.tsv");
    int h;
    V c;
    std::set<int> used;
    while (in >> h >> c[0] >> c[1] >> c[2] >> c[3] >> c[4]) {
      input.push_back(c);
      used.insert(c.begin(), c.end());
    }
    std::vector<unsigned char> ok(full + 1, 1);
    for (int a = 0; a < 25; a++) {
      cols[a % 5] |= bit(a);
      for (int d = 1; d < 25; d++) {
        U e = 0;
        for (int i = 0; i < 5; i++)
          e |= bit((a + i * d) % 25);
        ok[e] = 0;
      }
    }
    for (int i = 0; i < 25; i++) {
      U t = bit(i);
      for (U j = 0; j <= full; j += 2 * t)
        for (U k = 0; k < t; k++)
          ok[j + t + k] &= ok[j + k];
    }
    std::array<bool, 3125> needed{};
    for (int c : used)
      needed[c] = true;
    for (U m = 0; m <= full; m++)
      if (ok[m]) {
        int c = 0;
        for (int i = 0; i < 5; i++)
          c += p5[i] * std::popcount(m & cols[i]);
        if (needed[c])
          domain[c].push_back(m);
      }
    std::set<V> lines;
    for (int a = 0; a < 125; a++)
      for (int d = 1; d < 125; d++)
        if (d % 5) {
          V e;
          for (int i = 0; i < 5; i++) {
            int x = (a + i * d) % 125;
            e[x % 5] = x / 5;
          }
          lines.insert(e);
        }
    rows = {lines.begin(), lines.end()};
    if (rows.size() != 6250 || input.size() != 31)
      std::abort();
  }
  bool solve(V code) {
    if (code[0] != 624 || code[1] != 624)
      std::abort();
    std::array<int, 3> perm = {2, 3, 4};
    std::sort(perm.begin(), perm.end(), [&](int i, int j) {
      return domain[code[i]].size() < domain[code[j]].size();
    });
    int c = perm[0], d = perm[1], e = perm[2];
    V needD{}, needE{};
    for (int i = 0; i < 5; i++) {
      needD[i] = code[d] / p5[i] % 5;
      needE[i] = code[e] / p5[i] % 5;
    }
    for (U a : domain[code[0]])
      if (!(a & 1))
        for (U b : domain[code[1]])
          if (!(b & 1)) {
            std::array<std::array<U, 25>, 25> supports{};
            for (auto &row : rows)
              if ((a & bit(row[0])) && (b & bit(row[1])))
                supports[row[d]][row[e]] |= bit(row[c]);
            for (U cc : domain[code[c]]) {
              tests++;
              U good = 0;
              std::array<U, 25> allowedE{};
              bool possible = true;
              for (int dcol = 0; dcol < 5 && possible; dcol++) {
                int count = 0;
                for (int di = dcol; di < 25; di += 5) {
                  U mask = 0;
                  bool works = true;
                  for (int ei = 0; ei < 5; ei++) {
                    int n = 0;
                    for (int t = ei; t < 25; t += 5)
                      if (!(supports[di][t] & cc)) {
                        mask |= bit(t);
                        n++;
                      }
                    if (n < needE[ei]) {
                      works = false;
                      break;
                    }
                  }
                  if (works) {
                    good |= bit(di);
                    allowedE[di] = mask;
                    count++;
                  }
                }
                if (count < needD[dcol])
                  possible = false;
              }
              if (!possible)
                continue;
              passed++;
              for (U dd : domain[code[d]])
                if (!(dd & ~good)) {
                  U avail = full;
                  for (U z = dd; z; z &= z - 1)
                    avail &= allowedE[std::countr_zero(z)];
                  bool enough = true;
                  for (int i = 0; i < 5; i++)
                    if (std::popcount(cols[i] & avail) < needE[i]) {
                      enough = false;
                      break;
                    }
                  if (enough)
                    for (U ee : domain[code[e]])
                      if (!(ee & ~avail)) {
                        std::array<U, 5> sol{};
                        sol[0] = a;
                        sol[1] = b;
                        sol[c] = cc;
                        sol[d] = dd;
                        sol[e] = ee;
                        std::ofstream out("counterexample.txt");
                        for (int x = 0; x < 125; x++)
                          if (sol[x % 5] & bit(x / 5))
                            out << x << ' ';
                        out << '\n';
                        return true;
                      }
                }
            }
          }
    return false;
  }
};
int main(int ac, char **av) {
  Last last;
  int lo = ac == 3 ? std::stoi(av[1]) : 0,
      hi = ac == 3 ? std::stoi(av[2]) : last.input.size();
  for (int i = lo; i < hi; i++) {
    auto q = last.input[i];
    std::cout << "model " << i << " domains";
    for (int j = 0; j < 5; j++)
      std::cout << " " << last.domain[q[j]].size();
    std::cout << std::endl;
    if (last.solve(q)) {
      std::cerr << "FOUND a counterexample" << std::endl;
      return 1;
    }
    std::cout << "closed " << i << " total triples " << last.tests
              << " candidate thirds " << last.passed << std::endl;
  }
  if (lo == 0 && hi == 31 && (last.tests != 240625000 || last.passed != 0))
    std::abort();
}
