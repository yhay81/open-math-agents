// Detect a missing prime power in a proposed period using exact modular
// arithmetic.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using I = std::int64_t;
constexpr I field = 1000000007;
I mod(I v) {
  v %= field;
  return v < 0 ? v + field : v;
}
I power(I v, I n) {
  I a = 1;
  for (; n; n /= 2, v = v * v % field)
    if (n % 2)
      a = a * v % field;
  return a;
}
using Word = std::array<int, 10>;
struct Probe {
  int m, L = 1, rad = 1, p;
  unsigned long long shapes = 0;
  std::vector<std::vector<Word>> local;
  std::array<std::vector<unsigned long long>, 8> hist;
  explicit Probe(int m, int p) : m(m), p(p) {
    for (int i = 1; i <= m; i++)
      L = std::lcm(L, i);
    int tmp = L;
    for (int prime = 2; prime <= m; prime++)
      if (tmp % prime == 0) {
        int q = 1;
        rad *= prime;
        while (tmp % prime == 0) {
          tmp /= prime;
          q *= prime;
        }
        int lift = L / q;
        while (lift % q != 1)
          lift += L / q;
        std::vector<int> perm(q);
        std::iota(perm.begin(), perm.end(), 0);
        std::vector<Word> group;
        do {
          bool good = true;
          for (int d = prime; d < q && good; d *= prime)
            for (int i = 0; i < q; i++)
              if (perm[i] % d != perm[i % d] % d) {
                good = false;
                break;
              }
          if (good) {
            Word w{};
            for (int i = 0; i < m - 1; i++)
              w[i] = ((perm[i % q] - perm[(i + 1) % q] + q) * lift) % L;
            group.push_back(w);
          }
        } while (std::next_permutation(perm.begin() + 1, perm.end()));
        local.push_back(group);
      }
    std::sort(local.begin(), local.end(),
              [](auto &a, auto &b) { return a.size() < b.size(); });
    for (auto &h : hist)
      h.assign((m - 1) * L + 1, 0);
  }
  void collect(const Word &w) {
    shapes++;
    int sum = 0;
    std::array<int, 8> crossings{};
    for (int i = 0; i < m - 1; i++) {
      int z = w[i];
      sum += z;
      if (z > L - 8)
        crossings[L - z]++;
    }
    hist[0][sum]++;
    for (int r = 1; r < 8; r++) {
      sum += m - 1 - L * crossings[r];
      hist[r][sum]++;
    }
  }
  void walk(int level, const Word &w) {
    for (auto const &add : local[level]) {
      Word v{};
      for (int i = 0; i < m - 1; i++) {
        int x = w[i] + add[i];
        v[i] = x >= L ? x - L : x;
      }
      if (level + 1 == (int)local.size())
        collect(v);
      else
        walk(level + 1, v);
    }
  }
  I poly(I value, int residue, int shapeClass) {
    I invL = power(L, field - 2);
    I fact = 1;
    for (int i = 1; i <= m; i++)
      fact = fact * i % field;
    I invF = power(fact, field - 2), answer = 0;
    for (int s = 0; s < (int)hist[shapeClass].size(); s++) {
      auto count = hist[shapeClass][s];
      if (!count)
        continue;
      int numerator = ((residue - s) % L + L) % L;
      I frac = numerator * invL % field;
      I h = mod(value - s - numerator) * invL % field;
      I q = invF, qnext = invF;
      for (int j = 0; j < m; j++) {
        q = q * mod(h + j) % field;
        qnext = qnext * mod(h + j + 1) % field;
      }
      I term = L * mod(q * (1 - frac) + qnext * frac) % field;
      answer = mod(answer + (count % field) * term);
    }
    return answer;
  }
  void run() {
    int shift = L / p;
    if (shift % rad)
      std::abort();
    Word zero{};
    walk(0, zero);
    std::cout << "M " << m << " L " << L << " proposed period " << shift
              << " normalized shapes " << shapes << std::endl;
    for (int r = 0; r < 8; r++)
      for (int i = 0; i <= m; i++) {
        I n = I(m + i + 1) * L + r;
        I a = poly(n, r, r), b = poly(n, r + shift, r);
        if (a != b) {
          std::cout << "residues " << r << " and " << r + shift
                    << ", evaluated at " << n << ", coefficients mod " << field
                    << " give " << a << " / " << b << std::endl;
          return;
        }
      }
    std::cout << "no distinguishing evaluation in these probes" << std::endl;
  }
};
int main(int ac, char **av) {
  if (ac != 3)
    return 2;
  int m = std::atoi(av[1]), p = std::atoi(av[2]);
  if (m < 4 || m > 10 || p < 2)
    return 2;
  Probe(m, p).run();
}
