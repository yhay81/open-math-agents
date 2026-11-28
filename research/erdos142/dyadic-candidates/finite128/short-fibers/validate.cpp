#define main unused_lookup_program
#include "verify.cpp"
#undef main
#include <random>
int main() {
  init();
  for (int d = 1; 4 * d < 128; d++)
    if (d % 5)
      for (int t = 0; t + 4 * d < 128; t++) {
        Cross e;
        for (int i = 0; i < 5; i++) {
          int n = t + i * d;
          e.slot[n % 5] = n / 5;
        }
        cross.push_back(e);
      }
  auto few = patterns(25, 18), many = patterns(26, 18);
  std::mt19937 g(7491128);
  int checks = 0;
  for (int r = 0; r < 3; r++)
    for (U u : few)
      for (U v : few) {
        int a = (r + 1) % 3, b = (r + 2) % 3;
        Lookup lookup(r, a, b, u, v);
        for (int trial = 0; trial < 40; ++trial) {
          U f = many[g() % many.size()];
          Board board{};
          board[3] = u;
          board[4] = v;
          board[r] = f;
          auto observed = lookup.get(f);
          std::array<U, 26> direct{};
          for (int d = 1; 4 * d < 128; ++d)
            if (d % 5)
              for (int s = 0; s + 4 * d < 128; s++) {
                int iA = -1, iB = -1;
                bool ok = true;
                for (int e = 0; e < 5; ++e) {
                  int pos = s + d * e, cls = pos % 5;
                  if (cls == a)
                    iA = pos / 5;
                  else if (cls == b)
                    iB = pos / 5;
                  else if (!(board[cls] & (U(1) << (pos / 5))))
                    ok = false;
                }
                if (ok)
                  direct[iB] |= U(1) << iA;
              }
          if (direct != observed)
            std::abort();
          checks++;
          U A = 0, B = 0;
          while (pc(A) < 9)
            A |= U(1) << (g() % 26);
          while (pc(B) < 8)
            B |= U(1) << (g() % 26);
          int best = -1;
          for (U bs = B; bs; bs = (bs - 1) & B) {
            if (!safe(bs, 26))
              continue;
            U avail = A;
            for (U q = bs; q; q &= q - 1)
              avail &= ~direct[lo(q)];
            for (U as = avail; as; as = (as - 1) & avail)
              if (pc(as) >= pc(bs) && safe(as, 26))
                best = std::max(best, pc(as) + pc(bs));
          }
          for (int need : {best, best + 1}) {
            Solver test(board, a, b, need, 1, 18, lookup, f);
            if (test.visit(A, 0, B) != (need <= best))
              std::abort();
          }
        }
      }
  std::cout
      << checks
      << " complete pair matrices agree with direct progression iteration; "
      << checks * 2
      << " exact positive and negative induced problems agree with all "
         "submasks\n";
}
