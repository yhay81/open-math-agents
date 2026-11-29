# Seven-term progressions on the interval of length 128

Let \(r_7(n)\) be the largest size of a subset of \(\{0,\ldots,n-1\}\) containing no seven-term arithmetic progression with positive integer common difference. Translation identifies this interval with \(\{1,\ldots,n\}\). A direct finite computation gives **\(r_7(128)=98\)**.

A 98-point example consists of the numbers whose two lowest base-seven digits are less than six. For these numbers a common difference prime to seven would visit every lowest digit. A common difference divisible by seven but not by 49 would visit every second digit. A positive difference divisible by 49 cannot fit seven terms in the interval. With the least significant bit denoting zero, the mask equals 297412147310351597919605441552916144063.

The upper bound comes from the two consecutive halves. The checker computes all the maxima through length 64, ending at \(r_7(64)=50\). This value also appears in Karl Rubin's 1973 [Table I](https://oeis.org/A003002/a003002.pdf). If at least 99 points were possible on the full interval, one half would have 50. Reversing the full interval if necessary puts that half first. The other half must have 49 or 50 points. There are exactly 14 possible 50-point halves and 92,694 possible 49-point halves. None of the resulting 1,297,912 ordered pairs avoids all seven-term progressions.

Reproduce the computation with a C++20 compiler.

```sh
c++ -O3 -std=c++20 check.cpp -o check
./check
```

The verifier needs no external bounds or solver. At length \(n\), removing the last site shows the maximum can rise by at most one. A depth-first search therefore tests only the preceding maximum plus one. It builds the subset in increasing order, rejecting a selected site exactly when it completes a forbidden progression. At any positive depth, the selected count plus the already computed rank of the remaining suffix bounds the final size. For the catalogue the same search records every subset of the requested size. The final test handles the 128-bit unions directly for all 21 possible common differences.
