# Small numerical inputs for the height-threshold argument

The peak certificate needs an upper bound for the number of selected sites in an interval of length at most 104, independently of the tabulated upper at 115. The accompanying search proves every proposed cap through 101 and proves r₅(104)≤64. Monotonicity supplies the same cap for 102 and 103. These are independent recomputations of published values. [Shao, Deng, Liang and Xu](https://doi.org/10.1016/j.jcss.2011.09.003) [OEIS A003004](https://oeis.org/A003004)

```sh
c++ -std=c++20 -O3 prefix.cpp -o prefix
./prefix 101 < short.txt
c++ -std=c++20 -O3 verify104.cpp -o verify104
./verify104 104 65
```

The first program works upwards. The cap for n−1 plus one is immediate. When this leaves a size to exclude, the target exceeds the shorter cap, so both endpoints are mandatory. The program decides membership from left to right. If adding a point completes the first four positions of a five-term progression, the fifth becomes unavailable. A certified bound on the remaining shorter interval and exact 16-site subset ranks prune the search. The program checks every proposed cap and supplies its own first entry. [Numeric proposals](short.txt) [Prefix transcript](prefix101.txt)

At length 104, fix a parity containing at least 33 of the proposed 65 sites. Reflection on this even-length interval permits choosing the even parity. Its 52 compressed positions have upper 35, by the independently checked 51-site cap and one additional site. Every internal five-term-free subset of size 33 through 35 is enumerated. For each, the opposite size is tested using forced holes, bipartite matching and exact clique recursion with forbidden subsets of sizes 3 through 5. The standalone source tests its short-interval bounds internally. It excluded all 402,152 complete dense masks and has no numerical dependency at a larger interval length. [104-site source](verify104.cpp) [104-site transcript](verify104.txt)
