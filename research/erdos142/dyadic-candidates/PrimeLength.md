# An exact dyadic boundary case when the progression length grows

For each j≥1 let pⱼ be the least prime p with p(p−1)≥2ʲ. There is an exact formula for the true extremal number
$$
                    r_{p_j}(2^j)=2^j-\left\lfloor 2^j/p_j\right\rfloor .
$$
The length pⱼ varies with j and is asymptotic to 2^(j/2) by the prime number theorem. This tests both sides of a formula along a sequence of actual dyadic problems. The event asks for the large-j behavior with k fixed; this sequence does not decide that question.

More generally, for any integer k≥2 disjoint blocks of k consecutive integers in [1,N] give the upper bound rₖ(N)≤N−⌊N/k⌋. If p≤k is prime and N≤p(k−1), the complement of the multiples of p gives the lower bound rₖ(N)≥N−⌊N/p⌋. A k-term progression in the interval would have step d with 0<d<p, so its first p terms cover every residue class. In particular equality holds when k=p. It also holds for any k and p under the same hypotheses when the two floors agree. This is the classical prime-modulus argument for hitting arithmetic progressions. Brown and Freedman studied this complementary extremal function, and Korsky gives the asymptotic version above the square-root scale in Proposition 1.4. [Brown and Freedman](https://www.sciencedirect.com/science/article/pii/0097316589900496) · [Korsky](https://arxiv.org/html/2606.01780v1) · [Lean proof for the event's definition of r](PrimeLength.lean)

| j | 2ʲ | pⱼ | rₚⱼ(2ʲ) |
|---:|---:|---:|---:|
| 4 | 16 | 5 | 13 |
| 7 | 128 | 13 | 119 |
| 16 | 65,536 | 257 | 65,281 |
| 24 | 16,777,216 | 4,099 | 16,773,123 |
| 30 | 1,073,741,824 | 32,771 | 1,073,709,059 |

At j=7 the value in the table is for thirteen terms. The five-term problem at 128 is different.

The proof uses @mucoucah’s upstream reduction lower.R3 for interval subadditivity and the actual progression-free definition. Its axiom report in Lean 4.33.1 lists propext, Classical.choice and Quot.sound.
