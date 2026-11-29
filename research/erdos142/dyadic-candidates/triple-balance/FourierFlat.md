# Exact triple counts with small Fourier coefficients at every real frequency

Fix \(k\ge4\). On the ordinary interval \(I=[0,N)\cap\mathbb Z\), put \(r=r_k(N)\), \(D=\log(N/r)\), and let \(T(A)\) count positive-step triples. For every sufficiently large integer N there is a size
\[
 a\ge r\exp[-C\sqrt{1+D}]
\]
at which each of the two integers bracketing \(H_N(a)=T(I)\binom a3/\binom N3\) occurs as \(T(A)\) for a k-free set of exactly a sites. The same sets satisfy
\[
 \sup_{\theta\in\mathbb R}
 \left|\sum_{x\in A}e^{2\pi i x\theta}
       -\frac aN\sum_{x\in I}e^{2\pi i x\theta}\right|
 \le C a\, e^{-\sqrt D}.
\]
In fact the construction realizes every integer from \(\lfloor H_N(a)/2\rfloor\) through \(\lceil 2H_N(a)\rceil\) with this Fourier estimate inside one common k-free set. Szemerédi gives \(D\to\infty\), so the logarithmic density deficit of these sets divided by the optimal deficit tends to one. The explicit growth of D is open. The proof uses the earlier separated translates, circle filter and integer-filling construction. [Exact integer counts](ExactTripleCounts.md) · [Original separated translates, Fox and Pohoata, Section 2](https://arxiv.org/pdf/1908.09905#page=6)

## Residues with no triples

Set \(\eta=e^{-\sqrt D}\). Take m to be the first power of two above \(C_0\eta^{-2}(1+D)\), and L the first power of two above \(100m/\eta\). Constants below are independent of N and one may increase \(C_0\). Write \(Q=mL,\ P=\lfloor N/Q\rfloor\). The Behrend bound gives \(D=O(\sqrt{\log N})\), so \(Q=\exp(O(\sqrt{1+D}))=N^{o(1)}\), \(P=N^{1-o(1)}\), and \(N-QP<Q<P\) eventually. Write \(e(z)=e^{2\pi iz}\), \(D_h(z)=\sum_{0\le x<h}e(xz)\).

Choose one residue in \([0,Q)\) independently and uniformly from each of the m classes modulo m. The expected Fourier sum at \(\theta\) is \(D_Q(\theta)/L\). Each summand has modulus one. Hoeffding's inequality for the real and imaginary parts, on a grid of \(O(Q/\eta)\) equally spaced frequencies, makes the deviation \(O(\eta m)\) with probability tending to one. The derivative of the centered sum is at most \(4\pi Qm\), which extends the estimate to all real frequencies.

Any supported nonconstant triple modulo Q uses three distinct groups modulo m. Indeed repeated groups force equal selected residues, so either the step is zero or \(2d=0\bmod Q\). In the latter case \(d=Q/2\) is zero modulo m and two different residues would have to occupy the same group. Thus each possible nonconstant triple on three distinct groups occurs with probability \(L^{-3}\). Their expected number is at most \(Q^2/L^3\le\eta m/100\). Markov's inequality allows at most \(\eta m\) such triples at the same time as the Fourier estimate. Remove a residue from each surviving triple. The resulting set B is cyclically three-free including steps of short order, \(n=|B|=(1-O(\eta))m\), and
\[
 \left|\sum_{r'\in B}e(r'\theta)-\frac nQ D_Q(\theta)\right|\le C\eta m
 \qquad(\theta\in\mathbb R).
\]
All residues in the argument are represented by ordinary integers in \([0,Q)\). A proper progression in the final interval with terms projecting into B must have step divisible by Q, by considering its first three terms.

## Two fixed templates of the same size

At length P take the rich set X of three translates constructed in the first part of the exact-count proof, with the input interval of length \(\lfloor P/4096\rfloor\). It lies in \([0,P/16)\), is k-free and satisfies \(|X|\gg r_k(P)\) and \(T(X)\gg |X|^3/P\). Write \(\delta=|X|/P\). Partition into blocks of length P and use \(r_k(P)\le r\) to get
\[
 c e^{-D}\le\delta\le C Q e^{-D}.
\]
The three-free circle filter on X at \(R=\lceil\delta^{-2}\rceil\) has mass \(\mu\ge\exp[-C\sqrt{1+D}]\) and individual arc width \(w\ll\delta^2\). Its output Y has variance at most its mean \(\mu |X|\), and expected triple count at most \(\mu w|X|^2\). Chebyshev and Markov supply a single Y of size at least \(\mu|X|/2\) and triple count at most \(4\mu w|X|^2\). Therefore
\[
 \frac{P T(Y)}{|Y|^3}\ll\frac{w}{\mu^2\delta}
 \le \exp[-D+O(\sqrt{1+D})]=o(\eta).
\]

Let b be the minimum of \(|Y|\) and the threshold \(a_0(P)\) in the separate exact integer construction at scale P. Since \(r_k(P)\ge r/(Q+1)\), that theorem gives \(b\ge c r_k(P)\exp[-C\sqrt{1+D}]\). In particular \(b=P^{1-o(1)}\) and \(\log(P/b)\le D+O(\sqrt{1+D})\). Taking uniform b-subsets in Y and X and using the exact fixed-size expectation gives templates \(S_-,S_+\subset X\) of size b with
\[
 T(S_-)=o(\eta)b^3/P,\qquad T(S_+)\ge c b^3/P.
\]
Uniform fixed-size sampling multiplies the parent's count by the ratio of falling factorials of order three. This justifies the same bounds when b is smaller than either parent.

## Independent translations and the maximum over frequencies

Distinguish one residue of B. For each of the other \(n-1\), choose an independent uniform translation \(g_i\bmod P\). Place in its fibre the sites \(r_i+Q((x+g_i)\bmod P)\) with \(x\) in the chosen template. Every translated copy of X remains k-free: a cyclic progression inside X before translation has ordinary second differences zero since X has width below \(P/16\). In the distinguished fibre use the common k-free container of the exact integer construction at P. The common union is k-free, as every progression projects first into B.

Fix any order on the ordinary fibres. Consider each of the n configurations taking the high template on a prefix and the low template on the rest. Each has b points per ordinary fibre. We show that the Fourier contribution of every prefix differs from its own expectation by \(O(\eta mb)\) **at all real frequencies at once**.

On an equally spaced grid of \(M=\lceil100N/\eta\rceil\) frequencies, let \(Z_i(\theta)\) be the centered contribution of fibre i for one prefix. For each frequency these are independent, and \(|Z_i|\le2b\). For every positive integer h, introduce independent copies \(Z_i'\). Jensen's inequality, the symmetry of \(Z_i-Z_i'\) under independent signs and the Rademacher moment bound give
\[
 \mathbb E\left|\sum_i Z_i\right|^{2h}
 \le (Ch)^h(4mb^2)^{h-1}\,2\sum_i \mathbb E|Z_i|^2.
\]
Here \(|Z_i-Z_i'|\le2b\) because their common mean cancels. For deterministic complex coefficients \(v_i\), the sign moment is at most \((Ch\sum_i|v_i|^2)^h\), by applying the elementary subgaussian tail bound to each real component and integrating it. Bounding all but one factor in the h-th power of \(\sum_i|Z_i-Z_i'|^2\) gives the displayed inequality.

For each prefix, summing \(\sum_i\mathbb E|Z_i|^2\) over the M frequencies gives at most Mmb. Indeed each uncentered fibre has b distinct sites below \(N\le M\), so discrete Parseval gives exactly Mb per fibre. Markov's inequality and the union over prefixes bound the probability of any grid failure at threshold \(\eta mb\) by
\[
 C m\,\frac M b \left(\frac{C h}{\eta^2m}\right)^h .
\]
Choose \(h=\lceil 4(1+D)\rceil\). We have \(\log(M/b)\le D+O(\sqrt{1+D})\), and a sufficiently large absolute \(C_0\) makes the failure probability tend to zero. Each prefix discrepancy has derivative at most \(4\pi Nmb\). The grid therefore controls its continuous supremum as claimed.

An ordinary fibre has expected sum \(e(r_i\theta)bD_P(Q\theta)/P\). Including the missing residue in this expectation costs at most b. The Fourier estimate for B and \(D_Q(\theta)D_P(Q\theta)=D_{QP}(\theta)\) compare the total expectation to \(nbD_{QP}(\theta)/(QP)\) with error \(O(\eta mb+b)\). Changing the reference interval from QP to N costs at most \(2nbQ/N\). The distinguished fibre and any intermediate replacement of the subset in one ordinary fibre change the estimate by at most \(3b=O(\eta mb)\). Thus all such configurations satisfy the stated bound against the uniform measure on the actual interval.

## Filling the integer triple count

Put \(a=nb\), so \(a\ge r\exp[-C\sqrt{1+D}]\). The exact mean at size a is comparable to \(\eta m b^3/P\), because \(n\asymp m\) and \(m/L\asymp\eta\). A cyclic translation of the low template has at most \(2T(S_-)\) ordinary triples: every proper directed cyclic triple comes from one of the two orientations of an ordinary triple in the short original interval. Hence the all-low total in the ordinary fibres is \(o(H_N(a))\). The high template translates without wrap in at least \(15/16\) of shifts (a translate of the entire short interval that lies on one side of the cut preserves every triple). With probability bounded below by an absolute positive constant, at least half of the ordinary fibres preserve all their high triples, by Markov on the number of failures. Combine this with the simultaneous Fourier event above. The all-high total is then at least \(c m b^3/P\), which exceeds \(3H_N(a)\) eventually.

Exchange the low template for the high one a single site at a time inside the common translated X, one fibre after another in prefix order. At fixed size b one exchange changes the number of triples by at most \(3(b-1)/2\). All triples are internal to their own residue. In the distinguished fibre the exact integer theorem supplies every integer from \(\lfloor H_P(b)/2\rfloor\) through \(\lceil 2H_P(b)\rceil\) at size b. This interval has length \(\gg b^3/P\gg b\), and its lower endpoint is \(O(b^3/P)=o(H_N(a))\) since \(\eta m\to\infty\). Adding it to each successive ordinary count gives overlapping integer intervals, starting below \(H_N(a)/2\) and ending above \(2H_N(a)\). All choices share the continuous Fourier bound. This proves the assertions.

## Finite witnesses and local statistics

At N=256 there are 55-point four-free sets with 154 and 155 triples, the two integers next to the uniform mean 5247/34. Their interval-centered Fourier sums at every real frequency are bounded by 0.24703 and 0.23356 times their size, respectively. These upper bounds use an integer verifier with rational points on the circle and an explicit estimate between sample points. [Witnesses and verifier](check_fourier.py)

For a fixed family of short patterns one can also prescribe all their compatible integer counts in the same example. For a window of fixed width at least k, its empirical distribution differs from the random fixed-size window law in total variation by order \( (a/N)^k \), the obstruction already forced by k consecutive occupied sites. [Joint construction](FlatLocalFibre.md)

## Choosing the Fourier tolerance

Let s tend to infinity with s=o(log N), and put η=exp(−s). The same argument gives relative Fourier discrepancy at most Cη, both exact mean roundings, and a size with

    log(N/a) ≤ D + 3s + O(√(1+D+s) + log(2+D+s)).

Take m comparable to C₀(1+D+s)η⁻², L comparable to 100m/η, and Q=mL. Thus Q=N^o(1), and log L=3s+O(log(2+D+s)). In the poor template choose R=ceil((δη)⁻⁴), where δ=|X|/P. The label mass is at least exp(−C√(1+D+s)); its arc width is O((δη)⁴). This makes w/(μ²δ)=o(η), since log(1/δ)+s tends to infinity. The fixed-size templates have log(P/b)≤D+O(√(1+D+s)). In the continuous frequency estimate take h=ceil(C(1+D+s)); the logarithm of mM/b is O(1+D+s), so increasing C₀ gives the same simultaneous positive-probability choice. Finally N/a is comparable to LP/b. For s=o(D) the ratio of the resulting logarithmic deficit to D still tends to one.
