# Prescribing finite patterns in near-maximizing sets

Fix $k\ge3$. A set is $k$-free if it has no nonconstant $k$-term arithmetic progression. Let $E\subset[1,N]$ be any $k$-free set of size $e$. Divide $[1,N]$ into $b$ contiguous blocks with lengths differing by at most one, with minimum length $L=\lfloor N/b\rfloor$. Prescribe separately in each block a $k$-free pattern of at most $h$ sites and diameter at most $L/2$. Write $T=bh$.

If $T^3/N$ is sufficiently small (an absolute constant suffices, for $L=\lfloor N/b\rfloor\ge2$), then there is a $k$-free set $A$ containing a translate of the specified pattern in each designated block, with
$$
|E\mathbin{\triangle}A|\ \ll_k\ T + T e^2/N + T^2.
$$
In particular, suppose $E$ maximizes size, $\delta=r_k(N)/N$, $T=o(1/\delta)$ and $k$ is fixed. Then $|A|=(1-o(1))r_k(N)$ and $|E\triangle A|=o(r_k(N))$. Here Behrend's bound $\delta=N^{-o(1)}$ controls the terms polynomial in $T$.

## Placing the copies

Independently translate each template uniformly among its legal positions in its own block. A given site has probability at most $O(h/L)=O(T/N)$ of being planted. Conditional on any choices outside its own block the same estimate holds. Within each block the plant itself is $k$-free.

The probability of a proper three-term progression among planted sites spanning distinct templates is $O(T^3/N)$. For a triple with two sites in the same template, enumerate those two labels first. They determine at most three possible locations for the third site. If it is in a different block the conditional hit probability is $O(T/N)$. For a triple in three distinct templates, enumerate any ordered pair of labels and reveal those two placements; the remaining location again has conditional probability $O(T/N)$. There are at most $T^2$ pairs of labels. Thus with probability at least $3/4$ the union of the planted copies is $k$-free: a progression spanning two or more blocks has three successive terms spanning at least two blocks.

An ensuing mixed $k$-term progression using exactly one planted site and otherwise sites of $E$ has a pair of distinct other sites in $E$. The ordered pair and its two positions in the progression specify the progression. For each potential planted position its unconditional hit probability is $O(T/N)$, so the expected count is $O_k(e^2 T/N)$. The number of progressions containing at least two planted sites is at most $O_k(T^2)$ for every realization, by enumerating the sites and positions in the same way. By Markov there is a realization with the stated count bounds and a $k$-free planted union. For each new progression remove one old site outside the planted union. Every such progression has an eligible site and deletion cannot create a new one. This proves the inequality. If the expected count is zero the count is zero almost surely.

## Unbounded color requirements in every long interval

For $k=4$ there are finite four-free patterns $F_q$ such that covering $F_q$ with three-free subsets requires more than $q$ classes. This follows from the arithmetic Folkman construction of Balogh, Liu and Sharifzadeh. Fix $0<a<1$. Choose $b=\lfloor\delta^{-a}\rfloor$ and let $q=q(N)\to\infty$ sufficiently slowly that $b|F_q|=o(1/\delta)$ and the pattern fits in half a block. Szemerédi gives $\delta\to0$, and Behrend guarantees the block lengths grow. The construction works around **every** exact maximizing set $E$. The resulting $A$ differs from $E$ at $o(r_4(N))$ sites and its restriction to every interval of length at least $2\lceil N/b\rceil$ needs more than $q(N)$ three-free classes, because that interval contains a whole block. The conclusion concerns chromatic numbers on the restrictions; a large independent set in a restriction can coexist with large chromatic number. [Balogh, Liu and Sharifzadeh, Corollary 4.1](https://arxiv.org/abs/1605.03172)

This local observation is a paper argument. A different construction gives an explicit power obstruction for cover bounds on sets retaining at least one quarter of the extremal size. [Quantitative obstruction](CoverSpectrum.md)

For exact maximizers, energy and difference-set estimates allow any fixed $a<25/24$ in the local result. [Energy and three-point counts](PlantingEnergy.md)
