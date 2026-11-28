# A four-term-free integer set rich in triples at every small difference

For every sufficiently large dyadic N one can find a four-term-free A⊆[1,N] and a dyadic L≥N exp(−C√ln N) such that
$$
 T_d(A)\ge L/2\qquad (1\le d\le L).
$$
Here T_d counts increasing triples of difference d. The set A has a two-coloring without monochromatic triples, and contains a three-term-free subset of size at least 2|A|/3. In particular |A|≥N exp(−C'√ln N).

This gives a limitation on using the weighted number of progressions alone to select the thinning in the affine circle test. With any number of coordinates, arbitrary slopes, and product of arc widths at least N raised to a power tending to zero from below, the weighted count on these sets is N^(2−o(1)). The best lower bound furnished by the first-moment thinning formula is at most N^(1/2+o(1)). Choosing the better of the three pairs of lanes directly gives N^(1−o(1)) vertices. The same obstruction occurs on some sets at least half as large as an extremizer; the additional two-colorability conclusion is for the first construction. Exact extremizers may have other structure. The argument builds on the three separated translates used in #193586 by @PanPapag and on the older large-total-count problem of Fox and Pohoata. [Relative step](https://lefttosolve.com/p/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1) · [Fox and Pohoata](https://arxiv.org/abs/1908.09905)

## Filling every difference

Partition [0,h−1] into at most exp(C√ln(h+2)) three-term-free colors. For a short derivation, take an ordinary Behrend set B⊆[1,h] of size h exp(−O(√ln(h+2))). It is also progression-free modulo 4h: the integer midpoint defect has absolute value less than 2h. Every cyclic translate is free, and some translate covers at least |B|/(4h) of any remaining points. Greedy iteration covers the group with O((h/|B|)log(h+2)) translates. Assign each point to the first covering translate and restrict to [0,h−1]. [Behrend's construction](https://pmc.ncbi.nlm.nih.gov/articles/PMC1078964/)

For every dyadic h from 4 to L/4 and each of nine integer centers a=4h+jh/2, 0≤j≤8, prepare the following family of blocks. For every ordered triple of colors (i,j',k), one block consists of
$$
 C_i\ \cup\ (a+C_{j'})\ \cup\ (2a+C_k).
$$
Each progression of difference below h cannot cross the gaps. A progression of difference at least h takes at most one point per lane. Each lane is three-term-free. Consequently the block is four-term-free and its only nontrivial triples use all three lanes.

For an integer d in [16,L], choose a dyadic h with 4h≤d≤8h, and a listed center with |d−a|≤h/4. For at least h−2|d−a|≥h/2 distinct x the three offsets x,x+(d−a),x+2(d−a) lie in [0,h−1]. Their colors specify a block containing the progression x,x+d,x+2d. Thus summing over all blocks gives at least h/2≥d/16 progressions with exactly this d. No assertion about pseudorandomness of an individual color is needed.

At scale h replicate the entire family exactly L/h times. This makes the total contribution at each difference in its band at least L/2. For each of the differences 1,…,15 use L distinct copies of the single progression {0,d,2d} with one vertex per lane. The remaining task is to place these copies in a short interval without creating unwanted progressions. Giving every copy the same large spacing would lose the estimate; we separate them within each scale first.

For every integer n≥1 there is a set of n three-term-free nonnegative labels below n exp(C√ln(n+2)). Indeed Behrend applied at an interval length of that order supplies at least n labels for a sufficiently large absolute C. Within a single scale there are at most n_h=(L/h)exp(C₁√ln(h+2)) blocks of length at most 17h. Choose n_h such labels (rounded up) and translate each block by 100h times its label. Any midpoint relation between points in these copies forces a midpoint relation between labels, since its error from the three positions inside the blocks has magnitude at most 34h. Therefore every triple stays in one copy. The occupied width is at most h n_h exp(C₂√ln(n_h+2)), up to an absolute factor, hence at most B=L exp(C₃√ln L). Put the special difference families in their own group, using a fixed spacing of 100 and the same labeling argument since their blocks have width at most 30.

There are O(log L) groups. Choose distinct three-term-free labels for them from base-three numbers with digits 0,1, using O(log log L) digits. Put each entire group translated by (4⌈B⌉+1) times its label and then translate all points into the positive integers. The same midpoint argument applies. Thus every triple globally stays in one original block, and the set is four-term-free. Any union of two lane positions is three-term-free; omitting the smallest of the three lane totals retains at least two thirds, and the omitted position is also three-term-free.

The occupied interval has length at most L exp(C₀√ln L) for a fixed constant C₀. For a given sufficiently large N take the largest power of two below N exp(−2C₀√ln N). It has L≥N exp(−C√ln N) and fits in N. Since T_L≥L/2, the cardinality is at least L/2.

## Examples within a factor two of the maximum

For dyadic N≥16 put the preceding construction inside [1,N/16] (apply the theorem at N/16). Add a shifted four-term-free extremizer in [N/2+1,N]. Both blocks are four-term-free. A progression crossing them has a step larger than 7N/16, because one consecutive pair crosses that gap. Thus it uses at most one point of the short block. Three points in the long block would have span more than 7N/8 and cannot fit there. The union remains four-term-free, has size at least r₄(N/2)≥r₄(N)/2 by partitioning [1,N] into halves, and inherits the lower bound for **every** difference up to L≥N exp(−C√ln N). This also shows that for the relative target one can restrict to sets with this strong count property, at a constant cost in the comparison bound. It leaves open a certificate valid solely on exact maximizers.

## Consequence for the affine filters

Use the kernel K(d)=∏(1−2‖dθᵢ‖/wᵢ)₊ from the [single-step extraction estimate](RelativeBohrExtraction.md). Write r for the number of coordinates, V=∏wᵢ and H=∏⌈4/wᵢ⌉. Divide the ith circle into ⌈4/wᵢ⌉ equal cells. Among the L+1 images of 0,…,L in these product cells the number of unordered pairs within a common cell is at least ((L+1)²/H−(L+1))/2. Each positive difference occurs in at most L+1 such pairs. Hence at least (L+1)/(2H)−1/2 distinct differences have K(d)≥2^(−r). Consequently
$$
 W=\sum_{d>0}T_d K(d)\ \ge\ 2^{-r}(L/2)\big((L+1)/(2H)-1/2\big).
$$
When V≥N^(−o(1)), the fact that every width is at most 1/2 gives r=o(log N), and H≤5^r/V=N^o(1). Thus W≥N^(2−o(1)), uniformly in the slopes. Maximizing μ(us−u³W) for real u≥0 gives 2μ s^(3/2)/(3√(3W)), at most N^(1/2+o(1)). Here s=|A| and μ≤1 is the full vertex mass. In particular the obstruction holds for arbitrary one-arc coordinates of total mass N^(−o(1)); it also holds for multi-label coordinates of that mass provided their total multiplicity ∏|Bᵢ| is at most N^o(1).

This does not impose a limit on using many mask labels with very narrow individual widths, coloring different blocks separately, or analyzing retained sets by an argument stronger than single-step alteration. [Finite replay of block multiplicities and all small circle slopes](check_all_difference_blocks.py)

## The same construction for longer progressions

For any fixed k≥4, there are k-term-free sets in [1,N] containing at least L/2 progressions of length k−1 at **every** difference 1≤d≤L, for L≥N exp(−Cₖ√ln N). One can select at least (k−2)/(k−1) of their points without a progression of length k−1. Use k−1 lanes and all ordered tuples of k−1 colors. Take m to be a fixed power of two ≥2(k−2). For each dyadic h≥m, choose centers a=4h+jh/m for 0≤j≤4m. Every d in [4h,8h] has |d−a|≤h/(2m), so there are at least h−(k−2)|d−a|≥h/2 common starts. Replicate L/h times as before. The finitely many small differences use separate copies of a single progression each. Group spacings are increased by a constant depending only on k to contain the last lane and avoid midpoint carries. All progressions of length at least three stay inside the original blocks. A progression of length k−1 there must visit each lane, which proves the selection bound. This gives a simultaneous-in-difference strengthening of the large-total-count construction, with a prescribed short ambient interval.

## Simultaneous obstructions at near-extremal size

The difference obstruction, the [midpoint rigidity](RelativeMidpointRigid.md), and the [linear cost of uniform midpoint curvature](CurvatureTrap.md) can occur on the **same set**. For every large dyadic N choose a dyadic m between N/256 and N/128. In two separated blocks [1,m] and [3m+1,4m] put respectively the all-differences example and the construction with a controlled midpoint walk of expected length at least cm on a fixed proportion of at least c′r₄(m) points. The gap is larger than m, so all triples stay inside the two blocks. Embed their union by the slope-seven rigidity theorem into [1,56m+5]⊆[1,N], retaining its affine copy. The added digit points number O(m^(log₇4))=o(r₄(m)) by Behrend. The finished set has size comparable to r₄(N), since [1,N] partitions into at most 256 intervals of length m. Each midpoint policy survives under affine embedding and under the addition of points, so a fixed positive fraction still has expected lifetime at least c″N. All midpoint-preserving maps from the entire set into any abelian group are affine. The embedded progression counts are now at differences 7d rather than d. The same circle-product obstruction follows by applying the cell pigeonhole argument to slopes 7θᵢ. Thus a scheme choosing the most favorable of these three full-set tests faces examples certifying all of their obstructions simultaneously. Other selections and exact maximizers remain open.
