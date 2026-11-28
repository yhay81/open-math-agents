# A positive-density sum-of-squares obstruction for longer progressions

Let H be a k-uniform hypergraph in which each pair of vertices lies in at most Δ edges. Fix k≥4 and an integer 1≤s≤k−2. For some positive constant q depending only on k,s,Δ, the degree-2s Boolean sum-of-squares relaxation for its independence number has value at least q|V|. For every index set I of size at most 2s the following explicit moments work,

    Ẽ[∏_{i∈I} Xᵢ] = q^{|I|} if I contains no edge, and 0 otherwise.

Here the constraints are Xᵢ²=Xᵢ and ∏_{i∈e}Xᵢ=0 for all edges, with all polynomial multiples fitting the truncation. Positivity is required on squares of every polynomial of degree at most s. The moments meet all the equality constraints term by term after multilinearization.

## A uniformly sparse moment matrix in centered coordinates

Write σ=√(q(1−q)), Zᵢ=(Xᵢ−q)/σ and Z_A=∏_{i∈A}Zᵢ. For distinct variables in U the centered moment is

    μ(U)=Ẽ[Z_U]=(q/σ)^|U| ∑_{J⊆U} (−1)^(|U|−|J|) 1[J contains no edge].

If a vertex of U belongs to no edge wholly inside U, pairing each J with the set obtained by toggling that vertex gives μ(U)=0. In particular all nonconstant centered moments on fewer than k vertices vanish. The empty moment is one.

In the Boolean quotient, Zᵢ²=1+λ Zᵢ with λ=(1−2q)/σ. The moment matrix indexed by |A|,|B|≤s consequently has entries

    M_AB = ∑_{T⊆A∩B} λ^|T| μ((A△B)∪T).

On the diagonal all nonempty terms vanish since |A|<k. Thus M_AA=1. Fix a row A and a different B with a nonzero entry. For at least one term in the sum every vertex of (A△B)∪T belongs to an edge of that set. Each such edge is in A∪B and has at least k−s≥2 vertices in A. There are at most Δ binom(s,2) possible edges containing a pair of A. Every point of B outside A is among their vertices. Hence at most R=2^(s+kΔ binom(s,2)) columns are possible in this row, uniformly over H and |V|. If any term is nonzero we also have |A∪B|≥k, giving |A△B|≥2(k−s).

For 0<q<1/2 set ξ=q/σ. We have |λ|ξ≤1 and |μ(U)|≤2^|U| ξ^|U|. It follows that |M_AB|≤2^(3s) ξ^{2(k−s)} off the diagonal. Choose q so that R·2^(3s)·(q/(1−q))^(k−s)<1. The matrix is strictly diagonally dominant and positive definite. The centered monomials span all reduced polynomials through degree s, proving the asserted positivity.

## Consequence at powers of two

In the hypergraph of proper k-term progressions in [N], fixing two distinct values and their two ordered positions in the increasing progression determines its common difference and start. One can use Δ=binom(k,2). Thus for each fixed k≥4, even the degree-(2k−4) relaxation with the indicated equations has value between cₖN and N at every dyadic N. In contrast rₖ(N)/N tends to zero. At k=5 this applies through degree six. It rules out a route to the sought density decay using this relaxation alone.

At k=3 the elementary argument gives only degree two. At degree four an off-diagonal singleton-to-pair row can involve arbitrarily many pairs about a fixed midpoint. Handling that case requires additional structure of the arithmetic progression relation.
