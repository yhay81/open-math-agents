# A five-term lower bound from two angular intervals

For sufficiently large integers j there is an absolute c>0 such that

    r₅(2ʲ) ≥ c · 2ʲ j^(−5/2) 2^(−A j^(1/3)),
    A = 3(2 log₂(3/2) log₂(1/P))^(1/3) = 5.00196626353893…,
    P = (506−3√1238)/6240.

Here r₅(N) is the largest size of a subset of {1,…,N} containing no nonconstant arithmetic progression of length five. This excludes every proposed upper profile with a larger coefficient on j^(1/3) and a fixed polynomial prefactor. Determining an upper bound of the displayed order remains open.

## Construction

Use torus coordinates (s,t). Put e=3/52, B=√1238/240, C=1/6 and g(v)=max(0,C−Bv)/2. For 0<s<4e take |t|<1/8−g(s/e). For 4e<s<1/4+e write u=(s−1/4)/e, L=min((C−Bu)/2,1/10) and R=min(L,(1/4−5L)/3). Use the two open intervals

    (1/8−L, 1/8+L),     (3/8−L, 3/8+R).

Their total length is 3L+R. Integration over the lower and upper height ranges gives P. The affine pieces and their endpoints are checked in exact quadratic arithmetic. [Area verification](verify_asymmetric_block.py)

## Why five samples straighten

For five samples on a quadratic torus trajectory, their consecutive third differences in height are integers. Their sum has absolute value strictly below one. A negative fourth difference would force the third differences to be 1 and −1. The height identities place the even samples below the seam 4e and both odd samples above it. If the odd samples are on the same branch, their angular congruence with the first two even samples is incompatible with the lower widths. If they are on different branches, the congruence 2(t₁−t₃)≡t₀−t₄ is impossible. Both angle comparisons use the losses g in the lower interval. Thus the fourth height difference is nonnegative. [Height proof, including the different-branch estimate at the widest angles](TerminalDerivation.md)

On the lower chart put y=4t. On either upper branch put y=4(t−c), where c is its center 1/8 or 3/8. Trim the seam and angular endpoints by 1/m for m independent coordinate pairs. Small variation in height then places the five angle displacements in their respective intervals at one common height. On the upper chart, write τ∈{0,1}⁵ for the branch labels. If D is the matrix of consecutive third differences, the integer pair b=Dy satisfies b+Dτ≡0 modulo 4. Projecting the five angle intervals by 4D gives ten strict linear support inequalities for b. At a fixed branch word these are linear in L on each side of 1/32. Intersecting them excludes b₁≥b₀ unless both are zero, for every word and every 0<L≤1/10. The positive control in the verifier is feasible immediately above the chosen width. For linear input, once the third differences vanish the constant second difference k is an integer. The identity 4k=y₀−2y₂+y₄ and the angle range of width at most 0.8 force k=0. [Exact verifier for all 32 branch words](check_terminal_words.py)

## From area to integers

For m independent coordinate pairs the trims leave mass at least a constant times Pᵐ. Simultaneous concentration places the sums of s, s², y, and E=‖(s,y)‖² in four intervals of lengths O(√m). Restrict the first three statistics to bins of widths 1/16, γm⁻⁵ and 1/16. The height sign and first bin force all heights to be ordinary quadratics. The second bin bounds their coordinate variation by O(γ^(1/4)/m), which fits inside the trim for sufficiently small fixed γ. The angular sign and third bin then force the real angular representatives to be quadratics. Choose a final E bin of width c₀mM^(−1/m).

For an integer input progression f of actual degree t=1 or 2, let q be its nonzero t-th difference. If its five images were all retained, the 2t-th difference of E would put the real t-th difference vector in a ball of squared radius O(c₀mM^(−1/m)). Its projection is q times a single Haar-uniform slope under the common map (s,t)↦(s,4t). The Euclidean volume bound and a union bound over 0<|q|≤2M leave a slope avoiding all these balls for small c₀. Averaging the origin gives a quadratic-progression-free subset of [M] of relative size at least a constant times Pᵐm⁻⁶M^(−1/m). The derivation includes the concentration and rounding losses. [Full argument](TerminalDerivation.md)

Optimizing over m gives the inner cost 2√(log₂(1/P)log₂ M) in the binary exponent, with polynomial factor (log M)⁻³. The outer interval of length 2/3 uses d dimensions, log₂ M=2j/d+O(log j), and a factor d⁻³ᐟ². Minimizing d log₂(3/2)+2√(2log₂(1/P)j/d) gives A above. Here d is of order j^(1/3), so the combined polynomial factor is j^(−5/2). [Outer five-term construction](FiveTermInterval.md)

Lean 4.33.1 checks the outer interval and a version of the inner local height and angle lemmas with L≤1/16. For L≤1/10 the local angular exclusions use the exact rational verifier above. The measure and optimization estimates use the written proofs. [Outer Lean file](EvenFive.lean) · [Inner Lean file](OptimalTerminal.lean) · [Inner formalization scope](OptimalTerminalAudit.md)
