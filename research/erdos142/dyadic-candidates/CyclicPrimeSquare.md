# An exact cyclic comparison at the prime square

For prime $p$, the maximum size of a subset of $\mathbb Z/p^2\mathbb Z$ avoiding a $p$-term progression with nonzero common difference is exactly $(p-1)^2$. All nonconstant progressions under this convention have $p$ distinct terms. The equality and the affine-plane embedding below were proved by Lorenz and Stephanie Halbeisen, Theorem 2.5 (2005). [Original paper, pp. 120–121](https://doi.org/10.4171/EM/16)

The equality determines the two-digit cyclic alphabet that can be repeated in the prime-radix interval construction. The interval $[1,p^2]$ allows more points because a progression may cross its ends after modular reduction. [Interval construction](NearPrimeSquare.md) · [Repeated-digit inequality](GrowingRadix.md)

Identify the residue $x+py$ with $(x,y)\in\mathbb F_p^2$, using digits from 0 to $p-1$. A vertical line is a progression of difference $p$. A nonvertical line $y=c+mx$ is the progression starting at $pc$ with difference $1+pm$, viewed modulo $p^2$ and indexed by $x=0,\ldots,p-1$. Hence the complement of every cyclic progression-free set must meet all affine lines in the plane. The Jamison–Brouwer–Schrijver affine blocking theorem requires $2p-1$ points. Conversely, remove the points with at least one zero digit. If a difference is a unit, the first digit visits zero; for a nonzero multiple of $p$, the second digit does. Exactly $(p-1)^2$ points remain. [Brouwer and Schrijver, *The blocking number of an affine space* (1978)](https://ir.cwi.nl/pub/9858)

For completeness, translate a blocking set $B$ to contain the origin. The polynomial
$$P(u,v)=\prod_{(x,y)\in B\setminus\{0\}} (1-xu-yv)$$
equals one at the origin and zero everywhere else in $\mathbb F_p^2$: the line $xu+yv=1$ must be hit for each nonzero functional. Its sum on the plane is therefore one. Every monomial of total degree less than $2(p-1)$ sums to zero, because at least one exponent is less than $p-1$ and the field sum of that power vanishes (including power zero). Thus $|B|-1\ge2(p-1)$. The two-dimensional blocking inequality and the full extremal equality were separately kernel-checked using Lean 4.33.1. Both axiom reports give propext, Classical.choice and Quot.sound. [Polynomial degree proof](PlaneBlocking.lean) · [Digit bijection, all affine lines and equality](CyclicPrimeSquare.lean)

[Classification of all extremizers](CyclicPrimeSquareRigidity.md) · [Five-term cyclic cube of order 125](cyclic125/README.md)

## How many progressions beyond the threshold?

If $A$ has $(p-1)^2+s$ points, $s\ge0$, it contains at least $p(p-1)s$ **ordered** nonconstant $p$-term progressions, where starts and differences are elements of the cyclic group. To see this, apply a uniform invertible affine map of the cyclic group to the displayed family of $p^2$ nonvertical and $p$ vertical lines. For any such copy at least $s$ lines are contained in $A$, since adding one point to its complement for every unhit line produces a plane blocking set.

Let $V$ be the number of full vertical fibers in $A$ and $T$ the number of directed progressions in $A$ with unit difference. The mean count of contained nonvertical lines in the transformed family is $p^2T/(p^2p(p-1))$ by transitivity on directed progressions with unit difference. The number of contained vertical lines is always $V$, and each of them contributes $p(p-1)$ directed progressions having nonzero step divisible by $p$. Thus $T+p(p-1)V\ge p(p-1)s$. This quantitative consequence is proved here on paper.

An elementary verifier also checks the embedding and lower witnesses for $p=2,3,5,7$, the supersaturation inequality on every subset for $p=2,3$, and further dense tests at 5 and 7. [Finite checks](check_cyclic_prime_square.py)
