# Values at the first powers of two

These are the extremal cardinalities on [1,N]. A single integer is a published exact value. The interval at N=128 for five terms combines the separately checked lower witness and the new upper bound.

| j | N=2ʲ | Three terms | Four terms | Five terms | Six terms |
|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 | 1 | 1 |
| 1 | 2 | 2 | 2 | 2 | 2 |
| 2 | 4 | 3 | 3 | 4 | 4 |
| 3 | 8 | 4 | 6 | 7 | 7 |
| 4 | 16 | 8 | 10 | 13 | 13 |
| 5 | 32 | 13 | 18 | 22 | 24 |
| 6 | 64 | 20 | 31 | 44 | 45 |
| 7 | 128 | 32 | 53 | 73–75 | 87 |

Published exact values are from Cariboni’s tables for the OEIS entries. [Three terms](https://oeis.org/A003002/b003002.txt) · [Four terms](https://oeis.org/A003003/b003003.txt) · [Five terms](https://oeis.org/A003004/b003004.txt) · [Six terms](https://oeis.org/A003005/b003005.txt). A separate verification through 115 now supplies all of the finite premises internally. [Verified ranks and witnesses](finite128/finite115/README.md). [Proof and replay](finite128/upper75/README.md).

For the ordinary interval [1,128], imposing the central reflection x↦129−x gives maximum 72, with 555 extremizers. Allowing **any** nonidentity affine symmetry x↦ux+v modulo 128 gives maximum 73. The progression test itself always uses ordinary intervals. Thus a 74- or 75-point witness must have a trivial affine stabilizer. The unrestricted maximum remains between 73 and 75. [Central reflection and near-symmetry](finite128/central-symmetry/README.md) · [Full affine symmetry exclusion and positive control](finite128/affine-symmetry/README.md) · [440 witnesses on 129 sites with a two-point residue](finite128/donors129/README.md)

At $2^{30}$ the peak-height and minimum-crossing-time bounds sharpen the five-term upper bound to 619,421,368. The replay checks 1,080 small cases. The finite-mode result uses the 115-site premise and the linked finite certificates. [Peak bound](finite128/peaks/README.md) · [Short-prefix certificates](finite128/peak-prefix/README.md)

A 74-point candidate must have 34–40 sites in each consecutive 64-site half. This was checked without any external rank input by exhausting 891,908 masks with 41 sites and the three smaller classes above 41. Both parity projections must also individually lack any cyclic reflection or rotation. On 129 sites there are exactly 464 74-point sets with a residue class modulo five of size at most three. [Consecutive halves](finite128/halves/README.md) · [Parity projections](finite128/parity-symmetry/README.md) · [Additional 24 donors](finite128/donors129-three/README.md)

On the ordinary interval of length 128, $r_7(128)=98$ and $r_8(128)=99$. The first upper bound checks all eligible pairs of 64-point halves. The second rules out both possible half-size splits for 100 points. [Seven terms](ordinary-seven/README.md) · [Eight terms](ordinary-eight/README.md). At length 120 the five-term rank is exactly 70, combining the finite upper certificate with the 70-point witness shared in desk note 186136. [Witness and replay](finite128/exact120/README.md)
