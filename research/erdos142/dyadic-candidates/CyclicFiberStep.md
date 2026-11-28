# A quantitative cyclic fiber construction

Let b be positive, p prime to b and prime, T⊂ℤ/b a cyclically four-progression-free label set, and S⊂ℤ/p a cyclically four-progression-free set of size s≥2. Use the convention that any four-term progression in each set has zero step. Suppose every residue shift e has at least ρ ordered representations x,x+e in T, for a real ρ≥0. If

    bp exp(−ρs/(32p)) < 1,

then some cyclically four-progression-free C⊂ℤ/(bp) contains at least ρs²/(32p) ordered pairs of every residue shift, including zero. The standalone Lean theorem is `Erdos142AffineCyclicStep.cyclic_step` in `CyclicFiberStep.lean`. The preliminary hypotheses concern finite sets and numerical parameters only.

Choose one independent affine map z↦az+c at every label. If a=0 take its fiber to be empty. Otherwise take the inverse image of S. The normalized intersection count Y of any two fibers at a given shift is the count divided by s, so 0≤Y≤1. Direct summation over the two affine coefficients gives mean at least s/(2p) for one fiber with its translate, and at least s/(4p) for distinct independent fibers. For a nonzero self-shift the actual normalized mean is (s−1)/p, for a zero self-shift it is (p−1)/p, and for independent fibers it is (p−1)²s/p³. The exact affine sum identities were established by the event working group.

For e≠0 let P={x∈T : x+e∈T}, and retain L={x∈P : x−e∉P}. Every member of P is in L or L+e, since three consecutive elements of P give four consecutive elements of T. The pairs from L have disjoint endpoints, so at least half of all available pairs are independent trials. For a three-free T all pairs in P have disjoint endpoints. At e=0, each test uses one independent trial per label.

For any one test with total mean at least m, finite-product factorization and the inequality exp(−x)≤1−x/2 on [0,1] give E exp(−ΣY)≤exp(−m/2). Summing exp(m/4−ΣY) over all bp tests has expectation less than one as soon as bp exp(−m/4)<1. Some assignment has every sum at least m/4. Taking m=ρs/(8p), then multiplying by s, gives the claimed intersection count.

A four-term progression in the product projects to a constant label progression. Its second coordinate is then a progression in one four-free fiber. The Chinese remainder isomorphism transfers freeness and the pair counts to modulus bp.

The finite construction supplies the probabilistic part of the event reduction. An interval application also requires choosing the scales and verifying their numerical hypotheses.
