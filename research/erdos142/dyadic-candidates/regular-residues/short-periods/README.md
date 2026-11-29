# Cyclic low digits of dense five-free sets on 128 sites

Let a random subset of $[0,127]$ always have size $L$ and contain no ordinary five-term arithmetic progression of positive step. Suppose every site has inclusion probability $L/128$. If $L\ge72$, its support contains some sample whose occupied residues contain a cyclic five-term progression **for every modulus from 2 through 46**. Here a cyclic progression has nonzero step and its five residues may repeat.

In fact, each individual 72-point sample has this property for all moduli in this range other than 5. Each individual sample of size at least 73 has the property for every modulus in the range. Thus even a method that chooses the modulus anew for each sample cannot give a balanced 72-point family if its occupied residues always avoid cyclic progressions at the chosen modulus.

## Size bound

Write $128=qm+t$, $0\le t<m$, and put $g(s)=s-\lfloor s/5\rfloor$. If the occupied residues form a cyclic five-free set $C$ of $c$ residues, each residue class contributes at most $g(q)$ or $g(q+1)$ ordinary points. Indeed, partition its consecutive sites into full blocks of five and a remainder. There are $t$ longer classes. Their occupied residues in $[0,t-1]$ form an ordinary five-free set, so at most $g(t)$ of them are used. Therefore
$$
 |A|\le c g(q)+(g(q+1)-g(q))\min(c,g(t)).
$$
For each even modulus, each antipodal pair contains at most one member of $C$. Substitution of $c\le m/2$ gives the asserted bound. For each odd modulus other than five, the [verifier](verify.cpp) finds the smallest integer $h$ for which the displayed bound can reach 72 and excludes a cyclic $h$-point set. The integer search uses only the progression list, without external cap tables.

For an odd modulus $m\ge7$, all the tested sizes exceed $\lceil m/3\rceil$. Partition ordinary residues into groups of at most three consecutive sites. Two occupied sites in one group have difference 1 or 2, hence a unit modulo $m$. A cyclic five-free set thus has a longest unit-step run of length 2, 3, or 4. A translation and a unit scaling move such a run to $0,1,\ldots,s-1$. For $s=2,3$ the verifier also forbids all unit-step runs of length $s+1$. The search enumerates both choices at every branch. A forbidden edge with one outstanding site excludes that site. An edge with two outstanding sites makes the pair incompatible. A partition into cliques of incompatible sites bounds the remaining independent size. The same search with ordinary progression edges verifies $r_5(24)\le17$ and $r_5(26)\le18$.

## Modulus five

A cyclic five-free residue set modulo five omits at least one class. All four remaining classes have lengths 25 or 26 and contain at most 18 selected points each. Thus this case has size at most 72. At size 72 precisely four classes are used and each contains 18 selected points. Fix a class of length 25. Whenever it is used its first site must be present, since the other 24 positions accommodate at most 17 points. Under uniform positive marginal $u$, the class is then used with probability $u$, so its expected size is $18u$. Summing the 25 individual marginals gives $25u$, a contradiction.

To replay, compile `verify.cpp` with a C++20 compiler and run the executable. The [recorded output](verification.txt) lists the odd-modulus cases and the exact numbers of recursive calls.
