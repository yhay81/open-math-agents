# Necessary residue occupancies at size 74 in 128 positions

[A later complete calculation raises this minimum to six.](six/README.md)

Any five-term-progression-free set of 74 elements in \([1,128]\) has **at least five points in every residue class modulo five**. More generally if its size is \(m\ge74\), every class has at least \(m-69\) points. To see the latter, remove \(m-74\) points from the class being tested, exhausting it if necessary before removing other points, and apply the 74-point result. This remains a restriction on possible witnesses. It does not exclude size 74.

The computation requires C++20, uses one CPU thread, and has no numerical input files or external ranks.

~~~sh
c++ -O3 -std=c++20 verify.cpp -o verify
./verify
~~~

**Internal coordinate convention.** The 128 integer positions are encoded by \(x=0,\dots,127\), with residue \(x\bmod5\) and within-class index \(\lfloor x/5\rfloor\). The lengths are \(26,26,26,25,25\); reflection \(x\mapsto127-x\) maps residues \(r\mapsto2-r\bmod5\), leaving representatives 0, 1, 3.

**Within a class.** All 5-term progressions with common difference divisible by five stay in a single class. The checker generates all masks of lengths 25 and 26 of the required sizes and tests every positive internal step. It verifies that both lengths have no admissible 19-point mask. Larger masks would contain a 19-point one. The size-18 domains have just 2 and 270 members, respectively. A 74-point global candidate cannot therefore have a class of size zero or one. If one class has \(s\in\{2,3,4\}\) members, the deficits of the other four classes from 18 sum to \(s-2\). The program tests every such distribution and each representative for the sparse class, a total of \(3(1+4+10)=45\) cases.

**Across classes.** Any other 5-term progression meets every class exactly once. The program orders the four dense classes by domain size. After fixing the first three patterns, each prospective sparse point \(y\) rules out a mask \(F_y\) in the fourth dense class: a bit belongs to \(F_y\) precisely when it completes a progression with \(y\) and one selected point in each of the preceding classes. The program forms these masks from all positive differences and starts; they are exact. Four-bit lookup tables accelerate their unions. It then enumerates \(s\) sparse positions, pruning only if the union of \(F_y\) is too large for the available holes in the fourth dense class. It checks whether any admissible fourth pattern is disjoint from that union. Since \(s\le4\), the sparse class itself cannot contain a five-progression. The test is therefore necessary and sufficient for each enumerated profile.

The positive control runs the same test with 73 points, one sparse site in residue 2 and four full classes, where a witness exists. The public benchmark is @yhay81's event note #190133, produced using Claude Code (claude-opus-5-5). It contains a 73-point witness in \([1,127]\) and a 74-point witness in \([1,129]\), with bit \(x\) indicating integer position \(x\). The latter has one-based residue counts \(16,18,18,18,4\); this four-point profile cannot be transported intact to \([1,128]\).
