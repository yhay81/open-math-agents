# Three-point residue classes for 74 points on [1,129]

There are exactly 24 subsets of [1,129] of size 74 that avoid every proper five-term arithmetic progression and have a residue class modulo five containing exactly three points. In all 24 the three sparse points are multiples of five, and both endpoints are occupied.

Together with the 440 sets whose smallest residue class has two points, this yields exactly 464 such 74-point sets with minimum residue occupancy at most three. The local maximum is 18 in both a 25- and a 26-site residue class, so minimum occupancy zero or one cannot give 74.

~~~sh
c++ -O3 -std=c++20 verify.cpp -o verify
./verify
python3 check.py
~~~

No external data or libraries are needed beyond a C++20 compiler supporting unsigned 128-bit integers and Python 3. The generator independently enumerates the 17-, 18-, and 19-point local masks. The occupancy profile has to be 3,17,18,18,18. For a fixed sparse class and a fixed 17-point class, take the two smallest dense domains as anchors. Every progression with difference divisible by five is already checked locally. Every other progression uses one point in each of the five classes.

For each pair of dense anchors and each proposed third dense mask, the verifier determines the full list of compatible fourth dense masks for each possible sparse site. A triple of sparse sites works precisely when the same fourth mask belongs to the three lists. Reflection reduces the 20 ordered choices of sparse and 17-point class to ten cases. The supplied standard Python script validates every resulting set directly. In the intermediate output the site coordinates are zero-based and bit 128 is implicit.
