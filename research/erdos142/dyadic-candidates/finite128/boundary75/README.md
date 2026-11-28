# Propagating the 128-site upper bound of 75 to 2³⁰

The refined boundary-window inequality gives **r₅(2³⁰)≤619,490,821** with r₅(128)≤75. Running the same inequality with the earlier upper of 76 produces 619,490,822 in both finite and full modes. The single-premise bound, which omits all four larger local caps, remains 619,490,838. [128-site proof](../upper75/README.md) [Two corrections and their integer proof](../boundary-refined/README.md)

A standard Python 3 interpreter and the sibling `final-dp/replay.py` suffice for finite mode. The actual cap inputs are r₅(5)≤4 and the bounds at 115, 120, 124, 127 and 128. Full mode additionally needs the published prefix through 115 in `../final-dp/A003004.txt`. Each replay checks the deductions in its respective proof file and recomputes all arithmetic. The modes give the same integer upper with different rejection margins. [Exact outputs](verification.txt) [Earlier finite proofs](../aux120-127/README.md)

```sh
python3 replay.py finite
python3 replay.py full
```

To regenerate the auxiliary proof files, compile the sibling `../final-dp/generate.cpp` with C++20. For example, from this directory run

```sh
c++ -O3 -std=c++20 ../final-dp/generate.cpp -o generate
./generate 10000 finite.proof generated-table.txt < finite-input.txt
```

The proof files contain plain-text deductions and are independently checked by the Python replay. [SHA-256 checksums](SHA256SUMS)
