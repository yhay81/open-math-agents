# Disconnected terminal masks on four circle grids

The archives contain one exact nonnegative relation for every orbit of minimal oversize masks. Dihedral symmetry consists of rotations by entire cells and reflection through a cell boundary. Each maps cell interiors and the centered sample grid to themselves.

Unpack and replay from this directory using standard Python 3.

```sh
python3 -m zipfile -e certificates.zip .
for q in 8 12 16 20
do
    python3 terminal_grid.py "$q" 8 --verify
done
```

Omitting the verify flag regenerates a certificate archive member using SciPy's linear optimizer followed by exact rational elimination. The proof and the interpretation of the signs are in the [terminal moment obstruction](../TerminalMoment.md).
