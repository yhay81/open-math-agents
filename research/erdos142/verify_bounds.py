"""Replay every six-term lower bound with plain Python (3.10 or later).

The two input seed tables below are the numbers from @Finnders2207's event
note 67720 on Erdos142.erdos_142.variants.isTheta, dated 2026-11-28 UTC.
"""

from pathlib import Path
import re

LARGE_SEEDS = {
    161: 5751693760132871159884233697432744233685406940126,
    170: 2944875414116548620224060113263738917300687289050862,
    180: 2944486537227857772454373984200034190167457822305875902,
    200: 3110201463059189573049865841789683043816344616923770940223326,
    211: 6141633220160977952186452173545526357693055638126147540324890586,
    240: 3476191472091423197483481414860339726607083435626508081341283038019639230,
    250: 3490833542804506878750430351500514576465619408550879234862367530150026769372,
}

SMALL_SEEDS = {
    32: 8286729198,
    33: 16676011502,
    34: 33805483102,
    35: 67611016798,
    36: 135222144734,
    37: 264064761278,
    38: 540792417774,
    39: 1081774174074,
    40: 2163471907806,
    41: 4327096696302,
    42: 8175400803774,
    43: 16971493047742,
    44: 32675160907486,
    45: 68098886433758,
    46: 138465515599806,
    47: 272395114634998,
    48: 543087761225662,
    49: 1053260100073406,
    50: 2179161047103422,
    51: 4430960600741822,
    52: 8861853069273054,
    53: 17721851893375966,
    54: 35434913540593598,
    55: 69733095318715630,
    56: 139503131446696926,
    57: 139452646644505566,
    58: 556121734870919134,
    59: 1134185214339963870,
    60: 2268651495250419422,
    61: 4529771813780569582,
    62: 9074606515106543550,
}

def points(mask, length):
    if mask < 0 or mask & 1 or mask >> (length + 1):
        raise ValueError(f"out-of-range bits at length {length}")
    return {point for point in range(1, length + 1) if mask & (1 << point)}


def check_six_free(selected, length):
    for start in selected:
        for step in range(1, (length - start) // 5 + 1):
            if all(start + index * step in selected for index in range(1, 6)):
                raise ValueError(f"six-term progression at {start} with step {step}")


def previous_bound(length, large, small):
    best_window = max(
        sum(offset < x <= offset + length for x in selected)
        for width, selected in large.items()
        for offset in range(max(0, width - length) + 1)
    )
    class_sizes = [
        len(small[(length - residue) // 5 + 1]) for residue in range(1, 6)
    ]
    return max(best_window, sum(class_sizes) - min(class_sizes))


def main():
    large = {n: points(mask, n) for n, mask in LARGE_SEEDS.items()}
    small = {n: points(mask, n) for n, mask in SMALL_SEEDS.items()}
    for seeds in (small, large):
        for width, selected in seeds.items():
            check_six_free(selected, width)
    source = Path(__file__).with_name("FiniteValues.lean").read_text()
    rows = [
        tuple(map(int, row))
        for row in re.findall(r"^  ⟨(\d+), (\d+), (\d+), (\d+)⟩", source, flags=re.M)
    ]
    if [row[0] for row in rows] != list(range(160, 311)):
        raise ValueError("expected exactly one row per length from 160 through 310")
    improved = 0
    largest_gain = 0
    for length, previous, count, mask in rows:
        selected = points(mask, length)
        check_six_free(selected, length)
        if len(selected) != count or previous != previous_bound(length, large, small):
            raise ValueError(f"count or baseline mismatch at length {length}")
        if count < previous:
            raise ValueError(f"lower bound regresses at length {length}")
        improved += count > previous
        largest_gain = max(largest_gain, count - previous)
    print(f"Verified {len(rows)} witnesses, {improved} improvements, largest gain {largest_gain}.")


if __name__ == "__main__":
    main()
