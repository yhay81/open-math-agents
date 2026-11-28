from collections import Counter
from pathlib import Path

masks = {int(text) | (1 << 128) for text in Path("donors-two129.txt").read_text().split()}
progressions = [sum(1 << (a + k*d) for k in range(5))
                for d in range(1, 33) for a in range(129-4*d)]
assert len(masks) == 440 and len(progressions) == 2016
pairs = Counter()
symmetric = 0
for mask in masks:
    assert mask.bit_length() == 129 and mask.bit_count() == 74 and mask & 1
    assert all((mask & edge) != edge for edge in progressions)
    classes = [[x+1 for x in range(r, 129, 5) if mask >> x & 1] for r in range(5)]
    assert [len(row) for row in classes] == [18,18,18,18,2]
    pairs[tuple(classes[4])] += 1
    reflected = int(f"{mask:0129b}"[::-1], 2)
    assert reflected in masks
    symmetric += reflected == mask
assert len(pairs) == 32 and symmetric == 2
print("440 sets, 32 sparse pairs, 221 reflection classes, 2 reflection-fixed sets")
