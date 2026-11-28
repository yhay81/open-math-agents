from collections import Counter
from pathlib import Path

masks={int(line)|(1<<128) for line in Path("donors-three129.txt").read_text().split()}
assert len(masks)==24
progressions=[sum(1<<(i+j*d) for j in range(5))
              for d in range(1,33) for i in range(129-4*d)]
assert len(progressions)==2016
for x in masks:
    assert x.bit_count()==74 and x.bit_length()==129 and (x&1)
    assert all((x&e)!=e for e in progressions)
    counts=[sum(x>>i&1 for i in range(r,129,5)) for r in range(5)]
    assert counts[4]==3 and sorted(counts)==[3,17,18,18,18]
    assert int(f"{x:0129b}"[::-1],2) in masks
print("Verified all 24 sets against all 2,016 progressions, their modulo-five profiles, both endpoints, and reflection closure.")
