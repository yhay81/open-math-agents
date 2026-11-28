from pathlib import Path

positions = set(map(int,Path(__file__).with_name('positive.txt').read_text().split()))
assert len(positions)==73 and all(1<=i<=128 for i in positions)
classes = [sum((i-1)%5==r for i in positions) for r in range(5)]
assert classes[3:]==[18,18]
rows = [tuple(a+j*d for j in range(5)) for d in range(1,32) for a in range(1,129-4*d)]
assert len(rows)==1984 and all(any(i not in positions for i in row) for row in rows)
print('ordinary 73-point witness, zero-based residue counts',classes,'all',len(rows),'progressions checked')
