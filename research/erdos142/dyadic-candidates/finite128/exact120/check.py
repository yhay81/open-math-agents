"""Independently check the 70-point witness at length 120 from board note 186136."""
n=120
encoded=1970318776600204644185949100034452382
points={i for i in range(encoded.bit_length()) if encoded>>i&1}
assert len(points)==70 and min(points)==1 and max(points)==n
pairs=0
for difference in range(1,(n-1)//4+1):
    for first in range(1,n-4*difference+1):
        assert any(first+i*difference not in points for i in range(5))
        pairs+=1
print(f'{len(points)} distinct sites in [1,{n}]. Checked all {pairs:,} proper five-term progressions.')
