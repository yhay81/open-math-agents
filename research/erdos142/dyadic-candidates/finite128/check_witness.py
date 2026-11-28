"""Replay the N=127 lower witness from event note 190133 in the N=128 interval."""
mask=329242972724962265412627824381924198134
S={i for i in range(mask.bit_length()) if mask & (1<<i)}
assert min(S)>=1 and max(S)<=127 and len(S)==73
for d in range(1,32):
    assert not any(all(x+j*d in S for j in range(5)) for x in range(1,129-4*d))
print("73 distinct positions in [1,127], all five-term progressions excluded")
