from pathlib import Path

witnesses = {
    41: 252391606757273679290636767239154890684,
    42: 126195803378636839645318383619577445342,
    43: 463736637560742376350066263356754066334,
}
rows = [{a+j*d for j in range(5)}
        for d in range(1,32) for a in range(1,129-4*d)]
assert len(rows) == 1984
for expected,mask in witnesses.items():
    S={i for i in range(1,129) if mask>>i&1}
    assert len(S)==73 and sum(i<=64 for i in S)==expected
    assert not any(e<=S for e in rows)
print("Three 73-point controls with 41, 42, or 43 sites in [1,64] verified against every ordinary progression.")
