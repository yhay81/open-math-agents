from pathlib import Path
import csv, subprocess, sys

witness=636648387719467655216712896068928633822
S={j for j in range(128) if (witness>>(j+1))&1}
assert len(S)==73
assert all(not all(a+j*d in S for j in range(5)) for d in range(1,32) for a in range(128-4*d))
for p in (0,1):
    F={x//2 for x in S if x%2==p}
    assert {(-j-p)%64 for j in F}==F

with Path("reflection-cases.tsv").open() as data:
    refs=list(csv.DictReader(data,delimiter="\t"))
assert len(refs)==160
assert sum(int(r["masks"]) for r in refs)==8597059
assert sum(int(r["nodes"]) for r in refs)==1190965975
for r in refs:
    n=int(r["axis"])
    mode=int(r["fixed_mode"])
    assert 0<=n<64 and 0<=mode<=(0 if n%2 else 3)
    assert sum(int(r[f"size{i}"]) for i in range(34,41))==int(r["masks"])
assert len({(r["axis"],r["fixed_mode"]) for r in refs})==160
if sys.argv[1:]!=["--counts-only"]:
    for r in refs:
        report=subprocess.run(["./verify",r["axis"],r["fixed_mode"]],capture_output=True,text=True,check=True).stdout.strip().split()
        assert report[:8]==["axis",r["axis"],"fixed",r["fixed_mode"],"rows",r["masks"],"nodes",r["nodes"]]
        assert report[8:]==[r[f"size{i}"] for i in range(34,41)]
    out=subprocess.run(["./verify","-1","0"],capture_output=True,text=True,check=True).stdout.strip().split()
    assert out[8:]==["20912","0","181","0","0","0","0"]
print("The 160 reflection cases, their occupancy totals and the asymmetric-threshold witness passed.")
