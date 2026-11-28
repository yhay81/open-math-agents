from pathlib import Path
import subprocess
import sys

def run(size, encoded_axis, fixed):
    return subprocess.run(
        ["./involutions", str(size), str(encoded_axis), str(fixed)],
        check=True, capture_output=True, text=True).stdout.strip().splitlines()

def positive(size, code, fixed):
    assert run(size, code, fixed)[-1].startswith(f"YES {size} axis {code} fixed {fixed}")
    S = {int(x)-1 for x in Path("replay-control.txt").read_text().split()}
    assert len(S) == size and S <= set(range(128))
    multiplier = 63 if code >= 128 else -1
    c = code % 128
    assert {(multiplier*x+c) % 128 for x in S} == S
    assert all(not all(a+j*d in S for j in range(5))
               for d in range(1,32) for a in range(128-4*d))

def paired():
    involutions = {(u,v) for u in range(1,128,2) for v in range(128)
                   if (u*u)%128==1 and ((u+1)*v)%128==0} - {(1,0)}
    expected = {(1,64),(65,0),(65,64)}
    expected |= {(127,c) for c in range(128)}
    expected |= {(63,c) for c in range(0,128,2)}
    assert involutions == expected and len(involutions)==195
    for c,f,m in [(0,0,62),(0,1,62),(127,0,72),(128,0,62),(128,1,62)]:
        positive(m,c,f)
    mask=636648387719467655216712896068928633822
    S={x for x in range(128) if mask>>(x+1)&1}
    assert len(S)==73 and {(-x)%128 for x in S}==S
    assert all(not all(a+j*d in S for j in range(5))
               for d in range(1,32) for a in range(128-4*d))
    cases=[(-1,0)]
    for c in range(128):
        if c <= (126-c)%128:
            cases.extend((c,f) for f in ((0,) if c%2 else (0,1)))
    cases.extend((128+c,f) for c in range(0,128,2) if c <= (62-c)%128 for f in (0,1))
    assert len(cases)==162
    for c,f in cases:
        assert run(74,c,f)[-1]==f"NO 74 axis {c} fixed {f}"
        print(f"NO 74 axis {c} fixed {f}",flush=True)
    print("162 paired cases excluded.")

def check_one_side(lines):
    rows={int(s[1]):int(s[3]) for l in lines if (s:=l.split()) and s[0]=="size"}
    assert rows=={30:5167734,32:571055,34:20912,36:181}
    end=lines[-1].split()
    assert end[:3]==["total","5759882","nodes"] and int(end[-1])>0
    print("One-parity half-turn excluded for all 5,759,882 fixed masks.")

if __name__ == "__main__":
    if len(sys.argv)>1 and sys.argv[1]=="paired":
        paired()
    elif len(sys.argv)>1 and sys.argv[1]=="one-parity-log":
        check_one_side(Path(sys.argv[2]).read_text().splitlines())
    else:
        paired()
        report=subprocess.run(["./one_parity"],check=True,capture_output=True,text=True)
        check_one_side(report.stdout.splitlines())
