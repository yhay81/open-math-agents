"""Verify coverage of an already computed transcript against regenerated endpoint pairs."""
import argparse
import re
import subprocess
from collections import defaultdict
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument('solver')
parser.add_argument('length', type=int)
parser.add_argument('target', type=int)
parser.add_argument('logs', nargs='+', type=Path)
args = parser.parse_args()
cmd = [str(Path(args.solver).resolve()), str(args.length), str(args.target)]
raw = subprocess.check_output(cmd + ['--cases'], text=True)
expected = set()
for line in raw.splitlines():
    key, present, absent = line.split()
    left, right = map(int, key.split(':'))
    assert not int(present, 16) & int(absent, 16)
    orientations = 1 if args.length % 2 == 0 and left == right else 2
    expected.update((key, side) for side in range(orientations))
spec = subprocess.check_output(cmd + ['--groups'], text=True).strip()
m = re.fullmatch(r'GROUPS (\d+) branches (\d+)', spec)
assert m and int(m[2]) == len(expected)
seen = {}
by_group = defaultdict(list)
evidence = re.compile(r'^(\d+:\d+) ([01]) group=(\d+) primary=(\d+) unresolved=0$')
for path in args.logs:
    for line in path.read_text().splitlines():
        match = evidence.match(line)
        if match:
            key, side, group, count = match.groups()
            branch = (key, int(side))
            assert branch not in seen, ('duplicate branch', branch)
            seen[branch] = int(group)
            by_group[int(group)].append(int(count))
        assert not line.startswith('WITNESS')
if set(seen) != expected:
    missing = sorted(expected - set(seen))
    extra = sorted(set(seen) - expected)
    raise SystemExit(f'Missing {missing}; unexpected {extra}')
assert set(by_group) == set(range(int(m[1])))
assert all(len(set(v)) == 1 for v in by_group.values())
print(f'{len(seen)} distinct endpoint/parity cases in {len(by_group)} groups.')
print(f'{sum(v[0] for v in by_group.values()):,} dense masks counting shared groups once.')
print(f'All {args.target}-point candidates excluded in [1,{args.length}].')
