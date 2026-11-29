"""Build both single-threaded verifiers and run them using a fresh workspace."""
import os
from pathlib import Path
import subprocess
import tempfile

SOURCE = Path(__file__).resolve().parent


def check_lower_bound():
    for length in (256, 257, 258):
        selected = {x for x in range(length) if x % 7 < 6 and x // 7 % 7 < 6}
        assert len(selected) == length - 66
        for difference in range(1, (length - 1) // 6 + 1):
            for first in range(length - 6 * difference):
                assert any(first + j * difference not in selected for j in range(7))
    print('190-, 191- and 192-point witnesses passed direct verification', flush=True)


def main():
    check_lower_bound()
    with tempfile.TemporaryDirectory(prefix='seven-256-') as folder:
        workspace = Path(folder)
        for name in ('classes', 'middle'):
            subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++20', '-O3',
                            str(SOURCE / f'{name}.cpp'), '-o', str(workspace / name)], check=True)
        subprocess.run([str(workspace / 'middle'), 'audit'], cwd=workspace, check=True)
        subprocess.run([str(workspace / 'classes')], cwd=workspace, check=True)
        for near_weight in (48, 47):
            for prefix in range(16):
                subprocess.run([str(workspace / 'middle'), str(near_weight), str(prefix)],
                               cwd=workspace, check=True)
        print('r_7(256) = 190', flush=True)


if __name__ == '__main__':
    main()
