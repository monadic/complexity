#!/usr/bin/env python3
"""
Standalone master verification runner for monadic/complexity.
Runs all self-contained Python 3 verification suites + LaTeX/prose hygiene linter.
Requires Python 3 standard library only (run without -O so all assertions execute).
"""
import glob
import os
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.abspath(__file__))


def main() -> int:
    if not __debug__:
        raise RuntimeError("Run without -O so all assertions are enforced.")
    py_suites = sorted(glob.glob(os.path.join(ROOT, "verification", "python", "verify_*.py")))
    linter = os.path.join(ROOT, "papers", "prose_hygiene_and_pangram.py")
    tasks = [(os.path.basename(p), p) for p in py_suites] + [("prose_hygiene_and_pangram.py", linter)]

    print("=" * 76)
    print(f"MONADIC/COMPLEXITY VERIFICATION RUNNER ({len(tasks)} suites)")
    print("=" * 76)
    t_all = time.time()
    for label, path in tasks:
        t0 = time.time()
        proc = subprocess.run([sys.executable, "-B", path], cwd=os.path.dirname(path), capture_output=True, text=True)
        dt = time.time() - t0
        if proc.returncode != 0:
            print(f"[FAIL] {label} ({dt:.2f}s, exit={proc.returncode})")
            print(proc.stdout)
            print(proc.stderr)
            return proc.returncode
        print(f"[PASS] {label} ({dt:.2f}s)")
    print("-" * 76)
    print(f"ALL {len(tasks)}/{len(tasks)} SUITES PASSED IN {time.time() - t_all:.2f}s (EXIT 0).")
    print("=" * 76)
    return 0


if __name__ == "__main__":
    sys.exit(main())
