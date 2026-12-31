"""Run from any directory. Lean 4.15.0, Python 3.12, Z3, cvc5, SWI-Prolog."""
from importlib.metadata import version
from pathlib import Path
import os
import platform
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
LEAN = os.getenv("LEAN", "lean")
SWIPL = os.getenv("SWIPL", "swipl")

def run(cmd, label):
    print(f"\n== {label} ==", flush=True)
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    print(p.stdout.rstrip(), flush=True)
    if p.returncode:
        raise SystemExit(f"{label} failed ({p.returncode})")
    return p.stdout

def main():
    if not __debug__:
        raise SystemExit("Run without -O")
    print(f"Python {platform.python_version()} | z3-solver {version('z3-solver')} | cvc5 {version('cvc5')}")
    run([LEAN, "--version"], "Lean")
    run([SWIPL, "-q", "-g", "current_prolog_flag(version_data,V),writeln(V)", "-t", "halt"], "SWI-Prolog")
    checked = 0
    for folder in ("studies", "baseline"):
        names = sorted(Path(folder).rglob("*.lean"))
        if not names:
            raise SystemExit(f"Empty {folder}")
        for path in names:
            src = path.read_text(encoding="utf-8")
            if re.search(r'(?m)^\s*(?:axiom|opaque)\s|\b(?:sorry|admit|sorryAx)\b', src):
                raise SystemExit(f"Review unexpected placeholder or declaration in {path}")
            out = run([LEAN, str(path)], str(path))
            if re.search(r'sorryAx|warning:|error:',out):
                raise SystemExit(f"Unexpected diagnostic in {path}")
            if out.count("depend") < src.count("#print axioms"):
                raise SystemExit(f"Missing axiom reports in {path}")
            checked += 1
    programs = (
        "studies/challenge.py", "studies/choice.py", "baseline/check_map.py",
        "baseline/earlier/ctmu_premises.py", "studies/adequacy.py",
        "studies/review_adequacy.py", "studies/telic_domains.py",
        "studies/telic_search.py", "studies/telic_review.py",
        "studies/identification_search.py", "studies/identity_probes.py",
        "studies/observer_access.py", "studies/observer_review.py",
        "studies/participation.py", "studies/denial_check.py",
        "studies/selection_check.py", "studies/utility_check.py",
        "studies/life_check.py",
        "studies/invariance_check.py",
        "studies/existence_check.py",
        "studies/perspective_check.py",
        "studies/foreknowledge_check.py",
        "studies/authorship_check.py",
        "studies/value_check.py",
        "studies/boundaries_check.py",
        "studies/enforcement_check.py",
        "studies/reflection_check.py",
        "studies/contrast_check.py",
        "studies/compensation_check.py",
    )
    for path in programs:
        run([sys.executable, path], path)
    run([SWIPL, "-q", "-s", "baseline/earlier/ctmu.pl", "-g", "demo", "-t", "halt"], "Prolog demo and checks")
    print(f"\nPASS. {checked} Lean files, {len(programs)} Python programs and the Prolog checks.")
if __name__ == "__main__":
    main()
