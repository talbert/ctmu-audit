# Reproducing the checks

Run from the directory containing this file. The proof files are independent, so the order is optional. They use Lean 4.15.0 without Mathlib. The SMT checks ran with Python 3.12 and Z3 5.5.0. A standard Lean installation with elan will read the local toolchain file.

```sh
lean Closure.lean
lean Essence.lean
lean Scott.lean
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
python check_map.py
```

The Python script checks eight combinations of three premises. At each step it checks consistency and then each conclusion with both truth values. A rule set to False in the heading is omitted, so a particular model may still satisfy it. In the trace, sat means the solver found a model and unsat means none exists for that query in the encoding. The internal answer is forced in two combinations, precisely the two containing reference closure and no gaps. The stronger whole-as-ground reading is forced in zero. The script fails on an unknown solver result or an unexpected pattern.

Lean prints the logical dependencies of the declarations selected by `#print axioms`. Hypotheses about metaphysics appear in the theorem statements and structures. An empty list of Lean axioms does not eliminate those hypotheses. Review the definitions and check for placeholder proofs whenever changing the code.

## Earlier interview experiments

The files in `earlier/` are the original interview-based exercises. Their extra premise that explanations influence reality is a modeling choice. Use the top-level pilot when addressing the written Metaphysical Autology Principle. To replay the earlier examples, install SWI-Prolog and add cvc5 to the Python environment.

```sh
lean earlier/CTMU.lean
swipl -q -s earlier/ctmu.pl -g demo -t halt
python -m pip install cvc5==1.5.0
python earlier/ctmu_premises.py
```

No check needs the papers downloaded. For source review, use the links in the README and the direct PDF addresses in `sources.json`.
