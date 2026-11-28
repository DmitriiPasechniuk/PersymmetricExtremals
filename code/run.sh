#!/bin/sh
# Recompute the exact checks, the printed numbers and the figures of
# chebyshev2.tex into results/ (under a minute):
#   facts.py -> facts.txt (Section 6 and Appendix B.5; exact rational arithmetic, standard library)
#   expansions_check.py -> expansions.txt (Table 2 and each printed bound of Section 6.3 and Appendix B; fractions)
#   derivation_check.py -> derivations.txt (each step of Appendix B; SymPy)
#   printed_numbers.py -> numbers.txt (fractions; mpmath for the independent checks)
#   figure.py -> kernel_figure.pdf (Figure 1; NumPy, SciPy, Matplotlib)
#   sign_figure.py -> sign_figure.pdf (Figure 2; mpmath, NumPy, Matplotlib)
# The checks need only SymPy (with mpmath); the figures are skipped when the
# plotting libraries are missing.
set -eu
cd "$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)"
export PYTHONDONTWRITEBYTECODE=1
find_python() {
    for candidate in "${PYTHON:-}" .venv/bin/python python3 /usr/bin/python3; do
        [ -n "$candidate" ] || continue
        if "$candidate" -c "import $1" >/dev/null 2>&1; then
            echo "$candidate"
            return 0
        fi
    done
    return 1
}
if ! check_python=$(find_python "sympy, mpmath"); then
    echo "No Python with SymPy and mpmath found; see README.md." >&2
    exit 1
fi
mkdir -p results
"$check_python" facts.py | tee results/facts.txt
"$check_python" expansions_check.py | tee results/expansions.txt
"$check_python" derivation_check.py | tee results/derivations.txt
"$check_python" printed_numbers.py
if plot_python=$(find_python "numpy, scipy, matplotlib, mpmath"); then
    "$plot_python" figure.py
    "$plot_python" sign_figure.py | tee results/sign_figure.txt
else
    echo "NumPy, SciPy or Matplotlib not found: figures skipped." >&2
fi
