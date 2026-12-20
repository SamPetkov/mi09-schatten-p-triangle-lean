# Schatten triangle constants away from the Frobenius norm

[Single-column PDF](reading-edition/main.pdf) · [LaTeX source](reading-edition/main.tex)

**Samuil Petkov** · [Hexagon 2612.01739v1](https://hexagonmath.org/2612.01739v1) · [Lean sources](MI09Schatten/) · [Arithmetic checks](anc/)

How does the triangle constant of the arithmetic symmetric modulus vary with the Schatten exponent? The [lower-bound argument](MI09Schatten/LowerBoundsAllPAndPitchfork.lean) examines explicit examples, including the sign change for a rank-one family in dimension three. The [upper-bound argument](MI09Schatten/OperatorContractionAndWordExpansions.lean) treats integral, smaller and larger exponents separately.

<!-- mathematical-illustration -->
## When does breaking symmetry make the triangle inequality harder to satisfy?

For numbers, the absolute value of a sum never exceeds the sum of the absolute values. A matrix has two natural absolute values. Average them to obtain $S(A)$, then compare the size of $S(A+B)$ with that of $S(A)+S(B)$. Measured in the Schatten $p$-norm, the ratio can exceed one.

For two rank-one $3\times3$ matrices, a parameter $t$ shifts weight from one side to the other. At $t=0$ the ratio equals D. Hernandez’s lower bound $L_p$. The paper shows that the curvature there changes sign at $p_*\approx1.41547$. For $1<p<p_*$, a small shift in either direction improves the bound. At $p=1.25$, even $t=0.4$ raises the ratio from about $1.003004$ to $1.003059$.

![A graph of the ratio relative to its symmetric value develops two peaks as the Schatten exponent falls below 1.41547.](docs/intuition/motion.gif)

The peaks are numerical samples of the paper’s family at $s=2^{1-1/p}$, so they give lower bounds without establishing the optimum over all matrices. [Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## What the proof covers

**The upper bounds are conditional in Lean.** Inspect `Theorem2IntInputs`, `Theorem2Lt2Inputs` and `Theorem2Gt2Inputs` for the required operator inequalities. A sign certificate for one explicit family does not give a global optimum over all matrices.

## Rebuild and inspect the proof

Install Git and [Elan](https://github.com/leanprover/elan). Run the following in a fresh checkout. A short checkout path helps on Windows. The toolchain is Lean 4.36.0 and the [dependency manifest](lake-manifest.json) pins [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).

~~~sh
lake exe cache get
lake build Solution
lake env lean MI09Schatten/VerifyAxioms.lean
~~~

[Solution.lean](Solution.lean) imports the proof library. The [audit](MI09Schatten/VerifyAxioms.lean) has 46 probes. Check each report for dependencies outside `propext`, `Classical.choice` and `Quot.sound`. The exported statements can have substantive mathematical hypotheses even when the reports contain only standard axioms.

## Reproduce the supporting calculations

Use a fresh Python 3 environment with assertions enabled. Some checks are computationally intensive.

~~~sh
python -m pip install numpy mpmath sympy
python -I anc/verify_mi09_p_ne_2.py
~~~

The script checks symbolic relations and numerical tests for the proposed bounds. The proof of a universal operator inequality requires more than the numerical tests.

## Errata and deviations

[The coverage note](docs/ERRATA-AND-DEVIATIONS.md) records one scope comparison and no verified source errata.

## Attribution and reuse

Cite Samuil Petkov, [the preprint and its disclosure](https://hexagonmath.org/2612.01739v1) and the commit used. This public snapshot contains the proof sources and excludes the separate exercise statements with proof holes. The Lean project retains its [Apache 2.0 license](LICENSE). The deposited ancillary material is reproduced under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The paper reports substantial AI assistance.
