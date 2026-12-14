# Schatten triangle constants away from the Frobenius norm

**Samuil Petkov** · [Hexagon 2612.01739v1](https://hexagonmath.org/2612.01739v1) · [Lean sources](MI09Schatten/) · [Arithmetic checks](anc/)

How does the triangle constant of the arithmetic symmetric modulus vary with the Schatten exponent? The [lower-bound argument](MI09Schatten/LowerBoundsAllPAndPitchfork.lean) examines explicit examples, including the sign change for a rank-one family in dimension three. The [upper-bound argument](MI09Schatten/OperatorContractionAndWordExpansions.lean) treats integral, smaller and larger exponents separately.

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
