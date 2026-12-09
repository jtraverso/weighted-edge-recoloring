# Local verification

`build.txt` lists every module compiled locally with Lean 4.35.0-rc3 against Mathlib c55e6e7, including the modules of the pinned dependencies. The axiom logs cover the solution theorems (`CheckSolution.lean.txt`) and the challenge definitions (`CheckChallenge.lean.txt`). `statement-comparison.txt` records the comparison of the challenge and solution statements. Palomar runs its own Comparator and kernel checks in the registry preflight.
