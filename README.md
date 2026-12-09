# Weighted edge recoloring and 1-factorization across a cut

This Lean project was prepared for Palomar registration of Theorem 9 of Juan Pablo Traverso Gianini's Preprint 1.0. It uses Lean 4.35.0-rc3. The comparison selects the hybrid factorization theorem alone. The sparse-grid growth estimates of Corollary 10 (`WeightedPaper.Repair.Grid.sparse_grid_growth`) are proved in the package as an auxiliary corollary, but they are not part of the compared statement. The solution modules also build the direct sparse grid factorization and rectangle separation in Corollary 10.

The paper's [Preprint 1.0 release page](https://github.com/jtraverso/weighted-edge-recoloring/releases/tag/preprint-1.0) provides the full Lean development and the companion mapping all ten numbered results. This project's [source notes](PROVENANCE.md) credit its proof dependencies. Proofs from the author's registered Palomar entries are pinned Lake dependencies, not copies; see [LEGAL_NOTICES.md](LEGAL_NOTICES.md).

Build the solution and the challenge using the pinned dependencies.

~~~sh
lake exe cache get
lake build WECRRegistryChallenge WECRRegistrySolution
cp CheckSolution.lean.txt CheckSolution.lean && lake env lean CheckSolution.lean
lake comparator --config comparator.wecr.json
~~~

The only explicit challenge hole is the compared theorem statement in `WECRRegistryChallenge.lean`. The solution imports the proofs from `HybridHost.lean`, `GridRectangle.lean`, and `GridGrowth.lean`.
