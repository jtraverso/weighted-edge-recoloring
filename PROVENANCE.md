# Source provenance

The solution uses the Lean 4.35.0-rc3 development for WECR Preprint 1.0. The comparison targets use the original declaration names. The grid definitions are collected in `WECRGridModel.lean` and stated independently in `WECRRegistryChallenge.lean`. The challenge imports Mathlib.

- The weighted Hall reserves in `WeightedPaper/` are part of the WECR development. They follow the reserve method of the author's Overfull Criteria. [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-08-000004)
- The bipartite residue uses the multigraph Kőnig theorem `GalvinMultigraph.Local.Konig` of the author's registered Galvin–Dinitz entry, required as a pinned Lake dependency. [Galvin–Dinitz](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-18-000029)
- The pinned Keevash nibble and Lovász local lemma proofs supply the probabilistic estimates used by the repair. [Nibble](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-19-000022) · [Local lemma](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-20-000004)
- The challenge repeats the degree and codegree definitions from `PseudorandomLib.Defs`, a dependency of the pinned nibble development. [Pseudorandom matchings](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-17-000004)

No code of a registered entry is copied into this repository. See [LEGAL_NOTICES.md](LEGAL_NOTICES.md).
