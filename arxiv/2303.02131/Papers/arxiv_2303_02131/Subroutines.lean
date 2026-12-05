module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiwen Gui, Alexander M. Dalzell,
   Alessandro Achille, Martin Suchara, Frederic T. Chong, "Spacetime-Efficient Low-Depth Quantum
   State Preparation with Applications", arXiv:2303.02131, https://arxiv.org/abs/2303.02131,
   DOI: https://doi.org/10.22331/q-2024-02-15-1257. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02131.Subroutines.Core
public import Papers.arxiv_2303_02131.Subroutines.CopySwap
public import Papers.arxiv_2303_02131.Subroutines.Parallel
public import Papers.arxiv_2303_02131.Subroutines.Flag
public import Papers.arxiv_2303_02131.Subroutines.SPF
public import Papers.arxiv_2303_02131.Subroutines.LOADFExact
public import Papers.arxiv_2303_02131.Subroutines.LOADF

/-!
# Low-Depth Subroutines for SP+CSP Quantum State Preparation

Umbrella module re-exporting the layered spacetime-circuit subroutines of Appendix A of
Gui et al. (`arXiv:2303.02131`):
- `Core`: `copyCircuit`, `parallelBlock`, `parallelFredkin`
- `CopySwap`: `copySwapCircuit`, `copySwapCircuitInv` (Fig. 13, Algorithm 7)
- `Parallel`: wire embeddings, `copyCircuitInv`, `parallelSpacetime`
- `Flag`: `flagCircuit`, `flagCircuitInv` (Fig. 11)
- `SPF`: `spfCircuit`, `spfCircuitInv`, `eval_spfCircuit_productState` (Fig. 12)
- `LOADF`: `parallelSpacetimeTight`, `cloadfExactCircuit`, `cloadfApproxCircuit` (Figs. 7, 10)
-/
