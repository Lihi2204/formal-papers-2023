# Formalization of *On the Gromov non-embedding theorem* (`arXiv:2303.12960`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Piotr Hajłasz and Armin Schikorra,
*On the Gromov non-embedding theorem* (`arXiv:2303.12960`).

All theorems, lemmas, corollaries, and remarks with proofs in `main.tex`
are formalized inside `namespace Papers.arxiv_2303_12960` using only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or conjectures.

## Formalization Notes

Source: Piotr Hajłasz and Armin Schikorra, *On the Gromov non-embedding theorem*, `arXiv:2303.12960`
(`main.tex`).

## Source & Attribution

- **Title**: *On the Gromov non-embedding theorem*
- **Author(s)**: Piotr Hajłasz, Armin Schikorra
- **Copyright**: Copyright © 2026 Piotr Hajłasz, Armin Schikorra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.12960 (`arXiv:2303.12960v2`); DOI: https://doi.org/10.1090/proc/17688; Proceedings of the American Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Carriers

- **Heisenberg group `ℍ^n` with Korányi metric `d_K`**: `CRHeisenberg n`
  (`PaperLib.Geometry.SubRiemannian.CayleyHeisenberg.Basic`) with Euclidean coordinate
  homeomorphism `CRHeisenberg.euclidCoords n : CRHeisenberg n ≃ₜ EuclideanSpace ℝ (Fin (2 * n + 1))`.
- **Hölder and little-Hölder regularity**: `HolderWith` / `HolderOnWith`
  (`Mathlib.Topology.MetricSpace.Holder`) and `TauCeti.MemLittleHolder`
  (`TauCeti.Analysis.Holder.Little`).
- **Differential forms on Euclidean space**: `E → E [⋀^Fin k]→L[ℝ] ℝ`, `extDeriv`
  (`Mathlib.Analysis.Calculus.DifferentialForm.Basic`), wedge products
  (`TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations`,
  `PaperLib.Analysis.Calculus.DifferentialForm.AltAlgebra`), and Stokes / integration by parts
  (`TauCeti.Analysis.Calculus.DifferentialForm.Integral`,
  `TauCeti.MeasureTheory.Integral.DivergenceTheorem.ProdHalfSpace`).

## Module Map & Theorem Correspondence

| Module | Paper Items | Key Declarations |
| --- | --- | --- |
| `Defs.lean` | §2 definitions, eqs. (1)–(2), `dα = 4 π^* ω` | `holderSeminorm`, `localHolderSeminorm`, `IsStandardMollifier`, `mollify`, `formPullback`, `formIntegralOn`, `symplecticForm`, `contactForm`, `extDeriv_contactForm`, `heisPhase`, `dist_koranyi_eq`, `dist_koranyi_equiv` |
| `MetricComparison.lean` | eq. (3) and §3 radial retraction | `exists_koranyi_euclid_comparison`, `exists_lipschitzOnWith_euclidCoords`, `radialRetract`, `lipschitzWith_radialRetract` |
| `MollifierEstimates.lean` | §2.1 mollifier bounds, Lemma 2.1 (`T5`), Lemma 2.2 (`T7`) | `fderiv_mollify_eq`, `norm_fderiv_mollify_le`, `tendstoUniformlyOn_mollify`, `norm_formPullback_mollify_le`, `norm_contactForm_pullback_mollify_le` |
| `FormDecomposition.lean` | Lemma 2.4 (`T8`), Lemma 2.5 (`T9`) | `symplecticWedge_bijective`, `symplecticWedgeEquiv`, `IsHorizontalForm`, `contactForm_decomposition` |
| `AlexanderDualityForm.lean` | Lemma 2.6 (`T10`) and non-exactness Remark | `formIntegralOn_upperHalfSpace_extDeriv`, `formIntegralOn_univ_extDeriv`, `exists_closedForm_of_sphere_embedding`, `not_exact_closedForm_of_sphere_embedding` |
| `NonEmbedding.lean` | Theorem 1.2 (`T2`), Corollary 1.3 (`T3`), Corollary 1.4 (`T4`), Theorem 1.1 (`T1`), sharpness witness | `not_exists_holder_sphere_embedding`, `not_exists_littleHolder_sphere_embedding`, `not_exists_littleHalf_lipschitz_embedding`, `gromov_non_embedding`, `exists_halfHolder_lipschitz_embedding_heisenberg` |

## Scope & Verification

- Every numbered theorem, corollary, lemma, and proved remark in `main.tex` is formally proved
  under standard Lean axioms.
- In Theorem 1.2 (`not_exists_holder_sphere_embedding`) and Lemmas 2.4–2.5, the tacit dimension
  condition `1 ≤ n` (required by the formula `θ = (n + 1)/n - 2γ/n` and degree `n - 1`) is made
  explicit. Theorem 1.1, Corollary 1.3, and Corollary 1.4 are proved for all `n : ℕ` (including
  `n = 0`).
- See `## Formalization Notes` for source-text formalization notes (none found).
