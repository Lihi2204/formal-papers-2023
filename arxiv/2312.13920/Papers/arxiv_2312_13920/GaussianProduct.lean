module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sophie Grivaux, Étienne Matheron, Quentin Menet,
"Orthogonality of invariant measures for weighted shifts", arXiv:2312.13920 (v1),
https://arxiv.org/abs/2312.13920. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_13920.Kakutani
public import Papers.arxiv_2312_13920.ProductMeasures

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import Mathlib.Analysis.PSeries
import Papers.arxiv_2312_13920.Existence
import Papers.arxiv_2312_13920.PeriodicPoints
import Papers.arxiv_2312_13920.Symmetry

/-!
# Invariant Gaussian Product Measures and Unitary Symmetrization for Weighted Shifts

This module formalizes Section 5.3 (`Gaussian product measures`), the Section 3 equal-modulus
scalar-multiple Gaussian remark, and the full Section 6.1 unitary symmetrization corollary and
unitary-similarity non-orthogonality deduction of Grivaux, Matheron, and Menet
(`arXiv:2312.13920v1`) under standard Lean axioms.

## Main declarations

- `shiftInvariantFactor_centeredIsoGaussian`, `shiftInvariantProduct_centeredIsoGaussian`,
  `isGaussianProductMeasureOnSeq_shiftInvariantProduct`,
  `eq_shiftInvariantProduct_of_isGaussianProductMeasureOnSeq`,
  `gaussianProductSeq_lpSet_eq_one_of_summable`, `shiftInvariantGaussianLp`,
  `exists_invariant_isGaussianProductMeasureOnLp_iff`,
  `isOpenPosMeasure_and_ergodic_of_isGaussianProductMeasureOnLp`: structure, $\ell_p$-concentration,
  existence characterization, full support, and ergodicity of shift-invariant Gaussian product
  measures.
- `absolutelyContinuous_centeredIsoGaussian`, `hellingerAffinity_centeredIsoGaussian`,
  `hellingerAffinity_centeredIsoGaussian_eq_ratio`: mutual absolute continuity and closed-form
  Hellinger affinity of centered isotropic Gaussian measures on `RCLike` scalar fields (`calcul`).
- `shiftInvariantProduct_centeredIsoGaussian_dichotomy_and_equiv`,
  `gaussianProductSeq_dichotomy_and_equiv_iff`, `gaussianProductSeq_equiv_iff_unshifted`,
  `IsWeightSeq.gaussianProductSeq_dichotomy_and_equiv_iff`,
  `gaussianProductLp_dichotomy_and_equiv_iff`: Kakutani dichotomy and weight-ratio summability
  criterion (`gauss` / `gaussequ`) on $\mathbb{K}^{\mathbb{N}}$ and
  $\ell_p(\mathbb{N}, \mathbb{K})$.
- `exists_pos_summable_of_not_mutuallySingular_gaussianProductLp`,
  `exists_pos_summable_of_equiv_gaussianProductLp`,
  `exists_equiv_invariant_gaussianProductLp_iff`: unconditional forward extraction and full
  equivalence criterion for equivalent invariant Gaussian product measures on $\ell_p$ (`gauss'`).
- `exists_equiv_ergodic_gaussianProductLp_smul_weightedShiftCLM`,
  `exists_equiv_ergodic_gaussianProductLp_smul_of_summable`: equivalent full-support ergodic
  invariant Gaussian product measures for equal-modulus scalar multiples $a B_{\pmb w}$ and
  $b B_{\pmb w}$.
- `exists_gaussianProductLp_common_positiveDensity_returnSet`,
  `exists_common_frequentlyHypercyclicVector_of_summable_sq`: simultaneous positive-density visit
  times (`debile`) and common frequently hypercyclic vectors (`same`) for countable families of
  weighted shifts.
- `exampleNoPerV`, `exampleNoPerEps`, `isWeightSeq_const_two`, `isWeightSeq_exampleNoPerV`,
  `weightProd_exampleNoPerV`, `not_exists_common_periodicPoint_exampleNoPer`,
  `exists_equiv_gaussianProductLp_and_not_orthogonal_exampleNoPer`, `exampleNoPer_concrete`:
  explicit non-orthogonal weighted shifts sharing no non-zero periodic point yet admitting
  equivalent invariant Gaussian product measures, with unconditional concrete instantiation.
- `exists_isOpenPosMeasure_invariant_norm_eq_of_isNonTrivialInvariantProbMeasure`,
  `not_areOrthogonalOps_of_norm_eq_of_isNonTrivialInvariantProbMeasure`,
  `not_areOrthogonalOps_of_isometric_conj_of_or`,
  `not_areOrthogonalOps_of_isometric_conj_weightedShiftCLM`: full torus-symmetrization corollary
  (`unitary`) and non-orthogonality of unitarily/isometrically similar weighted shifts admitting
  non-trivial invariant probability measures.

## Source correspondence

Corresponds to `Orthogonal-Shifts-Grivaux-Matheron-Menet.tex`
(`arXiv:2312.13920v1`):

- Section 5.3 existence, $\ell_p$-support, and ergodicity (lines 765–767):
  `shiftInvariantFactor_centeredIsoGaussian`, `gaussianProductSeq_lpSet_eq_one_of_summable`,
  `exists_invariant_isGaussianProductMeasureOnLp_iff`,
  `isOpenPosMeasure_and_ergodic_of_isGaussianProductMeasureOnLp`.
- Section 5.3, `\label{calcul}` (lines 839–846): `hellingerAffinity_centeredIsoGaussian`,
  `hellingerAffinity_centeredIsoGaussian_eq_ratio`.
- Section 5.3, `\label{gauss}` and `\label{gaussequ}` (lines 776–779, 825–865):
  `gaussianProductSeq_dichotomy_and_equiv_iff`, `gaussianProductSeq_equiv_iff_unshifted`,
  `gaussianProductLp_dichotomy_and_equiv_iff`.
- Section 5.3, `\label{gauss'}` (lines 782–787):
  `exists_pos_summable_of_not_mutuallySingular_gaussianProductLp`,
  `exists_pos_summable_of_equiv_gaussianProductLp`,
  `exists_equiv_invariant_gaussianProductLp_iff`.
- Section 3 scalar-multiple Gaussian remark (lines 473–474):
  `exists_equiv_ergodic_gaussianProductLp_smul_weightedShiftCLM`.
- Section 5.3, `\label{debile}` and `\label{same}` first part (lines 790–796):
  `exists_gaussianProductLp_common_positiveDensity_returnSet`,
  `exists_common_frequentlyHypercyclicVector_of_summable_sq`.
- Section 5.3 no-periodic-point example (lines 803–810): `exampleNoPerV`, `exampleNoPerEps`,
  `not_exists_common_periodicPoint_exampleNoPer`,
  `exists_equiv_gaussianProductLp_and_not_orthogonal_exampleNoPer`, `exampleNoPer_concrete`.
- Section 6.1, `\label{unitary}` (lines 1290–1294) and Section 7 unitary-similarity consequence
  (line 1565): `exists_isOpenPosMeasure_invariant_norm_eq_of_isNonTrivialInvariantProbMeasure`,
  `not_areOrthogonalOps_of_isometric_conj_weightedShiftCLM`.
-/

public section
noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13920

/-! ### 1. Shift-Invariant Gaussian Product Measures, $\ell_p$-Support, and Ergodicity -/

section GaussianShiftStructure

variable {𝕜 : Type*} [RCLike 𝕜]

/-- For nonzero weights $w_k \ne 0$ and $\sigma > 0$, the $n$-th rescaled marginal
`shiftInvariantFactor w (centeredIsoGaussian 𝕜 σ) n` is the centered isotropic Gaussian with
standard deviation $\sigma / \|w_0 \cdots w_{n-1}\|$. -/
theorem shiftInvariantFactor_centeredIsoGaussian {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0) {σ : ℝ}
    (hσ : 0 < σ) (n : ℕ) :
    shiftInvariantFactor w (centeredIsoGaussian 𝕜 σ) n =
      centeredIsoGaussian 𝕜 (σ / ‖weightProd w n‖) := by
  have hwp : weightProd w n ≠ 0 := weightProd_ne_zero fun k _ ↦ hw k
  have hsmul : (fun t : 𝕜 ↦ (weightProd w n)⁻¹ * t) = ((weightProd w n)⁻¹ • ·) := rfl
  rw [shiftInvariantFactor_def, hsmul, centeredIsoGaussian_map_smul hσ (inv_ne_zero hwp),
    norm_inv, inv_mul_eq_div]

/-- For nonzero weights $w_k \ne 0$ and $\sigma > 0$, `shiftInvariantProduct w` applied to
`centeredIsoGaussian 𝕜 σ` is the infinite product of
$\mathcal{N}(0, (\sigma / \|w_0 \cdots w_{n-1}\|)^2 I_{\mathbb{K}})$. -/
theorem shiftInvariantProduct_centeredIsoGaussian {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0) {σ : ℝ}
    (hσ : 0 < σ) :
    shiftInvariantProduct w (centeredIsoGaussian 𝕜 σ) =
      Measure.infinitePi (fun n ↦ centeredIsoGaussian 𝕜 (σ / ‖weightProd w n‖)) := by
  rw [shiftInvariantProduct_def]
  exact congrArg Measure.infinitePi
    (funext fun n ↦ shiftInvariantFactor_centeredIsoGaussian hw hσ n)

/-- For nonzero weights $w_k \ne 0$ and $\sigma > 0$,
`shiftInvariantProduct w (centeredIsoGaussian 𝕜 σ)` is a Gaussian product measure on
$\mathbb{K}^{\mathbb{N}}$. -/
theorem isGaussianProductMeasureOnSeq_shiftInvariantProduct {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    {σ : ℝ} (hσ : 0 < σ) :
    IsGaussianProductMeasureOnSeq (shiftInvariantProduct w (centeredIsoGaussian 𝕜 σ)) :=
  isGaussianProductMeasureOnSeq_iff.mpr
    ⟨fun n ↦ σ / ‖weightProd w n‖,
      fun _ ↦ div_pos hσ (norm_pos_iff.mpr (weightProd_ne_zero fun k _ ↦ hw k)),
      shiftInvariantProduct_centeredIsoGaussian hw hσ⟩

/-- Any `weightedShiftSeq w`-invariant Gaussian product measure $\mu$ on $\mathbb{K}^{\mathbb{N}}$
($w_n \ne 0$) is uniquely determined by its zeroth coordinate marginal $\mu_0$. -/
theorem eq_shiftInvariantProduct_of_map_zero_eq {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    {μ : Measure (ℕ → 𝕜)} (hμ : IsGaussianProductMeasureOnSeq μ)
    (hmp : MeasurePreserving (weightedShiftSeq w) μ μ)
    {μ₀ : Measure 𝕜} (hμ₀ : μ.map (fun x ↦ x 0) = μ₀) :
    μ = shiftInvariantProduct w μ₀ := by
  obtain ⟨σseq, _, rfl⟩ := isGaussianProductMeasureOnSeq_iff.mp hμ
  rw [Measure.infinitePi_map_eval] at hμ₀; subst hμ₀
  exact (measurePreserving_weightedShiftSeq_infinitePi_iff_eq_shiftInvariantProduct hw).mp hmp

/-- Any `weightedShiftSeq w`-invariant Gaussian product measure $\mu$ on $\mathbb{K}^{\mathbb{N}}$
($w_n \ne 0$) has the form `shiftInvariantProduct w (centeredIsoGaussian 𝕜 σ)` for some $\sigma > 0$
with zeroth marginal `centeredIsoGaussian 𝕜 σ`. -/
theorem eq_shiftInvariantProduct_of_isGaussianProductMeasureOnSeq {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    {μ : Measure (ℕ → 𝕜)} (hμ : IsGaussianProductMeasureOnSeq μ)
    (hmp : MeasurePreserving (weightedShiftSeq w) μ μ) :
    ∃ σ > 0, μ.map (fun x ↦ x 0) = centeredIsoGaussian 𝕜 σ ∧
      μ = shiftInvariantProduct w (centeredIsoGaussian 𝕜 σ) := by
  obtain ⟨σseq, hσseq, rfl⟩ := isGaussianProductMeasureOnSeq_iff.mp hμ
  exact ⟨σseq 0, hσseq 0, Measure.infinitePi_map_eval _ 0,
    (measurePreserving_weightedShiftSeq_infinitePi_iff_eq_shiftInvariantProduct hw).mp hmp⟩

end GaussianShiftStructure

section GaussianShiftLp

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Whenever $1 \le p < \infty$, all $w_n$ are nonzero, and
$\sum_{n=0}^\infty \|w_0 \cdots w_{n-1}\|^{-p} < \infty$, every `weightedShiftSeq w`-invariant
Gaussian product measure $\mu$ on $\mathbb{K}^{\mathbb{N}}$ satisfies $\mu(\ell_p) = 1$. -/
theorem gaussianProductSeq_lpSet_eq_one_of_summable (hp_top : p ≠ ∞) {w : ℕ → 𝕜}
    (hw : ∀ n, w n ≠ 0) (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal))
    {μ : Measure (ℕ → 𝕜)} (hμ : IsGaussianProductMeasureOnSeq μ)
    (hmp : MeasurePreserving (weightedShiftSeq w) μ μ) :
    μ (lpSet 𝕜 p) = 1 := by
  obtain ⟨σ, hσ, rfl⟩ := isGaussianProductMeasureOnSeq_iff.mp hμ
  exact infinitePi_lpSet_eq_one_of_integrable hp_top hw hsum hmp
    (integrable_norm_rpow_centeredIsoGaussian (hσ 0) ENNReal.toReal_nonneg)

/-- Specialization of `gaussianProductSeq_lpSet_eq_one_of_summable` to a weight sequence
`IsWeightSeq w`. -/
theorem IsWeightSeq.gaussianProductSeq_lpSet_eq_one (hp_top : p ≠ ∞) {w : ℕ → 𝕜}
    (hw : IsWeightSeq w) (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal))
    {μ : Measure (ℕ → 𝕜)} (hμ : IsGaussianProductMeasureOnSeq μ)
    (hmp : MeasurePreserving (weightedShiftSeq w) μ μ) :
    μ (lpSet 𝕜 p) = 1 :=
  gaussianProductSeq_lpSet_eq_one_of_summable hp_top hw.ne_zero hsum hμ hmp

/-- Pullback to $\ell_p(\mathbb{N}, \mathbb{K})$ of the shift-invariant Gaussian product measure
`shiftInvariantProduct w (centeredIsoGaussian 𝕜 σ)`. -/
def shiftInvariantGaussianLp (w : ℕ → 𝕜) (σ : ℝ) : Measure (lp (fun _ : ℕ ↦ 𝕜) p) :=
  (shiftInvariantProduct w (centeredIsoGaussian 𝕜 σ)).comap
    (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜))

lemma shiftInvariantGaussianLp_def (w : ℕ → 𝕜) (σ : ℝ) :
    shiftInvariantGaussianLp (p := p) w σ =
      (shiftInvariantProduct w (centeredIsoGaussian 𝕜 σ)).comap
        (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) := by rfl

private lemma map_lpCoe_of_lpSet_eq_one (hp_top : p ≠ ∞) {μ : Measure (ℕ → 𝕜)}
    [IsProbabilityMeasure μ] (hlp : μ (lpSet 𝕜 p) = 1) :
    (μ.comap (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜))).map
      (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) = μ := by
  have hemb := measurableEmbedding_lpCoe (𝕜 := 𝕜) (p := p) hp_top
  rw [hemb.map_comap, range_lpCoe]
  have hcompl : μ (lpSet 𝕜 p)ᶜ = 0 := by
    rw [measure_compl (measurableSet_lpSet hp_top) (measure_ne_top _ _), measure_univ, hlp,
      tsub_self]
  exact Measure.restrict_eq_self_of_ae_mem hcompl

/-- Under $\sum_{n=0}^\infty \|w_0 \cdots w_{n-1}\|^{-p} < \infty$ ($1 \le p < \infty$) and
$\sigma > 0$, `shiftInvariantGaussianLp w σ` is a `weightedShiftCLM w hw`-invariant Gaussian
product measure on $\ell_p(\mathbb{N}, \mathbb{K})$ with zeroth coordinate marginal
`centeredIsoGaussian 𝕜 σ`. -/
theorem isGaussianProduct_and_invariant_shiftInvariantGaussianLp (hp_top : p ≠ ∞) {w : ℕ → 𝕜}
    (hw : IsWeightSeq w) (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal))
    {σ : ℝ} (hσ : 0 < σ) :
    IsGaussianProductMeasureOnLp (shiftInvariantGaussianLp (p := p) w σ) ∧
      IsInvariantProbMeasure (weightedShiftCLM (p := p) w hw)
        (shiftInvariantGaussianLp (p := p) w σ) ∧
      (shiftInvariantGaussianLp (p := p) w σ).map
        (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) =
        shiftInvariantProduct w (centeredIsoGaussian 𝕜 σ) ∧
      (shiftInvariantGaussianLp (p := p) w σ).map (coordCLM 0) = centeredIsoGaussian 𝕜 σ := by
  have hlp : shiftInvariantProduct w (centeredIsoGaussian 𝕜 σ) (lpSet 𝕜 p) = 1 :=
    shiftInvariantProduct_lpSet_eq_one_of_integrable hp_top hw.ne_zero hsum
      (integrable_norm_rpow_centeredIsoGaussian hσ ENNReal.toReal_nonneg)
  have hmap : (shiftInvariantGaussianLp (p := p) w σ).map
      (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) =
      shiftInvariantProduct w (centeredIsoGaussian 𝕜 σ) := by
    rw [shiftInvariantGaussianLp_def]; exact map_lpCoe_of_lpSet_eq_one hp_top hlp
  have hgauss : IsGaussianProductMeasureOnLp (shiftInvariantGaussianLp (p := p) w σ) := by
    rw [isGaussianProductMeasureOnLp_iff_map hp_top, hmap]
    exact isGaussianProductMeasureOnSeq_shiftInvariantProduct hw.ne_zero hσ
  have hinv : IsInvariantProbMeasure (weightedShiftCLM (p := p) w hw)
      (shiftInvariantGaussianLp (p := p) w σ) :=
    (isInvariantProbMeasure_weightedShiftCLM_iff_of_comap hp_top hw hlp
      (shiftInvariantGaussianLp_def w σ)).mpr
      (isInvariantProbMeasure_weightedShiftSeq_shiftInvariantProduct hw.ne_zero _)
  have hcoord : (shiftInvariantGaussianLp (p := p) w σ).map (coordCLM 0) =
      centeredIsoGaussian 𝕜 σ := by
    have hcomp : (coordCLM 0 : lp (fun _ : ℕ ↦ 𝕜) p → 𝕜) =
        (fun y : ℕ → 𝕜 ↦ y 0) ∘ (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply 0)
      (measurableEmbedding_lpCoe hp_top).measurable, hmap, shiftInvariantProduct_def,
      Measure.infinitePi_map_eval, shiftInvariantFactor_zero]
  exact ⟨hgauss, hinv, hmap, hcoord⟩

/-- For $1 \le p < \infty$, `weightedShiftCLM w hw` admits an invariant Gaussian product measure on
$\ell_p(\mathbb{N}, \mathbb{K})$ if and only if
$\sum_{n=0}^\infty \|w_0 \cdots w_{n-1}\|^{-p} < \infty$. -/
theorem exists_invariant_isGaussianProductMeasureOnLp_iff (hp_top : p ≠ ∞) {w : ℕ → 𝕜}
    (hw : IsWeightSeq w) :
    (∃ m : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
      IsGaussianProductMeasureOnLp m ∧
        IsInvariantProbMeasure (weightedShiftCLM (p := p) w hw) m) ↔
      Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal) := by
  refine ⟨fun ⟨m, hm_gauss, hm_inv⟩ ↦
    (exists_invariantProbMeasure_zero_eq_zero_weightedShiftCLM_iff hw hp_top).mp
      ⟨m, hm_inv, hm_gauss.measure_zero_eq_zero hp_top⟩, fun hsum ↦ ?_⟩
  obtain ⟨hg, hi, _, _⟩ :=
    isGaussianProduct_and_invariant_shiftInvariantGaussianLp hp_top hw hsum zero_lt_one
  exact ⟨shiftInvariantGaussianLp (p := p) w 1, hg, hi⟩

/-- Every `weightedShiftCLM w hw`-invariant Gaussian product measure on
$\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$) has full topological support and is
ergodic. -/
theorem isOpenPosMeasure_and_ergodic_of_isGaussianProductMeasureOnLp (hp_top : p ≠ ∞)
    {w : ℕ → 𝕜} (hw : IsWeightSeq w) {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hm : IsGaussianProductMeasureOnLp m)
    (hinv : IsInvariantProbMeasure (weightedShiftCLM (p := p) w hw) m) :
    m.IsOpenPosMeasure ∧ Ergodic (weightedShiftCLM (p := p) w hw) m := by
  obtain ⟨σ, hσ, hlp, hm_eq⟩ := isGaussianProductMeasureOnLp_iff.mp hm
  have : (centeredIsoGaussian 𝕜 (σ 0)).IsOpenPosMeasure :=
    isOpenPosMeasure_centeredIsoGaussian (hσ 0)
  exact isOpenPosMeasure_and_ergodic_weightedShiftCLM_of_infinitePi hp_top hw hlp hm_eq hinv

end GaussianShiftLp

/-! ### 2. Hellinger Affinity of Centered Isotropic Gaussians (`calcul`) -/

section GaussianHellinger

private def isoGaussRealDens (𝕜 : Type*) [RCLike 𝕜] (σ : ℝ) (t : 𝕜) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ 𝕜 : ℝ) / 2) * Real.exp (-‖t‖ ^ 2 / (2 * σ ^ 2))

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma centeredIsoGaussianPDF_eq_ofReal (σ : ℝ) (t : 𝕜) :
    centeredIsoGaussianPDF 𝕜 σ t = ENNReal.ofReal (isoGaussRealDens 𝕜 σ t) := rfl

private lemma isoGaussRealDens_nonneg (σ : ℝ) (t : 𝕜) : 0 ≤ isoGaussRealDens 𝕜 σ t := by
  unfold isoGaussRealDens; positivity

private lemma measurable_isoGaussRealDens (σ : ℝ) : Measurable (isoGaussRealDens 𝕜 σ) := by
  unfold isoGaussRealDens; fun_prop

private lemma measurable_centeredIsoGaussianPDF' (σ : ℝ) :
    Measurable (centeredIsoGaussianPDF 𝕜 σ) := by
  have heq : centeredIsoGaussianPDF 𝕜 σ = fun t ↦ ENNReal.ofReal (isoGaussRealDens 𝕜 σ t) :=
    funext (centeredIsoGaussianPDF_eq_ofReal σ)
  rw [heq]; exact (measurable_isoGaussRealDens σ).ennreal_ofReal

private lemma centeredIsoGaussian_ac_volume {σ : ℝ} (hσ : 0 < σ) :
    centeredIsoGaussian 𝕜 σ ≪ (volume : Measure 𝕜) := by
  rw [centeredIsoGaussian_of_pos hσ]; exact withDensity_absolutelyContinuous _ _

private lemma volume_ac_centeredIsoGaussian {σ : ℝ} (hσ : 0 < σ) :
    (volume : Measure 𝕜) ≪ centeredIsoGaussian 𝕜 σ := by
  rw [centeredIsoGaussian_of_pos hσ]
  exact withDensity_absolutelyContinuous' (measurable_centeredIsoGaussianPDF' σ).aemeasurable
    (ae_of_all _ fun t ↦ by
      rw [centeredIsoGaussianPDF_eq_ofReal]
      exact (ENNReal.ofReal_pos.mpr (by unfold isoGaussRealDens; positivity)).ne')

/-- Any two centered isotropic Gaussian measures on $\mathbb{K}$ with strictly positive standard
deviations $\sigma, \sigma' > 0$ are mutually absolutely continuous. -/
theorem absolutelyContinuous_centeredIsoGaussian {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') :
    centeredIsoGaussian 𝕜 σ ≪ centeredIsoGaussian 𝕜 σ' :=
  (centeredIsoGaussian_ac_volume hσ).trans (volume_ac_centeredIsoGaussian hσ')

private lemma integral_isoGaussRealDens_eq_one {τ : ℝ} (hτ : 0 < τ) :
    ∫ t : 𝕜, isoGaussRealDens 𝕜 τ t ∂(volume : Measure 𝕜) = 1 := by
  have huniv : centeredIsoGaussian 𝕜 τ Set.univ = 1 := measure_univ
  rw [centeredIsoGaussian_of_pos hτ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at huniv
  have hl : (∫⁻ t : 𝕜, ENNReal.ofReal (isoGaussRealDens 𝕜 τ t) ∂(volume : Measure 𝕜)) = 1 := by
    simpa only [centeredIsoGaussianPDF_eq_ofReal] using huniv
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (isoGaussRealDens_nonneg τ))
    (measurable_isoGaussRealDens τ).aestronglyMeasurable, hl, ENNReal.toReal_one]

private lemma sqrt_mul_isoGaussRealDens_eq {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') (t : 𝕜) :
    let d : ℝ := (Module.finrank ℝ 𝕜 : ℝ)
    let τ : ℝ := Real.sqrt (2 * σ ^ 2 * σ' ^ 2 / (σ ^ 2 + σ' ^ 2))
    Real.sqrt (isoGaussRealDens 𝕜 σ t * isoGaussRealDens 𝕜 σ' t) =
      (2 * σ * σ' / (σ ^ 2 + σ' ^ 2)) ^ (d / 2) * isoGaussRealDens 𝕜 τ t := by
  intro d τ
  have hτ2 : τ ^ 2 = 2 * σ ^ 2 * σ' ^ 2 / (σ ^ 2 + σ' ^ 2) := Real.sq_sqrt (by positivity)
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by positivity)
  have hc_pos : 0 < 2 * σ * σ' / (σ ^ 2 + σ' ^ 2) := by positivity
  have hrhs_nn : 0 ≤ (2 * σ * σ' / (σ ^ 2 + σ' ^ 2)) ^ (d / 2) * isoGaussRealDens 𝕜 τ t :=
    mul_nonneg (by positivity) (isoGaussRealDens_nonneg τ t)
  rw [Real.sqrt_eq_iff_eq_sq (mul_nonneg (isoGaussRealDens_nonneg σ t)
    (isoGaussRealDens_nonneg σ' t)) hrhs_nn]
  unfold isoGaussRealDens
  change (2 * Real.pi * σ ^ 2) ^ (-d / 2) * Real.exp (-‖t‖ ^ 2 / (2 * σ ^ 2)) *
      ((2 * Real.pi * σ' ^ 2) ^ (-d / 2) * Real.exp (-‖t‖ ^ 2 / (2 * σ' ^ 2))) =
    ((2 * σ * σ' / (σ ^ 2 + σ' ^ 2)) ^ (d / 2) *
      ((2 * Real.pi * τ ^ 2) ^ (-d / 2) * Real.exp (-‖t‖ ^ 2 / (2 * τ ^ 2)))) ^ 2
  have hexp : Real.exp (-‖t‖ ^ 2 / (2 * σ ^ 2)) * Real.exp (-‖t‖ ^ 2 / (2 * σ' ^ 2)) =
      (Real.exp (-‖t‖ ^ 2 / (2 * τ ^ 2))) ^ 2 := by
    rw [← Real.exp_add, sq (Real.exp _), ← Real.exp_add]
    congr 1; rw [hτ2]; field_simp; ring
  have hpre : (2 * Real.pi * σ ^ 2) ^ (-d / 2) * (2 * Real.pi * σ' ^ 2) ^ (-d / 2) =
      ((2 * σ * σ' / (σ ^ 2 + σ' ^ 2)) ^ (d / 2) * (2 * Real.pi * τ ^ 2) ^ (-d / 2)) ^ 2 := by
    have hA : 0 < 2 * Real.pi * σ ^ 2 := by positivity
    have hB : 0 < 2 * Real.pi * σ' ^ 2 := by positivity
    have hC : 0 < 2 * Real.pi * τ ^ 2 := by positivity
    have hneg_eq : -d / 2 = -(d / 2) := by ring
    rw [hneg_eq, Real.rpow_neg hC.le, ← Real.inv_rpow hC.le,
      ← Real.mul_rpow hc_pos.le (by positivity), ← Real.mul_rpow hA.le hB.le]
    have hbase_rhs : 2 * σ * σ' / (σ ^ 2 + σ' ^ 2) * (2 * Real.pi * τ ^ 2)⁻¹ =
        (2 * Real.pi * σ * σ')⁻¹ := by rw [hτ2]; field_simp
    have hbase_lhs : 2 * Real.pi * σ ^ 2 * (2 * Real.pi * σ' ^ 2) =
        (2 * Real.pi * σ * σ') ^ 2 := by ring
    have hpi_pos : 0 < 2 * Real.pi * σ * σ' := by positivity
    rw [hbase_rhs, hbase_lhs, Real.inv_rpow hpi_pos.le, inv_pow, ← Real.rpow_natCast _ 2,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hpi_pos.le, ← Real.rpow_mul hpi_pos.le,
      ← Real.rpow_neg hpi_pos.le]
    congr 1; push_cast; ring
  calc (2 * Real.pi * σ ^ 2) ^ (-d / 2) * Real.exp (-‖t‖ ^ 2 / (2 * σ ^ 2)) *
        ((2 * Real.pi * σ' ^ 2) ^ (-d / 2) * Real.exp (-‖t‖ ^ 2 / (2 * σ' ^ 2)))
      = ((2 * Real.pi * σ ^ 2) ^ (-d / 2) * (2 * Real.pi * σ' ^ 2) ^ (-d / 2)) *
          (Real.exp (-‖t‖ ^ 2 / (2 * σ ^ 2)) * Real.exp (-‖t‖ ^ 2 / (2 * σ' ^ 2))) := by ring
    _ = ((2 * σ * σ' / (σ ^ 2 + σ' ^ 2)) ^ (d / 2) * (2 * Real.pi * τ ^ 2) ^ (-d / 2)) ^ 2 *
          (Real.exp (-‖t‖ ^ 2 / (2 * τ ^ 2))) ^ 2 := by rw [hpre, hexp]
    _ = ((2 * σ * σ' / (σ ^ 2 + σ' ^ 2)) ^ (d / 2) *
          ((2 * Real.pi * τ ^ 2) ^ (-d / 2) * Real.exp (-‖t‖ ^ 2 / (2 * τ ^ 2)))) ^ 2 := by ring

/-- **Fact `calcul`**: for $\sigma, \sigma' > 0$, the Hellinger affinity between
$\mathcal{N}(0, \sigma^2 I_{\mathbb{K}})$ and $\mathcal{N}(0, \sigma'^2 I_{\mathbb{K}})$ on
$\mathbb{K}$ equals $\left(\frac{2\sigma\sigma'}{\sigma^2 + \sigma'^2}\right)^{d/2}$, where
$d = \dim_{\mathbb{R}} \mathbb{K}$. -/
theorem hellingerAffinity_centeredIsoGaussian {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') :
    hellingerAffinity (centeredIsoGaussian 𝕜 σ) (centeredIsoGaussian 𝕜 σ') =
      (2 * σ * σ' / (σ ^ 2 + σ' ^ 2)) ^ ((Module.finrank ℝ 𝕜 : ℝ) / 2) := by
  let ξ : Measure 𝕜 := volume
  rw [hellingerAffinity_eq_integral_of_ac (ξ := ξ)
    (centeredIsoGaussian_ac_volume hσ) (centeredIsoGaussian_ac_volume hσ')]
  have hrn {s : ℝ} (hs : 0 < s) : ∀ᵐ t ∂ξ, ((centeredIsoGaussian 𝕜 s).rnDeriv ξ t).toReal =
      isoGaussRealDens 𝕜 s t := by
    rw [centeredIsoGaussian_of_pos hs]
    filter_upwards [Measure.rnDeriv_withDensity ξ (measurable_centeredIsoGaussianPDF' s)] with t ht
    rw [ht, centeredIsoGaussianPDF_eq_ofReal, ENNReal.toReal_ofReal (isoGaussRealDens_nonneg s t)]
  let τ : ℝ := Real.sqrt (2 * σ ^ 2 * σ' ^ 2 / (σ ^ 2 + σ' ^ 2))
  have hτ : 0 < τ := Real.sqrt_pos.mpr (by positivity)
  have hae : ∀ᵐ t ∂ξ,
      Real.sqrt (((centeredIsoGaussian 𝕜 σ).rnDeriv ξ t).toReal *
        ((centeredIsoGaussian 𝕜 σ').rnDeriv ξ t).toReal) =
      (2 * σ * σ' / (σ ^ 2 + σ' ^ 2)) ^ ((Module.finrank ℝ 𝕜 : ℝ) / 2) *
        isoGaussRealDens 𝕜 τ t := by
    filter_upwards [hrn hσ, hrn hσ'] with t h₁ h₂
    rw [h₁, h₂]; exact sqrt_mul_isoGaussRealDens_eq hσ hσ' t
  rw [integral_congr_ae hae, integral_const_mul, integral_isoGaussRealDens_eq_one (𝕜 := 𝕜) hτ,
    mul_one]

/-- Ratio form of Fact `calcul`: for $\sigma, \sigma' > 0$,
$H(\mathcal{N}(0, \sigma^2 I_{\mathbb{K}}), \mathcal{N}(0, \sigma'^2 I_{\mathbb{K}})) =
\left(\frac{2(\sigma'/\sigma)}{1 + (\sigma'/\sigma)^2}\right)^{d/2}$. -/
theorem hellingerAffinity_centeredIsoGaussian_eq_ratio {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') :
    hellingerAffinity (centeredIsoGaussian 𝕜 σ) (centeredIsoGaussian 𝕜 σ') =
      (2 * (σ' / σ) / (1 + (σ' / σ) ^ 2)) ^ ((Module.finrank ℝ 𝕜 : ℝ) / 2) := by
  rw [hellingerAffinity_centeredIsoGaussian hσ hσ']
  congr 1; field_simp

end GaussianHellinger

/-! ### 3. Dichotomy and Equivalence of Invariant Gaussian Product Measures (`gauss` & `gauss'`) -/

section GaussianEquivalence

private lemma finrank_real_rclike_eq_one_or_two (𝕜 : Type*) [RCLike 𝕜] :
    Module.finrank ℝ 𝕜 = 1 ∨ Module.finrank ℝ 𝕜 = 2 := by
  have hpos : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
  have hle : Module.finrank ℝ 𝕜 ≤ 2 := RCLike.finrank_le_two 𝕜
  omega

private lemma summable_one_sub_psi_rpow_iff (𝕜 : Type*) [RCLike 𝕜] {lam : ℕ → ℝ}
    (hlam : ∀ n, 0 < lam n) :
    Summable (fun n : ℕ ↦
      1 - (2 * lam n / (1 + lam n ^ 2)) ^ ((Module.finrank ℝ 𝕜 : ℝ) / 2)) ↔
      Summable (fun n : ℕ ↦ (1 - lam n) ^ 2) := by
  let ψ : ℕ → ℝ := fun n ↦ 2 * lam n / (1 + lam n ^ 2)
  have hψ_pos : ∀ n, 0 < ψ n := fun n ↦ by
    dsimp only [ψ]; have := hlam n; positivity
  have hψ_sub : ∀ n, 1 - ψ n = (1 - lam n) ^ 2 / (1 + lam n ^ 2) := fun n ↦ by
    dsimp only [ψ]; field_simp; ring
  have hψ_le_one : ∀ n, ψ n ≤ 1 := fun n ↦ by
    have hnn : 0 ≤ 1 - ψ n := by rw [hψ_sub n]; positivity
    linarith
  have hstep_d : Summable (fun n : ℕ ↦ 1 - (ψ n) ^ ((Module.finrank ℝ 𝕜 : ℝ) / 2)) ↔
      Summable (fun n : ℕ ↦ 1 - ψ n) := by
    rcases finrank_real_rclike_eq_one_or_two 𝕜 with hd1 | hd2
    · rw [hd1, Nat.cast_one]
      have hsqrt_eq : ∀ n, (ψ n) ^ ((1 : ℝ) / 2) = Real.sqrt (ψ n) :=
        fun n ↦ (Real.sqrt_eq_rpow (ψ n)).symm
      simp_rw [hsqrt_eq]
      have hident : ∀ n, (1 - Real.sqrt (ψ n)) * (1 + Real.sqrt (ψ n)) = 1 - ψ n := fun n ↦ by
        nlinarith [Real.sq_sqrt (hψ_pos n).le]
      refine ⟨fun hsum ↦ Summable.of_nonneg_of_le (fun n ↦ sub_nonneg.mpr (hψ_le_one n))
        (fun n ↦ ?_) (hsum.mul_left 2),
        fun hsum ↦ Summable.of_nonneg_of_le
          (fun n ↦ sub_nonneg.mpr (Real.sqrt_le_one.mpr (hψ_le_one n))) (fun n ↦ ?_) hsum⟩
      · have hsqrt_le : Real.sqrt (ψ n) ≤ 1 := Real.sqrt_le_one.mpr (hψ_le_one n)
        have hsqrt_nn : 0 ≤ 1 - Real.sqrt (ψ n) := sub_nonneg.mpr hsqrt_le
        linarith [hident n, mul_le_mul_of_nonneg_left (show 1 + Real.sqrt (ψ n) ≤ 2 by linarith)
          hsqrt_nn]
      · have hsqrt_nn : 0 ≤ Real.sqrt (ψ n) := Real.sqrt_nonneg _
        have h1_nn : 0 ≤ 1 - Real.sqrt (ψ n) :=
          sub_nonneg.mpr (Real.sqrt_le_one.mpr (hψ_le_one n))
        nlinarith [hident n]
    · rw [hd2]
      have hexp1 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
      simp_rw [hexp1, Real.rpow_one]
  rw [hstep_d]
  simp_rw [hψ_sub]
  constructor
  · intro hsum
    obtain ⟨N, hN⟩ := eventually_atTop.mp <|
      hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (((summable_nat_add_iff N).mpr hsum).mul_left 17)
    have hk := hN (k + N) (Nat.le_add_left N k)
    have hden_pos : 0 < 1 + lam (k + N) ^ 2 := by positivity
    have hlt_quad : 2 * (1 - lam (k + N)) ^ 2 < 1 + lam (k + N) ^ 2 := by
      linarith [(div_lt_div_iff₀ hden_pos zero_lt_two).mp hk]
    have hlam_lt : lam (k + N) < 4 := by nlinarith [hlam (k + N)]
    have hden_le : 1 + lam (k + N) ^ 2 ≤ 17 := by nlinarith [hlam (k + N)]
    have hq_nn : 0 ≤ (1 - lam (k + N)) ^ 2 / (1 + lam (k + N) ^ 2) := by positivity
    calc (1 - lam (k + N)) ^ 2
        = (1 + lam (k + N) ^ 2) * ((1 - lam (k + N)) ^ 2 / (1 + lam (k + N) ^ 2)) :=
          (mul_div_cancel₀ _ hden_pos.ne').symm
      _ ≤ 17 * ((1 - lam (k + N)) ^ 2 / (1 + lam (k + N) ^ 2)) :=
          mul_le_mul_of_nonneg_right hden_le hq_nn
  · intro hsum
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hsum
    exact div_le_self (sq_nonneg _) (by nlinarith [sq_nonneg (lam n)])

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Canonical `shiftInvariantProduct` form of Theorem `gauss`: for nonzero scalar sequences $u, v$
and $\sigma, \sigma' > 0$, `shiftInvariantProduct u (centeredIsoGaussian 𝕜 σ)` and
`shiftInvariantProduct v (centeredIsoGaussian 𝕜 σ')` are either mutually singular or mutually
absolutely continuous, and equivalence holds iff (`gaussequ`)
$\sum_{n=0}^\infty
  (1 - (\sigma' / \sigma) (\|u_1 \cdots u_{n+1}\| / \|v_1 \cdots v_{n+1}\|))^2 < \infty$. -/
theorem shiftInvariantProduct_centeredIsoGaussian_dichotomy_and_equiv {u v : ℕ → 𝕜}
    (hu : ∀ n, u n ≠ 0) (hv : ∀ n, v n ≠ 0) {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') :
    let μ_u := shiftInvariantProduct u (centeredIsoGaussian 𝕜 σ)
    let μ_v := shiftInvariantProduct v (centeredIsoGaussian 𝕜 σ')
    (μ_u ⟂ₘ μ_v ∨ (μ_u ≪ μ_v ∧ μ_v ≪ μ_u)) ∧
      ((μ_u ≪ μ_v ∧ μ_v ≪ μ_u) ↔
        Summable (fun n : ℕ ↦
          (1 - (σ' / σ) * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)) ^ 2)) := by
  dsimp only
  rw [shiftInvariantProduct_centeredIsoGaussian hu hσ,
    shiftInvariantProduct_centeredIsoGaussian hv hσ']
  let σu : ℕ → ℝ := fun n ↦ σ / ‖weightProd u n‖
  let σv : ℕ → ℝ := fun n ↦ σ' / ‖weightProd v n‖
  have hσu_pos : ∀ n, 0 < σu n := fun n ↦
    div_pos hσ (norm_pos_iff.mpr (weightProd_ne_zero fun k _ ↦ hu k))
  have hσv_pos : ∀ n, 0 < σv n := fun n ↦
    div_pos hσ' (norm_pos_iff.mpr (weightProd_ne_zero fun k _ ↦ hv k))
  have heq_fac : ∀ n,
      centeredIsoGaussian 𝕜 (σu n) ≪ centeredIsoGaussian 𝕜 (σv n) ∧
        centeredIsoGaussian 𝕜 (σv n) ≪ centeredIsoGaussian 𝕜 (σu n) :=
    fun n ↦ ⟨absolutelyContinuous_centeredIsoGaussian (hσu_pos n) (hσv_pos n),
      absolutelyContinuous_centeredIsoGaussian (hσv_pos n) (hσu_pos n)⟩
  obtain ⟨hdich, hequiv⟩ := kakutani_dichotomy
    (ν := fun n ↦ centeredIsoGaussian 𝕜 (σu n))
    (ν' := fun n ↦ centeredIsoGaussian 𝕜 (σv n)) heq_fac
  refine ⟨hdich, hequiv.trans ?_⟩
  rw [hellingerProd_pos_iff_summable_succ]
  let lam : ℕ → ℝ := fun n ↦ (σ' / σ) * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)
  have hlam_pos : ∀ n, 0 < lam n := fun n ↦ by
    dsimp only [lam]
    have hpu : 0 < ‖weightProd u (n + 1)‖ :=
      norm_pos_iff.mpr (weightProd_ne_zero fun k _ ↦ hu k)
    have hpv : 0 < ‖weightProd v (n + 1)‖ :=
      norm_pos_iff.mpr (weightProd_ne_zero fun k _ ↦ hv k)
    positivity
  have hratio : ∀ n, σv n / σu n = (σ' / σ) * (‖weightProd u n‖ / ‖weightProd v n‖) := fun n ↦ by
    dsimp only [σu, σv]
    have hpu : ‖weightProd u n‖ ≠ 0 := norm_ne_zero_iff.mpr (weightProd_ne_zero fun k _ ↦ hu k)
    have hpv : ‖weightProd v n‖ ≠ 0 := norm_ne_zero_iff.mpr (weightProd_ne_zero fun k _ ↦ hv k)
    field_simp [hσ.ne']
  have hall_pos : ∀ n,
      0 < hellingerAffinity (centeredIsoGaussian 𝕜 (σu n)) (centeredIsoGaussian 𝕜 (σv n)) :=
    fun n ↦ by
      rw [hellingerAffinity_centeredIsoGaussian (hσu_pos n) (hσv_pos n)]
      have := hσu_pos n; have := hσv_pos n; positivity
  have hcongr_sum : (fun n : ℕ ↦
      1 - hellingerAffinity (centeredIsoGaussian 𝕜 (σu (n + 1)))
        (centeredIsoGaussian 𝕜 (σv (n + 1)))) =
      fun n : ℕ ↦ 1 - (2 * lam n / (1 + lam n ^ 2)) ^ ((Module.finrank ℝ 𝕜 : ℝ) / 2) := by
    ext n
    rw [hellingerAffinity_centeredIsoGaussian_eq_ratio (hσu_pos (n + 1)) (hσv_pos (n + 1)),
      hratio (n + 1)]
  rw [and_iff_right hall_pos, hcongr_sum]
  exact summable_one_sub_psi_rpow_iff 𝕜 hlam_pos

/-- **Theorem `gauss`** on $\mathbb{K}^{\mathbb{N}}$ (for nonzero scalar sequences): let $\mu_u$
and $\mu_v$ be `weightedShiftSeq u`- and `weightedShiftSeq v`-invariant Gaussian product measures
with zeroth coordinate marginals $\mathcal{N}(0, \sigma^2 I_{\mathbb{K}})$ and
$\mathcal{N}(0, \sigma'^2 I_{\mathbb{K}})$ ($\sigma, \sigma' > 0$). Then $\mu_u$ and $\mu_v$ are
either mutually singular or mutually absolutely continuous, and equivalence holds iff (`gaussequ`)
$\sum_{n=0}^\infty
  (1 - (\sigma' / \sigma) (\|u_1 \cdots u_{n+1}\| / \|v_1 \cdots v_{n+1}\|))^2 < \infty$. -/
theorem gaussianProductSeq_dichotomy_and_equiv_iff {u v : ℕ → 𝕜}
    (hu : ∀ n, u n ≠ 0) (hv : ∀ n, v n ≠ 0) {μ_u μ_v : Measure (ℕ → 𝕜)}
    (hμ_u : IsGaussianProductMeasureOnSeq μ_u) (hμ_v : IsGaussianProductMeasureOnSeq μ_v)
    (hmp_u : MeasurePreserving (weightedShiftSeq u) μ_u μ_u)
    (hmp_v : MeasurePreserving (weightedShiftSeq v) μ_v μ_v)
    {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (h0_u : μ_u.map (fun x ↦ x 0) = centeredIsoGaussian 𝕜 σ)
    (h0_v : μ_v.map (fun x ↦ x 0) = centeredIsoGaussian 𝕜 σ') :
    (μ_u ⟂ₘ μ_v ∨ (μ_u ≪ μ_v ∧ μ_v ≪ μ_u)) ∧
      ((μ_u ≪ μ_v ∧ μ_v ≪ μ_u) ↔
        Summable (fun n : ℕ ↦
          (1 - (σ' / σ) * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)) ^ 2)) := by
  rw [eq_shiftInvariantProduct_of_map_zero_eq hu hμ_u hmp_u h0_u,
    eq_shiftInvariantProduct_of_map_zero_eq hv hμ_v hmp_v h0_v]
  exact shiftInvariantProduct_centeredIsoGaussian_dichotomy_and_equiv hu hv hσ hσ'

/-- Unshifted ($n \ge 0$) summability form of Theorem `gauss` on $\mathbb{K}^{\mathbb{N}}$ (since
the $n = 0$ term equals $(1 - \sigma'/\sigma)^2$). -/
theorem gaussianProductSeq_equiv_iff_unshifted {u v : ℕ → 𝕜}
    (hu : ∀ n, u n ≠ 0) (hv : ∀ n, v n ≠ 0) {μ_u μ_v : Measure (ℕ → 𝕜)}
    (hμ_u : IsGaussianProductMeasureOnSeq μ_u) (hμ_v : IsGaussianProductMeasureOnSeq μ_v)
    (hmp_u : MeasurePreserving (weightedShiftSeq u) μ_u μ_u)
    (hmp_v : MeasurePreserving (weightedShiftSeq v) μ_v μ_v)
    {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (h0_u : μ_u.map (fun x ↦ x 0) = centeredIsoGaussian 𝕜 σ)
    (h0_v : μ_v.map (fun x ↦ x 0) = centeredIsoGaussian 𝕜 σ') :
    (μ_u ≪ μ_v ∧ μ_v ≪ μ_u) ↔
      Summable (fun n : ℕ ↦ (1 - (σ' / σ) * (‖weightProd u n‖ / ‖weightProd v n‖)) ^ 2) := by
  rw [(gaussianProductSeq_dichotomy_and_equiv_iff hu hv hμ_u hμ_v hmp_u hmp_v hσ hσ' h0_u h0_v).2,
    ← summable_nat_add_iff (f := fun n : ℕ ↦
      (1 - (σ' / σ) * (‖weightProd u n‖ / ‖weightProd v n‖)) ^ 2) 1]

/-- Specialization of `gaussianProductSeq_dichotomy_and_equiv_iff` to weight sequences
`IsWeightSeq u` and `IsWeightSeq v` (`gauss`). -/
theorem IsWeightSeq.gaussianProductSeq_dichotomy_and_equiv_iff {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) {μ_u μ_v : Measure (ℕ → 𝕜)}
    (hμ_u : IsGaussianProductMeasureOnSeq μ_u) (hμ_v : IsGaussianProductMeasureOnSeq μ_v)
    (hinv_u : IsInvariantProbMeasure (weightedShiftSeq u) μ_u)
    (hinv_v : IsInvariantProbMeasure (weightedShiftSeq v) μ_v)
    {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (h0_u : μ_u.map (fun x ↦ x 0) = centeredIsoGaussian 𝕜 σ)
    (h0_v : μ_v.map (fun x ↦ x 0) = centeredIsoGaussian 𝕜 σ') :
    (μ_u ⟂ₘ μ_v ∨ (μ_u ≪ μ_v ∧ μ_v ≪ μ_u)) ∧
      ((μ_u ≪ μ_v ∧ μ_v ≪ μ_u) ↔
        Summable (fun n : ℕ ↦
          (1 - (σ' / σ) * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)) ^ 2)) :=
  Papers.arxiv_2312_13920.gaussianProductSeq_dichotomy_and_equiv_iff hu.ne_zero hv.ne_zero
    hμ_u hμ_v hinv_u.measurePreserving hinv_v.measurePreserving hσ hσ' h0_u h0_v

section LpGauss

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma ac_iff_map_of_measurableEmbedding {Y Ω : Type*} [MeasurableSpace Y]
    [MeasurableSpace Ω] {i : Y → Ω} (hi : MeasurableEmbedding i) {m₁ m₂ : Measure Y} :
    m₁ ≪ m₂ ↔ m₁.map i ≪ m₂.map i := by
  refine ⟨fun h ↦ Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_,
    fun h ↦ Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_⟩
  · rw [Measure.map_apply hi.measurable hs] at hs0 ⊢
    exact h hs0
  · have hA_im : MeasurableSet (i '' A) := hi.measurableSet_image.mpr hA
    have hpre : i ⁻¹' (i '' A) = A := hi.injective.preimage_image A
    have hm₂_im : m₂.map i (i '' A) = 0 := by rwa [Measure.map_apply hi.measurable hA_im, hpre]
    have hm₁_im : m₁.map i (i '' A) = 0 := h hm₂_im
    rwa [Measure.map_apply hi.measurable hA_im, hpre] at hm₁_im

private lemma mutuallySingular_iff_map_of_measurableEmbedding {Y Ω : Type*} [MeasurableSpace Y]
    [MeasurableSpace Ω] {i : Y → Ω} (hi : MeasurableEmbedding i) {m₁ m₂ : Measure Y} :
    m₁ ⟂ₘ m₂ ↔ m₁.map i ⟂ₘ m₂.map i := by
  refine ⟨fun ⟨A, hA, h1, h2⟩ ↦ ?_, fun ⟨S, hS, h1, h2⟩ ↦ ?_⟩
  · have hA_im : MeasurableSet (i '' A) := hi.measurableSet_image.mpr hA
    refine ⟨i '' A, hA_im, ?_, ?_⟩
    · rwa [Measure.map_apply hi.measurable hA_im, hi.injective.preimage_image]
    · rw [Measure.map_apply hi.measurable hA_im.compl]
      have hsub : i ⁻¹' (i '' A)ᶜ = Aᶜ := by ext y; simp [hi.injective.eq_iff]
      rwa [hsub]
  · refine ⟨i ⁻¹' S, hS.preimage hi.measurable, ?_, ?_⟩
    · rwa [← Measure.map_apply hi.measurable hS]
    · change m₂ (i ⁻¹' Sᶜ) = 0
      rwa [← Measure.map_apply hi.measurable hS.compl]

private lemma map_lpCoe_measurePreserving_weightedShiftSeq (hp_top : p ≠ ∞) {w : ℕ → 𝕜}
    (hw : IsWeightSeq w) {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hm : IsGaussianProductMeasureOnLp m)
    (hinv : IsInvariantProbMeasure (weightedShiftCLM (p := p) w hw) m) :
    MeasurePreserving (weightedShiftSeq w)
      (m.map (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)))
      (m.map (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜))) := by
  obtain ⟨σ, _, hlp, hm_eq⟩ := isGaussianProductMeasureOnLp_iff.mp hm
  have hmap : m.map (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) =
      Measure.infinitePi (fun n ↦ centeredIsoGaussian 𝕜 (σ n)) := by
    rw [hm_eq]
    exact map_lpCoe_of_lpSet_eq_one hp_top hlp
  rw [hmap]
  exact (measurePreserving_weightedShiftCLM_iff_of_comap hp_top hw hlp hm_eq).mp
    hinv.measurePreserving

/-- Restricted $\ell_p(\mathbb{N}, \mathbb{K})$ form of Theorem `gauss` ($1 \le p < \infty$): two
invariant Gaussian product measures $m_u, m_v$ for `weightedShiftCLM u hu` and
`weightedShiftCLM v hv` with zeroth coordinate marginals `centeredIsoGaussian 𝕜 σ` and
`centeredIsoGaussian 𝕜 σ'` ($\sigma, \sigma' > 0$) are either mutually singular or mutually
absolutely continuous, with equivalence characterized by (`gaussequ`). -/
theorem gaussianProductLp_dichotomy_and_equiv_iff (hp_top : p ≠ ∞) {u v : ℕ → 𝕜}
    (hu : IsWeightSeq u) (hv : IsWeightSeq v) {m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hm_u : IsGaussianProductMeasureOnLp m_u) (hm_v : IsGaussianProductMeasureOnLp m_v)
    (hinv_u : IsInvariantProbMeasure (weightedShiftCLM (p := p) u hu) m_u)
    (hinv_v : IsInvariantProbMeasure (weightedShiftCLM (p := p) v hv) m_v)
    {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (h0_u : m_u.map (coordCLM 0) = centeredIsoGaussian 𝕜 σ)
    (h0_v : m_v.map (coordCLM 0) = centeredIsoGaussian 𝕜 σ') :
    (m_u ⟂ₘ m_v ∨ (m_u ≪ m_v ∧ m_v ≪ m_u)) ∧
      ((m_u ≪ m_v ∧ m_v ≪ m_u) ↔
        Summable (fun n : ℕ ↦
          (1 - (σ' / σ) * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)) ^ 2)) := by
  let coeLp := fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)
  have hemb : MeasurableEmbedding coeLp := measurableEmbedding_lpCoe hp_top
  let μ_u := m_u.map coeLp
  let μ_v := m_v.map coeLp
  have hμ_u : IsGaussianProductMeasureOnSeq μ_u :=
    (isGaussianProductMeasureOnLp_iff_map hp_top).mp hm_u
  have hμ_v : IsGaussianProductMeasureOnSeq μ_v :=
    (isGaussianProductMeasureOnLp_iff_map hp_top).mp hm_v
  have hmp_u := map_lpCoe_measurePreserving_weightedShiftSeq hp_top hu hm_u hinv_u
  have hmp_v := map_lpCoe_measurePreserving_weightedShiftSeq hp_top hv hm_v hinv_v
  have hcomp : (coordCLM 0 : lp (fun _ : ℕ ↦ 𝕜) p → 𝕜) = (fun y : ℕ → 𝕜 ↦ y 0) ∘ coeLp := rfl
  have hμ0_u : μ_u.map (fun y ↦ y 0) = centeredIsoGaussian 𝕜 σ := by
    dsimp only [μ_u]; rw [Measure.map_map (measurable_pi_apply 0) hemb.measurable, ← hcomp, h0_u]
  have hμ0_v : μ_v.map (fun y ↦ y 0) = centeredIsoGaussian 𝕜 σ' := by
    dsimp only [μ_v]; rw [Measure.map_map (measurable_pi_apply 0) hemb.measurable, ← hcomp, h0_v]
  have hseq := gaussianProductSeq_dichotomy_and_equiv_iff hu.ne_zero hv.ne_zero hμ_u hμ_v
    hmp_u hmp_v hσ hσ' hμ0_u hμ0_v
  rwa [← mutuallySingular_iff_map_of_measurableEmbedding hemb,
    ← ac_iff_map_of_measurableEmbedding hemb,
    ← ac_iff_map_of_measurableEmbedding hemb] at hseq

/-- Unconditional forward extraction for non-orthogonal invariant Gaussian product measures on
$\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$), without assuming summability of
$\|u_0 \cdots u_{n-1}\|^{-p}$ or $\|v_0 \cdots v_{n-1}\|^{-p}$ a priori. -/
theorem exists_pos_summable_of_not_mutuallySingular_gaussianProductLp (hp_top : p ≠ ∞)
    {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hm_u : IsGaussianProductMeasureOnLp m_u) (hm_v : IsGaussianProductMeasureOnLp m_v)
    (hinv_u : IsInvariantProbMeasure (weightedShiftCLM (p := p) u hu) m_u)
    (hinv_v : IsInvariantProbMeasure (weightedShiftCLM (p := p) v hv) m_v)
    (hnot_perp : ¬ (m_u ⟂ₘ m_v)) :
    Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) ∧
      Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal) ∧
      ∃ κ : ℝ, 0 < κ ∧
        Summable (fun n : ℕ ↦ (1 - κ * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)) ^ 2) := by
  have hsum_u : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) :=
    (exists_invariant_isGaussianProductMeasureOnLp_iff hp_top hu).mp ⟨m_u, hm_u, hinv_u⟩
  have hsum_v : Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal) :=
    (exists_invariant_isGaussianProductMeasureOnLp_iff hp_top hv).mp ⟨m_v, hm_v, hinv_v⟩
  let coeLp := fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)
  have hemb : MeasurableEmbedding coeLp := measurableEmbedding_lpCoe hp_top
  have hμ_u : IsGaussianProductMeasureOnSeq (m_u.map coeLp) :=
    (isGaussianProductMeasureOnLp_iff_map hp_top).mp hm_u
  have hμ_v : IsGaussianProductMeasureOnSeq (m_v.map coeLp) :=
    (isGaussianProductMeasureOnLp_iff_map hp_top).mp hm_v
  have hmp_u := map_lpCoe_measurePreserving_weightedShiftSeq hp_top hu hm_u hinv_u
  have hmp_v := map_lpCoe_measurePreserving_weightedShiftSeq hp_top hv hm_v hinv_v
  obtain ⟨σ, hσ, h0_u, _⟩ :=
    eq_shiftInvariantProduct_of_isGaussianProductMeasureOnSeq hu.ne_zero hμ_u hmp_u
  obtain ⟨σ', hσ', h0_v, _⟩ :=
    eq_shiftInvariantProduct_of_isGaussianProductMeasureOnSeq hv.ne_zero hμ_v hmp_v
  have hcomp : (coordCLM 0 : lp (fun _ : ℕ ↦ 𝕜) p → 𝕜) = (fun y : ℕ → 𝕜 ↦ y 0) ∘ coeLp := rfl
  have hm0_u : m_u.map (coordCLM 0) = centeredIsoGaussian 𝕜 σ := by
    rwa [hcomp, ← Measure.map_map (measurable_pi_apply 0) hemb.measurable]
  have hm0_v : m_v.map (coordCLM 0) = centeredIsoGaussian 𝕜 σ' := by
    rwa [hcomp, ← Measure.map_map (measurable_pi_apply 0) hemb.measurable]
  obtain ⟨hdich, hequiv⟩ :=
    gaussianProductLp_dichotomy_and_equiv_iff hp_top hu hv hm_u hm_v hinv_u hinv_v hσ hσ'
      hm0_u hm0_v
  exact ⟨hsum_u, hsum_v, σ' / σ, div_pos hσ' hσ, hequiv.mp (hdich.resolve_left hnot_perp)⟩

/-- Unconditional forward lemma for Corollary `gauss'`
(`exists_equiv_invariant_gaussianProductLp_iff`), extracting $\kappa > 0$ and square-summability
directly from equivalent invariant Gaussian product measures on $\ell_p(\mathbb{N}, \mathbb{K})$
without assuming weight-product summability a priori. -/
theorem exists_pos_summable_of_equiv_gaussianProductLp (hp_top : p ≠ ∞)
    {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    {m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hm_u : IsGaussianProductMeasureOnLp m_u) (hm_v : IsGaussianProductMeasureOnLp m_v)
    (hinv_u : IsInvariantProbMeasure (weightedShiftCLM (p := p) u hu) m_u)
    (hinv_v : IsInvariantProbMeasure (weightedShiftCLM (p := p) v hv) m_v)
    (hequiv : m_u ≪ m_v ∧ m_v ≪ m_u) :
    ∃ κ : ℝ, 0 < κ ∧
      Summable (fun n : ℕ ↦ (1 - κ * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)) ^ 2) := by
  have := hinv_u.isProbabilityMeasure
  have hnot_perp : ¬ (m_u ⟂ₘ m_v) := fun hms ↦
    NeZero.ne m_u (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hequiv.1 hms)
  exact (exists_pos_summable_of_not_mutuallySingular_gaussianProductLp hp_top hu hv hm_u hm_v
    hinv_u hinv_v hnot_perp).2.2

/-- **Corollary `gauss'`**: for $1 \le p < \infty$ and weight sequences $u, v$ satisfying
$\sum_{n=0}^\infty \|u_0 \cdots u_{n-1}\|^{-p} < \infty$ and
$\sum_{n=0}^\infty \|v_0 \cdots v_{n-1}\|^{-p} < \infty$, `weightedShiftCLM u hu` and
`weightedShiftCLM v hv` admit equivalent invariant Gaussian product measures on
$\ell_p(\mathbb{N}, \mathbb{K})$ if and only if there exists $\kappa > 0$ such that
$\sum_{n=0}^\infty (1 - \kappa (\|u_1 \cdots u_{n+1}\| / \|v_1 \cdots v_{n+1}\|))^2 < \infty$. -/
theorem exists_equiv_invariant_gaussianProductLp_iff (hp_top : p ≠ ∞)
    {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hsum_u : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal))
    (hsum_v : Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal)) :
    (∃ m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
      IsGaussianProductMeasureOnLp m_u ∧ IsGaussianProductMeasureOnLp m_v ∧
        IsInvariantProbMeasure (weightedShiftCLM (p := p) u hu) m_u ∧
        IsInvariantProbMeasure (weightedShiftCLM (p := p) v hv) m_v ∧
        m_u ≪ m_v ∧ m_v ≪ m_u) ↔
      ∃ κ : ℝ, 0 < κ ∧
        Summable (fun n : ℕ ↦ (1 - κ * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)) ^ 2) := by
  constructor
  · rintro ⟨m_u, m_v, hm_u, hm_v, hinv_u, hinv_v, hequiv⟩
    exact exists_pos_summable_of_equiv_gaussianProductLp hp_top hu hv hm_u hm_v hinv_u hinv_v
      hequiv
  · rintro ⟨κ, hκ_pos, hsum_κ⟩
    obtain ⟨hgu, hiu, _, h0u⟩ :=
      isGaussianProduct_and_invariant_shiftInvariantGaussianLp hp_top hu hsum_u zero_lt_one
    obtain ⟨hgv, hiv, _, h0v⟩ :=
      isGaussianProduct_and_invariant_shiftInvariantGaussianLp hp_top hv hsum_v hκ_pos
    refine ⟨shiftInvariantGaussianLp (p := p) u 1, shiftInvariantGaussianLp (p := p) v κ,
      hgu, hgv, hiu, hiv, ?_⟩
    rw [(gaussianProductLp_dichotomy_and_equiv_iff hp_top hu hv hgu hgv hiu hiv zero_lt_one
      hκ_pos h0u h0v).2, div_one]
    exact hsum_κ

end LpGauss

end GaussianEquivalence

/-! ### 4. Equal-Modulus Scalar Multiples of a Weighted Shift (Section 3 Remark) -/

section ScalarMultiplesRemark

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma isWeightSeq_const_mul {w : ℕ → 𝕜} (hw : IsWeightSeq w) {c : 𝕜} (hc : c ≠ 0) :
    IsWeightSeq (fun n ↦ c * w n) := by
  rw [isWeightSeq_iff]
  obtain ⟨M, _, hM⟩ := hw.exists_norm_le
  refine ⟨fun n ↦ mul_ne_zero hc (hw.ne_zero n), ⟨‖c‖ * M, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  dsimp only
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hM n) (norm_nonneg c)

private lemma smul_weightedShiftCLM_eq {w : ℕ → 𝕜} (hw : IsWeightSeq w) {c : 𝕜}
    (hcw : IsWeightSeq (fun n ↦ c * w n)) :
    c • weightedShiftCLM (p := p) w hw = weightedShiftCLM (p := p) (fun n ↦ c * w n) hcw := by
  ext x k
  simp [mul_assoc]

private lemma norm_weightProd_const_mul (w : ℕ → 𝕜) (c : 𝕜) (n : ℕ) :
    ‖weightProd (fun k ↦ c * w k) n‖ = ‖c‖ ^ n * ‖weightProd w n‖ := by
  rw [weightProd_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← weightProd_def, norm_mul, norm_pow]

/-- Unshifted ($n \ge 0$) form of the Section 3 scalar-multiple Gaussian remark: for
$1 \le p < \infty$, a weight sequence $w$, and scalars $a, b \in \mathbb{K}$ with
$\|a\| = \|b\| = r > 0$ and $\sum_{n=0}^\infty (r^n \|w_0 \cdots w_{n-1}\|)^{-p} < \infty$, the
operators $a B_{\pmb w}$ and $b B_{\pmb w}$ on $\ell_p(\mathbb{N}, \mathbb{K})$ admit equivalent
full-support ergodic invariant Gaussian product measures. -/
theorem exists_equiv_ergodic_gaussianProductLp_smul_of_summable (hp_top : p ≠ ∞) {w : ℕ → 𝕜}
    (hw : IsWeightSeq w) {a b : 𝕜} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ = r) (hb : ‖b‖ = r)
    (hsum : Summable (fun n : ℕ ↦ 1 / (r ^ n * ‖weightProd w n‖) ^ p.toReal)) :
    ∃ m_a m_b : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
      IsGaussianProductMeasureOnLp m_a ∧ IsGaussianProductMeasureOnLp m_b ∧
        IsInvariantProbMeasure (a • weightedShiftCLM (p := p) w hw) m_a ∧
        IsInvariantProbMeasure (b • weightedShiftCLM (p := p) w hw) m_b ∧
        m_a.IsOpenPosMeasure ∧ m_b.IsOpenPosMeasure ∧
        Ergodic (a • weightedShiftCLM (p := p) w hw) m_a ∧
        Ergodic (b • weightedShiftCLM (p := p) w hw) m_b ∧
        m_a ≪ m_b ∧ m_b ≪ m_a := by
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne hr.ne')
  have hb_ne : b ≠ 0 := norm_ne_zero_iff.mp (hb.trans_ne hr.ne')
  have hwa : IsWeightSeq (fun n ↦ a * w n) := isWeightSeq_const_mul hw ha_ne
  have hwb : IsWeightSeq (fun n ↦ b * w n) := isWeightSeq_const_mul hw hb_ne
  have hsum_a : Summable (fun n : ℕ ↦ 1 / ‖weightProd (fun k ↦ a * w k) n‖ ^ p.toReal) := by
    refine hsum.congr fun n ↦ ?_
    rw [norm_weightProd_const_mul, ha]
  have hsum_b : Summable (fun n : ℕ ↦ 1 / ‖weightProd (fun k ↦ b * w k) n‖ ^ p.toReal) := by
    refine hsum.congr fun n ↦ ?_
    rw [norm_weightProd_const_mul, hb]
  have hsum_eq : Summable (fun n : ℕ ↦
      (1 - (1 : ℝ) * (‖weightProd (fun k ↦ a * w k) (n + 1)‖ /
        ‖weightProd (fun k ↦ b * w k) (n + 1)‖)) ^ 2) := by
    have hzero : (fun n : ℕ ↦
        (1 - (1 : ℝ) * (‖weightProd (fun k ↦ a * w k) (n + 1)‖ /
          ‖weightProd (fun k ↦ b * w k) (n + 1)‖)) ^ 2) = fun _ ↦ 0 := by
      ext n
      rw [norm_weightProd_const_mul, norm_weightProd_const_mul, ha, hb]
      have hpos : 0 < r ^ (n + 1) * ‖weightProd w (n + 1)‖ :=
        mul_pos (pow_pos hr _) (norm_pos_iff.mpr (hw.weightProd_ne_zero (n + 1)))
      rw [div_self hpos.ne', mul_one, sub_self, zero_pow two_ne_zero]
    rw [hzero]
    exact summable_zero
  obtain ⟨m_a, m_b, hga, hgb, hinva, hinvb, heq⟩ :=
    (exists_equiv_invariant_gaussianProductLp_iff hp_top hwa hwb hsum_a hsum_b).mpr
      ⟨1, zero_lt_one, hsum_eq⟩
  obtain ⟨hopen_a, herg_a⟩ :=
    isOpenPosMeasure_and_ergodic_of_isGaussianProductMeasureOnLp hp_top hwa hga hinva
  obtain ⟨hopen_b, herg_b⟩ :=
    isOpenPosMeasure_and_ergodic_of_isGaussianProductMeasureOnLp hp_top hwb hgb hinvb
  rw [← smul_weightedShiftCLM_eq hw hwa] at hinva herg_a
  rw [← smul_weightedShiftCLM_eq hw hwb] at hinvb herg_b
  exact ⟨m_a, m_b, hga, hgb, hinva, hinvb, hopen_a, hopen_b, herg_a, herg_b, heq⟩

/-- **Section 3 scalar-multiple Gaussian remark**: for $1 \le p < \infty$, a weight sequence $w$,
and scalars $a, b \in \mathbb{K}$ with $\|a\| = \|b\| = r > 0$ and
$\sum_{n=0}^\infty (r^{n+1} \|w_1 \cdots w_{n+1}\|)^{-p} < \infty$, the operators $a B_{\pmb w}$
and $b B_{\pmb w}$ on $\ell_p(\mathbb{N}, \mathbb{K})$ admit equivalent full-support ergodic
invariant Gaussian product measures. -/
theorem exists_equiv_ergodic_gaussianProductLp_smul_weightedShiftCLM (hp_top : p ≠ ∞)
    {w : ℕ → 𝕜} (hw : IsWeightSeq w) {a b : 𝕜} {r : ℝ} (hr : 0 < r) (ha : ‖a‖ = r)
    (hb : ‖b‖ = r)
    (hsum : Summable (fun n : ℕ ↦ 1 / (r ^ (n + 1) * ‖weightProd w (n + 1)‖) ^ p.toReal)) :
    ∃ m_a m_b : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
      IsGaussianProductMeasureOnLp m_a ∧ IsGaussianProductMeasureOnLp m_b ∧
        IsInvariantProbMeasure (a • weightedShiftCLM (p := p) w hw) m_a ∧
        IsInvariantProbMeasure (b • weightedShiftCLM (p := p) w hw) m_b ∧
        m_a.IsOpenPosMeasure ∧ m_b.IsOpenPosMeasure ∧
        Ergodic (a • weightedShiftCLM (p := p) w hw) m_a ∧
        Ergodic (b • weightedShiftCLM (p := p) w hw) m_b ∧
        m_a ≪ m_b ∧ m_b ≪ m_a :=
  exists_equiv_ergodic_gaussianProductLp_smul_of_summable hp_top hw hr ha hb
    ((summable_nat_add_iff (f := fun n : ℕ ↦
      1 / (r ^ n * ‖weightProd w n‖) ^ p.toReal) 1).mp hsum)

end ScalarMultiplesRemark

/-! ### 5. Countable Families of Weighted Shifts and Frequent Hypercyclicity (`debile` & `same`) -/

section CountableFamilies

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma hasPositiveDensity_returnSet_of_tendsto_birkhoffAverage {X : Type*}
    {T : X → X} {A : Set X} {x : X} {d : ℝ} (hd : 0 < d)
    (htend : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T (A.indicator 1) n x) atTop (𝓝 d)) :
    HasPositiveDensity (returnSet T x A) := by
  rw [hasPositiveDensity_iff]
  refine ⟨d, hd, (htend.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_⟩
  classical
  dsimp only [Function.comp_def]
  rw [birkhoffAverage, birkhoffSum, Dynamics.prefixCard_eq_card_filter,
    Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter, smul_eq_mul,
    div_eq_inv_mul]
  congr 1
  push_cast
  rfl

/-- **Corollary `debile`**: let $(w^{(j)})_{j \in \iota}$ be a countable family of weight sequences
such that $\sum_{n=0}^\infty \|w^{(j)}_0 \cdots w^{(j)}_{n-1}\|^{-p} < \infty$ for every $j$ and
$\sum_{n=0}^\infty
  (1 - \|w^{(i)}_1 \cdots w^{(i)}_{n+1}\| / \|w^{(j)}_1 \cdots w^{(j)}_{n+1}\|)^2 < \infty$
for all $i, j \in \iota$ ($1 \le p < \infty$). Then there exists a Gaussian product measure $m$ on
$\ell_p(\mathbb{N}, \mathbb{K})$ with full support (`IsOpenPosMeasure`) such that for any sequence
of Borel sets $(A_i)_{i \in \mathbb{N}}$ with $m(A_i) > 0$, some vector $x \in \ell_p$ visits every
$A_i$ with positive natural density under every $B_{w^{(j)}}$. -/
theorem exists_gaussianProductLp_common_positiveDensity_returnSet (hp_top : p ≠ ∞)
    {ι : Type*} [Countable ι] {w : ι → ℕ → 𝕜} (hw : ∀ j, IsWeightSeq (w j))
    (hsum : ∀ j, Summable (fun n : ℕ ↦ 1 / ‖weightProd (w j) n‖ ^ p.toReal))
    (heq : ∀ i j,
      Summable (fun n : ℕ ↦ (1 - ‖weightProd (w i) (n + 1)‖ / ‖weightProd (w j) (n + 1)‖) ^ 2)) :
    ∃ m : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
      IsGaussianProductMeasureOnLp m ∧ m.IsOpenPosMeasure ∧
        ∀ A : ℕ → Set (lp (fun _ : ℕ ↦ 𝕜) p),
          (∀ i, MeasurableSet (A i)) → (∀ i, 0 < m (A i)) →
            ∃ x : lp (fun _ : ℕ ↦ 𝕜) p, ∀ (j : ι) (i : ℕ),
              HasPositiveDensity
                (returnSet (⇑(weightedShiftCLM (p := p) (w j) (hw j))) x (A i)) := by
  by_cases hne : Nonempty ι
  · obtain ⟨j₀⟩ := hne
    let mj : ι → Measure (lp (fun _ : ℕ ↦ 𝕜) p) :=
      fun j ↦ shiftInvariantGaussianLp (p := p) (w j) 1
    have hspec : ∀ j, IsGaussianProductMeasureOnLp (mj j) ∧
        IsInvariantProbMeasure (weightedShiftCLM (p := p) (w j) (hw j)) (mj j) ∧
        (mj j).map (coordCLM 0) = centeredIsoGaussian 𝕜 1 := fun j ↦ by
      obtain ⟨hg, hi, _, h0⟩ :=
        isGaussianProduct_and_invariant_shiftInvariantGaussianLp hp_top (hw j) (hsum j)
          zero_lt_one
      exact ⟨hg, hi, h0⟩
    have hprob : ∀ j, IsProbabilityMeasure (mj j) := fun j ↦ (hspec j).2.1.isProbabilityMeasure
    have herg : ∀ j, (mj j).IsOpenPosMeasure ∧
        Ergodic (weightedShiftCLM (p := p) (w j) (hw j)) (mj j) := fun j ↦
      isOpenPosMeasure_and_ergodic_of_isGaussianProductMeasureOnLp hp_top (hw j)
        (hspec j).1 (hspec j).2.1
    have hac : ∀ j, mj j₀ ≪ mj j := fun j ↦ by
      have hiff := (gaussianProductLp_dichotomy_and_equiv_iff hp_top (hw j₀) (hw j)
        (hspec j₀).1 (hspec j).1 (hspec j₀).2.1 (hspec j).2.1 zero_lt_one zero_lt_one
        (hspec j₀).2.2 (hspec j).2.2).2
      rw [div_self one_ne_zero] at hiff
      exact (hiff.mpr (by simpa only [one_mul] using heq j₀ j)).1
    refine ⟨mj j₀, (hspec j₀).1, (herg j₀).1, fun A hA_meas hA_pos ↦ ?_⟩
    have hae_pair : ∀ p_idx : ι × ℕ, ∀ᵐ x ∂(mj j₀),
        HasPositiveDensity
          (returnSet (⇑(weightedShiftCLM (p := p) (w p_idx.1) (hw p_idx.1))) x (A p_idx.2)) := by
      rintro ⟨j, i⟩
      have hpos_j : 0 < mj j (A i) := pos_iff_ne_zero.mpr fun hz ↦ (hA_pos i).ne' (hac j hz)
      have hreal_pos : 0 < (mj j).real (A i) :=
        ENNReal.toReal_pos hpos_j.ne' (measure_ne_top (mj j) (A i))
      have hae_j := (herg j).2.ae_tendsto_birkhoffAverage_indicator_prob (hA_meas i)
      have hae_dens : ∀ᵐ x ∂(mj j), HasPositiveDensity
          (returnSet (⇑(weightedShiftCLM (p := p) (w j) (hw j))) x (A i)) :=
        hae_j.mono fun x hx ↦ hasPositiveDensity_returnSet_of_tendsto_birkhoffAverage hreal_pos hx
      exact (hac j).ae_le hae_dens
    have hae_all : ∀ᵐ x ∂(mj j₀), ∀ p_idx : ι × ℕ,
        HasPositiveDensity
          (returnSet (⇑(weightedShiftCLM (p := p) (w p_idx.1) (hw p_idx.1))) x (A p_idx.2)) :=
      ae_all_iff.mpr hae_pair
    obtain ⟨x, hx⟩ := hae_all.exists
    exact ⟨x, fun j i ↦ hx (j, i)⟩
  · have hEmpty : IsEmpty ι := not_nonempty_iff.mp hne
    have hw₀ : IsWeightSeq (exampleFixedU 𝕜) := isWeightSeq_exampleFixedU 𝕜
    have hsum₀ : Summable (fun n : ℕ ↦ 1 / ‖weightProd (exampleFixedU 𝕜) n‖ ^ p.toReal) :=
      summable_inv_weightProd_exampleFixedU hp_top
    obtain ⟨hg₀, hinv₀, _, _⟩ :=
      isGaussianProduct_and_invariant_shiftInvariantGaussianLp hp_top hw₀ hsum₀ zero_lt_one
    obtain ⟨hopen₀, _⟩ :=
      isOpenPosMeasure_and_ergodic_of_isGaussianProductMeasureOnLp hp_top hw₀ hg₀ hinv₀
    refine ⟨shiftInvariantGaussianLp (p := p) (exampleFixedU 𝕜) 1, hg₀, hopen₀,
      fun _ _ _ ↦ ⟨0, fun j ↦ hEmpty.elim j⟩⟩

/-- **Remark `same` (first statement)**: under the hypotheses of Corollary `debile`
($1 \le p < \infty$, countable index type $\iota$), the weighted shifts
$(B_{w^{(j)}})_{j \in \iota}$ on $\ell_p(\mathbb{N}, \mathbb{K})$ share a common frequently
hypercyclic vector. -/
theorem exists_common_frequentlyHypercyclicVector_of_summable_sq (hp_top : p ≠ ∞)
    {ι : Type*} [Countable ι] {w : ι → ℕ → 𝕜} (hw : ∀ j, IsWeightSeq (w j))
    (hsum : ∀ j, Summable (fun n : ℕ ↦ 1 / ‖weightProd (w j) n‖ ^ p.toReal))
    (heq : ∀ i j,
      Summable (fun n : ℕ ↦ (1 - ‖weightProd (w i) (n + 1)‖ / ‖weightProd (w j) (n + 1)‖) ^ 2)) :
    ∃ x : lp (fun _ : ℕ ↦ 𝕜) p, ∀ j : ι,
      IsFrequentlyHypercyclicVector (⇑(weightedShiftCLM (p := p) (w j) (hw j))) x := by
  have := polishSpace_lp (𝕜 := 𝕜) (p := p) hp_top
  obtain ⟨m, _, hm_open, hm_visit⟩ :=
    exists_gaussianProductLp_common_positiveDensity_returnSet hp_top hw hsum heq
  let B := TopologicalSpace.countableBasis (lp (fun _ : ℕ ↦ 𝕜) p)
  have hB_basis : TopologicalSpace.IsTopologicalBasis B :=
    TopologicalSpace.isBasis_countableBasis (lp (fun _ : ℕ ↦ 𝕜) p)
  have hB_cnt : B.Countable := TopologicalSpace.countable_countableBasis (lp (fun _ : ℕ ↦ 𝕜) p)
  let Bne : Set (Set (lp (fun _ : ℕ ↦ 𝕜) p)) := {U ∈ B | U.Nonempty}
  have hBne_cnt : Bne.Countable := hB_cnt.mono fun _ h ↦ h.1
  have hBne_nonempty : Bne.Nonempty := by
    obtain ⟨V, hVB, h0V, _⟩ :=
      hB_basis.exists_subset_of_mem_open (mem_univ (0 : lp (fun _ : ℕ ↦ 𝕜) p)) isOpen_univ
    exact ⟨V, hVB, ⟨0, h0V⟩⟩
  obtain ⟨e, he_surj⟩ := (Set.countable_iff_exists_surjective hBne_nonempty).mp hBne_cnt
  let A : ℕ → Set (lp (fun _ : ℕ ↦ 𝕜) p) := fun i ↦ (e i).1
  have hA_open : ∀ i, IsOpen (A i) := fun i ↦ hB_basis.isOpen (e i).2.1
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ (hA_open i).measurableSet
  have hA_pos : ∀ i, 0 < m (A i) := fun i ↦
    pos_iff_ne_zero.mpr ((hA_open i).measure_ne_zero m (e i).2.2)
  obtain ⟨x, hx⟩ := hm_visit A hA_meas hA_pos
  refine ⟨x, fun j ↦ ?_⟩
  rw [isFrequentlyHypercyclicVector_iff]
  intro U hU ⟨y, hyU⟩
  obtain ⟨V, hVB, hyV, hVU⟩ := hB_basis.exists_subset_of_mem_open hyU hU
  obtain ⟨i, hi⟩ := he_surj ⟨V, hVB, ⟨y, hyV⟩⟩
  have hAi_sub : A i ⊆ U := by change (e i).1 ⊆ U; rw [hi]; exact hVU
  exact (hx j i).hasPositiveLowerDensity.of_eventually_mem
    (Eventually.of_forall fun n hn ↦ hAi_sub hn)

end CountableFamilies

/-! ### 6. Non-Orthogonal Weighted Shifts Sharing No Non-Zero Periodic Point -/

section NoPeriodicPointExample

/-- Perturbed weight sequence $v_n = 2 \frac{1 + \varepsilon_{n+1}}{1 + \varepsilon_n}$
($n \in \mathbb{N}$, representing 1-indexed $2 \frac{1 + \varepsilon_n}{1 + \varepsilon_{n-1}}$)
from the Section 5.3 no-periodic-point example. -/
def exampleNoPerV (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (n : ℕ) : 𝕜 :=
  2 * (((1 + ε (n + 1)) / (1 + ε n) : ℝ) : 𝕜)

lemma exampleNoPerV_def (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (n : ℕ) :
    exampleNoPerV 𝕜 ε n = 2 * (((1 + ε (n + 1)) / (1 + ε n) : ℝ) : 𝕜) := by rfl

@[simp, grind =] lemma exampleNoPerV_apply (𝕜 : Type*) [RCLike 𝕜] (ε : ℕ → ℝ) (n : ℕ) :
    exampleNoPerV 𝕜 ε n = 2 * (((1 + ε (n + 1)) / (1 + ε n) : ℝ) : 𝕜) := by rfl

/-- Concrete sequence $\varepsilon_0 = 0$, $\varepsilon_{n+1} = \frac{1}{n + 1}$ witnessing the
hypotheses of the Section 5.3 no-periodic-point example. -/
def exampleNoPerEps (n : ℕ) : ℝ := if n = 0 then 0 else 1 / (n : ℝ)

lemma exampleNoPerEps_def (n : ℕ) :
    exampleNoPerEps n = if n = 0 then 0 else 1 / (n : ℝ) := by rfl

@[simp, grind =] lemma exampleNoPerEps_zero : exampleNoPerEps 0 = 0 := by rfl

@[simp, grind =] lemma exampleNoPerEps_succ (n : ℕ) :
    exampleNoPerEps (n + 1) = 1 / ((n + 1 : ℕ) : ℝ) := by simp [exampleNoPerEps_def]

section GeneralEps

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The constant sequence $n \mapsto 2$ is a weight sequence on $\mathbb{K}$. -/
theorem isWeightSeq_const_two : IsWeightSeq (fun _ : ℕ ↦ (2 : 𝕜)) := by
  simpa only [exampleFixedU_def] using isWeightSeq_exampleFixedU 𝕜

private lemma eps_nonneg_of_pos {ε : ℕ → ℝ} (hε0 : ε 0 = 0) (hε_pos : ∀ n ≥ 1, 0 < ε n)
    (n : ℕ) : 0 ≤ ε n := by
  rcases n with _ | m
  · exact hε0.symm.le
  · exact (hε_pos (m + 1) (Nat.succ_pos m)).le

private lemma strictAntiOn_Ici_one_of_succ_lt {ε : ℕ → ℝ}
    (hdec : ∀ n ≥ 1, ε (n + 1) < ε n) : StrictAntiOn ε (Set.Ici 1) := by
  intro a ha b _ hab
  have ha' : 1 ≤ a := ha
  induction b with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
    · exact hdec a ha'
    · exact (hdec k (by omega)).trans (ih (show 1 ≤ k by omega) hlt)

/-- For $\varepsilon_0 = 0$, $\varepsilon_n > 0$ ($n \ge 1$), and
$\varepsilon_{n+1} < \varepsilon_n$ ($n \ge 1$), `exampleNoPerV 𝕜 ε` is a weight sequence. -/
theorem isWeightSeq_exampleNoPerV {ε : ℕ → ℝ} (hε0 : ε 0 = 0) (hε_pos : ∀ n ≥ 1, 0 < ε n)
    (hε_dec : ∀ n ≥ 1, ε (n + 1) < ε n) :
    IsWeightSeq (exampleNoPerV 𝕜 ε) := by
  have h1_pos : ∀ n, 0 < 1 + ε n := fun n ↦ by linarith [eps_nonneg_of_pos hε0 hε_pos n]
  rw [isWeightSeq_iff]
  refine ⟨fun n ↦ ?_, ⟨max (2 * (1 + ε 1)) 2, ?_⟩⟩
  · rw [exampleNoPerV_apply]
    exact mul_ne_zero two_ne_zero
      (RCLike.ofReal_ne_zero.mpr (div_pos (h1_pos (n + 1)) (h1_pos n)).ne')
  · rintro _ ⟨n, rfl⟩
    dsimp only
    have hq_pos : 0 < (1 + ε (n + 1)) / (1 + ε n) := div_pos (h1_pos (n + 1)) (h1_pos n)
    rw [exampleNoPerV_apply, norm_mul, RCLike.norm_ofNat, RCLike.norm_ofReal,
      abs_of_pos hq_pos]
    rcases n with _ | m
    · simp only [zero_add, hε0, add_zero, div_one]
      exact le_max_left _ _
    · have hlt : (1 + ε (m + 2)) / (1 + ε (m + 1)) < 1 :=
        (div_lt_one (h1_pos (m + 1))).mpr (by linarith [hε_dec (m + 1) (Nat.succ_pos m)])
      exact (by linarith : 2 * ((1 + ε (m + 2)) / (1 + ε (m + 1))) ≤ 2).trans (le_max_right _ _)

/-- Telescoping prefix product `weightProd (exampleNoPerV 𝕜 ε) n = 2 ^ n * (1 + ε n)`. -/
theorem weightProd_exampleNoPerV {ε : ℕ → ℝ} (hε0 : ε 0 = 0) (hε_pos : ∀ n ≥ 1, 0 < ε n)
    (n : ℕ) :
    weightProd (exampleNoPerV 𝕜 ε) n = (2 : 𝕜) ^ n * ((1 + ε n : ℝ) : 𝕜) := by
  have h1_pos : ∀ k, 0 < 1 + ε k := fun k ↦ by linarith [eps_nonneg_of_pos hε0 hε_pos k]
  induction n with
  | zero => simp [hε0]
  | succ m ih =>
    rw [weightProd_succ, ih, exampleNoPerV_apply, pow_succ]
    have hne : ((1 + ε m : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (h1_pos m).ne'
    push_cast at hne ⊢
    field_simp [hne]

section LpExample

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma summable_inv_weightProd_exampleNoPerV (hp_top : p ≠ ∞) {ε : ℕ → ℝ}
    (hε0 : ε 0 = 0) (hε_pos : ∀ n ≥ 1, 0 < ε n) :
    Summable (fun n : ℕ ↦ 1 / ‖weightProd (exampleNoPerV 𝕜 ε) n‖ ^ p.toReal) := by
  have hp0 : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp_top
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_inv_weightProd_exampleFixedU (𝕜 := 𝕜) (p := p) hp_top)
  have hε_nn : 0 ≤ ε n := eps_nonneg_of_pos hε0 hε_pos n
  have hnorm_v : ‖weightProd (exampleNoPerV 𝕜 ε) n‖ = (2 : ℝ) ^ n * (1 + ε n) := by
    rw [weightProd_exampleNoPerV hε0 hε_pos, norm_mul, norm_pow, RCLike.norm_ofNat,
      RCLike.norm_ofReal, abs_of_pos (by linarith)]
  have hnorm_u : ‖weightProd (exampleFixedU 𝕜) n‖ = (2 : ℝ) ^ n := by
    rw [weightProd_exampleFixedU, norm_pow, RCLike.norm_ofNat]
  have hle : ‖weightProd (exampleFixedU 𝕜) n‖ ≤ ‖weightProd (exampleNoPerV 𝕜 ε) n‖ := by
    rw [hnorm_u, hnorm_v]
    nlinarith [pow_pos (zero_lt_two : (0 : ℝ) < 2) n]
  have hu_pos : 0 < ‖weightProd (exampleFixedU 𝕜) n‖ ^ p.toReal :=
    Real.rpow_pos_of_pos (by rw [hnorm_u]; positivity) _
  exact one_div_le_one_div_of_le hu_pos (Real.rpow_le_rpow (norm_nonneg _) hle hp.le)

/-- For $u_n = 2$ and $v_n = 2 \frac{1 + \varepsilon_{n+1}}{1 + \varepsilon_n}$ with
$\varepsilon_0 = 0$ and strictly decreasing positive $(\varepsilon_n)_{n \ge 1}$, the shifts
$B_{\pmb u}$ and $B_{\pmb v}$ on $\ell_p(\mathbb{N}, \mathbb{K})$ share no non-zero periodic
point. -/
theorem not_exists_common_periodicPoint_exampleNoPer {ε : ℕ → ℝ} (hε0 : ε 0 = 0)
    (hε_pos : ∀ n ≥ 1, 0 < ε n) (hε_anti : StrictAntiOn ε (Set.Ici 1))
    (hu : IsWeightSeq (fun _ : ℕ ↦ (2 : 𝕜))) (hv : IsWeightSeq (exampleNoPerV 𝕜 ε)) :
    ¬ ∃ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 ∧
      (∃ d₁ ≥ 1, ((weightedShiftCLM (p := p) (fun _ ↦ 2) hu) ^ d₁) x = x) ∧
      (∃ d₂ ≥ 1, ((weightedShiftCLM (p := p) (exampleNoPerV 𝕜 ε) hv) ^ d₂) x = x) := by
  intro hper
  obtain ⟨d, hd, j, _, C, hC, hprod⟩ :=
    exists_weightProd_eq_const_mul_of_blockProd_eq hu hv
      (exists_blockProd_eq_of_common_periodicPoint hu hv hper)
  have hnorm_rel : ∀ m : ℕ, 1 = ‖C‖ * (1 + ε (d * m + j)) := fun m ↦ by
    have hm := congrArg norm (hprod m)
    have hε_nn := eps_nonneg_of_pos hε0 hε_pos (d * m + j)
    have hu_eq : ‖weightProd (fun _ : ℕ ↦ (2 : 𝕜)) (d * m + j)‖ = (2 : ℝ) ^ (d * m + j) := by
      rw [← exampleFixedU_def, weightProd_exampleFixedU, norm_pow, RCLike.norm_ofNat]
    have hv_eq : ‖weightProd (exampleNoPerV 𝕜 ε) (d * m + j)‖ =
        (2 : ℝ) ^ (d * m + j) * (1 + ε (d * m + j)) := by
      rw [weightProd_exampleNoPerV hε0 hε_pos, norm_mul, norm_pow, RCLike.norm_ofNat,
        RCLike.norm_ofReal, abs_of_pos (by linarith)]
    rw [hu_eq, norm_mul, hv_eq] at hm
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (d * m + j) := pow_pos zero_lt_two _
    nlinarith
  have hC_pos : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have heq12 : ε (d * 1 + j) = ε (d * 2 + j) := by nlinarith [hnorm_rel 1, hnorm_rel 2]
  have hlt : ε (d * 2 + j) < ε (d * 1 + j) :=
    hε_anti (show 1 ≤ d * 1 + j by omega) (show 1 ≤ d * 2 + j by omega) (by omega)
  exact hlt.ne heq12.symm

private lemma not_areOrthogonalOps_of_equiv_gaussianProductLp (hp_top : p ≠ ∞)
    {T₁ T₂ : lp (fun _ : ℕ ↦ 𝕜) p → lp (fun _ : ℕ ↦ 𝕜) p}
    {m₁ m₂ : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hm₁ : IsGaussianProductMeasureOnLp m₁) (hm₂ : IsGaussianProductMeasureOnLp m₂)
    (hinv₁ : IsInvariantProbMeasure T₁ m₁) (hinv₂ : IsInvariantProbMeasure T₂ m₂)
    (hac : m₁ ≪ m₂) :
    ¬ AreOrthogonalOps T₁ T₂ := by
  intro hortho
  have := hinv₁.isProbabilityMeasure
  have hms := hortho m₁ m₂ hinv₁ hinv₂
    (hm₁.measure_zero_eq_zero hp_top) (hm₂.measure_zero_eq_zero hp_top)
  exact NeZero.ne m₁ (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac hms)

/-- **Section 5.3 no-periodic-point example**: given $\varepsilon : \mathbb{N} \to \mathbb{R}$ with
$\varepsilon_0 = 0$, $\varepsilon_n > 0$ ($n \ge 1$), $\varepsilon_{n+1} < \varepsilon_n$
($n \ge 1$), and $\sum_{n=0}^\infty \varepsilon_{n+1}^2 < \infty$, the shifts $B_{\pmb u}$
($u_n = 2$) and $B_{\pmb v}$ ($v_n = 2 \frac{1 + \varepsilon_{n+1}}{1 + \varepsilon_n}$) on
$\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$) share no non-zero periodic point, admit
equivalent invariant Gaussian product measures, and are not orthogonal. -/
theorem exists_equiv_gaussianProductLp_and_not_orthogonal_exampleNoPer (hp_top : p ≠ ∞)
    {ε : ℕ → ℝ} (hε0 : ε 0 = 0) (hε_pos : ∀ n ≥ 1, 0 < ε n)
    (hε_dec : ∀ n ≥ 1, ε (n + 1) < ε n) (hε_sum : Summable (fun n : ℕ ↦ (ε (n + 1)) ^ 2))
    (hu : IsWeightSeq (fun _ : ℕ ↦ (2 : 𝕜))) (hv : IsWeightSeq (exampleNoPerV 𝕜 ε)) :
    (¬ ∃ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 ∧
        (∃ d₁ ≥ 1, ((weightedShiftCLM (p := p) (fun _ ↦ 2) hu) ^ d₁) x = x) ∧
        (∃ d₂ ≥ 1, ((weightedShiftCLM (p := p) (exampleNoPerV 𝕜 ε) hv) ^ d₂) x = x)) ∧
      (∃ m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
        IsGaussianProductMeasureOnLp m_u ∧ IsGaussianProductMeasureOnLp m_v ∧
          IsInvariantProbMeasure (weightedShiftCLM (p := p) (fun _ ↦ 2) hu) m_u ∧
          IsInvariantProbMeasure (weightedShiftCLM (p := p) (exampleNoPerV 𝕜 ε) hv) m_v ∧
          m_u ≪ m_v ∧ m_v ≪ m_u) ∧
      ¬ AreOrthogonalOps (⇑(weightedShiftCLM (p := p) (fun _ ↦ 2) hu))
        (⇑(weightedShiftCLM (p := p) (exampleNoPerV 𝕜 ε) hv)) := by
  have hnoper := not_exists_common_periodicPoint_exampleNoPer (p := p) hε0 hε_pos
    (strictAntiOn_Ici_one_of_succ_lt hε_dec) hu hv
  have hsum_u : Summable (fun n : ℕ ↦ 1 / ‖weightProd (fun _ : ℕ ↦ (2 : 𝕜)) n‖ ^ p.toReal) := by
    simpa only [exampleFixedU_def] using summable_inv_weightProd_exampleFixedU (𝕜 := 𝕜) hp_top
  have hsum_v : Summable (fun n : ℕ ↦ 1 / ‖weightProd (exampleNoPerV 𝕜 ε) n‖ ^ p.toReal) :=
    summable_inv_weightProd_exampleNoPerV hp_top hε0 hε_pos
  have hsum_ratio : Summable (fun n : ℕ ↦
      (1 - (1 : ℝ) * (‖weightProd (fun _ : ℕ ↦ (2 : 𝕜)) (n + 1)‖ /
        ‖weightProd (exampleNoPerV 𝕜 ε) (n + 1)‖)) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hε_sum
    have hεn_pos : 0 < ε (n + 1) := hε_pos (n + 1) (Nat.succ_pos n)
    have h1_pos : 0 < 1 + ε (n + 1) := by linarith
    have hu_eq : ‖weightProd (fun _ : ℕ ↦ (2 : 𝕜)) (n + 1)‖ = (2 : ℝ) ^ (n + 1) := by
      rw [← exampleFixedU_def, weightProd_exampleFixedU, norm_pow, RCLike.norm_ofNat]
    have hv_eq : ‖weightProd (exampleNoPerV 𝕜 ε) (n + 1)‖ =
        (2 : ℝ) ^ (n + 1) * (1 + ε (n + 1)) := by
      rw [weightProd_exampleNoPerV hε0 hε_pos, norm_mul, norm_pow, RCLike.norm_ofNat,
        RCLike.norm_ofReal, abs_of_pos h1_pos]
    have h2_ne : ((2 : ℝ) ^ (n + 1)) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hsimp : 1 - (1 : ℝ) * (‖weightProd (fun _ : ℕ ↦ (2 : 𝕜)) (n + 1)‖ /
        ‖weightProd (exampleNoPerV 𝕜 ε) (n + 1)‖) = ε (n + 1) / (1 + ε (n + 1)) := by
      rw [hu_eq, hv_eq, one_mul]
      field_simp [h2_ne, h1_pos.ne']
      ring
    rw [hsimp]
    have hle : ε (n + 1) / (1 + ε (n + 1)) ≤ ε (n + 1) :=
      div_le_self hεn_pos.le (by linarith)
    exact pow_le_pow_left₀ (by positivity) hle 2
  obtain ⟨m_u, m_v, hgu, hgv, hiu, hiv, heq⟩ :=
    (exists_equiv_invariant_gaussianProductLp_iff hp_top hu hv hsum_u hsum_v).mpr
      ⟨1, zero_lt_one, hsum_ratio⟩
  exact ⟨hnoper, ⟨m_u, m_v, hgu, hgv, hiu, hiv, heq⟩,
    not_areOrthogonalOps_of_equiv_gaussianProductLp hp_top hgu hgv hiu hiv heq.1⟩

/-- Unconditional concrete instantiation of the Section 5.3 no-periodic-point example on
$\varepsilon_0 = 0$, $\varepsilon_{n+1} = \frac{1}{n + 1}$ (`exampleNoPerEps`) for
$1 \le p < \infty$. -/
theorem exampleNoPer_concrete (hp_top : p ≠ ∞) :
    ∃ (hu : IsWeightSeq (fun _ : ℕ ↦ (2 : 𝕜)))
      (hv : IsWeightSeq (exampleNoPerV 𝕜 exampleNoPerEps)),
      (¬ ∃ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 ∧
          (∃ d₁ ≥ 1, ((weightedShiftCLM (p := p) (fun _ ↦ 2) hu) ^ d₁) x = x) ∧
          (∃ d₂ ≥ 1, ((weightedShiftCLM (p := p) (exampleNoPerV 𝕜 exampleNoPerEps) hv) ^ d₂) x =
            x)) ∧
        (∃ m_u m_v : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
          IsGaussianProductMeasureOnLp m_u ∧ IsGaussianProductMeasureOnLp m_v ∧
            IsInvariantProbMeasure (weightedShiftCLM (p := p) (fun _ ↦ 2) hu) m_u ∧
            IsInvariantProbMeasure
              (weightedShiftCLM (p := p) (exampleNoPerV 𝕜 exampleNoPerEps) hv) m_v ∧
            m_u ≪ m_v ∧ m_v ≪ m_u) ∧
        ¬ AreOrthogonalOps (⇑(weightedShiftCLM (p := p) (fun _ ↦ 2) hu))
          (⇑(weightedShiftCLM (p := p) (exampleNoPerV 𝕜 exampleNoPerEps) hv)) := by
  have hε0 : exampleNoPerEps 0 = 0 := by rfl
  have hε_pos : ∀ n ≥ 1, 0 < exampleNoPerEps n := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    rw [exampleNoPerEps_succ]
    positivity
  have hε_dec : ∀ n ≥ 1, exampleNoPerEps (n + 1) < exampleNoPerEps n := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
    rw [exampleNoPerEps_succ, exampleNoPerEps_succ]
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.lt_succ_self (m + 1))
  have hε_sum : Summable (fun n : ℕ ↦ (exampleNoPerEps (n + 1)) ^ 2) := by
    have hp2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    refine ((summable_nat_add_iff 1).mpr hp2).congr fun n ↦ ?_
    rw [exampleNoPerEps_succ, one_div, inv_pow]
  have hu : IsWeightSeq (fun _ : ℕ ↦ (2 : 𝕜)) := isWeightSeq_const_two
  have hv : IsWeightSeq (exampleNoPerV 𝕜 exampleNoPerEps) :=
    isWeightSeq_exampleNoPerV hε0 hε_pos hε_dec
  exact ⟨hu, hv, exists_equiv_gaussianProductLp_and_not_orthogonal_exampleNoPer hp_top hε0
    hε_pos hε_dec hε_sum hu hv⟩

end LpExample

end GeneralEps

end NoPeriodicPointExample

/-! ### 7. Unitary Symmetrization (`unitary`) and Unitary Similarity Non-Orthogonality -/

section UnitaryCorollary

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma isOpenPosMeasure_removeZeroAtom_lp {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    [IsProbabilityMeasure m] [m.IsOpenPosMeasure] :
    (removeZeroAtom m).IsOpenPosMeasure ∧ m {0} < 1 := by
  have hp0 : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  let e₀ : lp (fun _ : ℕ ↦ 𝕜) p := lp.single p 0 1
  have he0_ne : e₀ ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : 𝕜) ≠ 0)
      (by simpa [e₀] using congrArg (fun y : lp (fun _ : ℕ ↦ 𝕜) p ↦ y 0) h0)
  have hcompl_open : IsOpen ({0}ᶜ : Set (lp (fun _ : ℕ ↦ 𝕜) p)) := isOpen_compl_singleton
  have hcompl_ne_zero : m {0}ᶜ ≠ 0 := hcompl_open.measure_ne_zero m ⟨e₀, he0_ne⟩
  have hm0_lt : m {0} < 1 := by
    by_contra hge
    have hm0_eq : m {0} = 1 := le_antisymm prob_le_one (not_lt.mp hge)
    have hc0 : m {0}ᶜ = 0 := by
      rw [measure_compl (measurableSet_singleton 0) (measure_ne_top m _), measure_univ, hm0_eq,
        tsub_self]
    exact hcompl_ne_zero hc0
  refine ⟨⟨fun U hU ⟨x, hxU⟩ ↦ ?_⟩, hm0_lt⟩
  have hU_compl_ne : (U ∩ {0}ᶜ).Nonempty := by
    rcases eq_or_ne x 0 with rfl | hx0
    · obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU 0 hxU
      let z : lp (fun _ : ℕ ↦ 𝕜) p := ((r / 2 : ℝ) : 𝕜) • e₀
      have hz_ne : z ≠ 0 :=
        smul_ne_zero (RCLike.ofReal_ne_zero.mpr (half_pos hr_pos).ne') he0_ne
      have hz_ball : z ∈ Metric.ball (0 : lp (fun _ : ℕ ↦ 𝕜) p) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, lp.norm_single hp0, norm_one,
          mul_one, RCLike.norm_ofReal, abs_of_pos (half_pos hr_pos)]
        linarith
      exact ⟨z, hball hz_ball, hz_ne⟩
    · exact ⟨x, hxU, hx0⟩
  have hpos_inter : m (U ∩ {0}ᶜ) ≠ 0 :=
    (hU.inter hcompl_open).measure_ne_zero m hU_compl_ne
  rw [removeZeroAtom_def, smul_apply, smul_eq_mul, Measure.restrict_apply hU.measurableSet]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top m _)) hpos_inter

/-- **Corollary `unitary`** (full Section 6.1 statement): if $1 \le p < \infty$ and
`weightedShiftCLM u hu` on $\ell_p(\mathbb{N}, \mathbb{K})$ admits a non-trivial invariant Borel
probability measure, then there exists a Borel probability measure $m$ on
$\ell_p(\mathbb{N}, \mathbb{K})$ with full support (`IsOpenPosMeasure`, `m.support = Set.univ`, and
`m {0} = 0`) that is a non-trivial invariant probability measure for `weightedShiftCLM v hv` for
every weight sequence $v$ satisfying $\forall n,\, \|v_n\| = \|u_n\|$. -/
theorem exists_isOpenPosMeasure_invariant_norm_eq_of_isNonTrivialInvariantProbMeasure
    (hp_top : p ≠ ∞) {u : ℕ → 𝕜} (hu : IsWeightSeq u)
    (hex : ∃ m₀ : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
      IsNonTrivialInvariantProbMeasure (weightedShiftCLM (p := p) u hu) m₀) :
    ∃ m : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
      IsProbabilityMeasure m ∧ m.IsOpenPosMeasure ∧ m.support = Set.univ ∧ m {0} = 0 ∧
        ∀ (v : ℕ → 𝕜) (hv : IsWeightSeq v), (∀ n, ‖v n‖ = ‖u n‖) →
          IsInvariantProbMeasure (weightedShiftCLM (p := p) v hv) m ∧
            IsNonTrivialInvariantProbMeasure (weightedShiftCLM (p := p) v hv) m := by
  have hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) :=
    (exists_nonTrivialInvariantProbMeasure_weightedShiftCLM_iff hu hp_top).mp hex
  obtain ⟨m_u, hgu, hinv_u⟩ :=
    (exists_invariant_isGaussianProductMeasureOnLp_iff hp_top hu).mpr hsum
  have := hinv_u.isProbabilityMeasure
  obtain ⟨hopen_u, _⟩ :=
    isOpenPosMeasure_and_ergodic_of_isGaussianProductMeasureOnLp hp_top hu hgu hinv_u
  obtain ⟨m', hprob', hopen', _, hmp_all⟩ :=
    exists_isOpenPosMeasure_shift_invariant_of_norm_eq hp_top
      (weightedShiftCLM (p := p) u hu).continuous (weightedShiftCLM_apply u hu)
      hinv_u.measurePreserving
  obtain ⟨hopen_rem, hm'0_lt⟩ := isOpenPosMeasure_removeZeroAtom_lp (m := m')
  let m := removeZeroAtom m'
  have hm0 : m {0} = 0 := removeZeroAtom_zero m'
  have hinv_u_rem : IsInvariantProbMeasure (weightedShiftCLM (p := p) u hu) m :=
    isInvariantProbMeasure_removeZeroAtom (map_zero _)
      ⟨hprob', hmp_all u (fun _ ↦ rfl) _ (weightedShiftCLM_apply u hu)⟩ hm'0_lt
  refine ⟨m, hinv_u_rem.isProbabilityMeasure, hopen_rem, Measure.support_eq_univ, hm0,
    fun v hv hmod ↦ ?_⟩
  have hinv_v : IsInvariantProbMeasure (weightedShiftCLM (p := p) v hv) m :=
    isInvariantProbMeasure_removeZeroAtom (map_zero _)
      ⟨hprob', hmp_all v hmod _ (weightedShiftCLM_apply v hv)⟩ hm'0_lt
  exact ⟨hinv_v,
    isNonTrivialInvariantProbMeasure_iff_measure_zero_lt_one.mpr ⟨hinv_v, by simp [hm0]⟩⟩

/-- Direct deduction from Corollary `unitary`: if $1 \le p < \infty$, `weightedShiftCLM u hu`
admits a non-trivial invariant probability measure, and $\|v_n\| = \|u_n\|$ for all $n$, then
`weightedShiftCLM u hu` and `weightedShiftCLM v hv` are not orthogonal. -/
theorem not_areOrthogonalOps_of_norm_eq_of_isNonTrivialInvariantProbMeasure (hp_top : p ≠ ∞)
    {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hex : ∃ m₀ : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
      IsNonTrivialInvariantProbMeasure (weightedShiftCLM (p := p) u hu) m₀)
    (hmod : ∀ n, ‖v n‖ = ‖u n‖) :
    ¬ AreOrthogonalOps (⇑(weightedShiftCLM (p := p) u hu))
      (⇑(weightedShiftCLM (p := p) v hv)) := by
  obtain ⟨m, hprob, _, _, hm0, hall⟩ :=
    exists_isOpenPosMeasure_invariant_norm_eq_of_isNonTrivialInvariantProbMeasure hp_top hu hex
  intro hortho
  have hms := hortho m m (hall u hu fun _ ↦ rfl).1 (hall v hv hmod).1 hm0 hm0
  exact NeZero.ne m ((Measure.MutuallySingular.self_iff m).mp hms)

/-- One-sided existence form of the Section 7 unitary-similarity consequence: if either
`weightedShiftCLM u hu` or `weightedShiftCLM v hv` ($1 \le p < \infty$) admits a non-trivial
invariant probability measure and the two shifts are isometrically similar, then they are not
orthogonal. -/
theorem not_areOrthogonalOps_of_isometric_conj_of_or (hp_top : p ≠ ∞)
    {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hex : (∃ m : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
        IsNonTrivialInvariantProbMeasure (weightedShiftCLM (p := p) u hu) m) ∨
      (∃ m : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
        IsNonTrivialInvariantProbMeasure (weightedShiftCLM (p := p) v hv) m))
    (hconj : ∃ J : lp (fun _ : ℕ ↦ 𝕜) p ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) p,
      weightedShiftCLM (p := p) v hv =
        J.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((weightedShiftCLM (p := p) u hu).comp
            J.symm.toContinuousLinearEquiv.toContinuousLinearMap)) :
    ¬ AreOrthogonalOps (⇑(weightedShiftCLM (p := p) u hu))
      (⇑(weightedShiftCLM (p := p) v hv)) := by
  have hmod : ∀ n, ‖u n‖ = ‖v n‖ :=
    (isometric_conj_weightedShiftCLM_iff_norm_eq hp_top hu hv).mp hconj
  rcases hex with hex_u | hex_v
  · exact not_areOrthogonalOps_of_norm_eq_of_isNonTrivialInvariantProbMeasure hp_top hu hv
      hex_u fun n ↦ (hmod n).symm
  · exact fun hortho ↦
      not_areOrthogonalOps_of_norm_eq_of_isNonTrivialInvariantProbMeasure hp_top hv hu
        hex_v hmod hortho.symm

/-- **Section 7 unitary-similarity non-orthogonality consequence**: if $1 \le p < \infty$ and
`weightedShiftCLM u hu` and `weightedShiftCLM v hv` on $\ell_p(\mathbb{N}, \mathbb{K})$ admit
non-trivial invariant probability measures and are unitarily/isometrically similar, then they are
not orthogonal. -/
theorem not_areOrthogonalOps_of_isometric_conj_weightedShiftCLM (hp_top : p ≠ ∞)
    {u v : ℕ → 𝕜} (hu : IsWeightSeq u) (hv : IsWeightSeq v)
    (hex_u : ∃ m : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
      IsNonTrivialInvariantProbMeasure (weightedShiftCLM (p := p) u hu) m)
    (hex_v : ∃ m : Measure (lp (fun _ : ℕ ↦ 𝕜) p),
      IsNonTrivialInvariantProbMeasure (weightedShiftCLM (p := p) v hv) m)
    (hconj : ∃ J : lp (fun _ : ℕ ↦ 𝕜) p ≃ₗᵢ[𝕜] lp (fun _ : ℕ ↦ 𝕜) p,
      weightedShiftCLM (p := p) v hv =
        J.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((weightedShiftCLM (p := p) u hu).comp
            J.symm.toContinuousLinearEquiv.toContinuousLinearMap)) :
    ¬ AreOrthogonalOps (⇑(weightedShiftCLM (p := p) u hu))
      (⇑(weightedShiftCLM (p := p) v hv)) := by
  have hmod : ∀ n, ‖u n‖ = ‖v n‖ :=
    (isometric_conj_weightedShiftCLM_iff_norm_eq hp_top hu hv).mp hconj
  have hsum_u : Summable (fun n : ℕ ↦ 1 / ‖weightProd u n‖ ^ p.toReal) :=
    (exists_nonTrivialInvariantProbMeasure_weightedShiftCLM_iff hu hp_top).mp hex_u
  have hsum_v : Summable (fun n : ℕ ↦ 1 / ‖weightProd v n‖ ^ p.toReal) :=
    (exists_nonTrivialInvariantProbMeasure_weightedShiftCLM_iff hv hp_top).mp hex_v
  have hnorm_prod : ∀ n, ‖weightProd u n‖ = ‖weightProd v n‖ := fun n ↦ by
    rw [norm_weightProd, norm_weightProd]
    exact Finset.prod_congr rfl fun k _ ↦ hmod k
  have hsum_eq : Summable (fun n : ℕ ↦
      (1 - (1 : ℝ) * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)) ^ 2) := by
    have hzero : (fun n : ℕ ↦
        (1 - (1 : ℝ) * (‖weightProd u (n + 1)‖ / ‖weightProd v (n + 1)‖)) ^ 2) = fun _ ↦ 0 := by
      ext n
      have hpos : 0 < ‖weightProd v (n + 1)‖ := norm_pos_iff.mpr (hv.weightProd_ne_zero (n + 1))
      rw [hnorm_prod (n + 1), div_self hpos.ne', mul_one, sub_self, zero_pow two_ne_zero]
    rw [hzero]
    exact summable_zero
  obtain ⟨m_u, m_v, hgu, hgv, hiu, hiv, heq⟩ :=
    (exists_equiv_invariant_gaussianProductLp_iff hp_top hu hv hsum_u hsum_v).mpr
      ⟨1, zero_lt_one, hsum_eq⟩
  exact not_areOrthogonalOps_of_equiv_gaussianProductLp hp_top hgu hgv hiu hiv heq.1

end UnitaryCorollary

end Papers.arxiv_2312_13920
