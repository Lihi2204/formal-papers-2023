/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richeek Das, Aaron Jerry Ninan, Adithya Bhaskar, Ajit Rajwade (source paper);
  The Formal Papers contributors (Lean 4 formalization)
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richeek Das, Aaron Jerry Ninan, Adithya
   Bhaskar, Ajit Rajwade, "Performance Bounds for LASSO under Multiplicative Noise: Applications
   to Pooled RT-PCR Testing", arXiv:2305.17429v2 (staged May 27, 2023 source),
   https://arxiv.org/abs/2305.17429v2, DOI: https://doi.org/10.1016/j.sigpro.2023.109233. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2305_17429.Model

import PaperLib.Probability.Concentration.GaussianLinearForm
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Linearized Gaussian Concentration for Multiplicative Log-Normal RT-PCR Lasso

Linearized Gaussian laws and conditional concentration inequalities from Das–Ninan–Bhaskar–Rajwade
(`arXiv:2305.17429v2`), *Performance Bounds for LASSO under Multiplicative LogNormal Noise:
Applications to Pooled RT-PCR Testing*, `supplemental.tex` Sec. 3:

1. **Measurability and product-law disintegration**:
   `Papers.arxiv_2305_17429.measurable_rtPcrLinearizedObs_prod` and internal product-measure
   factorization for `((Matrix.of fun i j ↦ A i j), w)`.
2. **Exact Gaussian law of linear functionals**:
   `Papers.arxiv_2305_17429.hasLaw_dotProduct_rtPcrLinearizedObs`, plus one-sided and two-sided
   measurable matrix-dependent tail bounds
   (`Papers.arxiv_2305_17429.rtPcrLinearized_dotProduct_upper_tail` and
   `Papers.arxiv_2305_17429.rtPcrLinearized_dotProduct_abs_tail`).
3. **High-probability quadratic-form bound**: the `goodNoise` event
   (`Papers.arxiv_2305_17429.rtPcrLinearized_goodNoise_prob_ge`), deterministic quadratic-form
   bound (`Papers.arxiv_2305_17429.rtPcrLinearized_quadForm_le_of_goodNoise`), and probabilistic
   denominator bound (`Papers.arxiv_2305_17429.rtPcrLinearized_quadForm_tail`).
4. **Data-dependent observable concentration**:
   `Papers.arxiv_2305_17429.rtPcrLinearized_ryax_upper_tail`,
   `Papers.arxiv_2305_17429.rtPcrLinearized_ryax_abs_tail`, and constant-matrix `_const`
   specializations.

## Main declarations

* `Papers.arxiv_2305_17429.measurable_rtPcrLinearizedObs_prod`.
* `Papers.arxiv_2305_17429.hasLaw_dotProduct_rtPcrLinearizedObs`,
  `Papers.arxiv_2305_17429.rtPcrLinearized_dotProduct_upper_tail`,
  `Papers.arxiv_2305_17429.rtPcrLinearized_dotProduct_abs_tail`,
  `Papers.arxiv_2305_17429.rtPcrLinearized_goodNoise_prob_ge`,
  `Papers.arxiv_2305_17429.rtPcrLinearized_quadForm_le_of_goodNoise`,
  `Papers.arxiv_2305_17429.rtPcrLinearized_quadForm_tail`,
  `Papers.arxiv_2305_17429.rtPcrLinearized_ryax_upper_tail`,
  `Papers.arxiv_2305_17429.rtPcrLinearized_ryax_abs_tail`,
  `Papers.arxiv_2305_17429.rtPcrLinearized_ryax_upper_tail_const`,
  `Papers.arxiv_2305_17429.rtPcrLinearized_ryax_abs_tail_const`.

## Source correspondence

Corresponds to `supplemental.tex` (Sec. 3):

* `Supplemental Eq. (8)`: `Papers.arxiv_2305_17429.hasLaw_dotProduct_rtPcrLinearizedObs`.
* `Supplemental Eq. (21)`, `Supplemental Eq. (22)`:
  `Papers.arxiv_2305_17429.rtPcrLinearized_dotProduct_upper_tail`,
  `Papers.arxiv_2305_17429.rtPcrLinearized_dotProduct_abs_tail`.
* `Supplemental Eq. (31)`:
  `Papers.arxiv_2305_17429.rtPcrLinearized_goodNoise_prob_ge`,
  `Papers.arxiv_2305_17429.rtPcrLinearized_quadForm_le_of_goodNoise`,
  `Papers.arxiv_2305_17429.rtPcrLinearized_quadForm_tail`.
* `Supplemental Lemma 2`, `Supplemental Eq. (35)`:
  `Papers.arxiv_2305_17429.rtPcrLinearized_ryax_upper_tail`,
  `Papers.arxiv_2305_17429.rtPcrLinearized_ryax_abs_tail`,
  `Papers.arxiv_2305_17429.rtPcrLinearized_ryax_upper_tail_const`,
  `Papers.arxiv_2305_17429.rtPcrLinearized_ryax_abs_tail_const`.

## Formalization Notes

* `Supplemental Eq. (21)`,
  `Supplemental Eq. (35)`: non-strict `≥` on the tail events fails when the conditional variance
  vanishes (`xStar = 0`, `r = 0`, `σ = 0`, or `A *ᵥ xStar = 0`); strict `<` holds unconditionally.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_17429

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory

/-- Joint measurability of `(A, w) ↦ rtPcrLinearizedObs A xStar qA w` on `Matrix m J ℝ × (m → ℝ)`.
-/
theorem measurable_rtPcrLinearizedObs_prod {m J : Type*} [Fintype J]
    (xStar : J → ℝ) (qA : ℝ) :
    Measurable (fun p : Matrix m J ℝ × (m → ℝ) ↦ rtPcrLinearizedObs p.1 xStar qA p.2) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [rtPcrLinearizedObs_apply, Matrix.mulVec, dotProduct]
  have hAx : Measurable (fun p : Matrix m J ℝ × (m → ℝ) ↦ ∑ j : J, p.1 i j * xStar j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      (Matrix.measurable_apply.comp measurable_fst).mul measurable_const
  exact hAx.add ((hAx.mul measurable_const).mul ((measurable_pi_apply i).comp measurable_snd))

section LinearizedGaussianConcentration

private lemma aemeasurable_matrix_of {Ω m J : Type*} [MeasurableSpace Ω] [Finite m] [Finite J]
    {μ : Measure Ω} {A : m → J → Ω → ℝ} (hA : ∀ i j, AEMeasurable (A i j) μ) :
    AEMeasurable (fun ω ↦ Matrix.of fun i j ↦ A i j ω) μ := by
  classical
  let A' : m → J → Ω → ℝ := fun i j ↦ (hA i j).mk (A i j)
  have hmeas : Measurable (fun ω ↦ Matrix.of fun i j ↦ A' i j ω) :=
    Measurable.of_eval_matrix _ fun i j ↦ (hA i j).measurable_mk
  have hae : (fun ω ↦ Matrix.of fun i j ↦ A' i j ω) =ᵐ[μ] (fun ω ↦ Matrix.of fun i j ↦ A i j ω) :=
    (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (hA i j).ae_eq_mk.symm).mono fun ω hω ↦ by
      ext i j; exact hω i j
  exact hmeas.aemeasurable.congr hae

private lemma hasLaw_sum_mul_gaussianReal {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    {μ : Measure Ω} {w : m → Ω → ℝ} (hw_indep : iIndepFun w μ) {m₀ : m → ℝ} {v : m → ℝ≥0}
    (hw_law : ∀ i : m, HasLaw (w i) (gaussianReal (m₀ i) (v i)) μ) (a : m → ℝ) :
    HasLaw (fun ω ↦ ∑ i : m, a i * w i ω)
      (gaussianReal (∑ i : m, a i * m₀ i) (∑ i : m, ⟨(a i) ^ 2, sq_nonneg _⟩ * v i)) μ := by
  classical
  have : IsProbabilityMeasure μ := hw_indep.isProbabilityMeasure
  let Z : m → Ω → ℝ := fun i ω ↦ a i * w i ω
  have hZ_law : ∀ i : m,
      HasLaw (Z i) (gaussianReal (a i * m₀ i) (⟨(a i) ^ 2, sq_nonneg _⟩ * v i)) μ :=
    fun i ↦ gaussianReal_const_mul (hw_law i) (a i)
  have hZ_indep : iIndepFun Z μ :=
    hw_indep.comp (fun i x ↦ a i * x) fun _ ↦ measurable_const.mul measurable_id
  have hsum : ∀ s : Finset m, HasLaw (∑ i ∈ s, Z i)
      (gaussianReal (∑ i ∈ s, a i * m₀ i) (∑ i ∈ s, ⟨(a i) ^ 2, sq_nonneg _⟩ * v i)) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, gaussianReal_zero_var]
      exact hasLaw_dirac_of_ae_eq (.of_forall fun _ ↦ rfl)
    | @insert i s hi ih =>
      have hind := (hZ_indep.indepFun_finsetSum_of_notMem₀
        (fun j ↦ (hZ_law j).aemeasurable) hi).symm
      have hmap := gaussianReal_add_gaussianReal_of_indepFun hind (hZ_law i) ih
      refine ⟨Finset.aemeasurable_sum _ fun j _ ↦ (hZ_law j).aemeasurable, ?_⟩
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
      exact hmap
  have hZ_eq : (fun ω ↦ ∑ i : m, a i * w i ω) = ∑ i : m, Z i := by
    ext ω; simp [Z, Finset.sum_apply]
  rw [hZ_eq]
  exact hsum Finset.univ

/-- Exact Gaussian law of a linear functional of the linearized RT-PCR observation vector:
for fixed `A`, `xStar`, `r`, if `w i ~ N(0, σ^2)` are independent, then
`r ⬝ᵥ rtPcrLinearizedObs A xStar qA w` has law
`N(r ⬝ᵥ (A *ᵥ xStar), (∑ j, r j ^ 2 * (A *ᵥ xStar) j ^ 2) * κ ^ 2)`
where `κ = σ * log (1 + qA)`. -/
theorem hasLaw_dotProduct_rtPcrLinearizedObs {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} (A : Matrix m J ℝ) (xStar : J → ℝ) (r : m → ℝ)
    {qA σ : ℝ} {w : m → Ω → ℝ} (hw_indep : iIndepFun w μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    HasLaw (fun ω ↦ dotProduct r (rtPcrLinearizedObs A xStar qA (fun i ↦ w i ω)))
      (gaussianReal (dotProduct r (A *ᵥ xStar))
        ⟨(∑ j : m, r j ^ 2 * (A *ᵥ xStar) j ^ 2) * (σ * Real.log (1 + qA)) ^ 2,
          by positivity⟩) μ := by
  let a : m → ℝ := fun j ↦ r j * (A *ᵥ xStar) j * Real.log (1 + qA)
  have hsum := hasLaw_sum_mul_gaussianReal hw_indep hw_law a
  have hshift := gaussianReal_const_add hsum (dotProduct r (A *ᵥ xStar))
  have hmean : (∑ j : m, a j * 0) + dotProduct r (A *ᵥ xStar) = dotProduct r (A *ᵥ xStar) := by
    simp [a]
  have hvar : (∑ j : m, ⟨(a j) ^ 2, sq_nonneg _⟩ * ⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) =
      ⟨(∑ j : m, r j ^ 2 * (A *ᵥ xStar) j ^ 2) * (σ * Real.log (1 + qA)) ^ 2, by positivity⟩ := by
    ext
    rw [NNReal.coe_sum]
    simp_rw [show ∀ j : m,
        ((⟨(a j) ^ 2, sq_nonneg _⟩ * ⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) : ℝ) = (a j) ^ 2 * σ ^ 2
      from fun _ ↦ rfl, a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hfun : (fun ω ↦ dotProduct r (rtPcrLinearizedObs A xStar qA (fun i ↦ w i ω))) =
      fun ω ↦ dotProduct r (A *ᵥ xStar) + ∑ j : m, a j * w j ω := by
    ext ω
    simp only [dotProduct, rtPcrLinearizedObs_apply, a, mul_add, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfun]
  rwa [hmean, hvar] at hshift

private lemma map_matrix_pair_eq_prod {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m] [Finite J]
    {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ} {σ : ℝ}
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA_meas : ∀ i j, AEMeasurable (A i j) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    let Φ_A : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let Φ_w : Ω → (m → ℝ) := fun ω i ↦ w i ω
    AEMeasurable (fun ω ↦ (Φ_A ω, Φ_w ω)) μ ∧
      μ.map (fun ω ↦ (Φ_A ω, Φ_w ω)) =
        (μ.map Φ_A).prod (Measure.pi fun _ : m ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
  classical
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  intro Φ_A Φ_w
  let A' : m → J → Ω → ℝ := fun i j ↦ (hA_meas i j).mk (A i j)
  let w' : m → Ω → ℝ := fun i ↦ (hw_law i).aemeasurable.mk (w i)
  have hA'_meas : ∀ i j, Measurable (A' i j) := fun i j ↦ (hA_meas i j).measurable_mk
  have hw'_meas : ∀ i, Measurable (w' i) := fun i ↦ (hw_law i).aemeasurable.measurable_mk
  have hA_ae : ∀ i j, A i j =ᵐ[μ] A' i j := fun i j ↦ (hA_meas i j).ae_eq_mk
  have hw_ae : ∀ i, w i =ᵐ[μ] w' i := fun i ↦ (hw_law i).aemeasurable.ae_eq_mk
  have h_indep' : iIndepFun (Sum.elim (Function.uncurry A') w') μ := by
    refine h_indep.congr ?_
    rintro (⟨i, j⟩ | i)
    · exact hA_ae i j
    · exact hw_ae i
  have hpair' : IndepFun (fun ω (p : m × J) ↦ Function.uncurry A' p ω)
      (fun ω (i : m) ↦ w' i ω) μ :=
    h_indep'.indepFun_fun_sumElim (fun p ↦ hA'_meas p.1 p.2) hw'_meas
  have hmat_meas : Measurable (fun g : m × J → ℝ ↦ Matrix.of fun i j ↦ g (i, j)) :=
    Measurable.of_eval_matrix _ fun i j ↦ measurable_pi_apply (i, j)
  let Φ_A' : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A' i j ω
  let Φ_w' : Ω → (m → ℝ) := fun ω i ↦ w' i ω
  have hpair_mat' : IndepFun Φ_A' Φ_w' μ := hpair'.comp hmat_meas measurable_id
  have hΦA_ae : Φ_A' =ᵐ[μ] Φ_A :=
    (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (hA_ae i j).symm).mono fun ω hω ↦ by
      ext i j; exact hω i j
  have hΦw_ae : Φ_w' =ᵐ[μ] Φ_w :=
    (ae_all_iff.mpr fun i ↦ (hw_ae i).symm).mono fun ω hω ↦ funext hω
  have hpair_mat : IndepFun Φ_A Φ_w μ := hpair_mat'.congr hΦA_ae hΦw_ae
  have hΦA_meas : AEMeasurable Φ_A μ := aemeasurable_matrix_of hA_meas
  have hΦw_meas : AEMeasurable Φ_w μ := aemeasurable_pi_iff.mpr fun i ↦ (hw_law i).aemeasurable
  have hw_indep : iIndepFun w μ := h_indep.precomp (g := Sum.inr) Sum.inr_injective
  have hmap_w : μ.map Φ_w = Measure.pi fun _ : m ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
    rw [hw_indep.map_fun_eq_pi_map fun i ↦ (hw_law i).aemeasurable]
    congr 1; exact funext fun i ↦ (hw_law i).map_eq
  refine ⟨hΦA_meas.prodMk hΦw_meas, ?_⟩
  rw [hpair_mat.map_prod_eq_prod_map_map hΦA_meas hΦw_meas, hmap_w]

private lemma measureReal_preimage_prod_le_of_fiber_le {Ω m J : Type*} [MeasurableSpace Ω]
    [Fintype m] [Finite J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ} {σ C : ℝ}
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA_meas : ∀ i j, AEMeasurable (A i j) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ)
    {S : Set (Matrix m J ℝ × (m → ℝ))} (hS : MeasurableSet S) (hC0 : 0 ≤ C)
    (hfiber : ∀ M : Matrix m J ℝ,
      (Measure.pi fun _ : m ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Prod.mk M ⁻¹' S) ≤ C) :
    μ.real {ω | ((Matrix.of fun i j ↦ A i j ω), (fun i ↦ w i ω)) ∈ S} ≤ C := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  have : IsProbabilityMeasure (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  let γw : Measure (m → ℝ) := Measure.pi fun _ : m ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩
  let Φ_A : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
  let Φ_w : Ω → (m → ℝ) := fun ω i ↦ w i ω
  obtain ⟨hpair_meas, hmap_eq⟩ := map_matrix_pair_eq_prod h_indep hA_meas hw_law
  have hΦA_meas : AEMeasurable Φ_A μ := aemeasurable_matrix_of hA_meas
  have h_meas_eq : μ {ω | (Φ_A ω, Φ_w ω) ∈ S} = (μ.map Φ_A).prod γw S := by
    rw [← hmap_eq, Measure.map_apply_of_aemeasurable hpair_meas hS]; rfl
  have h_lint : (μ.map Φ_A).prod γw S ≤ ENNReal.ofReal C := by
    change (μ.map Φ_A).prod (Measure.pi fun _ : m ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) S ≤
      ENNReal.ofReal C
    rw [Measure.prod_apply hS]
    calc ∫⁻ M, (Measure.pi fun _ : m ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) (Prod.mk M ⁻¹' S)
            ∂(μ.map Φ_A)
        ≤ ∫⁻ _, ENNReal.ofReal C ∂(μ.map Φ_A) := by
          refine lintegral_mono fun M ↦ ?_
          rw [← ofReal_measureReal
            (measure_ne_top (Measure.pi fun _ : m ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) _)]
          exact ENNReal.ofReal_le_ofReal (hfiber M)
      _ = ENNReal.ofReal C := by simp
  rw [Measure.real, h_meas_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h_lint).trans_eq (ENNReal.toReal_ofReal hC0)

private lemma hasLaw_dotProduct_centered_pi {m J : Type*} [Fintype m] [Fintype J]
    (M : Matrix m J ℝ) (xStar : J → ℝ) (r₀ : m → ℝ) (qA σ : ℝ) :
    HasLaw (fun z : m → ℝ ↦ dotProduct r₀ (rtPcrLinearizedObs M xStar qA z - M *ᵥ xStar))
      (gaussianReal 0
        ⟨(∑ i : m, r₀ i ^ 2 * (M *ᵥ xStar) i ^ 2) * (σ * Real.log (1 + qA)) ^ 2,
          by positivity⟩)
      (Measure.pi fun _ : m ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) := by
  have : IsProbabilityMeasure (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  have hind : iIndepFun (fun (i : m) (z : m → ℝ) ↦ z i)
      (Measure.pi fun _ : m ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ i : m, HasLaw (fun z : m → ℝ ↦ z i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
      (Measure.pi fun _ : m ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :=
    fun i ↦ (measurePreserving_eval (fun _ : m ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) i).hasLaw
  have hlin := hasLaw_dotProduct_rtPcrLinearizedObs M xStar r₀ (qA := qA) hind hlaw
  have hsub := gaussianReal_sub_const hlin (dotProduct r₀ (M *ᵥ xStar))
  have hfun : (fun z : m → ℝ ↦ dotProduct r₀ (rtPcrLinearizedObs M xStar qA z - M *ᵥ xStar)) =
      fun z ↦ dotProduct r₀ (rtPcrLinearizedObs M xStar qA z) - dotProduct r₀ (M *ᵥ xStar) := by
    ext z; exact dotProduct_sub _ _ _
  rw [hfun]
  rwa [sub_self] at hsub

private lemma gaussianReal_strict_upper_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 v) μ) {κ s θ : ℝ}
    (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hv : (v : ℝ) = s * κ ^ 2) :
    μ.real {ω | κ * Real.sqrt (2 * θ * s) < Z ω} ≤ Real.exp (-θ) := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  have hsub := hasSubgaussianMGF_of_hasLaw_gaussianReal_zero hZ
  have hτ : κ * Real.sqrt (2 * θ * s) = Real.sqrt (2 * (v : ℝ) * θ) := by
    rw [← Real.sqrt_sq hκ, ← Real.sqrt_mul (sq_nonneg κ), hv]
    congr 1; ring
  rw [hτ]
  rcases eq_zero_or_pos v with rfl | hv_pos
  · have hnull : μ {ω | Real.sqrt (2 * ((0 : ℝ≥0) : ℝ) * θ) < Z ω} = 0 := by
      simp only [NNReal.coe_zero, mul_zero, zero_mul, Real.sqrt_zero]
      exact measure_mono_null (fun ω (hω : 0 < Z ω) ↦ by simpa [lt_irrefl] using hω.ne')
        (ae_iff.mp hsub.ae_eq_zero_of_hasSubgaussianMGF_zero)
    simp only [Measure.real, hnull, ENNReal.toReal_zero]; exact (Real.exp_pos _).le
  · have hsub_le : {ω | Real.sqrt (2 * (v : ℝ) * θ) < Z ω} ⊆
        {ω | Real.sqrt (2 * (v : ℝ) * θ) ≤ Z ω} := fun _ (hω : _ < _) ↦ hω.le
    refine (measureReal_mono hsub_le).trans
      ((hsub.measure_ge_le_of_pos hv_pos (Real.sqrt_nonneg _)).trans_eq ?_)
    have hv_coe : (0 : ℝ) < v := hv_pos
    rw [Real.sq_sqrt (by positivity)]
    congr 1; field_simp [hv_coe.ne']

private lemma gaussianReal_strict_abs_tail_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 v) μ) {κ s θ : ℝ}
    (hκ : 0 ≤ κ) (hθ : 0 ≤ θ) (hv : (v : ℝ) = s * κ ^ 2) :
    μ.real {ω | κ * Real.sqrt (2 * θ * s) < |Z ω|} ≤ 2 * Real.exp (-θ) := by
  have : IsProbabilityMeasure μ := hZ.isProbabilityMeasure
  have hsub := hasSubgaussianMGF_of_hasLaw_gaussianReal_zero hZ
  have hτ : κ * Real.sqrt (2 * θ * s) = Real.sqrt (2 * (v : ℝ) * θ) := by
    rw [← Real.sqrt_sq hκ, ← Real.sqrt_mul (sq_nonneg κ), hv]
    congr 1; ring
  rw [hτ]
  rcases eq_zero_or_pos v with rfl | hv_pos
  · have hnull : μ {ω | Real.sqrt (2 * ((0 : ℝ≥0) : ℝ) * θ) < |Z ω|} = 0 := by
      simpa only [NNReal.coe_zero, mul_zero, zero_mul, Real.sqrt_zero] using
        hsub.measure_abs_pos_eq_zero_of_zero
    simp only [Measure.real, hnull, ENNReal.toReal_zero]
    exact mul_nonneg (by norm_num) (Real.exp_pos _).le
  · have hsub_le : {ω | Real.sqrt (2 * (v : ℝ) * θ) < |Z ω|} ⊆
        {ω | Real.sqrt (2 * (v : ℝ) * θ) ≤ |Z ω|} := fun _ (hω : _ < _) ↦ hω.le
    refine (measureReal_mono hsub_le).trans
      ((hsub.measure_abs_ge_le hv_pos (Real.sqrt_nonneg _)).trans_eq ?_)
    have hv_coe : (0 : ℝ) < v := hv_pos
    rw [Real.sq_sqrt (by positivity)]
    congr 2; field_simp [hv_coe.ne']

/-- Conditional upper-tail concentration (strict `<`) for any measurable matrix-dependent weight
`r : Matrix m J ℝ → m → ℝ`. -/
theorem rtPcrLinearized_dotProduct_upper_tail {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ}
    (r : Matrix m J ℝ → m → ℝ) (hr : Measurable r) (xStar : J → ℝ) {qA σ θ : ℝ}
    (hqA : 0 < qA) (hσ : 0 ≤ σ) (hθ : 0 ≤ θ)
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA_meas : ∀ i j, AEMeasurable (A i j) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    μ.real {ω | κ * Real.sqrt (2 * θ * ∑ i : m, r (Aω ω) i ^ 2 * (Aω ω *ᵥ xStar) i ^ 2) <
        dotProduct (r (Aω ω)) (yω ω - Aω ω *ᵥ xStar)} ≤
      Real.exp (-θ) := by
  intro Aω yω κ
  have hκ : 0 ≤ κ := mul_nonneg hσ (Real.log_nonneg (by linarith))
  let S : Set (Matrix m J ℝ × (m → ℝ)) :=
    {p | κ * Real.sqrt (2 * θ * ∑ i : m, r p.1 i ^ 2 * (p.1 *ᵥ xStar) i ^ 2) <
      dotProduct (r p.1) (rtPcrLinearizedObs p.1 xStar qA p.2 - p.1 *ᵥ xStar)}
  have hS_meas : MeasurableSet S := by
    have hAx : ∀ i : m, Measurable (fun p : Matrix m J ℝ × (m → ℝ) ↦ (p.1 *ᵥ xStar) i) := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        (Matrix.measurable_apply.comp measurable_fst).mul measurable_const
    have hr_i : ∀ i : m, Measurable (fun p : Matrix m J ℝ × (m → ℝ) ↦ r p.1 i) := fun i ↦
      (measurable_pi_apply i).comp (hr.comp measurable_fst)
    have hLHS : Measurable (fun p : Matrix m J ℝ × (m → ℝ) ↦
        κ * Real.sqrt (2 * θ * ∑ i : m, r p.1 i ^ 2 * (p.1 *ᵥ xStar) i ^ 2)) :=
      measurable_const.mul ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        ((hr_i i).pow_const 2).mul ((hAx i).pow_const 2))).sqrt)
    have hRHS : Measurable (fun p : Matrix m J ℝ × (m → ℝ) ↦
        dotProduct (r p.1) (rtPcrLinearizedObs p.1 xStar qA p.2 - p.1 *ᵥ xStar)) := by
      simp only [dotProduct, Pi.sub_apply]
      exact Finset.measurable_sum Finset.univ fun i _ ↦ (hr_i i).mul
        (((measurable_pi_apply i).comp (measurable_rtPcrLinearizedObs_prod xStar qA)).sub (hAx i))
    exact measurableSet_lt hLHS hRHS
  refine measureReal_preimage_prod_le_of_fiber_le h_indep hA_meas hw_law hS_meas
    (Real.exp_pos _).le fun M ↦ ?_
  have hlaw := hasLaw_dotProduct_centered_pi M xStar (r M) qA σ
  have hv : ((⟨(∑ i : m, r M i ^ 2 * (M *ᵥ xStar) i ^ 2) * (σ * Real.log (1 + qA)) ^ 2,
      by positivity⟩ : ℝ≥0) : ℝ) =
      (∑ i : m, r M i ^ 2 * (M *ᵥ xStar) i ^ 2) * κ ^ 2 := rfl
  exact gaussianReal_strict_upper_tail_le hlaw hκ hθ hv

/-- Conditional two-sided tail concentration (strict `<`) for any measurable matrix-dependent
weight `r : Matrix m J ℝ → m → ℝ`. -/
theorem rtPcrLinearized_dotProduct_abs_tail {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ}
    (r : Matrix m J ℝ → m → ℝ) (hr : Measurable r) (xStar : J → ℝ) {qA σ θ : ℝ}
    (hqA : 0 < qA) (hσ : 0 ≤ σ) (hθ : 0 ≤ θ)
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA_meas : ∀ i j, AEMeasurable (A i j) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    μ.real {ω | κ * Real.sqrt (2 * θ * ∑ i : m, r (Aω ω) i ^ 2 * (Aω ω *ᵥ xStar) i ^ 2) <
        |dotProduct (r (Aω ω)) (yω ω - Aω ω *ᵥ xStar)|} ≤
      2 * Real.exp (-θ) := by
  intro Aω yω κ
  have hκ : 0 ≤ κ := mul_nonneg hσ (Real.log_nonneg (by linarith))
  let S : Set (Matrix m J ℝ × (m → ℝ)) :=
    {p | κ * Real.sqrt (2 * θ * ∑ i : m, r p.1 i ^ 2 * (p.1 *ᵥ xStar) i ^ 2) <
      |dotProduct (r p.1) (rtPcrLinearizedObs p.1 xStar qA p.2 - p.1 *ᵥ xStar)|}
  have hS_meas : MeasurableSet S := by
    have hAx : ∀ i : m, Measurable (fun p : Matrix m J ℝ × (m → ℝ) ↦ (p.1 *ᵥ xStar) i) := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        (Matrix.measurable_apply.comp measurable_fst).mul measurable_const
    have hr_i : ∀ i : m, Measurable (fun p : Matrix m J ℝ × (m → ℝ) ↦ r p.1 i) := fun i ↦
      (measurable_pi_apply i).comp (hr.comp measurable_fst)
    have hLHS : Measurable (fun p : Matrix m J ℝ × (m → ℝ) ↦
        κ * Real.sqrt (2 * θ * ∑ i : m, r p.1 i ^ 2 * (p.1 *ᵥ xStar) i ^ 2)) :=
      measurable_const.mul ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        ((hr_i i).pow_const 2).mul ((hAx i).pow_const 2))).sqrt)
    have hRHS : Measurable (fun p : Matrix m J ℝ × (m → ℝ) ↦
        |dotProduct (r p.1) (rtPcrLinearizedObs p.1 xStar qA p.2 - p.1 *ᵥ xStar)|) := by
      refine continuous_abs.measurable.comp ?_
      simp only [dotProduct, Pi.sub_apply]
      exact Finset.measurable_sum Finset.univ fun i _ ↦ (hr_i i).mul
        (((measurable_pi_apply i).comp (measurable_rtPcrLinearizedObs_prod xStar qA)).sub (hAx i))
    exact measurableSet_lt hLHS hRHS
  refine measureReal_preimage_prod_le_of_fiber_le h_indep hA_meas hw_law hS_meas
    (by positivity) fun M ↦ ?_
  have hlaw := hasLaw_dotProduct_centered_pi M xStar (r M) qA σ
  have hv : ((⟨(∑ i : m, r M i ^ 2 * (M *ᵥ xStar) i ^ 2) * (σ * Real.log (1 + qA)) ^ 2,
      by positivity⟩ : ℝ≥0) : ℝ) =
      (∑ i : m, r M i ^ 2 * (M *ᵥ xStar) i ^ 2) * κ ^ 2 := rfl
  exact gaussianReal_strict_abs_tail_le hlaw hκ hθ hv

/-- High-probability lower bound on the `goodNoise` event
`{ω | ∀ i : m, 1 - κ * √(2 * g(θ)) ≤ 1 + Real.log (1 + qA) * w i ω}` (`≥ 1 - exp (-θ)`). -/
theorem rtPcrLinearized_goodNoise_prob_ge {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    {μ : Measure Ω} {w : m → Ω → ℝ} {qA σ θ : ℝ} (hqA : 0 < qA) (hσ : 0 ≤ σ) (hθ : 0 ≤ θ)
    (hw_indep : iIndepFun w μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    let κ : ℝ := σ * Real.log (1 + qA)
    1 - Real.exp (-θ) ≤
      μ.real {ω | ∀ i : m,
        1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) ≤
          1 + Real.log (1 + qA) * w i ω} := by
  intro κ
  have : IsProbabilityMeasure μ := hw_indep.isProbabilityMeasure
  rcases hθ.eq_or_lt with rfl | hθ_pos
  · simp only [neg_zero, Real.exp_zero, sub_self]
    exact measureReal_nonneg
  rcases isEmpty_or_nonempty m with hm_empty | hm_ne
  · have huniv : {ω | ∀ i : m, 1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) ≤
        1 + Real.log (1 + qA) * w i ω} = Set.univ := by
      ext ω; simp [IsEmpty.forall_iff]
    rw [huniv, probReal_univ]
    linarith [Real.exp_pos (-θ)]
  have hlog_pos : 0 < Real.log (1 + qA) := Real.log_pos (by linarith)
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · have hae0 : ∀ i : m, w i =ᵐ[μ] 0 := fun i ↦ by
      have hi := hw_law i
      have hv0 : (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = (0 : ℝ≥0) := Subtype.ext (by norm_num)
      rw [hv0, gaussianReal_zero_var] at hi
      exact hi.ae_eq_of_dirac
    have hae_all : ∀ᵐ ω ∂μ, ∀ i : m, w i ω = 0 := ae_all_iff.mpr hae0
    have hprob1 : μ.real {ω | ∀ i : m,
        1 - (0 * Real.log (1 + qA)) * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) ≤
          1 + Real.log (1 + qA) * w i ω} = 1 := by
      have huniv : ({ω | ∀ i : m,
          1 - (0 * Real.log (1 + qA)) *
              Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) ≤
            1 + Real.log (1 + qA) * w i ω} : Set Ω) =ᵐ[μ] Set.univ := by
        filter_upwards [hae_all] with ω hω
        simp [hω]
      rw [measureReal_congr huniv, probReal_univ]
    change 1 - Real.exp (-θ) ≤ μ.real {ω | ∀ i : m,
      1 - (0 * Real.log (1 + qA)) * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) ≤
        1 + Real.log (1 + qA) * w i ω}
    rw [hprob1]
    linarith [Real.exp_pos (-θ)]
  have hm_pos : 1 ≤ Fintype.card m := Fintype.card_pos
  let gθ : ℝ := surrogateLogThreshold (Fintype.card m) θ
  have hgθ_pos : 0 < gθ := surrogateLogThreshold_pos hm_pos hθ_pos
  let vσ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hvσ_pos : 0 < vσ := by change 0 < σ ^ 2; positivity
  let S₀ : Set ℝ := {x : ℝ | 1 - κ * Real.sqrt (2 * gθ) ≤ 1 + Real.log (1 + qA) * x}
  have hS₀_meas : MeasurableSet S₀ :=
    measurableSet_le measurable_const (measurable_const.add (measurable_const.mul measurable_id))
  have hS₀_eq : S₀ = {x : ℝ | -(σ * Real.sqrt (2 * gθ)) ≤ x} := by
    ext x
    simp only [S₀, Set.mem_ofPred_eq, κ]
    constructor <;> intro hx
    · have h1 : -(σ * Real.sqrt (2 * gθ)) * Real.log (1 + qA) ≤ x * Real.log (1 + qA) := by
        linarith
      exact le_of_mul_le_mul_right h1 hlog_pos
    · have h1 := mul_le_mul_of_nonneg_right hx hlog_pos.le
      linarith
  have hfail_le : (gaussianReal 0 vσ).real S₀ᶜ ≤ Real.exp (-gθ) := by
    have hsub_le : S₀ᶜ ⊆ {x : ℝ | Real.sqrt (2 * (vσ : ℝ) * gθ) ≤ -x} := by
      intro x hx
      rw [Set.mem_compl_iff, hS₀_eq, Set.mem_ofPred_eq, not_le] at hx
      have hsq : Real.sqrt (2 * (vσ : ℝ) * gθ) = σ * Real.sqrt (2 * gθ) := by
        change Real.sqrt (2 * σ ^ 2 * gθ) = σ * Real.sqrt (2 * gθ)
        rw [show 2 * σ ^ 2 * gθ = σ ^ 2 * (2 * gθ) by ring, Real.sqrt_mul (sq_nonneg σ),
          Real.sqrt_sq hσ_pos.le]
      rw [hsq]
      exact le_neg.mp hx.le
    have hsg := hasSubgaussianMGF_of_hasLaw_gaussianReal_zero (HasLaw.id (μ := gaussianReal 0 vσ))
    refine (measureReal_mono hsub_le).trans ?_
    have htail := hsg.neg.measure_ge_le_of_pos hvσ_pos (Real.sqrt_nonneg (2 * (vσ : ℝ) * gθ))
    refine htail.trans_eq ?_
    rw [Real.sq_sqrt (by positivity)]
    congr 1
    have hv_ne : (vσ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hvσ_pos).ne'
    field_simp [hv_ne]
  have hS₀_ge : (1 - Real.exp (-θ)) ^ (1 / (Fintype.card m : ℝ)) ≤ (gaussianReal 0 vσ).real S₀ := by
    have hexp := exp_neg_surrogateLogThreshold hm_pos hθ_pos
    have : IsProbabilityMeasure (gaussianReal 0 vσ) := instIsProbabilityMeasureGaussianReal _ _
    rw [probReal_compl_eq_one_sub₀ hS₀_meas.nullMeasurableSet] at hfail_le
    dsimp only [gθ] at hfail_le
    rw [hexp] at hfail_le
    linarith [hfail_le]
  have hpi : μ.real {ω | ∀ i : m, 1 - κ * Real.sqrt (2 * gθ) ≤ 1 + Real.log (1 + qA) * w i ω} =
      ∏ _i : m, (gaussianReal 0 vσ).real S₀ := by
    have : IsProbabilityMeasure (gaussianReal 0 vσ) := instIsProbabilityMeasureGaussianReal _ _
    have hset : {ω | ∀ i : m, 1 - κ * Real.sqrt (2 * gθ) ≤ 1 + Real.log (1 + qA) * w i ω} =
        {ω | ∀ i : m, w i ω ∈ S₀} := by
      ext ω; simp [S₀]
    have hpi_meas : MeasurableSet {z : m → ℝ | ∀ i : m, z i ∈ S₀} := by
      have h1 : {z : m → ℝ | ∀ i : m, z i ∈ S₀} = Set.univ.pi fun _ : m ↦ S₀ := by ext z; simp
      rw [h1]
      exact MeasurableSet.univ_pi fun _ ↦ hS₀_meas
    rw [hset]
    have hmeas := (hw_indep.hasLaw_pi hw_law).measureReal_eq
      (p := fun z : m → ℝ ↦ ∀ i : m, z i ∈ S₀) hpi_meas
    have hpi_set : {z : m → ℝ | ∀ i : m, z i ∈ S₀} = Set.univ.pi fun _ : m ↦ S₀ := by
      ext z; simp
    rw [hmeas, hpi_set, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  rw [hpi, Finset.prod_const, Finset.card_univ]
  have hbase_nn : 0 ≤ 1 - Real.exp (-θ) := by
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ_pos)]
  have hpow_ge : ((1 - Real.exp (-θ)) ^ (1 / (Fintype.card m : ℝ))) ^ Fintype.card m ≤
      ((gaussianReal 0 vσ).real S₀) ^ Fintype.card m :=
    pow_le_pow_left₀ (Real.rpow_nonneg hbase_nn _) hS₀_ge _
  have hpow_eq : ((1 - Real.exp (-θ)) ^ (1 / (Fintype.card m : ℝ))) ^ Fintype.card m =
      1 - Real.exp (-θ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
    have hm_ne : (Fintype.card m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [one_div_mul_cancel hm_ne, Real.rpow_one]
  exact hpow_eq ▸ hpow_ge

/-- Deterministic quadratic-form bound on the `goodNoise` event: when
`∀ i : m, 1 - φ ≤ 1 + Real.log (1 + qA) * w i` with `φ < 1`, every matrix `A`, weight `r`,
and signal `xStar` satisfies
`∑ i, r i ^ 2 * (A *ᵥ xStar) i ^ 2 ≤ (∑ i, r i ^ 2 * y i ^ 2) / (1 - φ) ^ 2`
and `0 ≤ y i` whenever `0 ≤ (A *ᵥ xStar) i`. -/
lemma rtPcrLinearized_quadForm_le_of_goodNoise {m J : Type*} [Fintype m] [Fintype J]
    (A : Matrix m J ℝ) (xStar : J → ℝ) (r : m → ℝ) {qA φ : ℝ} (w : m → ℝ)
    (hφ : φ < 1) (hw : ∀ i : m, 1 - φ ≤ 1 + Real.log (1 + qA) * w i) :
    let y : m → ℝ := rtPcrLinearizedObs A xStar qA w
    ∑ i : m, r i ^ 2 * (A *ᵥ xStar) i ^ 2 ≤
        (∑ i : m, r i ^ 2 * y i ^ 2) / (1 - φ) ^ 2 ∧
      ∀ i : m, 0 ≤ (A *ᵥ xStar) i → 0 ≤ y i := by
  intro y
  have h1φ_pos : 0 < 1 - φ := sub_pos.mpr hφ
  have hy_eq : ∀ i : m, y i = (A *ᵥ xStar) i * (1 + Real.log (1 + qA) * w i) := fun i ↦ by
    rw [show y i = rtPcrLinearizedObs A xStar qA w i from rfl, rtPcrLinearizedObs_apply]; ring
  have hquad : ∑ i : m, r i ^ 2 * (A *ᵥ xStar) i ^ 2 ≤
      (∑ i : m, r i ^ 2 * y i ^ 2) / (1 - φ) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos h1φ_pos), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq : (1 - φ) ^ 2 ≤ (1 + Real.log (1 + qA) * w i) ^ 2 :=
      pow_le_pow_left₀ h1φ_pos.le (hw i) 2
    rw [hy_eq i, mul_pow]
    calc r i ^ 2 * (A *ᵥ xStar) i ^ 2 * (1 - φ) ^ 2
        ≤ r i ^ 2 * (A *ᵥ xStar) i ^ 2 * (1 + Real.log (1 + qA) * w i) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = r i ^ 2 * ((A *ᵥ xStar) i ^ 2 * (1 + Real.log (1 + qA) * w i) ^ 2) := by ring
  have hnonneg : ∀ i : m, 0 ≤ (A *ᵥ xStar) i → 0 ≤ y i := fun i hAx ↦ by
    rw [hy_eq i]
    exact mul_nonneg hAx (h1φ_pos.le.trans (hw i))
  exact ⟨hquad, hnonneg⟩

/-- High-probability quadratic-form bound (strict `<`) under `κ √(2 g(θ)) < 1`. -/
theorem rtPcrLinearized_quadForm_tail {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype J]
    {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ}
    (r : Matrix m J ℝ → m → ℝ) (xStar : J → ℝ) {qA σ θ : ℝ}
    (hqA : 0 < qA) (hσ : 0 ≤ σ) (hθ : 0 ≤ θ)
    (hA3 : σ * Real.log (1 + qA) * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) < 1)
    (hw_indep : iIndepFun w μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    μ.real {ω | (∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) /
          (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ)) ^ 2 <
        ∑ i : m, r (Aω ω) i ^ 2 * (Aω ω *ᵥ xStar) i ^ 2} ≤
      Real.exp (-θ) := by
  intro Aω yω κ
  have : IsProbabilityMeasure μ := hw_indep.isProbabilityMeasure
  let φ : ℝ := κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ)
  let goodNoise : Set Ω := {ω | ∀ i : m, 1 - φ ≤ 1 + Real.log (1 + qA) * w i ω}
  have hgood_meas : NullMeasurableSet goodNoise μ := by
    have hset : goodNoise = ⋂ i : m, {ω | 1 - φ ≤ 1 + Real.log (1 + qA) * w i ω} := by
      ext ω; simp [goodNoise]
    rw [hset]
    exact NullMeasurableSet.iInter fun i ↦
      ((measurable_const.add (measurable_const.mul measurable_id)).comp_aemeasurable
        (hw_law i).aemeasurable).nullMeasurable measurableSet_Ici
  have hsub : {ω | (∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) / (1 - φ) ^ 2 <
      ∑ i : m, r (Aω ω) i ^ 2 * (Aω ω *ᵥ xStar) i ^ 2} ⊆ goodNoiseᶜ := by
    intro ω hω hgood
    have hdet := (rtPcrLinearized_quadForm_le_of_goodNoise (Aω ω) xStar (r (Aω ω))
      (fun i ↦ w i ω) hA3 hgood).1
    exact hω.not_ge hdet
  refine (measureReal_mono hsub).trans ?_
  rw [probReal_compl_eq_one_sub₀ hgood_meas]
  linarith [rtPcrLinearized_goodNoise_prob_ge hqA hσ hθ hw_indep hw_law]

/-- Data-dependent observable one-sided tail bound (strict `<`) for any measurable
`r : Matrix m J ℝ → m → ℝ`. -/
theorem rtPcrLinearized_ryax_upper_tail {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ}
    (r : Matrix m J ℝ → m → ℝ) (hr : Measurable r) (xStar : J → ℝ) {qA σ θ : ℝ}
    (hqA : 0 < qA) (hσ : 0 ≤ σ) (hθ : 0 ≤ θ)
    (hA3 : σ * Real.log (1 + qA) * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) < 1)
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA_meas : ∀ i j, AEMeasurable (A i j) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    μ.real {ω | Real.sqrt (∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) *
          (κ * Real.sqrt (2 * θ) /
            (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ))) <
        dotProduct (r (Aω ω)) (yω ω - Aω ω *ᵥ xStar)} ≤
      2 * Real.exp (-θ) := by
  intro Aω yω κ
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let φ : ℝ := κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ)
  have h1φ_pos : 0 < 1 - φ := sub_pos.mpr hA3
  have hκ : 0 ≤ κ := mul_nonneg hσ (Real.log_nonneg (by linarith))
  let B₁ : Set Ω :=
    {ω | κ * Real.sqrt (2 * θ * ∑ i : m, r (Aω ω) i ^ 2 * (Aω ω *ᵥ xStar) i ^ 2) <
      dotProduct (r (Aω ω)) (yω ω - Aω ω *ᵥ xStar)}
  let B₂ : Set Ω :=
    {ω | (∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) / (1 - φ) ^ 2 <
      ∑ i : m, r (Aω ω) i ^ 2 * (Aω ω *ᵥ xStar) i ^ 2}
  have hsub : {ω | Real.sqrt (∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) *
      (κ * Real.sqrt (2 * θ) / (1 - φ)) <
      dotProduct (r (Aω ω)) (yω ω - Aω ω *ᵥ xStar)} ⊆ B₁ ∪ B₂ := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, B₁, B₂, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have hsqrt_le : Real.sqrt (2 * θ * ∑ i : m, r (Aω ω) i ^ 2 * (Aω ω *ᵥ xStar) i ^ 2) ≤
        Real.sqrt (∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) * Real.sqrt (2 * θ) / (1 - φ) := by
      have hrad : 2 * θ * ∑ i : m, r (Aω ω) i ^ 2 * (Aω ω *ᵥ xStar) i ^ 2 ≤
          2 * θ * ((∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) / (1 - φ) ^ 2) :=
        mul_le_mul_of_nonneg_left hnot.2 (by positivity)
      calc Real.sqrt (2 * θ * ∑ i : m, r (Aω ω) i ^ 2 * (Aω ω *ᵥ xStar) i ^ 2)
          ≤ Real.sqrt (2 * θ * ((∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) / (1 - φ) ^ 2)) :=
            Real.sqrt_le_sqrt hrad
        _ = Real.sqrt ((∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) * (2 * θ) / (1 - φ) ^ 2) := by
            congr 1; ring
        _ = Real.sqrt (∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) * Real.sqrt (2 * θ) / (1 - φ) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)),
              Real.sqrt_sq h1φ_pos.le]
    have hle : dotProduct (r (Aω ω)) (yω ω - Aω ω *ᵥ xStar) ≤
        Real.sqrt (∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) * (κ * Real.sqrt (2 * θ) / (1 - φ)) :=
      hnot.1.trans ((mul_le_mul_of_nonneg_left hsqrt_le hκ).trans_eq (by ring))
    exact hω.not_ge hle
  have hw_indep : iIndepFun w μ := h_indep.precomp (g := Sum.inr) Sum.inr_injective
  calc μ.real {ω | Real.sqrt (∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) *
          (κ * Real.sqrt (2 * θ) / (1 - φ)) <
          dotProduct (r (Aω ω)) (yω ω - Aω ω *ᵥ xStar)}
      ≤ μ.real (B₁ ∪ B₂) := measureReal_mono hsub
    _ ≤ μ.real B₁ + μ.real B₂ := measureReal_union_le _ _
    _ ≤ Real.exp (-θ) + Real.exp (-θ) := add_le_add
        (rtPcrLinearized_dotProduct_upper_tail r hr xStar hqA hσ hθ h_indep hA_meas hw_law)
        (rtPcrLinearized_quadForm_tail r xStar hqA hσ hθ hA3 hw_indep hw_law)
    _ = 2 * Real.exp (-θ) := by ring

/-- Data-dependent observable two-sided tail bound (strict `<`) for any measurable
`r : Matrix m J ℝ → m → ℝ`. -/
theorem rtPcrLinearized_ryax_abs_tail {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m] [Fintype J]
    {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ}
    (r : Matrix m J ℝ → m → ℝ) (hr : Measurable r) (xStar : J → ℝ) {qA σ θ : ℝ}
    (hqA : 0 < qA) (hσ : 0 ≤ σ) (hθ : 0 ≤ θ)
    (hA3 : σ * Real.log (1 + qA) * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) < 1)
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA_meas : ∀ i j, AEMeasurable (A i j) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    μ.real {ω | Real.sqrt (∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) *
          (κ * Real.sqrt (2 * θ) /
            (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ))) <
        |dotProduct (r (Aω ω)) (yω ω - Aω ω *ᵥ xStar)|} ≤
      3 * Real.exp (-θ) := by
  intro Aω yω κ
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  let φ : ℝ := κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ)
  have h1φ_pos : 0 < 1 - φ := sub_pos.mpr hA3
  have hκ : 0 ≤ κ := mul_nonneg hσ (Real.log_nonneg (by linarith))
  let B₁ : Set Ω :=
    {ω | κ * Real.sqrt (2 * θ * ∑ i : m, r (Aω ω) i ^ 2 * (Aω ω *ᵥ xStar) i ^ 2) <
      |dotProduct (r (Aω ω)) (yω ω - Aω ω *ᵥ xStar)|}
  let B₂ : Set Ω :=
    {ω | (∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) / (1 - φ) ^ 2 <
      ∑ i : m, r (Aω ω) i ^ 2 * (Aω ω *ᵥ xStar) i ^ 2}
  have hsub : {ω | Real.sqrt (∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) *
      (κ * Real.sqrt (2 * θ) / (1 - φ)) <
      |dotProduct (r (Aω ω)) (yω ω - Aω ω *ᵥ xStar)|} ⊆ B₁ ∪ B₂ := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, B₁, B₂, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    have hsqrt_le : Real.sqrt (2 * θ * ∑ i : m, r (Aω ω) i ^ 2 * (Aω ω *ᵥ xStar) i ^ 2) ≤
        Real.sqrt (∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) * Real.sqrt (2 * θ) / (1 - φ) := by
      have hrad : 2 * θ * ∑ i : m, r (Aω ω) i ^ 2 * (Aω ω *ᵥ xStar) i ^ 2 ≤
          2 * θ * ((∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) / (1 - φ) ^ 2) :=
        mul_le_mul_of_nonneg_left hnot.2 (by positivity)
      calc Real.sqrt (2 * θ * ∑ i : m, r (Aω ω) i ^ 2 * (Aω ω *ᵥ xStar) i ^ 2)
          ≤ Real.sqrt (2 * θ * ((∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) / (1 - φ) ^ 2)) :=
            Real.sqrt_le_sqrt hrad
        _ = Real.sqrt ((∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) * (2 * θ) / (1 - φ) ^ 2) := by
            congr 1; ring
        _ = Real.sqrt (∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) * Real.sqrt (2 * θ) / (1 - φ) := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul
              (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)),
              Real.sqrt_sq h1φ_pos.le]
    have hle : |dotProduct (r (Aω ω)) (yω ω - Aω ω *ᵥ xStar)| ≤
        Real.sqrt (∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) * (κ * Real.sqrt (2 * θ) / (1 - φ)) :=
      hnot.1.trans ((mul_le_mul_of_nonneg_left hsqrt_le hκ).trans_eq (by ring))
    exact hω.not_ge hle
  have hw_indep : iIndepFun w μ := h_indep.precomp (g := Sum.inr) Sum.inr_injective
  calc μ.real {ω | Real.sqrt (∑ i : m, r (Aω ω) i ^ 2 * yω ω i ^ 2) *
          (κ * Real.sqrt (2 * θ) / (1 - φ)) <
          |dotProduct (r (Aω ω)) (yω ω - Aω ω *ᵥ xStar)|}
      ≤ μ.real (B₁ ∪ B₂) := measureReal_mono hsub
    _ ≤ μ.real B₁ + μ.real B₂ := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-θ) + Real.exp (-θ) := add_le_add
        (rtPcrLinearized_dotProduct_abs_tail r hr xStar hqA hσ hθ h_indep hA_meas hw_law)
        (rtPcrLinearized_quadForm_tail r xStar hqA hσ hθ hA3 hw_indep hw_law)
    _ = 3 * Real.exp (-θ) := by ring

/-- Constant-matrix specialization of `rtPcrLinearized_ryax_upper_tail` for the `l`-th column
of a deterministic matrix `R : Matrix m J ℝ`. -/
theorem rtPcrLinearized_ryax_upper_tail_const {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ} (R : Matrix m J ℝ) (l : J)
    (xStar : J → ℝ) {qA σ θ : ℝ} (hqA : 0 < qA) (hσ : 0 ≤ σ) (hθ : 0 ≤ θ)
    (hA3 : σ * Real.log (1 + qA) * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) < 1)
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA_meas : ∀ i j, AEMeasurable (A i j) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    μ.real {ω | Real.sqrt (∑ i : m, R i l ^ 2 * yω ω i ^ 2) *
          (κ * Real.sqrt (2 * θ) /
            (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ))) <
        (Rᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) l} ≤
      2 * Real.exp (-θ) :=
  rtPcrLinearized_ryax_upper_tail (fun _ i ↦ R i l) measurable_const xStar hqA hσ hθ hA3
    h_indep hA_meas hw_law

/-- Constant-matrix specialization of `rtPcrLinearized_ryax_abs_tail` for the `l`-th column of
a deterministic matrix `R : Matrix m J ℝ`. -/
theorem rtPcrLinearized_ryax_abs_tail_const {Ω m J : Type*} [MeasurableSpace Ω] [Fintype m]
    [Fintype J] {μ : Measure Ω} {A : m → J → Ω → ℝ} {w : m → Ω → ℝ} (R : Matrix m J ℝ) (l : J)
    (xStar : J → ℝ) {qA σ θ : ℝ} (hqA : 0 < qA) (hσ : 0 ≤ σ) (hθ : 0 ≤ θ)
    (hA3 : σ * Real.log (1 + qA) * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ) < 1)
    (h_indep : iIndepFun (Sum.elim (Function.uncurry A) w) μ)
    (hA_meas : ∀ i j, AEMeasurable (A i j) μ)
    (hw_law : ∀ i, HasLaw (w i) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) μ) :
    let Aω : Ω → Matrix m J ℝ := fun ω ↦ Matrix.of fun i j ↦ A i j ω
    let yω : Ω → m → ℝ := fun ω ↦ rtPcrLinearizedObs (Aω ω) xStar qA (fun i ↦ w i ω)
    let κ : ℝ := σ * Real.log (1 + qA)
    μ.real {ω | Real.sqrt (∑ i : m, R i l ^ 2 * yω ω i ^ 2) *
          (κ * Real.sqrt (2 * θ) /
            (1 - κ * Real.sqrt (2 * surrogateLogThreshold (Fintype.card m) θ))) <
        |(Rᵀ *ᵥ (yω ω - Aω ω *ᵥ xStar)) l|} ≤
      3 * Real.exp (-θ) :=
  rtPcrLinearized_ryax_abs_tail (fun _ i ↦ R i l) measurable_const xStar hqA hσ hθ hA3
    h_indep hA_meas hw_law

end LinearizedGaussianConcentration

end Papers.arxiv_2305_17429

end
