module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Parzer, Peter Filzmoser, Laura
   Vana-Gür, "Sparse Data-Driven Random Projection in Regression for High-Dimensional Data",
   arXiv:2312.00130 (v1), https://arxiv.org/abs/2312.00130, DOI:
   https://doi.org/10.52933/jdssv.v5i5.138. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2312_00130.Defs
public import Papers.arxiv_2312_00130.RandomSignError
public import Papers.arxiv_2312_00130.WishartPrediction

import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2312_00130.BinomialMoments
import Papers.arxiv_2312_00130.RidgeAndProjection

/-!
# Main Theorem 1, Intercept Invariance, Non-Vacuity, and Errata Witnesses (`arXiv:2312.00130v1`)

This module proves Theorem 1 of *Sparse Data-Driven Random Projection in Regression for
High-Dimensional Data* (Parzer, Filzmoser, Vana-Gür, `arXiv:2312.00130v1`) over the full joint
probability space of random projections and Gaussian regression data, both under Definition 1's
conditional surjective hash law (`surjectiveHashMeasure`) and under the unconditional i.i.d. hash
law (`Matrix.countSketchHashMeasure`) with empty rows discarded (`effectiveCWMatrix`). It also
establishes intercept-centering invariance (Remark 2 item 2), a joint non-vacuity witness on a
non-diagonal compound-symmetry model, and concrete Case-1 counterexamples showing that positivity
of `cTh1Main` requires `2 * m < p` (whereas `cTh1Sharp` is positive unconditionally for
`m < n - 1 < p`).

## Main declarations

- `Papers.arxiv_2312_00130.integrable_predSqError_rs_surjective`,
  `integrable_predSqError_pt_surjective`, `integrable_predSqError_rs_iid`,
  `integrable_predSqError_pt_iid`: joint product-measure integrability of squared prediction error.
- `Papers.arxiv_2312_00130.theorem1_surjective_sharp`, `theorem1_surjective`,
  `theorem1_surjective_pos_of_two_mul_lt`, `theorem1_surjective_asymptotic`: Theorem 1 under
  `surjectiveHashMeasure` (`rank(B) = m`).
- `Papers.arxiv_2312_00130.theorem1_iid_discard_sharp`, `theorem1_iid_discard`,
  `theorem1_iid_discard_pos_of_two_mul_lt`, `theorem1_iid_discard_asymptotic`: Theorem 1 under
  `Matrix.countSketchHashMeasure` with empty-bin compression (`effectiveCWMatrix`).
- `Papers.arxiv_2312_00130.centered_intercept_prediction_eq`,
  `intercept_projectedOlsPred_eq`: Remark 2 item 2 intercept-centering invariance.
- `Papers.arxiv_2312_00130.theorem1_joint_nonvacuity_witness`: non-degenerate joint witness for
  all standing and regime hypotheses.
- `Papers.arxiv_2312_00130.theorem1_cTh1Main_not_pos_without_two_mul_lt`,
  `theorem1_cTh1WithExactRem_not_pos_without_two_mul_lt`: Case-1 counterexamples showing `cTh1Main`
  can be negative when `m ≥ p / 2` despite `m < n - 1 < p`.

## Source correspondence

From `ArxivParzerSPAR.tex` (`arXiv:2312.00130v1`):

- `Theorem 1` (`\label{theorem:1}`, `L340-362`, proof `\label{proof:Th1}`, `L997-1101`):
  `theorem1_surjective_sharp`, `theorem1_surjective`, `theorem1_surjective_asymptotic`,
  `theorem1_iid_discard_sharp`, `theorem1_iid_discard`, `theorem1_iid_discard_asymptotic`.
- `Remark 2` item 2 (`\label{rem:ProofTh1}`, `L1111-1112`): `centered_intercept_prediction_eq`,
  `intercept_projectedOlsPred_eq`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix Topology

namespace Papers.arxiv_2312_00130

/-! ### Joint Product-Space Measurability and Integrability -/

section JointIntegrability

private lemma optimization_smallestEigenvalue_pos {p : ℕ} [NeZero p]
    {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosDef) :
    0 < Optimization.smallestEigenvalue covMat hCov.1 :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hCov.eigenvalues_pos i

private lemma measurable_prod_of_finite_left {α β γ : Type*} [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α → β → γ} (hf : ∀ a : α, Measurable (f a)) :
    Measurable fun p : α × β ↦ f p.1 p.2 := by
  intro s hs
  rw [show (fun p : α × β ↦ f p.1 p.2) ⁻¹' s = ⋃ a : α, ({a} : Set α) ×ˢ ((f a) ⁻¹' s) by
    ext ⟨a, b⟩; simp]
  exact MeasurableSet.iUnion fun a ↦ (measurableSet_singleton a).prod (hf a hs)

private lemma measurable_countSketchMatrix_const_h {m p : ℕ} (h : Fin p → Fin m) :
    Measurable fun d : Fin p → ℝ ↦ Matrix.countSketchMatrix h d := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.countSketchMatrix_apply]
  split_ifs
  · exact measurable_pi_apply j
  · exact measurable_const

private lemma measurable_countSketchMatrix_proportionalDiag {m p : ℕ} (h : Fin p → Fin m)
    (β : Fin p → ℝ) (c : ℝ) :
    Measurable fun s : Fin m → ℝ ↦ Matrix.countSketchMatrix h (proportionalDiag h β c s) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.countSketchMatrix_apply, proportionalDiag_def]
  split_ifs <;> fun_prop

private lemma measurable_effectiveCWMatrix_const_h {m p : ℕ} (h : Fin p → Fin m) :
    Measurable fun d : Fin p → ℝ ↦ effectiveCWMatrix h d := by
  simp only [effectiveCWMatrix_def]
  exact measurable_countSketchMatrix_const_h (effectiveMap h)

private lemma measurable_effectiveCWMatrix_proportionalDiag {m p : ℕ} (h : Fin p → Fin m)
    (β : Fin p → ℝ) (c : ℝ) :
    Measurable fun s : Fin m → ℝ ↦ effectiveCWMatrix h (proportionalDiag h β c s) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [effectiveCWMatrix_def, Matrix.countSketchMatrix_apply, proportionalDiag_def]
  split_ifs <;> fun_prop

private lemma measurable_predSqError_of_measurable {k n p : ℕ} {α : Type*} [MeasurableSpace α]
    {Φ : α → Matrix (Fin k) (Fin p) ℝ} (hΦ : Measurable Φ) (β : Fin p → ℝ) :
    Measurable fun q : α × (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) ×
        EuclideanSpace ℝ (Fin p) × ℝ ↦
      predSqError (Φ q.1) β q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  simp_rw [predSqError_def, projectedOlsPred_def, multipleOlsEstimate_def, gramMatrix_def]
  fun_prop

private lemma integrable_prod_of_ae_mem_finset {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace Ω] {μ : Measure α} [IsFiniteMeasure μ]
    {ν : Measure Ω} [SFinite ν] {S : Finset α} (hS : ∀ᵐ a ∂μ, a ∈ S)
    {f : α → Ω → ℝ} (hf_meas : Measurable fun p : α × Ω ↦ f p.1 p.2)
    (hf_int : ∀ a ∈ S, Integrable (fun ω ↦ f a ω) ν) :
    Integrable (fun p : α × Ω ↦ f p.1 p.2) (μ.prod ν) := by
  classical
  rw [integrable_prod_iff hf_meas.aestronglyMeasurable]
  refine ⟨hS.mono fun a ha ↦ hf_int a ha, ?_⟩
  let g : α → ℝ := fun a ↦ ∫ ω, ‖f a ω‖ ∂ν
  have hg_sum : Integrable (∑ a ∈ S, Set.indicator {a} (fun _ ↦ g a)) μ :=
    MeasureTheory.integrable_finsetSum' S fun a _ ↦
      (integrable_const (g a)).indicator (measurableSet_singleton a)
  refine hg_sum.congr ?_
  filter_upwards [hS] with a ha
  simp [Finset.sum_apply, ha, g]

private lemma ae_mem_prod_finset {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {S₁ : Finset α₁} {S₂ : Finset α₂} (h₁ : ∀ᵐ a₁ ∂μ₁, a₁ ∈ S₁)
    (h₂ : ∀ᵐ a₂ ∂μ₂, a₂ ∈ S₂) :
    ∀ᵐ p ∂(μ₁.prod μ₂), p ∈ S₁ ×ˢ S₂ := by
  have h1' : ∀ᵐ p : α₁ × α₂ ∂(μ₁.prod μ₂), p.1 ∈ S₁ :=
    measurePreserving_fst.quasiMeasurePreserving.ae h₁
  have h2' : ∀ᵐ p : α₁ × α₂ ∂(μ₁.prod μ₂), p.2 ∈ S₂ :=
    measurePreserving_snd.quasiMeasurePreserving.ae h₂
  filter_upwards [h1', h2'] with p hp1 hp2
  exact Finset.mem_product.mpr ⟨hp1, hp2⟩

private lemma ae_mem_pmOne_finset_countSketchSign (p : ℕ) :
    ∀ᵐ d : Fin p → ℝ ∂Matrix.countSketchSignMeasure p,
      d ∈ Fintype.piFinset fun _ : Fin p ↦ ({-1, 1} : Finset ℝ) := by
  filter_upwards [ae_mem_pmOne_countSketchSignMeasure p] with d hd
  exact Fintype.mem_piFinset.mpr fun j ↦ by simpa using hd j

private lemma ae_mem_surjective_finset (m p : ℕ) :
    ∀ᵐ h : Fin p → Fin m ∂surjectiveHashMeasure m p,
      h ∈ Finset.univ.filter fun h : Fin p → Fin m ↦ Function.Surjective h := by
  filter_upwards [ae_surjective_surjectiveHashMeasure m p] with h hh
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩

private lemma predSqError_countSketch_measurable {m n p : ℕ} (β : Fin p → ℝ) :
    Measurable fun x : ((Fin p → Fin m) × (Fin p → ℝ)) ×
        (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ ↦
      predSqError (Matrix.countSketchMatrix x.1.1 x.1.2) β x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hm : Measurable fun y : (Fin p → Fin m) × (Fin p → ℝ) ×
        (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ ↦
      predSqError (Matrix.countSketchMatrix y.1 y.2.1) β
        y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 :=
    measurable_prod_of_finite_left fun h ↦
      measurable_predSqError_of_measurable (measurable_countSketchMatrix_const_h h) β
  exact hm.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

private lemma predSqError_countSketch_prop_measurable {m n p : ℕ} (β : Fin p → ℝ) (c : ℝ) :
    Measurable fun x : ((Fin p → Fin m) × (Fin m → ℝ)) ×
        (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ ↦
      predSqError (Matrix.countSketchMatrix x.1.1 (proportionalDiag x.1.1 β c x.1.2)) β
        x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hm : Measurable fun y : (Fin p → Fin m) × (Fin m → ℝ) ×
        (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ ↦
      predSqError (Matrix.countSketchMatrix y.1 (proportionalDiag y.1 β c y.2.1)) β
        y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 :=
    measurable_prod_of_finite_left fun h ↦
      measurable_predSqError_of_measurable (measurable_countSketchMatrix_proportionalDiag h β c) β
  exact hm.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

private lemma predSqError_effective_measurable {m n p : ℕ} (β : Fin p → ℝ) :
    Measurable fun x : ((Fin p → Fin m) × (Fin p → ℝ)) ×
        (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ ↦
      predSqError (effectiveCWMatrix x.1.1 x.1.2) β x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hm : Measurable fun y : (Fin p → Fin m) × (Fin p → ℝ) ×
        (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ ↦
      predSqError (effectiveCWMatrix y.1 y.2.1) β
        y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 :=
    measurable_prod_of_finite_left fun h ↦
      measurable_predSqError_of_measurable (measurable_effectiveCWMatrix_const_h h) β
  exact hm.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

private lemma predSqError_effective_prop_measurable {m n p : ℕ} (β : Fin p → ℝ) (c : ℝ) :
    Measurable fun x : ((Fin p → Fin m) × (Fin m → ℝ)) ×
        (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ ↦
      predSqError (effectiveCWMatrix x.1.1 (proportionalDiag x.1.1 β c x.1.2)) β
        x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hm : Measurable fun y : (Fin p → Fin m) × (Fin m → ℝ) ×
        (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ ↦
      predSqError (effectiveCWMatrix y.1 (proportionalDiag y.1 β c y.2.1)) β
        y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2 :=
    measurable_prod_of_finite_left fun h ↦
      measurable_predSqError_of_measurable (measurable_effectiveCWMatrix_proportionalDiag h β c) β
  exact hm.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

private lemma posDef_countSketchMatrix_rademacher {m p : ℕ} {h : Fin p → Fin m} (hh : h.Surjective)
    {d : Fin p → ℝ} (hd : ∀ j, d j = -1 ∨ d j = 1) :
    (Matrix.countSketchMatrix h d * (Matrix.countSketchMatrix h d)ᵀ).PosDef := by
  refine posDef_countSketchMatrix_mul_transpose h d fun i ↦ ?_
  obtain ⟨k₀, hk₀⟩ := hh i
  have hsq : ∀ k, d k ^ 2 = 1 := fun k ↦ by rcases hd k with h1 | h1 <;> simp [h1]
  have hk₀_mem : k₀ ∈ fiber h i := (mem_fiber_iff h i k₀).mpr hk₀
  exact lt_of_lt_of_le (by rw [hsq k₀]; exact zero_lt_one)
    (Finset.single_le_sum (fun k _ ↦ sq_nonneg (d k)) hk₀_mem)

private lemma posDef_effectiveCWMatrix_rademacher {m p : ℕ} (h : Fin p → Fin m)
    {d : Fin p → ℝ} (hd : ∀ j, d j = -1 ∨ d j = 1) :
    (effectiveCWMatrix h d * (effectiveCWMatrix h d)ᵀ).PosDef := by
  refine posDef_effectiveCWMatrix_mul_transpose h d fun i hi ↦ ?_
  rw [effectiveImage_def, Finset.mem_image] at hi
  obtain ⟨k₀, _, rfl⟩ := hi
  have hsq : ∀ k, d k ^ 2 = 1 := fun k ↦ by rcases hd k with h1 | h1 <;> simp [h1]
  exact lt_of_lt_of_le (by rw [hsq k₀]; exact zero_lt_one)
    (Finset.single_le_sum (fun k _ ↦ sq_nonneg (d k)) (mem_fiber_self h k₀))

private lemma posDef_countSketchMatrix_proportionalDiag {m p : ℕ} {h : Fin p → Fin m}
    (hh : h.Surjective) {β : Fin p → ℝ} (hβ : β ≠ 0) {c : ℝ} (hc : c ≠ 0) {s : Fin m → ℝ}
    (hs : ∀ i, s i = -1 ∨ s i = 1) :
    (Matrix.countSketchMatrix h (proportionalDiag h β c s) *
        (Matrix.countSketchMatrix h (proportionalDiag h β c s))ᵀ).PosDef := by
  refine posDef_countSketchMatrix_mul_transpose h _ fun i ↦ ?_
  obtain ⟨k₀, hk₀⟩ := hh i
  have hs_ne : ∀ i, s i ≠ 0 := fun i ↦ by rcases hs i with h1 | h1 <;> simp [h1]
  exact proportionalDiag_fiber_sum_sq_pos h hβ hc hs_ne ⟨k₀, (mem_fiber_iff h i k₀).mpr hk₀⟩

private lemma posDef_effectiveCWMatrix_proportionalDiag {m p : ℕ} (h : Fin p → Fin m)
    {β : Fin p → ℝ} (hβ : β ≠ 0) {c : ℝ} (hc : c ≠ 0) {s : Fin m → ℝ}
    (hs : ∀ i, s i = -1 ∨ s i = 1) :
    (effectiveCWMatrix h (proportionalDiag h β c s) *
        (effectiveCWMatrix h (proportionalDiag h β c s))ᵀ).PosDef := by
  refine posDef_effectiveCWMatrix_mul_transpose h _ fun i hi ↦ ?_
  rw [effectiveImage_def, Finset.mem_image] at hi
  obtain ⟨k₀, _, rfl⟩ := hi
  have hs_ne : ∀ i, s i ≠ 0 := fun i ↦ by rcases hs i with h1 | h1 <;> simp [h1]
  exact proportionalDiag_fiber_sum_sq_pos h hβ hc hs_ne ⟨k₀, mem_fiber_self h k₀⟩

/-- Joint product-space integrability of `predSqError` for the random-sign CW projection under
`surjectiveHashMeasure`. -/
theorem integrable_predSqError_rs_surjective {m n p : ℕ} (hm : 1 ≤ m) (hmn : m + 1 < n)
    (hnp : n < p) {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosDef)
    {noiseLaw : Measure ℝ} [IsProbabilityMeasure noiseLaw] (hnoise_mem : MemLp id 2 noiseLaw)
    (hnoise_mean : ∫ e, e ∂noiseLaw = 0) (β : Fin p → ℝ) :
    Integrable (fun x : ((Fin p → Fin m) × (Fin p → ℝ)) ×
        (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ ↦
      predSqError (Matrix.countSketchMatrix x.1.1 x.1.2) β x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (((surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure p)).prod
        (jointDataMeasure covMat noiseLaw n)) := by
  classical
  have : IsProbabilityMeasure (surjectiveHashMeasure m p) :=
    isProbabilityMeasure_surjectiveHashMeasure hm (by omega)
  let S₁ := Finset.univ.filter fun h : Fin p → Fin m ↦ Function.Surjective h
  let S₂ := Fintype.piFinset fun _ : Fin p ↦ ({-1, 1} : Finset ℝ)
  refine integrable_prod_of_ae_mem_finset (S := S₁ ×ˢ S₂)
    (f := fun (a : (Fin p → Fin m) × (Fin p → ℝ))
        (ω : (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) ×
          EuclideanSpace ℝ (Fin p) × ℝ) ↦
      predSqError (Matrix.countSketchMatrix a.1 a.2) β ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)
    (ae_mem_prod_finset (ae_mem_surjective_finset m p) (ae_mem_pmOne_finset_countSketchSign p))
    (predSqError_countSketch_measurable β) ?_
  intro hd hhd
  rcases Finset.mem_product.mp hhd with ⟨hh, hd'⟩
  have hsurj : hd.1.Surjective := (Finset.mem_filter.mp hh).2
  have hpm : ∀ j, hd.2 j = -1 ∨ hd.2 j = 1 := fun j ↦ by
    simpa using (Fintype.mem_piFinset.mp hd' j)
  have hSΦ := posDef_mul_covMat_mul_transpose hCov (posDef_countSketchMatrix_rademacher hsurj hpm)
  exact integrable_predSqError hCov.posSemidef hSΦ (by exact_mod_cast hmn) hnoise_mem
    hnoise_mean β

/-- Joint product-space integrability of `predSqError` for the proportional-diagonal CW
projection under `surjectiveHashMeasure`. -/
theorem integrable_predSqError_pt_surjective {m n p : ℕ} (hm : 1 ≤ m) (hmn : m + 1 < n)
    (hnp : n < p) {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosDef)
    {noiseLaw : Measure ℝ} [IsProbabilityMeasure noiseLaw] (hnoise_mem : MemLp id 2 noiseLaw)
    (hnoise_mean : ∫ e, e ∂noiseLaw = 0) {β : Fin p → ℝ} (hβ : β ≠ 0) {c : ℝ}
    (hc : c ≠ 0) :
    Integrable (fun x : ((Fin p → Fin m) × (Fin m → ℝ)) ×
        (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ ↦
      predSqError (Matrix.countSketchMatrix x.1.1 (proportionalDiag x.1.1 β c x.1.2)) β
        x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (((surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure m)).prod
        (jointDataMeasure covMat noiseLaw n)) := by
  classical
  have : IsProbabilityMeasure (surjectiveHashMeasure m p) :=
    isProbabilityMeasure_surjectiveHashMeasure hm (by omega)
  let S₁ := Finset.univ.filter fun h : Fin p → Fin m ↦ Function.Surjective h
  let S₂ := Fintype.piFinset fun _ : Fin m ↦ ({-1, 1} : Finset ℝ)
  refine integrable_prod_of_ae_mem_finset (S := S₁ ×ˢ S₂)
    (f := fun (a : (Fin p → Fin m) × (Fin m → ℝ))
        (ω : (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) ×
          EuclideanSpace ℝ (Fin p) × ℝ) ↦
      predSqError (Matrix.countSketchMatrix a.1 (proportionalDiag a.1 β c a.2)) β
        ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)
    (ae_mem_prod_finset (ae_mem_surjective_finset m p) (ae_mem_pmOne_finset_countSketchSign m))
    (predSqError_countSketch_prop_measurable β c) ?_
  intro hs hhs
  rcases Finset.mem_product.mp hhs with ⟨hh, hs'⟩
  have hsurj : hs.1.Surjective := (Finset.mem_filter.mp hh).2
  have hpm : ∀ i, hs.2 i = -1 ∨ hs.2 i = 1 := fun i ↦ by
    simpa using (Fintype.mem_piFinset.mp hs' i)
  have hSΦ := posDef_mul_covMat_mul_transpose hCov
    (posDef_countSketchMatrix_proportionalDiag hsurj hβ hc hpm)
  exact integrable_predSqError hCov.posSemidef hSΦ (by exact_mod_cast hmn) hnoise_mem
    hnoise_mean β

/-- Joint product-space integrability of `predSqError` for `effectiveCWMatrix` with random signs
under `Matrix.countSketchHashMeasure`. -/
theorem integrable_predSqError_rs_iid {m n p : ℕ} (hm : 1 ≤ m) (hmn : m + 1 < n)
    {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosDef) {noiseLaw : Measure ℝ}
    [IsProbabilityMeasure noiseLaw] (hnoise_mem : MemLp id 2 noiseLaw)
    (hnoise_mean : ∫ e, e ∂noiseLaw = 0) (β : Fin p → ℝ) :
    Integrable (fun x : ((Fin p → Fin m) × (Fin p → ℝ)) ×
        (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ ↦
      predSqError (effectiveCWMatrix x.1.1 x.1.2) β x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (((Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega))).prod
          (Matrix.countSketchSignMeasure p)).prod
        (jointDataMeasure covMat noiseLaw n)) := by
  classical
  let S₂ := Fintype.piFinset fun _ : Fin p ↦ ({-1, 1} : Finset ℝ)
  refine integrable_prod_of_ae_mem_finset (S := (Finset.univ ×ˢ S₂))
    (f := fun (a : (Fin p → Fin m) × (Fin p → ℝ))
        (ω : (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) ×
          EuclideanSpace ℝ (Fin p) × ℝ) ↦
      predSqError (effectiveCWMatrix a.1 a.2) β ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)
    (ae_mem_prod_finset (Filter.Eventually.of_forall fun (_ : Fin p → Fin m) ↦ Finset.mem_univ _)
      (ae_mem_pmOne_finset_countSketchSign p))
    (predSqError_effective_measurable β) ?_
  intro hd hhd
  rcases Finset.mem_product.mp hhd with ⟨_, hd'⟩
  have hpm : ∀ j, hd.2 j = -1 ∨ hd.2 j = 1 := fun j ↦ by
    simpa using (Fintype.mem_piFinset.mp hd' j)
  have hSΦ := posDef_mul_covMat_mul_transpose hCov
    (posDef_effectiveCWMatrix_rademacher hd.1 hpm)
  have heff_lt : ((effectiveImage hd.1).card : ℝ) + 1 < (n : ℝ) := by
    exact_mod_cast lt_of_le_of_lt (Nat.add_le_add_right (effectiveImage_card_le hd.1) 1) hmn
  exact integrable_predSqError hCov.posSemidef hSΦ heff_lt hnoise_mem hnoise_mean β

/-- Joint product-space integrability of `predSqError` for `effectiveCWMatrix` with proportional
diagonal weights under `Matrix.countSketchHashMeasure`. -/
theorem integrable_predSqError_pt_iid {m n p : ℕ} (hm : 1 ≤ m) (hmn : m + 1 < n)
    {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosDef) {noiseLaw : Measure ℝ}
    [IsProbabilityMeasure noiseLaw] (hnoise_mem : MemLp id 2 noiseLaw)
    (hnoise_mean : ∫ e, e ∂noiseLaw = 0) {β : Fin p → ℝ} (hβ : β ≠ 0) {c : ℝ}
    (hc : c ≠ 0) :
    Integrable (fun x : ((Fin p → Fin m) × (Fin m → ℝ)) ×
        (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ ↦
      predSqError (effectiveCWMatrix x.1.1 (proportionalDiag x.1.1 β c x.1.2)) β
        x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (((Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega))).prod
          (Matrix.countSketchSignMeasure m)).prod
        (jointDataMeasure covMat noiseLaw n)) := by
  classical
  let S₂ := Fintype.piFinset fun _ : Fin m ↦ ({-1, 1} : Finset ℝ)
  refine integrable_prod_of_ae_mem_finset (S := (Finset.univ ×ˢ S₂))
    (f := fun (a : (Fin p → Fin m) × (Fin m → ℝ))
        (ω : (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) ×
          EuclideanSpace ℝ (Fin p) × ℝ) ↦
      predSqError (effectiveCWMatrix a.1 (proportionalDiag a.1 β c a.2)) β
        ω.1 ω.2.1 ω.2.2.1 ω.2.2.2)
    (ae_mem_prod_finset (Filter.Eventually.of_forall fun (_ : Fin p → Fin m) ↦ Finset.mem_univ _)
      (ae_mem_pmOne_finset_countSketchSign m))
    (predSqError_effective_prop_measurable β c) ?_
  intro hs hhs
  rcases Finset.mem_product.mp hhs with ⟨_, hs'⟩
  have hpm : ∀ i, hs.2 i = -1 ∨ hs.2 i = 1 := fun i ↦ by
    simpa using (Fintype.mem_piFinset.mp hs' i)
  have hSΦ := posDef_mul_covMat_mul_transpose hCov
    (posDef_effectiveCWMatrix_proportionalDiag hs.1 hβ hc hpm)
  have heff_lt : ((effectiveImage hs.1).card : ℝ) + 1 < (n : ℝ) := by
    exact_mod_cast lt_of_le_of_lt (Nat.add_le_add_right (effectiveImage_card_le hs.1) 1) hmn
  exact integrable_predSqError hCov.posSemidef hSΦ heff_lt hnoise_mem hnoise_mean β

end JointIntegrability

/-! ### Theorem 1: Surjective Model (`rank(B) = m`) -/

section Theorem1Surjective

/-- Exact expected MSPE of the proportional-diagonal CW projection under `surjectiveHashMeasure`:
`E[(ỹ - ŷ_{pt})²] = σ² (1 + m / (n - m - 1))`. -/
theorem theorem1_surjective_pt_eq {m n p : ℕ} (hm : 1 ≤ m) (hmn : m + 1 < n) (hnp : n < p)
    {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosDef) {noiseLaw : Measure ℝ}
    [IsProbabilityMeasure noiseLaw] (hnoise_mem : MemLp id 2 noiseLaw)
    (hnoise_mean : ∫ e, e ∂noiseLaw = 0) {σSq : ℝ} (hnoise_var : ∫ e, e ^ 2 ∂noiseLaw = σSq)
    {β : Fin p → ℝ} (hβ : β ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    ∫ x : ((Fin p → Fin m) × (Fin m → ℝ)) ×
        (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
      predSqError (Matrix.countSketchMatrix x.1.1 (proportionalDiag x.1.1 β c x.1.2)) β
        x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
      ∂(((surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure m)).prod
        (jointDataMeasure covMat noiseLaw n)) =
      σSq * (1 + (m : ℝ) / ((n : ℝ) - m - 1)) := by
  have : IsProbabilityMeasure (surjectiveHashMeasure m p) :=
    isProbabilityMeasure_surjectiveHashMeasure hm (by omega)
  have hint := integrable_predSqError_pt_surjective hm hmn hnp hCov hnoise_mem hnoise_mean hβ hc
  rw [integral_prod _ hint]
  dsimp only
  have hae :
      (fun hs : (Fin p → Fin m) × (Fin m → ℝ) ↦
        ∫ ω, predSqError (Matrix.countSketchMatrix hs.1 (proportionalDiag hs.1 β c hs.2)) β
          ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 ∂jointDataMeasure covMat noiseLaw n) =ᵐ[
        (surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure m)]
      fun _ ↦ σSq * (1 + (m : ℝ) / ((n : ℝ) - m - 1)) := by
    classical
    filter_upwards [ae_mem_prod_finset (ae_mem_surjective_finset m p)
      (ae_mem_pmOne_finset_countSketchSign m)] with hs hhs
    rcases Finset.mem_product.mp hhs with ⟨h1, h2⟩
    have hsurj : hs.1.Surjective := (Finset.mem_filter.mp h1).2
    have hpm : ∀ i, hs.2 i = -1 ∨ hs.2 i = 1 := fun i ↦ by
      simpa using (Fintype.mem_piFinset.mp h2 i)
    have hs_ne : ∀ i, hs.2 i ≠ 0 := fun i ↦ by rcases hpm i with h1' | h1' <;> simp [h1']
    have hSΦ := posDef_mul_covMat_mul_transpose hCov
      (posDef_countSketchMatrix_proportionalDiag hsurj hβ hc hpm)
    exact integral_predSqError_of_mem_rowSpace hCov.posSemidef hSΦ (by exact_mod_cast hmn)
      hnoise_mem hnoise_mean hnoise_var
      (exists_countSketchMatrix_proportionalDiag_transpose_mulVec hs.1 hsurj hβ hc hs_ne)
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Lower bound on the expected MSPE of the random-sign CW projection under
`surjectiveHashMeasure`:
`σ² (1 + m / (n - m - 1)) + cTh1Sharp ≤ E[(ỹ - ŷ_{rs})²]`. -/
theorem theorem1_surjective_rs_ge {m n p : ℕ} [NeZero p] (hm : 1 ≤ m) (hmn : m + 1 < n)
    (hnp : n < p) {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosDef)
    {noiseLaw : Measure ℝ} [IsProbabilityMeasure noiseLaw] (hnoise_mem : MemLp id 2 noiseLaw)
    (hnoise_mean : ∫ e, e ∂noiseLaw = 0) {σSq : ℝ} (hnoise_var : ∫ e, e ^ 2 ∂noiseLaw = σSq)
    (β : Fin p → ℝ) :
    σSq * (1 + (m : ℝ) / ((n : ℝ) - m - 1)) +
        cTh1Sharp p m (Optimization.smallestEigenvalue covMat hCov.1) (β ⬝ᵥ β) ≤
      ∫ x : ((Fin p → Fin m) × (Fin p → ℝ)) ×
          (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
        predSqError (Matrix.countSketchMatrix x.1.1 x.1.2) β x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
        ∂(((surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure p)).prod
          (jointDataMeasure covMat noiseLaw n)) := by
  have : IsProbabilityMeasure (surjectiveHashMeasure m p) :=
    isProbabilityMeasure_surjectiveHashMeasure hm (by omega)
  have hint := integrable_predSqError_rs_surjective hm hmn hnp hCov hnoise_mem hnoise_mean β
  rw [integral_prod _ hint]
  dsimp only
  let lb (h : Fin p → Fin m) (d : Fin p → ℝ) : ℝ :=
    σSq * (1 + (m : ℝ) / ((n : ℝ) - m - 1)) +
      Optimization.smallestEigenvalue covMat hCov.1 *
        ((β - cwProjMatrix (Matrix.countSketchMatrix h d) *ᵥ β) ⬝ᵥ
          (β - cwProjMatrix (Matrix.countSketchMatrix h d) *ᵥ β))
  have hlb_int : Integrable (fun hd : (Fin p → Fin m) × (Fin p → ℝ) ↦ lb hd.1 hd.2)
      ((surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure p)) := by
    classical
    let S₁ := Finset.univ.filter fun h : Fin p → Fin m ↦ Function.Surjective h
    let S₂ := Fintype.piFinset fun _ : Fin p ↦ ({-1, 1} : Finset ℝ)
    let S := S₁ ×ˢ S₂
    have hS : ∀ᵐ hd ∂(surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure p),
        hd ∈ S :=
      ae_mem_prod_finset (ae_mem_surjective_finset m p) (ae_mem_pmOne_finset_countSketchSign p)
    have hsum : Integrable (∑ hd ∈ S, Set.indicator {hd} (fun _ ↦ lb hd.1 hd.2))
        ((surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure p)) :=
      MeasureTheory.integrable_finsetSum' S fun hd _ ↦
        (integrable_const (lb hd.1 hd.2)).indicator (measurableSet_singleton hd)
    exact hsum.congr (hS.mono fun hd hhd ↦ by simp [Finset.sum_apply, hhd])
  have hint_inner : Integrable
      (fun hd : (Fin p → Fin m) × (Fin p → ℝ) ↦
        ∫ ω, predSqError (Matrix.countSketchMatrix hd.1 hd.2) β ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
          ∂jointDataMeasure covMat noiseLaw n)
      ((surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure p)) :=
    (hint.integral_prod_left).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hae_le : ∀ᵐ hd ∂(surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure p),
      lb hd.1 hd.2 ≤
        ∫ ω, predSqError (Matrix.countSketchMatrix hd.1 hd.2) β ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
          ∂jointDataMeasure covMat noiseLaw n := by
    classical
    have hae_d := ae_mem_prod_finset (ae_mem_surjective_finset m p)
      (ae_mem_pmOne_finset_countSketchSign p)
    filter_upwards [hae_d] with hd hhd
    rcases Finset.mem_product.mp hhd with ⟨hh, hdpm⟩
    have hsurj : hd.1.Surjective := (Finset.mem_filter.mp hh).2
    have hpm : ∀ j, hd.2 j = -1 ∨ hd.2 j = 1 := fun j ↦ by
      simpa using (Fintype.mem_piFinset.mp hdpm j)
    exact le_integral_predSqError hCov (posDef_countSketchMatrix_rademacher hsurj hpm)
      (by exact_mod_cast hmn) hnoise_mem hnoise_mean hnoise_var β
  have hmono := integral_mono_ae hlb_int hint_inner hae_le
  have hprod_lb :
      ∫ hd : (Fin p → Fin m) × (Fin p → ℝ), lb hd.1 hd.2
          ∂((surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure p)) =
        σSq * (1 + (m : ℝ) / ((n : ℝ) - m - 1)) +
          cTh1Sharp p m (Optimization.smallestEigenvalue covMat hCov.1) (β ⬝ᵥ β) := by
    rw [integral_prod _ hlb_int]
    have hinner_d : ∀ h : Fin p → Fin m,
        (∫ d : Fin p → ℝ, lb h d ∂Matrix.countSketchSignMeasure p) =
          σSq * (1 + (m : ℝ) / ((n : ℝ) - m - 1)) +
            Optimization.smallestEigenvalue covMat hCov.1 *
              ∫ d : Fin p → ℝ,
                (β - cwProjMatrix (Matrix.countSketchMatrix h d) *ᵥ β) ⬝ᵥ
                  (β - cwProjMatrix (Matrix.countSketchMatrix h d) *ᵥ β)
                ∂Matrix.countSketchSignMeasure p := fun h ↦ by
      rw [integral_add (integrable_const _)
        ((integrable_countSketchSignMeasure p _).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    simp_rw [hinner_d]
    rw [integral_add (integrable_const _)
      ((integrable_surjectiveHashMeasure m p _).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_sq_sub_cwProjMatrix_surjective hm (by omega) β, cTh1Sharp_def]
    ring
  linarith

/-- Sharp non-asymptotic expected MSPE gap bound under `surjectiveHashMeasure`:
`E[(ỹ - ŷ_{rs})²] - E[(ỹ - ŷ_{pt})²] ≥ cTh1Sharp > 0` without requiring `2 * m < p`. -/
theorem theorem1_surjective_sharp {m n p : ℕ} [NeZero p] (hm : 1 ≤ m) (hmn : m + 1 < n)
    (hnp : n < p) {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosDef)
    {noiseLaw : Measure ℝ} [IsProbabilityMeasure noiseLaw] (hnoise_mem : MemLp id 2 noiseLaw)
    (hnoise_mean : ∫ e, e ∂noiseLaw = 0) {σSq : ℝ} (hnoise_var : ∫ e, e ^ 2 ∂noiseLaw = σSq)
    {β : Fin p → ℝ} (hβ : β ≠ 0) {c : ℝ} (hc : 0 < c) :
    cTh1Sharp p m (Optimization.smallestEigenvalue covMat hCov.1) (β ⬝ᵥ β) ≤
      (∫ x : ((Fin p → Fin m) × (Fin p → ℝ)) ×
          (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
        predSqError (Matrix.countSketchMatrix x.1.1 x.1.2) β x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
        ∂(((surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure p)).prod
          (jointDataMeasure covMat noiseLaw n))) -
        (∫ x : ((Fin p → Fin m) × (Fin m → ℝ)) ×
            (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
          predSqError (Matrix.countSketchMatrix x.1.1 (proportionalDiag x.1.1 β c x.1.2)) β
            x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
          ∂(((surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure m)).prod
            (jointDataMeasure covMat noiseLaw n))) ∧
      0 < cTh1Sharp p m (Optimization.smallestEigenvalue covMat hCov.1) (β ⬝ᵥ β) := by
  have hrs := theorem1_surjective_rs_ge hm hmn hnp hCov hnoise_mem hnoise_mean hnoise_var β
  have hpt := theorem1_surjective_pt_eq hm hmn hnp hCov hnoise_mem hnoise_mean hnoise_var hβ hc.ne'
  have hβ_pos : 0 < β ⬝ᵥ β := lt_of_le_of_ne (dotProduct_self_star_nonneg β)
    (Ne.symm fun h0 ↦ hβ (dotProduct_self_eq_zero.mp h0))
  exact ⟨by linarith, cTh1Sharp_pos (optimization_smallestEigenvalue_pos hCov) hβ_pos (by omega)⟩

/-- Leading explicit expected MSPE gap bound under `surjectiveHashMeasure`:
`cTh1Main < E[(ỹ - ŷ_{rs})²] - E[(ỹ - ŷ_{pt})²]`. -/
theorem theorem1_surjective {m n p : ℕ} [NeZero p] (hm : 1 ≤ m) (hmn : m + 1 < n) (hnp : n < p)
    {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosDef) {noiseLaw : Measure ℝ}
    [IsProbabilityMeasure noiseLaw] (hnoise_mem : MemLp id 2 noiseLaw)
    (hnoise_mean : ∫ e, e ∂noiseLaw = 0) {σSq : ℝ} (hnoise_var : ∫ e, e ^ 2 ∂noiseLaw = σSq)
    {β : Fin p → ℝ} (hβ : β ≠ 0) {c : ℝ} (hc : 0 < c) :
    cTh1Main p m (activeCount β) (Optimization.smallestEigenvalue covMat hCov.1)
        (β ⬝ᵥ β) (minActiveAbs β ^ 2) <
      (∫ x : ((Fin p → Fin m) × (Fin p → ℝ)) ×
          (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
        predSqError (Matrix.countSketchMatrix x.1.1 x.1.2) β x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
        ∂(((surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure p)).prod
          (jointDataMeasure covMat noiseLaw n))) -
        (∫ x : ((Fin p → Fin m) × (Fin m → ℝ)) ×
            (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
          predSqError (Matrix.countSketchMatrix x.1.1 (proportionalDiag x.1.1 β c x.1.2)) β
            x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
          ∂(((surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure m)).prod
            (jointDataMeasure covMat noiseLaw n))) := by
  have hsh := (theorem1_surjective_sharp hm hmn hnp hCov hnoise_mem hnoise_mean hnoise_var hβ hc).1
  have hlt :=
    cTh1Main_lt_cTh1Sharp (by omega : 2 ≤ p) hm (optimization_smallestEigenvalue_pos hCov) hβ
  exact lt_of_lt_of_le hlt hsh

/-- Expected MSPE gap bound under `surjectiveHashMeasure` with positivity under the regime
condition `2 * m < p`: `0 < cTh1Main < E[(ỹ - ŷ_{rs})²] - E[(ỹ - ŷ_{pt})²]`. -/
theorem theorem1_surjective_pos_of_two_mul_lt {m n p : ℕ} [NeZero p] (hm : 1 ≤ m)
    (hmn : m + 1 < n) (hnp : n < p) (h2mp : 2 * m < p) {covMat : Matrix (Fin p) (Fin p) ℝ}
    (hCov : covMat.PosDef) {noiseLaw : Measure ℝ} [IsProbabilityMeasure noiseLaw]
    (hnoise_mem : MemLp id 2 noiseLaw) (hnoise_mean : ∫ e, e ∂noiseLaw = 0) {σSq : ℝ}
    (hnoise_var : ∫ e, e ^ 2 ∂noiseLaw = σSq) {β : Fin p → ℝ} (hβ : β ≠ 0) {c : ℝ}
    (hc : 0 < c) :
    0 < cTh1Main p m (activeCount β) (Optimization.smallestEigenvalue covMat hCov.1)
          (β ⬝ᵥ β) (minActiveAbs β ^ 2) ∧
      cTh1Main p m (activeCount β) (Optimization.smallestEigenvalue covMat hCov.1)
          (β ⬝ᵥ β) (minActiveAbs β ^ 2) <
        (∫ x : ((Fin p → Fin m) × (Fin p → ℝ)) ×
            (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
          predSqError (Matrix.countSketchMatrix x.1.1 x.1.2) β x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
          ∂(((surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure p)).prod
            (jointDataMeasure covMat noiseLaw n))) -
          (∫ x : ((Fin p → Fin m) × (Fin m → ℝ)) ×
              (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
            predSqError (Matrix.countSketchMatrix x.1.1 (proportionalDiag x.1.1 β c x.1.2)) β
              x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
            ∂(((surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure m)).prod
              (jointDataMeasure covMat noiseLaw n))) := by
  have hβ_pos : 0 < β ⬝ᵥ β := lt_of_le_of_ne (dotProduct_self_star_nonneg β)
    (Ne.symm fun h0 ↦ hβ (dotProduct_self_eq_zero.mp h0))
  exact ⟨cTh1Main_pos_of_two_mul_lt hm h2mp (optimization_smallestEigenvalue_pos hCov) hβ_pos
      (sq_nonneg _),
    theorem1_surjective hm hmn hnp hCov hnoise_mem hnoise_mean hnoise_var hβ hc⟩

/-- Exact remainder form of the expected MSPE gap bound under `surjectiveHashMeasure`, where
`cTh1ExactRemainder m p = O(p⁻²)` (`cTh1ExactRemainder_isBigO`). -/
theorem theorem1_surjective_asymptotic {m n p : ℕ} [NeZero p] (hm : 1 ≤ m) (hmn : m + 1 < n)
    (hnp : n < p) {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosDef)
    {noiseLaw : Measure ℝ} [IsProbabilityMeasure noiseLaw] (hnoise_mem : MemLp id 2 noiseLaw)
    (hnoise_mean : ∫ e, e ∂noiseLaw = 0) {σSq : ℝ} (hnoise_var : ∫ e, e ^ 2 ∂noiseLaw = σSq)
    {β : Fin p → ℝ} (hβ : β ≠ 0) {c : ℝ} (hc : 0 < c) :
    cTh1Main p m (activeCount β) (Optimization.smallestEigenvalue covMat hCov.1)
          (β ⬝ᵥ β) (minActiveAbs β ^ 2) +
        ((activeCount β : ℝ) / ((p : ℝ) - 1)) * (m : ℝ) *
          Optimization.smallestEigenvalue covMat hCov.1 * (minActiveAbs β ^ 2) *
          cTh1ExactRemainder m p ≤
      (∫ x : ((Fin p → Fin m) × (Fin p → ℝ)) ×
          (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
        predSqError (Matrix.countSketchMatrix x.1.1 x.1.2) β x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
        ∂(((surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure p)).prod
          (jointDataMeasure covMat noiseLaw n))) -
        (∫ x : ((Fin p → Fin m) × (Fin m → ℝ)) ×
            (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
          predSqError (Matrix.countSketchMatrix x.1.1 (proportionalDiag x.1.1 β c x.1.2)) β
            x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
          ∂(((surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure m)).prod
            (jointDataMeasure covMat noiseLaw n))) :=
  (cTh1Main_add_exactRemainder_le_cTh1Sharp (by omega : 2 ≤ p) hm
    (optimization_smallestEigenvalue_pos hCov).le β).trans
    (theorem1_surjective_sharp hm hmn hnp hCov hnoise_mem hnoise_mean hnoise_var hβ hc).1

end Theorem1Surjective

/-! ### Theorem 1: Unconditional i.i.d. Hash with Empty-Row Compression -/

section Theorem1IidDiscard

/-- Expected MSPE of `effectiveCWMatrix` with proportional diagonal weights under
`Matrix.countSketchHashMeasure`. -/
theorem theorem1_iid_discard_pt_eq {m n p : ℕ} (hm : 1 ≤ m) (hmn : m + 1 < n)
    {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosDef) {noiseLaw : Measure ℝ}
    [IsProbabilityMeasure noiseLaw] (hnoise_mem : MemLp id 2 noiseLaw)
    (hnoise_mean : ∫ e, e ∂noiseLaw = 0) {σSq : ℝ} (hnoise_var : ∫ e, e ^ 2 ∂noiseLaw = σSq)
    {β : Fin p → ℝ} (hβ : β ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    ∫ x : ((Fin p → Fin m) × (Fin m → ℝ)) ×
        (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
      predSqError (effectiveCWMatrix x.1.1 (proportionalDiag x.1.1 β c x.1.2)) β
        x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
      ∂(((Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega))).prod
          (Matrix.countSketchSignMeasure m)).prod
        (jointDataMeasure covMat noiseLaw n)) =
      ∫ h : Fin p → Fin m,
        σSq * (1 + ((effectiveImage h).card : ℝ) / ((n : ℝ) - ((effectiveImage h).card : ℝ) - 1))
        ∂Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega)) := by
  have hm0 : 0 < m := by omega
  let effTerm : (Fin p → Fin m) → ℝ := fun h ↦
    σSq * (1 + ((effectiveImage h).card : ℝ) / ((n : ℝ) - ((effectiveImage h).card : ℝ) - 1))
  have hint := integrable_predSqError_pt_iid hm hmn hCov hnoise_mem hnoise_mean hβ hc
  rw [integral_prod _ hint]
  dsimp only
  have hinner_eq :
      (fun hs : (Fin p → Fin m) × (Fin m → ℝ) ↦
        ∫ ω, predSqError (effectiveCWMatrix hs.1 (proportionalDiag hs.1 β c hs.2)) β
          ω.1 ω.2.1 ω.2.2.1 ω.2.2.2 ∂jointDataMeasure covMat noiseLaw n) =ᵐ[
        (Matrix.countSketchHashMeasure m p hm0).prod (Matrix.countSketchSignMeasure m)]
      fun hs ↦ effTerm hs.1 := by
    classical
    filter_upwards [ae_mem_prod_finset
      (Filter.Eventually.of_forall fun (_ : Fin p → Fin m) ↦ Finset.mem_univ _)
      (ae_mem_pmOne_finset_countSketchSign m)] with hs hhs
    rcases Finset.mem_product.mp hhs with ⟨_, hs'⟩
    have hpm : ∀ i, hs.2 i = -1 ∨ hs.2 i = 1 := fun i ↦ by
      simpa using (Fintype.mem_piFinset.mp hs' i)
    have hs_ne : ∀ i, hs.2 i ≠ 0 := fun i ↦ by rcases hpm i with h1 | h1 <;> simp [h1]
    have hSΦ := posDef_mul_covMat_mul_transpose hCov
      (posDef_effectiveCWMatrix_proportionalDiag hs.1 hβ hc hpm)
    have heff_lt : ((effectiveImage hs.1).card : ℝ) + 1 < (n : ℝ) := by
      exact_mod_cast lt_of_le_of_lt (Nat.add_le_add_right (effectiveImage_card_le hs.1) 1) hmn
    exact integral_predSqError_of_mem_rowSpace hCov.posSemidef hSΦ heff_lt hnoise_mem hnoise_mean
      hnoise_var (exists_effectiveCWMatrix_proportionalDiag_transpose_mulVec hs.1 hβ hc hs_ne)
  have hint_eff : Integrable (fun hs : (Fin p → Fin m) × (Fin m → ℝ) ↦ effTerm hs.1)
      ((Matrix.countSketchHashMeasure m p hm0).prod (Matrix.countSketchSignMeasure m)) := by
    classical
    let S := (Finset.univ : Finset (Fin p → Fin m)) ×ˢ
      Fintype.piFinset fun _ : Fin m ↦ ({-1, 1} : Finset ℝ)
    have hfin :
        ∀ᵐ hs ∂(Matrix.countSketchHashMeasure m p hm0).prod (Matrix.countSketchSignMeasure m),
          hs ∈ S :=
      ae_mem_prod_finset
        (Filter.Eventually.of_forall fun (_ : Fin p → Fin m) ↦ Finset.mem_univ _)
        (ae_mem_pmOne_finset_countSketchSign m)
    exact (MeasureTheory.integrable_finsetSum' S fun hs _ ↦
      (integrable_const (effTerm hs.1)).indicator (measurableSet_singleton hs)).congr
      (hfin.mono fun hs hhs ↦ by simp [Finset.sum_apply, hhs])
  rw [integral_congr_ae hinner_eq, integral_prod _ hint_eff]
  simp only [integral_const, probReal_univ, one_smul]
  rfl

/-- Lower bound on the expected MSPE of `effectiveCWMatrix` with random signs under
`Matrix.countSketchHashMeasure`: `E[eff_pt] + cTh1Sharp ≤ E[eff_rs]`. -/
theorem theorem1_iid_discard_rs_ge {m n p : ℕ} [NeZero p] (hm : 1 ≤ m) (hmn : m + 1 < n)
    (hnp : n < p) {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosDef)
    {noiseLaw : Measure ℝ} [IsProbabilityMeasure noiseLaw] (hnoise_mem : MemLp id 2 noiseLaw)
    (hnoise_mean : ∫ e, e ∂noiseLaw = 0) {σSq : ℝ} (hnoise_var : ∫ e, e ^ 2 ∂noiseLaw = σSq)
    (β : Fin p → ℝ) :
    (∫ h : Fin p → Fin m,
        σSq * (1 + ((effectiveImage h).card : ℝ) / ((n : ℝ) - ((effectiveImage h).card : ℝ) - 1))
        ∂Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega))) +
        cTh1Sharp p m (Optimization.smallestEigenvalue covMat hCov.1) (β ⬝ᵥ β) ≤
      ∫ x : ((Fin p → Fin m) × (Fin p → ℝ)) ×
          (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
        predSqError (effectiveCWMatrix x.1.1 x.1.2) β x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
        ∂(((Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega))).prod
            (Matrix.countSketchSignMeasure p)).prod
          (jointDataMeasure covMat noiseLaw n)) := by
  have hm0 : 0 < m := by omega
  let effTerm : (Fin p → Fin m) → ℝ := fun h ↦
    σSq * (1 + ((effectiveImage h).card : ℝ) / ((n : ℝ) - ((effectiveImage h).card : ℝ) - 1))
  have hint := integrable_predSqError_rs_iid hm hmn hCov hnoise_mem hnoise_mean β
  rw [integral_prod _ hint]
  dsimp only
  let lb (h : Fin p → Fin m) (d : Fin p → ℝ) : ℝ :=
    effTerm h +
      Optimization.smallestEigenvalue covMat hCov.1 *
        ((β - cwProjMatrix (effectiveCWMatrix h d) *ᵥ β) ⬝ᵥ
          (β - cwProjMatrix (effectiveCWMatrix h d) *ᵥ β))
  have hlb_int : Integrable (fun hd : (Fin p → Fin m) × (Fin p → ℝ) ↦ lb hd.1 hd.2)
      ((Matrix.countSketchHashMeasure m p hm0).prod (Matrix.countSketchSignMeasure p)) := by
    classical
    let S := (Finset.univ : Finset (Fin p → Fin m)) ×ˢ
      Fintype.piFinset fun _ : Fin p ↦ ({-1, 1} : Finset ℝ)
    have hS :
        ∀ᵐ hd ∂(Matrix.countSketchHashMeasure m p hm0).prod (Matrix.countSketchSignMeasure p),
          hd ∈ S :=
      ae_mem_prod_finset
        (Filter.Eventually.of_forall fun (_ : Fin p → Fin m) ↦ Finset.mem_univ _)
        (ae_mem_pmOne_finset_countSketchSign p)
    exact (MeasureTheory.integrable_finsetSum' S fun hd _ ↦
      (integrable_const (lb hd.1 hd.2)).indicator (measurableSet_singleton hd)).congr
      (hS.mono fun hd hhd ↦ by simp [Finset.sum_apply, hhd])
  have hint_inner : Integrable
      (fun hd : (Fin p → Fin m) × (Fin p → ℝ) ↦
        ∫ ω, predSqError (effectiveCWMatrix hd.1 hd.2) β ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
          ∂jointDataMeasure covMat noiseLaw n)
      ((Matrix.countSketchHashMeasure m p hm0).prod (Matrix.countSketchSignMeasure p)) :=
    (hint.integral_prod_left).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hae_le :
      ∀ᵐ hd ∂(Matrix.countSketchHashMeasure m p hm0).prod (Matrix.countSketchSignMeasure p),
        lb hd.1 hd.2 ≤
          ∫ ω, predSqError (effectiveCWMatrix hd.1 hd.2) β ω.1 ω.2.1 ω.2.2.1 ω.2.2.2
            ∂jointDataMeasure covMat noiseLaw n := by
    classical
    have hae_d :
        ∀ᵐ hd ∂(Matrix.countSketchHashMeasure m p hm0).prod (Matrix.countSketchSignMeasure p),
          hd ∈ (Finset.univ : Finset (Fin p → Fin m)) ×ˢ
            Fintype.piFinset fun _ : Fin p ↦ ({-1, 1} : Finset ℝ) :=
      ae_mem_prod_finset
        (Filter.Eventually.of_forall fun (_ : Fin p → Fin m) ↦ Finset.mem_univ _)
        (ae_mem_pmOne_finset_countSketchSign p)
    filter_upwards [hae_d] with hd hhd
    rcases Finset.mem_product.mp hhd with ⟨_, hdpm⟩
    have hpm : ∀ j, hd.2 j = -1 ∨ hd.2 j = 1 := fun j ↦ by
      simpa using (Fintype.mem_piFinset.mp hdpm j)
    have heff_lt : ((effectiveImage hd.1).card : ℝ) + 1 < (n : ℝ) := by
      exact_mod_cast lt_of_le_of_lt (Nat.add_le_add_right (effectiveImage_card_le hd.1) 1) hmn
    exact le_integral_predSqError hCov (posDef_effectiveCWMatrix_rademacher hd.1 hpm)
      heff_lt hnoise_mem hnoise_mean hnoise_var β
  have hmono := integral_mono_ae hlb_int hint_inner hae_le
  have hprod_lb :
      ∫ hd : (Fin p → Fin m) × (Fin p → ℝ), lb hd.1 hd.2
          ∂((Matrix.countSketchHashMeasure m p hm0).prod (Matrix.countSketchSignMeasure p)) =
        (∫ h : Fin p → Fin m, effTerm h ∂Matrix.countSketchHashMeasure m p hm0) +
          Optimization.smallestEigenvalue covMat hCov.1 *
            ∫ h : Fin p → Fin m, ∫ d : Fin p → ℝ,
              (β - cwProjMatrix (effectiveCWMatrix h d) *ᵥ β) ⬝ᵥ
                (β - cwProjMatrix (effectiveCWMatrix h d) *ᵥ β)
              ∂Matrix.countSketchSignMeasure p ∂Matrix.countSketchHashMeasure m p hm0 := by
    rw [integral_prod _ hlb_int]
    have hinner_d : ∀ h : Fin p → Fin m,
        (∫ d : Fin p → ℝ, lb h d ∂Matrix.countSketchSignMeasure p) =
          effTerm h +
            Optimization.smallestEigenvalue covMat hCov.1 *
              ∫ d : Fin p → ℝ,
                (β - cwProjMatrix (effectiveCWMatrix h d) *ᵥ β) ⬝ᵥ
                  (β - cwProjMatrix (effectiveCWMatrix h d) *ᵥ β)
                ∂Matrix.countSketchSignMeasure p := fun h ↦ by
      rw [integral_add (integrable_const _)
        ((integrable_countSketchSignMeasure p _).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul]
    simp_rw [hinner_d]
    have hsplit := integral_add (integrable_countSketchHashMeasure hm0 effTerm)
      ((integrable_countSketchHashMeasure hm0 fun h ↦
        ∫ d : Fin p → ℝ,
          (β - cwProjMatrix (effectiveCWMatrix h d) *ᵥ β) ⬝ᵥ
            (β - cwProjMatrix (effectiveCWMatrix h d) *ᵥ β)
          ∂Matrix.countSketchSignMeasure p).const_mul
        (Optimization.smallestEigenvalue covMat hCov.1))
    rw [hsplit]
    congr 1
    exact integral_const_mul (Optimization.smallestEigenvalue covMat hCov.1) _
  have hsharp := cTh1Sharp_le_lamP_mul_integral_sq_sub_cwProjMatrix_iid hm (by omega)
    (optimization_smallestEigenvalue_pos hCov).le β
  change (∫ h : Fin p → Fin m, effTerm h ∂Matrix.countSketchHashMeasure m p hm0) +
      cTh1Sharp p m (Optimization.smallestEigenvalue covMat hCov.1) (β ⬝ᵥ β) ≤ _
  linarith

/-- Sharp non-asymptotic expected MSPE gap bound for `effectiveCWMatrix` under
`Matrix.countSketchHashMeasure`: `E[eff_rs] - E[eff_pt] ≥ cTh1Sharp > 0` without requiring
`2 * m < p`. -/
theorem theorem1_iid_discard_sharp {m n p : ℕ} [NeZero p] (hm : 1 ≤ m) (hmn : m + 1 < n)
    (hnp : n < p) {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosDef)
    {noiseLaw : Measure ℝ} [IsProbabilityMeasure noiseLaw] (hnoise_mem : MemLp id 2 noiseLaw)
    (hnoise_mean : ∫ e, e ∂noiseLaw = 0) {σSq : ℝ} (hnoise_var : ∫ e, e ^ 2 ∂noiseLaw = σSq)
    {β : Fin p → ℝ} (hβ : β ≠ 0) {c : ℝ} (hc : 0 < c) :
    cTh1Sharp p m (Optimization.smallestEigenvalue covMat hCov.1) (β ⬝ᵥ β) ≤
      (∫ x : ((Fin p → Fin m) × (Fin p → ℝ)) ×
          (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
        predSqError (effectiveCWMatrix x.1.1 x.1.2) β x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
        ∂(((Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega))).prod
            (Matrix.countSketchSignMeasure p)).prod
          (jointDataMeasure covMat noiseLaw n))) -
        (∫ x : ((Fin p → Fin m) × (Fin m → ℝ)) ×
            (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
          predSqError (effectiveCWMatrix x.1.1 (proportionalDiag x.1.1 β c x.1.2)) β
            x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
          ∂(((Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega))).prod
              (Matrix.countSketchSignMeasure m)).prod
            (jointDataMeasure covMat noiseLaw n))) ∧
      0 < cTh1Sharp p m (Optimization.smallestEigenvalue covMat hCov.1) (β ⬝ᵥ β) := by
  have hrs := theorem1_iid_discard_rs_ge hm hmn hnp hCov hnoise_mem hnoise_mean hnoise_var β
  have hpt := theorem1_iid_discard_pt_eq hm hmn hCov hnoise_mem hnoise_mean hnoise_var hβ hc.ne'
  have hβ_pos : 0 < β ⬝ᵥ β := lt_of_le_of_ne (dotProduct_self_star_nonneg β)
    (Ne.symm fun h0 ↦ hβ (dotProduct_self_eq_zero.mp h0))
  exact ⟨by linarith, cTh1Sharp_pos (optimization_smallestEigenvalue_pos hCov) hβ_pos (by omega)⟩

/-- Leading explicit expected MSPE gap bound for `effectiveCWMatrix` under
`Matrix.countSketchHashMeasure`: `cTh1Main < E[eff_rs] - E[eff_pt]`. -/
theorem theorem1_iid_discard {m n p : ℕ} [NeZero p] (hm : 1 ≤ m) (hmn : m + 1 < n) (hnp : n < p)
    {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosDef) {noiseLaw : Measure ℝ}
    [IsProbabilityMeasure noiseLaw] (hnoise_mem : MemLp id 2 noiseLaw)
    (hnoise_mean : ∫ e, e ∂noiseLaw = 0) {σSq : ℝ} (hnoise_var : ∫ e, e ^ 2 ∂noiseLaw = σSq)
    {β : Fin p → ℝ} (hβ : β ≠ 0) {c : ℝ} (hc : 0 < c) :
    cTh1Main p m (activeCount β) (Optimization.smallestEigenvalue covMat hCov.1)
        (β ⬝ᵥ β) (minActiveAbs β ^ 2) <
      (∫ x : ((Fin p → Fin m) × (Fin p → ℝ)) ×
          (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
        predSqError (effectiveCWMatrix x.1.1 x.1.2) β x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
        ∂(((Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega))).prod
            (Matrix.countSketchSignMeasure p)).prod
          (jointDataMeasure covMat noiseLaw n))) -
        (∫ x : ((Fin p → Fin m) × (Fin m → ℝ)) ×
            (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
          predSqError (effectiveCWMatrix x.1.1 (proportionalDiag x.1.1 β c x.1.2)) β
            x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
          ∂(((Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega))).prod
              (Matrix.countSketchSignMeasure m)).prod
            (jointDataMeasure covMat noiseLaw n))) := by
  have hsh := (theorem1_iid_discard_sharp hm hmn hnp hCov hnoise_mem hnoise_mean hnoise_var hβ hc).1
  have hlt :=
    cTh1Main_lt_cTh1Sharp (by omega : 2 ≤ p) hm (optimization_smallestEigenvalue_pos hCov) hβ
  exact lt_of_lt_of_le hlt hsh

/-- Expected MSPE gap bound for `effectiveCWMatrix` under `Matrix.countSketchHashMeasure` with
positivity under `2 * m < p`: `0 < cTh1Main < E[eff_rs] - E[eff_pt]`. -/
theorem theorem1_iid_discard_pos_of_two_mul_lt {m n p : ℕ} [NeZero p] (hm : 1 ≤ m)
    (hmn : m + 1 < n) (hnp : n < p) (h2mp : 2 * m < p) {covMat : Matrix (Fin p) (Fin p) ℝ}
    (hCov : covMat.PosDef) {noiseLaw : Measure ℝ} [IsProbabilityMeasure noiseLaw]
    (hnoise_mem : MemLp id 2 noiseLaw) (hnoise_mean : ∫ e, e ∂noiseLaw = 0) {σSq : ℝ}
    (hnoise_var : ∫ e, e ^ 2 ∂noiseLaw = σSq) {β : Fin p → ℝ} (hβ : β ≠ 0) {c : ℝ}
    (hc : 0 < c) :
    0 < cTh1Main p m (activeCount β) (Optimization.smallestEigenvalue covMat hCov.1)
          (β ⬝ᵥ β) (minActiveAbs β ^ 2) ∧
      cTh1Main p m (activeCount β) (Optimization.smallestEigenvalue covMat hCov.1)
          (β ⬝ᵥ β) (minActiveAbs β ^ 2) <
        (∫ x : ((Fin p → Fin m) × (Fin p → ℝ)) ×
            (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
          predSqError (effectiveCWMatrix x.1.1 x.1.2) β x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
          ∂(((Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega))).prod
              (Matrix.countSketchSignMeasure p)).prod
            (jointDataMeasure covMat noiseLaw n))) -
          (∫ x : ((Fin p → Fin m) × (Fin m → ℝ)) ×
              (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
            predSqError (effectiveCWMatrix x.1.1 (proportionalDiag x.1.1 β c x.1.2)) β
              x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
            ∂(((Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega))).prod
                (Matrix.countSketchSignMeasure m)).prod
              (jointDataMeasure covMat noiseLaw n))) := by
  have hβ_pos : 0 < β ⬝ᵥ β := lt_of_le_of_ne (dotProduct_self_star_nonneg β)
    (Ne.symm fun h0 ↦ hβ (dotProduct_self_eq_zero.mp h0))
  exact ⟨cTh1Main_pos_of_two_mul_lt hm h2mp (optimization_smallestEigenvalue_pos hCov) hβ_pos
      (sq_nonneg _),
    theorem1_iid_discard hm hmn hnp hCov hnoise_mem hnoise_mean hnoise_var hβ hc⟩

/-- Exact remainder form of the expected MSPE gap bound for `effectiveCWMatrix` under
`Matrix.countSketchHashMeasure`, where `cTh1ExactRemainder m p = O(p⁻²)`
(`cTh1ExactRemainder_isBigO`). -/
theorem theorem1_iid_discard_asymptotic {m n p : ℕ} [NeZero p] (hm : 1 ≤ m) (hmn : m + 1 < n)
    (hnp : n < p) {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosDef)
    {noiseLaw : Measure ℝ} [IsProbabilityMeasure noiseLaw] (hnoise_mem : MemLp id 2 noiseLaw)
    (hnoise_mean : ∫ e, e ∂noiseLaw = 0) {σSq : ℝ} (hnoise_var : ∫ e, e ^ 2 ∂noiseLaw = σSq)
    {β : Fin p → ℝ} (hβ : β ≠ 0) {c : ℝ} (hc : 0 < c) :
    cTh1Main p m (activeCount β) (Optimization.smallestEigenvalue covMat hCov.1)
          (β ⬝ᵥ β) (minActiveAbs β ^ 2) +
        ((activeCount β : ℝ) / ((p : ℝ) - 1)) * (m : ℝ) *
          Optimization.smallestEigenvalue covMat hCov.1 * (minActiveAbs β ^ 2) *
          cTh1ExactRemainder m p ≤
      (∫ x : ((Fin p → Fin m) × (Fin p → ℝ)) ×
          (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
        predSqError (effectiveCWMatrix x.1.1 x.1.2) β x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
        ∂(((Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega))).prod
            (Matrix.countSketchSignMeasure p)).prod
          (jointDataMeasure covMat noiseLaw n))) -
        (∫ x : ((Fin p → Fin m) × (Fin m → ℝ)) ×
            (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
          predSqError (effectiveCWMatrix x.1.1 (proportionalDiag x.1.1 β c x.1.2)) β
            x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
          ∂(((Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega))).prod
              (Matrix.countSketchSignMeasure m)).prod
            (jointDataMeasure covMat noiseLaw n))) :=
  (cTh1Main_add_exactRemainder_le_cTh1Sharp (by omega : 2 ≤ p) hm
    (optimization_smallestEigenvalue_pos hCov).le β).trans
    (theorem1_iid_discard_sharp hm hmn hnp hCov hnoise_mem hnoise_mean hnoise_var hβ hc).1

end Theorem1IidDiscard

/-! ### Remark 2 Item 2: Intercept Estimation and Centering Invariance -/

section InterceptInvariance

/-- Algebraic centering equivalence for projected predictions with intercept:
`(yBar - (Φ xBar)ᵀ γ) + (Φ xTilde)ᵀ γ = yBar + (Φ (xTilde - xBar))ᵀ γ`. -/
theorem centered_intercept_prediction_eq {m p : ℕ} (Φ : Matrix (Fin m) (Fin p) ℝ) (yBar : ℝ)
    (xBar xTilde : Fin p → ℝ) (γ : Fin m → ℝ) :
    (yBar - (Φ *ᵥ xBar) ⬝ᵥ γ) + (Φ *ᵥ xTilde) ⬝ᵥ γ =
      yBar + (Φ *ᵥ (xTilde - xBar)) ⬝ᵥ γ := by
  rw [Matrix.mulVec_sub, sub_dotProduct]; ring

/-- Specialization of intercept-centering invariance to `ProbabilityTheory.sampleMean`,
`ProbabilityTheory.centerVec`, and the projected OLS coefficient
`γ̂ = multipleOlsEstimate (centeredDesign x * Φᵀ) (ProbabilityTheory.centerVec y)`. -/
theorem intercept_projectedOlsPred_eq {m n p : ℕ} (Φ : Matrix (Fin m) (Fin p) ℝ)
    (x : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (xTilde : Fin p → ℝ) :
    let γ := ProbabilityTheory.multipleOlsEstimate (centeredDesign x * Φᵀ)
      (ProbabilityTheory.centerVec y)
    let μHat := ProbabilityTheory.sampleMean y - (Φ *ᵥ sampleMeanVec x) ⬝ᵥ γ
    μHat + (Φ *ᵥ xTilde) ⬝ᵥ γ =
      ProbabilityTheory.sampleMean y +
        projectedOlsPred Φ (centeredDesign x) (ProbabilityTheory.centerVec y)
          (xTilde - sampleMeanVec x) := by
  intro γ μHat
  rw [projectedOlsPred_def]
  exact centered_intercept_prediction_eq Φ (ProbabilityTheory.sampleMean y) (sampleMeanVec x)
    xTilde γ

end InterceptInvariance

/-! ### Joint Non-Vacuity Witness and Case-1 Errata Counterexamples -/

section NonVacuityAndErrata

private lemma optimization_smallestEigenvalue_one {p : ℕ} [NeZero p] :
    Optimization.smallestEigenvalue (1 : Matrix (Fin p) (Fin p) ℝ)
      (Matrix.PosDef.one (n := Fin p)).1 = 1 := by
  have h1 := (Matrix.PosDef.one (n := Fin p) (R := ℝ)).1
  have heig : ∀ i : Fin p, h1.eigenvalues i = 1 := fun i ↦ by
    let v : EuclideanSpace ℝ (Fin p) := h1.eigenvectorBasis i
    have hv : ‖v‖ ^ 2 = 1 := by rw [h1.eigenvectorBasis.orthonormal.1 i, one_pow]
    have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv
    have hmv : (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ v.ofLp = h1.eigenvalues i • v.ofLp :=
      h1.mulVec_eigenvectorBasis i
    rw [Matrix.one_mulVec] at hmv
    have hcoord : ∃ j, v.ofLp j ≠ 0 := by
      by_contra h0; push Not at h0
      exact hv_ne (by ext j; exact h0 j)
    rcases hcoord with ⟨j, hj⟩
    have hcj := congrFun hmv j
    simp only [Pi.smul_apply, smul_eq_mul] at hcj
    exact (mul_left_cancel₀ hj (by linarith)).symm
  rw [Optimization.smallestEigenvalue_def]
  simp [heig]

/-- Joint non-vacuity witness on a non-diagonal compound-symmetry Gaussian model
(`p = 6, n = 4, m = 2, ρ = 1/2, σ² = 1`, standard Gaussian errors, `β = (1, 2, 3, 0, 0, 0)`):
every standing and regime hypothesis holds jointly, and both MSPE gaps strictly exceed
`cTh1Main > 0`. -/
theorem theorem1_joint_nonvacuity_witness :
    let m : ℕ := 2
    let n : ℕ := 4
    let p : ℕ := 6
    let covMat : Matrix (Fin p) (Fin p) ℝ := compoundSymmetryMatrix p (1 / 2)
    let β : Fin p → ℝ := fun j ↦ if j.1 < 3 then (j.1 + 1 : ℝ) else 0
    let noiseLaw : Measure ℝ := gaussianReal 0 1
    let σSq : ℝ := 1
    let c : ℝ := 1
    1 ≤ m ∧ m + 1 < n ∧ n < p ∧ 2 * m < p ∧ covMat.PosDef ∧
      IsProbabilityMeasure noiseLaw ∧ MemLp id 2 noiseLaw ∧
      (∫ e, e ∂noiseLaw = 0) ∧ (∫ e, e ^ 2 ∂noiseLaw = σSq) ∧
      β ≠ 0 ∧ 0 < c ∧
      0 < cTh1Main p m (activeCount β)
        (Optimization.smallestEigenvalue covMat (compoundSymmetryMatrix_isHermitian p (1 / 2)))
        (β ⬝ᵥ β) (minActiveAbs β ^ 2) ∧
      cTh1Main p m (activeCount β)
          (Optimization.smallestEigenvalue covMat (compoundSymmetryMatrix_isHermitian p (1 / 2)))
          (β ⬝ᵥ β) (minActiveAbs β ^ 2) <
        (∫ x : ((Fin p → Fin m) × (Fin p → ℝ)) ×
            (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
          predSqError (Matrix.countSketchMatrix x.1.1 x.1.2) β x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
          ∂(((surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure p)).prod
            (jointDataMeasure covMat noiseLaw n))) -
          (∫ x : ((Fin p → Fin m) × (Fin m → ℝ)) ×
              (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
            predSqError (Matrix.countSketchMatrix x.1.1 (proportionalDiag x.1.1 β c x.1.2)) β
              x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
            ∂(((surjectiveHashMeasure m p).prod (Matrix.countSketchSignMeasure m)).prod
              (jointDataMeasure covMat noiseLaw n))) ∧
      cTh1Main p m (activeCount β)
          (Optimization.smallestEigenvalue covMat (compoundSymmetryMatrix_isHermitian p (1 / 2)))
          (β ⬝ᵥ β) (minActiveAbs β ^ 2) <
        (∫ x : ((Fin p → Fin m) × (Fin p → ℝ)) ×
            (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
          predSqError (effectiveCWMatrix x.1.1 x.1.2) β x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
          ∂(((Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega))).prod
              (Matrix.countSketchSignMeasure p)).prod
            (jointDataMeasure covMat noiseLaw n))) -
          (∫ x : ((Fin p → Fin m) × (Fin m → ℝ)) ×
              (Fin n → EuclideanSpace ℝ (Fin p)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin p) × ℝ,
            predSqError (effectiveCWMatrix x.1.1 (proportionalDiag x.1.1 β c x.1.2)) β
              x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
            ∂(((Matrix.countSketchHashMeasure m p (Nat.pos_of_ne_zero (by omega))).prod
                (Matrix.countSketchSignMeasure m)).prod
              (jointDataMeasure covMat noiseLaw n))) := by
  intro m n p covMat β noiseLaw σSq c
  have hCov : covMat.PosDef := compoundSymmetryMatrix_posDef 6 (by norm_num) (by norm_num)
  have hprob : IsProbabilityMeasure noiseLaw := inferInstance
  have hmem : MemLp id 2 noiseLaw := memLp_id_gaussianReal 2
  have hmean : ∫ e, e ∂noiseLaw = 0 := integral_id_gaussianReal
  have hvar : ∫ e, e ^ 2 ∂noiseLaw = σSq := by
    have hv := variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))
    rw [variance_eq_sub hmem] at hv
    simp only [Pi.pow_apply, id_eq, hmean, zero_pow two_ne_zero, sub_zero] at hv
    simpa [noiseLaw, σSq] using hv
  have hβ : β ≠ 0 := fun h ↦ by simpa [β] using congrFun h 0
  have hS := theorem1_surjective_pos_of_two_mul_lt (m := m) (n := n) (p := p)
    (by omega) (by omega) (by omega) (by omega) hCov hmem hmean hvar hβ (by norm_num : 0 < c)
  have hI := theorem1_iid_discard_pos_of_two_mul_lt (m := m) (n := n) (p := p)
    (by omega) (by omega) (by omega) (by omega) hCov hmem hmean hvar hβ (by norm_num : 0 < c)
  exact ⟨by omega, by omega, by omega, by omega, hCov, hprob, hmem, hmean, hvar, hβ,
    by norm_num, hS.1, hS.2, hI.2⟩

/-- Counterexample showing positivity of `cTh1Main` fails without `2 * m < p`:
with `p = 7, n = 6, m = 4` (satisfying `1 ≤ m`, `m + 1 < n`, `n < p`, `covMat.PosDef`, `β ≠ 0`),
`cTh1Main` is strictly negative (`-2 / 63 < 0`), whereas `cTh1Sharp` remains strictly positive. -/
theorem theorem1_cTh1Main_not_pos_without_two_mul_lt :
    let m : ℕ := 4
    let n : ℕ := 6
    let p : ℕ := 7
    let covMat : Matrix (Fin p) (Fin p) ℝ := 1
    let β : Fin p → ℝ := Pi.single 0 1
    1 ≤ m ∧ m + 1 < n ∧ n < p ∧ covMat.PosDef ∧ β ≠ 0 ∧
      cTh1Main p m (activeCount β)
          (Optimization.smallestEigenvalue covMat (Matrix.PosDef.one (n := Fin p)).1)
          (β ⬝ᵥ β) (minActiveAbs β ^ 2) < 0 ∧
      0 < cTh1Sharp p m
          (Optimization.smallestEigenvalue covMat (Matrix.PosDef.one (n := Fin p)).1)
          (β ⬝ᵥ β) := by
  intro m n p covMat β
  have hCov : covMat.PosDef := Matrix.PosDef.one
  have hβ : β ≠ 0 := fun h ↦ by simpa [β] using congrFun h 0
  have hlam : Optimization.smallestEigenvalue covMat (Matrix.PosDef.one (n := Fin p)).1 = 1 :=
    optimization_smallestEigenvalue_one
  have hdot : β ⬝ᵥ β = 1 := by
    simp [β, dotProduct, Pi.single_apply]
  have hact : activeSet β = {0} := by
    ext j; simp only [mem_activeSet_iff, Finset.mem_singleton, β, Pi.single_apply]
    aesop
  have hcnt : activeCount β = 1 := by rw [activeCount_def, hact, Finset.card_singleton]
  have htau : minActiveAbs β = 1 := by
    simp only [minActiveAbs_def, hact, Finset.singleton_nonempty, ↓reduceDIte,
      Finset.image_singleton, Finset.min'_singleton]
    simp [β]
  refine ⟨by omega, by omega, by omega, hCov, hβ, ?_, ?_⟩
  · rw [cTh1Main_def, hlam, hdot, hcnt, htau]; norm_num
  · rw [cTh1Sharp_def, hlam, hdot]; norm_num

/-- Strengthened counterexample including the exact `O(p⁻²)` remainder `cTh1ExactRemainder m p`:
even with the exact remainder included, at `p = 10, n = 9, m = 7`, `covMat = 1`,
`β = Pi.single 0 1`, all dimension and positive-definiteness assumptions hold yet
`cTh1Main + (a / (p - 1)) * m * λ_p * τ² * cTh1ExactRemainder m p < 0`. -/
theorem theorem1_cTh1WithExactRem_not_pos_without_two_mul_lt :
    let m : ℕ := 7
    let n : ℕ := 9
    let p : ℕ := 10
    let covMat : Matrix (Fin p) (Fin p) ℝ := 1
    let β : Fin p → ℝ := Pi.single 0 1
    1 ≤ m ∧ m + 1 < n ∧ n < p ∧ covMat.PosDef ∧ β ≠ 0 ∧
      cTh1Main p m (activeCount β)
            (Optimization.smallestEigenvalue covMat (Matrix.PosDef.one (n := Fin p)).1)
            (β ⬝ᵥ β) (minActiveAbs β ^ 2) +
          ((activeCount β : ℝ) / ((p : ℝ) - 1)) * (m : ℝ) *
            Optimization.smallestEigenvalue covMat (Matrix.PosDef.one (n := Fin p)).1 *
            (minActiveAbs β ^ 2) * cTh1ExactRemainder m p < 0 := by
  intro m n p covMat β
  have hCov : covMat.PosDef := Matrix.PosDef.one
  have hβ : β ≠ 0 := fun h ↦ by simpa [β] using congrFun h 0
  have hlam : Optimization.smallestEigenvalue covMat (Matrix.PosDef.one (n := Fin p)).1 = 1 :=
    optimization_smallestEigenvalue_one
  have hdot : β ⬝ᵥ β = 1 := by
    simp [β, dotProduct, Pi.single_apply]
  have hact : activeSet β = {0} := by
    ext j; simp only [mem_activeSet_iff, Finset.mem_singleton, β, Pi.single_apply]; aesop
  have hcnt : activeCount β = 1 := by rw [activeCount_def, hact, Finset.card_singleton]
  have htau : minActiveAbs β = 1 := by
    simp only [minActiveAbs_def, hact, Finset.singleton_nonempty, ↓reduceDIte,
      Finset.image_singleton, Finset.min'_singleton]
    simp [β]
  have he : expBinomUnitSecond m p ≤ 1 / 4 := by
    have hm0 : 0 < m := by omega
    let j₀ : Fin p := ⟨0, by omega⟩
    rw [← integral_fiberCard_sub_one_div_sq_iid (m := m) (p := p) hm0 (by omega) j₀]
    calc
      ∫ h, (((fiber h (h j₀)).card : ℝ) - 1) / ((fiber h (h j₀)).card : ℝ) ^ 2
          ∂Matrix.countSketchHashMeasure m p hm0
          ≤ ∫ _ : Fin p → Fin m, (1 / 4 : ℝ) ∂Matrix.countSketchHashMeasure m p hm0 := by
            refine integral_mono (integrable_countSketchHashMeasure hm0 _) (integrable_const _)
              fun h ↦ ?_
            have hc : (0 : ℝ) < (fiber h (h j₀)).card := by
              exact_mod_cast Finset.card_pos.mpr ⟨j₀, mem_fiber_self h j₀⟩
            rw [div_le_div_iff₀ (sq_pos_of_pos hc) (by norm_num)]
            nlinarith [sq_nonneg (((fiber h (h j₀)).card : ℝ) - 2)]
      _ = 1 / 4 := by simp [probReal_univ]
  have hrem_val :
      ((1 : ℝ) / ((p : ℝ) - 1)) *
          (1 - ((m : ℝ) + 1) / ((p : ℝ) - 1) + cTh1ExactRemainder m p) =
        expBinomUnitSecond m p / (m : ℝ) := by
    simp only [cTh1ExactRemainder_def, expBinomRemainder_def, show 2 ≤ p by omega, ↓reduceIte]
    have hpm1 : (p : ℝ) - 1 ≠ 0 := by norm_num [p]
    have hm_ne : (m : ℝ) ≠ 0 := by norm_num [m]
    field_simp [hpm1, hm_ne]; ring
  refine ⟨by omega, by omega, by omega, hCov, hβ, ?_⟩
  rw [cTh1Main_def, hlam, hdot, hcnt, htau, Nat.cast_one]
  have hm_ne : (m : ℝ) ≠ 0 := by norm_num [m]
  have h1 := congrArg (fun t ↦ (m : ℝ) * t) hrem_val
  rw [mul_div_cancel₀ _ hm_ne] at h1
  have hcombine :
      (1 : ℝ) * (1 * (1 - 2 * (m : ℝ) / (p : ℝ))) +
          (1 : ℝ) / ((p : ℝ) - 1) * (m : ℝ) * 1 * 1 ^ 2 *
            (1 - ((m : ℝ) + 1) / ((p : ℝ) - 1)) +
          (1 : ℝ) / ((p : ℝ) - 1) * (m : ℝ) * 1 * 1 ^ 2 * cTh1ExactRemainder m p =
        (1 - 2 * (m : ℝ) / (p : ℝ)) + expBinomUnitSecond m p := by
    linarith [show (1 : ℝ) * (1 * (1 - 2 * (m : ℝ) / (p : ℝ))) +
        (1 : ℝ) / ((p : ℝ) - 1) * (m : ℝ) * 1 * 1 ^ 2 *
          (1 - ((m : ℝ) + 1) / ((p : ℝ) - 1)) +
        (1 : ℝ) / ((p : ℝ) - 1) * (m : ℝ) * 1 * 1 ^ 2 * cTh1ExactRemainder m p =
      (1 - 2 * (m : ℝ) / (p : ℝ)) + (m : ℝ) * (((1 : ℝ) / ((p : ℝ) - 1)) *
        (1 - ((m : ℝ) + 1) / ((p : ℝ) - 1) + cTh1ExactRemainder m p)) by ring]
  rw [hcombine]
  norm_num [m, p] at he ⊢
  linarith

end NonVacuityAndErrata

end Papers.arxiv_2312_00130
