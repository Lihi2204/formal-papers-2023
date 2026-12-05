module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pesme, Nicolas Flammarion,
   "Saddle-to-Saddle Dynamics in Diagonal Linear Networks", arXiv:2304.00488 (v1),
   https://arxiv.org/abs/2304.00488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00488.Setup
public import PaperLib.Optimization.SparseSphere.Basic
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Sign-Constrained Cones, KKT Optimality, and Equicorrelation Rank

This module develops the convex-analytic and linear-algebraic foundations for Algorithm 1
(`Sections/intuition.tex` and `Appendix/appendix.tex` Section D.1) of Scott Pesme and Nicolas
Flammarion, *Saddle-to-Saddle Dynamics in Diagonal Linear Networks* (`arXiv:2304.00488v1`):

- Sign-constrained cone `algConstraintSet`, equicorrelation set `equicorrSet`, KKT optimality
  characterization `isMinOn_algConstraintSet_iff_kkt`, support-minimization consequence
  `isMinOn_algConstraintSet_implies_isMinOn_supp`, and coordinate characterization of the `ℓ₁`
  subdifferential `subdifferential_l1Norm_iff` (properties `(K1)`–`(K4)`).
- Row-span predicate `inRowSpan` and its closure properties (`inRowSpan_zero`, `inRowSpan_add`,
  `inRowSpan_smul`, `inRowSpan_sub`, `neg_smul_quadGrad_inRowSpan`).
- Full-rank equicorrelation lemma `linearIndependent_equicorrSet_of_generalPosition` under
  `GeneralPosition X`, unique constrained existence `existsUnique_isMinOn_algConstraintSet`, and
  canonical minimizer `constrainedQuadMin`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_00488

open Filter Finset Matrix Metric Set Topology Real
open scoped BigOperators InnerProductSpace

/-! ### 1. Sign-Constrained Cone, Equicorrelation Set, KKT, and `(K1)`–`(K4)` -/

/-- Sign-constrained cone of predictors compatible with dual variable `s`:
`β_i ≥ 0` if `s_i = 1`, `β_i ≤ 0` if `s_i = -1`, and `β_i = 0` otherwise. -/
def algConstraintSet {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {β | ∀ i : Fin d,
    (s i = 1 → 0 ≤ β i) ∧ (s i = -1 → β i ≤ 0) ∧ (s i ≠ 1 → s i ≠ -1 → β i = 0)}

/-- Definitional equality for `algConstraintSet`. -/
theorem algConstraintSet_def {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) :
    algConstraintSet s =
      {β | ∀ i : Fin d,
        (s i = 1 → 0 ≤ β i) ∧ (s i = -1 → β i ≤ 0) ∧ (s i ≠ 1 → s i ≠ -1 → β i = 0)} :=
  rfl

@[simp]
theorem mem_algConstraintSet_iff {d : ℕ} (s β : EuclideanSpace ℝ (Fin d)) :
    β ∈ algConstraintSet s ↔
      ∀ i : Fin d,
        (s i = 1 → 0 ≤ β i) ∧ (s i = -1 → β i ≤ 0) ∧ (s i ≠ 1 → s i ≠ -1 → β i = 0) :=
  Iff.rfl

/-- Zero always belongs to `algConstraintSet s`. -/
theorem zero_mem_algConstraintSet {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ algConstraintSet s := by
  simp

/-- `algConstraintSet s` is convex. -/
theorem convex_algConstraintSet {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (algConstraintSet s) := by
  intro β₁ h₁ β₂ h₂ a b ha hb hab
  rw [mem_algConstraintSet_iff] at h₁ h₂ ⊢
  intro i
  refine ⟨fun h1 ↦ ?_, fun hm1 ↦ ?_, fun hn1 hnm1 ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha ((h₁ i).1 h1)) (mul_nonneg hb ((h₂ i).1 h1))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha ((h₁ i).2.1 hm1))
      (mul_nonpos_of_nonneg_of_nonpos hb ((h₂ i).2.1 hm1))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (h₁ i).2.2 hn1 hnm1,
      (h₂ i).2.2 hn1 hnm1, mul_zero, add_zero]

/-- `algConstraintSet s` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_algConstraintSet {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) :
    IsClosed (algConstraintSet s) := by
  have heq : algConstraintSet s =
      ⋂ i : Fin d, {β : EuclideanSpace ℝ (Fin d) |
        (s i = 1 → 0 ≤ β i) ∧ (s i = -1 → β i ≤ 0) ∧
          (s i ≠ 1 → s i ≠ -1 → β i = 0)} := by
    ext β
    simp
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  have hcont : Continuous (fun β : EuclideanSpace ℝ (Fin d) ↦ β i) :=
    PiLp.continuous_apply 2 (fun _ ↦ ℝ) i
  by_cases h1 : s i = 1
  · convert isClosed_le (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))
      hcont using 1
    ext β
    simp [h1]; norm_num
  · by_cases hm1 : s i = -1
    · convert isClosed_le hcont
        (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) using 1
      ext β
      simp [hm1]; norm_num
    · convert isClosed_eq hcont
        (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) using 1
      ext β
      simp [h1, hm1]

/-- The equicorrelation set `I = {i | s_i = 1 ∨ s_i = -1}`. -/
def equicorrSet {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) : Finset (Fin d) := by
  classical exact Finset.univ.filter fun i ↦ s i = 1 ∨ s i = -1

@[simp]
theorem mem_equicorrSet_iff {d : ℕ} (s : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    i ∈ equicorrSet s ↔ s i = 1 ∨ s i = -1 := by
  classical simp [equicorrSet]

/-- Any point in `algConstraintSet s` vanishes outside `equicorrSet s`. -/
theorem eq_zero_of_notMem_equicorrSet {d : ℕ} {s β : EuclideanSpace ℝ (Fin d)}
    (hβ : β ∈ algConstraintSet s) {i : Fin d} (hi : i ∉ equicorrSet s) : β i = 0 := by
  rw [mem_equicorrSet_iff, not_or] at hi
  exact ((mem_algConstraintSet_iff s β).1 hβ i).2.2 hi.1 hi.2

private lemma quadLoss_add_smul_single {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : ℝ) :
    quadLoss X y (β + t • EuclideanSpace.single i (1 : ℝ)) =
      quadLoss X y β + t * quadGrad X y β i +
        t ^ 2 * ((2 * (n : ℝ))⁻¹ *
          ∑ r : Fin n, ⟪EuclideanSpace.single i (1 : ℝ), matrixRow X r⟫_ℝ ^ 2) := by
  have ht := quadLoss_taylor X y β (β + t • EuclideanSpace.single i (1 : ℝ))
  rw [add_sub_cancel_left, inner_smul_right, EuclideanSpace.inner_single_right] at ht
  simp only [starRingEnd_apply, star_trivial, one_mul] at ht
  have hs : ∑ r : Fin n, ⟪t • EuclideanSpace.single i (1 : ℝ), matrixRow X r⟫_ℝ ^ 2 =
      t ^ 2 * ∑ r : Fin n, ⟪EuclideanSpace.single i (1 : ℝ), matrixRow X r⟫_ℝ ^ 2 := by
    simp_rw [inner_smul_left, starRingEnd_apply, star_trivial, mul_pow, ← Finset.mul_sum]
  rw [ht, hs]
  ring

private lemma nonneg_of_forall_pos_le_quad {a Q : ℝ} (hQ : 0 ≤ Q)
    (h : ∀ t : ℝ, 0 < t → 0 ≤ t * a + t ^ 2 * Q) : 0 ≤ a := by
  by_contra hlt
  push Not at hlt
  set t : ℝ := min 1 ((-a) / (2 * (Q + 1)))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.2 hlt) (by positivity))
  have ht_le : t ≤ (-a) / (2 * (Q + 1)) := min_le_right _ _
  have hQ1 : t * Q ≤ (-a) / 2 := by
    have h1 : t * (Q + 1) ≤ (-a) / 2 := by
      have hmul := mul_le_mul_of_nonneg_right ht_le (by positivity : 0 ≤ Q + 1)
      refine hmul.trans_eq ?_
      field_simp [show Q + 1 ≠ 0 by positivity]
    nlinarith [ht_pos]
  have h0 := h t ht_pos
  have hpos2 : 0 ≤ a + t * Q := by nlinarith
  linarith

private lemma add_smul_single_mem_algConstraintSet {d : ℕ} {s β : EuclideanSpace ℝ (Fin d)}
    (hβ : β ∈ algConstraintSet s) {i : Fin d} {t : ℝ}
    (h1 : s i = 1 → 0 ≤ β i + t) (hm1 : s i = -1 → β i + t ≤ 0)
    (h0 : s i ≠ 1 → s i ≠ -1 → t = 0) :
    β + t • EuclideanSpace.single i (1 : ℝ) ∈ algConstraintSet s := by
  rw [mem_algConstraintSet_iff] at hβ ⊢
  intro j
  by_cases hj : j = i
  · subst hj
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_true, mul_one]
    exact ⟨h1, hm1, fun hn1 hnm1 ↦ by rw [(hβ j).2.2 hn1 hnm1, h0 hn1 hnm1, add_zero]⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      ite_eq_right hj, mul_zero, add_zero]
    exact hβ j

private lemma zero_le_sign_mul_quadGrad_of_isMinOn {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {s β : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (quadLoss X y) (algConstraintSet s) β) (i : Fin d) {σ δ : ℝ} (hδ : 0 < δ)
    (hfeas : ∀ t : ℝ, 0 < t → t < δ →
      β + (σ * t) • EuclideanSpace.single i (1 : ℝ) ∈ algConstraintSet s) :
    0 ≤ σ * quadGrad X y β i := by
  set Q : ℝ := (2 * (n : ℝ))⁻¹ *
    ∑ r : Fin n, ⟪EuclideanSpace.single i (1 : ℝ), matrixRow X r⟫_ℝ ^ 2
  have hQ_sq : 0 ≤ σ ^ 2 * Q := by positivity
  refine nonneg_of_forall_pos_le_quad hQ_sq fun t ht ↦ ?_
  set t' : ℝ := min t (δ / 2)
  have ht'_pos : 0 < t' := lt_min ht (half_pos hδ)
  have ht'_lt : t' < δ := (min_le_right t (δ / 2)).trans_lt (half_lt_self hδ)
  have hle := hmin (hfeas t' ht'_pos ht'_lt)
  have hq := quadLoss_add_smul_single X y β i (σ * t')
  change quadLoss X y β ≤ quadLoss X y (β + (σ * t') • EuclideanSpace.single i (1 : ℝ)) at hle
  have hquad' : 0 ≤ t' * (σ * quadGrad X y β i + t' * (σ ^ 2 * Q)) := by nlinarith
  have hlin : 0 ≤ σ * quadGrad X y β i + t' * (σ ^ 2 * Q) :=
    (mul_nonneg_iff_of_pos_left ht'_pos).1 hquad'
  have ht'_le : t' * (σ ^ 2 * Q) ≤ t * (σ ^ 2 * Q) :=
    mul_le_mul_of_nonneg_right (min_le_left t (δ / 2)) hQ_sq
  nlinarith

/-- KKT characterization of minimizers of `quadLoss X y` over `algConstraintSet s`. -/
theorem isMinOn_algConstraintSet_iff_kkt {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (s β : EuclideanSpace ℝ (Fin d)) :
    (β ∈ algConstraintSet s ∧ IsMinOn (quadLoss X y) (algConstraintSet s) β) ↔
      β ∈ algConstraintSet s ∧
        ∀ i : Fin d,
          (s i = 1 → 0 ≤ quadGrad X y β i) ∧
            (s i = -1 → quadGrad X y β i ≤ 0) ∧
            (β i ≠ 0 → quadGrad X y β i = 0) := by
  constructor
  · rintro ⟨hβ, hmin⟩
    refine ⟨hβ, fun i ↦ ?_⟩
    have hi := (mem_algConstraintSet_iff s β).1 hβ i
    have hpos_step : s i = 1 → 0 ≤ quadGrad X y β i := fun h1 ↦ by
      simpa using zero_le_sign_mul_quadGrad_of_isMinOn X y hmin i (σ := 1) (δ := 1) zero_lt_one
        fun t ht _ ↦ add_smul_single_mem_algConstraintSet hβ
          (fun _ ↦ by linarith [hi.1 h1]) (fun hm1 ↦ by linarith [h1, hm1])
          (fun hn1 _ ↦ absurd h1 hn1)
    have hneg_step : s i = -1 → quadGrad X y β i ≤ 0 := fun hm1 ↦ by
      have hnn := zero_le_sign_mul_quadGrad_of_isMinOn X y hmin i (σ := -1) (δ := 1) zero_lt_one
        fun t ht _ ↦ add_smul_single_mem_algConstraintSet hβ
          (fun h1 ↦ by linarith [h1, hm1]) (fun _ ↦ by linarith [hi.2.1 hm1])
          (fun _ hnm1 ↦ absurd hm1 hnm1)
      linarith
    refine ⟨hpos_step, hneg_step, fun hne ↦ ?_⟩
    by_cases h1 : s i = 1
    · have hge := hpos_step h1
      have hb_pos : 0 < β i := lt_of_le_of_ne (hi.1 h1) hne.symm
      have hnn := zero_le_sign_mul_quadGrad_of_isMinOn X y hmin i (σ := -1) (δ := β i) hb_pos
        fun t _ hlt ↦ add_smul_single_mem_algConstraintSet hβ
          (fun _ ↦ by linarith) (fun hm1 ↦ by linarith [h1, hm1])
          (fun hn1 _ ↦ absurd h1 hn1)
      linarith
    · by_cases hm1 : s i = -1
      · have hle := hneg_step hm1
        have hb_neg : β i < 0 := lt_of_le_of_ne (hi.2.1 hm1) hne
        have hnn := zero_le_sign_mul_quadGrad_of_isMinOn X y hmin i (σ := 1) (δ := -β i)
          (neg_pos.2 hb_neg) fun t _ hlt ↦ add_smul_single_mem_algConstraintSet hβ
            (fun h1' ↦ absurd h1' h1) (fun _ ↦ by linarith) (fun _ hnm1 ↦ absurd hm1 hnm1)
        linarith
      · exact absurd (hi.2.2 h1 hm1) hne
  · rintro ⟨hβ, hkkt⟩
    refine ⟨hβ, fun β' hβ' ↦ ?_⟩
    have ht := quadLoss_taylor X y β β'
    have hquad_nn : 0 ≤ (2 * (n : ℝ))⁻¹ * ∑ r : Fin n, ⟪β' - β, matrixRow X r⟫_ℝ ^ 2 := by
      positivity
    have hinner_nn : 0 ≤ ⟪quadGrad X y β, β' - β⟫_ℝ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      have hi1 := (mem_algConstraintSet_iff s β).1 hβ i
      have hi2 := (mem_algConstraintSet_iff s β').1 hβ' i
      have hk := hkkt i
      by_cases h1 : s i = 1
      · by_cases hb : β i = 0
        · rw [hb, sub_zero]; exact mul_nonneg (hi2.1 h1) (hk.1 h1)
        · rw [hk.2.2 hb, mul_zero]
      · by_cases hm1 : s i = -1
        · by_cases hb : β i = 0
          · rw [hb, sub_zero]; exact mul_nonneg_of_nonpos_of_nonpos (hi2.2.1 hm1) (hk.2.1 hm1)
          · rw [hk.2.2 hb, mul_zero]
        · rw [hi1.2.2 h1 hm1, hi2.2.2 h1 hm1, sub_self, zero_mul]
    change quadLoss X y β ≤ quadLoss X y β'
    linarith

/-- Every constrained minimizer on `algConstraintSet s` minimizes `quadLoss X y` over its support
subspace and satisfies `|β_i| * ∇L(β)_i = 0`. -/
theorem isMinOn_algConstraintSet_implies_isMinOn_supp {n d : ℕ}
    (X : Matrix (Fin n) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin n))
    {s β : EuclideanSpace ℝ (Fin d)} (hβ : β ∈ algConstraintSet s)
    (hmin : IsMinOn (quadLoss X y) (algConstraintSet s) β) :
    IsMinOn (quadLoss X y) {β' : EuclideanSpace ℝ (Fin d) | ∀ i, β i = 0 → β' i = 0} β ∧
      ∀ i : Fin d, |β i| * quadGrad X y β i = 0 := by
  have hkkt := ((isMinOn_algConstraintSet_iff_kkt X y s β).1 ⟨hβ, hmin⟩).2
  refine ⟨fun β' hβ' ↦ ?_, fun i ↦ ?_⟩
  · have ht := quadLoss_taylor X y β β'
    have hquad_nn : 0 ≤ (2 * (n : ℝ))⁻¹ * ∑ r : Fin n, ⟪β' - β, matrixRow X r⟫_ℝ ^ 2 := by
      positivity
    have hinner : ⟪quadGrad X y β, β' - β⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      by_cases hb : β i = 0
      · rw [hb, hβ' i hb, sub_self, zero_mul]
      · rw [(hkkt i).2.2 hb, mul_zero]
    change quadLoss X y β ≤ quadLoss X y β'
    linarith
  · by_cases hb : β i = 0
    · rw [hb, abs_zero, zero_mul]
    · rw [(hkkt i).2.2 hb, mul_zero]

/-- Coordinate characterization of the `ℓ₁`-norm subdifferential `∂‖β‖₁`, corresponding to
properties `(K1)`–`(K4)`. -/
theorem subdifferential_l1Norm_iff {d : ℕ} (s β : EuclideanSpace ℝ (Fin d)) :
    s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun x ↦ (EuclideanSpace.l1Norm x : EReal)) β ↔
      ∀ i : Fin d,
        s i ∈ Icc (-1 : ℝ) 1 ∧
          (0 < β i → s i = 1) ∧
          (β i < 0 → s i = -1) ∧
          (s i = 1 → 0 ≤ β i) ∧
          (s i = -1 → β i ≤ 0) ∧
          (s i ∈ Ioo (-1 : ℝ) 1 → β i = 0) := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro h i
    have hline : ∀ t : ℝ, |β i| + t * s i ≤ |β i + t| := fun t ↦ by
      have hspec := h (β + t • EuclideanSpace.single i (1 : ℝ))
      rw [add_sub_cancel_left, map_smul, LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul,
        EuclideanSpace.inner_single_left] at hspec
      simp only [starRingEnd_apply, star_trivial, one_mul, EuclideanSpace.l1Norm_def] at hspec
      have hsplit : ∑ j : Fin d, |(β + t • EuclideanSpace.single i (1 : ℝ)) j| -
          ∑ j : Fin d, |β j| = |β i + t| - |β i| := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [hj]
        · intro hi_mem
          exact absurd (Finset.mem_univ i) hi_mem
      linarith
    have h1 := hline 1
    have hm1 := hline (-1)
    have hs_le : s i ≤ 1 := by linarith [abs_add_le (β i) 1, show |(1 : ℝ)| = 1 by norm_num]
    have hs_ge : -1 ≤ s i := by linarith [abs_add_le (β i) (-1), show |(-1 : ℝ)| = 1 by norm_num]
    have hzero := hline (-β i)
    simp only [add_neg_cancel, abs_zero] at hzero
    have hpos_s : 0 < β i → s i = 1 := fun hb ↦ by
      rw [abs_of_pos hb] at hzero
      have hs1 : 1 ≤ s i := by nlinarith
      linarith
    have hneg_s : β i < 0 → s i = -1 := fun hb ↦ by
      rw [abs_of_neg hb] at hzero
      have hsm1 : s i ≤ -1 := by nlinarith
      linarith
    refine ⟨⟨hs_ge, hs_le⟩, hpos_s, hneg_s, ?_, ?_, ?_⟩
    · intro hs1; by_contra hlt; push Not at hlt; linarith [hneg_s hlt]
    · intro hsm1; by_contra hgt; push Not at hgt; linarith [hpos_s hgt]
    · intro hoo
      rcases lt_trichotomy (β i) 0 with hlt | heq | hgt
      · linarith [hneg_s hlt, hoo.1]
      · exact heq
      · linarith [hpos_s hgt, hoo.2]
  · intro h x'
    rw [EuclideanSpace.l1Norm_def, EuclideanSpace.l1Norm_def, innerₗ_apply_apply, PiLp.inner_apply]
    have hsub_le : ∑ i : Fin d, |β i| + ∑ i : Fin d, ⟪(x' - β) i, s i⟫_ℝ ≤
        ∑ i : Fin d, |x' i| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      obtain ⟨⟨hs_ge, hs_le⟩, hpos_s, hneg_s, _, _, _⟩ := h i
      have hmul_eq : β i * s i = |β i| := by
        rcases lt_trichotomy (β i) 0 with hlt | heq | hgt
        · rw [hneg_s hlt, abs_of_neg hlt]; ring
        · simp [heq]
        · rw [hpos_s hgt, abs_of_pos hgt]; ring
      have hterm : (x' i - β i) * s i = x' i * s i - |β i| := by rw [sub_mul, hmul_eq]
      have hle_abs : x' i * s i ≤ |x' i| := by
        calc x' i * s i ≤ |x' i * s i| := le_abs_self _
          _ = |x' i| * |s i| := abs_mul _ _
          _ ≤ |x' i| * 1 := mul_le_mul_of_nonneg_left (abs_le.2 ⟨hs_ge, hs_le⟩) (abs_nonneg _)
          _ = |x' i| := mul_one _
      linarith
    exact hsub_le

/-- Any `β ∈ algConstraintSet s` with `s ∈ [-1, 1]^d` has `s ∈ ∂‖β‖₁`. -/
theorem mem_subdifferential_l1Norm_of_mem_algConstraintSet {d : ℕ}
    {s β : EuclideanSpace ℝ (Fin d)} (hs : ∀ i, s i ∈ Icc (-1 : ℝ) 1)
    (hβ : β ∈ algConstraintSet s) :
    s ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun x ↦ (EuclideanSpace.l1Norm x : EReal)) β := by
  rw [subdifferential_l1Norm_iff]
  intro i
  have hi := (mem_algConstraintSet_iff s β).1 hβ i
  have hpos : 0 < β i → s i = 1 := fun hb ↦ by
    by_contra hn1
    by_cases hm1 : s i = -1
    · linarith [hi.2.1 hm1]
    · linarith [hi.2.2 hn1 hm1]
  have hneg : β i < 0 → s i = -1 := fun hb ↦ by
    by_contra hnm1
    by_cases h1 : s i = 1
    · linarith [hi.1 h1]
    · linarith [hi.2.2 h1 hnm1]
  refine ⟨hs i, hpos, hneg, hi.1, hi.2.1, fun hoo ↦ hi.2.2 hoo.2.ne hoo.1.ne'⟩

/-! ### 2. Row-Span Membership, Full-Rank Equicorrelation Lemma, and Unique Existence -/

/-- Dual vector `s` lies in the row span of `X`, i.e., `s = Xᵀ r` for some `r ∈ ℝ^n`. -/
def inRowSpan {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ r : EuclideanSpace ℝ (Fin n), ∀ j : Fin d, s j = ⟪matrixCol X j, r⟫_ℝ

/-- Definitional characterization of `inRowSpan`. -/
theorem inRowSpan_iff {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    inRowSpan X s ↔
      ∃ r : EuclideanSpace ℝ (Fin n), ∀ j : Fin d, s j = ⟪matrixCol X j, r⟫_ℝ :=
  Iff.rfl

/-- `0` lies in the row span of `X`. -/
theorem inRowSpan_zero {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) :
    inRowSpan X (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨0, fun _ ↦ by simp⟩

/-- `inRowSpan X` is closed under addition. -/
theorem inRowSpan_add {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {s₁ s₂ : EuclideanSpace ℝ (Fin d)} (h₁ : inRowSpan X s₁) (h₂ : inRowSpan X s₂) :
    inRowSpan X (s₁ + s₂) := by
  obtain ⟨r₁, hr₁⟩ := h₁
  obtain ⟨r₂, hr₂⟩ := h₂
  refine ⟨r₁ + r₂, fun j ↦ ?_⟩
  simp [PiLp.add_apply, hr₁ j, hr₂ j, inner_add_right]

/-- `inRowSpan X` is closed under scalar multiplication. -/
theorem inRowSpan_smul {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ) (c : ℝ)
    {s : EuclideanSpace ℝ (Fin d)} (hs : inRowSpan X s) :
    inRowSpan X (c • s) := by
  obtain ⟨r, hr⟩ := hs
  refine ⟨c • r, fun j ↦ ?_⟩
  simp [PiLp.smul_apply, hr j, inner_smul_right]

/-- `inRowSpan X` is closed under subtraction. -/
theorem inRowSpan_sub {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    {s₁ s₂ : EuclideanSpace ℝ (Fin d)} (h₁ : inRowSpan X s₁) (h₂ : inRowSpan X s₂) :
    inRowSpan X (s₁ - s₂) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ s₂]
  exact inRowSpan_add X h₁ (inRowSpan_smul X (-1) h₂)

/-- Every scalar multiple of `-quadGrad X y β` lies in the row span of `X`. -/
theorem neg_smul_quadGrad_inRowSpan {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (β : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    inRowSpan X (-(c • quadGrad X y β)) := by
  refine ⟨WithLp.toLp 2 fun i : Fin n ↦ -(c * (n : ℝ)⁻¹ * (⟪β, matrixRow X i⟫_ℝ - y i)),
    fun j ↦ ?_⟩
  rw [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, quadGrad_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, matrixCol_apply]
  have hterm : ∀ i : Fin n,
      -(c * (n : ℝ)⁻¹) * (X i j * (⟪β, matrixRow X i⟫_ℝ - y i)) =
        -(c * (n : ℝ)⁻¹ * (⟪β, matrixRow X i⟫_ℝ - y i)) * X i j := fun i ↦ by ring
  calc -(c * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i j * (⟪β, matrixRow X i⟫_ℝ - y i)))
      = -(c * (n : ℝ)⁻¹) * ∑ i : Fin n, X i j * (⟪β, matrixRow X i⟫_ℝ - y i) := by ring
    _ = ∑ i : Fin n, -(c * (n : ℝ)⁻¹) * (X i j * (⟪β, matrixRow X i⟫_ℝ - y i)) :=
        Finset.mul_sum _ _ _
    _ = ∑ i : Fin n, -(c * (n : ℝ)⁻¹ * (⟪β, matrixRow X i⟫_ℝ - y i)) * X i j :=
        Finset.sum_congr rfl fun i _ ↦ hterm i

private lemma equicorr_not_linearIndependent_contradiction {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} (hgp : GeneralPosition X)
    {s : EuclideanSpace ℝ (Fin d)} {r : EuclideanSpace ℝ (Fin n)}
    (hr : ∀ j : Fin d, s j = ⟪matrixCol X j, r⟫_ℝ)
    (hdep : ¬ LinearIndependent ℝ (fun j : equicorrSet s ↦ matrixCol X j)) : False := by
  classical
  set deps : Finset (Finset (Fin d)) :=
    (equicorrSet s).powerset.filter fun T ↦ ¬ LinearIndependent ℝ (fun j : T ↦ matrixCol X j)
  have hmem_self : equicorrSet s ∈ deps :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.Subset.rfl, hdep⟩
  obtain ⟨J, hJ_mem, hJ_min⟩ :=
    Finset.exists_min_image deps Finset.card ⟨equicorrSet s, hmem_self⟩
  have hJ_sub : J ⊆ equicorrSet s := Finset.mem_powerset.1 (Finset.mem_filter.1 hJ_mem).1
  have hJ_dep : ¬ LinearIndependent ℝ (fun j : J ↦ matrixCol X j) :=
    (Finset.mem_filter.1 hJ_mem).2
  have hJ_ne : J.Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    subst h_empty
    exact hJ_dep linearIndependent_empty_type
  obtain ⟨i₀, hi₀⟩ := hJ_ne
  set J' : Finset (Fin d) := J.erase i₀
  have hJ'_sub : J' ⊂ J := Finset.erase_ssubset hi₀
  have hJ'_li : LinearIndependent ℝ (fun j : J' ↦ matrixCol X j) := by
    by_contra hdep'
    have hmem' : J' ∈ deps :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hJ'_sub.subset.trans hJ_sub), hdep'⟩
    exact (not_le.2 (Finset.card_lt_card hJ'_sub)) (hJ_min J' hmem')
  obtain ⟨c, hc_sum, ⟨⟨j_ne, hj_ne⟩, hcj_ne⟩⟩ := Fintype.not_linearIndependent_iff.1 hJ_dep
  let g : Fin d → ℝ := fun j ↦ if h : j ∈ J then c ⟨j, h⟩ else 0
  have hsum_J : ∑ j ∈ J, g j • matrixCol X j = 0 := by
    have h1 : ∑ j ∈ J, g j • matrixCol X j = ∑ j : J, c j • matrixCol X j := by
      rw [← Finset.sum_coe_sort J (fun j ↦ g j • matrixCol X j)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [g, j.2]
    exact h1.trans hc_sum
  have hpart : g i₀ • matrixCol X i₀ + ∑ j ∈ J', g j • matrixCol X j = 0 := by
    rw [← hsum_J, ← Finset.add_sum_erase J _ hi₀]
  have hgi₀_ne : g i₀ ≠ 0 := by
    intro hg0
    have hj_mem' : j_ne ∈ J' := Finset.mem_erase.2 ⟨fun h ↦ by
      subst h; exact hcj_ne (by simpa [g, hi₀] using hg0), hj_ne⟩
    have hsum' : ∑ j : J', g j.1 • matrixCol X j.1 = 0 := by
      rw [Finset.sum_coe_sort J' (fun j ↦ g j • matrixCol X j)]
      simpa [hg0] using hpart
    have h0 := (Fintype.linearIndependent_iff.1 hJ'_li) (fun j : J' ↦ g j.1) hsum' ⟨j_ne, hj_mem'⟩
    exact hcj_ne (by simpa [g, hj_ne] using h0)
  let d' : Fin d → ℝ := fun j ↦ -(g j) / g i₀
  have hi₀_eq : matrixCol X i₀ = ∑ j ∈ J', d' j • matrixCol X j := by
    have hneg : g i₀ • matrixCol X i₀ = -∑ j ∈ J', g j • matrixCol X j :=
      eq_neg_of_add_eq_zero_left hpart
    have hsm : matrixCol X i₀ = (g i₀)⁻¹ • (-∑ j ∈ J', g j • matrixCol X j) := by
      rw [← hneg, inv_smul_smul₀ hgi₀_ne]
    rw [hsm, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, ← neg_smul]
    congr 1
    dsimp [d']
    ring
  have hs_sq : ∀ j ∈ equicorrSet s, s j * s j = 1 := fun j hj ↦ by
    rcases (mem_equicorrSet_iff s j).1 hj with h | h <;> simp [h]
  let a : Fin d → ℝ := fun j ↦ s i₀ * s j * d' j
  have hcomb : ∑ j ∈ J', a j • (s j • matrixCol X j) = s i₀ • matrixCol X i₀ := by
    calc ∑ j ∈ J', a j • (s j • matrixCol X j)
        = ∑ j ∈ J', (s i₀ * (s j * s j) * d' j) • matrixCol X j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul]; congr 1; dsimp [a]; ring
      _ = ∑ j ∈ J', (s i₀ * d' j) • matrixCol X j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [hs_sq j (hJ_sub (Finset.mem_of_mem_erase hj)), mul_one]
      _ = s i₀ • ∑ j ∈ J', d' j • matrixCol X j := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
      _ = s i₀ • matrixCol X i₀ := by rw [← hi₀_eq]
  have ha_sum : ∑ j ∈ J', a j = 1 := by
    have hinner := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ ⟪v, r⟫_ℝ) hcomb
    simp only [sum_inner, inner_smul_left, starRingEnd_apply, star_trivial, ← hr] at hinner
    have hleft : ∑ j ∈ J', a j * (s j * s j) = ∑ j ∈ J', a j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hs_sq j (hJ_sub (Finset.mem_of_mem_erase hj)), mul_one]
    rw [hleft, hs_sq i₀ (hJ_sub hi₀)] at hinner
    exact hinner
  have hk_le : J'.card ≤ min n d := by
    refine le_min ?_ (by simpa using Finset.card_le_univ J')
    have hfin := hJ'_li.fintype_card_le_finrank
    simpa [finrank_euclideanSpace_fin, Fintype.card_coe] using hfin
  let e : Fin J'.card ≃ J' :=
    (Fin.castOrderIso (Fintype.card_coe J')).toEquiv.symm.trans (Fintype.equivFin J').symm
  let idx : Fin J'.card ↪ Fin d :=
    ⟨fun t ↦ (e t).1, fun _ _ ht ↦ e.injective (Subtype.ext ht)⟩
  let σ : Fin J'.card → ℝ := fun t ↦ s (idx t)
  have hσ : ∀ t, σ t = 1 ∨ σ t = -1 := fun t ↦
    (mem_equicorrSet_iff s (idx t)).1 (hJ_sub (Finset.mem_of_mem_erase (e t).2))
  have hi₀_not_range : i₀ ∉ Set.range idx := by
    rintro ⟨t, ht⟩
    have hmem : i₀ ∈ J' := by
      change (e t).1 = i₀ at ht
      rw [← ht]
      exact (e t).2
    exact (Finset.notMem_erase i₀ J) hmem
  have haff : s i₀ • matrixCol X i₀ ∈
      affineSpan ℝ (Set.range fun t : Fin J'.card ↦ σ t • matrixCol X (idx t)) := by
    rw [mem_affineSpan_range_iff]
    refine ⟨fun t ↦ a (idx t), ?_, ?_⟩
    · have h1 := e.sum_comp (fun j : J' ↦ a j.1)
      have h2 := Finset.sum_coe_sort J' a
      exact h1.trans (h2.trans ha_sum)
    · have h1 := e.sum_comp (fun j : J' ↦ a j.1 • (s j.1 • matrixCol X j.1))
      have h2 := Finset.sum_coe_sort J' (fun j ↦ a j • (s j • matrixCol X j))
      exact h1.trans (h2.trans hcomb)
  exact (generalPosition_iff X).1 hgp J'.card hk_le idx σ hσ i₀ hi₀_not_range (s i₀)
    ((mem_equicorrSet_iff s i₀).1 (hJ_sub hi₀)) haff

/-- **Full-rank equicorrelation lemma** (Lemma 2 of Tibshirani 2013 / Appendix D.1):
under `GeneralPosition X`, if `s ∈ rowSpan X`, then the columns of `X` indexed by `equicorrSet s`
are linearly independent and `(equicorrSet s).card ≤ min n d`. -/
theorem linearIndependent_equicorrSet_of_generalPosition {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} (hgp : GeneralPosition X)
    {s : EuclideanSpace ℝ (Fin d)} (hrow : inRowSpan X s) :
    LinearIndependent ℝ (fun j : equicorrSet s ↦ matrixCol X j) ∧
      (equicorrSet s).card ≤ min n d := by
  obtain ⟨r, hr⟩ := hrow
  have hli : LinearIndependent ℝ (fun j : equicorrSet s ↦ matrixCol X j) := by
    by_contra hdep
    exact equicorr_not_linearIndependent_contradiction hgp hr hdep
  refine ⟨hli, le_min ?_ (by simpa using Finset.card_le_univ (equicorrSet s))⟩
  have hfin := hli.fintype_card_le_finrank
  rw [finrank_euclideanSpace_fin, Fintype.card_coe] at hfin
  exact hfin

private lemma eq_zero_on_equicorrSubspace_of_row_inner_zero {n d : ℕ}
    {X : Matrix (Fin n) (Fin d) ℝ} {s : EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ (fun j : equicorrSet s ↦ matrixCol X j))
    {u : EuclideanSpace ℝ (Fin d)} (hu_V : ∀ j : Fin d, j ∉ equicorrSet s → u j = 0)
    (heach0 : ∀ i : Fin n, ⟪u, matrixRow X i⟫_ℝ = 0) : u = 0 := by
  have hcomb : (∑ j : equicorrSet s, u j • matrixCol X j) = 0 := by
    ext i
    have hsum_apply : ∀ (t : Finset (equicorrSet s))
        (f : equicorrSet s → EuclideanSpace ℝ (Fin n)),
        (∑ j ∈ t, f j) i = ∑ j ∈ t, f j i := fun t f ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_apply, PiLp.zero_apply]
    have hrow := heach0 i
    rw [inner_matrixRow_eq] at hrow
    have hsplit : ∑ j : Fin d, X i j * u j = ∑ j : equicorrSet s, u j * X i j := by
      have hsum_univ : ∑ j : Fin d, X i j * u j = ∑ j ∈ equicorrSet s, u j * X i j := by
        rw [← Finset.sum_subset (Finset.subset_univ (equicorrSet s))]
        · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        · intro j _ hj; simp [hu_V j hj]
      exact hsum_univ.trans (Finset.sum_coe_sort (equicorrSet s) (fun j ↦ u j * X i j)).symm
    have hsub : ∑ j : equicorrSet s, (u j • matrixCol X j) i =
        ∑ j : equicorrSet s, u j * X i j :=
      Finset.sum_congr rfl fun j _ ↦ by simp [matrixCol_apply]
    rw [hsub, ← hsplit, hrow]
  have hcoeff0 := (linearIndependent_iff'.1 hli) Finset.univ (fun j ↦ u j) hcomb
  ext j
  by_cases hj : j ∈ equicorrSet s
  · exact hcoeff0 ⟨j, hj⟩ (Finset.mem_univ _)
  · exact hu_V j hj

private lemma isMinOn_algConstraintSet_unique {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {s : EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ (fun j : equicorrSet s ↦ matrixCol X j))
    {β₁ β₂ : EuclideanSpace ℝ (Fin d)}
    (h1 : β₁ ∈ algConstraintSet s) (hm1 : IsMinOn (quadLoss X y) (algConstraintSet s) β₁)
    (h2 : β₂ ∈ algConstraintSet s) (hm2 : IsMinOn (quadLoss X y) (algConstraintSet s) β₂) :
    β₁ = β₂ := by
  by_cases hn0 : n = 0
  · subst hn0
    have hcard0 : (equicorrSet s).card = 0 := by
      have hfin := hli.fintype_card_le_finrank
      simp only [finrank_euclideanSpace_fin, Fintype.card_coe, nonpos_iff_eq_zero] at hfin
      exact hfin
    have hempty : equicorrSet s = ∅ := Finset.card_eq_zero.1 hcard0
    ext j
    have hj : j ∉ equicorrSet s := by simp [hempty]
    rw [eq_zero_of_notMem_equicorrSet h1 hj, eq_zero_of_notMem_equicorrSet h2 hj]
  · have hmid : (2 : ℝ)⁻¹ • (β₁ + β₂) ∈ algConstraintSet s := by
      have hconv := (convex_algConstraintSet s) h1 h2 (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
        (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num)
      simpa [smul_add] using hconv
    have hloss_eq : quadLoss X y β₁ = quadLoss X y β₂ := le_antisymm (hm1 h2) (hm2 h1)
    have hloss_mid_ge : quadLoss X y β₁ ≤ quadLoss X y ((2 : ℝ)⁻¹ • (β₁ + β₂)) := hm1 hmid
    have ht1 := quadLoss_taylor X y ((2 : ℝ)⁻¹ • (β₁ + β₂)) β₁
    have ht2 := quadLoss_taylor X y ((2 : ℝ)⁻¹ • (β₁ + β₂)) β₂
    have hsub1 : β₁ - (2 : ℝ)⁻¹ • (β₁ + β₂) = (2 : ℝ)⁻¹ • (β₁ - β₂) := by ext i; simp; ring
    have hsub2 : β₂ - (2 : ℝ)⁻¹ • (β₁ + β₂) = -((2 : ℝ)⁻¹ • (β₁ - β₂)) := by ext i; simp; ring
    rw [hsub1] at ht1
    rw [hsub2] at ht2
    have hneg_inner : ⟪quadGrad X y ((2 : ℝ)⁻¹ • (β₁ + β₂)), -((2 : ℝ)⁻¹ • (β₁ - β₂))⟫_ℝ =
        -⟪quadGrad X y ((2 : ℝ)⁻¹ • (β₁ + β₂)), (2 : ℝ)⁻¹ • (β₁ - β₂)⟫_ℝ := inner_neg_right _ _
    have hsq_neg : ∑ i : Fin n, ⟪-((2 : ℝ)⁻¹ • (β₁ - β₂)), matrixRow X i⟫_ℝ ^ 2 =
        ∑ i : Fin n, ⟪(2 : ℝ)⁻¹ • (β₁ - β₂), matrixRow X i⟫_ℝ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [inner_neg_left, neg_sq]
    rw [hneg_inner, hsq_neg] at ht2
    have hnn : 0 ≤ (2 * (n : ℝ))⁻¹ * ∑ i : Fin n,
        ⟪(2 : ℝ)⁻¹ • (β₁ - β₂), matrixRow X i⟫_ℝ ^ 2 := by positivity
    have hsum0 : ∑ i : Fin n, ⟪(2 : ℝ)⁻¹ • (β₁ - β₂), matrixRow X i⟫_ℝ ^ 2 = 0 := by
      have hle0 : (2 * (n : ℝ))⁻¹ *
          ∑ i : Fin n, ⟪(2 : ℝ)⁻¹ • (β₁ - β₂), matrixRow X i⟫_ℝ ^ 2 ≤ 0 := by linarith
      have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      exact (mul_eq_zero.1 (le_antisymm hle0 hnn)).resolve_left (inv_ne_zero hn_pos.ne')
    have heach0 : ∀ i : Fin n, ⟪β₁ - β₂, matrixRow X i⟫_ℝ = 0 := fun i ↦ by
      have hi2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1 hsum0 i
        (Finset.mem_univ i)
      have hi1 := sq_eq_zero_iff.1 hi2
      rw [inner_smul_left] at hi1
      exact (mul_eq_zero.1 hi1).resolve_left (by norm_num)
    exact sub_eq_zero.1 (eq_zero_on_equicorrSubspace_of_row_inner_zero hli
      (fun j hj ↦ by
        simp [PiLp.sub_apply, eq_zero_of_notMem_equicorrSet h1 hj,
          eq_zero_of_notMem_equicorrSet h2 hj])
      heach0)

/-- Existence and uniqueness of the constrained quadratic minimizer on `algConstraintSet s`
whenever the equicorrelation columns are linearly independent. -/
theorem existsUnique_isMinOn_algConstraintSet {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {s : EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ (fun j : equicorrSet s ↦ matrixCol X j)) :
    ∃! β : EuclideanSpace ℝ (Fin d),
      β ∈ algConstraintSet s ∧ IsMinOn (quadLoss X y) (algConstraintSet s) β := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := algConstraintSet s
  let V : Set (EuclideanSpace ℝ (Fin d)) :=
    {β | ∀ j : Fin d, j ∉ equicorrSet s → β j = 0}
  have hSV : S ⊆ V := fun β hβ _ hj ↦ eq_zero_of_notMem_equicorrSet hβ hj
  have hex : ∃ β ∈ S, IsMinOn (quadLoss X y) S β := by
    let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearMap.mkContinuous
        { toFun := fun β ↦ WithLp.toLp 2 fun i : Fin n ↦ ⟪β, matrixRow X i⟫_ℝ
          map_add' := fun β₁ β₂ ↦ by ext i; simp [inner_add_left]
          map_smul' := fun c β ↦ by ext i; simp [inner_smul_left] }
        (√(∑ i : Fin n, ‖matrixRow X i‖ ^ 2))
        (fun β ↦ by
          rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
            EuclideanSpace.real_norm_sq_eq, mul_pow,
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
          calc ∑ i : Fin n, ⟪β, matrixRow X i⟫_ℝ ^ 2
              ≤ ∑ i : Fin n, ‖β‖ ^ 2 * ‖matrixRow X i‖ ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [← mul_pow]
                exact sq_le_sq.2 (by
                  simpa [Real.norm_eq_abs, abs_mul] using
                    abs_real_inner_le_norm β (matrixRow X i))
            _ = (∑ i : Fin n, ‖matrixRow X i‖ ^ 2) * ‖β‖ ^ 2 := by
                rw [← Finset.mul_sum]; ring)
    have hV_closed : IsClosed V := by
      have heq : V = ⋂ j ∈ (equicorrSet s)ᶜ, {β : EuclideanSpace ℝ (Fin d) | β j = 0} := by
        ext β; simp [V]
      rw [heq]
      refine isClosed_biInter fun j _ ↦ isClosed_eq
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j) continuous_const
    let K : Set (EuclideanSpace ℝ (Fin d)) := sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ V
    by_cases hK_empty : K = ∅
    · refine ⟨0, zero_mem_algConstraintSet s, fun β hβ ↦ ?_⟩
      have hβ0 : β = 0 := by
        by_contra hne
        have hnorm_pos : 0 < ‖β‖ := norm_pos_iff.2 hne
        have hu_sph : ‖β‖⁻¹ • β ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
        have hmem : ‖β‖⁻¹ • β ∈ K := ⟨hu_sph, fun j hj ↦ by simp [hSV hβ j hj]⟩
        rw [hK_empty] at hmem
        exact hmem
      rw [hβ0]
      exact le_rfl
    · have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.2 hK_empty
      have hK_compact : IsCompact K :=
        (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).inter_right hV_closed
      obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
        hK_compact.exists_isMinOn hK_ne (T.continuous.norm.continuousOn)
      have hT_pos : ∀ u ∈ K, 0 < ‖T u‖ := by
        intro u ⟨hu_sph, hu_V⟩
        by_contra hle0
        have hTu0 : T u = 0 := norm_eq_zero.1 (le_antisymm (not_lt.1 hle0) (norm_nonneg _))
        have heach0 : ∀ i : Fin n, ⟪u, matrixRow X i⟫_ℝ = 0 := fun i ↦ by
          simpa [T] using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hTu0
        have hu0 := eq_zero_on_equicorrSubspace_of_row_inner_zero hli hu_V heach0
        rw [mem_sphere_zero_iff_norm, hu0, norm_zero] at hu_sph
        norm_num at hu_sph
      set c : ℝ := ‖T u₀‖
      have hc_pos : 0 < c := hT_pos u₀ hu₀_mem
      have hbound : ∀ β ∈ V, c * ‖β‖ ≤ ‖T β‖ := by
        intro β hβ
        by_cases hb0 : β = 0
        · simp [hb0]
        · have hnorm_pos : 0 < ‖β‖ := norm_pos_iff.2 hb0
          have hu_mem : ‖β‖⁻¹ • β ∈ K :=
            ⟨by simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne'], fun j hj ↦ by simp [hβ j hj]⟩
          have hc_le : c ≤ ‖T (‖β‖⁻¹ • β)‖ := hu₀_min hu_mem
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hnorm_pos)] at hc_le
          exact (le_inv_mul_iff₀ hnorm_pos).1 hc_le |>.trans_eq' (mul_comm _ _)
      have hn_ne0 : n ≠ 0 := by
        intro hn0; subst hn0
        obtain ⟨u, hu_mem⟩ := hK_ne
        have h0 := hT_pos u hu_mem
        have hTu0 : T u = 0 := by ext i; exact Fin.elim0 i
        rw [hTu0, norm_zero] at h0
        exact lt_irrefl 0 h0
      have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      set R : ℝ := (‖y‖ + √(2 * (n : ℝ) * quadLoss X y 0)) / c
      have hcoercive : ∀ᶠ β in cocompact (EuclideanSpace ℝ (Fin d)) ⊓ 𝓟 S,
          quadLoss X y 0 ≤ quadLoss X y β := by
        rw [(hasBasis_cocompact.inf_principal S).eventually_iff]
        refine ⟨closedBall (0 : EuclideanSpace ℝ (Fin d)) R, isCompact_closedBall 0 R, ?_⟩
        rintro β ⟨hnot_ball, hβS⟩
        have hR_lt : R < ‖β‖ := by simpa [mem_closedBall_zero_iff, not_le] using hnot_ball
        have hc_mul : √(2 * (n : ℝ) * quadLoss X y 0) ≤ c * ‖β‖ - ‖y‖ := by
          have h1 : R * c ≤ ‖β‖ * c := mul_le_mul_of_nonneg_right hR_lt.le hc_pos.le
          have h2 : R * c = ‖y‖ + √(2 * (n : ℝ) * quadLoss X y 0) := by
            dsimp [R]; field_simp [hc_pos.ne']
          linarith
        have hres_ge : √(2 * (n : ℝ) * quadLoss X y 0) ≤ ‖residualVec X y β‖ := by
          have hres_eq : residualVec X y β = T β - y := by ext i; simp [residualVec_apply, T]
          rw [hres_eq]
          have htri : ‖T β‖ - ‖y‖ ≤ ‖T β - y‖ := norm_sub_norm_le (T β) y
          linarith [hbound β (hSV hβS)]
        have hsq : 2 * (n : ℝ) * quadLoss X y 0 ≤ ‖residualVec X y β‖ ^ 2 := by
          have hnn0 : 0 ≤ 2 * (n : ℝ) * quadLoss X y 0 :=
            mul_nonneg hn_pos.le (quadLoss_nonneg X y 0)
          calc 2 * (n : ℝ) * quadLoss X y 0
              = (√(2 * (n : ℝ) * quadLoss X y 0)) ^ 2 := (Real.sq_sqrt hnn0).symm
            _ ≤ ‖residualVec X y β‖ ^ 2 :=
              sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * (n : ℝ) * quadLoss X y 0)]) hres_ge
        rw [quadLoss_eq_norm_sq X y 0, quadLoss_eq_norm_sq X y β]
        exact (le_inv_mul_iff₀ hn_pos).2 (by rw [quadLoss_eq_norm_sq X y 0] at hsq; linarith)
      exact ((analyticOnNhd_quadLoss X y).continuousOn.mono (Set.subset_univ S)).exists_isMinOn'
        (isClosed_algConstraintSet s) (zero_mem_algConstraintSet s) hcoercive
  obtain ⟨β₀, hβ₀, hmin₀⟩ := hex
  exact ⟨β₀, ⟨hβ₀, hmin₀⟩, fun β ⟨hβ, hmin⟩ ↦
    isMinOn_algConstraintSet_unique X y hli hβ hmin hβ₀ hmin₀⟩

/-- Canonical choice of the unique constrained minimizer of `quadLoss X y` on
`algConstraintSet s` (returning `0` if no minimizer exists). -/
noncomputable def constrainedQuadMin {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ β : EuclideanSpace ℝ (Fin d),
      β ∈ algConstraintSet s ∧ IsMinOn (quadLoss X y) (algConstraintSet s) β
    then h.choose else 0

/-- Definitional equality for `constrainedQuadMin`. -/
theorem constrainedQuadMin_def {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (s : EuclideanSpace ℝ (Fin d)) :
    constrainedQuadMin X y s =
      by classical exact if h : ∃ β : EuclideanSpace ℝ (Fin d),
          β ∈ algConstraintSet s ∧ IsMinOn (quadLoss X y) (algConstraintSet s) β
        then h.choose else 0 :=
  rfl

/-- Under equicorrelation linear independence, `constrainedQuadMin X y s` belongs to
`algConstraintSet s` and minimizes `quadLoss X y` thereon. -/
theorem constrainedQuadMin_mem_and_isMinOn {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {s : EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ (fun j : equicorrSet s ↦ matrixCol X j)) :
    constrainedQuadMin X y s ∈ algConstraintSet s ∧
      IsMinOn (quadLoss X y) (algConstraintSet s) (constrainedQuadMin X y s) := by
  classical
  obtain ⟨β, hβ, _⟩ := existsUnique_isMinOn_algConstraintSet X y hli
  have hex : ∃ β : EuclideanSpace ℝ (Fin d),
      β ∈ algConstraintSet s ∧ IsMinOn (quadLoss X y) (algConstraintSet s) β := ⟨β, hβ⟩
  rw [constrainedQuadMin_def, dite_eq_left hex]
  exact hex.choose_spec

/-- Under equicorrelation linear independence, `constrainedQuadMin X y s` minimizes
`quadLoss X y` on `algConstraintSet s`. -/
theorem constrainedQuadMin_isMinOn {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {s : EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ (fun j : equicorrSet s ↦ matrixCol X j)) :
    IsMinOn (quadLoss X y) (algConstraintSet s) (constrainedQuadMin X y s) :=
  (constrainedQuadMin_mem_and_isMinOn X y hli).2

/-- Under equicorrelation linear independence, any constrained minimizer on `algConstraintSet s`
equals `constrainedQuadMin X y s`. -/
theorem eq_constrainedQuadMin_of_isMinOn {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {s β : EuclideanSpace ℝ (Fin d)}
    (hli : LinearIndependent ℝ (fun j : equicorrSet s ↦ matrixCol X j))
    (hβ : β ∈ algConstraintSet s) (hmin : IsMinOn (quadLoss X y) (algConstraintSet s) β) :
    β = constrainedQuadMin X y s := by
  obtain ⟨β₀, _, huniq⟩ := existsUnique_isMinOn_algConstraintSet X y hli
  have h1 := constrainedQuadMin_mem_and_isMinOn X y hli
  exact (huniq β ⟨hβ, hmin⟩).trans (huniq (constrainedQuadMin X y s) h1).symm

end Papers.arxiv_2304_00488
