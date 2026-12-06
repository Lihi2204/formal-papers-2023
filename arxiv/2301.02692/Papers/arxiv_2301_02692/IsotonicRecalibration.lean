module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario V. Wüthrich, Johanna Ziegel,
   "Isotonic Recalibration under a Low Signal-to-Noise Ratio", arXiv:2301.02692 (v1),
   https://arxiv.org/abs/2301.02692v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02692.Defs

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Isotonic Recalibration, Tie Handling, Bregman Optimality, and Covariate Partitions

Formalization of Wüthrich–Ziegel (`arXiv:2301.02692v1`, Sections 1, 2.1, 3.1–3.3, and Section 4
theoretical claims) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2301_02692

open Function MeasureTheory ProbabilityTheory PaperLib
open scoped Matrix

private lemma weightedMean_neg {ι : Type*} (w y : ι → ℝ) (S : Finset ι) :
    weightedMean w (-y) S = -weightedMean w y S := by
  simp [weightedMean_def, mul_neg, Finset.sum_neg_distrib, neg_div]

/-! ### Matrix and quadratic optimization equivalence -/

/-- Minimizing `(y - ν)ᵀ W (y - ν)` over `A ν ≥ 0` matches `weightedSqLoss` on `isotoneCone`. -/
theorem isMinOn_quadForm_diffConstraintMatrix_iff {n : ℕ} (w y μ : Fin n → ℝ) :
    IsMinOn (fun ν ↦ dotProduct (y - ν) (weightDiagMatrix w *ᵥ (y - ν)))
      {ν | 0 ≤ diffConstraintMatrix n *ᵥ ν} μ ↔
      IsMinOn (weightedSqLoss w y) (isotoneCone (id : Fin n → Fin n)) μ := by
  rw [show {ν : Fin n → ℝ | 0 ≤ diffConstraintMatrix n *ᵥ ν} = isotoneCone id from Set.ext
    diffConstraintMatrix_mulVec_nonneg_iff, show (fun ν ↦ dotProduct (y - ν) (weightDiagMatrix w
    *ᵥ (y - ν))) = weightedSqLoss w y from funext (quadForm_weightDiagMatrix_eq w y)]

/-- `μ = isotoneLSE id w y` iff `A μ ≥ 0` and `μ` minimizes `(y - ν)ᵀ W (y - ν)` on `A ν ≥ 0`. -/
theorem eq_isotoneLSE_iff_quadForm_min {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y μ : Fin n → ℝ) :
    μ = isotoneLSE (id : Fin n → Fin n) w y ↔ 0 ≤ diffConstraintMatrix n *ᵥ μ ∧
      IsMinOn (fun ν ↦ dotProduct (y - ν) (weightDiagMatrix w *ᵥ (y - ν)))
        {ν | 0 ≤ diffConstraintMatrix n *ᵥ ν} μ := by
  rw [isMinOn_quadForm_diffConstraintMatrix_iff, show (0 ≤ diffConstraintMatrix n *ᵥ μ) ↔
    μ ∈ isotoneCone (id : Fin n → Fin n) from diffConstraintMatrix_mulVec_nonneg_iff μ,
    eq_isotoneLSE_iff_isMinOn hw]

/-- `isotoneLSE id w y` is feasible and uniquely minimizes `(y - ν)ᵀ W (y - ν)` over `A ν ≥ 0`. -/
theorem quadForm_isotoneLSE_min_and_strict {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) :
    0 ≤ diffConstraintMatrix n *ᵥ isotoneLSE (id : Fin n → Fin n) w y ∧
      IsMinOn (fun ν ↦ dotProduct (y - ν) (weightDiagMatrix w *ᵥ (y - ν)))
        {ν | 0 ≤ diffConstraintMatrix n *ᵥ ν} (isotoneLSE (id : Fin n → Fin n) w y) ∧
      ∀ μ, 0 ≤ diffConstraintMatrix n *ᵥ μ → μ ≠ isotoneLSE (id : Fin n → Fin n) w y →
        dotProduct (y - isotoneLSE (id : Fin n → Fin n) w y)
          (weightDiagMatrix w *ᵥ (y - isotoneLSE (id : Fin n → Fin n) w y)) <
          dotProduct (y - μ) (weightDiagMatrix w *ᵥ (y - μ)) :=
  let ⟨hf, hm⟩ := (eq_isotoneLSE_iff_quadForm_min hw y _).mp rfl
  ⟨hf, hm, fun μ hμ hn ↦ lt_of_le_of_ne (hm hμ) fun heq ↦ hn
    ((eq_isotoneLSE_iff_quadForm_min hw y μ).mpr ⟨hμ, fun _ hν ↦ heq.symm.le.trans (hm hν)⟩)⟩

/-! ### Tie handling -/

private lemma const_on_tieClass {n : ℕ} {r f : Fin n → ℝ}
    (hf : f ∈ isotoneCone r) {i j : Fin n} (hij : j ∈ tieClass r i) : f j = f i :=
  le_antisymm (hf ((mem_tieClass_iff r i j).mp hij).le) (hf ((mem_tieClass_iff r i j).mp hij).ge)
private lemma sum_tieClass_const_mul {n : ℕ} (r w y μ g : Fin n → ℝ)
    (hμ : μ ∈ isotoneCone r) (hg : g ∈ isotoneCone r) (i : Fin n) :
    ∑ j ∈ tieClass r i, w j * (y j - μ j) * (g j - μ j) =
      (g i - μ i) * ((∑ j ∈ tieClass r i, w j * y j) - μ i * ∑ j ∈ tieClass r i, w j) := by
  rw [Finset.sum_congr rfl fun j hj ↦ (by
        rw [const_on_tieClass hμ hj, const_on_tieClass hg hj]; ring :
        w j * (y j - μ j) * (g j - μ j) = (g i - μ i) * (w j * y j - μ i * w j)),
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
private lemma sum_tieAveraged_variational_eq {n : ℕ} {r w y μ g : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (hμ : μ ∈ isotoneCone r) (hg : g ∈ isotoneCone r) :
    ∑ j, tieAveragedWeights r w j * (tieAveragedResponses r w y j - μ j) * (g j - μ j) =
      ∑ j, w j * (y j - μ j) * (g j - μ j) := by
  classical
  simp_rw [sum_univ_eq_sum_image_levelFinset r]
  refine Finset.sum_congr rfl fun c hc ↦ ?_; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc
  rw [show levelFinset r c = tieClass r i by rw [tieClass_def, hi], sum_tieClass_const_mul r _ _ μ
    g hμ hg i, sum_tieClass_const_mul r w y μ g hμ hg i,
    sum_tieClass_tieAveragedWeights_mul_responses r hw y i,
    sum_tieClass_tieAveragedWeights r w i, setWeight_def]

/-- Tie-averaging `(w, y)` preserves `isotoneLSE r w y`. -/
theorem isotoneLSE_tieAveraged_eq {n : ℕ} (r : Fin n → ℝ) {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) :
    isotoneLSE r w y = isotoneLSE r (tieAveragedWeights r w) (tieAveragedResponses r w y) := by
  rw [eq_isotoneLSE_iff_variational (tieAveragedWeights_pos r hw)]
  have h0 := (eq_isotoneLSE_iff_variational hw).mp (rfl : isotoneLSE r w y = isotoneLSE r w y)
  exact ⟨h0.1, fun g hg ↦ (sum_tieAveraged_variational_eq hw h0.1 hg).symm ▸ h0.2 g hg⟩

private noncomputable def tieClassArithMean {n : ℕ} (r g : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j ∈ tieClass r i, g j) / (tieClass r i).card
private lemma tieClassArithMean_mem_isotoneCone {n : ℕ} {r g : Fin n → ℝ} (hr : Monotone r)
    (hg : g ∈ isotoneCone (id : Fin n → Fin n)) : tieClassArithMean r g ∈ isotoneCone r := by
  intro i₁ i₂ hle; rcases eq_or_lt_of_le hle with heq | hlt
  · simp only [tieClassArithMean, tieClass_eq_of_eq heq, le_refl]
  · rw [tieClassArithMean, tieClassArithMean, div_le_div_iff₀ (Nat.cast_pos.mpr
      (tieClass_nonempty r i₁).card_pos) (Nat.cast_pos.mpr (tieClass_nonempty r i₂).card_pos)]
    have hm : ∀ j₁ ∈ tieClass r i₁, ∀ j₂ ∈ tieClass r i₂, g j₁ ≤ g j₂ := fun j₁ h₁ j₂ h₂ ↦ hg
      (not_lt.mp fun h ↦ absurd (hr h.le) (not_le_of_gt (((mem_tieClass_iff r i₂ j₂).mp h₂).symm
        ▸ ((mem_tieClass_iff r i₁ j₁).mp h₁).symm ▸ hlt)))
    simpa [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_comm] using
      Finset.sum_le_sum fun j₁ h₁ ↦ Finset.sum_le_sum fun j₂ h₂ ↦ hm j₁ h₁ j₂ h₂

/-- When `r` is non-decreasing, `isotoneLSE id` on tie-averaged data equals `isotoneLSE r w y`. -/
theorem isotoneLSE_id_tieAveraged_eq {n : ℕ} {r : Fin n → ℝ} (hr : Monotone r) {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (y : Fin n → ℝ) :
    isotoneLSE (id : Fin n → Fin n) (tieAveragedWeights r w) (tieAveragedResponses r w y) =
      isotoneLSE r w y := by
  classical
  symm; rw [eq_isotoneLSE_iff_variational (tieAveragedWeights_pos r hw)]
  have h0 := (eq_isotoneLSE_iff_variational hw).mp (rfl : isotoneLSE r w y = isotoneLSE r w y)
  have hgbar (g : Fin n → ℝ) (hg : g ∈ isotoneCone id) := tieClassArithMean_mem_isotoneCone hr hg
  refine ⟨fun _ _ hij ↦ h0.1 (hr hij), fun g hg ↦ (le_of_eq ?_).trans
    ((sum_tieAveraged_variational_eq hw h0.1 (hgbar g hg)).le.trans (h0.2 _ (hgbar g hg)))⟩
  simp_rw [sum_univ_eq_sum_image_levelFinset r]
  refine Finset.sum_congr rfl fun c hc ↦ ?_; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc
  have hsum (f : Fin n → ℝ) : ∑ j ∈ tieClass r i, tieAveragedWeights r w j *
      (tieAveragedResponses r w y j - isotoneLSE r w y j) * (f j - isotoneLSE r w y j) =
      tieAveragedWeights r w i * (tieAveragedResponses r w y i - isotoneLSE r w y i) *
        ((∑ j ∈ tieClass r i, f j) - (tieClass r i).card * isotoneLSE r w y i) := by
    rw [Finset.sum_congr rfl fun j hj ↦ by have h := (mem_tieClass_iff r i j).mp hj; rw
      [tieAveragedWeights_eq_of_eq w h, tieAveragedResponses_eq_of_eq w y h, const_on_tieClass
      h0.1 hj], ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [show levelFinset r c = tieClass r i by rw [tieClass_def, hi], hsum g,
    hsum (tieClassArithMean r g), Finset.sum_congr rfl fun j hj ↦ const_on_tieClass
    (hgbar g hg) hj, Finset.sum_const, nsmul_eq_mul]; dsimp only [tieClassArithMean]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (tieClass_nonempty r i).card_pos.ne')]

/-- Explicit two-point tie specialization on `Fin 2`. -/
theorem isotoneLSE_fin_two_of_tie {r : Fin 2 → ℝ} (hr : r 0 = r 1) {w : Fin 2 → ℝ}
    (hw : ∀ j, 0 < w j) (y : Fin 2 → ℝ) :
    tieAveragedWeights r w = (fun _ ↦ (w 0 + w 1) / 2) ∧
      tieAveragedResponses r w y = (fun _ ↦ (w 0 * y 0 + w 1 * y 1) / (w 0 + w 1)) ∧
      isotoneLSE r w y = (fun _ ↦ (w 0 * y 0 + w 1 * y 1) / (w 0 + w 1)) ∧
      isotoneLSE (id : Fin 2 → Fin 2) (tieAveragedWeights r w) (tieAveragedResponses r w y) =
        fun _ ↦ (w 0 * y 0 + w 1 * y 1) / (w 0 + w 1) := by
  have htc (j : Fin 2) : tieClass r j = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i ↦
    (mem_tieClass_iff r j i).mpr (by fin_cases i <;> fin_cases j <;> simp [hr])
  have hy : tieAveragedResponses r w y = fun _ ↦ (w 0 * y 0 + w 1 * y 1) / (w 0 + w 1) :=
    funext fun j ↦ by simp [htc j, weightedMean_def, setWeight_def, Fin.sum_univ_two]
  have hid : isotoneLSE (id : Fin 2 → Fin 2) (tieAveragedWeights r w)
      (tieAveragedResponses r w y) = fun _ ↦ (w 0 * y 0 + w 1 * y 1) / (w 0 + w 1) := by
    rw [hy, isotoneLSE_eq_antitoneLSE_toDual, antitoneLSE_const (tieAveragedWeights_pos r hw)]
  exact ⟨funext fun j ↦ by simp [htc j, setWeight_def, Fin.sum_univ_two], hy,
    (isotoneLSE_id_tieAveraged_eq (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp [hr])
      hw y).symm.trans hid, hid⟩

/-! ### Bregman optimality, QLIKE invariance, and gamma null-model MLE -/

/-- Any subgradient selection `φ'` of `φ` on `s ⊆ ℝ` is monotone on `s`. -/
theorem monotoneOn_of_subgradient {s : Set ℝ} {φ φ' : ℝ → ℝ}
    (hsub : ∀ u ∈ s, ∀ v ∈ s, φ v + φ' v * (u - v) ≤ φ u) :
    MonotoneOn φ' s := by
  intro u hu v hv huv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact le_rfl
  · have h1 := hsub v hv u hu
    have h2 := hsub u hu v hv
    by_contra! hgt
    have hpos : 0 < (φ' u - φ' v) * (v - u) := mul_pos (sub_pos.mpr hgt) (sub_pos.mpr hlt)
    linarith

/-- Nonnegativity of `bregmanSubgradLoss` whenever `φ'` is a subgradient of `φ` on `s`. -/
theorem bregmanSubgradLoss_nonneg {s : Set ℝ} {φ φ' : ℝ → ℝ}
    (hsub : ∀ u ∈ s, ∀ v ∈ s, φ v + φ' v * (u - v) ≤ φ u)
    {y μ : ℝ} (hy : y ∈ s) (hμ : μ ∈ s) :
    0 ≤ bregmanSubgradLoss φ φ' y μ := by
  rw [bregmanSubgradLoss_def]
  linarith [hsub y hy μ hμ]

/-- Strict positivity of `bregmanSubgradLoss` for a strictly convex function `φ` on `s` with
subgradient selection `φ'` when `y ≠ μ`. -/
theorem bregmanSubgradLoss_pos_of_ne {s : Set ℝ} {φ φ' : ℝ → ℝ}
    (hφ : StrictConvexOn ℝ s φ)
    (hsub : ∀ u ∈ s, ∀ v ∈ s, φ v + φ' v * (u - v) ≤ φ u)
    {y μ : ℝ} (hy : y ∈ s) (hμ : μ ∈ s) (hne : y ≠ μ) :
    0 < bregmanSubgradLoss φ φ' y μ := by
  rw [bregmanSubgradLoss_def]
  have hm_mem : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • μ ∈ s :=
    hφ.convexOn.1 hy hμ (by norm_num) (by norm_num) (by norm_num)
  have hlt := hφ.2 hy hμ hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have hsub_m := hsub ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • μ) hm_mem μ hμ
  simp only [smul_eq_mul] at hlt hsub_m
  linarith

private lemma bregmanSubgradLoss_isotoneLSE_sub_identity {ι X : Type*} [Fintype ι] [LE X]
    {s : Set ℝ} {φ φ' : ℝ → ℝ} (hs : Convex ℝ s)
    (hsub : ∀ u ∈ s, ∀ v ∈ s, φ v + φ' v * (u - v) ≤ φ u)
    {x : ι → X} {w z g : ι → ℝ} (hw : ∀ j, 0 < w j) (hz : ∀ j, z j ∈ s)
    (hg_mem : ∀ j, g j ∈ s) (hg : g ∈ isotoneCone x) :
    (∑ j, w j * bregmanSubgradLoss φ φ' (z j) (g j)) -
        (∑ j, w j * bregmanSubgradLoss φ φ' (z j) (isotoneLSE x w z j)) =
      (∑ j, w j * bregmanSubgradLoss φ φ' (isotoneLSE x w z j) (g j)) +
        (-∑ j, w j * (z j - isotoneLSE x w z j) * φ' (g j)) ∧
      (∀ j, 0 ≤ w j * bregmanSubgradLoss φ φ' (isotoneLSE x w z j) (g j)) ∧
      0 ≤ -∑ j, w j * (z j - isotoneLSE x w z j) * φ' (g j) := by
  let μ := isotoneLSE x w z
  have hμ_mem : ∀ j, μ j ∈ s := fun j ↦ isotoneLSE_mem_of_forall_mem hs hw hz j
  have h_orth : ∑ j, w j * φ' (μ j) * (z j - μ j) = 0 :=
    sum_mul_comp_isotoneLSE_mul_sub_eq_zero hw φ'
  have h_mono : MonotoneOn φ' s := monotoneOn_of_subgradient hsub
  have h_deriv_cone : (fun j ↦ φ' (g j)) ∈ isotoneCone x :=
    fun i j hij ↦ h_mono (hg_mem i) (hg_mem j) (hg hij)
  have h_var : ∑ j, w j * (z j - μ j) * φ' (g j) ≤ 0 :=
    isotoneLSE_variational_mul_le_zero hw h_deriv_cone
  have h_id : (∑ j, w j * bregmanSubgradLoss φ φ' (z j) (g j)) -
      ∑ j, w j * bregmanSubgradLoss φ φ' (z j) (μ j) =
      (∑ j, w j * bregmanSubgradLoss φ φ' (μ j) (g j)) +
        (-∑ j, w j * (z j - μ j) * φ' (g j)) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ j, (w j * bregmanSubgradLoss φ φ' (z j) (g j) -
          w j * bregmanSubgradLoss φ φ' (z j) (μ j)) =
        ∑ j, (w j * bregmanSubgradLoss φ φ' (μ j) (g j) +
          w j * φ' (μ j) * (z j - μ j) -
          w j * (z j - μ j) * φ' (g j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [bregmanSubgradLoss_three_point φ φ' (z j) (μ j) (g j)]
          ring
      _ = (∑ j, w j * bregmanSubgradLoss φ φ' (μ j) (g j)) +
          (∑ j, w j * φ' (μ j) * (z j - μ j)) -
          ∑ j, w j * (z j - μ j) * φ' (g j) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (∑ j, w j * bregmanSubgradLoss φ φ' (μ j) (g j)) +
          (-∑ j, w j * (z j - μ j) * φ' (g j)) := by
          rw [h_orth, add_zero, sub_eq_add_neg]
  refine ⟨h_id, fun j ↦ ?_, neg_nonneg.mpr h_var⟩
  exact mul_nonneg (hw j).le (bregmanSubgradLoss_nonneg hsub (hμ_mem j) (hg_mem j))

/-- **Barlow–Bartholomew–Brenner–Brunk (1972, Theorem 1.10) with arbitrary subgradients**:
for any convex `φ` on convex `s ⊆ ℝ` with arbitrary subgradient selection `φ'`, `isotoneLSE`
minimizes the weighted `bregmanSubgradLoss` over `isotoneCone x`. -/
theorem bregmanSubgradLoss_isotoneLSE_le {ι X : Type*} [Fintype ι] [LE X]
    {s : Set ℝ} {φ φ' : ℝ → ℝ} (hφ : ConvexOn ℝ s φ)
    (hsub : ∀ u ∈ s, ∀ v ∈ s, φ v + φ' v * (u - v) ≤ φ u)
    {x : ι → X} {w z g : ι → ℝ} (hw : ∀ j, 0 < w j) (hz : ∀ j, z j ∈ s)
    (hg_mem : ∀ j, g j ∈ s) (hg : g ∈ isotoneCone x) :
    ∑ j, w j * bregmanSubgradLoss φ φ' (z j) (isotoneLSE x w z j) ≤
      ∑ j, w j * bregmanSubgradLoss φ φ' (z j) (g j) := by
  obtain ⟨h_id, h_term_nonneg, h_var_nonneg⟩ :=
    bregmanSubgradLoss_isotoneLSE_sub_identity hφ.1 hsub hw hz hg_mem hg
  have h_sum_nonneg : 0 ≤ ∑ j, w j * bregmanSubgradLoss φ φ' (isotoneLSE x w z j) (g j) :=
    Finset.sum_nonneg fun j _ ↦ h_term_nonneg j
  linarith

/-- **Strict-convexity uniqueness under arbitrary subgradients** (`Remark 2.2`,
`Manuscript.tex:273-275`): when `φ` is strictly convex on `s` with subgradient selection `φ'`,
any `g ∈ isotoneCone x` in `s` attaining loss at most `isotoneLSE x w z` equals it. -/
theorem eq_isotoneLSE_of_bregmanSubgradLoss_le {ι X : Type*} [Fintype ι] [LE X]
    {s : Set ℝ} {φ φ' : ℝ → ℝ} (hφ : StrictConvexOn ℝ s φ)
    (hsub : ∀ u ∈ s, ∀ v ∈ s, φ v + φ' v * (u - v) ≤ φ u)
    {x : ι → X} {w z g : ι → ℝ} (hw : ∀ j, 0 < w j) (hz : ∀ j, z j ∈ s)
    (hg_mem : ∀ j, g j ∈ s) (hg : g ∈ isotoneCone x)
    (hle : ∑ j, w j * bregmanSubgradLoss φ φ' (z j) (g j) ≤
      ∑ j, w j * bregmanSubgradLoss φ φ' (z j) (isotoneLSE x w z j)) :
    g = isotoneLSE x w z := by
  obtain ⟨h_id, h_term_nonneg, h_var_nonneg⟩ :=
    bregmanSubgradLoss_isotoneLSE_sub_identity hφ.convexOn.1 hsub hw hz hg_mem hg
  have h_sum_zero : ∑ j, w j * bregmanSubgradLoss φ φ' (isotoneLSE x w z j) (g j) = 0 := by
    have h_le_zero : ∑ j, w j * bregmanSubgradLoss φ φ' (isotoneLSE x w z j) (g j) ≤ 0 := by
      linarith
    exact le_antisymm h_le_zero (Finset.sum_nonneg fun j _ ↦ h_term_nonneg j)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ h_term_nonneg j] at h_sum_zero
  ext j
  have hj_zero : bregmanSubgradLoss φ φ' (isotoneLSE x w z j) (g j) = 0 := by
    rcases mul_eq_zero.mp (h_sum_zero j (Finset.mem_univ j)) with hwj | hloss
    · exact absurd hwj (hw j).ne'
    · exact hloss
  by_contra hne
  have hμ_mem : isotoneLSE x w z j ∈ s :=
    isotoneLSE_mem_of_forall_mem hφ.convexOn.1 hw hz j
  have hpos : 0 < bregmanSubgradLoss φ φ' (isotoneLSE x w z j) (g j) :=
    bregmanSubgradLoss_pos_of_ne hφ hsub hμ_mem (hg_mem j) (Ne.symm hne)
  linarith

/-- Strict Bregman suboptimality of any `g ≠ isotoneLSE x w z` for strictly convex `φ` with
arbitrary subgradient selection `φ'`. -/
theorem bregmanSubgradLoss_isotoneLSE_lt_of_ne {ι X : Type*} [Fintype ι] [LE X]
    {s : Set ℝ} {φ φ' : ℝ → ℝ} (hφ : StrictConvexOn ℝ s φ)
    (hsub : ∀ u ∈ s, ∀ v ∈ s, φ v + φ' v * (u - v) ≤ φ u)
    {x : ι → X} {w z g : ι → ℝ} (hw : ∀ j, 0 < w j) (hz : ∀ j, z j ∈ s)
    (hg_mem : ∀ j, g j ∈ s) (hg : g ∈ isotoneCone x) (hne : g ≠ isotoneLSE x w z) :
    ∑ j, w j * bregmanSubgradLoss φ φ' (z j) (isotoneLSE x w z j) <
      ∑ j, w j * bregmanSubgradLoss φ φ' (z j) (g j) :=
  lt_of_le_of_ne
    (bregmanSubgradLoss_isotoneLSE_le hφ.convexOn hsub hw hz hg_mem hg)
    fun heq ↦ hne (eq_isotoneLSE_of_bregmanSubgradLoss_le hφ hsub hw hz hg_mem hg heq.ge)

/-- **Optimal-solution invariance (`Remark 2.2`, `Manuscript.tex:273-275`)**: for any strictly
convex `φ` on `s` with subgradient `φ'`, `isotoneLSE x w z` is the unique minimizer of weighted
`bregmanSubgradLoss` over `{g ∈ isotoneCone x | ∀ j, g j ∈ s}`. -/
theorem isMinOn_bregmanSubgradLoss_iff {ι X : Type*} [Fintype ι] [LE X]
    {s : Set ℝ} {φ φ' : ℝ → ℝ} (hφ : StrictConvexOn ℝ s φ)
    (hsub : ∀ u ∈ s, ∀ v ∈ s, φ v + φ' v * (u - v) ≤ φ u)
    {x : ι → X} {w z μ : ι → ℝ} (hw : ∀ j, 0 < w j) (hz : ∀ j, z j ∈ s) :
    (μ ∈ isotoneCone x ∧ (∀ j, μ j ∈ s) ∧
        IsMinOn (fun g ↦ ∑ j, w j * bregmanSubgradLoss φ φ' (z j) (g j))
          {g ∈ isotoneCone x | ∀ j, g j ∈ s} μ) ↔
      μ = isotoneLSE x w z := by
  refine ⟨fun ⟨hμ_cone, hμ_mem, hmin⟩ ↦ ?_, fun hμ ↦ ?_⟩
  · have hlse_mem : isotoneLSE x w z ∈ {g ∈ isotoneCone x | ∀ j, g j ∈ s} :=
      ⟨isotoneLSE_mem_isotoneCone x w z,
        fun j ↦ isotoneLSE_mem_of_forall_mem hφ.convexOn.1 hw hz j⟩
    exact eq_isotoneLSE_of_bregmanSubgradLoss_le hφ hsub hw hz hμ_mem hμ_cone (hmin hlse_mem)
  · subst hμ
    exact ⟨isotoneLSE_mem_isotoneCone x w z,
      fun j ↦ isotoneLSE_mem_of_forall_mem hφ.convexOn.1 hw hz j,
      fun _ hg ↦ bregmanSubgradLoss_isotoneLSE_le hφ.convexOn hsub hw hz hg.2 hg.1⟩

/-- General subgradient Bregman optimality for isotonic recalibration over `r = π ∘ x`. -/
theorem bregmanSubgradLoss_isotoneLSE_recalibration_le {n : ℕ} {χ : Type*} {s : Set ℝ}
    {φ φ' : ℝ → ℝ} (hφ : ConvexOn ℝ s φ)
    (hsub : ∀ u ∈ s, ∀ v ∈ s, φ v + φ' v * (u - v) ≤ φ u)
    {w y : Fin n → ℝ} (hw : ∀ j, 0 < w j) (hy : ∀ j, y j ∈ s) (x : Fin n → χ) (π : χ → ℝ)
    {g : Fin n → ℝ} (hg_mem : ∀ j, g j ∈ s) (hg : g ∈ isotoneCone (π ∘ x)) :
    ∑ j, w j * bregmanSubgradLoss φ φ' (y j) (isotoneLSE (π ∘ x) w y j) ≤
      ∑ j, w j * bregmanSubgradLoss φ φ' (y j) (g j) :=
  bregmanSubgradLoss_isotoneLSE_le hφ hsub hw hy hg_mem hg

/-- Strict-convexity uniqueness under arbitrary subgradients for isotonic recalibration. -/
theorem eq_isotoneLSE_of_bregmanSubgradLoss_recalibration_le {n : ℕ} {χ : Type*} {s : Set ℝ}
    {φ φ' : ℝ → ℝ} (hφ : StrictConvexOn ℝ s φ)
    (hsub : ∀ u ∈ s, ∀ v ∈ s, φ v + φ' v * (u - v) ≤ φ u)
    {w y : Fin n → ℝ} (hw : ∀ j, 0 < w j) (hy : ∀ j, y j ∈ s) (x : Fin n → χ) (π : χ → ℝ)
    {g : Fin n → ℝ} (hg_mem : ∀ j, g j ∈ s) (hg : g ∈ isotoneCone (π ∘ x))
    (hle : ∑ j, w j * bregmanSubgradLoss φ φ' (y j) (g j) ≤
      ∑ j, w j * bregmanSubgradLoss φ φ' (y j) (isotoneLSE (π ∘ x) w y j)) :
    g = isotoneLSE (π ∘ x) w y :=
  eq_isotoneLSE_of_bregmanSubgradLoss_le hφ hsub hw hy hg_mem hg hle

/-- Strict suboptimality of any `g ≠ isotoneLSE (π ∘ x) w y` under arbitrary subgradients. -/
theorem bregmanSubgradLoss_isotoneLSE_recalibration_lt_of_ne {n : ℕ} {χ : Type*} {s : Set ℝ}
    {φ φ' : ℝ → ℝ} (hφ : StrictConvexOn ℝ s φ)
    (hsub : ∀ u ∈ s, ∀ v ∈ s, φ v + φ' v * (u - v) ≤ φ u)
    {w y : Fin n → ℝ} (hw : ∀ j, 0 < w j) (hy : ∀ j, y j ∈ s) (x : Fin n → χ) (π : χ → ℝ)
    {g : Fin n → ℝ} (hg_mem : ∀ j, g j ∈ s) (hg : g ∈ isotoneCone (π ∘ x))
    (hne : g ≠ isotoneLSE (π ∘ x) w y) :
    ∑ j, w j * bregmanSubgradLoss φ φ' (y j) (isotoneLSE (π ∘ x) w y j) <
      ∑ j, w j * bregmanSubgradLoss φ φ' (y j) (g j) :=
  bregmanSubgradLoss_isotoneLSE_lt_of_ne hφ hsub hw hy hg_mem hg hne

/-- `isotoneLSE (π ∘ x) w y` is the unique optimal solution for any strictly convex Bregman
loss with arbitrary subgradient `φ'` (`Remark 2.2`, `Manuscript.tex:273-275`). -/
theorem isMinOn_bregmanSubgradLoss_recalibration_iff {n : ℕ} {χ : Type*} {s : Set ℝ}
    {φ φ' : ℝ → ℝ} (hφ : StrictConvexOn ℝ s φ)
    (hsub : ∀ u ∈ s, ∀ v ∈ s, φ v + φ' v * (u - v) ≤ φ u)
    {w y : Fin n → ℝ} (hw : ∀ j, 0 < w j) (hy : ∀ j, y j ∈ s) (x : Fin n → χ) (π : χ → ℝ)
    (μ : Fin n → ℝ) :
    (μ ∈ isotoneCone (π ∘ x) ∧ (∀ j, μ j ∈ s) ∧
        IsMinOn (fun g ↦ ∑ j, w j * bregmanSubgradLoss φ φ' (y j) (g j))
          {g ∈ isotoneCone (π ∘ x) | ∀ j, g j ∈ s} μ) ↔
      μ = isotoneLSE (π ∘ x) w y :=
  isMinOn_bregmanSubgradLoss_iff hφ hsub hw hy

/-- General subgradient Bregman optimality of `isotonicStepExtension` over monotone-in-rank
covariate functions. -/
theorem bregmanSubgradLoss_isotonicStepExtension_le {n : ℕ} {χ : Type*} {s : Set ℝ}
    {φ φ' : ℝ → ℝ} (hφ : ConvexOn ℝ s φ)
    (hsub : ∀ u ∈ s, ∀ v ∈ s, φ v + φ' v * (u - v) ≤ φ u)
    {w y : Fin n → ℝ} (hw : ∀ j, 0 < w j) (hy : ∀ j, y j ∈ s) {x : Fin n → χ} {π : χ → ℝ}
    (hs : StrictMono (π ∘ x)) {g : χ → ℝ} (hg_mem : ∀ j, g (x j) ∈ s) (hg : Monotone (g ∘ x)) :
    ∑ j, w j * bregmanSubgradLoss φ φ' (y j) (isotonicStepExtension w x π y (x j)) ≤
      ∑ j, w j * bregmanSubgradLoss φ φ' (y j) (g (x j)) := by
  simp_rw [isotonicStepExtension_sample_eq hw hs y _]
  exact bregmanSubgradLoss_isotoneLSE_le hφ hsub hw hy hg_mem
    (mem_isotoneCone_iff_monotone.mpr hg)

/-- Sample-point uniqueness of `isotonicStepExtension` under strictly convex `φ` and arbitrary
subgradient `φ'`. -/
theorem eq_isotonicStepExtension_on_sample_of_bregmanSubgradLoss_le {n : ℕ} {χ : Type*}
    {s : Set ℝ} {φ φ' : ℝ → ℝ} (hφ : StrictConvexOn ℝ s φ)
    (hsub : ∀ u ∈ s, ∀ v ∈ s, φ v + φ' v * (u - v) ≤ φ u)
    {w y : Fin n → ℝ} (hw : ∀ j, 0 < w j) (hy : ∀ j, y j ∈ s) {x : Fin n → χ} {π : χ → ℝ}
    (hs : StrictMono (π ∘ x)) {g : χ → ℝ} (hg_mem : ∀ j, g (x j) ∈ s) (hg : Monotone (g ∘ x))
    (hle : ∑ j, w j * bregmanSubgradLoss φ φ' (y j) (g (x j)) ≤
      ∑ j, w j * bregmanSubgradLoss φ φ' (y j) (isotonicStepExtension w x π y (x j))) :
    ∀ j, g (x j) = isotonicStepExtension w x π y (x j) := by
  simp_rw [isotonicStepExtension_sample_eq hw hs y _] at hle ⊢
  exact congrFun (eq_isotoneLSE_of_bregmanSubgradLoss_le hφ hsub hw hy hg_mem
    (mem_isotoneCone_iff_monotone.mpr hg) hle)

/-- Non-differentiable strictly convex witness: `φ(u) = u ^ 2 + |u|` is strictly convex on `ℝ`
and fails differentiability at `0`, yet `φ'(u) = 2 * u + (if 0 ≤ u then 1 else -1)` is a valid
subgradient to which `isMinOn_bregmanSubgradLoss_recalibration_iff` applies. -/
theorem bregmanSubgradLoss_nondiff_strictConvex_witness {n : ℕ} {χ : Type*} {w y : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (x : Fin n → χ) (π : χ → ℝ) (μ : Fin n → ℝ) :
    let φ : ℝ → ℝ := fun u ↦ u ^ 2 + |u|
    let φ' : ℝ → ℝ := fun u ↦ 2 * u + if 0 ≤ u then 1 else -1
    StrictConvexOn ℝ Set.univ φ ∧ ¬ DifferentiableAt ℝ φ 0 ∧
      (∀ u v : ℝ, φ v + φ' v * (u - v) ≤ φ u) ∧
      ((μ ∈ isotoneCone (π ∘ x) ∧ (∀ j, μ j ∈ (Set.univ : Set ℝ)) ∧
          IsMinOn (fun g ↦ ∑ j, w j * bregmanSubgradLoss φ φ' (y j) (g j))
            {g ∈ isotoneCone (π ∘ x) | ∀ j, g j ∈ (Set.univ : Set ℝ)} μ) ↔
        μ = isotoneLSE (π ∘ x) w y) := by
  intro φ φ'
  have hsc : StrictConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
    have hsq : (a * u + b * v) ^ 2 < a * u ^ 2 + b * v ^ 2 := by
      have hid : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
        calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
            = (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by rw [hab, one_mul]
          _ = a * b * (u - v) ^ 2 := by ring
      have hpos : 0 < a * b * (u - v) ^ 2 :=
        mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv))
      linarith
    have habs : |a * u + b * v| ≤ a * |u| + b * |v| := by
      calc |a * u + b * v| ≤ |a * u| + |b * v| := abs_add_le _ _
        _ = a * |u| + b * |v| := by rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    simp only [φ, smul_eq_mul]
    linarith
  have hndiff : ¬ DifferentiableAt ℝ φ 0 := by
    intro hdiff
    have hsl := hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt
    have hpos : Filter.Tendsto (slope φ 0) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (deriv φ 0)) :=
      hsl.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
    have hneg : Filter.Tendsto (slope φ 0) (nhdsWithin 0 (Set.Iio 0))
        (nhds (deriv φ 0)) :=
      hsl.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_lt ht)
    have h1 : Filter.Tendsto (slope φ 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) := by
      have ht : Filter.Tendsto (fun t : ℝ ↦ t + 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 + 1)) :=
        continuous_id.add continuous_const |>.continuousWithinAt
      rw [zero_add] at ht
      refine ht.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht0 : 0 < t) ↦ ?_)
      simp only [φ, slope_def_field, abs_zero, add_zero, sub_zero, abs_of_pos ht0]
      field_simp [ht0.ne']
      ring
    have hm1 : Filter.Tendsto (slope φ 0) (nhdsWithin 0 (Set.Iio 0)) (nhds (-1 : ℝ)) := by
      have ht : Filter.Tendsto (fun t : ℝ ↦ t - 1) (nhdsWithin 0 (Set.Iio 0)) (nhds (0 - 1)) :=
        continuous_id.sub continuous_const |>.continuousWithinAt
      rw [zero_sub] at ht
      refine ht.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht0 : t < 0) ↦ ?_)
      simp only [φ, slope_def_field, abs_zero, add_zero, sub_zero, abs_of_neg ht0]
      field_simp [ht0.ne]
      ring
    have hd1 : deriv φ 0 = 1 := tendsto_nhds_unique hpos h1
    have hd2 : deriv φ 0 = -1 := tendsto_nhds_unique hneg hm1
    linarith
  have hsub : ∀ u v : ℝ, φ v + φ' v * (u - v) ≤ φ u := fun u v ↦ by
    simp only [φ, φ']
    have hsq : 0 ≤ (u - v) ^ 2 := sq_nonneg _
    split_ifs with hv <;>
      rcases abs_cases u with ⟨hu1, _⟩ | ⟨hu1, _⟩ <;>
      rcases abs_cases v with ⟨hv1, _⟩ | ⟨hv1, _⟩ <;>
      rw [hu1, hv1] <;> nlinarith
  exact ⟨hsc, hndiff, hsub,
    isMinOn_bregmanSubgradLoss_recalibration_iff hsc (fun u _ v _ ↦ hsub u v) hw
      (fun _ ↦ Set.mem_univ _) x π μ⟩

/-- Bregman divergence optimality for isotonic recalibration over `r = π ∘ x` (differentiable
specialization). -/
theorem bregmanPointwiseLoss_isotoneLSE_recalibration_le {n : ℕ} {χ : Type*} {s : Set ℝ}
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ s φ) (hdiff : ∀ u ∈ s, DifferentiableAt ℝ φ u)
    {w y : Fin n → ℝ} (hw : ∀ j, 0 < w j) (hy : ∀ j, y j ∈ s) (x : Fin n → χ) (π : χ → ℝ)
    {g : Fin n → ℝ} (hg_mem : ∀ j, g j ∈ s) (hg : g ∈ isotoneCone (π ∘ x)) :
    ∑ j, w j * bregmanPointwiseLoss φ (y j) (isotoneLSE (π ∘ x) w y j) ≤
      ∑ j, w j * bregmanPointwiseLoss φ (y j) (g j) :=
  bregmanPointwiseLoss_isotoneLSE_le hφ hdiff hw hy hg_mem hg

/-- Strict-convexity uniqueness for `bregmanPointwiseLoss` recalibration over `r = π ∘ x`. -/
theorem eq_isotoneLSE_of_bregmanPointwiseLoss_recalibration_le {n : ℕ} {χ : Type*} {s : Set ℝ}
    {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ s φ) (hdiff : ∀ u ∈ s, DifferentiableAt ℝ φ u)
    {w y : Fin n → ℝ} (hw : ∀ j, 0 < w j) (hy : ∀ j, y j ∈ s) (x : Fin n → χ) (π : χ → ℝ)
    {g : Fin n → ℝ} (hg_mem : ∀ j, g j ∈ s) (hg : g ∈ isotoneCone (π ∘ x))
    (hle : ∑ j, w j * bregmanPointwiseLoss φ (y j) (g j) ≤
      ∑ j, w j * bregmanPointwiseLoss φ (y j) (isotoneLSE (π ∘ x) w y j)) :
    g = isotoneLSE (π ∘ x) w y :=
  eq_isotoneLSE_of_bregmanPointwiseLoss_le hφ hdiff hw hy hg_mem hg hle

/-- Strict suboptimality of `g ≠ isotoneLSE (π ∘ x) w y` under `bregmanPointwiseLoss`. -/
theorem bregmanPointwiseLoss_isotoneLSE_recalibration_lt_of_ne {n : ℕ} {χ : Type*} {s : Set ℝ}
    {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ s φ) (hdiff : ∀ u ∈ s, DifferentiableAt ℝ φ u)
    {w y : Fin n → ℝ} (hw : ∀ j, 0 < w j) (hy : ∀ j, y j ∈ s) (x : Fin n → χ) (π : χ → ℝ)
    {g : Fin n → ℝ} (hg_mem : ∀ j, g j ∈ s) (hg : g ∈ isotoneCone (π ∘ x))
    (hne : g ≠ isotoneLSE (π ∘ x) w y) :
    ∑ j, w j * bregmanPointwiseLoss φ (y j) (isotoneLSE (π ∘ x) w y j) <
      ∑ j, w j * bregmanPointwiseLoss φ (y j) (g j) :=
  bregmanPointwiseLoss_isotoneLSE_lt_of_ne hφ hdiff hw hy hg_mem hg hne

/-- Optimal-solution characterization for `bregmanPointwiseLoss` recalibration over `r = π ∘ x`. -/
theorem isMinOn_bregmanPointwiseLoss_recalibration_iff {n : ℕ} {χ : Type*} {s : Set ℝ}
    {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ s φ) (hdiff : ∀ u ∈ s, DifferentiableAt ℝ φ u)
    {w y : Fin n → ℝ} (hw : ∀ j, 0 < w j) (hy : ∀ j, y j ∈ s) (x : Fin n → χ) (π : χ → ℝ)
    (μ : Fin n → ℝ) :
    (μ ∈ isotoneCone (π ∘ x) ∧ (∀ j, μ j ∈ s) ∧
        IsMinOn (fun g ↦ ∑ j, w j * bregmanPointwiseLoss φ (y j) (g j))
          {g ∈ isotoneCone (π ∘ x) | ∀ j, g j ∈ s} μ) ↔
      μ = isotoneLSE (π ∘ x) w y := by
  refine ⟨fun ⟨hμ_cone, hμ_mem, hmin⟩ ↦ ?_, fun hμ ↦ ?_⟩
  · have hlse_mem : isotoneLSE (π ∘ x) w y ∈ {g ∈ isotoneCone (π ∘ x) | ∀ j, g j ∈ s} :=
      ⟨isotoneLSE_mem_isotoneCone (π ∘ x) w y,
        fun j ↦ isotoneLSE_mem_of_forall_mem hφ.convexOn.1 hw hy j⟩
    exact eq_isotoneLSE_of_bregmanPointwiseLoss_le hφ hdiff hw hy hμ_mem hμ_cone (hmin hlse_mem)
  · subst hμ
    exact ⟨isotoneLSE_mem_isotoneCone (π ∘ x) w y,
      fun j ↦ isotoneLSE_mem_of_forall_mem hφ.convexOn.1 hw hy j,
      fun _ hg ↦ bregmanPointwiseLoss_isotoneLSE_le hφ.convexOn hdiff hw hy hg.2 hg.1⟩

/-- Bregman optimality of `isotonicStepExtension` over monotone-in-rank covariate functions. -/
theorem bregmanPointwiseLoss_isotonicStepExtension_le {n : ℕ} {χ : Type*} {s : Set ℝ}
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ s φ) (hdiff : ∀ u ∈ s, DifferentiableAt ℝ φ u)
    {w y : Fin n → ℝ} (hw : ∀ j, 0 < w j) (hy : ∀ j, y j ∈ s) {x : Fin n → χ} {π : χ → ℝ}
    (hs : StrictMono (π ∘ x)) {g : χ → ℝ} (hg_mem : ∀ j, g (x j) ∈ s) (hg : Monotone (g ∘ x)) :
    ∑ j, w j * bregmanPointwiseLoss φ (y j) (isotonicStepExtension w x π y (x j)) ≤
      ∑ j, w j * bregmanPointwiseLoss φ (y j) (g (x j)) := by
  simp_rw [isotonicStepExtension_sample_eq hw hs y _]
  exact bregmanPointwiseLoss_isotoneLSE_le hφ hdiff hw hy hg_mem
    (mem_isotoneCone_iff_monotone.mpr hg)

/-- Sample-point uniqueness of `isotonicStepExtension` under strictly convex differentiable `φ`. -/
theorem eq_isotonicStepExtension_on_sample_of_bregmanPointwiseLoss_le {n : ℕ} {χ : Type*}
    {s : Set ℝ} {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ s φ)
    (hdiff : ∀ u ∈ s, DifferentiableAt ℝ φ u) {w y : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (hy : ∀ j, y j ∈ s) {x : Fin n → χ} {π : χ → ℝ} (hs : StrictMono (π ∘ x)) {g : χ → ℝ}
    (hg_mem : ∀ j, g (x j) ∈ s) (hg : Monotone (g ∘ x))
    (hle : ∑ j, w j * bregmanPointwiseLoss φ (y j) (g (x j)) ≤
      ∑ j, w j * bregmanPointwiseLoss φ (y j) (isotonicStepExtension w x π y (x j))) :
    ∀ j, g (x j) = isotonicStepExtension w x π y (x j) := by
  simp_rw [isotonicStepExtension_sample_eq hw hs y _] at hle ⊢
  exact congrFun (eq_isotoneLSE_of_bregmanPointwiseLoss_le hφ hdiff hw hy hg_mem
    (mem_isotoneCone_iff_monotone.mpr hg) hle)

/-- QLIKE optimality for isotonic recalibration over `r = π ∘ x`. -/
theorem qlikeLoss_isotoneLSE_recalibration_le {n : ℕ} {χ : Type*} {w y : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (hy : ∀ j, 0 < y j) (x : Fin n → χ) (π : χ → ℝ)
    {g : Fin n → ℝ} (hg_pos : ∀ j, 0 < g j) (hg : g ∈ isotoneCone (π ∘ x)) :
    ∑ j, w j * qlikeLoss (y j) (isotoneLSE (π ∘ x) w y j) ≤
      ∑ j, w j * qlikeLoss (y j) (g j) :=
  qlikeLoss_isotoneLSE_le hw hy hg_pos hg

/-- QLIKE uniqueness for isotonic recalibration over `r = π ∘ x`. -/
theorem eq_isotoneLSE_of_qlikeLoss_recalibration_le {n : ℕ} {χ : Type*} {w y : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (hy : ∀ j, 0 < y j) (x : Fin n → χ) (π : χ → ℝ)
    {g : Fin n → ℝ} (hg_pos : ∀ j, 0 < g j) (hg : g ∈ isotoneCone (π ∘ x))
    (hle : ∑ j, w j * qlikeLoss (y j) (g j) ≤
      ∑ j, w j * qlikeLoss (y j) (isotoneLSE (π ∘ x) w y j)) :
    g = isotoneLSE (π ∘ x) w y :=
  eq_isotoneLSE_of_qlikeLoss_le hw hy hg_pos hg hle

/-- QLIKE optimal-solution characterization for isotonic recalibration over `r = π ∘ x`. -/
theorem isMinOn_qlikeLoss_recalibration_iff {n : ℕ} {χ : Type*} {w y : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (hy : ∀ j, 0 < y j) (x : Fin n → χ) (π : χ → ℝ) (μ : Fin n → ℝ) :
    (μ ∈ isotoneCone (π ∘ x) ∧ (∀ j, 0 < μ j) ∧
        IsMinOn (fun g ↦ ∑ j, w j * qlikeLoss (y j) (g j))
          {g ∈ isotoneCone (π ∘ x) | ∀ j, 0 < g j} μ) ↔
      μ = isotoneLSE (π ∘ x) w y := by
  refine ⟨fun ⟨hμ_cone, hμ_pos, hmin⟩ ↦ ?_, fun hμ ↦ ?_⟩
  · have hlse_mem : isotoneLSE (π ∘ x) w y ∈ {g ∈ isotoneCone (π ∘ x) | ∀ j, 0 < g j} :=
      ⟨isotoneLSE_mem_isotoneCone (π ∘ x) w y,
        fun j ↦ isotoneLSE_mem_of_forall_mem (convex_Ioi (0 : ℝ)) hw hy j⟩
    exact eq_isotoneLSE_of_qlikeLoss_le hw hy hμ_pos hμ_cone (hmin hlse_mem)
  · subst hμ
    exact ⟨isotoneLSE_mem_isotoneCone (π ∘ x) w y,
      fun j ↦ isotoneLSE_mem_of_forall_mem (convex_Ioi (0 : ℝ)) hw hy j,
      fun _ hg ↦ qlikeLoss_isotoneLSE_le hw hy hg.2 hg.1⟩

/-- QLIKE optimality of `isotonicStepExtension` over positive monotone-in-rank competitors. -/
theorem qlikeLoss_isotonicStepExtension_le {n : ℕ} {χ : Type*} {w y : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (hy : ∀ j, 0 < y j) {x : Fin n → χ} {π : χ → ℝ}
    (hs : StrictMono (π ∘ x)) {g : χ → ℝ} (hg_pos : ∀ j, 0 < g (x j)) (hg : Monotone (g ∘ x)) :
    ∑ j, w j * qlikeLoss (y j) (isotonicStepExtension w x π y (x j)) ≤
      ∑ j, w j * qlikeLoss (y j) (g (x j)) := by
  simp_rw [isotonicStepExtension_sample_eq hw hs y _]
  exact qlikeLoss_isotoneLSE_le hw hy hg_pos (mem_isotoneCone_iff_monotone.mpr hg)

/-- Sample-point uniqueness of `isotonicStepExtension` under QLIKE loss. -/
theorem eq_isotonicStepExtension_on_sample_of_qlikeLoss_le {n : ℕ} {χ : Type*} {w y : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (hy : ∀ j, 0 < y j) {x : Fin n → χ} {π : χ → ℝ}
    (hs : StrictMono (π ∘ x)) {g : χ → ℝ} (hg_pos : ∀ j, 0 < g (x j)) (hg : Monotone (g ∘ x))
    (hle : ∑ j, w j * qlikeLoss (y j) (g (x j)) ≤
      ∑ j, w j * qlikeLoss (y j) (isotonicStepExtension w x π y (x j))) :
    ∀ j, g (x j) = isotonicStepExtension w x π y (x j) := by
  simp_rw [isotonicStepExtension_sample_eq hw hs y _] at hle ⊢
  exact congrFun (eq_isotoneLSE_of_qlikeLoss_le hw hy hg_pos
    (mem_isotoneCone_iff_monotone.mpr hg) hle)

private lemma sum_weights_and_mean_pos {n : ℕ} (hn : 0 < n) {w y : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 < y i) :
    0 < ∑ j, w j ∧ 0 < (∑ j, w j * y j) / ∑ j, w j :=
  have h := Finset.sum_pos (fun j _ ↦ hw j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  ⟨h, div_pos (Finset.sum_pos (fun j _ ↦ mul_pos (hw j) (hy j)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩) h⟩

/-- Exact QLIKE excess-loss identity around the weighted empirical mean. -/
theorem sum_mul_qlikeLoss_sub_weightedMean_eq {n : ℕ} (hn : 0 < n) {w y : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 < y i) {c : ℝ} (hc : 0 < c) :
    (∑ i, w i * qlikeLoss (y i) c) -
        (∑ i, w i * qlikeLoss (y i) ((∑ j, w j * y j) / ∑ j, w j)) =
      (∑ i, w i) * qlikeLoss ((∑ j, w j * y j) / ∑ j, w j) c := by
  obtain ⟨hw_pos, hm_pos⟩ := sum_weights_and_mean_pos hn hw hy
  set m : ℝ := (∑ j, w j * y j) / ∑ j, w j
  have hwy : ∑ j, w j * y j = (∑ j, w j) * m := (mul_div_cancel₀ _ hw_pos.ne').symm
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ (by rw [qlikeLoss_def,
      qlikeLoss_def, Real.log_div (hy i).ne' hc.ne', Real.log_div (hy i).ne' hm_pos.ne']; ring :
      w i * qlikeLoss (y i) c - w i * qlikeLoss (y i) m = w i * y i * (c⁻¹ - m⁻¹) + w i *
        (Real.log c - Real.log m)), Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    hwy, qlikeLoss_def, Real.log_div hm_pos.ne' hc.ne']; field_simp; ring

/-- Gamma null-model MLE: `(∑ i, w i * y i) / ∑ i, w i` uniquely minimizes QLIKE loss. -/
theorem isMinOn_sum_mul_qlikeLoss_Ioi_iff {n : ℕ} (hn : 0 < n) {w y : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 < y i) {c : ℝ} (hc : 0 < c) :
    IsMinOn (fun t ↦ ∑ i, w i * qlikeLoss (y i) t) (Set.Ioi 0) c ↔
      c = (∑ i, w i * y i) / ∑ i, w i := by
  obtain ⟨hw_pos, hm_pos⟩ := sum_weights_and_mean_pos hn hw hy
  have hle (t : ℝ) (ht : 0 < t) := sub_nonneg.mp ((sum_mul_qlikeLoss_sub_weightedMean_eq hn hw
    hy ht).symm ▸ mul_nonneg hw_pos.le (qlikeLoss_nonneg hm_pos ht))
  refine ⟨fun hmin ↦ by_contra fun hne ↦ ?_, fun heq _ ht ↦ heq ▸ hle _ ht⟩
  have h1 : ∑ i, w i * qlikeLoss (y i) c ≤
      ∑ i, w i * qlikeLoss (y i) ((∑ j, w j * y j) / ∑ j, w j) := hmin hm_pos
  linarith [h1, mul_pos hw_pos (qlikeLoss_pos_of_ne hm_pos hc (Ne.symm hne)),
    sum_mul_qlikeLoss_sub_weightedMean_eq hn hw hy hc]

/-- Under QLIKE loss, `isotoneLSE id w y` achieves loss at most that of the gamma null model. -/
theorem qlikeLoss_isotoneLSE_le_null {n : ℕ} (hn : 0 < n) {w y : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 < y i) :
    ∑ i, w i * qlikeLoss (y i) (isotoneLSE (id : Fin n → Fin n) w y i) ≤
      ∑ i, w i * qlikeLoss (y i) ((∑ j, w j * y j) / ∑ j, w j) :=
  qlikeLoss_isotoneLSE_le hw hy (fun _ ↦ (sum_weights_and_mean_pos hn hw hy).2)
    (const_mem_isotoneCone _ _)

/-! ### Exact printed min-max formula -/

private lemma le_blockMean_iff_lt_blockRight {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) (bIdx : Fin (complexityNumber w y)) (j : Fin n) :
    isotoneLSE (id : Fin n → Fin n) w y j ≤ blockMean w y bIdx ↔ j.1 < blockRight w y bIdx := by
  obtain ⟨k', hk'⟩ := exists_mem_blockFinset w y j
  have hm := (mem_blockFinset_iff w y k' j).mp hk'
  rw [isotoneLSE_eq_blockMean_of_mem hw y hk', (strictMono_blockMean hw y).le_iff_le]
  exact ⟨fun h ↦ lt_of_lt_of_le hm.2 ((strictMono_blockRight w y).monotone h), fun _ ↦
    not_lt.mp fun hnot ↦ by have := blockRight_le_blockLeft_of_lt w y hnot; omega⟩

/-- Exact printed min-max formula `μ̂ i = min_{ℓ ≥ i} max_{k ≤ ℓ} weightedMean w y [k, ℓ]`. -/
theorem isotoneLSE_fin_eq_inf'_sup'_upper {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) (i : Fin n) :
    isotoneLSE (id : Fin n → Fin n) w y i =
      (Finset.Ici i).inf' ⟨i, Finset.mem_Ici.mpr le_rfl⟩ fun ℓ ↦
        (Finset.Iic ℓ).sup' ⟨ℓ, Finset.mem_Iic.mpr le_rfl⟩ fun k ↦
          weightedMean w y (Finset.Icc k ℓ) := by
  refine le_antisymm ?_ ?_
  · rw [isotoneLSE_fin_eq_inf'_sup' hw y i]
    exact Finset.le_inf' _ _ fun ℓ hℓ ↦ (Finset.inf'_le _ hℓ).trans <|
      Finset.sup'_le _ _ fun k hk ↦ Finset.le_sup' (fun k' ↦ weightedMean w y (Finset.Icc k' ℓ))
        (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hk).trans (Finset.mem_Ici.mp hℓ)))
  · obtain ⟨b, hb⟩ := exists_mem_blockFinset w y i
    have hbm := (mem_blockFinset_iff w y b i).mp hb
    let r : Fin n := ⟨blockRight w y b - 1, by have := blockRight_le w y b; omega⟩
    refine (Finset.inf'_le _ (Finset.mem_Ici.mpr (Fin.mk_le_mk.mpr (by omega)))).trans
      (Finset.sup'_le ⟨r, Finset.mem_Iic.mpr le_rfl⟩ _ fun k hk ↦ ?_)
    have hge : geFinset (antitoneLSE (id : Fin n → Fin n) w (-y)) (-blockMean w y b) =
        Finset.Iic r := Finset.ext fun j ↦ by
      have := blockLeft_lt_blockRight w y b
      rw [mem_geFinset_iff, Finset.mem_Iic, show antitoneLSE (id : Fin n → Fin n) w (-y) j =
        -isotoneLSE (id : Fin n → Fin n) w y j by rw [isotoneLSE_apply, neg_neg], neg_le_neg_iff,
        le_blockMean_iff_lt_blockRight hw y b j, Fin.le_def]
      change j.1 < _ ↔ j.1 ≤ _ - 1; omega
    have hle := le_weightedMean_inter_geFinset_antitoneLSE hw
      (mem_inducedUpperSets_iff.mpr fun _ _ hu huv ↦ Finset.mem_Ici.mpr
        ((Finset.mem_Ici.mp hu).trans huv) : Finset.Ici k ∈ inducedUpperSets (id : Fin n → Fin n))
      ⟨r, hge ▸ Finset.mem_inter.mpr
        ⟨Finset.mem_Ici.mpr (Finset.mem_Iic.mp hk), Finset.mem_Iic.mpr le_rfl⟩⟩
    rw [hge, show Finset.Ici k ∩ Finset.Iic r = Finset.Icc k r from by ext; simp,
      weightedMean_neg, neg_le_neg_iff] at hle
    exact hle.trans_eq (isotoneLSE_eq_blockMean_of_mem hw y hb).symm

/-! ### Complexity number and maximal block decomposition -/

/-- On each PAVA block `blockFinset w y k`, `isotoneLSE id w y` equals the block weighted mean. -/
theorem isotoneLSE_eq_weightedMean_blockFinset {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) {k : Fin (complexityNumber w y)} {j : Fin n} (hj : j ∈ blockFinset w y k) :
    isotoneLSE (id : Fin n → Fin n) w y j = weightedMean w y (blockFinset w y k) := by
  rw [isotoneLSE_eq_blockMean_of_mem hw y hj, weightedMean_blockFinset_eq_blockMean hw y k]

/-- The complexity number equals the number of distinct values attained by `isotoneLSE id w y`. -/
theorem complexityNumber_eq_card_image {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) :
    complexityNumber w y = (Finset.univ.image (isotoneLSE (id : Fin n → Fin n) w y)).card := by
  have himg : Finset.univ.image (blockMean w y) =
      Finset.univ.image (isotoneLSE (id : Fin n → Fin n) w y) := Finset.ext fun c ↦ by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k, hk⟩ ↦ let ⟨j, hj⟩ := blockFinset_nonempty w y k
        ⟨j, (isotoneLSE_eq_blockMean_of_mem hw y hj).trans hk⟩,
      fun ⟨j, hj⟩ ↦ let ⟨k, hk⟩ := exists_mem_blockFinset w y j
        ⟨k, (isotoneLSE_eq_blockMean_of_mem hw y hk).symm.trans hj⟩⟩
  rw [← himg, Finset.card_image_of_injective _ (strictMono_blockMean hw y).injective]; simp

private lemma card_image_eq_succ_card_jumps_of_monotone : ∀ {m : ℕ} (μ : Fin (m + 1) → ℝ),
    Monotone μ → (Finset.univ.image μ).card =
      (Finset.univ.filter fun i : Fin m ↦ μ i.castSucc < μ i.succ).card + 1
  | 0, _, _ => by simp
  | m + 1, μ, hμ => by
    let μ' : Fin (m + 1) → ℝ := μ ∘ Fin.castSucc
    have ih := card_image_eq_succ_card_jumps_of_monotone μ' fun _ _ hij ↦
      hμ (Fin.castSucc_le_castSucc_iff.mpr hij)
    rw [show Finset.univ.image μ = insert (μ (Fin.last (m + 1))) (Finset.univ.image μ') from
        Finset.ext fun x ↦ by simp only [Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_insert, μ', comp_apply]; exact ⟨fun ⟨j, hj⟩ ↦ (Fin.eq_or_lt_of_le
          (Fin.le_last j)).elim (· ▸ .inl hj.symm) fun h ↦ .inr ⟨⟨j.1, h⟩, hj⟩,
          fun h ↦ h.elim (⟨_, ·.symm⟩) fun ⟨i, hi⟩ ↦ ⟨_, hi⟩⟩,
      show (Finset.univ.filter fun i : Fin (m + 1) ↦ μ i.castSucc < μ i.succ).card =
        (Finset.univ.filter fun i : Fin m ↦ μ' i.castSucc < μ' i.succ).card +
          if μ (Fin.last m).castSucc < μ (Fin.last (m + 1)) then 1 else 0 from by
        rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]; rfl]
    rcases eq_or_lt_of_le (hμ (Fin.le_last (Fin.last m).castSucc)) with heq | hlt
    · rw [Finset.insert_eq_of_mem (Finset.mem_image.mpr ⟨Fin.last m, Finset.mem_univ _, heq⟩),
        ite_eq_right_iff.mpr fun h ↦ absurd (heq ▸ h) (lt_irrefl _), add_zero, ih]
    · have hnot : μ (Fin.last (m + 1)) ∉ Finset.univ.image μ' := fun hm ↦
        let ⟨i, _, hi⟩ := Finset.mem_image.mp hm
        absurd (hlt.trans_le (hi ▸ hμ (Fin.castSucc_le_castSucc_iff.mpr i.le_last))) (lt_irrefl _)
      rw [Finset.card_insert_of_notMem hnot, ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn, ih]

/-- For `0 < n` and positive weights, `complexityNumber w y` equals one plus the jump count. -/
theorem complexityNumber_eq_succ_card_jumps {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (y : Fin n → ℝ) :
    complexityNumber w y = (Finset.univ.filter fun i : Fin (n - 1) ↦
      isotoneLSE (id : Fin n → Fin n) w y ⟨i.1, by omega⟩ <
        isotoneLSE (id : Fin n → Fin n) w y ⟨i.1 + 1, by omega⟩).card + 1 := by
  rcases n with _ | m; · omega
  rw [complexityNumber_eq_card_image hw y]; exact card_image_eq_succ_card_jumps_of_monotone
    _ (mem_isotoneCone_iff_monotone.mp (isotoneLSE_mem_isotoneCone _ w y))

/-! ### In-sample auto-calibration and global balance -/

/-- Exact level-set calibration for `isotoneLSE id w y`. -/
theorem weightedMean_levelFinset_isotoneLSE {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) {c : ℝ}
    (hne : (levelFinset (isotoneLSE (id : Fin n → Fin n) w y) c).Nonempty) :
    weightedMean w y (levelFinset (isotoneLSE (id : Fin n → Fin n) w y) c) = c := by
  have hlev : levelFinset (isotoneLSE (id : Fin n → Fin n) w y) c =
      levelFinset (antitoneLSE (id : Fin n → Fin n) w (-y)) (-c) :=
    Finset.ext fun j ↦ by simp only [mem_levelFinset_iff, isotoneLSE_apply, neg_eq_iff_eq_neg]
  have h := weightedMean_levelFinset_antitoneLSE hw (hlev ▸ hne)
  rw [← hlev, weightedMean_neg] at h; linarith

private lemma isAutoCalibrated_of_fiber_finset {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y f : Fin n → ℝ) (hfiber : ∀ c ∈ Set.range f, ∃ S : Finset (Fin n),
      f ⁻¹' {c} = (S : Set (Fin n)) ∧ weightedMean w y S = c) :
    Statistics.IsAutoCalibrated (weightedEmpiricalMeasure w) id y f := by
  have := isFiniteMeasure_weightedEmpiricalMeasure w
  refine Statistics.isAutoCalibrated_of_finite_range (measurable_of_finite _) Integrable.of_finite
    (Set.finite_range _) fun c hc ↦ ?_
  obtain ⟨S, hpre, hmean⟩ := hfiber c hc; simp only [id_eq]
  rw [hpre, setIntegral_finset_weightedEmpiricalMeasure (fun j ↦ (hw j).le) S y,
    weightedEmpiricalMeasure_apply_toReal (fun j ↦ (hw j).le) (S : Set (Fin n)), ← hmean,
    ← setWeight_mul_weightedMean hw y S, setWeight_def]
  simp_rw [Set.indicator_apply, Finset.mem_coe, Finset.sum_ite_mem, Finset.univ_inter]; ring

/-- In-sample auto-calibration of `isotoneLSE id w y` under `weightedEmpiricalMeasure w`. -/
theorem isAutoCalibrated_isotoneLSE {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j) (y : Fin n → ℝ) :
    Statistics.IsAutoCalibrated (weightedEmpiricalMeasure w) id y
      (isotoneLSE (id : Fin n → Fin n) w y) :=
  isAutoCalibrated_of_fiber_finset hw y _ fun c ⟨j₀, hj₀⟩ ↦ ⟨levelFinset _ c,
    by ext j; simp [mem_levelFinset_iff],
    weightedMean_levelFinset_isotoneLSE hw y ⟨j₀, mem_levelFinset_iff.mpr hj₀⟩⟩

/-- In-sample auto-calibration of `isotonicStepExtension` under `weightedEmpiricalMeasure w`. -/
theorem isAutoCalibrated_isotonicStepExtension {n : ℕ} {χ : Type*} {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) {x : Fin n → χ} {π : χ → ℝ} (hs : StrictMono (π ∘ x)) (y : Fin n → ℝ) :
    Statistics.IsAutoCalibrated (weightedEmpiricalMeasure w) x y
      (isotonicStepExtension w x π y) := by
  rw [Statistics.isAutoCalibrated_def]; simp_rw [isotonicStepExtension_sample_eq hw hs y]
  exact (isAutoCalibrated_isotoneLSE hw y).isMartingaleCoupling

/-- Measurability of `isotonicStepExtension w x π y` whenever `π : χ → ℝ` is measurable. -/
theorem measurable_isotonicStepExtension {n : ℕ} {χ : Type*} [MeasurableSpace χ]
    (w : Fin n → ℝ) (x : Fin n → χ) {π : χ → ℝ} (hπ : Measurable π) (y : Fin n → ℝ) :
    Measurable (isotonicStepExtension w x π y) := by
  classical
  by_cases h : 0 < n ∧ ∀ j, 0 < w j
  · rw [show isotonicStepExtension w x π y = fun ξ ↦ blockMean w y (stepBlockIndex w x π y ξ h.1)
      from funext fun ξ ↦ isotonicStepExtension_eq_blockMean h.1 h.2 x π y ξ]
    refine (measurable_of_countable _).comp (measurable_to_countable' fun k ↦ ?_)
    have hpre : (fun ξ ↦ stepBlockIndex w x π y ξ h.1) ⁻¹' {k} =
        {ξ | k.1 = 0 ∨ π (x ⟨blockLeft w y k, blockLeft_lt w y k⟩) ≤ π ξ} ∩
        ⋂ (j) (_ : k < j), π ⁻¹' Set.Iio (π (x ⟨blockLeft w y j, blockLeft_lt w y j⟩)) := by
      ext ξ; simp [stepBlockIndex_eq_iff]
    refine hpre ▸ .inter ?_ (.iInter fun _ ↦ .iInter fun _ ↦ hπ measurableSet_Iio)
    by_cases hk0 : k.1 = 0; · simp [hk0]
    simp only [hk0, false_or]; exact measurableSet_le measurable_const hπ
  · exact (show isotonicStepExtension w x π y = fun _ ↦ 0 from funext fun ξ ↦
      (isotonicStepExtension_def w x π y ξ).trans (dite_eq_right h)) ▸ measurable_const

/-- Pushforward empirical distribution form of in-sample auto-calibration. -/
theorem isAutoCalibrated_map_weightedEmpiricalMeasure_isotonicStepExtension {n : ℕ} {χ : Type*}
    [MeasurableSpace χ] {w : Fin n → ℝ} (hw : ∀ j, 0 < w j) {x : Fin n → χ} {π : χ → ℝ}
    (hs : StrictMono (π ∘ x)) (hπ : Measurable π) (y : Fin n → ℝ) :
    Statistics.IsAutoCalibrated ((weightedEmpiricalMeasure w).map (fun i ↦ (y i, x i)))
      Prod.snd Prod.fst (isotonicStepExtension w x π y) := by
  have := isFiniteMeasure_weightedEmpiricalMeasure w
  have hf : Measurable (fun i : Fin n ↦ (y i, x i)) := measurable_of_finite _
  have hc : Measurable (fun p : ℝ × χ ↦ isotonicStepExtension w x π y p.2) :=
    (measurable_isotonicStepExtension w x hπ y).comp measurable_snd
  refine Statistics.isAutoCalibrated_iff_forall_setIntegral_eq.mpr ⟨Measure.isFiniteMeasure_map
    _ _, hc, (integrable_map_measure hc.aestronglyMeasurable hf.aemeasurable).mpr .of_finite,
    (integrable_map_measure measurable_fst.aestronglyMeasurable hf.aemeasurable).mpr .of_finite,
    fun s hs_meas ↦ ?_⟩
  rw [setIntegral_map (hc hs_meas) hc.aestronglyMeasurable hf.aemeasurable,
    setIntegral_map (hc hs_meas) measurable_fst.aestronglyMeasurable hf.aemeasurable]
  exact (isAutoCalibrated_isotonicStepExtension hw hs y).setIntegral_eq hs_meas

/-- Fiber conditional integral identity on the `k`-th PAVA price cohort. -/
theorem setIntegral_fiber_weightedEmpiricalMeasure_eq {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (y : Fin n → ℝ) (k : Fin (complexityNumber w y)) :
    ∫ i in (isotoneLSE (id : Fin n → Fin n) w y) ⁻¹' {blockMean w y k},
        y i ∂(weightedEmpiricalMeasure w) =
      blockMean w y k * ((weightedEmpiricalMeasure w)
        ((isotoneLSE (id : Fin n → Fin n) w y) ⁻¹' {blockMean w y k})).toReal :=
  (isAutoCalibrated_isotoneLSE hw y).setIntegral_fiber_eq (blockMean w y k)

/-- Conditional expectation on the `k`-th PAVA block equals `blockMean w y k`. -/
theorem condMean_fiber_weightedEmpiricalMeasure_eq {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) (k : Fin (complexityNumber w y)) :
    (∫ i in (isotoneLSE (id : Fin n → Fin n) w y) ⁻¹' {blockMean w y k},
        y i ∂(weightedEmpiricalMeasure w)) / ((weightedEmpiricalMeasure w)
      ((isotoneLSE (id : Fin n → Fin n) w y) ⁻¹' {blockMean w y k})).toReal =
      (∑ i ∈ blockFinset w y k, w i * y i) / ∑ i ∈ blockFinset w y k, w i ∧
    (∑ i ∈ blockFinset w y k, w i * y i) / ∑ i ∈ blockFinset w y k, w i = blockMean w y k := by
  have hm := weightedMean_blockFinset_eq_blockMean hw y k
  rw [weightedMean_def, setWeight_def] at hm
  have hpos : 0 < ((weightedEmpiricalMeasure w) ((isotoneLSE (id : Fin n → Fin n) w y) ⁻¹'
      {blockMean w y k})).toReal := by
    rw [show (isotoneLSE (id : Fin n → Fin n) w y) ⁻¹' {blockMean w y k} =
      (blockFinset w y k : Set (Fin n)) by rw [blockFinset_eq_levelFinset hw y k]; ext j; simp,
      weightedEmpiricalMeasure_apply_toReal (fun j ↦ (hw j).le)]
    simp_rw [Set.indicator_apply, Finset.mem_coe, Finset.sum_ite_mem, Finset.univ_inter]
    exact div_pos (setWeight_pos hw (blockFinset_nonempty w y k)) (Finset.sum_pos
      (fun j _ ↦ hw j) ⟨⟨0, pos_of_fin_complexityNumber k⟩, Finset.mem_univ _⟩)
  exact ⟨by rw [setIntegral_fiber_weightedEmpiricalMeasure_eq hw y k, mul_div_cancel_right₀ _
    hpos.ne', hm], hm⟩

/-- Global balance property: total weighted fitted values equal total weighted responses. -/
theorem globalBalance_isotoneLSE {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j) (y : Fin n → ℝ) :
    ∑ i, w i * isotoneLSE (id : Fin n → Fin n) w y i = ∑ i, w i * y i :=
  isotoneLSE_eq_antitoneLSE_toDual (id : Fin n → Fin n) w y ▸ sum_mul_antitoneLSE_eq hw y

/-- Global balance for `isotonicStepExtension` evaluated at the sample covariates. -/
theorem globalBalance_isotonicStepExtension {n : ℕ} {χ : Type*} {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) {x : Fin n → χ} {π : χ → ℝ} (hs : StrictMono (π ∘ x)) (y : Fin n → ℝ) :
    ∑ i, w i * isotonicStepExtension w x π y (x i) = ∑ i, w i * y i := by
  simp_rw [isotonicStepExtension_sample_eq hw hs y _]; exact globalBalance_isotoneLSE hw y

/-- Empirical integral equality for `isotonicStepExtension` under `weightedEmpiricalMeasure w`. -/
theorem integral_isotonicStepExtension_eq {n : ℕ} {χ : Type*} {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) {x : Fin n → χ} {π : χ → ℝ} (hs : StrictMono (π ∘ x)) (y : Fin n → ℝ) :
    ∫ i, isotonicStepExtension w x π y (x i) ∂(weightedEmpiricalMeasure w) =
      ∫ i, y i ∂(weightedEmpiricalMeasure w) :=
  (isAutoCalibrated_isotonicStepExtension hw hs y).globalBalance

/-! ### Boundary over-fitting and manual adjacent-block merging -/

/-- Boundary over-fitting at the maximum rank: if `y last` is largest, `isotoneLSE` hits it. -/
theorem isotoneLSE_last_eq_of_le_last {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    {y : Fin n → ℝ} (hy : ∀ i, y i ≤ y ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) :
    isotoneLSE (id : Fin n → Fin n) w y ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
      y ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩; refine le_antisymm ?_ ?_
  · rw [isotoneLSE_apply]; linarith [le_antitoneLSE_of_forall_le (x := (id : Fin n → Fin n))
      (z := -y) hw (a := -y last) (fun k ↦ neg_le_neg (hy k)) last]
  · rw [isotoneLSE_fin_eq_inf'_sup' hw y last]; refine Finset.le_inf' _ _ fun b hb ↦ ?_
    obtain rfl : b = last := le_antisymm (Nat.le_sub_one_of_lt b.isLt) (Finset.mem_Ici.mp hb)
    exact (weightedMean_singleton y (hw last)).symm.trans_le (Finset.Icc_self last ▸
      Finset.le_sup' (fun a ↦ weightedMean w y (Finset.Icc a last)) (by simp))

/-- If `y last` strictly exceeds all earlier responses, the final PAVA block is `{last}`. -/
theorem blockFinset_last_eq_singleton_of_lt_last {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) {y : Fin n → ℝ} (hy : ∀ i : Fin n,
      i < ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ → y i < y ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) :
    blockFinset w y ⟨complexityNumber w y - 1,
        Nat.sub_lt (complexityNumber_pos hn w y) Nat.one_pos⟩ =
      {⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩} := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  let kL : Fin (complexityNumber w y) :=
    ⟨complexityNumber w y - 1, Nat.sub_lt (complexityNumber_pos hn w y) Nat.one_pos⟩
  have hmem : last ∈ blockFinset w y kL := (mem_blockFinset_iff _ _ _ _).mpr
    ⟨Nat.le_sub_one_of_lt (blockLeft_lt w y kL), by rw [blockRight_last hn w y]; omega⟩
  have hy_le (i) : y i ≤ y last := (eq_or_lt_of_le (Fin.mk_le_mk.mpr
    (Nat.le_sub_one_of_lt i.isLt) : i ≤ last)).elim (fun h ↦ (congrArg y h).le) (hy i · |>.le)
  have hmean : weightedMean w y (blockFinset w y kL) = y last := by
    rw [weightedMean_blockFinset_eq_blockMean hw y kL, ← isotoneLSE_eq_blockMean_of_mem hw y hmem,
      isotoneLSE_last_eq_of_le_last hn hw hy_le]
  ext j; simp only [Finset.mem_singleton]; refine ⟨fun hj ↦ by_contra fun hne ↦ ?_, (· ▸ hmem)⟩
  have hsum : ∑ i ∈ blockFinset w y kL, w i * (y last - y i) = 0 := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← setWeight_def, ← hmean,
      setWeight_mul_weightedMean hw y, sub_self]
  linarith [hsum, Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw i).le (sub_nonneg.mpr (hy_le i)))
    ⟨j, hj, mul_pos (hw j) (sub_pos.mpr (hy j (lt_of_le_of_ne (Fin.mk_le_mk.mpr
      (Nat.le_sub_one_of_lt j.isLt)) hne)))⟩]

/-- Boundary over-fitting at the minimum rank: if `y 0` is smallest, `isotoneLSE` hits it. -/
theorem isotoneLSE_zero_eq_of_zero_le {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    {y : Fin n → ℝ} (hy : ∀ i, y ⟨0, hn⟩ ≤ y i) :
    isotoneLSE (id : Fin n → Fin n) w y ⟨0, hn⟩ = y ⟨0, hn⟩ := by
  let z0 : Fin n := ⟨0, hn⟩; refine le_antisymm ?_ ?_
  · rw [isotoneLSE_fin_eq_sup'_inf' hw y z0]; refine Finset.sup'_le _ _ fun a ha ↦ ?_
    obtain rfl : a = z0 := Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_def.mp (Finset.mem_Iic.mp ha)))
    exact (Finset.inf'_le _ (Finset.mem_Ici.mpr le_rfl)).trans_eq
      (by rw [show Finset.Icc z0 z0 = {z0} by simp, weightedMean_singleton y (hw z0)])
  · rw [isotoneLSE_apply]; linarith [antitoneLSE_le_of_forall_le (x := (id : Fin n → Fin n))
      (z := -y) hw (b := -y z0) (fun k ↦ neg_le_neg (hy k)) z0]

/-- Manually merge adjacent blocks at index `k` and `k + 1` in a block stack `stk`. -/
@[nolint defsWithUnderscore]
noncomputable def mergeAdjacentBlocks : List PavaBlock → ℕ → List PavaBlock
  | stk, 0 => match stk with | A :: B :: rest => A.merge B :: rest | _ => stk
  | stk, k + 1 => match stk with | A :: rest => A :: mergeAdjacentBlocks rest k | [] => []
@[simp, grind =] theorem mergeAdjacentBlocks_nil (k : ℕ) : mergeAdjacentBlocks [] k = [] := by
  cases k <;> rfl
@[simp, grind =] theorem mergeAdjacentBlocks_cons_cons_zero (A B : PavaBlock) (r) :
    mergeAdjacentBlocks (A :: B :: r) 0 = A.merge B :: r := by rfl
@[simp, grind =] theorem mergeAdjacentBlocks_cons_succ (A : PavaBlock) (r) (k : ℕ) :
    mergeAdjacentBlocks (A :: r) (k + 1) = A :: mergeAdjacentBlocks r k := by rfl
@[simp, grind =] theorem mergeAdjacentBlocks_singleton (A : PavaBlock) (k : ℕ) :
    mergeAdjacentBlocks [A] k = [A] := by cases k <;> first | rfl | simp

private def BlockCalibrated {n : ℕ} (w y : Fin n → ℝ) (B : PavaBlock) : Prop :=
  B.weight = setWeight w (B.finset n) ∧ B.mean = weightedMean w y (B.finset n) ∧ 0 < B.weight
private lemma mergeAdjacentBlocks_spec {n : ℕ} {w y : Fin n → ℝ} (hw : ∀ j, 0 < w j) :
    ∀ (a b : ℕ) (_ : b ≤ n) (stk : List PavaBlock) (k : ℕ), IsPavaBlockChain a b stk →
      (∀ B ∈ stk, BlockCalibrated w y B) → (stk.map PavaBlock.mean).Pairwise (· < ·) →
      IsPavaBlockChain a b (mergeAdjacentBlocks stk k) ∧
        (∀ B ∈ mergeAdjacentBlocks stk k, BlockCalibrated w y B) ∧
        ((mergeAdjacentBlocks stk k).map PavaBlock.mean).Pairwise (· < ·) ∧
        (∀ C ∈ mergeAdjacentBlocks stk k, ∃ D ∈ stk, D.mean ≤ C.mean)
  | _, _, _, [], _, hch, _, _ => ⟨by simp [hch], by simp, by simp, by simp⟩
  | _, _, _, [A], _, hch, hcal, _ => ⟨by simp [hch], fun B hB ↦ (by simpa using hB : B = A)
      ▸ hcal A (.head _), by simp, fun C hC ↦ ⟨C, by simpa using hC, le_rfl⟩⟩
  | _, _, _, A :: C :: rest, 0, hch, hcal, hp => by
    rw [isPavaBlockChain_cons_iff] at hch; obtain ⟨hA1, hA2, hC⟩ := hch
    rw [isPavaBlockChain_cons_iff] at hC
    have hA := hcal A (.head _); have hCm := hcal C (.tail A (.head _))
    have hd : Disjoint (A.finset n) (C.finset n) := PavaBlock.finset_eq_finInterval n A ▸
      PavaBlock.finset_eq_finInterval n C ▸ disjoint_finInterval hC.1.symm.le
    have hfin := PavaBlock.finset_merge (m := n) hA2.le hC.1.symm hC.2.1.le
    rw [List.map_cons, List.map_cons, List.pairwise_cons, List.pairwise_cons] at hp
    have hAB : (A.merge C).mean < C.mean := by
      rw [PavaBlock.merge_mean, div_lt_iff₀ (add_pos hA.2.2 hCm.2.2)]
      nlinarith [hp.1 C.mean (List.mem_map_of_mem (.head _)), hA.2.2, hCm.2.2]
    refine ⟨isPavaBlockChain_cons_iff.mpr ⟨hA1, lt_trans hA2 (hC.1 ▸ hC.2.1), hC.2.2⟩,
      fun B hB ↦ (List.mem_cons.mp hB).elim (· ▸ ⟨by rw [PavaBlock.merge_weight, hfin,
        setWeight_union_disjoint w hd, hA.1, hCm.1], by rw [PavaBlock.merge_mean, hfin,
        weightedMean_union_disjoint hw y hd, hA.1, hCm.1, hA.2.1, hCm.2.1],
        PavaBlock.merge_weight _ _ ▸ add_pos hA.2.2 hCm.2.2⟩) (hcal B ∘ .tail A ∘ .tail C),
      List.pairwise_cons.mpr ⟨fun μ hμ ↦ lt_trans hAB (hp.2.1 μ hμ), hp.2.2⟩,
      fun D hD ↦ (List.mem_cons.mp hD).elim (fun h ↦ ⟨A, .head _, h ▸ (le_merge_mean_of_le hA.2.2
        hCm.2.2 (hp.1 C.mean (List.mem_map_of_mem (.head _))).le).1⟩)
        (fun hr ↦ ⟨D, .tail A (.tail C hr), le_rfl⟩)⟩
  | _, _, hbn, A :: C :: rest, k + 1, hch, hcal, hp => by
    rw [isPavaBlockChain_cons_iff] at hch; rw [List.map_cons, List.pairwise_cons] at hp
    obtain ⟨ih1, ih2, ih3, ih4⟩ := mergeAdjacentBlocks_spec hw _ _ hbn (C :: rest) k hch.2.2
      (fun D hD ↦ hcal D (.tail A hD)) hp.2
    refine ⟨isPavaBlockChain_cons_iff.mpr ⟨hch.1, hch.2.1, ih1⟩,
      fun B hB ↦ (List.mem_cons.mp hB).elim (· ▸ hcal A (.head _)) (ih2 B),
      List.pairwise_cons.mpr ⟨fun μ hμ ↦ let ⟨B, hB, hBμ⟩ := List.mem_map.mp hμ
        let ⟨E, hE, hEB⟩ := ih4 B hB
        hBμ ▸ lt_of_lt_of_le (hp.1 E.mean (List.mem_map_of_mem hE)) hEB, ih3⟩,
      fun D hD ↦ (List.mem_cons.mp hD).elim (⟨A, .head _, · ▸ le_rfl⟩)
        fun hr ↦ let ⟨E, hE, hED⟩ := ih4 D hr; ⟨E, .tail A hE, hED⟩⟩
private lemma monotone_pavaEvalStack_of_chain {n : ℕ} : ∀ {a : ℕ} {stk : List PavaBlock},
    IsPavaBlockChain a n stk → (stk.map PavaBlock.mean).Pairwise (· < ·) →
    ∀ {i j : Fin n}, a ≤ i.1 → i ≤ j → pavaEvalStack (m := n) stk i ≤ pavaEvalStack (m := n) stk j
  | _, [], hch, _, i, _, _, _ => by rw [isPavaBlockChain_nil_iff] at hch; omega
  | _, B :: rest, hch, hp, i, j, hai, hij => by
    rw [isPavaBlockChain_cons_iff] at hch; rw [List.map_cons, List.pairwise_cons] at hp
    simp only [pavaEvalStack_cons, hch.1]; split_ifs with hi hj hj
    · exact le_rfl
    · obtain ⟨C, hC, hjC⟩ := hch.2.2.exists_mem_finset (not_lt.mp fun h ↦ hj ⟨by omega, h⟩) j.isLt
      exact (hch.2.2.pavaEvalStack_eq_mean hC hjC ▸ hp.1 C.mean (List.mem_map_of_mem hC)).le
    · omega
    · exact monotone_pavaEvalStack_of_chain hch.2.2 hp.2 (by omega) hij
private lemma mem_eq_of_mean_eq : ∀ {stk : List PavaBlock}, (stk.map PavaBlock.mean).Pairwise
    (· < ·) → ∀ {B B' : PavaBlock}, B ∈ stk → B' ∈ stk → B'.mean = B.mean → B' = B
  | [], _, _, _, hB, _, _ => absurd hB List.not_mem_nil
  | _ :: _, hp, _, _, hB, hB', hm => by
    rw [List.map_cons, List.pairwise_cons] at hp
    (rcases List.mem_cons.mp hB with rfl | h1 <;> rcases List.mem_cons.mp hB' with rfl | h2) <;>
      [rfl; exact absurd hm (hp.1 _ (List.mem_map_of_mem h2)).ne'; exact absurd hm.symm
        (hp.1 _ (List.mem_map_of_mem h1)).ne'; exact mem_eq_of_mean_eq hp.2 h1 h2 hm]
private lemma isAutoCalibrated_pavaEvalStack_of_chain {n : ℕ} {w y : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) {stk : List PavaBlock} (hchain : IsPavaBlockChain 0 n stk)
    (hcal : ∀ B ∈ stk, B.mean = weightedMean w y (B.finset n))
    (hpair : (stk.map PavaBlock.mean).Pairwise (· < ·)) :
    Statistics.IsAutoCalibrated (weightedEmpiricalMeasure w) id y
      (pavaEvalStack (m := n) stk) := by
  refine isAutoCalibrated_of_fiber_finset hw y _ fun c ⟨j₀, hj₀⟩ ↦ ?_
  obtain ⟨B, hB, hj₀B⟩ := hchain.exists_mem_finset (Nat.zero_le j₀.1) j₀.isLt
  have hBc := (hchain.pavaEvalStack_eq_mean hB hj₀B).symm.trans hj₀
  refine ⟨B.finset n, Set.ext fun j ↦ ?_, (hcal B hB).symm.trans hBc⟩
  exact ⟨fun hj ↦ let ⟨B', hB', hjB'⟩ := hchain.exists_mem_finset (Nat.zero_le j.1) j.isLt
    (mem_eq_of_mean_eq hpair hB hB' ((hchain.pavaEvalStack_eq_mean hB' hjB').symm.trans
      (hj.trans hBc.symm))) ▸ hjB', fun hj ↦ (hchain.pavaEvalStack_eq_mean hB hj).trans hBc⟩
private lemma mergeAdjacentBlocks_length_aux : ∀ (stk : List PavaBlock) (k : ℕ),
    k + 1 < stk.length → (mergeAdjacentBlocks stk k).length + 1 = stk.length
  | [], _, hk | [_], _, hk => by simp at hk
  | _ :: _ :: _, 0, _ => by simp
  | _ :: B :: rest, k + 1, hk => by
    have ih := mergeAdjacentBlocks_length_aux (B :: rest) k (by simp at hk ⊢; omega)
    rw [mergeAdjacentBlocks_cons_succ, List.length_cons, ih]; rfl

/-- Manual merge of adjacent blocks decreases the block count by one. -/
theorem mergeAdjacentBlocks_length {n : ℕ} (w y : Fin n → ℝ) {k : ℕ}
    (hk : k + 1 < complexityNumber w y) :
    (mergeAdjacentBlocks (isotoneStandardPavaStack w y) k).length + 1 = complexityNumber w y := by
  rw [complexityNumber_def] at hk ⊢; exact mergeAdjacentBlocks_length_aux _ k hk

/-- Adjacent-block merging preserves chain, calibration, monotonicity, and global balance. -/
theorem mergeAdjacentBlocks_preserves_properties {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) (k : ℕ) :
    let stk' := mergeAdjacentBlocks (isotoneStandardPavaStack w y) k
    IsPavaBlockChain 0 n stk' ∧ (∀ B ∈ stk', B.weight = setWeight w (B.finset n) ∧
        B.mean = weightedMean w y (B.finset n)) ∧ (stk'.map PavaBlock.mean).Pairwise (· < ·) ∧
      Monotone (pavaEvalStack (m := n) stk') ∧ Statistics.IsAutoCalibrated
      (weightedEmpiricalMeasure w) id y (pavaEvalStack (m := n) stk') ∧
      ∑ i, w i * pavaEvalStack (m := n) stk' i = ∑ i, w i * y i := by
  obtain ⟨hchain', hcal', hpair', _⟩ := mergeAdjacentBlocks_spec hw 0 n le_rfl
    (isotoneStandardPavaStack w y) k (isPavaBlockChain_isotoneStandardPavaStack w y) (fun B hB ↦
      let hds := isDualSplitBlock_of_mem_isotoneStandardPavaStack hw hB
      let hbd := (isPavaBlockChain_isotoneStandardPavaStack w y).bounds_of_mem hB
      ⟨hds.2.2.1, hds.2.2.2.1, hds.2.2.1 ▸ PavaBlock.finset_eq_finInterval n B ▸
        setWeight_pos hw (finInterval_nonempty hbd.2.1 hbd.2.2)⟩)
    (pairwise_lt_isotoneStandardPavaStack_mean hw)
  have hautocal' := isAutoCalibrated_pavaEvalStack_of_chain hw hchain'
    (fun B hB ↦ (hcal' B hB).2.1) hpair'
  refine ⟨hchain', fun B hB ↦ ⟨(hcal' B hB).1, (hcal' B hB).2.1⟩, hpair',
    fun _ _ ↦ monotone_pavaEvalStack_of_chain hchain' hpair' (Nat.zero_le _), hautocal', ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  have hgb := hautocal'.globalBalance
  simp_rw [integral_weightedEmpiricalMeasure (fun j ↦ (hw j).le), div_left_inj₀
    (Finset.sum_pos (fun j _ ↦ hw j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩).ne'] at hgb; exact hgb

/-- Merging the last two blocks drops block count by 1 while preserving all key properties. -/
theorem mergeLastTwoBlocks_preserves_properties {n : ℕ} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    (y : Fin n → ℝ) (hK : 1 < complexityNumber w y) :
    let k := complexityNumber w y - 2
    let stk' := mergeAdjacentBlocks (isotoneStandardPavaStack w y) k
    stk'.length + 1 = complexityNumber w y ∧ (stk'.map PavaBlock.mean).Pairwise (· < ·) ∧
      Monotone (pavaEvalStack (m := n) stk') ∧ Statistics.IsAutoCalibrated
      (weightedEmpiricalMeasure w) id y (pavaEvalStack (m := n) stk') ∧
      ∑ i, w i * pavaEvalStack (m := n) stk' i = ∑ i, w i * y i :=
  let ⟨_, _, hpair, hmono, hautocal, hbal⟩ := mergeAdjacentBlocks_preserves_properties hw y _
  ⟨mergeAdjacentBlocks_length w y (by omega), hpair, hmono, hautocal, hbal⟩

/-! ### Covariate-space partition and predictive midpoint interpolation -/

/-- The covariate-space cells `covariatePartition w x π y k` cover `χ` for `0 < n`, `w > 0`. -/
theorem covariatePartition_iUnion {n : ℕ} {χ : Type*} (hn : 0 < n) {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (x : Fin n → χ) (π : χ → ℝ) (y : Fin n → ℝ) :
    (⋃ k, covariatePartition w x π y k) = Set.univ := iUnion_covariatePartition hn hw x π y

/-- Distinct covariate-space cells `covariatePartition w x π y k₁` and `k₂` are disjoint. -/
theorem covariatePartition_pairwiseDisjoint {n : ℕ} {χ : Type*} {w : Fin n → ℝ}
    (hw : ∀ j, 0 < w j) (x : Fin n → χ) (π : χ → ℝ) (y : Fin n → ℝ) :
    Pairwise (Disjoint on covariatePartition w x π y) :=
  pairwise_disjoint_covariatePartition hw x π y

/-- Every cell `covariatePartition w x π y k` is nonempty if `StrictMono (π ∘ x)` and `w > 0`. -/
theorem covariatePartition_nonempty {n : ℕ} {χ : Type*} {w : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    {x : Fin n → χ} {π : χ → ℝ} (hs : StrictMono (π ∘ x)) (y : Fin n → ℝ)
    (k : Fin (complexityNumber w y)) : (covariatePartition w x π y k).Nonempty :=
  let ⟨j, hj⟩ := blockFinset_nonempty w y k
  ⟨x j, sample_mem_covariatePartition_of_mem_blockFinset hw hs y hj⟩

private noncomputable def isotonicMidpointIndex {n : ℕ} {χ : Type*} (x : Fin n → χ)
    (π : χ → ℝ) (ξ : χ) (hn : 0 < n) : Fin (n + 1) :=
  (@Finset.filter (Fin (n + 1)) (fun m ↦ m.1 = 0 ∨ π (x ⟨m.1 - 1, by omega⟩) < π ξ)
    (Classical.decPred _) Finset.univ).max' ⟨0, by simp⟩
private noncomputable def isotonicMidpointEval {n : ℕ} (mu : Fin n → ℝ) (hn : 0 < n)
    (m : Fin (n + 1)) : ℝ := (mu ⟨m.1 - 1, by omega⟩ + mu ⟨min m.1 (n - 1), by omega⟩) / 2

/-- Clamped piecewise-constant midpoint interpolation of `isotoneLSE id w y` along `π`. -/
@[nolint defsWithUnderscore]
noncomputable def isotonicMidpointPrediction {n : ℕ} {χ : Type*} (w : Fin n → ℝ) (x : Fin n → χ)
    (π : χ → ℝ) (y : Fin n → ℝ) (ξ : χ) : ℝ :=
  @dite ℝ (0 < n) (Classical.propDecidable _) (fun hn ↦ isotonicMidpointEval (isotoneLSE id w y)
    hn (isotonicMidpointIndex x π ξ hn)) (fun _ ↦ 0)

private lemma isotonicMidpointIndex_eq_iff {n : ℕ} {χ : Type*} (x : Fin n → χ) (π : χ → ℝ)
    (ξ : χ) (hn : 0 < n) (k : Fin (n + 1)) : isotonicMidpointIndex x π ξ hn = k ↔
      (k.1 = 0 ∨ π (x ⟨k.1 - 1, by omega⟩) < π ξ) ∧
        ∀ m : Fin (n + 1), k < m → ¬ (0 < m.1 ∧ π (x ⟨m.1 - 1, by omega⟩) < π ξ) := by
  let S := @Finset.filter (Fin (n + 1)) (fun m ↦ m.1 = 0 ∨ π (x ⟨m.1 - 1, by omega⟩) < π ξ)
    (Classical.decPred _) Finset.univ
  have hne : S.Nonempty := ⟨0, by simp [S]⟩
  rw [show isotonicMidpointIndex x π ξ hn = S.max' hne from rfl, Finset.max'_eq_iff]
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨hk, hmax⟩ ↦ ⟨hk, fun m hkm ⟨_, hm⟩ ↦ (not_le_of_gt hkm) (hmax m (.inr hm))⟩,
    fun ⟨hk, hno⟩ ↦ ⟨hk, fun m hm ↦ by_contra fun hkm ↦
      hm.elim (fun h0 ↦ by omega) (fun hπ ↦ hno m (lt_of_not_ge hkm) ⟨by omega, hπ⟩)⟩⟩

/-- Below `π (x 0)`, predictive midpoint interpolation clamps to `isotoneLSE id w y 0`. -/
theorem isotonicMidpointPrediction_of_le_zero {n : ℕ} {χ : Type*} (hn : 0 < n) (w : Fin n → ℝ)
    {x : Fin n → χ} {π : χ → ℝ} (hmono : Monotone (π ∘ x)) (y : Fin n → ℝ) {ξ : χ}
    (hξ : π ξ ≤ π (x ⟨0, hn⟩)) :
    isotonicMidpointPrediction w x π y ξ = isotoneLSE (id : Fin n → Fin n) w y ⟨0, hn⟩ := by
  rw [isotonicMidpointPrediction, dite_eq_left hn, (isotonicMidpointIndex_eq_iff x π ξ hn 0).mpr
    ⟨.inl rfl, fun m _ ⟨_, hm⟩ ↦ absurd hm (not_lt_of_ge (hξ.trans (hmono (Fin.mk_le_mk.mpr
      (Nat.zero_le _)))))⟩, isotonicMidpointEval]; simp

/-- On `π (x i) < π ξ ≤ π (x (i + 1))`, midpoint prediction is `(μ̂ i + μ̂ (i + 1)) / 2`. -/
theorem isotonicMidpointPrediction_of_mem_Ioc {n : ℕ} {χ : Type*} (hn : 0 < n) (w : Fin n → ℝ)
    {x : Fin n → χ} {π : χ → ℝ} (hmono : Monotone (π ∘ x)) (y : Fin n → ℝ) (i : Fin (n - 1))
    {ξ : χ} (hlo : π (x ⟨i.1, by omega⟩) < π ξ) (hhi : π ξ ≤ π (x ⟨i.1 + 1, by omega⟩)) :
    isotonicMidpointPrediction w x π y ξ = (isotoneLSE (id : Fin n → Fin n) w y ⟨i.1, by omega⟩
      + isotoneLSE (id : Fin n → Fin n) w y ⟨i.1 + 1, by omega⟩) / 2 := by
  rw [isotonicMidpointPrediction, dite_eq_left hn, (isotonicMidpointIndex_eq_iff x π ξ hn
    ⟨i.1 + 1, by omega⟩).mpr ⟨.inr (by simpa using hlo), fun m hm ⟨_, hπ⟩ ↦ absurd hπ
      (not_lt_of_ge (hhi.trans (hmono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt hm)))))⟩,
    isotonicMidpointEval]
  simp only [Nat.add_sub_cancel, Nat.min_eq_left (by omega : i.1 + 1 ≤ n - 1)]

/-- Above `π (x (n - 1))`, midpoint prediction clamps to `isotoneLSE id w y (n - 1)`. -/
theorem isotonicMidpointPrediction_of_last_lt {n : ℕ} {χ : Type*} (hn : 0 < n) (w : Fin n → ℝ)
    (x : Fin n → χ) (π : χ → ℝ) (y : Fin n → ℝ) {ξ : χ}
    (hξ : π (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) < π ξ) :
    isotonicMidpointPrediction w x π y ξ =
      isotoneLSE (id : Fin n → Fin n) w y ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  rw [isotonicMidpointPrediction, dite_eq_left hn, (isotonicMidpointIndex_eq_iff x π ξ hn
    (Fin.last n)).mpr ⟨.inr (by simpa using hξ), fun m hm _ ↦ absurd hm (not_lt_of_ge
    (Fin.le_last m))⟩, isotonicMidpointEval]
  simp only [Fin.val_last, min_eq_right (Nat.sub_le n 1)]; ring

/-- Predictive midpoint interpolation is monotone with respect to `π`. -/
theorem isotonicMidpointPrediction_mono_of_le {n : ℕ} {χ : Type*} (w : Fin n → ℝ)
    (x : Fin n → χ) (π : χ → ℝ) (y : Fin n → ℝ) {ξ₁ ξ₂ : χ} (hξ : π ξ₁ ≤ π ξ₂) :
    isotonicMidpointPrediction w x π y ξ₁ ≤ isotonicMidpointPrediction w x π y ξ₂ := by
  by_cases hn : 0 < n
  · simp only [isotonicMidpointPrediction, dite_eq_left hn, isotonicMidpointEval]
    have hidx : (isotonicMidpointIndex x π ξ₁ hn).1 ≤ (isotonicMidpointIndex x π ξ₂ hn).1 :=
      Fin.le_def.mp (Finset.max'_le _ _ _ fun m hm ↦ Finset.le_max' _ _ (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        exact hm.imp id fun h ↦ lt_of_lt_of_le h hξ))
    have hμ : Monotone (isotoneLSE (id : Fin n → Fin n) w y) :=
      mem_isotoneCone_iff_monotone.mp (isotoneLSE_mem_isotoneCone _ w y)
    exact div_le_div_of_nonneg_right (add_le_add (hμ (Fin.mk_le_mk.mpr (by omega)))
      (hμ (Fin.mk_le_mk.mpr (by omega)))) (by norm_num)
  · simp only [isotonicMidpointPrediction, dite_eq_right hn, le_refl]

end Papers.arxiv_2301_02692
