module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, Emilie Chouzenoux,
   Giorgia Franchini, Salla Latva-Aijo, Dominik Narnhofer, Jean-Christophe Pesquet, Sebastian J.
   Scott, Mahsa Yousefi, "Majorization-Minimization for sparse SVMs", arXiv:2308.16858 (v1),
   https://arxiv.org/abs/2308.16858. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Binary Classifier and SVM Loss Functions

This module formalizes the linear binary classifier, zero-one misclassification indicator, hinge
loss convex majorant, slack-variable epigraph characterization, and squared hinge loss smoothness
from Section 2.1 of Benfenati et al., *Majorization-Minimization for sparse SVMs*
(`arXiv:2308.16858v1`).

## Main declarations

- **Binary classifier & misclassification loss**: `binarySign`, `linearClassifier`,
  `linearClassifier_mem_neg_one_one`, `misclassRho`, `sampleMisclassLoss`,
  `sampleMisclassLoss_eq_misclassRho`, `sampleMisclassLoss_ne_misclassRho_at_zero`.
- **Hinge loss, convex majorants & slack characterization**: `hingeLoss`,
  `misclassRho_le_hingeLoss`, `convexOn_hingeLoss`, `exists_convex_majorant_lt_hingeLoss`,
  `eq_hingeLoss_of_convexOn_of_misclassRho_le`, `slackLoss`, `slackLoss_eq_hingeLoss`,
  `remark1_slack_ne_sampleMisclassLoss`.
- **Squared hinge loss & smoothness**: `sqHingeLoss`, `sqHingeLoss_nonneg`, `convexOn_sqHingeLoss`,
  `hasDerivAt_sqHingeLoss`, `lipschitzWith_deriv_sqHingeLoss`, `contDiff_sqHingeLoss`,
  `source_sqHingeLoss_ne_sqHingeLoss`.

## Source correspondence

- Section 2.1, Eq. (1): `binarySign`, `linearClassifier`.
- Section 2.1, Eqs. (2)–(3): `misclassRho`, `sampleMisclassLoss`,
  `sampleMisclassLoss_eq_misclassRho`, `sampleMisclassLoss_ne_misclassRho_at_zero`.
- Section 2.1, Eq. (4) & Remark 1: `hingeLoss`, `convexOn_hingeLoss`,
  `eq_hingeLoss_of_convexOn_of_misclassRho_le`, `slackLoss`, `slackLoss_eq_hingeLoss`,
  `remark1_slack_ne_sampleMisclassLoss`.
- Section 2.1, Eq. (5): `sqHingeLoss`, `convexOn_sqHingeLoss`, `hasDerivAt_sqHingeLoss`,
  `lipschitzWith_deriv_sqHingeLoss`, `contDiff_sqHingeLoss`, `source_sqHingeLoss_ne_sqHingeLoss`.

## Mathematical notes

- Section 2.1, Eq. (2): On the decision boundary `⟪w, x⟫_ℝ + β = 0` with `y = -1`,
  `(1 - y * M(x)) / 2` disagrees with `ρ(y * (⟪w, x⟫_ℝ + β))` for every binary sign convention
  `ℝ → {-1, 1}` (`sampleMisclassLoss_ne_misclassRho_at_zero`); off the boundary they agree
  (`sampleMisclassLoss_eq_misclassRho`).
- Section 2.1, Remark 1: The nonnegatively constrained slack minimization evaluates to `hingeLoss`
  rather than `sampleMisclassLoss` (`slackLoss_eq_hingeLoss`,
  `remark1_slack_ne_sampleMisclassLoss`).
- Section 2.1, Eq. (5): `max ((1 - v) ^ 2) 0 = (1 - v) ^ 2` everywhere on `ℝ`; the squared hinge
  loss used throughout the paper is `(max (1 - v) 0) ^ 2` (`source_sqHingeLoss_ne_sqHingeLoss`).
-/

public section

open Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2308_16858

/-! ### Binary Sign and Linear Classifier -/

section LinearClassifier

/-- Binary sign function returning `1` on `[0, +∞)` and `-1` on `(-∞, 0)`. -/
noncomputable def binarySign (v : ℝ) : ℝ := if 0 ≤ v then 1 else -1

/-- Definitional unfolding of `binarySign`. -/
theorem binarySign_def (v : ℝ) : binarySign v = if 0 ≤ v then 1 else -1 := by rfl

/-- `binarySign v` equals `1` when `0 ≤ v`. -/
theorem binarySign_of_nonneg {v : ℝ} (hv : 0 ≤ v) : binarySign v = 1 := by
  simp [binarySign_def, hv]

/-- `binarySign v` equals `-1` when `v < 0`. -/
theorem binarySign_of_neg {v : ℝ} (hv : v < 0) : binarySign v = -1 := by
  simp [binarySign_def, not_le.mpr hv]

@[simp, grind =] theorem binarySign_zero : binarySign 0 = 1 := binarySign_of_nonneg le_rfl
@[simp, grind =] theorem binarySign_one : binarySign 1 = 1 := binarySign_of_nonneg zero_le_one
@[simp, grind =] theorem binarySign_neg_one : binarySign (-1) = -1 :=
  binarySign_of_neg (by norm_num)

/-- Every value of `binarySign` lies in `{-1, 1}`. -/
theorem binarySign_mem_neg_one_one (v : ℝ) : binarySign v ∈ ({-1, 1} : Set ℝ) := by
  by_cases hv : 0 ≤ v
  · simp [binarySign_of_nonneg hv]
  · simp [binarySign_of_neg (not_le.mp hv)]

@[simp, grind =] theorem binarySign_sq (v : ℝ) : (binarySign v) ^ 2 = 1 := by
  rcases binarySign_mem_neg_one_one v with h | h <;> simp_all

@[simp, grind =] theorem binarySign_mul_self (v : ℝ) : binarySign v * binarySign v = 1 := by
  simpa [sq] using binarySign_sq v

@[simp, grind =] theorem abs_binarySign (v : ℝ) : |binarySign v| = 1 := by
  rcases binarySign_mem_neg_one_one v with h | h <;> simp_all

/-- `binarySign v` is everywhere nonzero. -/
theorem binarySign_ne_zero (v : ℝ) : binarySign v ≠ 0 := by
  rcases binarySign_mem_neg_one_one v with h | h <;> simp_all

/-- Characterization of `binarySign v = 1`. -/
theorem binarySign_eq_one_iff (v : ℝ) : binarySign v = 1 ↔ 0 ≤ v := by
  by_cases hv : 0 ≤ v
  · simp [binarySign_of_nonneg hv, hv]
  · simp [binarySign_of_neg (not_le.mp hv), hv]; norm_num

/-- Characterization of `binarySign v = -1`. -/
theorem binarySign_eq_neg_one_iff (v : ℝ) : binarySign v = -1 ↔ v < 0 := by
  by_cases hv : 0 ≤ v
  · simp [binarySign_of_nonneg hv, not_lt.mpr hv]; norm_num
  · have hlt : v < 0 := not_le.mp hv; simp [binarySign_of_neg hlt, hlt]

/-- On nonzero inputs, `binarySign` is odd. -/
theorem binarySign_neg_of_ne_zero {v : ℝ} (hv : v ≠ 0) : binarySign (-v) = -binarySign v := by
  rcases lt_trichotomy v 0 with hlt | rfl | hgt
  · rw [binarySign_of_neg hlt, binarySign_of_nonneg (neg_pos.mpr hlt).le, neg_neg]
  · exact absurd rfl hv
  · rw [binarySign_of_nonneg hgt.le, binarySign_of_neg (neg_lt_zero.mpr hgt)]

/-- Scaling by a label `y ∈ {-1, 1}` commutes with `binarySign` off the hyperplane `v = 0`. -/
theorem mul_binarySign_eq_of_mem_neg_one_one {y v : ℝ}
    (hy : y ∈ ({-1, 1} : Set ℝ)) (hv : v ≠ 0) :
    y * binarySign v = binarySign (y * v) := by
  rcases hy with rfl | h1
  · simp [binarySign_neg_of_ne_zero hv]
  · rw [Set.mem_singleton_iff] at h1; subst h1; simp

/-- Linear binary classifier `x ↦ binarySign (⟪w, x⟫_ℝ + β)` parameterized by weight vector
`w : EuclideanSpace ℝ (Fin N)` and bias `β : ℝ`. -/
noncomputable def linearClassifier {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  binarySign (⟪w, x⟫_ℝ + β)

/-- Definitional unfolding of `linearClassifier`. -/
theorem linearClassifier_def {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    linearClassifier w β x = binarySign (⟪w, x⟫_ℝ + β) := by rfl

/-- Every prediction of `linearClassifier` lies in `{-1, 1}`. -/
theorem linearClassifier_mem_neg_one_one {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    linearClassifier w β x ∈ ({-1, 1} : Set ℝ) :=
  binarySign_mem_neg_one_one _

@[simp, grind =] theorem linearClassifier_sq {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : (linearClassifier w β x) ^ 2 = 1 :=
  binarySign_sq _

/-- `linearClassifier w β x = 1` iff `0 ≤ ⟪w, x⟫_ℝ + β`. -/
theorem linearClassifier_eq_one_iff {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    linearClassifier w β x = 1 ↔ 0 ≤ ⟪w, x⟫_ℝ + β :=
  binarySign_eq_one_iff _

/-- `linearClassifier w β x = -1` iff `⟪w, x⟫_ℝ + β < 0`. -/
theorem linearClassifier_eq_neg_one_iff {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    linearClassifier w β x = -1 ↔ ⟪w, x⟫_ℝ + β < 0 :=
  binarySign_eq_neg_one_iff _

end LinearClassifier

/-! ### Misclassification Count, Hinge Loss, and Slack Formulation -/

section Losses

/-- Zero-one misclassification indicator `ρ(v) = (1 - binarySign v) / 2` in terms of the signed
margin `v`. -/
noncomputable def misclassRho (v : ℝ) : ℝ := (1 - binarySign v) / 2

/-- Definitional unfolding of `misclassRho`. -/
theorem misclassRho_def (v : ℝ) : misclassRho v = (1 - binarySign v) / 2 := by rfl

/-- `misclassRho v` vanishes when `0 ≤ v`. -/
theorem misclassRho_of_nonneg {v : ℝ} (hv : 0 ≤ v) : misclassRho v = 0 := by
  rw [misclassRho_def, binarySign_of_nonneg hv]; norm_num

/-- `misclassRho v` equals `1` when `v < 0`. -/
theorem misclassRho_of_neg {v : ℝ} (hv : v < 0) : misclassRho v = 1 := by
  rw [misclassRho_def, binarySign_of_neg hv]; norm_num

@[simp, grind =] theorem misclassRho_zero : misclassRho 0 = 0 := misclassRho_of_nonneg le_rfl

/-- `misclassRho` is everywhere nonnegative. -/
theorem misclassRho_nonneg (v : ℝ) : 0 ≤ misclassRho v := by
  by_cases hv : 0 ≤ v
  · simp [misclassRho_of_nonneg hv]
  · simp [misclassRho_of_neg (not_le.mp hv)]

/-- `misclassRho` is everywhere bounded above by `1`. -/
theorem misclassRho_le_one (v : ℝ) : misclassRho v ≤ 1 := by
  by_cases hv : 0 ≤ v
  · simp [misclassRho_of_nonneg hv]
  · simp [misclassRho_of_neg (not_le.mp hv)]

/-- Every value of `misclassRho` lies in `{0, 1}`. -/
theorem misclassRho_mem_zero_one (v : ℝ) : misclassRho v ∈ ({0, 1} : Set ℝ) := by
  by_cases hv : 0 ≤ v
  · simp [misclassRho_of_nonneg hv]
  · simp [misclassRho_of_neg (not_le.mp hv)]

/-- Sample misclassification loss `(1 - y * linearClassifier w β x) / 2` on sample `(x, y)`. -/
noncomputable def sampleMisclassLoss {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : ℝ) : ℝ :=
  (1 - y * linearClassifier w β x) / 2

/-- Definitional unfolding of `sampleMisclassLoss`. -/
theorem sampleMisclassLoss_def {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (y : ℝ) :
    sampleMisclassLoss w β x y = (1 - y * linearClassifier w β x) / 2 := by rfl

/-- Off the decision hyperplane `⟪w, x⟫_ℝ + β = 0`, for labels `y ∈ {-1, 1}`, the sample
misclassification loss equals `misclassRho (y * (⟪w, x⟫_ℝ + β))`. -/
theorem sampleMisclassLoss_eq_misclassRho {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) {y : ℝ} (hy : y ∈ ({-1, 1} : Set ℝ))
    (hne : ⟪w, x⟫_ℝ + β ≠ 0) :
    sampleMisclassLoss w β x y = misclassRho (y * (⟪w, x⟫_ℝ + β)) := by
  rw [sampleMisclassLoss_def, linearClassifier_def, mul_binarySign_eq_of_mem_neg_one_one hy hne,
    misclassRho_def]

/-- Counterexample on the decision boundary `⟪w, x⟫_ℝ + β = 0` with `y = -1`: for *every* binary
sign map `s : ℝ → ℝ` taking values in `{-1, 1}`, `(1 - (-1) * s 0) / 2` disagrees with
`(1 - s ((-1) * 0)) / 2`, and in particular `sampleMisclassLoss 0 0 0 (-1) ≠ misclassRho 0`. -/
theorem sampleMisclassLoss_ne_misclassRho_at_zero :
    (∀ s : ℝ → ℝ, (∀ v, s v ∈ ({-1, 1} : Set ℝ)) →
      (1 - (-1 : ℝ) * s 0) / 2 ≠ (1 - s ((-1 : ℝ) * 0)) / 2) ∧
    sampleMisclassLoss (0 : EuclideanSpace ℝ (Fin 1)) 0 0 (-1) ≠
      misclassRho ((-1 : ℝ) * (⟪(0 : EuclideanSpace ℝ (Fin 1)), 0⟫_ℝ + 0)) := by
  refine ⟨fun s hs ↦ ?_, ?_⟩
  · rw [mul_zero]
    rcases hs 0 with h | h
    · rw [h]; norm_num
    · rw [Set.mem_singleton_iff.mp h]; norm_num
  · simp [sampleMisclassLoss_def, linearClassifier_def]

/-- For labels `y ∈ {-1, 1}`, `sampleMisclassLoss` takes values in `{0, 1}`. -/
theorem sampleMisclassLoss_mem_zero_one {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) {y : ℝ} (hy : y ∈ ({-1, 1} : Set ℝ)) :
    sampleMisclassLoss w β x y ∈ ({0, 1} : Set ℝ) := by
  rw [sampleMisclassLoss_def]
  rcases hy with rfl | h1
  · rcases binarySign_mem_neg_one_one (⟪w, x⟫_ℝ + β) with h | h <;>
      simp_all [linearClassifier_def]
  · rw [Set.mem_singleton_iff] at h1; subst h1
    rcases binarySign_mem_neg_one_one (⟪w, x⟫_ℝ + β) with h | h <;>
      simp_all [linearClassifier_def]

/-- Hinge loss function `v ↦ max (1 - v) 0`. -/
def hingeLoss (v : ℝ) : ℝ := max (1 - v) 0

/-- Definitional unfolding of `hingeLoss`. -/
theorem hingeLoss_def (v : ℝ) : hingeLoss v = max (1 - v) 0 := by rfl

/-- `hingeLoss` is everywhere nonnegative. -/
theorem hingeLoss_nonneg (v : ℝ) : 0 ≤ hingeLoss v := le_max_right _ _

/-- For `v ≤ 1`, `hingeLoss v = 1 - v`. -/
theorem hingeLoss_of_le_one {v : ℝ} (hv : v ≤ 1) : hingeLoss v = 1 - v :=
  max_eq_left (sub_nonneg.mpr hv)

/-- For `1 ≤ v`, `hingeLoss v = 0`. -/
theorem hingeLoss_of_one_le {v : ℝ} (hv : 1 ≤ v) : hingeLoss v = 0 :=
  max_eq_right (sub_nonpos.mpr hv)

@[simp, grind =] theorem hingeLoss_one : hingeLoss 1 = 0 := hingeLoss_of_one_le le_rfl
@[simp, grind =] theorem hingeLoss_zero : hingeLoss 0 = 1 := by simp [hingeLoss_def]

/-- Linear lower bound `1 - v ≤ hingeLoss v`. -/
theorem sub_le_hingeLoss (v : ℝ) : 1 - v ≤ hingeLoss v := le_max_left _ _

/-- `hingeLoss v = 0` iff `1 ≤ v`. -/
theorem hingeLoss_eq_zero_iff (v : ℝ) : hingeLoss v = 0 ↔ 1 ≤ v := by
  rw [hingeLoss_def, max_eq_right_iff, sub_nonpos]

/-- The hinge loss upper-bounds the misclassification indicator `misclassRho` everywhere on `ℝ`. -/
theorem misclassRho_le_hingeLoss : ∀ v : ℝ, misclassRho v ≤ hingeLoss v := by
  intro v
  by_cases hv : 0 ≤ v
  · rw [misclassRho_of_nonneg hv]; exact hingeLoss_nonneg v
  · have hlt : v < 0 := not_le.mp hv
    rw [misclassRho_of_neg hlt, hingeLoss_of_le_one (by linarith)]; linarith

/-- For any label `y ∈ {-1, 1}`, `sampleMisclassLoss` is bounded above by the hinge loss of the
signed margin `y * (⟪w, x⟫_ℝ + β)`, including on the hyperplane `⟪w, x⟫_ℝ + β = 0`. -/
theorem sampleMisclassLoss_le_hingeLoss {N : ℕ} (w : EuclideanSpace ℝ (Fin N)) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) {y : ℝ} (hy : y ∈ ({-1, 1} : Set ℝ)) :
    sampleMisclassLoss w β x y ≤ hingeLoss (y * (⟪w, x⟫_ℝ + β)) := by
  by_cases hne : ⟪w, x⟫_ℝ + β = 0
  · rcases sampleMisclassLoss_mem_zero_one w β x hy with h0 | h1
    · rw [h0]; exact hingeLoss_nonneg _
    · rw [Set.mem_singleton_iff] at h1; rw [h1, hne, mul_zero, hingeLoss_zero]
  · rw [sampleMisclassLoss_eq_misclassRho w β x hy hne]; exact misclassRho_le_hingeLoss _

/-- The hinge loss is convex on `ℝ`. -/
theorem convexOn_hingeLoss : ConvexOn ℝ Set.univ hingeLoss :=
  ((convexOn_const (1 : ℝ) convex_univ).sub (concaveOn_id convex_univ)).sup
    (convexOn_const (0 : ℝ) convex_univ)

/-- For any `a : ℝ`, the scaled hinge function `v ↦ max (1 - a * v) 0` is convex on `ℝ`. -/
theorem convexOn_scaledHinge (a : ℝ) :
    ConvexOn ℝ Set.univ (fun v : ℝ ↦ max (1 - a * v) 0) := by
  have hlin : ConcaveOn ℝ Set.univ (fun v : ℝ ↦ a * v) :=
    ⟨convex_univ, fun x _ y _ s t _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  exact ((convexOn_const (1 : ℝ) convex_univ).sub hlin).sup (convexOn_const (0 : ℝ) convex_univ)

/-- For any `a ≥ 0`, `v ↦ max (1 - a * v) 0` upper-bounds `misclassRho` everywhere on `ℝ`. -/
theorem misclassRho_le_scaledHinge {a : ℝ} (ha : 0 ≤ a) (v : ℝ) :
    misclassRho v ≤ max (1 - a * v) 0 := by
  by_cases hv : 0 ≤ v
  · rw [misclassRho_of_nonneg hv]; exact le_max_right _ _
  · have hlt : v < 0 := not_le.mp hv
    rw [misclassRho_of_neg hlt]
    exact le_trans (by linarith [mul_nonpos_of_nonneg_of_nonpos ha hlt.le]) (le_max_left _ _)

/-- For `a > 1`, `v ↦ max (1 - a * v) 0` is a convex upper bound of `misclassRho` on `ℝ` that lies
strictly below `hingeLoss` on `(0, 1)`. -/
theorem exists_convex_majorant_lt_hingeLoss :
    ∃ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ ∧ (∀ v, misclassRho v ≤ φ v) ∧
      (∀ v ∈ Set.Ioo (0 : ℝ) 1, φ v < hingeLoss v) := by
  refine ⟨fun v ↦ max (1 - 2 * v) 0, convexOn_scaledHinge 2,
    misclassRho_le_scaledHinge (by norm_num), fun v ⟨hv0, hv1⟩ ↦ ?_⟩
  rw [hingeLoss_of_le_one hv1.le, max_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- `hingeLoss` is a minimal convex upper bound of `misclassRho` on `ℝ`: any convex function
`φ` satisfying `misclassRho ≤ φ ≤ hingeLoss` everywhere coincides with `hingeLoss`. -/
theorem eq_hingeLoss_of_convexOn_of_misclassRho_le {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hmaj : ∀ v : ℝ, misclassRho v ≤ φ v)
    (hle : ∀ v : ℝ, φ v ≤ hingeLoss v) :
    φ = hingeLoss := by
  have h1 : φ 1 = 0 := le_antisymm (by simpa using hle 1)
    (by simpa [misclassRho_of_nonneg zero_le_one] using hmaj 1)
  have h0 : φ 0 = 1 := by
    refine le_antisymm (by simpa using hle 0) ?_
    by_contra hlt; push Not at hlt
    have h2 : φ (-1) ≤ 2 := by
      have := hle (-1); rw [hingeLoss_of_le_one (by norm_num)] at this; linarith
    have hden_pos : 0 < 2 - φ 0 := by linarith
    set ε : ℝ := min (1 / 2) ((1 - φ 0) / (2 * (2 - φ 0)))
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hε_bound : ε ≤ (1 - φ 0) / (2 * (2 - φ 0)) := min_le_right _ _
    have hneg_maj : 1 ≤ φ (-ε) := by
      simpa [misclassRho_of_neg (neg_lt_zero.mpr hε_pos)] using hmaj (-ε)
    have hcomb : (1 - ε) • (0 : ℝ) + ε • (-1 : ℝ) = -ε := by simp only [smul_eq_mul]; ring
    have hc := @hconv.2 (0 : ℝ) trivial (-1 : ℝ) trivial (1 - ε) ε
      (by linarith [min_le_left (1 / 2) ((1 - φ 0) / (2 * (2 - φ 0)))]) hε_pos.le (by ring)
    rw [hcomb] at hc; simp only [smul_eq_mul] at hc
    have hprod : ε * (2 - φ 0) ≤ (1 - φ 0) / 2 := by
      rw [le_div_iff₀ (by positivity)] at hε_bound; linarith
    have hε2 : ε * φ (-1) ≤ 2 * ε := by nlinarith
    linarith
  ext v; refine le_antisymm (hle v) ?_
  rcases lt_trichotomy v 0 with hv_neg | rfl | hv_pos
  · rw [hingeLoss_of_le_one (by linarith)]
    by_contra hlt; push Not at hlt
    have h1v_pos : 0 < 1 - v := by linarith
    have hφv_pos : 0 < φ v := by
      have := hmaj v; rw [misclassRho_of_neg hv_neg] at this; linarith
    set ε : ℝ := min ((-v) / 2) ((1 - v - φ v) / (2 * φ v))
    have hε_pos : 0 < ε := lt_min (by linarith) (div_pos (by linarith) (by positivity))
    have hε_lt_negv : ε < -v := by
      linarith [min_le_left ((-v) / 2) ((1 - v - φ v) / (2 * φ v))]
    have hε_bound : ε ≤ (1 - v - φ v) / (2 * φ v) := min_le_right _ _
    have hneg_maj : 1 ≤ φ (-ε) := by
      simpa [misclassRho_of_neg (neg_lt_zero.mpr hε_pos)] using hmaj (-ε)
    have ha : 0 ≤ (1 + ε) / (1 - v) := div_nonneg (by linarith) h1v_pos.le
    have hb : 0 ≤ (-v - ε) / (1 - v) := div_nonneg (by linarith) h1v_pos.le
    have hab : (1 + ε) / (1 - v) + (-v - ε) / (1 - v) = 1 := by field_simp [h1v_pos.ne']; ring
    have hcomb : ((1 + ε) / (1 - v)) • v + ((-v - ε) / (1 - v)) • (1 : ℝ) = -ε := by
      simp only [smul_eq_mul]; field_simp [h1v_pos.ne']; ring
    have hc := @hconv.2 v trivial (1 : ℝ) trivial _ _ ha hb hab
    rw [hcomb, h1] at hc; simp only [smul_eq_mul, mul_zero, add_zero] at hc
    have hc' : φ (-ε) * (1 - v) ≤ (1 + ε) * φ v := by
      rwa [div_mul_eq_mul_div, le_div_iff₀ h1v_pos] at hc
    have h1v_le : 1 - v ≤ φ (-ε) * (1 - v) := by nlinarith
    have hεφ : ε * φ v ≤ (1 - v - φ v) / 2 := by
      rw [le_div_iff₀ (by positivity)] at hε_bound; linarith
    linarith
  · rw [h0, hingeLoss_zero]
  · by_cases hv1 : v < 1
    · rw [hingeLoss_of_le_one hv1.le]
      by_contra hlt; push Not at hlt
      set ε : ℝ := min (1 : ℝ) ((1 - v - φ v) / 2)
      have hε_pos : 0 < ε := lt_min zero_lt_one (by linarith)
      have hε_bound : ε ≤ (1 - v - φ v) / 2 := min_le_right _ _
      have hneg_le : φ (-ε) ≤ 1 + ε := by
        have := hle (-ε); rw [hingeLoss_of_le_one (by linarith)] at this; linarith
      have hvε_pos : 0 < v + ε := by linarith
      have ha : 0 ≤ v / (v + ε) := div_nonneg hv_pos.le hvε_pos.le
      have hb : 0 ≤ ε / (v + ε) := div_nonneg hε_pos.le hvε_pos.le
      have hab : v / (v + ε) + ε / (v + ε) = 1 := by field_simp [hvε_pos.ne']
      have hcomb : (v / (v + ε)) • (-ε) + (ε / (v + ε)) • v = 0 := by
        simp only [smul_eq_mul]; field_simp [hvε_pos.ne']; ring
      have hc := @hconv.2 (-ε) trivial v trivial _ _ ha hb hab
      rw [hcomb, h0] at hc; simp only [smul_eq_mul] at hc
      have hc1 : v + ε ≤ v * φ (-ε) + ε * φ v := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hvε_pos] at hc; linarith
      have hvφ : v * φ (-ε) ≤ v * (1 + ε) := mul_le_mul_of_nonneg_left hneg_le hv_pos.le
      have hvε_le : v * ε ≤ ε := mul_le_of_le_one_left hε_pos.le hv1.le
      nlinarith
    · rw [hingeLoss_of_one_le (not_lt.mp hv1)]
      simpa [misclassRho_of_nonneg (by linarith : 0 ≤ v)] using hmaj v

/-- Slack-variable epigraph infimum `inf {ξ : ℝ | 0 ≤ ξ ∧ v ≥ 1 - ξ}`. -/
noncomputable def slackLoss (v : ℝ) : ℝ := sInf {ξ : ℝ | 0 ≤ ξ ∧ v ≥ 1 - ξ}

/-- Definitional unfolding of `slackLoss`. -/
theorem slackLoss_def (v : ℝ) : slackLoss v = sInf {ξ : ℝ | 0 ≤ ξ ∧ v ≥ 1 - ξ} := by rfl

/-- `hingeLoss v` is the least element of the slack feasible set `{ξ : ℝ | 0 ≤ ξ ∧ v ≥ 1 - ξ}`. -/
theorem isLeast_slackSet_hingeLoss (v : ℝ) :
    IsLeast {ξ : ℝ | 0 ≤ ξ ∧ v ≥ 1 - ξ} (hingeLoss v) := by
  refine ⟨⟨hingeLoss_nonneg v, ?_⟩, fun ξ hξ ↦ ?_⟩
  · linarith [sub_le_hingeLoss v]
  · exact max_le (by linarith [hξ.2]) hξ.1

/-- For every `v : ℝ`, the slack-variable minimization `slackLoss v` equals the hinge loss
`hingeLoss v`. -/
theorem slackLoss_eq_hingeLoss : ∀ v : ℝ, slackLoss v = hingeLoss v :=
  fun v ↦ (isLeast_slackSet_hingeLoss v).csInf_eq

/-- Counterexample showing that the slack-variable infimum equals the hinge loss rather than the
sample misclassification loss: at `N = 1`, `w = 1`, `β = 0`, `x = 1/2`, `y = 1`, we have
`sampleMisclassLoss w β x y = 0` whereas `slackLoss (y * (⟪w, x⟫_ℝ + β)) = 1/2`. -/
theorem remark1_slack_ne_sampleMisclassLoss :
    ∃ (w x : EuclideanSpace ℝ (Fin 1)) (β y : ℝ),
      y ∈ ({-1, 1} : Set ℝ) ∧
      sampleMisclassLoss w β x y = 0 ∧
      slackLoss (y * (⟪w, x⟫_ℝ + β)) = 1 / 2 ∧
      slackLoss (y * (⟪w, x⟫_ℝ + β)) ≠ sampleMisclassLoss w β x y := by
  let w : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  have hinner : ⟪w, x⟫_ℝ = 1 / 2 := by simp [w, x, PiLp.inner_apply]
  have h1 : sampleMisclassLoss w 0 x 1 = 0 := by
    rw [sampleMisclassLoss_def, linearClassifier_def, hinner, add_zero,
      binarySign_of_nonneg (by norm_num)]
    norm_num
  have h2 : slackLoss (1 * (⟪w, x⟫_ℝ + 0)) = 1 / 2 := by
    rw [slackLoss_eq_hingeLoss, hinner, add_zero, one_mul, hingeLoss_of_le_one (by norm_num)]
    norm_num
  refine ⟨w, x, 0, 1, by simp, h1, h2, ?_⟩
  rw [h1, h2]; norm_num

end Losses

/-! ### Squared Hinge Loss and Smoothness -/

section SquaredHingeLoss

/-- Squared hinge loss `v ↦ (hingeLoss v) ^ 2 = (max (1 - v) 0) ^ 2`. -/
def sqHingeLoss (v : ℝ) : ℝ := (hingeLoss v) ^ 2

/-- Definitional unfolding of `sqHingeLoss`. -/
theorem sqHingeLoss_def (v : ℝ) : sqHingeLoss v = (hingeLoss v) ^ 2 := by rfl

/-- `sqHingeLoss` is everywhere nonnegative. -/
theorem sqHingeLoss_nonneg (v : ℝ) : 0 ≤ sqHingeLoss v := sq_nonneg _

/-- For `v ≤ 1`, `sqHingeLoss v = (1 - v) ^ 2`. -/
theorem sqHingeLoss_of_le_one {v : ℝ} (hv : v ≤ 1) : sqHingeLoss v = (1 - v) ^ 2 := by
  rw [sqHingeLoss_def, hingeLoss_of_le_one hv]

/-- For `1 ≤ v`, `sqHingeLoss v = 0`. -/
theorem sqHingeLoss_of_one_le {v : ℝ} (hv : 1 ≤ v) : sqHingeLoss v = 0 := by
  rw [sqHingeLoss_def, hingeLoss_of_one_le hv]; norm_num

@[simp, grind =] theorem sqHingeLoss_one : sqHingeLoss 1 = 0 := sqHingeLoss_of_one_le le_rfl
@[simp, grind =] theorem sqHingeLoss_zero : sqHingeLoss 0 = 1 := by simp [sqHingeLoss_def]

/-- `sqHingeLoss v = 0` iff `1 ≤ v`. -/
theorem sqHingeLoss_eq_zero_iff (v : ℝ) : sqHingeLoss v = 0 ↔ 1 ≤ v := by
  rw [sqHingeLoss_def, sq_eq_zero_iff, hingeLoss_eq_zero_iff]

/-- The squared hinge loss is convex on `ℝ`. -/
theorem convexOn_sqHingeLoss : ConvexOn ℝ Set.univ sqHingeLoss :=
  convexOn_hingeLoss.pow (fun v _ ↦ hingeLoss_nonneg v) 2

/-- Exact derivative of `sqHingeLoss` at every `v : ℝ`:
`HasDerivAt sqHingeLoss (-2 * hingeLoss v) v`. -/
theorem hasDerivAt_sqHingeLoss (v : ℝ) :
    HasDerivAt sqHingeLoss (-2 * hingeLoss v) v := by
  rcases lt_trichotomy v 1 with hv | rfl | hv
  · rw [hingeLoss_of_le_one hv.le]
    have hpoly : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ 2) (-2 * (1 - v)) v := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) v :=
        ((hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id v)).congr_deriv (by norm_num)
      convert h1.pow 2 using 1
      ring
    refine hpoly.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hv] with u hu
    exact sqHingeLoss_of_le_one (le_of_lt hu)
  · rw [hingeLoss_one, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    have hbound : (fun h : ℝ ↦ sqHingeLoss (1 + h) - sqHingeLoss 1 - h • (0 : ℝ)) =O[𝓝 0]
        (fun h : ℝ ↦ h ^ 2) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards with h
      simp only [sqHingeLoss_one, sub_zero, smul_zero, Real.norm_eq_abs, one_mul, abs_sq]
      by_cases hh : 0 ≤ h
      · rw [sqHingeLoss_of_one_le (by linarith), abs_zero]; exact sq_nonneg h
      · rw [sqHingeLoss_of_le_one (by linarith), show (1 - (1 + h)) ^ 2 = h ^ 2 by ring, abs_sq]
    exact hbound.trans_isLittleO
      (by simpa using (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2)))
  · rw [hingeLoss_of_one_le hv.le, mul_zero]
    refine (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hv] with u hu
    exact sqHingeLoss_of_one_le (le_of_lt hu)

/-- Explicit formula for `deriv sqHingeLoss v`. -/
theorem deriv_sqHingeLoss (v : ℝ) : deriv sqHingeLoss v = -2 * hingeLoss v :=
  (hasDerivAt_sqHingeLoss v).deriv

/-- Alternative form `deriv sqHingeLoss v = min (2 * (v - 1)) 0`. -/
theorem deriv_sqHingeLoss_eq_min (v : ℝ) :
    deriv sqHingeLoss v = min (2 * (v - 1)) 0 := by
  rw [deriv_sqHingeLoss]
  by_cases hv : v ≤ 1
  · rw [hingeLoss_of_le_one hv, min_eq_left (by linarith)]; ring
  · have hge : 1 ≤ v := le_of_not_ge hv
    rw [hingeLoss_of_one_le hge, min_eq_right (by linarith)]; ring

/-- `hingeLoss` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_hingeLoss : LipschitzWith 1 hingeLoss := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, hingeLoss_def, hingeLoss_def, abs_le]
  have hlo : -|u - v| ≤ u - v := neg_abs_le (u - v)
  have hhi : u - v ≤ |u - v| := le_abs_self (u - v)
  rcases le_total 1 u with hu | hu <;> rcases le_total 1 v with hv | hv
  · simp [max_eq_right (sub_nonpos.mpr hu), max_eq_right (sub_nonpos.mpr hv), abs_nonneg]
  · simp only [max_eq_right (sub_nonpos.mpr hu), max_eq_left (sub_nonneg.mpr hv)]
    exact ⟨by linarith, by linarith⟩
  · simp only [max_eq_left (sub_nonneg.mpr hu), max_eq_right (sub_nonpos.mpr hv)]
    exact ⟨by linarith, by linarith⟩
  · simp only [max_eq_left (sub_nonneg.mpr hu), max_eq_left (sub_nonneg.mpr hv)]
    exact ⟨by linarith, by linarith⟩

/-- The derivative of `sqHingeLoss` is `2`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_deriv_sqHingeLoss : LipschitzWith 2 (deriv sqHingeLoss) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [deriv_sqHingeLoss u, deriv_sqHingeLoss v, Real.dist_eq]
  have hmul : |-2 * hingeLoss u - -2 * hingeLoss v| = 2 * |hingeLoss u - hingeLoss v| := by
    rw [show -2 * hingeLoss u - -2 * hingeLoss v = (-2) * (hingeLoss u - hingeLoss v) by ring,
      abs_mul]
    norm_num
  have hlip := lipschitzWith_hingeLoss.dist_le_mul u v
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hlip
  rw [hmul, Real.dist_eq]
  norm_num
  linarith

/-- `sqHingeLoss` is continuously differentiable (`C¹`) on `ℝ`. -/
theorem contDiff_sqHingeLoss : ContDiff ℝ 1 sqHingeLoss :=
  contDiff_one_iff_deriv.mpr
    ⟨fun v ↦ (hasDerivAt_sqHingeLoss v).differentiableAt,
      lipschitzWith_deriv_sqHingeLoss.continuous⟩

/-- Counterexample showing that `v ↦ max ((1 - v) ^ 2) 0` identically equals `(1 - v) ^ 2`
everywhere on `ℝ` and disagrees with `sqHingeLoss` at `v = 2` (`1 ≠ 0`). -/
theorem source_sqHingeLoss_ne_sqHingeLoss :
    (∀ v : ℝ, max ((1 - v) ^ 2) 0 = (1 - v) ^ 2) ∧
      max ((1 - (2 : ℝ)) ^ 2) 0 ≠ sqHingeLoss 2 := by
  refine ⟨fun v ↦ max_eq_left (sq_nonneg (1 - v)), ?_⟩
  rw [sqHingeLoss_of_one_le (by norm_num)]; norm_num

end SquaredHingeLoss

end Papers.arxiv_2308_16858
