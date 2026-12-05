module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Adibi, Aritra Mitra, Hamed Hassani,
   "Min-Max Optimization under Delays", arXiv:2307.06886 (v3), https://arxiv.org/abs/2307.06886.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06886.Setup
public import PaperLib.Optimization.Minimax.StrongSaddle
public import PaperLib.Optimization.FirstOrder.DelayedRecurrence
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Delayed Gradient Descent-Ascent for Strongly Convex–Strongly Concave Functions

Formalizes Section V (*Analysis of Delayed Gradient Descent-Ascent for Strongly Convex-Strongly
Concave functions*, `MainV2.tex` lines 619–754) of Adibi, Mitra, and Hassani, *Min-Max
Optimization under Delays* (`arXiv:2307.06886v3`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Saddle-operator strong monotonicity and cocoercivity**: `dgda_lemma7`, `dgda_lemma8`, and
  unique global saddle-point existence `dgda_scsc_existsUnique_saddlePoint`.
- **Iterate-suboptimality metric and delay-induced error bound**: `dgdaMetric`,
  `dgdaMetric_def`, `dgdaMetric_nonneg`, and `dgda_lemma9`.
- **Delayed linear-max recurrence**: `dgda_lemma10`.
- **Linear convergence of `DGDA` on unconstrained strongly convex–strongly concave problems**:
  `dgda_theorem3` and the non-degenerate `ℝ^2 × ℝ^2` quadratic saddle-point witness
  `dgda_theorem3_intended_domain_witness`.

## Source correspondence

Anchored to `MainV2.tex` (Section V, lines 619–754):

- `Assumption 3` (lines 624–635): `SatisfiesAssumption3` in `Setup.lean`.
- `Lemma 7` (`Eq. (34)`, lines 641–646): `dgda_lemma7`.
- `Lemma 8` (`Eq. (35)`, lines 648–653): `dgda_lemma8`.
- Unique saddle point `z^* = [x^*; y^*]` (lines 621, 655): `dgda_scsc_existsUnique_saddlePoint`.
- Iterate-suboptimality metric `M_k` (line 661): `dgdaMetric`.
- `Lemma 9` (`Eq. (36)`, lines 656–662): `dgda_lemma9`.
- `Lemma 10` (lines 699–708): `dgda_lemma10`.
- `Theorem 3` (`Eq. (39)`, lines 711–718): `dgda_theorem3`.
- Intended-domain quadratic witness (`m = 2, n = 2`, `μ = 2`, `L = 3`):
  `dgda_theorem3_intended_domain_witness`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2307_06886

/-! ### 1. Saddle-Operator Strong Monotonicity, Cocoercivity, and Saddle-Point Existence -/

private theorem saddleOp_eq_zero_of_isSaddlePoint {m n : ℕ} {f : Euclid m → Euclid n → ℝ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n} {μ : ℝ}
    {xStar : Euclid m} {yStar : Euclid n}
    (hgrad : HasPartialGrads f gx gy) (hμ : SatisfiesAssumption3 f μ)
    (hsp : _root_.IsSaddlePointOn Set.univ Set.univ f xStar yStar) :
    saddleOp gx gy (mkJoint xStar yStar) = 0 := by
  have hg := hasPartialGrads_iff.mp hgrad
  have hμ_pos : 0 < μ := hμ.1
  have hconv : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y) := fun y ↦
    (hμ.2.1 y).convexOn fun r ↦ by positivity
  have hconc : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f x y) := fun x ↦
    ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ by
      have h := (hμ.2.2 x).2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha hb hab
      have hnn : 0 ≤ a * b * (μ / 2 * ‖y₁ - y₂‖ ^ 2) := by positivity
      linarith⟩
  have hgx_grad : ∀ x y, HasGradientAt (fun x' ↦ f x' y) (gx x y) x := fun x y ↦
    hasGradientAt_iff_hasFDerivAt.mpr ((hg.1 x y).congr_fderiv (by ext w; simp))
  have hgy_grad : ∀ x y, HasGradientAt (fun y' ↦ f x y') (gy x y) y := fun x y ↦
    hasGradientAt_iff_hasFDerivAt.mpr ((hg.2 x y).congr_fderiv (by ext w; simp))
  exact (Optimization.isSaddlePointOn_univ_iff_saddleGradOp_eq_zero
    hconv hconc hgx_grad hgy_grad xStar yStar).mp hsp

private theorem norm_saddleOp_sub_le {m n : ℕ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n} {L : ℝ}
    (hL : SatisfiesAssumption2 gx gy L) (z₁ z₂ : JointEuclid m n) :
    ‖saddleOp gx gy z₁ - saddleOp gx gy z₂‖ ≤ 2 * L * ‖z₁ - z₂‖ := by
  have hL_data := satisfiesAssumption2_iff.mp hL
  have hglob := Optimization.norm_saddleGradOp_sub_le_global
    (fun x₁ x₂ y ↦ by simpa only [sub_self, norm_zero, add_zero] using (hL_data.2 x₁ x₂ y y).1)
    (fun x y₁ y₂ ↦ by simpa only [sub_self, norm_zero, zero_add] using (hL_data.2 x x y₁ y₂).1)
    (fun x₁ x₂ y ↦ by simpa only [sub_self, norm_zero, add_zero] using (hL_data.2 x₁ x₂ y y).2)
    (fun x y₁ y₂ ↦ by simpa only [sub_self, norm_zero, zero_add] using (hL_data.2 x x y₁ y₂).2)
    z₁ z₂
  have hconst : Optimization.saddleBlockLipConst L L L L = 2 * L := by
    rw [Optimization.saddleBlockLipConst_def, max_self, max_self]
  rwa [hconst] at hglob

/-- Two-sided strong monotonicity and Lipschitz inner-product bounds for the saddle gradient
operator `saddleOp gx gy` under partial `L`-smoothness and `μ`-strong convexity–strong concavity. -/
theorem dgda_lemma7 {m n : ℕ} {f : Euclid m → Euclid n → ℝ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n} {L μ : ℝ}
    (hgrad : HasPartialGrads f gx gy) (hL : SatisfiesAssumption2 gx gy L)
    (hμ : SatisfiesAssumption3 f μ) (z₁ z₂ : JointEuclid m n) :
    μ * ‖z₁ - z₂‖ ^ 2 ≤ ⟪saddleOp gx gy z₁ - saddleOp gx gy z₂, z₁ - z₂⟫_ℝ ∧
      ⟪saddleOp gx gy z₁ - saddleOp gx gy z₂, z₁ - z₂⟫_ℝ ≤ L * ‖z₁ - z₂‖ ^ 2 := by
  have hsl := SatisfiesAssumption2.hasLipschitzGrad_slices hgrad hL
  have hg := hasPartialGrads_iff.mp hgrad
  exact ⟨Optimization.mul_norm_sq_le_inner_saddleGradOp_sub hμ.2.1 hμ.2.2 hg.1 hg.2 z₁ z₂,
    Optimization.inner_saddleGradOp_sub_le_mul_norm_sq hsl.1 hsl.2 z₁ z₂⟩

/-- Cocoercivity of the saddle gradient operator `saddleOp gx gy` with constant `μ / (4 * L ^ 2)`
under partial `L`-smoothness and `μ`-strong convexity–strong concavity. -/
theorem dgda_lemma8 {m n : ℕ} {f : Euclid m → Euclid n → ℝ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n} {L μ : ℝ}
    (hgrad : HasPartialGrads f gx gy) (hL : SatisfiesAssumption2 gx gy L)
    (hμ : SatisfiesAssumption3 f μ) (z₁ z₂ : JointEuclid m n) :
    (μ / (4 * L ^ 2)) * ‖saddleOp gx gy z₁ - saddleOp gx gy z₂‖ ^ 2 ≤
      ⟪saddleOp gx gy z₁ - saddleOp gx gy z₂, z₁ - z₂⟫_ℝ := by
  have hL_data := satisfiesAssumption2_iff.mp hL
  have hL_pos : 0 < L := by linarith [hL_data.1]
  have hsl := SatisfiesAssumption2.hasLipschitzGrad_slices hgrad hL
  have hgx_y : ∀ x y₁ y₂, ‖gx x y₁ - gx x y₂‖ ≤ L * ‖y₁ - y₂‖ := fun x y₁ y₂ ↦ by
    simpa only [sub_self, norm_zero, zero_add] using (hL_data.2 x x y₁ y₂).1
  have hgy_x : ∀ x₁ x₂ y, ‖gy x₁ y - gy x₂ y‖ ≤ L * ‖x₁ - x₂‖ := fun x₁ x₂ y ↦ by
    simpa only [sub_self, norm_zero, add_zero] using (hL_data.2 x₁ x₂ y y).2
  exact Optimization.mul_norm_saddleGradOp_sub_sq_le_inner
    hL_pos hμ.1.le hsl.1 hsl.2 hgx_y hgy_x hμ.2.1 hμ.2.2 z₁ z₂

/-- Existence and uniqueness of a global saddle point `(xStar, yStar)` on `ℝ^m × ℝ^n` under
partial `L`-smoothness and `μ`-strong convexity–strong concavity. -/
theorem dgda_scsc_existsUnique_saddlePoint {m n : ℕ} {f : Euclid m → Euclid n → ℝ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n} {L μ : ℝ}
    (hgrad : HasPartialGrads f gx gy) (hL : SatisfiesAssumption2 gx gy L)
    (hμ : SatisfiesAssumption3 f μ) :
    ∃! p : Euclid m × Euclid n, _root_.IsSaddlePointOn Set.univ Set.univ f p.1 p.2 := by
  have hL_data := satisfiesAssumption2_iff.mp hL
  have hL_pos : 0 < L := by linarith [hL_data.1]
  have hsl := SatisfiesAssumption2.hasLipschitzGrad_slices hgrad hL
  have hgx_y : ∀ x y₁ y₂, ‖gx x y₁ - gx x y₂‖ ≤ L * ‖y₁ - y₂‖ := fun x y₁ y₂ ↦ by
    simpa only [sub_self, norm_zero, zero_add] using (hL_data.2 x x y₁ y₂).1
  have hgy_x : ∀ x₁ x₂ y, ‖gy x₁ y - gy x₂ y‖ ≤ L * ‖x₁ - x₂‖ := fun x₁ x₂ y ↦ by
    simpa only [sub_self, norm_zero, add_zero] using (hL_data.2 x₁ x₂ y y).2
  exact Optimization.existsUnique_isSaddlePoint_of_strongConvex_strongConcave
    hL_pos hμ.1 hsl.1 hsl.2 hgx_y hgy_x hμ.2.1 hμ.2.2

private theorem norm_saddleOp_le_mul_norm_sub {m n : ℕ} {f : Euclid m → Euclid n → ℝ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n} {L μ : ℝ}
    {xStar : Euclid m} {yStar : Euclid n}
    (hgrad : HasPartialGrads f gx gy) (hL : SatisfiesAssumption2 gx gy L)
    (hμ : SatisfiesAssumption3 f μ)
    (hsp : _root_.IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    (z : JointEuclid m n) :
    ‖saddleOp gx gy z‖ ≤ (4 * L ^ 2 / μ) * ‖z - mkJoint xStar yStar‖ := by
  let zStar : JointEuclid m n := mkJoint xStar yStar
  have h0 : saddleOp gx gy zStar = 0 := saddleOp_eq_zero_of_isSaddlePoint hgrad hμ hsp
  have hL_pos : 0 < L := by linarith [(satisfiesAssumption2_iff.mp hL).1]
  have hμ_pos : 0 < μ := hμ.1
  rcases eq_or_ne (saddleOp gx gy z) 0 with hφ | hφ
  · rw [hφ, norm_zero]
    positivity
  · have hφ_pos : 0 < ‖saddleOp gx gy z‖ := norm_pos_iff.mpr hφ
    have hcoc := dgda_lemma8 hgrad hL hμ z zStar
    rw [h0, sub_zero] at hcoc
    have hcs : ⟪saddleOp gx gy z, z - zStar⟫_ℝ ≤ ‖saddleOp gx gy z‖ * ‖z - zStar‖ :=
      real_inner_le_norm (saddleOp gx gy z) (z - zStar)
    have hmul : (μ / (4 * L ^ 2)) * ‖saddleOp gx gy z‖ ^ 2 ≤ ‖z - zStar‖ * ‖saddleOp gx gy z‖ := by
      rw [mul_comm ‖z - zStar‖]
      exact hcoc.trans hcs
    have hlin : (μ / (4 * L ^ 2)) * ‖saddleOp gx gy z‖ ≤ ‖z - zStar‖ := by
      have hrew : (μ / (4 * L ^ 2)) * ‖saddleOp gx gy z‖ ^ 2 =
          ((μ / (4 * L ^ 2)) * ‖saddleOp gx gy z‖) * ‖saddleOp gx gy z‖ := by ring
      rw [hrew] at hmul
      exact le_of_mul_le_mul_right hmul hφ_pos
    have hcoef : 0 < 4 * L ^ 2 / μ := by positivity
    calc ‖saddleOp gx gy z‖
        = (4 * L ^ 2 / μ) * ((μ / (4 * L ^ 2)) * ‖saddleOp gx gy z‖) := by
          field_simp
      _ ≤ (4 * L ^ 2 / μ) * ‖z - zStar‖ := mul_le_mul_of_nonneg_left hlin hcoef.le

/-! ### 2. Iterate-Suboptimality Metric, Delay-Induced Error Bound, and Delayed Recurrence -/

/-- Iterate-suboptimality metric `M_k` governing the delay-induced operator error in strongly
convex–strongly concave delayed gradient descent–ascent. -/
def dgdaMetric (L μ : ℝ) (τ_max : ℕ) (r : ℤ → ℝ) (k : ℕ) : ℝ :=
  L * (τ_max : ℝ) * (4 * L ^ 2 / μ + 4 * L) *
    Optimization.delayedWindowMax r ((k : ℤ) - 2 * (τ_max : ℤ)) (k : ℤ)

/-- Definitional unfolding of `dgdaMetric`. -/
theorem dgdaMetric_def (L μ : ℝ) (τ_max : ℕ) (r : ℤ → ℝ) (k : ℕ) :
    dgdaMetric L μ τ_max r k =
      L * (τ_max : ℝ) * (4 * L ^ 2 / μ + 4 * L) *
        Optimization.delayedWindowMax r ((k : ℤ) - 2 * (τ_max : ℤ)) (k : ℤ) :=
  rfl

/-- Nonnegativity of `dgdaMetric` when `0 ≤ L`, `0 ≤ μ`, and `r` is nonnegative on the window. -/
theorem dgdaMetric_nonneg {L μ : ℝ} {τ_max : ℕ} {r : ℤ → ℝ} {k : ℕ}
    (hL : 0 ≤ L) (hμ : 0 ≤ μ)
    (hr : ∀ t : ℤ, (k : ℤ) - 2 * (τ_max : ℤ) ≤ t → t ≤ (k : ℤ) → 0 ≤ r t) :
    0 ≤ dgdaMetric L μ τ_max r k := by
  rw [dgdaMetric_def]
  have hw := Optimization.delayedWindowMax_nonneg hr
  positivity

/-- Delay-induced gradient operator error bound `‖e_k‖ ≤ 2 * α * dgdaMetric L μ τ_max r k`
for strongly convex–strongly concave delayed gradient descent–ascent. -/
theorem dgda_lemma9 {m n : ℕ} {f : Euclid m → Euclid n → ℝ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n}
    {L μ α : ℝ} {τ : ℕ → ℕ} {τ_max : ℕ} {z₁ : JointEuclid m n}
    {xStar : Euclid m} {yStar : Euclid n}
    (hgrad : HasPartialGrads f gx gy) (hL : SatisfiesAssumption2 gx gy L)
    (hμ : SatisfiesAssumption3 f μ) (hτ : IsBoundedDelaySeq τ τ_max)
    (hsp : _root_.IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    (hα : 0 ≤ α) {k : ℕ} (hk : 1 ≤ k) :
    ‖dgdaErr gx gy α τ z₁ k‖ ≤
      2 * α *
        dgdaMetric L μ τ_max (fun t : ℤ ↦ ‖dgdaSeq gx gy α τ z₁ t - mkJoint xStar yStar‖) k := by
  let zStar : JointEuclid m n := mkJoint xStar yStar
  let r : ℤ → ℝ := fun t ↦ ‖dgdaSeq gx gy α τ z₁ t - zStar‖
  let wMax : ℝ := Optimization.delayedWindowMax r ((k : ℤ) - 2 * (τ_max : ℤ)) (k : ℤ)
  have hL_pos : 0 < L := by linarith [(satisfiesAssumption2_iff.mp hL).1]
  have hμ_pos : 0 < μ := hμ.1
  have hτk : τ k ≤ τ_max := hτ.2 k hk
  have hwMax_nn : 0 ≤ wMax :=
    Optimization.delayedWindowMax_nonneg (V := r)
      (a := (k : ℤ) - 2 * (τ_max : ℤ)) (b := (k : ℤ)) (fun _ _ _ ↦ norm_nonneg _)
  have hlip_err :
      ‖dgdaErr gx gy α τ z₁ k‖ ≤
        2 * L * ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - dgdaSeq gx gy α τ z₁ ((k : ℤ) - (τ k : ℤ))‖ :=
    norm_saddleOp_sub_le hL (dgdaSeq gx gy α τ z₁ (k : ℤ))
      (dgdaSeq gx gy α τ z₁ ((k : ℤ) - (τ k : ℤ)))
  have htel :
      ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - dgdaSeq gx gy α τ z₁ ((k : ℤ) - (τ k : ℤ))‖ ≤
        ∑ j ∈ Finset.Ico ((k : ℤ) - (τ k : ℤ)) (k : ℤ),
          ‖dgdaSeq gx gy α τ z₁ (j + 1) - dgdaSeq gx gy α τ z₁ j‖ :=
    norm_sub_le_sum_Ico_step (dgdaSeq gx gy α τ z₁) (by omega)
  have hterm :
      ∀ j ∈ Finset.Ico ((k : ℤ) - (τ k : ℤ)) (k : ℤ),
        ‖dgdaSeq gx gy α τ z₁ (j + 1) - dgdaSeq gx gy α τ z₁ j‖ ≤
          α * (4 * L ^ 2 / μ + 4 * L) * wMax := by
    intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨hlo, hhi⟩
    by_cases hj0 : j ≤ 0
    · rw [dgdaSeq_of_le_one (by omega), dgdaSeq_of_le_one (by omega), sub_self, norm_zero]
      positivity
    · push Not at hj0
      let m : ℕ := j.toNat
      have hm_eq : (m : ℤ) = j := Int.toNat_of_nonneg (by omega)
      have hm_ge : 1 ≤ m := by omega
      have hτm : τ m ≤ τ_max := hτ.2 m hm_ge
      rw [← hm_eq, dgdaSeq_succ gx gy α τ z₁ hm_ge]
      have hsub_eq :
          dgdaSeq gx gy α τ z₁ (m : ℤ) -
            α • saddleOp gx gy (dgdaSeq gx gy α τ z₁ ((m : ℤ) - (τ m : ℤ))) -
            dgdaSeq gx gy α τ z₁ (m : ℤ) =
            -(α • saddleOp gx gy (dgdaSeq gx gy α τ z₁ ((m : ℤ) - (τ m : ℤ)))) := by abel
      rw [hsub_eq, norm_neg, norm_smul, Real.norm_of_nonneg hα]
      have hop := norm_saddleOp_le_mul_norm_sub hgrad hL hμ hsp
        (dgdaSeq gx gy α τ z₁ ((m : ℤ) - (τ m : ℤ)))
      have hr_le : r ((m : ℤ) - (τ m : ℤ)) ≤ wMax :=
        Optimization.le_delayedWindowMax (by omega) (by omega)
      have hcoef_le : 4 * L ^ 2 / μ ≤ 4 * L ^ 2 / μ + 4 * L := by linarith
      calc α * ‖saddleOp gx gy (dgdaSeq gx gy α τ z₁ ((m : ℤ) - (τ m : ℤ)))‖
          ≤ α * ((4 * L ^ 2 / μ) * r ((m : ℤ) - (τ m : ℤ))) :=
            mul_le_mul_of_nonneg_left hop hα
        _ ≤ α * ((4 * L ^ 2 / μ + 4 * L) * wMax) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hcoef_le hr_le (norm_nonneg _) (by positivity)) hα
        _ = α * (4 * L ^ 2 / μ + 4 * L) * wMax := by ring
  have hcard : ((Finset.Ico ((k : ℤ) - (τ k : ℤ)) (k : ℤ)).card : ℝ) ≤ (τ_max : ℝ) := by
    rw [Int.card_Ico]
    have hto : ((k : ℤ) - ((k : ℤ) - (τ k : ℤ))).toNat = τ k := by omega
    rw [hto]
    exact_mod_cast hτk
  have hsum :
      ∑ j ∈ Finset.Ico ((k : ℤ) - (τ k : ℤ)) (k : ℤ),
        ‖dgdaSeq gx gy α τ z₁ (j + 1) - dgdaSeq gx gy α τ z₁ j‖ ≤
        (τ_max : ℝ) * (α * (4 * L ^ 2 / μ + 4 * L) * wMax) := by
    calc ∑ j ∈ Finset.Ico ((k : ℤ) - (τ k : ℤ)) (k : ℤ),
          ‖dgdaSeq gx gy α τ z₁ (j + 1) - dgdaSeq gx gy α τ z₁ j‖
        ≤ ∑ _j ∈ Finset.Ico ((k : ℤ) - (τ k : ℤ)) (k : ℤ),
            (α * (4 * L ^ 2 / μ + 4 * L) * wMax) := Finset.sum_le_sum hterm
      _ = ((Finset.Ico ((k : ℤ) - (τ k : ℤ)) (k : ℤ)).card : ℝ) *
            (α * (4 * L ^ 2 / μ + 4 * L) * wMax) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (τ_max : ℝ) * (α * (4 * L ^ 2 / μ + 4 * L) * wMax) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  calc ‖dgdaErr gx gy α τ z₁ k‖
      ≤ 2 * L * ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - dgdaSeq gx gy α τ z₁ ((k : ℤ) - (τ k : ℤ))‖ :=
        hlip_err
    _ ≤ 2 * L * ((τ_max : ℝ) * (α * (4 * L ^ 2 / μ + 4 * L) * wMax)) :=
        mul_le_mul_of_nonneg_left (htel.trans hsum) (by positivity)
    _ = 2 * α * dgdaMetric L μ τ_max r k := by
        rw [dgdaMetric_def]
        ring

/-- Geometric decay bound for nonnegative sequences satisfying a delayed linear-max recurrence
`V (k + 1) ≤ p * V k + q * max_{k - d k ≤ ℓ ≤ k} V ℓ` for all `k ≥ 0` with `p + q < 1`. -/
theorem dgda_lemma10 {V : ℤ → ℝ} {p q : ℝ} {dMax : ℕ} {d : ℕ → ℕ}
    (hhist : ∀ t : ℤ, t ≤ 0 → V t = V 0)
    (hnonneg : ∀ k : ℕ, 0 ≤ V k)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q < 1)
    (hdMax : 1 ≤ dMax) (hd : ∀ k : ℕ, d k ≤ dMax)
    (hrec : ∀ k : ℕ,
      V ((k : ℤ) + 1) ≤ p * V k + q * Optimization.delayedWindowMax V ((k : ℤ) - (d k : ℤ)) k)
    (k : ℕ) :
    V k ≤ (p + q) ^ ((k : ℝ) / (1 + (dMax : ℝ))) * V 0 :=
  Optimization.delayedMaxRecurrence_rpow_le hhist hnonneg hp hq hpq hdMax hd hrec k

/-! ### 3. Linear Convergence of Delayed Gradient Descent-Ascent (`Theorem 3`) -/

private theorem delayedWindowMax_sq_le {r : ℤ → ℝ} {a b : ℤ} (hab : a ≤ b)
    (hr : ∀ t : ℤ, 0 ≤ r t) :
    (Optimization.delayedWindowMax r a b) ^ 2 ≤
      Optimization.delayedWindowMax (fun t ↦ r t ^ 2) a b := by
  have hw_nn : 0 ≤ Optimization.delayedWindowMax r a b :=
    Optimization.delayedWindowMax_nonneg (V := r) (a := a) (b := b) (fun t _ _ ↦ hr t)
  have hB_nn : 0 ≤ Optimization.delayedWindowMax (fun t ↦ r t ^ 2) a b :=
    Optimization.delayedWindowMax_nonneg (V := fun t ↦ r t ^ 2) (a := a) (b := b)
      (fun _ _ _ ↦ sq_nonneg _)
  have hw_le : Optimization.delayedWindowMax r a b ≤
      Real.sqrt (Optimization.delayedWindowMax (fun t ↦ r t ^ 2) a b) := by
    refine Optimization.delayedWindowMax_le hab fun t hat htb ↦ ?_
    exact Real.le_sqrt_of_sq_le
      (Optimization.le_delayedWindowMax (V := fun s ↦ r s ^ 2) hat htb)
  calc (Optimization.delayedWindowMax r a b) ^ 2
      ≤ (Real.sqrt (Optimization.delayedWindowMax (fun t ↦ r t ^ 2) a b)) ^ 2 :=
        pow_le_pow_left₀ hw_nn hw_le 2
    _ = Optimization.delayedWindowMax (fun t ↦ r t ^ 2) a b := Real.sq_sqrt hB_nn

private theorem mu_le_L_of_not_both_zero {m n : ℕ} {f : Euclid m → Euclid n → ℝ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n} {L μ : ℝ}
    (hgrad : HasPartialGrads f gx gy) (hL : SatisfiesAssumption2 gx gy L)
    (hμ : SatisfiesAssumption3 f μ) (hmn : ¬(m = 0 ∧ n = 0)) :
    μ ≤ L := by
  have hex : ∃ v : JointEuclid m n, ‖v‖ = 1 := by
    by_cases hm : 0 < m
    · let i₀ : Fin m := ⟨0, hm⟩
      let e₀ : Euclid m := EuclideanSpace.single i₀ (1 : ℝ)
      refine ⟨mkJoint e₀ 0, ?_⟩
      have hsq : ‖mkJoint e₀ (0 : Euclid n)‖ ^ 2 = 1 ^ 2 := by
        rw [norm_mkJoint_sq, norm_zero]
        simp [e₀]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
    · have hn : 0 < n := by omega
      let j₀ : Fin n := ⟨0, hn⟩
      let f₀ : Euclid n := EuclideanSpace.single j₀ (1 : ℝ)
      refine ⟨mkJoint 0 f₀, ?_⟩
      have hsq : ‖mkJoint (0 : Euclid m) f₀‖ ^ 2 = 1 ^ 2 := by
        rw [norm_mkJoint_sq, norm_zero]
        simp [f₀]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  rcases hex with ⟨v, hv⟩
  have h7 := dgda_lemma7 hgrad hL hμ v 0
  rw [sub_zero, hv] at h7
  linarith [h7.1, h7.2]

private theorem dgda_sq_err_recurrence {m n : ℕ} {f : Euclid m → Euclid n → ℝ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n}
    {L μ α : ℝ} {τ : ℕ → ℕ} {τ_max : ℕ} {z₁ : JointEuclid m n}
    {xStar : Euclid m} {yStar : Euclid n}
    (hgrad : HasPartialGrads f gx gy) (hL : SatisfiesAssumption2 gx gy L)
    (hμ : SatisfiesAssumption3 f μ) (hτ : IsBoundedDelaySeq τ τ_max)
    (hsp : _root_.IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    (hμ_le_L : μ ≤ L) (hα_nn : 0 ≤ α) (hα_upper : α ≤ μ / (8 * L ^ 2)) (hα_le_one : α ≤ 1)
    {j : ℕ} (hj : 1 ≤ j) :
    let zStar : JointEuclid m n := mkJoint xStar yStar
    let W : ℤ → ℝ := fun t ↦ ‖dgdaSeq gx gy α τ z₁ t - zStar‖ ^ 2
    let C : ℝ := 768 * (L ^ 6 / μ ^ 2) * (τ_max : ℝ) ^ 2
    W ((j : ℤ) + 1) ≤
      (1 - α * μ) * W j +
        (α ^ 2 * C) * Optimization.delayedWindowMax W ((j : ℤ) - ((2 * τ_max : ℕ) : ℤ)) j := by
  dsimp only
  have hL_gt1 : 1 < L := (satisfiesAssumption2_iff.mp hL).1
  have hL_pos : 0 < L := by linarith only [hL_gt1]
  have hμ_pos : 0 < μ := hμ.1
  have hτ_ge1 : (1 : ℝ) ≤ (τ_max : ℝ) := by exact_mod_cast hτ.1
  let zStar : JointEuclid m n := mkJoint xStar yStar
  have h0 : saddleOp gx gy zStar = 0 := saddleOp_eq_zero_of_isSaddlePoint hgrad hμ hsp
  let r : ℤ → ℝ := fun t ↦ ‖dgdaSeq gx gy α τ z₁ t - zStar‖
  let W : ℤ → ℝ := fun t ↦ r t ^ 2
  let C : ℝ := 768 * (L ^ 6 / μ ^ 2) * (τ_max : ℝ) ^ 2
  let zj : JointEuclid m n := dgdaSeq gx gy α τ z₁ (j : ℤ)
  let zj1 : JointEuclid m n := dgdaSeq gx gy α τ z₁ ((j : ℤ) + 1)
  let zdel : JointEuclid m n := dgdaSeq gx gy α τ z₁ ((j : ℤ) - (τ j : ℤ))
  let ej : JointEuclid m n := dgdaErr gx gy α τ z₁ j
  let Mj : ℝ := dgdaMetric L μ τ_max r j
  have hstep_sq :
      ‖zj1 - zStar‖ ^ 2 =
        ‖zj - zStar‖ ^ 2 -
          2 * α * ⟪saddleOp gx gy zdel, zj - zStar⟫_ℝ +
          α ^ 2 * ‖saddleOp gx gy zdel‖ ^ 2 := by
    have hsub : zj1 - zStar = (zj - zStar) - α • saddleOp gx gy zdel := by
      dsimp only [zj1]
      rw [dgdaSeq_succ gx gy α τ z₁ hj]
      abel
    rw [hsub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hα_nn,
      real_inner_comm (zj - zStar) (saddleOp gx gy zdel)]
    ring
  have hdel_eq : saddleOp gx gy zdel = saddleOp gx gy zj - ej :=
    (sub_sub_self (saddleOp gx gy zj) (saddleOp gx gy zdel)).symm
  have hinner_split :
      ⟪saddleOp gx gy zdel, zj - zStar⟫_ℝ =
        ⟪saddleOp gx gy zj, zj - zStar⟫_ℝ - ⟪ej, zj - zStar⟫_ℝ := by
    rw [hdel_eq, inner_sub_left]
  have hnorm_split :
      ‖saddleOp gx gy zdel‖ ^ 2 ≤ 2 * ‖saddleOp gx gy zj‖ ^ 2 + 2 * ‖ej‖ ^ 2 := by
    rw [hdel_eq]
    have h1 := norm_sub_sq_real (saddleOp gx gy zj) ej
    have h2 := norm_add_sq_real (saddleOp gx gy zj) ej
    have h3 : 0 ≤ ‖saddleOp gx gy zj + ej‖ ^ 2 := sq_nonneg _
    linarith only [h1, h2, h3]
  have h7j := dgda_lemma7 hgrad hL hμ zj zStar
  rw [h0, sub_zero] at h7j
  have h8j := dgda_lemma8 hgrad hL hμ zj zStar
  rw [h0, sub_zero] at h8j
  have hfj :
      α * μ * ‖zj - zStar‖ ^ 2 - 2 * α * ⟪saddleOp gx gy zj, zj - zStar⟫_ℝ +
        2 * α ^ 2 * ‖saddleOp gx gy zj‖ ^ 2 ≤ 0 := by
    have hpart1 : α * μ * ‖zj - zStar‖ ^ 2 ≤ α * ⟪saddleOp gx gy zj, zj - zStar⟫_ℝ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h7j.1 hα_nn
    have hpart2 : 2 * α ^ 2 * ‖saddleOp gx gy zj‖ ^ 2 ≤ α * ⟪saddleOp gx gy zj, zj - zStar⟫_ℝ := by
      have h8_scaled :
          2 * ‖saddleOp gx gy zj‖ ^ 2 ≤
            (8 * L ^ 2 / μ) * ⟪saddleOp gx gy zj, zj - zStar⟫_ℝ := by
        have hmul := mul_le_mul_of_nonneg_left h8j (by positivity : 0 ≤ 8 * L ^ 2 / μ)
        have hcancel :
            (8 * L ^ 2 / μ) * ((μ / (4 * L ^ 2)) * ‖saddleOp gx gy zj‖ ^ 2) =
              2 * ‖saddleOp gx gy zj‖ ^ 2 := by
          field_simp
          ring
        linarith only [hmul, hcancel]
      have hα_sq : α ^ 2 ≤ α * (μ / (8 * L ^ 2)) := by
        calc α ^ 2 = α * α := sq α
          _ ≤ α * (μ / (8 * L ^ 2)) := mul_le_mul_of_nonneg_left hα_upper hα_nn
      calc 2 * α ^ 2 * ‖saddleOp gx gy zj‖ ^ 2
          = α ^ 2 * (2 * ‖saddleOp gx gy zj‖ ^ 2) := by ring
        _ ≤ (α * (μ / (8 * L ^ 2))) * ((8 * L ^ 2 / μ) * ⟪saddleOp gx gy zj, zj - zStar⟫_ℝ) :=
            mul_le_mul hα_sq h8_scaled (by positivity) (by positivity)
        _ = α * ⟪saddleOp gx gy zj, zj - zStar⟫_ℝ := by
            field_simp
    linarith only [hpart1, hpart2]
  have h9j : ‖ej‖ ≤ 2 * α * Mj := dgda_lemma9 hgrad hL hμ hτ hsp hα_nn hj
  have hMj_nn : 0 ≤ Mj :=
    dgdaMetric_nonneg hL_pos.le hμ_pos.le (fun _ _ _ ↦ norm_nonneg _)
  have hrj_le_Mj : r (j : ℤ) ≤ Mj := by
    have hw : r (j : ℤ) ≤ Optimization.delayedWindowMax r ((j : ℤ) - 2 * (τ_max : ℤ)) (j : ℤ) :=
      Optimization.le_delayedWindowMax (by omega) le_rfl
    have hcoef_ge1 : 1 ≤ L * (τ_max : ℝ) * (4 * L ^ 2 / μ + 4 * L) := by
      have h1 : 1 ≤ L * (τ_max : ℝ) := by nlinarith only [hL_gt1, hτ_ge1]
      have h2 : 1 ≤ 4 * L ^ 2 / μ + 4 * L := by
        have hpos : 0 < 4 * L ^ 2 / μ := by positivity
        linarith only [hpos, hL_gt1]
      nlinarith only [h1, h2]
    dsimp only [Mj]
    rw [dgdaMetric_def]
    calc r (j : ℤ)
        ≤ 1 * Optimization.delayedWindowMax r ((j : ℤ) - 2 * (τ_max : ℤ)) (j : ℤ) := by
          linarith only [hw]
      _ ≤ (L * (τ_max : ℝ) * (4 * L ^ 2 / μ + 4 * L)) *
            Optimization.delayedWindowMax r ((j : ℤ) - 2 * (τ_max : ℤ)) (j : ℤ) :=
          mul_le_mul_of_nonneg_right hcoef_ge1
            (Optimization.delayedWindowMax_nonneg (V := r)
              (a := (j : ℤ) - 2 * (τ_max : ℤ)) (b := (j : ℤ)) (fun _ _ _ ↦ norm_nonneg _))
  have hpj_step :
      2 * α * ⟪ej, zj - zStar⟫_ℝ + 2 * α ^ 2 * ‖ej‖ ^ 2 ≤ 12 * α ^ 2 * Mj ^ 2 := by
    have h1 : 2 * α * ⟪ej, zj - zStar⟫_ℝ ≤ 4 * α ^ 2 * Mj * r (j : ℤ) := by
      calc 2 * α * ⟪ej, zj - zStar⟫_ℝ
          ≤ 2 * α * (‖ej‖ * r (j : ℤ)) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm ej (zj - zStar)) (by positivity)
        _ ≤ 2 * α * ((2 * α * Mj) * r (j : ℤ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h9j (norm_nonneg _)) (by positivity)
        _ = 4 * α ^ 2 * Mj * r (j : ℤ) := by ring
    have h2 : 4 * α ^ 2 * Mj * r (j : ℤ) ≤ 4 * α ^ 2 * Mj ^ 2 := by
      calc 4 * α ^ 2 * Mj * r (j : ℤ)
          ≤ 4 * α ^ 2 * Mj * Mj :=
            mul_le_mul_of_nonneg_left hrj_le_Mj (by positivity)
        _ = 4 * α ^ 2 * Mj ^ 2 := by ring
    have h3 : 2 * α ^ 2 * ‖ej‖ ^ 2 ≤ 8 * α ^ 4 * Mj ^ 2 := by
      have hej_sq : ‖ej‖ ^ 2 ≤ (2 * α * Mj) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h9j 2
      calc 2 * α ^ 2 * ‖ej‖ ^ 2
          ≤ 2 * α ^ 2 * (2 * α * Mj) ^ 2 :=
            mul_le_mul_of_nonneg_left hej_sq (by positivity)
        _ = 8 * α ^ 4 * Mj ^ 2 := by ring
    have h4 : 8 * α ^ 4 * Mj ^ 2 ≤ 8 * α ^ 2 * Mj ^ 2 := by
      have hα4 : α ^ 4 ≤ α ^ 2 := by
        have hα2 : α ^ 2 ≤ 1 := by nlinarith only [hα_nn, hα_le_one]
        calc α ^ 4 = α ^ 2 * α ^ 2 := by ring
          _ ≤ α ^ 2 * 1 := mul_le_mul_of_nonneg_left hα2 (sq_nonneg α)
          _ = α ^ 2 := mul_one _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα4 (by norm_num))
        (sq_nonneg _)
    linarith only [h1, h2, h3, h4]
  have hMj_sq :
      12 * Mj ^ 2 ≤
        C * Optimization.delayedWindowMax W ((j : ℤ) - ((2 * τ_max : ℕ) : ℤ)) j := by
    have h4L : 4 * L ≤ 4 * L ^ 2 / μ := by
      rw [le_div_iff₀ hμ_pos]
      nlinarith only [hL_pos, hμ_le_L]
    have hsum4 : 4 * L ^ 2 / μ + 4 * L ≤ 8 * L ^ 2 / μ := by
      calc 4 * L ^ 2 / μ + 4 * L ≤ 4 * L ^ 2 / μ + 4 * L ^ 2 / μ := add_le_add_right h4L _
        _ = 8 * L ^ 2 / μ := by ring
    have hM_le : Mj ≤ (8 * (L ^ 3 / μ) * (τ_max : ℝ)) *
        Optimization.delayedWindowMax r ((j : ℤ) - 2 * (τ_max : ℤ)) (j : ℤ) := by
      dsimp only [Mj]
      rw [dgdaMetric_def]
      have hfac :
          L * (τ_max : ℝ) * (4 * L ^ 2 / μ + 4 * L) ≤ 8 * (L ^ 3 / μ) * (τ_max : ℝ) := by
        calc L * (τ_max : ℝ) * (4 * L ^ 2 / μ + 4 * L)
            ≤ L * (τ_max : ℝ) * (8 * L ^ 2 / μ) :=
              mul_le_mul_of_nonneg_left hsum4 (by positivity)
          _ = 8 * (L ^ 3 / μ) * (τ_max : ℝ) := by ring
      exact mul_le_mul_of_nonneg_right hfac
        (Optimization.delayedWindowMax_nonneg (V := r)
          (a := (j : ℤ) - 2 * (τ_max : ℤ)) (b := (j : ℤ)) (fun _ _ _ ↦ norm_nonneg _))
    have hM_sq_le :
        Mj ^ 2 ≤ (64 * (L ^ 6 / μ ^ 2) * (τ_max : ℝ) ^ 2) *
          (Optimization.delayedWindowMax r ((j : ℤ) - 2 * (τ_max : ℤ)) (j : ℤ)) ^ 2 := by
      calc Mj ^ 2
          ≤ ((8 * (L ^ 3 / μ) * (τ_max : ℝ)) *
              Optimization.delayedWindowMax r ((j : ℤ) - 2 * (τ_max : ℤ)) (j : ℤ)) ^ 2 :=
            pow_le_pow_left₀ hMj_nn hM_le 2
        _ = (64 * (L ^ 6 / μ ^ 2) * (τ_max : ℝ) ^ 2) *
              (Optimization.delayedWindowMax r ((j : ℤ) - 2 * (τ_max : ℤ)) (j : ℤ)) ^ 2 := by
            ring
    have hw_sq := delayedWindowMax_sq_le (r := r)
      (a := (j : ℤ) - 2 * (τ_max : ℤ)) (b := (j : ℤ)) (by omega) (fun _ ↦ norm_nonneg _)
    have hcast_win :
        Optimization.delayedWindowMax (fun t ↦ r t ^ 2) ((j : ℤ) - 2 * (τ_max : ℤ)) (j : ℤ) =
          Optimization.delayedWindowMax W ((j : ℤ) - ((2 * τ_max : ℕ) : ℤ)) j := by
      have ha : (j : ℤ) - 2 * (τ_max : ℤ) = (j : ℤ) - ((2 * τ_max : ℕ) : ℤ) := by
        push_cast; ring
      rw [ha]
    calc 12 * Mj ^ 2
        ≤ 12 * ((64 * (L ^ 6 / μ ^ 2) * (τ_max : ℝ) ^ 2) *
            (Optimization.delayedWindowMax r ((j : ℤ) - 2 * (τ_max : ℤ)) (j : ℤ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hM_sq_le (by norm_num)
      _ ≤ 12 * ((64 * (L ^ 6 / μ ^ 2) * (τ_max : ℝ) ^ 2) *
            Optimization.delayedWindowMax (fun t ↦ r t ^ 2)
              ((j : ℤ) - 2 * (τ_max : ℤ)) (j : ℤ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hw_sq (by positivity)) (by norm_num)
      _ = C * Optimization.delayedWindowMax W ((j : ℤ) - ((2 * τ_max : ℕ) : ℤ)) j := by
          rw [hcast_win]
          dsimp only [C]
          ring
  have hcomb :
      ‖zj1 - zStar‖ ^ 2 - (1 - α * μ) * ‖zj - zStar‖ ^ 2 ≤ 12 * α ^ 2 * Mj ^ 2 := by
    have hmul_norm :
        α ^ 2 * ‖saddleOp gx gy zdel‖ ^ 2 ≤
          2 * α ^ 2 * ‖saddleOp gx gy zj‖ ^ 2 + 2 * α ^ 2 * ‖ej‖ ^ 2 := by
      calc α ^ 2 * ‖saddleOp gx gy zdel‖ ^ 2
          ≤ α ^ 2 * (2 * ‖saddleOp gx gy zj‖ ^ 2 + 2 * ‖ej‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hnorm_split (sq_nonneg α)
        _ = 2 * α ^ 2 * ‖saddleOp gx gy zj‖ ^ 2 + 2 * α ^ 2 * ‖ej‖ ^ 2 := by ring
    have hexp_lhs :
        ‖zj1 - zStar‖ ^ 2 - (1 - α * μ) * ‖zj - zStar‖ ^ 2 =
          ‖zj1 - zStar‖ ^ 2 - ‖zj - zStar‖ ^ 2 + α * μ * ‖zj - zStar‖ ^ 2 := by ring
    have hstep_exp :
        ‖zj1 - zStar‖ ^ 2 - ‖zj - zStar‖ ^ 2 =
          -(2 * α * ⟪saddleOp gx gy zj, zj - zStar⟫_ℝ) +
            2 * α * ⟪ej, zj - zStar⟫_ℝ +
            α ^ 2 * ‖saddleOp gx gy zdel‖ ^ 2 := by
      rw [hstep_sq, hinner_split]
      ring
    rw [hexp_lhs]
    linarith only [hstep_exp, hmul_norm, hfj, hpj_step]
  have hq_win :
      12 * α ^ 2 * Mj ^ 2 ≤
        (α ^ 2 * C) * Optimization.delayedWindowMax W ((j : ℤ) - ((2 * τ_max : ℕ) : ℤ)) j := by
    calc 12 * α ^ 2 * Mj ^ 2
        = α ^ 2 * (12 * Mj ^ 2) := by ring
      _ ≤ α ^ 2 *
            (C * Optimization.delayedWindowMax W ((j : ℤ) - ((2 * τ_max : ℕ) : ℤ)) j) :=
          mul_le_mul_of_nonneg_left hMj_sq (sq_nonneg α)
      _ = (α ^ 2 * C) * Optimization.delayedWindowMax W ((j : ℤ) - ((2 * τ_max : ℕ) : ℤ)) j := by
          ring
  change ‖zj1 - zStar‖ ^ 2 ≤
    (1 - α * μ) * ‖zj - zStar‖ ^ 2 +
      (α ^ 2 * C) * Optimization.delayedWindowMax W ((j : ℤ) - ((2 * τ_max : ℕ) : ℤ)) j
  linarith only [hcomb, hq_win]

/-- Linear convergence of Delayed Gradient Descent-Ascent (`DGDA`) to the unique saddle point
`(xStar, yStar)` under partial `L`-smoothness, `μ`-strong convexity–strong concavity, and
uniformly bounded delays `τ k ≤ τ_max` (`1 ≤ τ_max`) with step-size
`α = μ ^ 3 / (1536 * L ^ 6 * τ_max ^ 2)`. -/
theorem dgda_theorem3 {m n : ℕ} {f : Euclid m → Euclid n → ℝ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n}
    {L μ α : ℝ} {τ : ℕ → ℕ} {τ_max : ℕ} {z₁ : JointEuclid m n}
    {xStar : Euclid m} {yStar : Euclid n}
    (hgrad : HasPartialGrads f gx gy) (hL : SatisfiesAssumption2 gx gy L)
    (hμ : SatisfiesAssumption3 f μ) (hτ : IsBoundedDelaySeq τ τ_max)
    (hsp : _root_.IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    (hα : α = μ ^ 3 / (1536 * L ^ 6 * (τ_max : ℝ) ^ 2))
    {k : ℕ} (hk : 1 ≤ k) :
    ‖dgdaSeq gx gy α τ z₁ (k : ℤ) - mkJoint xStar yStar‖ ≤
      (1 - μ ^ 4 / (3072 * L ^ 6 * (τ_max : ℝ) ^ 2)) ^ (((k : ℝ) - 1) / (6 * (τ_max : ℝ))) *
        ‖z₁ - mkJoint xStar yStar‖ := by
  by_cases hmn : m = 0 ∧ n = 0
  · rcases hmn with ⟨rfl, rfl⟩
    have hsub : Subsingleton (JointEuclid 0 0) :=
      Subsingleton.intro fun a b ↦ by
        rw [WithLp.ext_iff]
        ext i <;> exact i.elim0
    have hzero : dgdaSeq gx gy α τ z₁ (k : ℤ) - mkJoint xStar yStar = 0 :=
      Subsingleton.elim _ _
    have hzero₁ : z₁ - mkJoint xStar yStar = 0 :=
      Subsingleton.elim _ _
    rw [hzero, hzero₁, norm_zero, mul_zero]
  · have hμ_le_L : μ ≤ L := mu_le_L_of_not_both_zero hgrad hL hμ hmn
    have hL_gt1 : 1 < L := (satisfiesAssumption2_iff.mp hL).1
    have hL_pos : 0 < L := by linarith only [hL_gt1]
    have hμ_pos : 0 < μ := hμ.1
    have hτ_ge1 : (1 : ℝ) ≤ (τ_max : ℝ) := by exact_mod_cast hτ.1
    have hα_pos : 0 < α := by
      rw [hα]
      positivity
    have hα_nn : 0 ≤ α := hα_pos.le
    have hL_sq_ge1 : 1 ≤ L ^ 2 := by nlinarith only [hL_gt1]
    have hτ_sq_ge1 : 1 ≤ (τ_max : ℝ) ^ 2 := by nlinarith only [hτ_ge1]
    have hμ_sq_le : μ ^ 2 ≤ L ^ 2 := by nlinarith only [hμ_pos, hμ_le_L]
    have hα_upper : α ≤ μ / (8 * L ^ 2) := by
      rw [hα, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : μ ^ 3 ≤ μ * (L ^ 4 * (τ_max : ℝ) ^ 2) := by
        calc μ ^ 3 = μ * μ ^ 2 := by ring
          _ ≤ μ * (L ^ 2 * 1 * 1) :=
              mul_le_mul_of_nonneg_left (by nlinarith only [hμ_sq_le]) hμ_pos.le
          _ ≤ μ * (L ^ 2 * L ^ 2 * (τ_max : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (by nlinarith only [hL_sq_ge1, hτ_sq_ge1]) hμ_pos.le
          _ = μ * (L ^ 4 * (τ_max : ℝ) ^ 2) := by ring
      have h2 : 8 * (μ ^ 3 * L ^ 2) ≤ 1536 * (μ * (L ^ 6 * (τ_max : ℝ) ^ 2)) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * L ^ 2)
        have hpos_rhs : 0 ≤ μ * (L ^ 6 * (τ_max : ℝ) ^ 2) := by positivity
        linarith only [hmul, hpos_rhs]
      linarith only [h2]
    have hα_le_one : α ≤ 1 := by
      have hdiv : μ / (8 * L ^ 2) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hL_gt1, hL_sq_ge1, hμ_le_L]
      linarith only [hα_upper, hdiv]
    let zStar : JointEuclid m n := mkJoint xStar yStar
    let r : ℤ → ℝ := fun t ↦ ‖dgdaSeq gx gy α τ z₁ t - zStar‖
    let W : ℤ → ℝ := fun t ↦ r t ^ 2
    let C : ℝ := 768 * (L ^ 6 / μ ^ 2) * (τ_max : ℝ) ^ 2
    let p : ℝ := 1 - α * μ
    let q : ℝ := α ^ 2 * C
    have hp_nn : 0 ≤ p := by
      dsimp only [p]
      have hαμ : α * μ ≤ 1 / 8 := by
        calc α * μ ≤ (μ / (8 * L ^ 2)) * μ := mul_le_mul_of_nonneg_right hα_upper hμ_pos.le
          _ = μ ^ 2 / (8 * L ^ 2) := by ring
          _ ≤ L ^ 2 / (8 * L ^ 2) := div_le_div_of_nonneg_right hμ_sq_le (by positivity)
          _ = 1 / 8 := by field_simp
      linarith only [hαμ]
    have hq_nn : 0 ≤ q := by
      dsimp only [q, C]
      positivity
    have hpq_eq : p + q = 1 - μ ^ 4 / (3072 * L ^ 6 * (τ_max : ℝ) ^ 2) := by
      dsimp only [p, q, C]
      rw [hα]
      field_simp
      ring
    have hpq_lt1 : p + q < 1 := by
      rw [hpq_eq]
      have hterm_pos : 0 < μ ^ 4 / (3072 * L ^ 6 * (τ_max : ℝ) ^ 2) := by positivity
      linarith only [hterm_pos]
    have hpq_nn : 0 ≤ p + q := add_nonneg hp_nn hq_nn
    have hM_le : 1 + ((2 * τ_max : ℕ) : ℝ) ≤ 3 * (τ_max : ℝ) := by
      push_cast
      linarith only [hτ_ge1]
    have hW_bound := Optimization.delayedMaxRecurrence_oneBased_le
      (W := W) (p := p) (q := q) (dMax := 2 * τ_max) (d := fun _ ↦ 2 * τ_max)
      (fun t ht ↦ by
        dsimp only [W, r]
        rw [dgdaSeq_of_le_one ht, dgdaSeq_of_le_one le_rfl])
      (fun j _ ↦ sq_nonneg _)
      hp_nn hq_nn hpq_lt1
      (by have := hτ.1; omega)
      (fun _ _ ↦ le_rfl)
      (fun _ hj ↦ dgda_sq_err_recurrence hgrad hL hμ hτ hsp hμ_le_L hα_nn hα_upper hα_le_one hj)
      hM_le hk
    rw [hpq_eq] at hW_bound
    have hr1 : r 1 = ‖z₁ - zStar‖ := by
      dsimp only [r]
      rw [dgdaSeq_of_le_one le_rfl]
    have hW1 : W 1 = ‖z₁ - zStar‖ ^ 2 := by
      dsimp only [W]
      rw [hr1]
    rw [hW1] at hW_bound
    have hsqrt := Real.sqrt_le_sqrt hW_bound
    rw [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_mul (Real.rpow_nonneg (hpq_eq ▸ hpq_nn) _),
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
    have hrpow_half :
        Real.sqrt ((1 - μ ^ 4 / (3072 * L ^ 6 * (τ_max : ℝ) ^ 2)) ^
            (((k : ℝ) - 1) / (3 * (τ_max : ℝ)))) =
          (1 - μ ^ 4 / (3072 * L ^ 6 * (τ_max : ℝ) ^ 2)) ^
            (((k : ℝ) - 1) / (6 * (τ_max : ℝ))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hpq_eq ▸ hpq_nn)]
      congr 1
      ring
    rw [hrpow_half] at hsqrt
    exact hsqrt

/-! ### 4. Intended-Domain Quadratic Saddle-Point Witness -/

/-- Non-degenerate `m = 2, n = 2` strongly convex–strongly concave quadratic saddle-point
witness `f(x, y) = ‖x‖ ^ 2 + ⟪x, y⟫_ℝ - ‖y‖ ^ 2` (`μ = 2`, `L = 3`, `τ_max = 1`, `z^* = 0`)
verifying joint satisfiability of all hypotheses and the linear convergence bound of
`dgda_theorem3`. -/
theorem dgda_theorem3_intended_domain_witness :
    let f : Euclid 2 → Euclid 2 → ℝ := fun x y ↦ ‖x‖ ^ 2 + ⟪x, y⟫_ℝ - ‖y‖ ^ 2
    let gx : Euclid 2 → Euclid 2 → Euclid 2 := fun x y ↦ (2 : ℝ) • x + y
    let gy : Euclid 2 → Euclid 2 → Euclid 2 := fun x y ↦ x - (2 : ℝ) • y
    let α : ℝ := (2 : ℝ) ^ 3 / (1536 * (3 : ℝ) ^ 6 * ((1 : ℕ) : ℝ) ^ 2)
    HasPartialGrads f gx gy ∧
      SatisfiesAssumption2 gx gy 3 ∧
      SatisfiesAssumption3 f 2 ∧
      IsBoundedDelaySeq (fun _ ↦ 1) 1 ∧
      _root_.IsSaddlePointOn Set.univ Set.univ f 0 0 ∧
      ∀ (z₁ : JointEuclid 2 2) (k : ℕ), 1 ≤ k →
        ‖dgdaSeq gx gy α (fun _ ↦ 1) z₁ (k : ℤ) - mkJoint (0 : Euclid 2) (0 : Euclid 2)‖ ≤
          (1 - (2 : ℝ) ^ 4 / (3072 * (3 : ℝ) ^ 6 * ((1 : ℕ) : ℝ) ^ 2)) ^
            (((k : ℝ) - 1) / (6 * ((1 : ℕ) : ℝ))) *
            ‖z₁ - mkJoint (0 : Euclid 2) (0 : Euclid 2)‖ := by
  dsimp only
  let f : Euclid 2 → Euclid 2 → ℝ := fun x y ↦ ‖x‖ ^ 2 + ⟪x, y⟫_ℝ - ‖y‖ ^ 2
  let gx : Euclid 2 → Euclid 2 → Euclid 2 := fun x y ↦ (2 : ℝ) • x + y
  let gy : Euclid 2 → Euclid 2 → Euclid 2 := fun x y ↦ x - (2 : ℝ) • y
  let α : ℝ := (2 : ℝ) ^ 3 / (1536 * (3 : ℝ) ^ 6 * ((1 : ℕ) : ℝ) ^ 2)
  have hsq_fderiv : ∀ u : Euclid 2, HasFDerivAt (fun w : Euclid 2 ↦ ‖w‖ ^ 2)
      (innerSL ℝ ((2 : ℝ) • u)) u := by
    intro u
    have h := (hasStrictFDerivAt_norm_sq u).hasFDerivAt
    refine h.congr_fderiv ?_
    ext w
    simp [innerSL_apply_apply]
  have hgrad : HasPartialGrads f gx gy := by
    rw [hasPartialGrads_iff]
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · have hlin : HasFDerivAt (fun x' : Euclid 2 ↦ ⟪y, x'⟫_ℝ) (innerSL ℝ y) x :=
        (innerSL ℝ y).hasFDerivAt
      have hcomm : (fun x' : Euclid 2 ↦ ⟪y, x'⟫_ℝ) = (fun x' : Euclid 2 ↦ ⟪x', y⟫_ℝ) :=
        funext fun x' ↦ real_inner_comm x' y
      rw [hcomm] at hlin
      have hadd := ((hsq_fderiv x).add hlin).sub_const (‖y‖ ^ 2)
      refine hadd.congr_fderiv ?_
      ext w
      simp [gx]
    · have hlin : HasFDerivAt (fun y' : Euclid 2 ↦ ⟪x, y'⟫_ℝ) (innerSL ℝ x) y :=
        (innerSL ℝ x).hasFDerivAt
      have hfun : (fun y' : Euclid 2 ↦ f x y') =
          fun y' : Euclid 2 ↦ (‖x‖ ^ 2 + ⟪x, y'⟫_ℝ) - ‖y'‖ ^ 2 := rfl
      rw [hfun]
      have hsub := ((hlin.const_add (‖x‖ ^ 2)).sub (hsq_fderiv y))
      refine hsub.congr_fderiv ?_
      ext w
      simp [gy, sub_eq_add_neg]
  have hL : SatisfiesAssumption2 gx gy 3 := by
    rw [satisfiesAssumption2_iff]
    refine ⟨by norm_num, fun x₁ x₂ y₁ y₂ ↦ ⟨?_, ?_⟩⟩
    · have hdiff : gx x₁ y₁ - gx x₂ y₂ = (2 : ℝ) • (x₁ - x₂) + (y₁ - y₂) := by
        dsimp only [gx]; module
      rw [hdiff]
      calc ‖(2 : ℝ) • (x₁ - x₂) + (y₁ - y₂)‖
          ≤ ‖(2 : ℝ) • (x₁ - x₂)‖ + ‖y₁ - y₂‖ := norm_add_le _ _
        _ = 2 * ‖x₁ - x₂‖ + ‖y₁ - y₂‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ 3 * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
            linarith [norm_nonneg (x₁ - x₂), norm_nonneg (y₁ - y₂)]
    · have hdiff : gy x₁ y₁ - gy x₂ y₂ = (x₁ - x₂) - (2 : ℝ) • (y₁ - y₂) := by
        dsimp only [gy]; module
      rw [hdiff]
      calc ‖(x₁ - x₂) - (2 : ℝ) • (y₁ - y₂)‖
          ≤ ‖x₁ - x₂‖ + ‖(2 : ℝ) • (y₁ - y₂)‖ := norm_sub_le _ _
        _ = ‖x₁ - x₂‖ + 2 * ‖y₁ - y₂‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ 3 * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
            linarith [norm_nonneg (x₁ - x₂), norm_nonneg (y₁ - y₂)]
  have hμ : SatisfiesAssumption3 f 2 := by
    rw [satisfiesAssumption3_iff_firstOrder_quad hgrad]
    refine ⟨by norm_num, fun x₁ x₂ y ↦ ?_, fun x y₁ y₂ ↦ ?_⟩
    · dsimp only [f, gx]
      have hsq := norm_sub_sq_real x₂ x₁
      have hinner : ⟪(2 : ℝ) • x₁ + y, x₂ - x₁⟫_ℝ =
          2 * ⟪x₁, x₂⟫_ℝ - 2 * ‖x₁‖ ^ 2 + ⟪x₂, y⟫_ℝ - ⟪x₁, y⟫_ℝ := by
        rw [inner_add_left, inner_smul_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_comm y x₂, real_inner_comm y x₁]
        simp only [conj_trivial]
        ring
      have hcomm : ⟪x₂, x₁⟫_ℝ = ⟪x₁, x₂⟫_ℝ := real_inner_comm x₁ x₂
      linarith
    · dsimp only [f, gy]
      have hsq := norm_sub_sq_real y₂ y₁
      have hinner : ⟪x - (2 : ℝ) • y₁, y₂ - y₁⟫_ℝ =
          ⟪x, y₂⟫_ℝ - ⟪x, y₁⟫_ℝ - 2 * ⟪y₁, y₂⟫_ℝ + 2 * ‖y₁‖ ^ 2 := by
        rw [inner_sub_left, inner_smul_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq]
        simp only [conj_trivial]
        ring
      have hcomm : ⟪y₂, y₁⟫_ℝ = ⟪y₁, y₂⟫_ℝ := real_inner_comm y₁ y₂
      linarith
  have hτ : IsBoundedDelaySeq (fun _ ↦ 1) 1 := ⟨le_rfl, fun _ _ ↦ le_rfl⟩
  have hsp : _root_.IsSaddlePointOn Set.univ Set.univ f 0 0 := by
    intro x _ y _
    dsimp only [f]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      inner_zero_left, inner_zero_right, add_zero, sub_zero, zero_sub]
    linarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  exact ⟨hgrad, hL, hμ, hτ, hsp, fun z₁ k hk ↦
    dgda_theorem3 hgrad hL hμ hτ hsp rfl hk⟩

end Papers.arxiv_2307_06886
