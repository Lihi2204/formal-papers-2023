module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Ahbli, "New results on the
   associated Meixner, Charlier, Laguerre, and Krawtchouk polynomials", arXiv:2306.05371 (v1),
   https://arxiv.org/abs/2306.05371. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05371.AssocMeixnerRep
public import Papers.arxiv_2306_05371.BivariateHypergeom

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Quadratic `${}_2F_1` Representation of Associated Meixner Polynomials and Finite `${}_4F_3(1)`

This module formalizes under standard Lean axioms the quadratic Gauss `${}_2F_1` cross-product
representation of associated Meixner polynomials and the resulting finite `${}_4F_3(1)` summation
formulas from Section 2 (with Section 7 proofs) of Khalid Ahbli, *New results on the associated
Meixner, Charlier, Laguerre, and Krawtchouk polynomials* (`arXiv:2306.05371v1`), together with
concrete real counterexamples documenting the non-integer parameter and convergence conditions.

## Main declarations

* `Papers.«arxiv-2306.05371».eval_assocMeixnerPoly_eq_quadratic_ordinaryHypergeometric`:
  quadratic Gauss `${}_2F_1` cross-product representation of $\mathscr{M}_n(x; \beta, c, \gamma)$
  at $\tilde{c} = (c - 1) / c$ when $|\tilde{c}| < 1$ and $\beta \notin \mathbb{Z}$.
* `Papers.«arxiv-2306.05371».sum_terminating4F3One_eq_quadratic_ordinaryHypergeometric`,
  `Papers.«arxiv-2306.05371».sum_generalized_four_three_eq_quadratic_ordinaryHypergeometric`,
  `Papers.«arxiv-2306.05371».sum_terminatingGeneralized_three_two_eq_ordinaryHypergeometric`,
  `Papers.«arxiv-2306.05371».sum_generalized_three_two_eq_ordinaryHypergeometric`,
  `Papers.«arxiv-2306.05371».sum_terminating4F3One_at_zero_eq_three_two`:
  finite sum of terminating `${}_4F_3(1)` in terms of `${}_2F_1(t)` cross-products and its
  $y = 1$ and $t = 0$ specializations.
* `Papers.«arxiv-2306.05371».sum_fin_4F3_neg_int_diff_pole_counterexample`,
  `Papers.«arxiv-2306.05371».assocMeixner_quadratic_2F1_diverges_counterexample`:
  concrete real counterexamples for negative-integer $b - a$ poles and $|(c - 1)/c| \ge 1$.

## Source correspondence

Source file: `main.tex` (`arXiv:2306.05371v1`), Sections 2 and 7.
-/

public section

namespace Papers.arxiv_2306_05371

open Filter Finset Polynomial
open scoped Nat Topology

section QuadraticAndSum4F3

private lemma beta_nonint_shifts {β : ℝ} (hβ : ∀ k : ℤ, β ≠ k) :
    β - 1 ≠ 0 ∧ (∀ m : ℕ, β + (m : ℝ) ≠ 0) ∧ (∀ m : ℕ, 2 - β + (m : ℝ) ≠ 0) := by
  refine ⟨fun h ↦ hβ 1 (by push_cast; linarith), fun m h ↦ hβ (-(m : ℤ)) (by push_cast; linarith),
    fun m h ↦ hβ ((m : ℤ) + 2) (by push_cast; linarith)⟩

private lemma hasDerivAt_one_sub_rpow_Ioo (α : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun w : ℝ ↦ (1 - w) ^ α) (-α * (1 - z) ^ (α - 1)) z := by
  have h1z : 0 < 1 - z := sub_pos.mpr hz.2
  have hd : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) z :=
    ((hasDerivAt_id' z).const_sub (1 : ℝ)).congr_deriv (by ring)
  exact ((Real.hasDerivAt_rpow_const (p := α) (Or.inl h1z.ne')).comp z hd).congr_deriv (by ring)

private lemma mul_rpow_sub_one_pos {u : ℝ} (hu : 0 < u) (α : ℝ) :
    u * u ^ (α - 1) = u ^ α := by
  simpa [add_sub_cancel] using (Real.rpow_add hu 1 (α - 1)).symm

private lemma deriv_deriv_ordinaryHypergeometric_Ioo (a b : ℝ) {σ z : ℝ}
    (hσ : ∀ m : ℕ, σ + (m : ℝ) ≠ 0) (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    DifferentiableAt ℝ (deriv (ordinaryHypergeometric a b σ)) z := by
  have hnorm : ‖z‖ < 1 := by rw [Real.norm_eq_abs]; exact abs_lt.mpr hz
  have hσ1 : ∀ m : ℕ, (σ + 1) + (m : ℝ) ≠ 0 := fun m ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hσ (m + 1)
  have heq : deriv (ordinaryHypergeometric a b σ) =ᶠ[𝓝 z]
      fun w ↦ a * b / σ * ordinaryHypergeometric (a + 1) (b + 1) (σ + 1) w := by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
    exact deriv_ordinaryHypergeometric a b hσ (by rw [Real.norm_eq_abs]; exact abs_lt.mpr hw)
  exact (((hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hσ1 hnorm).const_mul
    (a * b / σ)).congr_of_eventuallyEq heq).differentiableAt

private lemma ordinaryHypergeometric_shift_second_eq_sub_deriv (u b : ℝ) {σ z : ℝ}
    (hσ : ∀ m : ℕ, σ + (m : ℝ) ≠ 0) (hz : |z| < 1) :
    (-b) * ordinaryHypergeometric u (b + 1) σ z =
      (-b) * ordinaryHypergeometric u b σ z -
        z * deriv (ordinaryHypergeometric u b σ) z := by
  have hnorm : ‖z‖ < 1 := by rwa [Real.norm_eq_abs]
  have hσ0 : σ ≠ 0 := by simpa using hσ 0
  rw [deriv_ordinaryHypergeometric u b hσ hnorm]
  have hL := (hasSum_ordinaryHypergeometric u (b + 1) σ hnorm).mul_left (-b)
  have hR1 := (hasSum_ordinaryHypergeometric u b σ hnorm).mul_left (-b)
  have hR2 : HasSum (fun n : ℕ ↦ if n = 0 then 0 else
      z * (u * b / σ * (ordinaryHypergeometricCoefficient (u + 1) (b + 1) (σ + 1) (n - 1) *
        z ^ (n - 1))))
      (z * (u * b / σ * ordinaryHypergeometric (u + 1) (b + 1) (σ + 1) z)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
      Nat.add_sub_cancel]
    exact ((hasSum_ordinaryHypergeometric (u + 1) (b + 1) (σ + 1) hnorm).mul_left
      (u * b / σ)).mul_left z
  refine hL.unique ((hR1.sub hR2).congr_fun fun n ↦ ?_)
  cases n with
  | zero => simp [ordinaryHypergeometricCoefficient]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hσm : (ascPochhammer ℝ m).eval (σ + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
      exact hσ (j + 1) (by push_cast; linear_combination hj)
    have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hb_rel : b * (ascPochhammer ℝ (m + 1)).eval (b + 1) =
        (ascPochhammer ℝ m).eval b * (b + (m : ℝ)) * (b + 1 + (m : ℝ)) := by
      rw [← Hypergeometric.ascPochhammer_eval_succ_left (m + 1) b,
        ascPochhammer_succ_eval (m + 1) b, ascPochhammer_succ_eval m b]
      push_cast; ring
    have hb_rhs : b * (ascPochhammer ℝ m).eval (b + 1) =
        (ascPochhammer ℝ m).eval b * (b + (m : ℝ)) := by
      rw [← Hypergeometric.ascPochhammer_eval_succ_left m b, ascPochhammer_succ_eval m b]
    simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    rw [Hypergeometric.ascPochhammer_eval_succ_left m u,
      Hypergeometric.ascPochhammer_eval_succ_left m σ,
      ascPochhammer_succ_eval m b]
    have hb_lhs : -b * ((((m : ℝ) + 1) * (m ! : ℝ))⁻¹ *
          (u * (ascPochhammer ℝ m).eval (u + 1)) *
          (ascPochhammer ℝ (m + 1)).eval (b + 1) * (σ * (ascPochhammer ℝ m).eval (σ + 1))⁻¹ *
          z ^ (m + 1)) =
        -((b * (ascPochhammer ℝ (m + 1)).eval (b + 1)) *
          ((((m : ℝ) + 1) * (m ! : ℝ))⁻¹ * (u * (ascPochhammer ℝ m).eval (u + 1)) *
            (σ * (ascPochhammer ℝ m).eval (σ + 1))⁻¹ * z ^ (m + 1))) := by ring
    have hb_rhs' : z * (u * b / σ * (((m ! : ℝ)⁻¹ * (ascPochhammer ℝ m).eval (u + 1) *
          (ascPochhammer ℝ m).eval (b + 1) * ((ascPochhammer ℝ m).eval (σ + 1))⁻¹) * z ^ m)) =
        (b * (ascPochhammer ℝ m).eval (b + 1)) *
          (z * (u / σ * (((m ! : ℝ)⁻¹ * (ascPochhammer ℝ m).eval (u + 1) *
            ((ascPochhammer ℝ m).eval (σ + 1))⁻¹) * z ^ m))) := by ring
    rw [hb_lhs, hb_rhs', hb_rel, hb_rhs, pow_succ]
    field_simp [hσ0, hσm, hmf, hm1]; ring

private lemma quadratic_ordinaryHypergeometric_base_zero (γ x : ℝ) {β z : ℝ}
    (hβ : ∀ k : ℤ, β ≠ k) (hz : |z| < 1) :
    (1 / (β - 1)) *
      ((γ + β - 1) * ordinaryHypergeometric (x + 1) γ (2 - β) z *
          ordinaryHypergeometric (-x) (-γ) β z -
        γ * ordinaryHypergeometric (x + β) (γ + β - 1) β z *
          ordinaryHypergeometric (1 - β - x) (1 - γ - β) (2 - β) z) = 1 := by
  obtain ⟨hβ1, hβ_pos, h2β_pos⟩ := beta_nonint_shifts hβ
  let α : ℝ := 1 - β - x - γ
  let v₁ : ℝ → ℝ := ordinaryHypergeometric (-x) (-γ) β
  let v₂ : ℝ → ℝ := ordinaryHypergeometric (1 - β - x) (1 - γ - β) (2 - β)
  let H : ℝ → ℝ := fun w ↦
    (β - 1) * (v₁ w * v₂ w) + w * (deriv v₁ w * v₂ w - v₁ w * deriv v₂ w)
  let W : ℝ → ℝ := fun w ↦ (1 - w) ^ α * H w
  have hW_deriv : ∀ w ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt W 0 w := fun w hw ↦ by
    have hnorm : ‖w‖ < 1 := by rw [Real.norm_eq_abs]; exact abs_lt.mpr hw
    have h1w_pos : 0 < 1 - w := sub_pos.mpr hw.2
    have hv₁ : DifferentiableAt ℝ v₁ w :=
      (hasDerivAt_ordinaryHypergeometric (-x) (-γ) hβ_pos hnorm).differentiableAt
    have hv₁' : DifferentiableAt ℝ (deriv v₁) w :=
      deriv_deriv_ordinaryHypergeometric_Ioo (-x) (-γ) hβ_pos hw
    have hv₂ : DifferentiableAt ℝ v₂ w :=
      (hasDerivAt_ordinaryHypergeometric (1 - β - x) (1 - γ - β) h2β_pos hnorm).differentiableAt
    have hv₂' : DifferentiableAt ℝ (deriv v₂) w :=
      deriv_deriv_ordinaryHypergeometric_Ioo (1 - β - x) (1 - γ - β) h2β_pos hw
    have hH : HasDerivAt H
        (β * deriv v₁ w * v₂ w + (β - 2) * v₁ w * deriv v₂ w +
          w * (deriv (deriv v₁) w * v₂ w - v₁ w * deriv (deriv v₂) w)) w := by
      have hp1 : HasDerivAt (fun t ↦ (β - 1) * (v₁ t * v₂ t))
          ((β - 1) * (deriv v₁ w * v₂ w + v₁ w * deriv v₂ w)) w :=
        (hv₁.hasDerivAt.mul hv₂.hasDerivAt).const_mul (β - 1)
      have hwr : HasDerivAt (fun t ↦ deriv v₁ t * v₂ t - v₁ t * deriv v₂ t)
          (deriv (deriv v₁) w * v₂ w - v₁ w * deriv (deriv v₂) w) w :=
        ((hv₁'.hasDerivAt.mul hv₂.hasDerivAt).sub
          (hv₁.hasDerivAt.mul hv₂'.hasDerivAt)).congr_deriv (by ring)
      exact (hp1.add ((hasDerivAt_id' w).mul hwr)).congr_deriv (by ring)
    have hode₁ := ordinaryHypergeometric_ode (-x) (-γ) hβ_pos hnorm
    have hode₂ := ordinaryHypergeometric_ode (1 - β - x) (1 - γ - β) h2β_pos hnorm
    refine ((hasDerivAt_one_sub_rpow_Ioo α hw).mul hH).congr_deriv ?_
    change -α * (1 - w) ^ (α - 1) * H w +
      (1 - w) ^ α * (β * deriv v₁ w * v₂ w + (β - 2) * v₁ w * deriv v₂ w +
        w * (deriv (deriv v₁) w * v₂ w - v₁ w * deriv (deriv v₂) w)) = 0
    rw [← mul_rpow_sub_one_pos h1w_pos α]
    dsimp only [H, v₁, v₂, α] at hode₁ hode₂ ⊢
    linear_combination (1 - w) ^ (1 - β - x - γ - 1) * (v₂ w * hode₁ - v₁ w * hode₂)
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun w hw ↦ (hW_deriv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hW_deriv w hw).deriv)
  have hW0 : W 0 = β - 1 := by
    dsimp only [W, H, v₁, v₂]
    simp [ordinaryHypergeometric_zero]
  have hWz : W z = β - 1 :=
    (hC z (abs_lt.mp hz)).trans ((hC 0 ⟨by norm_num, by norm_num⟩).symm.trans hW0)
  have heul₁ := Real.ordinaryHypergeometric_euler_transform (x + 1) γ h2β_pos hz
  have heul₂ := Real.ordinaryHypergeometric_euler_transform (x + β) (γ + β - 1) hβ_pos hz
  rw [show 2 - β - (x + 1) - γ = α by dsimp [α]; ring,
    show 2 - β - (x + 1) = 1 - β - x by ring,
    show 2 - β - γ = 2 - γ - β by ring] at heul₁
  rw [show β - (x + β) - (γ + β - 1) = α by dsimp [α]; ring,
    show β - (x + β) = -x by ring,
    show β - (γ + β - 1) = 1 - γ by ring] at heul₂
  have hsh₁ := ordinaryHypergeometric_shift_second_eq_sub_deriv (-x) (-γ) hβ_pos hz
  have hsh₂ :=
    ordinaryHypergeometric_shift_second_eq_sub_deriv (1 - β - x) (1 - γ - β) h2β_pos hz
  rw [neg_neg, show -γ + 1 = 1 - γ by ring] at hsh₁
  rw [show -(1 - γ - β) = γ + β - 1 by ring,
    show 1 - γ - β + 1 = 2 - γ - β by ring] at hsh₂
  have hnum : (γ + β - 1) * ordinaryHypergeometric (x + 1) γ (2 - β) z *
        ordinaryHypergeometric (-x) (-γ) β z -
      γ * ordinaryHypergeometric (x + β) (γ + β - 1) β z *
        ordinaryHypergeometric (1 - β - x) (1 - γ - β) (2 - β) z = W z := by
    rw [heul₁, heul₂]
    dsimp only [W, H, v₁, v₂]
    linear_combination (1 - z) ^ α * v₁ z * hsh₂ - (1 - z) ^ α * v₂ z * hsh₁
  rw [hnum, hWz, one_div_mul_cancel hβ1]

private lemma ordinaryHypergeometric_contiguous_second (u b : ℝ) {σ z : ℝ}
    (hσ : ∀ m : ℕ, σ + (m : ℝ) ≠ 0) (hz : |z| < 1) :
    (σ - b) * ordinaryHypergeometric u (b - 1) σ z =
      ((σ - 2 * b) + (b - u) * z) * ordinaryHypergeometric u b σ z +
        b * (1 - z) * ordinaryHypergeometric u (b + 1) σ z := by
  have hnorm : ‖z‖ < 1 := by rwa [Real.norm_eq_abs]
  have hL := (hasSum_ordinaryHypergeometric u (b - 1) σ hnorm).mul_left (σ - b)
  have hR1 := (hasSum_ordinaryHypergeometric u b σ hnorm).mul_left (σ - 2 * b)
  have hR2 : HasSum (fun n : ℕ ↦ if n = 0 then 0 else
      ((b - u) * z) * (ordinaryHypergeometricCoefficient u b σ (n - 1) * z ^ (n - 1)))
      (((b - u) * z) * ordinaryHypergeometric u b σ z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
      Nat.add_sub_cancel]
    exact (hasSum_ordinaryHypergeometric u b σ hnorm).mul_left ((b - u) * z)
  have hR3 := (hasSum_ordinaryHypergeometric u (b + 1) σ hnorm).mul_left b
  have hR4 : HasSum (fun n : ℕ ↦ if n = 0 then 0 else
      (b * z) * (ordinaryHypergeometricCoefficient u (b + 1) σ (n - 1) * z ^ (n - 1)))
      ((b * z) * ordinaryHypergeometric u (b + 1) σ z) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [range_one, sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
      Nat.add_sub_cancel]
    exact (hasSum_ordinaryHypergeometric u (b + 1) σ hnorm).mul_left (b * z)
  have hcomb := (hR1.add hR2).add (hR3.sub hR4)
  rw [show (σ - 2 * b) * ordinaryHypergeometric u b σ z +
        ((b - u) * z) * ordinaryHypergeometric u b σ z +
        (b * ordinaryHypergeometric u (b + 1) σ z -
          (b * z) * ordinaryHypergeometric u (b + 1) σ z) =
      ((σ - 2 * b) + (b - u) * z) * ordinaryHypergeometric u b σ z +
        b * (1 - z) * ordinaryHypergeometric u (b + 1) σ z by ring] at hcomb
  refine hL.unique (hcomb.congr_fun fun n ↦ ?_)
  cases n with
  | zero => simp [ordinaryHypergeometricCoefficient]; ring
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hσm : (ascPochhammer ℝ m).eval σ ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
      exact hσ j (by linear_combination hj)
    have hσm1 : σ + (m : ℝ) ≠ 0 := hσ m
    have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hbm1 : (ascPochhammer ℝ (m + 1)).eval (b - 1) =
        (b - 1) * (ascPochhammer ℝ m).eval b := by
      rw [Hypergeometric.ascPochhammer_eval_succ_left m (b - 1), sub_add_cancel]
    have hbp1_m1 : b * (ascPochhammer ℝ (m + 1)).eval (b + 1) =
        (ascPochhammer ℝ m).eval b * (b + (m : ℝ)) * (b + 1 + (m : ℝ)) := by
      rw [← Hypergeometric.ascPochhammer_eval_succ_left (m + 1) b,
        ascPochhammer_succ_eval (m + 1) b, ascPochhammer_succ_eval m b]
      push_cast; ring
    have hbp1_m : b * (ascPochhammer ℝ m).eval (b + 1) =
        (ascPochhammer ℝ m).eval b * (b + (m : ℝ)) := by
      rw [← Hypergeometric.ascPochhammer_eval_succ_left m b, ascPochhammer_succ_eval m b]
    simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    rw [hbm1, ascPochhammer_succ_eval m u, ascPochhammer_succ_eval m σ,
      ascPochhammer_succ_eval m b]
    have hlhs_b : b * ((((m : ℝ) + 1) * (m ! : ℝ))⁻¹ * ((ascPochhammer ℝ m).eval u * (u + m)) *
          (ascPochhammer ℝ (m + 1)).eval (b + 1) *
          ((ascPochhammer ℝ m).eval σ * (σ + m))⁻¹ * z ^ (m + 1)) -
        b * z * (((m ! : ℝ)⁻¹ * (ascPochhammer ℝ m).eval u * (ascPochhammer ℝ m).eval (b + 1) *
          ((ascPochhammer ℝ m).eval σ)⁻¹) * z ^ m) =
        (b * (ascPochhammer ℝ (m + 1)).eval (b + 1)) *
          ((((m : ℝ) + 1) * (m ! : ℝ))⁻¹ * ((ascPochhammer ℝ m).eval u * (u + m)) *
            ((ascPochhammer ℝ m).eval σ * (σ + m))⁻¹ * z ^ (m + 1)) -
        (b * (ascPochhammer ℝ m).eval (b + 1)) *
          ((m ! : ℝ)⁻¹ * (ascPochhammer ℝ m).eval u *
            ((ascPochhammer ℝ m).eval σ)⁻¹ * z ^ (m + 1)) := by rw [pow_succ]; ring
    rw [hlhs_b, hbp1_m1, hbp1_m, pow_succ]
    field_simp [hσm, hσm1, hmf, hm1]; ring

/-- Unified three-term recurrence step for the weighted hypergeometric branch
`h m = (a + σ - 1)_{m+1} * K * ₂F₁(u, -m - a; σ | (c - 1) / c)`. -/
private lemma pochhammer_ordinaryHypergeometric_branch_recurrence (u a K : ℝ) {σ c : ℝ}
    (hc : c ≠ 0) (hz : |(c - 1) / c| < 1) (hσ : ∀ m : ℕ, σ + (m : ℝ) ≠ 0) (m : ℕ) :
    let z := (c - 1) / c
    let h : ℕ → ℝ := fun k ↦
      (ascPochhammer ℝ (k + 1)).eval (a + σ - 1) * K *
        ordinaryHypergeometric u (-(k : ℝ) - a) σ z
    c * h (m + 1) =
      ((c - 1) * (-u) + (c + 1) * ((m : ℝ) + a) + σ * c) * h m -
        ((m : ℝ) + a) * ((m : ℝ) + a + σ - 1) *
          (if m = 0 then K * ordinaryHypergeometric u (1 - a) σ z else h (m - 1)) := by
  intro z h
  have hcz : c * z = c - 1 := mul_div_cancel₀ (c - 1) hc
  have hc1z : c * (1 - z) = 1 := by dsimp [z] at *; linear_combination -hcz
  have hc_rel := ordinaryHypergeometric_contiguous_second u (-(m : ℝ) - a) hσ hz
  change (σ - (-(m : ℝ) - a)) * ordinaryHypergeometric u (-(m : ℝ) - a - 1) σ z =
    ((σ - 2 * (-(m : ℝ) - a)) + (-(m : ℝ) - a - u) * z) *
      ordinaryHypergeometric u (-(m : ℝ) - a) σ z +
    (-(m : ℝ) - a) * (1 - z) * ordinaryHypergeometric u (-(m : ℝ) - a + 1) σ z at hc_rel
  have hlin : c * ((σ - 2 * (-(m : ℝ) - a)) + (-(m : ℝ) - a - u) * z) =
      (c - 1) * (-u) + (c + 1) * ((m : ℝ) + a) + σ * c := by
    linear_combination (-(m : ℝ) - a - u) * hcz
  have hnext : h (m + 1) = (ascPochhammer ℝ (m + 1)).eval (a + σ - 1) * K *
      ((σ - (-(m : ℝ) - a)) * ordinaryHypergeometric u (-(m : ℝ) - a - 1) σ z) := by
    dsimp only [h]
    rw [ascPochhammer_succ_eval (m + 1) (a + σ - 1),
      show -(((m + 1 : ℕ) : ℝ)) - a = -(m : ℝ) - a - 1 by push_cast; ring,
      show a + σ - 1 + ((m + 1 : ℕ) : ℝ) = σ - (-(m : ℝ) - a) by push_cast; ring]
    ring
  rw [hnext]
  cases m with
  | zero =>
    simp only [↓reduceIte, Nat.cast_zero, neg_zero, zero_add, zero_sub] at hc_rel hlin ⊢
    dsimp only [h]
    simp only [zero_add, ascPochhammer_one, Polynomial.eval_X, Nat.cast_zero, neg_zero, zero_sub]
    rw [show -a + 1 = 1 - a by ring] at hc_rel
    linear_combination (a + σ - 1) * K * c * hc_rel +
      (a + σ - 1) * K * ordinaryHypergeometric u (-a) σ z * hlin -
      a * (a + σ - 1) * K * ordinaryHypergeometric u (1 - a) σ z * hc1z
  | succ r =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hpoch : (ascPochhammer ℝ (r + 1 + 1)).eval (a + σ - 1) =
        (ascPochhammer ℝ (r + 1)).eval (a + σ - 1) * (((r + 1 : ℕ) : ℝ) + a + σ - 1) := by
      rw [ascPochhammer_succ_eval (r + 1) (a + σ - 1)]; ring
    dsimp only [h]
    rw [show -(((r + 1 : ℕ) : ℝ)) - a + 1 = -(r : ℝ) - a by push_cast; ring] at hc_rel
    rw [hpoch]
    set P := (ascPochhammer ℝ (r + 1)).eval (a + σ - 1) * (((r + 1 : ℕ) : ℝ) + a + σ - 1)
    linear_combination P * K * c * hc_rel +
      P * K * ordinaryHypergeometric u (-(((r + 1 : ℕ) : ℝ)) - a) σ z * hlin -
      (ascPochhammer ℝ (r + 1)).eval (a + σ - 1) * K *
        ((((r + 1 : ℕ) : ℝ) + a) * (((r + 1 : ℕ) : ℝ) + a + σ - 1) *
          ordinaryHypergeometric u (-(r : ℝ) - a) σ z) * hc1z

/-- Quadratic Gauss `₂F₁` cross-product representation of the associated Meixner polynomial
`assocMeixnerPoly` when `c ≠ 0`, `|(c - 1) / c| < 1`, and `∀ k : ℤ, β ≠ k`. -/
theorem eval_assocMeixnerPoly_eq_quadratic_ordinaryHypergeometric (γ x : ℝ) {β c : ℝ} (n : ℕ)
    (hc : c ≠ 0) (hc_tilde : |(c - 1) / c| < 1) (hβ : ∀ k : ℤ, β ≠ k) :
    (assocMeixnerPoly ℝ β c γ n).eval x =
      (1 / (β - 1)) *
        ((ascPochhammer ℝ (n + 1)).eval (γ + β - 1) *
            ordinaryHypergeometric (x + 1) γ (2 - β) ((c - 1) / c) *
            ordinaryHypergeometric (-x) (-(n : ℝ) - γ) β ((c - 1) / c) -
          (ascPochhammer ℝ (n + 1)).eval γ *
            ordinaryHypergeometric (x + β) (γ + β - 1) β ((c - 1) / c) *
            ordinaryHypergeometric (1 - β - x) (-(n : ℝ) - γ - β + 1) (2 - β) ((c - 1) / c)) := by
  obtain ⟨_, hβ_pos, h2β_pos⟩ := beta_nonint_shifts hβ
  let z : ℝ := (c - 1) / c
  let K₁ : ℝ := ordinaryHypergeometric (x + 1) γ (2 - β) z
  let K₂ : ℝ := ordinaryHypergeometric (x + β) (γ + β - 1) β z
  let g₁ : ℕ → ℝ := fun m ↦
    (ascPochhammer ℝ (m + 1)).eval (γ + β - 1) * K₁ *
      ordinaryHypergeometric (-x) (-(m : ℝ) - γ) β z
  let g₂ : ℕ → ℝ := fun m ↦
    (ascPochhammer ℝ (m + 1)).eval ((γ + β - 1) + (2 - β) - 1) * K₂ *
      ordinaryHypergeometric (1 - β - x) (-(m : ℝ) - (γ + β - 1)) (2 - β) z
  let q : ℕ → ℝ := fun m ↦ (1 / (β - 1)) * (g₁ m - g₂ m)
  have htarget : (assocMeixnerPoly ℝ β c γ n).eval x = q n := by
    rw [assocMeixnerPoly_def]; symm
    have hq0 : q 0 = 1 := by
      dsimp only [q, g₁, g₂, K₁, K₂, z]
      simp only [zero_add, ascPochhammer_one, Polynomial.eval_X, Nat.cast_zero, neg_zero, zero_sub]
      rw [show (γ + β - 1) + (2 - β) - 1 = γ by ring,
        show -(γ + β - 1) = 1 - γ - β by ring]
      exact quadratic_ordinaryHypergeometric_base_zero γ x hβ hc_tilde
    refine eq_eval_threeTermPoly_of_recurrence (q := q) hq0 (fun _ _ ↦ hc) fun m _ ↦ ?_
    have hstep₁ := pochhammer_ordinaryHypergeometric_branch_recurrence (-x) γ K₁ hc hc_tilde
      hβ_pos m
    have hstep₂ := pochhammer_ordinaryHypergeometric_branch_recurrence (1 - β - x) (γ + β - 1) K₂
      hc hc_tilde h2β_pos m
    change c * g₁ (m + 1) =
      ((c - 1) * - -x + (c + 1) * ((m : ℝ) + γ) + β * c) * g₁ m -
        ((m : ℝ) + γ) * ((m : ℝ) + γ + β - 1) *
          (if m = 0 then K₁ * ordinaryHypergeometric (-x) (1 - γ) β z else g₁ (m - 1)) at hstep₁
    change c * g₂ (m + 1) =
      ((c - 1) * -(1 - β - x) + (c + 1) * ((m : ℝ) + (γ + β - 1)) + (2 - β) * c) * g₂ m -
        ((m : ℝ) + (γ + β - 1)) * ((m : ℝ) + (γ + β - 1) + (2 - β) - 1) *
          (if m = 0 then K₂ * ordinaryHypergeometric (1 - β - x) (1 - (γ + β - 1)) (2 - β) z
            else g₂ (m - 1)) at hstep₂
    have hcoef₂ : (c - 1) * -(1 - β - x) + (c + 1) * ((m : ℝ) + (γ + β - 1)) + (2 - β) * c =
        (c - 1) * x + (c + 1) * ((m : ℝ) + γ) + β * c := by ring
    have hd₂ : ((m : ℝ) + (γ + β - 1)) * ((m : ℝ) + (γ + β - 1) + (2 - β) - 1) =
        ((m : ℝ) + γ) * ((m : ℝ) + γ + β - 1) := by ring
    rw [neg_neg] at hstep₁
    rw [hcoef₂, hd₂] at hstep₂
    dsimp only [q]
    cases m with
    | zero =>
      simp only [↓reduceIte] at hstep₁ hstep₂ ⊢
      have heul₁ := Real.ordinaryHypergeometric_euler_transform (x + 1) γ h2β_pos hc_tilde
      have heul₂ := Real.ordinaryHypergeometric_euler_transform (x + β) (γ + β - 1) hβ_pos hc_tilde
      have hprev_eq : K₁ * ordinaryHypergeometric (-x) (1 - γ) β z =
          K₂ * ordinaryHypergeometric (1 - β - x) (1 - (γ + β - 1)) (2 - β) z := by
        dsimp only [K₁, K₂]
        rw [heul₁, heul₂,
          show 2 - β - (x + 1) - γ = 1 - β - x - γ by ring,
          show 2 - β - (x + 1) = 1 - β - x by ring,
          show 2 - β - γ = 1 - (γ + β - 1) by ring,
          show β - (x + β) - (γ + β - 1) = 1 - β - x - γ by ring,
          show β - (x + β) = -x by ring,
          show β - (γ + β - 1) = 1 - γ by ring]
        ring
      rw [hprev_eq] at hstep₁
      linear_combination (1 / (β - 1)) * (hstep₁ - hstep₂)
    | succ r =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        at hstep₁ hstep₂ ⊢
      linear_combination (1 / (β - 1)) * (hstep₁ - hstep₂)
  rw [htarget]
  dsimp only [q, g₁, g₂, K₁, K₂, z]
  rw [show (γ + β - 1) + (2 - β) - 1 = γ by ring,
    show -(n : ℝ) - (γ + β - 1) = -(n : ℝ) - γ - β + 1 by ring]

/-- Finite sum of terminating `₄F₃(1)` in terms of Gauss `₂F₁` cross-products (`|t| < 1`,
`(a + 1)_n ≠ 0`, `(b + 1)_n ≠ 0`, `(a + y)_n ≠ 0`, and `∀ k : ℤ, b - a ≠ k`). -/
theorem sum_terminating4F3One_eq_quadratic_ordinaryHypergeometric {a b y t : ℝ} {n : ℕ}
    (ha : (ascPochhammer ℝ n).eval (a + 1) ≠ 0)
    (hb : (ascPochhammer ℝ n).eval (b + 1) ≠ 0)
    (hay : (ascPochhammer ℝ n).eval (a + y) ≠ 0)
    (ht : |t| < 1) (hba : ∀ k : ℤ, b - a ≠ k) :
    ∑ k ∈ range (n + 1), t ^ k *
        ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (a + y)) /
        ((ascPochhammer ℝ k).eval (a + 1) * (ascPochhammer ℝ k).eval (b + 1)) *
        Hypergeometric.terminating4F3One (n - k) (a + y + (k : ℝ)) a b
          (a + y) (b + 1 + (k : ℝ)) (a + 1 + (k : ℝ)) =
      ((n ! : ℝ) / (b - a)) *
        (b / (ascPochhammer ℝ n).eval (a + 1) *
            ordinaryHypergeometric (1 - y) a (a - b + 1) t *
            ordinaryHypergeometric y (-(n : ℝ) - a) (b - a + 1) t -
          (1 - t) ^ (n + 1) * (a / (ascPochhammer ℝ n).eval (b + 1)) *
            ordinaryHypergeometric (1 - y) ((n : ℝ) + a + 1) (a - b + 1) t *
            ordinaryHypergeometric y (1 - a) (b - a + 1) t) := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr (abs_lt.mp ht).2
  let c : ℝ := (1 - t)⁻¹
  have hc : c ≠ 0 := inv_ne_zero h1t_pos.ne'
  have hct : (c - 1) / c = t := by dsimp [c]; field_simp [h1t_pos.ne']; ring
  let β : ℝ := b - a + 1
  have hβ : ∀ k : ℤ, β ≠ k := fun k hk ↦ hba (k - 1) (by dsimp [β] at hk; push_cast; linarith)
  obtain ⟨hβ1, hβ_pos, h2β_pos⟩ := beta_nonint_shifts hβ
  have hrep1 := eval_assocMeixnerPoly_eq_sum_terminating4F3One_tilde ℝ β a (-y) (n := n) hc ha
    (by simpa [β, show a + (b - a + 1) = b + 1 by ring] using hb)
    (by simpa [sub_neg_eq_add] using hay)
  have hrep2 := eval_assocMeixnerPoly_eq_quadratic_ordinaryHypergeometric a (-y) (β := β) (c := c)
    n hc (by rwa [hct]) hβ
  rw [hct, sub_neg_eq_add, show a + β = b + 1 by dsimp [β]; ring, add_sub_cancel_right] at hrep1
  rw [hct, neg_neg, show -y + 1 = 1 - y by ring, show 2 - β = a - b + 1 by dsimp [β]; ring,
    show a + β - 1 = b by dsimp [β]; ring, show -y + β = b - a + 1 - y by dsimp [β]; ring,
    show 1 - β - (-y) = a - b + y by dsimp [β]; ring,
    show -(n : ℝ) - a - β + 1 = -(n : ℝ) - b by dsimp [β]; ring,
    show β - 1 = b - a by dsimp [β]; ring] at hrep2
  have heul₁ := Real.ordinaryHypergeometric_euler_transform (b - a + 1 - y) b hβ_pos ht
  have heul₂ := Real.ordinaryHypergeometric_euler_transform (a - b + y) (-(n : ℝ) - b) h2β_pos ht
  rw [show β - (b - a + 1 - y) - b = y - b by dsimp [β]; ring,
    show β - (b - a + 1 - y) = y by dsimp [β]; ring,
    show β - b = 1 - a by dsimp [β]; ring] at heul₁
  rw [show (2 - β) - (a - b + y) - (-(n : ℝ) - b) = (n : ℝ) + 1 - y + b by dsimp [β]; ring,
    show (2 - β) - (a - b + y) = 1 - y by dsimp [β]; ring,
    show (2 - β) - (-(n : ℝ) - b) = (n : ℝ) + a + 1 by dsimp [β]; ring,
    show 2 - β = a - b + 1 by dsimp [β]; ring] at heul₂
  have hrpow : (1 - t) ^ (y - b) * (1 - t) ^ ((n : ℝ) + 1 - y + b) = (1 - t) ^ (n + 1) := by
    rw [← Real.rpow_add h1t_pos, show y - b + ((n : ℝ) + 1 - y + b) = ((n + 1 : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_natCast]
  have hpoch_b : (ascPochhammer ℝ (n + 1)).eval b = b * (ascPochhammer ℝ n).eval (b + 1) :=
    Hypergeometric.ascPochhammer_eval_succ_left n b
  have hpoch_a : (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer ℝ n).eval (a + 1) :=
    Hypergeometric.ascPochhammer_eval_succ_left n a
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hcomb := hrep1.symm.trans hrep2
  have hswap : ∀ k ∈ range (n + 1),
      Hypergeometric.terminating4F3One (n - k) (a + y + (k : ℝ)) a b
        (a + y) (b + 1 + (k : ℝ)) (a + 1 + (k : ℝ)) =
      Hypergeometric.terminating4F3One (n - k) (a + y + (k : ℝ)) b a
        (a + y) (b + 1 + (k : ℝ)) (a + 1 + (k : ℝ)) := fun k _ ↦ by
    simp only [Hypergeometric.terminating4F3One_def, Hypergeometric.terminatingGeneralized_def,
      Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four]
    exact sum_congr rfl fun j _ ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
  have hsum_eq : ∑ k ∈ range (n + 1), t ^ k *
        ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (a + y)) /
        ((ascPochhammer ℝ k).eval (a + 1) * (ascPochhammer ℝ k).eval (b + 1)) *
        Hypergeometric.terminating4F3One (n - k) (a + y + (k : ℝ)) a b
          (a + y) (b + 1 + (k : ℝ)) (a + 1 + (k : ℝ)) =
      ∑ k ∈ range (n + 1), t ^ k *
        ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (a + y)) /
        ((ascPochhammer ℝ k).eval (a + 1) * (ascPochhammer ℝ k).eval (b + 1)) *
        Hypergeometric.terminating4F3One (n - k) (a + y + (k : ℝ)) b a
          (a + y) (b + 1 + (k : ℝ)) (a + 1 + (k : ℝ)) :=
    sum_congr rfl fun k hk ↦ by rw [hswap k hk]
  rw [hsum_eq]
  apply mul_left_cancel₀ (div_ne_zero (mul_ne_zero ha hb) hnf)
  rw [hcomb, heul₁, heul₂, hpoch_b, hpoch_a]
  have hba0 : b - a ≠ 0 := by simpa [β] using hβ1
  have hrpow' : (1 - t) ^ (y - b) * ordinaryHypergeometric y (1 - a) β t *
        ((1 - t) ^ ((n : ℝ) + 1 - y + b) *
          ordinaryHypergeometric (1 - y) ((n : ℝ) + a + 1) (a - b + 1) t) =
      (1 - t) ^ (n + 1) * ordinaryHypergeometric y (1 - a) β t *
        ordinaryHypergeometric (1 - y) ((n : ℝ) + a + 1) (a - b + 1) t := by
    calc (1 - t) ^ (y - b) * ordinaryHypergeometric y (1 - a) β t *
          ((1 - t) ^ ((n : ℝ) + 1 - y + b) *
            ordinaryHypergeometric (1 - y) ((n : ℝ) + a + 1) (a - b + 1) t)
        = ((1 - t) ^ (y - b) * (1 - t) ^ ((n : ℝ) + 1 - y + b)) *
            ordinaryHypergeometric y (1 - a) β t *
            ordinaryHypergeometric (1 - y) ((n : ℝ) + a + 1) (a - b + 1) t := by ring
      _ = _ := by rw [hrpow]
  rw [mul_assoc (a * (ascPochhammer ℝ n).eval (a + 1)), hrpow']
  dsimp only [β]
  field_simp [ha, hb, hnf, hba0]

/-- `Hypergeometric.generalized` form of
`sum_terminating4F3One_eq_quadratic_ordinaryHypergeometric`. -/
theorem sum_generalized_four_three_eq_quadratic_ordinaryHypergeometric {a b y t : ℝ} {n : ℕ}
    (ha : (ascPochhammer ℝ n).eval (a + 1) ≠ 0)
    (hb : (ascPochhammer ℝ n).eval (b + 1) ≠ 0)
    (hay : (ascPochhammer ℝ n).eval (a + y) ≠ 0)
    (ht : |t| < 1) (hba : ∀ k : ℤ, b - a ≠ k) :
    ∑ k ∈ range (n + 1), t ^ k *
        ((ascPochhammer ℝ k).eval (-(n : ℝ)) * (ascPochhammer ℝ k).eval (a + y)) /
        ((ascPochhammer ℝ k).eval (a + 1) * (ascPochhammer ℝ k).eval (b + 1)) *
        Hypergeometric.generalized ![(k : ℝ) - (n : ℝ), a + y + (k : ℝ), a, b]
          ![a + y, b + 1 + (k : ℝ), a + 1 + (k : ℝ)] 1 =
      ((n ! : ℝ) / (b - a)) *
        (b / (ascPochhammer ℝ n).eval (a + 1) *
            ordinaryHypergeometric (1 - y) a (a - b + 1) t *
            ordinaryHypergeometric y (-(n : ℝ) - a) (b - a + 1) t -
          (1 - t) ^ (n + 1) * (a / (ascPochhammer ℝ n).eval (b + 1)) *
            ordinaryHypergeometric (1 - y) ((n : ℝ) + a + 1) (a - b + 1) t *
            ordinaryHypergeometric y (1 - a) (b - a + 1) t) := by
  rw [← sum_terminating4F3One_eq_quadratic_ordinaryHypergeometric ha hb hay ht hba]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Hypergeometric.terminating4F3One_def,
    Hypergeometric.terminatingGeneralized_eq_generalized _ 1 (i₀ := 0) rfl,
    show -((n - k : ℕ) : ℝ) = (k : ℝ) - (n : ℝ) by rw [Nat.cast_sub hkn]; ring]

/-- Specialization `y = 1` of the finite `₄F₃(1)` sum: reduces `₄F₃(1)` to `₃F₂(1)` and evaluates
the `1 - y = 0` Gauss factors to `1`. -/
theorem sum_terminatingGeneralized_three_two_eq_ordinaryHypergeometric {a b t : ℝ} {n : ℕ}
    (ha : (ascPochhammer ℝ n).eval (a + 1) ≠ 0)
    (hb : (ascPochhammer ℝ n).eval (b + 1) ≠ 0)
    (ht : |t| < 1) (hba : ∀ k : ℤ, b - a ≠ k) :
    ∑ k ∈ range (n + 1), t ^ k *
        ((ascPochhammer ℝ k).eval (-(n : ℝ)) / (ascPochhammer ℝ k).eval (b + 1)) *
        Hypergeometric.terminatingGeneralized (n - k) ![-((n - k : ℕ) : ℝ), a, b]
          ![a + 1, b + 1 + (k : ℝ)] 1 =
      ((n ! : ℝ) / (b - a)) *
        (b / (ascPochhammer ℝ n).eval (a + 1) *
            ordinaryHypergeometric 1 (-(n : ℝ) - a) (b - a + 1) t -
          (1 - t) ^ (n + 1) * (a / (ascPochhammer ℝ n).eval (b + 1)) *
            ordinaryHypergeometric 1 (1 - a) (b - a + 1) t) := by
  have hbase := sum_terminating4F3One_eq_quadratic_ordinaryHypergeometric (y := 1) ha hb ha ht hba
  have ho0 : ∀ p q : ℝ, ordinaryHypergeometric 0 p q t = 1 := fun p q ↦ by
    simpa [ordinaryHypergeometricCoefficient] using
      Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum (K := ℝ) 0 p q t
  rw [sub_self, ho0, ho0, mul_one, mul_one] at hbase
  rw [← hbase]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hak : (ascPochhammer ℝ k).eval (a + 1) ≠ 0 :=
    Hypergeometric.ascPochhammer_eval_ne_zero_of_le hkn ha
  have hred : Hypergeometric.terminating4F3One (n - k) (a + 1 + (k : ℝ)) a b
      (a + 1) (b + 1 + (k : ℝ)) (a + 1 + (k : ℝ)) =
      Hypergeometric.terminatingGeneralized (n - k) ![-((n - k : ℕ) : ℝ), a, b]
        ![a + 1, b + 1 + (k : ℝ)] 1 := by
    rw [Hypergeometric.terminating4F3One_def, Hypergeometric.terminatingGeneralized_def,
      Hypergeometric.terminatingGeneralized_def]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n - k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hakj : (ascPochhammer ℝ j).eval (a + 1 + (k : ℝ)) ≠ 0 := by
      have hsplit : (ascPochhammer ℝ (k + j)).eval (a + 1) =
          (ascPochhammer ℝ k).eval (a + 1) * (ascPochhammer ℝ j).eval (a + 1 + (k : ℝ)) :=
        ascPochhammer_add_eq (a + 1) k j
      exact right_ne_zero_of_mul (hsplit ▸
        Hypergeometric.ascPochhammer_eval_ne_zero_of_le (by omega) ha)
    rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
      Fin.prod_univ_four, Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
    have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    field_simp [hakj, hjf]
  rw [hred]; field_simp [hak]

/-- `Hypergeometric.generalized` form of the `y = 1` specialization. -/
theorem sum_generalized_three_two_eq_ordinaryHypergeometric {a b t : ℝ} {n : ℕ}
    (ha : (ascPochhammer ℝ n).eval (a + 1) ≠ 0)
    (hb : (ascPochhammer ℝ n).eval (b + 1) ≠ 0)
    (ht : |t| < 1) (hba : ∀ k : ℤ, b - a ≠ k) :
    ∑ k ∈ range (n + 1), t ^ k *
        ((ascPochhammer ℝ k).eval (-(n : ℝ)) / (ascPochhammer ℝ k).eval (b + 1)) *
        Hypergeometric.generalized ![(k : ℝ) - (n : ℝ), a, b] ![a + 1, b + 1 + (k : ℝ)] 1 =
      ((n ! : ℝ) / (b - a)) *
        (b / (ascPochhammer ℝ n).eval (a + 1) *
            ordinaryHypergeometric 1 (-(n : ℝ) - a) (b - a + 1) t -
          (1 - t) ^ (n + 1) * (a / (ascPochhammer ℝ n).eval (b + 1)) *
            ordinaryHypergeometric 1 (1 - a) (b - a + 1) t) := by
  rw [← sum_terminatingGeneralized_three_two_eq_ordinaryHypergeometric ha hb ht hba]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [Hypergeometric.terminatingGeneralized_eq_generalized _ 1 (i₀ := 0) rfl,
    show -((n - k : ℕ) : ℝ) = (k : ℝ) - (n : ℝ) by rw [Nat.cast_sub hkn]; ring]

/-- Specialization `t = 0` of `sum_terminatingGeneralized_three_two_eq_ordinaryHypergeometric`,
connecting the finite `₄F₃(1)` identity to `terminatingGeneralized_three_two_add_one`. -/
theorem sum_terminating4F3One_at_zero_eq_three_two {a b : ℝ} {n : ℕ}
    (ha : (ascPochhammer ℝ n).eval (a + 1) ≠ 0)
    (hb : (ascPochhammer ℝ n).eval (b + 1) ≠ 0)
    (hab : b ≠ a) :
    (∑ k ∈ range (n + 1), (0 : ℝ) ^ k *
        ((ascPochhammer ℝ k).eval (-(n : ℝ)) / (ascPochhammer ℝ k).eval (b + 1)) *
        Hypergeometric.terminatingGeneralized (n - k) ![-((n - k : ℕ) : ℝ), a, b]
          ![a + 1, b + 1 + (k : ℝ)] 1 =
      Hypergeometric.terminatingGeneralized n ![-(n : ℝ), a, b] ![a + 1, b + 1] 1) ∧
    Hypergeometric.terminatingGeneralized n ![-(n : ℝ), a, b] ![a + 1, b + 1] 1 =
      (n ! : ℝ) / (b - a) *
        (b / (ascPochhammer ℝ n).eval (a + 1) - a / (ascPochhammer ℝ n).eval (b + 1)) := by
  refine ⟨?_, terminatingGeneralized_three_two_add_one n hab ha hb⟩
  rw [sum_eq_single 0]
  · simp
  · intro k _ hk; simp [zero_pow hk]
  · simp

/-- Counterexample to the stated condition `b - a ≠ 0, 1, 2, ...` of the finite `₄F₃(1)` identity:
at `a = 5 / 2`, `b = 1 / 2`, `t = 1 / 2`, `y = 1 / 2` (so `b - a = -2`), all stated conditions
`0 < a`, `-1 < b`, `b ≠ 0`, `∀ k : ℕ, b - a ≠ k`, and `|t| < 1` hold, yet at index `m = 2` of
`₂F₁(y, 1 - a; b - a + 1 | t)` the lower Pochhammer `(b - a + 1)_2` vanishes while the numerator
`(y)_2 * (1 - a)_2 * t ^ 2` is nonzero (and analogously at `β = -1`, `γ = 5 / 2`). -/
theorem sum_fin_4F3_neg_int_diff_pole_counterexample :
    let a : ℝ := 5 / 2
    let b : ℝ := 1 / 2
    let t : ℝ := 1 / 2
    let y : ℝ := 1 / 2
    let β : ℝ := -1
    let γ : ℝ := 5 / 2
    0 < a ∧ -1 < b ∧ b ≠ 0 ∧ (∀ k : ℕ, b - a ≠ (k : ℝ)) ∧ |t| < 1 ∧
      (ascPochhammer ℝ 2).eval (b - a + 1) = 0 ∧
      (ascPochhammer ℝ 2).eval y * (ascPochhammer ℝ 2).eval (1 - a) * t ^ 2 ≠ 0 ∧
      0 < γ ∧ 0 < γ + β ∧ γ + β ≠ 1 ∧ (∀ k : ℕ, 1 ≤ k → β ≠ (k : ℝ)) ∧
      (ascPochhammer ℝ 2).eval β = 0 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, fun k hk ↦ ?_, by norm_num, ?_, ?_,
    by norm_num, by norm_num, by norm_num, fun k hk hβ ↦ ?_, ?_⟩
  · linarith [Nat.cast_nonneg (α := ℝ) k]
  · simp [ascPochhammer_succ_eval]; norm_num
  · simp [ascPochhammer_succ_eval]; norm_num
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  · simp [ascPochhammer_succ_eval]

/-- Counterexample to the convergence of the quadratic `₂F₁` formula when `|(c - 1) / c| ≥ 1`:
at `c = 1 / 4`, `γ = 1 / 2`, `β = 5 / 2`, `x = 0`, all stated parameter conditions `0 < c`,
`c ≠ 1`, `0 < γ`, `0 < γ + β`, `γ + β ≠ 1`, and `∀ k : ℤ, β ≠ k` hold, yet `|(c - 1) / c| = 3 > 1`
and the Gauss series for `₂F₁(x + 1, γ; 2 - β | (c - 1) / c)` diverges. -/
theorem assocMeixner_quadratic_2F1_diverges_counterexample :
    let c : ℝ := 1 / 4
    let γ : ℝ := 1 / 2
    let β : ℝ := 5 / 2
    let x : ℝ := 0
    0 < c ∧ c ≠ 1 ∧ 0 < γ ∧ 0 < γ + β ∧ γ + β ≠ 1 ∧ (∀ k : ℤ, β ≠ (k : ℝ)) ∧
      1 < |(c - 1) / c| ∧
      ¬ Summable (fun m : ℕ ↦
          ordinaryHypergeometricCoefficient (x + 1) γ (2 - β) m * ((c - 1) / c) ^ m) := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun k hk ↦ ?_,
    by norm_num, fun hsum ↦ ?_⟩
  · have h2 : (5 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (5 : ℝ) = 2 * (k : ℝ))
    omega
  · have hcoeff : ∀ m : ℕ,
        ordinaryHypergeometricCoefficient (0 + 1) (1 / 2) (2 - 5 / 2) m = 1 - 2 * (m : ℝ) := by
      intro m
      have h1 : (ascPochhammer ℝ m).eval (1 : ℝ) = (m ! : ℝ) := ascPochhammer_eval_one ℝ m
      have h2 : (ascPochhammer ℝ m).eval (1 / 2 : ℝ) =
          (1 - 2 * (m : ℝ)) * (ascPochhammer ℝ m).eval (-(1 / 2 : ℝ)) := by
        have hstep1 := Hypergeometric.ascPochhammer_eval_succ_left m (-(1 / 2 : ℝ))
        have hstep2 := ascPochhammer_succ_eval m (-(1 / 2 : ℝ))
        rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hstep1
        linear_combination -2 * (hstep1.symm.trans hstep2)
      have hne : (ascPochhammer ℝ m).eval (-(1 / 2 : ℝ)) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, _, hj⟩
        have hodd : (1 : ℤ) = 2 * (j : ℤ) := by
          exact_mod_cast (by linarith : (1 : ℝ) = 2 * (j : ℝ))
        omega
      have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      simp only [ordinaryHypergeometricCoefficient, zero_add,
        show (2 : ℝ) - 5 / 2 = -(1 / 2 : ℝ) by norm_num, h1, h2]
      field_simp [hne, hmf]
    have hge1 : ∀ m : ℕ, 1 ≤ m →
        1 ≤ ‖ordinaryHypergeometricCoefficient (0 + 1) (1 / 2) (2 - 5 / 2) m *
          ((1 / 4 - 1) / (1 / 4) : ℝ) ^ m‖ := by
      intro m hm
      rw [hcoeff m, show ((1 / 4 - 1) / (1 / 4) : ℝ) = -3 by norm_num, Real.norm_eq_abs,
        abs_mul, abs_pow, show |(-3 : ℝ)| = 3 by norm_num]
      have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have h1 : 1 ≤ |1 - 2 * (m : ℝ)| := by rw [abs_of_neg (by linarith)]; linarith
      have h3 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
      nlinarith
    have ht0 := hsum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at ht0
    obtain ⟨N, hN⟩ := ht0 (1 / 2) (by norm_num)
    have hlt := hN (max N 1) (le_max_left N 1)
    rw [dist_zero_right] at hlt
    linarith [hge1 (max N 1) (le_max_right N 1)]

end QuadraticAndSum4F3

end Papers.arxiv_2306_05371
