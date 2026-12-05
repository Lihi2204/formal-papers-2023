module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antesh Upadhyay, Abolfazl Hashemi,
   "Improved Convergence Analysis and SNR Control Strategies for Federated Learning in the
   Presence of Noise", arXiv:2307.07406 (v1), https://arxiv.org/abs/2307.07406, DOI:
   https://doi.org/10.1109/ACCESS.2023.3288613. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Complex.ExponentialBounds

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Federated Objective, Smoothness Estimates, and Step-Size Schedules

This module defines the finite-client empirical objective and gradient averages, proves smoothness
and gradient-norm descent inequalities via `TauCeti.HasLipschitzGrad`, and establishes the
exponential, reciprocal-power, and step-size schedule estimates for `Noisy-SGD` and `Noisy-FedAvg`
(`arXiv:2307.07406v1`, Sections II and III) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2307_07406.globalObj`, `Papers.arxiv_2307_07406.globalGrad`,
  `Papers.arxiv_2307_07406.globalObj_nonneg`,
  `Papers.arxiv_2307_07406.hasLipschitzGrad_globalObj`: federated empirical objective and
  `L`-smoothness preservation.
* `Papers.arxiv_2307_07406.norm_grad_sq_le_two_mul_sub_of_forall_le`,
  `Papers.arxiv_2307_07406.norm_grad_sq_le_two_mul_of_nonneg`: Polyak–Łojasiewicz-type smooth
  upper bound `‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar)` for globally lower-bounded `L`-smooth functions.
* `Papers.arxiv_2307_07406.fedAvgStepSize`, `Papers.arxiv_2307_07406.zetaParam`,
  `Papers.arxiv_2307_07406.fedAvgRoundWeight`, `Papers.arxiv_2307_07406.fedAvgMinRounds`:
  `Noisy-FedAvg` constant learning rate, contraction-perturbation parameter `ζ`, round-sampling
  weights, and minimum communication-round threshold.
* `Papers.arxiv_2307_07406.neg_inner_eq_half_norm_sub_sq`,
  `Papers.arxiv_2307_07406.norm_sub_sq_le_two_mul`,
  `Papers.arxiv_2307_07406.mul_one_sub_mul_le_one_sub_inv_one_add_pow`,
  `Papers.arxiv_2307_07406.mul_one_sub_mul_le_one_add_sub_inv_one_add_pow`: polarization,
  norm-difference, and second-order reciprocal geometric-series bounds.

## Source correspondence

* Section II, `\label{as-may15}`: `globalObj`,
  `globalGrad`, `globalObj_nonneg`, `hasLipschitzGrad_globalObj`.
* Section III-B, `\label{thm-noisy-fedavg}` (`root_one_column.tex`, lines 465–467, 530–536,
  551, 580–610): `norm_grad_sq_le_two_mul_sub_of_forall_le`, `fedAvgStepSize`, `zetaParam`,
  `fedAvgRoundWeight`, `fedAvgMinRounds`, `mul_one_sub_mul_le_one_sub_inv_one_add_pow`,
  `mul_one_sub_mul_le_one_add_sub_inv_one_add_pow`, `fedAvgStepSize_mul_L_mul_E_le_half`,
  `zetaParam_fedAvgStepSize_mul_le_half`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2307_07406

/-! ### Empirical federated objective and smoothness bounds -/

section Objective

/-- Global federated objective `f w = n⁻¹ * ∑ i, f i w` averaged over `n` clients. -/
noncomputable def globalObj {n : ℕ} {E : Type*} (f : Fin n → E → ℝ) (w : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i w

/-- Definitional expansion of `globalObj`. -/
theorem globalObj_def {n : ℕ} {E : Type*} (f : Fin n → E → ℝ) (w : E) :
    globalObj f w = (n : ℝ)⁻¹ * ∑ i : Fin n, f i w := by rfl

/-- Evaluation of `globalObj` at a parameter vector `w`. -/
@[simp, grind =]
theorem globalObj_apply {n : ℕ} {E : Type*} (f : Fin n → E → ℝ) (w : E) :
    globalObj f w = (n : ℝ)⁻¹ * ∑ i : Fin n, f i w := by rfl

/-- Global federated gradient `gradF w = n⁻¹ • ∑ i, gradF i w` averaged over `n` clients. -/
noncomputable def globalGrad {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gradF : Fin n → E → E) (w : E) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, gradF i w

/-- Definitional expansion of `globalGrad`. -/
theorem globalGrad_def {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gradF : Fin n → E → E) (w : E) :
    globalGrad gradF w = (n : ℝ)⁻¹ • ∑ i : Fin n, gradF i w := by rfl

/-- Evaluation of `globalGrad` at a parameter vector `w`. -/
@[simp, grind =]
theorem globalGrad_apply {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (gradF : Fin n → E → E) (w : E) :
    globalGrad gradF w = (n : ℝ)⁻¹ • ∑ i : Fin n, gradF i w := by rfl

/-- Nonnegativity of all local objectives implies nonnegativity of the global objective. -/
theorem globalObj_nonneg {n : ℕ} {E : Type*} {f : Fin n → E → ℝ}
    (hf : ∀ i w, 0 ≤ f i w) (w : E) : 0 ≤ globalObj f w :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (sum_nonneg fun i _ ↦ hf i w)

/-- If each client objective `f i` is `L`-smooth with gradient `gradF i` and `0 ≤ L`, then the
global empirical average `globalObj f` is `L`-smooth with gradient `globalGrad gradF`. -/
theorem hasLipschitzGrad_globalObj {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : Fin n → E → ℝ} {gradF : Fin n → E → E}
    (hL : 0 ≤ L) (hf : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradF i)) :
    TauCeti.HasLipschitzGrad L (globalObj f) (globalGrad gradF) := by
  refine ⟨hL, fun w ↦ ?_, fun x y ↦ ?_⟩
  · have hsum : HasFDerivAt (fun x ↦ ∑ i : Fin n, f i x)
        (∑ i : Fin n, innerSL ℝ (gradF i w)) w :=
      HasFDerivAt.fun_sum fun i _ ↦ (hf i).hasFDerivAt w
    have hmul := hsum.const_mul (n : ℝ)⁻¹
    have hclm : (n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (gradF i w) =
        innerSL ℝ (globalGrad gradF w) := by
      ext v
      simp [globalGrad_apply, Finset.mul_sum]
    rw [hclm] at hmul
    exact hmul
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp only [globalGrad_apply, CharP.cast_eq_zero, inv_zero, zero_smul, sub_self, norm_zero]
      exact mul_nonneg hL (norm_nonneg _)
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hdiff : globalGrad gradF x - globalGrad gradF y =
          (n : ℝ)⁻¹ • ∑ i : Fin n, (gradF i x - gradF i y) := by
        simp only [globalGrad_apply, ← smul_sub, ← sum_sub_distrib]
      rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, (gradF i x - gradF i y)‖
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradF i x - gradF i y‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, L * ‖x - y‖ :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ (hf i).lipschitz x y)
              (inv_nonneg.mpr hn_pos.le)
        _ = L * ‖x - y‖ := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- Self-bounding gradient inequality for an `L`-smooth function bounded below by `fStar`:
`‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar)` for every `x` (without requiring attainment of a minimizer). -/
theorem norm_grad_sq_le_two_mul_sub_of_forall_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L fStar : ℝ} {f : E → ℝ} {g : E → E}
    (h : TauCeti.HasLipschitzGrad L f g) (hlb : ∀ z, fStar ≤ f z) (x : E) :
    ‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar) := by
  rcases h.nonneg.eq_or_lt with rfl | hL
  · by_contra hlt
    push Not at hlt
    have hg_pos : 0 < ‖g x‖ ^ 2 := by linarith
    let t : ℝ := (f x - fStar + 1) / ‖g x‖ ^ 2
    have hstep := h.apply_le_add_inner_add_div_norm_sq x (x - t • g x)
    have hsub : x - t • g x - x = -(t • g x) := by abel
    rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq] at hstep
    have hmul : t * ‖g x‖ ^ 2 = f x - fStar + 1 := div_mul_cancel₀ _ hg_pos.ne'
    linarith [hlb (x - t • g x)]
  · have hstep := h.apply_le_add_inner_add_div_norm_sq x (x - L⁻¹ • g x)
    have hsub : x - L⁻¹ • g x - x = -(L⁻¹ • g x) := by abel
    rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), mul_pow] at hstep
    have hlow := hlb (x - L⁻¹ • g x)
    have h1 : (L⁻¹ - (L / 2) * (L⁻¹) ^ 2) * ‖g x‖ ^ 2 ≤ f x - fStar := by linarith
    have hcoef : L⁻¹ - (L / 2) * (L⁻¹) ^ 2 = (2 * L)⁻¹ := by
      field_simp [hL.ne']
      ring
    rw [hcoef] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * L)
    rwa [mul_inv_cancel_left₀ (by positivity)] at hmul

/-- Self-bounding gradient inequality for a non-negative `L`-smooth function:
`‖g x‖ ^ 2 ≤ 2 * L * f x` for every `x`. -/
theorem norm_grad_sq_le_two_mul_of_nonneg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : TauCeti.HasLipschitzGrad L f g) (hnn : ∀ z, 0 ≤ f z) (x : E) :
    ‖g x‖ ^ 2 ≤ 2 * L * f x := by
  simpa using norm_grad_sq_le_two_mul_sub_of_forall_le h hnn x

end Objective

/-! ### Inner-product, norm, and finite-sum inequalities -/

section InnerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polarization identity `⟪a, b⟫ = 2⁻¹ * (‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2)`. -/
theorem inner_eq_half_norm_sq_add_sub (a b : E) :
    ⟪a, b⟫ = (1 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2) := by
  have h := norm_sub_sq_real a b
  linarith

/-- Negated polarization identity `-⟪a, b⟫ = 2⁻¹ * (‖a - b‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2)`. -/
theorem neg_inner_eq_half_norm_sub_sq (a b : E) :
    -⟪a, b⟫ = (1 / 2 : ℝ) * (‖a - b‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2) := by
  linarith [inner_eq_half_norm_sq_add_sub a b]

end InnerIdentities

section NormAndSumBounds

variable {E : Type*} [NormedAddCommGroup E]

/-- Two-term Young squared-norm bound `‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2`. -/
theorem norm_add_sq_le_two_mul (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Two-term difference squared-norm bound `‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2`. -/
theorem norm_sub_sq_le_two_mul (a b : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two_mul a (-b)

/-- Weighted two-term squared-norm bound for real numbers: for `0 < β`,
`(u + v) ^ 2 ≤ (1 + β) * u ^ 2 + (1 + β⁻¹) * v ^ 2`. -/
theorem add_sq_le_weighted {β : ℝ} (hβ : 0 < β) (u v : ℝ) :
    (u + v) ^ 2 ≤ (1 + β) * u ^ 2 + (1 + β⁻¹) * v ^ 2 := by
  have hsq : 0 ≤ (Real.sqrt β * u - (Real.sqrt β)⁻¹ * v) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ.le
  have h2 : (Real.sqrt β)⁻¹ * (Real.sqrt β)⁻¹ = β⁻¹ := by
    rw [← mul_inv, h1]
  have h3 : Real.sqrt β * (Real.sqrt β)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hβ)
  nlinarith

/-- Cauchy–Schwarz squared-norm bound for a `Finset.range m` sum:
`‖∑ t ∈ Finset.range m, u t‖ ^ 2 ≤ m * ∑ t ∈ Finset.range m, ‖u t‖ ^ 2`. -/
theorem norm_sum_range_sq_le (m : ℕ) (u : ℕ → E) :
    ‖∑ t ∈ Finset.range m, u t‖ ^ 2 ≤ (m : ℝ) * ∑ t ∈ Finset.range m, ‖u t‖ ^ 2 := by
  have h1 : ‖∑ t ∈ Finset.range m, u t‖ ^ 2 ≤ (∑ t ∈ Finset.range m, ‖u t‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  have h2 : (∑ t ∈ Finset.range m, ‖u t‖) ^ 2 ≤ (m : ℝ) * ∑ t ∈ Finset.range m, ‖u t‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range m) (fun _ ↦ (1 : ℝ)) (fun t ↦ ‖u t‖)
    simpa [Finset.card_range] using hcs
  exact h1.trans h2

/-- Cauchy–Schwarz squared-norm bound for a `Fin n` empirical average:
`‖n⁻¹ • ∑ i : Fin n, v i‖ ^ 2 ≤ n⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2`. -/
theorem norm_avg_sq_le [NormedSpace ℝ E] (n : ℕ) (v : Fin n → E) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, v i‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have h1 : ‖∑ i : Fin n, v i‖ ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
      have ha : ‖∑ i : Fin n, v i‖ ^ 2 ≤ (∑ i : Fin n, ‖v i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      have hb : (∑ i : Fin n, ‖v i‖) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
          (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖v i‖)
        simpa using hcs
      exact ha.trans hb
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow]
    calc (n : ℝ)⁻¹ ^ 2 * ‖∑ i : Fin n, v i‖ ^ 2
        ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 := by
          field_simp [hn_pos.ne']

/-- Arithmetic sum bound `∑ t ∈ Finset.range m, (t : ℝ) ≤ m ^ 2 / 2`. -/
theorem sum_range_id_le (m : ℕ) :
    ∑ t ∈ Finset.range m, (t : ℝ) ≤ (m : ℝ) ^ 2 / 2 := by
  have hid : ∑ t ∈ Finset.range m, (t : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    induction m with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [hid]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- Quadratic partial-sum bound `∑ t ∈ Finset.range m, (t : ℝ) ^ 2 ≤ m ^ 3 / 3`. -/
theorem sum_range_sq_le_cube_div_three (m : ℕ) :
    ∑ t ∈ Finset.range m, (t : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 / 3 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    nlinarith

end NormAndSumBounds

/-! ### Exponential, Bernoulli/Taylor, and `Noisy-FedAvg` step-size parameter bounds -/

section ExponentialAndStepSizeBounds

/-- Convexity bound for `Real.exp` on `[0, 1]`: for `0 ≤ u ≤ 1`,
`Real.exp u ≤ 1 + (Real.exp 1 - 1) * u`. -/
theorem exp_le_one_add_exp_one_sub_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u ≤ 1 + (Real.exp 1 - 1) * u := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (sub_nonneg.mpr hu1) hu0 (sub_add_cancel 1 u)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hconv
  linarith

/-- Geometric sum bound for `(1 + α) ^ (2 * t)` when `0 ≤ α` and `α * τ ≤ 1 / 2`:
`∑ t ∈ Finset.range τ, (1 + α) ^ (2 * t) ≤ (Real.exp 1 - 1) * τ`. -/
theorem sum_range_one_add_pow_two_mul_le {α : ℝ} (hα : 0 ≤ α) {τ : ℕ}
    (hατ : α * (τ : ℝ) ≤ 1 / 2) :
    ∑ t ∈ Finset.range τ, (1 + α) ^ (2 * t) ≤ (Real.exp 1 - 1) * (τ : ℝ) := by
  rcases eq_or_ne τ 0 with rfl | hτ0
  · simp
  · have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hτ0)
    rcases hα.eq_or_lt with rfl | hα_pos
    · simp only [add_zero, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
      have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    · have hr_ne : (1 + α) ^ 2 ≠ 1 := by nlinarith
      have hgeom : ∑ t ∈ Finset.range τ, (1 + α) ^ (2 * t) =
          ((1 + α) ^ (2 * τ) - 1) / ((1 + α) ^ 2 - 1) := by
        have h := geom_sum_eq hr_ne τ
        have hpow : (fun t ↦ (1 + α) ^ (2 * t)) = fun t ↦ ((1 + α) ^ 2) ^ t := by
          ext t
          rw [← pow_mul, mul_comm 2 t]
        rw [hpow, h, ← pow_mul, mul_comm 2 τ]
      have hexp1 : (1 + α) ^ (2 * τ) ≤ Real.exp (2 * α * (τ : ℝ)) := by
        calc (1 + α) ^ (2 * τ)
            ≤ (Real.exp α) ^ (2 * τ) :=
              pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp α]) (2 * τ)
          _ = Real.exp (((2 * τ : ℕ) : ℝ) * α) := (Real.exp_nat_mul α (2 * τ)).symm
          _ = Real.exp (2 * α * (τ : ℝ)) := by push_cast; ring_nf
      have hexp2 : Real.exp (2 * α * (τ : ℝ)) ≤ 1 + (Real.exp 1 - 1) * (2 * α * (τ : ℝ)) :=
        exp_le_one_add_exp_one_sub_mul (by positivity) (by linarith)
      have hden : 2 * α ≤ (1 + α) ^ 2 - 1 := by nlinarith [sq_nonneg α]
      have hnum_nn : 0 ≤ (1 + α) ^ (2 * τ) - 1 :=
        sub_nonneg.mpr (one_le_pow₀ (by linarith))
      rw [hgeom]
      calc ((1 + α) ^ (2 * τ) - 1) / ((1 + α) ^ 2 - 1)
          ≤ ((1 + α) ^ (2 * τ) - 1) / (2 * α) :=
            div_le_div_of_nonneg_left hnum_nn (by positivity) hden
        _ ≤ ((Real.exp 1 - 1) * (2 * α * (τ : ℝ))) / (2 * α) := by
            gcongr; linarith
        _ = (Real.exp 1 - 1) * (τ : ℝ) := by
            field_simp [hα_pos.ne']

/-- Bernoulli lower bound on negative powers: for `0 ≤ ζ` and `j : ℕ`,
`1 - (j : ℝ) * ζ ≤ (1 + ζ)⁻¹ ^ j`. -/
theorem one_sub_nat_mul_le_inv_one_add_pow {ζ : ℝ} (hζ : 0 ≤ ζ) (j : ℕ) :
    1 - (j : ℝ) * ζ ≤ (1 + ζ)⁻¹ ^ j := by
  rcases le_total ζ 1 with hζ1 | hζ1
  · have hbase : 1 + (-ζ) ≤ (1 + ζ)⁻¹ := by
      rw [← sub_eq_add_neg, ← one_div, le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg ζ]
    calc 1 - (j : ℝ) * ζ
        = 1 + (j : ℝ) * (-ζ) := by ring
      _ ≤ (1 + (-ζ)) ^ j := one_add_mul_le_pow (by linarith) j
      _ ≤ (1 + ζ)⁻¹ ^ j := pow_le_pow_left₀ (by linarith) hbase j
  · cases j with
    | zero => simp
    | succ m =>
      have hneg : 1 - ((m + 1 : ℕ) : ℝ) * ζ ≤ 0 := by
        have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
      exact hneg.trans (pow_nonneg (inv_nonneg.mpr (by linarith)) _)

/-- Second-order lower bound on `1 - (1 + ζ)⁻¹ ^ K` for `0 ≤ ζ` and `1 ≤ K`:
`ζ * K * (1 - ζ * K) ≤ 1 - (1 + ζ)⁻¹ ^ K`. -/
theorem mul_one_sub_mul_le_one_sub_inv_one_add_pow {ζ : ℝ} (hζ : 0 ≤ ζ) {K : ℕ} (hK : 1 ≤ K) :
    ζ * (K : ℝ) * (1 - ζ * (K : ℝ)) ≤ 1 - (1 + ζ)⁻¹ ^ K := by
  have h1ζ : 0 < 1 + ζ := by linarith
  have hsum_id : 1 - (1 + ζ)⁻¹ ^ K = (ζ / (1 + ζ)) * ∑ j ∈ Finset.range K, (1 + ζ)⁻¹ ^ j := by
    rcases hζ.eq_or_lt with rfl | hζ_pos
    · simp
    · have hr_ne : (1 + ζ)⁻¹ ≠ 1 := ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith))
      rw [geom_sum_eq hr_ne K]
      field_simp [h1ζ.ne', hζ_pos.ne']
      ring
  have hid_sum : ∀ m : ℕ, ∑ j ∈ Finset.range m, (j : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  have hsum_ge : (K : ℝ) - ζ * ((K : ℝ) * ((K : ℝ) - 1) / 2) ≤
      ∑ j ∈ Finset.range K, (1 + ζ)⁻¹ ^ j := by
    calc (K : ℝ) - ζ * ((K : ℝ) * ((K : ℝ) - 1) / 2)
        = ∑ j ∈ Finset.range K, (1 - (j : ℝ) * ζ) := by
          rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, ← sum_mul, hid_sum K,
            mul_comm ζ]
      _ ≤ ∑ j ∈ Finset.range K, (1 + ζ)⁻¹ ^ j :=
          sum_le_sum fun j _ ↦ one_sub_nat_mul_le_inv_one_add_pow hζ j
  have hdiv_ge : ζ * (1 - ζ) ≤ ζ / (1 + ζ) := by
    refine mul_le_mul_of_nonneg_left ?_ hζ
    rw [← one_div, le_div_iff₀ h1ζ]
    nlinarith [sq_nonneg ζ]
  have hK_ge : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hquad_nn : 0 ≤ (K : ℝ) - ζ * ((K : ℝ) * ((K : ℝ) - 1) / 2) ∨
      ζ * (K : ℝ) * (1 - ζ * (K : ℝ)) ≤ 0 := by
    by_cases hζK : ζ * (K : ℝ) ≤ 1
    · left
      have h1 : (K : ℝ) - 1 ≤ (K : ℝ) := by linarith
      have h2 : ζ * ((K : ℝ) * ((K : ℝ) - 1) / 2) ≤ (K : ℝ) / 2 := by nlinarith
      linarith
    · right
      push Not at hζK
      nlinarith
  rcases hquad_nn with hpos | hneg
  · have hmul : ζ * (1 - ζ) * ((K : ℝ) - ζ * ((K : ℝ) * ((K : ℝ) - 1) / 2)) ≤
        (ζ / (1 + ζ)) * ∑ j ∈ Finset.range K, (1 + ζ)⁻¹ ^ j :=
      mul_le_mul hdiv_ge hsum_ge hpos (div_nonneg hζ h1ζ.le)
    rw [hsum_id]
    have hexp : ζ * (1 - ζ) * ((K : ℝ) - ζ * ((K : ℝ) * ((K : ℝ) - 1) / 2)) =
        ζ * (K : ℝ) - ζ ^ 2 * ((K : ℝ) * ((K : ℝ) + 1) / 2) +
          ζ ^ 3 * ((K : ℝ) * ((K : ℝ) - 1) / 2) := by ring
    have hcube : 0 ≤ ζ ^ 3 * ((K : ℝ) * ((K : ℝ) - 1) / 2) := by positivity
    have hsq_le : (K : ℝ) * ((K : ℝ) + 1) / 2 ≤ (K : ℝ) ^ 2 := by nlinarith
    have hsq_term : ζ ^ 2 * ((K : ℝ) * ((K : ℝ) + 1) / 2) ≤ ζ ^ 2 * (K : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le (sq_nonneg ζ)
    nlinarith
  · have hinv_le : (1 + ζ)⁻¹ ^ K ≤ 1 :=
      pow_le_one₀ (inv_nonneg.mpr h1ζ.le) (inv_le_one_of_one_le₀ (by linarith))
    linarith

/-- Second-order lower bound on `(1 + ζ) - (1 + ζ)⁻¹ ^ (K - 1)` for `0 ≤ ζ` and `1 ≤ K`:
`ζ * K * (1 - ζ * K) ≤ (1 + ζ) - (1 + ζ)⁻¹ ^ (K - 1)`. -/
theorem mul_one_sub_mul_le_one_add_sub_inv_one_add_pow {ζ : ℝ} (hζ : 0 ≤ ζ)
    {K : ℕ} (hK : 1 ≤ K) :
    ζ * (K : ℝ) * (1 - ζ * (K : ℝ)) ≤ (1 + ζ) - (1 + ζ)⁻¹ ^ (K - 1) := by
  cases K with
  | zero => omega
  | succ m =>
    simp only [Nat.succ_sub_one]
    cases m with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, mul_one, pow_zero, add_sub_cancel_left]
      nlinarith [sq_nonneg ζ]
    | succ m' =>
      have hm_pos : 1 ≤ m' + 1 := Nat.succ_pos m'
      have hprev := mul_one_sub_mul_le_one_sub_inv_one_add_pow hζ hm_pos
      have hm_nn : (0 : ℝ) ≤ m' + 1 := by positivity
      push_cast at hprev ⊢
      nlinarith [sq_nonneg ζ]

/-- `Noisy-FedAvg` constant step size `η = (γ * L * E)⁻¹ * Real.sqrt (r / K)`. -/
noncomputable def fedAvgStepSize (γ L : ℝ) (E r K : ℕ) : ℝ :=
  (γ * L * (E : ℝ))⁻¹ * Real.sqrt ((r : ℝ) / (K : ℝ))

/-- Definitional expansion of `fedAvgStepSize`. -/
theorem fedAvgStepSize_def (γ L : ℝ) (E r K : ℕ) :
    fedAvgStepSize γ L E r K = (γ * L * (E : ℝ))⁻¹ * Real.sqrt ((r : ℝ) / (K : ℝ)) := by rfl

/-- Evaluation lemma for `fedAvgStepSize`. -/
@[simp, grind =]
theorem fedAvgStepSize_apply (γ L : ℝ) (E r K : ℕ) :
    fedAvgStepSize γ L E r K = (γ * L * (E : ℝ))⁻¹ * Real.sqrt ((r : ℝ) / (K : ℝ)) := by rfl

/-- `Noisy-FedAvg` contraction-perturbation parameter
`ζ = 8 * η ^ 2 * L ^ 2 * E ^ 2 * ((n - r) / (r * (n - 1)) + 2 * η * L * E / 3)`. -/
noncomputable def zetaParam (η L : ℝ) (E n r : ℕ) : ℝ :=
  8 * η ^ 2 * L ^ 2 * (E : ℝ) ^ 2 *
    (((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1)) + 2 * η * L * (E : ℝ) / 3)

/-- Definitional expansion of `zetaParam`. -/
theorem zetaParam_def (η L : ℝ) (E n r : ℕ) :
    zetaParam η L E n r =
      8 * η ^ 2 * L ^ 2 * (E : ℝ) ^ 2 *
        (((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1)) + 2 * η * L * (E : ℝ) / 3) := by rfl

/-- Evaluation lemma for `zetaParam`. -/
@[simp, grind =]
theorem zetaParam_apply (η L : ℝ) (E n r : ℕ) :
    zetaParam η L E n r =
      8 * η ^ 2 * L ^ 2 * (E : ℝ) ^ 2 *
        (((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1)) + 2 * η * L * (E : ℝ) / 3) := by rfl

/-- `Noisy-FedAvg` round sampling weight
`p k = (1 + ζ) ^ (K - 1 - k) / ∑ j ∈ Finset.range K, (1 + ζ) ^ j`. -/
noncomputable def fedAvgRoundWeight (ζ : ℝ) (K k : ℕ) : ℝ :=
  (1 + ζ) ^ (K - 1 - k) / ∑ j ∈ Finset.range K, (1 + ζ) ^ j

/-- Definitional expansion of `fedAvgRoundWeight`. -/
theorem fedAvgRoundWeight_def (ζ : ℝ) (K k : ℕ) :
    fedAvgRoundWeight ζ K k =
      (1 + ζ) ^ (K - 1 - k) / ∑ j ∈ Finset.range K, (1 + ζ) ^ j := by rfl

/-- Evaluation lemma for `fedAvgRoundWeight`. -/
@[simp, grind =]
theorem fedAvgRoundWeight_apply (ζ : ℝ) (K k : ℕ) :
    fedAvgRoundWeight ζ K k =
      (1 + ζ) ^ (K - 1 - k) / ∑ j ∈ Finset.range K, (1 + ζ) ^ j := by rfl

/-- Minimum number of communication rounds required in `Noisy-FedAvg`:
`max ((1024 * r ^ 3 / (9 * γ ^ 2)) * (1 / (γ ^ 2 - 16)) ^ 2) (4 * r / γ ^ 2)`. -/
noncomputable def fedAvgMinRounds (γ : ℝ) (r : ℕ) : ℝ :=
  max ((1024 * (r : ℝ) ^ 3 / (9 * γ ^ 2)) * (1 / (γ ^ 2 - 16)) ^ 2) (4 * (r : ℝ) / γ ^ 2)

/-- Definitional expansion of `fedAvgMinRounds`. -/
theorem fedAvgMinRounds_def (γ : ℝ) (r : ℕ) :
    fedAvgMinRounds γ r =
      max ((1024 * (r : ℝ) ^ 3 / (9 * γ ^ 2)) *
        (1 / (γ ^ 2 - 16)) ^ 2) (4 * (r : ℝ) / γ ^ 2) := by rfl

/-- Evaluation lemma for `fedAvgMinRounds`. -/
@[simp, grind =]
theorem fedAvgMinRounds_apply (γ : ℝ) (r : ℕ) :
    fedAvgMinRounds γ r =
      max ((1024 * (r : ℝ) ^ 3 / (9 * γ ^ 2)) *
        (1 / (γ ^ 2 - 16)) ^ 2) (4 * (r : ℝ) / γ ^ 2) := by rfl

/-- Positivity of `fedAvgStepSize` when `0 < γ`, `0 < L`, `1 ≤ E`, `1 ≤ r`, `1 ≤ K`. -/
theorem fedAvgStepSize_pos {γ L : ℝ} (hγ : 0 < γ) (hL : 0 < L)
    {E r K : ℕ} (hE : 1 ≤ E) (hr : 1 ≤ r) (hK : 1 ≤ K) :
    0 < fedAvgStepSize γ L E r K := by
  have hE_pos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [fedAvgStepSize_apply]
  positivity

/-- Product identity `fedAvgStepSize γ L E r K * L * E = γ⁻¹ * Real.sqrt (r / K)`. -/
theorem fedAvgStepSize_mul_L_mul_E {γ L : ℝ} (hγ : γ ≠ 0) (hL : L ≠ 0)
    {E : ℕ} (hE : E ≠ 0) (r K : ℕ) :
    fedAvgStepSize γ L E r K * L * (E : ℝ) = γ⁻¹ * Real.sqrt ((r : ℝ) / (K : ℝ)) := by
  have hE_ne : (E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hE
  rw [fedAvgStepSize_apply]
  field_simp [hγ, hL, hE_ne]

/-- Under `4 < γ` and `fedAvgMinRounds γ r ≤ K`, the step size satisfies `η * L * E ≤ 1 / 2`. -/
theorem fedAvgStepSize_mul_L_mul_E_le_half {γ L : ℝ} (hγ : 4 < γ) (hL : 0 < L)
    {E r K : ℕ} (hE : 1 ≤ E) (hK : 1 ≤ K) (hK_min : fedAvgMinRounds γ r ≤ (K : ℝ)) :
    fedAvgStepSize γ L E r K * L * (E : ℝ) ≤ 1 / 2 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h4r : 4 * (r : ℝ) / γ ^ 2 ≤ (K : ℝ) := (le_max_right _ _).trans hK_min
  have hrK : (r : ℝ) / (K : ℝ) ≤ γ ^ 2 / 4 := by
    rw [div_le_div_iff₀ hK_pos (by norm_num)]
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith))] at h4r
    linarith
  have hsqrt : Real.sqrt ((r : ℝ) / (K : ℝ)) ≤ γ / 2 := by
    calc Real.sqrt ((r : ℝ) / (K : ℝ))
        ≤ Real.sqrt (γ ^ 2 / 4) := Real.sqrt_le_sqrt hrK
      _ = Real.sqrt ((γ / 2) ^ 2) := by ring_nf
      _ = γ / 2 := Real.sqrt_sq (by linarith)
  rw [fedAvgStepSize_mul_L_mul_E (by linarith) hL.ne' (by omega)]
  calc γ⁻¹ * Real.sqrt ((r : ℝ) / (K : ℝ))
      ≤ γ⁻¹ * (γ / 2) := mul_le_mul_of_nonneg_left hsqrt (inv_nonneg.mpr (by linarith))
    _ = 1 / 2 := by field_simp [show γ ≠ 0 by linarith]

/-- Positivity of `zetaParam` for `η = fedAvgStepSize γ L E r K` when `0 < γ`, `0 < L`,
`1 ≤ E`, `1 ≤ r`, `r ≤ n`, `2 ≤ n`, and `1 ≤ K`. -/
theorem zetaParam_fedAvgStepSize_pos {γ L : ℝ} (hγ : 0 < γ) (hL : 0 < L)
    {E n r K : ℕ} (hE : 1 ≤ E) (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hK : 1 ≤ K) :
    0 < zetaParam (fedAvgStepSize γ L E r K) L E n r := by
  have hη : 0 < fedAvgStepSize γ L E r K := fedAvgStepSize_pos hγ hL hE hr1 hK
  have hE_pos : (0 : ℝ) < E := Nat.cast_pos.mpr hE
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnr_nn : 0 ≤ (n : ℝ) - (r : ℝ) := by
    have : (r : ℝ) ≤ n := by exact_mod_cast hrn
    linarith
  rw [zetaParam_apply]
  have h1 : 0 < 8 * (fedAvgStepSize γ L E r K) ^ 2 * L ^ 2 * (E : ℝ) ^ 2 :=
    mul_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hη)) (sq_pos_of_pos hL))
      (sq_pos_of_pos hE_pos)
  have h2 : 0 < ((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1)) +
      2 * fedAvgStepSize γ L E r K * L * (E : ℝ) / 3 :=
    add_pos_of_nonneg_of_pos (div_nonneg hnr_nn (mul_pos hr_pos hn1_pos).le)
      (div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hη) hL) hE_pos) (by norm_num))
  exact mul_pos h1 h2

/-- Under `4 < γ`, `1 ≤ r ≤ n`, `2 ≤ n`, `1 ≤ E`, `1 ≤ K`, and `fedAvgMinRounds γ r ≤ K`,
the product `zetaParam η L E n r * K` satisfies `zetaParam η L E n r * K ≤ 1 / 2`. -/
theorem zetaParam_fedAvgStepSize_mul_le_half {γ L : ℝ} (hγ : 4 < γ) (hL : 0 < L)
    {E n r K : ℕ} (hE : 1 ≤ E) (hn : 2 ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hK : 1 ≤ K)
    (hK_min : fedAvgMinRounds γ r ≤ (K : ℝ)) :
    zetaParam (fedAvgStepSize γ L E r K) L E n r * (K : ℝ) ≤ 1 / 2 := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr_ge : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr_le : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hηLE : fedAvgStepSize γ L E r K * L * (E : ℝ) = γ⁻¹ * Real.sqrt ((r : ℝ) / (K : ℝ)) :=
    fedAvgStepSize_mul_L_mul_E (by linarith) hL.ne' (by omega) r K
  have hsqrt_sq : (Real.sqrt ((r : ℝ) / (K : ℝ))) ^ 2 * (K : ℝ) = (r : ℝ) := by
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hK_pos.ne']
  have hmain_le : (1024 * (r : ℝ) ^ 3 / (9 * γ ^ 2)) * (1 / (γ ^ 2 - 16)) ^ 2 ≤ (K : ℝ) :=
    (le_max_left _ _).trans hK_min
  have hγ2_sub : 0 < γ ^ 2 - 16 := by nlinarith
  have hsqrtK_ge : 32 * (r : ℝ) * Real.sqrt (r : ℝ) / (3 * γ * (γ ^ 2 - 16)) ≤
      Real.sqrt (K : ℝ) := by
    have hsq_le : (32 * (r : ℝ) * Real.sqrt (r : ℝ) / (3 * γ * (γ ^ 2 - 16))) ^ 2 ≤
        (K : ℝ) := by
      have hrew : (32 * (r : ℝ) * Real.sqrt (r : ℝ) / (3 * γ * (γ ^ 2 - 16))) ^ 2 =
          (1024 * (r : ℝ) ^ 2 * (Real.sqrt (r : ℝ)) ^ 2 / (9 * γ ^ 2)) *
            (1 / (γ ^ 2 - 16)) ^ 2 := by
        field_simp [show γ ≠ 0 by linarith, hγ2_sub.ne']
        ring
      have hr3 : 1024 * (r : ℝ) ^ 2 * (Real.sqrt (r : ℝ)) ^ 2 = 1024 * (r : ℝ) ^ 3 := by
        rw [Real.sq_sqrt hr_pos.le]
        ring
      rw [hrew, hr3]
      exact hmain_le
    calc 32 * (r : ℝ) * Real.sqrt (r : ℝ) / (3 * γ * (γ ^ 2 - 16))
        = Real.sqrt ((32 * (r : ℝ) * Real.sqrt (r : ℝ) / (3 * γ * (γ ^ 2 - 16))) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (K : ℝ) := Real.sqrt_le_sqrt hsq_le
  have hcubic_le : 16 * (r : ℝ) * Real.sqrt ((r : ℝ) / (K : ℝ)) / (3 * γ ^ 3) ≤
      1 / 2 - 8 / γ ^ 2 := by
    rw [Real.sqrt_div hr_pos.le]
    have h1 : 32 * (r : ℝ) * Real.sqrt (r : ℝ) ≤ 3 * γ * (γ ^ 2 - 16) * Real.sqrt (K : ℝ) := by
      linarith [(div_le_iff₀ (by positivity)).mp hsqrtK_ge]
    have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
    have hγ_ne : γ ≠ 0 := by linarith
    have hprod_le : 32 * (r : ℝ) * Real.sqrt (r : ℝ) * γ ^ 2 ≤
        3 * γ * (γ ^ 2 - 16) * Real.sqrt (K : ℝ) * γ ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg γ)
    have hdiv_le : 32 * (r : ℝ) * Real.sqrt (r : ℝ) * γ ^ 2 / (6 * γ ^ 5 * Real.sqrt (K : ℝ)) ≤
        3 * γ * (γ ^ 2 - 16) * Real.sqrt (K : ℝ) * γ ^ 2 / (6 * γ ^ 5 * Real.sqrt (K : ℝ)) :=
      div_le_div_of_nonneg_right hprod_le (by positivity)
    have hlhs_eq : 16 * (r : ℝ) * (Real.sqrt (r : ℝ) / Real.sqrt (K : ℝ)) / (3 * γ ^ 3) =
        32 * (r : ℝ) * Real.sqrt (r : ℝ) * γ ^ 2 / (6 * γ ^ 5 * Real.sqrt (K : ℝ)) := by
      field_simp [hγ_ne, hsqrtK_pos.ne']
      ring
    have hrhs_eq : 3 * γ * (γ ^ 2 - 16) * Real.sqrt (K : ℝ) * γ ^ 2 /
        (6 * γ ^ 5 * Real.sqrt (K : ℝ)) = 1 / 2 - 8 / γ ^ 2 := by
      field_simp [hγ_ne, hsqrtK_pos.ne']
      ring
    rw [hlhs_eq, ← hrhs_eq]
    exact hdiv_le
  have hzeta_eq : zetaParam (fedAvgStepSize γ L E r K) L E n r * (K : ℝ) =
      (8 * (r : ℝ) / γ ^ 2) * (((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1))) +
        16 * (r : ℝ) * Real.sqrt ((r : ℝ) / (K : ℝ)) / (3 * γ ^ 3) := by
    rw [zetaParam_apply]
    have h1 : 8 * (fedAvgStepSize γ L E r K) ^ 2 * L ^ 2 * (E : ℝ) ^ 2 *
        (((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1)) +
          2 * fedAvgStepSize γ L E r K * L * (E : ℝ) / 3) * (K : ℝ) =
        (8 * (fedAvgStepSize γ L E r K * L * (E : ℝ)) ^ 2 * (K : ℝ)) *
          (((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1)) +
            2 * (fedAvgStepSize γ L E r K * L * (E : ℝ)) / 3) := by ring
    have hsq : (γ⁻¹ * Real.sqrt ((r : ℝ) / (K : ℝ))) ^ 2 * (K : ℝ) = (r : ℝ) / γ ^ 2 := by
      rw [mul_pow, mul_assoc, hsqrt_sq]
      ring
    rw [h1, hηLE, show 8 * (γ⁻¹ * Real.sqrt ((r : ℝ) / (K : ℝ))) ^ 2 * (K : ℝ) =
        8 * ((γ⁻¹ * Real.sqrt ((r : ℝ) / (K : ℝ))) ^ 2 * (K : ℝ)) by ring, hsq]
    ring
  rw [hzeta_eq]
  have hfirst_le : (8 * (r : ℝ) / γ ^ 2) * (((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1))) ≤
      8 / γ ^ 2 := by
    have hsimp : (8 * (r : ℝ) / γ ^ 2) * (((n : ℝ) - (r : ℝ)) / ((r : ℝ) * ((n : ℝ) - 1))) =
        (8 / γ ^ 2) * (((n : ℝ) - (r : ℝ)) / ((n : ℝ) - 1)) := by
      field_simp [hr_pos.ne', show γ ≠ 0 by linarith]
    have hnr1 : ((n : ℝ) - (r : ℝ)) / ((n : ℝ) - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    rw [hsimp]
    exact mul_le_of_le_one_right (by positivity) hnr1
  linarith

/-- Under `4 < γ`, `0 < L`, `1 ≤ E`, `1 ≤ r`, `1 ≤ K`, and `fedAvgMinRounds γ r ≤ K`, the
dimensionless local step size `x = fedAvgStepSize γ L E r K * L * E` satisfies
`16 * x ^ 2 / r + (32 / 3) * x ^ 3 ≤ K⁻¹`. -/
theorem fedAvgStepSize_cubic_bound {γ L : ℝ} (hγ : 4 < γ) (hL : 0 < L)
    {E r K : ℕ} (hE : 1 ≤ E) (hr1 : 1 ≤ r) (hK : 1 ≤ K)
    (hK_min : fedAvgMinRounds γ r ≤ (K : ℝ)) :
    16 * (fedAvgStepSize γ L E r K * L * (E : ℝ)) ^ 2 / (r : ℝ) +
      (32 / 3 : ℝ) * (fedAvgStepSize γ L E r K * L * (E : ℝ)) ^ 3 ≤ (K : ℝ)⁻¹ := by
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsqrtK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
  have hγ_ne : γ ≠ 0 := by linarith
  have hγ2_sub : 0 < γ ^ 2 - 16 := by nlinarith
  have hmain_le : (1024 * (r : ℝ) ^ 3 / (9 * γ ^ 2)) * (1 / (γ ^ 2 - 16)) ^ 2 ≤ (K : ℝ) :=
    (le_max_left _ _).trans hK_min
  have hsqrtK_ge : 32 * (r : ℝ) * Real.sqrt (r : ℝ) ≤
      3 * γ * (γ ^ 2 - 16) * Real.sqrt (K : ℝ) := by
    have hsq_le : (32 * (r : ℝ) * Real.sqrt (r : ℝ) / (3 * γ * (γ ^ 2 - 16))) ^ 2 ≤
        (K : ℝ) := by
      have hrew : (32 * (r : ℝ) * Real.sqrt (r : ℝ) / (3 * γ * (γ ^ 2 - 16))) ^ 2 =
          (1024 * (r : ℝ) ^ 2 * (Real.sqrt (r : ℝ)) ^ 2 / (9 * γ ^ 2)) *
            (1 / (γ ^ 2 - 16)) ^ 2 := by
        field_simp [hγ_ne, hγ2_sub.ne']
        ring
      have hr3 : 1024 * (r : ℝ) ^ 2 * (Real.sqrt (r : ℝ)) ^ 2 = 1024 * (r : ℝ) ^ 3 := by
        rw [Real.sq_sqrt hr_pos.le]
        ring
      rw [hrew, hr3]
      exact hmain_le
    have hdiv_le : 32 * (r : ℝ) * Real.sqrt (r : ℝ) / (3 * γ * (γ ^ 2 - 16)) ≤
        Real.sqrt (K : ℝ) := by
      calc 32 * (r : ℝ) * Real.sqrt (r : ℝ) / (3 * γ * (γ ^ 2 - 16))
          = Real.sqrt ((32 * (r : ℝ) * Real.sqrt (r : ℝ) / (3 * γ * (γ ^ 2 - 16))) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (K : ℝ) := Real.sqrt_le_sqrt hsq_le
    linarith [(div_le_iff₀ (by positivity)).mp hdiv_le]
  have hηLE : fedAvgStepSize γ L E r K * L * (E : ℝ) =
      γ⁻¹ * (Real.sqrt (r : ℝ) / Real.sqrt (K : ℝ)) := by
    rw [fedAvgStepSize_mul_L_mul_E hγ_ne hL.ne' (by omega) r K, Real.sqrt_div hr_pos.le]
  have hdiv : 32 * (r : ℝ) * Real.sqrt (r : ℝ) / (3 * γ ^ 3 * (K : ℝ) * Real.sqrt (K : ℝ)) ≤
      3 * γ * (γ ^ 2 - 16) * Real.sqrt (K : ℝ) / (3 * γ ^ 3 * (K : ℝ) * Real.sqrt (K : ℝ)) :=
    div_le_div_of_nonneg_right hsqrtK_ge (by positivity)
  have hlhs_eq : (32 / 3 : ℝ) * (γ⁻¹ * (Real.sqrt (r : ℝ) / Real.sqrt (K : ℝ))) ^ 3 =
      32 * (r : ℝ) * Real.sqrt (r : ℝ) / (3 * γ ^ 3 * (K : ℝ) * Real.sqrt (K : ℝ)) := by
    field_simp [hγ_ne, hsqrtK_pos.ne', hK_pos.ne']
    rw [Real.sq_sqrt hr_pos.le, Real.sq_sqrt hK_pos.le]
    ring
  have hrhs_eq : 3 * γ * (γ ^ 2 - 16) * Real.sqrt (K : ℝ) /
        (3 * γ ^ 3 * (K : ℝ) * Real.sqrt (K : ℝ)) =
      (K : ℝ)⁻¹ - 16 * (γ⁻¹ * (Real.sqrt (r : ℝ) / Real.sqrt (K : ℝ))) ^ 2 / (r : ℝ) := by
    have hr2 : (Real.sqrt (r : ℝ)) ^ 2 = (r : ℝ) := Real.sq_sqrt hr_pos.le
    have hK2 : (Real.sqrt (K : ℝ)) ^ 2 = (K : ℝ) := Real.sq_sqrt hK_pos.le
    field_simp [hγ_ne, hsqrtK_pos.ne', hK_pos.ne', hr_pos.ne']
    rw [hr2, hK2]
    ring
  rw [hηLE]
  linarith

end ExponentialAndStepSizeBounds

end Papers.arxiv_2307_07406

end
