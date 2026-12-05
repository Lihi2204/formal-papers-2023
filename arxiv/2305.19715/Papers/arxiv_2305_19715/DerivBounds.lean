module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schlosser, "Infinite order
   differential operators associated with superoscillations in the half-plane barrier",
   arXiv:2305.19715 (v1), https://arxiv.org/abs/2305.19715v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2305_19715.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Complex.PartialDeriv

/-!
# Derivative Estimates, Gamma Coefficient Bounds, and Erratum #2 Counterexample

This module formalizes the exponential-type derivative estimate (`Eq_F_derivative_estimate`), the
Gamma/factorial upper bound required for the differential coefficient estimate (`Eq_c_estimate`),
and the explicit counterexample refuting the paper's general Gamma inequality (`main.tex:371`) at
`a = b = 13`, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_19715.norm_partialDeriv2D_le`: Cauchy derivative estimate
  $\|\partial_{z_1}^{n_1} \partial_{z_2}^{n_2} F(\mathbf{z})\|
  \le A (eB)^{n_1 + n_2} e^{B|\mathbf{z}|}$
  for entire functions satisfying $\|F(\mathbf{z})\| \le A e^{B|\mathbf{z}|}$.
* `Papers.arxiv_2305_19715.gamma_half_add_div_factorial_le`: sharp integer-index replacement
  for the coefficient inequality in `Eq_c_estimate`.
* `Papers.arxiv_2305_19715.not_gamma_paper_ineq_at_13` and
  `Papers.arxiv_2305_19715.not_gamma_paper_ineq`: counterexample showing the inequality
  $\Gamma(a+b+1) \le 2^{a+b+1} \Gamma(a+1/2) \Gamma(b+1/2)$ fails at $a = b = 13$.

## Source correspondence

* `main.tex` (`arXiv:2305.19715v1`, Section 3, L307–312,
  L366–373): derivative estimate and Gamma bounds.

## Formalization Notes

* Erratum #2 (`main.tex:371`): the claimed inequality
  $\Gamma(a+b+1) \le 2^{a+b+1} \Gamma(a+1/2) \Gamma(b+1/2)$ is false at $a = b = 13$
  (`not_gamma_paper_ineq_at_13`, `not_gamma_paper_ineq`). The integer-index estimate
  `gamma_half_add_div_factorial_le` supplies the valid bound needed for `Eq_c_estimate`.
-/

public section

namespace Papers.arxiv_2305_19715

/-! ### Derivative Estimate on $\mathbb{C}^2$ (`Eq_F_derivative_estimate`) -/

private lemma partialDeriv_comp_add {d : ℕ} (j : Fin d) (a : Fin d → ℂ)
    {H : (Fin d → ℂ) → ℂ} (hH : Differentiable ℂ H) :
    TauCeti.partialDeriv j (fun w ↦ H (a + w)) =
      fun w ↦ TauCeti.partialDeriv j H (a + w) := by
  ext w
  have hcomp : Differentiable ℂ (fun x : Fin d → ℂ ↦ H (a + x)) :=
    hH.comp (differentiable_pi.mpr fun i ↦
      (differentiable_const (a i)).add (differentiable_apply i))
  rw [TauCeti.partialDeriv_eq_deriv_update (hcomp w) j,
    TauCeti.partialDeriv_eq_deriv_update (hH (a + w)) j]
  have hfun : (fun s : ℂ ↦ H (a + Function.update w j s)) =
      fun s : ℂ ↦ H (Function.update (a + w) j (a j + s)) := by
    ext s
    congr 1
    ext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]
  rw [hfun]
  exact deriv_comp_const_add (fun s : ℂ ↦ H (Function.update (a + w) j s)) (a j) (w j)

private lemma iterate_partialDeriv_comp_add {d : ℕ} (j : Fin d) (k : ℕ)
    (a : Fin d → ℂ) {H : (Fin d → ℂ) → ℂ} (hH : Differentiable ℂ H) :
    (TauCeti.partialDeriv j)^[k] (fun w ↦ H (a + w)) =
      fun w ↦ (TauCeti.partialDeriv j)^[k] H (a + w) := by
  induction k generalizing H with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, partialDeriv_comp_add j a hH]
    exact ih (TauCeti.differentiable_partialDeriv hH j)

private lemma multiPartialDeriv_comp_add_fin_two (n₁ n₂ : ℕ) (a : Fin 2 → ℂ)
    {H : (Fin 2 → ℂ) → ℂ} (hH : Differentiable ℂ H) :
    Complex.multiPartialDeriv ![n₁, n₂] (fun w ↦ H (a + w)) 0 =
      Complex.multiPartialDeriv ![n₁, n₂] H a := by
  rw [Complex.multiPartialDeriv_fin_two, Complex.multiPartialDeriv_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [iterate_partialDeriv_comp_add 1 n₂ a hH,
    iterate_partialDeriv_comp_add 0 n₁ a (TauCeti.differentiable_iterate_partialDeriv hH 1 n₂)]
  dsimp only
  rw [add_zero]

/-- Derivative estimate (`Eq_F_derivative_estimate`, `main.tex:307-312`): if $F : \mathbb{C}^2 \to
\mathbb{C}$ is entire and satisfies $\|F(\mathbf{z})\| \le A e^{B |\mathbf{z}|}$ with $A \ge 0$
and $B > 0$, then $\|\partial_{z_1}^{n_1} \partial_{z_2}^{n_2} F(\mathbf{z})\| \le
A (e B)^{n_1 + n_2} e^{B |\mathbf{z}|}$ for all $n_1, n_2 \in \mathbb{N}$ and
$\mathbf{z} \in \mathbb{C}^2$. -/
theorem norm_partialDeriv2D_le {F : EuclideanSpace ℂ (Fin 2) → ℂ}
    (hF : Differentiable ℂ F) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hbound : ∀ z, ‖F z‖ ≤ A * Real.exp (B * ‖z‖))
    (n₁ n₂ : ℕ) (z : EuclideanSpace ℂ (Fin 2)) :
    ‖partialDeriv2D n₁ n₂ F z‖ ≤
      A * (Real.exp 1 * B) ^ (n₁ + n₂) * Real.exp (B * ‖z‖) := by
  let z₀ : Fin 2 → ℂ := EuclideanSpace.equiv (Fin 2) ℂ z
  let e : (Fin 2 → ℂ) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℂ).symm
  let G : (Fin 2 → ℂ) → ℂ := fun w ↦ toCoordFun F (z₀ + w)
  have hdF : Differentiable ℂ (toCoordFun F) := by
    rw [toCoordFun_def]
    exact hF.comp e.differentiable
  have hdG : Differentiable ℂ G :=
    hdF.comp (differentiable_pi.mpr fun i ↦
      (differentiable_const (z₀ i)).add (differentiable_apply i))
  have hshift : Complex.multiPartialDeriv ![n₁, n₂] G 0 = partialDeriv2D n₁ n₂ F z := by
    rw [partialDeriv2D_def]
    exact multiPartialDeriv_comp_add_fin_two n₁ n₂ z₀ hdF
  have hnorm_le (w : Fin 2 → ℂ) : ‖e w‖ ≤ ∑ j : Fin 2, ‖w j‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h0 : e w 0 = w 0 := rfl
    have h1 : e w 1 = w 1 := rfl
    rw [h0, h1]
    nlinarith [norm_nonneg (w 0), norm_nonneg (w 1),
      sq_nonneg ‖w 0‖, sq_nonneg ‖w 1‖, mul_nonneg (norm_nonneg (w 0)) (norm_nonneg (w 1))]
  let C : ℝ := A * Real.exp (B * ‖z‖)
  have hC : 0 ≤ C := mul_nonneg hA (Real.exp_pos _).le
  have hGbound : ∀ w : Fin 2 → ℂ, ‖G w‖ ≤ C * Real.exp (B * ∑ j : Fin 2, ‖w j‖) := by
    intro w
    have hGw : G w = F (z + e w) := by
      have hz : (EuclideanSpace.equiv (Fin 2) ℂ).symm (z₀ + w) = z + e w := by
        rw [map_add]
        exact congrArg (· + e w) ((EuclideanSpace.equiv (Fin 2) ℂ).symm_apply_apply z)
      dsimp [G]
      rw [toCoordFun_apply, hz]
    rw [hGw]
    refine (hbound (z + e w)).trans ?_
    calc A * Real.exp (B * ‖z + e w‖)
        ≤ A * Real.exp (B * (‖z‖ + ∑ j : Fin 2, ‖w j‖)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
          exact mul_le_mul_of_nonneg_left
            ((norm_add_le z (e w)).trans (add_le_add le_rfl (hnorm_le w))) hB.le
      _ = C * Real.exp (B * ∑ j : Fin 2, ‖w j‖) := by
          rw [mul_add, Real.exp_add, mul_assoc]
  have hfin : Complex.HasFiniteDerivTypeNorm (Real.exp 1 * B) G :=
    Complex.hasFiniteDerivTypeNorm_of_exp_bound hdG hC hB hGbound
  have htype : Complex.derivTypeNorm (Real.exp 1 * B) G ≤ C :=
    Complex.derivTypeNorm_le_of_exp_bound hdG hC hB hGbound
  have hmpd := Complex.norm_multiPartialDeriv_zero_le (mul_pos (Real.exp_pos 1) hB) hfin ![n₁, n₂]
  have hsum : (∑ j : Fin 2, ![n₁, n₂] j) = n₁ + n₂ := by
    simp [Fin.sum_univ_two]
  rw [hshift, hsum] at hmpd
  calc ‖partialDeriv2D n₁ n₂ F z‖
      ≤ Complex.derivTypeNorm (Real.exp 1 * B) G * (Real.exp 1 * B) ^ (n₁ + n₂) := hmpd
    _ ≤ C * (Real.exp 1 * B) ^ (n₁ + n₂) :=
        mul_le_mul_of_nonneg_right htype (pow_nonneg (mul_pos (Real.exp_pos 1) hB).le _)
    _ = A * (Real.exp 1 * B) ^ (n₁ + n₂) * Real.exp (B * ‖z‖) := by
        dsimp [C]; ring

/-! ### Gamma / Factorial Coefficient Bound (`Eq_c_estimate`) -/

private lemma factorial_eq_gamma_half_mul (n : ℕ) :
    (n.factorial : ℝ) =
      (2 : ℝ) ^ n / Real.sqrt Real.pi *
        Real.Gamma (((n + 1 : ℕ) : ℝ) / 2) * Real.Gamma (((n + 2 : ℕ) : ℝ) / 2) := by
  have hdup := Real.Gamma_mul_Gamma_add_half (((n + 1 : ℕ) : ℝ) / 2)
  have h1 : (((n + 1 : ℕ) : ℝ) / 2) + 1 / 2 = (((n + 2 : ℕ) : ℝ) / 2) := by
    push_cast; ring
  have h2 : 2 * (((n + 1 : ℕ) : ℝ) / 2) = (n : ℝ) + 1 := by
    push_cast; ring
  have h3 : (1 : ℝ) - ((n : ℝ) + 1) = -(n : ℝ) := by
    ring
  rw [h1, h2, h3, Real.Gamma_nat_eq_factorial, Real.rpow_neg (by norm_num),
    Real.rpow_natCast] at hdup
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have htwo : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  calc (n.factorial : ℝ)
      = (n.factorial : ℝ) * ((2 : ℝ) ^ n)⁻¹ * Real.sqrt Real.pi *
          ((2 : ℝ) ^ n / Real.sqrt Real.pi) := by
        field_simp [hpi, htwo]
    _ = Real.Gamma (((n + 1 : ℕ) : ℝ) / 2) * Real.Gamma (((n + 2 : ℕ) : ℝ) / 2) *
          ((2 : ℝ) ^ n / Real.sqrt Real.pi) := by rw [← hdup]
    _ = (2 : ℝ) ^ n / Real.sqrt Real.pi *
          Real.Gamma (((n + 1 : ℕ) : ℝ) / 2) * Real.Gamma (((n + 2 : ℕ) : ℝ) / 2) := by ring

private noncomputable def gammaRatio (n₁ n₂ : ℕ) : ℝ :=
  Real.Gamma (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) /
    (Real.Gamma (((n₁ + 2 : ℕ) : ℝ) / 2) * Real.Gamma (((n₂ + 2 : ℕ) : ℝ) / 2))

private lemma gammaRatio_nonneg (n₁ n₂ : ℕ) : 0 ≤ gammaRatio n₁ n₂ := by
  dsimp [gammaRatio]
  refine div_nonneg (Real.Gamma_pos_of_pos ?_).le
    (mul_pos (Real.Gamma_pos_of_pos ?_) (Real.Gamma_pos_of_pos ?_)).le
  · exact div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)
  · exact div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)
  · exact div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)

private lemma gammaRatio_comm (n₁ n₂ : ℕ) : gammaRatio n₁ n₂ = gammaRatio n₂ n₁ := by
  simp only [gammaRatio, add_comm n₁ n₂, mul_comm]

private lemma gammaRatio_zero_left (n : ℕ) : gammaRatio 0 n = 1 := by
  dsimp [gammaRatio]
  have h0 : ((2 : ℝ) / 2) = 1 := by norm_num
  have hadd : (((0 + n + 2 : ℕ) : ℝ) / 2) = (((n + 2 : ℕ) : ℝ) / 2) := by
    push_cast; ring
  have hpos : 0 < Real.Gamma (((n + 2 : ℕ) : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))
  simp only [zero_add] at hadd ⊢
  rw [h0, Real.Gamma_one, one_mul, div_self hpos.ne']

private lemma gammaRatio_zero_right (n : ℕ) : gammaRatio n 0 = 1 := by
  rw [gammaRatio_comm, gammaRatio_zero_left]

private lemma gammaRatio_one_one : gammaRatio 1 1 = 4 / Real.pi := by
  dsimp [gammaRatio]
  have hnum : (4 : ℝ) / 2 = ((1 : ℕ) : ℝ) + 1 := by norm_num
  have hden : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  rw [hnum, hden, Real.Gamma_nat_eq_factorial, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  calc (Nat.factorial 1 : ℝ) / ((1 / 2 * Real.sqrt Real.pi) * (1 / 2 * Real.sqrt Real.pi))
      = 1 / (1 / 4 * (Real.sqrt Real.pi * Real.sqrt Real.pi)) := by norm_num; ring
    _ = 4 / Real.pi := by rw [hsq]; field_simp [Real.pi_pos.ne']

private lemma gammaRatio_one_add_two (m : ℕ) :
    gammaRatio 1 (m + 2) = ((m + 3 : ℝ) / (m + 2 : ℝ)) * gammaRatio 1 m := by
  dsimp [gammaRatio]
  have hnum : (((1 + (m + 2) + 2 : ℕ) : ℝ) / 2) = (((1 + m + 2 : ℕ) : ℝ) / 2) + 1 := by
    push_cast; ring
  have hden : ((((m + 2) + 2 : ℕ) : ℝ) / 2) = (((m + 2 : ℕ) : ℝ) / 2) + 1 := by
    push_cast; ring
  have hne1 : (((1 + m + 2 : ℕ) : ℝ) / 2) ≠ 0 :=
    (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)).ne'
  have hne2 : (((m + 2 : ℕ) : ℝ) / 2) ≠ 0 :=
    (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)).ne'
  rw [hnum, hden, Real.Gamma_add_one hne1, Real.Gamma_add_one hne2]
  have hg1 : Real.Gamma (((1 + 2 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))).ne'
  have hgm : Real.Gamma (((m + 2 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))).ne'
  have h1m : (((1 + m + 2 : ℕ) : ℝ) / 2) = (m + 3 : ℝ) / 2 := by push_cast; ring
  have hm2 : (((m + 2 : ℕ) : ℝ) / 2) = (m + 2 : ℝ) / 2 := by push_cast; ring
  rw [h1m, hm2]
  have hm2ne : (m + 2 : ℝ) ≠ 0 := by positivity
  field_simp [hg1, hgm, hm2ne]

private lemma gammaRatio_one_le (n : ℕ) : gammaRatio 1 n ≤ (2 : ℝ) ^ (1 + n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [gammaRatio_zero_right]
    norm_num
  | one =>
    rw [gammaRatio_one_one]
    have hlt : 4 / Real.pi ≤ 4 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
    linarith [show (4 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 + 1 + 1) by norm_num]
  | more m ih _ =>
    rw [gammaRatio_one_add_two]
    have hfrac : (m + 3 : ℝ) / (m + 2 : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < m + 2)]
      linarith
    calc ((m + 3 : ℝ) / (m + 2 : ℝ)) * gammaRatio 1 m
        ≤ 2 * (2 : ℝ) ^ (1 + m + 1) :=
          mul_le_mul hfrac ih (gammaRatio_nonneg 1 m) (by norm_num)
      _ = (2 : ℝ) ^ (1 + m + 2) := by rw [← pow_succ']
      _ ≤ (2 : ℝ) ^ (1 + (m + 2) + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

private lemma gammaRatio_add_two_add_two (k m : ℕ) :
    gammaRatio (k + 2) (m + 2) = gammaRatio k (m + 2) + gammaRatio (k + 2) m := by
  dsimp [gammaRatio]
  let a : ℝ := ((k + 2 : ℕ) : ℝ) / 2
  let b : ℝ := ((m + 2 : ℕ) : ℝ) / 2
  have ha : 0 < a := div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)
  have hb : 0 < b := div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num)
  have h1 : (((k + 2 + (m + 2) + 2 : ℕ) : ℝ) / 2) = a + b + 1 := by
    dsimp [a, b]; push_cast; ring
  have h2 : (((k + 2 + 2 : ℕ) : ℝ) / 2) = a + 1 := by
    dsimp [a]; push_cast; ring
  have h3 : (((m + 2 + 2 : ℕ) : ℝ) / 2) = b + 1 := by
    dsimp [b]; push_cast; ring
  have h4 : (((k + (m + 2) + 2 : ℕ) : ℝ) / 2) = a + b := by
    dsimp [a, b]; push_cast; ring
  have h5 : (((k + 2 + m + 2 : ℕ) : ℝ) / 2) = a + b := by
    dsimp [a, b]; push_cast; ring
  rw [h1, h2, h3, h4, h5, Real.Gamma_add_one (add_pos ha hb).ne',
    Real.Gamma_add_one ha.ne', Real.Gamma_add_one hb.ne']
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  field_simp [ha.ne', hb.ne', hGa, hGb]
  ring

private lemma gammaRatio_le_aux (s : ℕ) :
    ∀ n₁ n₂ : ℕ, n₁ + n₂ ≤ s → gammaRatio n₁ n₂ ≤ (2 : ℝ) ^ (n₁ + n₂ + 1) := by
  induction s with
  | zero =>
    intro n₁ n₂ hs
    obtain rfl : n₁ = 0 := by omega
    obtain rfl : n₂ = 0 := by omega
    rw [gammaRatio_zero_left]
    norm_num
  | succ s ih =>
    intro n₁ n₂ hs
    match n₁, n₂ with
    | 0, n₂ =>
      rw [gammaRatio_zero_left]
      exact one_le_pow₀ (by norm_num)
    | n₁, 0 =>
      rw [gammaRatio_zero_right]
      exact one_le_pow₀ (by norm_num)
    | 1, n₂ => exact gammaRatio_one_le n₂
    | n₁, 1 =>
      rw [gammaRatio_comm]
      simpa [add_comm] using gammaRatio_one_le n₁
    | k + 2, m + 2 =>
      rw [gammaRatio_add_two_add_two]
      have h1 : gammaRatio k (m + 2) ≤ (2 : ℝ) ^ (k + m + 3) := by
        simpa [add_assoc] using ih k (m + 2) (by omega)
      have h2 : gammaRatio (k + 2) m ≤ (2 : ℝ) ^ (k + m + 3) := by
        simpa [add_assoc, add_left_comm, add_comm] using ih (k + 2) m (by omega)
      calc gammaRatio k (m + 2) + gammaRatio (k + 2) m
          ≤ (2 : ℝ) ^ (k + m + 3) + (2 : ℝ) ^ (k + m + 3) := add_le_add h1 h2
        _ = (2 : ℝ) ^ (k + m + 4) := by rw [← two_mul, ← pow_succ']
        _ ≤ (2 : ℝ) ^ (k + 2 + (m + 2) + 1) := pow_le_pow_right₀ (by norm_num) (by omega)

/-- Sharp Gamma/factorial estimate replacing the false step in `main.tex:371` for the
coefficient estimate `Eq_c_estimate` (`main.tex:367`): for all `n₁, n₂ : ℕ`,
$$\frac{\Gamma(\frac{n_1 + n_2 + 2}{2})}{n_1! n_2!} \le
\frac{\pi^2 \, 2^{\frac{n_1 + n_2 + 2}{2}}}{\Gamma(\frac{n_1 + 1}{2}) \Gamma(\frac{n_2 + 1}{2})}.$$
-/
theorem gamma_half_add_div_factorial_le (n₁ n₂ : ℕ) :
    Real.Gamma (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) / ((n₁.factorial : ℝ) * (n₂.factorial : ℝ)) ≤
      Real.pi ^ 2 * (2 : ℝ) ^ (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) /
        (Real.Gamma (((n₁ + 1 : ℕ) : ℝ) / 2) * Real.Gamma (((n₂ + 1 : ℕ) : ℝ) / 2)) := by
  let G₁ := Real.Gamma (((n₁ + 1 : ℕ) : ℝ) / 2)
  let G₂ := Real.Gamma (((n₂ + 1 : ℕ) : ℝ) / 2)
  let H₁ := Real.Gamma (((n₁ + 2 : ℕ) : ℝ) / 2)
  let H₂ := Real.Gamma (((n₂ + 2 : ℕ) : ℝ) / 2)
  have hG₁ : 0 < G₁ := Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))
  have hG₂ : 0 < G₂ := Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))
  have hH₁ : 0 < H₁ := Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))
  have hH₂ : 0 < H₂ := Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (by omega)) (by norm_num))
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hfac : (n₁.factorial : ℝ) * (n₂.factorial : ℝ) =
      (2 : ℝ) ^ (n₁ + n₂) / Real.pi * (G₁ * G₂) * (H₁ * H₂) := by
    rw [factorial_eq_gamma_half_mul n₁, factorial_eq_gamma_half_mul n₂]
    calc ((2 : ℝ) ^ n₁ / Real.sqrt Real.pi * G₁ * H₁) *
          ((2 : ℝ) ^ n₂ / Real.sqrt Real.pi * G₂ * H₂)
        = ((2 : ℝ) ^ n₁ * (2 : ℝ) ^ n₂) / (Real.sqrt Real.pi * Real.sqrt Real.pi) *
            (G₁ * G₂) * (H₁ * H₂) := by ring
      _ = (2 : ℝ) ^ (n₁ + n₂) / Real.pi * (G₁ * G₂) * (H₁ * H₂) := by
            rw [← pow_add, hsq]
  have hlhs :
      Real.Gamma (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) / ((n₁.factorial : ℝ) * (n₂.factorial : ℝ)) =
        Real.pi / ((2 : ℝ) ^ (n₁ + n₂) * (G₁ * G₂)) * gammaRatio n₁ n₂ := by
    rw [hfac]
    dsimp [gammaRatio, H₁, H₂]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hpow : (2 : ℝ) ^ (n₁ + n₂) ≠ 0 := by positivity
    field_simp [hpi, hpow, hG₁.ne', hG₂.ne', hH₁.ne', hH₂.ne']
  have hratio : gammaRatio n₁ n₂ ≤ (2 : ℝ) ^ (n₁ + n₂ + 1) :=
    gammaRatio_le_aux (n₁ + n₂) n₁ n₂ le_rfl
  have hexp : (1 : ℝ) ≤ ((n₁ + n₂ + 2 : ℕ) : ℝ) / 2 := by
    have h2 : (2 : ℝ) ≤ ((n₁ + n₂ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n₁ + n₂ + 2)
    linarith
  have htwo : (2 : ℝ) ≤ (2 : ℝ) ^ (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hpi_le : Real.pi ≤ Real.pi ^ 2 := by
    have := Real.pi_gt_three
    nlinarith
  have hnum : 2 * Real.pi ≤ Real.pi ^ 2 * (2 : ℝ) ^ (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) := by
    have := mul_le_mul hpi_le htwo (by norm_num) (by positivity)
    linarith
  calc Real.Gamma (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) / ((n₁.factorial : ℝ) * (n₂.factorial : ℝ))
      = Real.pi / ((2 : ℝ) ^ (n₁ + n₂) * (G₁ * G₂)) * gammaRatio n₁ n₂ := hlhs
    _ ≤ Real.pi / ((2 : ℝ) ^ (n₁ + n₂) * (G₁ * G₂)) * (2 : ℝ) ^ (n₁ + n₂ + 1) := by
        exact mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = 2 * Real.pi / (G₁ * G₂) := by
        rw [pow_succ']
        have hpow : (2 : ℝ) ^ (n₁ + n₂) ≠ 0 := by positivity
        field_simp [hpow, hG₁.ne', hG₂.ne']
    _ ≤ Real.pi ^ 2 * (2 : ℝ) ^ (((n₁ + n₂ + 2 : ℕ) : ℝ) / 2) / (G₁ * G₂) :=
        div_le_div_of_nonneg_right hnum (mul_pos hG₁ hG₂).le

/-! ### Erratum #2 Counterexample (`main.tex:371`) -/

/-- Erratum #2 counterexample (`main.tex:371`): at $a = b = 13$, the claimed inequality
$\Gamma(a+b+1) \le 2^{a+b+1} \Gamma(a+1/2) \Gamma(b+1/2)$ fails strictly, since
$2^{27} \Gamma(27/2)^2 = \frac{13 \cdot 25!}{2^{23}} \pi \binom{25}{12} < 26! = \Gamma(27)$. -/
theorem not_gamma_paper_ineq_at_13 :
    (2 : ℝ) ^ ((13 : ℝ) + 13 + 1) * Real.Gamma (13 + 1 / 2) * Real.Gamma (13 + 1 / 2) <
      Real.Gamma ((13 : ℝ) + 13 + 1) := by
  have hdup := Real.Gamma_mul_Gamma_add_half (13 : ℝ)
  have h13 : Real.Gamma (13 : ℝ) = (Nat.factorial 12 : ℝ) := by
    simpa [show (13 : ℝ) = ((12 : ℕ) : ℝ) + 1 by norm_num] using Real.Gamma_nat_eq_factorial 12
  have h26 : Real.Gamma (2 * (13 : ℝ)) = (Nat.factorial 25 : ℝ) := by
    simpa [show 2 * (13 : ℝ) = ((25 : ℕ) : ℝ) + 1 by norm_num] using Real.Gamma_nat_eq_factorial 25
  have h27 : Real.Gamma ((13 : ℝ) + 13 + 1) = (Nat.factorial 26 : ℝ) := by
    simpa [show (13 : ℝ) + 13 + 1 = ((26 : ℕ) : ℝ) + 1 by norm_num] using
      Real.Gamma_nat_eq_factorial 26
  have hpow25 : (2 : ℝ) ^ (1 - 2 * (13 : ℝ)) = ((2 : ℝ) ^ 25)⁻¹ := by
    rw [show (1 - 2 * (13 : ℝ)) = -(25 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpow27 : (2 : ℝ) ^ ((13 : ℝ) + 13 + 1) = (2 : ℝ) ^ 27 := by
    rw [show (13 : ℝ) + 13 + 1 = ((27 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h12 : (Nat.factorial 12 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 12)
  have h25 : (2 : ℝ) ^ 25 ≠ 0 := by norm_num
  have hhalf : Real.Gamma (13 + 1 / 2) =
      (Nat.factorial 25 : ℝ) / ((2 : ℝ) ^ 25 * (Nat.factorial 12 : ℝ)) * Real.sqrt Real.pi := by
    rw [h13, h26, hpow25] at hdup
    calc Real.Gamma (13 + 1 / 2)
        = ((Nat.factorial 12 : ℝ) * Real.Gamma (13 + 1 / 2)) / (Nat.factorial 12 : ℝ) := by
          field_simp [h12]
      _ = ((Nat.factorial 25 : ℝ) * ((2 : ℝ) ^ 25)⁻¹ * Real.sqrt Real.pi) /
            (Nat.factorial 12 : ℝ) := by
          rw [hdup]
      _ = (Nat.factorial 25 : ℝ) / ((2 : ℝ) ^ 25 * (Nat.factorial 12 : ℝ)) *
            Real.sqrt Real.pi := by
          field_simp [h12, h25]
  have hchoose : (Nat.factorial 25 : ℝ) =
      13 * (Nat.factorial 12 : ℝ) ^ 2 * (Nat.choose 25 12 : ℝ) := by
    have hnat : Nat.factorial 25 = Nat.factorial 12 * Nat.factorial 13 * Nat.choose 25 12 := by
      have h := (Nat.add_choose_mul_factorial_mul_factorial 12 13).symm
      rw [show Nat.choose (12 + 13) 13 = Nat.choose 25 12 from
        Nat.choose_symm (by norm_num : 12 ≤ 25)] at h
      simpa [mul_comm, mul_assoc, mul_left_comm] using h
    have h13fac : Nat.factorial 13 = 13 * Nat.factorial 12 := Nat.factorial_succ 12
    have hr : (Nat.factorial 25 : ℝ) =
        (Nat.factorial 12 : ℝ) * (13 * (Nat.factorial 12 : ℝ)) * (Nat.choose 25 12 : ℝ) := by
      exact_mod_cast (hnat.trans (by rw [h13fac]))
    linarith [hr]
  have h26fac : (Nat.factorial 26 : ℝ) = 26 * (Nat.factorial 25 : ℝ) := by
    exact_mod_cast Nat.factorial_succ 25
  have hpi_lt : Real.pi * (Nat.choose 25 12 : ℝ) < (2 : ℝ) ^ 24 := by
    have hc_nat : Nat.choose 25 12 = 5200300 := by
      rw [Nat.choose_eq_factorial_div_factorial (by omega)]
      norm_num [Nat.factorial]
    have hc : (Nat.choose 25 12 : ℝ) = 5200300 := by exact_mod_cast hc_nat
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    rw [hc]
    linarith
  rw [hhalf, hpow27, h27]
  have hlhs :
      (2 : ℝ) ^ 27 * ((Nat.factorial 25 : ℝ) / ((2 : ℝ) ^ 25 * (Nat.factorial 12 : ℝ)) *
          Real.sqrt Real.pi) *
        ((Nat.factorial 25 : ℝ) / ((2 : ℝ) ^ 25 * (Nat.factorial 12 : ℝ)) * Real.sqrt Real.pi) =
      (13 * (Nat.factorial 25 : ℝ) / (2 : ℝ) ^ 23) * (Real.pi * (Nat.choose 25 12 : ℝ)) := by
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    calc (2 : ℝ) ^ 27 * ((Nat.factorial 25 : ℝ) / ((2 : ℝ) ^ 25 * (Nat.factorial 12 : ℝ)) *
            Real.sqrt Real.pi) *
          ((Nat.factorial 25 : ℝ) / ((2 : ℝ) ^ 25 * (Nat.factorial 12 : ℝ)) * Real.sqrt Real.pi)
        = (2 : ℝ) ^ 27 * (Nat.factorial 25 : ℝ) * (Nat.factorial 25 : ℝ) *
            (Real.sqrt Real.pi * Real.sqrt Real.pi) /
            ((2 : ℝ) ^ 50 * (Nat.factorial 12 : ℝ) ^ 2) := by ring
      _ = (2 : ℝ) ^ 27 * (Nat.factorial 25 : ℝ) *
            (13 * (Nat.factorial 12 : ℝ) ^ 2 * (Nat.choose 25 12 : ℝ)) * Real.pi /
            ((2 : ℝ) ^ 50 * (Nat.factorial 12 : ℝ) ^ 2) := by rw [hsq, hchoose]
      _ = (13 * (Nat.factorial 25 : ℝ) / (2 : ℝ) ^ 23) * (Real.pi * (Nat.choose 25 12 : ℝ)) := by
          field_simp [h12]
  have hrhs :
      (Nat.factorial 26 : ℝ) = (13 * (Nat.factorial 25 : ℝ) / (2 : ℝ) ^ 23) * (2 : ℝ) ^ 24 := by
    rw [h26fac]; ring
  rw [hlhs, hrhs]
  exact mul_lt_mul_of_pos_left hpi_lt (by positivity)

/-- Negation of the general Gamma inequality claimed in `main.tex:371`. -/
theorem not_gamma_paper_ineq :
    ¬ (∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      Real.Gamma (a + b + 1) ≤
        (2 : ℝ) ^ (a + b + 1) * Real.Gamma (a + 1 / 2) * Real.Gamma (b + 1 / 2)) := by
  intro h
  have h13 := h 13 13 (by norm_num) (by norm_num)
  exact not_le_of_gt not_gamma_paper_ineq_at_13 h13

end Papers.arxiv_2305_19715
