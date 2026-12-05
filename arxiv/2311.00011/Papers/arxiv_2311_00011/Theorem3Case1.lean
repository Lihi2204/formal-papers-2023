/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Characterization of entire
   solutions of systems of quadratic trinomial difference and partial differential difference
   equations in $\mathbb{C}^n$", arXiv:2311.00011, https://arxiv.org/abs/2311.00011. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.FiniteOrder.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2311_00011.Basic
public import TauCeti.Analysis.Complex.PartialDeriv

import PaperLib.Analysis.SeveralComplexVariables.FiniteOrder.Borel
import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.Complex.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.MvPolynomial.Deriv

/-!
# Helper Calculus and Case 1 (`p₂ - p₁ = const`) for Theorem 3 of `arXiv:2311.00011`

This module provides the shift-differential commutation helpers and solves the Case 1 branch
($p_2 - p_1 = \eta \in \mathbb{C}$, $\partial_{z_0} p_1 \neq 0$, $\partial_{z_0} p_2 \neq 0$)
for Theorem `\ref{t3}` (`\eqref{e1.6}`) of `arXiv:2311.00011`.
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2311_00011

theorem partialDeriv0_comp_add {h : (Fin 2 → ℂ) → ℂ} (hh : Differentiable ℂ h)
    (c z : Fin 2 → ℂ) :
    TauCeti.partialDeriv 0 (fun w ↦ h (w + c)) z = TauCeti.partialDeriv 0 h (z + c) := by
  rw [TauCeti.partialDeriv_apply, TauCeti.partialDeriv_apply]
  have h1 : HasFDerivAt h (fderiv ℂ h (z + c)) (z + c) := (hh (z + c)).hasFDerivAt
  have h2 : HasFDerivAt (fun w : Fin 2 → ℂ ↦ w + c) (ContinuousLinearMap.id ℂ (Fin 2 → ℂ)) z :=
    (hasFDerivAt_id z).add_const c
  have hcomp : HasFDerivAt (fun w : Fin 2 → ℂ ↦ h (w + c))
      (fderiv ℂ h (z + c) ∘SL ContinuousLinearMap.id ℂ (Fin 2 → ℂ)) z :=
    h1.comp z h2
  rw [hcomp.fderiv]
  simp

theorem iterate_partialDeriv0_comp_add {h : (Fin 2 → ℂ) → ℂ} (hh : Differentiable ℂ h)
    (c : Fin 2 → ℂ) (k : ℕ) (z : Fin 2 → ℂ) :
    (TauCeti.partialDeriv 0)^[k] (fun w ↦ h (w + c)) z =
      (TauCeti.partialDeriv 0)^[k] h (z + c) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    have hfun : (TauCeti.partialDeriv 0)^[k] (fun w ↦ h (w + c)) =
        fun w ↦ (TauCeti.partialDeriv 0)^[k] h (w + c) := funext ih
    rw [hfun]
    exact partialDeriv0_comp_add (TauCeti.differentiable_iterate_partialDeriv hh 0 k) c z

theorem iterate_partialDeriv0_sub {h₁ h₂ : (Fin 2 → ℂ) → ℂ}
    (hh₁ : Differentiable ℂ h₁) (hh₂ : Differentiable ℂ h₂) (k : ℕ) (z : Fin 2 → ℂ) :
    (TauCeti.partialDeriv 0)^[k] (fun w ↦ h₁ w - h₂ w) z =
      (TauCeti.partialDeriv 0)^[k] h₁ z - (TauCeti.partialDeriv 0)^[k] h₂ z := by
  have hsub : (fun w ↦ h₁ w - h₂ w) = h₁ + (fun w ↦ (-1 : ℂ) * h₂ w) := by
    ext w; simp [sub_eq_add_neg]
  have hh2' : Differentiable ℂ (fun w ↦ (-1 : ℂ) * h₂ w) := hh₂.const_mul (-1)
  rw [hsub, TauCeti.iterate_partialDeriv_add hh₁ hh2' 0 k,
    TauCeti.iterate_partialDeriv_const_mul (-1 : ℂ) 0 k]
  simp [sub_eq_add_neg]

theorem iterate_mvExpPolyDerivStep_eq_zero_of_pderiv0_eq_zero
    (P : MvPolynomial (Fin 2) ℂ) (hP : MvPolynomial.pderiv 0 P = 0) {k : ℕ} (hk : 1 ≤ k) :
    (mvExpPolyDerivStep P)^[k] 1 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction m with
  | zero => simp [mvExpPolyDerivStep_def, hP]
  | succ m ih =>
    rw [iterate_succ_apply', ih (by omega), mvExpPolyDerivStep_def, map_zero, zero_mul, add_zero]

private lemma eval_eval₂_X1_case1 (Φ : Polynomial ℂ) (w : Fin 2 → ℂ) :
    MvPolynomial.eval w (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) Φ) = Φ.eval (w 1) := by
  induction Φ using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m r => simp

private lemma pderiv0_eval₂_X1_case1 (Φ : Polynomial ℂ) :
    MvPolynomial.pderiv (0 : Fin 2) (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) Φ) = 0 := by
  induction Φ using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m r => simp [MvPolynomial.pderiv_X]

theorem pderiv0_eq_zero_of_iterate_mvExpPolyDerivStep_eq_zero
    (P : MvPolynomial (Fin 2) ℂ) {k : ℕ} (hk : 1 ≤ k)
    (hH : (mvExpPolyDerivStep P)^[k] 1 = 0) :
    MvPolynomial.pderiv 0 P = 0 := by
  have hpd : ∀ z : Fin 2 → ℂ,
      (TauCeti.partialDeriv 0)^[k] (fun w ↦ Complex.exp (MvPolynomial.eval w P)) z =
        0 * Complex.exp (MvPolynomial.eval z P) := by
    intro z
    rw [iterate_partialDeriv_cexp_eval_finTwo P k z, hH, map_zero, zero_mul]
  obtain ⟨a₀, Q, ha₀, hPQ⟩ := MvPolynomial.eq_affine_finTwo_of_iterate_partialDeriv_cexp hk P 0 hpd
  have ha₀0 : a₀ = 0 := eq_zero_of_pow_eq_zero ha₀
  have hP_eq : P = Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) Q := by
    apply MvPolynomial.funext
    intro z
    rw [hPQ z, ha₀0, zero_mul, zero_add, eval_eval₂_X1_case1]
  rw [hP_eq]
  exact pderiv0_eval₂_X1_case1 Q

theorem exists_univariate_of_pderiv0_eq_zero
    (P : MvPolynomial (Fin 2) ℂ) (hP : MvPolynomial.pderiv 0 P = 0) :
    ∃ Q : Polynomial ℂ, ∀ z : Fin 2 → ℂ, MvPolynomial.eval z P = Q.eval (z 1) := by
  have hpd : ∀ z : Fin 2 → ℂ,
      (TauCeti.partialDeriv 0)^[1] (fun w ↦ Complex.exp (MvPolynomial.eval w P)) z =
        0 * Complex.exp (MvPolynomial.eval z P) := by
    intro z
    rw [iterate_partialDeriv_cexp_eval_finTwo P 1 z,
      iterate_mvExpPolyDerivStep_eq_zero_of_pderiv0_eq_zero P hP le_rfl, map_zero, zero_mul]
  obtain ⟨a₀, Q, ha₀, hPQ⟩ :=
    MvPolynomial.eq_affine_finTwo_of_iterate_partialDeriv_cexp le_rfl P 0 hpd
  have ha₀0 : a₀ = 0 := by simpa using ha₀
  exact ⟨Q, fun z ↦ by simpa [ha₀0] using hPQ z⟩

theorem solve_four_term_shift_cexp {w : ℂ} (hw1 : w ^ 2 ≠ 1) (c : Fin 2 → ℂ)
    (P : MvPolynomial (Fin 2) ℂ) (hP0 : MvPolynomial.pderiv 0 P = 0)
    (heq : ∀ z : Fin 2 → ℂ,
      trinomialA1 w * Complex.exp (MvPolynomial.eval (z + c) P) +
        trinomialA2 w * Complex.exp (-MvPolynomial.eval (z + c) P) -
        trinomialA1 w * Complex.exp (MvPolynomial.eval z P) -
        trinomialA2 w * Complex.exp (-MvPolynomial.eval z P) = 0) :
    ∃ (β γ : ℂ) (Φ : Polynomial ℂ),
      (∀ z₂ : ℂ, Φ.eval (z₂ + c 1) = Φ.eval z₂) ∧
      Complex.exp (β * c 1) = 1 ∧
      ∀ z : Fin 2 → ℂ, MvPolynomial.eval z P = β * z 1 + Φ.eval (z 1) + γ := by
  classical
  have hA1 := trinomialA1_ne_zero hw1
  obtain ⟨Q, hQ⟩ := exists_univariate_of_pderiv0_eq_zero P hP0
  by_cases hconst : ∃ a : ℂ, P = MvPolynomial.C a
  · obtain ⟨a, rfl⟩ := hconst
    exact ⟨0, a, 0, fun _ ↦ by simp, by simp, fun _ ↦ by simp⟩
  · let Pc : MvPolynomial (Fin 2) ℂ := translateMvPolynomial P c
    let coeff : Fin 4 → MvPolynomial (Fin 2) ℂ :=
      ![MvPolynomial.C (trinomialA1 w), MvPolynomial.C (trinomialA2 w),
        MvPolynomial.C (-trinomialA1 w), MvPolynomial.C (-trinomialA2 w)]
    let expn : Fin 4 → MvPolynomial (Fin 2) ℂ := ![Pc, -Pc, P, -P]
    have hsum : ∀ z : Fin 2 → ℂ,
        ∑ i : Fin 4, MvPolynomial.eval z (coeff i) *
          Complex.exp (MvPolynomial.eval z (expn i)) = 0 := by
      intro z
      simp only [Fin.sum_univ_four, coeff, expn, Pc, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, MvPolynomial.eval_C, map_neg, eval_translateMvPolynomial]
      linear_combination heq z
    have hcd02 : ∃ d : ℂ, Pc - P = MvPolynomial.C d := by
      by_contra hnc02
      push Not at hnc02
      have hiso : ∀ j ∈ (Finset.univ : Finset (Fin 4)), j ≠ 0 →
          ∀ d : ℂ, expn j - expn 0 ≠ MvPolynomial.C d := by
        intro j _ hj d hd
        fin_cases j
        · exact hj rfl
        · apply hconst
          have h2 : MvPolynomial.C (2 : ℂ) * Pc = MvPolynomial.C (-d) := by
            have hd' : -Pc - Pc = MvPolynomial.C d := hd
            calc MvPolynomial.C (2 : ℂ) * Pc = -(-Pc - Pc) := by simp only [map_ofNat]; ring
              _ = -MvPolynomial.C d := by rw [hd']
              _ = MvPolynomial.C (-d) := by simp
          refine ⟨-d / 2, MvPolynomial.funext fun z ↦ ?_⟩
          have hz := congrArg (MvPolynomial.eval (z - c)) h2
          simp only [Pc, map_mul, MvPolynomial.eval_C, eval_translateMvPolynomial,
            sub_add_cancel] at hz
          rw [MvPolynomial.eval_C]
          linear_combination (1 / 2 : ℂ) * hz
        · change expn 2 - expn 0 = MvPolynomial.C d at hd
          simp only [expn, Matrix.cons_val_zero, Matrix.cons_val] at hd
          exact hnc02 (-d) (by
            calc Pc - P = -(P - Pc) := by ring
              _ = -MvPolynomial.C d := by rw [hd]
              _ = MvPolynomial.C (-d) := by simp)
        · change expn 3 - expn 0 = MvPolynomial.C d at hd
          simp only [expn, Matrix.cons_val_zero, Matrix.cons_val] at hd
          have hadd : ∀ z : Fin 2 → ℂ,
              MvPolynomial.eval (z + ((1 : ℕ) : ℂ) • c) P + MvPolynomial.eval z P = -d := by
            intro z
            have hz := congrArg (MvPolynomial.eval z) hd
            simp only [Pc, map_neg, map_sub, eval_translateMvPolynomial, MvPolynomial.eval_C] at hz
            rw [Nat.cast_one, one_smul]
            linear_combination -hz
          exact hconst (MvPolynomial.eq_C_of_shift_add_eq_const P c le_rfl hadd)
      have hc0 := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
        Finset.univ coeff expn hsum (Finset.mem_univ 0) hiso
      have h00 := congrArg (MvPolynomial.eval 0) hc0
      simp only [coeff, Matrix.cons_val_zero, MvPolynomial.eval_C, map_zero] at h00
      exact hA1 h00
    obtain ⟨d, hd⟩ := hcd02
    have hgrp := MvPolynomial.sum_mul_cexp_const_diff_eq_zero
      Finset.univ coeff expn hsum (Finset.mem_univ 0) 0
    have hfilt : (Finset.univ : Finset (Fin 4)).filter
        (fun i ↦ ∃ a : ℂ, expn i - expn 0 = MvPolynomial.C a) = {0, 2} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨a, ha⟩
        fin_cases j
        · exact Or.inl rfl
        · exfalso
          apply hconst
          have h2 : MvPolynomial.C (2 : ℂ) * Pc = MvPolynomial.C (-a) := by
            have ha' : -Pc - Pc = MvPolynomial.C a := ha
            calc MvPolynomial.C (2 : ℂ) * Pc = -(-Pc - Pc) := by simp only [map_ofNat]; ring
              _ = -MvPolynomial.C a := by rw [ha']
              _ = MvPolynomial.C (-a) := by simp
          refine ⟨-a / 2, MvPolynomial.funext fun z ↦ ?_⟩
          have hz := congrArg (MvPolynomial.eval (z - c)) h2
          simp only [Pc, map_mul, MvPolynomial.eval_C, eval_translateMvPolynomial,
            sub_add_cancel] at hz
          rw [MvPolynomial.eval_C]
          linear_combination (1 / 2 : ℂ) * hz
        · exact Or.inr rfl
        · change expn 3 - expn 0 = MvPolynomial.C a at ha
          simp only [expn, Matrix.cons_val_zero, Matrix.cons_val] at ha
          exfalso
          have hadd : ∀ z : Fin 2 → ℂ,
              MvPolynomial.eval (z + ((1 : ℕ) : ℂ) • c) P + MvPolynomial.eval z P = -a := by
            intro z
            have hz := congrArg (MvPolynomial.eval z) ha
            simp only [Pc, map_neg, map_sub, eval_translateMvPolynomial, MvPolynomial.eval_C] at hz
            rw [Nat.cast_one, one_smul]
            linear_combination -hz
          exact hconst (MvPolynomial.eq_C_of_shift_add_eq_const P c le_rfl hadd)
      · rintro (rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨-d, by
            have : expn 2 - expn 0 = -(Pc - P) := by
              simp only [expn, Matrix.cons_val_zero, Matrix.cons_val]; ring
            rw [this, hd, map_neg]⟩
    rw [hfilt] at hgrp
    simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2), coeff, expn,
      Matrix.cons_val_zero, Matrix.cons_val, MvPolynomial.eval_C, sub_self,
      Complex.exp_zero, mul_one] at hgrp
    have hd0 : MvPolynomial.eval 0 P - MvPolynomial.eval 0 Pc = -d := by
      have hz := congrArg (MvPolynomial.eval 0) hd
      simp only [map_sub, MvPolynomial.eval_C] at hz
      linear_combination -hz
    rw [hd0] at hgrp
    have hexp_d : Complex.exp d = 1 := by
      have hmul : trinomialA1 w * (1 - Complex.exp (-d)) = 0 := by linear_combination hgrp
      rcases mul_eq_zero.mp hmul with h0 | h1
      · exact absurd h0 hA1
      · have heneg : Complex.exp (-d) = 1 := by linear_combination -h1
        rw [Complex.exp_neg] at heneg
        exact inv_eq_one.mp heneg
    have hQ_shift : ∀ w₂ : ℂ, Q.eval (w₂ + c 1) - Q.eval w₂ = d := by
      intro w₂
      have hz := congrArg (MvPolynomial.eval ![0, w₂]) hd
      simp only [Pc, map_sub, eval_translateMvPolynomial, MvPolynomial.eval_C, hQ] at hz
      simpa using hz
    by_cases hc1 : c 1 = 0
    · refine ⟨0, 0, Q, fun w₂ ↦ by simp [hc1], by simp, fun z ↦ ?_⟩
      rw [hQ z]
      ring
    · obtain ⟨β, γ, hQ_lin⟩ := Polynomial.eq_linear_of_shift_sub_eq_const Q hc1 hQ_shift
      have hβc : β * c 1 = d := by
        have := hQ_shift 0
        rw [hQ_lin] at this
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, zero_add, mul_zero] at this
        linear_combination this
      refine ⟨β, γ, 0, fun _ ↦ by simp, by rw [hβc, hexp_d], fun z ↦ ?_⟩
      rw [hQ z, hQ_lin]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_zero]
      ring


/-- Subcase 1 of Theorem `\ref{t3}` when $\partial_{z_0} p_1 \neq 0$,
$\partial_{z_0} p_2 \neq 0$, and $p_2 - p_1 = \eta \in \mathbb{C}$: yields Branch (i) with the
$(-1)^k$ phase factor and additive kernel remainders $P_f, P_g$. -/
theorem pderiv0_nonzero_case1 {k : ℕ} (hk : 1 ≤ k) (c : Fin 2 → ℂ) {w : ℂ}
    (hw1 : w ^ 2 ≠ 1) {f g : (Fin 2 → ℂ) → ℂ}
    (hf_diff : Differentiable ℂ f) (hg_diff : Differentiable ℂ g)
    (p₁ p₂ : MvPolynomial (Fin 2) ℂ)
    (hp₁0 : MvPolynomial.pderiv 0 p₁ ≠ 0) (hp₂0 : MvPolynomial.pderiv 0 p₂ ≠ 0)
    (h1 : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[k] f z =
      (trinomialA1 w * Complex.exp (MvPolynomial.eval z p₁) +
        trinomialA2 w * Complex.exp (-MvPolynomial.eval z p₁)) / Complex.sqrt 2)
    (h2 : ∀ z : Fin 2 → ℂ, g (z + c) - g z =
      (trinomialA2 w * Complex.exp (MvPolynomial.eval z p₁) +
        trinomialA1 w * Complex.exp (-MvPolynomial.eval z p₁)) / Complex.sqrt 2)
    (h3 : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[k] g z =
      (trinomialA1 w * Complex.exp (MvPolynomial.eval z p₂) +
        trinomialA2 w * Complex.exp (-MvPolynomial.eval z p₂)) / Complex.sqrt 2)
    (h4 : ∀ z : Fin 2 → ℂ, f (z + c) - f z =
      (trinomialA2 w * Complex.exp (MvPolynomial.eval z p₂) +
        trinomialA1 w * Complex.exp (-MvPolynomial.eval z p₂)) / Complex.sqrt 2)
    (hsub_case : ∃ η : ℂ, p₂ - p₁ = MvPolynomial.C η) :
    ∃ (α β γ η : ℂ) (Φ₁ : Polynomial ℂ) (P_f P_g : (Fin 2 → ℂ) → ℂ),
      α ≠ 0 ∧
      (∀ z₂, Φ₁.eval (z₂ + c 1) = Φ₁.eval z₂) ∧
      (c 1 ≠ 0 → Φ₁.natDegree ≤ 1) ∧
      Differentiable ℂ P_f ∧
      Differentiable ℂ P_g ∧
      (∀ z, (TauCeti.partialDeriv 0)^[k] P_f z = 0) ∧
      (∀ z, (TauCeti.partialDeriv 0)^[k] P_g z = 0) ∧
      (∀ z, P_f (z + c) = P_f z) ∧
      (∀ z, P_g (z + c) = P_g z) ∧
      Complex.exp (α * c 0 + β * c 1) =
        (trinomialA2 w * Complex.exp η) /
          ((-1 : ℂ) ^ k * trinomialA1 w * α ^ k + trinomialA2 w * Complex.exp η) ∧
      Complex.exp (2 * η) = 1 ∧
      α ^ k = -(((-1 : ℂ) ^ k * trinomialA1 w ^ 2 + trinomialA2 w ^ 2) /
        ((-1 : ℂ) ^ k * trinomialA1 w * trinomialA2 w * Complex.exp η)) ∧
      (∀ z, f z = (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ) +
        (-1 : ℂ) ^ k * trinomialA2 w *
          Complex.exp (-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ))) /
        (Complex.sqrt 2 * α ^ k) + P_f z) ∧
      (∀ z, g z = (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ + η) +
        (-1 : ℂ) ^ k * trinomialA2 w *
          Complex.exp (-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ + η))) /
        (Complex.sqrt 2 * α ^ k) + P_g z) := by
  classical
  have hA1 := trinomialA1_ne_zero hw1
  have hA2 := trinomialA2_ne_zero hw1
  have hsq2 : Complex.sqrt 2 ^ 2 = 2 := Complex.sq_sqrt 2
  have h2ne : Complex.sqrt 2 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq2; norm_num at hsq2
  let H₁ : MvPolynomial (Fin 2) ℂ := (mvExpPolyDerivStep p₂)^[k] 1
  let H₂ : MvPolynomial (Fin 2) ℂ := (mvExpPolyDerivStep (-p₂))^[k] 1
  let H₃ : MvPolynomial (Fin 2) ℂ := (mvExpPolyDerivStep p₁)^[k] 1
  let H₄ : MvPolynomial (Fin 2) ℂ := (mvExpPolyDerivStep (-p₁))^[k] 1
  have hH₁_ne : H₁ ≠ 0 := fun h0 ↦
    hp₂0 (pderiv0_eq_zero_of_iterate_mvExpPolyDerivStep_eq_zero p₂ hk h0)
  have hH₃_ne : H₃ ≠ 0 := fun h0 ↦
    hp₁0 (pderiv0_eq_zero_of_iterate_mvExpPolyDerivStep_eq_zero p₁ hk h0)
  have hp₁_nc : ∀ a : ℂ, p₁ ≠ MvPolynomial.C a := by
    rintro a rfl; exact hp₁0 MvPolynomial.pderiv_C
  have hp₂_nc : ∀ a : ℂ, p₂ ≠ MvPolynomial.C a := by
    rintro a rfl; exact hp₂0 MvPolynomial.pderiv_C
  have hfc_diff : Differentiable ℂ (fun u : Fin 2 → ℂ ↦ f (u + c)) :=
    hf_diff.comp (differentiable_id.add_const c)
  have hgc_diff : Differentiable ℂ (fun u : Fin 2 → ℂ ↦ g (u + c)) :=
    hg_diff.comp (differentiable_id.add_const c)
  have hE1 : ∀ z : Fin 2 → ℂ,
      trinomialA1 w * Complex.exp (MvPolynomial.eval (z + c) p₁) +
        trinomialA2 w * Complex.exp (-MvPolynomial.eval (z + c) p₁) -
        trinomialA1 w * Complex.exp (MvPolynomial.eval z p₁) -
        trinomialA2 w * Complex.exp (-MvPolynomial.eval z p₁) -
        trinomialA2 w * MvPolynomial.eval z H₁ * Complex.exp (MvPolynomial.eval z p₂) -
        trinomialA1 w * MvPolynomial.eval z H₂ * Complex.exp (-MvPolynomial.eval z p₂) = 0 := by
    intro z
    have hlhs : (TauCeti.partialDeriv 0)^[k] (fun u ↦ f (u + c) - f u) z =
        (TauCeti.partialDeriv 0)^[k] f (z + c) - (TauCeti.partialDeriv 0)^[k] f z := by
      rw [iterate_partialDeriv0_sub hfc_diff hf_diff k z,
        iterate_partialDeriv0_comp_add hf_diff c k z]
    have hrhs : (TauCeti.partialDeriv 0)^[k] (fun u ↦ f (u + c) - f u) z =
        (trinomialA2 w * MvPolynomial.eval z H₁ * Complex.exp (MvPolynomial.eval z p₂) +
          trinomialA1 w * MvPolynomial.eval z H₂ * Complex.exp (-MvPolynomial.eval z p₂)) /
          Complex.sqrt 2 := by
      have hfn : (fun u ↦ f (u + c) - f u) =
          (fun u ↦ (trinomialA2 w / Complex.sqrt 2) *
            Complex.exp (MvPolynomial.eval u p₂)) +
          (fun u ↦ (trinomialA1 w / Complex.sqrt 2) *
            Complex.exp (MvPolynomial.eval u (-p₂))) := by
        ext u; rw [h4 u]; simp only [Pi.add_apply, map_neg]; ring
      rw [hfn,
        TauCeti.iterate_partialDeriv_add
          ((MvPolynomial.differentiable_eval p₂).cexp.const_mul _)
          ((MvPolynomial.differentiable_eval (-p₂)).cexp.const_mul _) 0 k,
        Pi.add_apply, TauCeti.iterate_partialDeriv_const_mul _ 0 k,
        TauCeti.iterate_partialDeriv_const_mul _ 0 k]
      dsimp only
      rw [iterate_partialDeriv_cexp_eval_finTwo p₂ k z,
        iterate_partialDeriv_cexp_eval_finTwo (-p₂) k z]
      simp only [H₁, H₂, map_neg]
      ring
    rw [h1 (z + c), h1 z] at hlhs
    have hcomb := hlhs.symm.trans hrhs
    have hmul := congrArg (· * Complex.sqrt 2) hcomb
    field_simp [h2ne] at hmul
    linear_combination hmul
  have hE2 : ∀ z : Fin 2 → ℂ,
      trinomialA1 w * Complex.exp (MvPolynomial.eval (z + c) p₂) +
        trinomialA2 w * Complex.exp (-MvPolynomial.eval (z + c) p₂) -
        trinomialA1 w * Complex.exp (MvPolynomial.eval z p₂) -
        trinomialA2 w * Complex.exp (-MvPolynomial.eval z p₂) -
        trinomialA2 w * MvPolynomial.eval z H₃ * Complex.exp (MvPolynomial.eval z p₁) -
        trinomialA1 w * MvPolynomial.eval z H₄ * Complex.exp (-MvPolynomial.eval z p₁) = 0 := by
    intro z
    have hlhs : (TauCeti.partialDeriv 0)^[k] (fun u ↦ g (u + c) - g u) z =
        (TauCeti.partialDeriv 0)^[k] g (z + c) - (TauCeti.partialDeriv 0)^[k] g z := by
      rw [iterate_partialDeriv0_sub hgc_diff hg_diff k z,
        iterate_partialDeriv0_comp_add hg_diff c k z]
    have hrhs : (TauCeti.partialDeriv 0)^[k] (fun u ↦ g (u + c) - g u) z =
        (trinomialA2 w * MvPolynomial.eval z H₃ * Complex.exp (MvPolynomial.eval z p₁) +
          trinomialA1 w * MvPolynomial.eval z H₄ * Complex.exp (-MvPolynomial.eval z p₁)) /
          Complex.sqrt 2 := by
      have hfn : (fun u ↦ g (u + c) - g u) =
          (fun u ↦ (trinomialA2 w / Complex.sqrt 2) *
            Complex.exp (MvPolynomial.eval u p₁)) +
          (fun u ↦ (trinomialA1 w / Complex.sqrt 2) *
            Complex.exp (MvPolynomial.eval u (-p₁))) := by
        ext u; rw [h2 u]; simp only [Pi.add_apply, map_neg]; ring
      rw [hfn,
        TauCeti.iterate_partialDeriv_add
          ((MvPolynomial.differentiable_eval p₁).cexp.const_mul _)
          ((MvPolynomial.differentiable_eval (-p₁)).cexp.const_mul _) 0 k,
        Pi.add_apply, TauCeti.iterate_partialDeriv_const_mul _ 0 k,
        TauCeti.iterate_partialDeriv_const_mul _ 0 k]
      dsimp only
      rw [iterate_partialDeriv_cexp_eval_finTwo p₁ k z,
        iterate_partialDeriv_cexp_eval_finTwo (-p₁) k z]
      simp only [H₃, H₄, map_neg]
      ring
    rw [h3 (z + c), h3 z] at hlhs
    have hcomb := hlhs.symm.trans hrhs
    have hmul := congrArg (· * Complex.sqrt 2) hcomb
    field_simp [h2ne] at hmul
    linear_combination hmul
  let p₁c : MvPolynomial (Fin 2) ℂ := translateMvPolynomial p₁ c
  let p₂c : MvPolynomial (Fin 2) ℂ := translateMvPolynomial p₂ c
  have hp₁c_nc : ∀ a : ℂ, p₁c ≠ MvPolynomial.C a := by
    intro a ha; apply hp₁_nc a; refine MvPolynomial.funext fun z ↦ ?_
    have hz := congrArg (MvPolynomial.eval (z - c)) ha
    simp only [p₁c, eval_translateMvPolynomial, sub_add_cancel, MvPolynomial.eval_C] at hz
    rwa [MvPolynomial.eval_C]
  have hp₂c_nc : ∀ a : ℂ, p₂c ≠ MvPolynomial.C a := by
    intro a ha; apply hp₂_nc a; refine MvPolynomial.funext fun z ↦ ?_
    have hz := congrArg (MvPolynomial.eval (z - c)) ha
    simp only [p₂c, eval_translateMvPolynomial, sub_add_cancel, MvPolynomial.eval_C] at hz
    rwa [MvPolynomial.eval_C]
  have hp₁_add_nc : ∀ a : ℂ, p₁c + p₁ ≠ MvPolynomial.C a := by
    intro a ha; apply hp₁_nc (a / 2)
    have hadd : ∀ z : Fin 2 → ℂ,
        MvPolynomial.eval (z + ((1 : ℕ) : ℂ) • c) p₁ + MvPolynomial.eval z p₁ = a := by
      intro z; have hz := congrArg (MvPolynomial.eval z) ha
      simp only [p₁c, map_add, eval_translateMvPolynomial, MvPolynomial.eval_C] at hz
      rwa [Nat.cast_one, one_smul]
    obtain ⟨b, hb⟩ := MvPolynomial.eq_C_of_shift_add_eq_const p₁ c le_rfl hadd
    have h0 := hadd 0
    rw [zero_add, Nat.cast_one, one_smul, hb, MvPolynomial.eval_C, MvPolynomial.eval_C] at h0
    have hba : b = a / 2 := by linear_combination (1 / 2 : ℂ) * h0
    rwa [hba] at hb
  let coeff1 : Fin 6 → MvPolynomial (Fin 2) ℂ :=
    ![MvPolynomial.C (trinomialA1 w), MvPolynomial.C (trinomialA2 w),
      MvPolynomial.C (-trinomialA1 w), MvPolynomial.C (-trinomialA2 w),
      MvPolynomial.C (-trinomialA2 w) * H₁, MvPolynomial.C (-trinomialA1 w) * H₂]
  let expn1 : Fin 6 → MvPolynomial (Fin 2) ℂ := ![p₁c, -p₁c, p₁, -p₁, p₂, -p₂]
  have hsum1 : ∀ z : Fin 2 → ℂ,
      ∑ i : Fin 6, MvPolynomial.eval z (coeff1 i) *
        Complex.exp (MvPolynomial.eval z (expn1 i)) = 0 := by
    intro z
    simp only [Fin.sum_univ_six, coeff1, expn1, p₁c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, MvPolynomial.eval_C, map_mul, map_neg, eval_translateMvPolynomial]
    linear_combination hE1 z
  have hex_match : (∃ η : ℂ, p₂ - p₁ = MvPolynomial.C η) ∨
      (∃ η : ℂ, p₂ + p₁ = MvPolynomial.C η) ∨
      (∃ η : ℂ, p₂ - p₁c = MvPolynomial.C η) ∨
      (∃ η : ℂ, p₂ + p₁c = MvPolynomial.C η) := by
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨h53, h54, h51, h52⟩
    have hiso4 : ∀ j ∈ (Finset.univ : Finset (Fin 6)), j ≠ 4 →
        ∀ a : ℂ, expn1 j - expn1 4 ≠ MvPolynomial.C a := by
      intro j _ hj a ha
      fin_cases j
      · have ha' : p₁c - p₂ = MvPolynomial.C a := ha
        exact h51 (-a) (by
          calc p₂ - p₁c = -(p₁c - p₂) := by ring
            _ = -MvPolynomial.C a := by rw [ha']
            _ = MvPolynomial.C (-a) := by simp)
      · have ha' : -p₁c - p₂ = MvPolynomial.C a := ha
        exact h52 (-a) (by
          calc p₂ + p₁c = -(-p₁c - p₂) := by ring
            _ = -MvPolynomial.C a := by rw [ha']
            _ = MvPolynomial.C (-a) := by simp)
      · have ha' : p₁ - p₂ = MvPolynomial.C a := ha
        exact h53 (-a) (by
          calc p₂ - p₁ = -(p₁ - p₂) := by ring
            _ = -MvPolynomial.C a := by rw [ha']
            _ = MvPolynomial.C (-a) := by simp)
      · have ha' : -p₁ - p₂ = MvPolynomial.C a := ha
        exact h54 (-a) (by
          calc p₂ + p₁ = -(-p₁ - p₂) := by ring
            _ = -MvPolynomial.C a := by rw [ha']
            _ = MvPolynomial.C (-a) := by simp)
      · exact hj rfl
      · have ha' : -p₂ - p₂ = MvPolynomial.C a := ha
        apply hp₂_nc (-a / 2)
        refine MvPolynomial.funext fun z ↦ ?_
        have hz := congrArg (MvPolynomial.eval z) ha'
        simp only [map_sub, map_neg, MvPolynomial.eval_C] at hz
        rw [MvPolynomial.eval_C]; linear_combination -(1 / 2 : ℂ) * hz
    have hc4 := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
      Finset.univ coeff1 expn1 hsum1 (Finset.mem_univ 4) hiso4
    simp only [coeff1, Matrix.cons_val] at hc4
    have h00 := congrArg (MvPolynomial.eval 0) hc4
    simp only [map_mul, MvPolynomial.eval_C, map_zero, mul_eq_zero, neg_eq_zero] at h00
    rcases h00 with h0 | h0
    · exact hA2 h0
    · apply hH₁_ne
      apply MvPolynomial.funext; intro z
      have hz := congrArg (MvPolynomial.eval z) hc4
      simp only [map_mul, MvPolynomial.eval_C, map_zero, mul_eq_zero, neg_eq_zero] at hz
      rcases hz with hA | hHz
      · exact absurd hA hA2
      · exact hHz
  have hnc_two : ∀ (Q : MvPolynomial (Fin 2) ℂ), (∀ a : ℂ, Q ≠ MvPolynomial.C a) →
      ∀ a : ℂ, -Q - Q ≠ MvPolynomial.C a := by
    intro Q hQ a ha
    apply hQ (-a / 2)
    refine MvPolynomial.funext fun z ↦ ?_
    have hz := congrArg (MvPolynomial.eval z) ha
    simp only [map_sub, map_neg, MvPolynomial.eval_C] at hz
    rw [MvPolynomial.eval_C]; linear_combination -(1 / 2 : ℂ) * hz
  have hnc_two' : ∀ (Q : MvPolynomial (Fin 2) ℂ), (∀ a : ℂ, Q ≠ MvPolynomial.C a) →
      ∀ a : ℂ, Q - -Q ≠ MvPolynomial.C a := by
    intro Q hQ a ha
    exact hnc_two Q hQ (-a) (by
      have : -Q - Q = -(Q - -Q) := by ring
      rw [this, ha, map_neg])
  rcases hsub_case with ⟨η, hp₂_sub⟩
  have hp₂_eq : p₂ = p₁ + MvPolynomial.C η := by linear_combination hp₂_sub
  have hshift_p₁ : ∃ lam : ℂ, p₁c - p₁ = MvPolynomial.C lam := by
    by_contra hnc_shift
    push Not at hnc_shift
    have hiso0 : ∀ j ∈ (Finset.univ : Finset (Fin 6)), j ≠ 0 →
        ∀ a : ℂ, expn1 j - expn1 0 ≠ MvPolynomial.C a := by
      intro j _ hj a ha
      fin_cases j
      · exact hj rfl
      · exact hnc_two p₁c hp₁c_nc a ha
      · have ha' : p₁ - p₁c = MvPolynomial.C a := ha
        exact hnc_shift (-a) (by
          calc p₁c - p₁ = -(p₁ - p₁c) := by ring
            _ = -MvPolynomial.C a := by rw [ha']
            _ = MvPolynomial.C (-a) := by simp)
      · have ha' : -p₁ - p₁c = MvPolynomial.C a := ha
        exact hp₁_add_nc (-a) (by
          calc p₁c + p₁ = -(-p₁ - p₁c) := by ring
            _ = -MvPolynomial.C a := by rw [ha']
            _ = MvPolynomial.C (-a) := by simp)
      · have ha' : p₂ - p₁c = MvPolynomial.C a := ha
        exact hnc_shift (η - a) (by
          calc p₁c - p₁ = MvPolynomial.C η - (p₂ - p₁c) := by rw [hp₂_eq]; ring
            _ = MvPolynomial.C η - MvPolynomial.C a := by rw [ha']
            _ = MvPolynomial.C (η - a) := by simp)
      · have ha' : -p₂ - p₁c = MvPolynomial.C a := ha
        exact hp₁_add_nc (-η - a) (by
          calc p₁c + p₁ = MvPolynomial.C (-η) - (-p₂ - p₁c) := by rw [hp₂_eq, map_neg]; ring
            _ = MvPolynomial.C (-η) - MvPolynomial.C a := by rw [ha']
            _ = MvPolynomial.C (-η - a) := by simp)
    have hc0 := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
      Finset.univ coeff1 expn1 hsum1 (Finset.mem_univ 0) hiso0
    have h00 := congrArg (MvPolynomial.eval 0) hc0
    simp only [coeff1, Matrix.cons_val_zero, MvPolynomial.eval_C, map_zero] at h00
    exact hA1 h00
  obtain ⟨lam, hlam⟩ := hshift_p₁
  have hfilt0 : (Finset.univ : Finset (Fin 6)).filter
      (fun i ↦ ∃ a : ℂ, expn1 i - expn1 0 = MvPolynomial.C a) = {0, 2, 4} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha⟩
      fin_cases j
      · exact Or.inl rfl
      · exact absurd ha (hnc_two p₁c hp₁c_nc a)
      · exact Or.inr (Or.inl rfl)
      · have ha' : -p₁ - p₁c = MvPolynomial.C a := ha
        exfalso; apply hp₁_add_nc (-a)
        calc p₁c + p₁ = -(-p₁ - p₁c) := by ring
          _ = -MvPolynomial.C a := by rw [ha']
          _ = MvPolynomial.C (-a) := by simp
      · exact Or.inr (Or.inr rfl)
      · have ha' : -p₂ - p₁c = MvPolynomial.C a := ha
        exfalso; apply hp₁_add_nc (-η - a)
        calc p₁c + p₁ = -(-p₂ - p₁c) - MvPolynomial.C η := by rw [hp₂_eq]; ring
          _ = -MvPolynomial.C a - MvPolynomial.C η := by rw [ha']
          _ = MvPolynomial.C (-η - a) := by simp; ring
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨-lam, by
          have : expn1 2 - expn1 0 = -(p₁c - p₁) := by
            simp only [expn1, Matrix.cons_val_zero, Matrix.cons_val]; ring
          rw [this, hlam, map_neg]⟩
      · exact ⟨η - lam, by
          have : expn1 4 - expn1 0 = MvPolynomial.C η - (p₁c - p₁) := by
            simp only [expn1, Matrix.cons_val_zero, Matrix.cons_val, hp₂_eq]; ring
          rw [this, hlam, map_sub]⟩
  have hgrp0 := MvPolynomial.sum_mul_cexp_const_diff_eq_zero
    Finset.univ coeff1 expn1 hsum1 (Finset.mem_univ 0)
  simp_rw [hfilt0] at hgrp0
  have hfilt1 : (Finset.univ : Finset (Fin 6)).filter
      (fun i ↦ ∃ a : ℂ, expn1 i - expn1 1 = MvPolynomial.C a) = {1, 3, 5} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha⟩
      fin_cases j
      · exact absurd ha (hnc_two' p₁c hp₁c_nc a)
      · exact Or.inl rfl
      · have ha' : p₁ - (-p₁c) = MvPolynomial.C a := ha
        exfalso; apply hp₁_add_nc a
        calc p₁c + p₁ = p₁ - (-p₁c) := by ring
          _ = MvPolynomial.C a := ha'
      · exact Or.inr (Or.inl rfl)
      · have ha' : p₂ - (-p₁c) = MvPolynomial.C a := ha
        exfalso; apply hp₁_add_nc (a - η)
        calc p₁c + p₁ = (p₂ - (-p₁c)) - MvPolynomial.C η := by rw [hp₂_eq]; ring
          _ = MvPolynomial.C a - MvPolynomial.C η := by rw [ha']
          _ = MvPolynomial.C (a - η) := by simp
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨lam, by
          have : expn1 3 - expn1 1 = p₁c - p₁ := by
            simp only [expn1, Matrix.cons_val_one, Matrix.cons_val]; ring
          rw [this, hlam]⟩
      · exact ⟨lam - η, by
          have : expn1 5 - expn1 1 = (p₁c - p₁) - MvPolynomial.C η := by
            simp only [expn1, Matrix.cons_val_one, Matrix.cons_val, hp₂_eq]; ring
          rw [this, hlam, map_sub]⟩
  have hgrp1 := MvPolynomial.sum_mul_cexp_const_diff_eq_zero
    Finset.univ coeff1 expn1 hsum1 (Finset.mem_univ 1)
  simp_rw [hfilt1] at hgrp1
  have hlam_eval :
      ∀ z : Fin 2 → ℂ, MvPolynomial.eval (z + c) p₁ - MvPolynomial.eval z p₁ = lam := by
    intro z
    have hz := congrArg (MvPolynomial.eval z) hlam
    simp only [p₁c, map_sub, eval_translateMvPolynomial, MvPolynomial.eval_C] at hz
    exact hz
  have hH₁_const : ∀ z : Fin 2 → ℂ,
      trinomialA2 w * MvPolynomial.eval z H₁ * Complex.exp η =
        trinomialA1 w * (Complex.exp lam - 1) := by
    intro z
    have hz := hgrp0 z
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hz
    simp only [coeff1, expn1, p₁c, Matrix.cons_val_zero, Matrix.cons_val,
      MvPolynomial.eval_C, map_mul, eval_translateMvPolynomial,
      hp₂_eq, map_add, sub_self, Complex.exp_zero, mul_one] at hz
    have hd1 : MvPolynomial.eval z p₁ - MvPolynomial.eval (z + c) p₁ = -lam := by
      linear_combination -hlam_eval z
    have hd2 : MvPolynomial.eval z p₁ + η - MvPolynomial.eval (z + c) p₁ = η - lam := by
      linear_combination -hlam_eval z
    rw [hd1, hd2, Complex.exp_sub, Complex.exp_neg, div_eq_mul_inv] at hz
    have hmul := congrArg (· * Complex.exp lam) hz
    simp only [add_mul, mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero lam), mul_one] at hmul
    linear_combination -hmul
  have hH₂_const : ∀ z : Fin 2 → ℂ,
      trinomialA1 w * MvPolynomial.eval z H₂ * Complex.exp (-η) =
        trinomialA2 w * (Complex.exp (-lam) - 1) := by
    intro z
    have hz := hgrp1 z
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hz
    simp only [coeff1, expn1, p₁c, Matrix.cons_val_one, Matrix.cons_val,
      MvPolynomial.eval_C, map_mul, map_neg,
      eval_translateMvPolynomial, hp₂_eq, map_add, sub_self, Complex.exp_zero, mul_one] at hz
    have hd1 : -MvPolynomial.eval z p₁ - -MvPolynomial.eval (z + c) p₁ = lam := by
      linear_combination hlam_eval z
    have hd2 : -(MvPolynomial.eval z p₁ + η) - -MvPolynomial.eval (z + c) p₁ = lam - η := by
      linear_combination hlam_eval z
    rw [hd1, hd2, Complex.exp_sub, div_eq_mul_inv] at hz
    have hmul := congrArg (· * Complex.exp (-lam)) hz
    have hinv : Complex.exp lam * Complex.exp (-lam) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hprod : Complex.exp lam * ((Complex.exp η)⁻¹ * Complex.exp (-lam)) = Complex.exp (-η) := by
      rw [Complex.exp_neg η]
      linear_combination (Complex.exp η)⁻¹ * hinv
    simp only [add_mul, mul_assoc, hinv, mul_one] at hmul
    rw [hprod] at hmul
    linear_combination -hmul
  have hH₃_val : ∀ z : Fin 2 → ℂ,
      MvPolynomial.eval z H₃ =
        trinomialA1 w * (Complex.exp lam - 1) / (trinomialA2 w * Complex.exp η) := by
    have hH₃_eq_H₁ : H₃ = H₁ := by
      have hstep_eq : ∀ j : ℕ, (mvExpPolyDerivStep p₁)^[j] 1 =
          (mvExpPolyDerivStep p₂)^[j] 1 := by
        intro j; induction j with
        | zero => rfl
        | succ j ih =>
          rw [iterate_succ_apply', iterate_succ_apply', ih]
          simp only [mvExpPolyDerivStep_def, hp₂_eq, map_add, MvPolynomial.pderiv_C, add_zero]
      exact hstep_eq k
    intro z; rw [hH₃_eq_H₁]
    have hz := hH₁_const z
    rw [eq_div_iff (mul_ne_zero hA2 (Complex.exp_ne_zero η))]
    linear_combination hz
  let C₃ : ℂ := trinomialA1 w * (Complex.exp lam - 1) / (trinomialA2 w * Complex.exp η)
  have hpd_p₁ : ∀ z : Fin 2 → ℂ,
      (TauCeti.partialDeriv 0)^[k] (fun u ↦ Complex.exp (MvPolynomial.eval u p₁)) z =
        C₃ * Complex.exp (MvPolynomial.eval z p₁) := fun z ↦ by
    rw [iterate_partialDeriv_cexp_eval_finTwo p₁ k z, hH₃_val z]
  obtain ⟨α, β, Φ₁, hαk, hΦ₁_per, hΦ₁_lin, hp₁_form⟩ :=
    MvPolynomial.eq_affine_add_periodic_finTwo_of_iterate_partialDeriv_cexp_and_shift
      hk le_rfl p₁ C₃ c lam (by simpa using hpd_p₁) (by simpa using hlam_eval)
  let γ : ℂ := Φ₁.eval 0
  let Φ₁₀ : Polynomial ℂ := Φ₁ - Polynomial.C γ
  have hp₁_form' : ∀ z : Fin 2 → ℂ,
      MvPolynomial.eval z p₁ = α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ := fun z ↦ by
    rw [hp₁_form z]; simp only [Φ₁₀, γ, Polynomial.eval_sub, Polynomial.eval_C]; ring
  have hα_ne : α ≠ 0 := by
    intro hα0; apply hp₁0
    apply pderiv0_eq_zero_of_iterate_mvExpPolyDerivStep_eq_zero p₁ hk
    apply MvPolynomial.funext; intro z
    rw [hH₃_val z]
    change C₃ = MvPolynomial.eval z 0
    rw [← hαk, hα0, zero_pow (by omega : k ≠ 0), map_zero]
  have hH₁_eval : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z H₁ = α ^ k := by
    intro z
    have h1 := iterate_partialDeriv_cexp_eval_finTwo p₂ k z
    have hfn : (fun u ↦ Complex.exp (MvPolynomial.eval u p₂)) =
        fun u ↦ Complex.exp (α * u 0 + β * u 1 + Φ₁₀.eval (u 1) + (γ + η)) := by
      ext u; congr 1; simp only [hp₂_eq, map_add, MvPolynomial.eval_C, hp₁_form' u]; ring
    rw [hfn, iterate_partialDeriv_cexp_affine_finTwo α β (γ + η) Φ₁₀ k z] at h1
    have hexp_eq : Complex.exp (α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + (γ + η)) =
        Complex.exp (MvPolynomial.eval z p₂) := by
      congr 1; simp only [hp₂_eq, map_add, MvPolynomial.eval_C, hp₁_form' z]; ring
    rw [hexp_eq] at h1
    exact (mul_right_cancel₀ (Complex.exp_ne_zero _) h1).symm
  have hH₂_eval : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z H₂ = (-α) ^ k := by
    intro z
    have h1 := iterate_partialDeriv_cexp_eval_finTwo (-p₂) k z
    have hfn : (fun u ↦ Complex.exp (MvPolynomial.eval u (-p₂))) =
        fun u ↦ Complex.exp (-(α * u 0 + β * u 1 + Φ₁₀.eval (u 1) + (γ + η))) := by
      ext u; congr 1; simp only [hp₂_eq, map_neg, map_add, MvPolynomial.eval_C, hp₁_form' u]; ring
    rw [hfn, iterate_partialDeriv_cexp_neg_affine_finTwo α β (γ + η) Φ₁₀ k z] at h1
    have hexp_eq : Complex.exp (-(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + (γ + η))) =
        Complex.exp (MvPolynomial.eval z (-p₂)) := by
      congr 1; simp only [hp₂_eq, map_neg, map_add, MvPolynomial.eval_C, hp₁_form' z]; ring
    rw [hexp_eq] at h1
    exact (mul_right_cancel₀ (Complex.exp_ne_zero _) h1).symm
  have hrel1 : trinomialA2 w * α ^ k * Complex.exp η = trinomialA1 w * (Complex.exp lam - 1) := by
    have hz := hH₁_const 0; rwa [hH₁_eval 0] at hz
  have hrel2 : trinomialA1 w * (-α) ^ k * Complex.exp (-η) =
      trinomialA2 w * (Complex.exp (-lam) - 1) := by
    have hz := hH₂_const 0; rwa [hH₂_eval 0] at hz
  -- From `hE2` at `z = 0` and `z = ![1 / α, 0]`, deduce `exp (2 * η) = 1`
  have hexp_2η : Complex.exp (2 * η) = 1 := by
    have hH₃_0 : ∀ z, MvPolynomial.eval z H₃ = α ^ k := fun z ↦ by
      rw [hH₃_val z]; exact hαk.symm
    have hH₄_0 : ∀ z, MvPolynomial.eval z H₄ = (-α) ^ k := by
      have hstep_eq : H₄ = H₂ := by
        have : ∀ j : ℕ, (mvExpPolyDerivStep (-p₁))^[j] 1 =
            (mvExpPolyDerivStep (-p₂))^[j] 1 := by
          intro j; induction j with
          | zero => rfl
          | succ j ih =>
            rw [iterate_succ_apply', iterate_succ_apply', ih]
            have : -p₂ = -p₁ - MvPolynomial.C η := by rw [hp₂_eq]; ring
            simp only [mvExpPolyDerivStep_def, this, map_sub, MvPolynomial.pderiv_C, sub_zero]
        exact this k
      rw [hstep_eq]; exact hH₂_eval
    have hE2_eval : ∀ z : Fin 2 → ℂ,
        (trinomialA1 w * Complex.exp η * (Complex.exp lam - 1) - trinomialA2 w * α ^ k) *
          Complex.exp (MvPolynomial.eval z p₁) +
        (trinomialA2 w * Complex.exp (-η) * (Complex.exp (-lam) - 1) - trinomialA1 w * (-α) ^ k) *
          Complex.exp (-MvPolynomial.eval z p₁) = 0 := by
      intro z
      have hz := hE2 z
      have hp₂z : MvPolynomial.eval z p₂ = MvPolynomial.eval z p₁ + η := by
        simp [hp₂_eq]
      have hp₂zc : MvPolynomial.eval (z + c) p₂ = MvPolynomial.eval z p₁ + η + lam := by
        simp only [hp₂_eq, map_add, MvPolynomial.eval_C]; linear_combination hlam_eval z
      rw [hp₂zc, hp₂z, hH₃_0 z, hH₄_0 z] at hz
      have he1 : Complex.exp (MvPolynomial.eval z p₁ + η + lam) =
          Complex.exp (MvPolynomial.eval z p₁) * Complex.exp η * Complex.exp lam := by
        rw [Complex.exp_add, Complex.exp_add]
      have he2 : Complex.exp (-(MvPolynomial.eval z p₁ + η + lam)) =
          Complex.exp (-MvPolynomial.eval z p₁) * Complex.exp (-η) * Complex.exp (-lam) := by
        rw [show -(MvPolynomial.eval z p₁ + η + lam) =
          -MvPolynomial.eval z p₁ + -η + -lam by ring, Complex.exp_add, Complex.exp_add]
      have he3 : Complex.exp (MvPolynomial.eval z p₁ + η) =
          Complex.exp (MvPolynomial.eval z p₁) * Complex.exp η := Complex.exp_add _ _
      have he4 : Complex.exp (-(MvPolynomial.eval z p₁ + η)) =
          Complex.exp (-MvPolynomial.eval z p₁) * Complex.exp (-η) := by
        rw [show -(MvPolynomial.eval z p₁ + η) = -MvPolynomial.eval z p₁ + -η by ring,
          Complex.exp_add]
      rw [he1, he2, he3, he4] at hz
      linear_combination hz
    have h0 := hE2_eval 0
    have h1 := hE2_eval ![1 / α, 0]
    have hp₁_1 : MvPolynomial.eval ![1 / α, 0] p₁ = MvPolynomial.eval 0 p₁ + 1 := by
      rw [hp₁_form' ![1 / α, 0], hp₁_form' 0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, mul_zero]
      have hmul1 : α * (1 / α) = 1 := mul_one_div_cancel hα_ne
      linear_combination hmul1
    rw [hp₁_1, Complex.exp_add, neg_add, Complex.exp_add] at h1
    set C₁ : ℂ := trinomialA1 w * Complex.exp η * (Complex.exp lam - 1) - trinomialA2 w * α ^ k
    set C₂ : ℂ := trinomialA2 w * Complex.exp (-η) * (Complex.exp (-lam) - 1) -
      trinomialA1 w * (-α) ^ k
    have hC1_zero : C₁ = 0 := by
      have hcomb : C₁ * Complex.exp (MvPolynomial.eval 0 p₁) *
          (Complex.exp 1 - Complex.exp (-1)) = 0 := by
        calc C₁ * Complex.exp (MvPolynomial.eval 0 p₁) * (Complex.exp 1 - Complex.exp (-1))
            = (C₁ * (Complex.exp (MvPolynomial.eval 0 p₁) * Complex.exp 1) +
                C₂ * (Complex.exp (-MvPolynomial.eval 0 p₁) * Complex.exp (-1))) -
              (C₁ * Complex.exp (MvPolynomial.eval 0 p₁) +
                C₂ * Complex.exp (-MvPolynomial.eval 0 p₁)) * Complex.exp (-1) := by ring
          _ = 0 - 0 * Complex.exp (-1) := by rw [h1, h0]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hcomb with hC | hdiff_e
      · exact (mul_eq_zero.mp hC).resolve_right (Complex.exp_ne_zero _)
      · exfalso
        have he12 : Complex.exp (2 : ℂ) = 1 := by
          have h1m1 : Complex.exp (1 : ℂ) = Complex.exp (-1 : ℂ) := by linear_combination hdiff_e
          calc Complex.exp (2 : ℂ) = Complex.exp (1 + 1 : ℂ) := by norm_num
            _ = Complex.exp (1 : ℂ) * Complex.exp (1 : ℂ) := Complex.exp_add 1 1
            _ = Complex.exp (-1 : ℂ) * Complex.exp (1 : ℂ) := by rw [h1m1]
            _ = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        have hreal : Real.exp 2 = 1 := by
          have h2c : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
          have := congrArg Complex.re he12
          rwa [h2c, ← Complex.ofReal_exp, Complex.ofReal_re] at this
        have hgt : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
        linarith
    have hrel3 : trinomialA2 w * α ^ k = trinomialA1 w * Complex.exp η * (Complex.exp lam - 1) := by
      dsimp only [C₁] at hC1_zero; linear_combination -hC1_zero
    have hsq_e : trinomialA2 w * α ^ k * Complex.exp (2 * η) = trinomialA2 w * α ^ k := by
      calc trinomialA2 w * α ^ k * Complex.exp (2 * η)
          = (trinomialA2 w * α ^ k * Complex.exp η) * Complex.exp η := by
              rw [show (2 : ℂ) * η = η + η by ring, Complex.exp_add]; ring
        _ = trinomialA1 w * Complex.exp η * (Complex.exp lam - 1) := by rw [hrel1]; ring
        _ = trinomialA2 w * α ^ k := hrel3.symm
    exact mul_left_cancel₀ (mul_ne_zero hA2 (pow_ne_zero k hα_ne)) (by simpa using hsq_e)
  have hlam_c : α * c 0 + β * c 1 = lam := by
    have hz := hlam_eval 0
    rw [hp₁_form' (0 + c), hp₁_form' 0, zero_add] at hz
    simp only [Pi.zero_apply, mul_zero, zero_add] at hz
    have hΦ0 : Φ₁₀.eval (c 1) = Φ₁₀.eval 0 := by
      have := hΦ₁_per 0
      simp only [Φ₁₀, γ, Polynomial.eval_sub, Polynomial.eval_C, zero_add] at this ⊢
      linear_combination this
    rw [hΦ0] at hz; linear_combination hz
  have heη_inv : Complex.exp (-η) = Complex.exp η := by
    rw [Complex.exp_neg, inv_eq_iff_eq_inv]
    exact eq_inv_of_mul_eq_one_right (by rw [← Complex.exp_add, ← two_mul, hexp_2η])
  have hneg_pow : (-α) ^ k = (-1 : ℂ) ^ k * α ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
  rw [heη_inv, hneg_pow] at hrel2
  have hprod_lam : Complex.exp lam * Complex.exp (-lam) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h1_eq : trinomialA1 w * Complex.exp lam =
      trinomialA1 w + trinomialA2 w * α ^ k * Complex.exp η := by linear_combination -hrel1
  have h2_eq : trinomialA2 w * Complex.exp (-lam) =
      trinomialA2 w + (-1 : ℂ) ^ k * trinomialA1 w * α ^ k * Complex.exp η := by
    linear_combination -hrel2
  have hmul12 : (trinomialA1 w * Complex.exp lam) * (trinomialA2 w * Complex.exp (-lam)) =
      (trinomialA1 w + trinomialA2 w * α ^ k * Complex.exp η) *
        (trinomialA2 w + (-1 : ℂ) ^ k * trinomialA1 w * α ^ k * Complex.exp η) := by
    rw [h1_eq, h2_eq]
  have hlhs12 : (trinomialA1 w * Complex.exp lam) * (trinomialA2 w * Complex.exp (-lam)) =
      trinomialA1 w * trinomialA2 w := by
    calc (trinomialA1 w * Complex.exp lam) * (trinomialA2 w * Complex.exp (-lam))
        = (trinomialA1 w * trinomialA2 w) * (Complex.exp lam * Complex.exp (-lam)) := by ring
      _ = trinomialA1 w * trinomialA2 w := by rw [hprod_lam, mul_one]
  have hsqη : Complex.exp η ^ 2 = 1 := by
    rw [sq, ← Complex.exp_add, ← two_mul, hexp_2η]
  have hαk_eq : α ^ k = -(((-1 : ℂ) ^ k * trinomialA1 w ^ 2 + trinomialA2 w ^ 2) /
      ((-1 : ℂ) ^ k * trinomialA1 w * trinomialA2 w * Complex.exp η)) := by
    have hsign_ne : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hden_ne : (-1 : ℂ) ^ k * trinomialA1 w * trinomialA2 w * Complex.exp η ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hsign_ne hA1) hA2) (Complex.exp_ne_zero η)
    rw [eq_neg_iff_add_eq_zero, add_div' _ _ _ hden_ne, div_eq_zero_iff]
    left
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero k hα_ne) (Complex.exp_ne_zero η))
    rw [mul_zero]
    calc α ^ k * Complex.exp η *
          (α ^ k * ((-1 : ℂ) ^ k * trinomialA1 w * trinomialA2 w * Complex.exp η) +
            ((-1 : ℂ) ^ k * trinomialA1 w ^ 2 + trinomialA2 w ^ 2))
        = (trinomialA1 w + trinomialA2 w * α ^ k * Complex.exp η) *
            (trinomialA2 w + (-1 : ℂ) ^ k * trinomialA1 w * α ^ k * Complex.exp η) -
            trinomialA1 w * trinomialA2 w := by ring
      _ = 0 := by rw [← hmul12, hlhs12, sub_self]
  have hexp_lam_eq : Complex.exp lam =
      (trinomialA2 w * Complex.exp η) /
        ((-1 : ℂ) ^ k * trinomialA1 w * α ^ k + trinomialA2 w * Complex.exp η) := by
    have hden_ne : (-1 : ℂ) ^ k * trinomialA1 w * α ^ k + trinomialA2 w * Complex.exp η ≠ 0 := by
      intro h0
      have h2' : trinomialA2 w * Complex.exp (-lam) = 0 := by
        rw [h2_eq]
        linear_combination h0 * Complex.exp η - trinomialA2 w * hsqη
      exact mul_ne_zero hA2 (Complex.exp_ne_zero (-lam)) h2'
    rw [eq_div_iff hden_ne]
    calc Complex.exp lam * ((-1 : ℂ) ^ k * trinomialA1 w * α ^ k + trinomialA2 w * Complex.exp η)
        = Complex.exp lam * ((-1 : ℂ) ^ k * trinomialA1 w * α ^ k * (Complex.exp η ^ 2) +
            trinomialA2 w * Complex.exp η) := by rw [hsqη, mul_one]
      _ = Complex.exp lam * (trinomialA2 w +
            (-1 : ℂ) ^ k * trinomialA1 w * α ^ k * Complex.exp η) * Complex.exp η := by
          rw [sq]; ring
      _ = trinomialA2 w * (Complex.exp lam * Complex.exp (-lam)) * Complex.exp η := by
          rw [← h2_eq]; ring
      _ = trinomialA2 w * Complex.exp η := by rw [hprod_lam, mul_one]
  let f₀ : (Fin 2 → ℂ) → ℂ := fun z ↦
    (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ) +
      (-1 : ℂ) ^ k * trinomialA2 w *
        Complex.exp (-(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ))) /
      (Complex.sqrt 2 * α ^ k)
  let g₀ : (Fin 2 → ℂ) → ℂ := fun z ↦
    (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ + η) +
      (-1 : ℂ) ^ k * trinomialA2 w *
        Complex.exp (-(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ + η))) /
      (Complex.sqrt 2 * α ^ k)
  let P_f : (Fin 2 → ℂ) → ℂ := fun z ↦ f z - f₀ z
  let P_g : (Fin 2 → ℂ) → ℂ := fun z ↦ g z - g₀ z
  have hL_diff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦
      α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ) := by
    have hz0 : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ z 0) := differentiable_apply 0
    have hz1 : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ z 1) := differentiable_apply 1
    exact (((hz0.const_mul α).add (hz1.const_mul β)).add
      (Φ₁₀.differentiable.comp hz1)).add (differentiable_const γ)
  have hL_neg_diff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦
      -(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ)) := hL_diff.neg
  have hLη_diff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦
      α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ + η) := hL_diff.add_const η
  have hLη_neg_diff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦
      -(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ + η)) := hLη_diff.neg
  have hf₀_diff : Differentiable ℂ f₀ := by
    have hnum : Differentiable ℂ (fun z : Fin 2 → ℂ ↦
        trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ) +
        (-1 : ℂ) ^ k * trinomialA2 w *
          Complex.exp (-(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ))) :=
      (hL_diff.cexp.const_mul _).add (hL_neg_diff.cexp.const_mul _)
    simp only [f₀, div_eq_mul_inv]; exact hnum.mul_const _
  have hg₀_diff : Differentiable ℂ g₀ := by
    have hnum : Differentiable ℂ (fun z : Fin 2 → ℂ ↦
        trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ + η) +
        (-1 : ℂ) ^ k * trinomialA2 w *
          Complex.exp (-(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ + η))) :=
      (hLη_diff.cexp.const_mul _).add (hLη_neg_diff.cexp.const_mul _)
    simp only [g₀, div_eq_mul_inv]; exact hnum.mul_const _
  have hden_k : Complex.sqrt 2 * α ^ k ≠ 0 := mul_ne_zero h2ne (pow_ne_zero k hα_ne)
  have hsign_sq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hpdf₀ :
      ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[k] f₀ z = (TauCeti.partialDeriv 0)^[k] f z := by
    intro z
    have hf₀_sum : f₀ =
        (fun u ↦ (trinomialA1 w / (Complex.sqrt 2 * α ^ k)) *
          Complex.exp (α * u 0 + β * u 1 + Φ₁₀.eval (u 1) + γ)) +
        (fun u ↦ ((-1 : ℂ) ^ k * trinomialA2 w / (Complex.sqrt 2 * α ^ k)) *
          Complex.exp (-(α * u 0 + β * u 1 + Φ₁₀.eval (u 1) + γ))) := by
      ext u; simp only [f₀, Pi.add_apply]; ring
    rw [hf₀_sum,
      TauCeti.iterate_partialDeriv_add (hL_diff.cexp.const_mul _)
        (hL_neg_diff.cexp.const_mul _) 0 k,
      Pi.add_apply, TauCeti.iterate_partialDeriv_const_mul _ 0 k,
      TauCeti.iterate_partialDeriv_const_mul _ 0 k]
    dsimp only
    rw [iterate_partialDeriv_cexp_affine_finTwo α β γ Φ₁₀ k z,
      iterate_partialDeriv_cexp_neg_affine_finTwo α β γ Φ₁₀ k z,
      h1 z, hp₁_form' z, hneg_pow]
    field_simp [hden_k]
    linear_combination trinomialA2 w *
      Complex.exp (-(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ)) * hsign_sq
  have hpdg₀ :
      ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[k] g₀ z = (TauCeti.partialDeriv 0)^[k] g z := by
    intro z
    have hg₀_sum : g₀ =
        (fun u ↦ (trinomialA1 w / (Complex.sqrt 2 * α ^ k)) *
          Complex.exp (α * u 0 + β * u 1 + Φ₁₀.eval (u 1) + γ + η)) +
        (fun u ↦ ((-1 : ℂ) ^ k * trinomialA2 w / (Complex.sqrt 2 * α ^ k)) *
          Complex.exp (-(α * u 0 + β * u 1 + Φ₁₀.eval (u 1) + γ + η))) := by
      ext u; simp only [g₀, Pi.add_apply]; ring
    rw [hg₀_sum,
      TauCeti.iterate_partialDeriv_add (hLη_diff.cexp.const_mul _)
        (hLη_neg_diff.cexp.const_mul _) 0 k,
      Pi.add_apply, TauCeti.iterate_partialDeriv_const_mul _ 0 k,
      TauCeti.iterate_partialDeriv_const_mul _ 0 k]
    have h1e : (fun y : Fin 2 → ℂ ↦ Complex.exp (α * y 0 + β * y 1 + Φ₁₀.eval (y 1) + γ + η)) =
        fun y ↦ Complex.exp (α * y 0 + β * y 1 + Φ₁₀.eval (y 1) + (γ + η)) :=
      funext fun y ↦ by congr 1; ring
    have h2e : (fun y : Fin 2 → ℂ ↦ Complex.exp (-(α * y 0 + β * y 1 + Φ₁₀.eval (y 1) + γ + η))) =
        fun y ↦ Complex.exp (-(α * y 0 + β * y 1 + Φ₁₀.eval (y 1) + (γ + η))) :=
      funext fun y ↦ by congr 1; ring
    dsimp only
    rw [h1e, h2e, iterate_partialDeriv_cexp_affine_finTwo α β (γ + η) Φ₁₀ k z,
      iterate_partialDeriv_cexp_neg_affine_finTwo α β (γ + η) Φ₁₀ k z,
      h3 z]
    have hp₂_z : MvPolynomial.eval z p₂ = α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + (γ + η) := by
      simp only [hp₂_eq, map_add, MvPolynomial.eval_C, hp₁_form' z]; ring
    rw [hp₂_z, hneg_pow]
    field_simp [hden_k]
    linear_combination trinomialA2 w *
      Complex.exp (-(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + (γ + η))) * hsign_sq
  have hΦz : ∀ z : Fin 2 → ℂ, Φ₁₀.eval (z 1 + c 1) = Φ₁₀.eval (z 1) := by
    intro z; have := hΦ₁_per (z 1)
    simp only [Φ₁₀, γ, Polynomial.eval_sub, Polynomial.eval_C] at this ⊢; linear_combination this
  have hterm2 : (-1 : ℂ) ^ k * trinomialA2 w * (Complex.exp (-lam) - 1) =
      trinomialA1 w * α ^ k * Complex.exp η := by
    calc (-1 : ℂ) ^ k * trinomialA2 w * (Complex.exp (-lam) - 1)
        = (-1 : ℂ) ^ k * (trinomialA2 w * Complex.exp (-lam) - trinomialA2 w) := by ring
      _ = (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * trinomialA1 w * α ^ k * Complex.exp η) := by
          rw [h2_eq]; ring
      _ = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (trinomialA1 w * α ^ k * Complex.exp η) := by ring
      _ = trinomialA1 w * α ^ k * Complex.exp η := by rw [hsign_sq, one_mul]
  have hshift_f₀ : ∀ z : Fin 2 → ℂ, f₀ (z + c) - f₀ z = f (z + c) - f z := by
    intro z
    set L : ℂ := α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ
    have hLz : α * (z 0 + c 0) + β * (z 1 + c 1) + Φ₁₀.eval (z 1 + c 1) + γ = L + lam := by
      dsimp only [L]; rw [hΦz z]; linear_combination hlam_c
    have hp₂_z : MvPolynomial.eval z p₂ = L + η := by
      simp only [hp₂_eq, map_add, MvPolynomial.eval_C, hp₁_form' z, L]
    rw [h4 z, hp₂_z]
    dsimp only [f₀]
    simp only [Pi.add_apply, hLz]
    rw [Complex.exp_add L lam, show -(L + lam) = -L + -lam by ring,
      Complex.exp_add (-L) (-lam), ← sub_div, div_eq_div_iff hden_k h2ne]
    suffices hmain :
        trinomialA1 w * (Complex.exp L * Complex.exp lam) +
          (-1 : ℂ) ^ k * trinomialA2 w * (Complex.exp (-L) * Complex.exp (-lam)) -
          (trinomialA1 w * Complex.exp L + (-1 : ℂ) ^ k * trinomialA2 w * Complex.exp (-L)) =
        (trinomialA2 w * Complex.exp (L + η) +
          trinomialA1 w * Complex.exp (-(L + η))) * α ^ k by
      linear_combination Complex.sqrt 2 * hmain
    calc trinomialA1 w * (Complex.exp L * Complex.exp lam) +
          (-1 : ℂ) ^ k * trinomialA2 w * (Complex.exp (-L) * Complex.exp (-lam)) -
          (trinomialA1 w * Complex.exp L + (-1 : ℂ) ^ k * trinomialA2 w * Complex.exp (-L))
        = (trinomialA1 w * (Complex.exp lam - 1)) * Complex.exp L +
            ((-1 : ℂ) ^ k * trinomialA2 w * (Complex.exp (-lam) - 1)) * Complex.exp (-L) := by ring
      _ = (trinomialA2 w * α ^ k * Complex.exp η) * Complex.exp L +
            (trinomialA1 w * α ^ k * Complex.exp (-η)) * Complex.exp (-L) := by
          rw [hrel1, hterm2, heη_inv]
      _ = (trinomialA2 w * Complex.exp (L + η) +
            trinomialA1 w * Complex.exp (-(L + η))) * α ^ k := by
          rw [Complex.exp_add L η, show -(L + η) = -L + -η by ring, Complex.exp_add (-L) (-η)]
          ring
  have hshift_g₀ : ∀ z : Fin 2 → ℂ, g₀ (z + c) - g₀ z = g (z + c) - g z := by
    intro z
    set L : ℂ := α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ
    have hLz : α * (z 0 + c 0) + β * (z 1 + c 1) + Φ₁₀.eval (z 1 + c 1) + γ + η =
        (L + η) + lam := by
      dsimp only [L]; rw [hΦz z]; linear_combination hlam_c
    rw [h2 z, hp₁_form' z]
    dsimp only [g₀]
    simp only [Pi.add_apply, hLz]
    rw [Complex.exp_add (L + η) lam,
      show -(L + η + lam) = -(L + η) + -lam by ring, Complex.exp_add (-(L + η)) (-lam),
      ← sub_div, div_eq_div_iff hden_k h2ne]
    have he1 : Complex.exp (L + η) = Complex.exp L * Complex.exp η := Complex.exp_add L η
    have he2 : Complex.exp (-(L + η)) = Complex.exp (-L) * Complex.exp (-η) := by
      rw [show -(L + η) = -L + -η by ring, Complex.exp_add]
    rw [he1, he2, heη_inv]
    suffices hmain :
        trinomialA1 w * (Complex.exp L * Complex.exp η * Complex.exp lam) +
          (-1 : ℂ) ^ k * trinomialA2 w * (Complex.exp (-L) * Complex.exp η * Complex.exp (-lam)) -
          (trinomialA1 w * (Complex.exp L * Complex.exp η) +
            (-1 : ℂ) ^ k * trinomialA2 w * (Complex.exp (-L) * Complex.exp η)) =
        (trinomialA2 w * Complex.exp L + trinomialA1 w * Complex.exp (-L)) * α ^ k by
      linear_combination Complex.sqrt 2 * hmain
    calc trinomialA1 w * (Complex.exp L * Complex.exp η * Complex.exp lam) +
          (-1 : ℂ) ^ k * trinomialA2 w * (Complex.exp (-L) * Complex.exp η * Complex.exp (-lam)) -
          (trinomialA1 w * (Complex.exp L * Complex.exp η) +
            (-1 : ℂ) ^ k * trinomialA2 w * (Complex.exp (-L) * Complex.exp η))
        = (trinomialA1 w * (Complex.exp lam - 1)) * Complex.exp η * Complex.exp L +
            ((-1 : ℂ) ^ k * trinomialA2 w * (Complex.exp (-lam) - 1)) * Complex.exp η *
              Complex.exp (-L) := by ring
      _ = (trinomialA2 w * α ^ k * Complex.exp η) * Complex.exp η * Complex.exp L +
            (trinomialA1 w * α ^ k * Complex.exp η) * Complex.exp η * Complex.exp (-L) := by
          rw [hrel1, hterm2]
      _ = (trinomialA2 w * Complex.exp L + trinomialA1 w * Complex.exp (-L)) *
            (Complex.exp η ^ 2) * α ^ k := by rw [sq]; ring
      _ = (trinomialA2 w * Complex.exp L + trinomialA1 w * Complex.exp (-L)) * α ^ k := by
          rw [hsqη, mul_one]
  refine ⟨α, β, γ, η, Φ₁₀, P_f, P_g, hα_ne, fun z₂ ↦ hΦz ![0, z₂], ?_,
    hf_diff.sub hf₀_diff, hg_diff.sub hg₀_diff, ?_, ?_, ?_, ?_, ?_, hexp_2η, hαk_eq,
    fun z ↦ by simp [P_f, f₀], fun z ↦ by simp [P_g, g₀]⟩
  · intro hc1
    have hc := hΦ₁_lin hc1
    have hΦ0_eq : Φ₁₀ = 0 := by
      apply Polynomial.funext; intro w₂
      simp only [Φ₁₀, γ, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, hc w₂,
        sub_self]
    simp [hΦ0_eq]
  · intro z; rw [iterate_partialDeriv0_sub hf_diff hf₀_diff k z, hpdf₀ z, sub_self]
  · intro z; rw [iterate_partialDeriv0_sub hg_diff hg₀_diff k z, hpdg₀ z, sub_self]
  · intro z; dsimp only [P_f]; linear_combination -(hshift_f₀ z)
  · intro z; dsimp only [P_g]; linear_combination -(hshift_g₀ z)
  · rwa [hlam_c]

end Papers.arxiv_2311_00011
