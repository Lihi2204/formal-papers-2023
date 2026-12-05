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
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2311_00011.Basic
public import Papers.arxiv_2311_00011.Theorem2Defs
public import TauCeti.Analysis.Complex.PartialDeriv

import PaperLib.Analysis.SeveralComplexVariables.FiniteOrder.Borel
import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Sqrt

/-!
# Characterization of Entire Solutions of Bivariate Quadratic Trinomial PDD Systems

This module formalizes Theorem `\ref{t2}` (`\eqref{e2.3}`) of `arXiv:2311.00011` (`main.tex`,
lines 137–152): every non-degenerate finite-order transcendental entire solution pair `(f, g)`
belongs to one of the three explicit families `TrinomialPDDCase1`, `TrinomialPDDCase2`, or
`TrinomialPDDCase3`. See `README.md#formalization-notes` regarding the non-degeneracy
hypothesis $\partial_{z_0}^k f \neq 0$, $\partial_{z_0}^k g \neq 0$.
-/

@[expose] public section

namespace Papers.arxiv_2311_00011

/-! ### Private Algebraic and Differential Helpers -/

private lemma sqrt_two_ne_zero : Complex.sqrt 2 ≠ 0 := by
  intro h0
  have hsq := Complex.sq_sqrt 2
  rw [h0, zero_pow two_ne_zero] at hsq
  norm_num at hsq

private lemma iterate_partialDeriv_comp_add {n : ℕ} (i : Fin n) (k : ℕ)
    {h : (Fin n → ℂ) → ℂ} (hh : Differentiable ℂ h) (c : Fin n → ℂ) (z : Fin n → ℂ) :
    (TauCeti.partialDeriv i)^[k] (fun w ↦ h (w + c)) z =
      ((TauCeti.partialDeriv i)^[k] h) (z + c) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (TauCeti.partialDeriv i)^[k] (fun w ↦ h (w + c)) =
        fun w ↦ ((TauCeti.partialDeriv i)^[k] h) (w + c) := funext ih
    rw [hfun]
    set H : (Fin n → ℂ) → ℂ := (TauCeti.partialDeriv i)^[k] h
    have hH : Differentiable ℂ H := TauCeti.differentiable_iterate_partialDeriv hh i k
    have hcomp : HasFDerivAt (fun w ↦ H (w + c))
        ((fderiv ℂ H (z + c)).comp (ContinuousLinearMap.id ℂ (Fin n → ℂ))) z :=
      HasFDerivAt.comp z (hH.differentiableAt.hasFDerivAt) ((hasFDerivAt_id z).add_const c)
    rw [TauCeti.partialDeriv_apply, TauCeti.partialDeriv_apply, hcomp.fderiv]
    simp

private lemma iterate_partialDeriv_linComb_div_sqrt2 (k : ℕ) (a b : ℂ)
    {u v : (Fin 2 → ℂ) → ℂ} (hu : Differentiable ℂ u) (hv : Differentiable ℂ v)
    (z : Fin 2 → ℂ) :
    (TauCeti.partialDeriv 0)^[k] (fun w ↦ (a * u w + b * v w) / Complex.sqrt 2) z =
      (a * (TauCeti.partialDeriv 0)^[k] u z + b * (TauCeti.partialDeriv 0)^[k] v z) /
        Complex.sqrt 2 := by
  have hfn : (fun w : Fin 2 → ℂ ↦ (a * u w + b * v w) / Complex.sqrt 2) =
      fun w ↦ (a / Complex.sqrt 2) * u w + (b / Complex.sqrt 2) * v w := by
    ext w; ring
  have h1 : Differentiable ℂ (fun w : Fin 2 → ℂ ↦ (a / Complex.sqrt 2) * u w) := hu.const_mul _
  have h2 : Differentiable ℂ (fun w : Fin 2 → ℂ ↦ (b / Complex.sqrt 2) * v w) := hv.const_mul _
  rw [hfn]
  change (TauCeti.partialDeriv 0)^[k]
      ((fun w ↦ (a / Complex.sqrt 2) * u w) + (fun w ↦ (b / Complex.sqrt 2) * v w)) z = _
  rw [TauCeti.iterate_partialDeriv_add h1 h2 0 k, Pi.add_apply,
    TauCeti.iterate_partialDeriv_const_mul, TauCeti.iterate_partialDeriv_const_mul]
  ring

private lemma translateMvPolynomial_sub_ne_C {n : ℕ} (P Q : MvPolynomial (Fin n) ℂ)
    (c : Fin n → ℂ) (hnc : ∀ a : ℂ, P - Q ≠ MvPolynomial.C a) (a : ℂ) :
    translateMvPolynomial P c - translateMvPolynomial Q c ≠ MvPolynomial.C a := by
  intro heq
  apply hnc a
  apply MvPolynomial.funext
  intro z
  have h := congrArg (MvPolynomial.eval (z - c)) heq
  simp only [map_sub, eval_translateMvPolynomial, sub_add_cancel, MvPolynomial.eval_C] at h
  simp [h]

private lemma mvPoly_ne_C_of_eval_ne {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (z₀ z₁ : Fin n → ℂ) (hne : MvPolynomial.eval z₀ P ≠ MvPolynomial.eval z₁ P) (a : ℂ) :
    P ≠ MvPolynomial.C a := by
  intro heq
  apply hne
  have h0 := congrArg (MvPolynomial.eval z₀) heq
  have h1 := congrArg (MvPolynomial.eval z₁) heq
  simp only [MvPolynomial.eval_C] at h0 h1
  rw [h0, h1]

private lemma exists_shift_sub_eq_const_of_cexp_eq_poly_mul_cexp
    (c : Fin 2 → ℂ) (P Q R : MvPolynomial (Fin 2) ℂ) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hrel : ∀ z : Fin 2 → ℂ,
      α * Complex.exp (MvPolynomial.eval (z + c) P) -
        (β * MvPolynomial.eval z R) * Complex.exp (MvPolynomial.eval z Q) = 0) :
    ∃ η : ℂ, (∀ z : Fin 2 → ℂ, MvPolynomial.eval (z + c) P - MvPolynomial.eval z Q = η) ∧
      ∀ z : Fin 2 → ℂ, MvPolynomial.eval z R = (α / β) * Complex.exp η := by
  have hex : ∃ η : ℂ,
      ∀ z : Fin 2 → ℂ, MvPolynomial.eval (z + c) P - MvPolynomial.eval z Q = η := by
    by_contra hno
    push Not at hno
    let c2 : Fin 2 → MvPolynomial (Fin 2) ℂ := ![MvPolynomial.C α, -(MvPolynomial.C β * R)]
    let p2_arr : Fin 2 → MvPolynomial (Fin 2) ℂ := ![translateMvPolynomial P c, Q]
    have hsum2 : ∀ z : Fin 2 → ℂ,
        ∑ i ∈ (Finset.univ : Finset (Fin 2)),
          MvPolynomial.eval z (c2 i) * Complex.exp (MvPolynomial.eval z (p2_arr i)) = 0 := by
      intro z
      rw [Fin.sum_univ_two]
      simp only [c2, p2_arr, Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.eval_C,
        eval_translateMvPolynomial, map_neg, map_mul, neg_mul]
      exact hrel z
    have hc0 := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
      (Finset.univ : Finset (Fin 2)) c2 p2_arr hsum2 (Finset.mem_univ (0 : Fin 2))
      (fun j _ hj a ↦ by
        fin_cases j
        · exact absurd rfl hj
        · intro heq
          obtain ⟨z, hz⟩ := hno (-a)
          apply hz
          have h := congrArg (MvPolynomial.eval z) heq
          simp [p2_arr, eval_translateMvPolynomial] at h
          linear_combination -h)
    have hα_eq : α = 0 := by
      have := congrArg (MvPolynomial.eval 0) hc0
      simpa [c2] using this
    exact hα hα_eq
  obtain ⟨η, hη⟩ := hex
  refine ⟨η, hη, fun z ↦ ?_⟩
  have h := hrel z
  have hexp : Complex.exp (MvPolynomial.eval (z + c) P) =
      Complex.exp η * Complex.exp (MvPolynomial.eval z Q) := by
    rw [← Complex.exp_add]; congr 1; linear_combination hη z
  rw [hexp] at h
  have hmul := mul_right_cancel₀ (Complex.exp_ne_zero (MvPolynomial.eval z Q))
    (by linear_combination h :
      (α * Complex.exp η) * Complex.exp (MvPolynomial.eval z Q) =
        (β * MvPolynomial.eval z R) * Complex.exp (MvPolynomial.eval z Q))
  rw [div_mul_eq_mul_div, eq_div_iff hβ]
  linear_combination -hmul

private lemma false_of_three_term_cexp_eq_zero
    {c₀ c₁ c₂ P₀ P₁ P₂ : MvPolynomial (Fin 2) ℂ}
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (h01 : ∀ a : ℂ, P₀ - P₁ ≠ MvPolynomial.C a)
    (hsum : ∀ z : Fin 2 → ℂ,
      MvPolynomial.eval z c₀ * Complex.exp (MvPolynomial.eval z P₀) +
        MvPolynomial.eval z c₁ * Complex.exp (MvPolynomial.eval z P₁) +
        MvPolynomial.eval z c₂ * Complex.exp (MvPolynomial.eval z P₂) = 0) :
    False := by
  let coeff : Fin 3 → MvPolynomial (Fin 2) ℂ := ![c₀, c₁, c₂]
  let expo : Fin 3 → MvPolynomial (Fin 2) ℂ := ![P₀, P₁, P₂]
  have hsum3 : ∀ z : Fin 2 → ℂ,
      ∑ i ∈ (Finset.univ : Finset (Fin 3)),
        MvPolynomial.eval z (coeff i) * Complex.exp (MvPolynomial.eval z (expo i)) = 0 := by
    intro z
    rw [Fin.sum_univ_three]
    simpa [coeff, expo, add_assoc] using hsum z
  have h02 : ∃ m₁ : ℂ, P₂ - P₀ = MvPolynomial.C m₁ := by
    by_contra hno
    push Not at hno
    have hc := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
      (Finset.univ : Finset (Fin 3)) coeff expo hsum3 (Finset.mem_univ (0 : Fin 3))
      (fun j _ hj a ↦ by
        fin_cases j
        · exact absurd rfl hj
        · intro h
          have h' : P₁ - P₀ = MvPolynomial.C a := by simpa [expo] using h
          apply h01 (-a)
          calc P₀ - P₁ = -(P₁ - P₀) := by ring
            _ = -MvPolynomial.C a := by rw [h']
            _ = MvPolynomial.C (-a) := by simp
        · exact hno a)
    exact hc₀ hc
  have h12 : ∃ m₂ : ℂ, P₂ - P₁ = MvPolynomial.C m₂ := by
    by_contra hno
    push Not at hno
    have hc := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
      (Finset.univ : Finset (Fin 3)) coeff expo hsum3 (Finset.mem_univ (1 : Fin 3))
      (fun j _ hj a ↦ by
        fin_cases j
        · exact h01 a
        · exact absurd rfl hj
        · exact hno a)
    exact hc₁ hc
  obtain ⟨m₁, hm₁⟩ := h02
  obtain ⟨m₂, hm₂⟩ := h12
  apply h01 (m₂ - m₁)
  calc P₀ - P₁ = (P₂ - P₁) - (P₂ - P₀) := by ring
    _ = MvPolynomial.C m₂ - MvPolynomial.C m₁ := by rw [hm₂, hm₁]
    _ = MvPolynomial.C (m₂ - m₁) := by simp

private lemma two_term_cexp_sub_eq_zero
    {a₀ a₁ Q₀ Q₁ : MvPolynomial (Fin 2) ℂ} (ha₀ : a₀ ≠ 0)
    (hsub : ∀ z : Fin 2 → ℂ,
      MvPolynomial.eval z a₀ * Complex.exp (MvPolynomial.eval z Q₀) -
        MvPolynomial.eval z a₁ * Complex.exp (MvPolynomial.eval z Q₁) = 0) :
    ∃ m : ℂ, Q₀ - Q₁ = MvPolynomial.C m ∧ a₁ = MvPolynomial.C (Complex.exp m) * a₀ := by
  have hm : ∃ m : ℂ, Q₀ - Q₁ = MvPolynomial.C m := by
    by_contra hno
    push Not at hno
    let coeff2 : Fin 2 → MvPolynomial (Fin 2) ℂ := ![a₀, -a₁]
    let expo2 : Fin 2 → MvPolynomial (Fin 2) ℂ := ![Q₀, Q₁]
    have hsum2 : ∀ z : Fin 2 → ℂ,
        ∑ i ∈ (Finset.univ : Finset (Fin 2)),
          MvPolynomial.eval z (coeff2 i) * Complex.exp (MvPolynomial.eval z (expo2 i)) = 0 := by
      intro z; rw [Fin.sum_univ_two]
      simp only [coeff2, expo2, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, neg_mul]
      exact hsub z
    have hc := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
      (Finset.univ : Finset (Fin 2)) coeff2 expo2 hsum2 (Finset.mem_univ (0 : Fin 2))
      (fun j _ hj a ↦ by
        fin_cases j
        · exact absurd rfl hj
        · intro h
          have h' : Q₁ - Q₀ = MvPolynomial.C a := by simpa [expo2] using h
          apply hno (-a)
          calc Q₀ - Q₁ = -(Q₁ - Q₀) := by ring
            _ = -MvPolynomial.C a := by rw [h']
            _ = MvPolynomial.C (-a) := by simp)
    exact ha₀ hc
  obtain ⟨m, hm⟩ := hm
  refine ⟨m, hm, MvPolynomial.funext fun z ↦ ?_⟩
  have h1 := hsub z
  have hp : MvPolynomial.eval z Q₀ = m + MvPolynomial.eval z Q₁ := by
    have := congrArg (MvPolynomial.eval z) hm
    simp only [map_sub, MvPolynomial.eval_C] at this
    linear_combination this
  rw [hp, Complex.exp_add] at h1
  simp only [map_mul, MvPolynomial.eval_C]
  apply mul_right_cancel₀ (Complex.exp_ne_zero (MvPolynomial.eval z Q₁))
  linear_combination -h1

private lemma four_term_cexp_pair_reduction
    {c₀ c₁ c₂ c₃ P₀ P₁ P₂ P₃ : MvPolynomial (Fin 2) ℂ}
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0)
    (h01 : ∀ a : ℂ, P₀ - P₁ ≠ MvPolynomial.C a)
    (h23 : ∀ a : ℂ, P₂ - P₃ ≠ MvPolynomial.C a)
    (hsum : ∀ z : Fin 2 → ℂ,
      MvPolynomial.eval z c₀ * Complex.exp (MvPolynomial.eval z P₀) +
        MvPolynomial.eval z c₁ * Complex.exp (MvPolynomial.eval z P₁) -
        MvPolynomial.eval z c₂ * Complex.exp (MvPolynomial.eval z P₂) -
        MvPolynomial.eval z c₃ * Complex.exp (MvPolynomial.eval z P₃) = 0) :
    (∃ k₁ k₃ : ℂ, P₀ - P₃ = MvPolynomial.C k₁ ∧
      P₁ - P₂ = MvPolynomial.C k₃ ∧
      c₂ = MvPolynomial.C (Complex.exp k₃) * c₁ ∧
      c₃ = MvPolynomial.C (Complex.exp k₁) * c₀) ∨
    (∃ n₁ n₂ : ℂ, P₀ - P₂ = MvPolynomial.C n₁ ∧
      P₁ - P₃ = MvPolynomial.C n₂ ∧
      c₂ = MvPolynomial.C (Complex.exp n₁) * c₀ ∧
      c₃ = MvPolynomial.C (Complex.exp n₂) * c₁) := by
  classical
  let coeff : Fin 4 → MvPolynomial (Fin 2) ℂ := ![c₀, c₁, -c₂, -c₃]
  let expo : Fin 4 → MvPolynomial (Fin 2) ℂ := ![P₀, P₁, P₂, P₃]
  have hsum4 : ∀ z : Fin 2 → ℂ,
      ∑ i ∈ (Finset.univ : Finset (Fin 4)),
        MvPolynomial.eval z (coeff i) * Complex.exp (MvPolynomial.eval z (expo i)) = 0 := by
    intro z; rw [Fin.sum_univ_four]
    simp [coeff, expo, neg_mul]
    linear_combination hsum z
  have hflip : ∀ {X Y : MvPolynomial (Fin 2) ℂ} {a : ℂ},
      Y - X = MvPolynomial.C a → X - Y = MvPolynomial.C (-a) := fun h ↦ by
    rw [map_neg, ← h, neg_sub]
  have h0_pair : (∃ k₁ : ℂ, P₀ - P₃ = MvPolynomial.C k₁) ∨
      (∃ n₁ : ℂ, P₀ - P₂ = MvPolynomial.C n₁) := by
    by_contra hneither
    push Not at hneither
    obtain ⟨hn03, hn02⟩ := hneither
    have hc := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
      (Finset.univ : Finset (Fin 4)) coeff expo hsum4 (Finset.mem_univ (0 : Fin 4))
      (fun j _ hj a ↦ by
        fin_cases j
        · exact absurd rfl hj
        · intro h; exact h01 (-a) (hflip h)
        · intro h; exact hn02 (-a) (hflip h)
        · intro h; exact hn03 (-a) (hflip h))
    exact hc₀ hc
  have hbranch : ∀ {d₂ d₃ Q₂ Q₃ : MvPolynomial (Fin 2) ℂ} {m : ℂ},
      (∀ a : ℂ, Q₂ - Q₃ ≠ MvPolynomial.C a) →
      (∀ z : Fin 2 → ℂ,
        MvPolynomial.eval z c₀ * Complex.exp (MvPolynomial.eval z P₀) +
          MvPolynomial.eval z c₁ * Complex.exp (MvPolynomial.eval z P₁) -
          MvPolynomial.eval z d₂ * Complex.exp (MvPolynomial.eval z Q₂) -
          MvPolynomial.eval z d₃ * Complex.exp (MvPolynomial.eval z Q₃) = 0) →
      P₀ - Q₃ = MvPolynomial.C m →
      ∃ k₁ k₃ : ℂ, P₀ - Q₃ = MvPolynomial.C k₁ ∧
        P₁ - Q₂ = MvPolynomial.C k₃ ∧
        d₂ = MvPolynomial.C (Complex.exp k₃) * c₁ ∧
        d₃ = MvPolynomial.C (Complex.exp k₁) * c₀ := by
    intro d₂ d₃ Q₂ Q₃ m hQ23 hsum' hm
    let coeff' : Fin 4 → MvPolynomial (Fin 2) ℂ := ![c₀, c₁, -d₂, -d₃]
    let expo' : Fin 4 → MvPolynomial (Fin 2) ℂ := ![P₀, P₁, Q₂, Q₃]
    have hsum4' : ∀ z : Fin 2 → ℂ,
        ∑ i ∈ (Finset.univ : Finset (Fin 4)),
          MvPolynomial.eval z (coeff' i) * Complex.exp (MvPolynomial.eval z (expo' i)) = 0 := by
      intro z; rw [Fin.sum_univ_four]
      simp [coeff', expo', neg_mul]
      linear_combination hsum' z
    have h03_vanish : ∀ z : Fin 2 → ℂ,
        MvPolynomial.eval z c₀ * Complex.exp (MvPolynomial.eval z P₀) -
          MvPolynomial.eval z d₃ * Complex.exp (MvPolynomial.eval z Q₃) = 0 := by
      intro z
      have hgrp := MvPolynomial.sum_mul_cexp_const_diff_eq_zero
        (Finset.univ : Finset (Fin 4)) coeff' expo' hsum4' (Finset.mem_univ (0 : Fin 4)) z
      have hfilt : (Finset.univ : Finset (Fin 4)).filter
          (fun i ↦ ∃ a : ℂ, expo' i - expo' 0 = MvPolynomial.C a) = {0, 3} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        fin_cases i
        · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨0, by simp [expo']⟩⟩
        · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, Fin.reduceEq, or_self, iff_false,
            not_exists]
          intro a h; exact h01 (-a) (hflip h)
        · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, or_self, iff_false, not_exists]
          intro a h; have h' : Q₂ - P₀ = MvPolynomial.C a := h; apply hQ23 (a + m)
          calc Q₂ - Q₃ = (Q₂ - P₀) + (P₀ - Q₃) := by ring
            _ = MvPolynomial.C a + MvPolynomial.C m := by rw [h', hm]
            _ = MvPolynomial.C (a + m) := by simp
        · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, or_true, iff_true]
          exact ⟨-m, hflip hm⟩
      rw [hfilt, Finset.sum_pair (by decide)] at hgrp
      have hgrp' : MvPolynomial.eval z c₀ +
          -(MvPolynomial.eval z d₃) *
            Complex.exp (MvPolynomial.eval z Q₃ - MvPolynomial.eval z P₀) = 0 := by
        simpa [coeff', expo'] using hgrp
      have hmul := congrArg (· * Complex.exp (MvPolynomial.eval z P₀)) hgrp'
      simp only [zero_mul, add_mul, neg_mul] at hmul
      have hexp : Complex.exp (MvPolynomial.eval z Q₃ - MvPolynomial.eval z P₀) *
          Complex.exp (MvPolynomial.eval z P₀) = Complex.exp (MvPolynomial.eval z Q₃) := by
        rw [← Complex.exp_add, sub_add_cancel]
      rw [mul_assoc, hexp] at hmul
      linear_combination hmul
    obtain ⟨k₁', hk₁', hd₃⟩ := two_term_cexp_sub_eq_zero hc₀ h03_vanish
    obtain ⟨k₃, hk₃, hd₂⟩ := two_term_cexp_sub_eq_zero (a₁ := d₂) (Q₀ := P₁) (Q₁ := Q₂) hc₁
      (fun z ↦ by have hs := hsum' z; have h03 := h03_vanish z; linear_combination hs - h03)
    exact ⟨k₁', k₃, hk₁', hk₃, hd₂, hd₃⟩
  rcases h0_pair with ⟨k₁, hk₁⟩ | ⟨n₁, hn₁⟩
  · exact Or.inl (hbranch h23 hsum hk₁)
  · obtain ⟨n₁', n₂, hn₁', hn₂, hc₃, hc₂⟩ := hbranch (d₂ := c₃) (d₃ := c₂) (Q₂ := P₃) (Q₃ := P₂)
      (fun a h ↦ h23 (-a) (hflip h))
      (fun z ↦ by linear_combination hsum z) hn₁
    exact Or.inr ⟨n₁', n₂, hn₁', hn₂, hc₂, hc₃⟩

private lemma exp_sign_branches {L d₁ d₂ R : ℂ}
    (h1 : Complex.exp (L + d₁ - d₂) = R) (h2 : Complex.exp (L + d₂ - d₁) = R) :
    (Complex.exp L = R ∧ Complex.exp (d₁ - d₂) = 1) ∨
      (Complex.exp L = -R ∧ Complex.exp (d₁ - d₂) = -1) := by
  have hR0 : R ≠ 0 := by rw [← h1]; exact Complex.exp_ne_zero _
  have hsq : Complex.exp L ^ 2 = R ^ 2 := by
    calc Complex.exp L ^ 2 = Complex.exp (L + L) := by rw [sq, ← Complex.exp_add]
      _ = Complex.exp ((L + d₁ - d₂) + (L + d₂ - d₁)) := by congr 1; ring
      _ = Complex.exp (L + d₁ - d₂) * Complex.exp (L + d₂ - d₁) := Complex.exp_add _ _
      _ = R ^ 2 := by rw [h1, h2, sq]
  have h1' : Complex.exp L * Complex.exp (d₁ - d₂) = R := by
    rw [← Complex.exp_add]; convert h1 using 2; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · left
    refine ⟨hpos, ?_⟩
    rw [hpos] at h1'
    exact mul_left_cancel₀ hR0 (by simpa using h1')
  · right
    refine ⟨hneg, ?_⟩
    rw [hneg] at h1'
    apply mul_left_cancel₀ hR0
    linear_combination -h1'

private lemma extract_affine_periodic_pair {k : ℕ} (hk : 1 ≤ k) (c : Fin 2 → ℂ)
    (P Q : MvPolynomial (Fin 2) ℂ) {r μ₁ μ₂ : ℂ} (hr : r ≠ 0)
    (hHP : (mvExpPolyDerivStep P)^[k] 1 = MvPolynomial.C (r * Complex.exp μ₂))
    (hHQ : (mvExpPolyDerivStep Q)^[k] 1 = MvPolynomial.C (r * Complex.exp μ₁))
    (hPQ : translateMvPolynomial P c - Q = MvPolynomial.C μ₁)
    (hQP : translateMvPolynomial Q c - P = MvPolynomial.C μ₂) :
    ∃ (a₁ a₂ d₁ d₂ : ℂ) (Φ₁ : Polynomial ℂ),
      (∀ t : ℂ, Φ₁.eval (t + c 1) = Φ₁.eval t) ∧
      (∀ z : Fin 2 → ℂ, MvPolynomial.eval z P = a₁ * z 0 + a₂ * z 1 + Φ₁.eval (z 1) + d₁) ∧
      (∀ z : Fin 2 → ℂ, MvPolynomial.eval z Q = a₁ * z 0 + a₂ * z 1 + Φ₁.eval (z 1) + d₂) ∧
      ((Complex.exp (a₁ * c 0 + a₂ * c 1) = a₁ ^ k / r ∧ Complex.exp (d₁ - d₂) = 1) ∨
        (Complex.exp (a₁ * c 0 + a₂ * c 1) = -(a₁ ^ k / r) ∧ Complex.exp (d₁ - d₂) = -1)) := by
  have hpd_P : ∀ z : Fin 2 → ℂ,
      (TauCeti.partialDeriv 0)^[k] (fun w ↦ Complex.exp (MvPolynomial.eval w P)) z =
        (r * Complex.exp μ₂) * Complex.exp (MvPolynomial.eval z P) := fun z ↦ by
    rw [iterate_partialDeriv_cexp_eval_finTwo P k z, hHP, MvPolynomial.eval_C]
  have hshift_P : ∀ z : Fin 2 → ℂ,
      MvPolynomial.eval (z + (2 : ℂ) • c) P - MvPolynomial.eval z P = μ₁ + μ₂ := fun z ↦ by
    have hadd : z + (2 : ℂ) • c = (z + c) + c := by ext i; simp [smul_eq_mul]; ring
    rw [hadd]
    have h1 := congrArg (MvPolynomial.eval (z + c)) hPQ
    have h2 := congrArg (MvPolynomial.eval z) hQP
    simp only [map_sub, eval_translateMvPolynomial, MvPolynomial.eval_C] at h1 h2
    linear_combination h1 + h2
  obtain ⟨a₁, a₂, Φ₁, ha₁_pow, hΦ₁_per, _, hP_form⟩ :=
    MvPolynomial.eq_affine_add_periodic_finTwo_of_iterate_partialDeriv_cexp_and_shift
      hk (by omega : 1 ≤ 2) P (r * Complex.exp μ₂) c (μ₁ + μ₂) hpd_P hshift_P
  set d₁ : ℂ := 0
  set d₂ : ℂ := a₁ * c 0 + a₂ * c 1 - μ₁
  have hQ_form : ∀ z : Fin 2 → ℂ,
      MvPolynomial.eval z Q = a₁ * z 0 + a₂ * z 1 + Φ₁.eval (z 1) + d₂ := fun z ↦ by
    have h := congrArg (MvPolynomial.eval z) hPQ
    simp only [map_sub, eval_translateMvPolynomial, MvPolynomial.eval_C, hP_form, Pi.add_apply,
      hΦ₁_per (z 1)] at h
    simp only [d₂]
    linear_combination -h
  have hHQ_val : r * Complex.exp μ₁ = a₁ ^ k := by
    have h1 := iterate_partialDeriv_cexp_affine_finTwo a₁ a₂ d₂ Φ₁ k 0
    have hfn : (fun w : Fin 2 → ℂ ↦
        Complex.exp (a₁ * w 0 + a₂ * w 1 + Φ₁.eval (w 1) + d₂)) =
        fun w ↦ Complex.exp (MvPolynomial.eval w Q) := funext fun w ↦ by rw [hQ_form w]
    rw [hfn, iterate_partialDeriv_cexp_eval_finTwo Q k 0, hHQ, MvPolynomial.eval_C,
      ← hQ_form 0] at h1
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) h1
  refine ⟨a₁, a₂, d₁, d₂, Φ₁, hΦ₁_per, fun z ↦ by simp [hP_form z, d₁], hQ_form, ?_⟩
  refine exp_sign_branches ?_ ?_
  · have heq : a₁ * c 0 + a₂ * c 1 + d₁ - d₂ = μ₁ := by simp [d₁, d₂]
    rw [heq, ← hHQ_val, mul_comm, mul_div_cancel_right₀ _ hr]
  · have hsum := hshift_P 0
    simp only [zero_add, hP_form] at hsum
    have hper0 : Φ₁.eval ((2 : ℂ) • c 1) = Φ₁.eval (0 : ℂ) := by
      have h1 := hΦ₁_per (c 1)
      have h2 := hΦ₁_per 0
      rw [zero_add] at h2
      have htwo : (2 : ℂ) • c 1 = c 1 + c 1 := by simp [smul_eq_mul]; ring
      rw [htwo, h1, h2]
    have heq : a₁ * c 0 + a₂ * c 1 + d₂ - d₁ = μ₂ := by
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, zero_add] at hsum
      have htwo : (2 : ℂ) * c 1 = (2 : ℂ) • c 1 := by simp [smul_eq_mul]
      rw [htwo, hper0] at hsum
      simp only [d₁, d₂]
      linear_combination hsum
    rw [heq, ha₁_pow, mul_comm r, mul_div_cancel_right₀ _ hr]

private lemma shift_two_cexp_comb {c : Fin 2 → ℂ} {h : (Fin 2 → ℂ) → ℂ}
    {P Q : MvPolynomial (Fin 2) ℂ}
    {a₁ a₂ b₁ b₂ d₁ d₂ e₁ e₂ : ℂ} {Φ₁ Ψ₁ : Polynomial ℂ}
    (hΦ : ∀ t : ℂ, Φ₁.eval (t + c 1) = Φ₁.eval t)
    (hΨ : ∀ t : ℂ, Ψ₁.eval (t + c 1) = Ψ₁.eval t)
    (hP : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z P = a₁ * z 0 + a₂ * z 1 + Φ₁.eval (z 1) + d₁)
    (hQ : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z Q = b₁ * z 0 + b₂ * z 1 + Ψ₁.eval (z 1) + d₂)
    (hh : ∀ z : Fin 2 → ℂ,
      h (z + c) = (e₁ * Complex.exp (MvPolynomial.eval z P) +
        e₂ * Complex.exp (MvPolynomial.eval z Q)) / Complex.sqrt 2) (z : Fin 2 → ℂ) :
    h z =
      (e₁ * Complex.exp (a₁ * z 0 + a₂ * z 1 + Φ₁.eval (z 1) - (a₁ * c 0 + a₂ * c 1) + d₁) +
        e₂ * Complex.exp (b₁ * z 0 + b₂ * z 1 + Ψ₁.eval (z 1) - (b₁ * c 0 + b₂ * c 1) + d₂)) /
        Complex.sqrt 2 := by
  have h1 := hh (z - c)
  rw [sub_add_cancel, hP (z - c), hQ (z - c)] at h1
  have hp1 : Φ₁.eval (z 1 - c 1) = Φ₁.eval (z 1) := by
    have := hΦ (z 1 - c 1); rw [sub_add_cancel] at this; exact this.symm
  have hp2 : Ψ₁.eval (z 1 - c 1) = Ψ₁.eval (z 1) := by
    have := hΨ (z 1 - c 1); rw [sub_add_cancel] at this; exact this.symm
  rw [h1]
  congr 2
  · congr 2; simp only [Pi.sub_apply, hp1]; ring
  · congr 2; simp only [Pi.sub_apply, hp2]; ring

/-! ### Main Characterization Theorem and Examples -/

/-- **Characterization of entire solutions of the bivariate quadratic trinomial partial
differential-difference system** (`arXiv:2311.00011`, Theorem `\ref{t2}`):
any non-degenerate pair `(f, g)` of finite-order transcendental entire solutions of `\eqref{e2.3}`
must belong to one of the three explicit families `TrinomialPDDCase1`, `TrinomialPDDCase2`, or
`TrinomialPDDCase3`. -/
theorem characterization_trinomial_pdd_system {k : ℕ} (hk : 1 ≤ k) (c : Fin 2 → ℂ)
    {w : ℂ} (hw : w ^ 2 ≠ 0 ∧ w ^ 2 ≠ 1) (g₁ g₂ : MvPolynomial (Fin 2) ℂ)
    {f g : (Fin 2 → ℂ) → ℂ}
    (hf_trans : Complex.IsTranscendentalEntireOn f)
    (hg_trans : Complex.IsTranscendentalEntireOn g)
    (hf_ord : Complex.IsFiniteOrderOn f)
    (hg_ord : Complex.IsFiniteOrderOn g)
    (hfd : (TauCeti.partialDeriv 0)^[k] f ≠ 0)
    (hgd : (TauCeti.partialDeriv 0)^[k] g ≠ 0)
    (heq₁ : ∀ z : Fin 2 → ℂ,
      ((TauCeti.partialDeriv 0)^[k] f z) ^ 2 +
        2 * w * ((TauCeti.partialDeriv 0)^[k] f z) * g (z + c) + g (z + c) ^ 2 =
        Complex.exp (MvPolynomial.eval z g₁))
    (heq₂ : ∀ z : Fin 2 → ℂ,
      ((TauCeti.partialDeriv 0)^[k] g z) ^ 2 +
        2 * w * ((TauCeti.partialDeriv 0)^[k] g z) * f (z + c) + f (z + c) ^ 2 =
        Complex.exp (MvPolynomial.eval z g₂)) :
    TrinomialPDDCase1 k c w g₁ g₂ f g ∨
      TrinomialPDDCase2 k c w g₁ g₂ f g ∨
      TrinomialPDDCase3 k c w g₁ g₂ f g := by
  have hw1 : w ^ 2 ≠ 1 := hw.2
  have hf_diff : Differentiable ℂ f := hf_trans.differentiable
  have hg_diff : Differentiable ℂ g := hg_trans.differentiable
  set df : (Fin 2 → ℂ) → ℂ := (TauCeti.partialDeriv 0)^[k] f
  set dg : (Fin 2 → ℂ) → ℂ := (TauCeti.partialDeriv 0)^[k] g
  have hdf_diff : Differentiable ℂ df := TauCeti.differentiable_iterate_partialDeriv hf_diff 0 k
  have hdg_diff : Differentiable ℂ dg := TauCeti.differentiable_iterate_partialDeriv hg_diff 0 k
  have hdf_ord : Complex.IsFiniteOrderOn df := hf_ord.iterate_partialDeriv hf_diff 0 k
  have hdg_ord : Complex.IsFiniteOrderOn dg := hg_ord.iterate_partialDeriv hg_diff 0 k
  have hfc_diff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ f (z + c)) :=
    hf_diff.comp (differentiable_id.add_const c)
  have hgc_diff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ g (z + c)) :=
    hg_diff.comp (differentiable_id.add_const c)
  have hfc_ord : Complex.IsFiniteOrderOn (fun z : Fin 2 → ℂ ↦ f (z + c)) := hf_ord.comp_add c
  have hgc_ord : Complex.IsFiniteOrderOn (fun z : Fin 2 → ℂ ↦ g (z + c)) := hg_ord.comp_add c
  obtain ⟨p₁, hp₁⟩ :=
    trinomial_factorization_mvPolynomial hw1 hdf_diff hgc_diff hdf_ord hgc_ord g₁ heq₁
  obtain ⟨p₂, hp₂⟩ :=
    trinomial_factorization_mvPolynomial hw1 hdg_diff hfc_diff hdg_ord hfc_ord g₂ heq₂
  set A₁ : ℂ := trinomialA1 w
  set A₂ : ℂ := trinomialA2 w
  have hA₁0 : A₁ ≠ 0 := trinomialA1_ne_zero hw1
  have hA₂0 : A₂ ≠ 0 := trinomialA2_ne_zero hw1
  have hs2 : Complex.sqrt 2 ≠ 0 := sqrt_two_ne_zero
  set γ₁ : MvPolynomial (Fin 2) ℂ := p₁ + MvPolynomial.C (1 / 2 : ℂ) * g₁
  set γ₂ : MvPolynomial (Fin 2) ℂ := -p₁ + MvPolynomial.C (1 / 2 : ℂ) * g₁
  set γ₃ : MvPolynomial (Fin 2) ℂ := p₂ + MvPolynomial.C (1 / 2 : ℂ) * g₂
  set γ₄ : MvPolynomial (Fin 2) ℂ := -p₂ + MvPolynomial.C (1 / 2 : ℂ) * g₂
  have hγ₁₂_sum : γ₁ + γ₂ = g₁ := by simp only [γ₁, γ₂]; ext m; simp; ring
  have hγ₃₄_sum : γ₃ + γ₄ = g₂ := by simp only [γ₃, γ₄]; ext m; simp; ring
  have hγ₁_eval : ∀ z,
      MvPolynomial.eval z γ₁ = MvPolynomial.eval z p₁ + MvPolynomial.eval z g₁ / 2 := fun z ↦ by
    simp only [γ₁, map_add, map_mul, MvPolynomial.eval_C, div_eq_mul_inv]; ring
  have hγ₂_eval : ∀ z,
      MvPolynomial.eval z γ₂ = -MvPolynomial.eval z p₁ + MvPolynomial.eval z g₁ / 2 := fun z ↦ by
    simp only [γ₂, map_add, map_neg, map_mul, MvPolynomial.eval_C, div_eq_mul_inv]; ring
  have hγ₃_eval : ∀ z,
      MvPolynomial.eval z γ₃ = MvPolynomial.eval z p₂ + MvPolynomial.eval z g₂ / 2 := fun z ↦ by
    simp only [γ₃, map_add, map_mul, MvPolynomial.eval_C, div_eq_mul_inv]; ring
  have hγ₄_eval : ∀ z,
      MvPolynomial.eval z γ₄ = -MvPolynomial.eval z p₂ + MvPolynomial.eval z g₂ / 2 := fun z ↦ by
    simp only [γ₄, map_add, map_neg, map_mul, MvPolynomial.eval_C, div_eq_mul_inv]; ring
  have heq_df : ∀ z : Fin 2 → ℂ,
      df z = (A₁ * Complex.exp (MvPolynomial.eval z γ₁) +
        A₂ * Complex.exp (MvPolynomial.eval z γ₂)) / Complex.sqrt 2 := fun z ↦ by
    rw [hγ₁_eval z, hγ₂_eval z]; exact (hp₁ z).1
  have heq_gc : ∀ z : Fin 2 → ℂ,
      g (z + c) = (A₂ * Complex.exp (MvPolynomial.eval z γ₁) +
        A₁ * Complex.exp (MvPolynomial.eval z γ₂)) / Complex.sqrt 2 := fun z ↦ by
    rw [hγ₁_eval z, hγ₂_eval z]; exact (hp₁ z).2
  have heq_dg : ∀ z : Fin 2 → ℂ,
      dg z = (A₁ * Complex.exp (MvPolynomial.eval z γ₃) +
        A₂ * Complex.exp (MvPolynomial.eval z γ₄)) / Complex.sqrt 2 := fun z ↦ by
    rw [hγ₃_eval z, hγ₄_eval z]; exact (hp₂ z).1
  have heq_fc : ∀ z : Fin 2 → ℂ,
      f (z + c) = (A₂ * Complex.exp (MvPolynomial.eval z γ₃) +
        A₁ * Complex.exp (MvPolynomial.eval z γ₄)) / Complex.sqrt 2 := fun z ↦ by
    rw [hγ₃_eval z, hγ₄_eval z]; exact (hp₂ z).2
  set H₁ : MvPolynomial (Fin 2) ℂ := (mvExpPolyDerivStep γ₃)^[k] 1
  set H₂ : MvPolynomial (Fin 2) ℂ := (mvExpPolyDerivStep γ₄)^[k] 1
  set H₃ : MvPolynomial (Fin 2) ℂ := (mvExpPolyDerivStep γ₁)^[k] 1
  set H₄ : MvPolynomial (Fin 2) ℂ := (mvExpPolyDerivStep γ₂)^[k] 1
  have h321 : ∀ {u : (Fin 2 → ℂ) → ℂ} {P' Q' P Q : MvPolynomial (Fin 2) ℂ},
      Differentiable ℂ u →
      (∀ z, u (z + c) = (A₂ * Complex.exp (MvPolynomial.eval z P) +
        A₁ * Complex.exp (MvPolynomial.eval z Q)) / Complex.sqrt 2) →
      (∀ z, (TauCeti.partialDeriv 0)^[k] u (z + c) =
        (A₁ * Complex.exp (MvPolynomial.eval (z + c) P') +
          A₂ * Complex.exp (MvPolynomial.eval (z + c) Q')) / Complex.sqrt 2) →
      ∀ z, A₁ * Complex.exp (MvPolynomial.eval (z + c) P') +
        A₂ * Complex.exp (MvPolynomial.eval (z + c) Q') -
        (A₂ * MvPolynomial.eval z ((mvExpPolyDerivStep P)^[k] 1)) *
          Complex.exp (MvPolynomial.eval z P) -
        (A₁ * MvPolynomial.eval z ((mvExpPolyDerivStep Q)^[k] 1)) *
          Complex.exp (MvPolynomial.eval z Q) = 0 := by
    intro u P' Q' P Q hu huc hdu z
    have h1 := iterate_partialDeriv_comp_add (0 : Fin 2) k hu c z
    rw [funext huc, iterate_partialDeriv_linComb_div_sqrt2 k A₂ A₁
      ((MvPolynomial.differentiable_eval P).cexp) ((MvPolynomial.differentiable_eval Q).cexp) z,
      iterate_partialDeriv_cexp_eval_finTwo P k z,
      iterate_partialDeriv_cexp_eval_finTwo Q k z, hdu z] at h1
    have hmul := congrArg (· * Complex.sqrt 2) h1
    simp only [div_mul_cancel₀ _ hs2] at hmul
    linear_combination -hmul
  have h321a := h321 hf_diff heq_fc (fun z ↦ heq_df (z + c))
  have h321b := h321 hg_diff heq_gc (fun z ↦ heq_dg (z + c))
  have hcase34 : ∀ {P₁ P₂ Q₁ Q₂ : MvPolynomial (Fin 2) ℂ} (η : ℂ),
      P₁ - P₂ = MvPolynomial.C η →
      (∀ a : ℂ, Q₁ - Q₂ ≠ MvPolynomial.C a) →
      (∀ z, A₁ * Complex.exp (MvPolynomial.eval (z + c) Q₁) +
        A₂ * Complex.exp (MvPolynomial.eval (z + c) Q₂) -
        (A₂ * MvPolynomial.eval z ((mvExpPolyDerivStep P₁)^[k] 1)) *
          Complex.exp (MvPolynomial.eval z P₁) -
        (A₁ * MvPolynomial.eval z ((mvExpPolyDerivStep P₂)^[k] 1)) *
          Complex.exp (MvPolynomial.eval z P₂) = 0) →
      False := by
    intro P₁ P₂ Q₁ Q₂ η hη hncQ heq
    refine false_of_three_term_cexp_eq_zero
      (c₀ := MvPolynomial.C A₁) (c₁ := MvPolynomial.C A₂)
      (c₂ := -(MvPolynomial.C (A₂ * Complex.exp η) * ((mvExpPolyDerivStep P₁)^[k] 1) +
        MvPolynomial.C A₁ * ((mvExpPolyDerivStep P₂)^[k] 1)))
      (P₀ := translateMvPolynomial Q₁ c) (P₁ := translateMvPolynomial Q₂ c) (P₂ := P₂)
      (MvPolynomial.C_ne_zero.mpr hA₁0) (MvPolynomial.C_ne_zero.mpr hA₂0)
      (translateMvPolynomial_sub_ne_C Q₁ Q₂ c hncQ) fun z ↦ ?_
    have h := heq z
    have hexp : Complex.exp (MvPolynomial.eval z P₁) =
        Complex.exp η * Complex.exp (MvPolynomial.eval z P₂) := by
      rw [← Complex.exp_add]; congr 1
      have := congrArg (MvPolynomial.eval z) hη
      simp only [map_sub, MvPolynomial.eval_C] at this; linear_combination this
    simp only [MvPolynomial.eval_C, eval_translateMvPolynomial, map_neg, map_add, map_mul]
    rw [hexp] at h; linear_combination h
  by_cases h12 : ∃ η₁ : ℂ, γ₁ - γ₂ = MvPolynomial.C η₁
  · by_cases h34 : ∃ η₂ : ℂ, γ₃ - γ₄ = MvPolynomial.C η₂
    · -- Case 1: Both γ₁ - γ₂ and γ₃ - γ₄ are constant polynomials.
      left
      obtain ⟨η₁, hη₁⟩ := h12
      obtain ⟨η₂, hη₂⟩ := h34
      set ξ₁ : ℂ := Complex.exp (η₁ / 2)
      set ξ₂ : ℂ := Complex.exp (η₂ / 2)
      have hp₁_eval : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z p₁ = η₁ / 2 := fun z ↦ by
        have h := congrArg (MvPolynomial.eval z) hη₁
        simp only [γ₁, γ₂, map_add, map_neg, map_sub, MvPolynomial.eval_C] at h
        linear_combination h / 2
      have hp₂_eval : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z p₂ = η₂ / 2 := fun z ↦ by
        have h := congrArg (MvPolynomial.eval z) hη₂
        simp only [γ₃, γ₄, map_add, map_neg, map_sub, MvPolynomial.eval_C] at h
        linear_combination h / 2
      have hexp_γ₁ : ∀ z, Complex.exp (MvPolynomial.eval z γ₁) =
          ξ₁ * Complex.exp (MvPolynomial.eval z g₁ / 2) := fun z ↦ by
        simp only [γ₁, map_add, map_mul, MvPolynomial.eval_C, hp₁_eval z, Complex.exp_add]
        congr 2; ring
      have hexp_γ₂ : ∀ z, Complex.exp (MvPolynomial.eval z γ₂) =
          ξ₁⁻¹ * Complex.exp (MvPolynomial.eval z g₁ / 2) := fun z ↦ by
        simp only [γ₂, map_add, map_neg, map_mul, MvPolynomial.eval_C, hp₁_eval z, ξ₁,
          ← Complex.exp_neg, Complex.exp_add]
        congr 2; ring
      have hexp_γ₃ : ∀ z, Complex.exp (MvPolynomial.eval z γ₃) =
          ξ₂ * Complex.exp (MvPolynomial.eval z g₂ / 2) := fun z ↦ by
        simp only [γ₃, map_add, map_mul, MvPolynomial.eval_C, hp₂_eval z, Complex.exp_add]
        congr 2; ring
      have hexp_γ₄ : ∀ z, Complex.exp (MvPolynomial.eval z γ₄) =
          ξ₂⁻¹ * Complex.exp (MvPolynomial.eval z g₂ / 2) := fun z ↦ by
        simp only [γ₄, map_add, map_neg, map_mul, MvPolynomial.eval_C, hp₂_eval z, ξ₂,
          ← Complex.exp_neg, Complex.exp_add]
        congr 2; ring
      set α₁ : ℂ := A₁ * ξ₁ + A₂ * ξ₁⁻¹
      set β₁ : ℂ := A₂ * ξ₁ + A₁ * ξ₁⁻¹
      set α₂ : ℂ := A₁ * ξ₂ + A₂ * ξ₂⁻¹
      set β₂ : ℂ := A₂ * ξ₂ + A₁ * ξ₂⁻¹
      have hdf_1 : ∀ z, df z = (α₁ / Complex.sqrt 2) * Complex.exp (MvPolynomial.eval z g₁ / 2) :=
        fun z ↦ by rw [heq_df z, hexp_γ₁ z, hexp_γ₂ z]; dsimp only [α₁]; ring
      have hgc_1 : ∀ z,
          g (z + c) = (β₁ / Complex.sqrt 2) * Complex.exp (MvPolynomial.eval z g₁ / 2) :=
        fun z ↦ by rw [heq_gc z, hexp_γ₁ z, hexp_γ₂ z]; dsimp only [β₁]; ring
      have hdg_1 : ∀ z, dg z = (α₂ / Complex.sqrt 2) * Complex.exp (MvPolynomial.eval z g₂ / 2) :=
        fun z ↦ by rw [heq_dg z, hexp_γ₃ z, hexp_γ₄ z]; dsimp only [α₂]; ring
      have hfc_1 : ∀ z,
          f (z + c) = (β₂ / Complex.sqrt 2) * Complex.exp (MvPolynomial.eval z g₂ / 2) :=
        fun z ↦ by rw [heq_fc z, hexp_γ₃ z, hexp_γ₄ z]; dsimp only [β₂]; ring
      have hα₁0 : α₁ ≠ 0 := fun h0 ↦ hfd (funext fun z ↦ by simp [hdf_1 z, h0])
      have hβ₁0 : β₁ ≠ 0 := fun h0 ↦ hg_trans.ne_mvPolynomial_eval 0 (funext fun z ↦ by
        have h := hgc_1 (z - c); rw [sub_add_cancel, h0] at h; simpa using h)
      have hα₂0 : α₂ ≠ 0 := fun h0 ↦ hgd (funext fun z ↦ by simp [hdg_1 z, h0])
      have hβ₂0 : β₂ ≠ 0 := fun h0 ↦ hf_trans.ne_mvPolynomial_eval 0 (funext fun z ↦ by
        have h := hfc_1 (z - c); rw [sub_add_cancel, h0] at h; simpa using h)
      set half_g₁ : MvPolynomial (Fin 2) ℂ := MvPolynomial.C (1 / 2 : ℂ) * g₁
      set half_g₂ : MvPolynomial (Fin 2) ℂ := MvPolynomial.C (1 / 2 : ℂ) * g₂
      set R₁ : MvPolynomial (Fin 2) ℂ := (mvExpPolyDerivStep half_g₂)^[k] 1
      set R₂ : MvPolynomial (Fin 2) ℂ := (mvExpPolyDerivStep half_g₁)^[k] 1
      have hR_rel : ∀ {u : (Fin 2 → ℂ) → ℂ} {P Q : MvPolynomial (Fin 2) ℂ} {α β : ℂ},
          Differentiable ℂ u →
          (∀ z, u (z + c) = (β / Complex.sqrt 2) * Complex.exp (MvPolynomial.eval z Q / 2)) →
          (∀ z, (TauCeti.partialDeriv 0)^[k] u (z + c) =
            (α / Complex.sqrt 2) * Complex.exp (MvPolynomial.eval (z + c) P / 2)) →
          ∀ z, α * Complex.exp (MvPolynomial.eval (z + c) (MvPolynomial.C (1 / 2 : ℂ) * P)) -
            (β * MvPolynomial.eval z
              ((mvExpPolyDerivStep (MvPolynomial.C (1 / 2 : ℂ) * Q))^[k] 1)) *
              Complex.exp (MvPolynomial.eval z (MvPolynomial.C (1 / 2 : ℂ) * Q)) = 0 := by
        intro u P Q α β hu huc hdu z
        have huc' : (fun w : Fin 2 → ℂ ↦ u (w + c)) = fun w ↦ (β / Complex.sqrt 2) *
            Complex.exp (MvPolynomial.eval w (MvPolynomial.C (1 / 2 : ℂ) * Q)) :=
          funext fun w ↦ by rw [huc w]; congr 2; simp [div_eq_mul_inv, mul_comm]
        have h1 := iterate_partialDeriv_comp_add (0 : Fin 2) k hu c z
        rw [huc', TauCeti.iterate_partialDeriv_const_mul] at h1
        dsimp only at h1
        rw [iterate_partialDeriv_cexp_eval_finTwo _ k z, hdu z] at h1
        have hmul := congrArg (· * Complex.sqrt 2) h1
        have hh : MvPolynomial.eval (z + c) (MvPolynomial.C (1 / 2 : ℂ) * P) =
            MvPolynomial.eval (z + c) P / 2 := by simp [div_eq_mul_inv, mul_comm]
        rw [hh]; field_simp [hs2] at hmul; linear_combination -hmul
      obtain ⟨η₃, hη₃_half, hR₁_val⟩ := exists_shift_sub_eq_const_of_cexp_eq_poly_mul_cexp
        c half_g₁ half_g₂ R₁ hα₁0 hβ₂0 (hR_rel hf_diff hfc_1 (fun z ↦ hdf_1 (z + c)))
      obtain ⟨η₄, hη₄_half, hR₂_val⟩ := exists_shift_sub_eq_const_of_cexp_eq_poly_mul_cexp
        c half_g₂ half_g₁ R₂ hα₂0 hβ₁0 (hR_rel hg_diff hgc_1 (fun z ↦ hdg_1 (z + c)))
      have hη₃ : ∀ z : Fin 2 → ℂ,
          MvPolynomial.eval (z + c) g₁ - MvPolynomial.eval z g₂ = 2 * η₃ := fun z ↦ by
        have h := hη₃_half z; simp only [half_g₁, half_g₂, map_mul, MvPolynomial.eval_C] at h
        linear_combination 2 * h
      have hpd_half1 : ∀ z : Fin 2 → ℂ,
          (TauCeti.partialDeriv 0)^[k] (fun w ↦ Complex.exp (MvPolynomial.eval w half_g₁)) z =
            ((α₂ / β₁) * Complex.exp η₄) * Complex.exp (MvPolynomial.eval z half_g₁) := fun z ↦ by
        rw [iterate_partialDeriv_cexp_eval_finTwo half_g₁ k z, hR₂_val z]
      have hshift_half1 : ∀ z : Fin 2 → ℂ,
          MvPolynomial.eval (z + (2 : ℂ) • c) half_g₁ -
            MvPolynomial.eval z half_g₁ = η₃ + η₄ := fun z ↦ by
        have hadd : z + (2 : ℂ) • c = (z + c) + c := by ext i; simp [smul_eq_mul]; ring
        rw [hadd]; linear_combination hη₃_half (z + c) + hη₄_half z
      obtain ⟨ha₁_half, ha₂_half, χ_half, ha₁_pow, hχ_per, hχ_const, hg₁_half⟩ :=
        MvPolynomial.eq_affine_add_periodic_finTwo_of_iterate_partialDeriv_cexp_and_shift
          hk (by omega : 1 ≤ 2) half_g₁ ((α₂ / β₁) * Complex.exp η₄) c (η₃ + η₄)
          hpd_half1 hshift_half1
      set a₁ : ℂ := 2 * ha₁_half
      set a₂ : ℂ := 2 * ha₂_half
      set χ : Polynomial ℂ := Polynomial.C 2 * χ_half
      set d₁ : ℂ := 0
      set d₂ : ℂ := a₁ * c 0 + a₂ * c 1 - 2 * η₃
      have hg₁_form : ∀ z : Fin 2 → ℂ,
          MvPolynomial.eval z g₁ = a₁ * z 0 + a₂ * z 1 + χ.eval (z 1) + d₁ := fun z ↦ by
        have h := hg₁_half z
        simp only [half_g₁, map_mul, MvPolynomial.eval_C] at h
        simp only [a₁, a₂, χ, Polynomial.eval_mul, Polynomial.eval_C]; linear_combination 2 * h
      have hg₂_form : ∀ z : Fin 2 → ℂ,
          MvPolynomial.eval z g₂ = a₁ * z 0 + a₂ * z 1 + χ.eval (z 1) + d₂ := fun z ↦ by
        have h := hη₃ z; rw [hg₁_form (z + c)] at h
        simp only [Pi.add_apply, χ, Polynomial.eval_mul, Polynomial.eval_C, hχ_per (z 1),
          d₁, d₂] at h ⊢
        linear_combination -h
      have hR₁_affine : (α₁ / β₂) * Complex.exp η₃ = (a₁ / 2) ^ k := by
        have h1 := iterate_partialDeriv_cexp_affine_finTwo (a₁ / 2) (a₂ / 2) (d₂ / 2)
          (Polynomial.C (1 / 2) * χ) k 0
        have hfn : (fun w : Fin 2 → ℂ ↦
            Complex.exp (a₁ / 2 * w 0 + a₂ / 2 * w 1 +
              (Polynomial.C (1 / 2) * χ).eval (w 1) + d₂ / 2)) =
            fun w ↦ Complex.exp (MvPolynomial.eval w half_g₂) := funext fun w ↦ by
          congr 1; simp only [half_g₂, map_mul, MvPolynomial.eval_C, hg₂_form w,
            Polynomial.eval_mul, Polynomial.eval_C]; ring
        have hfn0 := congrFun hfn 0
        rw [hfn, iterate_partialDeriv_cexp_eval_finTwo half_g₂ k 0, hR₁_val 0, hfn0] at h1
        exact mul_right_cancel₀ (Complex.exp_ne_zero _) h1
      have ha₁_half_eq : ha₁_half = a₁ / 2 := by simp [a₁]
      have ha₁_ne : a₁ ≠ 0 := by
        intro h0; rw [h0, zero_div, zero_pow (by omega)] at hR₁_affine
        exact mul_ne_zero (div_ne_zero hα₁0 hβ₂0) (Complex.exp_ne_zero η₃) hR₁_affine
      have hη₃_eq : η₃ = (a₁ * c 0 + a₂ * c 1 + d₁ - d₂) / 2 := by simp only [d₁, d₂]; ring
      have hη₄_eq : η₄ = (a₁ * c 0 + a₂ * c 1 + d₂ - d₁) / 2 := by
        have h := hshift_half1 0
        simp only [half_g₁, map_mul, MvPolynomial.eval_C, zero_add, hg₁_form,
          Polynomial.eval_mul, Polynomial.eval_C, χ, d₁] at h
        have hper0 : χ_half.eval ((2 : ℂ) • c 1) = χ_half.eval (0 : ℂ) := by
          have h1 := hχ_per (c 1); have h2 := hχ_per 0; rw [zero_add] at h2
          have htwo : (2 : ℂ) • c 1 = c 1 + c 1 := by simp [smul_eq_mul]; ring
          rw [htwo, h1, h2]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, zero_add] at h
        have htwo : (2 : ℂ) * c 1 = (2 : ℂ) • c 1 := by simp [smul_eq_mul]
        rw [htwo, hper0, ← htwo] at h; simp only [a₁, a₂, d₁, d₂]; linear_combination hη₃_eq - h
      refine ⟨a₁, a₂, d₁, d₂, ξ₁, ξ₂, χ, Complex.exp_ne_zero _, Complex.exp_ne_zero _, ha₁_ne,
        ?_, ?_, hg₁_form, hg₂_form, ?_, ?_, ?_, ?_⟩
      · intro t; simp [χ, hχ_per t]
      · intro hc1
        have hconst := hχ_const hc1
        have heq_C : χ = Polynomial.C (χ.eval 0) :=
          Polynomial.funext fun t ↦ by simp [χ, hconst t, d₁]
        rw [heq_C, Polynomial.natDegree_C]; exact zero_le_one
      · intro z; have h := hfc_1 (z - c); rw [sub_add_cancel, hg₂_form (z - c)] at h
        have hper : χ.eval (z 1 - c 1) = χ.eval (z 1) := by
          have := hχ_per (z 1 - c 1); rw [sub_add_cancel] at this; simpa [χ] using this.symm
        rw [h]; dsimp only [β₂]; congr 2; simp only [Pi.sub_apply, hper]; ring
      · intro z; have h := hgc_1 (z - c); rw [sub_add_cancel, hg₁_form (z - c)] at h
        have hper : χ.eval (z 1 - c 1) = χ.eval (z 1) := by
          have := hχ_per (z 1 - c 1); rw [sub_add_cancel] at this; simpa [χ] using this.symm
        rw [h]; dsimp only [β₁]; congr 2; simp only [Pi.sub_apply, hper]; ring
      · have he1 : Complex.exp η₃ = (a₁ / 2) ^ k * (β₂ / α₁) := by
          rw [← hR₁_affine]; field_simp [hα₁0, hβ₂0]; exact (div_self (mul_ne_zero hα₁0 hβ₂0)).symm
        have he2 : Complex.exp η₄ = (a₁ / 2) ^ k * (β₁ / α₂) := by
          rw [← ha₁_half_eq, ha₁_pow]; field_simp [hα₂0, hβ₁0]
          exact (div_self (mul_ne_zero hα₂0 hβ₁0)).symm
        have hsum_η : a₁ * c 0 + a₂ * c 1 = η₃ + η₄ := by rw [hη₃_eq, hη₄_eq]; ring
        rw [hsum_η, Complex.exp_add, he1, he2, two_mul, pow_add, mul_mul_mul_comm,
          div_mul_div_comm]
      · rw [← hη₃_eq, ← hR₁_affine, mul_comm (α₁ / β₂), mul_assoc,
          div_mul_div_cancel₀ hβ₂0, div_self hα₁0, mul_one]
    · -- Case 4: γ₁ - γ₂ is constant, γ₃ - γ₄ is non-constant → contradiction.
      obtain ⟨η₁, hη₁⟩ := h12
      exact False.elim (hcase34 η₁ hη₁ (fun a h ↦ h34 ⟨a, h⟩) h321b)
  · by_cases h34 : ∃ η₂ : ℂ, γ₃ - γ₄ = MvPolynomial.C η₂
    · -- Case 3: γ₃ - γ₄ is constant, γ₁ - γ₂ is non-constant → contradiction.
      obtain ⟨η₂, hη₂⟩ := h34
      exact False.elim (hcase34 η₂ hη₂ (fun a h ↦ h12 ⟨a, h⟩) h321a)
    · -- Case 2: Both γ₁ - γ₂ and γ₃ - γ₄ are non-constant.
      have hnc12 : ∀ a : ℂ, γ₁ - γ₂ ≠ MvPolynomial.C a := fun a h ↦ h12 ⟨a, h⟩
      have hnc34 : ∀ a : ℂ, γ₃ - γ₄ ≠ MvPolynomial.C a := fun a h ↦ h34 ⟨a, h⟩
      have hred_a := four_term_cexp_pair_reduction
        (c₀ := MvPolynomial.C A₁) (c₁ := MvPolynomial.C A₂)
        (c₂ := MvPolynomial.C A₂ * H₁) (c₃ := MvPolynomial.C A₁ * H₂)
        (P₀ := translateMvPolynomial γ₁ c) (P₁ := translateMvPolynomial γ₂ c)
        (P₂ := γ₃) (P₃ := γ₄)
        (MvPolynomial.C_ne_zero.mpr hA₁0) (MvPolynomial.C_ne_zero.mpr hA₂0)
        (translateMvPolynomial_sub_ne_C γ₁ γ₂ c hnc12) hnc34
        (fun z ↦ by
          simpa [MvPolynomial.eval_C, eval_translateMvPolynomial, map_mul] using h321a z)
      have hred_b := four_term_cexp_pair_reduction
        (c₀ := MvPolynomial.C A₁) (c₁ := MvPolynomial.C A₂)
        (c₂ := MvPolynomial.C A₂ * H₃) (c₃ := MvPolynomial.C A₁ * H₄)
        (P₀ := translateMvPolynomial γ₃ c) (P₁ := translateMvPolynomial γ₄ c)
        (P₂ := γ₁) (P₃ := γ₂)
        (MvPolynomial.C_ne_zero.mpr hA₁0) (MvPolynomial.C_ne_zero.mpr hA₂0)
        (translateMvPolynomial_sub_ne_C γ₃ γ₄ c hnc34) hnc12
        (fun z ↦ by
          simpa [MvPolynomial.eval_C, eval_translateMvPolynomial, map_mul] using h321b z)
      have hcancel : ∀ {α β : ℂ} (hα : α ≠ 0) (H : MvPolynomial (Fin 2) ℂ) (μ : ℂ),
          MvPolynomial.C α * H = MvPolynomial.C (Complex.exp μ) * MvPolynomial.C β →
          H = MvPolynomial.C ((β / α) * Complex.exp μ) := by
        intro α β hα H μ heq
        apply MvPolynomial.funext; intro u
        have h := congrArg (MvPolynomial.eval u) heq
        simp only [map_mul, MvPolynomial.eval_C] at h ⊢
        rw [div_mul_eq_mul_div, eq_div_iff hα]; linear_combination h
      have hcross22 : ∀ {Q₁ Q₂ : MvPolynomial (Fin 2) ℂ} {μ₁ μ₂ ν₁ ν₂ : ℂ},
          translateMvPolynomial γ₁ c - Q₁ = MvPolynomial.C μ₁ →
          translateMvPolynomial γ₂ c - Q₂ = MvPolynomial.C μ₂ →
          translateMvPolynomial Q₁ c - γ₂ = MvPolynomial.C ν₁ →
          translateMvPolynomial Q₂ c - γ₁ = MvPolynomial.C ν₂ → False := by
        intro Q₁ Q₂ μ₁ μ₂ ν₁ ν₂ hμ₁ hμ₂ hν₁ hν₂
        obtain ⟨a, ha⟩ := MvPolynomial.eq_C_of_shift_add_eq_const (γ₁ - γ₂) c (by omega : 1 ≤ 2)
          (η := (μ₁ + ν₁) - (μ₂ + ν₂)) (fun z ↦ by
            have hadd : z + ((2 : ℕ) : ℂ) • c = (z + c) + c := by ext i; simp [smul_eq_mul]; ring
            rw [hadd]
            simp only [map_sub]
            have h1 := congrArg (MvPolynomial.eval (z + c)) hμ₁
            have h2 := congrArg (MvPolynomial.eval z) hν₁
            have h3 := congrArg (MvPolynomial.eval (z + c)) hμ₂
            have h4 := congrArg (MvPolynomial.eval z) hν₂
            simp only [map_sub, eval_translateMvPolynomial, MvPolynomial.eval_C] at h1 h2 h3 h4
            linear_combination h1 + h2 - h3 - h4)
        exact hnc12 a ha
      rcases hred_a with ⟨k₁, k₃, hk₁, hk₃, hH₁_eq, hH₂_eq⟩ |
          ⟨n₁, n₂, hn₁, hn₂, hH₁_eq, hH₂_eq⟩
      · rcases hred_b with ⟨k₂, k₄, hk₂, hk₄, hH₃_eq, hH₄_eq⟩ |
            ⟨m₁, m₂, hm₁, hm₂, _, _⟩
        · -- Subcase 2.1 -> Case (ii)
          right; left
          have hH₃' := hcancel hA₂0 H₃ k₄ hH₃_eq
          have hH₂' := hcancel hA₁0 H₂ k₁ hH₂_eq
          have hH₄' := hcancel hA₁0 H₄ k₂ hH₄_eq
          have hH₁' := hcancel hA₂0 H₁ k₃ hH₁_eq
          rw [div_self hA₂0, one_mul] at hH₃' hH₁'
          rw [div_self hA₁0, one_mul] at hH₂' hH₄'
          obtain ⟨a₁, a₂, d₁, d₂, Φ₁, hΦ₁_per, hγ₁_form, hγ₄_form, hsign1⟩ :=
            extract_affine_periodic_pair hk c γ₁ γ₄ one_ne_zero
              (by simpa using hH₃') (by simpa using hH₂') hk₁ hk₄
          obtain ⟨b₁, b₂, d₃, d₄, Ψ₁, hΨ₁_per, hγ₂_form, hγ₃_form, hsign2⟩ :=
            extract_affine_periodic_pair hk c γ₂ γ₃ one_ne_zero
              (by simpa using hH₄') (by simpa using hH₁') hk₃ hk₂
          simp only [div_one] at hsign1 hsign2
          refine ⟨a₁, a₂, b₁, b₂, d₁, d₂, d₃, d₄, Φ₁, Ψ₁, hΦ₁_per, hΨ₁_per, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · by_contra hno; push Not at hno; apply hnc12 (d₁ - d₃)
            exact MvPolynomial.funext fun z ↦ by
              simp only [map_sub, hγ₁_form z, hγ₂_form z, hno z, MvPolynomial.eval_C]; ring
          · intro z; rw [← hγ₁₂_sum, map_add, hγ₁_form z, hγ₂_form z]; ring
          · intro z; rw [← hγ₃₄_sum, map_add, hγ₃_form z, hγ₄_form z]; ring
          · exact shift_two_cexp_comb hΨ₁_per hΦ₁_per hγ₃_form hγ₄_form heq_fc
          · exact shift_two_cexp_comb hΦ₁_per hΨ₁_per hγ₁_form hγ₂_form heq_gc
          · rcases hsign1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
              rcases hsign2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
            · exact Or.inl ⟨h1a, h2a, h1b, h2b⟩
            · exact Or.inr (Or.inl ⟨h1a, h2a, h1b, h2b⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨h1a, h2a, h1b, h2b⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨h1a, h2a, h1b, h2b⟩))
        · exact False.elim (hcross22 hk₁ hk₃ hm₂ hm₁)
      · rcases hred_b with ⟨k₂, k₄, hk₂, hk₄, _, _⟩ |
            ⟨n₃, n₄, hn₃, hn₄, hH₃_eq, hH₄_eq⟩
        · exact False.elim (hcross22 hn₁ hn₂ hk₂ hk₄)
        · -- Subcase 2.4 -> Case (iii)
          right; right
          have hH₃' := hcancel hA₂0 H₃ n₃ hH₃_eq
          have hH₁' := hcancel hA₂0 H₁ n₁ hH₁_eq
          have hH₄' := hcancel hA₁0 H₄ n₄ hH₄_eq
          have hH₂' := hcancel hA₁0 H₂ n₂ hH₂_eq
          obtain ⟨a₁, a₂, d₁, d₂, Φ₁, hΦ₁_per, hγ₁_form, hγ₃_form, hsign1⟩ :=
            extract_affine_periodic_pair hk c γ₁ γ₃ (div_ne_zero hA₁0 hA₂0) hH₃' hH₁' hn₁ hn₃
          obtain ⟨b₁, b₂, d₃, d₄, Ψ₁, hΨ₁_per, hγ₂_form, hγ₄_form, hsign2⟩ :=
            extract_affine_periodic_pair hk c γ₂ γ₄ (div_ne_zero hA₂0 hA₁0) hH₄' hH₂' hn₂ hn₄
          have hrat1 : a₁ ^ k / (A₁ / A₂) = A₂ * a₁ ^ k / A₁ := by field_simp [hA₁0, hA₂0]
          have hrat2 : b₁ ^ k / (A₂ / A₁) = A₁ * b₁ ^ k / A₂ := by field_simp [hA₁0, hA₂0]
          rw [hrat1] at hsign1; rw [hrat2] at hsign2
          refine ⟨a₁, a₂, b₁, b₂, d₁, d₂, d₃, d₄, Φ₁, Ψ₁, hΦ₁_per, hΨ₁_per, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · by_contra hno; push Not at hno; apply hnc12 (d₁ - d₃)
            exact MvPolynomial.funext fun z ↦ by
              simp only [map_sub, hγ₁_form z, hγ₂_form z, hno z, MvPolynomial.eval_C]; ring
          · intro z; rw [← hγ₁₂_sum, map_add, hγ₁_form z, hγ₂_form z]; ring
          · intro z; rw [← hγ₃₄_sum, map_add, hγ₃_form z, hγ₄_form z]; ring
          · exact shift_two_cexp_comb hΦ₁_per hΨ₁_per hγ₃_form hγ₄_form heq_fc
          · exact shift_two_cexp_comb hΦ₁_per hΨ₁_per hγ₁_form hγ₂_form heq_gc
          · dsimp only [A₁, A₂] at hsign1 hsign2
            rcases hsign1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
              rcases hsign2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
            · exact Or.inl ⟨h1a, h2a, h1b, h2b⟩
            · exact Or.inr (Or.inl ⟨h1a, h2a, h1b, h2b⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨h1a, h2a, h1b, h2b⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨h1a, h2a, h1b, h2b⟩))

end Papers.arxiv_2311_00011
