module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sanju Mandal,
   "Characterization of solutions of refined Fermat-type functional equations in $ \mathbb{C}^n
   $", arXiv:2307.05549, https://arxiv.org/abs/2307.05549. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.BorelUnitSum
public import PaperLib.Analysis.SeveralComplexVariables.FiniteOrderEntire
public import Papers.arxiv_2307_05549.Equations
public import TauCeti.Analysis.Complex.PartialDeriv

import Papers.arxiv_2307_05549.Lemmas
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Theorem 3.2: Partial Differential-Difference Equations on $\mathbb{C}^n$

This module formalizes Theorem 3.2 of `arXiv:2307.05549v1`, characterizing
finite-order transcendental entire solutions `f : (Fin n → ℂ) → ℂ` of the Fermat-type partial
differential-difference equation
`a * (f (z + c)) ^ 2 + b * (eval z P) ^ 2 * (TauCeti.partialDeriv i f z) ^ 2 =`
`eval z Q * exp (eval z g)`.

## Main declarations

* `Papers.arxiv_2307_05549.theorem32_classification` and `Papers.arxiv_2307_05549.theorem32`:
  complete classification of finite-order transcendental entire solutions of equation (2.3)
  (`main.tex:346`) on $\mathbb{C}^n$, separating the non-constant exponent-difference branch
  (where `P` reduces to a nonzero constant, `h₁, h₂` are linear in `z_i` with `c`-shift-invariant
  remainders, and `exp (∑ j, (a_j - b_j) c_j) = -a_i / b_i`, or in `n ≥ 2`,
  `pderiv i h₁ = pderiv i h₂ = 0` with `pderiv i Q₁ ≠ 0` and `pderiv i Q₂ ≠ 0`) from the constant
  exponent-difference branch (`f(z) = γ(z - c) exp(L₁(z - c) + H(z - c))`).
* `Papers.arxiv_2307_05549.theorem32_one_var`: univariate (`n = 1`) specialization of
  `theorem32` showing that `∂_{z_0} f ≢ 0`, `H = 0` in Case (ii), and in Case (i) `P` reduces to
  a nonzero constant.

## Source correspondence

In `main.tex` (`arXiv:2307.05549v1`, Section 3 & Section 4.2):

* Theorem 3.2 (`main.tex:433-449`): `theorem32_classification`, `theorem32`, `theorem32_one_var`.

## Formalization Notes

In `main.tex` (Theorem 3.2 at `main.tex:433-449`), the statement places the reduction of `P(z)`
and `Q(z)` to nonzero constants before the disjunction between forms (i) and (ii), writes
`(ξ_i + d_i) γ(z - c)` instead of `(ξ_i + ∂_{z_i} H(z - c)) γ(z - c)` in form (ii), assumes
`∂_{z_i} f ≢ 0` implicitly when `n ≥ 2`, and writes `H(s)` as a univariate polynomial in a
single linear form `s` (which fails for `n ≥ 3`). In Case (ii) (`h₂ - h₁` constant), `P(z)` and
`Q(z)` need not be constant (see `Papers.arxiv_2307_05549.Errata`), and the chain rule on `H`
contributes `∂_{z_i} H`. `theorem32` states the exact Case (i) / Case (ii) classification proved in
Section 4.2 (`main.tex:814-906`) using `IsShiftInvariant c` for arbitrary `n`.
-/

public section

namespace Papers.arxiv_2307_05549

open Complex MvPolynomial

private lemma isFiniteMvOrder_eq32_branch {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hfin : IsFiniteMvOrder f)
    (i : Fin n) (c : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ) (sa sb sgn : ℂ) :
    IsFiniteMvOrder
      (fun z : Fin n → ℂ ↦
        sa * f (z + c) + sgn * (I * sb) * (eval z P * TauCeti.partialDeriv i f z)) :=
  (isFiniteMvOrder_const sa |>.mul (by simpa only [add_comm] using hfin.comp_add c)).add
    ((isFiniteMvOrder_const (sgn * (I * sb))).mul
      ((isFiniteMvOrder_mvPolynomial_eval P).mul (isFiniteMvOrder_partialDeriv hf hfin i)))

private lemma eq32_branch_prod_eq {n : ℕ} {i : Fin n} {a b sa sb : ℂ}
    (hsa : sa ^ 2 = a) (hsb : sb ^ 2 = b)
    (c : Fin n → ℂ) (P Q g : MvPolynomial (Fin n) ℂ) (f : (Fin n → ℂ) → ℂ)
    (heq : SatisfiesEq32 n i a b c P Q g f) (z : Fin n → ℂ) :
    (sa * f (z + c) + I * sb * (eval z P * TauCeti.partialDeriv i f z)) *
      (sa * f (z + c) - I * sb * (eval z P * TauCeti.partialDeriv i f z)) =
    eval z Q * exp (eval z g) := by
  calc (sa * f (z + c) + I * sb * (eval z P * TauCeti.partialDeriv i f z)) *
        (sa * f (z + c) - I * sb * (eval z P * TauCeti.partialDeriv i f z))
      = a * (f (z + c)) ^ 2 + b * (eval z P * TauCeti.partialDeriv i f z) ^ 2 :=
        binomial_factor_of_sq hsa hsb
    _ = a * (f (z + c)) ^ 2 + b * (eval z P) ^ 2 * (TauCeti.partialDeriv i f z) ^ 2 := by ring
    _ = eval z Q * exp (eval z g) := heq.apply z

private lemma partialDeriv_shift_add {n : ℕ} (i : Fin n) (c : Fin n → ℂ)
    {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f) (z : Fin n → ℂ) :
    TauCeti.partialDeriv i (fun w : Fin n → ℂ ↦ f (w + c)) z =
      TauCeti.partialDeriv i f (z + c) := by
  simp only [TauCeti.partialDeriv_apply]
  have h1 : fderiv ℂ (fun w : Fin n → ℂ ↦ f (w + c)) z = fderiv ℂ f (z + c) := by
    have hcomp := ((hf (z + c)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const c)).fderiv
    simpa [Function.comp_def] using hcomp
  rw [h1]

private lemma partialDeriv_eval_mul_cexp {n : ℕ} (i : Fin n) (Q h : MvPolynomial (Fin n) ℂ)
    (z : Fin n → ℂ) :
    TauCeti.partialDeriv i (fun w : Fin n → ℂ ↦ eval w Q * exp (eval w h)) z =
      eval z (pderiv i Q + Q * pderiv i h) * exp (eval z h) := by
  let u : (Fin n → ℂ) → ℂ := fun w ↦ eval w Q
  let v : (Fin n → ℂ) → ℂ := fun w ↦ exp (eval w h)
  have hu : Differentiable ℂ u := differentiable_mvPolynomial_eval Q
  have hh : Differentiable ℂ (fun w ↦ eval w h) := differentiable_mvPolynomial_eval h
  have hv : Differentiable ℂ v := hh.cexp
  have hprod : TauCeti.partialDeriv i (fun w ↦ u w * v w) z =
      TauCeti.partialDeriv i u z * v z + u z * TauCeti.partialDeriv i v z := by
    simp only [TauCeti.partialDeriv_apply]
    have hd := ((hu z).hasFDerivAt.mul (hv z).hasFDerivAt).fderiv
    have h1 := congrArg (fun L : (Fin n → ℂ) →L[ℂ] ℂ ↦ L (Pi.single i 1)) hd
    change (fderiv ℂ (fun w ↦ u w * v w) z) (Pi.single i 1) = _ at h1
    rw [h1]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hdu : TauCeti.partialDeriv i u z = eval z (pderiv i Q) := by
    dsimp only [u]
    exact congrFun (partialDeriv_eval i Q) z
  have hdv : TauCeti.partialDeriv i v z = exp (eval z h) * eval z (pderiv i h) := by
    simp only [TauCeti.partialDeriv_apply, v]
    have hd := ((hh z).hasFDerivAt.cexp).fderiv
    have h1 := congrArg (fun L : (Fin n → ℂ) →L[ℂ] ℂ ↦ L (Pi.single i 1)) hd
    have h2 := congrFun (partialDeriv_eval i h) z
    rw [TauCeti.partialDeriv_apply] at h2
    rw [h1]
    simp only [smul_apply, smul_eq_mul, h2]
  rw [hprod, hdu, hdv]
  simp only [u, v, map_add, map_mul]
  ring

private lemma eq32_three_term_identity {n : ℕ} {i : Fin n} {sa sb : ℂ} (hsa : sa ≠ 0) (hsb : sb ≠ 0)
    {c : Fin n → ℂ} {P Q₁ Q₂ h₁ h₂ : MvPolynomial (Fin n) ℂ} {f : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f)
    (hU : ∀ z, sa * f (z + c) + I * sb * (eval z P * TauCeti.partialDeriv i f z) =
      eval z Q₁ * exp (eval z h₁))
    (hV : ∀ z, sa * f (z + c) - I * sb * (eval z P * TauCeti.partialDeriv i f z) =
      eval z Q₂ * exp (eval z h₂))
    (z : Fin n → ℂ) :
    eval z (C sa * shiftAlgEquiv c Q₁) * exp (eval z (shiftAlgEquiv c h₁ - h₁)) +
      eval z (-C sa * shiftAlgEquiv c Q₂) * exp (eval z (shiftAlgEquiv c h₂ - h₁)) +
      eval z (-C (I * sb) * shiftAlgEquiv c P * (pderiv i Q₂ + Q₂ * pderiv i h₂)) *
        exp (eval z (h₂ - h₁)) =
    eval z (C (I * sb) * shiftAlgEquiv c P * (pderiv i Q₁ + Q₁ * pderiv i h₁)) := by
  have hfc_fun : (fun w : Fin n → ℂ ↦ f (w + c)) =
      fun w ↦ (2 * sa)⁻¹ * (eval w Q₁ * exp (eval w h₁) + eval w Q₂ * exp (eval w h₂)) := by
    ext w
    have h1 := (binomial_solve_UV hsa hsb (hU w) (hV w)).1
    rw [h1, div_eq_inv_mul]
  have hpd_zc : TauCeti.partialDeriv i f (z + c) =
      (2 * sa)⁻¹ *
        (eval z (pderiv i Q₁ + Q₁ * pderiv i h₁) * exp (eval z h₁) +
          eval z (pderiv i Q₂ + Q₂ * pderiv i h₂) * exp (eval z h₂)) := by
    rw [← partialDeriv_shift_add i c hf z, hfc_fun, TauCeti.partialDeriv_const_mul]
    dsimp only
    congr 1
    let fn1 : (Fin n → ℂ) → ℂ := fun w ↦ eval w Q₁ * exp (eval w h₁)
    let fn2 : (Fin n → ℂ) → ℂ := fun w ↦ eval w Q₂ * exp (eval w h₂)
    have hd1 : Differentiable ℂ fn1 :=
      (differentiable_mvPolynomial_eval Q₁).mul (differentiable_mvPolynomial_eval h₁).cexp
    have hd2 : Differentiable ℂ fn2 :=
      (differentiable_mvPolynomial_eval Q₂).mul (differentiable_mvPolynomial_eval h₂).cexp
    have haddz := congrFun (TauCeti.partialDeriv_add hd1 hd2 i) z
    dsimp only [Pi.add_apply] at haddz
    change TauCeti.partialDeriv i (fn1 + fn2) z = _
    rw [haddz, partialDeriv_eval_mul_cexp i Q₁ h₁ z, partialDeriv_eval_mul_cexp i Q₂ h₂ z]
  have hPpd_zc : eval (z + c) P * TauCeti.partialDeriv i f (z + c) =
      (eval (z + c) Q₁ * exp (eval (z + c) h₁) - eval (z + c) Q₂ * exp (eval (z + c) h₂)) /
        (2 * I * sb) :=
    (binomial_solve_UV hsa hsb (hU (z + c)) (hV (z + c))).2
  have h2sa : (2 * sa : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hsa
  have h2Isb : (2 * I * sb : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hsb
  have hcleared :
      I * sb * eval (z + c) P *
        (eval z (pderiv i Q₁ + Q₁ * pderiv i h₁) * exp (eval z h₁) +
          eval z (pderiv i Q₂ + Q₂ * pderiv i h₂) * exp (eval z h₂)) =
      sa * (eval (z + c) Q₁ * exp (eval (z + c) h₁) - eval (z + c) Q₂ * exp (eval (z + c) h₂)) := by
    have h1 := congrArg (fun w : ℂ ↦ w * (2 * sa * (I * sb))) hPpd_zc
    rw [hpd_zc] at h1
    have hL_simp :
        eval (z + c) P *
          ((2 * sa)⁻¹ *
            (eval z (pderiv i Q₁ + Q₁ * pderiv i h₁) * exp (eval z h₁) +
              eval z (pderiv i Q₂ + Q₂ * pderiv i h₂) * exp (eval z h₂))) *
          (2 * sa * (I * sb)) =
        I * sb * eval (z + c) P *
          (eval z (pderiv i Q₁ + Q₁ * pderiv i h₁) * exp (eval z h₁) +
            eval z (pderiv i Q₂ + Q₂ * pderiv i h₂) * exp (eval z h₂)) := by
      field_simp [h2sa]
    have hR_simp :
        (eval (z + c) Q₁ * exp (eval (z + c) h₁) - eval (z + c) Q₂ * exp (eval (z + c) h₂)) /
          (2 * I * sb) * (2 * sa * (I * sb)) =
        sa * (eval (z + c) Q₁ * exp (eval (z + c) h₁) - eval (z + c) Q₂ * exp (eval (z + c) h₂)) :=
      by field_simp [h2Isb]
    rw [hL_simp, hR_simp] at h1
    exact h1
  simp only [map_add, map_mul, map_sub, map_neg, eval_C, eval_shiftAlgEquiv, exp_sub,
    div_eq_mul_inv]
  have hexp_self : exp (eval z h₁) * exp (-eval z h₁) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hshifted :
      I * sb * eval (z + c) P *
        (eval z (pderiv i Q₁ + Q₁ * pderiv i h₁) * (exp (eval z h₁) * exp (-eval z h₁)) +
          eval z (pderiv i Q₂ + Q₂ * pderiv i h₂) * (exp (eval z h₂) * exp (-eval z h₁))) =
      sa * (eval (z + c) Q₁ * (exp (eval (z + c) h₁) * exp (-eval z h₁)) -
        eval (z + c) Q₂ * (exp (eval (z + c) h₂) * exp (-eval z h₁))) := by
    calc _ = (I * sb * eval (z + c) P *
          (eval z (pderiv i Q₁ + Q₁ * pderiv i h₁) * exp (eval z h₁) +
            eval z (pderiv i Q₂ + Q₂ * pderiv i h₂) * exp (eval z h₂))) * exp (-eval z h₁) := by
          ring
      _ = (sa * (eval (z + c) Q₁ * exp (eval (z + c) h₁) -
            eval (z + c) Q₂ * exp (eval (z + c) h₂))) * exp (-eval z h₁) := by rw [hcleared]
      _ = _ := by ring
  rw [hexp_self] at hshifted
  simp only [exp_neg] at hshifted ⊢
  simp only [map_add, map_mul] at hshifted
  linear_combination -hshifted

private lemma not_three_term_zero_sum_eq32 {n : ℕ}
    {N₁ N₂ N₃ d₁ d₂ d₃ : MvPolynomial (Fin n) ℂ}
    (hN₁ : N₁ ≠ 0) (hN₂ : N₂ ≠ 0) (hN₃ : N₃ ≠ 0)
    (_hd₃ : ∀ c₀ : ℂ, d₃ ≠ C c₀) (hd₂₁ : ∀ c₀ : ℂ, d₂ - d₁ ≠ C c₀)
    (hsum : ∀ z : Fin n → ℂ,
      eval z N₁ * exp (eval z d₁) + eval z N₂ * exp (eval z d₂) +
        eval z N₃ * exp (eval z d₃) = 0) : False := by
  let Pv : Fin 3 → MvPolynomial (Fin n) ℂ := ![N₁, N₂, N₃]
  let gv : Fin 3 → MvPolynomial (Fin n) ℂ := ![d₁, d₂, d₃]
  have hsum3 : ∀ z : Fin n → ℂ,
      ∑ i ∈ (Finset.univ : Finset (Fin 3)), eval z (Pv i) * exp (eval z (gv i)) = 0 := by
    intro z; rw [Fin.sum_univ_three]; simpa [Pv, gv] using hsum z
  have hno_single : ∀ i : Fin 3,
      ∃ j : Fin 3, j ≠ i ∧ ∃ c₀ : ℂ, gv j - gv i = C c₀ := by
    intro i
    by_contra hnone; push Not at hnone
    have hPi : Pv i = 0 := MvPolynomial.funext fun z ↦ by
      have hz := sum_eq_zero_of_sum_mvPolynomial_eval_mul_exp_eq_zero_of_mem_iff
        hsum3 i (t := {i}) (fun j ↦ by
          refine ⟨fun hj ↦ ?_, fun ⟨_, c₀, hc₀⟩ ↦ ?_⟩
          · rw [Finset.mem_singleton.mp hj]; exact ⟨Finset.mem_univ i, 0, by simp⟩
          · by_cases hji : j = i
            · exact Finset.mem_singleton.mpr hji
            · exact False.elim (hnone j hji c₀ hc₀)) z
      rw [Finset.sum_singleton] at hz
      exact (mul_eq_zero.mp hz).resolve_right (exp_ne_zero _)
    fin_cases i <;> simp [Pv, hN₁, hN₂, hN₃] at hPi
  obtain ⟨j₀, hj₀_ne, c₀, hc₀⟩ := hno_single 0
  obtain ⟨j₁, hj₁_ne, c₁, hc₁⟩ := hno_single 1
  fin_cases j₀ <;> fin_cases j₁
  · exact hj₀_ne rfl
  · exact hj₀_ne rfl
  · exact hj₀_ne rfl
  · exact hd₂₁ c₀ (by simpa [gv] using hc₀)
  · exact hj₁_ne rfl
  · exact hd₂₁ c₀ (by simpa [gv] using hc₀)
  · have hc₁' : d₁ - d₂ = C c₁ := by simpa [gv] using hc₁
    exact hd₂₁ (-c₁) (by rw [map_neg, ← hc₁']; ring)
  · exact hj₁_ne rfl
  · have hc₀' : d₃ - d₁ = C c₀ := by simpa [gv] using hc₀
    have hc₁' : d₃ - d₂ = C c₁ := by simpa [gv] using hc₁
    exact hd₂₁ (c₀ - c₁) (by rw [map_sub, ← hc₀', ← hc₁']; ring)

private lemma totalDegree_C_mul_le' {n : ℕ} (a : ℂ) (p : MvPolynomial (Fin n) ℂ) :
    (C a * p).totalDegree ≤ p.totalDegree := by
  calc (C a * p).totalDegree ≤ (C a).totalDegree + p.totalDegree := totalDegree_mul _ _
    _ = p.totalDegree := by simp

private lemma totalDegree_C_mul' {n : ℕ} {a : ℂ} (ha : a ≠ 0) (p : MvPolynomial (Fin n) ℂ) :
    (C a * p).totalDegree = p.totalDegree := by
  apply le_antisymm (totalDegree_C_mul_le' a p)
  have h : p = C a⁻¹ * (C a * p) := by
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  exact (congrArg totalDegree h).le.trans (totalDegree_C_mul_le' a⁻¹ (C a * p))

private lemma eq_C_of_totalDegree_eq_zero' {n : ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hp : p.totalDegree = 0) : p = C (p.coeff 0) := by
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  · rw [coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hm)]
    by_contra hcoeff
    have hmem : m ∈ p.support := Finsupp.mem_support_iff.mpr hcoeff
    have hsum : m.sum (fun _ e ↦ e) ≤ p.totalDegree :=
      Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
    rw [hp, Nat.le_zero] at hsum
    exact hm (Finsupp.ext fun i ↦ by
      by_contra hi
      have hpos : 0 < m.sum (fun _ e ↦ e) :=
        Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
          ⟨i, Finsupp.mem_support_iff.mpr hi, Nat.pos_of_ne_zero hi⟩
      omega)

private lemma exists_complex_sq (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  have hp : (Polynomial.X ^ 2 - Polynomial.C z : Polynomial ℂ).degree = 2 :=
    Polynomial.degree_X_pow_sub_C (by decide : (0 : ℕ) < 2) z
  obtain ⟨w, hw⟩ := Complex.exists_root (f := Polynomial.X ^ 2 - Polynomial.C z)
    (hp ▸ zero_lt_two)
  rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hw
  exact ⟨w, hw⟩

private lemma eq_C_of_add_shiftAlgEquiv_eq_C {n : ℕ} {c : Fin n → ℂ}
    {q : MvPolynomial (Fin n) ℂ} {η : ℂ} (h : q + shiftAlgEquiv c q = C η) :
    ∃ ξ : ℂ, q = C ξ := by
  by_cases hq0 : q = 0
  · exact ⟨0, by simp [hq0]⟩
  · have hdeg : q.totalDegree = 0 := by
      have h2q : (C (2 : ℂ) * q).totalDegree = q.totalDegree := totalDegree_C_mul' two_ne_zero _
      have hsum_deg : (q + shiftAlgEquiv c q).totalDegree = q.totalDegree := by
        by_cases hinv : shiftAlgEquiv c q = q
        · have heq2 : q + shiftAlgEquiv c q = C (2 : ℂ) * q := by
            rw [hinv, map_ofNat]; ring
          rw [heq2, h2q]
        · have hlt : (shiftAlgEquiv c q - q).totalDegree < (C (2 : ℂ) * q).totalDegree := by
            rw [h2q]; exact totalDegree_shiftAlgEquiv_sub_lt c q hinv
          have hdecomp : q + shiftAlgEquiv c q = C (2 : ℂ) * q + (shiftAlgEquiv c q - q) := by
            rw [map_ofNat]; ring
          rw [hdecomp, totalDegree_add_eq_left_of_totalDegree_lt hlt, h2q]
      rw [← hsum_deg, h, totalDegree_C]
    exact ⟨q.coeff 0, eq_C_of_totalDegree_eq_zero' hdeg⟩

private lemma degree_match_const_of_mul_shiftAlgEquiv_eq_add {n : ℕ} {c : Fin n → ℂ}
    {Q R : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0)
    (hR_lt : R.totalDegree < Q.totalDegree ∨ R = 0)
    {α β : ℂ}
    (heq : C α * shiftAlgEquiv c Q = C β * (R + Q)) :
    α = β := by
  by_contra hne
  have hsub : C (α - β) * Q = C β * R - C α * (shiftAlgEquiv c Q - Q) := by
    have h2 : C (α - β) * Q = C α * Q - C β * Q := by
      simp only [sub_mul, C_sub]
    rw [h2]
    linear_combination heq
  have hcoeff_ne : α - β ≠ 0 := sub_ne_zero.mpr hne
  have hlhs_deg : (C (α - β) * Q).totalDegree = Q.totalDegree :=
    totalDegree_C_mul' hcoeff_ne _
  have h1_lt : (C β * R).totalDegree < Q.totalDegree := by
    rcases hR_lt with hlt | rfl
    · exact (totalDegree_C_mul_le' _ _).trans_lt hlt
    · rw [mul_zero, totalDegree_zero]
      by_contra hQ0
      have hQdeg0 : Q.totalDegree = 0 := Nat.eq_zero_of_not_pos hQ0
      have hq₀_eq : Q = C (Q.coeff 0) := eq_C_of_totalDegree_eq_zero' hQdeg0
      have hq₀ : Q.coeff 0 ≠ 0 := fun h ↦ hQ (by rw [hq₀_eq, h, map_zero])
      have h0 : (C (α - β) * C (Q.coeff 0) : MvPolynomial (Fin n) ℂ) = 0 := by
        calc (C (α - β) * C (Q.coeff 0) : MvPolynomial (Fin n) ℂ)
            = C (α - β) * Q := by rw [← hq₀_eq]
          _ = C β * 0 - C α * (shiftAlgEquiv c Q - Q) := hsub
          _ = C β * 0 - C α * (shiftAlgEquiv c (C (Q.coeff 0)) - C (Q.coeff 0)) := by
                conv_lhs => rw [hq₀_eq]
          _ = 0 := by simp
      exact hcoeff_ne (C_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (C_ne_zero.mpr hq₀)))
  have hrhs_lt : (C β * R - C α * (shiftAlgEquiv c Q - Q)).totalDegree < Q.totalDegree := by
    by_cases hinv : shiftAlgEquiv c Q = Q
    · rw [hinv, sub_self, mul_zero, sub_zero]
      exact h1_lt
    · have h2_lt : (C α * (shiftAlgEquiv c Q - Q)).totalDegree < Q.totalDegree :=
        (totalDegree_C_mul_le' _ _).trans_lt (totalDegree_shiftAlgEquiv_sub_lt c Q hinv)
      exact (totalDegree_sub _ _).trans_lt (max_lt h1_lt h2_lt)
  rw [hsub] at hlhs_deg
  omega

/-- Complete classification of finite-order transcendental entire solutions of equation (2.3)
(`main.tex:346`) on `ℂⁿ`, separating the non-constant exponent-difference branch (Case i), the
non-degenerate constant exponent-difference branch (Case ii), and the degenerate `∂_{z_i} f ≡ 0`
branch (`n ≥ 2`). -/
theorem theorem32_classification {n : ℕ} {i : Fin n} {a b : ℂ} {c : Fin n → ℂ} (hc : c ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0)
    {P Q g : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    {f : (Fin n → ℂ) → ℂ} (htrans : IsTranscendentalMvEntire f) (hfin : IsFiniteMvOrder f)
    (heq : SatisfiesEq32 n i a b c P Q g f) :
    ∃ sa sb : ℂ, sa ^ 2 = a ∧ sb ^ 2 = b ∧
      ((∃ (p₀ a_i b_i : ℂ) (α β : Fin n → ℂ) (Q₁ Q₂ h₁ h₂ : MvPolynomial (Fin n) ℂ),
        p₀ ≠ 0 ∧ P = C p₀ ∧
        a_i ≠ 0 ∧ b_i ≠ 0 ∧
        pderiv i h₁ = C a_i ∧ pderiv i h₂ = C b_i ∧
        (shiftAlgEquiv c h₁ - h₁ = C (∑ j, α j * c j)) ∧
        (shiftAlgEquiv c h₂ - h₂ = C (∑ j, β j * c j)) ∧
        exp (∑ j, (α j - β j) * c j) = -a_i / b_i ∧
        g = h₁ + h₂ ∧ Q₁ ≠ 0 ∧ Q₂ ≠ 0 ∧ Q₁ * Q₂ = Q ∧
        (∀ z : Fin n → ℂ,
          sa * eval (z + c) Q₁ * exp (eval (z + c) h₁ - eval z h₁) =
            I * sb * p₀ * eval z (pderiv i Q₁ + Q₁ * C a_i)) ∧
        (∀ z : Fin n → ℂ,
          -sa * eval (z + c) Q₂ * exp (eval (z + c) h₂ - eval z h₂) =
            I * sb * p₀ * eval z (pderiv i Q₂ + Q₂ * C b_i)) ∧
        (∀ z : Fin n → ℂ,
          f z = (eval (z - c) Q₁ * exp (eval (z - c) h₁) +
            eval (z - c) Q₂ * exp (eval (z - c) h₂)) / (2 * sa))) ∨
      (∃ (α β : Fin n → ℂ) (Q₁ Q₂ h₁ h₂ : MvPolynomial (Fin n) ℂ),
        pderiv i h₁ = 0 ∧ pderiv i h₂ = 0 ∧
        pderiv i Q₁ ≠ 0 ∧ pderiv i Q₂ ≠ 0 ∧
        (shiftAlgEquiv c h₁ - h₁ = C (∑ j, α j * c j)) ∧
        (shiftAlgEquiv c h₂ - h₂ = C (∑ j, β j * c j)) ∧
        g = h₁ + h₂ ∧ Q₁ ≠ 0 ∧ Q₂ ≠ 0 ∧ Q₁ * Q₂ = Q ∧
        (∀ z : Fin n → ℂ,
          sa * eval (z + c) Q₁ * exp (eval (z + c) h₁ - eval z h₁) =
            I * sb * eval (z + c) P * eval z (pderiv i Q₁)) ∧
        (∀ z : Fin n → ℂ,
          -sa * eval (z + c) Q₂ * exp (eval (z + c) h₂ - eval z h₂) =
            I * sb * eval (z + c) P * eval z (pderiv i Q₂)) ∧
        (∀ z : Fin n → ℂ,
          f z = (eval (z - c) Q₁ * exp (eval (z - c) h₁) +
            eval (z - c) Q₂ * exp (eval (z - c) h₂)) / (2 * sa))) ∨
      ((∃ z : Fin n → ℂ, TauCeti.partialDeriv i f z ≠ 0) ∧
        ∃ (γpoly H : MvPolynomial (Fin n) ℂ) (ξ : Fin n → ℂ) (r₅ : ℂ),
          γpoly ≠ 0 ∧ H.IsShiftInvariant c ∧ eval 0 H = 0 ∧
          g = (2 : ℂ) • (linForm ξ + H) + C r₅ ∧
          (∀ z : Fin n → ℂ, f z = eval (z - c) γpoly * exp (eval (z - c) (linForm ξ + H))) ∧
          (∀ z : Fin n → ℂ,
            a * (eval z γpoly) ^ 2 +
              b * (eval z P) ^ 2 * exp (-2 * ∑ j, ξ j * c j) *
                (eval (z - c) (pderiv i γpoly + γpoly * (C (ξ i) + pderiv i H))) ^ 2 =
            exp r₅ * eval z Q)) ∨
      ((∀ z : Fin n → ℂ, TauCeti.partialDeriv i f z = 0) ∧
        ∃ (γpoly h₁ : MvPolynomial (Fin n) ℂ) (r₅ : ℂ),
          γpoly ≠ 0 ∧ pderiv i γpoly = 0 ∧ pderiv i h₁ = 0 ∧
          g = (2 : ℂ) • h₁ + C r₅ ∧
          C a * γpoly ^ 2 = C (exp r₅) * Q ∧
          (∀ z : Fin n → ℂ, f z = eval (z - c) γpoly * exp (eval (z - c) h₁)))) := by
  obtain ⟨sa, hsa⟩ := exists_complex_sq a
  obtain ⟨sb, hsb⟩ := exists_complex_sq b
  have hsa_ne : sa ≠ 0 := fun h ↦ ha (by rw [← hsa, h]; ring)
  have hsb_ne : sb ≠ 0 := fun h ↦ hb (by rw [← hsb, h]; ring)
  obtain ⟨hf_diff, hf_nonpoly⟩ := isTranscendentalMvEntire_def.mp htrans
  let U : (Fin n → ℂ) → ℂ :=
    fun z ↦ sa * f (z + c) + I * sb * (eval z P * TauCeti.partialDeriv i f z)
  let V : (Fin n → ℂ) → ℂ :=
    fun z ↦ sa * f (z + c) - I * sb * (eval z P * TauCeti.partialDeriv i f z)
  have hU_diff : Differentiable ℂ U :=
    ((hf_diff.comp (differentiable_id.add_const c)).const_mul sa).add
      (((differentiable_mvPolynomial_eval P).mul
        (TauCeti.differentiable_partialDeriv hf_diff i)).const_mul (I * sb))
  have hV_diff : Differentiable ℂ V :=
    ((hf_diff.comp (differentiable_id.add_const c)).const_mul sa).sub
      (((differentiable_mvPolynomial_eval P).mul
        (TauCeti.differentiable_partialDeriv hf_diff i)).const_mul (I * sb))
  have hU_fin : IsFiniteMvOrder U := by
    simpa [U] using isFiniteMvOrder_eq32_branch hf_diff hfin i c P sa sb 1
  have hV_fin : IsFiniteMvOrder V := by
    have h1 := isFiniteMvOrder_eq32_branch hf_diff hfin i c P sa sb (-1)
    convert h1 using 2; ring
  obtain ⟨Q₁, Q₂, h₁, h₂, hQ₁Q₂, hh₁h₂, hU_fac, hV_fac⟩ :=
    lemma41_finite_order_product_factor hU_diff hV_diff hU_fin hV_fin hQ
      (eq32_branch_prod_eq hsa hsb c P Q g f heq)
  have hQ₁_ne : Q₁ ≠ 0 := left_ne_zero_of_mul (hQ₁Q₂.symm ▸ hQ)
  have hQ₂_ne : Q₂ ≠ 0 := right_ne_zero_of_mul (hQ₁Q₂.symm ▸ hQ)
  have hfc_rep : ∀ w,
      f (w + c) = (eval w Q₁ * exp (eval w h₁) + eval w Q₂ * exp (eval w h₂)) / (2 * sa) :=
    fun w ↦ (binomial_solve_UV hsa_ne hsb_ne (hU_fac w) (hV_fac w)).1
  have hf_rep : ∀ z,
      f z = (eval (z - c) Q₁ * exp (eval (z - c) h₁) +
        eval (z - c) Q₂ * exp (eval (z - c) h₂)) / (2 * sa) := by
    intro z
    have h1 := hfc_rep (z - c)
    rwa [sub_add_cancel] at h1
  let R₁ : MvPolynomial (Fin n) ℂ := pderiv i Q₁ + Q₁ * pderiv i h₁
  let R₂ : MvPolynomial (Fin n) ℂ := pderiv i Q₂ + Q₂ * pderiv i h₂
  let D : MvPolynomial (Fin n) ℂ := C (I * sb) * shiftAlgEquiv c P * R₁
  let N₁ : MvPolynomial (Fin n) ℂ := C sa * shiftAlgEquiv c Q₁
  let N₂ : MvPolynomial (Fin n) ℂ := -C sa * shiftAlgEquiv c Q₂
  let N₃ : MvPolynomial (Fin n) ℂ := -C (I * sb) * shiftAlgEquiv c P * R₂
  let d₁ : MvPolynomial (Fin n) ℂ := shiftAlgEquiv c h₁ - h₁
  let d₂ : MvPolynomial (Fin n) ℂ := shiftAlgEquiv c h₂ - h₁
  let d₃ : MvPolynomial (Fin n) ℂ := h₂ - h₁
  have hunit3 : ∀ z, eval z N₁ * exp (eval z d₁) + eval z N₂ * exp (eval z d₂) +
      eval z N₃ * exp (eval z d₃) = eval z D :=
    eq32_three_term_identity hsa_ne hsb_ne hf_diff hU_fac hV_fac
  refine ⟨sa, sb, hsa, hsb, ?_⟩
  by_cases hd₃_const : ∃ c₀ : ℂ, d₃ = C c₀
  · -- Case (ii) / degenerate branch: `h₂ - h₁ = C c₀` is constant.
    right; right
    obtain ⟨c₀, hc₀⟩ := hd₃_const
    have hh₂_eq : h₂ = h₁ + C c₀ := eq_add_of_sub_eq' hc₀
    let γraw : MvPolynomial (Fin n) ℂ := Q₁ + C (exp c₀) * Q₂
    have hγraw_ne : γraw ≠ 0 := by
      intro h0
      apply hf_nonpoly 0
      ext z
      have hz0 := congrArg (eval (z - c)) h0
      simp only [γraw, map_add, map_mul, eval_C, map_zero] at hz0
      rw [hf_rep z, hh₂_eq, map_add, eval_C, exp_add]
      have hnum : eval (z - c) Q₁ * exp (eval (z - c) h₁) +
          eval (z - c) Q₂ * (exp (eval (z - c) h₁) * exp c₀) =
          (eval (z - c) Q₁ + exp c₀ * eval (z - c) Q₂) * exp (eval (z - c) h₁) := by ring
      rw [hnum, hz0, zero_mul, zero_div, map_zero]
    have hd₂_eq : d₂ = d₁ + C c₀ := by
      simp only [d₂, d₁, hh₂_eq, map_add, shiftAlgEquiv_C]; ring
    have hR₂_eq : R₂ = pderiv i Q₂ + Q₂ * pderiv i h₁ := by
      simp only [R₂, hh₂_eq, map_add, pderiv_C, add_zero]
    have hcomb : ∀ z, eval z (C sa * shiftAlgEquiv c (Q₁ - C (exp c₀) * Q₂)) * exp (eval z d₁) =
        eval z (C (I * sb) * shiftAlgEquiv c P * (pderiv i γraw + γraw * pderiv i h₁)) := by
      intro z
      have hz := hunit3 z
      rw [hd₂_eq, hc₀] at hz
      simp only [N₁, N₂, N₃, D, R₁, hR₂_eq, γraw, map_add, map_sub, map_mul, map_neg,
        shiftAlgEquiv_C, pderiv_C_mul, eval_C, exp_add] at hz ⊢
      linear_combination hz
    have hIsbP : C (I * sb) * shiftAlgEquiv c P ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr (mul_ne_zero I_ne_zero hsb_ne))
        (fun h ↦ hP ((shiftAlgEquiv c).injective (by simpa using h)))
    by_cases hγ_ode : pderiv i γraw + γraw * pderiv i h₁ = 0
    · -- Degenerate branch (`∂_{z_i} f ≡ 0`)
      right
      have hpd_zero : ∀ w, TauCeti.partialDeriv i f w = 0 := by
        intro w
        have h1 : f = fun u ↦ eval (u - c) (C (2 * sa)⁻¹ * γraw) * exp (eval (u - c) h₁) := by
          ext u
          rw [hf_rep u, hh₂_eq]
          simp only [γraw, map_add, map_mul, eval_C, exp_add, div_eq_inv_mul]
          ring
        rw [h1]
        let fn : (Fin n → ℂ) → ℂ :=
          fun z ↦ eval z (C (2 * sa)⁻¹ * γraw) * exp (eval z h₁)
        have hfn_diff : Differentiable ℂ fn :=
          (differentiable_mvPolynomial_eval (C (2 * sa)⁻¹ * γraw)).mul
            (differentiable_mvPolynomial_eval h₁).cexp
        have hshift_pd := partialDeriv_shift_add i (-c) hfn_diff w
        have h1' :
            (fun u : Fin n → ℂ ↦ eval (u - c) (C (2 * sa)⁻¹ * γraw) * exp (eval (u - c) h₁)) =
            fun u ↦ fn (u + (-c)) := by
          ext u
          dsimp only [fn]
          rw [← sub_eq_add_neg]
        rw [h1', hshift_pd, partialDeriv_eval_mul_cexp, ← sub_eq_add_neg]
        have h0 : pderiv i (C (2 * sa)⁻¹ * γraw) + (C (2 * sa)⁻¹ * γraw) * pderiv i h₁ = 0 := by
          rw [pderiv_C_mul]
          calc C (2 * sa)⁻¹ * pderiv i γraw + C (2 * sa)⁻¹ * γraw * pderiv i h₁
              = C (2 * sa)⁻¹ * (pderiv i γraw + γraw * pderiv i h₁) := by ring
            _ = 0 := by rw [hγ_ode, mul_zero]
        rw [h0, map_zero, zero_mul]
      have hpderiv_h1 : pderiv i h₁ = 0 := by
        by_contra hdh
        have hlt := totalDegree_pderiv_lt i γraw (fun h0 ↦ by
          rw [h0, zero_add] at hγ_ode
          exact mul_ne_zero hγraw_ne hdh hγ_ode)
        have hdeg := totalDegree_mul_of_isDomain hγraw_ne hdh
        have heq_neg : γraw * pderiv i h₁ = -pderiv i γraw := eq_neg_of_add_eq_zero_right hγ_ode
        rw [heq_neg, totalDegree_neg] at hdeg
        omega
      have hpderiv_γ : pderiv i γraw = 0 := by
        simpa [hpderiv_h1] using hγ_ode
      let γpoly : MvPolynomial (Fin n) ℂ := C (2 * sa)⁻¹ * γraw
      have hγpoly_ne : γpoly ≠ 0 :=
        mul_ne_zero (C_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero hsa_ne))) hγraw_ne
      have hf_form : ∀ z, f z = eval (z - c) γpoly * exp (eval (z - c) h₁) := by
        intro z
        rw [hf_rep z, hh₂_eq]
        simp only [γpoly, γraw, map_add, map_mul, eval_C, exp_add, div_eq_inv_mul]
        ring
      have hL_zero : C sa * shiftAlgEquiv c (Q₁ - C (exp c₀) * Q₂) = 0 := by
        refine MvPolynomial.funext fun z ↦ ?_
        have hz := hcomb z
        rw [hγ_ode, mul_zero, map_zero] at hz
        exact (mul_eq_zero.mp hz).resolve_right (exp_ne_zero _)
      have hQ₁_eq : Q₁ = C (exp c₀) * Q₂ :=
        sub_eq_zero.mp ((shiftAlgEquiv c).injective (by
          simpa using (mul_eq_zero.mp hL_zero).resolve_left (C_ne_zero.mpr hsa_ne)))
      have hγ_eq2 : γraw = C (2 * exp c₀) * Q₂ := by
        simp only [γraw, hQ₁_eq, map_mul, map_ofNat]; ring
      have haγ2 : C a * γpoly ^ 2 = C (exp c₀) * Q := by
        rw [← hQ₁Q₂, hQ₁_eq]
        have hc_eq : a * ((2 * sa)⁻¹ * (2 * exp c₀)) ^ 2 = exp c₀ * exp c₀ := by
          rw [← hsa, sq]
          field_simp [hsa_ne]
        calc C a * γpoly ^ 2
            = C a * (C (2 * sa)⁻¹ * (C (2 * exp c₀) * Q₂)) ^ 2 := by simp only [γpoly, hγ_eq2]
          _ = C (a * ((2 * sa)⁻¹ * (2 * exp c₀)) ^ 2) * (Q₂ * Q₂) := by
                simp only [sq, map_mul]; ring
          _ = C (exp c₀ * exp c₀) * (Q₂ * Q₂) := by rw [hc_eq]
          _ = C (exp c₀) * (C (exp c₀) * Q₂ * Q₂) := by simp only [map_mul]; ring
      have hexp_eq : ∀ z, eval z Q * exp (eval z (g - (2 : ℂ) • h₁)) = eval z (C (exp c₀) * Q) := by
        intro z
        have hsol := heq.apply z
        rw [hf_form (z + c), add_sub_cancel_right, hpd_zero z] at hsol
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          add_zero] at hsol
        have haγ2_z := congrArg (eval z) haγ2
        simp only [map_mul, map_pow, eval_C] at haγ2_z ⊢
        calc eval z Q * exp (eval z (g - (2 : ℂ) • h₁))
            = (eval z Q * exp (eval z g)) * exp (-(2 * eval z h₁)) := by
                simp only [Algebra.smul_def, algebraMap_eq, map_sub, map_mul, map_ofNat, exp_sub,
                  div_eq_mul_inv, exp_neg]
                ring
          _ = (a * (eval z γpoly * exp (eval z h₁)) ^ 2) * exp (-(2 * eval z h₁)) := by
                rw [← hsol]
          _ = (a * (eval z γpoly) ^ 2) *
                ((exp (eval z h₁)) ^ 2 * exp (-(2 * eval z h₁))) := by ring
          _ = (exp c₀ * eval z Q) * 1 := by
                rw [haγ2_z, sq, ← exp_add, ← exp_add]
                have h0 : eval z h₁ + eval z h₁ + -(2 * eval z h₁) = 0 := by ring
                rw [h0, exp_zero]
          _ = exp c₀ * eval z Q := mul_one _
      obtain ⟨r₅, hr₅⟩ := eq_C_of_eval_mul_exp_eq_eval hQ hexp_eq
      refine ⟨hpd_zero, γpoly, h₁, r₅, hγpoly_ne, ?_, hpderiv_h1, ?_, ?_, hf_form⟩
      · simp [γpoly, hpderiv_γ]
      · exact eq_add_of_sub_eq' hr₅
      · rw [haγ2]
        have hpoly_q : Q * C (exp r₅) = Q * C (exp c₀) := MvPolynomial.funext fun z ↦ by
          have hz := hexp_eq z
          rw [hr₅, eval_C] at hz
          simpa [map_mul, eval_C, mul_comm] using hz
        have hC_eq : C (exp r₅) = C (exp c₀) := mul_left_cancel₀ hQ hpoly_q
        rw [hC_eq]
    · -- Non-degenerate Case (ii): `pderiv i γraw + γraw * pderiv i h₁ ≠ 0`
      left
      have hR_ne : C (I * sb) * shiftAlgEquiv c P * (pderiv i γraw + γraw * pderiv i h₁) ≠ 0 :=
        mul_ne_zero hIsbP hγ_ode
      have hpd_nonconst : ∃ z, TauCeti.partialDeriv i f z ≠ 0 := by
        by_contra hnone; push Not at hnone
        have hfc_fun : (fun u : Fin n → ℂ ↦ f (u + c)) =
            fun u ↦ eval u (C (2 * sa)⁻¹ * γraw) * exp (eval u h₁) := by
          ext u
          rw [hfc_rep u, hh₂_eq]
          simp only [γraw, map_add, map_mul, eval_C, exp_add, div_eq_inv_mul]
          ring
        have hpd_all : ∀ z, eval z (pderiv i γraw + γraw * pderiv i h₁) = 0 := by
          intro z
          have h0 := hnone (z + c)
          rw [← partialDeriv_shift_add i c hf_diff z, hfc_fun, partialDeriv_eval_mul_cexp] at h0
          have h1 := (mul_eq_zero.mp h0).resolve_right (exp_ne_zero _)
          simp only [pderiv_C_mul, map_add, map_mul, eval_C] at h1 ⊢
          have hinv : (2 * sa)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hsa_ne)
          exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left hinv
        exact hγ_ode (MvPolynomial.funext hpd_all)
      have hL_ne : C sa * shiftAlgEquiv c (Q₁ - C (exp c₀) * Q₂) ≠ 0 := by
        intro hL0
        apply hR_ne
        refine MvPolynomial.funext fun z ↦ ?_
        have hz := hcomb z
        rw [hL0, map_zero, zero_mul] at hz
        exact hz.symm
      obtain ⟨η, hη⟩ := eq_C_of_eval_mul_exp_eq_eval hL_ne hcomb
      obtain ⟨ξ, H, r₃, hH_inv, hH_zero, _, hh₁_dec⟩ :=
        exists_linForm_add_isShiftInvariant_add_C_of_forall_eval_sub_eq_const hc (P := h₁)
          (fun z ↦ by
            have hz := congrArg (eval z) hη
            simpa [d₁, eval_shiftAlgEquiv, eval_C] using hz)
      let γpoly : MvPolynomial (Fin n) ℂ := C ((2 * sa)⁻¹ * exp r₃) * γraw
      have hγpoly_ne : γpoly ≠ 0 :=
        mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero hsa_ne))
          (exp_ne_zero _))) hγraw_ne
      have hf_form : ∀ z, f z = eval (z - c) γpoly * exp (eval (z - c) (linForm ξ + H)) := by
        intro z
        rw [hf_rep z, hh₂_eq, hh₁_dec]
        simp only [γpoly, γraw, map_add, map_mul, eval_C, exp_add, div_eq_inv_mul]
        ring
      let r₅ : ℂ := 2 * r₃ + c₀
      have hg_form : g = (2 : ℂ) • (linForm ξ + H) + C r₅ := by
        rw [← hh₁h₂, hh₂_eq, hh₁_dec]
        simp only [r₅, Algebra.smul_def, algebraMap_eq, map_add, map_mul, map_ofNat]
        ring
      refine ⟨hpd_nonconst, γpoly, H, ξ, r₅, hγpoly_ne, hH_inv, hH_zero, hg_form, hf_form,
        fun z ↦ ?_⟩
      have hsol := heq.apply z
      have hlin_zc :
          eval (z - c + c) (linForm ξ + H) = eval (z - c) (linForm ξ + H) + ∑ j, ξ j * c j := by
        simp only [map_add, eval_linForm, isShiftInvariant_iff_forall_eval.mp hH_inv (z - c),
          Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      have hpd_f : TauCeti.partialDeriv i f z =
          eval (z - c) (pderiv i γpoly + γpoly * (C (ξ i) + pderiv i H)) *
            exp (eval (z - c) (linForm ξ + H)) := by
        let fn : (Fin n → ℂ) → ℂ :=
          fun w ↦ eval w γpoly * exp (eval w (linForm ξ + H))
        have hfn_diff : Differentiable ℂ fn :=
          (differentiable_mvPolynomial_eval γpoly).mul
            (differentiable_mvPolynomial_eval (linForm ξ + H)).cexp
        have hf_shift : f = fun u ↦ fn (u + (-c)) := by
          ext u
          dsimp only [fn]
          rw [hf_form u, sub_eq_add_neg]
        rw [hf_shift]
        have h1 := partialDeriv_shift_add i (-c) hfn_diff z
        rw [h1, partialDeriv_eval_mul_cexp, ← sub_eq_add_neg]
        congr 2
        simp only [map_add, pderiv_linForm]
      have hlin_z : eval z (linForm ξ + H) = eval (z - c) (linForm ξ + H) + ∑ j, ξ j * c j := by
        have h1 := hlin_zc
        rwa [sub_add_cancel] at h1
      rw [hf_form (z + c), add_sub_cancel_right, hpd_f, hg_form] at hsol
      have hexp_sq : (exp (eval (z - c) (linForm ξ + H))) ^ 2 =
          exp (2 * eval (z - c) (linForm ξ + H)) := by
        rw [sq, ← exp_add, two_mul]
      have hexp_c : exp (-2 * ∑ j, ξ j * c j) * (exp (∑ j, ξ j * c j)) ^ 2 = 1 := by
        rw [sq, ← exp_add, ← exp_add]
        have h0 : -2 * ∑ j, ξ j * c j + (∑ j, ξ j * c j + ∑ j, ξ j * c j) = 0 := by ring
        rw [h0, exp_zero]
      have h_eq_mul :
          (a * (eval z γpoly) ^ 2 +
            b * (eval z P) ^ 2 * exp (-2 * ∑ j, ξ j * c j) *
              (eval (z - c) (pderiv i γpoly + γpoly * (C (ξ i) + pderiv i H))) ^ 2) *
            (exp (∑ j, ξ j * c j)) ^ 2 * exp (2 * eval (z - c) (linForm ξ + H)) =
          (exp r₅ * eval z Q) *
            (exp (∑ j, ξ j * c j)) ^ 2 * exp (2 * eval (z - c) (linForm ξ + H)) := by
        calc (a * (eval z γpoly) ^ 2 +
              b * (eval z P) ^ 2 * exp (-2 * ∑ j, ξ j * c j) *
                (eval (z - c) (pderiv i γpoly + γpoly * (C (ξ i) + pderiv i H))) ^ 2) *
              (exp (∑ j, ξ j * c j)) ^ 2 * exp (2 * eval (z - c) (linForm ξ + H))
            = a * (eval z γpoly * (exp (eval (z - c) (linForm ξ + H)) * exp (∑ j, ξ j * c j))) ^ 2 +
                b * (eval z P) ^ 2 *
                  (exp (-2 * ∑ j, ξ j * c j) * (exp (∑ j, ξ j * c j)) ^ 2) *
                  (eval (z - c) (pderiv i γpoly + γpoly * (C (ξ i) + pderiv i H)) *
                    exp (eval (z - c) (linForm ξ + H))) ^ 2 := by
                rw [← hexp_sq]; ring
          _ = a * (eval z γpoly * exp (eval z (linForm ξ + H))) ^ 2 +
                b * (eval z P) ^ 2 * 1 *
                  (eval (z - c) (pderiv i γpoly + γpoly * (C (ξ i) + pderiv i H)) *
                    exp (eval (z - c) (linForm ξ + H))) ^ 2 := by
                rw [hlin_z, exp_add, hexp_c]
          _ = eval z Q * exp (eval z ((2 : ℂ) • (linForm ξ + H) + C r₅)) := by
                simpa [mul_one] using hsol
          _ = (exp r₅ * eval z Q) *
                (exp (∑ j, ξ j * c j)) ^ 2 * exp (2 * eval (z - c) (linForm ξ + H)) := by
                have h2lin : eval z ((2 : ℂ) • (linForm ξ + H) + C r₅) =
                    (2 * eval (z - c) (linForm ξ + H) + 2 * ∑ j, ξ j * c j) + r₅ := by
                  rw [map_add, Algebra.smul_def, map_mul, algebraMap_eq, eval_C, eval_C, hlin_z]
                  ring
                have h2sum : exp (2 * ∑ j, ξ j * c j) = (exp (∑ j, ξ j * c j)) ^ 2 := by
                  rw [sq, ← exp_add, two_mul]
                rw [h2lin, exp_add, exp_add, h2sum]
                ring
      have hcancel1 := mul_right_cancel₀ (exp_ne_zero _) h_eq_mul
      exact mul_right_cancel₀ (pow_ne_zero 2 (exp_ne_zero _)) hcancel1
  · -- Case (i): `d₃ = h₂ - h₁` is non-constant.
    have hN₁_ne : N₁ ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr hsa_ne)
        (fun h ↦ hQ₁_ne ((shiftAlgEquiv c).injective (by simpa using h)))
    have hN₂_ne : N₂ ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr hsa_ne))
        (fun h ↦ hQ₂_ne ((shiftAlgEquiv c).injective (by simpa using h)))
    have hIsbP : C (I * sb) * shiftAlgEquiv c P ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr (mul_ne_zero I_ne_zero hsb_ne))
        (fun h ↦ hP ((shiftAlgEquiv c).injective (by simpa using h)))
    have hd₂₁_nonconst : ∀ c₀ : ℂ, d₂ - d₁ ≠ C c₀ := by
      intro c₀ hc₀
      apply hd₃_const
      refine ⟨c₀, ?_⟩
      have hshift : shiftAlgEquiv c d₃ = C c₀ := by
        calc shiftAlgEquiv c d₃ = d₂ - d₁ := by simp only [d₂, d₁, d₃, map_sub]; ring
          _ = C c₀ := hc₀
      calc d₃ = (shiftAlgEquiv c).symm (shiftAlgEquiv c d₃) :=
            ((shiftAlgEquiv c).symm_apply_apply d₃).symm
        _ = (shiftAlgEquiv c).symm (C c₀) := by rw [hshift]
        _ = C c₀ := by simp
    have hR₁_ne : R₁ ≠ 0 := by
      intro hR₁0
      have hD0 : D = 0 := by simp [D, hR₁0]
      by_cases hR₂0 : R₂ = 0
      · have hN₃0 : N₃ = 0 := by simp [N₃, hR₂0]
        have h2sum : ∀ z, eval z N₁ * exp (eval z d₁) + eval z N₂ * exp (eval z d₂) = 0 := by
          intro z; have hz := hunit3 z; rw [hD0, hN₃0, map_zero, zero_mul, add_zero] at hz; exact hz
        have h2eq : ∀ z, eval z N₁ * exp (eval z (d₁ - d₂)) = eval z (-N₂) := by
          intro z
          have hz := congrArg (fun w : ℂ ↦ w * exp (-eval z d₂)) (h2sum z)
          rw [add_mul, zero_mul, mul_assoc, ← exp_add, ← sub_eq_add_neg, ← map_sub,
            mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at hz
          simp only [map_neg]
          linear_combination hz
        obtain ⟨c₀, hc₀⟩ := eq_C_of_eval_mul_exp_eq_eval hN₁_ne h2eq
        exact hd₂₁_nonconst (-c₀) (by rw [map_neg, ← hc₀]; ring)
      · have hN₃_ne0 : N₃ ≠ 0 :=
          mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr (mul_ne_zero I_ne_zero hsb_ne)))
            (fun h ↦ hP ((shiftAlgEquiv c).injective (by simpa using h)))) hR₂0
        exact not_three_term_zero_sum_eq32 hN₁_ne hN₂_ne hN₃_ne0
          (fun c₀ h ↦ hd₃_const ⟨c₀, h⟩) hd₂₁_nonconst
          (fun z ↦ by have hz := hunit3 z; rw [hD0, map_zero] at hz; exact hz)
    have hD_ne : D ≠ 0 := mul_ne_zero hIsbP hR₁_ne
    have hN₃_ne : N₃ ≠ 0 := by
      intro hN₃0
      have h2sum : ∀ z, eval z N₁ * exp (eval z d₁) + eval z N₂ * exp (eval z d₂) = eval z D := by
        intro z; have hz := hunit3 z; rw [hN₃0, map_zero, zero_mul, add_zero] at hz; exact hz
      rcases borel_unit_sum_two_split hD_ne h2sum with
          ⟨c₁, c₂, hc₁, hc₂⟩ | ⟨_, hN₂0, _⟩ | ⟨_, hN₁0, _⟩
      · exact hd₂₁_nonconst (c₂ - c₁) (by rw [hc₂, hc₁, map_sub])
      · exact hN₂_ne hN₂0
      · exact hN₁_ne hN₁0
    rcases lemma43_borel_unit_sum hD_ne hN₃_ne (fun c₀ h ↦ hd₃_const ⟨c₀, h⟩) hunit3 with
        ⟨⟨ξ₁, hξ₁⟩, ⟨ξ₂, hξ₂⟩, hN₁_eq, hN₂_eq⟩ |
        ⟨⟨ξ₂, hξ₂⟩, ⟨ξ₁, hξ₁⟩, _, _⟩
    · obtain ⟨α, H₁, r₁, hH₁_inv, _, hα_sum, hh₁_dec⟩ :=
        exists_linForm_add_isShiftInvariant_add_C_of_forall_eval_sub_eq_const hc (P := h₁)
          (fun z ↦ by
            have hz := congrArg (eval z) hξ₁
            simpa [d₁, eval_shiftAlgEquiv, eval_C] using hz)
      obtain ⟨β, H₂, r₂, hH₂_inv, _, hβ_sum, hh₂_dec⟩ :=
        exists_linForm_add_isShiftInvariant_add_C_of_forall_eval_sub_eq_const hc (P := h₂)
          (fun z ↦ by
            have hz := congrArg (eval z) hξ₂
            have hd₂₃ : d₂ - d₃ = shiftAlgEquiv c h₂ - h₂ := by simp only [d₂, d₃]; ring
            rw [hd₂₃] at hz
            simpa [eval_shiftAlgEquiv, eval_C] using hz)
      have hd₁_val : d₁ = C (∑ j, α j * c j) := by rw [hξ₁, hα_sum]
      have hd₂₃_val : d₂ - d₃ = C (∑ j, β j * c j) := by rw [hξ₂, hβ_sum]
      have hpoly1 : C (sa * exp (∑ j, α j * c j)) * shiftAlgEquiv c Q₁ =
          C (I * sb) * shiftAlgEquiv c P * (pderiv i Q₁ + Q₁ * pderiv i h₁) := by
        refine MvPolynomial.funext fun z ↦ ?_
        have hz := hN₁_eq z
        rw [hd₁_val] at hz
        simp only [N₁, D, R₁, map_mul, eval_C] at hz ⊢
        linear_combination hz
      have hpoly2 : C (-sa * exp (∑ j, β j * c j)) * shiftAlgEquiv c Q₂ =
          C (I * sb) * shiftAlgEquiv c P * (pderiv i Q₂ + Q₂ * pderiv i h₂) := by
        refine MvPolynomial.funext fun z ↦ ?_
        have hz := congrArg (fun w : ℂ ↦ w * exp (-eval z d₃)) (hN₂_eq z)
        rw [add_mul, zero_mul, mul_assoc, ← exp_add, ← sub_eq_add_neg, ← map_sub, hd₂₃_val,
          mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at hz
        simp only [N₂, N₃, R₂, map_mul, map_neg, eval_C] at hz ⊢
        linear_combination hz
      have hR₂_ne : R₂ ≠ 0 := by
        intro hR₂0
        apply hN₂_ne
        refine MvPolynomial.funext fun z ↦ ?_
        have hz := hN₂_eq z
        rw [show N₃ = 0 by simp [N₃, hR₂0], map_zero, zero_mul, add_zero] at hz
        exact (mul_eq_zero.mp hz).resolve_right (exp_ne_zero _)
      by_cases hdh₁_ne : pderiv i h₁ = 0
      · -- Sub-branch `∂_{z_i} h₁ = 0` (`n ≥ 2, c_i = 0`), forcing `∂_{z_i} h₂ = 0`
        right; left
        have hpdQ₁_ne : pderiv i Q₁ ≠ 0 := by
          intro h0; apply hR₁_ne; simp [R₁, hdh₁_ne, h0]
        have hP_pos : 1 ≤ P.totalDegree := by
          have hlhs : (C (sa * exp (∑ j, α j * c j)) * shiftAlgEquiv c Q₁).totalDegree =
              Q₁.totalDegree := by
            rw [totalDegree_C_mul' (mul_ne_zero hsa_ne (exp_ne_zero _)), totalDegree_shiftAlgEquiv]
          have hrhs :
              (C (I * sb) * shiftAlgEquiv c P * (pderiv i Q₁ + Q₁ * pderiv i h₁)).totalDegree =
              P.totalDegree + (pderiv i Q₁).totalDegree := by
            rw [hdh₁_ne, mul_zero, add_zero,
              totalDegree_mul_of_isDomain hIsbP hpdQ₁_ne,
              totalDegree_C_mul' (mul_ne_zero I_ne_zero hsb_ne), totalDegree_shiftAlgEquiv]
          rw [hpoly1] at hlhs
          have hlt := totalDegree_pderiv_lt i Q₁ hpdQ₁_ne
          omega
        have hdh₂_eq0 : pderiv i h₂ = 0 := by
          by_contra hdh₂_ne
          obtain ⟨_, hR₂_deg⟩ := totalDegree_pderiv_add_mul_eq i hQ₂_ne hdh₂_ne
          have hlhs : (C (-sa * exp (∑ j, β j * c j)) * shiftAlgEquiv c Q₂).totalDegree =
              Q₂.totalDegree := by
            rw [totalDegree_C_mul' (mul_ne_zero (neg_ne_zero.mpr hsa_ne) (exp_ne_zero _)),
              totalDegree_shiftAlgEquiv]
          have hrhs :
              (C (I * sb) * shiftAlgEquiv c P * (pderiv i Q₂ + Q₂ * pderiv i h₂)).totalDegree =
              P.totalDegree + Q₂.totalDegree + (pderiv i h₂).totalDegree := by
            rw [totalDegree_mul_of_isDomain hIsbP hR₂_ne,
              totalDegree_C_mul' (mul_ne_zero I_ne_zero hsb_ne), totalDegree_shiftAlgEquiv, hR₂_deg]
            ring
          rw [hpoly2] at hlhs
          omega
        have hpdQ₂_ne : pderiv i Q₂ ≠ 0 := by
          intro h0; apply hR₂_ne; simp [R₂, hdh₂_eq0, h0]
        have hshift2_eq : shiftAlgEquiv c h₂ - h₂ = C (∑ j, β j * c j) := by
          calc shiftAlgEquiv c h₂ - h₂ = d₂ - d₃ := by simp only [d₂, d₃]; ring
            _ = C (∑ j, β j * c j) := hd₂₃_val
        refine ⟨α, β, Q₁, Q₂, h₁, h₂, hdh₁_ne, hdh₂_eq0, hpdQ₁_ne, hpdQ₂_ne,
          hd₁_val, hshift2_eq, hh₁h₂.symm, hQ₁_ne, hQ₂_ne, hQ₁Q₂, ?_, ?_, hf_rep⟩
        · intro z
          have hz := congrArg (eval z) hpoly1
          have hshift_h1 : eval (z + c) h₁ - eval z h₁ = ∑ j, α j * c j := by
            have h1 := congrArg (eval z) hd₁_val
            simpa [d₁, eval_shiftAlgEquiv, eval_C] using h1
          rw [hshift_h1]
          simp only [hdh₁_ne, mul_zero, add_zero, map_mul, eval_shiftAlgEquiv, eval_C] at hz ⊢
          linear_combination hz
        · intro z
          have hz := congrArg (eval z) hpoly2
          have hshift_h2 : eval (z + c) h₂ - eval z h₂ = ∑ j, β j * c j := by
            have h1 := congrArg (eval z) hd₂₃_val
            have hd₂₃ : d₂ - d₃ = shiftAlgEquiv c h₂ - h₂ := by simp only [d₂, d₃]; ring
            rw [hd₂₃] at h1
            simpa [eval_shiftAlgEquiv, eval_C] using h1
          rw [hshift_h2]
          simp only [hdh₂_eq0, mul_zero, add_zero, map_mul, map_neg, eval_shiftAlgEquiv,
            eval_C] at hz ⊢
          linear_combination hz
      · -- Main Case (i) branch: `∂_{z_i} h₁ ≠ 0`
        left
        obtain ⟨_, hR₁_deg⟩ := totalDegree_pderiv_add_mul_eq i hQ₁_ne hdh₁_ne
        have hP_deg0 : P.totalDegree = 0 ∧ (pderiv i h₁).totalDegree = 0 := by
          have hlhs : (C (sa * exp (∑ j, α j * c j)) * shiftAlgEquiv c Q₁).totalDegree =
              Q₁.totalDegree := by
            rw [totalDegree_C_mul' (mul_ne_zero hsa_ne (exp_ne_zero _)), totalDegree_shiftAlgEquiv]
          have hrhs :
              (C (I * sb) * shiftAlgEquiv c P * (pderiv i Q₁ + Q₁ * pderiv i h₁)).totalDegree =
              P.totalDegree + Q₁.totalDegree + (pderiv i h₁).totalDegree := by
            rw [totalDegree_mul_of_isDomain hIsbP hR₁_ne,
              totalDegree_C_mul' (mul_ne_zero I_ne_zero hsb_ne), totalDegree_shiftAlgEquiv, hR₁_deg]
            ring
          rw [hpoly1] at hlhs
          omega
        obtain ⟨p₀, hp₀_eq⟩ : ∃ p₀ : ℂ, P = C p₀ :=
          ⟨P.coeff 0, eq_C_of_totalDegree_eq_zero' hP_deg0.1⟩
        subst hp₀_eq
        have hp₀ : p₀ ≠ 0 := fun h ↦ hP (by simp [h])
        obtain ⟨a_i, ha_i_eq⟩ : ∃ a_i : ℂ, pderiv i h₁ = C a_i :=
          ⟨(pderiv i h₁).coeff 0, eq_C_of_totalDegree_eq_zero' hP_deg0.2⟩
        have ha_i : a_i ≠ 0 := fun h ↦ hdh₁_ne (by simp [ha_i_eq, h])
        have hdh₂_ne : pderiv i h₂ ≠ 0 := by
          intro hdh₂_0
          have hpdQ₂_ne : pderiv i Q₂ ≠ 0 := by
            intro h0; apply hR₂_ne; simp [R₂, hdh₂_0, h0]
          have hlhs : (C (-sa * exp (∑ j, β j * c j)) * shiftAlgEquiv c Q₂).totalDegree =
              Q₂.totalDegree := by
            rw [totalDegree_C_mul' (mul_ne_zero (neg_ne_zero.mpr hsa_ne) (exp_ne_zero _)),
              totalDegree_shiftAlgEquiv]
          have hrhs : (C (I * sb) * shiftAlgEquiv c (C p₀) *
              (pderiv i Q₂ + Q₂ * pderiv i h₂)).totalDegree =
              (pderiv i Q₂).totalDegree := by
            rw [hdh₂_0, mul_zero, add_zero,
              totalDegree_mul_of_isDomain hIsbP hpdQ₂_ne,
              totalDegree_C_mul' (mul_ne_zero I_ne_zero hsb_ne), totalDegree_shiftAlgEquiv,
              totalDegree_C, zero_add]
          rw [hpoly2] at hlhs
          have hlt := totalDegree_pderiv_lt i Q₂ hpdQ₂_ne
          omega
        obtain ⟨_, hR₂_deg⟩ := totalDegree_pderiv_add_mul_eq i hQ₂_ne hdh₂_ne
        have hdh₂_deg0 : (pderiv i h₂).totalDegree = 0 := by
          have hlhs : (C (-sa * exp (∑ j, β j * c j)) * shiftAlgEquiv c Q₂).totalDegree =
              Q₂.totalDegree := by
            rw [totalDegree_C_mul' (mul_ne_zero (neg_ne_zero.mpr hsa_ne) (exp_ne_zero _)),
              totalDegree_shiftAlgEquiv]
          have hrhs : (C (I * sb) * shiftAlgEquiv c (C p₀) *
              (pderiv i Q₂ + Q₂ * pderiv i h₂)).totalDegree =
              Q₂.totalDegree + (pderiv i h₂).totalDegree := by
            rw [totalDegree_mul_of_isDomain hIsbP hR₂_ne,
              totalDegree_C_mul' (mul_ne_zero I_ne_zero hsb_ne), totalDegree_shiftAlgEquiv,
              totalDegree_C, zero_add, hR₂_deg]
          rw [hpoly2] at hlhs
          omega
        obtain ⟨b_i, hb_i_eq⟩ : ∃ b_i : ℂ, pderiv i h₂ = C b_i :=
          ⟨(pderiv i h₂).coeff 0, eq_C_of_totalDegree_eq_zero' hdh₂_deg0⟩
        have hb_i : b_i ≠ 0 := fun h ↦ hdh₂_ne (by simp [hb_i_eq, h])
        have hpoly1' : C (sa * exp (∑ j, α j * c j)) * shiftAlgEquiv c Q₁ =
            C (I * sb * p₀ * a_i) * (pderiv i Q₁ * C a_i⁻¹ + Q₁) := by
          rw [hpoly1, ha_i_eq, shiftAlgEquiv_C]
          have ha_mul : a_i * a_i⁻¹ = 1 := mul_inv_cancel₀ ha_i
          calc C (I * sb) * C p₀ * (pderiv i Q₁ + Q₁ * C a_i)
              = C (I * sb * p₀) * (pderiv i Q₁ * C (a_i * a_i⁻¹) + Q₁ * C a_i) := by
                  rw [ha_mul, map_one, mul_one, ← C_mul]
            _ = C (I * sb * p₀ * a_i) * (pderiv i Q₁ * C a_i⁻¹ + Q₁) := by
                  simp only [map_mul]; ring
        have hpoly2' : C (-sa * exp (∑ j, β j * c j)) * shiftAlgEquiv c Q₂ =
            C (I * sb * p₀ * b_i) * (pderiv i Q₂ * C b_i⁻¹ + Q₂) := by
          rw [hpoly2, hb_i_eq, shiftAlgEquiv_C]
          have hb_mul : b_i * b_i⁻¹ = 1 := mul_inv_cancel₀ hb_i
          calc C (I * sb) * C p₀ * (pderiv i Q₂ + Q₂ * C b_i)
              = C (I * sb * p₀) * (pderiv i Q₂ * C (b_i * b_i⁻¹) + Q₂ * C b_i) := by
                  rw [hb_mul, map_one, mul_one, ← C_mul]
            _ = C (I * sb * p₀ * b_i) * (pderiv i Q₂ * C b_i⁻¹ + Q₂) := by
                  simp only [map_mul]; ring
        have hpQ₁_lt : (pderiv i Q₁ * C a_i⁻¹).totalDegree < Q₁.totalDegree ∨
            pderiv i Q₁ * C a_i⁻¹ = 0 := by
          by_cases hpdQ₁ : pderiv i Q₁ = 0
          · exact Or.inr (by simp [hpdQ₁])
          · left
            rw [mul_comm]
            exact (totalDegree_C_mul_le' _ _).trans_lt (totalDegree_pderiv_lt i Q₁ hpdQ₁)
        have hpQ₂_lt : (pderiv i Q₂ * C b_i⁻¹).totalDegree < Q₂.totalDegree ∨
            pderiv i Q₂ * C b_i⁻¹ = 0 := by
          by_cases hpdQ₂ : pderiv i Q₂ = 0
          · exact Or.inr (by simp [hpdQ₂])
          · left
            rw [mul_comm]
            exact (totalDegree_C_mul_le' _ _).trans_lt (totalDegree_pderiv_lt i Q₂ hpdQ₂)
        have hcoeff1_eq : sa * exp (∑ j, α j * c j) = I * sb * p₀ * a_i :=
          degree_match_const_of_mul_shiftAlgEquiv_eq_add hQ₁_ne hpQ₁_lt hpoly1'
        have hcoeff2_eq : -sa * exp (∑ j, β j * c j) = I * sb * p₀ * b_i :=
          degree_match_const_of_mul_shiftAlgEquiv_eq_add hQ₂_ne hpQ₂_lt hpoly2'
        have hexp_ratio : exp (∑ j, (α j - β j) * c j) = -a_i / b_i := by
          have hsum_sub : ∑ j, (α j - β j) * c j = (∑ j, α j * c j) - ∑ j, β j * c j := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum_sub, exp_sub]
          have hexpβ : exp (∑ j, β j * c j) ≠ 0 := exp_ne_zero _
          apply mul_right_cancel₀ hexpβ
          calc exp (∑ j, α j * c j) / exp (∑ j, β j * c j) * exp (∑ j, β j * c j)
              = exp (∑ j, α j * c j) := div_mul_cancel₀ _ hexpβ
            _ = (sa * exp (∑ j, α j * c j)) / sa := by field_simp [hsa_ne]
            _ = (I * sb * p₀ * a_i) / sa := by rw [hcoeff1_eq]
            _ = (-a_i / b_i) * ((-sa * exp (∑ j, β j * c j)) / (-sa)) := by
                  rw [hcoeff2_eq]
                  field_simp [hsa_ne, hb_i]
            _ = (-a_i / b_i) * exp (∑ j, β j * c j) := by
                  congr 1; field_simp [hsa_ne]
        have hshift2_eq : shiftAlgEquiv c h₂ - h₂ = C (∑ j, β j * c j) := by
          calc shiftAlgEquiv c h₂ - h₂ = d₂ - d₃ := by simp only [d₂, d₃]; ring
            _ = C (∑ j, β j * c j) := hd₂₃_val
        refine ⟨p₀, a_i, b_i, α, β, Q₁, Q₂, h₁, h₂, hp₀, rfl, ha_i, hb_i, ha_i_eq, hb_i_eq,
          hd₁_val, hshift2_eq, hexp_ratio, hh₁h₂.symm, hQ₁_ne, hQ₂_ne, hQ₁Q₂, ?_, ?_, hf_rep⟩
        · intro z
          have hz := congrArg (eval z) hpoly1
          rw [ha_i_eq] at hz
          have hshift_h1 : eval (z + c) h₁ - eval z h₁ = ∑ j, α j * c j := by
            have h1 := congrArg (eval z) hd₁_val
            simpa [d₁, eval_shiftAlgEquiv, eval_C] using h1
          rw [hshift_h1]
          simp only [map_mul, eval_shiftAlgEquiv, eval_C] at hz
          linear_combination hz
        · intro z
          have hz := congrArg (eval z) hpoly2
          rw [hb_i_eq] at hz
          have hshift_h2 : eval (z + c) h₂ - eval z h₂ = ∑ j, β j * c j := by
            have h1 := congrArg (eval z) hd₂₃_val
            have hd₂₃ : d₂ - d₃ = shiftAlgEquiv c h₂ - h₂ := by simp only [d₂, d₃]; ring
            rw [hd₂₃] at h1
            simpa [eval_shiftAlgEquiv, eval_C] using h1
          rw [hshift_h2]
          simp only [map_mul, eval_shiftAlgEquiv, eval_C] at hz
          linear_combination hz
    · -- Sub-case B2 (`d₂ = C ξ₂` and `d₁ - d₃ = C ξ₁`): impossible since `d₃` is non-constant.
      exfalso
      have hshift_sum : (h₂ - h₁) + shiftAlgEquiv c (h₂ - h₁) = C (ξ₂ - ξ₁) := by
        have h1 : (h₂ - h₁) + shiftAlgEquiv c (h₂ - h₁) = d₂ - (d₁ - d₃) := by
          simp only [d₁, d₂, d₃, map_sub]
          ring
        rw [h1, hξ₂, hξ₁, map_sub]
      obtain ⟨η, hη⟩ := eq_C_of_add_shiftAlgEquiv_eq_C hshift_sum
      exact hd₃_const ⟨η, hη⟩

/-- **Theorem 3.2 (`main.tex:433-449`, Ahamed–Mandal 2023).**
Let `c ∈ ℂⁿ \ {0}`, `i : Fin n`, `a * b ≠ 0`, and `P, Q, g ∈ ℂ[z₁, ..., zₙ]` with `P ≠ 0` and
`Q ≠ 0`. If `f : (Fin n → ℂ) → ℂ` is a non-degenerate (`∂_{z_i} f ≢ 0`) finite-order
transcendental entire solution of `SatisfiesEq32 n i a b c P Q g f`, then either:
1. `P` reduces to a nonzero constant `p₀` (`P = C p₀`), `h₁` and `h₂` are linear in `z_i` with
   `c`-shift-invariant remainders (`pderiv i h₁ = C a_i`, `pderiv i h₂ = C b_i` with
   `a_i, b_i ≠ 0`), `exp (∑ j, (α_j - β_j) c_j) = -a_i / b_i`, `g = h₁ + h₂`, `Q₁ * Q₂ = Q`, and
   `f(z) = (Q₁(z - c) exp(h₁(z - c)) + Q₂(z - c) exp(h₂(z - c))) / (2 * sa)` (`sa² = a`), or in
   dimension `n ≥ 2`, `h₁, h₂` are independent of `z_i`
   (`pderiv i h₁ = pderiv i h₂ = 0`, with `pderiv i Q₁ ≠ 0` and `pderiv i Q₂ ≠ 0`) and satisfy
   `sa * Q₁(z + c) * exp(L₁(c)) = I * sb * P(z + c) * ∂_{z_i} Q₁(z)` and
   `-sa * Q₂(z + c) * exp(L₂(c)) = I * sb * P(z + c) * ∂_{z_i} Q₂(z)`; or
2. `f(z) = γpoly(z - c) * exp(L₁(z - c) + H(z - c))` and `g = 2 • (linForm ξ + H) + C r₅` for a
   nonzero polynomial `γpoly` and a `c`-shift-invariant polynomial `H` satisfying
   `a * γpoly(z)² + b * P(z)² * exp(-2 * L₁(c)) *`
   `((∂_{z_i} γpoly + (ξ_i + ∂_{z_i} H) γpoly)(z - c))² = exp(r₅) * Q(z)`. -/
theorem theorem32 {n : ℕ} {i : Fin n} {a b : ℂ} {c : Fin n → ℂ} (hc : c ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0)
    {P Q g : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    {f : (Fin n → ℂ) → ℂ} (htrans : IsTranscendentalMvEntire f) (hfin : IsFiniteMvOrder f)
    (hpd : ∃ z : Fin n → ℂ, TauCeti.partialDeriv i f z ≠ 0)
    (heq : SatisfiesEq32 n i a b c P Q g f) :
    ∃ sa sb : ℂ, sa ^ 2 = a ∧ sb ^ 2 = b ∧
      ((∃ (p₀ a_i b_i : ℂ) (α β : Fin n → ℂ) (Q₁ Q₂ h₁ h₂ : MvPolynomial (Fin n) ℂ),
        p₀ ≠ 0 ∧ P = C p₀ ∧
        a_i ≠ 0 ∧ b_i ≠ 0 ∧
        pderiv i h₁ = C a_i ∧ pderiv i h₂ = C b_i ∧
        (shiftAlgEquiv c h₁ - h₁ = C (∑ j, α j * c j)) ∧
        (shiftAlgEquiv c h₂ - h₂ = C (∑ j, β j * c j)) ∧
        exp (∑ j, (α j - β j) * c j) = -a_i / b_i ∧
        g = h₁ + h₂ ∧ Q₁ ≠ 0 ∧ Q₂ ≠ 0 ∧ Q₁ * Q₂ = Q ∧
        (∀ z : Fin n → ℂ,
          sa * eval (z + c) Q₁ * exp (eval (z + c) h₁ - eval z h₁) =
            I * sb * p₀ * eval z (pderiv i Q₁ + Q₁ * C a_i)) ∧
        (∀ z : Fin n → ℂ,
          -sa * eval (z + c) Q₂ * exp (eval (z + c) h₂ - eval z h₂) =
            I * sb * p₀ * eval z (pderiv i Q₂ + Q₂ * C b_i)) ∧
        (∀ z : Fin n → ℂ,
          f z = (eval (z - c) Q₁ * exp (eval (z - c) h₁) +
            eval (z - c) Q₂ * exp (eval (z - c) h₂)) / (2 * sa))) ∨
      (∃ (α β : Fin n → ℂ) (Q₁ Q₂ h₁ h₂ : MvPolynomial (Fin n) ℂ),
        pderiv i h₁ = 0 ∧ pderiv i h₂ = 0 ∧
        pderiv i Q₁ ≠ 0 ∧ pderiv i Q₂ ≠ 0 ∧
        (shiftAlgEquiv c h₁ - h₁ = C (∑ j, α j * c j)) ∧
        (shiftAlgEquiv c h₂ - h₂ = C (∑ j, β j * c j)) ∧
        g = h₁ + h₂ ∧ Q₁ ≠ 0 ∧ Q₂ ≠ 0 ∧ Q₁ * Q₂ = Q ∧
        (∀ z : Fin n → ℂ,
          sa * eval (z + c) Q₁ * exp (eval (z + c) h₁ - eval z h₁) =
            I * sb * eval (z + c) P * eval z (pderiv i Q₁)) ∧
        (∀ z : Fin n → ℂ,
          -sa * eval (z + c) Q₂ * exp (eval (z + c) h₂ - eval z h₂) =
            I * sb * eval (z + c) P * eval z (pderiv i Q₂)) ∧
        (∀ z : Fin n → ℂ,
          f z = (eval (z - c) Q₁ * exp (eval (z - c) h₁) +
            eval (z - c) Q₂ * exp (eval (z - c) h₂)) / (2 * sa))) ∨
      (∃ (γpoly H : MvPolynomial (Fin n) ℂ) (ξ : Fin n → ℂ) (r₅ : ℂ),
        γpoly ≠ 0 ∧ H.IsShiftInvariant c ∧ eval 0 H = 0 ∧
        g = (2 : ℂ) • (linForm ξ + H) + C r₅ ∧
        (∀ z : Fin n → ℂ, f z = eval (z - c) γpoly * exp (eval (z - c) (linForm ξ + H))) ∧
        (∀ z : Fin n → ℂ,
          a * (eval z γpoly) ^ 2 +
            b * (eval z P) ^ 2 * exp (-2 * ∑ j, ξ j * c j) *
              (eval (z - c) (pderiv i γpoly + γpoly * (C (ξ i) + pderiv i H))) ^ 2 =
          exp r₅ * eval z Q))) := by
  obtain ⟨sa, sb, hsa, hsb, hcase⟩ :=
    theorem32_classification hc ha hb hP hQ htrans hfin heq
  refine ⟨sa, sb, hsa, hsb, ?_⟩
  rcases hcase with h1 | h1b | ⟨_, h2⟩ | ⟨hpd0, _⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1b)
  · exact Or.inr (Or.inr h2)
  · obtain ⟨z₀, hz₀⟩ := hpd
    exact False.elim (hz₀ (hpd0 z₀))

private lemma eq_C_of_pderiv_zero_fin_one {P : MvPolynomial (Fin 1) ℂ} (h : pderiv 0 P = 0) :
    ∃ c₀ : ℂ, P = C c₀ := by
  refine ⟨P.coeff 0, MvPolynomial.ext_iff.mpr fun d ↦ ?_⟩
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hd_pos : d 0 ≠ 0 := fun h0 ↦ hd0 (Finsupp.ext fun j ↦ by fin_cases j; exact h0)
    have hcoeff := congrArg (fun q : MvPolynomial (Fin 1) ℂ ↦ q.coeff (d - Finsupp.single 0 1)) h
    rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hcoeff
    have hsub_add : d - Finsupp.single 0 1 + Finsupp.single 0 1 = d :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hd_pos))
    rw [hsub_add] at hcoeff
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hcoeff
    have hcast : ((d 0 - 1 : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d 0 - 1)
    rw [coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hd0)]
    exact (mul_eq_zero.mp hcoeff).resolve_right hcast

/-- Univariate (`n = 1`) specialization of Theorem 3.2: for a transcendental
entire function `f` on `ℂ¹`, `∂_{z_0} f ≢ 0` holds automatically, `H = 0` in Case (ii), and in
Case (i) `P` reduces to a nonzero constant `p₀` with `h₁(z) = a₀ z + r₁` and `h₂(z) = b₀ z + r₂`. -/
theorem theorem32_one_var {a b : ℂ} {c : Fin 1 → ℂ} (hc : c ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0)
    {P Q g : MvPolynomial (Fin 1) ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    {f : (Fin 1 → ℂ) → ℂ} (htrans : IsTranscendentalMvEntire f) (hfin : IsFiniteMvOrder f)
    (heq : SatisfiesEq32 1 0 a b c P Q g f) :
    ∃ sa sb : ℂ, sa ^ 2 = a ∧ sb ^ 2 = b ∧
      ((∃ (p₀ a₀ b₀ r₁ r₂ : ℂ) (Q₁ Q₂ : MvPolynomial (Fin 1) ℂ),
        p₀ ≠ 0 ∧ P = C p₀ ∧
        a₀ ≠ 0 ∧ b₀ ≠ 0 ∧
        exp ((a₀ - b₀) * c 0) = -a₀ / b₀ ∧
        g = C (a₀ + b₀) * X 0 + C (r₁ + r₂) ∧
        Q₁ ≠ 0 ∧ Q₂ ≠ 0 ∧ Q₁ * Q₂ = Q ∧
        (∀ z : Fin 1 → ℂ,
          sa * eval (z + c) Q₁ * exp (a₀ * c 0) =
            I * sb * p₀ * eval z (pderiv 0 Q₁ + Q₁ * C a₀)) ∧
        (∀ z : Fin 1 → ℂ,
          -sa * eval (z + c) Q₂ * exp (b₀ * c 0) =
            I * sb * p₀ * eval z (pderiv 0 Q₂ + Q₂ * C b₀)) ∧
        ∀ z : Fin 1 → ℂ,
          f z = (eval (z - c) Q₁ * exp (a₀ * (z 0 - c 0) + r₁) +
            eval (z - c) Q₂ * exp (b₀ * (z 0 - c 0) + r₂)) / (2 * sa)) ∨
      (∃ (γpoly : MvPolynomial (Fin 1) ℂ) (ξ r₅ : ℂ),
        γpoly ≠ 0 ∧
        g = C (2 * ξ) * X 0 + C r₅ ∧
        (∀ z : Fin 1 → ℂ, f z = eval (z - c) γpoly * exp (ξ * (z 0 - c 0))) ∧
        (∀ z : Fin 1 → ℂ,
          a * (eval z γpoly) ^ 2 +
            b * (eval z P) ^ 2 * exp (-2 * ξ * c 0) *
              (eval (z - c) (pderiv 0 γpoly + γpoly * C ξ)) ^ 2 =
          exp r₅ * eval z Q))) := by
  obtain ⟨hf_diff, hf_nonpoly⟩ := isTranscendentalMvEntire_def.mp htrans
  have hpd : ∃ z : Fin 1 → ℂ, TauCeti.partialDeriv 0 f z ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hf_const : f = Function.const _ (f 0) := by
      ext z
      refine is_const_of_fderiv_eq_zero hf_diff (fun w ↦ ?_) z 0
      ext v
      have hv : v = v 0 • Pi.single 0 1 := by
        ext j; fin_cases j; simp
      rw [hv, map_smul]
      have h0 := hnone w
      simp only [TauCeti.partialDeriv_apply, smul_eq_mul] at h0 ⊢
      rw [h0, mul_zero]
      rfl
    exact hf_nonpoly (C (f 0)) (funext fun z ↦ by rw [hf_const]; simp)
  obtain ⟨sa, sb, hsa, hsb, hcase⟩ := theorem32 hc ha hb hP hQ htrans hfin hpd heq
  refine ⟨sa, sb, hsa, hsb, ?_⟩
  rcases hcase with
      ⟨p₀, a_i, b_i, α, β, Q₁, Q₂, h₁, h₂, hp₀, hP_eq, ha_i, hb_i,
        hdh₁, hdh₂, hd₁_val, hd₂_val, hexp_ab, hg_eq, hQ₁_ne, hQ₂_ne, hQ₁Q₂, hode1, hode2, hf_rep⟩ |
      ⟨_, _, Q₁, Q₂, h₁, h₂, hdh₁, hdh₂, _, _, _, _, _, _, _, _, _, _, hf_rep⟩ |
      ⟨γpoly, H, ξ, r₅, hγ_ne, hH_inv, hH_zero, hg_eq, hf_form, hgamma_eq⟩
  · left
    have hh₁_form : ∃ r₁ : ℂ, h₁ = C a_i * X 0 + C r₁ := by
      have hsub : pderiv 0 (h₁ - C a_i * X 0) = 0 := by
        simp [map_sub, hdh₁]
      obtain ⟨r₁, hr₁⟩ := eq_C_of_pderiv_zero_fin_one hsub
      exact ⟨r₁, eq_add_of_sub_eq' hr₁⟩
    have hh₂_form : ∃ r₂ : ℂ, h₂ = C b_i * X 0 + C r₂ := by
      have hsub : pderiv 0 (h₂ - C b_i * X 0) = 0 := by
        simp [map_sub, hdh₂]
      obtain ⟨r₂, hr₂⟩ := eq_C_of_pderiv_zero_fin_one hsub
      exact ⟨r₂, eq_add_of_sub_eq' hr₂⟩
    obtain ⟨r₁, hr₁⟩ := hh₁_form
    obtain ⟨r₂, hr₂⟩ := hh₂_form
    have hshift1 : ∀ z, eval (z + c) h₁ - eval z h₁ = a_i * c 0 := fun z ↦ by
      rw [hr₁]; simp [map_add, map_mul, eval_C, eval_X]; ring
    have hshift2 : ∀ z, eval (z + c) h₂ - eval z h₂ = b_i * c 0 := fun z ↦ by
      rw [hr₂]; simp [map_add, map_mul, eval_C, eval_X]; ring
    have hα_eq : ∑ j, α j * c j = a_i * c 0 := by
      have hz := congrArg (eval 0) hd₁_val
      simp only [map_sub, eval_shiftAlgEquiv, eval_C] at hz
      rw [hshift1 0] at hz
      exact hz.symm
    have hβ_eq : ∑ j, β j * c j = b_i * c 0 := by
      have hz := congrArg (eval 0) hd₂_val
      simp only [map_sub, eval_shiftAlgEquiv, eval_C] at hz
      rw [hshift2 0] at hz
      exact hz.symm
    have hexp_ab' : exp ((a_i - b_i) * c 0) = -a_i / b_i := by
      have hsum : ∑ j, (α j - β j) * c j = (a_i - b_i) * c 0 := by
        simp only [Fin.sum_univ_one] at hα_eq hβ_eq ⊢
        linear_combination hα_eq - hβ_eq
      rwa [hsum] at hexp_ab
    refine ⟨p₀, a_i, b_i, r₁, r₂, Q₁, Q₂, hp₀, hP_eq, ha_i, hb_i, hexp_ab', ?_,
      hQ₁_ne, hQ₂_ne, hQ₁Q₂, ?_, ?_, ?_⟩
    · rw [hg_eq, hr₁, hr₂]
      simp only [map_add]
      ring
    · intro z; have hz := hode1 z; rwa [hshift1 z] at hz
    · intro z; have hz := hode2 z; rwa [hshift2 z] at hz
    · intro z
      rw [hf_rep z, hr₁, hr₂]
      simp [map_add, map_mul, eval_C, eval_X]
  · exfalso
    obtain ⟨r₁, hr₁⟩ := eq_C_of_pderiv_zero_fin_one hdh₁
    obtain ⟨r₂, hr₂⟩ := eq_C_of_pderiv_zero_fin_one hdh₂
    apply hf_nonpoly (C ((2 * sa)⁻¹ * exp r₁) * shiftAlgEquiv (-c) Q₁ +
      C ((2 * sa)⁻¹ * exp r₂) * shiftAlgEquiv (-c) Q₂)
    ext z
    rw [hf_rep z, hr₁, hr₂, eval_C, eval_C]
    simp only [map_add, map_mul, eval_C, eval_shiftAlgEquiv, ← sub_eq_add_neg, div_eq_inv_mul]
    ring
  · right
    have hH_const : H = 0 := by
      obtain ⟨cH, rfl⟩ := isShiftInvariant_fin_one_eq_C hc hH_inv
      have h0 : cH = 0 := by simpa using hH_zero
      simp [h0]
    refine ⟨γpoly, ξ 0, r₅, hγ_ne, ?_, ?_, ?_⟩
    · rw [hg_eq, hH_const, add_zero]
      simp only [Algebra.smul_def, algebraMap_eq, linForm_def, Fin.sum_univ_one, map_mul, map_ofNat]
      ring
    · intro z
      rw [hf_form z, hH_const, add_zero]
      simp [linForm_def]
    · intro z
      have hz := hgamma_eq z
      rw [hH_const, map_zero, add_zero] at hz
      have harg : -2 * ∑ j : Fin 1, ξ j * c j = -2 * ξ 0 * c 0 := by
        simp only [Fin.sum_univ_one]; ring
      rw [harg] at hz
      exact hz

end Papers.arxiv_2307_05549
