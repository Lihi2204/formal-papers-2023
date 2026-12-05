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
public import TauCeti.Analysis.Complex.PartialDeriv

import PaperLib.Analysis.SeveralComplexVariables.FiniteOrder.Borel
import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Complex.Sqrt

/-!
# Examples 3.3 and 3.4 for Bivariate Quadratic Trinomial PDD Systems

This module formalizes Examples 3.3 and 3.4 of `arXiv:2311.00011` (`main.tex`, Section 3) for the
bivariate quadratic trinomial partial differential-difference system `\eqref{e2.3}`:

* `Papers.arxiv_2311_00011.example_trinomial_pdd_case1`:
  explicit single-exponential solution family (Example 3.3, $k = 1$, Branch (i)).
* `Papers.arxiv_2311_00011.example_trinomial_pdd_case2`:
  explicit two-exponential solution family (Example 3.4, $k = 1$, $w = 2$, Branch (ii)).
-/

@[expose] public section

namespace Papers.arxiv_2311_00011

private lemma sqrt_two_ne_zero : Complex.sqrt 2 ≠ 0 := by
  intro h0
  have hsq := Complex.sq_sqrt 2
  rw [h0, zero_pow two_ne_zero] at hsq
  norm_num at hsq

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

private lemma mvPoly_ne_C_of_eval_ne {n : ℕ} (P : MvPolynomial (Fin n) ℂ)
    (z₀ z₁ : Fin n → ℂ) (hne : MvPolynomial.eval z₀ P ≠ MvPolynomial.eval z₁ P) (a : ℂ) :
    P ≠ MvPolynomial.C a := by
  intro heq
  apply hne
  have h0 := congrArg (MvPolynomial.eval z₀) heq
  have h1 := congrArg (MvPolynomial.eval z₁) heq
  simp only [MvPolynomial.eval_C] at h0 h1
  rw [h0, h1]

private lemma sqrt_neg_one : Complex.sqrt (-1 : ℂ) = Complex.I := by
  have hsq : Complex.sqrt (-1 : ℂ) ^ 2 = Complex.I ^ 2 := by rw [Complex.sq_sqrt, Complex.I_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact hpos
  · exfalso
    have him : 0 ≤ (Complex.sqrt (-1 : ℂ)).im := Complex.sqrt_im_nonneg (by norm_num)
    rw [hneg] at him; norm_num at him

private lemma sqrt_two_mul (z : ℂ) : Complex.sqrt (2 * z) = Complex.sqrt 2 * Complex.sqrt z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hsq : Complex.sqrt (2 * z) ^ 2 = (Complex.sqrt 2 * Complex.sqrt z) ^ 2 := by
      rw [Complex.sq_sqrt, mul_pow, Complex.sq_sqrt, Complex.sq_sqrt]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exact hpos
    · exfalso
      have hs2_re : 0 < (Complex.sqrt 2).re :=
        (Complex.sqrt_re_pos_iff 2).mpr (Or.inl (by norm_num))
      have hs2_im : (Complex.sqrt 2).im = 0 := by
        have him2 := congrArg Complex.im (Complex.sq_sqrt 2)
        simp only [sq, Complex.mul_im, Complex.im_ofNat] at him2
        nlinarith
      have hre_nonneg : 0 ≤ (Complex.sqrt (2 * z)).re := Complex.sqrt_re_nonneg _
      rcases lt_or_eq_of_le (Complex.sqrt_re_nonneg z) with hz_pos | hz_zero
      · have hre_eq := congrArg Complex.re hneg
        simp only [Complex.neg_re, Complex.mul_re, hs2_im, zero_mul, sub_zero] at hre_eq
        nlinarith
      · have him_eq := congrArg Complex.im hneg
        simp only [Complex.neg_im, Complex.mul_im, hs2_im, zero_mul, add_zero] at him_eq
        have hsqz := Complex.sq_sqrt z
        have hsqz_im := congrArg Complex.im hsqz
        simp only [sq, Complex.mul_im, ← hz_zero, zero_mul] at hsqz_im
        have hz_im_ne : (Complex.sqrt z).im ≠ 0 := by
          intro h0; apply hz; rw [Complex.ext_iff] at hsqz ⊢
          simp only [sq, Complex.mul_re, Complex.mul_im, ← hz_zero, h0, zero_mul, sub_zero,
            add_zero] at hsqz
          exact ⟨hsqz.1.symm, hsqz.2.symm⟩
        have hz_im_nonneg : 0 ≤ (Complex.sqrt z).im :=
          Complex.sqrt_im_nonneg (by linarith)
        have h2z_im_nonneg : 0 ≤ (Complex.sqrt (2 * z)).im :=
          Complex.sqrt_im_nonneg (by
            simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
            linarith)
        have hz_im_pos : 0 < (Complex.sqrt z).im := lt_of_le_of_ne hz_im_nonneg (Ne.symm hz_im_ne)
        nlinarith

private lemma differentiable_cexp_linear_finTwo (a b d : ℂ) :
    Differentiable ℂ (fun u : Fin 2 → ℂ ↦ Complex.exp (a * u 0 + b * u 1 + d)) := by
  let P : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C d
  have h : (fun u : Fin 2 → ℂ ↦ Complex.exp (a * u 0 + b * u 1 + d)) =
      fun u ↦ Complex.exp (MvPolynomial.eval u P) := funext fun u ↦ by simp [P]
  rw [h]
  exact (MvPolynomial.differentiable_eval P).cexp

private lemma iterate_partialDeriv_cexp_linear_finTwo (a b d : ℂ) (k : ℕ) (z : Fin 2 → ℂ) :
    (TauCeti.partialDeriv 0)^[k] (fun u : Fin 2 → ℂ ↦ Complex.exp (a * u 0 + b * u 1 + d)) z =
      a ^ k * Complex.exp (a * z 0 + b * z 1 + d) := by
  have h1 := iterate_partialDeriv_cexp_affine_finTwo a b d 0 k z
  have hfn : (fun u : Fin 2 → ℂ ↦
      Complex.exp (a * u 0 + b * u 1 + (0 : Polynomial ℂ).eval (u 1) + d)) =
      fun u ↦ Complex.exp (a * u 0 + b * u 1 + d) := funext fun u ↦ by simp
  rw [hfn, Polynomial.eval_zero, add_zero] at h1
  exact h1

/-- **Explicit one-exponential solution of the first-order quadratic trinomial PDD system**
(`arXiv:2311.00011`, Example 3.3): for $w^2 \neq 0, 1$, $e^{(c_0 + c_1)/2} = 1/2$, and
$e^{(d_1 - d_2)/2} = -1$, the pair
$f(z) = -\frac{2}{\sqrt{2(1+w)}} e^{(z_0 + z_1 + d_2)/2}$,
$g(z) = \frac{2}{\sqrt{2(1+w)}} e^{(z_0 + z_1 + d_1)/2}$
is transcendental entire of finite order and solves the first-order system with
$g_1(z) = z_0 + z_1 + d_1$ and $g_2(z) = z_0 + z_1 + d_2$. -/
theorem example_trinomial_pdd_case1 (c : Fin 2 → ℂ) {w : ℂ} (hw : w ^ 2 ≠ 0 ∧ w ^ 2 ≠ 1)
    (d₁ d₂ : ℂ) (hc : Complex.exp ((c 0 + c 1) / 2) = 1 / 2)
    (hd : Complex.exp ((d₁ - d₂) / 2) = -1) :
    let g₁ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C d₁
    let g₂ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C d₂
    let f : (Fin 2 → ℂ) → ℂ := fun z ↦
      -(2 / Complex.sqrt (2 * (1 + w))) * Complex.exp ((z 0 + z 1 + d₂) / 2)
    let g : (Fin 2 → ℂ) → ℂ := fun z ↦
      (2 / Complex.sqrt (2 * (1 + w))) * Complex.exp ((z 0 + z 1 + d₁) / 2)
    Complex.IsTranscendentalEntireOn f ∧
      Complex.IsTranscendentalEntireOn g ∧
      Complex.IsFiniteOrderOn f ∧
      Complex.IsFiniteOrderOn g ∧
      (∀ z : Fin 2 → ℂ,
        ((TauCeti.partialDeriv 0)^[1] f z) ^ 2 +
          2 * w * ((TauCeti.partialDeriv 0)^[1] f z) * g (z + c) + g (z + c) ^ 2 =
          Complex.exp (MvPolynomial.eval z g₁)) ∧
      (∀ z : Fin 2 → ℂ,
        ((TauCeti.partialDeriv 0)^[1] g z) ^ 2 +
          2 * w * ((TauCeti.partialDeriv 0)^[1] g z) * f (z + c) + f (z + c) ^ 2 =
          Complex.exp (MvPolynomial.eval z g₂)) := by
  intro g₁ g₂ f g
  have hw1 : w ^ 2 ≠ 1 := hw.2
  have h1pw : (1 : ℂ) + w ≠ 0 := fun h0 ↦ hw1 (by linear_combination -(1 - w) * h0)
  have hsq1w : Complex.sqrt (1 + w) ≠ 0 := fun h0 ↦ h1pw (by
    have hsq := Complex.sq_sqrt (1 + w); rw [h0, zero_pow two_ne_zero] at hsq; exact hsq.symm)
  have hsq21w : Complex.sqrt (2 * (1 + w)) ≠ 0 := by
    rw [sqrt_two_mul]; exact mul_ne_zero sqrt_two_ne_zero hsq1w
  have hcoeff_ne : 2 / Complex.sqrt (2 * (1 + w)) ≠ 0 := div_ne_zero two_ne_zero hsq21w
  set P₂ : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C d₂)
  set P₁ : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C d₁)
  have hP₂_nc : ∀ a : ℂ, P₂ ≠ MvPolynomial.C a :=
    mvPoly_ne_C_of_eval_ne P₂ 0 ![2, 0] (by simp [P₂])
  have hP₁_nc : ∀ a : ℂ, P₁ ≠ MvPolynomial.C a :=
    mvPoly_ne_C_of_eval_ne P₁ 0 ![2, 0] (by simp [P₁])
  have hf_eq : f = fun z : Fin 2 → ℂ ↦
      -(2 / Complex.sqrt (2 * (1 + w))) * Complex.exp (MvPolynomial.eval z P₂) := funext fun z ↦ by
    simp only [f, P₂, map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X]; congr 2; ring
  have hg_eq : g = fun z : Fin 2 → ℂ ↦
      (2 / Complex.sqrt (2 * (1 + w))) * Complex.exp (MvPolynomial.eval z P₁) := funext fun z ↦ by
    simp only [g, P₁, map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X]; congr 2; ring
  have hpd_half : ∀ (s d : ℂ) (z : Fin 2 → ℂ),
      (TauCeti.partialDeriv 0)^[1] (fun u : Fin 2 → ℂ ↦ s * Complex.exp ((u 0 + u 1 + d) / 2)) z =
        (s / 2) * Complex.exp ((z 0 + z 1 + d) / 2) := by
    intro s d z
    have hfn : (fun u : Fin 2 → ℂ ↦ s * Complex.exp ((u 0 + u 1 + d) / 2)) =
        fun u ↦ s * Complex.exp ((1 / 2 : ℂ) * u 0 + (1 / 2 : ℂ) * u 1 + d / 2) :=
      funext fun u ↦ by congr 2; ring
    rw [hfn, TauCeti.iterate_partialDeriv_const_mul]
    dsimp only
    rw [iterate_partialDeriv_cexp_linear_finTwo (1 / 2) (1 / 2) (d / 2) 1 z]
    have hexp_eq : (1 / 2 : ℂ) * z 0 + (1 / 2 : ℂ) * z 1 + d / 2 = (z 0 + z 1 + d) / 2 := by ring
    rw [hexp_eq]; ring
  have hdf : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[1] f z =
      -(1 / Complex.sqrt (2 * (1 + w))) * Complex.exp ((z 0 + z 1 + d₂) / 2) := fun z ↦ by
    rw [show f = _ from rfl, hpd_half]; ring
  have hdg : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[1] g z =
      (1 / Complex.sqrt (2 * (1 + w))) * Complex.exp ((z 0 + z 1 + d₁) / 2) := fun z ↦ by
    rw [show g = _ from rfl, hpd_half]; ring
  have hexp_shift_d : ∀ z : Fin 2 → ℂ,
      Complex.exp ((z 0 + z 1 + d₁) / 2) = -Complex.exp ((z 0 + z 1 + d₂) / 2) := fun z ↦ by
    have hsplit : (z 0 + z 1 + d₁) / 2 = (z 0 + z 1 + d₂) / 2 + (d₁ - d₂) / 2 := by ring
    rw [hsplit, Complex.exp_add, hd]; ring
  have hexp_full_d : ∀ z : Fin 2 → ℂ,
      Complex.exp (z 0 + z 1 + d₁) = Complex.exp (z 0 + z 1 + d₂) := fun z ↦ by
    have hsq' := congrArg (· ^ 2) (hexp_shift_d z)
    rw [sq, sq, ← Complex.exp_add, neg_mul_neg, ← Complex.exp_add] at hsq'
    have e1 : (z 0 + z 1 + d₁) / 2 + (z 0 + z 1 + d₁) / 2 = z 0 + z 1 + d₁ := by ring
    have e2 : (z 0 + z 1 + d₂) / 2 + (z 0 + z 1 + d₂) / 2 = z 0 + z 1 + d₂ := by ring
    rw [e1, e2] at hsq'; exact hsq'
  have hquad : ∀ s u : ℂ,
      ((s / Complex.sqrt (2 * (1 + w))) * u) ^ 2 +
        2 * w * ((s / Complex.sqrt (2 * (1 + w))) * u) * ((s / Complex.sqrt (2 * (1 + w))) * u) +
        ((s / Complex.sqrt (2 * (1 + w))) * u) ^ 2 = s ^ 2 * u ^ 2 := by
    intro s u
    have hsq : Complex.sqrt (2 * (1 + w)) ^ 2 = 2 * (1 + w) := Complex.sq_sqrt _
    calc ((s / Complex.sqrt (2 * (1 + w))) * u) ^ 2 +
          2 * w * ((s / Complex.sqrt (2 * (1 + w))) * u) * ((s / Complex.sqrt (2 * (1 + w))) * u) +
          ((s / Complex.sqrt (2 * (1 + w))) * u) ^ 2
        = ((2 * (1 + w)) / Complex.sqrt (2 * (1 + w)) ^ 2) * (s ^ 2 * u ^ 2) := by ring
      _ = s ^ 2 * u ^ 2 := by rw [hsq, div_self (mul_ne_zero two_ne_zero h1pw), one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf_eq]
    exact MvPolynomial.isTranscendentalEntireOn_const_mul_cexp (neg_ne_zero.mpr hcoeff_ne) hP₂_nc
  · rw [hg_eq]
    exact MvPolynomial.isTranscendentalEntireOn_const_mul_cexp hcoeff_ne hP₁_nc
  · rw [hf_eq]; exact (Complex.cexp_mvPolynomial_isFiniteOrderOn P₂).const_mul _
  · rw [hg_eq]; exact (Complex.cexp_mvPolynomial_isFiniteOrderOn P₁).const_mul _
  · intro z
    have hgc : g (z + c) =
        -(1 / Complex.sqrt (2 * (1 + w))) * Complex.exp ((z 0 + z 1 + d₂) / 2) := by
      simp only [g, Pi.add_apply]
      have hsplit : (z 0 + c 0 + (z 1 + c 1) + d₁) / 2 =
          (z 0 + z 1 + d₁) / 2 + (c 0 + c 1) / 2 := by ring
      rw [hsplit, Complex.exp_add, hc, hexp_shift_d z]; ring
    have hq := hquad (-1) (Complex.exp ((z 0 + z 1 + d₂) / 2))
    simp only [neg_div] at hq
    rw [hdf z, hgc, hq, neg_one_sq, one_mul, sq, ← Complex.exp_add]
    have e2 : (z 0 + z 1 + d₂) / 2 + (z 0 + z 1 + d₂) / 2 = z 0 + z 1 + d₂ := by ring
    rw [e2, ← hexp_full_d z]; simp [g₁]
  · intro z
    have hfc : f (z + c) =
        (1 / Complex.sqrt (2 * (1 + w))) * Complex.exp ((z 0 + z 1 + d₁) / 2) := by
      simp only [f, Pi.add_apply]
      have hsplit : (z 0 + c 0 + (z 1 + c 1) + d₂) / 2 =
          (z 0 + z 1 + d₂) / 2 + (c 0 + c 1) / 2 := by ring
      rw [hsplit, Complex.exp_add, hc, hexp_shift_d z]; ring
    rw [hdg z, hfc, hquad 1 (Complex.exp ((z 0 + z 1 + d₁) / 2)), one_pow, one_mul, sq,
      ← Complex.exp_add]
    have e1 : (z 0 + z 1 + d₁) / 2 + (z 0 + z 1 + d₁) / 2 = z 0 + z 1 + d₁ := by ring
    rw [e1, hexp_full_d z]; simp [g₂]

/-- **Explicit two-exponential solution of the first-order quadratic trinomial PDD system**
(`arXiv:2311.00011`, Example 3.4): for $w = 2$, $c = (8\pi i/3, -2\pi i/3)$,
$d_1 - d_2 = 2m\pi i$, and $d_3 - d_4 = 2p\pi i$, the pair
$$f(z) = \frac{1}{6\sqrt{2}}\left[-(3-\sqrt{3}) e^{z_0 + z_1 + d_2} +
  (3+\sqrt{3}) e^{z_0 - 2z_1 + d_4}\right],$$
$$g(z) = \frac{1}{6\sqrt{2}}\left[(3+\sqrt{3}) e^{z_0 + z_1 + d_1} -
  (3-\sqrt{3}) e^{z_0 - 2z_1 + d_3}\right]$$
is transcendental entire of finite order and solves the first-order system with
$g_1(z) = 2z_0 - z_1 + d_1 + d_3$ and $g_2(z) = 2z_0 - z_1 + d_2 + d_4$. -/
theorem example_trinomial_pdd_case2 (d₁ d₂ d₃ d₄ : ℂ) (m p : ℤ)
    (hd₁₂ : d₁ - d₂ = 2 * (m : ℂ) * Real.pi * Complex.I)
    (hd₃₄ : d₃ - d₄ = 2 * (p : ℂ) * Real.pi * Complex.I) :
    let c : Fin 2 → ℂ := ![8 * Real.pi * Complex.I / 3, -2 * Real.pi * Complex.I / 3]
    let g₁ : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.C 2 * MvPolynomial.X 0 - MvPolynomial.X 1 + MvPolynomial.C (d₁ + d₃)
    let g₂ : MvPolynomial (Fin 2) ℂ :=
      MvPolynomial.C 2 * MvPolynomial.X 0 - MvPolynomial.X 1 + MvPolynomial.C (d₂ + d₄)
    let f : (Fin 2 → ℂ) → ℂ := fun z ↦
      (1 / (6 * Complex.sqrt 2)) *
        (-(3 - Complex.sqrt 3) * Complex.exp (z 0 + z 1 + d₂) +
          (3 + Complex.sqrt 3) * Complex.exp (z 0 - 2 * z 1 + d₄))
    let g : (Fin 2 → ℂ) → ℂ := fun z ↦
      (1 / (6 * Complex.sqrt 2)) *
        ((3 + Complex.sqrt 3) * Complex.exp (z 0 + z 1 + d₁) -
          (3 - Complex.sqrt 3) * Complex.exp (z 0 - 2 * z 1 + d₃))
    Complex.IsTranscendentalEntireOn f ∧
      Complex.IsTranscendentalEntireOn g ∧
      Complex.IsFiniteOrderOn f ∧
      Complex.IsFiniteOrderOn g ∧
      (∀ z : Fin 2 → ℂ,
        ((TauCeti.partialDeriv 0)^[1] f z) ^ 2 +
          2 * (2 : ℂ) * ((TauCeti.partialDeriv 0)^[1] f z) * g (z + c) + g (z + c) ^ 2 =
          Complex.exp (MvPolynomial.eval z g₁)) ∧
      (∀ z : Fin 2 → ℂ,
        ((TauCeti.partialDeriv 0)^[1] g z) ^ 2 +
          2 * (2 : ℂ) * ((TauCeti.partialDeriv 0)^[1] g z) * f (z + c) + f (z + c) ^ 2 =
          Complex.exp (MvPolynomial.eval z g₂)) := by
  intro c g₁ g₂ f g
  have hw1 : (2 : ℂ) ^ 2 ≠ 1 := by norm_num
  have hsq3_sq : Complex.sqrt 3 ^ 2 = 3 := Complex.sq_sqrt 3
  have hsq3_mul : Complex.sqrt 3 * Complex.sqrt 3 = 3 := by rw [← sq, hsq3_sq]
  have hsq3_ne : Complex.sqrt 3 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq3_sq; norm_num at hsq3_sq
  have h12 : (1 : ℂ) + 2 = 3 := by norm_num
  have h1m2 : (1 : ℂ) - 2 = -1 := by norm_num
  have hA1 : trinomialA1 2 = -(3 - Complex.sqrt 3) / 6 := by
    rw [trinomialA1_def, h12, h1m2, sqrt_neg_one]; field_simp [hsq3_ne, Complex.I_ne_zero]
    rw [Complex.I_sq]; linear_combination 2 * hsq3_mul
  have hA2 : trinomialA2 2 = (3 + Complex.sqrt 3) / 6 := by
    rw [trinomialA2_def, h12, h1m2, sqrt_neg_one]; field_simp [hsq3_ne, Complex.I_ne_zero]
    rw [Complex.I_sq]; linear_combination 2 * hsq3_mul
  have hA1_ne : trinomialA1 2 ≠ 0 := trinomialA1_ne_zero hw1
  have hA2_ne : trinomialA2 2 ≠ 0 := trinomialA2_ne_zero hw1
  set Q₁ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C d₂
  set Q₂ : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.X 0 - MvPolynomial.C 2 * MvPolynomial.X 1 + MvPolynomial.C d₄
  set R₁ : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.C d₁
  set R₂ : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.X 0 - MvPolynomial.C 2 * MvPolynomial.X 1 + MvPolynomial.C d₃
  have hQ₁_nc : ∀ a : ℂ, Q₁ ≠ MvPolynomial.C a :=
    mvPoly_ne_C_of_eval_ne Q₁ 0 ![1, 0] (by simp [Q₁])
  have hR₁_nc : ∀ a : ℂ, R₁ ≠ MvPolynomial.C a :=
    mvPoly_ne_C_of_eval_ne R₁ 0 ![1, 0] (by simp [R₁])
  have hQ₁₂_nc : ∀ a : ℂ, Q₁ - Q₂ ≠ MvPolynomial.C a :=
    mvPoly_ne_C_of_eval_ne (Q₁ - Q₂) 0 ![0, 1] (by
      simp only [Q₁, Q₂, map_sub, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      intro h
      have h3 : (3 : ℂ) = 0 := by linear_combination -h
      norm_num at h3)
  have hR₁₂_nc : ∀ a : ℂ, R₁ - R₂ ≠ MvPolynomial.C a :=
    mvPoly_ne_C_of_eval_ne (R₁ - R₂) 0 ![0, 1] (by
      simp only [R₁, R₂, map_sub, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      intro h
      have h3 : (3 : ℂ) = 0 := by linear_combination -h
      norm_num at h3)
  have hf_A : f = fun z : Fin 2 → ℂ ↦
      (trinomialA1 2 / Complex.sqrt 2) * Complex.exp (MvPolynomial.eval z Q₁) +
        (trinomialA2 2 / Complex.sqrt 2) * Complex.exp (MvPolynomial.eval z Q₂) := funext fun z ↦ by
    rw [hA1, hA2]
    simp only [f, Q₁, Q₂, map_add, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]; ring
  have hg_A : g = fun z : Fin 2 → ℂ ↦
      (trinomialA2 2 / Complex.sqrt 2) * Complex.exp (MvPolynomial.eval z R₁) +
        (trinomialA1 2 / Complex.sqrt 2) * Complex.exp (MvPolynomial.eval z R₂) := funext fun z ↦ by
    rw [hA1, hA2]
    simp only [g, R₁, R₂, map_add, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]; ring
  have hd12_exp : Complex.exp d₁ = Complex.exp d₂ := by
    have h1 : d₁ = d₂ + (m : ℂ) * (2 * Real.pi * Complex.I) := by linear_combination hd₁₂
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hd34_exp : Complex.exp d₃ = Complex.exp d₄ := by
    have h1 : d₃ = d₄ + (p : ℂ) * (2 * Real.pi * Complex.I) := by linear_combination hd₃₄
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hL1c_exp : Complex.exp (c 0 + c 1) = 1 := by
    have h1 : c 0 + c 1 = 2 * Real.pi * Complex.I := by
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [h1, Complex.exp_two_pi_mul_I]
  have hL2c_exp : Complex.exp (c 0 - 2 * c 1) = 1 := by
    have h1 : c 0 - 2 * c 1 = (2 : ℤ) * (2 * Real.pi * Complex.I) := by
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat]; ring
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
  have hpd_pair : ∀ (α β d₁' d₂' : ℂ) (z : Fin 2 → ℂ),
      (TauCeti.partialDeriv 0)^[1] (fun u : Fin 2 → ℂ ↦
        (α * Complex.exp (u 0 + u 1 + d₁') +
          β * Complex.exp (u 0 - 2 * u 1 + d₂')) / Complex.sqrt 2) z =
        (α * Complex.exp (z 0 + z 1 + d₁') +
          β * Complex.exp (z 0 - 2 * z 1 + d₂')) / Complex.sqrt 2 := by
    intro α β d₁' d₂' z
    have hfn : (fun u : Fin 2 → ℂ ↦
        (α * Complex.exp (u 0 + u 1 + d₁') +
          β * Complex.exp (u 0 - 2 * u 1 + d₂')) / Complex.sqrt 2) =
        fun u ↦ (α * Complex.exp (1 * u 0 + 1 * u 1 + d₁') +
          β * Complex.exp (1 * u 0 + (-2) * u 1 + d₂')) / Complex.sqrt 2 :=
      funext fun u ↦ by congr 2 <;> [congr 2; congr 2] <;> ring
    have e2 : z 0 + (-2 : ℂ) * z 1 + d₂' = z 0 - 2 * z 1 + d₂' := by ring
    rw [hfn, iterate_partialDeriv_linComb_div_sqrt2 1 α β
      (differentiable_cexp_linear_finTwo 1 1 d₁')
      (differentiable_cexp_linear_finTwo 1 (-2) d₂') z,
      iterate_partialDeriv_cexp_linear_finTwo 1 1 d₁' 1 z,
      iterate_partialDeriv_cexp_linear_finTwo 1 (-2) d₂' 1 z]
    simp only [pow_one, one_mul, e2]
  have hdf : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[1] f z =
      (trinomialA1 2 * Complex.exp (z 0 + z 1 + d₂) +
        trinomialA2 2 * Complex.exp (z 0 - 2 * z 1 + d₄)) / Complex.sqrt 2 := fun z ↦ by
    have hfn : f = fun u : Fin 2 → ℂ ↦
        (trinomialA1 2 * Complex.exp (u 0 + u 1 + d₂) +
          trinomialA2 2 * Complex.exp (u 0 - 2 * u 1 + d₄)) / Complex.sqrt 2 :=
      funext fun u ↦ by rw [hA1, hA2]; dsimp only [f]; ring
    rw [hfn, hpd_pair]
  have hdg : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[1] g z =
      (trinomialA2 2 * Complex.exp (z 0 + z 1 + d₁) +
        trinomialA1 2 * Complex.exp (z 0 - 2 * z 1 + d₃)) / Complex.sqrt 2 := fun z ↦ by
    have hfn : g = fun u : Fin 2 → ℂ ↦
        (trinomialA2 2 * Complex.exp (u 0 + u 1 + d₁) +
          trinomialA1 2 * Complex.exp (u 0 - 2 * u 1 + d₃)) / Complex.sqrt 2 :=
      funext fun u ↦ by rw [hA1, hA2]; dsimp only [g]; ring
    rw [hfn, hpd_pair]
  have hshift_pair : ∀ (α β d₁' d₂' d₁'' d₂'' : ℂ) (z : Fin 2 → ℂ),
      Complex.exp d₁' = Complex.exp d₁'' → Complex.exp d₂' = Complex.exp d₂'' →
      (α * Complex.exp ((z + c) 0 + (z + c) 1 + d₁') +
        β * Complex.exp ((z + c) 0 - 2 * (z + c) 1 + d₂')) / Complex.sqrt 2 =
      (α * Complex.exp (z 0 + z 1 + d₁'') +
        β * Complex.exp (z 0 - 2 * z 1 + d₂'')) / Complex.sqrt 2 := by
    intro α β d₁' d₂' d₁'' d₂'' z hd1 hd2
    have he1 : Complex.exp ((z + c) 0 + (z + c) 1 + d₁') = Complex.exp (z 0 + z 1 + d₁'') := by
      have hsplit : (z + c) 0 + (z + c) 1 + d₁' = (z 0 + z 1) + (c 0 + c 1) + d₁' := by simp; ring
      rw [hsplit, Complex.exp_add, Complex.exp_add, hL1c_exp, mul_one, hd1, ← Complex.exp_add]
    have he2 : Complex.exp ((z + c) 0 - 2 * (z + c) 1 + d₂') =
        Complex.exp (z 0 - 2 * z 1 + d₂'') := by
      have hsplit : (z + c) 0 - 2 * (z + c) 1 + d₂' =
          (z 0 - 2 * z 1) + (c 0 - 2 * c 1) + d₂' := by simp; ring
      rw [hsplit, Complex.exp_add, Complex.exp_add, hL2c_exp, mul_one, hd2, ← Complex.exp_add]
    rw [he1, he2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf_A]
    exact MvPolynomial.isTranscendentalEntireOn_two_cexp
      (div_ne_zero hA1_ne sqrt_two_ne_zero) hQ₁_nc hQ₁₂_nc
  · rw [hg_A]
    exact MvPolynomial.isTranscendentalEntireOn_two_cexp
      (div_ne_zero hA2_ne sqrt_two_ne_zero) hR₁_nc hR₁₂_nc
  · rw [hf_A]
    exact ((Complex.cexp_mvPolynomial_isFiniteOrderOn Q₁).const_mul _).add
      ((Complex.cexp_mvPolynomial_isFiniteOrderOn Q₂).const_mul _)
  · rw [hg_A]
    exact ((Complex.cexp_mvPolynomial_isFiniteOrderOn R₁).const_mul _).add
      ((Complex.cexp_mvPolynomial_isFiniteOrderOn R₂).const_mul _)
  · intro z
    have hgc : g (z + c) = (trinomialA2 2 * Complex.exp (z 0 + z 1 + d₂) +
        trinomialA1 2 * Complex.exp (z 0 - 2 * z 1 + d₄)) / Complex.sqrt 2 := by
      have hg_rw : g (z + c) = (trinomialA2 2 * Complex.exp ((z + c) 0 + (z + c) 1 + d₁) +
          trinomialA1 2 * Complex.exp ((z + c) 0 - 2 * (z + c) 1 + d₃)) / Complex.sqrt 2 := by
        rw [hA1, hA2]; dsimp only [g]; ring
      rw [hg_rw, hshift_pair _ _ _ _ _ _ z hd12_exp hd34_exp]
    rw [hdf z, hgc, trinomial_reconstruction hw1]
    have hsplit : (z 0 + z 1 + d₂) + (z 0 - 2 * z 1 + d₄) = (2 * z 0 - z 1) + d₂ + d₄ := by ring
    rw [hsplit, Complex.exp_add, Complex.exp_add, ← hd12_exp, ← hd34_exp,
      ← Complex.exp_add, ← Complex.exp_add]
    simp only [g₁, map_add, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    congr 1; ring
  · intro z
    have hfc : f (z + c) = (trinomialA1 2 * Complex.exp (z 0 + z 1 + d₁) +
        trinomialA2 2 * Complex.exp (z 0 - 2 * z 1 + d₃)) / Complex.sqrt 2 := by
      have hf_rw : f (z + c) = (trinomialA1 2 * Complex.exp ((z + c) 0 + (z + c) 1 + d₂) +
          trinomialA2 2 * Complex.exp ((z + c) 0 - 2 * (z + c) 1 + d₄)) / Complex.sqrt 2 := by
        rw [hA1, hA2]; dsimp only [f]; ring
      rw [hf_rw, hshift_pair _ _ _ _ _ _ z hd12_exp.symm hd34_exp.symm]
    have hcomm : ∀ X Y : ℂ, X ^ 2 + 2 * (2 : ℂ) * X * Y + Y ^ 2 =
        Y ^ 2 + 2 * (2 : ℂ) * Y * X + X ^ 2 := fun X Y ↦ by ring
    rw [hdg z, hfc, hcomm, trinomial_reconstruction hw1]
    have hsplit : (z 0 + z 1 + d₁) + (z 0 - 2 * z 1 + d₃) = (2 * z 0 - z 1) + d₁ + d₃ := by ring
    rw [hsplit, Complex.exp_add, Complex.exp_add, hd12_exp, hd34_exp,
      ← Complex.exp_add, ← Complex.exp_add]
    simp only [g₂, map_add, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    congr 1; ring

end Papers.arxiv_2311_00011
