module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rockford Sison,
   "Computing the Coefficients for Non-Periodic Highly Oscillatory Orthonormal Functions",
   arXiv:2301.07538 (v1), https://arxiv.org/abs/2301.07538. Original paper copyright (c) 2023
   Rockford Sison, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2301_07538.Basis

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Resonant Orthogonality and Orthonormal Oscillatory Basis

Formalizes, in `namespace Papers.«arxiv-2301.07538»`, the base-case $L^2([-1, 1])$ inner products
at resonant frequencies $\sin \omega = 0$, strong-induction pairwise and mutual orthogonality of
`(oscBasisP, oscBasisQ)` and `oscPairedBasis`, the normalized orthonormal families
`oscOrthonormalP` and `oscOrthonormalQ` (including Mathlib's `Orthonormal ℝ` predicate in the
canonical Hilbert space `oscL2` and a concrete resonant non-vacuity witness), and the non-resonant
sharpness counterexample at $\omega = 1$.

## Main declarations (in `namespace Papers.«arxiv-2301.07538»`)

* `oscInner_oscBasisP_zero_self`, `oscInner_oscBasisQ_zero_self`,
  `oscInner_oscBasisP_one_oscBasisQ_zero`, `oscInner_oscBasisQ_one_oscBasisP_zero`.
* `oscInner_oscBasisP_eq_zero`, `oscInner_oscBasisQ_eq_zero`, `oscInner_oscBasisP_oscBasisQ`,
  `oscInner_oscPairedBasis_eq_zero_of_two_pi_mul_int`,
  `oscPairedBasis_orthogonal_of_two_pi_mul_int`,
  `oscPairedBasis_orthonormal_two_pi_mul_int_witness`.
* `oscOrthonormalP`, `oscOrthonormalQ`, `oscOrthonormalP_def`, `oscOrthonormalQ_def`,
  `oscOrthonormalP_apply`, `oscOrthonormalQ_apply`, `continuous_oscOrthonormalP`,
  `continuous_oscOrthonormalQ`, `oscInner_oscOrthonormalP`, `oscInner_oscOrthonormalQ`,
  `oscInner_oscOrthonormalP_oscOrthonormalQ`, `orthonormal_oscOrthonormalP`,
  `orthonormal_oscOrthonormalQ`.
* `oscInner_oscBasisP_one_oscBasisQ_zero_ne_zero_of_one`.

## Source correspondence

Corresponds to Section 2 (Theorem 2.1, Eqs. (2.3)-(2.8)) of Rockford Sison, "Computing the
Coefficients for Non-Periodic Highly Oscillatory Orthonormal Functions", arXiv:2301.07538v1
(`osc_int.tex`):
* Theorem 2.1 orthogonality at resonant frequencies $\omega = 2\pi m$:
  `oscInner_oscBasisP_eq_zero`, `oscInner_oscBasisQ_eq_zero`, `oscInner_oscBasisP_oscBasisQ`,
  `oscInner_oscPairedBasis_eq_zero_of_two_pi_mul_int`,
  `oscPairedBasis_orthogonal_of_two_pi_mul_int`,
  `oscPairedBasis_orthonormal_two_pi_mul_int_witness`.
* Normalized orthonormal basis in $L^2([-1, 1])$: `oscOrthonormalP`, `oscOrthonormalQ`,
  `oscInner_oscOrthonormalP`, `oscInner_oscOrthonormalQ`,
  `oscInner_oscOrthonormalP_oscOrthonormalQ`, `orthonormal_oscOrthonormalP`,
  `orthonormal_oscOrthonormalQ`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_07538

open MeasureTheory Set Polynomial
open scoped Real BigOperators Polynomial

section ResonantOrthogonality

/-- Base-case $L^2([-1, 1])$ inner product of $\cos(\omega x)$ whenever $\sin \omega = 0$. -/
theorem oscInner_oscBasisP_zero_self {ω : ℝ} (hω : ω ≠ 0) (hsin : Real.sin ω = 0) :
    oscInner (oscBasisP ω 0) (oscBasisP ω 0) = 1 := by
  rw [oscInner_def]
  have hsub := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
    (fun t ↦ Real.cos t * Real.cos t) hω
  simp only [mul_neg, mul_one, smul_eq_mul] at hsub
  have heq : (fun x : ℝ ↦ oscBasisP ω 0 x * oscBasisP ω 0 x) =
      fun x ↦ Real.cos (ω * x) * Real.cos (ω * x) := by ext x; simp
  rw [heq, hsub]; simp_rw [← sq]; rw [integral_cos_sq, Real.sin_neg, hsin]; field_simp [hω]; ring

/-- Base-case $L^2([-1, 1])$ inner product of $\sin(\omega x)$ whenever $\sin \omega = 0$. -/
theorem oscInner_oscBasisQ_zero_self {ω : ℝ} (hω : ω ≠ 0) (hsin : Real.sin ω = 0) :
    oscInner (oscBasisQ ω 0) (oscBasisQ ω 0) = 1 := by
  rw [oscInner_def]
  have hsub := intervalIntegral.integral_comp_mul_left (a := (-1 : ℝ)) (b := 1)
    (fun t ↦ Real.sin t * Real.sin t) hω
  simp only [mul_neg, mul_one, smul_eq_mul] at hsub
  have heq : (fun x : ℝ ↦ oscBasisQ ω 0 x * oscBasisQ ω 0 x) =
      fun x ↦ Real.sin (ω * x) * Real.sin (ω * x) := by ext x; simp
  rw [heq, hsub]; simp_rw [← sq]; rw [integral_sin_sq, Real.sin_neg, hsin]; field_simp [hω]; ring

private lemma integral_x_cos_sin {ω : ℝ} (hω : ω ≠ 0) (hsin : Real.sin ω = 0) :
    ∫ x in (-1 : ℝ)..1, x * (Real.cos (ω * x) * Real.sin (ω * x)) = -(1 / (2 * ω)) := by
  rw [show (fun x : ℝ ↦ x * (Real.cos (ω * x) * Real.sin (ω * x))) =
      fun x ↦ x * ((1 / 2 : ℝ) * Real.sin (2 * ω * x)) by
      ext x; rw [show 2 * ω * x = 2 * (ω * x) by ring, Real.sin_two_mul]; ring]
  have hderiv_v : ∀ x ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -(1 / (4 * ω)) * Real.cos (2 * ω * t))
        ((1 / 2 : ℝ) * Real.sin (2 * ω * x)) x := fun x _ ↦ by
    refine ((Real.hasDerivAt_cos (2 * ω * x)).comp x
      (by simpa using (hasDerivAt_id x).const_mul (2 * ω)) |>.const_mul
      (-(1 / (4 * ω)))).congr_deriv ?_; field_simp [hω]; ring
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x : ℝ ↦ x) (u' := fun _ ↦ (1 : ℝ))
    (v := fun x : ℝ ↦ -(1 / (4 * ω)) * Real.cos (2 * ω * x))
    (v' := fun x : ℝ ↦ (1 / 2 : ℝ) * Real.sin (2 * ω * x))
    (fun x _ ↦ hasDerivAt_id x) hderiv_v intervalIntegrable_const
    ((by fun_prop : Continuous fun x : ℝ ↦
      (1 / 2 : ℝ) * Real.sin (2 * ω * x)).intervalIntegrable (-1) 1)
  have hcos2 : Real.cos (2 * ω) = 1 := by
    rw [Real.cos_two_mul']
    have h1 := Real.sin_sq_add_cos_sq ω; rw [hsin, zero_pow two_ne_zero, zero_add] at h1
    nlinarith [h1]
  have hcos_neg2 : Real.cos (2 * ω * (-1 : ℝ)) = 1 := by
    rw [show 2 * ω * (-1 : ℝ) = -(2 * ω) by ring, Real.cos_neg, hcos2]
  have hint_cos : ∫ x in (-1 : ℝ)..1, -(1 / (4 * ω)) * Real.cos (2 * ω * x) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ -(1 / (8 * ω ^ 2)) * Real.sin (2 * ω * x))
      (f' := fun x : ℝ ↦ -(1 / (4 * ω)) * Real.cos (2 * ω * x)) (a := (-1 : ℝ)) (b := 1)
      (fun x _ ↦ by
        refine ((Real.hasDerivAt_sin (2 * ω * x)).comp x
          (by simpa using (hasDerivAt_id x).const_mul (2 * ω)) |>.const_mul
          (-(1 / (8 * ω ^ 2)))).congr_deriv ?_; field_simp [hω]; ring)
      ((by fun_prop :
        Continuous fun x : ℝ ↦ -(1 / (4 * ω)) * Real.cos (2 * ω * x)).intervalIntegrable (-1) 1)
    have hsin2 : Real.sin (2 * ω) = 0 := by rw [Real.sin_two_mul, hsin]; ring
    rw [hftc, mul_one, show 2 * ω * (-1 : ℝ) = -(2 * ω) by ring, Real.sin_neg, hsin2]; ring
  rw [hibp, mul_one, hcos2, hcos_neg2]; simp only [one_mul] at hint_cos ⊢; rw [hint_cos]; ring

/-- Base-case orthogonality $\langle p_1, q_0 \rangle = 0$ whenever $\omega \ne 0$ and
$\sin \omega = 0$. -/
theorem oscInner_oscBasisP_one_oscBasisQ_zero {ω : ℝ} (hω : ω ≠ 0) (hsin : Real.sin ω = 0) :
    oscInner (oscBasisP ω 1) (oscBasisQ ω 0) = 0 := by
  have heq : (fun x : ℝ ↦ oscBasisP ω 1 x * oscBasisQ ω 0 x) =
      fun x ↦ x * (Real.cos (ω * x) * Real.sin (ω * x)) +
        (1 / (2 * ω)) * (oscBasisQ ω 0 x * oscBasisQ ω 0 x) := by
    ext x; simp only [oscBasisP_one, oscBasisP_zero, oscBasisQ_zero]; ring
  rw [oscInner_def, heq, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦
        x * (Real.cos (ω * x) * Real.sin (ω * x))).intervalIntegrable (-1) 1)
      ((by fun_prop : Continuous fun x : ℝ ↦
        (1 / (2 * ω)) * (oscBasisQ ω 0 x * oscBasisQ ω 0 x)).intervalIntegrable (-1) 1),
    intervalIntegral.integral_const_mul, integral_x_cos_sin hω hsin,
    show ∫ x in (-1 : ℝ)..1, oscBasisQ ω 0 x * oscBasisQ ω 0 x =
      oscInner (oscBasisQ ω 0) (oscBasisQ ω 0) from (oscInner_def _ _).symm,
    oscInner_oscBasisQ_zero_self hω hsin]; ring

/-- Base-case orthogonality $\langle q_1, p_0 \rangle = 0$ whenever $\omega \ne 0$ and
$\sin \omega = 0$. -/
theorem oscInner_oscBasisQ_one_oscBasisP_zero {ω : ℝ} (hω : ω ≠ 0) (hsin : Real.sin ω = 0) :
    oscInner (oscBasisQ ω 1) (oscBasisP ω 0) = 0 := by
  have heq : (fun x : ℝ ↦ oscBasisQ ω 1 x * oscBasisP ω 0 x) =
      fun x ↦ x * (Real.cos (ω * x) * Real.sin (ω * x)) +
        (1 / (2 * ω)) * (oscBasisP ω 0 x * oscBasisP ω 0 x) := by
    ext x; simp only [oscBasisQ_one, oscBasisP_zero, oscBasisQ_zero]; ring
  rw [oscInner_def, heq, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦
        x * (Real.cos (ω * x) * Real.sin (ω * x))).intervalIntegrable (-1) 1)
      ((by fun_prop : Continuous fun x : ℝ ↦
        (1 / (2 * ω)) * (oscBasisP ω 0 x * oscBasisP ω 0 x)).intervalIntegrable (-1) 1),
    intervalIntegral.integral_const_mul, integral_x_cos_sin hω hsin,
    show ∫ x in (-1 : ℝ)..1, oscBasisP ω 0 x * oscBasisP ω 0 x =
      oscInner (oscBasisP ω 0) (oscBasisP ω 0) from (oscInner_def _ _).symm,
    oscInner_oscBasisP_zero_self hω hsin]; ring

private lemma oscInner_eq_zero_of_parity_nat {ω : ℝ} {j k : ℕ} (h : (j + k) % 2 = 1) :
    oscInner (oscBasisP ω j) (oscBasisP ω k) = 0 ∧
    oscInner (oscBasisQ ω j) (oscBasisQ ω k) = 0 := by
  rcases Nat.even_or_odd j with hj | hj
  · have hk : Odd k := Nat.odd_iff.mpr (by obtain ⟨r, rfl⟩ := hj; omega)
    exact ⟨oscInner_eq_zero_of_even_odd (even_oscBasisP hj) (odd_oscBasisP hk),
      (oscInner_comm _ _).trans
        (oscInner_eq_zero_of_even_odd (even_oscBasisQ hk) (odd_oscBasisQ hj))⟩
  · have hk : Even k := Nat.even_iff.mpr (by obtain ⟨r, rfl⟩ := hj; omega)
    exact ⟨(oscInner_comm _ _).trans
        (oscInner_eq_zero_of_even_odd (even_oscBasisP hk) (odd_oscBasisP hj)),
      oscInner_eq_zero_of_even_odd (even_oscBasisQ hj) (odd_oscBasisQ hk)⟩

private lemma oscInner_oscBasisP_oscBasisQ_of_same_parity {ω : ℝ} {j k : ℕ}
    (h : (j + k) % 2 = 0) : oscInner (oscBasisP ω j) (oscBasisQ ω k) = 0 := by
  rcases Nat.even_or_odd j with hj | hj
  · have hk : Even k := Nat.even_iff.mpr (by obtain ⟨r, rfl⟩ := hj; omega)
    exact oscInner_eq_zero_of_even_odd (even_oscBasisP hj) (odd_oscBasisQ hk)
  · have hk : Odd k := Nat.odd_iff.mpr (by obtain ⟨r, rfl⟩ := hj; omega)
    rw [oscInner_comm]; exact oscInner_eq_zero_of_even_odd (even_oscBasisQ hk) (odd_oscBasisP hj)

private lemma oscInner_perp_polyTrig_of_lt {ω : ℝ} (hω : ω ≠ 0) {m : ℕ}
    (horth : ∀ j < m + 1, oscInner (oscBasisP ω (m + 1)) (oscBasisP ω j) = 0 ∧
      oscInner (oscBasisP ω (m + 1)) (oscBasisQ ω j) = 0 ∧
      oscInner (oscBasisQ ω (m + 1)) (oscBasisP ω j) = 0 ∧
      oscInner (oscBasisQ ω (m + 1)) (oscBasisQ ω j) = 0)
    {P Q : ℝ[X]} (hP : P.degree < ((m + 1 : ℕ) : WithBot ℕ))
    (hQ : Q.degree < ((m + 1 : ℕ) : WithBot ℕ)) :
    oscInner (oscBasisP ω (m + 1)) (oscPolyTrig ω P Q) = 0 ∧
    oscInner (oscBasisQ ω (m + 1)) (oscPolyTrig ω P Q) = 0 := by
  have hmem : oscPolyTrig ω P Q ∈ oscTrigSpan ω m :=
    (mem_oscTrigSpan_iff ω m _).mpr ⟨P, Q, hP, hQ, rfl⟩
  have hcoe := congr_arg (oscTrigSpan ω m).subtype
    ((oscPairedBasis hω m).sum_repr ⟨oscPolyTrig ω P Q, hmem⟩)
  simp only [Submodule.coe_subtype, Submodule.coe_sum, SetLike.val_smul, coe_oscPairedBasis] at hcoe
  let c := (oscPairedBasis hω m).repr ⟨oscPolyTrig ω P Q, hmem⟩
  rw [show oscPolyTrig ω P Q = fun x ↦ ∑ i : Fin (2 * (m + 1)), c i * oscPairedFun ω i.val x by
    rw [← hcoe]; ext x; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c]]
  have hcont_fun : ∀ i : Fin (2 * (m + 1)), Continuous (oscPairedFun ω i.val) := fun i ↦ by
    rcases Nat.even_or_odd' i.val with ⟨r, hr | hr⟩
    · rw [show oscPairedFun ω i.val = oscBasisP ω r by ext x; simp [hr]]
      exact continuous_oscBasisP ω r
    · rw [show oscPairedFun ω i.val = oscBasisQ ω r by ext x; simp [hr]]
      exact continuous_oscBasisQ ω r
  have himp : ∀ s : Finset (Fin (2 * (m + 1))),
      oscInner (oscBasisP ω (m + 1)) (fun x ↦ ∑ i ∈ s, c i * oscPairedFun ω i.val x) = 0 ∧
      oscInner (oscBasisQ ω (m + 1)) (fun x ↦ ∑ i ∈ s, c i * oscPairedFun ω i.val x) = 0 := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha hih =>
      rw [show (fun x ↦ ∑ i ∈ insert a s, c i * oscPairedFun ω i.val x) =
          fun x ↦ c a * oscPairedFun ω a.val x + ∑ i ∈ s, c i * oscPairedFun ω i.val x by
            ext x; rw [Finset.sum_insert ha]]
      have hca : Continuous (fun x ↦ c a * oscPairedFun ω a.val x) :=
        continuous_const.mul (hcont_fun a)
      have hcs : Continuous (fun x ↦ ∑ i ∈ s, c i * oscPairedFun ω i.val x) :=
        continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hcont_fun i)
      have hta : oscInner (oscBasisP ω (m + 1)) (oscPairedFun ω a.val) = 0 ∧
          oscInner (oscBasisQ ω (m + 1)) (oscPairedFun ω a.val) = 0 := by
        rcases Nat.even_or_odd' a.val with ⟨r, hr | hr⟩
        · have hrec := horth r (by omega)
          rw [show oscPairedFun ω a.val = oscBasisP ω r by ext x; simp [hr]]
          exact ⟨hrec.1, hrec.2.2.1⟩
        · have hrec := horth r (by omega)
          rw [show oscPairedFun ω a.val = oscBasisQ ω r by ext x; simp [hr]]
          exact ⟨hrec.2.1, hrec.2.2.2⟩
      exact ⟨by rw [oscInner_add_right
            ((continuous_oscBasisP ω (m + 1)).mul hca |>.intervalIntegrable (-1) 1)
            ((continuous_oscBasisP ω (m + 1)).mul hcs |>.intervalIntegrable (-1) 1),
            oscInner_smul_right, hta.1, mul_zero, zero_add, hih.1],
        by rw [oscInner_add_right
            ((continuous_oscBasisQ ω (m + 1)).mul hca |>.intervalIntegrable (-1) 1)
            ((continuous_oscBasisQ ω (m + 1)).mul hcs |>.intervalIntegrable (-1) 1),
            oscInner_smul_right, hta.2, mul_zero, zero_add, hih.2]⟩
  exact himp Finset.univ

private lemma oscInner_sub_sub_eval (f₁ f₂ f₃ g : ℝ → ℝ)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃) (hg : Continuous g) :
    oscInner (fun x ↦ f₁ x - f₂ x - f₃ x) g = oscInner f₁ g - oscInner f₂ g - oscInner f₃ g :=
  (oscInner_sub_left ((hf₁.sub hf₂).mul hg |>.intervalIntegrable (-1) 1)
    (hf₃.mul hg |>.intervalIntegrable (-1) 1)).trans
    (congrArg (· - oscInner f₃ g) (oscInner_sub_left (hf₁.mul hg |>.intervalIntegrable (-1) 1)
      (hf₂.mul hg |>.intervalIntegrable (-1) 1)))

private lemma oscInner_oscBasisP_succ_succ_eval {ω : ℝ} (m : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    oscInner (oscBasisP ω (m + 2)) g =
      oscInner (fun t ↦ t * oscBasisP ω (m + 1) t) g -
        (oscInner (fun t ↦ t * oscBasisP ω (m + 1) t) (oscBasisQ ω (m + 1)) /
          oscInner (oscBasisQ ω (m + 1)) (oscBasisQ ω (m + 1))) *
          oscInner (oscBasisQ ω (m + 1)) g -
        (oscInner (fun t ↦ t * oscBasisP ω (m + 1) t) (oscBasisP ω m) /
          oscInner (oscBasisP ω m) (oscBasisP ω m)) * oscInner (oscBasisP ω m) g := by
  have hdef : oscBasisP ω (m + 2) = fun x ↦ x * oscBasisP ω (m + 1) x -
      (oscInner (fun t ↦ t * oscBasisP ω (m + 1) t) (oscBasisQ ω (m + 1)) /
        oscInner (oscBasisQ ω (m + 1)) (oscBasisQ ω (m + 1))) * oscBasisQ ω (m + 1) x -
      (oscInner (fun t ↦ t * oscBasisP ω (m + 1) t) (oscBasisP ω m) /
        oscInner (oscBasisP ω m) (oscBasisP ω m)) * oscBasisP ω m x := by
    ext x; exact oscBasisP_succ_succ ω m x
  rw [hdef, oscInner_sub_sub_eval (fun t ↦ t * oscBasisP ω (m + 1) t)
      (fun t ↦ (oscInner (fun t ↦ t * oscBasisP ω (m + 1) t) (oscBasisQ ω (m + 1)) /
        oscInner (oscBasisQ ω (m + 1)) (oscBasisQ ω (m + 1))) * oscBasisQ ω (m + 1) t)
      (fun t ↦ (oscInner (fun t ↦ t * oscBasisP ω (m + 1) t) (oscBasisP ω m) /
        oscInner (oscBasisP ω m) (oscBasisP ω m)) * oscBasisP ω m t) g
      (continuous_id.mul (continuous_oscBasisP ω (m + 1)))
      (continuous_const.mul (continuous_oscBasisQ ω (m + 1)))
      (continuous_const.mul (continuous_oscBasisP ω m)) hg,
    oscInner_smul_left, oscInner_smul_left]

private lemma oscInner_oscBasisQ_succ_succ_eval {ω : ℝ} (m : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    oscInner (oscBasisQ ω (m + 2)) g =
      oscInner (fun t ↦ t * oscBasisQ ω (m + 1) t) g -
        (oscInner (fun t ↦ t * oscBasisQ ω (m + 1) t) (oscBasisP ω (m + 1)) /
          oscInner (oscBasisP ω (m + 1)) (oscBasisP ω (m + 1))) *
          oscInner (oscBasisP ω (m + 1)) g -
        (oscInner (fun t ↦ t * oscBasisQ ω (m + 1) t) (oscBasisQ ω m) /
          oscInner (oscBasisQ ω m) (oscBasisQ ω m)) * oscInner (oscBasisQ ω m) g := by
  have hdef : oscBasisQ ω (m + 2) = fun x ↦ x * oscBasisQ ω (m + 1) x -
      (oscInner (fun t ↦ t * oscBasisQ ω (m + 1) t) (oscBasisP ω (m + 1)) /
        oscInner (oscBasisP ω (m + 1)) (oscBasisP ω (m + 1))) * oscBasisP ω (m + 1) x -
      (oscInner (fun t ↦ t * oscBasisQ ω (m + 1) t) (oscBasisQ ω m) /
        oscInner (oscBasisQ ω m) (oscBasisQ ω m)) * oscBasisQ ω m x := by
    ext x; exact oscBasisQ_succ_succ ω m x
  rw [hdef, oscInner_sub_sub_eval (fun t ↦ t * oscBasisQ ω (m + 1) t)
      (fun t ↦ (oscInner (fun t ↦ t * oscBasisQ ω (m + 1) t) (oscBasisP ω (m + 1)) /
        oscInner (oscBasisP ω (m + 1)) (oscBasisP ω (m + 1))) * oscBasisP ω (m + 1) t)
      (fun t ↦ (oscInner (fun t ↦ t * oscBasisQ ω (m + 1) t) (oscBasisQ ω m) /
        oscInner (oscBasisQ ω m) (oscBasisQ ω m)) * oscBasisQ ω m t) g
      (continuous_id.mul (continuous_oscBasisQ ω (m + 1)))
      (continuous_const.mul (continuous_oscBasisP ω (m + 1)))
      (continuous_const.mul (continuous_oscBasisQ ω m)) hg,
    oscInner_smul_left, oscInner_smul_left]

private lemma oscInner_mul_X_eq_zero_of_lt {ω : ℝ} (hω : ω ≠ 0) {k : ℕ}
    (horth : ∀ j < k, oscInner (oscBasisP ω k) (oscBasisP ω j) = 0 ∧
      oscInner (oscBasisP ω k) (oscBasisQ ω j) = 0 ∧
      oscInner (oscBasisQ ω k) (oscBasisP ω j) = 0 ∧
      oscInner (oscBasisQ ω k) (oscBasisQ ω j) = 0)
    {j : ℕ} (hj : j + 1 < k) :
    oscInner (fun t ↦ t * oscBasisP ω k t) (oscBasisP ω j) = 0 ∧
    oscInner (fun t ↦ t * oscBasisP ω k t) (oscBasisQ ω j) = 0 ∧
    oscInner (fun t ↦ t * oscBasisQ ω k t) (oscBasisP ω j) = 0 ∧
    oscInner (fun t ↦ t * oscBasisQ ω k t) (oscBasisQ ω j) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  have hxP_deg : (X * oscPolyPA ω j).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
    have hmon := monic_X.mul (oscPolyPA_monic ω j)
    rw [degree_eq_natDegree hmon.ne_zero, monic_X.natDegree_mul' (oscPolyPA_monic ω j).ne_zero,
      natDegree_X, natDegree_oscPolyPA, Nat.cast_lt]; omega
  have hxPB_deg : (X * oscPolyPB ω j).degree < ((m + 1 : ℕ) : WithBot ℕ) :=
    (degree_mul_X_lt (degree_oscPolyPB_lt ω j)).trans (Nat.cast_lt.mpr (by omega))
  have hxQD_deg : (X * oscPolyQD ω j).degree < ((m + 1 : ℕ) : WithBot ℕ) :=
    (degree_mul_X_lt (degree_oscPolyQD_lt ω j)).trans (Nat.cast_lt.mpr (by omega))
  have hxQC_deg : (X * oscPolyQC ω j).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
    have hmon := monic_X.mul (oscPolyQC_monic ω j)
    rw [degree_eq_natDegree hmon.ne_zero, monic_X.natDegree_mul' (oscPolyQC_monic ω j).ne_zero,
      natDegree_X, natDegree_oscPolyQC, Nat.cast_lt]; omega
  have hP := oscInner_perp_polyTrig_of_lt hω horth hxP_deg hxPB_deg
  have hQ := oscInner_perp_polyTrig_of_lt hω horth hxQD_deg hxQC_deg
  have hswap : ∀ f g : ℝ → ℝ, oscInner (fun t ↦ t * f t) g = oscInner f (fun t ↦ t * g t) :=
    fun f g ↦ by simp only [oscInner_def]; congr 1; ext t; ring
  have hXP : (fun t ↦ t * oscBasisP ω j t) =
      oscPolyTrig ω (X * oscPolyPA ω j) (X * oscPolyPB ω j) := by
    rw [oscBasisP_eq_oscPolyTrig]; ext t; exact (oscPolyTrig_X_mul ω _ _ t).symm
  have hXQ : (fun t ↦ t * oscBasisQ ω j t) =
      oscPolyTrig ω (X * oscPolyQD ω j) (X * oscPolyQC ω j) := by
    rw [oscBasisQ_eq_oscPolyTrig]; ext t; exact (oscPolyTrig_X_mul ω _ _ t).symm
  rw [hswap, hswap, hswap, hswap, hXP, hXQ]
  exact ⟨hP.1, hQ.1, hP.2, hQ.2⟩

private lemma oscInner_oscBasisPQ_strong_ind {ω : ℝ} (hω : ω ≠ 0) (hsin : Real.sin ω = 0) :
    ∀ n : ℕ, (∀ j < n, oscInner (oscBasisP ω n) (oscBasisP ω j) = 0 ∧
      oscInner (oscBasisP ω n) (oscBasisQ ω j) = 0 ∧
      oscInner (oscBasisQ ω n) (oscBasisP ω j) = 0 ∧
      oscInner (oscBasisQ ω n) (oscBasisQ ω j) = 0) ∧
      oscInner (oscBasisP ω n) (oscBasisQ ω n) = 0 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j),
        oscInner_oscBasisP_oscBasisQ_of_same_parity (j := 0) (k := 0) (by simp)⟩
    | 1 =>
      refine ⟨fun j hj ↦ ?_,
        oscInner_oscBasisP_oscBasisQ_of_same_parity (j := 1) (k := 1) (by simp)⟩
      obtain rfl : j = 0 := by omega
      exact ⟨(oscInner_eq_zero_of_parity_nat (j := 1) (k := 0) (by simp)).1,
        oscInner_oscBasisP_one_oscBasisQ_zero hω hsin,
        oscInner_oscBasisQ_one_oscBasisP_zero hω hsin,
        (oscInner_eq_zero_of_parity_nat (j := 1) (k := 0) (by simp)).2⟩
    | m + 2 =>
      let k := m + 1; have ih_k := (ih k (by omega)).1
      have hqm_pos := (oscInner_oscBasisQ_self_pos hω k).ne'
      have hpm_pos := (oscInner_oscBasisP_self_pos hω k).ne'
      have hpp_pos := (oscInner_oscBasisP_self_pos hω m).ne'
      have hqp_pos := (oscInner_oscBasisQ_self_pos hω m).ne'
      have hP_qm : oscInner (oscBasisP ω (m + 2)) (oscBasisQ ω k) = 0 := by
        rw [oscInner_oscBasisP_succ_succ_eval m (continuous_oscBasisQ ω k),
          show oscInner (oscBasisP ω m) (oscBasisQ ω k) = 0 from
            (oscInner_comm _ _).trans (ih_k m (by omega)).2.2.1,
          mul_zero, sub_zero, div_mul_cancel₀ _ hqm_pos, sub_self]
      have hP_pp : oscInner (oscBasisP ω (m + 2)) (oscBasisP ω m) = 0 := by
        rw [oscInner_oscBasisP_succ_succ_eval m (continuous_oscBasisP ω m),
          show oscInner (oscBasisQ ω k) (oscBasisP ω m) = 0 from (ih_k m (by omega)).2.2.1,
          mul_zero, sub_zero, div_mul_cancel₀ _ hpp_pos, sub_self]
      have hQ_pm : oscInner (oscBasisQ ω (m + 2)) (oscBasisP ω k) = 0 := by
        rw [oscInner_oscBasisQ_succ_succ_eval m (continuous_oscBasisP ω k),
          show oscInner (oscBasisQ ω m) (oscBasisP ω k) = 0 from
            (oscInner_comm _ _).trans (ih_k m (by omega)).2.1,
          mul_zero, sub_zero, div_mul_cancel₀ _ hpm_pos, sub_self]
      have hQ_qp : oscInner (oscBasisQ ω (m + 2)) (oscBasisQ ω m) = 0 := by
        rw [oscInner_oscBasisQ_succ_succ_eval m (continuous_oscBasisQ ω m),
          show oscInner (oscBasisP ω k) (oscBasisQ ω m) = 0 from (ih_k m (by omega)).2.1,
          mul_zero, sub_zero, div_mul_cancel₀ _ hqp_pos, sub_self]
      have hP_pm :=
        (oscInner_eq_zero_of_parity_nat (ω := ω) (j := m + 2) (k := m + 1) (by omega)).1
      have hP_qp :=
        oscInner_oscBasisP_oscBasisQ_of_same_parity (ω := ω) (j := m + 2) (k := m) (by omega)
      have hQ_qm :=
        (oscInner_eq_zero_of_parity_nat (ω := ω) (j := m + 2) (k := m + 1) (by omega)).2
      have hQ_pp : oscInner (oscBasisQ ω (m + 2)) (oscBasisP ω m) = 0 :=
        (oscInner_comm _ _).trans
          (oscInner_oscBasisP_oscBasisQ_of_same_parity (j := m) (k := m + 2) (by omega))
      refine ⟨fun j hj ↦ ?_,
        oscInner_oscBasisP_oscBasisQ_of_same_parity (j := m + 2) (k := m + 2) (by omega)⟩
      by_cases hj_lt : j < m
      · obtain ⟨hxpm_pj, hxpm_qj, hxqm_pj, hxqm_qj⟩ :=
          oscInner_mul_X_eq_zero_of_lt hω ih_k (by omega : j + 1 < k)
        have ihm := (ih m (by omega)).1 j hj_lt; have ihk := ih_k j (by omega)
        exact ⟨by rw [oscInner_oscBasisP_succ_succ_eval m (continuous_oscBasisP ω j),
              hxpm_pj, ihk.2.2.1, ihm.1]; ring,
          by rw [oscInner_oscBasisP_succ_succ_eval m (continuous_oscBasisQ ω j),
              hxpm_qj, ihk.2.2.2, ihm.2.1]; ring,
          by rw [oscInner_oscBasisQ_succ_succ_eval m (continuous_oscBasisP ω j),
              hxqm_pj, ihk.1, ihm.2.2.1]; ring,
          by rw [oscInner_oscBasisQ_succ_succ_eval m (continuous_oscBasisQ ω j),
              hxqm_qj, ihk.2.1, ihm.2.2.2]; ring⟩
      · rcases (by omega : j = m ∨ j = m + 1) with rfl | rfl
        · exact ⟨hP_pp, hP_qp, hQ_pp, hQ_qp⟩
        · exact ⟨hP_pm, hP_qm, hQ_pm, hQ_qm⟩

/-- Pairwise orthogonality of `oscBasisP ω` whenever `ω ≠ 0` and `Real.sin ω = 0`. -/
theorem oscInner_oscBasisP_eq_zero {ω : ℝ} (hω : ω ≠ 0) (hsin : Real.sin ω = 0)
    {j k : ℕ} (hjk : j ≠ k) : oscInner (oscBasisP ω j) (oscBasisP ω k) = 0 := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · rw [oscInner_comm]; exact ((oscInner_oscBasisPQ_strong_ind hω hsin k).1 j hlt).1
  · exact ((oscInner_oscBasisPQ_strong_ind hω hsin j).1 k hgt).1

/-- Pairwise orthogonality of `oscBasisQ ω` whenever `ω ≠ 0` and `Real.sin ω = 0`. -/
theorem oscInner_oscBasisQ_eq_zero {ω : ℝ} (hω : ω ≠ 0) (hsin : Real.sin ω = 0)
    {j k : ℕ} (hjk : j ≠ k) : oscInner (oscBasisQ ω j) (oscBasisQ ω k) = 0 := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · rw [oscInner_comm]; exact ((oscInner_oscBasisPQ_strong_ind hω hsin k).1 j hlt).2.2.2
  · exact ((oscInner_oscBasisPQ_strong_ind hω hsin j).1 k hgt).2.2.2

/-- Mutual orthogonality between `oscBasisP ω` and `oscBasisQ ω` whenever `ω ≠ 0` and
`Real.sin ω = 0`. -/
theorem oscInner_oscBasisP_oscBasisQ {ω : ℝ} (hω : ω ≠ 0) (hsin : Real.sin ω = 0) (j k : ℕ) :
    oscInner (oscBasisP ω j) (oscBasisQ ω k) = 0 := by
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · rw [oscInner_comm]; exact ((oscInner_oscBasisPQ_strong_ind hω hsin k).1 j hlt).2.2.1
  · exact (oscInner_oscBasisPQ_strong_ind hω hsin j).2
  · exact ((oscInner_oscBasisPQ_strong_ind hω hsin j).1 k hgt).2.1

/-- Orthogonality of the interleaved `oscPairedBasis` for `ω = 2 * π * m` (`m : ℤ`, `m ≠ 0`). -/
theorem oscInner_oscPairedBasis_eq_zero_of_two_pi_mul_int {m : ℤ} (hm : m ≠ 0)
    (N : ℕ) {i j : Fin (2 * (N + 1))} (hij : i ≠ j) :
    let ω : ℝ := 2 * π * (m : ℝ)
    have hω : ω ≠ 0 := mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hm)
    oscInner (oscPairedBasis hω N i : ℝ → ℝ) (oscPairedBasis hω N j : ℝ → ℝ) = 0 := by
  intro ω hω
  have hsin : Real.sin ω = 0 := by
    rw [show ω = ((2 * m : ℤ) : ℝ) * π by push_cast [ω]; ring]
    exact Real.sin_int_mul_pi (2 * m)
  simp only [coe_oscPairedBasis]
  rcases Nat.even_or_odd' i.val with ⟨r, hr | hr⟩ <;>
    rcases Nat.even_or_odd' j.val with ⟨s, hs | hs⟩
  · have hrs : r ≠ s := fun h ↦ hij (Fin.ext (by omega))
    rw [show oscPairedFun ω i.val = oscBasisP ω r by ext x; simp [hr],
      show oscPairedFun ω j.val = oscBasisP ω s by ext x; simp [hs]]
    exact oscInner_oscBasisP_eq_zero hω hsin hrs
  · rw [show oscPairedFun ω i.val = oscBasisP ω r by ext x; simp [hr],
      show oscPairedFun ω j.val = oscBasisQ ω s by ext x; simp [hs]]
    exact oscInner_oscBasisP_oscBasisQ hω hsin r s
  · rw [show oscPairedFun ω i.val = oscBasisQ ω r by ext x; simp [hr],
      show oscPairedFun ω j.val = oscBasisP ω s by ext x; simp [hs], oscInner_comm]
    exact oscInner_oscBasisP_oscBasisQ hω hsin s r
  · have hrs : r ≠ s := fun h ↦ hij (Fin.ext (by omega))
    rw [show oscPairedFun ω i.val = oscBasisQ ω r by ext x; simp [hr],
      show oscPairedFun ω j.val = oscBasisQ ω s by ext x; simp [hs]]
    exact oscInner_oscBasisQ_eq_zero hω hsin hrs

/-- At resonant frequency $\omega = 2\pi m$ ($m \in \mathbb{Z} \setminus \{0\}$), every basis
element of `oscPairedBasis hω N` has strictly positive $L^2([-1, 1])$ self-inner product and
distinct basis elements are $L^2([-1, 1])$-orthogonal. -/
theorem oscPairedBasis_orthogonal_of_two_pi_mul_int {m : ℤ} (hm : m ≠ 0) (N : ℕ) :
    let ω : ℝ := 2 * π * (m : ℝ)
    have hω : ω ≠ 0 := mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hm)
    (∀ i : Fin (2 * (N + 1)),
        0 < oscInner (oscPairedBasis hω N i : ℝ → ℝ) (oscPairedBasis hω N i : ℝ → ℝ)) ∧
    (∀ ⦃i j : Fin (2 * (N + 1))⦄, i ≠ j →
      oscInner (oscPairedBasis hω N i : ℝ → ℝ) (oscPairedBasis hω N j : ℝ → ℝ) = 0) := by
  intro ω hω
  refine ⟨fun i ↦ ?_, fun i j hij ↦ oscInner_oscPairedBasis_eq_zero_of_two_pi_mul_int hm N hij⟩
  simp only [coe_oscPairedBasis]
  rcases Nat.even_or_odd' i.val with ⟨r, hr | hr⟩
  · rw [show oscPairedFun ω i.val = oscBasisP ω r by ext x; simp [hr]]
    exact oscInner_oscBasisP_self_pos hω r
  · rw [show oscPairedFun ω i.val = oscBasisQ ω r by ext x; simp [hr]]
    exact oscInner_oscBasisQ_self_pos hω r

/-- Normalized orthonormal basis functions $\tilde{p}_k = p_k / \|p_k\|$. -/
def oscOrthonormalP (ω : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  oscBasisP ω k x / Real.sqrt (oscInner (oscBasisP ω k) (oscBasisP ω k))

/-- Normalized orthonormal basis functions $\tilde{q}_k = q_k / \|q_k\|$. -/
def oscOrthonormalQ (ω : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  oscBasisQ ω k x / Real.sqrt (oscInner (oscBasisQ ω k) (oscBasisQ ω k))

lemma oscOrthonormalP_def (ω : ℝ) (k : ℕ) :
    oscOrthonormalP ω k =
      fun x ↦ oscBasisP ω k x / Real.sqrt (oscInner (oscBasisP ω k) (oscBasisP ω k)) := by rfl

lemma oscOrthonormalQ_def (ω : ℝ) (k : ℕ) :
    oscOrthonormalQ ω k =
      fun x ↦ oscBasisQ ω k x / Real.sqrt (oscInner (oscBasisQ ω k) (oscBasisQ ω k)) := by rfl

@[simp, grind =]
lemma oscOrthonormalP_apply (ω : ℝ) (k : ℕ) (x : ℝ) :
    oscOrthonormalP ω k x =
      oscBasisP ω k x / Real.sqrt (oscInner (oscBasisP ω k) (oscBasisP ω k)) := by rfl

@[simp, grind =]
lemma oscOrthonormalQ_apply (ω : ℝ) (k : ℕ) (x : ℝ) :
    oscOrthonormalQ ω k x =
      oscBasisQ ω k x / Real.sqrt (oscInner (oscBasisQ ω k) (oscBasisQ ω k)) := by rfl

/-- Orthonormality of `oscOrthonormalP ω` whenever `ω ≠ 0` and `Real.sin ω = 0`. -/
theorem oscInner_oscOrthonormalP {ω : ℝ} (hω : ω ≠ 0) (hsin : Real.sin ω = 0) (j k : ℕ) :
    oscInner (oscOrthonormalP ω j) (oscOrthonormalP ω k) = if j = k then 1 else 0 := by
  have heq : oscInner (oscOrthonormalP ω j) (oscOrthonormalP ω k) =
      (Real.sqrt (oscInner (oscBasisP ω j) (oscBasisP ω j)) *
        Real.sqrt (oscInner (oscBasisP ω k) (oscBasisP ω k)))⁻¹ *
        oscInner (oscBasisP ω j) (oscBasisP ω k) := by
    rw [show oscOrthonormalP ω j = fun x ↦
        (Real.sqrt (oscInner (oscBasisP ω j) (oscBasisP ω j)))⁻¹ * oscBasisP ω j x by
          ext x; simp [oscOrthonormalP_apply, div_eq_inv_mul],
      show oscOrthonormalP ω k = fun x ↦
        (Real.sqrt (oscInner (oscBasisP ω k) (oscBasisP ω k)))⁻¹ * oscBasisP ω k x by
          ext x; simp [oscOrthonormalP_apply, div_eq_inv_mul],
      oscInner_smul_left, oscInner_smul_right]; ring
  rw [heq]; split_ifs with hjk
  · subst hjk; have hpos := oscInner_oscBasisP_self_pos hω j
    rw [Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [oscInner_oscBasisP_eq_zero hω hsin hjk, mul_zero]

/-- Orthonormality of `oscOrthonormalQ ω` whenever `ω ≠ 0` and `Real.sin ω = 0`. -/
theorem oscInner_oscOrthonormalQ {ω : ℝ} (hω : ω ≠ 0) (hsin : Real.sin ω = 0) (j k : ℕ) :
    oscInner (oscOrthonormalQ ω j) (oscOrthonormalQ ω k) = if j = k then 1 else 0 := by
  have heq : oscInner (oscOrthonormalQ ω j) (oscOrthonormalQ ω k) =
      (Real.sqrt (oscInner (oscBasisQ ω j) (oscBasisQ ω j)) *
        Real.sqrt (oscInner (oscBasisQ ω k) (oscBasisQ ω k)))⁻¹ *
        oscInner (oscBasisQ ω j) (oscBasisQ ω k) := by
    rw [show oscOrthonormalQ ω j = fun x ↦
        (Real.sqrt (oscInner (oscBasisQ ω j) (oscBasisQ ω j)))⁻¹ * oscBasisQ ω j x by
          ext x; simp [oscOrthonormalQ_apply, div_eq_inv_mul],
      show oscOrthonormalQ ω k = fun x ↦
        (Real.sqrt (oscInner (oscBasisQ ω k) (oscBasisQ ω k)))⁻¹ * oscBasisQ ω k x by
          ext x; simp [oscOrthonormalQ_apply, div_eq_inv_mul],
      oscInner_smul_left, oscInner_smul_right]; ring
  rw [heq]; split_ifs with hjk
  · subst hjk; have hpos := oscInner_oscBasisQ_self_pos hω j
    rw [Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [oscInner_oscBasisQ_eq_zero hω hsin hjk, mul_zero]

/-- Mutual orthogonality of `oscOrthonormalP ω` and `oscOrthonormalQ ω` whenever `ω ≠ 0` and
`Real.sin ω = 0`. -/
theorem oscInner_oscOrthonormalP_oscOrthonormalQ {ω : ℝ} (hω : ω ≠ 0) (hsin : Real.sin ω = 0)
    (j k : ℕ) : oscInner (oscOrthonormalP ω j) (oscOrthonormalQ ω k) = 0 := by
  rw [show oscOrthonormalP ω j = fun x ↦
      (Real.sqrt (oscInner (oscBasisP ω j) (oscBasisP ω j)))⁻¹ * oscBasisP ω j x by
        ext x; simp [oscOrthonormalP_apply, div_eq_inv_mul],
    show oscOrthonormalQ ω k = fun x ↦
      (Real.sqrt (oscInner (oscBasisQ ω k) (oscBasisQ ω k)))⁻¹ * oscBasisQ ω k x by
        ext x; simp [oscOrthonormalQ_apply, div_eq_inv_mul],
    oscInner_smul_left, oscInner_smul_right,
    oscInner_oscBasisP_oscBasisQ hω hsin j k, mul_zero, mul_zero]

/-- Sharpness witness showing that the simplified `k = 1` orthogonality
$\langle p_1, q_0 \rangle = 0$ fails at non-resonant frequency $\omega = 1$ ($\sin 1 \ne 0$). -/
theorem oscInner_oscBasisP_one_oscBasisQ_zero_ne_zero_of_one :
    oscInner (oscBasisP 1 1) (oscBasisQ 1 0) ≠ 0 := by
  have heq : (fun x : ℝ ↦ oscBasisP 1 1 x * oscBasisQ 1 0 x) =
      fun x ↦ x * ((1 / 2 : ℝ) * Real.sin (2 * x)) + (1 / 2 : ℝ) * Real.sin x ^ 2 := by
    ext x
    simp only [oscBasisP_one, oscBasisP_zero, oscBasisQ_zero, one_mul, Real.sin_two_mul]; ring
  rw [oscInner_def, heq, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦
        x * ((1 / 2 : ℝ) * Real.sin (2 * x))).intervalIntegrable (-1) 1)
      ((by fun_prop : Continuous fun x : ℝ ↦
        (1 / 2 : ℝ) * Real.sin x ^ 2).intervalIntegrable (-1) 1),
    intervalIntegral.integral_const_mul, integral_sin_sq]
  have hibp : ∫ x in (-1 : ℝ)..1, x * ((1 / 2 : ℝ) * Real.sin (2 * x)) =
      (Real.sin 2 - 2 * Real.cos 2) / 4 := by
    have hderiv_v : ∀ x ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -(1 / 4 : ℝ) * Real.cos (2 * t))
          ((1 / 2 : ℝ) * Real.sin (2 * x)) x := fun x _ ↦ by
      refine ((Real.hasDerivAt_cos (2 * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)) |>.const_mul
        (-(1 / 4 : ℝ))).congr_deriv ?_; ring
    have h0 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x : ℝ ↦ x) (u' := fun _ ↦ (1 : ℝ))
      (v := fun x : ℝ ↦ -(1 / 4 : ℝ) * Real.cos (2 * x))
      (v' := fun x : ℝ ↦ (1 / 2 : ℝ) * Real.sin (2 * x))
      (fun x _ ↦ hasDerivAt_id x) hderiv_v intervalIntegrable_const
      ((by fun_prop : Continuous fun x : ℝ ↦
        (1 / 2 : ℝ) * Real.sin (2 * x)).intervalIntegrable (-1) 1)
    have hint : ∫ x in (-1 : ℝ)..1, -(1 / 4 : ℝ) * Real.cos (2 * x) = -Real.sin 2 / 4 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ -(1 / 8 : ℝ) * Real.sin (2 * x))
        (f' := fun x : ℝ ↦ -(1 / 4 : ℝ) * Real.cos (2 * x)) (a := (-1 : ℝ)) (b := 1)
        (fun x _ ↦ by
          refine ((Real.hasDerivAt_sin (2 * x)).comp x
            (by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)) |>.const_mul
            (-(1 / (8 : ℝ)))).congr_deriv ?_; ring)
        ((by fun_prop : Continuous fun x : ℝ ↦
          -(1 / 4 : ℝ) * Real.cos (2 * x)).intervalIntegrable (-1) 1)
      rw [hftc, mul_one, show (2 : ℝ) * (-1 : ℝ) = -2 by ring, Real.sin_neg]; ring
    rw [h0]
    simp only [one_mul, mul_one, show (2 : ℝ) * (-1 : ℝ) = -2 by ring, Real.cos_neg] at hint ⊢
    rw [hint]; ring
  rw [hibp, Real.sin_neg, Real.cos_neg, show (2 : ℝ) = 2 * 1 by ring,
    Real.sin_two_mul, Real.cos_two_mul]
  have hval : (2 * Real.sin 1 * Real.cos 1 - 2 * 1 * (2 * Real.cos 1 ^ 2 - 1)) / 4 +
      1 / (2 * 1) * ((-Real.sin 1 * Real.cos 1 - Real.sin 1 * Real.cos 1 + 1 - -1) / (2 * 1)) =
      Real.sin 1 ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq (1 : ℝ); linarith [h1]
  rw [hval]
  exact pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne'

/-- Continuity of the normalized cosine-type basis functions `oscOrthonormalP ω k`. -/
theorem continuous_oscOrthonormalP (ω : ℝ) (k : ℕ) : Continuous (oscOrthonormalP ω k) := by
  rw [oscOrthonormalP_def]; exact (continuous_oscBasisP ω k).div_const _

/-- Continuity of the normalized sine-type basis functions `oscOrthonormalQ ω k`. -/
theorem continuous_oscOrthonormalQ (ω : ℝ) (k : ℕ) : Continuous (oscOrthonormalQ ω k) := by
  rw [oscOrthonormalQ_def]; exact (continuous_oscBasisQ ω k).div_const _

/-- Mathlib `Orthonormal ℝ` statement for the normalized cosine-type family `oscOrthonormalP ω`
in the Hilbert space `oscL2` whenever `ω ≠ 0` and `Real.sin ω = 0`. -/
theorem orthonormal_oscOrthonormalP {ω : ℝ} (hω : ω ≠ 0) (hsin : Real.sin ω = 0) :
    Orthonormal ℝ (fun k : ℕ ↦
      toOscL2 (oscOrthonormalP ω k) (continuous_oscOrthonormalP ω k).continuousOn) := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [← oscInner_eq_inner_toOscL2, oscInner_oscOrthonormalP hω hsin]

/-- Mathlib `Orthonormal ℝ` statement for the normalized sine-type family `oscOrthonormalQ ω`
in the Hilbert space `oscL2` whenever `ω ≠ 0` and `Real.sin ω = 0`. -/
theorem orthonormal_oscOrthonormalQ {ω : ℝ} (hω : ω ≠ 0) (hsin : Real.sin ω = 0) :
    Orthonormal ℝ (fun k : ℕ ↦
      toOscL2 (oscOrthonormalQ ω k) (continuous_oscOrthonormalQ ω k).continuousOn) := by
  rw [orthonormal_iff_ite]
  intro j k
  rw [← oscInner_eq_inner_toOscL2, oscInner_oscOrthonormalQ hω hsin]

/-- Non-vacuity witness instantiating `oscPairedBasis_orthogonal_of_two_pi_mul_int` at `m = 1`
and `N = 2` (a 6-dimensional resonant oscillatory subspace with `ω = 2π`). -/
theorem oscPairedBasis_orthonormal_two_pi_mul_int_witness :
    ∃ (m : ℤ) (hm : m ≠ 0) (N : ℕ), N = 2 ∧
      let ω : ℝ := 2 * π * (m : ℝ)
      have hω : ω ≠ 0 := mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hm)
      ∀ i j : Fin (2 * (N + 1)),
        (i ≠ j →
          oscInner (oscPairedBasis hω N i : ℝ → ℝ) (oscPairedBasis hω N j : ℝ → ℝ) = 0) ∧
        0 < oscInner (oscPairedBasis hω N i : ℝ → ℝ) (oscPairedBasis hω N i : ℝ → ℝ) := by
  refine ⟨1, by decide, 2, rfl, ?_⟩
  have h := oscPairedBasis_orthogonal_of_two_pi_mul_int (m := 1) (by decide) 2
  exact fun i j ↦ ⟨fun hij ↦ h.2 hij, h.1 i⟩

end ResonantOrthogonality

end Papers.arxiv_2301_07538
