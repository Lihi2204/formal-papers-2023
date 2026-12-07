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

import Papers.arxiv_2307_05549.Lemmas
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Theorem 3.1, Remark 3.1(iii), and Corollary 3.1

This module formalizes Theorem 3.1, Remark 3.1(iii), and Corollary 3.1 of
`arXiv:2307.05549v1`, characterizing finite-order transcendental entire solutions
`f : (Fin n → ℂ) → ℂ` of the Fermat-type difference equation
`a * (f z) ^ 2 + b * (eval z P) ^ 2 * (a₁ * f (z + c) + a₀ * f z) ^ 2 = eval z Q * exp (eval z g)`.

## Main declarations

* `Papers.arxiv_2307_05549.theorem31`: complete classification of finite-order transcendental
  entire solutions of equation (2.2) (`main.tex:342`) on $\mathbb{C}^n$, separating the
  non-constant exponent-difference branch (where `P` reduces to a nonzero constant and `f` is a
  two-term polynomial-exponential sum with `c`-shift-invariant coefficients and phases) from the
  constant exponent-difference branch (`f(z) = β(z) exp(L₂₁(z) + H₀(z))`).
* `Papers.arxiv_2307_05549.remark31_no_solution_of_diff`: non-existence of finite-order
  transcendental entire solutions when `a₁ = 1`, `a₀ = -1`, and `g = C (2 * k * π * I)`
  (Remark 3.1(iii) at `main.tex:386`).
* `Papers.arxiv_2307_05549.corollary31`: specialization of `theorem31` to $\mathbb{C}^2$
  (`Fin 2 → ℂ`) expressing `c`-shift-invariant polynomials in `s = c₂ z₁ - c₁ z₂`.

## Source correspondence

In `main.tex` (`arXiv:2307.05549v1`, Section 3 & Section 4.1):

* Theorem 3.1 (`main.tex:363-377`): `theorem31`.
* Remark 3.1(iii) (`main.tex:386`): `remark31_no_solution_of_diff`.
* Corollary 3.1 (`main.tex:417-431`): `corollary31`.

## Formalization Notes

In `main.tex` (Theorem 3.1 at `main.tex:363-377`), the statement places the reduction of `P(z)`
to a nonzero constant before the disjunction between forms (i) and (ii), omits `a₁ ≠ 0`, omits
the `c`-shift-invariant exponent remainder and polynomiality of `β(z)` in form (ii), and
writes `c`-shift-invariant polynomials as univariate polynomials `H(s)` in a single linear form
`s` (which holds for `n = 2` in `corollary31` but fails for `n ≥ 3`). In Case (ii) (`h₂ - h₁`
constant), `P(z)` need not be constant (see `Papers.arxiv_2307_05549.Errata`). `theorem31`
states the exact Case (i) / Case (ii) dichotomy proved in Section 4.1 (`main.tex:712-813`) using
`IsShiftInvariant c` for arbitrary `n`.
-/

public section

namespace Papers.arxiv_2307_05549

open Complex MvPolynomial

private lemma exists_complex_sq (a : ℂ) : ∃ x : ℂ, x ^ 2 = a := by
  have hdeg : 0 < (Polynomial.X ^ 2 - Polynomial.C a : Polynomial ℂ).degree := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num) a]
    norm_num
  obtain ⟨x, hx⟩ := Complex.exists_root hdeg
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hx
  exact ⟨x, hx⟩

private lemma isFiniteMvOrder_eq31_branch {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hfin : IsFiniteMvOrder f) (c : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ)
    (sa sb a₁ a₀ sgn : ℂ) :
    IsFiniteMvOrder
      (fun z : Fin n → ℂ ↦
        sa * f z + sgn * (I * sb) * (eval z P * (a₁ * f (z + c) + a₀ * f z))) :=
  (isFiniteMvOrder_const sa |>.mul hfin).add
    ((isFiniteMvOrder_const (sgn * (I * sb))).mul
      ((isFiniteMvOrder_mvPolynomial_eval P).mul
        ((isFiniteMvOrder_const a₁ |>.mul
          (by simpa only [add_comm] using hfin.comp_add c)).add
          (isFiniteMvOrder_const a₀ |>.mul hfin))))

private lemma eq31_branch_prod_eq {n : ℕ} {a b a₁ a₀ sa sb : ℂ}
    (hsa : sa ^ 2 = a) (hsb : sb ^ 2 = b)
    (c : Fin n → ℂ) (P Q g : MvPolynomial (Fin n) ℂ) (f : (Fin n → ℂ) → ℂ)
    (heq : SatisfiesEq31 n a b a₁ a₀ c P Q g f) (z : Fin n → ℂ) :
    (sa * f z + I * sb * (eval z P * (a₁ * f (z + c) + a₀ * f z))) *
      (sa * f z - I * sb * (eval z P * (a₁ * f (z + c) + a₀ * f z))) =
    eval z Q * exp (eval z g) := by
  calc (sa * f z + I * sb * (eval z P * (a₁ * f (z + c) + a₀ * f z))) *
        (sa * f z - I * sb * (eval z P * (a₁ * f (z + c) + a₀ * f z)))
      = a * (f z) ^ 2 + b * (eval z P * (a₁ * f (z + c) + a₀ * f z)) ^ 2 :=
        binomial_factor_of_sq hsa hsb
    _ = a * (f z) ^ 2 + b * (eval z P) ^ 2 * (a₁ * f (z + c) + a₀ * f z) ^ 2 := by ring
    _ = eval z Q * exp (eval z g) := heq.apply z

private lemma eq31_three_term_identity {n : ℕ} {sa sb a₁ a₀ : ℂ} (hsa : sa ≠ 0) (hsb : sb ≠ 0)
    {c : Fin n → ℂ} {P Q₁ Q₂ h₁ h₂ : MvPolynomial (Fin n) ℂ} {f : (Fin n → ℂ) → ℂ}
    (hU : ∀ z, sa * f z + I * sb * (eval z P * (a₁ * f (z + c) + a₀ * f z)) =
      eval z Q₁ * exp (eval z h₁))
    (hV : ∀ z, sa * f z - I * sb * (eval z P * (a₁ * f (z + c) + a₀ * f z)) =
      eval z Q₂ * exp (eval z h₂))
    (z : Fin n → ℂ) :
    eval z (C (a₁ * I * sb) * P * shiftAlgEquiv c Q₁) *
        exp (eval z (shiftAlgEquiv c h₁ - h₁)) +
      eval z (C (a₁ * I * sb) * P * shiftAlgEquiv c Q₂) *
        exp (eval z (shiftAlgEquiv c h₂ - h₁)) +
      eval z ((C sa + C (a₀ * I * sb) * P) * Q₂) *
        exp (eval z (h₂ - h₁)) =
    eval z ((C sa - C (a₀ * I * sb) * P) * Q₁) := by
  have hsolve_z := binomial_solve_UV hsa hsb (hU z) (hV z)
  have hsolve_zc := binomial_solve_UV hsa hsb (hU (z + c)) (hV (z + c))
  have hf_z : f z = (eval z Q₁ * exp (eval z h₁) + eval z Q₂ * exp (eval z h₂)) / (2 * sa) :=
    hsolve_z.1
  have hf_zc : f (z + c) =
      (eval (z + c) Q₁ * exp (eval (z + c) h₁) + eval (z + c) Q₂ * exp (eval (z + c) h₂)) /
        (2 * sa) := hsolve_zc.1
  have hL_z : eval z P * (a₁ * f (z + c) + a₀ * f z) =
      (eval z Q₁ * exp (eval z h₁) - eval z Q₂ * exp (eval z h₂)) / (2 * I * sb) :=
    hsolve_z.2
  have h2sa : (2 * sa : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hsa
  have h2Isb : (2 * I * sb : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hsb
  have hcleared :
      eval z P * (a₁ * (eval (z + c) Q₁ * exp (eval (z + c) h₁) +
          eval (z + c) Q₂ * exp (eval (z + c) h₂)) +
        a₀ * (eval z Q₁ * exp (eval z h₁) + eval z Q₂ * exp (eval z h₂))) * (I * sb) =
      (eval z Q₁ * exp (eval z h₁) - eval z Q₂ * exp (eval z h₂)) * sa := by
    have h1 := congrArg (fun w : ℂ ↦ w * (2 * sa * (I * sb))) hL_z
    rw [hf_zc, hf_z] at h1
    have hL_simp :
        eval z P *
          (a₁ * ((eval (z + c) Q₁ * exp (eval (z + c) h₁) +
              eval (z + c) Q₂ * exp (eval (z + c) h₂)) / (2 * sa)) +
            a₀ * ((eval z Q₁ * exp (eval z h₁) + eval z Q₂ * exp (eval z h₂)) / (2 * sa))) *
          (2 * sa * (I * sb)) =
        eval z P *
          (a₁ * (eval (z + c) Q₁ * exp (eval (z + c) h₁) +
              eval (z + c) Q₂ * exp (eval (z + c) h₂)) +
            a₀ * (eval z Q₁ * exp (eval z h₁) + eval z Q₂ * exp (eval z h₂))) * (I * sb) := by
      field_simp [h2sa]
    have hR_simp :
        (eval z Q₁ * exp (eval z h₁) - eval z Q₂ * exp (eval z h₂)) / (2 * I * sb) *
          (2 * sa * (I * sb)) =
        (eval z Q₁ * exp (eval z h₁) - eval z Q₂ * exp (eval z h₂)) * sa := by
      field_simp [h2Isb]
    rw [hL_simp, hR_simp] at h1
    exact h1
  simp only [map_add, map_mul, map_sub, eval_C, eval_shiftAlgEquiv, exp_sub, div_eq_mul_inv]
  have hshifted :
      eval z P *
        (a₁ * (eval (z + c) Q₁ * (exp (eval (z + c) h₁) * (exp (eval z h₁))⁻¹) +
            eval (z + c) Q₂ * (exp (eval (z + c) h₂) * (exp (eval z h₁))⁻¹)) +
          a₀ * (eval z Q₁ * (exp (eval z h₁) * (exp (eval z h₁))⁻¹) +
            eval z Q₂ * (exp (eval z h₂) * (exp (eval z h₁))⁻¹))) * (I * sb) =
      ((eval z Q₁ * exp (eval z h₁) - eval z Q₂ * exp (eval z h₂)) * sa) *
        (exp (eval z h₁))⁻¹ := by
    calc _ = (eval z P * (a₁ * (eval (z + c) Q₁ * exp (eval (z + c) h₁) +
            eval (z + c) Q₂ * exp (eval (z + c) h₂)) +
          a₀ * (eval z Q₁ * exp (eval z h₁) + eval z Q₂ * exp (eval z h₂))) * (I * sb)) *
          (exp (eval z h₁))⁻¹ := by ring
      _ = _ := by rw [hcleared]
  have h1 : ((eval z Q₁ * exp (eval z h₁) - eval z Q₂ * exp (eval z h₂)) * sa) *
      (exp (eval z h₁))⁻¹ =
      eval z Q₁ * sa - eval z Q₂ * sa * (exp (eval z h₂) * (exp (eval z h₁))⁻¹) := by
    calc ((eval z Q₁ * exp (eval z h₁) - eval z Q₂ * exp (eval z h₂)) * sa) *
          (exp (eval z h₁))⁻¹
        = eval z Q₁ * sa * (exp (eval z h₁) * (exp (eval z h₁))⁻¹) -
            eval z Q₂ * sa * (exp (eval z h₂) * (exp (eval z h₁))⁻¹) := by ring
      _ = eval z Q₁ * sa - eval z Q₂ * sa * (exp (eval z h₂) * (exp (eval z h₁))⁻¹) := by
            rw [mul_inv_cancel₀ (exp_ne_zero _), mul_one]
  rw [mul_inv_cancel₀ (exp_ne_zero _), h1] at hshifted
  linear_combination hshifted

private lemma not_three_term_zero_sum_of_nonconst {n : ℕ}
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
    intro z
    rw [Fin.sum_univ_three]
    simpa [Pv, gv] using hsum z
  have hno_single : ∀ i : Fin 3,
      ∃ j : Fin 3, j ≠ i ∧ ∃ c₀ : ℂ, gv j - gv i = C c₀ := by
    intro i
    by_contra hnone; push Not at hnone
    have h0 := sum_eq_zero_of_sum_mvPolynomial_eval_mul_exp_eq_zero_of_mem_iff
      hsum3 i (t := {i}) (fun j ↦ by
        refine ⟨fun hj ↦ ?_, fun ⟨_, c₀, hc₀⟩ ↦ ?_⟩
        · rw [Finset.mem_singleton.mp hj]; exact ⟨Finset.mem_univ i, 0, by simp⟩
        · by_cases hji : j = i
          · exact Finset.mem_singleton.mpr hji
          · exact False.elim (hnone j hji c₀ hc₀)) 0
    rw [Finset.sum_singleton] at h0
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

/-- **Theorem 3.1 (`main.tex:363-377`, Ahamed–Mandal 2023).**
Let `c ∈ ℂⁿ \ {0}`, `a * b ≠ 0`, `a₁ ≠ 0`, and `P, Q, g ∈ ℂ[z₁, ..., zₙ]` with `P ≠ 0` and
`Q ≠ 0`. If `f : (Fin n → ℂ) → ℂ` is a transcendental entire function of finite multivariate
order satisfying `SatisfiesEq31 n a b a₁ a₀ c P Q g f`, then either:
1. `P` reduces to a nonzero constant `p₀ = sa / (I * sb * (a₀ + a₁ * exp (L₁(c))))`
   (`sa² = a`, `sb² = b`), `g = linForm (α + β) + ψ + C K` with `ψ` `c`-shift-invariant,
   and `f(z) = (Q₁(z) exp(L₁(z) + ψ₁(z) + k₁) + Q₂(z) exp(L₂(z) + ψ₂(z) + k₂)) / (2 * sa)` where
   `Q₁, Q₂` are `c`-shift-invariant nonzero polynomials with `Q₁ * Q₂ = Q` and `ψ₁, ψ₂` are
   `c`-shift-invariant polynomials; or
2. `f(z) = βpoly(z) * exp(L₂₁(z) + H₀(z))` and `g = 2 • (linForm γ + H₀) + C B` for a nonzero
   polynomial `βpoly` satisfying
   `a * βpoly(z)² + b * P(z)² * (a₁ * βpoly(z + c) * exp(L₂₁(c)) + a₀ * βpoly(z))² = exp(B) * Q(z)`
   and a `c`-shift-invariant polynomial `H₀` (`H₀ = 0` when `n = 1`). -/
theorem theorem31 {n : ℕ} {a b a₁ a₀ : ℂ} {c : Fin n → ℂ} (hc : c ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (ha₁ : a₁ ≠ 0)
    {P Q g : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    {f : (Fin n → ℂ) → ℂ} (htrans : IsTranscendentalMvEntire f) (hfin : IsFiniteMvOrder f)
    (heq : SatisfiesEq31 n a b a₁ a₀ c P Q g f) :
    ∃ sa sb : ℂ, sa ^ 2 = a ∧ sb ^ 2 = b ∧
      ((∃ (p₀ : ℂ) (α β m₁ m₂ : Fin n → ℂ)
          (ψ ψ₁ ψ₂ H₁ H₂ : MvPolynomial (Fin n) ℂ) (K k₁ k₂ B₁ B₂ : ℂ),
        p₀ ≠ 0 ∧ P = C p₀ ∧
        a₀ + a₁ * exp (∑ i, α i * c i) ≠ 0 ∧
        p₀ = sa / (I * sb * (a₀ + a₁ * exp (∑ i, α i * c i))) ∧
        a₀ + a₁ * exp (∑ i, β i * c i) ≠ 0 ∧
        p₀ = -sa / (I * sb * (a₀ + a₁ * exp (∑ i, β i * c i))) ∧
        ψ.IsShiftInvariant c ∧ ψ₁.IsShiftInvariant c ∧ ψ₂.IsShiftInvariant c ∧
        H₁.IsShiftInvariant c ∧ H₂.IsShiftInvariant c ∧
        (∑ i, m₁ i * c i = 0) ∧ (∑ i, m₂ i * c i = 0) ∧
        g = linForm (α + β) + ψ + C K ∧
        (linForm m₁ + H₁ + C B₁) ≠ 0 ∧ (linForm m₂ + H₂ + C B₂) ≠ 0 ∧
        (linForm m₁ + H₁ + C B₁) * (linForm m₂ + H₂ + C B₂) = Q ∧
        ∀ z : Fin n → ℂ,
          f z = (eval z (linForm m₁ + H₁ + C B₁) *
              exp (eval z (linForm α + ψ₁ + C k₁)) +
            eval z (linForm m₂ + H₂ + C B₂) *
              exp (eval z (linForm β + ψ₂ + C k₂))) / (2 * sa)) ∨
      (∃ (βpoly H₀ : MvPolynomial (Fin n) ℂ) (γ : Fin n → ℂ) (B : ℂ),
        βpoly ≠ 0 ∧ H₀.IsShiftInvariant c ∧ eval 0 H₀ = 0 ∧
        g = (2 : ℂ) • (linForm γ + H₀) + C B ∧
        (∀ z : Fin n → ℂ, f z = eval z βpoly * exp (eval z (linForm γ + H₀))) ∧
        (∀ z : Fin n → ℂ,
          a * (eval z βpoly) ^ 2 +
            b * (eval z P) ^ 2 *
              (a₁ * eval (z + c) βpoly * exp (∑ i, γ i * c i) + a₀ * eval z βpoly) ^ 2 =
          exp B * eval z Q))) := by
  obtain ⟨sa, hsa⟩ := exists_complex_sq a
  obtain ⟨sb, hsb⟩ := exists_complex_sq b
  have hsa_ne : sa ≠ 0 := fun h ↦ ha (by rw [← hsa, h]; ring)
  have hsb_ne : sb ≠ 0 := fun h ↦ hb (by rw [← hsb, h]; ring)
  obtain ⟨hf_diff, hf_nonpoly⟩ := isTranscendentalMvEntire_def.mp htrans
  let U : (Fin n → ℂ) → ℂ :=
    fun z ↦ sa * f z + I * sb * (eval z P * (a₁ * f (z + c) + a₀ * f z))
  let V : (Fin n → ℂ) → ℂ :=
    fun z ↦ sa * f z - I * sb * (eval z P * (a₁ * f (z + c) + a₀ * f z))
  have hP_term : Differentiable ℂ (fun z : Fin n → ℂ ↦ eval z P * (a₁ * f (z + c) + a₀ * f z)) :=
    (differentiable_mvPolynomial_eval P).mul
      (((hf_diff.comp (differentiable_id.add_const c)).const_mul a₁).add
        (hf_diff.const_mul a₀))
  have hU_diff : Differentiable ℂ U :=
    (hf_diff.const_mul sa).add (hP_term.const_mul (I * sb))
  have hV_diff : Differentiable ℂ V :=
    (hf_diff.const_mul sa).sub (hP_term.const_mul (I * sb))
  have hU_fin : IsFiniteMvOrder U := by
    simpa [U] using isFiniteMvOrder_eq31_branch hfin c P sa sb a₁ a₀ 1
  have hV_fin : IsFiniteMvOrder V := by
    have h1 := isFiniteMvOrder_eq31_branch hfin c P sa sb a₁ a₀ (-1)
    convert h1 using 2; ring
  obtain ⟨Q₁, Q₂, h₁, h₂, hQ₁Q₂, hh₁h₂, hU_fac, hV_fac⟩ :=
    lemma41_finite_order_product_factor hU_diff hV_diff hU_fin hV_fin hQ
      (eq31_branch_prod_eq hsa hsb c P Q g f heq)
  have hQ₁_ne : Q₁ ≠ 0 := left_ne_zero_of_mul (hQ₁Q₂.symm ▸ hQ)
  have hQ₂_ne : Q₂ ≠ 0 := right_ne_zero_of_mul (hQ₁Q₂.symm ▸ hQ)
  have hf_rep : ∀ z, f z = (eval z Q₁ * exp (eval z h₁) + eval z Q₂ * exp (eval z h₂)) / (2 * sa) :=
    fun z ↦ (binomial_solve_UV hsa_ne hsb_ne (hU_fac z) (hV_fac z)).1
  let D : MvPolynomial (Fin n) ℂ := (C sa - C (a₀ * I * sb) * P) * Q₁
  let N₁ : MvPolynomial (Fin n) ℂ := C (a₁ * I * sb) * P * shiftAlgEquiv c Q₁
  let N₂ : MvPolynomial (Fin n) ℂ := C (a₁ * I * sb) * P * shiftAlgEquiv c Q₂
  let N₃ : MvPolynomial (Fin n) ℂ := (C sa + C (a₀ * I * sb) * P) * Q₂
  let d₁ : MvPolynomial (Fin n) ℂ := shiftAlgEquiv c h₁ - h₁
  let d₂ : MvPolynomial (Fin n) ℂ := shiftAlgEquiv c h₂ - h₁
  let d₃ : MvPolynomial (Fin n) ℂ := h₂ - h₁
  have hunit3 : ∀ z, eval z N₁ * exp (eval z d₁) + eval z N₂ * exp (eval z d₂) +
      eval z N₃ * exp (eval z d₃) = eval z D :=
    eq31_three_term_identity hsa_ne hsb_ne hU_fac hV_fac
  refine ⟨sa, sb, hsa, hsb, ?_⟩
  by_cases hd₃_const : ∃ c₀ : ℂ, d₃ = C c₀
  · -- Case (ii): `h₂ - h₁ = C c₀` is constant.
    right
    obtain ⟨c₀, hc₀⟩ := hd₃_const
    have hh₂_eq : h₂ = h₁ + C c₀ := eq_add_of_sub_eq' hc₀
    let βraw : MvPolynomial (Fin n) ℂ := Q₁ + C (exp c₀) * Q₂
    have hβraw_ne : βraw ≠ 0 := by
      intro h0
      apply hf_nonpoly 0
      ext z
      have hz0 := congrArg (eval z) h0
      simp only [βraw, map_add, map_mul, eval_C, map_zero] at hz0
      rw [hf_rep z, hh₂_eq, map_add, eval_C, exp_add]
      have hnum : eval z Q₁ * exp (eval z h₁) +
          eval z Q₂ * (exp (eval z h₁) * exp c₀) =
          (eval z Q₁ + exp c₀ * eval z Q₂) * exp (eval z h₁) := by ring
      rw [hnum, hz0, zero_mul, zero_div, map_zero]
    have hd₂_eq : d₂ = d₁ + C c₀ := by
      simp only [d₂, d₁, hh₂_eq, map_add, shiftAlgEquiv_C]; ring
    have hcomb : ∀ z, eval z (C (a₁ * I * sb) * P * shiftAlgEquiv c βraw) * exp (eval z d₁) =
        eval z (C sa * (Q₁ - C (exp c₀) * Q₂) - C (a₀ * I * sb) * P * βraw) := by
      intro z
      have hz := hunit3 z
      rw [hd₂_eq, hc₀] at hz
      simp only [N₁, N₂, N₃, D, βraw, map_add, map_sub, map_mul, shiftAlgEquiv_C, eval_C,
        exp_add] at hz ⊢
      linear_combination hz
    have hL_ne : C (a₁ * I * sb) * P * shiftAlgEquiv c βraw ≠ 0 :=
      mul_ne_zero (mul_ne_zero (C_ne_zero.mpr
        (mul_ne_zero (mul_ne_zero ha₁ I_ne_zero) hsb_ne)) hP)
        (fun h ↦ hβraw_ne ((shiftAlgEquiv c).injective (by simpa using h)))
    obtain ⟨η, hη⟩ := eq_C_of_eval_mul_exp_eq_eval hL_ne hcomb
    obtain ⟨γ, H₀, k₃, hH₀_inv, hH₀_zero, _, hh₁_dec⟩ :=
      exists_linForm_add_isShiftInvariant_add_C_of_forall_eval_sub_eq_const hc
        (fun z ↦ by
          have hz := congrArg (eval z) hη
          simpa [d₁, eval_shiftAlgEquiv, eval_C] using hz)
    let βpoly : MvPolynomial (Fin n) ℂ := C ((2 * sa)⁻¹ * exp k₃) * βraw
    have hβpoly_ne : βpoly ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero hsa_ne))
        (exp_ne_zero _))) hβraw_ne
    have hf_form : ∀ z, f z = eval z βpoly * exp (eval z (linForm γ + H₀)) := by
      intro z
      rw [hf_rep z, hh₂_eq, hh₁_dec]
      simp only [βpoly, βraw, map_add, map_mul, eval_C, exp_add, div_eq_inv_mul]
      ring
    let B : ℂ := 2 * k₃ + c₀
    have hg_form : g = (2 : ℂ) • (linForm γ + H₀) + C B := by
      rw [← hh₁h₂, hh₂_eq, hh₁_dec]
      simp only [B, Algebra.smul_def, algebraMap_eq, map_add, map_mul, map_ofNat]
      ring
    refine ⟨βpoly, H₀, γ, B, hβpoly_ne, hH₀_inv, hH₀_zero, hg_form, hf_form, fun z ↦ ?_⟩
    have hsol := heq.apply z
    have hlin_zc :
        eval (z + c) (linForm γ + H₀) = eval z (linForm γ + H₀) + ∑ i, γ i * c i := by
      simp only [map_add, eval_linForm, isShiftInvariant_iff_forall_eval.mp hH₀_inv z,
        Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    have hexp_sq : (exp (eval z (linForm γ + H₀))) ^ 2 =
        exp (2 * eval z (linForm γ + H₀)) := by
      rw [sq, ← exp_add, two_mul]
    rw [hf_form z, hf_form (z + c), hlin_zc, exp_add, hg_form] at hsol
    have h_eq_mul :
        (a * (eval z βpoly) ^ 2 +
          b * (eval z P) ^ 2 *
            (a₁ * eval (z + c) βpoly * exp (∑ i, γ i * c i) + a₀ * eval z βpoly) ^ 2) *
          exp (2 * eval z (linForm γ + H₀)) =
        (exp B * eval z Q) * exp (2 * eval z (linForm γ + H₀)) := by
      calc (a * (eval z βpoly) ^ 2 +
            b * (eval z P) ^ 2 *
              (a₁ * eval (z + c) βpoly * exp (∑ i, γ i * c i) + a₀ * eval z βpoly) ^ 2) *
            exp (2 * eval z (linForm γ + H₀))
          = a * (eval z βpoly * exp (eval z (linForm γ + H₀))) ^ 2 +
              b * (eval z P) ^ 2 *
                (a₁ * (eval (z + c) βpoly *
                  (exp (eval z (linForm γ + H₀)) * exp (∑ i, γ i * c i))) +
                  a₀ * (eval z βpoly * exp (eval z (linForm γ + H₀)))) ^ 2 := by
              rw [← hexp_sq]; ring
        _ = eval z Q * exp (eval z ((2 : ℂ) • (linForm γ + H₀) + C B)) := hsol
        _ = (exp B * eval z Q) * exp (2 * eval z (linForm γ + H₀)) := by
              simp only [Algebra.smul_def, algebraMap_eq, map_add, map_mul, eval_C, exp_add]
              ring
    exact mul_right_cancel₀ (exp_ne_zero _) h_eq_mul
  · -- Case (i): `d₃ = h₂ - h₁` is non-constant.
    left
    have hN₁_ne : N₁ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (C_ne_zero.mpr
        (mul_ne_zero (mul_ne_zero ha₁ I_ne_zero) hsb_ne)) hP)
        (fun h ↦ hQ₁_ne ((shiftAlgEquiv c).injective (by simpa using h)))
    have hN₂_ne : N₂ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (C_ne_zero.mpr
        (mul_ne_zero (mul_ne_zero ha₁ I_ne_zero) hsb_ne)) hP)
        (fun h ↦ hQ₂_ne ((shiftAlgEquiv c).injective (by simpa using h)))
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
    have hD_ne : D ≠ 0 := by
      intro hD0
      have hCP : C sa - C (a₀ * I * sb) * P = 0 :=
        (mul_eq_zero.mp hD0).resolve_right hQ₁_ne
      have hN₃_0 : N₃ ≠ 0 := by
        have hsumP : C sa + C (a₀ * I * sb) * P = C (2 * sa) := by
          have h1 : C (a₀ * I * sb) * P = C sa := (sub_eq_zero.mp hCP).symm
          rw [h1, map_mul, map_ofNat]; ring
        simp only [N₃, hsumP]
        exact mul_ne_zero (C_ne_zero.mpr (mul_ne_zero two_ne_zero hsa_ne)) hQ₂_ne
      exact not_three_term_zero_sum_of_nonconst hN₁_ne hN₂_ne hN₃_0
        (fun c₀ h ↦ hd₃_const ⟨c₀, h⟩) hd₂₁_nonconst
        (fun z ↦ by have hz := hunit3 z; rw [hD0, map_zero] at hz; exact hz)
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
    · obtain ⟨α, ψ₁, k₁, hψ₁_inv, _, hα_sum, hh₁_dec⟩ :=
        exists_linForm_add_isShiftInvariant_add_C_of_forall_eval_sub_eq_const hc
          (fun z ↦ by
            have hz := congrArg (eval z) hξ₁
            simpa [d₁, eval_shiftAlgEquiv, eval_C] using hz)
      obtain ⟨β, ψ₂, k₂, hψ₂_inv, _, hβ_sum, hh₂_dec⟩ :=
        exists_linForm_add_isShiftInvariant_add_C_of_forall_eval_sub_eq_const hc
          (fun z ↦ by
            have hz := congrArg (eval z) hξ₂
            have hd₂₃ : d₂ - d₃ = shiftAlgEquiv c h₂ - h₂ := by simp only [d₂, d₃]; ring
            rw [hd₂₃] at hz
            simpa [eval_shiftAlgEquiv, eval_C] using hz)
      have hd₁_val : d₁ = C (∑ i, α i * c i) := by rw [hξ₁, hα_sum]
      have hd₂₃_val : d₂ - d₃ = C (∑ i, β i * c i) := by rw [hξ₂, hβ_sum]
      have hpoly1 : (C (a₁ * exp (∑ i, α i * c i) * I * sb) * P) * shiftAlgEquiv c Q₁ =
          (C sa - C (a₀ * I * sb) * P) * Q₁ := by
        refine MvPolynomial.funext fun z ↦ ?_
        have hz := hN₁_eq z
        rw [hd₁_val] at hz
        simp only [N₁, D, map_mul, map_sub, eval_C] at hz ⊢
        linear_combination hz
      have hpoly2 : (C (a₁ * exp (∑ i, β i * c i) * I * sb) * P) * shiftAlgEquiv c Q₂ =
          (C (-sa) - C (a₀ * I * sb) * P) * Q₂ := by
        refine MvPolynomial.funext fun z ↦ ?_
        have hz := congrArg (fun w : ℂ ↦ w * exp (-eval z d₃)) (hN₂_eq z)
        rw [add_mul, zero_mul, mul_assoc, ← exp_add, ← sub_eq_add_neg, ← map_sub, hd₂₃_val,
          mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at hz
        simp only [N₂, N₃, map_mul, map_add, map_sub, map_neg, eval_C] at hz ⊢
        linear_combination hz
      have hα_coeff : a₁ * exp (∑ i, α i * c i) * I * sb ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero ha₁ (exp_ne_zero _)) I_ne_zero) hsb_ne
      have hβ_coeff : a₁ * exp (∑ i, β i * c i) * I * sb ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero ha₁ (exp_ne_zero _)) I_ne_zero) hsb_ne
      have hpair :
          (a₁ * exp (∑ i, α i * c i) * I * sb + a₀ * I * sb ≠ 0) ∧
          (a₁ * exp (∑ i, β i * c i) * I * sb + a₀ * I * sb ≠ 0) ∧
          P = C (sa / (a₁ * exp (∑ i, α i * c i) * I * sb + a₀ * I * sb)) ∧
          P = C (-sa / (a₁ * exp (∑ i, β i * c i) * I * sb + a₀ * I * sb)) ∧
          Q₁.IsShiftInvariant c ∧ Q₂.IsShiftInvariant c := by
        by_cases ha₀ : a₀ = 0
        · have hden1 : a₁ * exp (∑ i, α i * c i) * I * sb + a₀ * I * sb ≠ 0 := by
            simpa [ha₀] using hα_coeff
          have hden2 : a₁ * exp (∑ i, β i * c i) * I * sb + a₀ * I * sb ≠ 0 := by
            simpa [ha₀] using hβ_coeff
          obtain ⟨hP1, hQ1⟩ := eq_C_and_isShiftInvariant_of_mul_shiftAlgEquiv_eq
            hP hQ₁_ne hα_coeff hden1 hpoly1
          obtain ⟨hP2, hQ2⟩ := eq_C_and_isShiftInvariant_of_mul_shiftAlgEquiv_eq
            hP hQ₂_ne hβ_coeff hden2 hpoly2
          exact ⟨hden1, hden2, hP1, hP2, hQ1, hQ2⟩
        · have hγ_coeff : a₀ * I * sb ≠ 0 :=
            mul_ne_zero (mul_ne_zero ha₀ I_ne_zero) hsb_ne
          exact eq_C_and_isShiftInvariant_of_mul_shiftAlgEquiv_pair hP hQ₁_ne hQ₂_ne
            hα_coeff hβ_coeff hsa_ne hγ_coeff hpoly1 hpoly2
      obtain ⟨hden1_ne, hden2_ne, hP_eq1, hP_eq2, hQ₁_inv, hQ₂_inv⟩ := hpair
      have hIsb : I * sb ≠ 0 := mul_ne_zero I_ne_zero hsb_ne
      have hsum1_ne : a₀ + a₁ * exp (∑ i, α i * c i) ≠ 0 := by
        intro h0
        apply hden1_ne
        calc a₁ * exp (∑ i, α i * c i) * I * sb + a₀ * I * sb
            = (a₀ + a₁ * exp (∑ i, α i * c i)) * (I * sb) := by ring
          _ = 0 := by rw [h0, zero_mul]
      have hsum2_ne : a₀ + a₁ * exp (∑ i, β i * c i) ≠ 0 := by
        intro h0
        apply hden2_ne
        calc a₁ * exp (∑ i, β i * c i) * I * sb + a₀ * I * sb
            = (a₀ + a₁ * exp (∑ i, β i * c i)) * (I * sb) := by ring
          _ = 0 := by rw [h0, zero_mul]
      let p₀ : ℂ := sa / (I * sb * (a₀ + a₁ * exp (∑ i, α i * c i)))
      have hp₀_ne : p₀ ≠ 0 :=
        div_ne_zero hsa_ne (mul_ne_zero hIsb hsum1_ne)
      have hp₀_eq1 : sa / (a₁ * exp (∑ i, α i * c i) * I * sb + a₀ * I * sb) = p₀ := by
        dsimp [p₀]; congr 1; ring
      have hp₀_eq2 : -sa / (a₁ * exp (∑ i, β i * c i) * I * sb + a₀ * I * sb) = p₀ := by
        have hC : -sa / (a₁ * exp (∑ i, β i * c i) * I * sb + a₀ * I * sb) =
            sa / (a₁ * exp (∑ i, α i * c i) * I * sb + a₀ * I * sb) := by
          have h0 := congrArg (eval 0) (hP_eq2.symm.trans hP_eq1)
          simpa only [eval_C] using h0
        exact hC.trans hp₀_eq1
      have hp₀_formula2 : p₀ = -sa / (I * sb * (a₀ + a₁ * exp (∑ i, β i * c i))) := by
        rw [← hp₀_eq2]; congr 1; ring
      obtain ⟨m₁, H₁, B₁, hH₁_inv, _, hm₁_sum, hQ₁_dec⟩ :=
        exists_linForm_add_isShiftInvariant_add_C_of_forall_eval_sub_eq_const hc
          (fun z ↦ by rw [isShiftInvariant_iff_forall_eval.mp hQ₁_inv z, sub_self])
      obtain ⟨m₂, H₂, B₂, hH₂_inv, _, hm₂_sum, hQ₂_dec⟩ :=
        exists_linForm_add_isShiftInvariant_add_C_of_forall_eval_sub_eq_const hc
          (fun z ↦ by rw [isShiftInvariant_iff_forall_eval.mp hQ₂_inv z, sub_self])
      have hψ_inv : (ψ₁ + ψ₂).IsShiftInvariant c := hψ₁_inv.add hψ₂_inv
      have hg_dec : g = linForm (α + β) + (ψ₁ + ψ₂) + C (k₁ + k₂) := by
        rw [← hh₁h₂, hh₁_dec, hh₂_dec, linForm_add, map_add]
        ring
      refine ⟨p₀, α, β, m₁, m₂, ψ₁ + ψ₂, ψ₁, ψ₂, H₁, H₂, k₁ + k₂, k₁, k₂, B₁, B₂,
        hp₀_ne, hp₀_eq1 ▸ hP_eq1, hsum1_ne, rfl, hsum2_ne, hp₀_formula2,
        hψ_inv, hψ₁_inv, hψ₂_inv, hH₁_inv, hH₂_inv, hm₁_sum, hm₂_sum, hg_dec,
        hQ₁_dec ▸ hQ₁_ne, hQ₂_dec ▸ hQ₂_ne, by rw [← hQ₁_dec, ← hQ₂_dec, hQ₁Q₂], fun z ↦ ?_⟩
      rw [hf_rep z, ← hQ₁_dec, ← hQ₂_dec, ← hh₁_dec, ← hh₂_dec]
    · exfalso
      apply hd₃_const
      refine ⟨-((ξ₁ - ξ₂) / 2), ?_⟩
      have hadd : shiftAlgEquiv c (h₁ - h₂) + (h₁ - h₂) = C (ξ₁ - ξ₂) := by
        calc shiftAlgEquiv c (h₁ - h₂) + (h₁ - h₂)
            = (d₁ - d₃) - d₂ := by simp only [d₁, d₂, d₃, map_sub]; ring
          _ = C (ξ₁ - ξ₂) := by rw [hξ₁, hξ₂, map_sub]
      have hh₁₂ := eq_C_of_shiftAlgEquiv_add_eq_C hadd
      calc d₃ = -(h₁ - h₂) := by simp only [d₃]; ring
        _ = C (-((ξ₁ - ξ₂) / 2)) := by rw [hh₁₂, map_neg]

/-- **Remark 3.1(iii).**
When `a₁ = 1`, `a₀ = -1`, and `g = C (2 * k * π * I)` (`k : ℤ`), the Fermat-type difference
equation `a * f(z)² + b * P(z)² * (f(z + c) - f(z))² = Q(z)` admits no transcendental entire
solution of finite multivariate order (`c ≠ 0`, `a * b ≠ 0`, `P ≠ 0`, `Q ≠ 0`). -/
theorem remark31_no_solution_of_diff {n : ℕ} {a b : ℂ} {c : Fin n → ℂ} (hc : c ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0)
    {P Q : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) (k : ℤ)
    {f : (Fin n → ℂ) → ℂ} (htrans : IsTranscendentalMvEntire f) (hfin : IsFiniteMvOrder f)
    (heq : SatisfiesEq31 n a b 1 (-1) c P Q (C (2 * (k : ℂ) * Real.pi * I)) f) : False := by
  obtain ⟨_, hf_nonpoly⟩ := isTranscendentalMvEntire_def.mp htrans
  obtain ⟨sa, sb, hsa, hsb, hcases⟩ :=
    theorem31 hc ha hb one_ne_zero hP hQ htrans hfin heq
  have hsa_ne : sa ≠ 0 := fun h ↦ ha (by rw [← hsa, h]; ring)
  have hsb_ne : sb ≠ 0 := fun h ↦ hb (by rw [← hsb, h]; ring)
  rcases hcases with
      ⟨p₀, α, β, m₁, m₂, ψ, ψ₁, ψ₂, H₁, H₂, K, k₁, k₂, B₁, B₂,
        _, hP_eq, hsum1_ne, hp₀_eq1, _, hp₀_eq2,
        hψ_inv, hψ₁_inv, hψ₂_inv, hH₁_inv, hH₂_inv, hm₁_sum, hm₂_sum, hg_eq,
        _, _, hQ₁Q₂, hf_form⟩ |
      ⟨βpoly, H₀, γ, B, _, hH₀_inv, _, hg_eq, hf_form, _⟩
  · have hαβ_sum : (∑ i, α i * c i) + (∑ i, β i * c i) = 0 := by
      have hdiff := congrArg (fun R ↦ eval c R - eval 0 R) hg_eq
      simp only [map_add, eval_linForm, eval_C] at hdiff
      have h0_sum : ∑ i, (α + β) i * (0 : Fin n → ℂ) i = 0 := by simp
      have hψ_c : eval c ψ = eval 0 ψ := by
        simpa using isShiftInvariant_iff_forall_eval.mp hψ_inv 0
      rw [h0_sum, hψ_c] at hdiff
      calc (∑ i, α i * c i) + (∑ i, β i * c i)
          = ∑ i, (α + β) i * c i := by
            simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        _ = 0 := by linear_combination -hdiff
    have hexp_prod1 : exp (∑ i, α i * c i) * exp (∑ i, β i * c i) = 1 := by
      rw [← exp_add, hαβ_sum, exp_zero]
    have hIsb : I * sb ≠ 0 := mul_ne_zero I_ne_zero hsb_ne
    have hrel : -1 + exp (∑ i, β i * c i) = -(-1 + exp (∑ i, α i * c i)) := by
      have hp12 : sa / (I * sb * (-1 + 1 * exp (∑ i, α i * c i))) =
          -sa / (I * sb * (-1 + 1 * exp (∑ i, β i * c i))) := hp₀_eq1.symm.trans hp₀_eq2
      rw [one_mul, one_mul] at hp12
      have hd1 : I * sb * (-1 + exp (∑ i, α i * c i)) ≠ 0 := by
        simpa using mul_ne_zero hIsb hsum1_ne
      have hd2 : I * sb * (-1 + exp (∑ i, β i * c i)) ≠ 0 := by
        intro h0; rw [h0, div_zero] at hp12; exact div_ne_zero hsa_ne hd1 hp12
      rw [div_eq_div_iff hd1 hd2] at hp12
      have hmul : (I * sb * (-1 + exp (∑ i, β i * c i)) +
          I * sb * (-1 + exp (∑ i, α i * c i))) * sa = 0 := by linear_combination hp12
      have hsum0 := (mul_eq_zero.mp hmul).resolve_right hsa_ne
      have hfac : I * sb * ((-1 + exp (∑ i, β i * c i)) + (-1 + exp (∑ i, α i * c i))) = 0 := by
        linear_combination hsum0
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left hIsb)
    have hexp_sum : exp (∑ i, α i * c i) + exp (∑ i, β i * c i) = 2 := by linear_combination hrel
    have hexp_α : exp (∑ i, α i * c i) = 1 := by
      have hquad : (exp (∑ i, α i * c i) - 1) ^ 2 = 0 := by
        calc (exp (∑ i, α i * c i) - 1) ^ 2
            = exp (∑ i, α i * c i) * (exp (∑ i, α i * c i) + exp (∑ i, β i * c i)) -
                exp (∑ i, α i * c i) * exp (∑ i, β i * c i) -
                2 * exp (∑ i, α i * c i) + 1 := by ring
          _ = exp (∑ i, α i * c i) * 2 - 1 - 2 * exp (∑ i, α i * c i) + 1 := by
                rw [hexp_sum, hexp_prod1]
          _ = 0 := by ring
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hquad)
    apply hsum1_ne
    rw [hexp_α]; ring
  · have hγ_sum : ∑ i, γ i * c i = 0 := by
      have hdiff := congrArg (fun R ↦ eval c R - eval 0 R) hg_eq
      simp only [Algebra.smul_def, algebraMap_eq, map_add, map_mul, eval_C, eval_linForm] at hdiff
      have h0_sum : ∑ i, γ i * (0 : Fin n → ℂ) i = 0 := by simp
      have hH₀_c : eval c H₀ = eval 0 H₀ := by
        simpa using isShiftInvariant_iff_forall_eval.mp hH₀_inv 0
      rw [h0_sum, hH₀_c] at hdiff
      have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
      linear_combination -hdiff / 2
    have hinv_lin : (linForm γ + H₀).IsShiftInvariant c := by
      rw [isShiftInvariant_iff_forall_eval]
      intro z
      simp only [map_add, eval_linForm, isShiftInvariant_iff_forall_eval.mp hH₀_inv z,
        Pi.add_apply, mul_add, Finset.sum_add_distrib]
      linear_combination hγ_sum
    have hconst2 : (2 : ℂ) • (linForm γ + H₀) =
        C (2 * (k : ℂ) * Real.pi * I - B) := by
      have h1 : (2 : ℂ) • (linForm γ + H₀) + C B = C (2 * (k : ℂ) * Real.pi * I) := hg_eq.symm
      calc (2 : ℂ) • (linForm γ + H₀)
          = ((2 : ℂ) • (linForm γ + H₀) + C B) - C B := by ring
        _ = C (2 * (k : ℂ) * Real.pi * I) - C B := by rw [h1]
        _ = C (2 * (k : ℂ) * Real.pi * I - B) := by rw [← map_sub]
    let c_exp : ℂ := (2 * (k : ℂ) * Real.pi * I - B) / 2
    have hlin_const : linForm γ + H₀ = C c_exp := by
      refine MvPolynomial.funext fun z ↦ ?_
      have hz := congrArg (eval z) hconst2
      simp only [Algebra.smul_def, algebraMap_eq, map_mul, eval_C] at hz
      rw [eval_C]
      dsimp [c_exp]; linear_combination hz / 2
    apply hf_nonpoly (C (exp c_exp) * βpoly)
    ext z
    rw [hf_form z, hlin_const, map_mul, eval_C, eval_C, mul_comm]

/-- **Corollary 3.1 (Two-variable specialization of Theorem 3.1 on `Fin 2 → ℂ`).**
Specializes `theorem31` to `n = 2`, expressing every `c`-shift-invariant polynomial as a
univariate polynomial in `s = c₁ z₀ - c₀ z₁` (`C (c 1) * X 0 - C (c 0) * X 1`). -/
theorem corollary31 {a b a₁ a₀ : ℂ} {c : Fin 2 → ℂ} (hc : c ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (ha₁ : a₁ ≠ 0)
    {P Q g : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    {f : (Fin 2 → ℂ) → ℂ} (htrans : IsTranscendentalMvEntire f) (hfin : IsFiniteMvOrder f)
    (heq : SatisfiesEq31 2 a b a₁ a₀ c P Q g f) :
    ∃ sa sb : ℂ, sa ^ 2 = a ∧ sb ^ 2 = b ∧
      ((∃ (p₀ : ℂ) (α β m₁ m₂ : Fin 2 → ℂ)
          (ψ ψ₁ ψ₂ H₁ H₂ : Polynomial ℂ) (K k₁ k₂ B₁ B₂ : ℂ),
        let sPoly : MvPolynomial (Fin 2) ℂ := C (c 1) * X 0 - C (c 0) * X 1
        p₀ ≠ 0 ∧ P = C p₀ ∧
        a₀ + a₁ * exp (∑ i, α i * c i) ≠ 0 ∧
        p₀ = sa / (I * sb * (a₀ + a₁ * exp (∑ i, α i * c i))) ∧
        a₀ + a₁ * exp (∑ i, β i * c i) ≠ 0 ∧
        p₀ = -sa / (I * sb * (a₀ + a₁ * exp (∑ i, β i * c i))) ∧
        (∑ i, m₁ i * c i = 0) ∧ (∑ i, m₂ i * c i = 0) ∧
        g = linForm (α + β) + Polynomial.aeval sPoly ψ + C K ∧
        (linForm m₁ + Polynomial.aeval sPoly H₁ + C B₁) ≠ 0 ∧
        (linForm m₂ + Polynomial.aeval sPoly H₂ + C B₂) ≠ 0 ∧
        (linForm m₁ + Polynomial.aeval sPoly H₁ + C B₁) *
          (linForm m₂ + Polynomial.aeval sPoly H₂ + C B₂) = Q ∧
        ∀ z : Fin 2 → ℂ,
          f z = (eval z (linForm m₁ + Polynomial.aeval sPoly H₁ + C B₁) *
              exp (eval z (linForm α + Polynomial.aeval sPoly ψ₁ + C k₁)) +
            eval z (linForm m₂ + Polynomial.aeval sPoly H₂ + C B₂) *
              exp (eval z (linForm β + Polynomial.aeval sPoly ψ₂ + C k₂))) / (2 * sa)) ∨
      (∃ (βpoly : MvPolynomial (Fin 2) ℂ) (H₀ : Polynomial ℂ) (γ : Fin 2 → ℂ) (B : ℂ),
        let sPoly : MvPolynomial (Fin 2) ℂ := C (c 1) * X 0 - C (c 0) * X 1
        βpoly ≠ 0 ∧ eval 0 (Polynomial.aeval sPoly H₀) = 0 ∧
        g = (2 : ℂ) • (linForm γ + Polynomial.aeval sPoly H₀) + C B ∧
        (∀ z : Fin 2 → ℂ,
          f z = eval z βpoly * exp (eval z (linForm γ + Polynomial.aeval sPoly H₀))) ∧
        (∀ z : Fin 2 → ℂ,
          a * (eval z βpoly) ^ 2 +
            b * (eval z P) ^ 2 *
              (a₁ * eval (z + c) βpoly * exp (∑ i, γ i * c i) + a₀ * eval z βpoly) ^ 2 =
          exp B * eval z Q))) := by
  obtain ⟨sa, sb, hsa, hsb, hcases⟩ := theorem31 hc ha hb ha₁ hP hQ htrans hfin heq
  refine ⟨sa, sb, hsa, hsb, ?_⟩
  rcases hcases with
      ⟨p₀, α, β, m₁, m₂, ψ, ψ₁, ψ₂, H₁, H₂, K, k₁, k₂, B₁, B₂,
        hp₀_ne, hP_eq, hsum1_ne, hp₀_eq1, hsum2_ne, hp₀_eq2,
        hψ_inv, hψ₁_inv, hψ₂_inv, hH₁_inv, hH₂_inv, hm₁_sum, hm₂_sum, hg_eq,
        hQ₁_ne, hQ₂_ne, hQ₁Q₂, hf_form⟩ |
      ⟨βpoly, H₀, γ, B, hβ_ne, hH₀_inv, hH₀_zero, hg_eq, hf_form, hβ_eq⟩
  · left
    obtain ⟨ψ', rfl⟩ := (isShiftInvariant_fin_two_iff hc).mp hψ_inv
    obtain ⟨ψ₁', rfl⟩ := (isShiftInvariant_fin_two_iff hc).mp hψ₁_inv
    obtain ⟨ψ₂', rfl⟩ := (isShiftInvariant_fin_two_iff hc).mp hψ₂_inv
    obtain ⟨H₁', rfl⟩ := (isShiftInvariant_fin_two_iff hc).mp hH₁_inv
    obtain ⟨H₂', rfl⟩ := (isShiftInvariant_fin_two_iff hc).mp hH₂_inv
    exact ⟨p₀, α, β, m₁, m₂, ψ', ψ₁', ψ₂', H₁', H₂', K, k₁, k₂, B₁, B₂,
      hp₀_ne, hP_eq, hsum1_ne, hp₀_eq1, hsum2_ne, hp₀_eq2,
      hm₁_sum, hm₂_sum, hg_eq, hQ₁_ne, hQ₂_ne, hQ₁Q₂, hf_form⟩
  · right
    obtain ⟨H₀', rfl⟩ := (isShiftInvariant_fin_two_iff hc).mp hH₀_inv
    exact ⟨βpoly, H₀', γ, B, hβ_ne, hH₀_zero, hg_eq, hf_form, hβ_eq⟩

end Papers.arxiv_2307_05549
