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
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Theorems 3.3 and 3.4: Quadratic Trinomial and Binomial
Difference Equations

This module formalizes Theorems 3.3 and 3.4, Corollaries 3.2 and 3.3, and Remark 3.5 of
`arXiv:2307.05549v1`, characterizing finite-order transcendental entire solutions of the quadratic
trinomial difference equation (2.4) (`main.tex:350`), the degenerate-discriminant
linear-exponential equation (3.1) (`main.tex:550`), and the binomial difference equation (3.2)
(`main.tex:554`) on $\mathbb{C}^n$.

## Main declarations

* `Papers.arxiv_2307_05549.theorem33`: complete classification of finite-order transcendental
  entire solutions of equation (2.4) (`main.tex:350`) when `ω ≠ 0` and `ω ^ 2 ≠ a * b`.
* `Papers.arxiv_2307_05549.corollary32`: two-variable (`n = 2`) specialization of `theorem33`
  under `ω ^ 2 ≠ a * b` (without requiring `ω ≠ 0`), parameterizing `c`-shift-invariant
  polynomials via `c₂ z₁ - c₁ z₂`.
* `Papers.arxiv_2307_05549.remark34_periodic_solution`,
  `Papers.arxiv_2307_05549.remark35_periodic_solution_iff`,
  `Papers.arxiv_2307_05549.remark35_case3_nonresonant_iff`, and
  `Papers.arxiv_2307_05549.remark35_case3_resonant_iff`: necessity and sufficiency
  characterizations for the degenerate-discriminant equation (3.1) (`ω ^ 2 = a * b`, Remark 3.5
  at `main.tex:548-579`) for both `c`-periodic and shift-difference-constant exponents `g`.
* `Papers.arxiv_2307_05549.theorem34`: complete classification of finite-order transcendental
  entire solutions of the binomial difference equation (3.2) (`main.tex:554`).
* `Papers.arxiv_2307_05549.corollary33`: two-variable (`n = 2`) specialization of `theorem34`.

## Source correspondence

In `main.tex` (`arXiv:2307.05549v1`, Section 3 & Section 4.3):

* Theorem 3.3 (`main.tex:462-486`): `theorem33`.
* Corollary 3.2 (`main.tex:518-546`): `corollary32`.
* Remark 3.5 (`main.tex:548-579`): `remark34_periodic_solution`, `remark35_periodic_solution_iff`,
  `remark35_case3_nonresonant_iff`, `remark35_case3_resonant_iff`.
* Theorem 3.4 (`main.tex:629-653`): `theorem34`.
* Corollary 3.3 (`main.tex:655-679`): `corollary33`.

## Formalization Notes

In `main.tex`, Theorems 3.3 and 3.4 state that `c`-shift-invariant polynomials in $\mathbb{C}^n$
take the univariate form $H(s)$ for a single linear form $s$, which holds for $n = 2$ (proved in
`corollary32` and `corollary33`) but fails for $n \ge 3$; for arbitrary $n$, `theorem33` and
`theorem34` use `IsShiftInvariant c` (see `Papers.arxiv_2307_05549.Errata`). In Remark 3.5
(`main.tex:548-579`), Cases 1–2 hold for arbitrary entire `c`-periodic functions `π` (not
necessarily transcendental), and Case 3 prints a typographical sign/radical condition
(`main.tex:577`) and omits the shift-factor `exp(L(c)/2)` from the denominator;
`remark35_periodic_solution_iff`, `remark35_case3_nonresonant_iff`, and
`remark35_case3_resonant_iff` establish the exact necessary-and-sufficient characterizations.
-/

public section

namespace Papers.arxiv_2307_05549

open Complex MvPolynomial

private lemma isFiniteMvOrder_trinomial_branch {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hfin : IsFiniteMvOrder f) (c : Fin n → ℂ) (sa sb ωk γ₁ γ₂ : ℂ) :
    IsFiniteMvOrder
      (fun z : Fin n → ℂ ↦ sa * f z - ωk * sb * (γ₁ * f (z + c) + γ₂ * f z)) :=
  (isFiniteMvOrder_const sa |>.mul hfin).sub
    ((isFiniteMvOrder_const (ωk * sb)).mul
      ((isFiniteMvOrder_const γ₁ |>.mul (by simpa only [add_comm] using hfin.comp_add c)).add
        (isFiniteMvOrder_const γ₂ |>.mul hfin)))

private lemma trinomial_three_term_identity {n : ℕ} {sa sb ω₁ ω₂ γ₁ γ₂ : ℂ}
    (hω : ω₁ ≠ ω₂) (hsa : sa ≠ 0) (hsb : sb ≠ 0) (hγ₁ : γ₁ ≠ 0)
    {c : Fin n → ℂ} {h₁ h₂ : MvPolynomial (Fin n) ℂ} {f : (Fin n → ℂ) → ℂ}
    (hU : ∀ z, sa * f z - ω₁ * sb * (γ₁ * f (z + c) + γ₂ * f z) = exp (eval z h₁))
    (hV : ∀ z, sa * f z - ω₂ * sb * (γ₁ * f (z + c) + γ₂ * f z) = exp (eval z h₂))
    (hω₂_ne : ω₂ ≠ 0) (z : Fin n → ℂ) :
    (-(ω₂ * γ₂ * sb - sa) / (ω₂ * γ₁ * sb)) * exp (eval z (h₁ - shiftAlgEquiv c h₁)) +
      ((ω₁ * γ₂ * sb - sa) / (ω₂ * γ₁ * sb)) * exp (eval z (h₂ - shiftAlgEquiv c h₁)) +
      (ω₁ / ω₂) * exp (eval z (shiftAlgEquiv c h₂ - shiftAlgEquiv c h₁)) = 1 := by
  have hf_z := (trinomial_solve_FG hω hsa hsb (hU z) (hV z)).1
  have hG_z := (trinomial_solve_FG hω hsa hsb (hU z) (hV z)).2
  have hf_zc := (trinomial_solve_FG hω hsa hsb (hU (z + c)) (hV (z + c))).1
  have hω_sub : ω₂ - ω₁ ≠ 0 := sub_ne_zero.mpr hω.symm
  have hrel : γ₁ * ((ω₂ * exp (eval (z + c) h₁) - ω₁ * exp (eval (z + c) h₂)) /
        (sa * (ω₂ - ω₁))) +
      γ₂ * ((ω₂ * exp (eval z h₁) - ω₁ * exp (eval z h₂)) / (sa * (ω₂ - ω₁))) =
      (exp (eval z h₁) - exp (eval z h₂)) / (sb * (ω₂ - ω₁)) := by
    rw [← hf_zc, ← hf_z, ← hG_z]
  have hcleared :
      γ₁ * sb * (ω₂ * exp (eval (z + c) h₁) - ω₁ * exp (eval (z + c) h₂)) +
        γ₂ * sb * (ω₂ * exp (eval z h₁) - ω₁ * exp (eval z h₂)) =
      sa * (exp (eval z h₁) - exp (eval z h₂)) := by
    have hmul := congrArg (fun w : ℂ ↦ w * (sa * sb * (ω₂ - ω₁))) hrel
    have h1 : γ₁ * ((ω₂ * exp (eval (z + c) h₁) - ω₁ * exp (eval (z + c) h₂)) /
          (sa * (ω₂ - ω₁))) * (sa * sb * (ω₂ - ω₁)) =
        γ₁ * sb * (ω₂ * exp (eval (z + c) h₁) - ω₁ * exp (eval (z + c) h₂)) := by
      field_simp [hsa, hω_sub]
    have h2 : γ₂ * ((ω₂ * exp (eval z h₁) - ω₁ * exp (eval z h₂)) /
          (sa * (ω₂ - ω₁))) * (sa * sb * (ω₂ - ω₁)) =
        γ₂ * sb * (ω₂ * exp (eval z h₁) - ω₁ * exp (eval z h₂)) := by
      field_simp [hsa, hω_sub]
    have h3 : (exp (eval z h₁) - exp (eval z h₂)) / (sb * (ω₂ - ω₁)) *
          (sa * sb * (ω₂ - ω₁)) =
        sa * (exp (eval z h₁) - exp (eval z h₂)) := by
      field_simp [hsb, hω_sub]
    rw [add_mul, h1, h2, h3] at hmul
    exact hmul
  simp only [map_sub, eval_shiftAlgEquiv, exp_sub]
  have hden : ω₂ * γ₁ * sb ≠ 0 := mul_ne_zero (mul_ne_zero hω₂_ne hγ₁) hsb
  have hexp_c : exp (eval (z + c) h₁) ≠ 0 := exp_ne_zero _
  apply mul_right_cancel₀ hexp_c
  apply mul_right_cancel₀ hden
  have hdiv1 : exp (eval z h₁) / exp (eval (z + c) h₁) * exp (eval (z + c) h₁) =
      exp (eval z h₁) := div_mul_cancel₀ _ hexp_c
  have hdiv2 : exp (eval z h₂) / exp (eval (z + c) h₁) * exp (eval (z + c) h₁) =
      exp (eval z h₂) := div_mul_cancel₀ _ hexp_c
  have hdiv3 : exp (eval (z + c) h₂) / exp (eval (z + c) h₁) * exp (eval (z + c) h₁) =
      exp (eval (z + c) h₂) := div_mul_cancel₀ _ hexp_c
  calc (-(ω₂ * γ₂ * sb - sa) / (ω₂ * γ₁ * sb) * (exp (eval z h₁) / exp (eval (z + c) h₁)) +
        (ω₁ * γ₂ * sb - sa) / (ω₂ * γ₁ * sb) * (exp (eval z h₂) / exp (eval (z + c) h₁)) +
        ω₁ / ω₂ * (exp (eval (z + c) h₂) / exp (eval (z + c) h₁))) *
        exp (eval (z + c) h₁) * (ω₂ * γ₁ * sb)
      = (-(ω₂ * γ₂ * sb - sa) / (ω₂ * γ₁ * sb)) * (ω₂ * γ₁ * sb) *
            (exp (eval z h₁) / exp (eval (z + c) h₁) * exp (eval (z + c) h₁)) +
          ((ω₁ * γ₂ * sb - sa) / (ω₂ * γ₁ * sb)) * (ω₂ * γ₁ * sb) *
            (exp (eval z h₂) / exp (eval (z + c) h₁) * exp (eval (z + c) h₁)) +
          (ω₁ / ω₂) * (ω₂ * γ₁ * sb) *
            (exp (eval (z + c) h₂) / exp (eval (z + c) h₁) * exp (eval (z + c) h₁)) := by ring
    _ = -(ω₂ * γ₂ * sb - sa) * exp (eval z h₁) +
          (ω₁ * γ₂ * sb - sa) * exp (eval z h₂) +
          (ω₁ * γ₁ * sb) * exp (eval (z + c) h₂) := by
          rw [hdiv1, hdiv2, hdiv3, div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden]
          have hw2 : ω₁ / ω₂ * (ω₂ * γ₁ * sb) = ω₁ * γ₁ * sb := by field_simp [hω₂_ne]
          rw [hw2]
    _ = γ₁ * sb * ω₂ * exp (eval (z + c) h₁) := by linear_combination -hcleared
    _ = 1 * exp (eval (z + c) h₁) * (ω₂ * γ₁ * sb) := by ring

private lemma eval_aeval_mvPolynomial {n : ℕ} (sPoly : MvPolynomial (Fin n) ℂ)
    (P : Polynomial ℂ) (z : Fin n → ℂ) :
    eval z (Polynomial.aeval sPoly P) = P.eval (eval z sPoly) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | monomial k a => simp [Polynomial.aeval_monomial]

private lemma exists_complex_sq (a : ℂ) : ∃ x : ℂ, x ^ 2 = a := by
  have hdeg : 0 < (Polynomial.X ^ 2 - Polynomial.C a : Polynomial ℂ).degree := by
    rw [Polynomial.degree_X_pow_sub_C (by norm_num) a]
    norm_num
  obtain ⟨x, hx⟩ := Complex.exists_root hdeg
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hx
  exact ⟨x, hx⟩

private lemma aeval_fin_two_injective {c : Fin 2 → ℂ} (hc : c ≠ 0) :
    Function.Injective (fun P : Polynomial ℂ ↦
      Polynomial.aeval (C (c 1) * X 0 - C (c 0) * X 1 : MvPolynomial (Fin 2) ℂ) P) := by
  intro P Q hPQ
  dsimp only at hPQ
  refine Polynomial.funext fun t ↦ ?_
  have hc01 : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hc (funext fun j ↦ by fin_cases j <;> simp [hnone.1, hnone.2])
  rcases hc01 with hc0 | hc1
  · let z : Fin 2 → ℂ := ![0, -t * (c 0)⁻¹]
    have hz_eval : eval z (C (c 1) * X 0 - C (c 0) * X 1) = t := by
      simp only [z, map_sub, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hc0]
      ring
    have heq :
        eval z (Polynomial.aeval (C (c 1) * X 0 - C (c 0) * X 1 : MvPolynomial (Fin 2) ℂ) P) =
        eval z (Polynomial.aeval (C (c 1) * X 0 - C (c 0) * X 1 : MvPolynomial (Fin 2) ℂ) Q) := by
      rw [hPQ]
    rwa [eval_aeval_mvPolynomial, eval_aeval_mvPolynomial, hz_eval] at heq
  · let z : Fin 2 → ℂ := ![t * (c 1)⁻¹, 0]
    have hz_eval : eval z (C (c 1) * X 0 - C (c 0) * X 1) = t := by
      simp only [z, map_sub, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hc1]
      ring
    have heq :
        eval z (Polynomial.aeval (C (c 1) * X 0 - C (c 0) * X 1 : MvPolynomial (Fin 2) ℂ) P) =
        eval z (Polynomial.aeval (C (c 1) * X 0 - C (c 0) * X 1 : MvPolynomial (Fin 2) ℂ) Q) := by
      rw [hPQ]
    rwa [eval_aeval_mvPolynomial, eval_aeval_mvPolynomial, hz_eval] at heq

/-- Core classification for
`a f(z)^2 + 2 ω f(z) (γ₁ f(z + c) + γ₂ f(z)) + b (γ₁ f(z + c) + γ₂ f(z))^2 = exp(g(z))`
given roots `sa^2 = a`, `sb^2 = b`, and `ω₁, ω₂` with `ω₁ ≠ ω₂`, `ω₁ + ω₂ = -2ω/(sa*sb)`,
`ω₁ * ω₂ = 1`. -/
private theorem trinomial_classification_with_roots {n : ℕ} {a b ω γ₁ γ₂ sa sb ω₁ ω₂ : ℂ}
    {c : Fin n → ℂ} (hc : c ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hγ₁ : γ₁ ≠ 0) (_hγ₂ : γ₂ ≠ 0)
    (hsa : sa ^ 2 = a) (hsb : sb ^ 2 = b)
    (hω_ne : ω₁ ≠ ω₂) (hω_sum : ω₁ + ω₂ = -(2 * ω) / (sa * sb)) (hω_prod : ω₁ * ω₂ = 1)
    {g : MvPolynomial (Fin n) ℂ}
    {f : (Fin n → ℂ) → ℂ} (htrans : IsTranscendentalMvEntire f) (hfin : IsFiniteMvOrder f)
    (heq : SatisfiesEq33 n a b ω γ₁ γ₂ c g f) :
    (∃ (a_vec : Fin n → ℂ) (H : MvPolynomial (Fin n) ℂ) (B₃ : ℂ),
      H.IsShiftInvariant c ∧ eval 0 H = 0 ∧
      g = linForm a_vec + H + C B₃ ∧
      ((∃ ξ : ℂ,
        ξ ≠ 0 ∧ ω₂ * ξ ^ 2 - ω₁ ≠ 0 ∧
        exp ((∑ j, a_vec j * c j) / 2) =
          ((ω₁ * γ₂ * sb - sa) - (ω₂ * γ₂ * sb - sa) * ξ ^ 2) /
            (γ₁ * sb * (ω₂ * ξ ^ 2 - ω₁)) ∧
        ∀ z : Fin n → ℂ,
          f z = ((ω₂ * ξ ^ 2 - ω₁) / (ξ * sa * (ω₂ - ω₁))) *
            exp (eval z (linForm a_vec + H + C B₃) / 2)) ∨
      (∃ (a₁_vec a₂_vec : Fin n → ℂ) (H₁ H₂ : MvPolynomial (Fin n) ℂ) (D₁ D₂ : ℂ),
        H₁.IsShiftInvariant c ∧ eval 0 H₁ = 0 ∧
        H₂.IsShiftInvariant c ∧ eval 0 H₂ = 0 ∧
        linForm a₁_vec + H₁ ≠ linForm a₂_vec + H₂ ∧
        a_vec = a₁_vec + a₂_vec ∧ H = H₁ + H₂ ∧ B₃ = D₁ + D₂ ∧
        (-(ω₂ * γ₂ * sb - sa) / (ω₂ * γ₁ * sb)) * exp (-∑ j, a₁_vec j * c j) = 1 ∧
        (-(ω₁ * γ₂ * sb - sa) / (ω₁ * γ₁ * sb)) * exp (-∑ j, a₂_vec j * c j) = 1 ∧
        ∀ z : Fin n → ℂ,
          f z = (ω₂ * exp (eval z (linForm a₁_vec + H₁ + C D₁)) -
            ω₁ * exp (eval z (linForm a₂_vec + H₂ + C D₂))) / (sa * (ω₂ - ω₁))))) := by
  obtain ⟨hf_diff, hf_nonpoly⟩ := isTranscendentalMvEntire_def.mp htrans
  have hsa_ne : sa ≠ 0 := fun h ↦ ha (by rw [← hsa, h]; ring)
  have hsb_ne : sb ≠ 0 := fun h ↦ hb (by rw [← hsb, h]; ring)
  have hω₁_ne : ω₁ ≠ 0 := left_ne_zero_of_mul (hω_prod.symm ▸ one_ne_zero)
  have hω₂_ne : ω₂ ≠ 0 := right_ne_zero_of_mul (hω_prod.symm ▸ one_ne_zero)
  let U : (Fin n → ℂ) → ℂ := fun z ↦ sa * f z - ω₁ * sb * (γ₁ * f (z + c) + γ₂ * f z)
  let V : (Fin n → ℂ) → ℂ := fun z ↦ sa * f z - ω₂ * sb * (γ₁ * f (z + c) + γ₂ * f z)
  have hU_diff : Differentiable ℂ U :=
    (hf_diff.const_mul sa).sub
      ((((hf_diff.comp (differentiable_id.add_const c)).const_mul γ₁).add
        (hf_diff.const_mul γ₂)).const_mul (ω₁ * sb))
  have hV_diff : Differentiable ℂ V :=
    (hf_diff.const_mul sa).sub
      ((((hf_diff.comp (differentiable_id.add_const c)).const_mul γ₁).add
        (hf_diff.const_mul γ₂)).const_mul (ω₂ * sb))
  have hU_fin : IsFiniteMvOrder U := isFiniteMvOrder_trinomial_branch hfin c sa sb ω₁ γ₁ γ₂
  have hV_fin : IsFiniteMvOrder V := isFiniteMvOrder_trinomial_branch hfin c sa sb ω₂ γ₁ γ₂
  have hUV : ∀ z, U z * V z = eval z 1 * exp (eval z g) := by
    intro z
    rw [map_one, one_mul,
      trinomial_factor_of_roots hsa hsb hω_sum hω_prod hsa_ne hsb_ne]
    exact heq.apply z
  obtain ⟨Q₁, Q₂, h₁_raw, h₂_raw, hQ₁Q₂, hh₁h₂_raw, hU_raw, hV_raw⟩ :=
    lemma41_finite_order_product_factor hU_diff hV_diff hU_fin hV_fin one_ne_zero hUV
  have hQ₁_deg0 : Q₁.totalDegree = 0 := by
    have h0 : (Q₁ * Q₂).totalDegree = 0 := by rw [hQ₁Q₂, totalDegree_one]
    have hQ₁_ne : Q₁ ≠ 0 := left_ne_zero_of_mul (hQ₁Q₂.symm ▸ one_ne_zero)
    have hQ₂_ne : Q₂ ≠ 0 := right_ne_zero_of_mul (hQ₁Q₂.symm ▸ one_ne_zero)
    rw [totalDegree_mul_of_isDomain hQ₁_ne hQ₂_ne] at h0
    omega
  have hq₁_eq : Q₁ = C (Q₁.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hQ₁_deg0
  set q₁ : ℂ := Q₁.coeff 0
  rw [hq₁_eq] at hQ₁Q₂ hU_raw
  have hq₁_ne : q₁ ≠ 0 := fun h ↦ one_ne_zero (by rw [← hQ₁Q₂, h, map_zero, zero_mul])
  have hQ₂_eq : Q₂ = C q₁⁻¹ := by
    have h1 : C (q₁ * q₁⁻¹) = C q₁ * Q₂ := by
      rw [mul_inv_cancel₀ hq₁_ne, map_one, ← hQ₁Q₂]
    rw [map_mul] at h1
    exact mul_left_cancel₀ (C_ne_zero.mpr hq₁_ne) h1.symm
  let k₁ : ℂ := Complex.log q₁
  have hk₁ : exp k₁ = q₁ := Complex.exp_log hq₁_ne
  let h₁ : MvPolynomial (Fin n) ℂ := h₁_raw + C k₁
  let h₂ : MvPolynomial (Fin n) ℂ := h₂_raw - C k₁
  have hh₁h₂ : h₁ + h₂ = g := by
    simp only [h₁, h₂]; linear_combination hh₁h₂_raw
  have hU_fac : ∀ z, sa * f z - ω₁ * sb * (γ₁ * f (z + c) + γ₂ * f z) = exp (eval z h₁) := by
    intro z
    have hz := hU_raw z
    simp only [h₁, eval_C, map_add, exp_add, hk₁] at hz ⊢
    linear_combination hz
  have hV_fac : ∀ z, sa * f z - ω₂ * sb * (γ₁ * f (z + c) + γ₂ * f z) = exp (eval z h₂) := by
    intro z
    have hz := hV_raw z
    rw [hQ₂_eq] at hz
    simp only [h₂, eval_C, map_sub, exp_sub, hk₁, div_eq_inv_mul] at hz ⊢
    exact hz
  let R₁₁ : ℂ := -(ω₂ * γ₂ * sb - sa) / (ω₂ * γ₁ * sb)
  let R₁₂ : ℂ := (ω₁ * γ₂ * sb - sa) / (ω₂ * γ₁ * sb)
  let R₁₃ : ℂ := ω₁ / ω₂
  let d₁ : MvPolynomial (Fin n) ℂ := h₁ - shiftAlgEquiv c h₁
  let d₂ : MvPolynomial (Fin n) ℂ := h₂ - shiftAlgEquiv c h₁
  let d₃ : MvPolynomial (Fin n) ℂ := shiftAlgEquiv c h₂ - shiftAlgEquiv c h₁
  have hunit3 : ∀ z, R₁₁ * exp (eval z d₁) + R₁₂ * exp (eval z d₂) + R₁₃ * exp (eval z d₃) = 1 :=
    trinomial_three_term_identity hω_ne hsa_ne hsb_ne hγ₁ hU_fac hV_fac hω₂_ne
  by_cases hd₃_const : ∃ k : ℂ, d₃ = C k
  · -- Case A: `d₃ = shiftAlgEquiv c (h₂ - h₁)` is constant, so `h₂ - h₁ = C k`.
    obtain ⟨k, hk⟩ := hd₃_const
    have hh₂₁_eq : h₂ - h₁ = C k := by
      have h1 : shiftAlgEquiv c (h₂ - h₁) = C k := by simpa [d₃, map_sub] using hk
      calc h₂ - h₁ = (shiftAlgEquiv c).symm (shiftAlgEquiv c (h₂ - h₁)) :=
            ((shiftAlgEquiv c).symm_apply_apply _).symm
        _ = (shiftAlgEquiv c).symm (C k) := by rw [h1]
        _ = C k := by simp
    let ξ : ℂ := exp (-k / 2)
    have hξ_ne : ξ ≠ 0 := exp_ne_zero _
    have hexp_h₁ : ∀ z, exp (eval z h₁) = ξ * exp (eval z g / 2) := by
      intro z
      have hg_z : eval z h₁ + eval z h₂ = eval z g := by
        simpa using congrArg (eval z) hh₁h₂
      have hd_z : eval z h₂ - eval z h₁ = k := by
        simpa using congrArg (eval z) hh₂₁_eq
      have harg : eval z h₁ = -k / 2 + eval z g / 2 := by linear_combination (hg_z - hd_z) / 2
      rw [harg, exp_add]
    have hexp_h₂ : ∀ z, exp (eval z h₂) = ξ⁻¹ * exp (eval z g / 2) := by
      intro z
      have hg_z : eval z h₁ + eval z h₂ = eval z g := by
        simpa using congrArg (eval z) hh₁h₂
      have hd_z : eval z h₂ - eval z h₁ = k := by
        simpa using congrArg (eval z) hh₂₁_eq
      have harg : eval z h₂ = -(-k / 2) + eval z g / 2 := by linear_combination (hg_z + hd_z) / 2
      rw [harg, exp_add, exp_neg]
    let B₁ : ℂ := (ω₂ * ξ - ω₁ * ξ⁻¹) / (sa * (ω₂ - ω₁))
    let B₂ : ℂ := (ξ - ξ⁻¹) / (sb * (ω₂ - ω₁))
    have hf_B₁ : ∀ z, f z = B₁ * exp (eval z g / 2) := by
      intro z
      have hf1 := (trinomial_solve_FG hω_ne hsa_ne hsb_ne (hU_fac z) (hV_fac z)).1
      rw [hf1, hexp_h₁ z, hexp_h₂ z]
      dsimp [B₁]
      ring
    have hG_B₂ : ∀ z, γ₁ * f (z + c) + γ₂ * f z = B₂ * exp (eval z g / 2) := by
      intro z
      have hG1 := (trinomial_solve_FG hω_ne hsa_ne hsb_ne (hU_fac z) (hV_fac z)).2
      rw [hG1, hexp_h₁ z, hexp_h₂ z]
      dsimp [B₂]
      ring
    have hB₁_ne : B₁ ≠ 0 := by
      intro h0
      apply hf_nonpoly 0
      ext z; simp [hf_B₁ z, h0]
    have hωξ_ne : ω₂ * ξ ^ 2 - ω₁ ≠ 0 := by
      intro h0
      apply hB₁_ne
      dsimp [B₁]
      have hnum : ω₂ * ξ - ω₁ * ξ⁻¹ = (ω₂ * ξ ^ 2 - ω₁) * ξ⁻¹ := by
        field_simp [hξ_ne]
      rw [hnum, h0, zero_mul, zero_div]
    have hB₁_formula : B₁ = (ω₂ * ξ ^ 2 - ω₁) / (ξ * sa * (ω₂ - ω₁)) := by
      dsimp [B₁]
      field_simp [hξ_ne, hsa_ne, sub_ne_zero.mpr hω_ne.symm]
    have hshift_eq : ∀ z,
        (γ₁ * B₁) * exp ((eval (z + c) g - eval z g) / 2) = B₂ - γ₂ * B₁ := by
      intro z
      have h1 := hG_B₂ z
      rw [hf_B₁ (z + c), hf_B₁ z] at h1
      have hhexp : exp (eval (z + c) g / 2) =
          exp ((eval (z + c) g - eval z g) / 2) * exp (eval z g / 2) := by
        rw [← exp_add]
        congr 1; ring
      rw [hhexp] at h1
      have h2 : ((γ₁ * B₁) * exp ((eval (z + c) g - eval z g) / 2)) * exp (eval z g / 2) =
          (B₂ - γ₂ * B₁) * exp (eval z g / 2) := by
        linear_combination h1
      exact mul_right_cancel₀ (exp_ne_zero _) h2
    obtain ⟨η_half, hη_half⟩ := eq_C_of_eval_mul_exp_eq_eval
      (Q₁ := C (γ₁ * B₁)) (Q₂ := C (B₂ - γ₂ * B₁))
      (D := (shiftAlgEquiv c g - g) * C (2⁻¹))
      (C_ne_zero.mpr (mul_ne_zero hγ₁ hB₁_ne))
      (fun z ↦ by
        have hz := hshift_eq z
        simpa [eval_shiftAlgEquiv, map_sub, map_mul, eval_C, div_eq_mul_inv] using hz)
    have hg_diff : ∀ z, eval (z + c) g - eval z g = 2 * η_half := by
      intro z
      have hz := congrArg (eval z) hη_half
      simp only [map_mul, map_sub, eval_shiftAlgEquiv, eval_C] at hz
      linear_combination 2 * hz
    obtain ⟨a_vec, H, B₃, hH_inv, hH_zero, ha_sum, hg_dec⟩ :=
      exists_linForm_add_isShiftInvariant_add_C_of_forall_eval_sub_eq_const hc hg_diff
    have hexp_half : exp ((∑ j, a_vec j * c j) / 2) =
        ((ω₁ * γ₂ * sb - sa) - (ω₂ * γ₂ * sb - sa) * ξ ^ 2) /
          (γ₁ * sb * (ω₂ * ξ ^ 2 - ω₁)) := by
      have hhalf_eq : (∑ j, a_vec j * c j) / 2 = η_half := by
        rw [ha_sum]
        ring
      rw [hhalf_eq]
      have h1 : (γ₁ * B₁) * exp η_half = B₂ - γ₂ * B₁ := by
        have hz := hshift_eq 0
        have harg0 : (eval (0 + c) g - eval 0 g) / 2 = η_half := by
          rw [hg_diff 0]; ring
        rwa [harg0] at hz
      have hγB₁_ne : γ₁ * B₁ ≠ 0 := mul_ne_zero hγ₁ hB₁_ne
      have hω_sub : ω₂ - ω₁ ≠ 0 := sub_ne_zero.mpr hω_ne.symm
      have hωξ_ne' : ξ ^ 2 * ω₂ - ω₁ ≠ 0 := by
        convert hωξ_ne using 2
        ring
      have hden_ne : γ₁ * sb * (ω₂ * ξ ^ 2 - ω₁) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hγ₁ hsb_ne) hωξ_ne
      apply mul_left_cancel₀ hγB₁_ne
      rw [h1, hB₁_formula]
      dsimp [B₂]
      field_simp [hξ_ne, hsa_ne, hsb_ne, hγ₁, hω_sub, hωξ_ne, hωξ_ne']
      ring
    refine ⟨a_vec, H, B₃, hH_inv, hH_zero, hg_dec, Or.inl ⟨ξ, hξ_ne, hωξ_ne, hexp_half, ?_⟩⟩
    intro z
    rw [hf_B₁ z, hB₁_formula, hg_dec]
  · -- Case B: `d₃ = shiftAlgEquiv c h₂ - shiftAlgEquiv c h₁` is non-constant.
    have hR₁₃_ne : R₁₃ ≠ 0 := div_ne_zero hω₁_ne hω₂_ne
    have hR₁₁_ne : R₁₁ ≠ 0 := by
      intro hR₁₁0
      have hR₁₂_ne : R₁₂ ≠ 0 := by
        intro hR₁₂0
        have h0 := hunit3 0
        rw [hR₁₁0, hR₁₂0, zero_mul, zero_mul, zero_add, zero_add] at h0
        have hconst3 : ∃ k : ℂ, d₃ = C k := by
          obtain ⟨k, hk⟩ := eq_C_of_eval_mul_exp_eq_eval
            (Q₁ := C R₁₃) (Q₂ := 1) (D := d₃)
            (C_ne_zero.mpr hR₁₃_ne)
            (fun z ↦ by
              have hz := hunit3 z
              rw [hR₁₁0, hR₁₂0, zero_mul, zero_mul, zero_add, zero_add] at hz
              simpa using hz)
          exact ⟨k, hk⟩
        exact hd₃_const hconst3
      have h2sum : ∀ z, eval z (C R₁₂) * exp (eval z d₂) +
          eval z (C R₁₃) * exp (eval z d₃) = eval z 1 := by
        intro z; have hz := hunit3 z; rw [hR₁₁0, zero_mul, zero_add] at hz; simpa using hz
      rcases borel_unit_sum_two_split one_ne_zero h2sum with
          ⟨η₂, η₃, _, hη₃⟩ | ⟨_, hR₁₃0, _⟩ | ⟨_, hR₁₂0, _⟩
      · exact hd₃_const ⟨η₃, hη₃⟩
      · exact hR₁₃_ne (C_eq_zero.mp hR₁₃0)
      · exact hR₁₂_ne (C_eq_zero.mp hR₁₂0)
    have hR₁₂_ne : R₁₂ ≠ 0 := by
      intro hR₁₂0
      have h2sum : ∀ z, eval z (C R₁₁) * exp (eval z d₁) +
          eval z (C R₁₃) * exp (eval z d₃) = eval z 1 := by
        intro z; have hz := hunit3 z; rw [hR₁₂0, zero_mul, add_zero] at hz; simpa using hz
      rcases borel_unit_sum_two_split one_ne_zero h2sum with
          ⟨η₁, η₃, _, hη₃⟩ | ⟨_, hR₁₃0, _⟩ | ⟨_, hR₁₁0, _⟩
      · exact hd₃_const ⟨η₃, hη₃⟩
      · exact hR₁₃_ne (C_eq_zero.mp hR₁₃0)
      · exact hR₁₁_ne (C_eq_zero.mp hR₁₁0)
    have h3sum : ∀ z, eval z (C R₁₁) * exp (eval z d₁) +
        eval z (C R₁₂) * exp (eval z d₂) + eval z (C R₁₃) * exp (eval z d₃) = eval z 1 := by
      intro z; simpa using hunit3 z
    rcases lemma43_borel_unit_sum one_ne_zero (C_ne_zero.mpr hR₁₃_ne)
        (fun c₀ h ↦ hd₃_const ⟨c₀, h⟩) h3sum with
        ⟨⟨lam₁, hlam₁⟩, ⟨lam₂, hlam₂⟩, hN₁_eq, hN₂_eq⟩ |
        ⟨⟨lam₃, hlam₃⟩, ⟨lam₄, hlam₄⟩, _, _⟩
    · -- Sub-case B1: `d₁ = C lam₁` and `d₂ - d₃ = C lam₂`.
      obtain ⟨a₁_vec, H₁, D₁, hH₁_inv, hH₁_zero, ha₁_sum, hh₁_dec⟩ :=
        exists_linForm_add_isShiftInvariant_add_C_of_forall_eval_sub_eq_const hc
          (P := h₁) (η := -lam₁)
          (fun z ↦ by
            have hz := congrArg (eval z) hlam₁
            simp only [d₁, map_sub, eval_shiftAlgEquiv, eval_C] at hz
            linear_combination -hz)
      have hd₂₃_eq : d₂ - d₃ = h₂ - shiftAlgEquiv c h₂ := by simp only [d₂, d₃]; ring
      obtain ⟨a₂_vec, H₂, D₂, hH₂_inv, hH₂_zero, ha₂_sum, hh₂_dec⟩ :=
        exists_linForm_add_isShiftInvariant_add_C_of_forall_eval_sub_eq_const hc
          (P := h₂) (η := -lam₂)
          (fun z ↦ by
            have hz := congrArg (eval z) hlam₂
            rw [hd₂₃_eq] at hz
            simp only [map_sub, eval_shiftAlgEquiv, eval_C] at hz
            linear_combination -hz)
      have hlam₁_val : lam₁ = -∑ j, a₁_vec j * c j := by
        rw [ha₁_sum, neg_neg]
      have hlam₂_val : lam₂ = -∑ j, a₂_vec j * c j := by
        rw [ha₂_sum, neg_neg]
      have hrel1 : (-(ω₂ * γ₂ * sb - sa) / (ω₂ * γ₁ * sb)) * exp (-∑ j, a₁_vec j * c j) = 1 := by
        have hz := hN₁_eq 0
        rw [hlam₁, hlam₁_val, eval_C, eval_C, map_one] at hz
        exact hz
      have hrel2 : (-(ω₁ * γ₂ * sb - sa) / (ω₁ * γ₁ * sb)) * exp (-∑ j, a₂_vec j * c j) = 1 := by
        have hz := hN₂_eq 0
        have hsub : eval 0 d₂ - eval 0 d₃ = lam₂ := by
          simpa using congrArg (eval 0) hlam₂
        have hd₂_val : eval 0 d₂ = eval 0 d₃ + lam₂ := eq_add_of_sub_eq' hsub
        rw [hd₂_val, exp_add] at hz
        have hfactor : (R₁₂ * exp lam₂ + R₁₃) * exp (eval 0 d₃) = 0 := by
          simp only [eval_C] at hz
          linear_combination hz
        have hsum0 : R₁₂ * exp lam₂ + R₁₃ = 0 :=
          (mul_eq_zero.mp hfactor).resolve_right (exp_ne_zero _)
        rw [hlam₂_val] at hsum0
        dsimp [R₁₂, R₁₃] at hsum0
        have hden1 : ω₁ * γ₁ * sb ≠ 0 := mul_ne_zero (mul_ne_zero hω₁_ne hγ₁) hsb_ne
        have hden2 : ω₂ * γ₁ * sb ≠ 0 := mul_ne_zero (mul_ne_zero hω₂_ne hγ₁) hsb_ne
        apply mul_right_cancel₀ hden1
        rw [one_mul]
        have hcleared : (ω₁ * γ₂ * sb - sa) * exp (-∑ j, a₂_vec j * c j) + ω₁ * γ₁ * sb = 0 := by
          have hm := congrArg (fun w : ℂ ↦ w * (ω₂ * γ₁ * sb)) hsum0
          rw [zero_mul, add_mul, mul_right_comm _ _ (ω₂ * γ₁ * sb),
            div_mul_cancel₀ _ hden2] at hm
          have hw2 : ω₁ / ω₂ * (ω₂ * γ₁ * sb) = ω₁ * γ₁ * sb := by field_simp [hω₂_ne]
          rw [hw2] at hm
          exact hm
        have hdiv : -(ω₁ * γ₂ * sb - sa) / (ω₁ * γ₁ * sb) *
            exp (-∑ j, a₂_vec j * c j) * (ω₁ * γ₁ * sb) =
            -(ω₁ * γ₂ * sb - sa) * exp (-∑ j, a₂_vec j * c j) := by
          field_simp [hden1]
        rw [hdiv]
        linear_combination -hcleared
      have hne_forms : linForm a₁_vec + H₁ ≠ linForm a₂_vec + H₂ := by
        intro heq_forms
        apply hd₃_const
        refine ⟨D₂ - D₁, ?_⟩
        have hh₂₁ : h₂ - h₁ = C (D₂ - D₁) := by
          rw [hh₁_dec, hh₂_dec, ← heq_forms, map_sub]
          ring
        calc d₃ = shiftAlgEquiv c (h₂ - h₁) := by simp [d₃]
          _ = shiftAlgEquiv c (C (D₂ - D₁)) := by rw [hh₂₁]
          _ = C (D₂ - D₁) := shiftAlgEquiv_C c _
      have hg_dec : g = linForm (a₁_vec + a₂_vec) + (H₁ + H₂) + C (D₁ + D₂) := by
        rw [← hh₁h₂, hh₁_dec, hh₂_dec, linForm_add, map_add]
        ring
      have hH12_zero : eval 0 (H₁ + H₂) = 0 := by
        rw [map_add, hH₁_zero, hH₂_zero, add_zero]
      refine ⟨a₁_vec + a₂_vec, H₁ + H₂, D₁ + D₂, hH₁_inv.add hH₂_inv, hH12_zero,
        hg_dec, Or.inr ⟨a₁_vec, a₂_vec, H₁, H₂, D₁, D₂, hH₁_inv, hH₁_zero, hH₂_inv, hH₂_zero,
          hne_forms, rfl, rfl, rfl, hrel1, hrel2, fun z ↦ ?_⟩⟩
      have hf1 := (trinomial_solve_FG hω_ne hsa_ne hsb_ne (hU_fac z) (hV_fac z)).1
      rw [hf1, hh₁_dec, hh₂_dec]
    · -- Sub-case B2: `d₂ = C lam₃` and `d₁ - d₃ = C lam₄`, impossible since `d₃` is non-constant.
      exfalso
      have hshift_sum : shiftAlgEquiv c (h₂ - h₁) + (h₂ - h₁) = C (lam₃ - lam₄) := by
        have h1 : shiftAlgEquiv c (h₂ - h₁) + (h₂ - h₁) = d₂ - (d₁ - d₃) := by
          simp only [d₁, d₂, d₃, map_sub]
          ring
        rw [h1, hlam₃, hlam₄, map_sub]
      have hh₂₁_const := eq_C_of_shiftAlgEquiv_add_eq_C hshift_sum
      apply hd₃_const
      refine ⟨(lam₃ - lam₄) / 2, ?_⟩
      calc d₃ = shiftAlgEquiv c (h₂ - h₁) := by simp [d₃]
        _ = shiftAlgEquiv c (C ((lam₃ - lam₄) / 2)) := by rw [hh₂₁_const]
        _ = C ((lam₃ - lam₄) / 2) := shiftAlgEquiv_C c _

private theorem theorem33_aux {n : ℕ} {a b ω γ₁ γ₂ : ℂ} {c : Fin n → ℂ} (hc : c ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) (hωab : ω ^ 2 ≠ a * b)
    {g : MvPolynomial (Fin n) ℂ}
    {f : (Fin n → ℂ) → ℂ} (htrans : IsTranscendentalMvEntire f) (hfin : IsFiniteMvOrder f)
    (heq : SatisfiesEq33 n a b ω γ₁ γ₂ c g f) :
    ∃ (sa sb Δ ω₁ ω₂ : ℂ),
      sa ^ 2 = a ∧ sb ^ 2 = b ∧ Δ ^ 2 = ω ^ 2 - a * b ∧
      ω₁ = (-ω + Δ) / (sa * sb) ∧ ω₂ = (-ω - Δ) / (sa * sb) ∧
      ∃ (a_vec : Fin n → ℂ) (H : MvPolynomial (Fin n) ℂ) (B₃ : ℂ),
        H.IsShiftInvariant c ∧ eval 0 H = 0 ∧
        g = linForm a_vec + H + C B₃ ∧
        ((∃ ξ : ℂ,
          ξ ≠ 0 ∧ ω₂ * ξ ^ 2 - ω₁ ≠ 0 ∧
          exp ((∑ j, a_vec j * c j) / 2) =
            ((ω₁ * γ₂ * sb - sa) - (ω₂ * γ₂ * sb - sa) * ξ ^ 2) /
              (γ₁ * sb * (ω₂ * ξ ^ 2 - ω₁)) ∧
          ∀ z : Fin n → ℂ,
            f z = ((ω₂ * ξ ^ 2 - ω₁) / (ξ * sa * (ω₂ - ω₁))) *
              exp (eval z (linForm a_vec + H + C B₃) / 2)) ∨
        (∃ (a₁_vec a₂_vec : Fin n → ℂ) (H₁ H₂ : MvPolynomial (Fin n) ℂ) (D₁ D₂ : ℂ),
          H₁.IsShiftInvariant c ∧ eval 0 H₁ = 0 ∧
          H₂.IsShiftInvariant c ∧ eval 0 H₂ = 0 ∧
          linForm a₁_vec + H₁ ≠ linForm a₂_vec + H₂ ∧
          a_vec = a₁_vec + a₂_vec ∧ H = H₁ + H₂ ∧ B₃ = D₁ + D₂ ∧
          (-(ω₂ * γ₂ * sb - sa) / (ω₂ * γ₁ * sb)) * exp (-∑ j, a₁_vec j * c j) = 1 ∧
          (-(ω₁ * γ₂ * sb - sa) / (ω₁ * γ₁ * sb)) * exp (-∑ j, a₂_vec j * c j) = 1 ∧
          ∀ z : Fin n → ℂ,
            f z = (ω₂ * exp (eval z (linForm a₁_vec + H₁ + C D₁)) -
              ω₁ * exp (eval z (linForm a₂_vec + H₂ + C D₂))) / (sa * (ω₂ - ω₁)))) := by
  obtain ⟨sa, hsa⟩ := exists_complex_sq a
  obtain ⟨sb, hsb⟩ := exists_complex_sq b
  obtain ⟨Δ, hΔ⟩ := exists_complex_sq (ω ^ 2 - a * b)
  have hsa_ne : sa ≠ 0 := fun h ↦ ha (by rw [← hsa, h]; ring)
  have hsb_ne : sb ≠ 0 := fun h ↦ hb (by rw [← hsb, h]; ring)
  have hΔ_ne : Δ ≠ 0 := fun h ↦ hωab (sub_eq_zero.mp (by rw [← hΔ, h]; ring))
  let ω₁ : ℂ := (-ω + Δ) / (sa * sb)
  let ω₂ : ℂ := (-ω - Δ) / (sa * sb)
  have hω_ne : ω₁ ≠ ω₂ := by
    intro heq_ω
    have hdiff : ω₁ - ω₂ = 2 * Δ / (sa * sb) := by dsimp [ω₁, ω₂]; ring
    rw [heq_ω, sub_self] at hdiff
    exact div_ne_zero (mul_ne_zero two_ne_zero hΔ_ne) (mul_ne_zero hsa_ne hsb_ne) hdiff.symm
  have hω_sum : ω₁ + ω₂ = -(2 * ω) / (sa * sb) := by dsimp [ω₁, ω₂]; ring
  have hω_prod : ω₁ * ω₂ = 1 := by
    dsimp [ω₁, ω₂]
    have hnum : (-ω + Δ) * (-ω - Δ) = ω ^ 2 - Δ ^ 2 := by ring
    rw [div_mul_div_comm, hnum, hΔ, ← hsa, ← hsb]
    have hden : sa * sb * (sa * sb) = sa ^ 2 * sb ^ 2 := by ring
    rw [hden]
    have hden_ne : sa ^ 2 * sb ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hsa_ne) (pow_ne_zero 2 hsb_ne)
    have hsub : ω ^ 2 - (ω ^ 2 - sa ^ 2 * sb ^ 2) = sa ^ 2 * sb ^ 2 := by ring
    rw [hsub, div_self hden_ne]
  exact ⟨sa, sb, Δ, ω₁, ω₂, hsa, hsb, hΔ, rfl, rfl,
    trinomial_classification_with_roots hc ha hb hγ₁ hγ₂ hsa hsb hω_ne hω_sum hω_prod
      htrans hfin heq⟩

/-- **Theorem 3.3 (`main.tex:462-486`, Ahamed–Mandal 2023).**
Let `c ∈ ℂⁿ \ {0}`, `a * b ≠ 0`, `γ₁, γ₂ ≠ 0`, `ω ≠ 0`, and `ω ^ 2 ≠ a * b`.
If `f : (Fin n → ℂ) → ℂ` is a finite-order transcendental entire solution of
`SatisfiesEq33 n a b ω γ₁ γ₂ c g f`, then `g = linForm a_vec + H + C B₃` for a
`c`-shift-invariant polynomial `H` with `eval 0 H = 0`, and either:
1. `f(z) = ((ω₂ ξ² - ω₁) / (ξ √a (ω₂ - ω₁))) * exp(g(z) / 2)` where `ξ ≠ 0` and
   `exp(L(c) / 2) = ((ω₁ γ₂ √b - √a) - (ω₂ γ₂ √b - √a) ξ²) / (γ₁ √b (ω₂ ξ² - ω₁))`; or
2. `f(z) = (ω₂ exp(L₁(z) + H₁(z) + D₁) - ω₁ exp(L₂(z) + H₂(z) + D₂)) / (√a (ω₂ - ω₁))` with
   `L₁ + H₁ ≠ L₂ + H₂`, `g = L₁ + L₂ + H₁ + H₂ + D₁ + D₂`,
   `-(ω₂ γ₂ √b - √a) / (ω₂ γ₁ √b) * exp(-L₁(c)) = 1`, and
   `-(ω₁ γ₂ √b - √a) / (ω₁ γ₁ √b) * exp(-L₂(c)) = 1`. -/
theorem theorem33 {n : ℕ} {a b ω γ₁ γ₂ : ℂ} {c : Fin n → ℂ} (hc : c ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (_hω0 : ω ≠ 0) (hωab : ω ^ 2 ≠ a * b)
    {g : MvPolynomial (Fin n) ℂ}
    {f : (Fin n → ℂ) → ℂ} (htrans : IsTranscendentalMvEntire f) (hfin : IsFiniteMvOrder f)
    (heq : SatisfiesEq33 n a b ω γ₁ γ₂ c g f) :
    ∃ (sa sb Δ ω₁ ω₂ : ℂ),
      sa ^ 2 = a ∧ sb ^ 2 = b ∧ Δ ^ 2 = ω ^ 2 - a * b ∧
      ω₁ = (-ω + Δ) / (sa * sb) ∧ ω₂ = (-ω - Δ) / (sa * sb) ∧
      ∃ (a_vec : Fin n → ℂ) (H : MvPolynomial (Fin n) ℂ) (B₃ : ℂ),
        H.IsShiftInvariant c ∧ eval 0 H = 0 ∧
        g = linForm a_vec + H + C B₃ ∧
        ((∃ ξ : ℂ,
          ξ ≠ 0 ∧ ω₂ * ξ ^ 2 - ω₁ ≠ 0 ∧
          exp ((∑ j, a_vec j * c j) / 2) =
            ((ω₁ * γ₂ * sb - sa) - (ω₂ * γ₂ * sb - sa) * ξ ^ 2) /
              (γ₁ * sb * (ω₂ * ξ ^ 2 - ω₁)) ∧
          ∀ z : Fin n → ℂ,
            f z = ((ω₂ * ξ ^ 2 - ω₁) / (ξ * sa * (ω₂ - ω₁))) *
              exp (eval z (linForm a_vec + H + C B₃) / 2)) ∨
        (∃ (a₁_vec a₂_vec : Fin n → ℂ) (H₁ H₂ : MvPolynomial (Fin n) ℂ) (D₁ D₂ : ℂ),
          H₁.IsShiftInvariant c ∧ eval 0 H₁ = 0 ∧
          H₂.IsShiftInvariant c ∧ eval 0 H₂ = 0 ∧
          linForm a₁_vec + H₁ ≠ linForm a₂_vec + H₂ ∧
          a_vec = a₁_vec + a₂_vec ∧ H = H₁ + H₂ ∧ B₃ = D₁ + D₂ ∧
          (-(ω₂ * γ₂ * sb - sa) / (ω₂ * γ₁ * sb)) * exp (-∑ j, a₁_vec j * c j) = 1 ∧
          (-(ω₁ * γ₂ * sb - sa) / (ω₁ * γ₁ * sb)) * exp (-∑ j, a₂_vec j * c j) = 1 ∧
          ∀ z : Fin n → ℂ,
            f z = (ω₂ * exp (eval z (linForm a₁_vec + H₁ + C D₁)) -
              ω₁ * exp (eval z (linForm a₂_vec + H₂ + C D₂))) / (sa * (ω₂ - ω₁)))) :=
  theorem33_aux hc ha hb hγ₁ hγ₂ hωab htrans hfin heq

/-- **Corollary 3.2 (`main.tex:518-546`).**
Two-variable (`n = 2`) specialization of Theorem 3.3 under `ω ^ 2 ≠ a * b`, expressing every
`c`-shift-invariant polynomial in `ℂ²` as a univariate polynomial in `s = c 1 * z 0 - c 0 * z 1`. -/
theorem corollary32 {a b ω γ₁ γ₂ : ℂ} {c : Fin 2 → ℂ} (hc : c ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    (hωab : ω ^ 2 ≠ a * b)
    {g : MvPolynomial (Fin 2) ℂ}
    {f : (Fin 2 → ℂ) → ℂ} (htrans : IsTranscendentalMvEntire f) (hfin : IsFiniteMvOrder f)
    (heq : SatisfiesEq33 2 a b ω γ₁ γ₂ c g f) :
    ∃ (sa sb Δ ω₁ ω₂ : ℂ),
      sa ^ 2 = a ∧ sb ^ 2 = b ∧ Δ ^ 2 = ω ^ 2 - a * b ∧
      ω₁ = (-ω + Δ) / (sa * sb) ∧ ω₂ = (-ω - Δ) / (sa * sb) ∧
      ∃ (a₁ a₂ B₃ : ℂ) (PH : Polynomial ℂ),
        g = C a₁ * X 0 + C a₂ * X 1 +
          Polynomial.aeval (C (c 1) * X 0 - C (c 0) * X 1) PH + C B₃ ∧
        ((∃ ξ : ℂ,
          ξ ≠ 0 ∧ ω₂ * ξ ^ 2 - ω₁ ≠ 0 ∧
          exp ((a₁ * c 0 + a₂ * c 1) / 2) =
            ((ω₁ * γ₂ * sb - sa) - (ω₂ * γ₂ * sb - sa) * ξ ^ 2) /
              (γ₁ * sb * (ω₂ * ξ ^ 2 - ω₁)) ∧
          ∀ z : Fin 2 → ℂ,
            f z = ((ω₂ * ξ ^ 2 - ω₁) / (ξ * sa * (ω₂ - ω₁))) *
              exp ((a₁ * z 0 + a₂ * z 1 +
                PH.eval (c 1 * z 0 - c 0 * z 1) + B₃) / 2)) ∨
        (∃ (a₁₁ a₁₂ a₂₁ a₂₂ D₁ D₂ : ℂ) (PH₁ PH₂ : Polynomial ℂ),
          (C a₁₁ * X 0 + C a₁₂ * X 1 +
              Polynomial.aeval (C (c 1) * X 0 - C (c 0) * X 1) PH₁ : MvPolynomial (Fin 2) ℂ) ≠
            C a₂₁ * X 0 + C a₂₂ * X 1 +
              Polynomial.aeval (C (c 1) * X 0 - C (c 0) * X 1) PH₂ ∧
          a₁ = a₁₁ + a₂₁ ∧ a₂ = a₁₂ + a₂₂ ∧ PH = PH₁ + PH₂ ∧ B₃ = D₁ + D₂ ∧
          (-(ω₂ * γ₂ * sb - sa) / (ω₂ * γ₁ * sb)) * exp (-(a₁₁ * c 0 + a₁₂ * c 1)) = 1 ∧
          (-(ω₁ * γ₂ * sb - sa) / (ω₁ * γ₁ * sb)) * exp (-(a₂₁ * c 0 + a₂₂ * c 1)) = 1 ∧
          ∀ z : Fin 2 → ℂ,
            f z = (ω₂ * exp (a₁₁ * z 0 + a₁₂ * z 1 + PH₁.eval (c 1 * z 0 - c 0 * z 1) + D₁) -
              ω₁ * exp (a₂₁ * z 0 + a₂₂ * z 1 + PH₂.eval (c 1 * z 0 - c 0 * z 1) + D₂)) /
              (sa * (ω₂ - ω₁)))) := by
  obtain ⟨sa, sb, Δ, ω₁, ω₂, hsa, hsb, hΔ, hω₁, hω₂, a_vec, H, B₃, hH_inv, _, hg_eq, hcases⟩ :=
    theorem33_aux hc ha hb hγ₁ hγ₂ hωab htrans hfin heq
  obtain ⟨PH, rfl⟩ := (isShiftInvariant_fin_two_iff hc).mp hH_inv
  have hlin_expand : linForm a_vec = C (a_vec 0) * X 0 + C (a_vec 1) * X 1 := by
    simp [linForm_def, Fin.sum_univ_two]
  have hsum_expand : ∑ j : Fin 2, a_vec j * c j = a_vec 0 * c 0 + a_vec 1 * c 1 := by
    simp [Fin.sum_univ_two]
  refine ⟨sa, sb, Δ, ω₁, ω₂, hsa, hsb, hΔ, hω₁, hω₂, a_vec 0, a_vec 1, B₃, PH, ?_, ?_⟩
  · rw [hg_eq, hlin_expand]
  · rcases hcases with
        ⟨ξ, hξ, hωξ, hexp_a, hf_case1⟩ |
        ⟨a₁_vec, a₂_vec, H₁, H₂, D₁, D₂, hH₁_inv, _, hH₂_inv, _, hne12, ha_eq, hH_eq, hB_eq,
          hrel1, hrel2, hf_case2⟩
    · left
      refine ⟨ξ, hξ, hωξ, ?_, ?_⟩
      · rwa [hsum_expand] at hexp_a
      · intro z
        have hz := hf_case1 z
        simp only [map_add, eval_linForm, Fin.sum_univ_two, eval_aeval_mvPolynomial,
          map_sub, map_mul, eval_C, eval_X] at hz
        simpa [add_assoc] using hz
    · right
      obtain ⟨PH₁, rfl⟩ := (isShiftInvariant_fin_two_iff hc).mp hH₁_inv
      obtain ⟨PH₂, rfl⟩ := (isShiftInvariant_fin_two_iff hc).mp hH₂_inv
      have hPH_eq : PH = PH₁ + PH₂ := by
        apply aeval_fin_two_injective hc
        dsimp only
        rw [map_add]
        exact hH_eq
      have hlin1 : linForm a₁_vec = C (a₁_vec 0) * X 0 + C (a₁_vec 1) * X 1 := by
        simp [linForm_def, Fin.sum_univ_two]
      have hlin2 : linForm a₂_vec = C (a₂_vec 0) * X 0 + C (a₂_vec 1) * X 1 := by
        simp [linForm_def, Fin.sum_univ_two]
      rw [hlin1, hlin2] at hne12
      refine ⟨a₁_vec 0, a₁_vec 1, a₂_vec 0, a₂_vec 1, D₁, D₂, PH₁, PH₂,
        hne12,
        congrFun ha_eq 0, congrFun ha_eq 1, hPH_eq, hB_eq,
        by simpa [Fin.sum_univ_two] using hrel1,
        by simpa [Fin.sum_univ_two] using hrel2,
        fun z ↦ ?_⟩
      have hz := hf_case2 z
      simp only [map_add, eval_linForm, Fin.sum_univ_two, eval_aeval_mvPolynomial,
        map_sub, map_mul, eval_C, eval_X] at hz
      simpa [add_assoc] using hz

private lemma normSq_sum_ne_zero {n : ℕ} {c : Fin n → ℂ} (hc : c ≠ 0) :
    (∑ j : Fin n, (Complex.normSq (c j) : ℂ)) ≠ 0 := by
  intro h0
  have hre : (∑ j, Complex.normSq (c j)) = 0 := by
    simpa using congrArg Complex.re h0
  apply hc
  ext j
  have hj0 : Complex.normSq (c j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg (c i)).mp hre j
      (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp hj0

private lemma dualLinearShift_props {n : ℕ} {c : Fin n → ℂ} (hc : c ≠ 0) :
    let L₁ : (Fin n → ℂ) → ℂ :=
      fun z ↦ (∑ j, star (c j) * z j) / (∑ j, (Complex.normSq (c j) : ℂ))
    Differentiable ℂ L₁ ∧ ∀ z : Fin n → ℂ, L₁ (z + c) = L₁ z + 1 := by
  intro L₁
  have hnormC_ne : (∑ j : Fin n, (Complex.normSq (c j) : ℂ)) ≠ 0 := normSq_sum_ne_zero hc
  have hdiff : Differentiable ℂ L₁ := by
    have hsum : Differentiable ℂ (fun z : Fin n → ℂ ↦ ∑ j, star (c j) * z j) :=
      Differentiable.fun_sum fun j _ ↦ (differentiable_apply j).const_mul (star (c j))
    simpa only [L₁, div_eq_mul_inv] using hsum.mul_const _
  refine ⟨hdiff, fun z ↦ ?_⟩
  have hcc : ∑ j : Fin n, star (c j) * c j = ∑ j : Fin n, (Complex.normSq (c j) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    apply Complex.ext
    · simp [Complex.normSq_apply]
    · simp; ring
  dsimp only [L₁]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hcc]
  field_simp [hnormC_ne]

private lemma eq36_homog_iff_periodic_factor {n : ℕ} {sa sb sgn₁ γ₁ γ₂ α : ℂ}
    {c : Fin n → ℂ} (hc : c ≠ 0) (hsb_ne : sb ≠ 0) (hsgn₁ : sgn₁ ^ 2 = 1) (hγ₁ : γ₁ ≠ 0)
    (hα : exp α = -(sa + sgn₁ * γ₂ * sb) / (sgn₁ * γ₁ * sb))
    {f fp : (Fin n → ℂ) → ℂ} (hfp_diff : Differentiable ℂ fp)
    {rhs : (Fin n → ℂ) → ℂ}
    (hfp_rhs : ∀ z, sa * fp z + sgn₁ * sb * (γ₁ * fp (z + c) + γ₂ * fp z) = rhs z) :
    (Differentiable ℂ f ∧
      ∀ z, sa * f z + sgn₁ * sb * (γ₁ * f (z + c) + γ₂ * f z) = rhs z) ↔
      ∃ π : (Fin n → ℂ) → ℂ,
        Differentiable ℂ π ∧
        (∀ z : Fin n → ℂ, π (z + c) = π z) ∧
        ∀ z : Fin n → ℂ,
          f z = exp (α * (∑ j, star (c j) * z j) /
              (∑ j, (Complex.normSq (c j) : ℂ))) * π z + fp z := by
  have hsgn₁_ne : sgn₁ ≠ 0 := fun h ↦ zero_ne_one (by rw [← hsgn₁, h]; ring)
  obtain ⟨hL₁_diff, hL₁_shift⟩ := dualLinearShift_props hc
  let Lμ : (Fin n → ℂ) → ℂ :=
    fun z ↦ α * (∑ j, star (c j) * z j) / (∑ j, (Complex.normSq (c j) : ℂ))
  have hLμ_eq : ∀ z, Lμ z = α * ((∑ j, star (c j) * z j) /
      (∑ j, (Complex.normSq (c j) : ℂ))) := fun z ↦ by dsimp [Lμ]; ring
  have hLμ_diff : Differentiable ℂ Lμ := by
    simpa only [← hLμ_eq] using hL₁_diff.const_mul α
  have hLμ_shift : ∀ z : Fin n → ℂ, Lμ (z + c) = Lμ z + α := fun z ↦ by
    have hL₁ := hL₁_shift z
    dsimp only at hL₁
    rw [hLμ_eq (z + c), hL₁, mul_add, mul_one, ← hLμ_eq z]
  constructor
  · rintro ⟨hf_diff, hf_rhs⟩
    let π : (Fin n → ℂ) → ℂ := fun z ↦ exp (-Lμ z) * (f z - fp z)
    have hπ_diff : Differentiable ℂ π :=
      hLμ_diff.neg.cexp.mul (hf_diff.sub hfp_diff)
    have hπ_per : ∀ z : Fin n → ℂ, π (z + c) = π z := by
      intro z
      have hhom : sa * (f z - fp z) +
          sgn₁ * sb * (γ₁ * (f (z + c) - fp (z + c)) + γ₂ * (f z - fp z)) = 0 := by
        linear_combination hf_rhs z - hfp_rhs z
      have hshift : f (z + c) - fp (z + c) = exp α * (f z - fp z) := by
        have h1 : sgn₁ * γ₁ * sb * (f (z + c) - fp (z + c)) =
            -(sa + sgn₁ * γ₂ * sb) * (f z - fp z) := by
          linear_combination hhom
        rw [hα]
        have hden_ne : sgn₁ * γ₁ * sb ≠ 0 := mul_ne_zero (mul_ne_zero hsgn₁_ne hγ₁) hsb_ne
        field_simp [hden_ne]
        linear_combination h1
      dsimp only [π]
      rw [hLμ_shift z, hshift, neg_add, exp_add]
      calc exp (-Lμ z) * exp (-α) * (exp α * (f z - fp z))
          = exp (-Lμ z) * (exp (-α) * exp α) * (f z - fp z) := by ring
        _ = exp (-Lμ z) * (f z - fp z) := by rw [← exp_add, neg_add_cancel, exp_zero, mul_one]
    refine ⟨π, hπ_diff, hπ_per, fun z ↦ ?_⟩
    dsimp only [π]
    calc f z = (exp (Lμ z) * exp (-Lμ z)) * (f z - fp z) + fp z := by
          rw [← exp_add, add_neg_cancel, exp_zero, one_mul]; ring
      _ = exp (Lμ z) * (exp (-Lμ z) * (f z - fp z)) + fp z := by ring
  · rintro ⟨π, hπ_diff, hπ_per, hf_eq⟩
    have hf_fun : f = fun z ↦ exp (Lμ z) * π z + fp z := funext hf_eq
    refine ⟨hf_fun ▸ (hLμ_diff.cexp.mul hπ_diff).add hfp_diff, fun z ↦ ?_⟩
    have h_eq : ∀ w, f w = exp (Lμ w) * π w + fp w := hf_eq
    rw [h_eq (z + c), h_eq z, hLμ_shift z, exp_add, hα, hπ_per z]
    have hμ_cancel :
        sgn₁ * sb * (γ₁ * (exp (Lμ z) * (-(sa + sgn₁ * γ₂ * sb) / (sgn₁ * γ₁ * sb)) * π z)) =
          -(sa + sgn₁ * γ₂ * sb) * (exp (Lμ z) * π z) := by
      field_simp [hsgn₁_ne, hγ₁, hsb_ne]
    calc sa * (exp (Lμ z) * π z + fp z) +
          sgn₁ * sb *
            (γ₁ * (exp (Lμ z) * (-(sa + sgn₁ * γ₂ * sb) / (sgn₁ * γ₁ * sb)) * π z +
                fp (z + c)) +
              γ₂ * (exp (Lμ z) * π z + fp z))
        = (sa + sgn₁ * γ₂ * sb) * (exp (Lμ z) * π z) +
            sgn₁ * sb * (γ₁ * (exp (Lμ z) *
              (-(sa + sgn₁ * γ₂ * sb) / (sgn₁ * γ₁ * sb)) * π z)) +
            (sa * fp z + sgn₁ * sb * (γ₁ * fp (z + c) + γ₂ * fp z)) := by ring
      _ = rhs z := by rw [hμ_cancel, hfp_rhs z]; ring

/-- **Remark 3.5 (Cases 1–2 construction, `main.tex:548-569`, Ahamed–Mandal 2023).**
When `ω = sgn₁ * sa * sb` (`ω ^ 2 = a * b`), the quadratic trinomial equation (2.4)
reduces to `SatisfiesEq36` (equation (3.1) at `main.tex:550`). Whenever `g` is `c`-shift-invariant
(`g(z + c) = g(z)`), `π` is an entire `c`-periodic function on `ℂⁿ`, `b ≠ 0`,
`sa + sgn₁ * γ₂ * sb ≠ 0`, and `sa + sgn₁ * (γ₁ + γ₂) * sb ≠ 0`, the function
`f(z) = exp (L_μ(z)) * π(z) + sgn₂ * exp (eval z g / 2) / (sa + sgn₁ * (γ₁ + γ₂) * sb)`
(with `exp (L_μ(c)) = -(sa + sgn₁ * γ₂ * sb) / (sgn₁ * γ₁ * sb)`) is an entire solution of
`SatisfiesEq36`, and hence also of `SatisfiesEq33` with `ω = sgn₁ * sa * sb`. -/
theorem remark34_periodic_solution {n : ℕ} {a b sa sb sgn₁ sgn₂ γ₁ γ₂ : ℂ} {c : Fin n → ℂ}
    (hc : c ≠ 0) (hb : b ≠ 0) (hsa : sa ^ 2 = a) (hsb : sb ^ 2 = b)
    (hsgn₁ : sgn₁ ^ 2 = 1) (hsgn₂ : sgn₂ ^ 2 = 1)
    (hγ₁ : γ₁ ≠ 0) (hden1 : sa + sgn₁ * γ₂ * sb ≠ 0)
    (hden2 : sa + sgn₁ * (γ₁ + γ₂) * sb ≠ 0)
    {g : MvPolynomial (Fin n) ℂ} (hg_inv : g.IsShiftInvariant c)
    {π : (Fin n → ℂ) → ℂ} (hπ_diff : Differentiable ℂ π)
    (hπ_per : ∀ z : Fin n → ℂ, π (z + c) = π z) :
    ∃ (α : ℂ) (f : (Fin n → ℂ) → ℂ),
      exp α = -(sa + sgn₁ * γ₂ * sb) / (sgn₁ * γ₁ * sb) ∧
      Differentiable ℂ f ∧
      (∀ z : Fin n → ℂ,
        f z = exp (α * (∑ j, star (c j) * z j) / (∑ j, (Complex.normSq (c j) : ℂ))) * π z +
          sgn₂ * exp (eval z g / 2) / (sa + sgn₁ * (γ₁ + γ₂) * sb)) ∧
      SatisfiesEq36 n sa sb sgn₁ sgn₂ γ₁ γ₂ c g f ∧
      SatisfiesEq33 n a b (sgn₁ * sa * sb) γ₁ γ₂ c g f := by
  have hsb_ne : sb ≠ 0 := fun h ↦ hb (by rw [← hsb, h]; ring)
  have hsgn₁_ne : sgn₁ ≠ 0 := fun h ↦ zero_ne_one (by rw [← hsgn₁, h]; ring)
  let μ : ℂ := -(sa + sgn₁ * γ₂ * sb) / (sgn₁ * γ₁ * sb)
  have hμ_ne : μ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hden1)
    (mul_ne_zero (mul_ne_zero hsgn₁_ne hγ₁) hsb_ne)
  let α : ℂ := Complex.log μ
  have hα : exp α = μ := Complex.exp_log hμ_ne
  let f : (Fin n → ℂ) → ℂ := fun z ↦
    exp (α * (∑ j, star (c j) * z j) / (∑ j, (Complex.normSq (c j) : ℂ))) * π z +
      sgn₂ * exp (eval z g / 2) / (sa + sgn₁ * (γ₁ + γ₂) * sb)
  let fp : (Fin n → ℂ) → ℂ :=
    fun z ↦ sgn₂ * exp (eval z g / 2) / (sa + sgn₁ * (γ₁ + γ₂) * sb)
  have hfp_diff : Differentiable ℂ fp := by
    have hg_half : Differentiable ℂ (fun z : Fin n → ℂ ↦ eval z g / 2) := by
      simpa only [div_eq_mul_inv] using (differentiable_mvPolynomial_eval g).mul_const (2 : ℂ)⁻¹
    simpa only [fp, div_eq_mul_inv] using
      (hg_half.cexp.const_mul sgn₂).mul_const (sa + sgn₁ * (γ₁ + γ₂) * sb)⁻¹
  have hfp_rhs : ∀ z, sa * fp z + sgn₁ * sb * (γ₁ * fp (z + c) + γ₂ * fp z) =
      sgn₂ * exp (eval z g / 2) := by
    intro z
    have hg_zc : eval (z + c) g = eval z g := isShiftInvariant_iff_forall_eval.mp hg_inv z
    dsimp only [fp]
    rw [hg_zc]
    field_simp [hden2]
  have hiff := eq36_homog_iff_periodic_factor hc hsb_ne hsgn₁ hγ₁ hα hfp_diff
    hfp_rhs (f := f)
  obtain ⟨hf_diff, hf36⟩ := hiff.mpr ⟨π, hπ_diff, hπ_per, fun _ ↦ rfl⟩
  rw [← satisfiesEq36_def] at hf36
  exact ⟨α, f, hα, hf_diff, fun _ ↦ rfl, hf36, hf36.toSatisfiesEq33 hsa hsb hsgn₁ hsgn₂⟩

/-- **Remark 3.5 (Cases 1–2 necessity and sufficiency, `main.tex:548-569`).**
For any `c`-shift-invariant polynomial `g` (`g(z + c) = g(z)`), an entire function
`f : (Fin n → ℂ) → ℂ` solves equation (3.1) (`SatisfiesEq36`) if and only if
`f(z) = exp (L_μ(z)) * π(z) + sgn₂ * exp (eval z g / 2) / (sa + sgn₁ * (γ₁ + γ₂) * sb)`
for some entire `c`-periodic function `π` (`π(z + c) = π(z)`). -/
theorem remark35_periodic_solution_iff {n : ℕ} {sa sb sgn₁ sgn₂ γ₁ γ₂ : ℂ}
    {c : Fin n → ℂ} (hc : c ≠ 0) (hsb_ne : sb ≠ 0) (hsgn₁ : sgn₁ ^ 2 = 1)
    (hγ₁ : γ₁ ≠ 0) (hden2 : sa + sgn₁ * (γ₁ + γ₂) * sb ≠ 0)
    {g : MvPolynomial (Fin n) ℂ} (hg_inv : g.IsShiftInvariant c)
    {α : ℂ} (hα : exp α = -(sa + sgn₁ * γ₂ * sb) / (sgn₁ * γ₁ * sb))
    (f : (Fin n → ℂ) → ℂ) :
    (Differentiable ℂ f ∧ SatisfiesEq36 n sa sb sgn₁ sgn₂ γ₁ γ₂ c g f) ↔
      ∃ π : (Fin n → ℂ) → ℂ,
        Differentiable ℂ π ∧
        (∀ z : Fin n → ℂ, π (z + c) = π z) ∧
        ∀ z : Fin n → ℂ,
          f z = exp (α * (∑ j, star (c j) * z j) /
              (∑ j, (Complex.normSq (c j) : ℂ))) * π z +
            sgn₂ * exp (eval z g / 2) / (sa + sgn₁ * (γ₁ + γ₂) * sb) := by
  let fp : (Fin n → ℂ) → ℂ :=
    fun z ↦ sgn₂ * exp (eval z g / 2) / (sa + sgn₁ * (γ₁ + γ₂) * sb)
  have hfp_diff : Differentiable ℂ fp := by
    have hg_half : Differentiable ℂ (fun z : Fin n → ℂ ↦ eval z g / 2) := by
      simpa only [div_eq_mul_inv] using (differentiable_mvPolynomial_eval g).mul_const (2 : ℂ)⁻¹
    simpa only [fp, div_eq_mul_inv] using
      (hg_half.cexp.const_mul sgn₂).mul_const (sa + sgn₁ * (γ₁ + γ₂) * sb)⁻¹
  have hfp_rhs : ∀ z, sa * fp z + sgn₁ * sb * (γ₁ * fp (z + c) + γ₂ * fp z) =
      sgn₂ * exp (eval z g / 2) := by
    intro z
    have hg_zc : eval (z + c) g = eval z g := isShiftInvariant_iff_forall_eval.mp hg_inv z
    dsimp only [fp]
    rw [hg_zc]
    field_simp [hden2]
  simpa only [satisfiesEq36_def] using
    eq36_homog_iff_periodic_factor hc hsb_ne hsgn₁ hγ₁ hα hfp_diff
      hfp_rhs (f := f)

/-- **Remark 3.5 (Case 3 repaired, non-resonant regime, `main.tex:571-578`).**
When `g = linForm α_v + H₁ + C B` has constant shift difference (`H₁.IsShiftInvariant c`) and
`sa + sgn₁ * γ₂ * sb + sgn₁ * γ₁ * sb * exp ((∑ j, α_v j * c j) / 2) ≠ 0`, an entire function
`f : (Fin n → ℂ) → ℂ` solves equation (3.1) (`SatisfiesEq36`) if and only if
`f(z) = exp (L_μ(z)) * π(z) + sgn₂ * exp (eval z g / 2) /`
`(sa + sgn₁ * γ₂ * sb + sgn₁ * γ₁ * sb * exp (L(c) / 2))`
for some entire `c`-periodic function `π`. -/
theorem remark35_case3_nonresonant_iff {n : ℕ} {sa sb sgn₁ sgn₂ γ₁ γ₂ : ℂ}
    {c : Fin n → ℂ} (hc : c ≠ 0) (hsb_ne : sb ≠ 0) (hsgn₁ : sgn₁ ^ 2 = 1)
    (hγ₁ : γ₁ ≠ 0)
    {α_v : Fin n → ℂ} {H₁ : MvPolynomial (Fin n) ℂ} (hH₁_inv : H₁.IsShiftInvariant c) (B : ℂ)
    (hden : sa + sgn₁ * γ₂ * sb +
      sgn₁ * γ₁ * sb * exp ((∑ j, α_v j * c j) / 2) ≠ 0)
    {α : ℂ} (hα : exp α = -(sa + sgn₁ * γ₂ * sb) / (sgn₁ * γ₁ * sb))
    (f : (Fin n → ℂ) → ℂ) :
    let g : MvPolynomial (Fin n) ℂ := linForm α_v + H₁ + C B
    (Differentiable ℂ f ∧ SatisfiesEq36 n sa sb sgn₁ sgn₂ γ₁ γ₂ c g f) ↔
      ∃ π : (Fin n → ℂ) → ℂ,
        Differentiable ℂ π ∧
        (∀ z : Fin n → ℂ, π (z + c) = π z) ∧
        ∀ z : Fin n → ℂ,
          f z = exp (α * (∑ j, star (c j) * z j) /
              (∑ j, (Complex.normSq (c j) : ℂ))) * π z +
            sgn₂ * exp (eval z g / 2) /
              (sa + sgn₁ * γ₂ * sb +
                sgn₁ * γ₁ * sb * exp ((∑ j, α_v j * c j) / 2)) := by
  intro g
  let μg : ℂ := exp ((∑ j, α_v j * c j) / 2)
  let denom : ℂ := sa + sgn₁ * γ₂ * sb + sgn₁ * γ₁ * sb * μg
  let fp : (Fin n → ℂ) → ℂ := fun z ↦ sgn₂ * exp (eval z g / 2) / denom
  have hfp_diff : Differentiable ℂ fp := by
    have hg_half : Differentiable ℂ (fun z : Fin n → ℂ ↦ eval z g / 2) := by
      simpa only [div_eq_mul_inv] using (differentiable_mvPolynomial_eval g).mul_const (2 : ℂ)⁻¹
    simpa only [fp, div_eq_mul_inv] using (hg_half.cexp.const_mul sgn₂).mul_const denom⁻¹
  have hfp_rhs : ∀ z, sa * fp z + sgn₁ * sb * (γ₁ * fp (z + c) + γ₂ * fp z) =
      sgn₂ * exp (eval z g / 2) := by
    intro z
    have hH_zc : eval (z + c) H₁ = eval z H₁ := isShiftInvariant_iff_forall_eval.mp hH₁_inv z
    have hg_zc : eval (z + c) g / 2 = eval z g / 2 + (∑ j, α_v j * c j) / 2 := by
      simp only [g, map_add, eval_linForm, Pi.add_apply, hH_zc, eval_C]
      simp only [mul_add, Finset.sum_add_distrib]
      ring
    dsimp only [fp]
    rw [hg_zc, exp_add]
    have hmul : sa * (sgn₂ * exp (eval z g / 2) / denom) +
        sgn₁ * sb * (γ₁ * (sgn₂ * (exp (eval z g / 2) * μg) / denom) +
          γ₂ * (sgn₂ * exp (eval z g / 2) / denom)) =
        (sa + sgn₁ * γ₂ * sb + sgn₁ * γ₁ * sb * μg) *
          (sgn₂ * exp (eval z g / 2) / denom) := by
      ring
    rw [hmul]
    have hden' : denom ≠ 0 := hden
    change denom * (sgn₂ * exp (eval z g / 2) / denom) = sgn₂ * exp (eval z g / 2)
    field_simp [hden']
  simpa only [satisfiesEq36_def] using
    eq36_homog_iff_periodic_factor hc hsb_ne hsgn₁ hγ₁ hα hfp_diff
      hfp_rhs (f := f)

/-- **Remark 3.5 (Case 3 repaired, resonant regime, `main.tex:571-578`).**
When `g = linForm α_v + H₁ + C B` has constant shift difference (`H₁.IsShiftInvariant c`) and
`sa + sgn₁ * γ₂ * sb + sgn₁ * γ₁ * sb * exp ((∑ j, α_v j * c j) / 2) = 0`, an entire function
`f : (Fin n → ℂ) → ℂ` solves equation (3.1) (`SatisfiesEq36`) if and only if
`f(z) = exp (L_μ(z)) * π(z) +`
`(sgn₂ / (sgn₁ * γ₁ * sb * exp (L(c) / 2))) * L₁(z) * exp (eval z g / 2)`
for some entire `c`-periodic function `π`, where `L₁(z + c) = L₁(z) + 1`. -/
theorem remark35_case3_resonant_iff {n : ℕ} {sa sb sgn₁ sgn₂ γ₁ γ₂ : ℂ}
    {c : Fin n → ℂ} (hc : c ≠ 0) (hsb_ne : sb ≠ 0) (hsgn₁ : sgn₁ ^ 2 = 1)
    (hγ₁ : γ₁ ≠ 0)
    {α_v : Fin n → ℂ} {H₁ : MvPolynomial (Fin n) ℂ} (hH₁_inv : H₁.IsShiftInvariant c) (B : ℂ)
    (hres : sa + sgn₁ * γ₂ * sb +
      sgn₁ * γ₁ * sb * exp ((∑ j, α_v j * c j) / 2) = 0)
    {α : ℂ} (hα : exp α = -(sa + sgn₁ * γ₂ * sb) / (sgn₁ * γ₁ * sb))
    (f : (Fin n → ℂ) → ℂ) :
    let g : MvPolynomial (Fin n) ℂ := linForm α_v + H₁ + C B
    let L₁ : (Fin n → ℂ) → ℂ :=
      fun z ↦ (∑ j, star (c j) * z j) / (∑ j, (Complex.normSq (c j) : ℂ))
    (Differentiable ℂ f ∧ SatisfiesEq36 n sa sb sgn₁ sgn₂ γ₁ γ₂ c g f) ↔
      ∃ π : (Fin n → ℂ) → ℂ,
        Differentiable ℂ π ∧
        (∀ z : Fin n → ℂ, π (z + c) = π z) ∧
        ∀ z : Fin n → ℂ,
          f z = exp (α * (∑ j, star (c j) * z j) /
              (∑ j, (Complex.normSq (c j) : ℂ))) * π z +
            (sgn₂ / (sgn₁ * γ₁ * sb * exp ((∑ j, α_v j * c j) / 2))) *
              L₁ z * exp (eval z g / 2) := by
  intro g L₁
  have hsgn₁_ne : sgn₁ ≠ 0 := fun h ↦ zero_ne_one (by rw [← hsgn₁, h]; ring)
  let μg : ℂ := exp ((∑ j, α_v j * c j) / 2)
  have hμg_ne : μg ≠ 0 := exp_ne_zero _
  have hden_ne : sgn₁ * γ₁ * sb * μg ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hsgn₁_ne hγ₁) hsb_ne) hμg_ne
  obtain ⟨hL₁_diff, hL₁_shift⟩ := dualLinearShift_props hc
  let fp : (Fin n → ℂ) → ℂ :=
    fun z ↦ (sgn₂ / (sgn₁ * γ₁ * sb * μg)) * L₁ z * exp (eval z g / 2)
  have hfp_diff : Differentiable ℂ fp := by
    have hg_half : Differentiable ℂ (fun z : Fin n → ℂ ↦ eval z g / 2) := by
      simpa only [div_eq_mul_inv] using (differentiable_mvPolynomial_eval g).mul_const (2 : ℂ)⁻¹
    exact ((hL₁_diff.const_mul (sgn₂ / (sgn₁ * γ₁ * sb * μg))).mul hg_half.cexp)
  have hfp_rhs : ∀ z, sa * fp z + sgn₁ * sb * (γ₁ * fp (z + c) + γ₂ * fp z) =
      sgn₂ * exp (eval z g / 2) := by
    intro z
    have hH_zc : eval (z + c) H₁ = eval z H₁ := isShiftInvariant_iff_forall_eval.mp hH₁_inv z
    have hg_zc : eval (z + c) g / 2 = eval z g / 2 + (∑ j, α_v j * c j) / 2 := by
      simp only [g, map_add, eval_linForm, Pi.add_apply, hH_zc, eval_C]
      simp only [mul_add, Finset.sum_add_distrib]
      ring
    have hsa_eq : sa + sgn₁ * γ₂ * sb = -(sgn₁ * γ₁ * sb * μg) := by
      linear_combination hres
    dsimp only [fp]
    have hL₁s : L₁ (z + c) = L₁ z + 1 := hL₁_shift z
    rw [hL₁s, hg_zc, exp_add]
    calc sa * ((sgn₂ / (sgn₁ * γ₁ * sb * μg)) * L₁ z * exp (eval z g / 2)) +
          sgn₁ * sb *
            (γ₁ * ((sgn₂ / (sgn₁ * γ₁ * sb * μg)) * (L₁ z + 1) * (exp (eval z g / 2) * μg)) +
              γ₂ * ((sgn₂ / (sgn₁ * γ₁ * sb * μg)) * L₁ z * exp (eval z g / 2)))
        = (sa + sgn₁ * γ₂ * sb) * ((sgn₂ / (sgn₁ * γ₁ * sb * μg)) * L₁ z * exp (eval z g / 2)) +
            (sgn₁ * γ₁ * sb * μg) *
              ((sgn₂ / (sgn₁ * γ₁ * sb * μg)) * (L₁ z + 1) * exp (eval z g / 2)) := by ring
      _ = (sgn₁ * γ₁ * sb * μg) * (sgn₂ / (sgn₁ * γ₁ * sb * μg)) * exp (eval z g / 2) := by
          rw [hsa_eq]; ring
      _ = sgn₂ * exp (eval z g / 2) := by field_simp [hden_ne]
  simpa only [satisfiesEq36_def] using
    eq36_homog_iff_periodic_factor hc hsb_ne hsgn₁ hγ₁ hα hfp_diff
      hfp_rhs (f := f)

/-- **Theorem 3.4 (`main.tex:629-653`, equation (3.2) at `main.tex:554`, Ahamed–Mandal 2023).**
Let `c ∈ ℂⁿ \ {0}`, `a * b ≠ 0`, and `γ₁, γ₂ ≠ 0`. If `f : (Fin n → ℂ) → ℂ` is a finite-order
transcendental entire solution of the binomial difference equation
`a * f(z)^2 + b * (γ₁ f(z + c) + γ₂ f(z))^2 = exp(g(z))` (`SatisfiesEq37 n a b γ₁ γ₂ c g f`),
then `g = linForm a_vec + H + C A` for a `c`-shift-invariant polynomial `H` with `eval 0 H = 0`,
and either:
1. `f(z) = ((ξ² + 1) / (2 ξ √a)) * exp(g(z) / 2)` where `ξ ≠ 0`, `ξ² + 1 ≠ 0`, and
   `exp(L(c) / 2) = (√a (ξ² - 1) - i γ₂ √b (ξ² + 1)) / (i γ₁ √b (ξ² + 1))`; or
2. `f(z) = (exp(L₁(z) + H₁(z) + B₁) + exp(L₂(z) + H₂(z) + B₂)) / (2 √a)` with
   `L₁ + H₁ ≠ L₂ + H₂`, `g = L₁ + L₂ + H₁ + H₂ + B₁ + B₂`,
   `((i γ₂ √b - √a) / (-i γ₁ √b)) * exp(-L₁(c)) = 1`, and
   `((i γ₂ √b + √a) / (-i γ₁ √b)) * exp(-L₂(c)) = 1`. -/
theorem theorem34 {n : ℕ} {a b γ₁ γ₂ : ℂ} {c : Fin n → ℂ} (hc : c ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    {g : MvPolynomial (Fin n) ℂ}
    {f : (Fin n → ℂ) → ℂ} (htrans : IsTranscendentalMvEntire f) (hfin : IsFiniteMvOrder f)
    (heq : SatisfiesEq37 n a b γ₁ γ₂ c g f) :
    ∃ (sa sb : ℂ), sa ^ 2 = a ∧ sb ^ 2 = b ∧
      ∃ (a_vec : Fin n → ℂ) (H : MvPolynomial (Fin n) ℂ) (A : ℂ),
        H.IsShiftInvariant c ∧ eval 0 H = 0 ∧
        g = linForm a_vec + H + C A ∧
        ((∃ ξ : ℂ,
          ξ ≠ 0 ∧ ξ ^ 2 + 1 ≠ 0 ∧
          exp ((∑ j, a_vec j * c j) / 2) =
            (sa * (ξ ^ 2 - 1) - I * γ₂ * sb * (ξ ^ 2 + 1)) /
              (I * γ₁ * sb * (ξ ^ 2 + 1)) ∧
          ∀ z : Fin n → ℂ,
            f z = ((ξ ^ 2 + 1) / (2 * ξ * sa)) *
              exp (eval z (linForm a_vec + H + C A) / 2)) ∨
        (∃ (a₁_vec a₂_vec : Fin n → ℂ) (H₁ H₂ : MvPolynomial (Fin n) ℂ) (B₁ B₂ : ℂ),
          H₁.IsShiftInvariant c ∧ eval 0 H₁ = 0 ∧
          H₂.IsShiftInvariant c ∧ eval 0 H₂ = 0 ∧
          linForm a₁_vec + H₁ ≠ linForm a₂_vec + H₂ ∧
          a_vec = a₁_vec + a₂_vec ∧ H = H₁ + H₂ ∧ A = B₁ + B₂ ∧
          ((I * γ₂ * sb - sa) / (-I * γ₁ * sb)) * exp (-∑ j, a₁_vec j * c j) = 1 ∧
          ((I * γ₂ * sb + sa) / (-I * γ₁ * sb)) * exp (-∑ j, a₂_vec j * c j) = 1 ∧
          ∀ z : Fin n → ℂ,
            f z = (exp (eval z (linForm a₁_vec + H₁ + C B₁)) +
              exp (eval z (linForm a₂_vec + H₂ + C B₂))) / (2 * sa))) := by
  obtain ⟨sa, hsa⟩ := exists_complex_sq a
  obtain ⟨sb, hsb⟩ := exists_complex_sq b
  have hsa_ne : sa ≠ 0 := fun h ↦ ha (by rw [← hsa, h]; ring)
  have hsb_ne : sb ≠ 0 := fun h ↦ hb (by rw [← hsb, h]; ring)
  have hω_ne : (-I : ℂ) ≠ I := by
    intro h
    have h2 : (2 : ℂ) * I = 0 := by linear_combination -h
    exact mul_ne_zero two_ne_zero I_ne_zero h2
  have hω_sum : (-I : ℂ) + I = -(2 * 0) / (sa * sb) := by simp
  have hω_prod : (-I : ℂ) * I = 1 := by simp
  obtain ⟨a_vec, H, A, hH_inv, hH_zero, hg_eq, hcases⟩ :=
    trinomial_classification_with_roots hc ha hb hγ₁ hγ₂ hsa hsb hω_ne hω_sum hω_prod
      htrans hfin ((satisfiesEq37_iff_satisfiesEq33_zero n a b γ₁ γ₂ c g f).mp heq)
  refine ⟨sa, sb, hsa, hsb, a_vec, H, A, hH_inv, hH_zero, hg_eq, ?_⟩
  rcases hcases with
      ⟨ξ, hξ, hωξ, hexp_a, hf_case1⟩ |
      ⟨u₁, u₂, K₁, K₂, E₁, E₂, hK₁_inv, hK₁_zero, hK₂_inv, hK₂_zero, hne12, ha_eq, hH_eq, hA_eq,
        hrel1, hrel2, hf_case2⟩
  · left
    have hξ2_ne : ξ ^ 2 + 1 ≠ 0 := by
      intro h0
      apply hωξ
      calc I * ξ ^ 2 - (-I) = I * (ξ ^ 2 + 1) := by ring
        _ = 0 := by rw [h0, mul_zero]
    refine ⟨ξ, hξ, hξ2_ne, ?_, ?_⟩
    · rw [hexp_a]
      have hden1 : γ₁ * sb * (I * ξ ^ 2 - (-I)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hγ₁ hsb_ne) hωξ
      have hden2 : I * γ₁ * sb * (ξ ^ 2 + 1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero hγ₁) hsb_ne) hξ2_ne
      rw [div_eq_div_iff hden1 hden2]
      ring
    · intro z
      rw [hf_case1 z]
      field_simp [hξ, hsa_ne, I_ne_zero]
      ring
  · right
    refine ⟨u₁, u₂, K₁, K₂, E₁, E₂, hK₁_inv, hK₁_zero, hK₂_inv, hK₂_zero, hne12,
      ha_eq, hH_eq, hA_eq, ?_, ?_, ?_⟩
    · have h1 : -(I * γ₂ * sb - sa) / (I * γ₁ * sb) =
          (I * γ₂ * sb - sa) / (-I * γ₁ * sb) := by
        have hden_eq : (-I : ℂ) * γ₁ * sb = -(I * γ₁ * sb) := by ring
        rw [hden_eq, neg_div, div_neg]
      rwa [h1] at hrel1
    · have h2 : -((-I) * γ₂ * sb - sa) / ((-I) * γ₁ * sb) =
          (I * γ₂ * sb + sa) / (-I * γ₁ * sb) := by
        congr 1; ring
      rwa [h2] at hrel2
    · intro z
      rw [hf_case2 z]
      field_simp [hsa_ne, I_ne_zero]
      ring

/-- Two-variable (`n = 2`) specialization of Theorem 3.4. -/
theorem corollary33 {a b γ₁ γ₂ : ℂ} {c : Fin 2 → ℂ} (hc : c ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0)
    {g : MvPolynomial (Fin 2) ℂ}
    {f : (Fin 2 → ℂ) → ℂ} (htrans : IsTranscendentalMvEntire f) (hfin : IsFiniteMvOrder f)
    (heq : SatisfiesEq37 2 a b γ₁ γ₂ c g f) :
    ∃ (sa sb : ℂ), sa ^ 2 = a ∧ sb ^ 2 = b ∧
      ∃ (a₁ a₂ A : ℂ) (PH : Polynomial ℂ),
        g = C a₁ * X 0 + C a₂ * X 1 +
          Polynomial.aeval (C (c 1) * X 0 - C (c 0) * X 1) PH + C A ∧
        ((∃ ξ : ℂ,
          ξ ≠ 0 ∧ ξ ^ 2 + 1 ≠ 0 ∧
          exp ((a₁ * c 0 + a₂ * c 1) / 2) =
            (sa * (ξ ^ 2 - 1) - I * γ₂ * sb * (ξ ^ 2 + 1)) /
              (I * γ₁ * sb * (ξ ^ 2 + 1)) ∧
          ∀ z : Fin 2 → ℂ,
            f z = ((ξ ^ 2 + 1) / (2 * ξ * sa)) *
              exp ((a₁ * z 0 + a₂ * z 1 +
                PH.eval (c 1 * z 0 - c 0 * z 1) + A) / 2)) ∨
        (∃ (a₁₁ a₁₂ a₂₁ a₂₂ B₁ B₂ : ℂ) (PH₁ PH₂ : Polynomial ℂ),
          (C a₁₁ * X 0 + C a₁₂ * X 1 +
              Polynomial.aeval (C (c 1) * X 0 - C (c 0) * X 1) PH₁ : MvPolynomial (Fin 2) ℂ) ≠
            C a₂₁ * X 0 + C a₂₂ * X 1 +
              Polynomial.aeval (C (c 1) * X 0 - C (c 0) * X 1) PH₂ ∧
          a₁ = a₁₁ + a₂₁ ∧ a₂ = a₁₂ + a₂₂ ∧ PH = PH₁ + PH₂ ∧ A = B₁ + B₂ ∧
          ((I * γ₂ * sb - sa) / (-I * γ₁ * sb)) * exp (-(a₁₁ * c 0 + a₁₂ * c 1)) = 1 ∧
          ((I * γ₂ * sb + sa) / (-I * γ₁ * sb)) * exp (-(a₂₁ * c 0 + a₂₂ * c 1)) = 1 ∧
          ∀ z : Fin 2 → ℂ,
            f z = (exp (a₁₁ * z 0 + a₁₂ * z 1 + PH₁.eval (c 1 * z 0 - c 0 * z 1) + B₁) +
              exp (a₂₁ * z 0 + a₂₂ * z 1 + PH₂.eval (c 1 * z 0 - c 0 * z 1) + B₂)) /
              (2 * sa))) := by
  obtain ⟨sa, sb, hsa, hsb, a_vec, H, A, hH_inv, _, hg_eq, hcases⟩ :=
    theorem34 hc ha hb hγ₁ hγ₂ htrans hfin heq
  obtain ⟨PH, rfl⟩ := (isShiftInvariant_fin_two_iff hc).mp hH_inv
  have hlin_expand : linForm a_vec = C (a_vec 0) * X 0 + C (a_vec 1) * X 1 := by
    simp [linForm_def, Fin.sum_univ_two]
  have hsum_expand : ∑ j : Fin 2, a_vec j * c j = a_vec 0 * c 0 + a_vec 1 * c 1 := by
    simp [Fin.sum_univ_two]
  refine ⟨sa, sb, hsa, hsb, a_vec 0, a_vec 1, A, PH, ?_, ?_⟩
  · rw [hg_eq, hlin_expand]
  · rcases hcases with
        ⟨ξ, hξ, hξ2, hexp_a, hf_case1⟩ |
        ⟨a₁_vec, a₂_vec, H₁, H₂, B₁, B₂, hH₁_inv, _, hH₂_inv, _, hne12, ha_eq, hH_eq, hA_eq,
          hrel1, hrel2, hf_case2⟩
    · left
      refine ⟨ξ, hξ, hξ2, ?_, ?_⟩
      · rwa [hsum_expand] at hexp_a
      · intro z
        have hz := hf_case1 z
        simp only [map_add, eval_linForm, Fin.sum_univ_two, eval_aeval_mvPolynomial,
          map_sub, map_mul, eval_C, eval_X] at hz
        simpa [add_assoc] using hz
    · right
      obtain ⟨PH₁, rfl⟩ := (isShiftInvariant_fin_two_iff hc).mp hH₁_inv
      obtain ⟨PH₂, rfl⟩ := (isShiftInvariant_fin_two_iff hc).mp hH₂_inv
      have hPH_eq : PH = PH₁ + PH₂ := by
        apply aeval_fin_two_injective hc
        dsimp only
        rw [map_add]
        exact hH_eq
      have hlin1 : linForm a₁_vec = C (a₁_vec 0) * X 0 + C (a₁_vec 1) * X 1 := by
        simp [linForm_def, Fin.sum_univ_two]
      have hlin2 : linForm a₂_vec = C (a₂_vec 0) * X 0 + C (a₂_vec 1) * X 1 := by
        simp [linForm_def, Fin.sum_univ_two]
      rw [hlin1, hlin2] at hne12
      refine ⟨a₁_vec 0, a₁_vec 1, a₂_vec 0, a₂_vec 1, B₁, B₂, PH₁, PH₂,
        hne12,
        congrFun ha_eq 0, congrFun ha_eq 1, hPH_eq, hA_eq,
        by simpa [Fin.sum_univ_two] using hrel1,
        by simpa [Fin.sum_univ_two] using hrel2,
        fun z ↦ ?_⟩
      have hz := hf_case2 z
      simp only [map_add, eval_linForm, Fin.sum_univ_two, eval_aeval_mvPolynomial,
        map_sub, map_mul, eval_C, eval_X] at hz
      simpa [add_assoc] using hz

end Papers.arxiv_2307_05549
