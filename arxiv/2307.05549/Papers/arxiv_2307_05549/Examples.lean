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
public import Papers.arxiv_2307_05549.Equations
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Papers.arxiv_2307_05549.Lemmas
import Papers.arxiv_2307_05549.Theorem33
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Illustrative Examples (Examples 3.1–3.8 of `arXiv:2307.05549v1`)

This module formalizes and verifies the concrete polynomial invariants and transcendental entire
solutions constructed in Examples 3.1–3.8 of `arXiv:2307.05549v1`.

## Main declarations

* `Papers.arxiv_2307_05549.example31_shift_invariants` and
  `Papers.arxiv_2307_05549.example31_solution`: `c`-shift-invariance of `s`, `Q₁`, `Q₂` for
  `c = (2, -1, 3)` in $\mathbb{C}^3$ and entire solution verification for equation (2.2)
  (`main.tex:342`, Example 3.1).
* `Papers.arxiv_2307_05549.example32_shift_invariants` and
  `Papers.arxiv_2307_05549.example32_solution`: `c`-shift-invariance of `s`, `Q₁`, `Q₂` for
  `c = (5, -2, 3)` in $\mathbb{C}^3$ and entire solution verification for equation (2.2)
  (`main.tex:342`, Example 3.2).
* `Papers.arxiv_2307_05549.example33_solution` and
  `Papers.arxiv_2307_05549.example34_solution`: `c`-shift-invariance of `s` and concrete entire
  solutions of the quadratic trinomial equation (2.4) (`main.tex:350`) in $\mathbb{C}^3$
  (Examples 3.3 and 3.4).
* `Papers.arxiv_2307_05549.example35_solution`,
  `Papers.arxiv_2307_05549.example36_solution`,
  `Papers.arxiv_2307_05549.example37_solution`, and
  `Papers.arxiv_2307_05549.example38_solution`: explicit periodic-exponential solutions of the
  degenerate-discriminant equations (3.1) (`main.tex:550`) and (2.4) (`main.tex:350`) in
  $\mathbb{C}^n$ (Examples 3.5–3.8).

## Source correspondence

In `main.tex` (`arXiv:2307.05549v1`, Section 3):

* Example 3.1 (`main.tex:394-404`): `example31_shift_invariants`, `example31_solution`.
* Example 3.2 (`main.tex:405-415`): `example32_shift_invariants`, `example32_solution`.
* Example 3.3 (`main.tex:491-501`): `example33_solution`.
* Example 3.4 (`main.tex:502-512`): `example34_solution`.
* Example 3.5 (`main.tex:581-591`): `example35_solution`.
* Example 3.6 (`main.tex:593-603`): `example36_solution`.
* Example 3.7 (`main.tex:605-615`): `example37_solution`.
* Example 3.8 (`main.tex:617-627`): `example38_solution`.

## Formalization Notes

In `main.tex` Examples 3.1–3.2 (`main.tex:394-415`), the printed numerical values of `L₁(c)` and
`L₂(c)` do not satisfy the Theorem 3.1(i) compatibility conditions
`sa = I * sb * p₀ * (a₀ + a₁ * exp (L₁(c)))` and `-sa = I * sb * p₀ * (a₀ + a₁ * exp (L₂(c)))`
simultaneously with the printed constant `b * P(z)^2`, and `k₁ + k₂` differs from the constant
term printed in `g(z)`. `example31_solution` and `example32_solution` verify the exact
`c`-shift-invariants `s, Q₁, Q₂` and parameterize the solution over compatible Theorem 3.1(i)
constants (`hrel1`, `hrel2`, `K = k₁ + k₂`).
-/

public section

namespace Papers.arxiv_2307_05549

open Complex MvPolynomial

private lemma linForm_isShiftInvariant_of_dot_eq_zero {n : ℕ} {d c : Fin n → ℂ}
    (hdot : ∑ i : Fin n, d i * c i = 0) :
    (linForm d).IsShiftInvariant c := by
  rw [isShiftInvariant_iff, shiftAlgEquiv_linForm, hdot, map_zero, add_zero]

private lemma periodic_trig_of_dot_eq_one {n : ℕ} {c : Fin n → ℂ} (hc : c ≠ 0) :
    ∃ (L : (Fin n → ℂ) → ℂ),
      Differentiable ℂ L ∧
      (∀ z : Fin n → ℂ, L (z + c) = L z + 1) ∧
      Differentiable ℂ (fun z : Fin n → ℂ ↦ Complex.sin (2 * Real.pi * L z)) ∧
      (∀ z : Fin n → ℂ,
        Complex.sin (2 * Real.pi * L (z + c)) = Complex.sin (2 * Real.pi * L z)) ∧
      Differentiable ℂ (fun z : Fin n → ℂ ↦ Complex.cos (2 * Real.pi * L z)) ∧
      (∀ z : Fin n → ℂ,
        Complex.cos (2 * Real.pi * L (z + c)) = Complex.cos (2 * Real.pi * L z)) := by
  let normC : ℂ := ∑ j, (Complex.normSq (c j) : ℂ)
  have hnormC_ne : normC ≠ 0 := by
    intro h0
    have hre : (∑ j, Complex.normSq (c j)) = 0 := by
      simpa [normC] using congrArg Complex.re h0
    apply hc
    ext j
    have hj0 : Complex.normSq (c j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg (c i)).mp hre j
        (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hj0
  let L : (Fin n → ℂ) → ℂ := fun z ↦ (∑ j, star (c j) * z j) / normC
  have hL_diff : Differentiable ℂ L := by
    simpa only [L, div_eq_mul_inv] using
      (Differentiable.fun_sum fun j _ ↦ (differentiable_apply j).const_mul (star (c j))).mul_const
        normC⁻¹
  have hL_shift : ∀ z : Fin n → ℂ, L (z + c) = L z + 1 := by
    intro z
    have hcc : ∑ j : Fin n, star (c j) * c j = normC := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      apply Complex.ext
      · simp [Complex.normSq_apply]
      · simp; ring
    dsimp only [L]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hcc]
    field_simp [hnormC_ne]
  refine ⟨L, hL_diff, hL_shift,
    Complex.differentiable_sin.comp (hL_diff.const_mul (2 * Real.pi)),
    fun z ↦ ?_,
    Complex.differentiable_cos.comp (hL_diff.const_mul (2 * Real.pi)),
    fun z ↦ ?_⟩
  · rw [hL_shift z, mul_add, mul_one, Complex.sin_add_two_pi]
  · rw [hL_shift z, mul_add, mul_one, Complex.cos_add_two_pi]

/-! ### Examples 3.1 and 3.2: Binomial difference equation in $\mathbb{C}^3$ -/

/-- **Example 3.1 (Shift-invariants in $\mathbb{C}^3$).**
For `c = (2, -1, 3) ∈ ℂ³`, the linear form `s(z) = z₁ + (2 + 3i) z₂ + i z₃` and the polynomials
`Q₁(z) = (4 z₁ + 2 z₂ - 2 z₃) + (2 z₁ + z₂ - z₃)^5 + π i / 12` and
`Q₂(z) = (5 z₁ + z₂ - 3 z₃) + (2 z₁ + z₂ - z₃)^8 + π i / 13` are all `c`-shift-invariant. -/
theorem example31_shift_invariants :
    (let c : Fin 3 → ℂ := ![2, -1, 3]
    let s : MvPolynomial (Fin 3) ℂ := linForm ![1, 2 + 3 * I, I]
    let Q₁ : MvPolynomial (Fin 3) ℂ :=
      linForm ![4, 2, -2] + (linForm ![2, 1, -1]) ^ 5 + C (Real.pi * I / 12)
    let Q₂ : MvPolynomial (Fin 3) ℂ :=
      linForm ![5, 1, -3] + (linForm ![2, 1, -1]) ^ 8 + C (Real.pi * I / 13)
    c ≠ 0 ∧ s.IsShiftInvariant c ∧ Q₁.IsShiftInvariant c ∧ Q₂.IsShiftInvariant c) := by
  intro c s Q₁ Q₂
  have hc : c ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [c] at h0
  have hs : s.IsShiftInvariant c := linForm_isShiftInvariant_of_dot_eq_zero (by
    simp [c, Fin.sum_univ_three]; ring)
  have hu1 : (linForm ![4, 2, -2] : MvPolynomial (Fin 3) ℂ).IsShiftInvariant c :=
    linForm_isShiftInvariant_of_dot_eq_zero (by simp [c, Fin.sum_univ_three]; ring)
  have hu2 : (linForm ![5, 1, -3] : MvPolynomial (Fin 3) ℂ).IsShiftInvariant c :=
    linForm_isShiftInvariant_of_dot_eq_zero (by simp [c, Fin.sum_univ_three]; ring)
  have hv : (linForm ![2, 1, -1] : MvPolynomial (Fin 3) ℂ).IsShiftInvariant c :=
    linForm_isShiftInvariant_of_dot_eq_zero (by simp [c, Fin.sum_univ_three]; ring)
  refine ⟨hc, hs, ?_, ?_⟩
  · exact (hu1.add (hv.pow 5)).add (isShiftInvariant_C _ _)
  · exact (hu2.add (hv.pow 8)).add (isShiftInvariant_C _ _)

/-- **Example 3.1 (Solution verification in $\mathbb{C}^3$).**
With `c = (2, -1, 3)`, `s = linForm ![1, 2 + 3 * I, I]`, and `Q₁, Q₂` as in Example 3.1, any
`c`-shift-invariant polynomials `Q₁, Q₂` and exponents `L₁(z) + s(z)^10 + k₁`,
`L₂(z) + s(z)^7 + k₂` satisfying the Theorem 3.1(i) constant relation
`sa = I * sb * p₀ * (a₀ + a₁ * exp (L₁(c)))` and `-sa = I * sb * p₀ * (a₀ + a₁ * exp (L₂(c)))`
yield an entire solution of `SatisfiesEq31 3 a b a₁ a₀ c (C p₀) (Q₁ * Q₂) g f`. -/
theorem example31_solution {a b sa sb p₀ a₁ a₀ k₁ k₂ : ℂ} {α β : Fin 3 → ℂ}
    (hsa : sa ^ 2 = a) (hsb : sb ^ 2 = b) (hsa_ne : sa ≠ 0)
    (hrel1 : sa = I * sb * p₀ * (a₀ + a₁ * exp (∑ i : Fin 3, α i * (![2, -1, 3] : Fin 3 → ℂ) i)))
    (hrel2 : -sa = I * sb * p₀ * (a₀ + a₁ * exp (∑ i : Fin 3, β i * (![2, -1, 3] : Fin 3 → ℂ) i))) :
    (let c : Fin 3 → ℂ := ![2, -1, 3]
    let s : MvPolynomial (Fin 3) ℂ := linForm ![1, 2 + 3 * I, I]
    let Q₁ : MvPolynomial (Fin 3) ℂ :=
      linForm ![4, 2, -2] + (linForm ![2, 1, -1]) ^ 5 + C (Real.pi * I / 12)
    let Q₂ : MvPolynomial (Fin 3) ℂ :=
      linForm ![5, 1, -3] + (linForm ![2, 1, -1]) ^ 8 + C (Real.pi * I / 13)
    let g : MvPolynomial (Fin 3) ℂ := linForm (α + β) + s ^ 10 + s ^ 7 + C (k₁ + k₂)
    let f : (Fin 3 → ℂ) → ℂ := fun z ↦
      (eval z Q₁ * exp (eval z (linForm α + s ^ 10 + C k₁)) +
        eval z Q₂ * exp (eval z (linForm β + s ^ 7 + C k₂))) / (2 * sa)
    Differentiable ℂ f ∧ SatisfiesEq31 3 a b a₁ a₀ c (C p₀) (Q₁ * Q₂) g f) := by
  intro c s Q₁ Q₂ g f
  obtain ⟨_, hs_inv, hQ₁_inv, hQ₂_inv⟩ := example31_shift_invariants
  have hf_diff : Differentiable ℂ f := by
    have hd1 := (differentiable_mvPolynomial_eval Q₁).fun_mul
      (differentiable_mvPolynomial_eval (linForm α + s ^ 10 + C k₁)).cexp
    have hd2 := (differentiable_mvPolynomial_eval Q₂).fun_mul
      (differentiable_mvPolynomial_eval (linForm β + s ^ 7 + C k₂)).cexp
    simpa only [f, div_eq_mul_inv] using (hd1.fun_add hd2).mul_const (2 * sa)⁻¹
  refine ⟨hf_diff, ?_⟩
  rw [satisfiesEq31_def]
  intro z
  have hQ₁_zc : eval (z + c) Q₁ = eval z Q₁ := isShiftInvariant_iff_forall_eval.mp hQ₁_inv z
  have hQ₂_zc : eval (z + c) Q₂ = eval z Q₂ := isShiftInvariant_iff_forall_eval.mp hQ₂_inv z
  have hs_zc : eval (z + c) s = eval z s := isShiftInvariant_iff_forall_eval.mp hs_inv z
  have hL₁_zc : eval (z + c) (linForm α + s ^ 10 + C k₁) =
      eval z (linForm α + s ^ 10 + C k₁) + ∑ i, α i * c i := by
    simp only [map_add, map_pow, eval_linForm, hs_zc, eval_C, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have hL₂_zc : eval (z + c) (linForm β + s ^ 7 + C k₂) =
      eval z (linForm β + s ^ 7 + C k₂) + ∑ i, β i * c i := by
    simp only [map_add, map_pow, eval_linForm, hs_zc, eval_C, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  let E₁ : ℂ := eval z Q₁ * exp (eval z (linForm α + s ^ 10 + C k₁))
  let E₂ : ℂ := eval z Q₂ * exp (eval z (linForm β + s ^ 7 + C k₂))
  have hf_z : f z = (E₁ + E₂) / (2 * sa) := rfl
  have hf_zc : f (z + c) =
      (E₁ * exp (∑ i, α i * c i) + E₂ * exp (∑ i, β i * c i)) / (2 * sa) := by
    dsimp [f, E₁, E₂]
    rw [hQ₁_zc, hQ₂_zc, hL₁_zc, hL₂_zc, exp_add, exp_add]
    ring
  have h2sa : (2 * sa : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hsa_ne
  have hcomb : I * sb * eval z (C p₀) * (a₁ * f (z + c) + a₀ * f z) = (E₁ - E₂) / 2 := by
    rw [eval_C, hf_zc, hf_z]
    have h1 : I * sb * p₀ *
          (a₁ * ((E₁ * exp (∑ i, α i * c i) + E₂ * exp (∑ i, β i * c i)) / (2 * sa)) +
            a₀ * ((E₁ + E₂) / (2 * sa))) =
        ((I * sb * p₀ * (a₀ + a₁ * exp (∑ i, α i * c i))) * E₁ +
          (I * sb * p₀ * (a₀ + a₁ * exp (∑ i, β i * c i))) * E₂) / (2 * sa) := by
      field_simp [h2sa]; ring
    rw [h1, ← hrel1, ← hrel2]
    field_simp [h2sa]; ring
  have hU : sa * f z + I * sb * (eval z (C p₀) * (a₁ * f (z + c) + a₀ * f z)) = E₁ := by
    rw [← mul_assoc, hcomb, hf_z]
    field_simp [h2sa]; ring
  have hV : sa * f z - I * sb * (eval z (C p₀) * (a₁ * f (z + c) + a₀ * f z)) = E₂ := by
    rw [← mul_assoc, hcomb, hf_z]
    field_simp [h2sa]; ring
  calc a * (f z) ^ 2 + b * (eval z (C p₀)) ^ 2 * (a₁ * f (z + c) + a₀ * f z) ^ 2
      = a * (f z) ^ 2 + b * (eval z (C p₀) * (a₁ * f (z + c) + a₀ * f z)) ^ 2 := by ring
    _ = (sa * f z + I * sb * (eval z (C p₀) * (a₁ * f (z + c) + a₀ * f z))) *
          (sa * f z - I * sb * (eval z (C p₀) * (a₁ * f (z + c) + a₀ * f z))) :=
        (binomial_factor_of_sq hsa hsb).symm
    _ = E₁ * E₂ := by rw [hU, hV]
    _ = eval z (Q₁ * Q₂) * exp (eval z g) := by
        dsimp [E₁, E₂, g]
        simp only [map_mul, map_add, eval_linForm, linForm_add, eval_C, exp_add]
        ring

/-- **Example 3.2 (Shift-invariants in $\mathbb{C}^3$).**
For `c = (5, -2, 3) ∈ ℂ³`, the linear form `s(z) = 3 z₁ + 6 z₂ - z₃` and the polynomials
`Q₁(z) = (4 z₁ + z₂ - 6 z₃) + (z₁ + z₂ - z₃)^7 + π i / 4` and
`Q₂(z) = (6 z₁ + 3 z₂ - 8 z₃) + (z₁ + z₂ - z₃)^6 + π i / 9` are all `c`-shift-invariant. -/
theorem example32_shift_invariants :
    (let c : Fin 3 → ℂ := ![5, -2, 3]
    let s : MvPolynomial (Fin 3) ℂ := linForm ![3, 6, -1]
    let Q₁ : MvPolynomial (Fin 3) ℂ :=
      linForm ![4, 1, -6] + (linForm ![1, 1, -1]) ^ 7 + C (Real.pi * I / 4)
    let Q₂ : MvPolynomial (Fin 3) ℂ :=
      linForm ![6, 3, -8] + (linForm ![1, 1, -1]) ^ 6 + C (Real.pi * I / 9)
    c ≠ 0 ∧ s.IsShiftInvariant c ∧ Q₁.IsShiftInvariant c ∧ Q₂.IsShiftInvariant c) := by
  intro c s Q₁ Q₂
  have hc : c ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [c] at h0
  have hs : s.IsShiftInvariant c := linForm_isShiftInvariant_of_dot_eq_zero (by
    simp [c, Fin.sum_univ_three]; ring)
  have hu1 : (linForm ![4, 1, -6] : MvPolynomial (Fin 3) ℂ).IsShiftInvariant c :=
    linForm_isShiftInvariant_of_dot_eq_zero (by simp [c, Fin.sum_univ_three]; ring)
  have hu2 : (linForm ![6, 3, -8] : MvPolynomial (Fin 3) ℂ).IsShiftInvariant c :=
    linForm_isShiftInvariant_of_dot_eq_zero (by simp [c, Fin.sum_univ_three]; ring)
  have hv : (linForm ![1, 1, -1] : MvPolynomial (Fin 3) ℂ).IsShiftInvariant c :=
    linForm_isShiftInvariant_of_dot_eq_zero (by simp [c, Fin.sum_univ_three]; ring)
  refine ⟨hc, hs, ?_, ?_⟩
  · exact (hu1.add (hv.pow 7)).add (isShiftInvariant_C _ _)
  · exact (hu2.add (hv.pow 6)).add (isShiftInvariant_C _ _)

/-- **Example 3.2 (Solution verification in $\mathbb{C}^3$).**
With `c = (5, -2, 3)`, `s = linForm ![3, 6, -1]`, and `Q₁, Q₂` as in Example 3.2, matching the
Theorem 3.1(i) constant relation yields an entire solution of `SatisfiesEq31`. -/
theorem example32_solution {a b sa sb p₀ a₁ a₀ k₁ k₂ : ℂ} {α β : Fin 3 → ℂ}
    (hsa : sa ^ 2 = a) (hsb : sb ^ 2 = b) (hsa_ne : sa ≠ 0)
    (hrel1 : sa = I * sb * p₀ * (a₀ + a₁ * exp (∑ i : Fin 3, α i * (![5, -2, 3] : Fin 3 → ℂ) i)))
    (hrel2 : -sa = I * sb * p₀ * (a₀ + a₁ * exp (∑ i : Fin 3, β i * (![5, -2, 3] : Fin 3 → ℂ) i))) :
    (let c : Fin 3 → ℂ := ![5, -2, 3]
    let s : MvPolynomial (Fin 3) ℂ := linForm ![3, 6, -1]
    let Q₁ : MvPolynomial (Fin 3) ℂ :=
      linForm ![4, 1, -6] + (linForm ![1, 1, -1]) ^ 7 + C (Real.pi * I / 4)
    let Q₂ : MvPolynomial (Fin 3) ℂ :=
      linForm ![6, 3, -8] + (linForm ![1, 1, -1]) ^ 6 + C (Real.pi * I / 9)
    let g : MvPolynomial (Fin 3) ℂ := linForm (α + β) + s ^ 13 + s ^ 5 + C (k₁ + k₂)
    let f : (Fin 3 → ℂ) → ℂ := fun z ↦
      (eval z Q₁ * exp (eval z (linForm α + s ^ 13 + C k₁)) +
        eval z Q₂ * exp (eval z (linForm β + s ^ 5 + C k₂))) / (2 * sa)
    Differentiable ℂ f ∧ SatisfiesEq31 3 a b a₁ a₀ c (C p₀) (Q₁ * Q₂) g f) := by
  intro c s Q₁ Q₂ g f
  obtain ⟨_, hs_inv, hQ₁_inv, hQ₂_inv⟩ := example32_shift_invariants
  have hf_diff : Differentiable ℂ f := by
    have hd1 := (differentiable_mvPolynomial_eval Q₁).fun_mul
      (differentiable_mvPolynomial_eval (linForm α + s ^ 13 + C k₁)).cexp
    have hd2 := (differentiable_mvPolynomial_eval Q₂).fun_mul
      (differentiable_mvPolynomial_eval (linForm β + s ^ 5 + C k₂)).cexp
    simpa only [f, div_eq_mul_inv] using (hd1.fun_add hd2).mul_const (2 * sa)⁻¹
  refine ⟨hf_diff, ?_⟩
  rw [satisfiesEq31_def]
  intro z
  have hQ₁_zc : eval (z + c) Q₁ = eval z Q₁ := isShiftInvariant_iff_forall_eval.mp hQ₁_inv z
  have hQ₂_zc : eval (z + c) Q₂ = eval z Q₂ := isShiftInvariant_iff_forall_eval.mp hQ₂_inv z
  have hs_zc : eval (z + c) s = eval z s := isShiftInvariant_iff_forall_eval.mp hs_inv z
  have hL₁_zc : eval (z + c) (linForm α + s ^ 13 + C k₁) =
      eval z (linForm α + s ^ 13 + C k₁) + ∑ i, α i * c i := by
    simp only [map_add, map_pow, eval_linForm, hs_zc, eval_C, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have hL₂_zc : eval (z + c) (linForm β + s ^ 5 + C k₂) =
      eval z (linForm β + s ^ 5 + C k₂) + ∑ i, β i * c i := by
    simp only [map_add, map_pow, eval_linForm, hs_zc, eval_C, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  let E₁ : ℂ := eval z Q₁ * exp (eval z (linForm α + s ^ 13 + C k₁))
  let E₂ : ℂ := eval z Q₂ * exp (eval z (linForm β + s ^ 5 + C k₂))
  have hf_z : f z = (E₁ + E₂) / (2 * sa) := rfl
  have hf_zc : f (z + c) =
      (E₁ * exp (∑ i, α i * c i) + E₂ * exp (∑ i, β i * c i)) / (2 * sa) := by
    dsimp [f, E₁, E₂]
    rw [hQ₁_zc, hQ₂_zc, hL₁_zc, hL₂_zc, exp_add, exp_add]
    ring
  have h2sa : (2 * sa : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hsa_ne
  have hcomb : I * sb * eval z (C p₀) * (a₁ * f (z + c) + a₀ * f z) = (E₁ - E₂) / 2 := by
    rw [eval_C, hf_zc, hf_z]
    have h1 : I * sb * p₀ *
          (a₁ * ((E₁ * exp (∑ i, α i * c i) + E₂ * exp (∑ i, β i * c i)) / (2 * sa)) +
            a₀ * ((E₁ + E₂) / (2 * sa))) =
        ((I * sb * p₀ * (a₀ + a₁ * exp (∑ i, α i * c i))) * E₁ +
          (I * sb * p₀ * (a₀ + a₁ * exp (∑ i, β i * c i))) * E₂) / (2 * sa) := by
      field_simp [h2sa]; ring
    rw [h1, ← hrel1, ← hrel2]
    field_simp [h2sa]; ring
  have hU : sa * f z + I * sb * (eval z (C p₀) * (a₁ * f (z + c) + a₀ * f z)) = E₁ := by
    rw [← mul_assoc, hcomb, hf_z]
    field_simp [h2sa]; ring
  have hV : sa * f z - I * sb * (eval z (C p₀) * (a₁ * f (z + c) + a₀ * f z)) = E₂ := by
    rw [← mul_assoc, hcomb, hf_z]
    field_simp [h2sa]; ring
  calc a * (f z) ^ 2 + b * (eval z (C p₀)) ^ 2 * (a₁ * f (z + c) + a₀ * f z) ^ 2
      = a * (f z) ^ 2 + b * (eval z (C p₀) * (a₁ * f (z + c) + a₀ * f z)) ^ 2 := by ring
    _ = (sa * f z + I * sb * (eval z (C p₀) * (a₁ * f (z + c) + a₀ * f z))) *
          (sa * f z - I * sb * (eval z (C p₀) * (a₁ * f (z + c) + a₀ * f z))) :=
        (binomial_factor_of_sq hsa hsb).symm
    _ = E₁ * E₂ := by rw [hU, hV]
    _ = eval z (Q₁ * Q₂) * exp (eval z g) := by
        dsimp [E₁, E₂, g]
        simp only [map_mul, map_add, eval_linForm, linForm_add, eval_C, exp_add]
        ring

/-! ### Examples 3.3 and 3.4: Quadratic trinomial difference equation in $\mathbb{C}^3$ -/

/-- **Example 3.3 (Quadratic trinomial equation in $\mathbb{C}^3$, Case i).**
For `c = (5, 2, -3) ∈ ℂ³`, `a = 2, ω = 4, b = 3, γ₁ = 5, γ₂ = -3`, and `s(z) = 4 z₁ - z₂ + 6 z₃`
(`s(z + c) = s(z)`), any `ξ ≠ 0` and linear vector `a_vec` satisfying the Theorem 3.3(i)
periodicity relation yields an entire solution of `SatisfiesEq33 3 2 3 4 5 (-3) c g f` with
`g(z) = L(z) + s(z)^m + 5πi / 6`. -/
theorem example33_solution (m : ℕ) {sa sb Δ ω₁ ω₂ ξ : ℂ} {a_vec : Fin 3 → ℂ}
    (hsa : sa ^ 2 = 2) (hsb : sb ^ 2 = 3) (hΔ : Δ ^ 2 = 4 ^ 2 - 2 * 3)
    (hω₁ : ω₁ = (-4 + Δ) / (sa * sb)) (hω₂ : ω₂ = (-4 - Δ) / (sa * sb))
    (hξ : ξ ≠ 0) (hωξ : ω₂ * ξ ^ 2 - ω₁ ≠ 0)
    (hexp : exp ((∑ j : Fin 3, a_vec j * (![5, 2, -3] : Fin 3 → ℂ) j) / 2) =
      ((ω₁ * (-3) * sb - sa) - (ω₂ * (-3) * sb - sa) * ξ ^ 2) /
        (5 * sb * (ω₂ * ξ ^ 2 - ω₁))) :
    (let c : Fin 3 → ℂ := ![5, 2, -3]
    let s : MvPolynomial (Fin 3) ℂ := linForm ![4, -1, 6]
    let g : MvPolynomial (Fin 3) ℂ := linForm a_vec + s ^ m + C (5 * Real.pi * I / 6)
    let f : (Fin 3 → ℂ) → ℂ := fun z ↦
      ((ω₂ * ξ ^ 2 - ω₁) / (ξ * sa * (ω₂ - ω₁))) * exp (eval z g / 2)
    s.IsShiftInvariant c ∧ Differentiable ℂ f ∧ SatisfiesEq33 3 2 3 4 5 (-3) c g f) := by
  intro c s g f
  have hs_inv : s.IsShiftInvariant c := linForm_isShiftInvariant_of_dot_eq_zero (by
    simp [c, Fin.sum_univ_three]; ring)
  have hsa_ne : sa ≠ 0 := fun h ↦ by norm_num [h] at hsa
  have hsb_ne : sb ≠ 0 := fun h ↦ by norm_num [h] at hsb
  have hΔ_ne : Δ ≠ 0 := fun h ↦ by norm_num [h] at hΔ
  have hω_ne : ω₁ ≠ ω₂ := by
    intro heq
    have hdiff : ω₁ - ω₂ = 2 * Δ / (sa * sb) := by rw [hω₁, hω₂]; ring
    rw [heq, sub_self] at hdiff
    exact div_ne_zero (mul_ne_zero two_ne_zero hΔ_ne) (mul_ne_zero hsa_ne hsb_ne) hdiff.symm
  have hω_sub : ω₂ - ω₁ ≠ 0 := sub_ne_zero.mpr hω_ne.symm
  have hf_diff : Differentiable ℂ f := by
    simpa only [f, div_eq_mul_inv] using
      ((differentiable_mvPolynomial_eval g).mul_const (2 : ℂ)⁻¹).cexp.const_mul _
  refine ⟨hs_inv, hf_diff, ?_⟩
  rw [satisfiesEq33_def]
  intro z
  have hs_zc : eval (z + c) s = eval z s := isShiftInvariant_iff_forall_eval.mp hs_inv z
  have hg_zc : eval (z + c) g = eval z g + ∑ j, a_vec j * c j := by
    dsimp [g]
    simp only [map_add, map_pow, eval_linForm, hs_zc, eval_C, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  let E : ℂ := exp (eval z g / 2)
  let B₁ : ℂ := (ω₂ * ξ ^ 2 - ω₁) / (ξ * sa * (ω₂ - ω₁))
  have hf_z : f z = B₁ * E := rfl
  have hf_zc : f (z + c) = B₁ * exp ((∑ j, a_vec j * c j) / 2) * E := by
    dsimp [f, B₁, E]
    rw [hg_zc, add_div, exp_add]
    ring
  have hE_sq : E ^ 2 = exp (eval z g) := by
    dsimp [E]; rw [sq, ← exp_add, add_halves]
  have hω_sum : ω₁ + ω₂ = -(2 * 4) / (sa * sb) := by rw [hω₁, hω₂]; ring
  have hω_prod : ω₁ * ω₂ = 1 := by
    rw [hω₁, hω₂]
    have hnum : (-4 + Δ) * (-4 - Δ) = 4 ^ 2 - Δ ^ 2 := by ring
    rw [div_mul_div_comm, hnum, hΔ, ← hsa, ← hsb]
    have hden : sa * sb * (sa * sb) = sa ^ 2 * sb ^ 2 := by ring
    rw [hden]
    have hden_ne : sa ^ 2 * sb ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hsa_ne) (pow_ne_zero 2 hsb_ne)
    have hsub : 4 ^ 2 - (4 ^ 2 - sa ^ 2 * sb ^ 2) = sa ^ 2 * sb ^ 2 := by ring
    rw [hsub, div_self hden_ne]
  have hU_val : sa * f z - ω₁ * sb * (5 * f (z + c) + (-3) * f z) = ξ * E := by
    rw [hf_z, hf_zc, hexp]
    dsimp [B₁]
    field_simp [hξ, hsa_ne, hsb_ne, hω_sub, hωξ]
    ring
  have hV_val : sa * f z - ω₂ * sb * (5 * f (z + c) + (-3) * f z) = ξ⁻¹ * E := by
    rw [hf_z, hf_zc, hexp]
    dsimp [B₁]
    field_simp [hξ, hsa_ne, hsb_ne, hω_sub, hωξ]
    ring
  calc 2 * (f z) ^ 2 + 2 * 4 * f z * (5 * f (z + c) + -3 * f z) +
        3 * (5 * f (z + c) + -3 * f z) ^ 2
      = (sa * f z - ω₁ * sb * (5 * f (z + c) + (-3) * f z)) *
          (sa * f z - ω₂ * sb * (5 * f (z + c) + (-3) * f z)) :=
        (trinomial_factor_of_roots hsa hsb hω_sum hω_prod hsa_ne hsb_ne).symm
    _ = (ξ * E) * (ξ⁻¹ * E) := by rw [hU_val, hV_val]
    _ = (ξ * ξ⁻¹) * E ^ 2 := by ring
    _ = exp (eval z g) := by rw [mul_inv_cancel₀ hξ, one_mul, hE_sq]

/-- **Example 3.4 (Quadratic trinomial equation in $\mathbb{C}^3$, Case ii).**
For `c = (2, -3, 1) ∈ ℂ³`, `a = 3, ω = 5, b = 1, γ₁ = 3, γ₂ = -2`, and `s(z) = 5 z₁ + 4 z₂ + 2 z₃`
(`s(z + c) = s(z)`), any `L₁, L₂` satisfying the Theorem 3.3(ii) period conditions yields an
entire solution of `SatisfiesEq33 3 3 1 5 3 (-2) c g f` with
`g(z) = (L₁ + L₂)(z) + s(z)^n + s(z)^m + 181πi / 88`. -/
theorem example34_solution (n m : ℕ) {sa sb Δ ω₁ ω₂ D₁ D₂ : ℂ} {a₁_vec a₂_vec : Fin 3 → ℂ}
    (hsa : sa ^ 2 = 3) (hsb : sb ^ 2 = 1) (hΔ : Δ ^ 2 = 5 ^ 2 - 3 * 1)
    (hω₁ : ω₁ = (-5 + Δ) / (sa * sb)) (hω₂ : ω₂ = (-5 - Δ) / (sa * sb))
    (hrel1 : (-(ω₂ * (-2) * sb - sa) / (ω₂ * 3 * sb)) *
      exp (-∑ j : Fin 3, a₁_vec j * (![2, -3, 1] : Fin 3 → ℂ) j) = 1)
    (hrel2 : (-(ω₁ * (-2) * sb - sa) / (ω₁ * 3 * sb)) *
      exp (-∑ j : Fin 3, a₂_vec j * (![2, -3, 1] : Fin 3 → ℂ) j) = 1) :
    (let c : Fin 3 → ℂ := ![2, -3, 1]
    let s : MvPolynomial (Fin 3) ℂ := linForm ![5, 4, 2]
    let g : MvPolynomial (Fin 3) ℂ := linForm (a₁_vec + a₂_vec) + s ^ n + s ^ m + C (D₁ + D₂)
    let f : (Fin 3 → ℂ) → ℂ := fun z ↦
      (ω₂ * exp (eval z (linForm a₁_vec + s ^ n + C D₁)) -
        ω₁ * exp (eval z (linForm a₂_vec + s ^ m + C D₂))) / (sa * (ω₂ - ω₁))
    s.IsShiftInvariant c ∧ Differentiable ℂ f ∧ SatisfiesEq33 3 3 1 5 3 (-2) c g f) := by
  intro c s g f
  have hs_inv : s.IsShiftInvariant c := linForm_isShiftInvariant_of_dot_eq_zero (by
    simp [c, Fin.sum_univ_three]; ring)
  have hsa_ne : sa ≠ 0 := fun h ↦ by norm_num [h] at hsa
  have hsb_ne : sb ≠ 0 := fun h ↦ by norm_num [h] at hsb
  have hΔ_ne : Δ ≠ 0 := fun h ↦ by norm_num [h] at hΔ
  have hω_ne : ω₁ ≠ ω₂ := by
    intro heq
    have hdiff : ω₁ - ω₂ = 2 * Δ / (sa * sb) := by rw [hω₁, hω₂]; ring
    rw [heq, sub_self] at hdiff
    exact div_ne_zero (mul_ne_zero two_ne_zero hΔ_ne) (mul_ne_zero hsa_ne hsb_ne) hdiff.symm
  have hω_sub : ω₂ - ω₁ ≠ 0 := sub_ne_zero.mpr hω_ne.symm
  have hω_sum : ω₁ + ω₂ = -(2 * 5) / (sa * sb) := by rw [hω₁, hω₂]; ring
  have hω_prod : ω₁ * ω₂ = 1 := by
    rw [hω₁, hω₂]
    have hnum : (-5 + Δ) * (-5 - Δ) = 5 ^ 2 - Δ ^ 2 := by ring
    conv_lhs => rw [div_mul_div_comm, hnum, hΔ, ← hsa, ← hsb]
    have hden : sa * sb * (sa * sb) = sa ^ 2 * sb ^ 2 := by ring
    rw [hden]
    have hden_ne : sa ^ 2 * sb ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hsa_ne) (pow_ne_zero 2 hsb_ne)
    have hsub : 5 ^ 2 - (5 ^ 2 - sa ^ 2 * sb ^ 2) = sa ^ 2 * sb ^ 2 := by ring
    rw [hsub, div_self hden_ne]
  have hω₁_ne : ω₁ ≠ 0 := left_ne_zero_of_mul (hω_prod.symm ▸ one_ne_zero)
  have hω₂_ne : ω₂ ≠ 0 := right_ne_zero_of_mul (hω_prod.symm ▸ one_ne_zero)
  have hf_diff : Differentiable ℂ f := by
    have hd1 := (differentiable_mvPolynomial_eval (linForm a₁_vec + s ^ n + C D₁)).cexp.const_mul ω₂
    have hd2 := (differentiable_mvPolynomial_eval (linForm a₂_vec + s ^ m + C D₂)).cexp.const_mul ω₁
    simpa only [f, div_eq_mul_inv] using (hd1.fun_sub hd2).mul_const (sa * (ω₂ - ω₁))⁻¹
  refine ⟨hs_inv, hf_diff, ?_⟩
  rw [satisfiesEq33_def]
  intro z
  have hs_zc : eval (z + c) s = eval z s := isShiftInvariant_iff_forall_eval.mp hs_inv z
  have h1_zc : eval (z + c) (linForm a₁_vec + s ^ n + C D₁) =
      eval z (linForm a₁_vec + s ^ n + C D₁) + ∑ j, a₁_vec j * c j := by
    simp only [map_add, map_pow, eval_linForm, hs_zc, eval_C, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have h2_zc : eval (z + c) (linForm a₂_vec + s ^ m + C D₂) =
      eval z (linForm a₂_vec + s ^ m + C D₂) + ∑ j, a₂_vec j * c j := by
    simp only [map_add, map_pow, eval_linForm, hs_zc, eval_C, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  let E₁ : ℂ := exp (eval z (linForm a₁_vec + s ^ n + C D₁))
  let E₂ : ℂ := exp (eval z (linForm a₂_vec + s ^ m + C D₂))
  have hf_z : f z = (ω₂ * E₁ - ω₁ * E₂) / (sa * (ω₂ - ω₁)) := rfl
  have hf_zc : f (z + c) =
      (ω₂ * E₁ * exp (∑ j, a₁_vec j * c j) - ω₁ * E₂ * exp (∑ j, a₂_vec j * c j)) /
        (sa * (ω₂ - ω₁)) := by
    dsimp [f, E₁, E₂]
    rw [h1_zc, h2_zc, exp_add, exp_add]
    ring
  have hexp1 : ω₂ * exp (∑ j, a₁_vec j * c j) = -(ω₂ * (-2) * sb - sa) / (3 * sb) := by
    have hden : ω₂ * 3 * sb ≠ 0 := mul_ne_zero (mul_ne_zero hω₂_ne (by norm_num)) hsb_ne
    have h1 : (-(ω₂ * (-2) * sb - sa) / (ω₂ * 3 * sb)) * exp (-∑ j, a₁_vec j * c j) = 1 := hrel1
    have h2 := congrArg (fun w : ℂ ↦ w * (ω₂ * exp (∑ j, a₁_vec j * c j))) h1
    rw [one_mul] at h2
    have hcancel : exp (-∑ j, a₁_vec j * c j) * exp (∑ j, a₁_vec j * c j) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    calc ω₂ * exp (∑ j, a₁_vec j * c j)
        = (-(ω₂ * (-2) * sb - sa) / (ω₂ * 3 * sb)) * exp (-∑ j, a₁_vec j * c j) *
            (ω₂ * exp (∑ j, a₁_vec j * c j)) := h2.symm
      _ = (-(ω₂ * (-2) * sb - sa) / (ω₂ * 3 * sb)) * ω₂ *
            (exp (-∑ j, a₁_vec j * c j) * exp (∑ j, a₁_vec j * c j)) := by ring
      _ = -(ω₂ * (-2) * sb - sa) / (3 * sb) := by
            rw [hcancel, mul_one]; field_simp [hden, hω₂_ne, hsb_ne]
  have hexp2 : ω₁ * exp (∑ j, a₂_vec j * c j) = -(ω₁ * (-2) * sb - sa) / (3 * sb) := by
    have hden : ω₁ * 3 * sb ≠ 0 := mul_ne_zero (mul_ne_zero hω₁_ne (by norm_num)) hsb_ne
    have h1 : (-(ω₁ * (-2) * sb - sa) / (ω₁ * 3 * sb)) * exp (-∑ j, a₂_vec j * c j) = 1 := hrel2
    have h2 := congrArg (fun w : ℂ ↦ w * (ω₁ * exp (∑ j, a₂_vec j * c j))) h1
    rw [one_mul] at h2
    have hcancel : exp (-∑ j, a₂_vec j * c j) * exp (∑ j, a₂_vec j * c j) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    calc ω₁ * exp (∑ j, a₂_vec j * c j)
        = (-(ω₁ * (-2) * sb - sa) / (ω₁ * 3 * sb)) * exp (-∑ j, a₂_vec j * c j) *
            (ω₁ * exp (∑ j, a₂_vec j * c j)) := h2.symm
      _ = (-(ω₁ * (-2) * sb - sa) / (ω₁ * 3 * sb)) * ω₁ *
            (exp (-∑ j, a₂_vec j * c j) * exp (∑ j, a₂_vec j * c j)) := by ring
      _ = -(ω₁ * (-2) * sb - sa) / (3 * sb) := by
            rw [hcancel, mul_one]; field_simp [hden, hω₁_ne, hsb_ne]
  have hG_z : 3 * f (z + c) + (-2) * f z = (E₁ - E₂) / (sb * (ω₂ - ω₁)) := by
    rw [hf_zc, hf_z]
    calc 3 * ((ω₂ * E₁ * exp (∑ j, a₁_vec j * c j) - ω₁ * E₂ * exp (∑ j, a₂_vec j * c j)) /
              (sa * (ω₂ - ω₁))) +
            -2 * ((ω₂ * E₁ - ω₁ * E₂) / (sa * (ω₂ - ω₁)))
        = (3 * (E₁ * (ω₂ * exp (∑ j, a₁_vec j * c j)) - E₂ * (ω₁ * exp (∑ j, a₂_vec j * c j))) -
            2 * (ω₂ * E₁ - ω₁ * E₂)) / (sa * (ω₂ - ω₁)) := by ring
      _ = (3 * (E₁ * (-(ω₂ * (-2) * sb - sa) / (3 * sb)) -
              E₂ * (-(ω₁ * (-2) * sb - sa) / (3 * sb))) -
            2 * (ω₂ * E₁ - ω₁ * E₂)) / (sa * (ω₂ - ω₁)) := by rw [hexp1, hexp2]
      _ = (E₁ - E₂) / (sb * (ω₂ - ω₁)) := by field_simp [hsa_ne, hsb_ne, hω_sub]; ring
  have hU_val : sa * f z - ω₁ * sb * (3 * f (z + c) + (-2) * f z) = E₁ := by
    rw [hf_z, hG_z]
    field_simp [hsa_ne, hsb_ne, hω_sub]
    ring
  have hV_val : sa * f z - ω₂ * sb * (3 * f (z + c) + (-2) * f z) = E₂ := by
    rw [hf_z, hG_z]
    field_simp [hsa_ne, hsb_ne, hω_sub]
    ring
  calc 3 * (f z) ^ 2 + 2 * 5 * f z * (3 * f (z + c) + -2 * f z) +
        1 * (3 * f (z + c) + -2 * f z) ^ 2
      = (sa * f z - ω₁ * sb * (3 * f (z + c) + (-2) * f z)) *
          (sa * f z - ω₂ * sb * (3 * f (z + c) + (-2) * f z)) :=
        (trinomial_factor_of_roots hsa hsb hω_sum hω_prod hsa_ne hsb_ne).symm
    _ = E₁ * E₂ := by rw [hU_val, hV_val]
    _ = exp (eval z g) := by
        dsimp [E₁, E₂, g]
        simp only [map_add, eval_linForm, linForm_add, eval_C, exp_add]
        ring

/-! ### Examples 3.5–3.8: Degenerate-discriminant equations (3.1) and (2.4) -/

/-- **Example 3.5.**
For any `c ∈ ℂⁿ \ {0}` and `c`-shift-invariant polynomial `g`, constructs an entire
periodic-exponential solution of `3 f(z) + 2 (√3 f(z + c) + √5 f(z)) = exp(g(z) / 2)`
(`SatisfiesEq36`) and the associated degenerate trinomial equation (`SatisfiesEq33`). -/
theorem example35_solution {n : ℕ} {c : Fin n → ℂ} (hc : c ≠ 0)
    {g : MvPolynomial (Fin n) ℂ} (hg_inv : g.IsShiftInvariant c) :
    (let sa : ℂ := 3
    let sb : ℂ := 2
    let γ₁ : ℂ := (Real.sqrt 3 : ℂ)
    let γ₂ : ℂ := (Real.sqrt 5 : ℂ)
    ∃ f : (Fin n → ℂ) → ℂ,
      Differentiable ℂ f ∧
      SatisfiesEq36 n sa sb 1 1 γ₁ γ₂ c g f ∧
      SatisfiesEq33 n 9 4 (1 * sa * sb) γ₁ γ₂ c g f) := by
  intro sa sb γ₁ γ₂
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hγ₁ : γ₁ ≠ 0 := Complex.ofReal_ne_zero.mpr hs3.ne'
  have hden1 : sa + 1 * γ₂ * sb ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [sa, sb, γ₂] at hre
    linarith
  have hden2 : sa + 1 * (γ₁ + γ₂) * sb ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [sa, sb, γ₁, γ₂] at hre
    linarith
  obtain ⟨_, hL_diff, _, hsin_diff, hsin_per, _, _⟩ := periodic_trig_of_dot_eq_one hc
  obtain ⟨_, f, _, hf_diff, _, hf36, hf33⟩ :=
    remark34_periodic_solution (a := 9) (b := 4) (sgn₁ := 1) (sgn₂ := 1)
      hc (by norm_num) (by norm_num [sa]) (by norm_num [sb])
      (by norm_num) (by norm_num) hγ₁ hden1 hden2 hg_inv hsin_diff hsin_per
  exact ⟨f, hf_diff, hf36, hf33⟩

/-- **Example 3.6.**
For any `c ∈ ℂⁿ \ {0}` and `c`-shift-invariant polynomial `g`, constructs an entire
periodic-exponential solution of `√7 f(z) + √3 (2 f(z + c) - f(z)) = -exp(g(z) / 2)`
(`SatisfiesEq36`) and the associated degenerate trinomial equation (`SatisfiesEq33`). -/
theorem example36_solution {n : ℕ} {c : Fin n → ℂ} (hc : c ≠ 0)
    {g : MvPolynomial (Fin n) ℂ} (hg_inv : g.IsShiftInvariant c) :
    (let sa : ℂ := (Real.sqrt 7 : ℂ)
    let sb : ℂ := (Real.sqrt 3 : ℂ)
    let γ₁ : ℂ := 2
    let γ₂ : ℂ := -1
    ∃ f : (Fin n → ℂ) → ℂ,
      Differentiable ℂ f ∧
      SatisfiesEq36 n sa sb 1 (-1) γ₁ γ₂ c g f ∧
      SatisfiesEq33 n 7 3 (1 * sa * sb) γ₁ γ₂ c g f) := by
  intro sa sb γ₁ γ₂
  have hs7 : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt 3 < Real.sqrt 7 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsa : sa ^ 2 = 7 := by
    dsimp [sa]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsb : sb ^ 2 = 3 := by
    dsimp [sb]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hden1 : sa + 1 * γ₂ * sb ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [sa, sb, γ₂] at hre
    linarith
  have hden2 : sa + 1 * (γ₁ + γ₂) * sb ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [sa, sb, γ₁, γ₂] at hre
    linarith
  obtain ⟨_, _, _, _, _, hcos_diff, hcos_per⟩ := periodic_trig_of_dot_eq_one hc
  obtain ⟨_, f, _, hf_diff, _, hf36, hf33⟩ :=
    remark34_periodic_solution (a := 7) (b := 3) (sgn₁ := 1) (sgn₂ := -1)
      hc (by norm_num) hsa hsb
      (by norm_num) (by norm_num) (by norm_num [γ₁]) hden1 hden2 hg_inv hcos_diff hcos_per
  exact ⟨f, hf_diff, hf36, hf33⟩

/-- **Example 3.7.**
For any `c ∈ ℂⁿ \ {0}` and `c`-shift-invariant polynomial `g`, constructs an entire
periodic-exponential solution of `√5 f(z) - √2 (3 f(z + c) - 2 f(z)) = exp(g(z) / 2)`
(`SatisfiesEq36`) and the associated degenerate trinomial equation (`SatisfiesEq33`). -/
theorem example37_solution {n : ℕ} {c : Fin n → ℂ} (hc : c ≠ 0)
    {g : MvPolynomial (Fin n) ℂ} (hg_inv : g.IsShiftInvariant c) :
    (let sa : ℂ := (Real.sqrt 5 : ℂ)
    let sb : ℂ := (Real.sqrt 2 : ℂ)
    let γ₁ : ℂ := 3
    let γ₂ : ℂ := -2
    ∃ f : (Fin n → ℂ) → ℂ,
      Differentiable ℂ f ∧
      SatisfiesEq36 n sa sb (-1) 1 γ₁ γ₂ c g f ∧
      SatisfiesEq33 n 5 2 ((-1) * sa * sb) γ₁ γ₂ c g f) := by
  intro sa sb γ₁ γ₂
  have hs5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt 2 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsa : sa ^ 2 = 5 := by
    dsimp [sa]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsb : sb ^ 2 = 2 := by
    dsimp [sb]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hden1 : sa + (-1) * γ₂ * sb ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [sa, sb, γ₂] at hre
    linarith
  have hden2 : sa + (-1) * (γ₁ + γ₂) * sb ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [sa, sb, γ₁, γ₂] at hre
    linarith
  obtain ⟨_, _, _, hsin_diff, hsin_per, _, _⟩ := periodic_trig_of_dot_eq_one hc
  obtain ⟨_, f, _, hf_diff, _, hf36, hf33⟩ :=
    remark34_periodic_solution (a := 5) (b := 2) (sgn₁ := -1) (sgn₂ := 1)
      hc (by norm_num) hsa hsb
      (by norm_num) (by norm_num) (by norm_num [γ₁]) hden1 hden2 hg_inv hsin_diff hsin_per
  exact ⟨f, hf_diff, hf36, hf33⟩

/-- **Example 3.8.**
For any `c ∈ ℂⁿ \ {0}` and `c`-shift-invariant polynomial `g`, constructs an entire
periodic-exponential solution of `√2 f(z) - √3 (√7 f(z + c) + √11 f(z)) = -exp(g(z) / 2)`
(`SatisfiesEq36`) and the associated degenerate trinomial equation (`SatisfiesEq33`). -/
theorem example38_solution {n : ℕ} {c : Fin n → ℂ} (hc : c ≠ 0)
    {g : MvPolynomial (Fin n) ℂ} (hg_inv : g.IsShiftInvariant c) :
    (let sa : ℂ := (Real.sqrt 2 : ℂ)
    let sb : ℂ := (Real.sqrt 3 : ℂ)
    let γ₁ : ℂ := (Real.sqrt 7 : ℂ)
    let γ₂ : ℂ := (Real.sqrt 11 : ℂ)
    ∃ f : (Fin n → ℂ) → ℂ,
      Differentiable ℂ f ∧
      SatisfiesEq36 n sa sb (-1) (-1) γ₁ γ₂ c g f ∧
      SatisfiesEq33 n 2 3 ((-1) * sa * sb) γ₁ γ₂ c g f) := by
  intro sa sb γ₁ γ₂
  have hs7 : (0 : ℝ) < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hγ₁ : γ₁ ≠ 0 := Complex.ofReal_ne_zero.mpr hs7.ne'
  have hsa : sa ^ 2 = 2 := by
    dsimp [sa]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsb : sb ^ 2 = 3 := by
    dsimp [sb]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hlt1 : Real.sqrt 2 < Real.sqrt 11 * Real.sqrt 3 := by
    calc Real.sqrt 2 < 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ ≤ 3 * 1 := by norm_num
      _ ≤ Real.sqrt 11 * Real.sqrt 3 := by
          refine mul_le_mul ?_ ?_ (by norm_num) (Real.sqrt_nonneg _)
          · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
            exact Real.sqrt_le_sqrt (by norm_num)
          · rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt (by norm_num)
  have hlt2 : Real.sqrt 2 < (Real.sqrt 7 + Real.sqrt 11) * Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3]
  have hden1 : sa + (-1) * γ₂ * sb ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [sa, sb, γ₂] at hre
    linarith
  have hden2 : sa + (-1) * (γ₁ + γ₂) * sb ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [sa, sb, γ₁, γ₂] at hre
    linarith
  obtain ⟨_, _, _, _, _, hcos_diff, hcos_per⟩ := periodic_trig_of_dot_eq_one hc
  obtain ⟨_, f, _, hf_diff, _, hf36, hf33⟩ :=
    remark34_periodic_solution (a := 2) (b := 3) (sgn₁ := -1) (sgn₂ := -1)
      hc (by norm_num) hsa hsb
      (by norm_num) (by norm_num) hγ₁ hden1 hden2 hg_inv hcos_diff hcos_per
  exact ⟨f, hf_diff, hf36, hf33⟩

end Papers.arxiv_2307_05549
