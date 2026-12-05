module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Ajebbar, Elhoucien Elqorachi, "A
   generalization of the Cosine-Sine functional equation on a semigroup", arXiv:2312.05285 (v1),
   https://arxiv.org/abs/2312.05285. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05285.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

import Mathlib.Analysis.Polynomial.Factorization
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Ordinary Cosine–Sine Functional Equation on Semigroups

Formalizes the ordinary cosine–sine functional equation results cited in Section 3.1
(`\label{prop1}`, Proposition 3.2) and Section 4 (`\label{thm3}`, Theorem 4.3) of Omar Ajebbar
and Elhoucien Elqorachi, *A generalization of the Cosine-Sine functional equation on a
semigroup*, `arXiv:2312.05285v1`, together with function-space linear independence utilities.

## Main declarations

- `Papers.arxiv_2312_05285.exists_det_ne_zero_of_linearIndependent_pair`,
  `Papers.arxiv_2312_05285.eq_zero_of_linearIndependent_pair_apply`,
  `Papers.arxiv_2312_05285.linearIndependent_pair_smul_add_right`,
  `Papers.arxiv_2312_05285.exists_det3_ne_zero_of_linearIndependent`,
  `Papers.arxiv_2312_05285.eq_zero_of_linearIndependent_triple_apply`,
  `Papers.arxiv_2312_05285.linearIndependent_triple_iff_det`:
  evaluation determinant and coefficient-vanishing criteria for linearly independent pairs and
  triples of functions.
- `Papers.arxiv_2312_05285.IsProp32Form12`, `Papers.arxiv_2312_05285.prop_3_2`:
  reduction of solutions `(f, g, h)` of the ordinary cosine–sine equation with `f, h` linearly
  independent to multiplicative and sine-addition normal forms.
- `Papers.arxiv_2312_05285.IsOrdinaryCosineSineForm14`,
  `Papers.arxiv_2312_05285.IsOrdinaryCosineSineForm`,
  `Papers.arxiv_2312_05285.thm_ordinary_cosine_sine`,
  `Papers.arxiv_2312_05285.isCosineSineAddition_of_isOrdinaryCosineSineForm`:
  complete 5-family classification of solutions `(f, g, h)` of the ordinary cosine–sine
  functional equation with `f, h` linearly independent.
- `Papers.arxiv_2312_05285.cosineSine_mul_eq_of_g_eq_quadratic`,
  `Papers.arxiv_2312_05285.prop_3_6_ajelq2`:
  rank-one factorization when `g = (β^2 / 2) • f + β • h` and vanishing of `χ` when
  `χ = (β^2 / 2) • ψ + β • φ` for a cosine–sine-type triple `(ψ, χ, φ)`.

## Source correspondence

- `A_generalization_of_cosine-sine.tex` (`arXiv:2312.05285v1`):
  - Section 3.1, `\label{prop1}` (lines 116–128): `IsProp32Form12`, `prop_3_2`.
  - Section 4, `\label{thm3}` (lines 510, 514–551): `IsOrdinaryCosineSineForm14`,
    `IsOrdinaryCosineSineForm`, `thm_ordinary_cosine_sine`, `prop_3_6_ajelq2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_05285

open Function

section LinearIndependenceHelpers

/-- If `![f, h]` is linearly independent over a field `K`, there exist two points `z₁, z₂ : S`
at which the `2 × 2` evaluation determinant `f z₁ * h z₂ - f z₂ * h z₁` is nonzero. -/
theorem exists_det_ne_zero_of_linearIndependent_pair {S K : Type*} [Field K] {f h : S → K}
    (hli : LinearIndependent K ![f, h]) :
    ∃ z₁ z₂ : S, f z₁ * h z₂ - f z₂ * h z₁ ≠ 0 := by
  by_contra! hdet
  have hf_ne : f ≠ 0 := hli.ne_zero 0
  have hex : ∃ z₁ : S, f z₁ ≠ 0 := by
    by_contra! h0
    exact hf_ne (funext h0)
  obtain ⟨z₁, hz₁⟩ := hex
  let c : K := h z₁ / f z₁
  have hh_eq : h = c • f := by
    ext z
    have hd := hdet z₁ z
    dsimp only [c, Pi.smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ hz₁
    calc
      f z₁ * h z = h z₁ * f z := by linear_combination hd
      _ = (f z₁ * (h z₁ / f z₁)) * f z := by rw [mul_div_cancel₀ _ hz₁]
      _ = f z₁ * (h z₁ / f z₁ * f z) := by ring
  have hsum : ∑ i : Fin 2, ![c, (-1 : K)] i • ![f, h] i = 0 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hh_eq]
    ext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have hc1 := Fintype.linearIndependent_iff.mp hli ![c, (-1 : K)] hsum 1
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_eq_zero, one_ne_zero] at hc1

/-- If `![f, h]` is linearly independent over a field `K` and `a * f z + b * h z = 0` for all
`z : S`, then `a = 0` and `b = 0`. -/
theorem eq_zero_of_linearIndependent_pair_apply {S K : Type*} [Field K] {f h : S → K}
    (hli : LinearIndependent K ![f, h]) {a b : K}
    (heq : ∀ z : S, a * f z + b * h z = 0) :
    a = 0 ∧ b = 0 := by
  have hsum : ∑ i : Fin 2, ![a, b] i • ![f, h] i = 0 := by
    rw [Fin.sum_univ_two]
    ext z
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using heq z
  have hcoeff := Fintype.linearIndependent_iff.mp hli ![a, b] hsum
  exact ⟨hcoeff 0, hcoeff 1⟩

/-- Adding a scalar multiple of the first function to the second preserves linear independence
of a pair of functions over a field. -/
theorem linearIndependent_pair_smul_add_right {S K : Type*} [Field K] {f h : S → K}
    (hli : LinearIndependent K ![f, h]) (c : K) :
    LinearIndependent K ![f, c • f + h] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : ∑ i : Fin 2, ![g 0 + g 1 * c, g 1] i • ![f, h] i = 0 := by
    rw [Fin.sum_univ_two] at hg ⊢
    ext z
    have hz := congrFun hg z
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hz ⊢
    linear_combination hz
  have hcoeff := Fintype.linearIndependent_iff.mp hli ![g 0 + g 1 * c, g 1] hg'
  have hg1 : g 1 = 0 := hcoeff 1
  have hg0 : g 0 = 0 := by
    have h0 := hcoeff 0
    simp only [Matrix.cons_val_zero, hg1, zero_mul, add_zero] at h0
    exact h0
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-- If `![f, g, h]` is linearly independent over a field `K`, there exist three points
`z₁, z₂, z₃ : S` at which the `3 × 3` evaluation determinant is nonzero. -/
theorem exists_det3_ne_zero_of_linearIndependent {S K : Type*} [Field K] {f g h : S → K}
    (hli : LinearIndependent K ![f, g, h]) :
    ∃ z₁ z₂ z₃ : S,
      f z₁ * (g z₂ * h z₃ - g z₃ * h z₂) -
      g z₁ * (f z₂ * h z₃ - f z₃ * h z₂) +
      h z₁ * (f z₂ * g z₃ - f z₃ * g z₂) ≠ 0 := by
  have hli12 : LinearIndependent K ![f, g] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc3 : ∑ i : Fin 3, ![c 0, c 1, 0] i • ![f, g, h] i = 0 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_two]
      rw [Fin.sum_univ_two] at hc
      ext z
      have hz := congrFun hc z
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, add_zero] at hz ⊢
      exact hz
    have hcoeff := Fintype.linearIndependent_iff.mp hli ![c 0, c 1, 0] hc3
    intro i
    fin_cases i
    · exact hcoeff 0
    · exact hcoeff 1
  obtain ⟨z₁, z₂, hΔ⟩ := exists_det_ne_zero_of_linearIndependent_pair hli12
  by_contra! hdet3
  let Δ : K := f z₁ * g z₂ - f z₂ * g z₁
  let α : K := (h z₁ * g z₂ - g z₁ * h z₂) / Δ
  let β : K := (f z₁ * h z₂ - h z₁ * f z₂) / Δ
  have hcomb : ∀ z : S, α * f z + β * g z + (-1 : K) * h z = 0 := by
    intro z
    have h3 := hdet3 z₁ z₂ z
    have hΔ₀ : Δ ≠ 0 := hΔ
    apply mul_left_cancel₀ hΔ₀
    have hlhs : Δ * (α * f z + β * g z + (-1 : K) * h z) =
        (h z₁ * g z₂ - g z₁ * h z₂) * f z +
        (f z₁ * h z₂ - h z₁ * f z₂) * g z - Δ * h z := by
      dsimp only [α, β]
      calc
        _ = (Δ * ((h z₁ * g z₂ - g z₁ * h z₂) / Δ)) * f z +
            (Δ * ((f z₁ * h z₂ - h z₁ * f z₂) / Δ)) * g z - Δ * h z := by ring
        _ = _ := by rw [mul_div_cancel₀ _ hΔ₀, mul_div_cancel₀ _ hΔ₀]
    rw [hlhs]
    dsimp only [Δ]
    linear_combination -h3
  have hsum : ∑ i : Fin 3, ![α, β, (-1 : K)] i • ![f, g, h] i = 0 := by
    rw [Fin.sum_univ_three]
    ext z
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    change α * f z + β * g z + (-1 : K) * h z = 0
    exact hcomb z
  have hc2 := Fintype.linearIndependent_iff.mp hli ![α, β, (-1 : K)] hsum 2
  simp at hc2

/-- Linear independence of a triple of functions `![f, g, h]` over a field `K` is equivalent to
the nonvanishing of the `3 × 3` evaluation determinant at some triple of points. -/
theorem linearIndependent_triple_iff_det {S K : Type*} [Field K] (f g h : S → K) :
    LinearIndependent K ![f, g, h] ↔
      ∃ z₁ z₂ z₃ : S,
        f z₁ * (g z₂ * h z₃ - g z₃ * h z₂) -
        g z₁ * (f z₂ * h z₃ - f z₃ * h z₂) +
        h z₁ * (f z₂ * g z₃ - f z₃ * g z₂) ≠ 0 := by
  refine ⟨exists_det3_ne_zero_of_linearIndependent, ?_⟩
  rintro ⟨z₁, z₂, z₃, hdet⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have e₁ := congrFun hc z₁
  have e₂ := congrFun hc z₂
  have e₃ := congrFun hc z₃
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e₁ e₂ e₃
  change c 0 * f z₁ + c 1 * g z₁ + c 2 * h z₁ = 0 at e₁
  change c 0 * f z₂ + c 1 * g z₂ + c 2 * h z₂ = 0 at e₂
  change c 0 * f z₃ + c 1 * g z₃ + c 2 * h z₃ = 0 at e₃
  have hc0 : (f z₁ * (g z₂ * h z₃ - g z₃ * h z₂) -
      g z₁ * (f z₂ * h z₃ - f z₃ * h z₂) +
      h z₁ * (f z₂ * g z₃ - f z₃ * g z₂)) * c 0 = 0 := by
    linear_combination
      (g z₂ * h z₃ - g z₃ * h z₂) * e₁ -
      (g z₁ * h z₃ - g z₃ * h z₁) * e₂ +
      (g z₁ * h z₂ - g z₂ * h z₁) * e₃
  have hc1 : (f z₁ * (g z₂ * h z₃ - g z₃ * h z₂) -
      g z₁ * (f z₂ * h z₃ - f z₃ * h z₂) +
      h z₁ * (f z₂ * g z₃ - f z₃ * g z₂)) * c 1 = 0 := by
    linear_combination
      -(f z₂ * h z₃ - f z₃ * h z₂) * e₁ +
      (f z₁ * h z₃ - f z₃ * h z₁) * e₂ -
      (f z₁ * h z₂ - f z₂ * h z₁) * e₃
  have hc2 : (f z₁ * (g z₂ * h z₃ - g z₃ * h z₂) -
      g z₁ * (f z₂ * h z₃ - f z₃ * h z₂) +
      h z₁ * (f z₂ * g z₃ - f z₃ * g z₂)) * c 2 = 0 := by
    linear_combination
      (f z₂ * g z₃ - f z₃ * g z₂) * e₁ -
      (f z₁ * g z₃ - f z₃ * g z₁) * e₂ +
      (f z₁ * g z₂ - f z₂ * g z₁) * e₃
  intro i
  fin_cases i
  · exact (mul_eq_zero.mp hc0).resolve_left hdet
  · exact (mul_eq_zero.mp hc1).resolve_left hdet
  · exact (mul_eq_zero.mp hc2).resolve_left hdet

/-- If `![f, g, h]` is linearly independent over a field `K` and
`a * f z + b * g z + c * h z = 0` for all `z : S`, then `a = 0`, `b = 0`, and `c = 0`. -/
theorem eq_zero_of_linearIndependent_triple_apply {S K : Type*} [Field K] {f g h : S → K}
    (hli : LinearIndependent K ![f, g, h]) {a b c : K}
    (heq : ∀ z : S, a * f z + b * g z + c * h z = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hsum : ∑ i : Fin 3, ![a, b, c] i • ![f, g, h] i = 0 := by
    rw [Fin.sum_univ_three]
    ext z
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail] using heq z
  have hcoeff := Fintype.linearIndependent_iff.mp hli ![a, b, c] hsum
  exact ⟨hcoeff 0, hcoeff 1, hcoeff 2⟩

end LinearIndependenceHelpers

section Proposition32

/-- The two primary normal forms `(1)` and `(2)` for a solution `(F, G, H)` of the ordinary
cosine–sine functional equation on a semigroup. -/
@[expose] def IsProp32Form12 {S : Type*} [Mul S] (F G H : S → ℂ) : Prop :=
  (∃ (β : ℂ) (m χ φ : S → ℂ),
    IsSemigroupMultiplicative m ∧ IsSemigroupMultiplicative χ ∧
    IsChiAdditive χ φ ∧ G = χ ∧ H - β • F = φ ∧ χ + β • H = m) ∨
  (∃ (α β : ℂ) (χ : S → ℂ),
    α ≠ 0 ∧ IsSemigroupMultiplicative χ ∧
    (-α) • F + G = χ ∧ IsSineAddition H (χ + (2 * α) • F + (1 / 2 * β) • H))

/-- Definitional equality for `IsProp32Form12`. -/
theorem isProp32Form12_def {S : Type*} [Mul S] (F G H : S → ℂ) :
    IsProp32Form12 F G H =
      ((∃ (β : ℂ) (m χ φ : S → ℂ),
        IsSemigroupMultiplicative m ∧ IsSemigroupMultiplicative χ ∧
        IsChiAdditive χ φ ∧ G = χ ∧ H - β • F = φ ∧ χ + β • H = m) ∨
      (∃ (α β : ℂ) (χ : S → ℂ),
        α ≠ 0 ∧ IsSemigroupMultiplicative χ ∧
        (-α) • F + G = χ ∧ IsSineAddition H (χ + (2 * α) • F + (1 / 2 * β) • H))) :=
  rfl

/-- Characterization of `IsProp32Form12`. -/
@[simp, grind =]
theorem isProp32Form12_iff {S : Type*} [Mul S] (F G H : S → ℂ) :
    IsProp32Form12 F G H ↔
      (∃ (β : ℂ) (m χ φ : S → ℂ),
        IsSemigroupMultiplicative m ∧ IsSemigroupMultiplicative χ ∧
        IsChiAdditive χ φ ∧ G = χ ∧ H - β • F = φ ∧ χ + β • H = m) ∨
      (∃ (α β : ℂ) (χ : S → ℂ),
        α ≠ 0 ∧ IsSemigroupMultiplicative χ ∧
        (-α) • F + G = χ ∧ IsSineAddition H (χ + (2 * α) • F + (1 / 2 * β) • H)) :=
  Iff.rfl

/-- Reduction of any solution `(f, g, h)` of the ordinary cosine–sine functional equation on a
semigroup `S` with `![f, h]` linearly independent to `IsProp32Form12` up to a parabolic shear
`f = F`, `g = -(1 / 2 * δ ^ 2) • F + G + δ • H`, `h = (-δ) • F + H`. -/
theorem prop_3_2 {S : Type*} [Semigroup S] {f g h : S → ℂ}
    (heq : IsCosineSineAddition f g h) (hli : LinearIndependent ℂ ![f, h]) :
    IsProp32Form12 f g h ∨
      ∃ (δ : ℂ) (F G H : S → ℂ),
        f = F ∧ g = (-(1 / 2 * δ ^ 2)) • F + G + δ • H ∧ h = (-δ) • F + H ∧
        IsProp32Form12 F G H := by
  let Δg : S → S → ℂ := fun y z ↦ g (y * z) - g y * g z
  let Δh : S → S → ℂ := fun y z ↦ h (y * z) - g y * h z - h y * g z
  have hcocycle : ∀ x y z : S, f x * Δg y z + h x * Δh y z = f z * Δg x y + h z * Δh x y := by
    intro x y z
    have hassoc : f ((x * y) * z) = f (x * (y * z)) := by rw [mul_assoc]
    rw [heq (x * y) z, heq x y, heq x (y * z), heq y z] at hassoc
    dsimp only [Δg, Δh]
    linear_combination -hassoc
  obtain ⟨z₁, z₂, hD⟩ := exists_det_ne_zero_of_linearIndependent_pair hli
  let D₀ : ℂ := f z₁ * h z₂ - f z₂ * h z₁
  let A : S → ℂ := fun y ↦ (Δg y z₁ * h z₂ - Δg y z₂ * h z₁) / D₀
  let B : S → ℂ := fun y ↦ (Δh y z₁ * h z₂ - Δh y z₂ * h z₁) / D₀
  let C : S → ℂ := fun y ↦ (f z₁ * Δg y z₂ - f z₂ * Δg y z₁) / D₀
  let D : S → ℂ := fun y ↦ (f z₁ * Δh y z₂ - f z₂ * Δh y z₁) / D₀
  have hΔg_lin : ∀ x y : S, Δg x y = A y * f x + B y * h x := by
    intro x y
    have e₁ := hcocycle x y z₁
    have e₂ := hcocycle x y z₂
    have hD₀ : D₀ ≠ 0 := hD
    apply mul_left_cancel₀ hD₀
    have hrhs : D₀ * (A y * f x + B y * h x) =
        (Δg y z₁ * h z₂ - Δg y z₂ * h z₁) * f x +
        (Δh y z₁ * h z₂ - Δh y z₂ * h z₁) * h x := by
      dsimp only [A, B]
      calc
        _ = (D₀ * ((Δg y z₁ * h z₂ - Δg y z₂ * h z₁) / D₀)) * f x +
            (D₀ * ((Δh y z₁ * h z₂ - Δh y z₂ * h z₁) / D₀)) * h x := by ring
        _ = _ := by rw [mul_div_cancel₀ _ hD₀, mul_div_cancel₀ _ hD₀]
    rw [hrhs]
    dsimp only [D₀]
    linear_combination -h z₂ * e₁ + h z₁ * e₂
  have hΔh_lin : ∀ x y : S, Δh x y = C y * f x + D y * h x := by
    intro x y
    have e₁ := hcocycle x y z₁
    have e₂ := hcocycle x y z₂
    have hD₀ : D₀ ≠ 0 := hD
    apply mul_left_cancel₀ hD₀
    have hrhs : D₀ * (C y * f x + D y * h x) =
        (f z₁ * Δg y z₂ - f z₂ * Δg y z₁) * f x +
        (f z₁ * Δh y z₂ - f z₂ * Δh y z₁) * h x := by
      dsimp only [C, D]
      calc
        _ = (D₀ * ((f z₁ * Δg y z₂ - f z₂ * Δg y z₁) / D₀)) * f x +
            (D₀ * ((f z₁ * Δh y z₂ - f z₂ * Δh y z₁) / D₀)) * h x := by ring
        _ = _ := by rw [mul_div_cancel₀ _ hD₀, mul_div_cancel₀ _ hD₀]
    rw [hrhs]
    dsimp only [D₀]
    linear_combination f z₂ * e₁ - f z₁ * e₂
  let a : ℂ := (A z₁ * h z₂ - A z₂ * h z₁) / D₀
  let b₁ : ℂ := (B z₁ * h z₂ - B z₂ * h z₁) / D₀
  let b₂ : ℂ := (C z₁ * h z₂ - C z₂ * h z₁) / D₀
  let c₁ : ℂ := (D z₁ * h z₂ - D z₂ * h z₁) / D₀
  let b₂' : ℂ := (f z₁ * A z₂ - f z₂ * A z₁) / D₀
  let c₂' : ℂ := (f z₁ * B z₂ - f z₂ * B z₁) / D₀
  let c₃' : ℂ := (f z₁ * C z₂ - f z₂ * C z₁) / D₀
  let d : ℂ := (f z₁ * D z₂ - f z₂ * D z₁) / D₀
  have hA_lin : ∀ y : S, A y = a * f y + b₁ * h y := fun y ↦ by
    dsimp only [A, a, b₁]
    rw [hΔg_lin y z₁, hΔg_lin y z₂]
    ring
  have hB_lin : ∀ y : S, B y = b₂ * f y + c₁ * h y := fun y ↦ by
    dsimp only [B, b₂, c₁]
    rw [hΔh_lin y z₁, hΔh_lin y z₂]
    ring
  have hC_lin : ∀ y : S, C y = b₂' * f y + c₂' * h y := fun y ↦ by
    dsimp only [C, b₂', c₂']
    rw [hΔg_lin y z₁, hΔg_lin y z₂]
    ring
  have hD_lin : ∀ y : S, D y = c₃' * f y + d * h y := fun y ↦ by
    dsimp only [D, c₃', d]
    rw [hΔh_lin y z₁, hΔh_lin y z₂]
    ring
  have hΔg_bilin : ∀ x y : S,
      Δg x y = a * f x * f y + b₁ * f x * h y + b₂ * h x * f y + c₁ * h x * h y := by
    intro x y
    rw [hΔg_lin x y, hA_lin y, hB_lin y]
    ring
  have hΔh_bilin : ∀ x y : S,
      Δh x y = b₂' * f x * f y + c₂' * f x * h y + c₃' * h x * f y + d * h x * h y := by
    intro x y
    rw [hΔh_lin x y, hC_lin y, hD_lin y]
    ring
  have hcocycle_expanded : ∀ x y z : S,
      ((b₂ - b₁) * f x * h y + (b₂' - b₂) * h x * f y +
        (c₃' - c₁) * h x * h y) * f z +
      ((b₁ - b₂') * f x * f y + (c₁ - c₂') * f x * h y +
        (c₂' - c₃') * h x * f y) * h z = 0 := by
    intro x y z
    have hc := hcocycle x y z
    rw [hΔg_bilin y z, hΔh_bilin y z, hΔg_bilin x y, hΔh_bilin x y] at hc
    generalize ha : a = va, hb₁ : b₁ = vb₁, hb₂ : b₂ = vb₂, hc₁ : c₁ = vc₁,
      hb₂' : b₂' = vb₂', hc₂' : c₂' = vc₂', hc₃' : c₃' = vc₃', hd : d = vd at hc ⊢
    generalize f x = fx, f y = fy, f z = fz, h x = hx, h y = hy, h z = hz at hc ⊢
    linear_combination hc
  have h1 := eq_zero_of_linearIndependent_pair_apply hli
    (a := b₁ - b₂') (b := c₂' - c₃') fun x ↦ by
      have h2 := eq_zero_of_linearIndependent_pair_apply hli
        (a := (b₁ - b₂') * f x + (c₂' - c₃') * h x)
        (b := (c₁ - c₂') * f x) fun y ↦ by
          have h3 := eq_zero_of_linearIndependent_pair_apply hli
            (a := (b₂ - b₁) * f x * h y + (b₂' - b₂) * h x * f y + (c₃' - c₁) * h x * h y)
            (b := (b₁ - b₂') * f x * f y + (c₁ - c₂') * f x * h y + (c₂' - c₃') * h x * f y)
            (hcocycle_expanded x y)
          have h3h := h3.2
          linear_combination h3h
      exact h2.1
  have h2 := eq_zero_of_linearIndependent_pair_apply hli
    (a := b₂ - b₁) (b := c₃' - c₁) fun x ↦ by
      have h2' := eq_zero_of_linearIndependent_pair_apply hli
        (a := (b₂' - b₂) * h x)
        (b := (b₂ - b₁) * f x + (c₃' - c₁) * h x) fun y ↦ by
          have h3 := eq_zero_of_linearIndependent_pair_apply hli
            (a := (b₂ - b₁) * f x * h y + (b₂' - b₂) * h x * f y + (c₃' - c₁) * h x * h y)
            (b := (b₁ - b₂') * f x * f y + (c₁ - c₂') * f x * h y + (c₂' - c₃') * h x * f y)
            (hcocycle_expanded x y)
          have h3f := h3.1
          linear_combination h3f
      exact h2'.2
  have h3 := eq_zero_of_linearIndependent_pair_apply hli
    (a := c₁ - c₂') (b := (0 : ℂ)) fun x ↦ by
      have h2' := eq_zero_of_linearIndependent_pair_apply hli
        (a := (b₁ - b₂') * f x + (c₂' - c₃') * h x)
        (b := (c₁ - c₂') * f x) fun y ↦ by
          have h3' := eq_zero_of_linearIndependent_pair_apply hli
            (a := (b₂ - b₁) * f x * h y + (b₂' - b₂) * h x * f y + (c₃' - c₁) * h x * h y)
            (b := (b₁ - b₂') * f x * f y + (c₁ - c₂') * f x * h y + (c₂' - c₃') * h x * f y)
            (hcocycle_expanded x y)
          have h3h := h3'.2
          linear_combination h3h
      have h2'c := h2'.2
      linear_combination h2'c
  have hb1' : b₁ = b₂' := sub_eq_zero.mp h1.1
  have hb2 : b₂ = b₁ := sub_eq_zero.mp h2.1
  have hc1' : c₁ = c₂' := sub_eq_zero.mp h3.1
  have hc2' : c₂' = c₃' := sub_eq_zero.mp h1.2
  let b : ℂ := b₁
  let c : ℂ := c₁
  have hΔg_form : ∀ x y : S,
      Δg x y = a * f x * f y + b * (f x * h y + h x * f y) + c * h x * h y := by
    intro x y
    rw [hΔg_bilin x y, hb2]
    dsimp only [b, c]
    ring
  have hΔh_form : ∀ x y : S,
      Δh x y = b * f x * f y + c * (f x * h y + h x * f y) + d * h x * h y := by
    intro x y
    rw [hΔh_bilin x y, ← hb1', ← hc2', ← hc1']
    dsimp only [b, c]
    ring
  have hquad_rel : a + b * d = c ^ 2 := by
    have hrel_xyz : ∀ x y z : S,
        ((c ^ 2 - b * d - a) * h x * f y) * f z +
        ((a + b * d - c ^ 2) * f x * f y) * h z = 0 := by
      intro x y z
      have hassoc : h ((x * y) * z) = h (x * (y * z)) := by rw [mul_assoc]
      have hguv : ∀ u v : S, g (u * v) = g u * g v + Δg u v := fun u v ↦ by
        dsimp only [Δg]; ring
      have hhuv : ∀ u v : S, h (u * v) = g u * h v + h u * g v + Δh u v := fun u v ↦ by
        dsimp only [Δh]; ring
      rw [hhuv (x * y) z, hguv x y, hhuv x y, hhuv x (y * z), hhuv y z, hguv y z] at hassoc
      rw [hΔh_form (x * y) z, hΔh_form x (y * z), heq x y, heq y z, hhuv x y, hhuv y z] at hassoc
      rw [hΔg_form x y, hΔg_form y z, hΔh_form x y, hΔh_form y z] at hassoc
      generalize ha : a = va, hb : b = vb, hc : c = vc, hd : d = vd at hassoc ⊢
      generalize f x = fx, f y = fy, f z = fz, g x = gx, g y = gy, g z = gz,
        h x = hx, h y = hy, h z = hz at hassoc ⊢
      linear_combination hassoc
    have hq1 := eq_zero_of_linearIndependent_pair_apply hli
      (a := a + b * d - c ^ 2) (b := (0 : ℂ)) fun x ↦ by
        have hq2 := eq_zero_of_linearIndependent_pair_apply hli
          (a := (a + b * d - c ^ 2) * f x) (b := (0 : ℂ)) fun y ↦ by
            have hq3 := eq_zero_of_linearIndependent_pair_apply hli
              (a := (c ^ 2 - b * d - a) * h x * f y)
              (b := (a + b * d - c ^ 2) * f x * f y)
              (hrel_xyz x y)
            have hq3h := hq3.2
            linear_combination hq3h
        have hq2f := hq2.1
        linear_combination hq2f
    linear_combination hq1.1
  let P : Polynomial ℂ :=
    Polynomial.X ^ 3 - Polynomial.C d * Polynomial.X ^ 2 -
      Polynomial.C (2 * c) * Polynomial.X - Polynomial.C b
  have hP_deg : P.degree ≠ 0 := by
    have hdeg3 : P.degree = 3 := by
      dsimp only [P]
      compute_degree!
    rw [hdeg3]
    decide
  obtain ⟨w, hw_root⟩ := IsAlgClosed.exists_root P hP_deg
  have hw : w ^ 3 - d * w ^ 2 - 2 * c * w - b = 0 := by
    simpa [P] using hw_root
  let u : ℂ := w ^ 2 - c - d * w
  let χ : S → ℂ := u • f + g + w • h
  have hχ_mul : IsSemigroupMultiplicative χ := by
    intro x y
    have hguv : g (x * y) = g x * g y + Δg x y := by dsimp only [Δg]; ring
    have hhuv : h (x * y) = g x * h y + h x * g y + Δh x y := by dsimp only [Δh]; ring
    dsimp only [χ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq x y, hguv, hhuv, hΔg_form x y, hΔh_form x y]
    have ha_eq : a = c ^ 2 - b * d := by linear_combination hquad_rel
    have hb_eq : b = w ^ 3 - d * w ^ 2 - 2 * c * w := by linear_combination -hw
    rw [ha_eq, hb_eq]
    dsimp only [u]
    ring
  let δ : ℂ := -w
  let F : S → ℂ := f
  let G : S → ℂ := (-(1 / 2 * w ^ 2)) • f + g + w • h
  let H : S → ℂ := (-w) • f + h
  have hf_eq : f = F := rfl
  have hg_eq : g = (-(1 / 2 * δ ^ 2)) • F + G + δ • H := by
    ext x
    dsimp only [δ, F, G, H, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hh_eq : h = (-δ) • F + H := by
    ext x
    dsimp only [δ, F, H, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  let α : ℂ := -(u + 1 / 2 * w ^ 2)
  let β : ℂ := d - 3 * w
  have hχ_FG : (-α) • F + G = χ := by
    ext x
    dsimp only [α, F, G, χ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hH_mul : ∀ x y : S, H (x * y) =
      H x * (χ y + 2 * α * F y + (1 / 2 * β) * H y) +
      (χ x + 2 * α * F x + (1 / 2 * β) * H x) * H y := by
    intro x y
    have hguv : g (x * y) = g x * g y + Δg x y := by dsimp only [Δg]; ring
    have hhuv : h (x * y) = g x * h y + h x * g y + Δh x y := by dsimp only [Δh]; ring
    dsimp only [H, F, χ, α, β, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq x y, hhuv, hΔh_form x y]
    have hb_eq : b = w ^ 3 - d * w ^ 2 - 2 * c * w := by linear_combination -hw
    rw [hb_eq]
    dsimp only [u]
    ring
  right
  refine ⟨δ, F, G, H, hf_eq, hg_eq, hh_eq, ?_⟩
  rw [isProp32Form12_iff]
  by_cases hα : α = 0
  · left
    have hG_eq : G = χ := by
      have h1 := hχ_FG
      rw [hα, neg_zero, zero_smul, zero_add] at h1
      exact h1
    let φ : S → ℂ := H - β • F
    let m : S → ℂ := χ + β • H
    have hH_chi : ∀ x y : S, H (x * y) = H x * χ y + χ x * H y + β * H x * H y := by
      intro x y
      have h1 := hH_mul x y
      rw [hα] at h1
      linear_combination h1
    have hF_chi : ∀ x y : S, F (x * y) = F x * χ y + χ x * F y + H x * H y := by
      intro x y
      have hF_cs : IsCosineSineAddition F G H := by
        intro u' v'
        have h1 := heq u' v'
        rw [hf_eq, hg_eq, hh_eq] at h1
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
        linear_combination h1
      rw [hF_cs x y, hG_eq]
    have hφ_chi : IsChiAdditive χ φ := by
      refine ⟨hχ_mul, fun x y ↦ ?_⟩
      dsimp only [φ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hH_chi x y, hF_chi x y]
      ring
    have hm_mul : IsSemigroupMultiplicative m := by
      intro x y
      dsimp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hχ_mul x y, hH_chi x y]
      ring
    exact ⟨β, m, χ, φ, hm_mul, hχ_mul, hφ_chi, hG_eq, rfl, rfl⟩
  · right
    refine ⟨α, β, χ, hα, hχ_mul, hχ_FG, fun x y ↦ ?_⟩
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hH_mul x y

end Proposition32

section OrdinaryCosineSine

/-- The four base solution families `(1)–(4)` of the ordinary cosine–sine functional equation on
a semigroup when `f` and `h` are linearly independent. -/
@[expose] def IsOrdinaryCosineSineForm14 {S : Type*} [Mul S] (F G H : S → ℂ) : Prop :=
  (∃ (χ φ : S → ℂ),
    IsSemigroupMultiplicative χ ∧ IsChiAdditive χ φ ∧ φ ≠ 0 ∧
    IsCosineSineType χ φ F ∧ G = χ ∧ H = φ) ∨
  (∃ (χ μ φ : S → ℂ) (c : ℂ),
    IsSemigroupMultiplicative χ ∧ IsSemigroupMultiplicative μ ∧ χ ≠ μ ∧
    IsChiAdditive χ φ ∧ φ ≠ 0 ∧ c ≠ 0 ∧
    F = c ^ 2 • μ - c ^ 2 • χ - c • φ ∧ G = χ ∧ H = c • μ - c • χ) ∨
  (∃ (χ μ φ : S → ℂ) (a b : ℂ),
    IsSemigroupMultiplicative χ ∧ IsSemigroupMultiplicative μ ∧ χ ≠ μ ∧
    IsChiAdditive χ φ ∧ φ ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ 1 + a * b ^ 2 = 0 ∧
    F = (-a) • μ + a • χ - (a * b) • φ ∧
    G = (1 / 2 : ℂ) • μ + (1 / 2 : ℂ) • χ - (b / 2) • φ ∧ H = φ) ∨
  (∃ (χ₁ χ₂ χ₃ : S → ℂ) (α lam ρ : ℂ),
    IsSemigroupMultiplicative χ₁ ∧ IsSemigroupMultiplicative χ₂ ∧
    IsSemigroupMultiplicative χ₃ ∧ χ₁ ≠ χ₂ ∧ χ₁ ≠ χ₃ ∧ χ₂ ≠ χ₃ ∧
    α ≠ 0 ∧ lam ≠ 0 ∧ ρ ≠ 0 ∧ 2 * α * lam ^ 2 * ρ * (2 - ρ) = 1 ∧
    F = (α * ρ) • χ₁ + (α * (2 - ρ)) • χ₂ - (2 * α) • χ₃ ∧
    G = (1 / 4 * ρ) • χ₁ + (1 / 4 * (2 - ρ)) • χ₂ + (1 / 2 : ℂ) • χ₃ ∧
    H = (1 / (2 * lam)) • χ₁ - (1 / (2 * lam)) • χ₂)

/-- Definitional equality for `IsOrdinaryCosineSineForm14`. -/
theorem isOrdinaryCosineSineForm14_def {S : Type*} [Mul S] (F G H : S → ℂ) :
    IsOrdinaryCosineSineForm14 F G H =
      ((∃ (χ φ : S → ℂ),
        IsSemigroupMultiplicative χ ∧ IsChiAdditive χ φ ∧ φ ≠ 0 ∧
        IsCosineSineType χ φ F ∧ G = χ ∧ H = φ) ∨
      (∃ (χ μ φ : S → ℂ) (c : ℂ),
        IsSemigroupMultiplicative χ ∧ IsSemigroupMultiplicative μ ∧ χ ≠ μ ∧
        IsChiAdditive χ φ ∧ φ ≠ 0 ∧ c ≠ 0 ∧
        F = c ^ 2 • μ - c ^ 2 • χ - c • φ ∧ G = χ ∧ H = c • μ - c • χ) ∨
      (∃ (χ μ φ : S → ℂ) (a b : ℂ),
        IsSemigroupMultiplicative χ ∧ IsSemigroupMultiplicative μ ∧ χ ≠ μ ∧
        IsChiAdditive χ φ ∧ φ ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ 1 + a * b ^ 2 = 0 ∧
        F = (-a) • μ + a • χ - (a * b) • φ ∧
        G = (1 / 2 : ℂ) • μ + (1 / 2 : ℂ) • χ - (b / 2) • φ ∧ H = φ) ∨
      (∃ (χ₁ χ₂ χ₃ : S → ℂ) (α lam ρ : ℂ),
        IsSemigroupMultiplicative χ₁ ∧ IsSemigroupMultiplicative χ₂ ∧
        IsSemigroupMultiplicative χ₃ ∧ χ₁ ≠ χ₂ ∧ χ₁ ≠ χ₃ ∧ χ₂ ≠ χ₃ ∧
        α ≠ 0 ∧ lam ≠ 0 ∧ ρ ≠ 0 ∧ 2 * α * lam ^ 2 * ρ * (2 - ρ) = 1 ∧
        F = (α * ρ) • χ₁ + (α * (2 - ρ)) • χ₂ - (2 * α) • χ₃ ∧
        G = (1 / 4 * ρ) • χ₁ + (1 / 4 * (2 - ρ)) • χ₂ + (1 / 2 : ℂ) • χ₃ ∧
        H = (1 / (2 * lam)) • χ₁ - (1 / (2 * lam)) • χ₂)) :=
  rfl

/-- Characterization of `IsOrdinaryCosineSineForm14`. -/
@[simp, grind =]
theorem isOrdinaryCosineSineForm14_iff {S : Type*} [Mul S] (F G H : S → ℂ) :
    IsOrdinaryCosineSineForm14 F G H ↔
      (∃ (χ φ : S → ℂ),
        IsSemigroupMultiplicative χ ∧ IsChiAdditive χ φ ∧ φ ≠ 0 ∧
        IsCosineSineType χ φ F ∧ G = χ ∧ H = φ) ∨
      (∃ (χ μ φ : S → ℂ) (c : ℂ),
        IsSemigroupMultiplicative χ ∧ IsSemigroupMultiplicative μ ∧ χ ≠ μ ∧
        IsChiAdditive χ φ ∧ φ ≠ 0 ∧ c ≠ 0 ∧
        F = c ^ 2 • μ - c ^ 2 • χ - c • φ ∧ G = χ ∧ H = c • μ - c • χ) ∨
      (∃ (χ μ φ : S → ℂ) (a b : ℂ),
        IsSemigroupMultiplicative χ ∧ IsSemigroupMultiplicative μ ∧ χ ≠ μ ∧
        IsChiAdditive χ φ ∧ φ ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ 1 + a * b ^ 2 = 0 ∧
        F = (-a) • μ + a • χ - (a * b) • φ ∧
        G = (1 / 2 : ℂ) • μ + (1 / 2 : ℂ) • χ - (b / 2) • φ ∧ H = φ) ∨
      (∃ (χ₁ χ₂ χ₃ : S → ℂ) (α lam ρ : ℂ),
        IsSemigroupMultiplicative χ₁ ∧ IsSemigroupMultiplicative χ₂ ∧
        IsSemigroupMultiplicative χ₃ ∧ χ₁ ≠ χ₂ ∧ χ₁ ≠ χ₃ ∧ χ₂ ≠ χ₃ ∧
        α ≠ 0 ∧ lam ≠ 0 ∧ ρ ≠ 0 ∧ 2 * α * lam ^ 2 * ρ * (2 - ρ) = 1 ∧
        F = (α * ρ) • χ₁ + (α * (2 - ρ)) • χ₂ - (2 * α) • χ₃ ∧
        G = (1 / 4 * ρ) • χ₁ + (1 / 4 * (2 - ρ)) • χ₂ + (1 / 2 : ℂ) • χ₃ ∧
        H = (1 / (2 * lam)) • χ₁ - (1 / (2 * lam)) • χ₂) :=
  Iff.rfl

/-- The complete five-family classification of solutions `(f, g, h)` of the ordinary
cosine–sine functional equation on a semigroup with `f` and `h` linearly independent. -/
@[expose] def IsOrdinaryCosineSineForm {S : Type*} [Mul S] (f g h : S → ℂ) : Prop :=
  IsOrdinaryCosineSineForm14 f g h ∨
  (∃ (δ : ℂ) (F₀ G₀ H₀ : S → ℂ),
    IsOrdinaryCosineSineForm14 F₀ G₀ H₀ ∧
    f = F₀ ∧ g = (-(1 / 2 * δ ^ 2)) • F₀ + G₀ + δ • H₀ ∧ h = (-δ) • F₀ + H₀)

/-- Definitional equality for `IsOrdinaryCosineSineForm`. -/
theorem isOrdinaryCosineSineForm_def {S : Type*} [Mul S] (f g h : S → ℂ) :
    IsOrdinaryCosineSineForm f g h =
      (IsOrdinaryCosineSineForm14 f g h ∨
      (∃ (δ : ℂ) (F₀ G₀ H₀ : S → ℂ),
        IsOrdinaryCosineSineForm14 F₀ G₀ H₀ ∧
        f = F₀ ∧ g = (-(1 / 2 * δ ^ 2)) • F₀ + G₀ + δ • H₀ ∧ h = (-δ) • F₀ + H₀)) :=
  rfl

/-- Characterization of `IsOrdinaryCosineSineForm`. -/
@[simp, grind =]
theorem isOrdinaryCosineSineForm_iff {S : Type*} [Mul S] (f g h : S → ℂ) :
    IsOrdinaryCosineSineForm f g h ↔
      IsOrdinaryCosineSineForm14 f g h ∨
      (∃ (δ : ℂ) (F₀ G₀ H₀ : S → ℂ),
        IsOrdinaryCosineSineForm14 F₀ G₀ H₀ ∧
        f = F₀ ∧ g = (-(1 / 2 * δ ^ 2)) • F₀ + G₀ + δ • H₀ ∧ h = (-δ) • F₀ + H₀) :=
  Iff.rfl

/-- Helper: every solution of `IsCosineSineAddition` with `![F, H]` linearly independent and
satisfying `IsProp32Form12 F G H` lies in `IsOrdinaryCosineSineForm14 F G H`. -/
private theorem isOrdinaryCosineSineForm14_of_isProp32Form12 {S : Type*} [Semigroup S]
    {F G H : S → ℂ} (heq : IsCosineSineAddition F G H) (hli : LinearIndependent ℂ ![F, H])
    (h12 : IsProp32Form12 F G H) :
    IsOrdinaryCosineSineForm14 F G H := by
  have hH_ne : H ≠ 0 := hli.ne_zero 1
  rcases h12 with ⟨β, μ, χ, φ, hμ, hχ, hφ, hG, hHφ, hχH⟩ | ⟨α, β, χ, hα, hχ, hFGχ, hHsine⟩
  · by_cases hβ : β = 0
    · left
      have hH_eq : H = φ := by
        have h1 := hHφ
        rw [hβ, zero_smul, sub_zero] at h1
        exact h1
      have hφ_ne : φ ≠ 0 := hH_eq ▸ hH_ne
      refine ⟨χ, φ, hχ, hφ, hφ_ne, ⟨hφ, fun x y ↦ ?_⟩, hG, hH_eq⟩
      rw [heq x y, hG, hH_eq]
    · right; left
      let c : ℂ := β⁻¹
      have hc_ne : c ≠ 0 := inv_ne_zero hβ
      have hcb : c * β = 1 := inv_mul_cancel₀ hβ
      have hH_eq : H = c • μ - c • χ := by
        ext x
        have hx := congrFun hχH x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
        calc
          H x = (c * β) * H x := by rw [hcb, one_mul]
          _ = c * (β * H x) := by ring
          _ = c * (μ x - χ x) := by linear_combination c * hx
          _ = c * μ x - c * χ x := by ring
      have hF_eq : F = c ^ 2 • μ - c ^ 2 • χ - c • φ := by
        ext x
        have hx1 := congrFun hHφ x
        have hx2 := congrFun hH_eq x
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 ⊢
        calc
          F x = (c * β) * F x := by rw [hcb, one_mul]
          _ = c * (β * F x) := by ring
          _ = c * (H x - φ x) := by linear_combination -c * hx1
          _ = c * ((c * μ x - c * χ x) - φ x) := by rw [hx2]
          _ = c ^ 2 * μ x - c ^ 2 * χ x - c * φ x := by ring
      have hχ_ne_μ : χ ≠ μ := by
        intro heq_χμ
        apply hH_ne
        ext x
        rw [hH_eq, heq_χμ]
        simp
      have hφ_ne : φ ≠ 0 := by
        intro hφ0
        have hFH : F = c • H := by
          ext x
          rw [hF_eq, hH_eq, hφ0]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          ring
        have hzero := eq_zero_of_linearIndependent_pair_apply hli fun x ↦ by
          have hx := congrFun hFH x
          simp only [Pi.smul_apply, smul_eq_mul] at hx
          change (1 : ℂ) * F x + (-c) * H x = 0
          linear_combination hx
        exact one_ne_zero hzero.1
      exact ⟨χ, μ, φ, c, hχ, hμ, hχ_ne_μ, hφ, hφ_ne, hc_ne, hF_eq, hG, hH_eq⟩
  · have hG_eq : G = χ + α • F := by
      ext x
      have hx := congrFun hFGχ x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
      linear_combination hx
    obtain ⟨ρ₀, χ₁, χ₂, hχ₁, hχ₂, hsum12, hdiff12⟩ :=
      hHsine.exists_isSemigroupMultiplicative hH_ne
    by_cases hχ12 : χ₁ = χ₂
    · subst hχ12
      right; right; left
      have hρ₀ : ρ₀ = 0 := by
        have hex : ∃ x₀ : S, H x₀ ≠ 0 := by
          by_contra! h0
          exact hH_ne (funext h0)
        obtain ⟨x₀, hx₀⟩ := hex
        have h1 := hdiff12 x₀
        rw [sub_self] at h1
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hx₀)).resolve_left two_ne_zero
      let a : ℂ := 1 / (2 * α)
      let b : ℂ := β / 2
      have ha_ne : a ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero hα)
      have hF_eq : F = (-a) • χ + a • χ₁ - (a * b) • H := by
        ext x
        have hx := hsum12 x
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
        have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα
        apply mul_left_cancel₀ h2α
        dsimp only [a, b]
        have h1 : (2 * α) * (1 / (2 * α)) = 1 := mul_one_div_cancel h2α
        calc
          (2 * α) * F x = -χ x + χ₁ x - 1 / 2 * β * H x := by linear_combination hx
          _ = -1 * χ x + 1 * χ₁ x - 1 * (β / 2) * H x := by ring
          _ = -((2 * α) * (1 / (2 * α))) * χ x + ((2 * α) * (1 / (2 * α))) * χ₁ x -
                ((2 * α) * (1 / (2 * α))) * (β / 2) * H x := by rw [h1]
          _ = (2 * α) * (-(1 / (2 * α)) * χ x + 1 / (2 * α) * χ₁ x -
                1 / (2 * α) * (β / 2) * H x) := by ring
      have hG_eq' : G = (1 / 2 : ℂ) • χ + (1 / 2 : ℂ) • χ₁ - (b / 2) • H := by
        ext x
        rw [hG_eq, hF_eq]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        dsimp only [a, b]
        field_simp [hα]
        ring
      have hH_add : IsChiAdditive χ₁ H := by
        refine ⟨hχ₁, fun x y ↦ ?_⟩
        have h1 := hHsine x y
        have hx := hsum12 x
        have hy := hsum12 y
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 hx hy
        calc
          H (x * y) = H x * (χ y + 2 * α * F y + 1 / 2 * β * H y) +
              (χ x + 2 * α * F x + 1 / 2 * β * H x) * H y := h1
          _ = H x * ((χ₁ y + χ₁ y) / 2) + ((χ₁ x + χ₁ x) / 2) * H y := by rw [hx, hy]
          _ = H x * χ₁ y + χ₁ x * H y := by ring
      have hab_rel : 1 + a * b ^ 2 = 0 := by
        have hex : ∃ x₀ : S, H x₀ ≠ 0 := by
          by_contra! h0
          exact hH_ne (funext h0)
        obtain ⟨x₀, hx₀⟩ := hex
        have hcs := heq x₀ x₀
        rw [hF_eq, hG_eq'] at hcs
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hcs
        rw [hH_add.apply_mul x₀ x₀, hχ x₀ x₀, hχ₁ x₀ x₀] at hcs
        have hmul : (1 + a * b ^ 2) * (H x₀ * H x₀) = 0 := by
          have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα
          have h1 : (2 * α) * (1 / (2 * α)) = 1 := mul_one_div_cancel h2α
          apply mul_left_cancel₀ h2α
          dsimp only [a, b] at hcs ⊢
          generalize hu : 1 / (2 * α) = u at h1 hcs ⊢
          have hcs' : (2 * α + ((2 * α) * u) * (β / 2) ^ 2) * (H x₀ * H x₀) = 0 := by
            linear_combination -(2 * α) * hcs
          rw [h1] at hcs'
          calc
            (2 * α) * ((1 + u * (β / 2) ^ 2) * (H x₀ * H x₀))
              = (2 * α + ((2 * α) * u) * (β / 2) ^ 2) * (H x₀ * H x₀) := by ring
            _ = (2 * α + 1 * (β / 2) ^ 2) * (H x₀ * H x₀) := by rw [h1]
            _ = 0 := hcs'
            _ = (2 * α) * 0 := by ring
        exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hx₀ hx₀)
      have hb_ne : b ≠ 0 := by
        intro hb0
        rw [hb0] at hab_rel
        norm_num at hab_rel
      have hχ1_ne_χ : χ₁ ≠ χ := by
        intro heq_1
        have hFH : F = (-a * b) • H := by
          ext x
          rw [hF_eq, heq_1]
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have hzero := eq_zero_of_linearIndependent_pair_apply hli fun x ↦ by
          have hx := congrFun hFH x
          simp only [Pi.smul_apply, smul_eq_mul] at hx
          change (1 : ℂ) * F x + (a * b) * H x = 0
          linear_combination hx
        exact one_ne_zero hzero.1
      exact ⟨χ₁, χ, H, a, b, hχ₁, hχ, hχ1_ne_χ, hH_add, hH_ne, ha_ne, hb_ne,
        hab_rel, hF_eq, hG_eq', rfl⟩
    · right; right; right
      have hρ₀_ne : ρ₀ ≠ 0 := by
        intro h0
        apply hχ12
        ext x
        have hx := hdiff12 x
        rw [h0, mul_zero, zero_mul] at hx
        exact sub_eq_zero.mp hx.symm
      let α' : ℂ := 1 / (4 * α)
      let lam : ℂ := ρ₀
      let ρ : ℂ := 1 - β / (2 * lam)
      have hα'_ne : α' ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) hα)
      have hlam_ne : lam ≠ 0 := hρ₀_ne
      have hH_eq : H = (1 / (2 * lam)) • χ₁ - (1 / (2 * lam)) • χ₂ := by
        ext x
        have hx := hdiff12 x
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have h2lam : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam_ne
        apply mul_left_cancel₀ h2lam
        have h1 : (2 * lam) * (1 / (2 * lam)) = 1 := mul_one_div_cancel h2lam
        calc
          (2 * lam) * H x = 2 * ρ₀ * H x := by dsimp only [lam]
          _ = χ₁ x - χ₂ x := hx
          _ = ((2 * lam) * (1 / (2 * lam))) * χ₁ x -
                ((2 * lam) * (1 / (2 * lam))) * χ₂ x := by rw [h1]; ring
          _ = (2 * lam) * (1 / (2 * lam) * χ₁ x - 1 / (2 * lam) * χ₂ x) := by ring
      have hF_eq : F = (α' * ρ) • χ₁ + (α' * (2 - ρ)) • χ₂ - (2 * α') • χ := by
        ext x
        have hx := hsum12 x
        rw [hH_eq] at hx
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
        have h4αlam : 4 * α * lam ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hα) hlam_ne
        have h4α : 4 * α ≠ 0 := mul_ne_zero (by norm_num) hα
        have h2lam : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam_ne
        have h1a : (4 * α) * (1 / (4 * α)) = 1 := mul_one_div_cancel h4α
        have h1l : (2 * lam) * (1 / (2 * lam)) = 1 := mul_one_div_cancel h2lam
        have h1b : (2 * lam) * (β / (2 * lam)) = β := mul_div_cancel₀ β h2lam
        apply mul_left_cancel₀ h4αlam
        dsimp only [α', ρ]
        have hfrom_hx : (4 * α * lam) * F x =
            (lam - 1 / 2 * β) * χ₁ x + (lam + 1 / 2 * β) * χ₂ x - 2 * lam * χ x := by
          have h2lam_hx := congrArg ((2 * lam) * ·) hx
          have hred : (2 * lam) * (χ x + 2 * α * F x +
              1 / 2 * β * (1 / (2 * lam) * χ₁ x - 1 / (2 * lam) * χ₂ x)) =
              2 * lam * χ x + (4 * α * lam) * F x + 1 / 2 * β * (χ₁ x - χ₂ x) := by
            calc
              _ = 2 * lam * χ x + (4 * α * lam) * F x +
                    1 / 2 * β * (((2 * lam) * (1 / (2 * lam))) * χ₁ x -
                    ((2 * lam) * (1 / (2 * lam))) * χ₂ x) := by ring
              _ = 2 * lam * χ x + (4 * α * lam) * F x +
                    1 / 2 * β * (1 * χ₁ x - 1 * χ₂ x) := by rw [h1l]
              _ = 2 * lam * χ x + (4 * α * lam) * F x + 1 / 2 * β * (χ₁ x - χ₂ x) := by ring
          rw [hred] at h2lam_hx
          linear_combination h2lam_hx
        rw [hfrom_hx]
        calc
          (lam - 1 / 2 * β) * χ₁ x + (lam + 1 / 2 * β) * χ₂ x - 2 * lam * χ x
            = 1 * (lam - 1 / 2 * ((2 * lam) * (β / (2 * lam)))) * χ₁ x +
                1 * (lam + 1 / 2 * ((2 * lam) * (β / (2 * lam)))) * χ₂ x -
                2 * 1 * lam * χ x := by rw [h1b]; ring
          _ = ((4 * α) * (1 / (4 * α))) * (lam - 1 / 2 * ((2 * lam) * (β / (2 * lam)))) * χ₁ x +
                ((4 * α) * (1 / (4 * α))) * (lam + 1 / 2 * ((2 * lam) * (β / (2 * lam)))) * χ₂ x -
                2 * ((4 * α) * (1 / (4 * α))) * lam * χ x := by rw [h1a]
          _ = (4 * α * lam) * (1 / (4 * α) * (1 - β / (2 * lam)) * χ₁ x +
                1 / (4 * α) * (2 - (1 - β / (2 * lam))) * χ₂ x -
                2 * (1 / (4 * α)) * χ x) := by ring
      have hG_eq' : G = (1 / 4 * ρ) • χ₁ + (1 / 4 * (2 - ρ)) • χ₂ + (1 / 2 : ℂ) • χ := by
        ext x
        rw [hG_eq, hF_eq]
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        dsimp only [α']
        field_simp [hα]
        ring
      have hχ1_ne_χ : χ₁ ≠ χ := by
        intro heq_1
        have hFH : F = (-2 * α' * lam * (2 - ρ)) • H := by
          ext x
          rw [hF_eq, hH_eq, heq_1]
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hlam_ne]
          ring
        have hzero := eq_zero_of_linearIndependent_pair_apply hli fun x ↦ by
          have hx := congrFun hFH x
          simp only [Pi.smul_apply, smul_eq_mul] at hx
          change (1 : ℂ) * F x + (2 * α' * lam * (2 - ρ)) * H x = 0
          linear_combination hx
        exact one_ne_zero hzero.1
      have hχ2_ne_χ : χ₂ ≠ χ := by
        intro heq_2
        have hFH : F = (2 * α' * lam * ρ) • H := by
          ext x
          rw [hF_eq, hH_eq, heq_2]
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hlam_ne]
          ring
        have hzero := eq_zero_of_linearIndependent_pair_apply hli fun x ↦ by
          have hx := congrFun hFH x
          simp only [Pi.smul_apply, smul_eq_mul] at hx
          change (1 : ℂ) * F x + (-2 * α' * lam * ρ) * H x = 0
          linear_combination hx
        exact one_ne_zero hzero.1
      have hparam : 2 * α' * lam ^ 2 * ρ * (2 - ρ) = 1 := by
        have hex : ∃ x₀ : S, χ₁ x₀ ≠ χ₂ x₀ := by
          by_contra! h0
          exact hχ12 (funext h0)
        obtain ⟨x₀, hx₀⟩ := hex
        have hcs := heq x₀ x₀
        rw [hF_eq, hG_eq', hH_eq] at hcs
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hcs
        rw [hχ₁ x₀ x₀, hχ₂ x₀ x₀, hχ x₀ x₀] at hcs
        have hmul : (2 * α' * lam ^ 2 * ρ * (2 - ρ) - 1) * (χ₁ x₀ - χ₂ x₀) ^ 2 = 0 := by
          have h2lam : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam_ne
          have h1l : (2 * lam) * (1 / (2 * lam)) = 1 := mul_one_div_cancel h2lam
          have hcs' := congrArg ((4 * lam ^ 2) * ·) hcs
          have hexp_lhs : (4 * lam ^ 2) * (((α' * ρ) * χ₁ x₀ + (α' * (2 - ρ)) * χ₂ x₀ -
              (2 * α') * χ x₀) * (1 / 4 * ρ * χ₁ x₀ + 1 / 4 * (2 - ρ) * χ₂ x₀ + 1 / 2 * χ x₀) +
              (1 / 4 * ρ * χ₁ x₀ + 1 / 4 * (2 - ρ) * χ₂ x₀ + 1 / 2 * χ x₀) *
              ((α' * ρ) * χ₁ x₀ + (α' * (2 - ρ)) * χ₂ x₀ - (2 * α') * χ x₀) +
              (1 / (2 * lam) * χ₁ x₀ - 1 / (2 * lam) * χ₂ x₀) *
              (1 / (2 * lam) * χ₁ x₀ - 1 / (2 * lam) * χ₂ x₀)) =
              (4 * lam ^ 2) * (((α' * ρ) * χ₁ x₀ + (α' * (2 - ρ)) * χ₂ x₀ -
              (2 * α') * χ x₀) * (1 / 4 * ρ * χ₁ x₀ + 1 / 4 * (2 - ρ) * χ₂ x₀ + 1 / 2 * χ x₀) +
              (1 / 4 * ρ * χ₁ x₀ + 1 / 4 * (2 - ρ) * χ₂ x₀ + 1 / 2 * χ x₀) *
              ((α' * ρ) * χ₁ x₀ + (α' * (2 - ρ)) * χ₂ x₀ - (2 * α') * χ x₀)) +
              (χ₁ x₀ - χ₂ x₀) ^ 2 := by
            calc
              _ = (4 * lam ^ 2) * (((α' * ρ) * χ₁ x₀ + (α' * (2 - ρ)) * χ₂ x₀ -
                    (2 * α') * χ x₀) *
                    (1 / 4 * ρ * χ₁ x₀ + 1 / 4 * (2 - ρ) * χ₂ x₀ + 1 / 2 * χ x₀) +
                    (1 / 4 * ρ * χ₁ x₀ + 1 / 4 * (2 - ρ) * χ₂ x₀ + 1 / 2 * χ x₀) *
                    ((α' * ρ) * χ₁ x₀ + (α' * (2 - ρ)) * χ₂ x₀ - (2 * α') * χ x₀)) +
                    (((2 * lam) * (1 / (2 * lam))) * χ₁ x₀ -
                    ((2 * lam) * (1 / (2 * lam))) * χ₂ x₀) ^ 2 := by ring
              _ = _ := by rw [h1l]; ring
          rw [hexp_lhs] at hcs'
          generalize hα'_v : α' = vα, hρ_v : ρ = vρ at hcs' ⊢
          linear_combination hcs'
        have hsub := (mul_eq_zero.mp hmul).resolve_right
          (pow_ne_zero 2 (sub_ne_zero.mpr hx₀))
        linear_combination hsub
      have hρ_ne : ρ ≠ 0 := by
        intro hρ0
        rw [hρ0] at hparam
        norm_num at hparam
      exact ⟨χ₁, χ₂, χ, α', lam, ρ, hχ₁, hχ₂, hχ, hχ12, hχ1_ne_χ, hχ2_ne_χ,
        hα'_ne, hlam_ne, hρ_ne, hparam, hF_eq, hG_eq', hH_eq⟩

/-- Complete classification of solutions `(f, g, h)` of the ordinary cosine–sine functional
equation on a semigroup `S` with `f` and `h` linearly independent. -/
theorem thm_ordinary_cosine_sine {S : Type*} [Semigroup S] {f g h : S → ℂ}
    (heq : IsCosineSineAddition f g h) (hli : LinearIndependent ℂ ![f, h]) :
    IsOrdinaryCosineSineForm f g h := by
  rcases prop_3_2 heq hli with h12 | ⟨δ, F₀, G₀, H₀, hf, hg, hh, h12⟩
  · exact Or.inl (isOrdinaryCosineSineForm14_of_isProp32Form12 heq hli h12)
  · right
    have heq₀ : IsCosineSineAddition F₀ G₀ H₀ := by
      intro x y
      have h1 := heq x y
      rw [hf, hg, hh] at h1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      linear_combination h1
    have hH₀_eq : H₀ = δ • f + h := by
      rw [hf]
      ext x
      have hx := congrFun hh x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
      linear_combination -hx
    have hli₀ : LinearIndependent ℂ ![F₀, H₀] := by
      rw [← hf, hH₀_eq]
      exact linearIndependent_pair_smul_add_right hli δ
    exact ⟨δ, F₀, G₀, H₀, isOrdinaryCosineSineForm14_of_isProp32Form12 heq₀ hli₀ h12,
      hf, hg, hh⟩

/-- Every triple `(f, g, h)` in `IsOrdinaryCosineSineForm` satisfies the ordinary cosine–sine
functional equation. -/
theorem isCosineSineAddition_of_isOrdinaryCosineSineForm {S : Type*} [Mul S]
    {f g h : S → ℂ} (hform : IsOrdinaryCosineSineForm f g h) :
    IsCosineSineAddition f g h := by
  have h14 : ∀ {F₀ G₀ H₀ : S → ℂ},
      IsOrdinaryCosineSineForm14 F₀ G₀ H₀ → IsCosineSineAddition F₀ G₀ H₀ := by
    rintro F₀ G₀ H₀ (⟨χ, φ, _, _, _, htype, hG, hH⟩ |
      ⟨χ, μ, φ, c, hχ, hμ, _, hφ, _, _, hF, hG, hH⟩ |
      ⟨χ, μ, φ, a, b, hχ, hμ, _, hφ, _, _, _, hab, hF, hG, hH⟩ |
      ⟨χ₁, χ₂, χ₃, α, lam, ρ, hχ₁, hχ₂, hχ₃, _, _, _, _, hlam, _, hparam, hF, hG, hH⟩)
    · intro x y
      rw [hG, hH]
      exact htype.2 x y
    · intro x y
      rw [hF, hG, hH]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hμ x y, hχ x y, hφ.apply_mul x y]
      ring
    · intro x y
      rw [hF, hG, hH]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hμ x y, hχ x y, hφ.apply_mul x y]
      linear_combination -hab * φ x * φ y
    · intro x y
      rw [hF, hG, hH]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hχ₁ x y, hχ₂ x y, hχ₃ x y]
      have h2lam : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam
      have h4lam2 : 4 * lam ^ 2 ≠ 0 := by
        convert pow_ne_zero 2 h2lam using 1; ring
      have h1l : (2 * lam) * (1 / (2 * lam)) = 1 := mul_one_div_cancel h2lam
      apply mul_left_cancel₀ h4lam2
      have hlhs : (4 * lam ^ 2) * (((α * ρ) * χ₁ x + (α * (2 - ρ)) * χ₂ x - (2 * α) * χ₃ x) *
          (1 / 4 * ρ * χ₁ y + 1 / 4 * (2 - ρ) * χ₂ y + 1 / 2 * χ₃ y) +
          (1 / 4 * ρ * χ₁ x + 1 / 4 * (2 - ρ) * χ₂ x + 1 / 2 * χ₃ x) *
          ((α * ρ) * χ₁ y + (α * (2 - ρ)) * χ₂ y - (2 * α) * χ₃ y) +
          (1 / (2 * lam) * χ₁ x - 1 / (2 * lam) * χ₂ x) *
          (1 / (2 * lam) * χ₁ y - 1 / (2 * lam) * χ₂ y)) =
          (4 * lam ^ 2) * (((α * ρ) * χ₁ x + (α * (2 - ρ)) * χ₂ x - (2 * α) * χ₃ x) *
          (1 / 4 * ρ * χ₁ y + 1 / 4 * (2 - ρ) * χ₂ y + 1 / 2 * χ₃ y) +
          (1 / 4 * ρ * χ₁ x + 1 / 4 * (2 - ρ) * χ₂ x + 1 / 2 * χ₃ x) *
          ((α * ρ) * χ₁ y + (α * (2 - ρ)) * χ₂ y - (2 * α) * χ₃ y)) +
          (χ₁ x - χ₂ x) * (χ₁ y - χ₂ y) := by
        calc
          _ = (4 * lam ^ 2) * (((α * ρ) * χ₁ x + (α * (2 - ρ)) * χ₂ x - (2 * α) * χ₃ x) *
                (1 / 4 * ρ * χ₁ y + 1 / 4 * (2 - ρ) * χ₂ y + 1 / 2 * χ₃ y) +
                (1 / 4 * ρ * χ₁ x + 1 / 4 * (2 - ρ) * χ₂ x + 1 / 2 * χ₃ x) *
                ((α * ρ) * χ₁ y + (α * (2 - ρ)) * χ₂ y - (2 * α) * χ₃ y)) +
                (((2 * lam) * (1 / (2 * lam))) * χ₁ x -
                ((2 * lam) * (1 / (2 * lam))) * χ₂ x) *
                (((2 * lam) * (1 / (2 * lam))) * χ₁ y -
                ((2 * lam) * (1 / (2 * lam))) * χ₂ y) := by ring
          _ = _ := by rw [h1l]; ring
      rw [hlhs]
      linear_combination (χ₁ x - χ₂ x) * (χ₁ y - χ₂ y) * hparam
  rcases hform with hf14 | ⟨δ, F₀, G₀, H₀, hf14, hf, hg, hh⟩
  · exact h14 hf14
  · intro x y
    rw [hf, hg, hh]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h14 hf14 x y]
    ring

end OrdinaryCosineSine

section ProportionalGCorollary

/-- Rank-one factorization of `f (x * y)` when `(f, g, h)` solves the ordinary cosine–sine
functional equation with `g = (β ^ 2 / 2) • f + β • h`. -/
theorem cosineSine_mul_eq_of_g_eq_quadratic {S : Type*} [Mul S] {f g h : S → ℂ} {β : ℂ}
    (heq : IsCosineSineAddition f g h) (hg : g = (β ^ 2 / 2) • f + β • h) (x y : S) :
    f (x * y) = (β * f x + h x) * (β * f y + h y) := by
  have h1 := heq x y
  rw [hg] at h1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
  linear_combination h1

/-- If `(ψ, χ, φ)` is a cosine–sine-type triple (`χ` multiplicative, `φ` `χ`-additive, and
`ψ (x * y) = ψ x * χ y + χ x * ψ y + φ x * φ y`) with `![ψ, φ]` linearly independent and
`χ = (β ^ 2 / 2) • ψ + β • φ`, then `χ = 0`, `β = 0`, and `ψ (x * y) = φ x * φ y`. -/
theorem prop_3_6_ajelq2 {S : Type*} [Semigroup S] {ψ χ φ : S → ℂ} {β : ℂ}
    (hχ : IsSemigroupMultiplicative χ) (hφ : IsChiAdditive χ φ)
    (htype : IsCosineSineType χ φ ψ) (hli : LinearIndependent ℂ ![ψ, φ])
    (hχ_quad : χ = (β ^ 2 / 2) • ψ + β • φ) :
    χ = 0 ∧ β = 0 ∧ ∀ x y : S, ψ (x * y) = φ x * φ y := by
  have heq₀ : IsCosineSineAddition ψ χ φ := htype.2
  let l : S → ℂ := β • ψ + φ
  have hψ_fac : ∀ x y : S, ψ (x * y) = l x * l y :=
    cosineSine_mul_eq_of_g_eq_quadratic heq₀ hχ_quad
  have hχ_eq : χ = (β / 2) • (l + φ) := by
    ext x
    have hx := congrFun hχ_quad x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, l] at hx ⊢
    linear_combination hx
  have hφ_mul : ∀ x y : S,
      φ (x * y) = (β / 2) * (φ x * l y + l x * φ y) + β * φ x * φ y := by
    intro x y
    rw [hφ.apply_mul x y, hχ_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hβ0 : β = 0 := by
    by_contra hβ
    have hvan : ∀ x : S, β * ψ x + 2 * φ x = 0 := by
      intro x
      have hy := eq_zero_of_linearIndependent_pair_apply hli
        (a := β * (β * ψ x + 2 * φ x))
        (b := 2 * (β * ψ x + 2 * φ x) + 2 * φ x) fun y ↦ by
          have h1 := hχ x y
          rw [hχ_eq] at h1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
          have hsum_xy : l (x * y) + φ (x * y) = β * l x * l y + 2 * φ (x * y) := by
            simp only [Pi.add_apply, l, Pi.smul_apply, smul_eq_mul, hψ_fac x y]
            ring
          rw [hsum_xy, hφ_mul x y] at h1
          have hmul : (β ^ 2 / 4) * ((l x + φ x) * (l y + φ y) + 2 * φ x * φ y) = 0 := by
            linear_combination h1
          have hrel : (l x + φ x) * (l y + φ y) + 2 * φ x * φ y = 0 :=
            (mul_eq_zero.mp hmul).resolve_left
              (div_ne_zero (pow_ne_zero 2 hβ) (by norm_num))
          dsimp only [l] at hrel
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hrel
          linear_combination hrel
      exact (mul_eq_zero.mp hy.1).resolve_left hβ
    have hzero := eq_zero_of_linearIndependent_pair_apply hli
      (a := β) (b := (2 : ℂ)) fun x ↦ by
        have hx := hvan x
        linear_combination hx
    exact two_ne_zero hzero.2
  have hχ0 : χ = 0 := by
    rw [hχ_eq, hβ0, zero_div, zero_smul]
  refine ⟨hχ0, hβ0, fun x y ↦ ?_⟩
  rw [hψ_fac x y]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, l, hβ0, zero_mul, zero_add]

end ProportionalGCorollary

end Papers.arxiv_2312_05285
