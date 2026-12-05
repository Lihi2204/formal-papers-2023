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
public import Papers.arxiv_2312_05285.CosineSine
public import Papers.arxiv_2312_05285.PreliminaryLemmas

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Solutions of the Generalized Cosine–Sine Functional Equation with Independent Even Parts

Formalizes Section 4, Theorem 4.3 (`\label{thm3}`, lines 466–564) of Omar Ajebbar and Elhoucien
Elqorachi, *A generalization of the Cosine-Sine functional equation on a semigroup*,
`arXiv:2312.05285v1`, under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Main declarations

- `Papers.arxiv_2312_05285.IsThm43FormAD`, `Papers.arxiv_2312_05285.isThm43FormAD_def`,
  `Papers.arxiv_2312_05285.isThm43FormAD_iff`:
  the four `σ`-even base solution families `(A)–(D)` of Theorem 4.3.
- `Papers.arxiv_2312_05285.IsThm43Form`, `Papers.arxiv_2312_05285.isThm43Form_def`,
  `Papers.arxiv_2312_05285.isThm43Form_iff`:
  the complete seven-family classification `(A)–(G)` of Theorem 4.3.
- `Papers.arxiv_2312_05285.thm_4_3`:
  complete bidirectional classification of solutions `(f, g, h)` to
  $f(x\sigma(y)) = f(x)g(y) + g(x)f(y) + h(x)h(y)$ on a semigroup `S` with involutive
  automorphism `σ` such that `![evenPart σ f, evenPart σ h]` is linearly independent over `ℂ`.
- `Papers.arxiv_2312_05285.thm_4_3_monoid_witness`,
  `Papers.arxiv_2312_05285.thm_4_3_semigroup_witness`:
  non-degenerate witnesses on `Multiplicative (ℕ × ℕ)` and `Multiplicative (ℕ+ × ℕ+)` with the
  coordinate-swap involution.

## Source correspondence

- `A_generalization_of_cosine-sine.tex` (`arXiv:2312.05285v1`):
  - Section 4, `\label{thm3}` (lines 466–564): `IsThm43FormAD`, `IsThm43Form`, `thm_4_3`.

## Formalization Notes

- In `arXiv:2312.05285v1`, Section 4, Theorem 4.3:
  1. Family `(C)` (lines 479–482) omits the parameter conditions `a, b ∈ ℂ \ {0}` with
     `1 + a * b ^ 2 = 0` used in line 522; restored in `IsThm43FormAD`.
  2. Lines 467 and 524 refer to a category `(H)`, whereas Subcase B(3) and Subcase B(5-3) both
     merge into category `(G)` via `c = a * b` (line 551).
  3. Line 467 imposes `Φ₀^* = Φ₀` and `Ψ₀^* = Ψ₀` in `(F)`, which excludes Case C solutions
     (lines 552–562) where `Φ₀^o = β f^o + h^o ≠ 0` and `k = 0`; `IsThm43Form` omits the
     spurious `σ`-evenness assumption on `Ψ₀, Φ₀` in `(F)`.
-/

public section

namespace Papers.arxiv_2312_05285

open Function

section Definitions

/-- The four `σ`-even base solution families `(A)–(D)` of Theorem 4.3. -/
@[expose] def IsThm43FormAD {S : Type*} [Mul S] (σ : S → S) (f g h : S → ℂ) : Prop :=
  (∃ (ψ χ φ : S → ℂ),
    IsSemigroupMultiplicative χ ∧ starMap σ χ = χ ∧
    IsChiAdditive χ φ ∧ φ ≠ 0 ∧ starMap σ φ = φ ∧
    IsCosineSineType χ φ ψ ∧ starMap σ ψ = ψ ∧ f = ψ ∧ g = χ ∧ h = φ) ∨
  (∃ (χ μ φ : S → ℂ) (c : ℂ),
    IsSemigroupMultiplicative χ ∧ IsSemigroupMultiplicative μ ∧ χ ≠ μ ∧
    starMap σ χ = χ ∧ starMap σ μ = μ ∧
    IsChiAdditive χ φ ∧ φ ≠ 0 ∧ starMap σ φ = φ ∧ c ≠ 0 ∧
    f = c ^ 2 • μ - c ^ 2 • χ - c • φ ∧ g = χ ∧ h = c • μ - c • χ) ∨
  (∃ (χ μ φ : S → ℂ) (a b : ℂ),
    IsSemigroupMultiplicative χ ∧ IsSemigroupMultiplicative μ ∧ χ ≠ μ ∧
    starMap σ χ = χ ∧ starMap σ μ = μ ∧
    IsChiAdditive χ φ ∧ φ ≠ 0 ∧ starMap σ φ = φ ∧ a ≠ 0 ∧ b ≠ 0 ∧ 1 + a * b ^ 2 = 0 ∧
    f = (-a) • μ + a • χ - (a * b) • φ ∧
    g = (1 / 2 : ℂ) • μ + (1 / 2 : ℂ) • χ - (b / 2) • φ ∧ h = φ) ∨
  (∃ (χ₁ χ₂ χ₃ : S → ℂ) (α lam ρ : ℂ),
    IsSemigroupMultiplicative χ₁ ∧ IsSemigroupMultiplicative χ₂ ∧
    IsSemigroupMultiplicative χ₃ ∧ χ₁ ≠ χ₂ ∧ χ₁ ≠ χ₃ ∧ χ₂ ≠ χ₃ ∧
    starMap σ χ₁ = χ₁ ∧ starMap σ χ₂ = χ₂ ∧ starMap σ χ₃ = χ₃ ∧
    α ≠ 0 ∧ lam ≠ 0 ∧ ρ ≠ 0 ∧ 2 * α * lam ^ 2 * ρ * (2 - ρ) = 1 ∧
    f = (α * ρ) • χ₁ + (α * (2 - ρ)) • χ₂ - (2 * α) • χ₃ ∧
    g = (1 / 4 * ρ) • χ₁ + (1 / 4 * (2 - ρ)) • χ₂ + (1 / 2 : ℂ) • χ₃ ∧
    h = (1 / (2 * lam)) • χ₁ - (1 / (2 * lam)) • χ₂)

/-- Definitional equality for `IsThm43FormAD`. -/
theorem isThm43FormAD_def {S : Type*} [Mul S] (σ : S → S) (f g h : S → ℂ) :
    IsThm43FormAD σ f g h =
      ((∃ (ψ χ φ : S → ℂ),
        IsSemigroupMultiplicative χ ∧ starMap σ χ = χ ∧
        IsChiAdditive χ φ ∧ φ ≠ 0 ∧ starMap σ φ = φ ∧
        IsCosineSineType χ φ ψ ∧ starMap σ ψ = ψ ∧ f = ψ ∧ g = χ ∧ h = φ) ∨
      (∃ (χ μ φ : S → ℂ) (c : ℂ),
        IsSemigroupMultiplicative χ ∧ IsSemigroupMultiplicative μ ∧ χ ≠ μ ∧
        starMap σ χ = χ ∧ starMap σ μ = μ ∧
        IsChiAdditive χ φ ∧ φ ≠ 0 ∧ starMap σ φ = φ ∧ c ≠ 0 ∧
        f = c ^ 2 • μ - c ^ 2 • χ - c • φ ∧ g = χ ∧ h = c • μ - c • χ) ∨
      (∃ (χ μ φ : S → ℂ) (a b : ℂ),
        IsSemigroupMultiplicative χ ∧ IsSemigroupMultiplicative μ ∧ χ ≠ μ ∧
        starMap σ χ = χ ∧ starMap σ μ = μ ∧
        IsChiAdditive χ φ ∧ φ ≠ 0 ∧ starMap σ φ = φ ∧ a ≠ 0 ∧ b ≠ 0 ∧ 1 + a * b ^ 2 = 0 ∧
        f = (-a) • μ + a • χ - (a * b) • φ ∧
        g = (1 / 2 : ℂ) • μ + (1 / 2 : ℂ) • χ - (b / 2) • φ ∧ h = φ) ∨
      (∃ (χ₁ χ₂ χ₃ : S → ℂ) (α lam ρ : ℂ),
        IsSemigroupMultiplicative χ₁ ∧ IsSemigroupMultiplicative χ₂ ∧
        IsSemigroupMultiplicative χ₃ ∧ χ₁ ≠ χ₂ ∧ χ₁ ≠ χ₃ ∧ χ₂ ≠ χ₃ ∧
        starMap σ χ₁ = χ₁ ∧ starMap σ χ₂ = χ₂ ∧ starMap σ χ₃ = χ₃ ∧
        α ≠ 0 ∧ lam ≠ 0 ∧ ρ ≠ 0 ∧ 2 * α * lam ^ 2 * ρ * (2 - ρ) = 1 ∧
        f = (α * ρ) • χ₁ + (α * (2 - ρ)) • χ₂ - (2 * α) • χ₃ ∧
        g = (1 / 4 * ρ) • χ₁ + (1 / 4 * (2 - ρ)) • χ₂ + (1 / 2 : ℂ) • χ₃ ∧
        h = (1 / (2 * lam)) • χ₁ - (1 / (2 * lam)) • χ₂)) :=
  rfl

/-- Characterization of `IsThm43FormAD`. -/
@[simp, grind =]
theorem isThm43FormAD_iff {S : Type*} [Mul S] (σ : S → S) (f g h : S → ℂ) :
    IsThm43FormAD σ f g h ↔
      (∃ (ψ χ φ : S → ℂ),
        IsSemigroupMultiplicative χ ∧ starMap σ χ = χ ∧
        IsChiAdditive χ φ ∧ φ ≠ 0 ∧ starMap σ φ = φ ∧
        IsCosineSineType χ φ ψ ∧ starMap σ ψ = ψ ∧ f = ψ ∧ g = χ ∧ h = φ) ∨
      (∃ (χ μ φ : S → ℂ) (c : ℂ),
        IsSemigroupMultiplicative χ ∧ IsSemigroupMultiplicative μ ∧ χ ≠ μ ∧
        starMap σ χ = χ ∧ starMap σ μ = μ ∧
        IsChiAdditive χ φ ∧ φ ≠ 0 ∧ starMap σ φ = φ ∧ c ≠ 0 ∧
        f = c ^ 2 • μ - c ^ 2 • χ - c • φ ∧ g = χ ∧ h = c • μ - c • χ) ∨
      (∃ (χ μ φ : S → ℂ) (a b : ℂ),
        IsSemigroupMultiplicative χ ∧ IsSemigroupMultiplicative μ ∧ χ ≠ μ ∧
        starMap σ χ = χ ∧ starMap σ μ = μ ∧
        IsChiAdditive χ φ ∧ φ ≠ 0 ∧ starMap σ φ = φ ∧ a ≠ 0 ∧ b ≠ 0 ∧ 1 + a * b ^ 2 = 0 ∧
        f = (-a) • μ + a • χ - (a * b) • φ ∧
        g = (1 / 2 : ℂ) • μ + (1 / 2 : ℂ) • χ - (b / 2) • φ ∧ h = φ) ∨
      (∃ (χ₁ χ₂ χ₃ : S → ℂ) (α lam ρ : ℂ),
        IsSemigroupMultiplicative χ₁ ∧ IsSemigroupMultiplicative χ₂ ∧
        IsSemigroupMultiplicative χ₃ ∧ χ₁ ≠ χ₂ ∧ χ₁ ≠ χ₃ ∧ χ₂ ≠ χ₃ ∧
        starMap σ χ₁ = χ₁ ∧ starMap σ χ₂ = χ₂ ∧ starMap σ χ₃ = χ₃ ∧
        α ≠ 0 ∧ lam ≠ 0 ∧ ρ ≠ 0 ∧ 2 * α * lam ^ 2 * ρ * (2 - ρ) = 1 ∧
        f = (α * ρ) • χ₁ + (α * (2 - ρ)) • χ₂ - (2 * α) • χ₃ ∧
        g = (1 / 4 * ρ) • χ₁ + (1 / 4 * (2 - ρ)) • χ₂ + (1 / 2 : ℂ) • χ₃ ∧
        h = (1 / (2 * lam)) • χ₁ - (1 / (2 * lam)) • χ₂) :=
  Iff.rfl

/-- The complete seven-family classification `(A)–(G)` of Theorem 4.3 for
solutions `(f, g, h)` of the generalized cosine–sine functional equation with `![f^e, h^e]`
linearly independent. -/
@[expose] def IsThm43Form {S : Type*} [Mul S] (σ : S → S) (f g h : S → ℂ) : Prop :=
  IsThm43FormAD σ f g h ∨
  (∃ (δ : ℂ) (f₀ g₀ h₀ : S → ℂ),
    IsThm43FormAD σ f₀ g₀ h₀ ∧
    f = f₀ ∧ g = (-(δ ^ 2 / 2)) • f₀ + g₀ + δ • h₀ ∧ h = (-δ) • f₀ + h₀) ∨
  (∃ (Ψ₀ Φ₀ k : S → ℂ) (beta : ℂ),
    IsChiAdditive (0 : S → ℂ) Φ₀ ∧ Φ₀ ≠ 0 ∧
    IsTwistedCosineSine (0 : S → ℂ) σ Φ₀ Ψ₀ ∧
    LinearIndependent ℂ ![evenPart σ Ψ₀, evenPart σ Φ₀] ∧
    IsInvolutionOdd σ k ∧ IsChiAdditive (0 : S → ℂ) k ∧
    f = Ψ₀ + k ∧ g = (-(beta ^ 2 / 2)) • Ψ₀ + beta • Φ₀ - (beta ^ 2 / 2) • k ∧
    h = (-beta) • Ψ₀ + Φ₀ - beta • k) ∨
  (∃ (μ Φ₀ k : S → ℂ) (c beta : ℂ),
    IsSemigroupMultiplicative μ ∧ μ ≠ 0 ∧ starMap σ μ = μ ∧
    IsChiAdditive (0 : S → ℂ) Φ₀ ∧ Φ₀ ≠ 0 ∧ starMap σ Φ₀ = Φ₀ ∧
    IsInvolutionOdd σ k ∧ IsChiAdditive (0 : S → ℂ) k ∧ c ≠ 0 ∧
    f = (c ^ 2) • μ - c • Φ₀ + k ∧
    g = ((c * beta * (2 - c * beta)) / 2) • μ + ((c * beta ^ 2) / 2) • Φ₀ - (beta ^ 2 / 2) • k ∧
    h = (c * (1 - c * beta)) • μ + (c * beta) • Φ₀ - beta • k)

/-- Definitional equality for `IsThm43Form`. -/
theorem isThm43Form_def {S : Type*} [Mul S] (σ : S → S) (f g h : S → ℂ) :
    IsThm43Form σ f g h =
      (IsThm43FormAD σ f g h ∨
      (∃ (δ : ℂ) (f₀ g₀ h₀ : S → ℂ),
        IsThm43FormAD σ f₀ g₀ h₀ ∧
        f = f₀ ∧ g = (-(δ ^ 2 / 2)) • f₀ + g₀ + δ • h₀ ∧ h = (-δ) • f₀ + h₀) ∨
      (∃ (Ψ₀ Φ₀ k : S → ℂ) (beta : ℂ),
        IsChiAdditive (0 : S → ℂ) Φ₀ ∧ Φ₀ ≠ 0 ∧
        IsTwistedCosineSine (0 : S → ℂ) σ Φ₀ Ψ₀ ∧
        LinearIndependent ℂ ![evenPart σ Ψ₀, evenPart σ Φ₀] ∧
        IsInvolutionOdd σ k ∧ IsChiAdditive (0 : S → ℂ) k ∧
        f = Ψ₀ + k ∧ g = (-(beta ^ 2 / 2)) • Ψ₀ + beta • Φ₀ - (beta ^ 2 / 2) • k ∧
        h = (-beta) • Ψ₀ + Φ₀ - beta • k) ∨
      (∃ (μ Φ₀ k : S → ℂ) (c beta : ℂ),
        IsSemigroupMultiplicative μ ∧ μ ≠ 0 ∧ starMap σ μ = μ ∧
        IsChiAdditive (0 : S → ℂ) Φ₀ ∧ Φ₀ ≠ 0 ∧ starMap σ Φ₀ = Φ₀ ∧
        IsInvolutionOdd σ k ∧ IsChiAdditive (0 : S → ℂ) k ∧ c ≠ 0 ∧
        f = (c ^ 2) • μ - c • Φ₀ + k ∧
        g = ((c * beta * (2 - c * beta)) / 2) • μ + ((c * beta ^ 2) / 2) • Φ₀ -
          (beta ^ 2 / 2) • k ∧
        h = (c * (1 - c * beta)) • μ + (c * beta) • Φ₀ - beta • k)) :=
  rfl

/-- Characterization of `IsThm43Form`. -/
@[simp, grind =]
theorem isThm43Form_iff {S : Type*} [Mul S] (σ : S → S) (f g h : S → ℂ) :
    IsThm43Form σ f g h ↔
      IsThm43FormAD σ f g h ∨
      (∃ (δ : ℂ) (f₀ g₀ h₀ : S → ℂ),
        IsThm43FormAD σ f₀ g₀ h₀ ∧
        f = f₀ ∧ g = (-(δ ^ 2 / 2)) • f₀ + g₀ + δ • h₀ ∧ h = (-δ) • f₀ + h₀) ∨
      (∃ (Ψ₀ Φ₀ k : S → ℂ) (beta : ℂ),
        IsChiAdditive (0 : S → ℂ) Φ₀ ∧ Φ₀ ≠ 0 ∧
        IsTwistedCosineSine (0 : S → ℂ) σ Φ₀ Ψ₀ ∧
        LinearIndependent ℂ ![evenPart σ Ψ₀, evenPart σ Φ₀] ∧
        IsInvolutionOdd σ k ∧ IsChiAdditive (0 : S → ℂ) k ∧
        f = Ψ₀ + k ∧ g = (-(beta ^ 2 / 2)) • Ψ₀ + beta • Φ₀ - (beta ^ 2 / 2) • k ∧
        h = (-beta) • Ψ₀ + Φ₀ - beta • k) ∨
      (∃ (μ Φ₀ k : S → ℂ) (c beta : ℂ),
        IsSemigroupMultiplicative μ ∧ μ ≠ 0 ∧ starMap σ μ = μ ∧
        IsChiAdditive (0 : S → ℂ) Φ₀ ∧ Φ₀ ≠ 0 ∧ starMap σ Φ₀ = Φ₀ ∧
        IsInvolutionOdd σ k ∧ IsChiAdditive (0 : S → ℂ) k ∧ c ≠ 0 ∧
        f = (c ^ 2) • μ - c • Φ₀ + k ∧
        g = ((c * beta * (2 - c * beta)) / 2) • μ + ((c * beta ^ 2) / 2) • Φ₀ -
          (beta ^ 2 / 2) • k ∧
        h = (c * (1 - c * beta)) • μ + (c * beta) • Φ₀ - beta • k) :=
  Iff.rfl

end Definitions

section Helpers

private lemma starMap_add {S : Type*} (σ : S → S) (u v : S → ℂ) :
    starMap σ (u + v) = starMap σ u + starMap σ v := rfl

private lemma starMap_sub {S : Type*} (σ : S → S) (u v : S → ℂ) :
    starMap σ (u - v) = starMap σ u - starMap σ v := rfl

private lemma starMap_smul {S : Type*} (σ : S → S) (c : ℂ) (u : S → ℂ) :
    starMap σ (c • u) = c • starMap σ u := rfl

private lemma evenPart_of_starMap {S : Type*} {σ : S → S} {u : S → ℂ} (hu : starMap σ u = u) :
    evenPart σ u = u :=
  (evenPart_eq_self_iff σ u).mpr (fun x ↦ congrFun hu x)

private lemma evenPart_neg {S : Type*} (σ : S → S) (u : S → ℂ) :
    evenPart σ (-u) = -evenPart σ u := by
  ext x; simp only [evenPart_apply, Pi.neg_apply]; ring

private lemma isInvolutionEven_of_shear {S : Type*} {σ : S → S} {f g h F₀ G₀ H₀ : S → ℂ}
    {δ : ℂ} (hf : IsInvolutionEven σ f) (hg : IsInvolutionEven σ g) (hh : IsInvolutionEven σ h)
    (hfe : f = F₀) (hge : g = (-(1 / 2 * δ ^ 2)) • F₀ + G₀ + δ • H₀)
    (hhe : h = (-δ) • F₀ + H₀) :
    IsInvolutionEven σ F₀ ∧ IsInvolutionEven σ G₀ ∧ IsInvolutionEven σ H₀ := by
  have hF₀ : IsInvolutionEven σ F₀ := by rwa [← hfe]
  have hH₀ : IsInvolutionEven σ H₀ := fun x ↦ by
    have hx1 := congrFun hhe x; have hx2 := congrFun hhe (σ x)
    rw [← hfe] at hx1 hx2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2
    linear_combination hh x + δ * hf x + hx1 - hx2
  have hG₀ : IsInvolutionEven σ G₀ := fun x ↦ by
    have hx1 := congrFun hge x; have hx2 := congrFun hge (σ x)
    rw [← hfe] at hx1 hx2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2
    linear_combination hg x + (1 / 2 * δ ^ 2) * hf x - δ * hH₀ x + hx1 - hx2
  exact ⟨hF₀, hG₀, hH₀⟩

private lemma linearIndependent_pair_of_ne {S : Type*} [Semigroup S]
    {χ₁ χ₂ : S → ℂ} (h₁ : IsSemigroupMultiplicative χ₁) (h₂ : IsSemigroupMultiplicative χ₂)
    (hne : χ₁ ≠ χ₂) (h₁_ne : χ₁ ≠ 0) (h₂_ne : χ₂ ≠ 0) :
    LinearIndependent ℂ ![χ₁, χ₂] :=
  linearIndependent_isSemigroupMultiplicative
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [hne.symm])
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)

private lemma linearIndependent_triple_of_ne {S : Type*} [Semigroup S]
    {χ₁ χ₂ χ₃ : S → ℂ} (h₁ : IsSemigroupMultiplicative χ₁)
    (h₂ : IsSemigroupMultiplicative χ₂) (h₃ : IsSemigroupMultiplicative χ₃)
    (h12 : χ₁ ≠ χ₂) (h13 : χ₁ ≠ χ₃) (h23 : χ₂ ≠ χ₃)
    (h₁_ne : χ₁ ≠ 0) (h₂_ne : χ₂ ≠ 0) (h₃_ne : χ₃ ≠ 0) :
    LinearIndependent ℂ ![χ₁, χ₂, χ₃] :=
  linearIndependent_isSemigroupMultiplicative
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij h12
      · exact absurd hij h13
      · exact absurd hij.symm h12
      · rfl
      · exact absurd hij h23
      · exact absurd hij.symm h13
      · exact absurd hij.symm h23
      · rfl)
    (fun i ↦ by fin_cases i <;> assumption) (fun i ↦ by fin_cases i <;> assumption)

private lemma eq_zero_of_chiAdditive_smul_eq {S : Type*} [Semigroup S]
    {χ φ μ : S → ℂ} (hφ : IsChiAdditive χ φ) (hφ_ne : φ ≠ 0)
    (hμ : IsSemigroupMultiplicative μ) (hχ : IsSemigroupMultiplicative χ)
    (c a b : ℂ) (heq : ∀ x : S, c * φ x = a * μ x + b * χ x) :
    c = 0 := by
  have hscaled0 : (c • φ) = 0 := by
    refine prop_3_1 (hφ.smul c) (Finset.univ : Finset (Fin 2)) ![a, b] ![μ, χ]
      (fun i _ ↦ by fin_cases i <;> assumption) fun x ↦ ?_
    rw [Fin.sum_univ_two]
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using heq x
  by_contra hc
  apply hφ_ne; ext x
  have hx := congrFun hscaled0 x
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
  exact (mul_eq_zero.mp hx).resolve_left hc

end Helpers

section ForwardHelpers

private lemma isThm43FormAD_of_isOrdinaryCosineSineForm14_of_even {S : Type*} [Mul S]
    (σ : S → S) {F₀ G₀ H₀ : S → ℂ}
    (hF₀ : IsInvolutionEven σ F₀) (hG₀ : IsInvolutionEven σ G₀) (hH₀ : IsInvolutionEven σ H₀)
    (h14 : IsOrdinaryCosineSineForm14 F₀ G₀ H₀) :
    IsThm43FormAD σ F₀ G₀ H₀ := by
  rcases h14 with ⟨χ, φ, hχ, hφ, hφ_ne, htype, hG, hH⟩ |
    ⟨χ, μ, φ, c, hχ, hμ, hχμ, hφ, hφ_ne, hc_ne, hF, hG, hH⟩ |
    ⟨χ, μ, φ, a, b, hχ, hμ, hχμ, hφ, hφ_ne, ha_ne, hb_ne, hab, hF, hG, hH⟩ |
    ⟨χ₁, χ₂, χ₃, α, lam, ρ, hχ₁, hχ₂, hχ₃, h12, h13, h23,
      hα_ne, hlam_ne, hρ_ne, hparam, hF, hG, hH⟩
  · exact Or.inl ⟨F₀, χ, φ, hχ, funext fun x ↦ by rw [← hG]; exact hG₀ x,
      hφ, hφ_ne, funext fun x ↦ by rw [← hH]; exact hH₀ x, htype, funext hF₀, rfl, hG, hH⟩
  · right; left
    have hχ_s : starMap σ χ = χ := funext fun x ↦ by rw [← hG]; exact hG₀ x
    have hμ_s : starMap σ μ = μ := funext fun x ↦ by
      have hx := hH₀ x; rw [hH] at hx
      have hχx : χ (σ x) = χ x := congrFun hχ_s x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, starMap_apply] at hx ⊢
      have hm : c * (μ (σ x) - μ x) = 0 := by linear_combination hx + c * hχx
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hc_ne)
    have hφ_s : starMap σ φ = φ := funext fun x ↦ by
      have hx := hF₀ x; rw [hF] at hx
      have hμx : μ (σ x) = μ x := congrFun hμ_s x
      have hχx : χ (σ x) = χ x := congrFun hχ_s x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, starMap_apply] at hx ⊢
      have hm : c * (φ (σ x) - φ x) = 0 := by
        linear_combination -hx + c ^ 2 * hμx - c ^ 2 * hχx
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hc_ne)
    exact ⟨χ, μ, φ, c, hχ, hμ, hχμ, hχ_s, hμ_s, hφ, hφ_ne, hφ_s, hc_ne, hF, hG, hH⟩
  · right; right; left
    have hφ_s : starMap σ φ = φ := funext fun x ↦ by rw [← hH]; exact hH₀ x
    have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha_ne
    have hμ_s : starMap σ μ = μ := funext fun x ↦ by
      have hFx := hF₀ x; have hGx := hG₀ x; rw [hF] at hFx; rw [hG] at hGx
      have hφx : φ (σ x) = φ x := congrFun hφ_s x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, starMap_apply] at hFx hGx ⊢
      have hm : (2 * a) * (μ (σ x) - μ x) = 0 := by
        linear_combination 2 * a * hGx - hFx
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left h2a)
    have hχ_s : starMap σ χ = χ := funext fun x ↦ by
      have hFx := hF₀ x; have hGx := hG₀ x; rw [hF] at hFx; rw [hG] at hGx
      have hφx : φ (σ x) = φ x := congrFun hφ_s x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, starMap_apply] at hFx hGx ⊢
      have hm : (2 * a) * (χ (σ x) - χ x) = 0 := by
        linear_combination 2 * a * hGx + hFx + 2 * a * b * hφx
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left h2a)
    exact ⟨χ, μ, φ, a, b, hχ, hμ, hχμ, hχ_s, hμ_s, hφ, hφ_ne, hφ_s, ha_ne, hb_ne, hab, hF, hG, hH⟩
  · right; right; right
    have hχ₃_s : starMap σ χ₃ = χ₃ := funext fun x ↦ by
      have hFx := hF₀ x; have hGx := hG₀ x; rw [hF] at hFx; rw [hG] at hGx
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, starMap_apply] at hFx hGx ⊢
      have hm : (4 * α) * (χ₃ (σ x) - χ₃ x) = 0 := by linear_combination 4 * α * hGx - hFx
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (mul_ne_zero (by norm_num) hα_ne))
    have h2lam : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam_ne
    have h1l : (2 * lam) * (1 / (2 * lam)) = 1 := mul_one_div_cancel h2lam
    have hdiff : ∀ x : S, χ₁ (σ x) - χ₂ (σ x) = χ₁ x - χ₂ x := fun x ↦ by
      have hHx := hH₀ x; rw [hH] at hHx
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hHx
      have h2Hx := congrArg ((2 * lam) * ·) hHx
      have hred : ∀ u : S, (2 * lam) * (1 / (2 * lam) * χ₁ u - 1 / (2 * lam) * χ₂ u) =
          χ₁ u - χ₂ u := fun u ↦ by
        calc
          _ = ((2 * lam) * (1 / (2 * lam))) * χ₁ u -
                ((2 * lam) * (1 / (2 * lam))) * χ₂ u := by ring
          _ = χ₁ u - χ₂ u := by rw [h1l]; ring
      rwa [hred (σ x), hred x] at h2Hx
    have hχ₁_s : starMap σ χ₁ = χ₁ := funext fun x ↦ by
      have hGx := hG₀ x; rw [hG] at hGx
      have h3x : χ₃ (σ x) = χ₃ x := congrFun hχ₃_s x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, starMap_apply] at hGx ⊢
      have hm : 2 * (χ₁ (σ x) - χ₁ x) = 0 := by
        linear_combination 4 * hGx - 2 * h3x + (2 - ρ) * hdiff x
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left two_ne_zero)
    have hχ₂_s : starMap σ χ₂ = χ₂ := funext fun x ↦ by
      have h1x : χ₁ (σ x) = χ₁ x := congrFun hχ₁_s x
      dsimp only [starMap_apply]; linear_combination -hdiff x + h1x
    exact ⟨χ₁, χ₂, χ₃, α, lam, ρ, hχ₁, hχ₂, hχ₃, h12, h13, h23,
      hχ₁_s, hχ₂_s, hχ₃_s, hα_ne, hlam_ne, hρ_ne, hparam, hF, hG, hH⟩

private lemma thm_4_3_case_A {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    {f g h : S → ℂ} (hli : LinearIndependent ℂ ![evenPart σ f, evenPart σ h])
    (hf_even : IsInvolutionEven σ f) (hg_even : IsInvolutionEven σ g)
    (hh_even : IsInvolutionEven σ h) (hcs : IsCosineSineAddition f g h) :
    IsThm43Form σ f g h := by
  have hli' : LinearIndependent ℂ ![f, h] := by
    rwa [← (evenPart_eq_self_iff σ f).mpr hf_even, ← (evenPart_eq_self_iff σ h).mpr hh_even]
  rcases thm_ordinary_cosine_sine hcs hli' with h14 | ⟨δ, F₀, G₀, H₀, h14, hf, hg, hh⟩
  · exact Or.inl (isThm43FormAD_of_isOrdinaryCosineSineForm14_of_even σ hf_even hg_even hh_even h14)
  · obtain ⟨hF₀_e, hG₀_e, hH₀_e⟩ := isInvolutionEven_of_shear hf_even hg_even hh_even hf hg hh
    refine Or.inr (Or.inl ⟨δ, F₀, G₀, H₀,
      isThm43FormAD_of_isOrdinaryCosineSineForm14_of_even σ hF₀_e hG₀_e hH₀_e h14, hf, ?_, hh⟩)
    ext x; have hx := congrFun hg x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢; linear_combination hx

private lemma thm_4_3_case_B_form14 {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h F₀ G₀ H₀ : S → ℂ} {beta δ γ : ℂ}
    (hF₀ : IsInvolutionEven σ F₀) (hG₀ : IsInvolutionEven σ G₀) (hH₀ : IsInvolutionEven σ H₀)
    (hli₀ : LinearIndependent ℂ ![F₀, H₀]) (h14 : IsOrdinaryCosineSineForm14 F₀ G₀ H₀)
    (hG₀_quad : G₀ = (γ ^ 2 / 2) • F₀ + γ • H₀) (hβ_split : beta = δ + γ)
    (hfe : evenPart σ f = F₀)
    (hge : evenPart σ g = (-(1 / 2 * δ ^ 2)) • F₀ + G₀ + δ • H₀)
    (hhe : evenPart σ h = (-δ) • F₀ + H₀)
    (hfo_sq : EqOnMulSquare (oddPart σ f))
    (hgo_beta : oddPart σ g = (-(beta ^ 2 / 2)) • oddPart σ f)
    (hho_beta : oddPart σ h = (-beta) • oddPart σ f) :
    IsThm43Form σ f g h := by
  let k : S → ℂ := oddPart σ f
  have hk_odd : IsInvolutionOdd σ k := isInvolutionOdd_oddPart hσ f
  have hk_add : IsChiAdditive (0 : S → ℂ) k :=
    ⟨isSemigroupMultiplicative_zero S ℂ, fun x y ↦ by dsimp only [k]; rw [hfo_sq x y]; simp⟩
  have hf_k : f = F₀ + k := by rw [← hfe]; exact (evenPart_add_oddPart_fun σ f).symm
  have hg_k : g = evenPart σ g + (-(beta ^ 2 / 2)) • k := by
    rw [← hgo_beta]; exact (evenPart_add_oddPart_fun σ g).symm
  have hh_k : h = evenPart σ h + (-beta) • k := by
    rw [← hho_beta]; exact (evenPart_add_oddPart_fun σ h).symm
  rcases isThm43FormAD_of_isOrdinaryCosineSineForm14_of_even σ hF₀ hG₀ hH₀ h14 with
    ⟨ψ, χ, φ, hχ, hχ_s, hφ, hφ_ne, hφ_s, htype, hψ_s, hF, hG, hH⟩ |
    ⟨χ, μ, φ, c, hχ, hμ, hχμ, hχ_s, hμ_s, hφ, hφ_ne, hφ_s, hc_ne, hF, hG, hH⟩ |
    ⟨χ, μ, φ, a, b, hχ, hμ, hχμ, hχ_s, hμ_s, hφ, hφ_ne, hφ_s, ha_ne, hb_ne, hab, hF, hG, hH⟩ |
    ⟨χ₁, χ₂, χ₃, α, lam, ρ, hχ₁, hχ₂, hχ₃, h12, h13, h23,
      hχ₁_s, hχ₂_s, hχ₃_s, hα_ne, hlam_ne, hρ_ne, hparam, hF, hG, hH⟩
  · have hχ_quad : χ = (γ ^ 2 / 2) • ψ + γ • φ := by rwa [← hG, ← hF, ← hH]
    have hli_ψφ : LinearIndependent ℂ ![ψ, φ] := by rwa [← hF, ← hH]
    obtain ⟨hχ0, hγ0, hψ_mul⟩ := prop_3_6_ajelq2 hχ hφ htype hli_ψφ hχ_quad
    have hδ_eq : δ = beta := by linear_combination -hβ_split - hγ0
    right; right; left
    refine ⟨ψ, φ, k, beta, hχ0 ▸ hφ, hφ_ne,
      ⟨hχ0 ▸ hφ, fun x y ↦ ?_⟩,
      by rwa [evenPart_of_starMap hψ_s, evenPart_of_starMap hφ_s],
      hk_odd, hk_add, by rw [hf_k, hF], ?_, ?_⟩
    · have hφy : φ (σ y) = φ y := congrFun hφ_s y
      rw [hψ_mul x (σ y), hφy]; simp
    · ext x; have hx := congrFun hg_k x; rw [hge, hF, hG, hH, hχ0, hδ_eq] at hx
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      linear_combination hx
    · ext x; have hx := congrFun hh_k x; rw [hhe, hF, hH, hδ_eq] at hx
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
      linear_combination hx
  · have hcγ2 : c * γ ^ 2 = 0 :=
      eq_zero_of_chiAdditive_smul_eq hφ hφ_ne hμ hχ
        (c * γ ^ 2) (c ^ 2 * γ ^ 2 + 2 * c * γ) (-c ^ 2 * γ ^ 2 - 2 * c * γ - 2) fun x ↦ by
          have hx := congrFun hG₀_quad x; rw [hF, hG, hH] at hx
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx
          linear_combination 2 * hx
    have hγ0 : γ = 0 := mul_self_eq_zero.mp
      (by rw [← sq]; exact (mul_eq_zero.mp hcγ2).resolve_left hc_ne)
    have hχ0 : χ = 0 := by have h1 := hG₀_quad; rw [hG, hγ0] at h1; simpa using h1
    have hμ_ne : μ ≠ 0 := fun h0 ↦ hχμ (hχ0.trans h0.symm)
    have hδ_eq : δ = beta := by linear_combination -hβ_split - hγ0
    right; right; right
    refine ⟨μ, φ, k, c, beta, hμ, hμ_ne, hμ_s, hχ0 ▸ hφ, hφ_ne, hφ_s,
      hk_odd, hk_add, hc_ne, ?_, ?_, ?_⟩
    · ext x; have hx := congrFun hf_k x; rw [hF, hχ0] at hx
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      linear_combination hx
    · ext x; have hx := congrFun hg_k x; rw [hge, hF, hG, hH, hχ0, hδ_eq] at hx
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      linear_combination hx
    · ext x; have hx := congrFun hh_k x; rw [hhe, hF, hH, hχ0, hδ_eq] at hx
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      linear_combination hx
  · have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb_ne
    have hrel_pt : ∀ x : S, ((b + γ) ^ 2 / (2 * b)) * φ x =
        ((1 + a * γ ^ 2) / 2) * μ x + ((1 - a * γ ^ 2) / 2) * χ x := fun x ↦ by
      have hx := congrFun hG₀_quad x; rw [hF, hG, hH] at hx
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx
      apply mul_left_cancel₀ h2b
      have h1 : (b ^ 2 + 2 * b * γ - a * b ^ 2 * γ ^ 2) * φ x =
          (2 * b) * (((1 + a * γ ^ 2) / 2) * μ x + ((1 - a * γ ^ 2) / 2) * χ x) := by
        linear_combination -(2 * b) * hx
      calc
        (2 * b) * (((b + γ) ^ 2 / (2 * b)) * φ x)
            = ((2 * b) * ((b + γ) ^ 2 / (2 * b))) * φ x := by ring
        _ = (b + γ) ^ 2 * φ x := by rw [mul_div_cancel₀ _ h2b]
        _ = (b ^ 2 + 2 * b * γ + (1 - (1 + a * b ^ 2)) * γ ^ 2) * φ x := by rw [hab]; ring
        _ = (b ^ 2 + 2 * b * γ - a * b ^ 2 * γ ^ 2) * φ x := by ring
        _ = (2 * b) * (((1 + a * γ ^ 2) / 2) * μ x + ((1 - a * γ ^ 2) / 2) * χ x) := h1
    have hcoeff0 : (b + γ) ^ 2 / (2 * b) = 0 :=
      eq_zero_of_chiAdditive_smul_eq hφ hφ_ne hμ hχ
        ((b + γ) ^ 2 / (2 * b)) ((1 + a * γ ^ 2) / 2) ((1 - a * γ ^ 2) / 2) hrel_pt
    have hγ_eq : γ = -b := by
      have hm := (div_eq_zero_iff.mp hcoeff0).resolve_right h2b
      have hsum0 := mul_self_eq_zero.mp (show (b + γ) * (b + γ) = 0 by linear_combination hm)
      linear_combination hsum0
    have hχ0 : χ = 0 := by
      ext x; have hx := hrel_pt x; rw [hγ_eq] at hx
      have h1 : 1 + a * (-b) ^ 2 = 0 := by linear_combination hab
      have h2 : (1 - a * (-b) ^ 2) / 2 = 1 := by linear_combination -h1 / 2
      rw [h1, h2] at hx; simp only [Pi.zero_apply]; linear_combination -hx
    have hμ_ne : μ ≠ 0 := fun h0 ↦ hχμ (hχ0.trans h0.symm)
    let c' : ℂ := a * b
    have hδ_eq : δ = beta + b := by linear_combination -hβ_split - hγ_eq
    right; right; right
    refine ⟨μ, φ, k, c', beta, hμ, hμ_ne, hμ_s, hχ0 ▸ hφ, hφ_ne, hφ_s,
      hk_odd, hk_add, mul_ne_zero ha_ne hb_ne, ?_, ?_, ?_⟩
    · ext x; have hx := congrFun hf_k x; rw [hF, hχ0] at hx
      simp only [c', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      linear_combination hx - a * μ x * hab
    · ext x; have hx := congrFun hg_k x; rw [hge, hF, hG, hH, hχ0, hδ_eq] at hx
      simp only [c', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      linear_combination hx + (((1 + a * beta ^ 2) / 2) * μ x + (beta + b / 2) * φ x) * hab
    · ext x; have hx := congrFun hh_k x; rw [hhe, hF, hH, hχ0, hδ_eq] at hx
      simp only [c', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      linear_combination hx + (a * beta * μ x + φ x) * hab
  · exfalso
    have h2lam : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam_ne
    have h1l : (2 * lam) * (1 / (2 * lam)) = 1 := mul_one_div_cancel h2lam
    let c₁ : ℂ := ρ / 4 - (ρ / 2) * α * γ ^ 2 - γ / (2 * lam)
    let c₂ : ℂ := 1 / 2 - α * γ ^ 2 - ρ / 4 + (ρ / 2) * α * γ ^ 2 + γ / (2 * lam)
    let c₃ : ℂ := 1 / 2 + α * γ ^ 2
    have hsum_all : ∀ x : S, c₁ * χ₁ x + c₂ * χ₂ x + c₃ * χ₃ x = 0 := fun x ↦ by
      have hx := congrFun hG₀_quad x; rw [hF, hG, hH] at hx
      simp only [c₁, c₂, c₃, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
      apply mul_left_cancel₀ h2lam
      have hγ_term : (2 * lam) * (γ * (1 / (2 * lam) * χ₁ x - 1 / (2 * lam) * χ₂ x)) =
          γ * (χ₁ x - χ₂ x) := by
        calc
          _ = γ * (((2 * lam) * (1 / (2 * lam))) * χ₁ x -
                ((2 * lam) * (1 / (2 * lam))) * χ₂ x) := by ring
          _ = γ * (χ₁ x - χ₂ x) := by rw [h1l]; ring
      have hlhs : (2 * lam) * ((ρ / 4 - (ρ / 2) * α * γ ^ 2 - γ / (2 * lam)) * χ₁ x +
          (1 / 2 - α * γ ^ 2 - ρ / 4 + (ρ / 2) * α * γ ^ 2 + γ / (2 * lam)) * χ₂ x +
          (1 / 2 + α * γ ^ 2) * χ₃ x) =
          (2 * lam) * ((ρ / 4 - (ρ / 2) * α * γ ^ 2) * χ₁ x +
          (1 / 2 - α * γ ^ 2 - ρ / 4 + (ρ / 2) * α * γ ^ 2) * χ₂ x +
          (1 / 2 + α * γ ^ 2) * χ₃ x) - γ * (χ₁ x - χ₂ x) := by
        calc
          _ = (2 * lam) * ((ρ / 4 - (ρ / 2) * α * γ ^ 2) * χ₁ x +
                (1 / 2 - α * γ ^ 2 - ρ / 4 + (ρ / 2) * α * γ ^ 2) * χ₂ x +
                (1 / 2 + α * γ ^ 2) * χ₃ x) -
                ((2 * lam) * (γ / (2 * lam))) * (χ₁ x - χ₂ x) := by ring
          _ = _ := by rw [mul_div_cancel₀ γ h2lam]
      have hx2 : (2 * lam) * ((1 / 4 * ρ) * χ₁ x + (1 / 4 * (2 - ρ)) * χ₂ x + (1 / 2) * χ₃ x) =
          (2 * lam) * ((γ ^ 2 / 2) * ((α * ρ) * χ₁ x + (α * (2 - ρ)) * χ₂ x -
            (2 * α) * χ₃ x)) + γ * (χ₁ x - χ₂ x) := by
        calc
          _ = (2 * lam) * ((γ ^ 2 / 2) * ((α * ρ) * χ₁ x + (α * (2 - ρ)) * χ₂ x -
                (2 * α) * χ₃ x) + γ * (1 / (2 * lam) * χ₁ x - 1 / (2 * lam) * χ₂ x)) :=
              congrArg ((2 * lam) * ·) hx
          _ = _ := by rw [mul_add, hγ_term]
      rw [hlhs]; linear_combination hx2
    have hc123 : c₁ + c₂ + c₃ = 1 := by dsimp only [c₁, c₂, c₃]; ring
    by_cases hχ₁0 : χ₁ = 0
    · have hli23 := linearIndependent_pair_of_ne hχ₂ hχ₃ h23
        (fun h0 ↦ h12 (hχ₁0.trans h0.symm)) (fun h0 ↦ h13 (hχ₁0.trans h0.symm))
      obtain ⟨hc2_0, hc3_0⟩ := eq_zero_of_linearIndependent_pair_apply (a := c₂) (b := c₃) hli23
        fun x ↦ by
          have hx := hsum_all x; rw [congrFun hχ₁0 x] at hx
          dsimp only [Pi.zero_apply] at hx; linear_combination hx
      have hαγ2 : α * γ ^ 2 = -1 / 2 := by dsimp only [c₃] at hc3_0; linear_combination hc3_0
      have hγ_eq : γ = -lam * (2 - ρ) := by
        dsimp only [c₂] at hc2_0
        have hm := congrArg ((2 * lam) * ·)
          (show γ / (2 * lam) = -(2 - ρ) / 2 by linear_combination hc2_0 + (1 - ρ / 2) * hαγ2)
        rw [mul_div_cancel₀ γ h2lam] at hm; linear_combination hm
      have h1 : 2 * α * γ ^ 2 = -1 := by linear_combination 2 * hαγ2
      rw [hγ_eq] at h1
      have h2 : (2 : ℂ) = 0 := by
        calc
          (2 : ℂ) = (2 - ρ) * 1 - ρ * (-1) := by ring
          _ = (2 - ρ) * (2 * α * lam ^ 2 * ρ * (2 - ρ)) -
                ρ * (2 * α * (-lam * (2 - ρ)) ^ 2) := by rw [hparam, h1]
          _ = 0 := by ring
      exact two_ne_zero h2
    by_cases hχ₂0 : χ₂ = 0
    · have hli13 := linearIndependent_pair_of_ne hχ₁ hχ₃ h13 hχ₁0
        (fun h0 ↦ h23 (hχ₂0.trans h0.symm))
      obtain ⟨hc1_0, hc3_0⟩ := eq_zero_of_linearIndependent_pair_apply (a := c₁) (b := c₃) hli13
        fun x ↦ by
          have hx := hsum_all x; rw [congrFun hχ₂0 x] at hx
          dsimp only [Pi.zero_apply] at hx; linear_combination hx
      have hαγ2 : α * γ ^ 2 = -1 / 2 := by dsimp only [c₃] at hc3_0; linear_combination hc3_0
      have hγ_eq : γ = lam * ρ := by
        dsimp only [c₁] at hc1_0
        have hm := congrArg ((2 * lam) * ·)
          (show γ / (2 * lam) = ρ / 2 by linear_combination -hc1_0 - (ρ / 2) * hαγ2)
        rw [mul_div_cancel₀ γ h2lam] at hm; linear_combination hm
      have h1 : 2 * α * γ ^ 2 = -1 := by linear_combination 2 * hαγ2
      rw [hγ_eq] at h1
      have h2 : (2 : ℂ) = 0 := by
        calc
          (2 : ℂ) = ρ * 1 - (2 - ρ) * (-1) := by ring
          _ = ρ * (2 * α * lam ^ 2 * ρ * (2 - ρ)) -
                (2 - ρ) * (2 * α * (lam * ρ) ^ 2) := by rw [hparam, h1]
          _ = 0 := by ring
      exact two_ne_zero h2
    by_cases hχ₃0 : χ₃ = 0
    · have hli12 := linearIndependent_pair_of_ne hχ₁ hχ₂ h12 hχ₁0 hχ₂0
      obtain ⟨hc1_0, hc2_0⟩ := eq_zero_of_linearIndependent_pair_apply (a := c₁) (b := c₂) hli12
        fun x ↦ by
          have hx := hsum_all x; rw [congrFun hχ₃0 x] at hx
          dsimp only [Pi.zero_apply] at hx; linear_combination hx
      have hαγ2 : α * γ ^ 2 = 1 / 2 := by
        dsimp only [c₁, c₂] at hc1_0 hc2_0; linear_combination -(hc1_0 + hc2_0)
      have hγ0 : γ = 0 := by
        dsimp only [c₁] at hc1_0
        have h1 : γ / (2 * lam) = 0 := by linear_combination -hc1_0 - (ρ / 2) * hαγ2
        exact (div_eq_zero_iff.mp h1).resolve_right h2lam
      rw [hγ0] at hαγ2; norm_num at hαγ2
    · obtain ⟨hc1_0, hc2_0, hc3_0⟩ := eq_zero_of_linearIndependent_triple_apply
        (linearIndependent_triple_of_ne hχ₁ hχ₂ hχ₃ h12 h13 h23 hχ₁0 hχ₂0 hχ₃0) hsum_all
      rw [hc1_0, hc2_0, hc3_0] at hc123; norm_num at hc123

private lemma thm_4_3_case_B {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ}
    (hli : LinearIndependent ℂ ![evenPart σ f, evenPart σ h])
    {beta : ℂ}
    (hcs_e : IsCosineSineAddition (evenPart σ f) (evenPart σ g) (evenPart σ h))
    (hfo_sq : EqOnMulSquare (oddPart σ f))
    (hge_beta : evenPart σ g = (beta ^ 2 / 2) • evenPart σ f + beta • evenPart σ h)
    (hgo_beta : oddPart σ g = (-(beta ^ 2 / 2)) • oddPart σ f)
    (hho_beta : oddPart σ h = (-beta) • oddPart σ f) :
    IsThm43Form σ f g h := by
  have hfe0 := isInvolutionEven_evenPart hσ f
  have hge0 := isInvolutionEven_evenPart hσ g
  have hhe0 := isInvolutionEven_evenPart hσ h
  rcases thm_ordinary_cosine_sine hcs_e hli with h14 | ⟨δ, F₀, G₀, H₀, h14, hfe, hge, hhe⟩
  · exact thm_4_3_case_B_form14 hσ hfe0 hge0 hhe0 hli h14 hge_beta (zero_add beta).symm rfl
      (by ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
      (by ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
      hfo_sq hgo_beta hho_beta
  · obtain ⟨hF₀_e, hG₀_e, hH₀_e⟩ := isInvolutionEven_of_shear hfe0 hge0 hhe0 hfe hge hhe
    have hH₀_eq : H₀ = δ • evenPart σ f + evenPart σ h := by
      rw [hfe]; ext x; have hx := congrFun hhe x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢; linear_combination -hx
    have hli₀ : LinearIndependent ℂ ![F₀, H₀] := by
      rw [← hfe, hH₀_eq]; exact linearIndependent_pair_smul_add_right hli δ
    let γ : ℂ := beta - δ
    have hG₀_quad : G₀ = (γ ^ 2 / 2) • F₀ + γ • H₀ := by
      ext x; have hx1 := congrFun hge_beta x; have hx2 := congrFun hge x; have hx3 := congrFun hhe x
      rw [hfe] at hx1
      simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx1 hx2 hx3 ⊢
      linear_combination hx1 - hx2 + beta * hx3
    exact thm_4_3_case_B_form14 hσ hF₀_e hG₀_e hH₀_e hli₀ h14 hG₀_quad
      (by dsimp only [γ]; ring) hfe hge hhe hfo_sq hgo_beta hho_beta

private lemma thm_4_3_case_C {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} (heq : IsGenCosineSine σ f g h)
    (hli : LinearIndependent ℂ ![evenPart σ f, evenPart σ h])
    {beta : ℂ} (hl_odd_ne : beta • oddPart σ f + oddPart σ h ≠ 0)
    (hg_eq : g = (beta ^ 2 / 2) • f + beta • h)
    (hf_fac : ∀ x y : S, f (x * σ y) = (beta * f x + h x) * (beta * f y + h y)) :
    IsThm43Form σ f g h := by
  let Φ₀ : S → ℂ := beta • f + h
  have hΦ₀_odd_eq : oddPart σ Φ₀ = beta • oddPart σ f + oddPart σ h := by
    dsimp only [Φ₀]; rw [oddPart_add, oddPart_smul]
  have hΦ₀_even_eq : evenPart σ Φ₀ = beta • evenPart σ f + evenPart σ h := by
    dsimp only [Φ₀]; rw [evenPart_add, evenPart_smul]
  have hΦ₀_odd_ne : oddPart σ Φ₀ ≠ 0 := by rwa [hΦ₀_odd_eq]
  have hli_fΦ₀ : LinearIndependent ℂ ![evenPart σ f, evenPart σ Φ₀] := by
    rw [hΦ₀_even_eq]; exact linearIndependent_pair_smul_add_right hli beta
  have hΦ₀_even_ne : evenPart σ Φ₀ ≠ 0 := hli_fΦ₀.ne_zero 1
  have hΦ₀_ne : Φ₀ ≠ 0 := fun h0 ↦ hΦ₀_odd_ne (by rw [h0, oddPart_zero])
  have hf_xy : ∀ x y : S, f (x * y) = Φ₀ x * Φ₀ (σ y) := fun x y ↦ by
    simpa [Φ₀, hσ y] using hf_fac x (σ y)
  have hf_σxy : ∀ x y : S, f (σ (x * y)) = Φ₀ (σ x) * Φ₀ y := fun x y ↦ by
    rw [map_mul]; exact hf_fac (σ x) y
  have hfo_add : ∀ x y : S,
      oddPart σ f (x * y) + oddPart σ f (x * σ y) = 2 * oddPart σ Φ₀ x * evenPart σ Φ₀ y := by
    intro x y
    have h1 := hf_xy x y; have h2 := hf_σxy x y
    have h3 := hf_xy x (σ y); have h4 := hf_σxy x (σ y)
    rw [hσ y] at h3
    simp only [oddPart_apply, evenPart_apply]
    linear_combination (h1 - h2 + h3 - h4) / 2
  have hprod1 : ∀ x y z : S, oddPart σ Φ₀ (x * y) * evenPart σ Φ₀ z = 0 := fun x y z ↦ by
    have h1 := hfo_add (x * y) z
    rw [lem_3_3_oddPart_triple_eq_zero hσ heq x y z,
      lem_3_3_oddPart_triple_eq_zero hσ heq x y (σ z), add_zero] at h1
    rcases mul_eq_zero.mp (show (2 * evenPart σ Φ₀ z) * oddPart σ Φ₀ (x * y) = 0 by
      linear_combination -h1) with hz | hxy
    · exact mul_eq_zero.mpr (Or.inr ((mul_eq_zero.mp hz).resolve_left two_ne_zero))
    · exact mul_eq_zero.mpr (Or.inl hxy)
  have hprod2 : ∀ x y z : S, oddPart σ Φ₀ x * evenPart σ Φ₀ (y * z) = 0 := fun x y z ↦ by
    have h1 := hfo_add x (y * z)
    have ht1 : oddPart σ f (x * (y * z)) = 0 := by
      rw [← mul_assoc]; exact lem_3_3_oddPart_triple_eq_zero hσ heq x y z
    have ht2 : oddPart σ f (x * σ (y * z)) = 0 := by
      rw [map_mul, ← mul_assoc]; exact lem_3_3_oddPart_triple_eq_zero hσ heq x (σ y) (σ z)
    rw [ht1, ht2, add_zero] at h1
    rcases mul_eq_zero.mp (show (2 * oddPart σ Φ₀ x) * evenPart σ Φ₀ (y * z) = 0 by
      linear_combination -h1) with hx | hyz
    · exact mul_eq_zero.mpr (Or.inl ((mul_eq_zero.mp hx).resolve_left two_ne_zero))
    · exact mul_eq_zero.mpr (Or.inr hyz)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, oddPart σ Φ₀ x₀ ≠ 0 := by
    by_contra! h0; exact hΦ₀_odd_ne (funext h0)
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : S, evenPart σ Φ₀ z₀ ≠ 0 := by
    by_contra! h0; exact hΦ₀_even_ne (funext h0)
  have hΦ₀_mul : ∀ x y : S, Φ₀ (x * y) = 0 := fun x y ↦ by
    have he := (mul_eq_zero.mp (hprod2 x₀ x y)).resolve_left hx₀
    have ho := (mul_eq_zero.mp (hprod1 x y z₀)).resolve_right hz₀
    rw [← evenPart_add_oddPart σ Φ₀ (x * y), he, ho, add_zero]
  have hΦ₀_add : IsChiAdditive (0 : S → ℂ) Φ₀ :=
    ⟨isSemigroupMultiplicative_zero S ℂ, fun x y ↦ by simp [hΦ₀_mul x y]⟩
  right; right; left
  refine ⟨f, Φ₀, 0, beta, hΦ₀_add, hΦ₀_ne,
    ⟨hΦ₀_add, fun x y ↦ by simpa [Φ₀] using hf_fac x y⟩,
    hli_fΦ₀, isInvolutionOdd_zero σ,
    IsChiAdditive.zero (isSemigroupMultiplicative_zero S ℂ), by simp, ?_, ?_⟩
  · ext x; have hx := congrFun hg_eq x
    simp only [Φ₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    linear_combination hx
  · ext x; simp only [Φ₀, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring

end ForwardHelpers

section ConverseHelpers

private lemma isGenCosineSine_and_li_of_isThm43FormAD {S : Type*} [Semigroup S]
    {σ : S →ₙ* S} {f₀ g₀ h₀ : S → ℂ} (had : IsThm43FormAD σ f₀ g₀ h₀) :
    IsGenCosineSine σ f₀ g₀ h₀ ∧ LinearIndependent ℂ ![evenPart σ f₀, evenPart σ h₀] := by
  have heq_of_even : ∀ {u v w : S → ℂ},
      starMap σ u = u → starMap σ v = v → starMap σ w = w →
      IsCosineSineAddition u v w → IsGenCosineSine σ u v w := fun {u v w} hu hv hw hcs x y ↦ by
    have huy : u (σ y) = u y := congrFun hu y
    have hvy : v (σ y) = v y := congrFun hv y
    have hwy : w (σ y) = w y := congrFun hw y
    rw [hcs x (σ y), huy, hvy, hwy]
  rcases had with ⟨ψ, χ, φ, hχ, hχ_s, hφ, hφ_ne, hφ_s, htype, hψ_s, hf, hg, hh⟩ |
    ⟨χ, μ, φ, c, hχ, hμ, hχμ, hχ_s, hμ_s, hφ, hφ_ne, hφ_s, hc_ne, hf, hg, hh⟩ |
    ⟨χ, μ, φ, a, b, hχ, hμ, hχμ, hχ_s, hμ_s, hφ, hφ_ne, hφ_s, ha_ne, hb_ne, hab, hf, hg, hh⟩ |
    ⟨χ₁, χ₂, χ₃, α, lam, ρ, hχ₁, hχ₂, hχ₃, h12, h13, h23,
      hχ₁_s, hχ₂_s, hχ₃_s, hα_ne, hlam_ne, hρ_ne, hparam, hf, hg, hh⟩
  · rw [hf, hg, hh]
    refine ⟨heq_of_even hψ_s hχ_s hφ_s htype.2, ?_⟩
    rw [evenPart_of_starMap hψ_s, evenPart_of_starMap hφ_s, Fintype.linearIndependent_iff]
    intro coeff hsum
    have hpt : ∀ x : S, coeff 0 * ψ x + coeff 1 * φ x = 0 := fun x ↦ by
      simpa [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using congrFun hsum x
    have hc0 : coeff 0 = 0 := by
      by_contra hc0_ne
      let r : ℂ := -(coeff 1 / coeff 0)
      have hψ_eq : ∀ x : S, ψ x = r * φ x := fun x ↦ by
        have hx := hpt x; dsimp only [r]; field_simp [hc0_ne]; linear_combination hx
      apply hφ_ne; ext x; refine mul_self_eq_zero.mp ?_
      have h1 := htype.2 x x; rw [hψ_eq (x * x), hψ_eq x, hφ.apply_mul x x] at h1
      linear_combination -h1
    have hc1 : coeff 1 = 0 := by
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, φ x₀ ≠ 0 := by by_contra! h0; exact hφ_ne (funext h0)
      have hx := hpt x₀; rw [hc0, zero_mul, zero_add] at hx
      exact (mul_eq_zero.mp hx).resolve_right hx₀
    intro i; fin_cases i <;> assumption
  · rw [hf, hg, hh]
    have hcs : IsCosineSineAddition (c ^ 2 • μ - c ^ 2 • χ - c • φ) χ (c • μ - c • χ) :=
      isCosineSineAddition_of_isOrdinaryCosineSineForm
        (Or.inl (Or.inr (Or.inl ⟨χ, μ, φ, c, hχ, hμ, hχμ, hφ, hφ_ne, hc_ne, rfl, rfl, rfl⟩)))
    have hf_s : starMap σ (c ^ 2 • μ - c ^ 2 • χ - c • φ) =
        c ^ 2 • μ - c ^ 2 • χ - c • φ := by
      simp only [starMap_sub, starMap_smul, hμ_s, hχ_s, hφ_s]
    have hh_s : starMap σ (c • μ - c • χ) = c • μ - c • χ := by
      simp only [starMap_sub, starMap_smul, hμ_s, hχ_s]
    refine ⟨heq_of_even hf_s hχ_s hh_s hcs, ?_⟩
    rw [evenPart_of_starMap hf_s, evenPart_of_starMap hh_s, Fintype.linearIndependent_iff]
    intro coeff hsum
    have hpt : ∀ x : S,
        coeff 0 * (c ^ 2 * μ x - c ^ 2 * χ x - c * φ x) + coeff 1 * (c * μ x - c * χ x) = 0 :=
      fun x ↦ by
        simpa [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using congrFun hsum x
    have hc0c : coeff 0 * c = 0 :=
      eq_zero_of_chiAdditive_smul_eq hφ hφ_ne hμ hχ
        (coeff 0 * c) (coeff 0 * c ^ 2 + coeff 1 * c) (-(coeff 0 * c ^ 2 + coeff 1 * c))
        fun x ↦ by have hx := hpt x; linear_combination -hx
    have hc0 : coeff 0 = 0 := (mul_eq_zero.mp hc0c).resolve_right hc_ne
    have hc1 : coeff 1 = 0 := by
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, μ x₀ ≠ χ x₀ := by by_contra! h0; exact hχμ (funext h0).symm
      have hx := hpt x₀; rw [hc0, zero_mul, zero_add] at hx
      have hm : (coeff 1 * c) * (μ x₀ - χ x₀) = 0 := by linear_combination hx
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right
        (sub_ne_zero.mpr hx₀))).resolve_right hc_ne
    intro i; fin_cases i <;> assumption
  · rw [hf, hg, hh]
    have hcs : IsCosineSineAddition ((-a) • μ + a • χ - (a * b) • φ)
        ((1 / 2 : ℂ) • μ + (1 / 2 : ℂ) • χ - (b / 2) • φ) φ :=
      isCosineSineAddition_of_isOrdinaryCosineSineForm
        (Or.inl (Or.inr (Or.inr (Or.inl ⟨χ, μ, φ, a, b, hχ, hμ, hχμ, hφ, hφ_ne,
          ha_ne, hb_ne, hab, rfl, rfl, rfl⟩))))
    have hf_s : starMap σ ((-a) • μ + a • χ - (a * b) • φ) =
        (-a) • μ + a • χ - (a * b) • φ := by
      simp only [starMap_add, starMap_sub, starMap_smul, hμ_s, hχ_s, hφ_s]
    have hg_s : starMap σ ((1 / 2 : ℂ) • μ + (1 / 2 : ℂ) • χ - (b / 2) • φ) =
        (1 / 2 : ℂ) • μ + (1 / 2 : ℂ) • χ - (b / 2) • φ := by
      simp only [starMap_add, starMap_sub, starMap_smul, hμ_s, hχ_s, hφ_s]
    refine ⟨heq_of_even hf_s hg_s hφ_s hcs, ?_⟩
    rw [evenPart_of_starMap hf_s, evenPart_of_starMap hφ_s, Fintype.linearIndependent_iff]
    intro coeff hsum
    have hpt : ∀ x : S,
        coeff 0 * (-a * μ x + a * χ x - a * b * φ x) + coeff 1 * φ x = 0 := fun x ↦ by
      simpa [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using congrFun hsum x
    have hrel : coeff 1 - coeff 0 * a * b = 0 :=
      eq_zero_of_chiAdditive_smul_eq hφ hφ_ne hμ hχ
        (coeff 1 - coeff 0 * a * b) (coeff 0 * a) (-(coeff 0 * a))
        fun x ↦ by have hx := hpt x; linear_combination hx
    have hc0 : coeff 0 = 0 := by
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, μ x₀ ≠ χ x₀ := by by_contra! h0; exact hχμ (funext h0).symm
      have hx := hpt x₀
      have hm : (coeff 0 * a) * (μ x₀ - χ x₀) = 0 := by linear_combination -hx + φ x₀ * hrel
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right
        (sub_ne_zero.mpr hx₀))).resolve_right ha_ne
    have hc1 : coeff 1 = 0 := by linear_combination hrel + a * b * hc0
    intro i; fin_cases i <;> assumption
  · rw [hf, hg, hh]
    have hcs : IsCosineSineAddition
        ((α * ρ) • χ₁ + (α * (2 - ρ)) • χ₂ - (2 * α) • χ₃)
        ((1 / 4 * ρ) • χ₁ + (1 / 4 * (2 - ρ)) • χ₂ + (1 / 2 : ℂ) • χ₃)
        ((1 / (2 * lam)) • χ₁ - (1 / (2 * lam)) • χ₂) :=
      isCosineSineAddition_of_isOrdinaryCosineSineForm
        (Or.inl (Or.inr (Or.inr (Or.inr ⟨χ₁, χ₂, χ₃, α, lam, ρ, hχ₁, hχ₂, hχ₃,
          h12, h13, h23, hα_ne, hlam_ne, hρ_ne, hparam, rfl, rfl, rfl⟩))))
    have hf_s : starMap σ ((α * ρ) • χ₁ + (α * (2 - ρ)) • χ₂ - (2 * α) • χ₃) =
        (α * ρ) • χ₁ + (α * (2 - ρ)) • χ₂ - (2 * α) • χ₃ := by
      simp only [starMap_add, starMap_sub, starMap_smul, hχ₁_s, hχ₂_s, hχ₃_s]
    have hg_s : starMap σ ((1 / 4 * ρ) • χ₁ + (1 / 4 * (2 - ρ)) • χ₂ + (1 / 2 : ℂ) • χ₃) =
        (1 / 4 * ρ) • χ₁ + (1 / 4 * (2 - ρ)) • χ₂ + (1 / 2 : ℂ) • χ₃ := by
      simp only [starMap_add, starMap_smul, hχ₁_s, hχ₂_s, hχ₃_s]
    have hh_s : starMap σ ((1 / (2 * lam)) • χ₁ - (1 / (2 * lam)) • χ₂) =
        (1 / (2 * lam)) • χ₁ - (1 / (2 * lam)) • χ₂ := by
      simp only [starMap_sub, starMap_smul, hχ₁_s, hχ₂_s]
    refine ⟨heq_of_even hf_s hg_s hh_s hcs, ?_⟩
    rw [evenPart_of_starMap hf_s, evenPart_of_starMap hh_s, Fintype.linearIndependent_iff]
    intro coeff hsum
    have h2lam : 2 * lam ≠ 0 := mul_ne_zero two_ne_zero hlam_ne
    let d₁ : ℂ := coeff 0 * α * ρ + coeff 1 * (1 / (2 * lam))
    let d₂ : ℂ := coeff 0 * α * (2 - ρ) - coeff 1 * (1 / (2 * lam))
    let d₃ : ℂ := -2 * coeff 0 * α
    have hd_sum : ∀ x : S, d₁ * χ₁ x + d₂ * χ₂ x + d₃ * χ₃ x = 0 := fun x ↦ by
      have hx := congrFun hsum x
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        d₁, d₂, d₃, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
      linear_combination hx
    have hsolve_13 : d₁ = 0 → d₃ = 0 → coeff 0 = 0 ∧ coeff 1 = 0 := fun hd1 hd3 ↦ by
      have hc0 : coeff 0 = 0 :=
        (mul_eq_zero.mp (show (-2 * α) * coeff 0 = 0 by
          dsimp only [d₃] at hd3; linear_combination hd3)).resolve_left
          (mul_ne_zero (by norm_num) hα_ne)
      have hc1 : coeff 1 = 0 := by
        dsimp only [d₁] at hd1; rw [hc0, zero_mul, zero_mul, zero_add] at hd1
        exact (mul_eq_zero.mp hd1).resolve_right (div_ne_zero one_ne_zero h2lam)
      exact ⟨hc0, hc1⟩
    have hsolve_23 : d₂ = 0 → d₃ = 0 → coeff 0 = 0 ∧ coeff 1 = 0 := fun hd2 hd3 ↦ by
      have hc0 : coeff 0 = 0 :=
        (mul_eq_zero.mp (show (-2 * α) * coeff 0 = 0 by
          dsimp only [d₃] at hd3; linear_combination hd3)).resolve_left
          (mul_ne_zero (by norm_num) hα_ne)
      have hc1 : coeff 1 = 0 := by
        dsimp only [d₂] at hd2; rw [hc0, zero_mul, zero_mul, zero_sub, neg_eq_zero] at hd2
        exact (mul_eq_zero.mp hd2).resolve_right (div_ne_zero one_ne_zero h2lam)
      exact ⟨hc0, hc1⟩
    have hpair : coeff 0 = 0 ∧ coeff 1 = 0 := by
      by_cases hχ₁0 : χ₁ = 0
      · have hli23 := linearIndependent_pair_of_ne hχ₂ hχ₃ h23
          (fun h0 ↦ h12 (hχ₁0.trans h0.symm)) (fun h0 ↦ h13 (hχ₁0.trans h0.symm))
        obtain ⟨hd2, hd3⟩ := eq_zero_of_linearIndependent_pair_apply (a := d₂) (b := d₃) hli23
          fun x ↦ by
            have hx := hd_sum x; rw [congrFun hχ₁0 x] at hx
            dsimp only [Pi.zero_apply] at hx; linear_combination hx
        exact hsolve_23 hd2 hd3
      by_cases hχ₂0 : χ₂ = 0
      · have hli13 := linearIndependent_pair_of_ne hχ₁ hχ₃ h13 hχ₁0
          (fun h0 ↦ h23 (hχ₂0.trans h0.symm))
        obtain ⟨hd1, hd3⟩ := eq_zero_of_linearIndependent_pair_apply (a := d₁) (b := d₃) hli13
          fun x ↦ by
            have hx := hd_sum x; rw [congrFun hχ₂0 x] at hx
            dsimp only [Pi.zero_apply] at hx; linear_combination hx
        exact hsolve_13 hd1 hd3
      by_cases hχ₃0 : χ₃ = 0
      · have hli12 := linearIndependent_pair_of_ne hχ₁ hχ₂ h12 hχ₁0 hχ₂0
        obtain ⟨hd1, hd2⟩ := eq_zero_of_linearIndependent_pair_apply (a := d₁) (b := d₂) hli12
          fun x ↦ by
            have hx := hd_sum x; rw [congrFun hχ₃0 x] at hx
            dsimp only [Pi.zero_apply] at hx; linear_combination hx
        have hc0 : coeff 0 = 0 :=
          (mul_eq_zero.mp (show (2 * α) * coeff 0 = 0 by
            dsimp only [d₁, d₂] at hd1 hd2; linear_combination hd1 + hd2)).resolve_left
            (mul_ne_zero two_ne_zero hα_ne)
        have hc1 : coeff 1 = 0 := by
          dsimp only [d₁] at hd1; rw [hc0, zero_mul, zero_mul, zero_add] at hd1
          exact (mul_eq_zero.mp hd1).resolve_right (div_ne_zero one_ne_zero h2lam)
        exact ⟨hc0, hc1⟩
      · obtain ⟨hd1, _, hd3⟩ := eq_zero_of_linearIndependent_triple_apply
          (linearIndependent_triple_of_ne hχ₁ hχ₂ hχ₃ h12 h13 h23 hχ₁0 hχ₂0 hχ₃0) hd_sum
        exact hsolve_13 hd1 hd3
    intro i; fin_cases i
    · exact hpair.1
    · exact hpair.2

private lemma isGenCosineSine_and_li_shear {S : Type*} [Mul S] {σ : S → S}
    {f g h f₀ g₀ h₀ : S → ℂ} {δ : ℂ}
    (heq₀ : IsGenCosineSine σ f₀ g₀ h₀)
    (hli₀ : LinearIndependent ℂ ![evenPart σ f₀, evenPart σ h₀])
    (hf : f = f₀) (hg : g = (-(δ ^ 2 / 2)) • f₀ + g₀ + δ • h₀)
    (hh : h = (-δ) • f₀ + h₀) :
    IsGenCosineSine σ f g h ∧ LinearIndependent ℂ ![evenPart σ f, evenPart σ h] := by
  refine ⟨fun x y ↦ ?_, ?_⟩
  · rw [hf, hg, hh, heq₀ x y]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · have hhe : evenPart σ h = (-δ) • evenPart σ f₀ + evenPart σ h₀ := by
      rw [hh, evenPart_add, evenPart_smul]
    rw [hf, hhe]; exact linearIndependent_pair_smul_add_right hli₀ (-δ)

private lemma isGenCosineSine_and_li_case_F {S : Type*} [Mul S] {σ : S → S}
    {f g h Ψ₀ Φ₀ k : S → ℂ} {beta : ℂ}
    (hΨ₀_tw : IsTwistedCosineSine (0 : S → ℂ) σ Φ₀ Ψ₀)
    (hli_ΨΦ : LinearIndependent ℂ ![evenPart σ Ψ₀, evenPart σ Φ₀])
    (hk_odd : IsInvolutionOdd σ k) (hk_add : IsChiAdditive (0 : S → ℂ) k)
    (hf : f = Ψ₀ + k)
    (hg : g = (-(beta ^ 2 / 2)) • Ψ₀ + beta • Φ₀ - (beta ^ 2 / 2) • k)
    (hh : h = (-beta) • Ψ₀ + Φ₀ - beta • k) :
    IsGenCosineSine σ f g h ∧ LinearIndependent ℂ ![evenPart σ f, evenPart σ h] := by
  refine ⟨fun x y ↦ ?_, ?_⟩
  · have hΨxy : Ψ₀ (x * σ y) = Φ₀ x * Φ₀ y := by simpa using hΨ₀_tw.2 x y
    have hkxy : k (x * σ y) = 0 := by simpa using hk_add.2 x (σ y)
    have hfx : f x = Ψ₀ x + k x := by rw [hf]; rfl
    have hfy : f y = Ψ₀ y + k y := by rw [hf]; rfl
    have hgx : g x = -(beta ^ 2 / 2) * Ψ₀ x + beta * Φ₀ x - (beta ^ 2 / 2) * k x := by
      rw [hg]; rfl
    have hgy : g y = -(beta ^ 2 / 2) * Ψ₀ y + beta * Φ₀ y - (beta ^ 2 / 2) * k y := by
      rw [hg]; rfl
    have hhx : h x = -beta * Ψ₀ x + Φ₀ x - beta * k x := by rw [hh]; rfl
    have hhy : h y = -beta * Ψ₀ y + Φ₀ y - beta * k y := by rw [hh]; rfl
    have hfxy : f (x * σ y) = Ψ₀ (x * σ y) + k (x * σ y) := by rw [hf]; rfl
    rw [hfxy, hΨxy, hkxy, hfx, hfy, hgx, hgy, hhx, hhy]; ring
  · have hk_e : evenPart σ k = 0 := (evenPart_eq_zero_iff σ k).mpr hk_odd
    have hfe : evenPart σ f = evenPart σ Ψ₀ := by rw [hf, evenPart_add, hk_e, add_zero]
    have hhe : evenPart σ h = (-beta) • evenPart σ Ψ₀ + evenPart σ Φ₀ := by
      simp only [hh, sub_eq_add_neg, evenPart_add, evenPart_neg, evenPart_smul,
        hk_e, smul_zero, neg_zero, add_zero]
    rw [hfe, hhe]; exact linearIndependent_pair_smul_add_right hli_ΨΦ (-beta)

private lemma isGenCosineSine_and_li_case_G {S : Type*} [Semigroup S] {σ : S → S}
    {f g h μ Φ₀ k : S → ℂ} {c beta : ℂ}
    (hμ : IsSemigroupMultiplicative μ) (hμ_ne : μ ≠ 0) (hμ_even : starMap σ μ = μ)
    (hΦ₀_add : IsChiAdditive (0 : S → ℂ) Φ₀) (hΦ₀_ne : Φ₀ ≠ 0)
    (hΦ₀_even : starMap σ Φ₀ = Φ₀)
    (hk_odd : IsInvolutionOdd σ k) (hk_add : IsChiAdditive (0 : S → ℂ) k)
    (hc_ne : c ≠ 0)
    (hf : f = (c ^ 2) • μ - c • Φ₀ + k)
    (hg : g = ((c * beta * (2 - c * beta)) / 2) • μ + ((c * beta ^ 2) / 2) • Φ₀ -
      (beta ^ 2 / 2) • k)
    (hh : h = (c * (1 - c * beta)) • μ + (c * beta) • Φ₀ - beta • k) :
    IsGenCosineSine σ f g h ∧ LinearIndependent ℂ ![evenPart σ f, evenPart σ h] := by
  refine ⟨fun x y ↦ ?_, ?_⟩
  · have hμy : μ (σ y) = μ y := congrFun hμ_even y
    have hμxy : μ (x * σ y) = μ x * μ y := by rw [hμ x (σ y), hμy]
    have hΦxy : Φ₀ (x * σ y) = 0 := by simpa using hΦ₀_add.2 x (σ y)
    have hkxy : k (x * σ y) = 0 := by simpa using hk_add.2 x (σ y)
    have hfx : f x = c ^ 2 * μ x - c * Φ₀ x + k x := by rw [hf]; rfl
    have hfy : f y = c ^ 2 * μ y - c * Φ₀ y + k y := by rw [hf]; rfl
    have hgx : g x = (c * beta * (2 - c * beta)) / 2 * μ x +
        (c * beta ^ 2) / 2 * Φ₀ x - (beta ^ 2 / 2) * k x := by rw [hg]; rfl
    have hgy : g y = (c * beta * (2 - c * beta)) / 2 * μ y +
        (c * beta ^ 2) / 2 * Φ₀ y - (beta ^ 2 / 2) * k y := by rw [hg]; rfl
    have hhx : h x = c * (1 - c * beta) * μ x + c * beta * Φ₀ x - beta * k x := by rw [hh]; rfl
    have hhy : h y = c * (1 - c * beta) * μ y + c * beta * Φ₀ y - beta * k y := by rw [hh]; rfl
    have hfxy : f (x * σ y) = c ^ 2 * μ (x * σ y) - c * Φ₀ (x * σ y) + k (x * σ y) := by
      rw [hf]; rfl
    rw [hfxy, hμxy, hΦxy, hkxy, hfx, hfy, hgx, hgy, hhx, hhy]; ring
  · have hk_e : evenPart σ k = 0 := (evenPart_eq_zero_iff σ k).mpr hk_odd
    have hfe : evenPart σ f = (c ^ 2) • μ - c • Φ₀ := by
      simp only [hf, sub_eq_add_neg, evenPart_add, evenPart_neg, evenPart_smul,
        evenPart_of_starMap hμ_even, evenPart_of_starMap hΦ₀_even, hk_e, add_zero]
    have hhe : evenPart σ h = (c * (1 - c * beta)) • μ + (c * beta) • Φ₀ := by
      simp only [hh, sub_eq_add_neg, evenPart_add, evenPart_neg, evenPart_smul,
        evenPart_of_starMap hμ_even, evenPart_of_starMap hΦ₀_even, hk_e, smul_zero, neg_zero,
        add_zero]
    rw [hfe, hhe, Fintype.linearIndependent_iff]
    intro coeff hsum
    have hpt : ∀ x : S,
        coeff 0 * (c ^ 2 * μ x - c * Φ₀ x) +
          coeff 1 * (c * (1 - c * beta) * μ x + c * beta * Φ₀ x) = 0 := fun x ↦ by
      simpa [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using congrFun hsum x
    have he1 : -coeff 0 * c + coeff 1 * c * beta = 0 :=
      eq_zero_of_chiAdditive_smul_eq hΦ₀_add hΦ₀_ne hμ (isSemigroupMultiplicative_zero S ℂ)
        (-coeff 0 * c + coeff 1 * c * beta) (-(coeff 0 * c ^ 2 + coeff 1 * c * (1 - c * beta))) 0
        fun x ↦ by
          have hx := hpt x
          simp only [Pi.zero_apply, mul_zero, add_zero]
          linear_combination hx
    have he2 : coeff 0 * c ^ 2 + coeff 1 * c * (1 - c * beta) = 0 := by
      obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, μ x₀ ≠ 0 := by by_contra! h0; exact hμ_ne (funext h0)
      have hm : (coeff 0 * c ^ 2 + coeff 1 * c * (1 - c * beta)) * μ x₀ = 0 := by
        linear_combination hpt x₀ - Φ₀ x₀ * he1
      exact (mul_eq_zero.mp hm).resolve_right hx₀
    have hc1 : coeff 1 = 0 :=
      (mul_eq_zero.mp (show c * coeff 1 = 0 by linear_combination c * he1 + he2)).resolve_left hc_ne
    have hc0 : coeff 0 = 0 :=
      (mul_eq_zero.mp (show c * coeff 0 = 0 by
        linear_combination -he1 + c * beta * hc1)).resolve_left hc_ne
    intro i; fin_cases i <;> assumption

end ConverseHelpers

section MainTheorem

/-- **Theorem 4.3**: Let `S` be a semigroup equipped with an involutive
automorphism `σ`. A triple `(f, g, h)` of functions `S → ℂ` with `![evenPart σ f, evenPart σ h]`
linearly independent satisfies the generalized cosine–sine functional equation
`f (x * σ y) = f x * g y + g x * f y + h x * h y` if and only if `(f, g, h)` belongs to one of
the seven solution families `(A)–(G)` of `IsThm43Form`. -/
theorem thm_4_3 {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) (f g h : S → ℂ) :
    (IsGenCosineSine σ f g h ∧ LinearIndependent ℂ ![evenPart σ f, evenPart σ h]) ↔
    IsThm43Form σ f g h := by
  constructor
  · rintro ⟨heq, hli⟩
    rcases lem_3_7 hσ heq hli with
      ⟨hf_even, hg_even, hh_even, hcs⟩ |
      ⟨beta, hcs_e, hfo_sq, hge_beta, hgo_beta, hho_beta⟩ |
      ⟨beta, hl_odd_ne, hg_eq, hf_fac⟩
    · exact thm_4_3_case_A hli hf_even hg_even hh_even hcs
    · exact thm_4_3_case_B hσ hli hcs_e hfo_sq hge_beta hgo_beta hho_beta
    · exact thm_4_3_case_C hσ heq hli hl_odd_ne hg_eq hf_fac
  · rintro (had |
      ⟨δ, f₀, g₀, h₀, had, hf, hg, hh⟩ |
      ⟨Ψ₀, Φ₀, k, beta, _, _, hΨ₀_tw, hli_ΨΦ, hk_odd, hk_add, hf, hg, hh⟩ |
      ⟨μ, Φ₀, k, c, beta, hμ, hμ_ne, hμ_even, hΦ₀_add, hΦ₀_ne, hΦ₀_even,
        hk_odd, hk_add, hc_ne, hf, hg, hh⟩)
    · exact isGenCosineSine_and_li_of_isThm43FormAD had
    · obtain ⟨heq₀, hli₀⟩ := isGenCosineSine_and_li_of_isThm43FormAD had
      exact isGenCosineSine_and_li_shear heq₀ hli₀ hf hg hh
    · exact isGenCosineSine_and_li_case_F hΨ₀_tw hli_ΨΦ hk_odd hk_add hf hg hh
    · exact isGenCosineSine_and_li_case_G hμ hμ_ne hμ_even hΦ₀_add hΦ₀_ne hΦ₀_even
        hk_odd hk_add hc_ne hf hg hh

end MainTheorem

section Witnesses

/-- **Non-degenerate Monoid Witness**: On `Multiplicative (ℕ × ℕ)` with the non-trivial
coordinate-swap involutive automorphism `σ (a, b) = (b, a)`, the family-(A) triple
`f(a, b) = (a + b)^2 / 2`, `g(a, b) = 1`, `h(a, b) = a + b` satisfies `IsThm43Form`,
`IsGenCosineSine`, and `LinearIndependent ℂ ![evenPart σ f, evenPart σ h]`. -/
theorem thm_4_3_monoid_witness :
    ∃ (σ : Multiplicative (ℕ × ℕ) →ₙ* Multiplicative (ℕ × ℕ))
      (f g h : Multiplicative (ℕ × ℕ) → ℂ),
      Function.Involutive σ ∧ σ ≠ MulHom.id _ ∧
      IsGenCosineSine σ f g h ∧
      LinearIndependent ℂ ![evenPart σ f, evenPart σ h] ∧
      IsThm43Form σ f g h := by
  let σ : Multiplicative (ℕ × ℕ) →ₙ* Multiplicative (ℕ × ℕ) :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x).2, (Multiplicative.toAdd x).1)
      map_mul' := fun _ _ ↦ rfl }
  let φ : Multiplicative (ℕ × ℕ) → ℂ :=
    fun x ↦ ((Multiplicative.toAdd x).1 : ℂ) + ((Multiplicative.toAdd x).2 : ℂ)
  let ψ : Multiplicative (ℕ × ℕ) → ℂ := fun x ↦ φ x ^ 2 / 2
  let χ : Multiplicative (ℕ × ℕ) → ℂ := fun _ ↦ 1
  have hσ_inv : Function.Involutive σ := fun x ↦ by simp [σ]
  have hσ_ne : σ ≠ MulHom.id _ := fun h0 ↦ by
    have h1 := DFunLike.congr_fun h0 (Multiplicative.ofAdd (1, 0)); simp [σ] at h1
  have hform : IsThm43Form σ ψ χ φ :=
    Or.inl (Or.inl ⟨ψ, χ, φ,
      fun _ _ ↦ by simp [χ], rfl,
      ⟨fun _ _ ↦ by simp [χ], fun x y ↦ by simp [φ]; ring⟩,
      fun h0 ↦ by have h1 := congrFun h0 (Multiplicative.ofAdd (1, 0)); simp [φ] at h1,
      funext fun x ↦ by simp [φ, σ]; ring,
      ⟨⟨fun _ _ ↦ by simp [χ], fun x y ↦ by simp [φ]; ring⟩, fun x y ↦ by
        simp only [ψ, φ, χ, toAdd_mul, Prod.fst_add, Prod.snd_add, Nat.cast_add]; ring⟩,
      funext fun x ↦ by simp [ψ, φ, σ]; ring, rfl, rfl, rfl⟩)
  obtain ⟨heq, hli⟩ := (thm_4_3 hσ_inv ψ χ φ).mpr hform
  exact ⟨σ, ψ, χ, φ, hσ_inv, hσ_ne, heq, hli, hform⟩

/-- **Non-degenerate Semigroup Witness with Nonzero Odd Part**: On `Multiplicative (ℕ+ × ℕ+)`
with the non-trivial coordinate-swap involutive automorphism `σ (a, b) = (b, a)`, there exists a
family-(G) solution `(f, g, h)` with `oddPart σ f ≠ 0`, `IsGenCosineSine σ f g h`,
`LinearIndependent ℂ ![evenPart σ f, evenPart σ h]`, and `IsThm43Form σ f g h`. -/
theorem thm_4_3_semigroup_witness :
    ∃ (σ : Multiplicative (ℕ+ × ℕ+) →ₙ* Multiplicative (ℕ+ × ℕ+))
      (f g h : Multiplicative (ℕ+ × ℕ+) → ℂ),
      Function.Involutive σ ∧ σ ≠ MulHom.id _ ∧ oddPart σ f ≠ 0 ∧
      IsGenCosineSine σ f g h ∧
      LinearIndependent ℂ ![evenPart σ f, evenPart σ h] ∧
      IsThm43Form σ f g h := by
  let σ : Multiplicative (ℕ+ × ℕ+) →ₙ* Multiplicative (ℕ+ × ℕ+) :=
    { toFun := fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x).2, (Multiplicative.toAdd x).1)
      map_mul' := fun _ _ ↦ rfl }
  let μ : Multiplicative (ℕ+ × ℕ+) → ℂ :=
    fun x ↦ (2 : ℂ) ^ (((Multiplicative.toAdd x).1 : ℕ) + ((Multiplicative.toAdd x).2 : ℕ))
  let Φ₀ : Multiplicative (ℕ+ × ℕ+) → ℂ := fun x ↦
    if (Multiplicative.toAdd x).1 = 1 ∧ (Multiplicative.toAdd x).2 = 1 then 1 else 0
  let k : Multiplicative (ℕ+ × ℕ+) → ℂ := fun x ↦
    if (Multiplicative.toAdd x).1 = 1 ∧ (Multiplicative.toAdd x).2 = 2 then 1
    else if (Multiplicative.toAdd x).1 = 2 ∧ (Multiplicative.toAdd x).2 = 1 then -1
    else 0
  let f : Multiplicative (ℕ+ × ℕ+) → ℂ := (1 : ℂ) ^ 2 • μ - (1 : ℂ) • Φ₀ + k
  let g : Multiplicative (ℕ+ × ℕ+) → ℂ :=
    (((1 : ℂ) * 1 * (2 - 1 * 1)) / 2) • μ + (((1 : ℂ) * 1 ^ 2) / 2) • Φ₀ -
      ((1 : ℂ) ^ 2 / 2) • k
  let h : Multiplicative (ℕ+ × ℕ+) → ℂ :=
    ((1 : ℂ) * (1 - 1 * 1)) • μ + ((1 : ℂ) * 1) • Φ₀ - (1 : ℂ) • k
  have hσ_inv : Function.Involutive σ := fun x ↦ by simp [σ]
  have hσ_ne : σ ≠ MulHom.id _ := fun h0 ↦ by
    have h1 := DFunLike.congr_fun h0 (Multiplicative.ofAdd (1, 2)); simp [σ] at h1
  have hμ_mul : IsSemigroupMultiplicative μ := fun x y ↦ by
    simp only [μ, toAdd_mul, Prod.fst_add, Prod.snd_add, PNat.add_coe, pow_add]; ring
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 (Multiplicative.ofAdd (1, 1)); norm_num [μ] at h1
  have hμ_even : starMap σ μ = μ := funext fun x ↦ by
    change (2 : ℂ) ^ (((Multiplicative.toAdd x).2 : ℕ) + ((Multiplicative.toAdd x).1 : ℕ)) =
      (2 : ℂ) ^ (((Multiplicative.toAdd x).1 : ℕ) + ((Multiplicative.toAdd x).2 : ℕ))
    rw [add_comm]
  have hΦ₀_add : IsChiAdditive (0 : Multiplicative (ℕ+ × ℕ+) → ℂ) Φ₀ :=
    ⟨isSemigroupMultiplicative_zero _ _, fun x y ↦ by
      have hge2 : (Multiplicative.toAdd (x * y)).1 ≠ 1 := fun h1 ↦ by
        have h1' : (((Multiplicative.toAdd (x * y)).1 : ℕ+) : ℕ) = 1 := congrArg PNat.val h1
        have hp := (Multiplicative.toAdd x).1.pos; have hq := (Multiplicative.toAdd y).1.pos
        simp only [toAdd_mul, Prod.fst_add, PNat.add_coe] at h1'; omega
      simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero, Φ₀, hge2, false_and, ↓reduceIte]⟩
  have hΦ₀_ne : Φ₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 (Multiplicative.ofAdd (1, 1)); simp [Φ₀] at h1
  have hΦ₀_even : starMap σ Φ₀ = Φ₀ := funext fun x ↦ by
    change (if (Multiplicative.toAdd x).2 = 1 ∧ (Multiplicative.toAdd x).1 = 1 then
      (1 : ℂ) else 0) =
      if (Multiplicative.toAdd x).1 = 1 ∧ (Multiplicative.toAdd x).2 = 1 then 1 else 0
    simp only [and_comm]
  have hk_odd : IsInvolutionOdd σ k := fun x ↦ by
    change (if (Multiplicative.toAdd x).2 = 1 ∧ (Multiplicative.toAdd x).1 = 2 then (1 : ℂ)
      else if (Multiplicative.toAdd x).2 = 2 ∧ (Multiplicative.toAdd x).1 = 1 then -1 else 0) =
      -(if (Multiplicative.toAdd x).1 = 1 ∧ (Multiplicative.toAdd x).2 = 2 then (1 : ℂ)
        else if (Multiplicative.toAdd x).1 = 2 ∧ (Multiplicative.toAdd x).2 = 1 then -1 else 0)
    by_cases h12 : (Multiplicative.toAdd x).1 = 1 ∧ (Multiplicative.toAdd x).2 = 2
    · simp [h12.1, h12.2]
    · by_cases h21 : (Multiplicative.toAdd x).1 = 2 ∧ (Multiplicative.toAdd x).2 = 1
      · simp [h21.1, h21.2]
      · have h12' : ¬((Multiplicative.toAdd x).2 = 1 ∧ (Multiplicative.toAdd x).1 = 2) :=
          fun ⟨ha, hb⟩ ↦ h21 ⟨hb, ha⟩
        have h21' : ¬((Multiplicative.toAdd x).2 = 2 ∧ (Multiplicative.toAdd x).1 = 1) :=
          fun ⟨ha, hb⟩ ↦ h12 ⟨hb, ha⟩
        simp [h12, h21, h12', h21']
  have hk_add : IsChiAdditive (0 : Multiplicative (ℕ+ × ℕ+) → ℂ) k :=
    ⟨isSemigroupMultiplicative_zero _ _, fun x y ↦ by
      have hn1 : (Multiplicative.toAdd (x * y)).1 ≠ 1 := fun h1 ↦ by
        have h1' : (((Multiplicative.toAdd (x * y)).1 : ℕ+) : ℕ) = 1 := congrArg PNat.val h1
        have hp := (Multiplicative.toAdd x).1.pos; have hq := (Multiplicative.toAdd y).1.pos
        simp only [toAdd_mul, Prod.fst_add, PNat.add_coe] at h1'; omega
      have hn2 : (Multiplicative.toAdd (x * y)).2 ≠ 1 := fun h1 ↦ by
        have h1' : (((Multiplicative.toAdd (x * y)).2 : ℕ+) : ℕ) = 1 := congrArg PNat.val h1
        have hp := (Multiplicative.toAdd x).2.pos; have hq := (Multiplicative.toAdd y).2.pos
        simp only [toAdd_mul, Prod.snd_add, PNat.add_coe] at h1'; omega
      simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero, k, hn1, hn2, false_and, and_false,
        ↓reduceIte]⟩
  have hform : IsThm43Form σ f g h :=
    Or.inr (Or.inr (Or.inr ⟨μ, Φ₀, k, 1, 1, hμ_mul, hμ_ne, hμ_even,
      hΦ₀_add, hΦ₀_ne, hΦ₀_even, hk_odd, hk_add, one_ne_zero, rfl, rfl, rfl⟩))
  obtain ⟨heq, hli⟩ := (thm_4_3 hσ_inv f g h).mpr hform
  have hfo_ne : oddPart σ f ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 (Multiplicative.ofAdd (1, 2)); simp [f, σ, μ, Φ₀, k, oddPart_apply] at h1
  exact ⟨σ, f, g, h, hσ_inv, hσ_ne, hfo_ne, heq, hli, hform⟩

end Witnesses

end Papers.arxiv_2312_05285
