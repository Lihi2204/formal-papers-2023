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

public import PaperLib.Analysis.FunctionalEquation.SemigroupCharacterExt
public import PaperLib.Analysis.FunctionalEquation.SemigroupSine
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Definitions and Preliminary Properties for the Generalized Cosine–Sine Equation

Formalizes Section 2 (notations and terminology) and Section 3 of Omar Ajebbar and Elhoucien
Elqorachi, *A generalization of
the Cosine-Sine functional equation on a semigroup*, `arXiv:2312.05285v1`.

## Main declarations

- `Papers.arxiv_2312_05285.mulSquareSet`, `Papers.arxiv_2312_05285.EqOnMulSquare`:
  the product set $S^2 = \{xy \mid x, y \in S\}$ and vanishing on $S^2$.
- `Papers.arxiv_2312_05285.starMap`, `Papers.arxiv_2312_05285.evenPart`,
  `Papers.arxiv_2312_05285.oddPart`:
  involution pullback $f^* = f \circ \sigma$ and even/odd parts $f^e, f^o$.
- `Papers.arxiv_2312_05285.IsGenCosineSine`:
  the generalized cosine–sine functional equation
  $f(x\sigma(y)) = f(x)g(y) + g(x)f(y) + h(x)h(y)$.
- `Papers.arxiv_2312_05285.prop_3_1`:
  vanishing of $\chi$-additive linear combinations of multiplicative functions.
- `Papers.arxiv_2312_05285.lem_3_3_evenPart_central`,
  `Papers.arxiv_2312_05285.lem_3_3_oddPart_skew`,
  `Papers.arxiv_2312_05285.lem_3_3_oddPart_triple_eq_zero`,
  `Papers.arxiv_2312_05285.lem_3_3_oddPart_eq`,
  `Papers.arxiv_2312_05285.lem_3_3_evenPart_eq`:
  parity and symmetry identities for solutions of.
- `Papers.arxiv_2312_05285.lem_3_4_odd_solution`:
  classification of solutions with odd non-zero first component $f$.

## Source correspondence

- `A_generalization_of_cosine-sine.tex` (`arXiv:2312.05285v1`):
  - Section 2 (`Notations and terminology`, lines 87–100): `mulSquareSet`, `EqOnMulSquare`,
    `starMap`, `evenPart`, `oddPart`, `IsGenCosineSine`.
  - Section 3.1, `\label{prop001}` (lines 102–115): `prop_3_1`.
  - Section 3.2, `\label{lem0}` (lines 130–151): `lem_3_3_evenPart_central`,
    `lem_3_3_oddPart_skew`, `lem_3_3_oddPart_triple_eq_zero`, `lem_3_3_oddPart_eq`,
    `lem_3_3_evenPart_eq`.
  - Section 3.2, `\label{lem1}` (lines 152–168): `lem_3_4_odd_solution`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_05285

open Function

section Notations

/-- The product subset $S^2 = \{xy \mid x, y \in S\}$ of a magma `S`. -/
def mulSquareSet (S : Type*) [Mul S] : Set S :=
  {z : S | ∃ x y : S, z = x * y}

/-- Membership characterization for `mulSquareSet`. -/
@[simp]
theorem mem_mulSquareSet_iff {S : Type*} [Mul S] (z : S) :
    z ∈ mulSquareSet S ↔ ∃ x y : S, z = x * y :=
  Iff.rfl

/-- A function `f : S → R` vanishes on $S^2$ (`f = 0` on $S^2$) if `f (x * y) = 0` for all
`x, y : S`. -/
def EqOnMulSquare {S R : Type*} [Mul S] [Zero R] (f : S → R) : Prop :=
  ∀ x y : S, f (x * y) = 0

/-- Definitional equality for `EqOnMulSquare`. -/
theorem eqOnMulSquare_def {S R : Type*} [Mul S] [Zero R] (f : S → R) :
    EqOnMulSquare f = ∀ x y : S, f (x * y) = 0 :=
  rfl

/-- Characterization of `EqOnMulSquare`. -/
@[simp, grind =]
theorem eqOnMulSquare_iff {S R : Type*} [Mul S] [Zero R] (f : S → R) :
    EqOnMulSquare f ↔ ∀ x y : S, f (x * y) = 0 :=
  Iff.rfl

/-- Pullback $f^* = f \circ \sigma$ along `σ : S → S`. -/
def starMap {S α : Type*} (σ : S → S) (f : S → α) : S → α :=
  f ∘ σ

/-- Evaluation lemma for `starMap`. -/
@[simp]
theorem starMap_apply {S α : Type*} (σ : S → S) (f : S → α) (x : S) :
    starMap σ f x = f (σ x) :=
  rfl

/-- Double pullback along an involution recovers the original function. -/
@[simp]
theorem starMap_starMap {S α : Type*} {σ : S → S} (hσ : Function.Involutive σ) (f : S → α) :
    starMap σ (starMap σ f) = f := by
  ext x
  simp [hσ x]

/-- Pullback of a multiplicative map along a semigroup endomorphism is multiplicative. -/
theorem IsSemigroupMultiplicative.starMap {S R : Type*} [Mul S] [Mul R] {σ : S →ₙ* S}
    {m : S → R} (hm : IsSemigroupMultiplicative m) :
    IsSemigroupMultiplicative (starMap σ m) :=
  hm.comp_mulHom σ

/-- Pullback of a `χ`-additive map along a semigroup endomorphism is `χ^*`-additive. -/
theorem IsChiAdditive.starMap {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    {σ : S →ₙ* S} {χ φ : S → R} (h : IsChiAdditive χ φ) :
    IsChiAdditive (starMap σ χ) (starMap σ φ) :=
  h.comp_mulHom σ

/-- The even part $f^e = (f + f^*) / 2$ of `f : S → ℂ` with respect to `σ : S → S`. -/
noncomputable def evenPart {S : Type*} (σ : S → S) (f : S → ℂ) : S → ℂ :=
  involutionEvenPart σ f

/-- Evaluation lemma for `evenPart`. -/
@[simp]
theorem evenPart_apply {S : Type*} (σ : S → S) (f : S → ℂ) (x : S) :
    evenPart σ f x = (f x + f (σ x)) / 2 :=
  rfl

/-- The odd part $f^o = (f - f^*) / 2$ of `f : S → ℂ` with respect to `σ : S → S`. -/
noncomputable def oddPart {S : Type*} (σ : S → S) (f : S → ℂ) : S → ℂ :=
  involutionOddPart σ f

/-- Evaluation lemma for `oddPart`. -/
@[simp]
theorem oddPart_apply {S : Type*} (σ : S → S) (f : S → ℂ) (x : S) :
    oddPart σ f x = (f x - f (σ x)) / 2 :=
  rfl

/-- Decomposition `f x = evenPart σ f x + oddPart σ f x`. -/
theorem evenPart_add_oddPart {S : Type*} (σ : S → S) (f : S → ℂ) (x : S) :
    evenPart σ f x + oddPart σ f x = f x :=
  involutionEvenPart_add_involutionOddPart σ f x

/-- Function-level decomposition `evenPart σ f + oddPart σ f = f`. -/
@[simp]
theorem evenPart_add_oddPart_fun {S : Type*} (σ : S → S) (f : S → ℂ) :
    evenPart σ f + oddPart σ f = f :=
  funext (evenPart_add_oddPart σ f)

/-- Reflected decomposition `evenPart σ f x - oddPart σ f x = f (σ x)`. -/
theorem evenPart_sub_oddPart {S : Type*} (σ : S → S) (f : S → ℂ) (x : S) :
    evenPart σ f x - oddPart σ f x = f (σ x) :=
  involutionEvenPart_sub_involutionOddPart σ f x

/-- The even part with respect to an involution is `σ`-even. -/
theorem isInvolutionEven_evenPart {S : Type*} {σ : S → S} (hσ : Function.Involutive σ)
    (f : S → ℂ) :
    IsInvolutionEven σ (evenPart σ f) :=
  isInvolutionEven_involutionEvenPart hσ f

/-- The odd part with respect to an involution is `σ`-odd. -/
theorem isInvolutionOdd_oddPart {S : Type*} {σ : S → S} (hσ : Function.Involutive σ)
    (f : S → ℂ) :
    IsInvolutionOdd σ (oddPart σ f) :=
  isInvolutionOdd_involutionOddPart hσ f

/-- `evenPart σ 0 = 0`. -/
@[simp]
theorem evenPart_zero {S : Type*} (σ : S → S) :
    evenPart σ (0 : S → ℂ) = 0 :=
  involutionEvenPart_zero σ

/-- `oddPart σ 0 = 0`. -/
@[simp]
theorem oddPart_zero {S : Type*} (σ : S → S) :
    oddPart σ (0 : S → ℂ) = 0 :=
  involutionOddPart_zero σ

/-- `evenPart σ (f + g) = evenPart σ f + evenPart σ g`. -/
@[simp]
theorem evenPart_add {S : Type*} (σ : S → S) (f g : S → ℂ) :
    evenPart σ (f + g) = evenPart σ f + evenPart σ g :=
  involutionEvenPart_add σ f g

/-- `oddPart σ (f + g) = oddPart σ f + oddPart σ g`. -/
@[simp]
theorem oddPart_add {S : Type*} (σ : S → S) (f g : S → ℂ) :
    oddPart σ (f + g) = oddPart σ f + oddPart σ g :=
  involutionOddPart_add σ f g

/-- `evenPart σ (c • f) = c • evenPart σ f`. -/
@[simp]
theorem evenPart_smul {S : Type*} (σ : S → S) (c : ℂ) (f : S → ℂ) :
    evenPart σ (c • f) = c • evenPart σ f :=
  involutionEvenPart_smul σ c f

/-- `oddPart σ (c • f) = c • oddPart σ f`. -/
@[simp]
theorem oddPart_smul {S : Type*} (σ : S → S) (c : ℂ) (f : S → ℂ) :
    oddPart σ (c • f) = c • oddPart σ f :=
  involutionOddPart_smul σ c f

/-- `evenPart σ f = f ↔ IsInvolutionEven σ f`. -/
@[simp]
theorem evenPart_eq_self_iff {S : Type*} (σ : S → S) (f : S → ℂ) :
    evenPart σ f = f ↔ IsInvolutionEven σ f :=
  involutionEvenPart_eq_self_iff σ f

/-- `oddPart σ f = f ↔ IsInvolutionOdd σ f`. -/
@[simp]
theorem oddPart_eq_self_iff {S : Type*} (σ : S → S) (f : S → ℂ) :
    oddPart σ f = f ↔ IsInvolutionOdd σ f :=
  involutionOddPart_eq_self_iff σ f

/-- `evenPart σ f = 0 ↔ IsInvolutionOdd σ f`. -/
@[simp]
theorem evenPart_eq_zero_iff {S : Type*} (σ : S → S) (f : S → ℂ) :
    evenPart σ f = 0 ↔ IsInvolutionOdd σ f :=
  involutionEvenPart_eq_zero_iff σ f

/-- `oddPart σ f = 0 ↔ IsInvolutionEven σ f`. -/
@[simp]
theorem oddPart_eq_zero_iff {S : Type*} (σ : S → S) (f : S → ℂ) :
    oddPart σ f = 0 ↔ IsInvolutionEven σ f :=
  involutionOddPart_eq_zero_iff σ f

/-- A triple `(f, g, h)` of functions `S → R` solves the **generalized cosine–sine functional
equation** with respect to `σ : S → S` if
`f (x * σ y) = f x * g y + g x * f y + h x * h y` for all `x, y : S`. -/
def IsGenCosineSine {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (σ : S → S) (f g h : S → R) : Prop :=
  ∀ x y : S, f (x * σ y) = f x * g y + g x * f y + h x * h y

/-- Definitional equality for `IsGenCosineSine`. -/
theorem isGenCosineSine_def {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (σ : S → S) (f g h : S → R) :
    IsGenCosineSine σ f g h = ∀ x y : S, f (x * σ y) = f x * g y + g x * f y + h x * h y :=
  rfl

/-- Characterization of `IsGenCosineSine`. -/
@[simp, grind =]
theorem isGenCosineSine_iff {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    (σ : S → S) (f g h : S → R) :
    IsGenCosineSine σ f g h ↔ ∀ x y : S, f (x * σ y) = f x * g y + g x * f y + h x * h y :=
  Iff.rfl

/-- Pointwise congruence for `IsGenCosineSine`. -/
theorem isGenCosineSine_congr {S R : Type*} [Mul S] [NonUnitalNonAssocSemiring R]
    {σ₁ σ₂ : S → S} {f₁ f₂ g₁ g₂ h₁ h₂ : S → R}
    (hσ : ∀ x : S, σ₁ x = σ₂ x) (hf : ∀ x : S, f₁ x = f₂ x)
    (hg : ∀ x : S, g₁ x = g₂ x) (hh : ∀ x : S, h₁ x = h₂ x) :
    IsGenCosineSine σ₁ f₁ g₁ h₁ ↔ IsGenCosineSine σ₂ f₂ g₂ h₂ := by
  simp only [isGenCosineSine_iff, hσ, hf, hg, hh]

end Notations

section PreliminaryResults

/-- **Proposition 3.1**: If `φ : S → ℂ` is `χ`-additive on a semigroup `S`
and equals a finite linear combination of multiplicative functions, then `φ = 0`. -/
theorem prop_3_1 {ι S : Type*} [Semigroup S] {χ φ : S → ℂ}
    (hφ : IsChiAdditive χ φ) (s : Finset ι) (c : ι → ℂ) (ψ : ι → S → ℂ)
    (hψ : ∀ j ∈ s, IsSemigroupMultiplicative (ψ j))
    (heq : ∀ x : S, φ x = ∑ j ∈ s, c j * ψ j x) :
    φ = 0 :=
  hφ.eq_zero_of_eq_sum_isSemigroupMultiplicative s c ψ hψ heq

/-- **Lemma 3.3(1)**: For any solution `(f, g, h)` of, the even
part `evenPart σ f` is central (`f^e (x * y) = f^e (y * x)`). -/
theorem lem_3_3_evenPart_central {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} (heq : IsGenCosineSine σ f g h) :
    IsCentralMap (evenPart σ f) := by
  have hsymm : ∀ u v : S, f (u * σ v) = f (v * σ u) := fun u v ↦ by
    rw [heq u v, heq v u]
    ring
  have hstar_comm : ∀ x y : S, f (σ (x * y)) = f (y * x) := fun x y ↦ by
    calc
      f (σ (x * y)) = f (σ x * σ y) := by rw [map_mul]
      _ = f (y * σ (σ x)) := hsymm (σ x) y
      _ = f (y * x) := by rw [hσ x]
  intro x y
  simp only [evenPart_apply, hstar_comm x y, hstar_comm y x, add_comm]

/-- **Lemma 3.3(2)**: For any solution `(f, g, h)` of, the odd
part satisfies `f^o (x * y) = -f^o (y * x)` for all `x, y : S`. -/
theorem lem_3_3_oddPart_skew {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} (heq : IsGenCosineSine σ f g h) (x y : S) :
    oddPart σ f (x * y) = -oddPart σ f (y * x) := by
  have hsymm : ∀ u v : S, f (u * σ v) = f (v * σ u) := fun u v ↦ by
    rw [heq u v, heq v u]
    ring
  have hstar_comm : ∀ u v : S, f (σ (u * v)) = f (v * u) := fun u v ↦ by
    calc
      f (σ (u * v)) = f (σ u * σ v) := by rw [map_mul]
      _ = f (v * σ (σ u)) := hsymm (σ u) v
      _ = f (v * u) := by rw [hσ u]
  simp only [oddPart_apply, hstar_comm x y, hstar_comm y x]
  ring

/-- **Lemma 3.3(3)**: For any solution `(f, g, h)` of, the odd
part vanishes on all triple products: `f^o (x * y * z) = 0` for all `x, y, z : S`. -/
theorem lem_3_3_oddPart_triple_eq_zero {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} (heq : IsGenCosineSine σ f g h) (x y z : S) :
    oddPart σ f (x * y * z) = 0 := by
  have hsk := lem_3_3_oddPart_skew hσ heq
  have h1 : oddPart σ f (x * (y * z)) = -oddPart σ f (y * z * x) := hsk x (y * z)
  have h2 : oddPart σ f (y * (z * x)) = -oddPart σ f (z * x * y) := hsk y (z * x)
  have h3 : oddPart σ f (z * (x * y)) = -oddPart σ f (x * y * z) := hsk z (x * y)
  rw [← mul_assoc] at h1 h2 h3
  have htwo : (2 : ℂ) * oddPart σ f (x * y * z) = 0 := by
    linear_combination h1 - h2 + h3
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- **Lemma 3.3(4), Equation (2)**: Parity identity for `f^o`. -/
theorem lem_3_3_oddPart_eq {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} (heq : IsGenCosineSine σ f g h) (x y : S) :
    oddPart σ f (x * y) + oddPart σ f (x * σ y) =
      2 * oddPart σ f x * evenPart σ g y +
      2 * oddPart σ g x * evenPart σ f y +
      2 * oddPart σ h x * evenPart σ h y := by
  have h1 := heq x y
  have h4 : f (σ (x * σ y)) = f (σ x) * g (σ y) + g (σ x) * f (σ y) + h (σ x) * h (σ y) := by
    have h4' := heq (σ x) (σ y)
    rw [hσ y] at h4'
    rw [map_mul, hσ y]
    exact h4'
  have h5 : f (x * y) = f x * g (σ y) + g x * f (σ y) + h x * h (σ y) := by
    simpa [hσ y] using heq x (σ y)
  have h6 : f (σ (x * y)) = f (σ x) * g y + g (σ x) * f y + h (σ x) * h y := by
    rw [map_mul]
    exact heq (σ x) y
  simp only [oddPart_apply, evenPart_apply]
  linear_combination (h1 - h4 + h5 - h6) / 2

/-- **Lemma 3.3(4), Equation (3)**: Parity identity for `f^e`. -/
theorem lem_3_3_evenPart_eq {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} (heq : IsGenCosineSine σ f g h) (x y : S) :
    evenPart σ f (x * y) + evenPart σ f (x * σ y) =
      2 * evenPart σ f x * evenPart σ g y +
      2 * evenPart σ g x * evenPart σ f y +
      2 * evenPart σ h x * evenPart σ h y := by
  have h1 := heq x y
  have h4 : f (σ (x * σ y)) = f (σ x) * g (σ y) + g (σ x) * f (σ y) + h (σ x) * h (σ y) := by
    have h4' := heq (σ x) (σ y)
    rw [hσ y] at h4'
    rw [map_mul, hσ y]
    exact h4'
  have h5 : f (x * y) = f x * g (σ y) + g x * f (σ y) + h x * h (σ y) := by
    simpa [hσ y] using heq x (σ y)
  have h6 : f (σ (x * y)) = f (σ x) * g y + g (σ x) * f y + h (σ x) * h y := by
    rw [map_mul]
    exact heq (σ x) y
  simp only [evenPart_apply]
  linear_combination (h1 + h4 + h5 + h6) / 2

/-- **Lemma 3.4**: Let `(f, g, h)` be a solution of such that
`f ≠ 0` and `f` is `σ`-odd. Then `g` and `h` are `σ`-odd, `f` vanishes on $S^2$, and there
exists `c : ℂ` such that `g = (-(c ^ 2 / 2)) • f` and `h = c • f`. -/
theorem lem_3_4_odd_solution {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {f g h : S → ℂ} (heq : IsGenCosineSine σ f g h)
    (hf_ne : f ≠ 0) (hf_odd : IsInvolutionOdd σ f) :
    IsInvolutionOdd σ g ∧ IsInvolutionOdd σ h ∧ EqOnMulSquare f ∧
      ∃ c : ℂ, g = (-(c ^ 2 / 2)) • f ∧ h = c • f := by
  have hfe : evenPart σ f = 0 := (evenPart_eq_zero_iff σ f).mpr hf_odd
  have hfo : oddPart σ f = f := (oddPart_eq_self_iff σ f).mpr hf_odd
  have hhe_mul : ∀ x y : S, evenPart σ h x * evenPart σ h y = 0 := by
    intro x y
    have h3 := lem_3_3_evenPart_eq hσ heq x y
    rw [hfe] at h3
    simp only [Pi.zero_apply, zero_mul, mul_zero, add_zero, zero_add] at h3
    have hprod : evenPart σ h x * evenPart σ h y = 0 := by linear_combination -h3 / 2
    exact hprod
  have hhe : evenPart σ h = 0 := by
    ext x
    exact mul_self_eq_zero.mp (hhe_mul x x)
  have hh_odd : IsInvolutionOdd σ h := (evenPart_eq_zero_iff σ h).mp hhe
  have heq8 : ∀ x y : S, f (x * y) + f (x * σ y) = 2 * f x * evenPart σ g y := by
    intro x y
    have h2 := lem_3_3_oddPart_eq hσ heq x y
    rw [hfo, hfe, hhe] at h2
    simpa only [Pi.zero_apply, mul_zero, add_zero] using h2
  have heq7 : ∀ x y : S, f (x * σ y) = f x * evenPart σ g y + evenPart σ g x * f y := by
    intro x y
    have hxy := heq8 x y
    have hyx := heq8 y x
    have hsk := lem_3_3_oddPart_skew hσ heq x y
    rw [hfo] at hsk
    have hσxy : f (σ y * x) = -f (y * σ x) := by
      have h1 := hf_odd (y * σ x)
      rw [map_mul, hσ x] at h1
      exact h1
    have hsk2 := lem_3_3_oddPart_skew hσ heq x (σ y)
    rw [hfo] at hsk2
    linear_combination (hxy + hyx - hsk - hσxy + hsk2) / 2
  have hge_prod : ∀ x y z : S, f (x * y) * evenPart σ g z + evenPart σ g (x * y) * f z = 0 := by
    intro x y z
    have h7 := heq7 (x * y) z
    have h3 := lem_3_3_oddPart_triple_eq_zero hσ heq x y (σ z)
    rw [hfo] at h3
    linear_combination h3 - h7
  have hge_zero : evenPart σ g = 0 := by
    by_cases hmul0 : ∀ x y : S, f (x * y) = 0
    · by_cases hge0 : evenPart σ g = 0
      · exact hge0
      · exfalso
        have hex_g : ∃ z₀ : S, evenPart σ g z₀ ≠ 0 := by
          by_contra! h0; exact hge0 (funext h0)
        obtain ⟨z₀, hz₀⟩ := hex_g
        have hex_f : ∃ x₀ : S, f x₀ ≠ 0 := by
          by_contra! h0; exact hf_ne (funext h0)
        obtain ⟨x₀, hx₀⟩ := hex_f
        have h8 := heq8 x₀ z₀
        rw [hmul0 x₀ z₀, hmul0 x₀ (σ z₀), add_zero] at h8
        have hp := (mul_eq_zero.mp h8.symm).resolve_left (mul_ne_zero two_ne_zero hx₀)
        exact mul_ne_zero hx₀ hz₀ (mul_eq_zero.mpr (Or.inr hp))
    · push Not at hmul0
      obtain ⟨x₀, y₀, hx₀y₀⟩ := hmul0
      let α : ℂ := -(evenPart σ g (x₀ * y₀) / f (x₀ * y₀))
      have hge_eq : evenPart σ g = α • f := by
        ext z
        have h1 := hge_prod x₀ y₀ z
        dsimp only [α, Pi.smul_apply, smul_eq_mul]
        field_simp [hx₀y₀]
        linear_combination h1
      have hα_zero : α = 0 := by
        have heven : IsInvolutionEven σ (evenPart σ g) := isInvolutionEven_evenPart hσ g
        have hodd : IsInvolutionOdd σ (evenPart σ g) := by
          rw [hge_eq]
          exact hf_odd.smul α
        have hzero : evenPart σ g = 0 :=
          eq_zero_of_isInvolutionEven_of_isInvolutionOdd heven hodd
        have hval := congrFun hzero (x₀ * y₀)
        rw [hge_eq, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
        exact (mul_eq_zero.mp hval).resolve_right hx₀y₀
      rw [hge_eq, hα_zero, zero_smul]
  have hg_odd : IsInvolutionOdd σ g := (evenPart_eq_zero_iff σ g).mp hge_zero
  have hf_mul_zero : EqOnMulSquare f := by
    intro x y
    have h7 := heq7 x (σ y)
    rw [hσ y, hge_zero] at h7
    simpa only [Pi.zero_apply, mul_zero, zero_mul, add_zero] using h7
  have heq9 : ∀ x y : S, f x * g y + g x * f y = -(h x * h y) := by
    intro x y
    have h1 := heq x (σ y)
    rw [hσ y, hf_mul_zero x y, hf_odd y, hg_odd y, hh_odd y] at h1
    linear_combination h1
  refine ⟨hg_odd, hh_odd, hf_mul_zero, ?_⟩
  by_cases hh_zero : h = 0
  · subst hh_zero
    refine ⟨0, ?_, by simp⟩
    have hfg : ∀ x y : S, f x * g y + g x * f y = 0 := fun x y ↦ by
      simpa using heq9 x y
    rcases eq_zero_of_mul_add_mul_symm_eq_zero hfg with h0 | hg0
    · exact absurd h0 hf_ne
    · simp [hg0]
  · have hex_f : ∃ x₀ : S, f x₀ ≠ 0 := by
      by_contra! h0; exact hf_ne (funext h0)
    obtain ⟨x₀, hx₀⟩ := hex_f
    have h00 := heq9 x₀ x₀
    have hgx₀ : 2 * f x₀ * g x₀ = -(h x₀ ^ 2) := by linear_combination h00
    have hhx₀ : h x₀ ≠ 0 := by
      intro hhx₀
      have hgx₀' : g x₀ = 0 := by
        have hm : (2 * f x₀) * g x₀ = 0 := by simpa [hhx₀] using hgx₀
        exact (mul_eq_zero.mp hm).resolve_left (mul_ne_zero two_ne_zero hx₀)
      apply hh_zero
      ext z
      have h0z := heq9 x₀ z
      rw [hhx₀, hgx₀', zero_mul, add_zero, zero_mul, neg_zero] at h0z
      have hgz : g z = 0 := (mul_eq_zero.mp h0z).resolve_left hx₀
      have hzz := heq9 z z
      rw [hgz, mul_zero, zero_mul, add_zero, zero_eq_neg] at hzz
      exact mul_self_eq_zero.mp hzz
    have hprop : ∀ y : S, f x₀ * h y = f y * h x₀ := by
      intro y
      by_cases hfy : f y = 0
      · have hyy := heq9 y y
        rw [hfy, zero_mul, mul_zero, add_zero, zero_eq_neg] at hyy
        have hhy0 : h y = 0 := mul_self_eq_zero.mp hyy
        rw [hfy, hhy0, mul_zero, zero_mul]
      · have h0y := heq9 x₀ y
        have hyy := heq9 y y
        have hgy : 2 * f y * g y = -(h y ^ 2) := by linear_combination hyy
        have hsq : (f x₀ * h y - f y * h x₀) * (f x₀ * h y - f y * h x₀) = 0 := by
          linear_combination
            -(2 * f x₀ * f y) * h0y + (f x₀ ^ 2) * hgy + (f y ^ 2) * hgx₀
        exact sub_eq_zero.mp (mul_self_eq_zero.mp hsq)
    let c : ℂ := h x₀ / f x₀
    have hh_eq : h = c • f := by
      ext y
      have hy := hprop y
      dsimp only [c, Pi.smul_apply, smul_eq_mul]
      field_simp [hx₀]
      linear_combination hy
    refine ⟨c, ?_, hh_eq⟩
    ext y
    have h0y := heq9 x₀ y
    rw [hh_eq] at h0y hgx₀
    simp only [Pi.smul_apply, smul_eq_mul] at h0y hgx₀ ⊢
    have hgx₀_c : g x₀ = -(c ^ 2 / 2) * f x₀ := by
      have hm : 2 * f x₀ * (g x₀ + (c ^ 2 / 2) * f x₀) = 0 := by linear_combination hgx₀
      have hp := (mul_eq_zero.mp hm).resolve_left (mul_ne_zero two_ne_zero hx₀)
      linear_combination hp
    rw [hgx₀_c] at h0y
    have hm : f x₀ * (g y + (c ^ 2 / 2) * f y) = 0 := by linear_combination h0y
    have hp := (mul_eq_zero.mp hm).resolve_left hx₀
    linear_combination hp

end PreliminaryResults

end Papers.arxiv_2312_05285
