module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danielle Bowerman, Nicholas Fleece, Matt
   Insall, "Introducing n-Magic Groups and Characterizing 3-Magic Finitely Generated Abelian
   Groups", arXiv:2308.01858 (v1), https://arxiv.org/abs/2308.01858v1
   (DOI: 10.32037/agta-2025-014). Original paper copyright (c) 2023 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2308_01858.AbelianSquares

import Mathlib.Tactic.FinCases

/-!
# Even-Order Obstructions and `C₄ × C₈` for `3`-Magic Abelian Groups

This module formalizes the infinite-family obstructions to `3`-magicness for even-order abelian
groups together with the `C₄ × C₈` witness from Section 2 of Danielle Bowerman, Nicholas Fleece,
and Matt Insall, *Introducing `n`-Magic Groups and Characterizing `3`-Magic Finitely Generated
Abelian Groups* (`arXiv:2308.01858v1`).

We first establish a general algebraic obstruction: if `E` is an abelian group of exponent dividing
`2` (`∀ x : E, x ^ 2 = 1`) and `H` is an abelian group in which any two elements `u, v : H` with
`u ^ 2 ≠ 1` and `v ^ 2 ≠ 1` satisfy `u = v` or `u = v⁻¹`, then `E × H` is not `3`-magic.
Specializing `H` to `Multiplicative (ZMod 4)` and `Multiplicative (ZMod 3)` rules out
`E × C₄`, `C₂ᵏ × C₄`, `E × C₃`, and `C₂ᵏ × C₃` for every `k : ℕ`. Finally, we verify that
`C₄ × C₈` is `3`-magic via the explicit centered normalized magic square of the paper.

## Main declarations

* `not_isMagic_three_prod_of_sq_eq_one`: if `E` has exponent dividing `2` and any two
  non-involution elements of `H` are equal or inverse to one another, then `E × H` is not
  `3`-magic.
* `not_isMagic_three_prod_zmod_four_of_sq_eq_one`,
  `not_isMagic_three_pi_zmod_two_prod_zmod_four`: `E × Multiplicative (ZMod 4)` (for `E` of
  exponent dividing `2`) and `(Fin k → Multiplicative (ZMod 2)) × Multiplicative (ZMod 4)` are
  not `3`-magic.
* `not_isMagic_three_prod_zmod_three_of_sq_eq_one`,
  `not_isMagic_three_pi_zmod_two_prod_zmod_three`: `E × Multiplicative (ZMod 3)` (for `E` of
  exponent dividing `2`) and `(Fin k → Multiplicative (ZMod 2)) × Multiplicative (ZMod 3)` are
  not `3`-magic.
* `c4c8Square`, `isMagicSquareWith_c4c8Square`,
  `isMagic_multiplicative_zmod_four_prod_eight_three`: explicit `3 × 3` magic square of magic
  product `1` in `Multiplicative (ZMod 4) × Multiplicative (ZMod 8)`.

## Source correspondence

* Shared algebraic obstruction underlying Propositions 2.17 and 2.18:
  `not_isMagic_three_prod_of_sq_eq_one`.
* Proposition 2.17: `not_isMagic_three_prod_zmod_four_of_sq_eq_one`,
  `not_isMagic_three_pi_zmod_two_prod_zmod_four`.
* Proposition 2.18: `not_isMagic_three_prod_zmod_three_of_sq_eq_one`,
  `not_isMagic_three_pi_zmod_two_prod_zmod_three`.
* Proposition 2.19: `c4c8Square`, `isMagicSquareWith_c4c8Square`,
  `isMagic_multiplicative_zmod_four_prod_eight_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_01858

private theorem inv_eq_self_of_sq_eq_one {G : Type*} [Group G] (hG : ∀ x : G, x ^ 2 = 1)
    (x : G) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using hG x)

private theorem sq_snd_ne_one_of_ne_inv {E H : Type*} [Group E] [Group H]
    (hE : ∀ x : E, x ^ 2 = 1) {x : E} {w : H} (hne : (x, w) ≠ (x, w)⁻¹) :
    w ^ 2 ≠ 1 := by
  intro hw
  apply hne
  ext
  · exact (inv_eq_self_of_sq_eq_one hE x).symm
  · exact (inv_eq_of_mul_eq_one_right (by simpa [sq] using hw)).symm

/-- If `E` is an abelian group in which every element satisfies `x ^ 2 = 1`, and `H` is an abelian
group in which any two elements `u, v : H` with `u ^ 2 ≠ 1` and `v ^ 2 ≠ 1` satisfy `u = v` or
`u = v⁻¹`, then `E × H` is not `3`-magic. -/
theorem not_isMagic_three_prod_of_sq_eq_one {E H : Type*} [CommGroup E] [CommGroup H]
    (hE : ∀ x : E, x ^ 2 = 1)
    (hH : ∀ u v : H, u ^ 2 ≠ 1 → v ^ 2 ≠ 1 → u = v ∨ u = v⁻¹) :
    ¬ IsMagic (E × H) 3 := by
  intro hMagic
  obtain ⟨⟨x₁, u⟩, ⟨x₂, v⟩, hinj⟩ :=
    isMagic_three_iff_exists_injective_centeredAbelianSquare.mp hMagic
  have h00_22 :
      centeredAbelianSquare (x₁, u) (x₂, v) 0 0 ≠
        centeredAbelianSquare (x₁, u) (x₂, v) 2 2 :=
    fun h ↦ absurd (hinj (a₁ := (0, 0)) (a₂ := (2, 2)) h) (by decide)
  rw [centeredAbelianSquare_zero_zero, centeredAbelianSquare_two_two] at h00_22
  have hu : u ^ 2 ≠ 1 := sq_snd_ne_one_of_ne_inv hE h00_22
  have h02_20 :
      centeredAbelianSquare (x₁, u) (x₂, v) 0 2 ≠
        centeredAbelianSquare (x₁, u) (x₂, v) 2 0 :=
    fun h ↦ absurd (hinj (a₁ := (0, 2)) (a₂ := (2, 0)) h) (by decide)
  rw [centeredAbelianSquare_zero_two, centeredAbelianSquare_two_zero] at h02_20
  have hv : v ^ 2 ≠ 1 := sq_snd_ne_one_of_ne_inv hE h02_20
  have hx₁ : x₁⁻¹ = x₁ := inv_eq_self_of_sq_eq_one hE x₁
  have hx₂ : x₂⁻¹ = x₂ := inv_eq_self_of_sq_eq_one hE x₂
  rcases hH u v hu hv with rfl | rfl
  · have h10_12 :
        centeredAbelianSquare (x₁, u) (x₂, u) 1 0 =
          centeredAbelianSquare (x₁, u) (x₂, u) 1 2 := by
      rw [centeredAbelianSquare_one_zero, centeredAbelianSquare_one_two]
      ext
      · simp [hx₁, hx₂]
      · simp
    exact absurd (hinj (a₁ := (1, 0)) (a₂ := (1, 2)) h10_12) (by decide)
  · have h01_21 :
        centeredAbelianSquare (x₁, v⁻¹) (x₂, v) 0 1 =
          centeredAbelianSquare (x₁, v⁻¹) (x₂, v) 2 1 := by
      rw [centeredAbelianSquare_zero_one, centeredAbelianSquare_two_one]
      ext
      · simp [hx₁, hx₂]
      · simp
    exact absurd (hinj (a₁ := (0, 1)) (a₂ := (2, 1)) h01_21) (by decide)

private theorem zmod_two_two_nsmul_eq_zero : ∀ a : ZMod 2, 2 • a = 0 := by
  decide

private theorem multiplicative_zmod_two_sq_eq_one (x : Multiplicative (ZMod 2)) : x ^ 2 = 1 :=
  Multiplicative.toAdd.injective (by simpa using zmod_two_two_nsmul_eq_zero x.toAdd)

private theorem sq_eq_one_pi_multiplicative_zmod_two (k : ℕ)
    (f : Fin k → Multiplicative (ZMod 2)) : f ^ 2 = 1 := by
  funext i
  exact multiplicative_zmod_two_sq_eq_one (f i)

private theorem eq_or_eq_inv_of_toAdd {A : Type*} [AddCommGroup A]
    (hA : ∀ a b : A, 2 • a ≠ 0 → 2 • b ≠ 0 → a = b ∨ a = -b)
    (u v : Multiplicative A) (hu : u ^ 2 ≠ 1) (hv : v ^ 2 ≠ 1) :
    u = v ∨ u = v⁻¹ := by
  have ha : 2 • u.toAdd ≠ 0 :=
    fun h0 ↦ hu (Multiplicative.toAdd.injective (by simpa using h0))
  have hb : 2 • v.toAdd ≠ 0 :=
    fun h0 ↦ hv (Multiplicative.toAdd.injective (by simpa using h0))
  exact (hA u.toAdd v.toAdd ha hb).imp
    (fun hab ↦ Multiplicative.toAdd.injective hab)
    (fun hab ↦ Multiplicative.toAdd.injective (by simpa using hab))

private theorem zmod_four_eq_or_eq_neg :
    ∀ a b : ZMod 4, 2 • a ≠ 0 → 2 • b ≠ 0 → a = b ∨ a = -b := by
  decide

private theorem zmod_three_eq_or_eq_neg :
    ∀ a b : ZMod 3, 2 • a ≠ 0 → 2 • b ≠ 0 → a = b ∨ a = -b := by
  decide

/-- For any abelian group `E` of exponent dividing `2`, the product group
`E × Multiplicative (ZMod 4)` is not `3`-magic. -/
theorem not_isMagic_three_prod_zmod_four_of_sq_eq_one {E : Type*} [CommGroup E]
    (hE : ∀ x : E, x ^ 2 = 1) :
    ¬ IsMagic (E × Multiplicative (ZMod 4)) 3 :=
  not_isMagic_three_prod_of_sq_eq_one hE
    (eq_or_eq_inv_of_toAdd zmod_four_eq_or_eq_neg)

/-- For every natural number `k`, the group
`(Fin k → Multiplicative (ZMod 2)) × Multiplicative (ZMod 4)` is not `3`-magic. -/
theorem not_isMagic_three_pi_zmod_two_prod_zmod_four (k : ℕ) :
    ¬ IsMagic ((Fin k → Multiplicative (ZMod 2)) × Multiplicative (ZMod 4)) 3 :=
  not_isMagic_three_prod_zmod_four_of_sq_eq_one
    (sq_eq_one_pi_multiplicative_zmod_two k)

/-- For any abelian group `E` of exponent dividing `2`, the product group
`E × Multiplicative (ZMod 3)` is not `3`-magic. -/
theorem not_isMagic_three_prod_zmod_three_of_sq_eq_one {E : Type*} [CommGroup E]
    (hE : ∀ x : E, x ^ 2 = 1) :
    ¬ IsMagic (E × Multiplicative (ZMod 3)) 3 :=
  not_isMagic_three_prod_of_sq_eq_one hE
    (eq_or_eq_inv_of_toAdd zmod_three_eq_or_eq_neg)

/-- For every natural number `k`, the group
`(Fin k → Multiplicative (ZMod 2)) × Multiplicative (ZMod 3)` is not `3`-magic. -/
theorem not_isMagic_three_pi_zmod_two_prod_zmod_three (k : ℕ) :
    ¬ IsMagic ((Fin k → Multiplicative (ZMod 2)) × Multiplicative (ZMod 3)) 3 :=
  not_isMagic_three_prod_zmod_three_of_sq_eq_one
    (sq_eq_one_pi_multiplicative_zmod_two k)

/-! ### Explicit `3 × 3` magic square in `C₄ × C₈` -/

/-- The explicit `3 × 3` centered normalized magic square in
`Multiplicative (ZMod 4) × Multiplicative (ZMod 8)` with rows `(y, x³ y⁶, x y)`, `(x, 1, x³)`,
and `(x³ y⁷, x y², y⁷)`, where `x = (1, 0)` and `y = (0, 1)`. -/
def c4c8Square : Matrix (Fin 3) (Fin 3) (Multiplicative (ZMod 4) × Multiplicative (ZMod 8)) :=
  centeredAbelianSquare
    (Multiplicative.ofAdd (0 : ZMod 4), Multiplicative.ofAdd (1 : ZMod 8))
    (Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd (1 : ZMod 8))

theorem c4c8Square_def :
    c4c8Square =
      centeredAbelianSquare
        (Multiplicative.ofAdd (0 : ZMod 4), Multiplicative.ofAdd (1 : ZMod 8))
        (Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd (1 : ZMod 8)) := by
  rfl

private def c4c8AddCoords (i j : Fin 3) : ZMod 4 × ZMod 8 :=
  match i.val, j.val with
  | 0, 0 => (0, 1)
  | 0, 1 => (3, 6)
  | 0, _ => (1, 1)
  | 1, 0 => (1, 0)
  | 1, 1 => (0, 0)
  | 1, _ => (3, 0)
  | _, 0 => (3, 7)
  | _, 1 => (1, 2)
  | _, _ => (0, 7)

private theorem c4c8AddCoords_injective : Function.Injective (Function.uncurry c4c8AddCoords) := by
  decide

private theorem c4c8Square_toAdd (i j : Fin 3) :
    ((c4c8Square i j).1.toAdd, (c4c8Square i j).2.toAdd) = c4c8AddCoords i j := by
  rw [c4c8Square_def]
  fin_cases i <;> fin_cases j <;>
    simp only [c4c8AddCoords, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      centeredAbelianSquare_zero_zero, centeredAbelianSquare_zero_one,
      centeredAbelianSquare_zero_two, centeredAbelianSquare_one_zero,
      centeredAbelianSquare_one_one, centeredAbelianSquare_one_two,
      centeredAbelianSquare_two_zero, centeredAbelianSquare_two_one,
      centeredAbelianSquare_two_two, Prod.inv_mk, Prod.mk_mul_mk,
      toAdd_inv, toAdd_ofAdd, toAdd_mul] <;>
    decide

/-- `c4c8Square` is a `3 × 3` magic square with magic product `1`. -/
theorem isMagicSquareWith_c4c8Square : IsMagicSquareWith c4c8Square 1 := by
  rw [c4c8Square_def, isMagicSquareWith_centeredAbelianSquare_iff]
  intro p q hpq
  apply c4c8AddCoords_injective
  simp only [Function.uncurry, ← c4c8Square_toAdd, c4c8Square_def]
  exact Prod.ext (congrArg (fun z ↦ z.1.toAdd) hpq) (congrArg (fun z ↦ z.2.toAdd) hpq)

/-- The group `C₄ × C₈` (`Multiplicative (ZMod 4) × Multiplicative (ZMod 8)`) is `3`-magic. -/
theorem isMagic_multiplicative_zmod_four_prod_eight_three :
    IsMagic (Multiplicative (ZMod 4) × Multiplicative (ZMod 8)) 3 :=
  (isMagic_def _ 3).mpr ⟨c4c8Square, isMagicSquareWith_c4c8Square.isMagicSquare⟩

end Papers.arxiv_2308_01858

end
