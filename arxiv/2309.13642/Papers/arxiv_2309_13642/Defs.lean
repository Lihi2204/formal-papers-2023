module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua Yao, Junchao Wei, "One sided
   a_idempotent, one sided a_equivalent and SEP elements in a ring with involution",
   arXiv:2309.13642, https://arxiv.org/abs/2309.13642. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.CoreInverse.StronglyEP

/-!
# Definitions and Auxiliary Sets for `arXiv:2309.13642`

Formalizes the predicates and finite element sets introduced in Hua Yao and Junchao Wei,
*"One sided $a$-idempotent, one sided $a$-equivalent and $SEP$ elements in a ring with involution"*
(`arXiv:2309.13642`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2309_13642.IsLeftMulIdempotent` and `IsRightMulIdempotent`: left and right
  `a`-idempotents (`e ^ 2 = a * e` and `e ^ 2 = e * a`).
* `Papers.arxiv_2309_13642.IsLeftMulEquiv` and `IsRightMulEquiv`: left and right
  `a`-equivalence (`a * b = a * c` and `b * a = c * a`).
* `Papers.arxiv_2309_13642.tauSet`, `gammaSet`, `chiSet`, and `rhoSet`: the auxiliary element
  sets `τ_a = {a, a#, (a†)*}`, `γ_a = {a†, a*, (a#)*}`, `χ_a = τ_a ∪ γ_a`, and
  `ρ_a = χ_a ∪ {(a#)†, (a†)#}`, together with the projection identities for `x * x†` and
  `x† * x`.

## Source correspondence

* Inline definitions in `main.tex` lines 310, 322, 326, 352, 415,
  586, and 605 (`arXiv:2309.13642`).

## Formalization Notes

* See `README.md#formalization-notes` for the typographical duplication of `"right"` in item
  (5) of `\label{theorem3.4}`.
-/

@[expose] public section

namespace Papers.arxiv_2309_13642

open StarRing

section OneSidedDefinitions

variable {R : Type*} [Ring R]

/-- An element `e` in a ring `R` is a **left `a`-idempotent** if `e ^ 2 = a * e`. -/
def IsLeftMulIdempotent (a e : R) : Prop :=
  e ^ 2 = a * e

theorem isLeftMulIdempotent_def (a e : R) :
    IsLeftMulIdempotent a e = (e ^ 2 = a * e) :=
  rfl

@[simp]
theorem isLeftMulIdempotent_iff (a e : R) :
    IsLeftMulIdempotent a e ↔ e ^ 2 = a * e :=
  Iff.rfl

/-- An element `e` in a ring `R` is a **right `a`-idempotent** if `e ^ 2 = e * a`. -/
def IsRightMulIdempotent (a e : R) : Prop :=
  e ^ 2 = e * a

theorem isRightMulIdempotent_def (a e : R) :
    IsRightMulIdempotent a e = (e ^ 2 = e * a) :=
  rfl

@[simp]
theorem isRightMulIdempotent_iff (a e : R) :
    IsRightMulIdempotent a e ↔ e ^ 2 = e * a :=
  Iff.rfl

/-- Two elements `b, c` in a ring `R` are **left `a`-equivalent** if `a * b = a * c`. -/
def IsLeftMulEquiv (a b c : R) : Prop :=
  a * b = a * c

theorem isLeftMulEquiv_def (a b c : R) :
    IsLeftMulEquiv a b c = (a * b = a * c) :=
  rfl

@[simp]
theorem isLeftMulEquiv_iff (a b c : R) :
    IsLeftMulEquiv a b c ↔ a * b = a * c :=
  Iff.rfl

/-- Two elements `b, c` in a ring `R` are **right `a`-equivalent** if `b * a = c * a`. -/
def IsRightMulEquiv (a b c : R) : Prop :=
  b * a = c * a

theorem isRightMulEquiv_def (a b c : R) :
    IsRightMulEquiv a b c = (b * a = c * a) :=
  rfl

@[simp]
theorem isRightMulEquiv_iff (a b c : R) :
    IsRightMulEquiv a b c ↔ b * a = c * a :=
  Iff.rfl

end OneSidedDefinitions

section AuxiliarySets

noncomputable section

variable {R : Type*} [Ring R] [StarRing R]

/-- The three-element subset `τ_a = {a, a#, (a†)*}` associated with an element `a` of a star
ring. -/
def tauSet (a : R) : Set R :=
  {a, drazinInverse a, star (moorePenroseInverse a)}

/-- The three-element subset `γ_a = {a†, a*, (a#)*}` associated with an element `a` of a star
ring. -/
def gammaSet (a : R) : Set R :=
  {moorePenroseInverse a, star a, star (drazinInverse a)}

/-- The six-element subset `χ_a = {a, a#, a†, a*, (a†)*, (a#)*}` associated with an element `a`
of a star ring. -/
def chiSet (a : R) : Set R :=
  {a, drazinInverse a, moorePenroseInverse a, star a,
    star (moorePenroseInverse a), star (drazinInverse a)}

/-- The eight-element subset `ρ_a = {a, a#, a†, a*, (a†)*, (a#)*, (a#)†, (a†)#}` associated with
an element `a` of a star ring. -/
def rhoSet (a : R) : Set R :=
  {a, drazinInverse a, moorePenroseInverse a, star a,
    star (moorePenroseInverse a), star (drazinInverse a),
    moorePenroseInverse (drazinInverse a), drazinInverse (moorePenroseInverse a)}

theorem mem_tauSet_iff {a x : R} :
    x ∈ tauSet a ↔ x = a ∨ x = drazinInverse a ∨ x = star (moorePenroseInverse a) :=
  Iff.rfl

theorem mem_gammaSet_iff {a x : R} :
    x ∈ gammaSet a ↔
      x = moorePenroseInverse a ∨ x = star a ∨ x = star (drazinInverse a) :=
  Iff.rfl

theorem mem_chiSet_iff {a x : R} :
    x ∈ chiSet a ↔
      x = a ∨ x = drazinInverse a ∨ x = moorePenroseInverse a ∨
        x = star a ∨ x = star (moorePenroseInverse a) ∨ x = star (drazinInverse a) :=
  Iff.rfl

theorem mem_rhoSet_iff {a x : R} :
    x ∈ rhoSet a ↔
      x ∈ chiSet a ∨
        x = moorePenroseInverse (drazinInverse a) ∨
        x = drazinInverse (moorePenroseInverse a) := by
  simp only [rhoSet, chiSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- `chiSet a` decomposes as the union of `tauSet a` and `gammaSet a`. -/
theorem chiSet_eq_tauSet_union_gammaSet (a : R) :
    chiSet a = tauSet a ∪ gammaSet a := by
  ext x
  simp only [chiSet, tauSet, gammaSet, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- For every `x ∈ τ_a` with `a ∈ R# ∩ R†`, `x * x† = a * a†`. -/
theorem mul_moorePenroseInverse_of_mem_tauSet {a x : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) (hx : x ∈ tauSet a) :
    x * moorePenroseInverse x = a * moorePenroseInverse a := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  rcases mem_tauSet_iff.mp hx with rfl | rfl | rfl
  · rfl
  · exact drazinInverse_mul_moorePenroseInverse_drazinInverse hg hm
  · have hstar_mp : star (moorePenroseInverse a) = moorePenroseInverse (star a) :=
      (moorePenroseInverse_star (star_zero R) a).symm
    have hmp_star : IsMoorePenroseInvertible (star a) := isMoorePenroseInvertible_star_iff.mpr hm
    rw [hstar_mp, IsMoorePenroseInvertible.moorePenroseInverse_moorePenroseInverse hmp_star,
      ← hstar_mp, ← star_mul, hmp.2.2.1]

/-- For every `x ∈ τ_a` with `a ∈ R# ∩ R†`, `x† * x = a† * a`. -/
theorem moorePenroseInverse_mul_of_mem_tauSet {a x : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) (hx : x ∈ tauSet a) :
    moorePenroseInverse x * x = moorePenroseInverse a * a := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  rcases mem_tauSet_iff.mp hx with rfl | rfl | rfl
  · rfl
  · exact moorePenroseInverse_drazinInverse_mul_drazinInverse hg hm
  · have hstar_mp : star (moorePenroseInverse a) = moorePenroseInverse (star a) :=
      (moorePenroseInverse_star (star_zero R) a).symm
    have hmp_star : IsMoorePenroseInvertible (star a) := isMoorePenroseInvertible_star_iff.mpr hm
    rw [hstar_mp, IsMoorePenroseInvertible.moorePenroseInverse_moorePenroseInverse hmp_star,
      ← hstar_mp, ← star_mul, hmp.2.2.2]

/-- For every `x ∈ γ_a` with `a ∈ R# ∩ R†`, `x * x† = a† * a`. -/
theorem mul_moorePenroseInverse_of_mem_gammaSet {a x : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) (hx : x ∈ gammaSet a) :
    x * moorePenroseInverse x = moorePenroseInverse a * a := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  rcases mem_gammaSet_iff.mp hx with rfl | rfl | rfl
  · rw [IsMoorePenroseInvertible.moorePenroseInverse_moorePenroseInverse hm]
  · rw [moorePenroseInverse_star (star_zero R) a, ← star_mul, hmp.2.2.2]
  · have hstar_dr : star (drazinInverse a) = drazinInverse (star a) :=
      (drazinInverse_star (star_zero R) a).symm
    have hg_star : IsGroupInvertible (star a) := isGroupInvertible_star_iff.mpr hg
    have hm_star : IsMoorePenroseInvertible (star a) := isMoorePenroseInvertible_star_iff.mpr hm
    rw [hstar_dr, drazinInverse_mul_moorePenroseInverse_drazinInverse hg_star hm_star,
      moorePenroseInverse_star (star_zero R) a, ← star_mul, hmp.2.2.2]

/-- For every `x ∈ γ_a` with `a ∈ R# ∩ R†`, `x† * x = a * a†`. -/
theorem moorePenroseInverse_mul_of_mem_gammaSet {a x : R}
    (hg : IsGroupInvertible a) (hm : IsMoorePenroseInvertible a) (hx : x ∈ gammaSet a) :
    moorePenroseInverse x * x = a * moorePenroseInverse a := by
  have hmp := IsMoorePenroseInvertible.isMoorePenroseInverse_moorePenroseInverse hm
  rcases mem_gammaSet_iff.mp hx with rfl | rfl | rfl
  · rw [IsMoorePenroseInvertible.moorePenroseInverse_moorePenroseInverse hm]
  · rw [moorePenroseInverse_star (star_zero R) a, ← star_mul, hmp.2.2.1]
  · have hstar_dr : star (drazinInverse a) = drazinInverse (star a) :=
      (drazinInverse_star (star_zero R) a).symm
    have hg_star : IsGroupInvertible (star a) := isGroupInvertible_star_iff.mpr hg
    have hm_star : IsMoorePenroseInvertible (star a) := isMoorePenroseInvertible_star_iff.mpr hm
    rw [hstar_dr, moorePenroseInverse_drazinInverse_mul_drazinInverse hg_star hm_star,
      moorePenroseInverse_star (star_zero R) a, ← star_mul, hmp.2.2.1]

end

end AuxiliarySets

end Papers.arxiv_2309_13642
