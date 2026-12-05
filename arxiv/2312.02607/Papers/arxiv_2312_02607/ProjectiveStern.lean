module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Carrier, Valérian Hatey, Jean-Pierre
   Tillich, "Projective Space Stern Decoding and Application to SDitH", arXiv:2312.02607 (v1),
   https://arxiv.org/abs/2312.02607. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Papers.arxiv_2312_02607.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Stern's Algorithm in Projective Space

This module formalizes Stern's low-weight codeword search in projective space (`arXiv:2312.02607v1`,
Section 5.1) together with the canonical representative scale bridge and expected collision count
cancellation in Section 5.3:

1. **Projective quotient (`ProjQuot`, `toProjQuot`, `projQuotNonzeroEquiv`, `card_projQuot`)**:
   the quotient `Quotient (MulAction.orbitRel Fˣ V)` including the zero class `[0]`, the explicit
   equivalence between nonzero projective classes and Mathlib's `Projectivization F V`, and the
   cardinality formula `1 + (q^l - 1) / (q - 1)` on `Fin l → F`.
2. **Canonical representatives (`firstNonzeroIndex`, `firstNonzeroVal`, `particularRepr`,
   `mulVec_projClass_eq_iff`)**: the first nonzero coordinate API, Definition 5.2 (`\bar{x}`,
   unique class representative normalizing the first nonzero symbol of `R *ᵥ \bar{x}` to `1` when
   `R *ᵥ x ≠ 0`), and Lemma 5.3 (`R *ᵥ [x₁] = R *ᵥ [x₂] ↔ R *ᵥ \bar{x}_1 = R *ᵥ \bar{x}_2`).
3. **Projective Stern algorithm (`projectiveSternCandidate`, `projectiveStern_sound`,
   `projectiveStern_complete`)**: candidate reconstruction across an information/redundancy
   partition, soundness for both the zero-image branch (`R' *ᵥ \bar{x}_1 = 0`, `α ≠ 0`) and the
   nonzero collision branch (`R' *ᵥ \bar{x}_1 = R' *ᵥ \bar{x}_2 ≠ 0`, `α = 1`), and completeness
   for any weight-`t` codeword with `(p, p)` half-weights on the information set and `0` on the
   `l`-coordinate redundancy window.
4. **Leading-one representative and collision count (`leadingOneRepr`,
   `exists_units_particularRepr_eq_smul_leadingOneRepr`, `projectiveCollisionCount_identity`)**:
   the second representative `\hat{x}` normalizing the first nonzero entry of `x` to `1`, its
   unit-scalar bridge to `\bar{x}`, and the expected projective collision cancellation identity.

## Main declarations

* `Papers.«arxiv-2312.02607».ProjQuot`, `Papers.«arxiv-2312.02607».toProjQuot`,
  `Papers.«arxiv-2312.02607».projQuotNonzeroEquiv`, `Papers.«arxiv-2312.02607».card_projQuot`.
* `Papers.«arxiv-2312.02607».firstNonzeroIndex`, `Papers.«arxiv-2312.02607».firstNonzeroVal`,
  `Papers.«arxiv-2312.02607».particularRepr`,
  `Papers.«arxiv-2312.02607».firstNonzeroVal_mulVec_particularRepr`,
  `Papers.«arxiv-2312.02607».particularRepr_unique`,
  `Papers.«arxiv-2312.02607».mulVec_projClass_eq_iff`.
* `Papers.«arxiv-2312.02607».projectiveSternCandidate`,
  `Papers.«arxiv-2312.02607».projectiveStern_sound`,
  `Papers.«arxiv-2312.02607».projectiveStern_complete`.
* `Papers.«arxiv-2312.02607».leadingOneRepr`,
  `Papers.«arxiv-2312.02607».exists_units_particularRepr_eq_smul_leadingOneRepr`,
  `Papers.«arxiv-2312.02607».projectiveCollisionCount_identity`.

## Source correspondence

* `arXiv.tex` (`arXiv:2312.02607v1`):
  * Section 5.1, Eqs. (5.3)–(5.5): `ProjQuot`, `toProjQuot`, `projQuotNonzeroEquiv`,
    `card_projQuot`.
  * Section 5.1, Definition 5.2: `particularRepr`, `toProjQuot_particularRepr`,
    `firstNonzeroVal_mulVec_particularRepr`, `particularRepr_unique`.
  * Section 5.1, Lemma 5.3 (Eq. (5.7)): `mulVec_projClass_eq_iff`.
  * Section 5.1, Algorithm 2: `projectiveSternCandidate`, `projectiveStern_sound`,
    `projectiveStern_complete`.
  * Section 5.3, proof of Theorem 5.4, Eqs. (5.38)–(5.41): `leadingOneRepr`,
    `exists_units_particularRepr_eq_smul_leadingOneRepr`, `projectiveCollisionCount_identity`.

## Implementation notes

In Algorithm 2, the redundancy segment is reconstructed as
`e_J = - P' *ᵥ (α • \bar{x}_1 - \bar{x}_2)` so that `H' *ᵥ e = 0` holds over fields of arbitrary
characteristic, not only characteristic two.
-/

@[expose] public section

namespace Papers.arxiv_2312_02607

open Finset Function Matrix TauCeti
open scoped BigOperators LinearAlgebra.Projectivization

/-! ### 1. Projective Quotient Space (Eqs. (5.3)–(5.5)) -/

section ProjectiveQuotient

variable (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V]

/-- The projective quotient of a vector space `V` over `F` by the scaling action of `Fˣ`,
including the zero equivalence class `[0]`. -/
def ProjQuot : Type _ := Quotient (MulAction.orbitRel Fˣ V)

variable {F V}

/-- Canonical projection sending a vector `v : V` to its projective equivalence class `[v]`. -/
def toProjQuot (v : V) : ProjQuot F V := Quotient.mk'' v

/-- Definitional expansion of `toProjQuot`. -/
theorem toProjQuot_def (v : V) : toProjQuot (F := F) v = Quotient.mk'' v := rfl

/-- Two vectors lie in the same projective class if and only if one is a unit scalar multiple of
the other. -/
theorem toProjQuot_eq_iff (x y : V) :
    toProjQuot (F := F) x = toProjQuot y ↔ ∃ α : Fˣ, α • y = x := Quotient.eq''

/-- Scaling by a unit preserves projective equivalence classes. -/
@[simp]
theorem toProjQuot_units_smul (α : Fˣ) (x : V) :
    toProjQuot (F := F) (α • x) = toProjQuot x := (toProjQuot_eq_iff (α • x) x).mpr ⟨α, rfl⟩

/-- Scaling by a nonzero field element preserves projective equivalence classes. -/
@[simp]
theorem toProjQuot_smul {α : F} (hα : α ≠ 0) (x : V) :
    toProjQuot (F := F) (α • x) = toProjQuot x := toProjQuot_units_smul (Units.mk0 α hα) x

/-- A vector lies in the zero projective class if and only if it is the zero vector. -/
@[simp]
theorem toProjQuot_eq_zero_iff (x : V) :
    toProjQuot (F := F) x = toProjQuot 0 ↔ x = 0 := by
  rw [toProjQuot_eq_iff]; simp only [smul_zero]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨1, h.symm⟩⟩

/-- Nonzero vectors map to projective classes distinct from `[0]`. -/
theorem toProjQuot_ne_zero_of_ne_zero {x : V} (hx : x ≠ 0) :
    toProjQuot (F := F) x ≠ toProjQuot 0 := by rwa [ne_eq, toProjQuot_eq_zero_iff]

/-- Induction principle for `ProjQuot F V`. -/
@[elab_as_elim, cases_eliminator, induction_eliminator]
theorem projQuot_ind {P : ProjQuot F V → Prop} (h : ∀ v : V, P (toProjQuot v)) (p : ProjQuot F V) :
    P p := Quotient.ind' h p

/-- Explicit equivalence between nonzero classes in `ProjQuot F V` and Mathlib's projective space
`Projectivization F V`. -/
noncomputable def projQuotNonzeroEquiv :
    {p : ProjQuot F V // p ≠ toProjQuot 0} ≃ Projectivization F V :=
  (Equiv.ofBijective
    (Projectivization.lift
      (fun v ↦ ⟨toProjQuot (F := F) v.1, toProjQuot_ne_zero_of_ne_zero v.2⟩)
      (fun a b t h ↦ by
        apply Subtype.ext; dsimp only
        have ht : t ≠ 0 := by rintro rfl; rw [zero_smul] at h; exact a.2 h
        rw [h]; exact toProjQuot_smul ht (b : V)))
    ⟨fun q₁ q₂ h ↦ by
      induction q₁ using Projectivization.ind with | h v₁ hv₁ =>
      induction q₂ using Projectivization.ind with | h v₂ hv₂ =>
      obtain ⟨α, hα⟩ := (toProjQuot_eq_iff (F := F) v₁ v₂).mp (congrArg Subtype.val h)
      exact (Projectivization.mk_eq_mk_iff F v₁ v₂ hv₁ hv₂).mpr ⟨α, hα⟩,
     fun ⟨p, hp⟩ ↦ by
      induction p with | h v =>
      exact ⟨Projectivization.mk F v (fun h0 ↦ hp (by rw [h0])), Subtype.ext rfl⟩⟩).symm

/-- Splitting `ProjQuot F V` into `[0]` and nonzero classes yields
`Option (Projectivization F V)`. -/
noncomputable def projQuotOptionEquiv :
    Option (Projectivization F V) ≃ ProjQuot F V := by
  classical
  exact
    { toFun := Option.rec (toProjQuot 0) (fun q ↦ (projQuotNonzeroEquiv.symm q).1)
      invFun := fun p ↦ if hp : p = toProjQuot 0 then none else some (projQuotNonzeroEquiv ⟨p, hp⟩)
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some q =>
          dsimp only
          rw [dite_eq_right (projQuotNonzeroEquiv.symm q).2]; simp
      right_inv := fun p ↦ by
        dsimp only
        by_cases hp : p = toProjQuot 0
        · simp [hp]
        · rw [dite_eq_right hp]; simp }

/-- Finite vector spaces over finite division rings have finite projective quotients. -/
noncomputable instance instFintypeProjQuot [Fintype V] : Fintype (ProjQuot F V) := by
  let _ : Fintype (Projectivization F V) := Fintype.ofFinite (Projectivization F V)
  exact Fintype.ofEquiv (Option (Projectivization F V)) projQuotOptionEquiv

end ProjectiveQuotient

/-- Exact cardinality of `ProjQuot F (Fin l → F)` over a finite field `F`:
`|ProjQuot F (Fin l → F)| = 1 + (|F|^l - 1) / (|F| - 1)`. -/
theorem card_projQuot {F : Type*} [Field F] [Fintype F] (l : ℕ) :
    Fintype.card (ProjQuot F (Fin l → F)) =
      1 + (Fintype.card F ^ l - 1) / (Fintype.card F - 1) := by
  let _ : Fintype (Projectivization F (Fin l → F)) :=
    Fintype.ofFinite (Projectivization F (Fin l → F))
  rw [← Fintype.card_congr (projQuotOptionEquiv (F := F) (V := Fin l → F)),
    Fintype.card_option, Nat.add_comm]
  congr 1
  rw [Fintype.card_eq_nat_card, Projectivization.card'' F (Fin l → F),
    ← Fintype.card_eq_nat_card, ← Fintype.card_eq_nat_card, Fintype.card_fun, Fintype.card_fin]

/-! ### 2. First Nonzero Coordinate and Particular Representatives -/

section CanonicalRepresentatives

/-- The first coordinate index `i : Fin m` at which `v i ≠ 0`, or `none` if `v = 0`. -/
def firstNonzeroIndex {F : Type*} [Zero F] [DecidableEq F] {m : ℕ} (v : Fin m → F) :
    Option (Fin m) :=
  let S := Finset.univ.filter fun i : Fin m ↦ v i ≠ 0
  if h : S.Nonempty then some (S.min' h) else none

/-- Definitional expansion of `firstNonzeroIndex`. -/
theorem firstNonzeroIndex_def {F : Type*} [Zero F] [DecidableEq F] {m : ℕ} (v : Fin m → F) :
    firstNonzeroIndex v =
      let S := Finset.univ.filter fun i : Fin m ↦ v i ≠ 0
      if h : S.Nonempty then some (S.min' h) else none :=
  rfl

/-- The zero vector has no first nonzero coordinate index. -/
@[simp]
theorem firstNonzeroIndex_zero {F : Type*} [Zero F] [DecidableEq F] {m : ℕ} :
    firstNonzeroIndex (0 : Fin m → F) = none := by
  rw [firstNonzeroIndex_def]
  have hemp : ¬ (Finset.univ.filter fun i : Fin m ↦ (0 : Fin m → F) i ≠ 0).Nonempty := by
    simp
  rw [dite_eq_right hemp]

/-- `firstNonzeroIndex v = none` if and only if `v = 0`. -/
@[simp]
theorem firstNonzeroIndex_eq_none_iff {F : Type*} [Zero F] [DecidableEq F] {m : ℕ}
    {v : Fin m → F} :
    firstNonzeroIndex v = none ↔ v = 0 := by
  rw [firstNonzeroIndex_def]
  constructor
  · intro h
    by_cases hne : (Finset.univ.filter fun i : Fin m ↦ v i ≠ 0).Nonempty
    · rw [dite_eq_left hne] at h
      cases h
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      ext i
      by_contra hvi
      exact hne (Finset.mem_univ i) hvi
  · rintro rfl
    exact firstNonzeroIndex_zero

/-- Scaling by a nonzero scalar preserves `firstNonzeroIndex`. -/
@[simp]
theorem firstNonzeroIndex_smul {F : Type*} [DivisionRing F] [DecidableEq F] {m : ℕ}
    {α : F} (hα : α ≠ 0) (v : Fin m → F) :
    firstNonzeroIndex (α • v) = firstNonzeroIndex v := by
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ (α • v) i ≠ 0) =
      (Finset.univ.filter fun i : Fin m ↦ v i ≠ 0) := by
    ext i
    simp [Pi.smul_apply, hα]
  simp only [firstNonzeroIndex_def, hfilt]

/-- The value of `v` at its first nonzero coordinate index, or `0` if `v = 0`. -/
def firstNonzeroVal {F : Type*} [Zero F] [DecidableEq F] {m : ℕ} (v : Fin m → F) : F :=
  match firstNonzeroIndex v with
  | some i => v i
  | none => 0

/-- Definitional expansion of `firstNonzeroVal`. -/
theorem firstNonzeroVal_def {F : Type*} [Zero F] [DecidableEq F] {m : ℕ} (v : Fin m → F) :
    firstNonzeroVal v =
      match firstNonzeroIndex v with
      | some i => v i
      | none => 0 :=
  rfl

/-- The first nonzero coordinate value of the zero vector is `0`. -/
@[simp]
theorem firstNonzeroVal_zero {F : Type*} [Zero F] [DecidableEq F] {m : ℕ} :
    firstNonzeroVal (0 : Fin m → F) = 0 := by
  rw [firstNonzeroVal_def, firstNonzeroIndex_zero]

/-- `firstNonzeroVal v = 0` if and only if `v = 0`. -/
@[simp]
theorem firstNonzeroVal_eq_zero_iff {F : Type*} [Zero F] [DecidableEq F] {m : ℕ}
    {v : Fin m → F} :
    firstNonzeroVal v = 0 ↔ v = 0 := by
  rw [firstNonzeroVal_def, firstNonzeroIndex_def]
  by_cases hne : (Finset.univ.filter fun i : Fin m ↦ v i ≠ 0).Nonempty
  · rw [dite_eq_left hne]
    have hvi : v ((Finset.univ.filter fun i : Fin m ↦ v i ≠ 0).min' hne) ≠ 0 :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    exact ⟨fun h ↦ False.elim (hvi h), fun hv ↦ False.elim (hvi (by simp [hv]))⟩
  · rw [dite_eq_right hne]
    refine ⟨fun _ ↦ firstNonzeroIndex_eq_none_iff.mp ?_, fun _ ↦ rfl⟩
    rw [firstNonzeroIndex_def, dite_eq_right hne]

/-- Scaling a vector scales its first nonzero coordinate value by the same scalar. -/
@[simp]
theorem firstNonzeroVal_smul {F : Type*} [DivisionRing F] [DecidableEq F] {m : ℕ}
    (α : F) (v : Fin m → F) :
    firstNonzeroVal (α • v) = α * firstNonzeroVal v := by
  by_cases hα : α = 0
  · subst hα; simp
  · rw [firstNonzeroVal_def, firstNonzeroVal_def, firstNonzeroIndex_smul hα v]
    cases firstNonzeroIndex v <;> simp [Pi.smul_apply]

/-- Particular representative `\bar{x}` of a projective class `p : ProjQuot F (Fin m → F)`
relative to `R : Matrix (Fin l) (Fin m) F`: if `R *ᵥ x = 0`, any representative of `p`;
otherwise the unique representative `y ∈ p` whose image `R *ᵥ y` has first nonzero coordinate
equal to `1`. -/
noncomputable def particularRepr {F : Type*} [Field F] [DecidableEq F] {l m : ℕ}
    (R : Matrix (Fin l) (Fin m) F) (p : ProjQuot F (Fin m → F)) : Fin m → F :=
  let x := Quotient.out p
  if R *ᵥ x = 0 then x else (firstNonzeroVal (R *ᵥ x))⁻¹ • x

/-- Definitional expansion of `particularRepr`. -/
theorem particularRepr_def {F : Type*} [Field F] [DecidableEq F] {l m : ℕ}
    (R : Matrix (Fin l) (Fin m) F) (p : ProjQuot F (Fin m → F)) :
    particularRepr R p =
      let x := Quotient.out p
      if R *ᵥ x = 0 then x else (firstNonzeroVal (R *ᵥ x))⁻¹ • x :=
  rfl

/-- `particularRepr R p` belongs to the projective class `p`. -/
@[simp]
theorem toProjQuot_particularRepr {F : Type*} [Field F] [DecidableEq F] {l m : ℕ}
    (R : Matrix (Fin l) (Fin m) F) (p : ProjQuot F (Fin m → F)) :
    toProjQuot (F := F) (particularRepr R p) = p := by
  rw [particularRepr_def]
  dsimp only
  split_ifs with h0
  · exact Quotient.out_eq p
  · have hc : firstNonzeroVal (R *ᵥ Quotient.out p) ≠ 0 :=
      mt firstNonzeroVal_eq_zero_iff.mp h0
    rw [toProjQuot_smul (inv_ne_zero hc)]
    exact Quotient.out_eq p

/-- `R *ᵥ particularRepr R (toProjQuot x) = 0` if and only if `R *ᵥ x = 0`. -/
@[simp]
theorem mulVec_particularRepr_eq_zero_iff {F : Type*} [Field F] [DecidableEq F] {l m : ℕ}
    (R : Matrix (Fin l) (Fin m) F) (x : Fin m → F) :
    R *ᵥ particularRepr R (toProjQuot (F := F) x) = 0 ↔ R *ᵥ x = 0 := by
  obtain ⟨u, hu⟩ := (toProjQuot_eq_iff (F := F) _ x).mp (toProjQuot_particularRepr R (toProjQuot x))
  rw [← hu, Units.smul_def, Matrix.mulVec_smul, smul_eq_zero]
  simp [u.ne_zero]

/-- When `R *ᵥ x ≠ 0`, the image `R *ᵥ particularRepr R (toProjQuot x)` has first nonzero entry
equal to `1`. -/
theorem firstNonzeroVal_mulVec_particularRepr {F : Type*} [Field F] [DecidableEq F] {l m : ℕ}
    (R : Matrix (Fin l) (Fin m) F) {x : Fin m → F} (hx : R *ᵥ x ≠ 0) :
    firstNonzeroVal (R *ᵥ particularRepr R (toProjQuot (F := F) x)) = 1 := by
  rw [particularRepr_def]
  dsimp only
  set x₀ := Quotient.out (toProjQuot (F := F) x)
  obtain ⟨u, hu⟩ := (toProjQuot_eq_iff (F := F) x₀ x).mp (Quotient.out_eq (toProjQuot x))
  have hx₀ : R *ᵥ x₀ ≠ 0 := by
    rw [ne_eq, ← hu, Units.smul_def, Matrix.mulVec_smul, smul_eq_zero]
    push Not
    exact ⟨u.ne_zero, hx⟩
  rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hx₀ h)), Matrix.mulVec_smul,
    firstNonzeroVal_smul, inv_mul_cancel₀ (mt firstNonzeroVal_eq_zero_iff.mp hx₀)]

/-- Uniqueness of the particular class representative when `R *ᵥ y` has first nonzero entry `1`. -/
theorem particularRepr_unique {F : Type*} [Field F] [DecidableEq F] {l m : ℕ}
    (R : Matrix (Fin l) (Fin m) F) {x y : Fin m → F}
    (hy_cls : toProjQuot (F := F) y = toProjQuot x)
    (hy_one : firstNonzeroVal (R *ᵥ y) = 1) :
    y = particularRepr R (toProjQuot (F := F) x) := by
  have hRy : R *ᵥ y ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, firstNonzeroVal_zero] at hy_one)
  obtain ⟨u, hu⟩ := (toProjQuot_eq_iff (F := F) y x).mp hy_cls
  have hRx : R *ᵥ x ≠ 0 := fun h0 ↦
    hRy (by rw [← hu, Units.smul_def, Matrix.mulVec_smul, h0, _root_.smul_zero])
  have hcls : toProjQuot (F := F) (particularRepr R (toProjQuot x)) = toProjQuot y := by
    rw [toProjQuot_particularRepr, hy_cls]
  obtain ⟨v, hv⟩ := (toProjQuot_eq_iff (F := F) _ y).mp hcls
  have h1 := firstNonzeroVal_mulVec_particularRepr R hRx
  rw [← hv, Units.smul_def, Matrix.mulVec_smul, firstNonzeroVal_smul, hy_one, mul_one] at h1
  rw [← hv, Units.smul_def, h1, one_smul]

/-- Two projective classes have the same image under `R *ᵥ ·` if and only if their particular
representatives map to the exact same vector under `R *ᵥ ·`. -/
theorem mulVec_projClass_eq_iff {F : Type*} [Field F] [DecidableEq F] {l m : ℕ}
    (R : Matrix (Fin l) (Fin m) F) (x₁ x₂ : Fin m → F) :
    Set.image (R *ᵥ ·) {y | toProjQuot (F := F) y = toProjQuot x₁} =
      Set.image (R *ᵥ ·) {y | toProjQuot (F := F) y = toProjQuot x₂} ↔
      R *ᵥ particularRepr R (toProjQuot (F := F) x₁) =
        R *ᵥ particularRepr R (toProjQuot (F := F) x₂) := by
  constructor
  · intro hImg
    have hmem : R *ᵥ particularRepr R (toProjQuot x₁) ∈
        Set.image (R *ᵥ ·) {y | toProjQuot (F := F) y = toProjQuot x₂} := by
      rw [← hImg]
      exact ⟨particularRepr R (toProjQuot x₁), toProjQuot_particularRepr R _, rfl⟩
    obtain ⟨y₂, hy₂_cls, hy₂_eq⟩ := hmem
    dsimp only at hy₂_eq
    by_cases h1 : R *ᵥ x₁ = 0
    · have hp1 : R *ᵥ particularRepr R (toProjQuot x₁) = 0 :=
        (mulVec_particularRepr_eq_zero_iff R x₁).mpr h1
      have hy₂0 : R *ᵥ y₂ = 0 := hy₂_eq.trans hp1
      obtain ⟨u₂, hu₂⟩ := (toProjQuot_eq_iff (F := F) y₂ x₂).mp hy₂_cls
      have h2 : R *ᵥ x₂ = 0 := by
        rw [← hu₂, Units.smul_def, Matrix.mulVec_smul, smul_eq_zero] at hy₂0
        exact hy₂0.resolve_left u₂.ne_zero
      rw [hp1, (mulVec_particularRepr_eq_zero_iff R x₂).mpr h2]
    · have hy₂_one : firstNonzeroVal (R *ᵥ y₂) = 1 := by
        rw [hy₂_eq, firstNonzeroVal_mulVec_particularRepr R h1]
      rw [← hy₂_eq, particularRepr_unique R hy₂_cls hy₂_one]
  · intro hEq
    suffices hsub : ∀ a b : Fin m → F,
        R *ᵥ particularRepr R (toProjQuot (F := F) a) =
          R *ᵥ particularRepr R (toProjQuot (F := F) b) →
        Set.image (R *ᵥ ·) {y | toProjQuot (F := F) y = toProjQuot a} ⊆
          Set.image (R *ᵥ ·) {y | toProjQuot (F := F) y = toProjQuot b} from
      Set.Subset.antisymm (hsub x₁ x₂ hEq) (hsub x₂ x₁ hEq.symm)
    rintro a b hab _ ⟨y₁, hy₁_cls, rfl⟩
    have hcls : toProjQuot (F := F) y₁ = toProjQuot (particularRepr R (toProjQuot a)) := by
      rw [hy₁_cls, toProjQuot_particularRepr]
    obtain ⟨u, hu⟩ := (toProjQuot_eq_iff (F := F) y₁ _).mp hcls
    refine ⟨u • particularRepr R (toProjQuot b), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, toProjQuot_units_smul, toProjQuot_particularRepr]
    · dsimp only
      rw [Units.smul_def, Matrix.mulVec_smul, ← hab, ← Matrix.mulVec_smul, ← Units.smul_def, hu]

end CanonicalRepresentatives

/-! ### 3. Projective Stern Algorithm -/

section ProjectiveSternAlgorithm

variable {F : Type*}

/-- Submatrix `H'_I` on the information coordinates `Fin m` under `σ : Fin n ≃ Fin m ⊕ Fin r`. -/
def infoSubmatrix {n m r : ℕ} (H' : Matrix (Fin r) (Fin n) F) (σ : Fin n ≃ Fin m ⊕ Fin r) :
    Matrix (Fin r) (Fin m) F :=
  fun i j ↦ H' i (σ.symm (Sum.inl j))

/-- Submatrix `H'_J` on the redundancy coordinates `Fin r` under `σ : Fin n ≃ Fin m ⊕ Fin r`. -/
def redundancySubmatrix {n m r : ℕ} (H' : Matrix (Fin r) (Fin n) F) (σ : Fin n ≃ Fin m ⊕ Fin r) :
    Matrix (Fin r) (Fin r) F :=
  fun i j ↦ H' i (σ.symm (Sum.inr j))

/-- Systematic parity-check block `P' = H'_J⁻¹ * H'_I`. -/
noncomputable def sysParityMatrix [CommRing F] {n m r : ℕ}
    (H' : Matrix (Fin r) (Fin n) F) (σ : Fin n ≃ Fin m ⊕ Fin r) :
    Matrix (Fin r) (Fin m) F :=
  (redundancySubmatrix H' σ)⁻¹ * infoSubmatrix H' σ

/-- Window matrix `R'` formed by the first `l` rows of `P' = H'_J⁻¹ * H'_I`. -/
noncomputable def windowMatrix [CommRing F] {n m r l : ℕ}
    (H' : Matrix (Fin r) (Fin n) F) (σ : Fin n ≃ Fin m ⊕ Fin r) (hl : l ≤ r) :
    Matrix (Fin l) (Fin m) F :=
  (sysParityMatrix H' σ).submatrix (Fin.castLE hl) id

/-- Reassemble a full-length vector `e : Fin n → F` from its information part `uI : Fin m → F`
and redundancy part `uJ : Fin r → F` along `σ : Fin n ≃ Fin m ⊕ Fin r`. -/
def reassembleVec {n m r : ℕ} (σ : Fin n ≃ Fin m ⊕ Fin r)
    (uI : Fin m → F) (uJ : Fin r → F) : Fin n → F :=
  Sum.elim uI uJ ∘ σ

@[simp]
private lemma reassembleVec_inl {n m r : ℕ} (σ : Fin n ≃ Fin m ⊕ Fin r)
    (uI : Fin m → F) (uJ : Fin r → F) (j : Fin m) :
    reassembleVec σ uI uJ (σ.symm (Sum.inl j)) = uI j := by
  simp [reassembleVec]

@[simp]
private lemma reassembleVec_inr {n m r : ℕ} (σ : Fin n ≃ Fin m ⊕ Fin r)
    (uI : Fin m → F) (uJ : Fin r → F) (k : Fin r) :
    reassembleVec σ uI uJ (σ.symm (Sum.inr k)) = uJ k := by
  simp [reassembleVec]

private lemma eq_reassembleVec {n m r : ℕ} (σ : Fin n ≃ Fin m ⊕ Fin r) (e : Fin n → F) :
    e = reassembleVec σ (fun j ↦ e (σ.symm (Sum.inl j))) (fun k ↦ e (σ.symm (Sum.inr k))) := by
  ext x
  simp only [reassembleVec, Function.comp_apply]
  rcases h : σ x with j | k <;> simp [σ.symm_apply_eq.mpr h.symm]

private lemma hammingNorm_reassembleVec [Zero F] [DecidableEq F] {n m r : ℕ}
    (σ : Fin n ≃ Fin m ⊕ Fin r) (uI : Fin m → F) (uJ : Fin r → F) :
    hammingNorm (reassembleVec σ uI uJ) = hammingNorm uI + hammingNorm uJ := by
  rw [reassembleVec, Equiv.hammingNorm_comp]
  have hfilt : (Finset.univ.filter fun x : Fin m ⊕ Fin r ↦ Sum.elim uI uJ x ≠ 0) =
      ((Finset.univ.filter fun j : Fin m ↦ uI j ≠ 0).map Function.Embedding.inl).disjUnion
        ((Finset.univ.filter fun k : Fin r ↦ uJ k ≠ 0).map Function.Embedding.inr)
        (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
          rcases Finset.mem_map.mp hx1 with ⟨j, _, rfl⟩
          rcases Finset.mem_map.mp hx2 with ⟨k, _, h⟩; cases h) := by
    ext (j | k) <;> simp
  change (Finset.univ.filter fun x : Fin m ⊕ Fin r ↦ Sum.elim uI uJ x ≠ 0).card =
    (Finset.univ.filter fun j : Fin m ↦ uI j ≠ 0).card +
      (Finset.univ.filter fun k : Fin r ↦ uJ k ≠ 0).card
  rw [hfilt, Finset.card_disjUnion, Finset.card_map, Finset.card_map]

private lemma mulVec_reassembleVec [CommSemiring F] {n m r : ℕ}
    (H' : Matrix (Fin r) (Fin n) F) (σ : Fin n ≃ Fin m ⊕ Fin r)
    (uI : Fin m → F) (uJ : Fin r → F) :
    H' *ᵥ reassembleVec σ uI uJ =
      infoSubmatrix H' σ *ᵥ uI + redundancySubmatrix H' σ *ᵥ uJ := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, infoSubmatrix, redundancySubmatrix,
    reassembleVec, Function.comp_apply]
  rw [← Equiv.sum_comp σ.symm (fun y ↦ H' i y * Sum.elim uI uJ (σ y)), Fintype.sum_sum_type]
  simp

private lemma mulVec_reassembleVec_sysParityMatrix_eq_zero [CommRing F] {n m r : ℕ}
    {H' : Matrix (Fin r) (Fin n) F} {σ : Fin n ≃ Fin m ⊕ Fin r}
    (hHJ : IsUnit (redundancySubmatrix H' σ)) (uI : Fin m → F) :
    H' *ᵥ reassembleVec σ uI (-(sysParityMatrix H' σ *ᵥ uI)) = 0 := by
  have hdet : IsUnit (redundancySubmatrix H' σ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hHJ
  rw [mulVec_reassembleVec, Matrix.mulVec_neg, sysParityMatrix, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv_cancel_left _ _ hdet, add_neg_cancel]

private lemma hammingNorm_split_half [DivisionRing F] [DecidableEq F] {m : ℕ}
    {x₁ x₂ : Fin m → F}
    (hx₁ : ∀ j : Fin m, m / 2 ≤ j.1 → x₁ j = 0)
    (hx₂ : ∀ j : Fin m, j.1 < m / 2 → x₂ j = 0)
    {α : F} (hα : α ≠ 0) :
    hammingNorm (α • x₁ - x₂) = hammingNorm x₁ + hammingNorm x₂ := by
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin m ↦ x₁ j ≠ 0)
      (Finset.univ.filter fun j : Fin m ↦ x₂ j ≠ 0) :=
    Finset.disjoint_filter.mpr fun j _ h1 h2 ↦
      if hj : j.1 < m / 2 then h2 (hx₂ j hj) else h1 (hx₁ j (Nat.le_of_not_lt hj))
  have hunion : (Finset.univ.filter fun j : Fin m ↦ (α • x₁ - x₂) j ≠ 0) =
      (Finset.univ.filter fun j : Fin m ↦ x₁ j ≠ 0) ∪
        (Finset.univ.filter fun j : Fin m ↦ x₂ j ≠ 0) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    by_cases hj : j.1 < m / 2
    · simp [hx₂ j hj, mul_eq_zero, hα]
    · simp [hx₁ j (Nat.le_of_not_lt hj)]
  change (Finset.univ.filter fun j : Fin m ↦ (α • x₁ - x₂) j ≠ 0).card =
    (Finset.univ.filter fun j : Fin m ↦ x₁ j ≠ 0).card +
      (Finset.univ.filter fun j : Fin m ↦ x₂ j ≠ 0).card
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Candidate vector reconstructed in Algorithm 2 from a colliding pair `(x₁, x₂)` and scalar `α`
across the information/redundancy partition `σ : Fin n ≃ Fin m ⊕ Fin r`. -/
noncomputable def projectiveSternCandidate [Field F] [DecidableEq F] {n m r l : ℕ}
    (H' : Matrix (Fin r) (Fin n) F) (σ : Fin n ≃ Fin m ⊕ Fin r) (hl : l ≤ r)
    (x₁ x₂ : Fin m → F) (α : F) : Fin n → F :=
  let R' := windowMatrix H' σ hl
  let uI := α • particularRepr R' (toProjQuot (F := F) x₁) -
    particularRepr R' (toProjQuot (F := F) x₂)
  reassembleVec σ uI (-(sysParityMatrix H' σ *ᵥ uI))

/-- Definitional expansion of `projectiveSternCandidate`. -/
theorem projectiveSternCandidate_def [Field F] [DecidableEq F] {n m r l : ℕ}
    (H' : Matrix (Fin r) (Fin n) F) (σ : Fin n ≃ Fin m ⊕ Fin r) (hl : l ≤ r)
    (x₁ x₂ : Fin m → F) (α : F) :
    projectiveSternCandidate H' σ hl x₁ x₂ α =
      let R' := windowMatrix H' σ hl
      let uI := α • particularRepr R' (toProjQuot (F := F) x₁) -
        particularRepr R' (toProjQuot (F := F) x₂)
      reassembleVec σ uI (-(sysParityMatrix H' σ *ᵥ uI)) :=
  rfl

/-- **Soundness of Projective Stern (Algorithm 2)**: for any pair `(x₁, x₂)` of
weight-`p` vectors supported on the two halves of `I`, if their particular representatives collide
under `R'` (either in the zero-image branch `R' *ᵥ \bar{x}_1 = 0` with `α ≠ 0`, or in the nonzero
collision branch `R' *ᵥ \bar{x}_1 = R' *ᵥ \bar{x}_2 ≠ 0` with `α = 1`) and the remaining
redundancy weight is `t - 2p`, then `projectiveSternCandidate H' σ hl x₁ x₂ α` is a weight-`t`
codeword in `H'.checkedBy` that vanishes on the `l`-coordinate window of `J`. -/
theorem projectiveStern_sound [Field F] [DecidableEq F] {n m r l t p : ℕ}
    {H' : Matrix (Fin r) (Fin n) F} {σ : Fin n ≃ Fin m ⊕ Fin r} {hl : l ≤ r}
    (hHJ : IsUnit (redundancySubmatrix H' σ))
    {x₁ x₂ : Fin m → F} {α : F}
    (hx₁_supp : ∀ j : Fin m, m / 2 ≤ j.1 → x₁ j = 0) (hx₁_wt : hammingNorm x₁ = p)
    (hx₂_supp : ∀ j : Fin m, j.1 < m / 2 → x₂ j = 0) (hx₂_wt : hammingNorm x₂ = p)
    (hp : 2 * p ≤ t)
    (hbranch :
      (windowMatrix H' σ hl *ᵥ particularRepr (windowMatrix H' σ hl) (toProjQuot (F := F) x₁) = 0 ∧
        windowMatrix H' σ hl *ᵥ particularRepr (windowMatrix H' σ hl) (toProjQuot (F := F) x₂) = 0 ∧
        α ≠ 0) ∨
      (windowMatrix H' σ hl *ᵥ particularRepr (windowMatrix H' σ hl) (toProjQuot (F := F) x₁) =
        windowMatrix H' σ hl *ᵥ particularRepr (windowMatrix H' σ hl) (toProjQuot (F := F) x₂) ∧
        windowMatrix H' σ hl *ᵥ particularRepr (windowMatrix H' σ hl) (toProjQuot (F := F) x₁) ≠ 0 ∧
        α = 1))
    (hcheck :
      hammingNorm (sysParityMatrix H' σ *ᵥ
        (α • particularRepr (windowMatrix H' σ hl) (toProjQuot (F := F) x₁) -
          particularRepr (windowMatrix H' σ hl) (toProjQuot (F := F) x₂))) = t - 2 * p) :
    projectiveSternCandidate H' σ hl x₁ x₂ α ∈ H'.checkedBy ∧
      hammingNorm (projectiveSternCandidate H' σ hl x₁ x₂ α) = t ∧
      ∀ i : Fin l,
        projectiveSternCandidate H' σ hl x₁ x₂ α (σ.symm (Sum.inr (Fin.castLE hl i))) = 0 := by
  set R' := windowMatrix H' σ hl
  set xbar₁ := particularRepr R' (toProjQuot (F := F) x₁)
  set xbar₂ := particularRepr R' (toProjQuot (F := F) x₂)
  set uI := α • xbar₁ - xbar₂
  have hα : α ≠ 0 := by
    rcases hbranch with ⟨_, _, hα⟩ | ⟨_, _, rfl⟩
    · exact hα
    · exact one_ne_zero
  have hR'uI : R' *ᵥ uI = 0 := by
    simp only [uI, Matrix.mulVec_sub, Matrix.mulVec_smul]
    rcases hbranch with ⟨h1, h2, _⟩ | ⟨heq, _, rfl⟩
    · rw [h1, h2, _root_.smul_zero, sub_self]
    · rw [one_smul, heq, sub_self]
  obtain ⟨u₁, hu₁⟩ := (toProjQuot_eq_iff (F := F) xbar₁ x₁).mp (toProjQuot_particularRepr R' _)
  obtain ⟨u₂, hu₂⟩ := (toProjQuot_eq_iff (F := F) xbar₂ x₂).mp (toProjQuot_particularRepr R' _)
  have hxbar₁_supp : ∀ j : Fin m, m / 2 ≤ j.1 → xbar₁ j = 0 := fun j hj ↦ by
    rw [← hu₁, Units.smul_def, Pi.smul_apply, hx₁_supp j hj, smul_zero]
  have hxbar₂_supp : ∀ j : Fin m, j.1 < m / 2 → xbar₂ j = 0 := fun j hj ↦ by
    rw [← hu₂, Units.smul_def, Pi.smul_apply, hx₂_supp j hj, smul_zero]
  have hxbar₁_wt : hammingNorm xbar₁ = p := by
    rw [← hu₁, Units.smul_def,
      hammingNorm_smul (fun _ _ _ h ↦ mul_right_injective₀ u₁.ne_zero h), hx₁_wt]
  have hxbar₂_wt : hammingNorm xbar₂ = p := by
    rw [← hu₂, Units.smul_def,
      hammingNorm_smul (fun _ _ _ h ↦ mul_right_injective₀ u₂.ne_zero h), hx₂_wt]
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · rw [Matrix.mem_checkedBy_iff, projectiveSternCandidate_def]
    exact mulVec_reassembleVec_sysParityMatrix_eq_zero hHJ uI
  · rw [projectiveSternCandidate_def, hammingNorm_reassembleVec, hammingNorm_neg, hcheck,
      hammingNorm_split_half hxbar₁_supp hxbar₂_supp hα, hxbar₁_wt, hxbar₂_wt]
    omega
  · simp only [projectiveSternCandidate_def, reassembleVec_inr, Pi.neg_apply, neg_eq_zero]
    exact congrFun hR'uI i

/-- **Completeness of Projective Stern (Algorithm 2)**: any weight-`t` codeword
`e ∈ H'.checkedBy` whose restriction to `I` splits into halves `(x₁, x₂)` of weights `(p, p)`
and whose first `l` coordinates in `J` vanish induces a collision
`R' *ᵥ \bar{x}_1 = R' *ᵥ \bar{x}_2` and is recovered up to a nonzero scalar multiple `c • e` by
`projectiveSternCandidate`. -/
theorem projectiveStern_complete [Field F] [DecidableEq F] {n m r l t p : ℕ}
    {H' : Matrix (Fin r) (Fin n) F} {σ : Fin n ≃ Fin m ⊕ Fin r} {hl : l ≤ r}
    (hHJ : IsUnit (redundancySubmatrix H' σ))
    {e : Fin n → F} (he_code : e ∈ H'.checkedBy) (he_wt : hammingNorm e = t)
    (hx₁_wt :
      hammingNorm (fun j : Fin m ↦ if j.1 < m / 2 then e (σ.symm (Sum.inl j)) else 0) = p)
    (hx₂_wt :
      hammingNorm (fun j : Fin m ↦ if m / 2 ≤ j.1 then -e (σ.symm (Sum.inl j)) else 0) = p)
    (hwin : ∀ i : Fin l, e (σ.symm (Sum.inr (Fin.castLE hl i))) = 0) :
    let R' := windowMatrix H' σ hl
    let x₁ : Fin m → F := fun j ↦ if j.1 < m / 2 then e (σ.symm (Sum.inl j)) else 0
    let x₂ : Fin m → F := fun j ↦ if m / 2 ≤ j.1 then -e (σ.symm (Sum.inl j)) else 0
    R' *ᵥ particularRepr R' (toProjQuot (F := F) x₁) =
        R' *ᵥ particularRepr R' (toProjQuot (F := F) x₂) ∧
      ∃ (α : F) (c : Fˣ),
        ((R' *ᵥ particularRepr R' (toProjQuot (F := F) x₁) = 0 ∧ α ≠ 0) ∨
          (R' *ᵥ particularRepr R' (toProjQuot (F := F) x₁) ≠ 0 ∧ α = 1)) ∧
        hammingNorm (sysParityMatrix H' σ *ᵥ
          (α • particularRepr R' (toProjQuot (F := F) x₁) -
            particularRepr R' (toProjQuot (F := F) x₂))) = t - 2 * p ∧
        projectiveSternCandidate H' σ hl x₁ x₂ α = c • e := by
  dsimp only
  set R' := windowMatrix H' σ hl
  set eI : Fin m → F := fun j ↦ e (σ.symm (Sum.inl j))
  set eJ : Fin r → F := fun k ↦ e (σ.symm (Sum.inr k))
  set x₁ : Fin m → F := fun j ↦ if j.1 < m / 2 then eI j else 0
  set x₂ : Fin m → F := fun j ↦ if m / 2 ≤ j.1 then -eI j else 0
  have he_eq : e = reassembleVec σ eI eJ := eq_reassembleVec σ e
  have heI_sub : x₁ - x₂ = eI := by
    ext j; simp only [x₁, x₂, Pi.sub_apply]; split_ifs <;> simp at * <;> omega
  have heJ_eq : eJ = -(sysParityMatrix H' σ *ᵥ eI) := by
    have h0 : H' *ᵥ e = 0 := Matrix.mem_checkedBy_iff.mp he_code
    rw [he_eq, mulVec_reassembleVec] at h0
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hHJ
    have hmul := congrArg ((redundancySubmatrix H' σ)⁻¹ *ᵥ ·) h0
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact eq_neg_of_add_eq_zero_right hmul
  have hR'eI : R' *ᵥ eI = 0 := by
    ext i; have hi := hwin i; change eJ (Fin.castLE hl i) = 0 at hi
    rwa [heJ_eq, Pi.neg_apply, neg_eq_zero] at hi
  have hR'x : R' *ᵥ x₁ = R' *ᵥ x₂ := sub_eq_zero.mp (by rw [← Matrix.mulVec_sub, heI_sub, hR'eI])
  set xbar₁ := particularRepr R' (toProjQuot (F := F) x₁)
  set xbar₂ := particularRepr R' (toProjQuot (F := F) x₂)
  obtain ⟨u₁, hu₁⟩ := (toProjQuot_eq_iff (F := F) xbar₁ x₁).mp (toProjQuot_particularRepr R' _)
  obtain ⟨u₂, hu₂⟩ := (toProjQuot_eq_iff (F := F) xbar₂ x₂).mp (toProjQuot_particularRepr R' _)
  have hwt_sum : hammingNorm eI + hammingNorm eJ = t := by
    rw [← hammingNorm_reassembleVec σ eI eJ, ← he_eq, he_wt]
  have hwt_eI : hammingNorm eI = 2 * p := by
    rw [← heI_sub, ← one_smul F x₁,
      hammingNorm_split_half (fun j hj ↦ by simp [x₁, Nat.not_lt_of_ge hj])
        (fun j hj ↦ by simp [x₂, Nat.not_le_of_gt hj]) one_ne_zero, hx₁_wt, hx₂_wt]; omega
  have hcand : ∀ (α : F) (u₂ : Fˣ), α • xbar₁ - xbar₂ = (u₂ : F) • eI →
      hammingNorm (sysParityMatrix H' σ *ᵥ (α • xbar₁ - xbar₂)) = t - 2 * p ∧
        projectiveSternCandidate H' σ hl x₁ x₂ α = u₂ • e := by
    intro α u₂ huI
    refine ⟨?_, ?_⟩
    · rw [huI, Matrix.mulVec_smul,
        hammingNorm_smul (fun _ _ _ h ↦ mul_right_injective₀ u₂.ne_zero h)]
      have heJ_norm : hammingNorm (sysParityMatrix H' σ *ᵥ eI) = hammingNorm eJ := by
        rw [heJ_eq, hammingNorm_neg]
      omega
    · rw [projectiveSternCandidate_def]; dsimp only
      rw [huI, Matrix.mulVec_smul, ← smul_neg, ← heJ_eq]
      ext z; simp only [reassembleVec, Function.comp_apply, Pi.smul_apply, Units.smul_def]
      conv_rhs => rw [he_eq]
      simp only [reassembleVec, Function.comp_apply]; cases σ z <;> simp
  by_cases hR'0 : R' *ᵥ x₁ = 0
  · have h1 : R' *ᵥ xbar₁ = 0 := (mulVec_particularRepr_eq_zero_iff R' x₁).mpr hR'0
    have h2 : R' *ᵥ xbar₂ = 0 :=
      (mulVec_particularRepr_eq_zero_iff R' x₂).mpr (hR'x.symm.trans hR'0)
    have huI : ((u₂ : F) * (u₁ : F)⁻¹) • xbar₁ - xbar₂ = (u₂ : F) • eI := by
      rw [← hu₁, ← hu₂, Units.smul_def, Units.smul_def, smul_smul, mul_assoc,
        inv_mul_cancel₀ u₁.ne_zero, mul_one, ← smul_sub, heI_sub]
    obtain ⟨hw, hr⟩ := hcand ((u₂ : F) * (u₁ : F)⁻¹) u₂ huI
    exact ⟨h1.trans h2.symm, (u₂ : F) * (u₁ : F)⁻¹, u₂,
      Or.inl ⟨h1, mul_ne_zero u₂.ne_zero (inv_ne_zero u₁.ne_zero)⟩, hw, hr⟩
  · have hR'x₂ : R' *ᵥ x₂ ≠ 0 := by rwa [← hR'x]
    have h1_one := firstNonzeroVal_mulVec_particularRepr R' hR'0
    have h2_one := firstNonzeroVal_mulVec_particularRepr R' hR'x₂
    change firstNonzeroVal (R' *ᵥ xbar₁) = 1 at h1_one
    change firstNonzeroVal (R' *ᵥ xbar₂) = 1 at h2_one
    rw [← hu₁, Units.smul_def, Matrix.mulVec_smul, firstNonzeroVal_smul] at h1_one
    rw [← hu₂, Units.smul_def, Matrix.mulVec_smul, firstNonzeroVal_smul, ← hR'x] at h2_one
    have hu_eq : (u₁ : F) = (u₂ : F) :=
      mul_right_cancel₀ (mt firstNonzeroVal_eq_zero_iff.mp hR'0) (h1_one.trans h2_one.symm)
    have hcoll : R' *ᵥ xbar₁ = R' *ᵥ xbar₂ := by
      rw [← hu₁, ← hu₂, Units.smul_def, Units.smul_def, hu_eq, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hR'x]
    have h1_ne : R' *ᵥ xbar₁ ≠ 0 := fun h0 ↦ hR'0 ((mulVec_particularRepr_eq_zero_iff R' x₁).mp h0)
    have huI : (1 : F) • xbar₁ - xbar₂ = (u₂ : F) • eI := by
      rw [one_smul, ← hu₁, ← hu₂, Units.smul_def, Units.smul_def, hu_eq, ← smul_sub, heI_sub]
    obtain ⟨hw, hr⟩ := hcand 1 u₂ huI
    exact ⟨hcoll, 1, u₂, Or.inr ⟨h1_ne, rfl⟩, hw, hr⟩

end ProjectiveSternAlgorithm

/-! ### 4. Leading-One Representative, Scale Bridge, and Collision Count (Eqs. (5.38)–(5.41)) -/

section LeadingOneAndCollisionCount

/-- Second canonical representative `\hat{x}` of `x : Fin m → F`, scaling `x` so that its first
nonzero coordinate equals `1` (and mapping `0` to `0`). -/
def leadingOneRepr {F : Type*} [Field F] [DecidableEq F] {m : ℕ} (x : Fin m → F) : Fin m → F :=
  (firstNonzeroVal x)⁻¹ • x

/-- Definitional expansion of `leadingOneRepr`. -/
theorem leadingOneRepr_def {F : Type*} [Field F] [DecidableEq F] {m : ℕ} (x : Fin m → F) :
    leadingOneRepr x = (firstNonzeroVal x)⁻¹ • x := rfl

/-- `leadingOneRepr 0 = 0`. -/
@[simp]
theorem leadingOneRepr_zero {F : Type*} [Field F] [DecidableEq F] {m : ℕ} :
    leadingOneRepr (0 : Fin m → F) = 0 := by simp [leadingOneRepr_def]

/-- `leadingOneRepr x` belongs to the projective class `[x]`. -/
@[simp]
theorem toProjQuot_leadingOneRepr {F : Type*} [Field F] [DecidableEq F] {m : ℕ} (x : Fin m → F) :
    toProjQuot (F := F) (leadingOneRepr x) = toProjQuot x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [leadingOneRepr_def, toProjQuot_smul (inv_ne_zero (mt firstNonzeroVal_eq_zero_iff.mp hx))]

/-- When `x ≠ 0`, `leadingOneRepr x` has first nonzero entry equal to `1`. -/
theorem firstNonzeroVal_leadingOneRepr {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    {x : Fin m → F} (hx : x ≠ 0) :
    firstNonzeroVal (leadingOneRepr x) = 1 := by
  rw [leadingOneRepr_def, firstNonzeroVal_smul,
    inv_mul_cancel₀ (mt firstNonzeroVal_eq_zero_iff.mp hx)]

/-- Uniqueness of the leading-one class representative for nonzero vectors. -/
theorem leadingOneRepr_unique {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    {x y : Fin m → F} (hy_cls : toProjQuot (F := F) y = toProjQuot x)
    (hy_one : firstNonzeroVal y = 1) :
    y = leadingOneRepr x := by
  obtain ⟨u, hu⟩ := (toProjQuot_eq_iff (F := F) y x).mp hy_cls
  have h1 := hy_one
  rw [← hu, Units.smul_def, firstNonzeroVal_smul] at h1
  rw [← hu, Units.smul_def, eq_inv_of_mul_eq_one_left h1, leadingOneRepr_def]

/-- Scale bridge between the two projective representatives `\bar{x}` and `\hat{x}`: there exists
a unit `α : Fˣ` such that `particularRepr R (toProjQuot x) = α • leadingOneRepr x`. -/
theorem exists_units_particularRepr_eq_smul_leadingOneRepr {F : Type*} [Field F] [DecidableEq F]
    {l m : ℕ} (R : Matrix (Fin l) (Fin m) F) (x : Fin m → F) :
    ∃ α : Fˣ, particularRepr R (toProjQuot (F := F) x) = α • leadingOneRepr x := by
  have hcls : toProjQuot (F := F) (particularRepr R (toProjQuot x)) =
      toProjQuot (leadingOneRepr x) := by rw [toProjQuot_particularRepr, toProjQuot_leadingOneRepr]
  obtain ⟨α, hα⟩ := (toProjQuot_eq_iff (F := F) _ _).mp hcls
  exact ⟨α, hα.symm⟩

/-- Expected projective collision count cancellation identity:
`(L₁ * L₂ / (1 + (q^l - 1) / (q - 1))) * ((q - 1) * (1 / q^l) + (1 - 1 / q^l)) =
(q - 1) * L₁ * L₂ / q^l`. -/
theorem projectiveCollisionCount_identity {q : ℕ} (hq : 1 < q) (l : ℕ) (L₁ L₂ : ℝ) :
    (L₁ * L₂ / (1 + ((q : ℝ) ^ l - 1) / (q - 1))) *
        ((q - 1) * (1 / (q : ℝ) ^ l) + (1 - 1 / (q : ℝ) ^ l)) =
      (q - 1) * L₁ * L₂ / (q : ℝ) ^ l := by
  have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_ne : (q : ℝ) ≠ 0 := by linarith
  have hqm1_ne : (q : ℝ) - 1 ≠ 0 := by linarith
  have hql_ne : (q : ℝ) ^ l ≠ 0 := pow_ne_zero l hq_ne
  have hql_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ l := one_le_pow₀ hq_gt1.le
  have hnum_ne : (q : ℝ) ^ l + (q : ℝ) - 2 ≠ 0 := by linarith
  have hden_eq : 1 + ((q : ℝ) ^ l - 1) / ((q : ℝ) - 1) =
      ((q : ℝ) ^ l + (q : ℝ) - 2) / ((q : ℝ) - 1) := by field_simp [hqm1_ne]; ring
  have hprob_eq : ((q : ℝ) - 1) * (1 / (q : ℝ) ^ l) + (1 - 1 / (q : ℝ) ^ l) =
      ((q : ℝ) ^ l + (q : ℝ) - 2) / (q : ℝ) ^ l := by field_simp [hql_ne]; ring
  rw [hden_eq, hprob_eq]; field_simp [hqm1_ne, hql_ne, hnum_ne]

/-- Concrete witness over `\mathbb{F}_{256}` verifying the projective quotient cardinality on
`\mathbb{F}_{256}^2` (`1 + (256^2 - 1) / 255 = 258`). -/
theorem witness_projQuot_gf256 :
    Nat.card (ProjQuot (GaloisField 2 8) (Fin 2 → GaloisField 2 8)) = 258 := by
  let _ : Fintype (GaloisField 2 8) := Fintype.ofFinite (GaloisField 2 8)
  have hcard : Fintype.card (GaloisField 2 8) = 256 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 8 (by norm_num)]; norm_num
  rw [Nat.card_eq_fintype_card]; convert card_projQuot 2
  rw [hcard]; norm_num

end LeadingOneAndCollisionCount

end Papers.arxiv_2312_02607
