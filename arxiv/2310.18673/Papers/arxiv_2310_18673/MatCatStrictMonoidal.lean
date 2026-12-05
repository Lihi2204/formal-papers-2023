/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Orendain, Ruben Maldonado,
   "Internalizations of decorated bicategories via $\pi_2$-indexings", arXiv:2310.18673,
   https://arxiv.org/abs/2310.18673, DOI: https://doi.org/10.1007/s10485-024-09774-z. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_18673/README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Kronecker
public import Mathlib.CategoryTheory.Bicategory.SingleObj
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Strict Monoidal Category of Matrices and `MonoidalSingleObj`

Constructs the strict monoidal category `MatCat K` of finite-dimensional matrices over a
commutative ring `K` using `Matrix.kroneckerReindex` for the tensor product of morphisms,
establishes the strictness instance `Bicategory.Strict (MonoidalSingleObj (MatCat K))`, and
identifies `End (𝟙_ (MatCat K))` multiplicatively with `K` via `matCatEndUnitEquiv`.

## Main declarations

- `MatCat`: objects of the matrix category indexed by dimension `dim : ℕ`.
- `MatCat.instCategory`, `MatCat.instMonoidalCategory`: category and monoidal structure on
  `MatCat K` via matrix multiplication and `Matrix.kroneckerReindex`.
- `MatCat.instStrictMonoidalSingleObj`: `Bicategory.Strict (MonoidalSingleObj (MatCat K))`.
- `matCatEndUnitEquiv`, `matCatEndUnitEquiv_smul`: multiplicative equivalence
  `End (𝟙_ (MatCat K)) ≃* K` and scalar action on morphisms out of the unit object.

## Source correspondence

Supports the matrix-category specialization of Section 5, Example `\label{ex:tensorcatsdoublecats}`
(`main.tex`, lines 3136–3315) of `arXiv:2310.18673`, under
standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_18673

open CategoryTheory

universe u

/-- Object of the strict monoidal category `MatCat K` of matrices over `K`, indexed by
dimension `dim : ℕ`. -/
@[ext]
structure MatCat (_K : Type u) : Type where
  /-- Construct an object of `MatCat K` of dimension `dim`. -/
  mk ::
  /-- Matrix dimension (rank) of the object. -/
  dim : ℕ

namespace MatCat

section CategoryStructure

/-- Category structure on `MatCat K` whose morphisms `m ⟶ n` are `m.dim × n.dim` matrices over
`K` with matrix multiplication as composition. -/
@[implicit_reducible]
instance instCategory (K : Type u) [CommRing K] : Category.{u} (MatCat K) where
  Hom m n := Matrix (Fin m.dim) (Fin n.dim) K
  id _ := 1
  comp A B := A * B
  id_comp A := Matrix.one_mul A
  comp_id A := Matrix.mul_one A
  assoc A B C := Matrix.mul_assoc A B C

/-- The identity morphism of `m : MatCat K` is the identity matrix `1`. -/
lemma id_eq_one (K : Type u) [CommRing K] (m : MatCat K) :
    (𝟙 m : m ⟶ m) = (1 : Matrix (Fin m.dim) (Fin m.dim) K) :=
  rfl

/-- Composition in `MatCat K` is matrix multiplication. -/
lemma comp_eq_mul {K : Type u} [CommRing K] {m n p : MatCat K}
    (A : Matrix (Fin m.dim) (Fin n.dim) K) (B : Matrix (Fin n.dim) (Fin p.dim) K) :
    (show m ⟶ n from A) ≫ (show n ⟶ p from B) = (show m ⟶ p from A * B) :=
  rfl

/-- Naturality square for `eqToHom` on `MatCat K` from entrywise equality after index casts. -/
lemma eqToHom_comp_eq_comp_eqToHom {K : Type u} [CommRing K] {d₁ d₂ d₃ d₄ : ℕ}
    (hL : d₁ = d₃) (hR : d₂ = d₄)
    (A : (⟨d₁⟩ : MatCat K) ⟶ ⟨d₂⟩) (B : (⟨d₃⟩ : MatCat K) ⟶ ⟨d₄⟩)
    (h : ∀ (i : Fin d₁) (j : Fin d₂), A i j = B (i.cast hL) (j.cast hR)) :
    A ≫ eqToHom (congrArg MatCat.mk hR) = eqToHom (congrArg MatCat.mk hL) ≫ B := by
  subst hL hR
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact Matrix.ext h

/-- Entrywise formula for `eqToHom` in `MatCat K`. -/
lemma eqToHom_apply {K : Type u} [CommRing K] {m n : MatCat K} (h : m = n)
    (i : Fin m.dim) (j : Fin n.dim) :
    (eqToHom h : m ⟶ n) i j = if (i : ℕ) = j then 1 else 0 := by
  subst h
  simp [id_eq_one, Matrix.one_apply, Fin.ext_iff]

/-- Composing on the right with `eqToHom` casts column indices. -/
lemma comp_eqToHom_apply {K : Type u} [CommRing K] {m n p : MatCat K} (A : m ⟶ n) (h : n = p)
    (i : Fin m.dim) (j : Fin p.dim) :
    (A ≫ eqToHom h) i j = A i (j.cast (congrArg MatCat.dim h).symm) := by
  subst h
  simp

/-- Composing on the left with `eqToHom` casts row indices. -/
lemma eqToHom_comp_apply {K : Type u} [CommRing K] {m n p : MatCat K} (h : m = n) (B : n ⟶ p)
    (i : Fin m.dim) (j : Fin p.dim) :
    (eqToHom h ≫ B) i j = B (i.cast (congrArg MatCat.dim h)) j := by
  subst h
  simp

end CategoryStructure

section MonoidalStructure

open scoped MonoidalCategory

private lemma fin_divNat_divNat {a₁ a₂ a₃ : ℕ} (i : Fin ((a₁ * a₂) * a₃)) :
    i.divNat.divNat = (i.cast (Nat.mul_assoc a₁ a₂ a₃)).divNat := by
  ext
  simp only [Fin.coe_divNat, Fin.val_cast]
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm a₃ a₂]

private lemma fin_divNat_modNat {a₁ a₂ a₃ : ℕ} (i : Fin ((a₁ * a₂) * a₃)) :
    i.divNat.modNat = (i.cast (Nat.mul_assoc a₁ a₂ a₃)).modNat.divNat := by
  ext
  simp only [Fin.coe_modNat, Fin.coe_divNat, Fin.val_cast]
  have ha₃ : 0 < a₃ := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact Fin.elim0 i)
  have ha₂ : 0 < a₂ := Nat.pos_of_ne_zero fun h ↦ by
    subst h
    simp only [mul_zero, zero_mul] at i
    exact Fin.elim0 i
  have hmod : i.val % (a₂ * a₃) = a₃ * ((i.val / a₃) % a₂) + i.val % a₃ := by
    have hdiv :
        i.val = (a₂ * a₃) * (i.val / a₃ / a₂) + (a₃ * ((i.val / a₃) % a₂) + i.val % a₃) := by
      calc i.val = a₃ * (i.val / a₃) + i.val % a₃ := (Nat.div_add_mod i.val a₃).symm
        _ = a₃ * (a₂ * (i.val / a₃ / a₂) + (i.val / a₃) % a₂) + i.val % a₃ := by
            rw [Nat.div_add_mod (i.val / a₃) a₂]
        _ = (a₂ * a₃) * (i.val / a₃ / a₂) + (a₃ * ((i.val / a₃) % a₂) + i.val % a₃) := by
            ring
    have hlt : a₃ * ((i.val / a₃) % a₂) + i.val % a₃ < a₂ * a₃ := by
      have h1 : (i.val / a₃) % a₂ ≤ a₂ - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ ha₂)
      have h2 : i.val % a₃ < a₃ := Nat.mod_lt _ ha₃
      calc a₃ * ((i.val / a₃) % a₂) + i.val % a₃
          < a₃ * ((i.val / a₃) % a₂) + a₃ := Nat.add_lt_add_left h2 _
        _ = ((i.val / a₃) % a₂ + 1) * a₃ := by ring
        _ ≤ a₂ * a₃ := Nat.mul_le_mul_right a₃ (by omega)
    conv_rhs => rw [← Nat.mod_eq_of_lt hlt]
    conv_lhs => rw [hdiv, Nat.mul_add_mod]
  rw [hmod, Nat.mul_add_div ha₃, Nat.div_eq_of_lt (Nat.mod_lt _ ha₃), Nat.add_zero]

private lemma fin_modNat_eq_cast_modNat_modNat {a₁ a₂ a₃ : ℕ} (i : Fin ((a₁ * a₂) * a₃)) :
    i.modNat = (i.cast (Nat.mul_assoc a₁ a₂ a₃)).modNat.modNat := by
  ext
  simp only [Fin.coe_modNat, Fin.val_cast]
  exact (Nat.mod_mod_of_dvd i.val (dvd_mul_left a₃ a₂)).symm

private lemma whiskerRight_eqToHom {K : Type u} [CommRing K] {m₁ m₂ : MatCat K}
    (h : m₁ = m₂) (p : MatCat K) :
    (PaperLib.Matrix.kroneckerReindex (eqToHom h : m₁ ⟶ m₂)
        (1 : Matrix (Fin p.dim) (Fin p.dim) K) :
        (⟨m₁.dim * p.dim⟩ : MatCat K) ⟶ ⟨m₂.dim * p.dim⟩) =
      eqToHom (congrArg (fun x : MatCat K ↦ (⟨x.dim * p.dim⟩ : MatCat K)) h) := by
  subst h
  change PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin m₁.dim) (Fin m₁.dim) K)
      (1 : Matrix (Fin p.dim) (Fin p.dim) K) = 1
  exact PaperLib.Matrix.kroneckerReindex_one_one

private lemma whiskerLeft_eqToHom {K : Type u} [CommRing K] (m : MatCat K) {p₁ p₂ : MatCat K}
    (h : p₁ = p₂) :
    (PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin m.dim) (Fin m.dim) K)
        (eqToHom h : p₁ ⟶ p₂) :
        (⟨m.dim * p₁.dim⟩ : MatCat K) ⟶ ⟨m.dim * p₂.dim⟩) =
      eqToHom (congrArg (fun x : MatCat K ↦ (⟨m.dim * x.dim⟩ : MatCat K)) h) := by
  subst h
  change PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin m.dim) (Fin m.dim) K)
      (1 : Matrix (Fin p₁.dim) (Fin p₁.dim) K) = 1
  exact PaperLib.Matrix.kroneckerReindex_one_one

/-- Strict monoidal category structure on `MatCat K`, with tensor product of dimensions on
objects and `PaperLib.Matrix.kroneckerReindex` on morphisms. -/
@[implicit_reducible]
instance instMonoidalCategory (K : Type u) [CommRing K] : MonoidalCategory (MatCat K) where
  tensorObj m n := ⟨m.dim * n.dim⟩
  tensorUnit := ⟨1⟩
  tensorHom A B := PaperLib.Matrix.kroneckerReindex A B
  whiskerLeft m _ _ B := PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin m.dim) (Fin m.dim) K) B
  whiskerRight A n := PaperLib.Matrix.kroneckerReindex A (1 : Matrix (Fin n.dim) (Fin n.dim) K)
  associator m n p := eqToIso (congrArg MatCat.mk (Nat.mul_assoc m.dim n.dim p.dim))
  leftUnitor m := eqToIso (congrArg MatCat.mk (Nat.one_mul m.dim))
  rightUnitor m := eqToIso (congrArg MatCat.mk (Nat.mul_one m.dim))
  tensorHom_def {X₁ Y₁ X₂ Y₂} A B := by
    let A' : Matrix (Fin X₁.dim) (Fin Y₁.dim) K := A
    let B' : Matrix (Fin X₂.dim) (Fin Y₂.dim) K := B
    change PaperLib.Matrix.kroneckerReindex A' B' =
      PaperLib.Matrix.kroneckerReindex A' 1 * PaperLib.Matrix.kroneckerReindex 1 B'
    rw [← PaperLib.Matrix.kroneckerReindex_mul, Matrix.mul_one, Matrix.one_mul]
  id_tensorHom_id m n := PaperLib.Matrix.kroneckerReindex_one_one
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := (PaperLib.Matrix.kroneckerReindex_mul f₁ g₁ f₂ g₂).symm
  whiskerLeft_id m n := PaperLib.Matrix.kroneckerReindex_one_one
  id_whiskerRight m n := PaperLib.Matrix.kroneckerReindex_one_one
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    refine eqToHom_comp_eq_comp_eqToHom (Nat.mul_assoc _ _ _) (Nat.mul_assoc _ _ _) _ _ ?_
    intro i j
    let f₁' : Matrix (Fin X₁.dim) (Fin Y₁.dim) K := f₁
    let f₂' : Matrix (Fin X₂.dim) (Fin Y₂.dim) K := f₂
    let f₃' : Matrix (Fin X₃.dim) (Fin Y₃.dim) K := f₃
    change PaperLib.Matrix.kroneckerReindex (PaperLib.Matrix.kroneckerReindex f₁' f₂') f₃' i j =
      PaperLib.Matrix.kroneckerReindex f₁' (PaperLib.Matrix.kroneckerReindex f₂' f₃')
        (i.cast (Nat.mul_assoc X₁.dim X₂.dim X₃.dim))
        (j.cast (Nat.mul_assoc Y₁.dim Y₂.dim Y₃.dim))
    rw [PaperLib.Matrix.kroneckerReindex_apply, PaperLib.Matrix.kroneckerReindex_apply,
      PaperLib.Matrix.kroneckerReindex_apply, PaperLib.Matrix.kroneckerReindex_apply,
      fin_divNat_divNat, fin_divNat_divNat, fin_divNat_modNat, fin_divNat_modNat,
      fin_modNat_eq_cast_modNat_modNat, fin_modNat_eq_cast_modNat_modNat, mul_assoc]
  leftUnitor_naturality {X Y} f := by
    refine eqToHom_comp_eq_comp_eqToHom (Nat.one_mul X.dim) (Nat.one_mul Y.dim) _ _ ?_
    intro i j
    let f' : Matrix (Fin X.dim) (Fin Y.dim) K := f
    change PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin 1) (Fin 1) K) f' i j =
      f' (i.cast (Nat.one_mul X.dim)) (j.cast (Nat.one_mul Y.dim))
    rw [PaperLib.Matrix.kroneckerReindex_apply]
    have hi0 : i.divNat = 0 := Fin.eq_zero _
    have hj0 : j.divNat = 0 := Fin.eq_zero _
    have him : i.modNat = i.cast (Nat.one_mul X.dim) := by
      ext
      simp [Fin.coe_modNat, Nat.mod_eq_of_lt (by simpa [Nat.one_mul] using i.isLt)]
    have hjm : j.modNat = j.cast (Nat.one_mul Y.dim) := by
      ext
      simp [Fin.coe_modNat, Nat.mod_eq_of_lt (by simpa [Nat.one_mul] using j.isLt)]
    rw [hi0, hj0, him, hjm, Matrix.one_apply_eq, one_mul]
  rightUnitor_naturality {X Y} f := by
    refine eqToHom_comp_eq_comp_eqToHom (Nat.mul_one X.dim) (Nat.mul_one Y.dim) _ _ ?_
    intro i j
    let f' : Matrix (Fin X.dim) (Fin Y.dim) K := f
    change PaperLib.Matrix.kroneckerReindex f' (1 : Matrix (Fin 1) (Fin 1) K) i j =
      f' (i.cast (Nat.mul_one X.dim)) (j.cast (Nat.mul_one Y.dim))
    rw [PaperLib.Matrix.kroneckerReindex_apply]
    have hi0 : i.modNat = 0 := Fin.eq_zero _
    have hj0 : j.modNat = 0 := Fin.eq_zero _
    have hid : i.divNat = i.cast (Nat.mul_one X.dim) := by ext; simp [Fin.coe_divNat]
    have hjd : j.divNat = j.cast (Nat.mul_one Y.dim) := by ext; simp [Fin.coe_divNat]
    rw [hi0, hj0, hid, hjd, Matrix.one_apply_eq, mul_one]
  pentagon W X Y Z := by
    simp only [eqToIso.hom]
    rw [whiskerRight_eqToHom, whiskerLeft_eqToHom]
    simp only [eqToHom_trans]
  triangle X Y := by
    simp only [eqToIso.hom]
    rw [whiskerLeft_eqToHom, whiskerRight_eqToHom]
    simp only [eqToHom_trans]

/-- Dimension of the tensor product `m ⊗ n` in `MatCat K`. -/
@[simp]
lemma tensorObj_dim {K : Type u} [CommRing K] (m n : MatCat K) :
    (m ⊗ n).dim = m.dim * n.dim :=
  rfl

/-- Dimension of the monoidal unit `𝟙_ (MatCat K)`. -/
@[simp]
lemma tensorUnit_dim (K : Type u) [CommRing K] : (𝟙_ (MatCat K)).dim = 1 :=
  rfl

/-- Tensor product of morphisms in `MatCat K` equals `PaperLib.Matrix.kroneckerReindex`. -/
lemma tensorHom_eq {K : Type u} [CommRing K] {m₁ n₁ m₂ n₂ : MatCat K}
    (A : m₁ ⟶ n₁) (B : m₂ ⟶ n₂) :
    A ⊗ₘ B = PaperLib.Matrix.kroneckerReindex A B :=
  rfl

/-- Left whiskering in `MatCat K` equals `PaperLib.Matrix.kroneckerReindex` with an identity
matrix. -/
lemma whiskerLeft_eq {K : Type u} [CommRing K] (m : MatCat K) {n₁ n₂ : MatCat K} (B : n₁ ⟶ n₂) :
    m ◁ B = PaperLib.Matrix.kroneckerReindex (1 : Matrix (Fin m.dim) (Fin m.dim) K) B :=
  rfl

/-- Right whiskering in `MatCat K` equals `PaperLib.Matrix.kroneckerReindex` with an identity
matrix. -/
lemma whiskerRight_eq {K : Type u} [CommRing K] {m₁ m₂ : MatCat K} (A : m₁ ⟶ m₂) (n : MatCat K) :
    A ▷ n = PaperLib.Matrix.kroneckerReindex A (1 : Matrix (Fin n.dim) (Fin n.dim) K) :=
  rfl

/-- The single-object bicategory `MonoidalSingleObj (MatCat K)` is strictly associative and
strictly unital. -/
instance instStrictMonoidalSingleObj (K : Type u) [CommRing K] :
    Bicategory.Strict (MonoidalSingleObj (MatCat K)) where
  id_comp f := congrArg MatCat.mk (Nat.one_mul f.dim)
  comp_id f := congrArg MatCat.mk (Nat.mul_one f.dim)
  assoc f g h := congrArg MatCat.mk (Nat.mul_assoc f.dim g.dim h.dim)
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

end MonoidalStructure

end MatCat

section UnitEndomorphisms

open scoped MonoidalCategory

/-- Multiplicative isomorphism identifying `End (𝟙_ (MatCat K))` with the ground ring `K`. -/
def matCatEndUnitEquiv (K : Type u) [CommRing K] : End (𝟙_ (MatCat K)) ≃* K where
  toFun f := (show Matrix (Fin 1) (Fin 1) K from f.asHom) 0 0
  invFun k := End.of (show 𝟙_ (MatCat K) ⟶ 𝟙_ (MatCat K) from
    (k • (1 : Matrix (Fin 1) (Fin 1) K) : Matrix (Fin 1) (Fin 1) K))
  left_inv f := by
    refine End.ext ?_
    refine Matrix.ext fun (i : Fin 1) (j : Fin 1) ↦ ?_
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi hj
    change ((show Matrix (Fin 1) (Fin 1) K from f.asHom) 0 0 •
      (1 : Matrix (Fin 1) (Fin 1) K)) 0 0 =
      (show Matrix (Fin 1) (Fin 1) K from f.asHom) 0 0
    simp
  right_inv k := by
    change (k • (1 : Matrix (Fin 1) (Fin 1) K)) 0 0 = k
    simp
  map_mul' f g := by
    let f' : Matrix (Fin 1) (Fin 1) K := f.asHom
    let g' : Matrix (Fin 1) (Fin 1) K := g.asHom
    have hmul : (show Matrix (Fin 1) (Fin 1) K from (f * g).asHom) = g' * f' := rfl
    change (show Matrix (Fin 1) (Fin 1) K from (f * g).asHom) 0 0 = f' 0 0 * g' 0 0
    rw [hmul, Matrix.mul_apply, Fin.sum_univ_one, mul_comm]

@[simp]
lemma matCatEndUnitEquiv_apply (K : Type u) [CommRing K] (f : End (𝟙_ (MatCat K))) :
    matCatEndUnitEquiv K f = (show Matrix (Fin 1) (Fin 1) K from f.asHom) 0 0 := by
  rfl

@[simp]
lemma matCatEndUnitEquiv_symm_apply (K : Type u) [CommRing K] (k : K) :
    (matCatEndUnitEquiv K).symm k =
      End.of (show 𝟙_ (MatCat K) ⟶ 𝟙_ (MatCat K) from
        (k • (1 : Matrix (Fin 1) (Fin 1) K) : Matrix (Fin 1) (Fin 1) K)) := by
  rfl

/-- Composition on the left with `End.of A` scales any matrix morphism out of
`𝟙_ (MatCat K)` by the `(0, 0)` entry `A 0 0`. -/
lemma matCatEndUnitEquiv_smul {K : Type u} [CommRing K] {b : MatCat K}
    (A : 𝟙_ (MatCat K) ⟶ 𝟙_ (MatCat K)) (B : 𝟙_ (MatCat K) ⟶ b) :
    (End.of A).asHom ≫ B =
      (show 𝟙_ (MatCat K) ⟶ b from
        ((show Matrix (Fin 1) (Fin 1) K from A) 0 0 •
          (show Matrix (Fin 1) (Fin b.dim) K from B) : Matrix (Fin 1) (Fin b.dim) K)) := by
  refine Matrix.ext fun (i : Fin 1) (j : Fin b.dim) ↦ ?_
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  let A' : Matrix (Fin 1) (Fin 1) K := A
  let B' : Matrix (Fin 1) (Fin b.dim) K := B
  change (A' * B') 0 j = A' 0 0 * B' 0 j
  rw [Matrix.mul_apply, Fin.sum_univ_one]

/-- Composition on the right with `End.of A` scales any matrix morphism into
`𝟙_ (MatCat K)` by `A 0 0`. -/
lemma comp_matCatEndUnitEquiv_smul {K : Type u} [CommRing K] {a : MatCat K}
    (B : a ⟶ 𝟙_ (MatCat K)) (A : 𝟙_ (MatCat K) ⟶ 𝟙_ (MatCat K)) :
    B ≫ (End.of A).asHom =
      (show a ⟶ 𝟙_ (MatCat K) from
        ((show Matrix (Fin 1) (Fin 1) K from A) 0 0 •
          (show Matrix (Fin a.dim) (Fin 1) K from B) : Matrix (Fin a.dim) (Fin 1) K)) := by
  refine Matrix.ext fun (i : Fin a.dim) (j : Fin 1) ↦ ?_
  have hj : j = 0 := Fin.eq_zero j
  subst hj
  let B' : Matrix (Fin a.dim) (Fin 1) K := B
  let A' : Matrix (Fin 1) (Fin 1) K := A
  change (B' * A') i 0 = A' 0 0 * B' i 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, mul_comm]

end UnitEndomorphisms

end Papers.arxiv_2310_18673
