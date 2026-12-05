module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kagey, William Keehn, "Counting
   tilings of the $n \times m$ grid, cylinder, and torus", arXiv:2311.13072 (v1),
   https://arxiv.org/abs/2311.13072v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2311_13072.Defs

import Mathlib.Tactic.Ring

/-!
# Semidirect-Product Symmetry Groups, Tiles, and Tiling Actions

This module formalizes Sections 1.4 and 1.5 of Peter Kagey and William Keehn,
*Counting tilings of the $n \times m$ grid, cylinder, and torus* (`arXiv:2311.13072v1`), under
standard Lean axioms:

1. **Outer semidirect products** $\mathbb{Z}/n\mathbb{Z} \rtimes R$ (`CylGroup`) and
   $(\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}) \rtimes R$ (`RectTorusGroup`,
   `SqTorusGroup`), verifying the right-action compatibility law and the $4 \times 4$ torus
   benchmark calculation (`example_torus_cell_compatibility`), alongside counterexamples for the
   subscript typos in the literal displayed multiplication formulas (`literal_cylMul_not_one_mul`,
   `literal_torusMul_not_one_mul`).
2. **Tile designs, tiles, tilings, tiling graphs, and induced tiling actions** across all five
   symmetry regimes (rectangular grid, square grid, cylinder, rectangular torus, and square torus).

## Main declarations

- `Papers.arxiv_2311_13072.cylAutHom`, `Papers.arxiv_2311_13072.rectTorusAutHom`,
  `Papers.arxiv_2311_13072.sqTorusAutHom`: semidirect-product automorphism homomorphisms $\psi$
  and $\phi$.
- `Papers.arxiv_2311_13072.CylGroup`, `Papers.arxiv_2311_13072.RectTorusGroup`,
  `Papers.arxiv_2311_13072.SqTorusGroup`: symmetry groups of the cylinder, rectangular torus,
  and square torus.
- `Papers.arxiv_2311_13072.Tile`, `Papers.arxiv_2311_13072.Tiling`,
  `Papers.arxiv_2311_13072.tilingGraph`, `Papers.arxiv_2311_13072.rectTileAct`,
  `Papers.arxiv_2311_13072.sqTileAct`, `Papers.arxiv_2311_13072.mkTilingRightMulAction`,
  `Papers.arxiv_2311_13072.tilingGraph_smul`:
  tiles, tilings, and induced right group actions.

## Source correspondence

- `main.tex` (`arXiv:2311.13072v1`):
  - Section 1.4 (`main.tex:365-447`): `cylAutHom`, `CylGroup`, `rectTorusAutHom`,
    `RectTorusGroup`, `sqTorusAutHom`, `SqTorusGroup`, `example_torus_cell_compatibility`,
    `literal_cylMul_not_one_mul`, `literal_torusMul_not_one_mul`.
  - Section 1.5, `\label{def:groupActionOnTile}` (`main.tex:452-557`): `Tile`, `Tiling`,
    `tilingGraph`, `rectTileAct`, `sqTileAct`, `mkTilingRightMulAction`, `tilingGraph_smul`.

## Formalization Notes

In Section 1.4 (`arXiv:2311.13072v1`, `main.tex:374-377` and `main.tex:396-399`), the displayed
semidirect-product formulas contain subscript typos `(a₁ + ψ_{g₁}(a₁), g₁g₂)` (instead of
`(a₁ + ψ_{g₁}(a₂), g₁g₂)`) and `((a₁, a₂) + φ_{g₁}(a₁, a₂), g₁g₂)` (instead of
`((a₁, b₁) + φ_{g₁}(a₂, b₂), g₁g₂)`), whereas the worked calculation in `main.tex:439` and
Equation (25) (`main.tex:1341`) evaluate the standard semidirect product. We formalize the standard
semidirect product via `SemidirectProduct` and verify in `literal_cylMul_not_one_mul` and
`literal_torusMul_not_one_mul` that the literal subscripted expressions fail the left-identity law
on $n = 2$. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2311_13072

/-! ### 1.4 Outer Semidirect Products and Compatibility -/

/-- Convert an additive equivalence `A ≃+ A` into a multiplicative automorphism of
`Multiplicative A`. -/
def addEquivToMulAut {A : Type*} [AddGroup A] (e : A ≃+ A) : MulAut (Multiplicative A) where
  toFun x := Multiplicative.ofAdd (e (Multiplicative.toAdd x))
  invFun x := Multiplicative.ofAdd (e.symm (Multiplicative.toAdd x))
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by
    change Multiplicative.ofAdd (e (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
    rw [map_add, ofAdd_add]

/-- Additive automorphism $\psi_g : \mathbb{Z}/n\mathbb{Z} \simeq_+ \mathbb{Z}/n\mathbb{Z}$ for
$g \in D_4$, sending $1, r^2 f \mapsto \mathrm{id}$ and $f, r^2 \mapsto -\mathrm{id}$. -/
def cylAddAut (n : ℕ) (g : rectDihedral) : ZMod n ≃+ ZMod n :=
  match g.1 with
  | .r i => match Fin.val i with | 2 => AddEquiv.neg (ZMod n) | _ => AddEquiv.refl (ZMod n)
  | .sr i => match Fin.val i with | 2 => AddEquiv.refl (ZMod n) | _ => AddEquiv.neg (ZMod n)

@[simp] theorem cylAddAut_one {n : ℕ} (x : ZMod n) : cylAddAut n 1 x = x := by
  change (match (1 : DihedralGroup 4) with
    | .r i => match Fin.val i with | 2 => AddEquiv.neg (ZMod n) | _ => AddEquiv.refl (ZMod n)
    | .sr i => match Fin.val i with | 2 => AddEquiv.refl (ZMod n) | _ => AddEquiv.neg (ZMod n))
    x = x
  rw [DihedralGroup.one_def]
  rfl
@[simp] theorem cylAddAut_rot180 {n : ℕ} (x : ZMod n) : cylAddAut n rectRot180 x = -x := rfl
@[simp] theorem cylAddAut_flipH {n : ℕ} (x : ZMod n) : cylAddAut n rectFlipH x = -x := rfl
@[simp] theorem cylAddAut_flipV {n : ℕ} (x : ZMod n) : cylAddAut n rectFlipV x = x := rfl

/-- Multiplicative group homomorphism $\psi : D_4 \to \mathrm{Aut}(\mathbb{Z}/n\mathbb{Z})$ defining
the cylindrical outer semidirect product. -/
def cylAutHom (n : ℕ) : rectDihedral →* MulAut (Multiplicative (ZMod n)) where
  toFun g := addEquivToMulAut (cylAddAut n g)
  map_one' := by
    apply MulEquiv.ext
    intro x
    change Multiplicative.ofAdd (cylAddAut n 1 (Multiplicative.toAdd x)) = x
    rw [cylAddAut_one, ofAdd_toAdd]
  map_mul' g₁ g₂ := by
    apply MulEquiv.ext
    intro x
    change Multiplicative.ofAdd (cylAddAut n (g₁ * g₂) (Multiplicative.toAdd x)) =
      Multiplicative.ofAdd (cylAddAut n g₁ (cylAddAut n g₂ (Multiplicative.toAdd x)))
    congr 1
    rcases rectDihedral_cases g₁ with rfl | rfl | rfl | rfl <;>
      rcases rectDihedral_cases g₂ with rfl | rfl | rfl | rfl <;>
      simp only [one_mul, mul_one, rectRot180_mul_self, rectRot180_mul_flipH,
        rectRot180_mul_flipV, rectFlipH_mul_rot180, rectFlipH_mul_self, rectFlipH_mul_flipV,
        rectFlipV_mul_rot180, rectFlipV_mul_flipH, rectFlipV_mul_self, cylAddAut_one,
        cylAddAut_rot180, cylAddAut_flipH, cylAddAut_flipV] <;>
      ring

@[simp]
theorem toAdd_cylAutHom (n : ℕ) (g : rectDihedral) (x : Multiplicative (ZMod n)) :
    Multiplicative.toAdd (cylAutHom n g x) = cylAddAut n g (Multiplicative.toAdd x) := rfl

/-- Raw action of $g \in D_8$ on $(x, y) \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}$
via $\phi_g$. -/
def sqTorusPhiFun (n : ℕ) (g : DihedralGroup 4) (c : Cell n n) : Cell n n :=
  match g with
  | .r i => match Fin.val i with
    | 0 => (c.1, c.2)
    | 1 => (c.2, -c.1)
    | 2 => (-c.1, -c.2)
    | _ => (-c.2, c.1)
  | .sr i => match Fin.val i with
    | 0 => (-c.1, c.2)
    | 3 => (c.2, c.1)
    | 2 => (c.1, -c.2)
    | _ => (-c.2, -c.1)

@[simp] private lemma sqTorusPhiFun_one {n : ℕ} (c : Cell n n) : sqTorusPhiFun n 1 c = c := by
  rw [DihedralGroup.one_def]; rcases c with ⟨x, y⟩; rfl
@[simp] private lemma sqTorusPhiFun_rot90 {n : ℕ} (x y : ZMod n) :
    sqTorusPhiFun n rot90 (x, y) = (y, -x) := rfl
@[simp] private lemma sqTorusPhiFun_rot180 {n : ℕ} (x y : ZMod n) :
    sqTorusPhiFun n rot180 (x, y) = (-x, -y) := rfl
@[simp] private lemma sqTorusPhiFun_rot270 {n : ℕ} (x y : ZMod n) :
    sqTorusPhiFun n rot270 (x, y) = (-y, x) := rfl
@[simp] private lemma sqTorusPhiFun_flipH {n : ℕ} (x y : ZMod n) :
    sqTorusPhiFun n flipH (x, y) = (-x, y) := rfl
@[simp] private lemma sqTorusPhiFun_flipDiag {n : ℕ} (x y : ZMod n) :
    sqTorusPhiFun n flipDiag (x, y) = (y, x) := rfl
@[simp] private lemma sqTorusPhiFun_flipV {n : ℕ} (x y : ZMod n) :
    sqTorusPhiFun n flipV (x, y) = (x, -y) := rfl
@[simp] private lemma sqTorusPhiFun_flipAntidiag {n : ℕ} (x y : ZMod n) :
    sqTorusPhiFun n flipAntidiag (x, y) = (-y, -x) := rfl

private lemma sqTorusPhiFun_rot90_mul {n : ℕ} (b : DihedralGroup 4) (c : Cell n n) :
    sqTorusPhiFun n (rot90 * b) c = sqTorusPhiFun n rot90 (sqTorusPhiFun n b c) := by
  rcases c with ⟨x, y⟩
  rcases dihedral4_cases b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mul_one, rot90_mul_rot90, rot90_mul_rot180, rot90_mul_rot270, rot90_mul_flipH,
      rot90_mul_flipDiag, rot90_mul_flipV, rot90_mul_flipAntidiag, sqTorusPhiFun_one,
      sqTorusPhiFun_rot90, sqTorusPhiFun_rot180, sqTorusPhiFun_rot270, sqTorusPhiFun_flipH,
      sqTorusPhiFun_flipDiag, sqTorusPhiFun_flipV, sqTorusPhiFun_flipAntidiag] <;>
    exact Prod.ext (by ring) (by ring)

private lemma sqTorusPhiFun_flipH_mul {n : ℕ} (b : DihedralGroup 4) (c : Cell n n) :
    sqTorusPhiFun n (flipH * b) c = sqTorusPhiFun n flipH (sqTorusPhiFun n b c) := by
  rcases c with ⟨x, y⟩
  rcases dihedral4_cases b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mul_one, flipH_mul_rot90, flipH_mul_rot180, flipH_mul_rot270, flipH_mul_self,
      flipH_mul_flipDiag, flipH_mul_flipV, flipH_mul_flipAntidiag, sqTorusPhiFun_one,
      sqTorusPhiFun_rot90, sqTorusPhiFun_rot180, sqTorusPhiFun_rot270, sqTorusPhiFun_flipH,
      sqTorusPhiFun_flipDiag, sqTorusPhiFun_flipV, sqTorusPhiFun_flipAntidiag] <;>
    exact Prod.ext (by ring) (by ring)

private lemma sqTorusPhiFun_mul {n : ℕ} (a b : DihedralGroup 4) (c : Cell n n) :
    sqTorusPhiFun n (a * b) c = sqTorusPhiFun n a (sqTorusPhiFun n b c) := by
  have h180 : ∀ (d : DihedralGroup 4) (p : Cell n n),
      sqTorusPhiFun n (rot180 * d) p = sqTorusPhiFun n rot180 (sqTorusPhiFun n d p) :=
    fun d p ↦ by
      calc
        sqTorusPhiFun n (rot180 * d) p = sqTorusPhiFun n (rot90 * (rot90 * d)) p := by
          rw [← mul_assoc, rot90_mul_rot90]
        _ = sqTorusPhiFun n rot90 (sqTorusPhiFun n rot90 (sqTorusPhiFun n d p)) := by
          rw [sqTorusPhiFun_rot90_mul, sqTorusPhiFun_rot90_mul]
        _ = sqTorusPhiFun n rot180 (sqTorusPhiFun n d p) := by
          rw [← sqTorusPhiFun_rot90_mul rot90 (sqTorusPhiFun n d p), rot90_mul_rot90]
  have h270 : ∀ (d : DihedralGroup 4) (p : Cell n n),
      sqTorusPhiFun n (rot270 * d) p = sqTorusPhiFun n rot270 (sqTorusPhiFun n d p) :=
    fun d p ↦ by
      calc
        sqTorusPhiFun n (rot270 * d) p = sqTorusPhiFun n (rot90 * (rot180 * d)) p := by
          rw [← mul_assoc, rot90_mul_rot180]
        _ = sqTorusPhiFun n rot90 (sqTorusPhiFun n rot180 (sqTorusPhiFun n d p)) := by
          rw [sqTorusPhiFun_rot90_mul, h180]
        _ = sqTorusPhiFun n rot270 (sqTorusPhiFun n d p) := by
          rw [← sqTorusPhiFun_rot90_mul rot180 (sqTorusPhiFun n d p), rot90_mul_rot180]
  rcases dihedral4_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [one_mul, sqTorusPhiFun_one]
  · exact sqTorusPhiFun_rot90_mul b c
  · exact h180 b c
  · exact h270 b c
  · exact sqTorusPhiFun_flipH_mul b c
  · calc
      sqTorusPhiFun n (flipDiag * b) c = sqTorusPhiFun n (rot90 * (flipH * b)) c := by
        rw [← mul_assoc, rot90_mul_flipH]
      _ = sqTorusPhiFun n rot90 (sqTorusPhiFun n flipH (sqTorusPhiFun n b c)) := by
        rw [sqTorusPhiFun_rot90_mul, sqTorusPhiFun_flipH_mul]
      _ = sqTorusPhiFun n flipDiag (sqTorusPhiFun n b c) := by
        rw [← sqTorusPhiFun_rot90_mul flipH (sqTorusPhiFun n b c), rot90_mul_flipH]
  · calc
      sqTorusPhiFun n (flipV * b) c = sqTorusPhiFun n (rot180 * (flipH * b)) c := by
        rw [← mul_assoc, rot180_mul_flipH]
      _ = sqTorusPhiFun n rot180 (sqTorusPhiFun n flipH (sqTorusPhiFun n b c)) := by
        rw [h180, sqTorusPhiFun_flipH_mul]
      _ = sqTorusPhiFun n flipV (sqTorusPhiFun n b c) := by
        rw [← h180 flipH (sqTorusPhiFun n b c), rot180_mul_flipH]
  · calc
      sqTorusPhiFun n (flipAntidiag * b) c = sqTorusPhiFun n (flipH * (rot90 * b)) c := by
        rw [← mul_assoc, flipH_mul_rot90]
      _ = sqTorusPhiFun n flipH (sqTorusPhiFun n rot90 (sqTorusPhiFun n b c)) := by
        rw [sqTorusPhiFun_flipH_mul, sqTorusPhiFun_rot90_mul]
      _ = sqTorusPhiFun n flipAntidiag (sqTorusPhiFun n b c) := by
        rw [← sqTorusPhiFun_flipH_mul rot90 (sqTorusPhiFun n b c), flipH_mul_rot90]

/-- Additive automorphism $\phi_g : (\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}) \simeq_+
(\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z})$ for $g \in D_8$. -/
def sqTorusAddAut (n : ℕ) (g : DihedralGroup 4) : Cell n n ≃+ Cell n n where
  toFun := sqTorusPhiFun n g
  invFun := sqTorusPhiFun n g⁻¹
  left_inv c := by rw [← sqTorusPhiFun_mul, inv_mul_cancel, sqTorusPhiFun_one]
  right_inv c := by rw [← sqTorusPhiFun_mul, mul_inv_cancel, sqTorusPhiFun_one]
  map_add' c₁ c₂ := by
    rcases c₁ with ⟨x₁, y₁⟩
    rcases c₂ with ⟨x₂, y₂⟩
    rcases dihedral4_cases g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Prod.mk_add_mk, sqTorusPhiFun_one, sqTorusPhiFun_rot90, sqTorusPhiFun_rot180,
        sqTorusPhiFun_rot270, sqTorusPhiFun_flipH, sqTorusPhiFun_flipDiag, sqTorusPhiFun_flipV,
        sqTorusPhiFun_flipAntidiag] <;>
      exact Prod.ext (by ring) (by ring)

/-- Multiplicative group homomorphism $\phi : D_8 \to
\mathrm{Aut}(\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z})$ defining the square-torus
semidirect product. -/
def sqTorusAutHom (n : ℕ) : DihedralGroup 4 →* MulAut (Multiplicative (Cell n n)) where
  toFun g := addEquivToMulAut (sqTorusAddAut n g)
  map_one' := by
    apply MulEquiv.ext
    intro x
    change Multiplicative.ofAdd (sqTorusPhiFun n 1 (Multiplicative.toAdd x)) = x
    rw [sqTorusPhiFun_one, ofAdd_toAdd]
  map_mul' g₁ g₂ := by
    apply MulEquiv.ext
    intro c
    change Multiplicative.ofAdd (sqTorusPhiFun n (g₁ * g₂) (Multiplicative.toAdd c)) =
      Multiplicative.ofAdd (sqTorusPhiFun n g₁ (sqTorusPhiFun n g₂ (Multiplicative.toAdd c)))
    rw [sqTorusPhiFun_mul]

@[simp]
theorem toAdd_sqTorusAutHom (n : ℕ) (g : DihedralGroup 4) (x : Multiplicative (Cell n n)) :
    Multiplicative.toAdd (sqTorusAutHom n g x) = sqTorusAddAut n g (Multiplicative.toAdd x) := rfl

@[simp] theorem sqTorusAddAut_one {n : ℕ} (x y : ZMod n) :
    sqTorusAddAut n 1 (x, y) = (x, y) := sqTorusPhiFun_one (x, y)
@[simp] theorem sqTorusAddAut_rot90 {n : ℕ} (x y : ZMod n) :
    sqTorusAddAut n rot90 (x, y) = (y, -x) := rfl
@[simp] theorem sqTorusAddAut_rot180 {n : ℕ} (x y : ZMod n) :
    sqTorusAddAut n rot180 (x, y) = (-x, -y) := rfl
@[simp] theorem sqTorusAddAut_rot270 {n : ℕ} (x y : ZMod n) :
    sqTorusAddAut n rot270 (x, y) = (-y, x) := rfl
@[simp] theorem sqTorusAddAut_flipH {n : ℕ} (x y : ZMod n) :
    sqTorusAddAut n flipH (x, y) = (-x, y) := rfl
@[simp] theorem sqTorusAddAut_flipDiag {n : ℕ} (x y : ZMod n) :
    sqTorusAddAut n flipDiag (x, y) = (y, x) := rfl
@[simp] theorem sqTorusAddAut_flipV {n : ℕ} (x y : ZMod n) :
    sqTorusAddAut n flipV (x, y) = (x, -y) := rfl
@[simp] theorem sqTorusAddAut_flipAntidiag {n : ℕ} (x y : ZMod n) :
    sqTorusAddAut n flipAntidiag (x, y) = (-y, -x) := rfl

/-- Raw action of $g \in D_4$ on $(x, y) \in \mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}$
for a rectangular torus. -/
def rectTorusPhiFun (n m : ℕ) (g : rectDihedral) (c : Cell n m) : Cell n m :=
  match g.1 with
  | .r i => match Fin.val i with | 2 => (-c.1, -c.2) | _ => (c.1, c.2)
  | .sr i => match Fin.val i with | 2 => (c.1, -c.2) | _ => (-c.1, c.2)

@[simp] private lemma rectTorusPhiFun_one {n m : ℕ} (c : Cell n m) :
    rectTorusPhiFun n m 1 c = c := by
  rcases c with ⟨x, y⟩
  change (match (1 : DihedralGroup 4) with
    | .r i => match Fin.val i with | 2 => (-x, -y) | _ => (x, y)
    | .sr i => match Fin.val i with | 2 => (x, -y) | _ => (-x, y)) = (x, y)
  rw [DihedralGroup.one_def]
  rfl
@[simp] private lemma rectTorusPhiFun_rot180 {n m : ℕ} (x : ZMod n) (y : ZMod m) :
    rectTorusPhiFun n m rectRot180 (x, y) = (-x, -y) := rfl
@[simp] private lemma rectTorusPhiFun_flipH {n m : ℕ} (x : ZMod n) (y : ZMod m) :
    rectTorusPhiFun n m rectFlipH (x, y) = (-x, y) := rfl
@[simp] private lemma rectTorusPhiFun_flipV {n m : ℕ} (x : ZMod n) (y : ZMod m) :
    rectTorusPhiFun n m rectFlipV (x, y) = (x, -y) := rfl

private lemma rectTorusPhiFun_mul {n m : ℕ} (g₁ g₂ : rectDihedral) (c : Cell n m) :
    rectTorusPhiFun n m (g₁ * g₂) c = rectTorusPhiFun n m g₁ (rectTorusPhiFun n m g₂ c) := by
  rcases c with ⟨x, y⟩
  rcases rectDihedral_cases g₁ with rfl | rfl | rfl | rfl <;>
    rcases rectDihedral_cases g₂ with rfl | rfl | rfl | rfl <;>
    simp only [one_mul, mul_one, rectRot180_mul_self, rectRot180_mul_flipH,
      rectRot180_mul_flipV, rectFlipH_mul_rot180, rectFlipH_mul_self, rectFlipH_mul_flipV,
      rectFlipV_mul_rot180, rectFlipV_mul_flipH, rectFlipV_mul_self, rectTorusPhiFun_one,
      rectTorusPhiFun_rot180, rectTorusPhiFun_flipH, rectTorusPhiFun_flipV] <;>
    exact Prod.ext (by ring) (by ring)

/-- Additive automorphism $\phi_g : (\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}) \simeq_+
(\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z})$ for $g \in D_4$ on a rectangular torus. -/
def rectTorusAddAut (n m : ℕ) (g : rectDihedral) : Cell n m ≃+ Cell n m where
  toFun := rectTorusPhiFun n m g
  invFun := rectTorusPhiFun n m g⁻¹
  left_inv c := by rw [← rectTorusPhiFun_mul, inv_mul_cancel, rectTorusPhiFun_one]
  right_inv c := by rw [← rectTorusPhiFun_mul, mul_inv_cancel, rectTorusPhiFun_one]
  map_add' c₁ c₂ := by
    rcases c₁ with ⟨x₁, y₁⟩
    rcases c₂ with ⟨x₂, y₂⟩
    rcases rectDihedral_cases g with rfl | rfl | rfl | rfl <;>
      simp only [Prod.mk_add_mk, rectTorusPhiFun_one, rectTorusPhiFun_rot180,
        rectTorusPhiFun_flipH, rectTorusPhiFun_flipV] <;>
      exact Prod.ext (by ring) (by ring)

/-- Multiplicative group homomorphism $\phi|_{D_4} : D_4 \to
\mathrm{Aut}(\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z})$ for the rectangular torus. -/
def rectTorusAutHom (n m : ℕ) : rectDihedral →* MulAut (Multiplicative (Cell n m)) where
  toFun g := addEquivToMulAut (rectTorusAddAut n m g)
  map_one' := by
    apply MulEquiv.ext
    intro x
    change Multiplicative.ofAdd (rectTorusPhiFun n m 1 (Multiplicative.toAdd x)) = x
    rw [rectTorusPhiFun_one, ofAdd_toAdd]
  map_mul' g₁ g₂ := by
    apply MulEquiv.ext
    intro c
    change Multiplicative.ofAdd (rectTorusPhiFun n m (g₁ * g₂) (Multiplicative.toAdd c)) =
      Multiplicative.ofAdd
        (rectTorusPhiFun n m g₁ (rectTorusPhiFun n m g₂ (Multiplicative.toAdd c)))
    rw [rectTorusPhiFun_mul]

@[simp]
theorem toAdd_rectTorusAutHom (n m : ℕ) (g : rectDihedral) (x : Multiplicative (Cell n m)) :
    Multiplicative.toAdd (rectTorusAutHom n m g x) =
      rectTorusAddAut n m g (Multiplicative.toAdd x) := rfl

/-- Cylindrical symmetry group $\mathbb{Z}/n\mathbb{Z} \rtimes R$ for $R \le D_4$. -/
abbrev CylGroup (n : ℕ) (R : Subgroup (DihedralGroup 4)) (hR : R ≤ rectDihedral) : Type :=
  Multiplicative (ZMod n) ⋊[(cylAutHom n).comp (Subgroup.inclusion hR)] R

/-- Rectangular-torus symmetry group $(\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z})
\rtimes R$ for $R \le D_4$. -/
abbrev RectTorusGroup (n m : ℕ) (R : Subgroup (DihedralGroup 4)) (hR : R ≤ rectDihedral) : Type :=
  Multiplicative (Cell n m) ⋊[(rectTorusAutHom n m).comp (Subgroup.inclusion hR)] R

/-- Square-torus symmetry group $(\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}) \rtimes R$
for $R \le D_8$. -/
abbrev SqTorusGroup (n : ℕ) (R : Subgroup (DihedralGroup 4)) : Type :=
  Multiplicative (Cell n n) ⋊[(sqTorusAutHom n).comp R.subtype] R

/-- Scoped finite-group instance on any semidirect product of finite groups. -/
scoped instance instFintypeSemidirect {N G : Type*} [Group N] [Group G] [Fintype N] [Fintype G]
    (φ : G →* MulAut N) : Fintype (N ⋊[φ] G) :=
  Fintype.ofEquiv (N × G) SemidirectProduct.equivProd.symm

/-- Cardinality of a semidirect product of finite groups. -/
@[scoped simp]
theorem card_semidirect {N G : Type*} [Group N] [Group G] [Fintype N] [Fintype G]
    (φ : G →* MulAut N) :
    Fintype.card (N ⋊[φ] G) = Fintype.card N * Fintype.card G := by
  rw [← Fintype.card_prod, Fintype.card_congr SemidirectProduct.equivProd]

/-- Construct an element $(a, g) \in \mathbb{Z}/n\mathbb{Z} \rtimes R$. -/
def cylElem {n : ℕ} {R : Subgroup (DihedralGroup 4)} {hR : R ≤ rectDihedral}
    (a : ZMod n) (g : R) : CylGroup n R hR :=
  ⟨Multiplicative.ofAdd a, g⟩

/-- Construct an element $((a, b), g) \in (\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z})
\rtimes R$. -/
def rectTorusElem {n m : ℕ} {R : Subgroup (DihedralGroup 4)} {hR : R ≤ rectDihedral}
    (ab : Cell n m) (g : R) : RectTorusGroup n m R hR :=
  ⟨Multiplicative.ofAdd ab, g⟩

/-- Construct an element $((a, b), g) \in (\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z})
\rtimes R$. -/
def sqTorusElem {n : ℕ} {R : Subgroup (DihedralGroup 4)}
    (ab : Cell n n) (g : R) : SqTorusGroup n R :=
  ⟨Multiplicative.ofAdd ab, g⟩

/-- Key affine-shift identity for `rectCellAct`: shifting by $\psi_g(a)$ before `rectCellAct g`
equals `rectCellAct g` followed by shifting by $a$. -/
private lemma rectCellAct_cylShift_aut {n m : ℕ} (g : rectDihedral) (a : ZMod n) (c : Cell n m) :
  rectCellAct g (cylShift (cylAddAut n g a) c) = cylShift a (rectCellAct g c) := by
  rcases c with ⟨x, y⟩
  rcases rectDihedral_cases g with rfl | rfl | rfl | rfl <;>
    simp only [cylAddAut_one, cylAddAut_rot180, cylAddAut_flipH, cylAddAut_flipV,
      cylShift_apply, rectCellAct_one, rectCellAct_rot180, rectCellAct_flipH,
      rectCellAct_flipV] <;>
    exact Prod.ext (by ring) (by ring)

/-- Raw right action of $\mathbb{Z}/n\mathbb{Z} \rtimes R$ on `Cell n m`. -/
def cylCellAct {n m : ℕ} {R : Subgroup (DihedralGroup 4)} {hR : R ≤ rectDihedral}
    (s : CylGroup n R hR) (c : Cell n m) : Cell n m :=
  rectCellAct (Subgroup.inclusion hR s.right) (cylShift (Multiplicative.toAdd s.left) c)

@[simp]
theorem cylCellAct_one {n m : ℕ} {R : Subgroup (DihedralGroup 4)} {hR : R ≤ rectDihedral}
    (c : Cell n m) : cylCellAct (1 : CylGroup n R hR) c = c := by
  rcases c with ⟨x, y⟩
  change rectCellAct (Subgroup.inclusion hR 1) (cylShift 0 (x, y)) = (x, y)
  rw [map_one, rectCellAct_one, cylShift_apply, add_zero]

theorem cylCellAct_mul {n m : ℕ} {R : Subgroup (DihedralGroup 4)} {hR : R ≤ rectDihedral}
    (s₁ s₂ : CylGroup n R hR) (c : Cell n m) :
    cylCellAct (s₁ * s₂) c = cylCellAct s₂ (cylCellAct s₁ c) := by
  have hshift : ∀ (u v : ZMod n) (p : Cell n m), cylShift (u + v) p = cylShift v (cylShift u p) :=
    fun u v ⟨x, y⟩ ↦ by simp only [cylShift_apply]; exact Prod.ext (by ring) rfl
  simp only [cylCellAct, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    MonoidHom.comp_apply, toAdd_mul, toAdd_cylAutHom]
  rw [map_mul, rectCellAct_mul, hshift, rectCellAct_cylShift_aut]

/-- Right action of $\mathbb{Z}/n\mathbb{Z} \rtimes R$ on `Cell n m`: first shift columns by $a$,
then act by $g \in R$. -/
instance instMulActionCylCell {n m : ℕ} {R : Subgroup (DihedralGroup 4)}
    {hR : R ≤ rectDihedral} : MulAction (CylGroup n R hR)ᵐᵒᵖ (Cell n m) where
  smul s c := cylCellAct s.unop c
  one_smul := cylCellAct_one
  mul_smul s₁ s₂ c := cylCellAct_mul s₂.unop s₁.unop c

/-- Key affine-shift identity for `rectCellAct` and `torusShift`. -/
private lemma rectCellAct_torusShift_aut {n m : ℕ} (g : rectDihedral) (ab c : Cell n m) :
    rectCellAct g (torusShift (rectTorusAddAut n m g ab) c) = torusShift ab (rectCellAct g c) := by
  rcases c with ⟨x, y⟩
  rcases ab with ⟨a, b⟩
  rcases rectDihedral_cases g with rfl | rfl | rfl | rfl <;>
    simp only [rectTorusAddAut, AddEquiv.coe_mk, Equiv.coe_fn_mk, rectTorusPhiFun_one,
      rectTorusPhiFun_rot180, rectTorusPhiFun_flipH, rectTorusPhiFun_flipV, torusShift_apply,
      rectCellAct_one, rectCellAct_rot180, rectCellAct_flipH, rectCellAct_flipV] <;>
    exact Prod.ext (by ring) (by ring)

/-- Raw right action of $(\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}) \rtimes R$ on
`Cell n m`. -/
def rectTorusCellAct {n m : ℕ} {R : Subgroup (DihedralGroup 4)} {hR : R ≤ rectDihedral}
    (s : RectTorusGroup n m R hR) (c : Cell n m) : Cell n m :=
  rectCellAct (Subgroup.inclusion hR s.right) (torusShift (Multiplicative.toAdd s.left) c)

@[simp]
theorem rectTorusCellAct_one {n m : ℕ} {R : Subgroup (DihedralGroup 4)} {hR : R ≤ rectDihedral}
    (c : Cell n m) : rectTorusCellAct (1 : RectTorusGroup n m R hR) c = c := by
  rcases c with ⟨x, y⟩
  change rectCellAct (Subgroup.inclusion hR 1) (torusShift (0, 0) (x, y)) = (x, y)
  rw [map_one, rectCellAct_one, torusShift_apply, add_zero, add_zero]

theorem rectTorusCellAct_mul {n m : ℕ} {R : Subgroup (DihedralGroup 4)} {hR : R ≤ rectDihedral}
    (s₁ s₂ : RectTorusGroup n m R hR) (c : Cell n m) :
    rectTorusCellAct (s₁ * s₂) c = rectTorusCellAct s₂ (rectTorusCellAct s₁ c) := by
  have hshift : ∀ (u v p : Cell n m), torusShift (u + v) p = torusShift v (torusShift u p) :=
    fun ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ ⟨x, y⟩ ↦ by
      simp only [Prod.mk_add_mk, torusShift_apply]
      exact Prod.ext (by ring) (by ring)
  simp only [rectTorusCellAct, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    MonoidHom.comp_apply, toAdd_mul, toAdd_rectTorusAutHom]
  rw [map_mul, rectCellAct_mul, hshift, rectCellAct_torusShift_aut]

/-- Right action of $(\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}) \rtimes R$ on
`Cell n m`: first shift by $(a, b)$, then act by $g \in R \le D_4$. -/
instance instMulActionRectTorusCell {n m : ℕ} {R : Subgroup (DihedralGroup 4)}
    {hR : R ≤ rectDihedral} : MulAction (RectTorusGroup n m R hR)ᵐᵒᵖ (Cell n m) where
  smul s c := rectTorusCellAct s.unop c
  one_smul := rectTorusCellAct_one
  mul_smul s₁ s₂ c := rectTorusCellAct_mul s₂.unop s₁.unop c

/-- Key affine-shift identity for `sqCellAct` and `torusShift`: shifting by $\phi_g(a, b)$ before
`sqCellAct g` equals `sqCellAct g` followed by shifting by $(a, b)$. -/
private lemma sqCellAct_torusShift_aut {n : ℕ} (g : DihedralGroup 4) (ab c : Cell n n) :
    sqCellAct g (torusShift (sqTorusAddAut n g ab) c) = torusShift ab (sqCellAct g c) := by
  rcases c with ⟨x, y⟩
  rcases ab with ⟨a, b⟩
  rcases dihedral4_cases g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [sqTorusAddAut_one, sqTorusAddAut_rot90, sqTorusAddAut_rot180, sqTorusAddAut_rot270,
      sqTorusAddAut_flipH, sqTorusAddAut_flipDiag, sqTorusAddAut_flipV, sqTorusAddAut_flipAntidiag,
      torusShift_apply, sqCellAct_one, sqCellAct_rot90, sqCellAct_rot180, sqCellAct_rot270,
      sqCellAct_flipH, sqCellAct_flipDiag, sqCellAct_flipV, sqCellAct_flipAntidiag] <;>
    exact Prod.ext (by ring) (by ring)

/-- Raw right action of $(\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}) \rtimes R$ on
`Cell n n`. -/
def sqTorusCellAct {n : ℕ} {R : Subgroup (DihedralGroup 4)}
    (s : SqTorusGroup n R) (c : Cell n n) : Cell n n :=
  sqCellAct s.right.1 (torusShift (Multiplicative.toAdd s.left) c)

@[simp]
theorem sqTorusCellAct_one {n : ℕ} {R : Subgroup (DihedralGroup 4)} (c : Cell n n) :
    sqTorusCellAct (1 : SqTorusGroup n R) c = c := by
  rcases c with ⟨x, y⟩
  change sqCellAct (1 : R).1 (torusShift (0, 0) (x, y)) = (x, y)
  rw [Subgroup.coe_one, sqCellAct_one, torusShift_apply, add_zero, add_zero]

theorem sqTorusCellAct_mul {n : ℕ} {R : Subgroup (DihedralGroup 4)}
    (s₁ s₂ : SqTorusGroup n R) (c : Cell n n) :
    sqTorusCellAct (s₁ * s₂) c = sqTorusCellAct s₂ (sqTorusCellAct s₁ c) := by
  have hshift : ∀ (u v p : Cell n n), torusShift (u + v) p = torusShift v (torusShift u p) :=
    fun ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ ⟨x, y⟩ ↦ by
      simp only [Prod.mk_add_mk, torusShift_apply]
      exact Prod.ext (by ring) (by ring)
  simp only [sqTorusCellAct, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    MonoidHom.comp_apply, Subgroup.coe_subtype, Subgroup.coe_mul, toAdd_mul, toAdd_sqTorusAutHom]
  rw [sqCellAct_mul, hshift, sqCellAct_torusShift_aut]

/-- Right action of $(\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z}) \rtimes R$ on
`Cell n n`: first shift by $(a, b)$, then act by $g \in R \le D_8$. -/
instance instMulActionSqTorusCell {n : ℕ} {R : Subgroup (DihedralGroup 4)} :
    MulAction (SqTorusGroup n R)ᵐᵒᵖ (Cell n n) where
  smul s c := sqTorusCellAct s.unop c
  one_smul := sqTorusCellAct_one
  mul_smul s₁ s₂ c := sqTorusCellAct_mul s₂.unop s₁.unop c

/-- Worked compatibility calculation on the $4 \times 4$ torus: acting sequentially by
$((1, 1), f)$ and $((2, 0), r)$ on cell $(1, 0)$ yields $(2, 3)$, agreeing with the semidirect
product $((1, 1), f) \cdot ((2, 0), r) = ((3, 1), r^3 f)$. -/
theorem example_torus_cell_compatibility :
    let s₁ : SqTorusGroup 4 ⊤ := sqTorusElem (1, 1) ⟨flipH, trivial⟩
    let s₂ : SqTorusGroup 4 ⊤ := sqTorusElem (2, 0) ⟨rot90, trivial⟩
    s₁ * s₂ = sqTorusElem (3, 1) ⟨flipAntidiag, trivial⟩ ∧
      MulOpposite.op s₂ • (MulOpposite.op s₁ • ((1, 0) : Cell 4 4)) = (2, 3) ∧
      MulOpposite.op (s₁ * s₂) • ((1, 0) : Cell 4 4) = (2, 3) := by
  intro s₁ s₂
  have hmul : s₁ * s₂ = sqTorusElem (3, 1) ⟨flipAntidiag, trivial⟩ := by
    apply SemidirectProduct.ext
    · change Multiplicative.ofAdd
        (((1, 1) : Cell 4 4) + sqTorusAddAut 4 flipH (2, 0)) = Multiplicative.ofAdd (3, 1)
      rw [sqTorusAddAut_flipH]
      rfl
    · exact Subtype.ext flipH_mul_rot90
  refine ⟨hmul, ?_, ?_⟩
  · change sqTorusCellAct s₂ (sqTorusCellAct s₁ (1, 0)) = (2, 3)
    dsimp only [sqTorusCellAct, s₁, s₂, sqTorusElem]
    change sqCellAct rot90 (torusShift (2, 0) (sqCellAct flipH (torusShift (1, 1) (1, 0)))) = (2, 3)
    rw [torusShift_apply, sqCellAct_flipH, torusShift_apply, sqCellAct_rot90]
    decide
  · rw [hmul]
    change sqTorusCellAct (sqTorusElem (3, 1) ⟨flipAntidiag, trivial⟩) (1, 0) = (2, 3)
    change sqCellAct flipAntidiag (torusShift (3, 1) (1, 0)) = (2, 3)
    rw [torusShift_apply, sqCellAct_flipAntidiag]
    decide

/-- Counterexample to the literal subscripted formula `(a₁ + ψ_{g₁}(a₁), g₁g₂)` on
$\mathbb{Z}/2\mathbb{Z} \times D_4$: multiplying `(0, 1)` and `(1, 1)` produces
`(0, 1) ≠ (1, 1)`, violating left identity. -/
theorem literal_cylMul_not_one_mul :
    let litMul (p₁ p₂ : ZMod 2 × rectDihedral) : ZMod 2 × rectDihedral :=
      (p₁.1 + cylAddAut 2 p₁.2 p₁.1, p₁.2 * p₂.2)
    litMul (0, 1) (1, 1) ≠ (1, 1) := by
  intro litMul h
  have h1 : (litMul (0, 1) (1, 1)).1 = (1 : ZMod 2) := congrArg Prod.fst h
  dsimp [litMul] at h1
  rw [cylAddAut_one] at h1
  exact absurd h1 (by decide)

/-- Counterexample to the literal subscripted formula `((a₁, a₂) + φ_{g₁}(a₁, a₂), g₁g₂)` on
$(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}) \times D_8$: multiplying
`((0, 0), 1)` and `((1, 0), 1)` produces `((0, 0), 1) ≠ ((1, 0), 1)`, violating left identity. -/
theorem literal_torusMul_not_one_mul :
    let litMul (p₁ p₂ : Cell 2 2 × DihedralGroup 4) : Cell 2 2 × DihedralGroup 4 :=
      ((p₁.1.1, p₂.1.1) + sqTorusAddAut 2 p₁.2 (p₁.1.1, p₂.1.1), p₁.2 * p₂.2)
    litMul ((0, 0), 1) ((1, 0), 1) ≠ ((1, 0), 1) := by
  intro litMul h
  have h1 : (litMul ((0, 0), 1) ((1, 0), 1)).1 = ((1, 0) : Cell 2 2) := congrArg Prod.fst h
  dsimp [litMul] at h1
  rw [sqTorusAddAut_one] at h1
  exact absurd h1 (by decide)

/-! ### 1.5 Tile Designs, Tiles, Tilings, and Induced Tiling Actions -/

/-- A tile in the $n \times m$ grid with tile-design type `T` is a pair `((x, y), d)` in
$(\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z}) \times T$. -/
abbrev Tile (n m : ℕ) (T : Type*) : Type _ := Cell n m × T

/-- A tiling of the $n \times m$ grid with tile designs in `T` is a map `Cell n m → T`. -/
abbrev Tiling (n m : ℕ) (T : Type*) : Type _ := Cell n m → T

/-- The graph $\{\,((x, y), F(x, y)) \mid (x, y) \in \mathbb{Z}/n\mathbb{Z} \times
\mathbb{Z}/m\mathbb{Z}\,\}$ of tiles associated with a tiling `F`. -/
def tilingGraph {n m : ℕ} {T : Type*} (F : Tiling n m T) : Set (Tile n m T) :=
  {p | p.2 = F p.1}

@[simp]
theorem mem_tilingGraph_iff {n m : ℕ} {T : Type*} (F : Tiling n m T) (c : Cell n m) (d : T) :
    (c, d) ∈ tilingGraph F ↔ d = F c := Iff.rfl

/-- Right action of $g \in R \le D_4$ on a rectangular-grid tile `((x, y), d)`. -/
def rectTileAct {n m : ℕ} {R : Subgroup (DihedralGroup 4)} (hR : R ≤ rectDihedral)
    {T : Type*} [MulAction Rᵐᵒᵖ T] (g : R) (p : Tile n m T) : Tile n m T :=
  (rectCellAct (Subgroup.inclusion hR g) p.1, MulOpposite.op g • p.2)

/-- Right action of $g \in R \le D_8$ on a square-grid tile `((x, y), d)`. -/
def sqTileAct {n : ℕ} {R : Subgroup (DihedralGroup 4)}
    {T : Type*} [MulAction Rᵐᵒᵖ T] (g : R) (p : Tile n n T) : Tile n n T :=
  (sqCellAct g.1 p.1, MulOpposite.op g • p.2)

@[simp]
theorem sqTileAct_apply {n : ℕ} {R : Subgroup (DihedralGroup 4)} {T : Type*} [MulAction Rᵐᵒᵖ T]
    (g : R) (c : Cell n n) (d : T) :
    sqTileAct g (c, d) = (sqCellAct g.1 c, MulOpposite.op g • d) := rfl

/-- General right action on tilings `Cell n m → T` induced by a right `G`-action on `Cell n m` and
a group homomorphism `π : G →* R` into the tile-design symmetry group `R`: the tile at `c` goes to
`(c · s, F(c) · π(s))`, so `(F · s)(c) = F(c · s⁻¹) · π(s)`. -/
@[instance_reducible]
def mkTilingRightMulAction {n m : ℕ} {G R : Type*} [Group G] [Group R]
    [MulAction Gᵐᵒᵖ (Cell n m)] {T : Type*} [MulAction Rᵐᵒᵖ T] (π : G →* R) :
    MulAction Gᵐᵒᵖ (Tiling n m T) where
  smul s F c := MulOpposite.op (π s.unop) • F (MulOpposite.op s.unop⁻¹ • c)
  one_smul F := by
    funext c
    change MulOpposite.op (π (1 : G)) • F (MulOpposite.op (1 : G)⁻¹ • c) = F c
    simp
  mul_smul s₁ s₂ F := by
    funext c
    change MulOpposite.op (π (s₂.unop * s₁.unop)) •
        F (MulOpposite.op (s₂.unop * s₁.unop)⁻¹ • c) =
      MulOpposite.op (π s₁.unop) •
        (MulOpposite.op (π s₂.unop) •
          F (MulOpposite.op s₂.unop⁻¹ • (MulOpposite.op s₁.unop⁻¹ • c)))
    rw [map_mul, mul_inv_rev, ← mul_smul, ← mul_smul]
    rfl

/-- Under `mkTilingRightMulAction π`, acting on a tiling `F` by `s ∈ G` sends `tilingGraph F` to
its image under the induced right tile map `(c, d) ↦ (c · s, d · π(s))`. -/
theorem tilingGraph_smul {n m : ℕ} {G R T : Type*} [Group G] [Group R]
    [MulAction Gᵐᵒᵖ (Cell n m)] [MulAction Rᵐᵒᵖ T] (π : G →* R) (s : G) (F : Tiling n m T) :
    let _ : MulAction Gᵐᵒᵖ (Tiling n m T) := mkTilingRightMulAction π
    tilingGraph (MulOpposite.op s • F) =
      (fun p : Tile n m T ↦ (MulOpposite.op s • p.1, MulOpposite.op (π s) • p.2)) ''
        tilingGraph F := by
  let _ : MulAction Gᵐᵒᵖ (Tiling n m T) := mkTilingRightMulAction π
  ext ⟨c, d⟩
  rw [mem_tilingGraph_iff, Set.mem_image]
  constructor
  · intro hd
    refine ⟨(MulOpposite.op s⁻¹ • c, F (MulOpposite.op s⁻¹ • c)), rfl, Prod.ext ?_ hd.symm⟩
    change MulOpposite.op s • (MulOpposite.op s⁻¹ • c) = c
    rw [← mul_smul, ← MulOpposite.op_mul, inv_mul_cancel, MulOpposite.op_one, one_smul]
  · rintro ⟨⟨c₀, d₀⟩, hd₀, hp⟩
    rw [mem_tilingGraph_iff] at hd₀
    have hc : MulOpposite.op s • c₀ = c := congrArg Prod.fst hp
    have hd' : MulOpposite.op (π s) • d₀ = d := congrArg Prod.snd hp
    rw [← hd', hd₀, ← hc]
    change MulOpposite.op (π s) • F c₀ =
      MulOpposite.op (π s) • F (MulOpposite.op s⁻¹ • (MulOpposite.op s • c₀))
    rw [← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one, one_smul]

/-- Rectangular-grid right `MulAction` of `RectGridGroup R hR` on `Tiling n m T`. -/
instance instMulActionRectGridTiling {n m : ℕ} {R : Subgroup (DihedralGroup 4)}
    {hR : R ≤ rectDihedral} {T : Type*} [MulAction Rᵐᵒᵖ T] :
    MulAction (RectGridGroup R hR)ᵐᵒᵖ (Tiling n m T) :=
  mkTilingRightMulAction RectGridGroup.mulEquiv.toMonoidHom

/-- Square-grid right `MulAction` of $R \le D_8$ on `Tiling n n T`. -/
scoped instance instMulActionSqGridTiling {n : ℕ} {R : Subgroup (DihedralGroup 4)}
    {T : Type*} [MulAction Rᵐᵒᵖ T] :
    MulAction Rᵐᵒᵖ (Tiling n n T) :=
  mkTilingRightMulAction (MonoidHom.id R)

/-- Cylindrical right `MulAction` of $\mathbb{Z}/n\mathbb{Z} \rtimes R$ on `Tiling n m T`. -/
instance instMulActionCylTiling {n m : ℕ} {R : Subgroup (DihedralGroup 4)}
    {hR : R ≤ rectDihedral} {T : Type*} [MulAction Rᵐᵒᵖ T] :
    MulAction (CylGroup n R hR)ᵐᵒᵖ (Tiling n m T) :=
  mkTilingRightMulAction SemidirectProduct.rightHom

/-- Rectangular-torus right `MulAction` of $(\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/m\mathbb{Z})
\rtimes R$ on `Tiling n m T`. -/
instance instMulActionRectTorusTiling {n m : ℕ} {R : Subgroup (DihedralGroup 4)}
    {hR : R ≤ rectDihedral} {T : Type*} [MulAction Rᵐᵒᵖ T] :
    MulAction (RectTorusGroup n m R hR)ᵐᵒᵖ (Tiling n m T) :=
  mkTilingRightMulAction SemidirectProduct.rightHom

/-- Square-torus right `MulAction` of $(\mathbb{Z}/n\mathbb{Z} \times \mathbb{Z}/n\mathbb{Z})
\rtimes R$ on `Tiling n n T`. -/
instance instMulActionSqTorusTiling {n : ℕ} {R : Subgroup (DihedralGroup 4)}
    {T : Type*} [MulAction Rᵐᵒᵖ T] :
    MulAction (SqTorusGroup n R)ᵐᵒᵖ (Tiling n n T) :=
  mkTilingRightMulAction SemidirectProduct.rightHom

end Papers.arxiv_2311_13072
