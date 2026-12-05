module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Thiru Senthil, "Blockwise inversion and
   algorithms for inverting large partitioned matrices", arXiv:2305.11103,
   https://arxiv.org/abs/2305.11103. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11103.BlockInversion
public import Papers.arxiv_2305_11103.RecursiveProcedures
public import Papers.arxiv_2305_11103.BlockingPartition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic Block-Partition Trees and Symmetric Pivot Invertibility

This module formalizes the heterogeneous dyadic quadrant decomposition and recursive symmetric
pivot-invertibility hierarchy from Section 5.2 of R. Thiru Senthil,
*"Blockwise inversion and algorithms for inverting large partitioned matrices"*
(`arXiv:2305.11103`), bridging `BlockMatrix` on arbitrary block-size profiles `Fin (2^k) → ℕ` with
the binary partition trees `BlockTree` of Section 4 under standard Lean axioms.

## Main declarations

- **Dyadic half-splitting and quadrants**:
  `two_pow_succ_eq_twice`, `leftIdx`, `rightIdx`, `leftHalf`, `rightHalf`, `blockIndexCongr`,
  `splitBlockEquiv`, `quadA`, `quadB`, `quadC`, `quadD`, `fromQuadBlocks`, and
  `inv_fromQuadBlocks_by_ad`.
- **Dyadic partition trees and recursive pivot invertibility**:
  `sizesBlockTree`, `size_sizesBlockTree`, `sizesBlockTreeEquiv`, `HasDyadicInvertiblePivotsAD`,
  `hasDyadicInvertiblePivotsAD_iff_hasInvertiblePivotsAD`, `HasDyadicInvertiblePivotsAD.isUnit`,
  `leftSubIdx`, `rightSubIdx`, `subblockX_top_eq`, and `hasDyadicInvertiblePivotsAD_subblock`.

## Source correspondence

- `invertorarticleJCAM.tex`, Section 5.2 (`\label{ssec:inversexl}`,
  lines 695--817): Eqs. `\ref{eq:blocking2}`, `\ref{eq:adprl}`, and `\ref{eq:adinvprl}` lifted to
  arbitrary heterogeneous diagonal block sizes `sizes : Fin (2^k) → ℕ`.

## Formalization Notes

None in this module (disjoint dyadic quadrant offsets `2 * l * 2^j` and `(2 * l + 1) * 2^j` are
inherited from `BlockingPartition`).
-/

@[expose] public section

namespace Papers.arxiv_2305_11103

open Matrix

/-! ### 1. Dyadic Half-Splitting, `sizesBlockTree`, and `HasDyadicInvertiblePivotsAD` -/

section DyadicTrees

/-- Exponential doubling identity `2 ^ (k + 1) = 2 ^ k + 2 ^ k`. -/
theorem two_pow_succ_eq_twice (k : ℕ) : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
  rw [Nat.pow_succ, Nat.mul_two]

/-- Embedding of the lower `2^k` block indices into `Fin (2^(k+1))`. -/
def leftIdx {k : ℕ} (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨i.val, by rw [two_pow_succ_eq_twice]; omega⟩

/-- Embedding of the upper `2^k` block indices into `Fin (2^(k+1))`. -/
def rightIdx {k : ℕ} (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 ^ k + i.val, by rw [two_pow_succ_eq_twice]; omega⟩

/-- Value formula for `leftIdx`. -/
theorem leftIdx_def {k : ℕ} (i : Fin (2 ^ k)) : (leftIdx i).val = i.val := rfl

/-- Value formula for `rightIdx`. -/
theorem rightIdx_def {k : ℕ} (i : Fin (2 ^ k)) : (rightIdx i).val = 2 ^ k + i.val := rfl

/-- Lower half of a dyadic block-size profile `Fin (2^(k+1)) → ℕ`. -/
def leftHalf {k : ℕ} (sizes : Fin (2 ^ (k + 1)) → ℕ) : Fin (2 ^ k) → ℕ :=
  fun i => sizes (leftIdx i)

/-- Upper half of a dyadic block-size profile `Fin (2^(k+1)) → ℕ`. -/
def rightHalf {k : ℕ} (sizes : Fin (2 ^ (k + 1)) → ℕ) : Fin (2 ^ k) → ℕ :=
  fun i => sizes (rightIdx i)

@[simp, grind =] theorem leftHalf_apply {k : ℕ} (sizes : Fin (2 ^ (k + 1)) → ℕ)
    (i : Fin (2 ^ k)) : leftHalf sizes i = sizes (leftIdx i) := rfl

@[simp, grind =] theorem rightHalf_apply {k : ℕ} (sizes : Fin (2 ^ (k + 1)) → ℕ)
    (i : Fin (2 ^ k)) : rightHalf sizes i = sizes (rightIdx i) := rfl

/-- Extensionality for dependent block indices `BlockIndex f` via underlying natural numbers. -/
theorem blockIndex_ext_val {n : ℕ} {f : Fin n → ℕ} {a b : Fin n}
    (hab : a.val = b.val) {ra : Fin (f a)} {rb : Fin (f b)} (hrab : ra.val = rb.val) :
    (⟨a, ra⟩ : BlockIndex f) = ⟨b, rb⟩ := by
  have h : a = b := Fin.ext hab; subst h; exact congrArg (Sigma.mk a) (Fin.ext hrab)

/-- Equivalence casting `BlockIndex f` to `BlockIndex g` when `f = g`. -/
def blockIndexCongr {n : ℕ} {f g : Fin n → ℕ} (h : f = g) : BlockIndex f ≃ BlockIndex g where
  toFun p := ⟨p.1, p.2.cast (congrFun h p.1)⟩
  invFun p := ⟨p.1, p.2.cast (congrFun h.symm p.1)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem blockIndexCongr_apply {n : ℕ} {f g : Fin n → ℕ} (h : f = g)
    (p : BlockIndex f) : blockIndexCongr h p = ⟨p.1, p.2.cast (congrFun h p.1)⟩ := rfl

@[simp, grind =] theorem blockIndexCongr_symm_apply {n : ℕ} {f g : Fin n → ℕ} (h : f = g)
    (p : BlockIndex g) : (blockIndexCongr h).symm p = ⟨p.1, p.2.cast (congrFun h.symm p.1)⟩ := rfl

/-- Canonical `Sum` equivalence splitting `BlockIndex sizes` into its lower and upper halves. -/
def splitBlockEquiv {k : ℕ} (sizes : Fin (2 ^ (k + 1)) → ℕ) :
    BlockIndex (leftHalf sizes) ⊕ BlockIndex (rightHalf sizes) ≃ BlockIndex sizes where
  toFun
    | .inl p => ⟨leftIdx p.1, p.2⟩
    | .inr p => ⟨rightIdx p.1, p.2⟩
  invFun p :=
    if h : p.1.val < 2 ^ k then .inl ⟨⟨p.1.val, h⟩, p.2.cast (congrArg sizes (Fin.ext rfl))⟩
    else .inr ⟨⟨p.1.val - 2 ^ k, by
      have hp : p.1.val < 2 ^ k + 2 ^ k := by simpa [two_pow_succ_eq_twice] using p.1.isLt
      omega⟩, p.2.cast (congrArg sizes (Fin.ext (by simp only [rightIdx_def]; omega)))⟩
  left_inv
    | .inl p => by simp only [show (leftIdx p.1).val < 2 ^ k from p.1.isLt, ↓reduceDIte]; rfl
    | .inr p => by
      have hge : ¬ (rightIdx p.1).val < 2 ^ k := by simp [rightIdx_def]
      simp only [hge, ↓reduceDIte]
      exact congrArg Sum.inr (blockIndex_ext_val (by simp [rightIdx_def]) rfl)
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, r⟩
    by_cases h : i < 2 ^ k
    · simp only [h, ↓reduceDIte]; rfl
    · simp only [h, ↓reduceDIte]; exact blockIndex_ext_val (by simp [rightIdx_def]; omega) rfl

@[simp, grind =] theorem splitBlockEquiv_inl {k : ℕ} (sizes : Fin (2 ^ (k + 1)) → ℕ)
    (p : BlockIndex (leftHalf sizes)) : splitBlockEquiv sizes (.inl p) = ⟨leftIdx p.1, p.2⟩ := rfl

@[simp, grind =] theorem splitBlockEquiv_inr {k : ℕ} (sizes : Fin (2 ^ (k + 1)) → ℕ)
    (p : BlockIndex (rightHalf sizes)) : splitBlockEquiv sizes (.inr p) = ⟨rightIdx p.1, p.2⟩ := rfl

/-- Upper-left dyadic quadrant `A` of a `(k + 1)`-level block matrix. -/
def quadA {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (M : BlockMatrix sizes sizes R) : BlockMatrix (leftHalf sizes) (leftHalf sizes) R :=
  Matrix.of fun p q => M ⟨leftIdx p.1, p.2⟩ ⟨leftIdx q.1, q.2⟩

/-- Upper-right dyadic quadrant `B` of a `(k + 1)`-level block matrix. -/
def quadB {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (M : BlockMatrix sizes sizes R) : BlockMatrix (leftHalf sizes) (rightHalf sizes) R :=
  Matrix.of fun p q => M ⟨leftIdx p.1, p.2⟩ ⟨rightIdx q.1, q.2⟩

/-- Lower-left dyadic quadrant `C` of a `(k + 1)`-level block matrix. -/
def quadC {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (M : BlockMatrix sizes sizes R) : BlockMatrix (rightHalf sizes) (leftHalf sizes) R :=
  Matrix.of fun p q => M ⟨rightIdx p.1, p.2⟩ ⟨leftIdx q.1, q.2⟩

/-- Lower-right dyadic quadrant `D` of a `(k + 1)`-level block matrix. -/
def quadD {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (M : BlockMatrix sizes sizes R) : BlockMatrix (rightHalf sizes) (rightHalf sizes) R :=
  Matrix.of fun p q => M ⟨rightIdx p.1, p.2⟩ ⟨rightIdx q.1, q.2⟩

@[simp, grind =] theorem quadA_apply {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (M : BlockMatrix sizes sizes R) (p q : BlockIndex (leftHalf sizes)) :
    quadA M p q = M ⟨leftIdx p.1, p.2⟩ ⟨leftIdx q.1, q.2⟩ := rfl

@[simp, grind =] theorem quadB_apply {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (M : BlockMatrix sizes sizes R) (p : BlockIndex (leftHalf sizes))
    (q : BlockIndex (rightHalf sizes)) :
    quadB M p q = M ⟨leftIdx p.1, p.2⟩ ⟨rightIdx q.1, q.2⟩ := rfl

@[simp, grind =] theorem quadC_apply {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (M : BlockMatrix sizes sizes R) (p : BlockIndex (rightHalf sizes))
    (q : BlockIndex (leftHalf sizes)) :
    quadC M p q = M ⟨rightIdx p.1, p.2⟩ ⟨leftIdx q.1, q.2⟩ := rfl

@[simp, grind =] theorem quadD_apply {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (M : BlockMatrix sizes sizes R) (p q : BlockIndex (rightHalf sizes)) :
    quadD M p q = M ⟨rightIdx p.1, p.2⟩ ⟨rightIdx q.1, q.2⟩ := rfl

/-- Reassemble four dyadic half-quadrants into a `BlockMatrix sizes sizes R`. -/
def fromQuadBlocks {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (A : BlockMatrix (leftHalf sizes) (leftHalf sizes) R)
    (B : BlockMatrix (leftHalf sizes) (rightHalf sizes) R)
    (C : BlockMatrix (rightHalf sizes) (leftHalf sizes) R)
    (D : BlockMatrix (rightHalf sizes) (rightHalf sizes) R) : BlockMatrix sizes sizes R :=
  (Matrix.fromBlocks A B C D).reindex (splitBlockEquiv sizes) (splitBlockEquiv sizes)

/-- Definitional formula for `fromQuadBlocks`. -/
theorem fromQuadBlocks_def {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (A : BlockMatrix (leftHalf sizes) (leftHalf sizes) R)
    (B : BlockMatrix (leftHalf sizes) (rightHalf sizes) R)
    (C : BlockMatrix (rightHalf sizes) (leftHalf sizes) R)
    (D : BlockMatrix (rightHalf sizes) (rightHalf sizes) R) :
    fromQuadBlocks A B C D =
      (Matrix.fromBlocks A B C D).reindex (splitBlockEquiv sizes) (splitBlockEquiv sizes) := rfl

@[simp] theorem quadA_fromQuadBlocks {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (A : BlockMatrix (leftHalf sizes) (leftHalf sizes) R)
    (B : BlockMatrix (leftHalf sizes) (rightHalf sizes) R)
    (C : BlockMatrix (rightHalf sizes) (leftHalf sizes) R)
    (D : BlockMatrix (rightHalf sizes) (rightHalf sizes) R) :
    quadA (fromQuadBlocks A B C D) = A := by
  ext p q; simp only [quadA_apply, fromQuadBlocks_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← splitBlockEquiv_inl sizes p, ← splitBlockEquiv_inl sizes q,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl

@[simp] theorem quadB_fromQuadBlocks {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (A : BlockMatrix (leftHalf sizes) (leftHalf sizes) R)
    (B : BlockMatrix (leftHalf sizes) (rightHalf sizes) R)
    (C : BlockMatrix (rightHalf sizes) (leftHalf sizes) R)
    (D : BlockMatrix (rightHalf sizes) (rightHalf sizes) R) :
    quadB (fromQuadBlocks A B C D) = B := by
  ext p q; simp only [quadB_apply, fromQuadBlocks_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← splitBlockEquiv_inl sizes p, ← splitBlockEquiv_inr sizes q,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl

@[simp] theorem quadC_fromQuadBlocks {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (A : BlockMatrix (leftHalf sizes) (leftHalf sizes) R)
    (B : BlockMatrix (leftHalf sizes) (rightHalf sizes) R)
    (C : BlockMatrix (rightHalf sizes) (leftHalf sizes) R)
    (D : BlockMatrix (rightHalf sizes) (rightHalf sizes) R) :
    quadC (fromQuadBlocks A B C D) = C := by
  ext p q; simp only [quadC_apply, fromQuadBlocks_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← splitBlockEquiv_inr sizes p, ← splitBlockEquiv_inl sizes q,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl

@[simp] theorem quadD_fromQuadBlocks {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (A : BlockMatrix (leftHalf sizes) (leftHalf sizes) R)
    (B : BlockMatrix (leftHalf sizes) (rightHalf sizes) R)
    (C : BlockMatrix (rightHalf sizes) (leftHalf sizes) R)
    (D : BlockMatrix (rightHalf sizes) (rightHalf sizes) R) :
    quadD (fromQuadBlocks A B C D) = D := by
  ext p q; simp only [quadD_apply, fromQuadBlocks_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← splitBlockEquiv_inr sizes p, ← splitBlockEquiv_inr sizes q,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]; rfl

@[simp] theorem fromQuadBlocks_quad {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (M : BlockMatrix sizes sizes R) :
    fromQuadBlocks (quadA M) (quadB M) (quadC M) (quadD M) = M := by
  have h : M.reindex (splitBlockEquiv sizes).symm (splitBlockEquiv sizes).symm =
      Matrix.fromBlocks (quadA M) (quadB M) (quadC M) (quadD M) := by
    ext (p | p) (q | q) <;>
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, splitBlockEquiv_inl, splitBlockEquiv_inr]
  rw [fromQuadBlocks_def, ← h]; ext p q; simp [Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Symmetric `AD`-based blockwise inverse formula on dyadic quadrants `fromQuadBlocks A B C D`. -/
theorem inv_fromQuadBlocks_by_ad {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*} [CommRing R]
    {A : BlockMatrix (leftHalf sizes) (leftHalf sizes) R}
    {B : BlockMatrix (leftHalf sizes) (rightHalf sizes) R}
    {C : BlockMatrix (rightHalf sizes) (leftHalf sizes) R}
    {D : BlockMatrix (rightHalf sizes) (rightHalf sizes) R}
    (hA : IsUnit A) (hD : IsUnit D)
    (hSA : IsUnit (schurComplementA A B C D)) (hSD : IsUnit (schurComplementD A B C D)) :
    (fromQuadBlocks A B C D)⁻¹ =
      fromQuadBlocks (schurComplementD A B C D)⁻¹
        (-(A⁻¹ * B * (schurComplementA A B C D)⁻¹))
        (-(D⁻¹ * C * (schurComplementD A B C D)⁻¹))
        (schurComplementA A B C D)⁻¹ := by
  rw [fromQuadBlocks_def, Matrix.inv_reindex, inv_fromBlocks_by_ad hA hD hSA hSD]; rfl

/-- Dyadic binary partition tree constructed from `sizes : Fin (2^k) → ℕ`. -/
def sizesBlockTree : (k : ℕ) → (Fin (2 ^ k) → ℕ) → BlockTree
  | 0, sizes => .leaf (sizes 0)
  | k + 1, sizes =>
      .split (sizesBlockTree k (leftHalf sizes)) (sizesBlockTree k (rightHalf sizes))

@[simp, grind =] theorem sizesBlockTree_zero (sizes : Fin (2 ^ 0) → ℕ) :
    sizesBlockTree 0 sizes = .leaf (sizes 0) := rfl

@[simp, grind =] theorem sizesBlockTree_succ (k : ℕ) (sizes : Fin (2 ^ (k + 1)) → ℕ) :
    sizesBlockTree (k + 1) sizes =
      .split (sizesBlockTree k (leftHalf sizes)) (sizesBlockTree k (rightHalf sizes)) := rfl

/-- Total matrix order `(sizesBlockTree k sizes).size` equals `∑ i, sizes i`. -/
theorem size_sizesBlockTree :
    ∀ (k : ℕ) (sizes : Fin (2 ^ k) → ℕ),
      (sizesBlockTree k sizes).size = ∑ i : Fin (2 ^ k), sizes i
  | 0, sizes => by simp only [sizesBlockTree_zero, BlockTree.size_leaf]
                   exact (Fin.sum_univ_one sizes).symm
  | k + 1, sizes => by
    simp only [sizesBlockTree_succ, BlockTree.size_split,
      size_sizesBlockTree k (leftHalf sizes), size_sizesBlockTree k (rightHalf sizes)]
    let e : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) :=
      finSumFinEquiv.trans (finCongr (two_pow_succ_eq_twice k).symm)
    have hsum := Fintype.sum_equiv e (fun x => match x with
        | .inl i => leftHalf sizes i | .inr i => rightHalf sizes i) sizes (fun x => by
      rcases x with i | i
      · exact congrArg sizes (Fin.ext (by simp [e, leftIdx_def]))
      · exact congrArg sizes (Fin.ext (by simp [e, rightIdx_def]; omega)))
    rw [← hsum, Fintype.sum_sum_type]

/-- Canonical equivalence between `(sizesBlockTree k sizes).toType` and `BlockIndex sizes`. -/
def sizesBlockTreeEquiv :
    (k : ℕ) → (sizes : Fin (2 ^ k) → ℕ) → (sizesBlockTree k sizes).toType ≃ BlockIndex sizes
  | 0, sizes =>
    { toFun := fun r => ⟨0, r⟩
      invFun := fun p => p.2.cast (congrArg sizes (Fin.ext (by
        have h : p.1.val < 2 ^ 0 := p.1.isLt; simp at h; omega)))
      left_inv := fun _ => rfl
      right_inv := fun p => by
        rcases p with ⟨⟨i, hi⟩, r⟩; have hi0 : i = 0 := by simp at hi; omega
        subst hi0; rfl }
  | k + 1, sizes =>
    ((sizesBlockTreeEquiv k (leftHalf sizes)).sumCongr
      (sizesBlockTreeEquiv k (rightHalf sizes))).trans (splitBlockEquiv sizes)

/-- Dyadic symmetric pivot-invertibility predicate `HasDyadicInvertiblePivotsAD M`. -/
def HasDyadicInvertiblePivotsAD :
    ∀ {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R],
      BlockMatrix sizes sizes R → Prop
  | 0, _, _, _, M => IsUnit M
  | _ + 1, _, _, _, M =>
      HasDyadicInvertiblePivotsAD (quadA M) ∧ HasDyadicInvertiblePivotsAD (quadD M) ∧
      HasDyadicInvertiblePivotsAD (schurComplementA (quadA M) (quadB M) (quadC M) (quadD M)) ∧
      HasDyadicInvertiblePivotsAD (schurComplementD (quadA M) (quadB M) (quadC M) (quadD M))

@[simp, grind =] theorem hasDyadicInvertiblePivotsAD_zero {sizes : Fin (2 ^ 0) → ℕ} {R : Type*}
    [CommRing R] (M : BlockMatrix sizes sizes R) :
    HasDyadicInvertiblePivotsAD M ↔ IsUnit M := Iff.rfl

@[simp, grind =] theorem hasDyadicInvertiblePivotsAD_succ {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ}
    {R : Type*} [CommRing R] (M : BlockMatrix sizes sizes R) :
    HasDyadicInvertiblePivotsAD M ↔
      HasDyadicInvertiblePivotsAD (quadA M) ∧ HasDyadicInvertiblePivotsAD (quadD M) ∧
      HasDyadicInvertiblePivotsAD (schurComplementA (quadA M) (quadB M) (quadC M) (quadD M)) ∧
      HasDyadicInvertiblePivotsAD (schurComplementD (quadA M) (quadB M) (quadC M) (quadD M)) :=
  Iff.rfl

private theorem schurComplementA_reindex {α β α' β' R : Type*} [Fintype α] [Fintype α']
    [DecidableEq α] [DecidableEq α'] [CommRing R] (e₁ : α ≃ α') (e₂ : β ≃ β')
    (A : Matrix α α R) (B : Matrix α β R) (C : Matrix β α R) (D : Matrix β β R) :
    (schurComplementA A B C D).reindex e₂ e₂ =
      schurComplementA (A.reindex e₁ e₁) (B.reindex e₁ e₂)
        (C.reindex e₂ e₁) (D.reindex e₂ e₂) := by
  rw [schurComplementA_def, schurComplementA_def, Matrix.inv_reindex]
  simp only [Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv C A⁻¹ e₂.symm e₁.symm e₁.symm,
    Matrix.submatrix_mul_equiv (C * A⁻¹) B e₂.symm e₁.symm e₂.symm]; ext p q; rfl

private theorem schurComplementD_reindex {α β α' β' R : Type*} [Fintype β] [Fintype β']
    [DecidableEq β] [DecidableEq β'] [CommRing R] (e₁ : α ≃ α') (e₂ : β ≃ β')
    (A : Matrix α α R) (B : Matrix α β R) (C : Matrix β α R) (D : Matrix β β R) :
    (schurComplementD A B C D).reindex e₁ e₁ =
      schurComplementD (A.reindex e₁ e₁) (B.reindex e₁ e₂)
        (C.reindex e₂ e₁) (D.reindex e₂ e₂) := by
  rw [schurComplementD_def, schurComplementD_def, Matrix.inv_reindex]
  simp only [Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv B D⁻¹ e₁.symm e₂.symm e₂.symm,
    Matrix.submatrix_mul_equiv (B * D⁻¹) C e₁.symm e₂.symm e₁.symm]; ext p q; rfl

/-- Equivalence between `HasDyadicInvertiblePivotsAD` on `BlockMatrix` and `HasInvertiblePivotsAD`
on `sizesBlockTree k sizes`. -/
theorem hasDyadicInvertiblePivotsAD_iff_hasInvertiblePivotsAD :
    ∀ {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
      (M : BlockMatrix sizes sizes R),
      HasDyadicInvertiblePivotsAD M ↔
        HasInvertiblePivotsAD (sizesBlockTree k sizes)
          (M.reindex (sizesBlockTreeEquiv k sizes).symm (sizesBlockTreeEquiv k sizes).symm)
  | 0, sizes, R, _, M => by
    let e₀ : (BlockTree.leaf (sizes 0)).toType ≃ BlockIndex sizes := sizesBlockTreeEquiv 0 sizes
    have h0 : HasInvertiblePivotsAD (BlockTree.leaf (sizes 0)) (M.reindex e₀.symm e₀.symm) ↔
        IsUnit M := by
      rw [hasInvertiblePivotsAD_leaf, Matrix.reindex_apply]; exact Matrix.isUnit_submatrix_equiv _ _
    exact h0.symm
  | k + 1, sizes, R, _, M => by
    let eL := (sizesBlockTreeEquiv k (leftHalf sizes)).symm
    let eR := (sizesBlockTreeEquiv k (rightHalf sizes)).symm
    let e : (BlockTree.split (sizesBlockTree k (leftHalf sizes))
        (sizesBlockTree k (rightHalf sizes))).toType ≃ BlockIndex sizes :=
      ((sizesBlockTreeEquiv k (leftHalf sizes)).sumCongr
        (sizesBlockTreeEquiv k (rightHalf sizes))).trans (splitBlockEquiv sizes)
    let M' := M.reindex e.symm e.symm
    have hsp := hasInvertiblePivotsAD_split
      (sizesBlockTree k (leftHalf sizes)) (sizesBlockTree k (rightHalf sizes)) M'
    have h11 : M'.toBlocks₁₁ = (quadA M).reindex eL eL := by ext x y; rfl
    have h12 : M'.toBlocks₁₂ = (quadB M).reindex eL eR := by ext x y; rfl
    have h21 : M'.toBlocks₂₁ = (quadC M).reindex eR eL := by ext x y; rfl
    have h22 : M'.toBlocks₂₂ = (quadD M).reindex eR eR := by ext x y; rfl
    have hSA : M'.toBlocks₂₂ - M'.toBlocks₂₁ * M'.toBlocks₁₁⁻¹ * M'.toBlocks₁₂ =
        (schurComplementA (quadA M) (quadB M) (quadC M) (quadD M)).reindex eR eR := by
      rw [h11, h12, h21, h22, ← schurComplementA_def, ← schurComplementA_reindex]
    have hSD : M'.toBlocks₁₁ - M'.toBlocks₁₂ * M'.toBlocks₂₂⁻¹ * M'.toBlocks₂₁ =
        (schurComplementD (quadA M) (quadB M) (quadC M) (quadD M)).reindex eL eL := by
      rw [h11, h12, h21, h22, ← schurComplementD_def, ← schurComplementD_reindex]
    rw [hSA, hSD, h11, h22] at hsp
    have hA := hasDyadicInvertiblePivotsAD_iff_hasInvertiblePivotsAD (quadA M)
    have hD := hasDyadicInvertiblePivotsAD_iff_hasInvertiblePivotsAD (quadD M)
    have hSAi := hasDyadicInvertiblePivotsAD_iff_hasInvertiblePivotsAD
      (schurComplementA (quadA M) (quadB M) (quadC M) (quadD M))
    have hSDi := hasDyadicInvertiblePivotsAD_iff_hasInvertiblePivotsAD
      (schurComplementD (quadA M) (quadB M) (quadC M) (quadD M))
    rw [hasDyadicInvertiblePivotsAD_succ]
    change _ ↔ HasInvertiblePivotsAD
      (.split (sizesBlockTree k (leftHalf sizes)) (sizesBlockTree k (rightHalf sizes))) M'
    rw [hsp, hA, hD, hSAi, hSDi]

/-- Any matrix satisfying `HasDyadicInvertiblePivotsAD` is invertible (`IsUnit M`). -/
theorem HasDyadicInvertiblePivotsAD.isUnit {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*}
    [CommRing R] {M : BlockMatrix sizes sizes R} (h : HasDyadicInvertiblePivotsAD M) :
    IsUnit M := by
  have hinv := (hasDyadicInvertiblePivotsAD_iff_hasInvertiblePivotsAD M).mp h
  rw [Matrix.reindex_apply] at hinv
  exact (Matrix.isUnit_submatrix_equiv _ _).mp
    (HasInvertiblePivotsAD.isUnit_and_invertorByAD_eq_inv _ _ hinv).1

/-- Lower-half subproblem index embedding from level `k` into level `k + 1`. -/
def leftSubIdx {k j : ℕ} (l : Fin (2 ^ (k - j - 1))) : Fin (2 ^ ((k + 1) - j - 1)) :=
  ⟨l.val, lt_of_lt_of_le l.isLt (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- Upper-half subproblem index embedding from level `k` into level `k + 1`. -/
def rightSubIdx {k j : ℕ} (hj : j < k) (l : Fin (2 ^ (k - j - 1))) :
    Fin (2 ^ ((k + 1) - j - 1)) :=
  ⟨2 ^ (k - j - 1) + l.val, by
    have hpow : 2 ^ ((k + 1) - j - 1) = 2 ^ (k - j - 1) + 2 ^ (k - j - 1) := by
      rw [show (k + 1) - j - 1 = (k - j - 1) + 1 by omega, two_pow_succ_eq_twice]
    omega⟩

@[simp, grind =] theorem leftSubIdx_val {k j : ℕ} (l : Fin (2 ^ (k - j - 1))) :
    (leftSubIdx l).val = l.val := rfl

@[simp, grind =] theorem rightSubIdx_val {k j : ℕ} (hj : j < k) (l : Fin (2 ^ (k - j - 1))) :
    (rightSubIdx hj l).val = 2 ^ (k - j - 1) + l.val := rfl

/-- Compatibility of `sizesA` with `leftHalf` and `leftSubIdx`. -/
theorem leftSubIdx_sizesA {k j : ℕ} (hj : j < k) (sizes : Fin (2 ^ (k + 1)) → ℕ)
    (l : Fin (2 ^ (k - j - 1))) :
    sizesA (leftHalf sizes) j hj l = sizesA sizes j (by omega) (leftSubIdx l) := by
  funext r; exact congrArg sizes (Fin.ext (by simp [leftIdx_def]))

/-- Compatibility of `sizesD` with `leftHalf` and `leftSubIdx`. -/
theorem leftSubIdx_sizesD {k j : ℕ} (hj : j < k) (sizes : Fin (2 ^ (k + 1)) → ℕ)
    (l : Fin (2 ^ (k - j - 1))) :
    sizesD (leftHalf sizes) j hj l = sizesD sizes j (by omega) (leftSubIdx l) := by
  funext r; exact congrArg sizes (Fin.ext (by simp [leftIdx_def]))

/-- Compatibility of `sizesA` with `rightHalf` and `rightSubIdx`. -/
theorem rightSubIdx_sizesA {k j : ℕ} (hj : j < k) (sizes : Fin (2 ^ (k + 1)) → ℕ)
    (l : Fin (2 ^ (k - j - 1))) :
    sizesA (rightHalf sizes) j hj l = sizesA sizes j (by omega) (rightSubIdx hj l) := by
  funext r; apply congrArg sizes; apply Fin.ext
  have hpow : 2 * 2 ^ (k - j - 1) * 2 ^ j = 2 ^ k := by
    rw [mul_assoc, ← Nat.pow_add, mul_comm 2, ← Nat.pow_succ]; exact congrArg (2 ^ ·) (by omega)
  simp only [quadrantIdxA_val, rightIdx_def, rightSubIdx_val]; linarith

/-- Compatibility of `sizesD` with `rightHalf` and `rightSubIdx`. -/
theorem rightSubIdx_sizesD {k j : ℕ} (hj : j < k) (sizes : Fin (2 ^ (k + 1)) → ℕ)
    (l : Fin (2 ^ (k - j - 1))) :
    sizesD (rightHalf sizes) j hj l = sizesD sizes j (by omega) (rightSubIdx hj l) := by
  funext r; apply congrArg sizes; apply Fin.ext
  have hpow : 2 * 2 ^ (k - j - 1) * 2 ^ j = 2 ^ k := by
    rw [mul_assoc, ← Nat.pow_add, mul_comm 2, ← Nat.pow_succ]; exact congrArg (2 ^ ·) (by omega)
  simp only [quadrantIdxD_val, rightIdx_def, rightSubIdx_val]; linarith

/-- At top merge level `j = k`, `sizesA` coincides with `leftHalf sizes`. -/
theorem topSizesA_eq_leftHalf {k : ℕ} (sizes : Fin (2 ^ (k + 1)) → ℕ) :
    sizesA sizes k (Nat.lt_succ_self k) 0 = leftHalf sizes := by
  funext r; exact congrArg sizes (Fin.ext (by simp [leftIdx_def]))

/-- At top merge level `j = k`, `sizesD` coincides with `rightHalf sizes`. -/
theorem topSizesD_eq_rightHalf {k : ℕ} (sizes : Fin (2 ^ (k + 1)) → ℕ) :
    sizesD sizes k (Nat.lt_succ_self k) 0 = rightHalf sizes := by
  funext r; exact congrArg sizes (Fin.ext (by simp [rightIdx_def]))

private theorem hasDyadicInvertiblePivotsAD_congr {n : ℕ} {f g : Fin (2 ^ n) → ℕ} {R : Type*}
    [CommRing R] (hf : f = g) (X : BlockMatrix f f R) :
    HasDyadicInvertiblePivotsAD (X.reindex (blockIndexCongr hf) (blockIndexCongr hf)) ↔
      HasDyadicInvertiblePivotsAD X := by
  subst hf; have he : X.reindex (blockIndexCongr rfl) (blockIndexCongr rfl) = X := by ext p q; rfl
  rw [he]

private theorem hasDyadicInvertiblePivotsAD_quads_congr {k : ℕ} {f₁ f₂ g₁ g₂ : Fin (2 ^ k) → ℕ}
    {R : Type*} [CommRing R] (hf : f₁ = f₂) (hg : g₁ = g₂)
    {A : BlockMatrix f₁ f₁ R} {B : BlockMatrix f₁ g₁ R}
    {C : BlockMatrix g₁ f₁ R} {D : BlockMatrix g₁ g₁ R}
    {A' : BlockMatrix f₂ f₂ R} {B' : BlockMatrix f₂ g₂ R}
    {C' : BlockMatrix g₂ f₂ R} {D' : BlockMatrix g₂ g₂ R}
    (hAeq : A.reindex (blockIndexCongr hf) (blockIndexCongr hf) = A')
    (hBeq : B.reindex (blockIndexCongr hf) (blockIndexCongr hg) = B')
    (hCeq : C.reindex (blockIndexCongr hg) (blockIndexCongr hf) = C')
    (hDeq : D.reindex (blockIndexCongr hg) (blockIndexCongr hg) = D')
    (h : HasDyadicInvertiblePivotsAD A' ∧ HasDyadicInvertiblePivotsAD D' ∧
      HasDyadicInvertiblePivotsAD (schurComplementA A' B' C' D') ∧
      HasDyadicInvertiblePivotsAD (schurComplementD A' B' C' D')) :
    HasDyadicInvertiblePivotsAD A ∧ HasDyadicInvertiblePivotsAD D ∧
    HasDyadicInvertiblePivotsAD (schurComplementA A B C D) ∧
    HasDyadicInvertiblePivotsAD (schurComplementD A B C D) := by
  have hSAeq : (schurComplementA A B C D).reindex (blockIndexCongr hg) (blockIndexCongr hg) =
      schurComplementA A' B' C' D' := by
    rw [schurComplementA_reindex (blockIndexCongr hf) (blockIndexCongr hg), hAeq, hBeq, hCeq, hDeq]
  have hSDeq : (schurComplementD A B C D).reindex (blockIndexCongr hf) (blockIndexCongr hf) =
      schurComplementD A' B' C' D' := by
    rw [schurComplementD_reindex (blockIndexCongr hf) (blockIndexCongr hg), hAeq, hBeq, hCeq, hDeq]
  exact ⟨(hasDyadicInvertiblePivotsAD_congr hf A).mp (hAeq ▸ h.1),
    (hasDyadicInvertiblePivotsAD_congr hg D).mp (hDeq ▸ h.2.1),
    (hasDyadicInvertiblePivotsAD_congr hg _).mp (hSAeq ▸ h.2.2.1),
    (hasDyadicInvertiblePivotsAD_congr hf _).mp (hSDeq ▸ h.2.2.2)⟩

/-- At top merge level `j = k`, `subblockX M k _ 0` reindexes to `fromBlocks (quadA M) ...`. -/
theorem subblockX_top_eq {k : ℕ} {sizes : Fin (2 ^ (k + 1)) → ℕ} {R : Type*}
    (M : BlockMatrix sizes sizes R) :
    let eA := blockIndexCongr (topSizesA_eq_leftHalf sizes)
    let eD := blockIndexCongr (topSizesD_eq_rightHalf sizes)
    (subblockX M k (Nat.lt_succ_self k) 0).reindex (eA.sumCongr eD) (eA.sumCongr eD) =
      Matrix.fromBlocks (quadA M) (quadB M) (quadC M) (quadD M) := by
  ext (p | p) (q | q) <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.sumCongr_symm,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      subblockX_def, subblockA_apply, subblockB_apply, subblockC_apply, subblockD_apply,
      quadA_apply, quadB_apply, quadC_apply, quadD_apply, blockIndexCongr_symm_apply] <;>
    exact congrArg₂ (fun x y => M x y)
      (blockIndex_ext_val (by simp [leftIdx_def, rightIdx_def]) rfl)
      (blockIndex_ext_val (by simp [leftIdx_def, rightIdx_def]) rfl)

/-- Every dyadic merge subproblem `(j, l)` inherits `HasDyadicInvertiblePivotsAD` on `A^l, D^l,
S_A^l, S_D^l` from `HasDyadicInvertiblePivotsAD M`. -/
theorem hasDyadicInvertiblePivotsAD_subblock :
    ∀ {k : ℕ} {sizes : Fin (2 ^ k) → ℕ} {R : Type*} [CommRing R]
      {M : BlockMatrix sizes sizes R}, HasDyadicInvertiblePivotsAD M →
      ∀ (j : ℕ) (hj : j < k) (l : Fin (2 ^ (k - j - 1))),
        HasDyadicInvertiblePivotsAD (subblockA M j hj l) ∧
        HasDyadicInvertiblePivotsAD (subblockD M j hj l) ∧
        HasDyadicInvertiblePivotsAD (schurComplementA (subblockA M j hj l)
          (subblockB M j hj l) (subblockC M j hj l) (subblockD M j hj l)) ∧
        HasDyadicInvertiblePivotsAD (schurComplementD (subblockA M j hj l)
          (subblockB M j hj l) (subblockC M j hj l) (subblockD M j hj l))
  | 0, _, _, _, _, _, _, hj, _ => by omega
  | k + 1, sizes, R, _, M, hM, j, hj, l => by
    rw [hasDyadicInvertiblePivotsAD_succ] at hM; rcases hM with ⟨hA, hD, hSA, hSD⟩
    by_cases hjk : j = k
    · subst hjk; have hl0 : l = 0 := Fin.ext (by have := l.isLt; simp at this; omega); subst hl0
      have h := subblockX_top_eq M
      refine hasDyadicInvertiblePivotsAD_quads_congr
        (topSizesA_eq_leftHalf sizes) (topSizesD_eq_rightHalf sizes) ?_ ?_ ?_ ?_
        ⟨hA, hD, hSA, hSD⟩ <;> ext p q
      · simpa [Matrix.reindex_apply, subblockX_def] using congrFun₂ h (.inl p) (.inl q)
      · simpa [Matrix.reindex_apply, subblockX_def] using congrFun₂ h (.inl p) (.inr q)
      · simpa [Matrix.reindex_apply, subblockX_def] using congrFun₂ h (.inr p) (.inl q)
      · simpa [Matrix.reindex_apply, subblockX_def] using congrFun₂ h (.inr p) (.inr q)
    · have hjlt : j < k := by omega
      by_cases hl : l.val < 2 ^ (k - j - 1)
      · obtain ⟨l', rfl⟩ : ∃ l' : Fin (2 ^ (k - j - 1)), l = leftSubIdx l' :=
          ⟨⟨l.val, hl⟩, Fin.ext rfl⟩
        refine hasDyadicInvertiblePivotsAD_quads_congr
          (leftSubIdx_sizesA hjlt sizes l').symm (leftSubIdx_sizesD hjlt sizes l').symm
          ?_ ?_ ?_ ?_ (hasDyadicInvertiblePivotsAD_subblock hA j hjlt l') <;> ext ⟨r, _⟩ ⟨c, _⟩ <;>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, subblockA_apply, subblockB_apply,
            subblockC_apply, subblockD_apply, quadA_apply, blockIndexCongr_symm_apply] <;>
          exact congrArg₂ (fun x y => M x y)
            (blockIndex_ext_val (by simp [leftIdx_def]) rfl)
            (blockIndex_ext_val (by simp [leftIdx_def]) rfl)
      · have hpow : 2 ^ ((k + 1) - j - 1) = 2 ^ (k - j - 1) + 2 ^ (k - j - 1) := by
          rw [show (k + 1) - j - 1 = (k - j - 1) + 1 by omega, two_pow_succ_eq_twice]
        obtain ⟨l', rfl⟩ : ∃ l' : Fin (2 ^ (k - j - 1)), l = rightSubIdx hjlt l' :=
          ⟨⟨l.val - 2 ^ (k - j - 1), by have := l.isLt; omega⟩,
            Fin.ext (by simp [rightSubIdx_val]; omega)⟩
        have hpowj : 2 * 2 ^ (k - j - 1) * 2 ^ j = 2 ^ k := by
          rw [mul_assoc, ← Nat.pow_add, mul_comm 2, ← Nat.pow_succ]
          exact congrArg (2 ^ ·) (by omega)
        refine hasDyadicInvertiblePivotsAD_quads_congr
          (rightSubIdx_sizesA hjlt sizes l').symm (rightSubIdx_sizesD hjlt sizes l').symm
          ?_ ?_ ?_ ?_ (hasDyadicInvertiblePivotsAD_subblock hD j hjlt l') <;> ext ⟨r, _⟩ ⟨c, _⟩ <;>
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, subblockA_apply, subblockB_apply,
            subblockC_apply, subblockD_apply, quadD_apply, blockIndexCongr_symm_apply] <;>
          exact congrArg₂ (fun x y => M x y)
            (blockIndex_ext_val (by
              simp [rightIdx_def, rightSubIdx_val]; linarith) rfl)
            (blockIndex_ext_val (by
              simp [rightIdx_def, rightSubIdx_val]; linarith) rfl)

end DyadicTrees

end Papers.arxiv_2305_11103
