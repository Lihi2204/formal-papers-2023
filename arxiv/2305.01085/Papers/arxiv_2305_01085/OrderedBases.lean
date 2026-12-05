module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean McGuinness, "Serial Exchanges in
   Random Bases", arXiv:2305.01085 (v1), https://arxiv.org/abs/2305.01085v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.Representable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2305_01085.Exchange
public import Papers.arxiv_2305_01085.MatrixRank

import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Random Ordered Bases and Submatrix Exchange Characterizations

This module formalizes the random ordered-basis model on `Fin n → 𝔽`, the `{0, 1}`-valued
exchange indicators $X_r, Y_r, Z_r, Z'_r$, left-`GL(n, 𝔽)` basis-reduction invariance, and the
exact submatrix determinant and sequential-full-rank characterizations from Sections 2 and 3 of
Sean McGuinness, *Serial Exchanges in Random Bases* (`arXiv:2305.01085v1`), in Lean with
standard axioms.

## Main declarations

- `spaceMatroid`, `orderedBasisSet`, `firstBlockSet`, `blockIndex`, `blockBasisSet`: the vector
  matroid on `Fin n → 𝔽`, ordered-basis column sets from `GL(n, 𝔽)`, the initial $k$-subset
  $\mathcal{U}_1$, and the disjoint $k$-blocks $\mathcal{V}_r$.
- `indX`, `indY`, `indZ`, `indZPrime`: `{0, 1}`-valued exchange indicators $X_r, Y_r, Z_r, Z'_r$,
  inclusion-exclusion `indX_add_indY_le_indZ_add_one`, and left-`GL(n, 𝔽)` invariance.
- `isBase_exchange_cols_iff`, `canExchangeInto_iff_isUnit_submatrix`,
  `canExchangeFrom_iff_isUnit_submatrix`, `isSymmExchangeableSet_iff_isUnit_submatrix`,
  `isSeriallyExchangeable_iff_exists_perm_hasSeqFullRank`: exact submatrix determinant and
  sequential-full-rank characterizations of one-sided, symmetric, and serial block exchanges.

## Source correspondence

In `main.tex`:

- Section 2, lines 345–362 & 399–402: `spaceMatroid`, `orderedBasisSet`, `firstBlockSet`,
  `blockIndex`, `blockBasisSet`, `indX`, `indY`, `indZ`, `indZPrime`.
- Section 3,  & : `indX_mul_left`, `indY_mul_left`,
  `canExchangeInto_iff_isUnit_submatrix`, `canExchangeFrom_iff_isUnit_submatrix`.
- Section 3, lines 528–550: `indZ_eq_one_iff`, `indZPrime_eq_one_imp_indZ_eq_one`,
  `indX_add_indY_le_indZ_add_one`.
- Section 3, : `isSeriallyExchangeable_iff_exists_perm_hasSeqFullRank`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_01085

open Set Function
open Matrix (GeneralLinearGroup)
open scoped Matrix

/-! ### Section 1: Vector-Space Matroid, Ordered Basis Matrices, and Indicators -/

/-- Vector matroid on the full coordinate space `Fin n → 𝔽` over a field `𝔽`. -/
def spaceMatroid (𝔽 : Type*) [Field 𝔽] (n : ℕ) : Matroid (Fin n → 𝔽) :=
  Matroid.vectorMatroid 𝔽 id Set.univ

/-- Explicit unfolding of `spaceMatroid`. -/
theorem spaceMatroid_def (𝔽 : Type*) [Field 𝔽] (n : ℕ) :
    spaceMatroid 𝔽 n = Matroid.vectorMatroid 𝔽 id Set.univ := by rfl

/-- Ground set of `spaceMatroid 𝔽 n`. -/
@[simp, grind =]
theorem spaceMatroid_ground (𝔽 : Type*) [Field 𝔽] (n : ℕ) :
    (spaceMatroid 𝔽 n).E = Set.univ := by
  rw [spaceMatroid_def, Matroid.vectorMatroid_ground]

/-- Finite-rank instance for `spaceMatroid 𝔽 n`. -/
instance instRankFiniteSpaceMatroid (𝔽 : Type*) [Field 𝔽] (n : ℕ) :
    (spaceMatroid 𝔽 n).RankFinite := by
  rw [spaceMatroid_def]; infer_instance

/-- The matroid rank of `spaceMatroid 𝔽 n` equals `n`. -/
@[simp, grind =]
theorem spaceMatroid_rank_eq (𝔽 : Type*) [Field 𝔽] (n : ℕ) :
    (spaceMatroid 𝔽 n).rank = n := by
  rw [spaceMatroid_def, Matroid.vectorMatroid_rank_eq_finrank, image_id, Submodule.span_univ,
    finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

section OrderedBasisModel

variable {𝔽 : Type*} [Field 𝔽] {n k : ℕ}

/-- Independence in `spaceMatroid 𝔽 n` is `𝔽`-linear independence on `Fin n → 𝔽`. -/
@[simp, grind =]
theorem spaceMatroid_indep_iff {I : Set (Fin n → 𝔽)} :
    (spaceMatroid 𝔽 n).Indep I ↔ LinearIndepOn 𝔽 id I := by
  rw [spaceMatroid_def, Matroid.vectorMatroid_indep_iff_linearIndepOn,
    and_iff_right (subset_univ I)]

/-- Characterization of bases of `spaceMatroid 𝔽 n` via linear independence and cardinality `n`. -/
theorem spaceMatroid_isBase_iff {B : Set (Fin n → 𝔽)} :
    (spaceMatroid 𝔽 n).IsBase B ↔ LinearIndepOn 𝔽 id B ∧ B.ncard = n := by
  refine ⟨fun hB ↦ ⟨spaceMatroid_indep_iff.mp hB.indep,
    hB.ncard_eq_rank.trans (spaceMatroid_rank_eq 𝔽 n)⟩, fun ⟨hli, hcard⟩ ↦ ?_⟩
  obtain ⟨B', hB', hBB'⟩ := (spaceMatroid_indep_iff.mpr hli).exists_isBase_superset
  rwa [eq_of_subset_of_ncard_le hBB'
    (by rw [hB'.ncard_eq_rank, spaceMatroid_rank_eq, hcard]) hB'.finite]

/-- A square matrix `M` over a field has linearly independent columns iff `IsUnit M.det`. -/
theorem linearIndependent_col_iff_isUnit_det {M : Matrix (Fin n) (Fin n) 𝔽} :
    LinearIndependent 𝔽 M.col ↔ IsUnit M.det := by
  rw [isUnit_det_iff_rank_eq]
  have hspan : Submodule.span 𝔽 (Set.range M.col) = LinearMap.range M.mulVecLin := by
    rw [Matrix.range_mulVecLin]
  refine ⟨fun hli ↦ by rw [Matrix.rank, ← hspan, finrank_span_eq_card hli, Fintype.card_fin],
    fun hrank ↦ linearIndependent_iff_card_eq_finrank_span.mpr ?_⟩
  rw [Set.finrank, hspan, Fintype.card_fin]; exact hrank.symm

/-- For any `n × n` matrix `M` over `𝔽`, `Set.range M.col` is a base of `spaceMatroid 𝔽 n` iff
`IsUnit M.det`. -/
theorem spaceMatroid_isBase_range_col_iff {M : Matrix (Fin n) (Fin n) 𝔽} :
    (spaceMatroid 𝔽 n).IsBase (Set.range M.col) ↔ IsUnit M.det := by
  rw [spaceMatroid_isBase_iff, ← linearIndependent_col_iff_isUnit_det]
  refine ⟨fun ⟨hli, hcard⟩ ↦ ?_, fun hli ↦ ⟨(linearIndepOn_range_iff hli.injective id).mpr hli,
    (Set.ncard_range_of_injective hli.injective).trans (Nat.card_fin n)⟩⟩
  let f : Fin n → Set.range M.col := Set.rangeFactorization M.col
  let _ : Fintype (Set.range M.col) := Fintype.ofFinite (Set.range M.col)
  have hcard_eq : Fintype.card (Fin n) = Fintype.card (Set.range M.col) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hcard]
  have hsurj : Surjective f := fun ⟨y, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩
  exact hli.comp f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard_eq⟩).1

/-- Column set `Set.range U.1.col` of `U ∈ GL(n, 𝔽)`, representing an ordered basis. -/
def orderedBasisSet (U : GeneralLinearGroup (Fin n) 𝔽) : Set (Fin n → 𝔽) := Set.range U.1.col

/-- Explicit unfolding of `orderedBasisSet`. -/
theorem orderedBasisSet_def (U : GeneralLinearGroup (Fin n) 𝔽) :
    orderedBasisSet U = Set.range U.1.col := by rfl

/-- Columns of any `U ∈ GL(n, 𝔽)` are linearly independent. -/
theorem col_linearIndependent (U : GeneralLinearGroup (Fin n) 𝔽) : LinearIndependent 𝔽 U.1.col :=
  linearIndependent_col_iff_isUnit_det.mpr ((Matrix.isUnit_iff_isUnit_det U.1).mp U.isUnit)

/-- Columns of any `U ∈ GL(n, 𝔽)` are pairwise distinct. -/
theorem col_injective (U : GeneralLinearGroup (Fin n) 𝔽) : Injective U.1.col :=
  (col_linearIndependent U).injective

/-- For every `U ∈ GL(n, 𝔽)`, `orderedBasisSet U` is a base of `spaceMatroid 𝔽 n`. -/
theorem orderedBasisSet_isBase (U : GeneralLinearGroup (Fin n) 𝔽) :
    (spaceMatroid 𝔽 n).IsBase (orderedBasisSet U) :=
  spaceMatroid_isBase_range_col_iff.mpr ((Matrix.isUnit_iff_isUnit_det U.1).mp U.isUnit)

/-- Cardinality of `orderedBasisSet U` equals `n`. -/
@[simp] theorem orderedBasisSet_ncard_eq (U : GeneralLinearGroup (Fin n) 𝔽) :
    (orderedBasisSet U).ncard = n :=
  (Set.ncard_range_of_injective (col_injective U)).trans (Nat.card_fin n)

/-- Subset $\mathcal{U}_1$ consisting of the first `k` columns of `U ∈ GL(n, 𝔽)`. -/
def firstBlockSet (k : ℕ) (hk : k ≤ n) (U : GeneralLinearGroup (Fin n) 𝔽) : Set (Fin n → 𝔽) :=
  Set.range (U.1.col ∘ Fin.castLE hk)

/-- Explicit unfolding of `firstBlockSet`. -/
theorem firstBlockSet_def (k : ℕ) (hk : k ≤ n) (U : GeneralLinearGroup (Fin n) 𝔽) :
    firstBlockSet k hk U = Set.range (U.1.col ∘ Fin.castLE hk) := by rfl

/-- Image characterization `firstBlockSet k hk U = U.1.col '' {j : Fin n | j.val < k}`. -/
theorem firstBlockSet_eq_image (k : ℕ) (hk : k ≤ n) (U : GeneralLinearGroup (Fin n) 𝔽) :
    firstBlockSet k hk U = U.1.col '' {j : Fin n | j.val < k} := by
  ext v; simp only [firstBlockSet_def, mem_range, comp_apply, mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨t, hv⟩ ↦ ⟨Fin.castLE hk t, t.isLt, hv⟩, fun ⟨j, hj, hv⟩ ↦ ⟨⟨j.val, hj⟩, hv⟩⟩

/-- `firstBlockSet k hk U` is a subset of `orderedBasisSet U`. -/
theorem firstBlockSet_subset (k : ℕ) (hk : k ≤ n) (U : GeneralLinearGroup (Fin n) 𝔽) :
    firstBlockSet k hk U ⊆ orderedBasisSet U := by
  rw [firstBlockSet_eq_image, orderedBasisSet_def]; exact image_subset_range _ _

/-- `firstBlockSet k hk U` has cardinality `k`. -/
@[simp] theorem firstBlockSet_ncard_eq (k : ℕ) (hk : k ≤ n) (U : GeneralLinearGroup (Fin n) 𝔽) :
    (firstBlockSet k hk U).ncard = k :=
  (Set.ncard_range_of_injective ((col_injective U).comp (Fin.castLE_injective hk))).trans
    (Nat.card_fin k)

/-- Index embedding `t ↦ r * k + t` parametrizing the `r`-th contiguous `k`-block in `Fin n`. -/
@[expose] def blockIndex (r : Fin (n / k)) : Fin k ↪ Fin n where
  toFun t := ⟨r.val * k + t.val, by
    have hr : (r.val + 1) * k ≤ n :=
      (Nat.mul_le_mul_right k (Nat.succ_le_of_lt r.isLt)).trans (Nat.div_mul_le_self n k)
    have hmul : r.val * k + k = (r.val + 1) * k := by ring
    omega⟩
  inj' t₁ t₂ h := by have hv := congr_arg Fin.val h; ext; dsimp at hv; omega

/-- Underlying `Fin.val` of `blockIndex r t`. -/
@[simp, grind =] theorem val_blockIndex (r : Fin (n / k)) (t : Fin k) :
    (blockIndex r t).val = r.val * k + t.val := by rfl

private lemma blockIndex_eq_iff {r₁ r₂ : Fin (n / k)} {t₁ t₂ : Fin k} :
    blockIndex r₁ t₁ = blockIndex r₂ t₂ ↔ r₁ = r₂ ∧ t₁ = t₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hr, ht⟩ ↦ by subst hr ht; rfl⟩
  have hv : r₁.val * k + t₁.val = r₂.val * k + t₂.val := congr_arg Fin.val h
  have hr_eq : r₁.val = r₂.val := by
    rcases lt_trichotomy r₁.val r₂.val with hlt | heq | hgt
    · have hle : (r₁.val + 1) * k ≤ r₂.val * k := Nat.mul_le_mul_right k hlt
      have hmul : (r₁.val + 1) * k = r₁.val * k + k := by ring
      have ht₁ : t₁.val < k := t₁.isLt; omega
    · exact heq
    · have hle : (r₂.val + 1) * k ≤ r₁.val * k := Nat.mul_le_mul_right k hgt
      have hmul : (r₂.val + 1) * k = r₂.val * k + k := by ring
      have ht₂ : t₂.val < k := t₂.isLt; omega
  have hr_fin : r₁ = r₂ := Fin.ext hr_eq
  subst hr_fin
  exact ⟨rfl, Fin.ext (by omega)⟩

/-- Ranges of `blockIndex r` are pairwise disjoint across distinct block indices `r`. -/
theorem pairwise_disjoint_range_blockIndex :
    Pairwise fun r₁ r₂ : Fin (n / k) ↦
      Disjoint (Set.range (blockIndex r₁)) (Set.range (blockIndex r₂)) := by
  intro r₁ r₂ hne; rw [Set.disjoint_left]
  rintro _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
  exact hne (blockIndex_eq_iff.mp (ht₁.trans ht₂.symm)).1

/-- The `r`-th `k`-element block $\mathcal{V}_r$ of columns of `V ∈ GL(n, 𝔽)`. -/
def blockBasisSet (V : GeneralLinearGroup (Fin n) 𝔽) (r : Fin (n / k)) : Set (Fin n → 𝔽) :=
  Set.range (V.1.col ∘ blockIndex r)

/-- Explicit unfolding of `blockBasisSet`. -/
theorem blockBasisSet_def (V : GeneralLinearGroup (Fin n) 𝔽) (r : Fin (n / k)) :
    blockBasisSet V r = Set.range (V.1.col ∘ blockIndex r) := by rfl

/-- `blockBasisSet V r` equals `V.1.col '' Set.range (blockIndex r)`. -/
theorem blockBasisSet_eq_image (V : GeneralLinearGroup (Fin n) 𝔽) (r : Fin (n / k)) :
    blockBasisSet V r = V.1.col '' Set.range (blockIndex r) := by
  rw [blockBasisSet_def, Set.range_comp]

/-- `blockBasisSet V r` is a subset of `orderedBasisSet V`. -/
theorem blockBasisSet_subset (V : GeneralLinearGroup (Fin n) 𝔽) (r : Fin (n / k)) :
    blockBasisSet V r ⊆ orderedBasisSet V := by
  rw [blockBasisSet_eq_image, orderedBasisSet_def]; exact image_subset_range _ _

/-- `blockBasisSet V r` has cardinality `k`. -/
@[simp] theorem blockBasisSet_ncard_eq (V : GeneralLinearGroup (Fin n) 𝔽) (r : Fin (n / k)) :
    (blockBasisSet V r).ncard = k :=
  (Set.ncard_range_of_injective ((col_injective V).comp (blockIndex r).injective)).trans
    (Nat.card_fin k)

/-- Block subsets `blockBasisSet V r` are pairwise disjoint across distinct `r`. -/
theorem pairwise_disjoint_blockBasisSet (V : GeneralLinearGroup (Fin n) 𝔽) :
    Pairwise fun r₁ r₂ : Fin (n / k) ↦ Disjoint (blockBasisSet V r₁) (blockBasisSet V r₂) := by
  intro r₁ r₂ hne
  rw [blockBasisSet_eq_image, blockBasisSet_eq_image]
  exact Disjoint.image (pairwise_disjoint_range_blockIndex hne)
    ((col_injective V).injOn) (subset_univ _) (subset_univ _)

/-- `{0, 1}`-valued indicator of a proposition `P`. -/
noncomputable def propInd (P : Prop) : ℕ := @ite ℕ P (Classical.propDecidable P) 1 0

/-- `propInd P = 1 ↔ P`. -/
@[simp, grind =] theorem propInd_eq_one_iff {P : Prop} : propInd P = 1 ↔ P := by
  dsimp [propInd]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0 (by decide), fun h' ↦ (h h').elim⟩

/-- `propInd P = 0 ↔ ¬ P`. -/
@[simp, grind =] theorem propInd_eq_zero_iff {P : Prop} : propInd P = 0 ↔ ¬ P := by
  dsimp [propInd]; split_ifs with h
  · exact ⟨fun h1 ↦ absurd h1 (by decide), fun hn ↦ (hn h).elim⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- `propInd P ≤ 1`. -/
theorem propInd_le_one (P : Prop) : propInd P ≤ 1 := by
  dsimp [propInd]; split_ifs <;> omega

/-- Forward block-exchange indicator $X_r \in \{0, 1\}$. -/
noncomputable def indX (hk : k ≤ n) (r : Fin (n / k))
    (p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽) : ℕ :=
  propInd (CanExchangeInto (spaceMatroid 𝔽 n) (orderedBasisSet p.1) (firstBlockSet k hk p.1)
    (orderedBasisSet p.2) (blockBasisSet p.2 r))

/-- Reverse block-exchange indicator $Y_r \in \{0, 1\}$. -/
noncomputable def indY (hk : k ≤ n) (r : Fin (n / k))
    (p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽) : ℕ :=
  propInd (CanExchangeFrom (spaceMatroid 𝔽 n) (orderedBasisSet p.1) (firstBlockSet k hk p.1)
    (orderedBasisSet p.2) (blockBasisSet p.2 r))

/-- Symmetric block-exchange indicator $Z_r \in \{0, 1\}$. -/
noncomputable def indZ (hk : k ≤ n) (r : Fin (n / k))
    (p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽) : ℕ :=
  propInd (IsSymmExchangeableSet (spaceMatroid 𝔽 n) (orderedBasisSet p.1) (firstBlockSet k hk p.1)
    (orderedBasisSet p.2) (blockBasisSet p.2 r))

/-- Serial block-exchange indicator $Z'_r \in \{0, 1\}$. -/
noncomputable def indZPrime (hk : k ≤ n) (r : Fin (n / k))
    (p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽) : ℕ :=
  propInd (IsSeriallyExchangeable (spaceMatroid 𝔽 n) (orderedBasisSet p.1) (firstBlockSet k hk p.1)
    (orderedBasisSet p.2) (blockBasisSet p.2 r))

@[simp, grind =] theorem indX_eq_one_iff {hk : k ≤ n} {r : Fin (n / k)}
    {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽} :
    indX hk r p = 1 ↔ CanExchangeInto (spaceMatroid 𝔽 n) (orderedBasisSet p.1)
      (firstBlockSet k hk p.1) (orderedBasisSet p.2) (blockBasisSet p.2 r) := by
  exact propInd_eq_one_iff

@[simp, grind =] theorem indX_eq_zero_iff {hk : k ≤ n} {r : Fin (n / k)}
    {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽} :
    indX hk r p = 0 ↔ ¬ CanExchangeInto (spaceMatroid 𝔽 n) (orderedBasisSet p.1)
      (firstBlockSet k hk p.1) (orderedBasisSet p.2) (blockBasisSet p.2 r) := by
  exact propInd_eq_zero_iff

@[simp, grind =] theorem indY_eq_one_iff {hk : k ≤ n} {r : Fin (n / k)}
    {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽} :
    indY hk r p = 1 ↔ CanExchangeFrom (spaceMatroid 𝔽 n) (orderedBasisSet p.1)
      (firstBlockSet k hk p.1) (orderedBasisSet p.2) (blockBasisSet p.2 r) := by
  exact propInd_eq_one_iff

@[simp, grind =] theorem indY_eq_zero_iff {hk : k ≤ n} {r : Fin (n / k)}
    {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽} :
    indY hk r p = 0 ↔ ¬ CanExchangeFrom (spaceMatroid 𝔽 n) (orderedBasisSet p.1)
      (firstBlockSet k hk p.1) (orderedBasisSet p.2) (blockBasisSet p.2 r) := by
  exact propInd_eq_zero_iff

theorem indZ_eq_one_iff_symm {hk : k ≤ n} {r : Fin (n / k)}
    {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽} :
    indZ hk r p = 1 ↔ IsSymmExchangeableSet (spaceMatroid 𝔽 n) (orderedBasisSet p.1)
      (firstBlockSet k hk p.1) (orderedBasisSet p.2) (blockBasisSet p.2 r) := by
  exact propInd_eq_one_iff

@[simp, grind =] theorem indZ_eq_zero_iff {hk : k ≤ n} {r : Fin (n / k)}
    {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽} :
    indZ hk r p = 0 ↔ ¬ IsSymmExchangeableSet (spaceMatroid 𝔽 n) (orderedBasisSet p.1)
      (firstBlockSet k hk p.1) (orderedBasisSet p.2) (blockBasisSet p.2 r) := by
  exact propInd_eq_zero_iff

/-- `indZ hk r p = 1` iff both `indX hk r p = 1` and `indY hk r p = 1`. -/
@[simp, grind =] theorem indZ_eq_one_iff {hk : k ≤ n} {r : Fin (n / k)}
    {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽} :
    indZ hk r p = 1 ↔ indX hk r p = 1 ∧ indY hk r p = 1 := by
  rw [indZ_eq_one_iff_symm, indX_eq_one_iff, indY_eq_one_iff,
    isSymmExchangeableSet_iff_into_and_from]

@[simp, grind =] theorem indZPrime_eq_one_iff {hk : k ≤ n} {r : Fin (n / k)}
    {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽} :
    indZPrime hk r p = 1 ↔ IsSeriallyExchangeable (spaceMatroid 𝔽 n) (orderedBasisSet p.1)
      (firstBlockSet k hk p.1) (orderedBasisSet p.2) (blockBasisSet p.2 r) := by
  exact propInd_eq_one_iff

@[simp, grind =] theorem indZPrime_eq_zero_iff {hk : k ≤ n} {r : Fin (n / k)}
    {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽} :
    indZPrime hk r p = 0 ↔ ¬ IsSeriallyExchangeable (spaceMatroid 𝔽 n) (orderedBasisSet p.1)
      (firstBlockSet k hk p.1) (orderedBasisSet p.2) (blockBasisSet p.2 r) := by
  exact propInd_eq_zero_iff

theorem indX_le_one (hk : k ≤ n) (r : Fin (n / k))
    (p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽) : indX hk r p ≤ 1 := by
  exact propInd_le_one _

theorem indY_le_one (hk : k ≤ n) (r : Fin (n / k))
    (p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽) : indY hk r p ≤ 1 := by
  exact propInd_le_one _

theorem indZ_le_one (hk : k ≤ n) (r : Fin (n / k))
    (p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽) : indZ hk r p ≤ 1 := by
  exact propInd_le_one _

theorem indZPrime_le_one (hk : k ≤ n) (r : Fin (n / k))
    (p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽) : indZPrime hk r p ≤ 1 := by
  exact propInd_le_one _

/-- Serial exchangeability at block `r` implies symmetric exchangeability at block `r`. -/
theorem indZPrime_eq_one_imp_indZ_eq_one {hk : k ≤ n} {r : Fin (n / k)}
    {p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽}
    (h : indZPrime hk r p = 1) : indZ hk r p = 1 :=
  indZ_eq_one_iff_symm.mpr (indZPrime_eq_one_iff.mp h).isSymmExchangeableSet

/-- Pointwise dominance `indZPrime hk r p ≤ indZ hk r p`. -/
theorem indZPrime_le_indZ (hk : k ≤ n) (r : Fin (n / k))
    (p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽) :
    indZPrime hk r p ≤ indZ hk r p := by
  have h1 := indZPrime_le_one hk r p
  rcases Nat.eq_zero_or_pos (indZPrime hk r p) with h0 | hpos
  · omega
  · have heq : indZPrime hk r p = 1 := by omega
    rw [heq, indZPrime_eq_one_imp_indZ_eq_one heq]

/-- Pointwise inclusion-exclusion inequality `indX + indY ≤ indZ + 1`. -/
theorem indX_add_indY_le_indZ_add_one (hk : k ≤ n) (r : Fin (n / k))
    (p : GeneralLinearGroup (Fin n) 𝔽 × GeneralLinearGroup (Fin n) 𝔽) :
    indX hk r p + indY hk r p ≤ indZ hk r p + 1 := by
  have hX := indX_le_one hk r p; have hY := indY_le_one hk r p
  by_cases hXY : indX hk r p = 1 ∧ indY hk r p = 1
  · rw [indZ_eq_one_iff.mpr hXY, hXY.1, hXY.2]
  · omega

/-! #### Left-`GL(n, 𝔽)` Basis-Reduction Invariance -/

private noncomputable def glLinearEquiv (G : GeneralLinearGroup (Fin n) 𝔽) :
    (Fin n → 𝔽) ≃ₗ[𝔽] (Fin n → 𝔽) :=
  LinearEquiv.ofLinearMap G.1.mulVecLin (G⁻¹ : GeneralLinearGroup (Fin n) 𝔽).1.mulVecLin
    (by ext v i; simp [← Matrix.mulVecLin_mul]) (by ext v i; simp [← Matrix.mulVecLin_mul])

private lemma isBase_image_linearEquiv_iff (e : (Fin n → 𝔽) ≃ₗ[𝔽] (Fin n → 𝔽))
    {B : Set (Fin n → 𝔽)} :
    (spaceMatroid 𝔽 n).IsBase (e '' B) ↔ (spaceMatroid 𝔽 n).IsBase B := by
  rw [spaceMatroid_isBase_iff, spaceMatroid_isBase_iff, Set.ncard_image_of_injective B e.injective]
  refine and_congr_left fun _ ↦ ?_
  let g : B ≃ (e '' B) := Equiv.Set.image e B e.injective
  change LinearIndependent 𝔽 (fun y : (e '' B) ↦ y.1) ↔ LinearIndependent 𝔽 (fun x : B ↦ x.1)
  rw [← linearIndependent_equiv g]
  exact LinearMap.linearIndependent_iff e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)

private lemma col_mul_eq (G U : GeneralLinearGroup (Fin n) 𝔽) (j : Fin n) :
    (G * U).1.col j = glLinearEquiv G (U.1.col j) := by
  ext i; simp [glLinearEquiv, Matrix.mulVec, dotProduct, Matrix.mul_apply]

private lemma orderedBasisSet_mul_left (G U : GeneralLinearGroup (Fin n) 𝔽) :
    orderedBasisSet (G * U) = glLinearEquiv G '' orderedBasisSet U := by
  ext v; simp only [orderedBasisSet_def, mem_range, mem_image]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨U.1.col j, ⟨j, rfl⟩, (col_mul_eq G U j).symm.trans hj⟩,
    fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨j, (col_mul_eq G U j).trans hj⟩⟩

private lemma firstBlockSet_mul_left (hk : k ≤ n) (G U : GeneralLinearGroup (Fin n) 𝔽) :
    firstBlockSet k hk (G * U) = glLinearEquiv G '' firstBlockSet k hk U := by
  ext v; simp only [firstBlockSet_eq_image, mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨j, hj, hv⟩ ↦ ⟨U.1.col j, ⟨j, hj, rfl⟩, (col_mul_eq G U j).symm.trans hv⟩,
    fun ⟨_, ⟨j, hj, rfl⟩, hv⟩ ↦ ⟨j, hj, (col_mul_eq G U j).trans hv⟩⟩

private lemma blockBasisSet_mul_left (G V : GeneralLinearGroup (Fin n) 𝔽) (r : Fin (n / k)) :
    blockBasisSet (G * V) r = glLinearEquiv G '' blockBasisSet V r := by
  ext v; simp only [blockBasisSet_def, mem_range, mem_image, comp_apply]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨V.1.col (blockIndex r t), ⟨t, rfl⟩,
      (col_mul_eq G V (blockIndex r t)).symm.trans ht⟩,
    fun ⟨_, ⟨t, rfl⟩, ht⟩ ↦ ⟨t, (col_mul_eq G V (blockIndex r t)).trans ht⟩⟩

/-- Any linear automorphism `e` of `Fin n → 𝔽` preserves `CanExchangeInto` in `spaceMatroid 𝔽 n`. -/
theorem canExchangeInto_image_linearEquiv_iff (e : (Fin n → 𝔽) ≃ₗ[𝔽] (Fin n → 𝔽))
    {B₁ X₁ B₂ X₂ : Set (Fin n → 𝔽)} :
    CanExchangeInto (spaceMatroid 𝔽 n) (e '' B₁) (e '' X₁) (e '' B₂) (e '' X₂) ↔
      CanExchangeInto (spaceMatroid 𝔽 n) B₁ X₁ B₂ X₂ := by
  rw [canExchangeInto_def, canExchangeInto_def, ← image_sdiff e.injective, ← image_union,
    isBase_image_linearEquiv_iff, isBase_image_linearEquiv_iff, isBase_image_linearEquiv_iff,
    image_subset_image_iff e.injective, image_subset_image_iff e.injective]

/-- Any linear automorphism `e` of `Fin n → 𝔽` preserves `CanExchangeFrom` in `spaceMatroid 𝔽 n`. -/
theorem canExchangeFrom_image_linearEquiv_iff (e : (Fin n → 𝔽) ≃ₗ[𝔽] (Fin n → 𝔽))
    {B₁ X₁ B₂ X₂ : Set (Fin n → 𝔽)} :
    CanExchangeFrom (spaceMatroid 𝔽 n) (e '' B₁) (e '' X₁) (e '' B₂) (e '' X₂) ↔
      CanExchangeFrom (spaceMatroid 𝔽 n) B₁ X₁ B₂ X₂ := by
  rw [canExchangeFrom_iff_canExchangeInto, canExchangeFrom_iff_canExchangeInto,
    canExchangeInto_image_linearEquiv_iff]

/-- Any linear automorphism `e` of `Fin n → 𝔽` preserves `IsSymmExchangeableSet`. -/
theorem isSymmExchangeableSet_image_linearEquiv_iff (e : (Fin n → 𝔽) ≃ₗ[𝔽] (Fin n → 𝔽))
    {B₁ X₁ B₂ X₂ : Set (Fin n → 𝔽)} :
    IsSymmExchangeableSet (spaceMatroid 𝔽 n) (e '' B₁) (e '' X₁) (e '' B₂) (e '' X₂) ↔
      IsSymmExchangeableSet (spaceMatroid 𝔽 n) B₁ X₁ B₂ X₂ := by
  rw [isSymmExchangeableSet_def, isSymmExchangeableSet_def,
    canExchangeInto_image_linearEquiv_iff, canExchangeInto_image_linearEquiv_iff]

/-- Any linear automorphism `e` of `Fin n → 𝔽` preserves `IsSeriallyExchangeable`. -/
theorem isSeriallyExchangeable_image_linearEquiv_iff (e : (Fin n → 𝔽) ≃ₗ[𝔽] (Fin n → 𝔽))
    {B₁ X₁ B₂ X₂ : Set (Fin n → 𝔽)} :
    IsSeriallyExchangeable (spaceMatroid 𝔽 n) (e '' B₁) (e '' X₁) (e '' B₂) (e '' X₂) ↔
      IsSeriallyExchangeable (spaceMatroid 𝔽 n) B₁ X₁ B₂ X₂ := by
  have imp : ∀ (f : (Fin n → 𝔽) ≃ₗ[𝔽] (Fin n → 𝔽)) {C₁ Y₁ C₂ Y₂ : Set (Fin n → 𝔽)},
      IsSeriallyExchangeable (spaceMatroid 𝔽 n) C₁ Y₁ C₂ Y₂ →
        IsSeriallyExchangeable (spaceMatroid 𝔽 n) (f '' C₁) (f '' Y₁) (f '' C₂) (f '' Y₂) := by
    intro f C₁ Y₁ C₂ Y₂ h
    obtain ⟨m, x₁, x₂, rfl, rfl, hord⟩ := (isSeriallyExchangeable_def _ _ _ _ _).mp h
    obtain ⟨hC₁, hC₂, hsub₁, hsub₂, hstep⟩ :=
      (isSeriallyExchangeableWithOrderings_def _ _ _ _ _ _).mp hord
    let y₁ : Fin m ↪ (Fin n → 𝔽) := x₁.trans f.toEquiv.toEmbedding
    let y₂ : Fin m ↪ (Fin n → 𝔽) := x₂.trans f.toEquiv.toEmbedding
    have hy₁ : Set.range y₁ = f '' Set.range x₁ := Set.range_comp f x₁
    have hy₂ : Set.range y₂ = f '' Set.range x₂ := Set.range_comp f x₂
    refine (isSeriallyExchangeable_def _ _ _ _ _).mpr ⟨m, y₁, y₂, hy₁, hy₂,
      (isSeriallyExchangeableWithOrderings_def _ _ _ _ _ _).mpr
        ⟨(isBase_image_linearEquiv_iff f).mpr hC₁, (isBase_image_linearEquiv_iff f).mpr hC₂,
          hy₁ ▸ image_mono hsub₁, hy₂ ▸ image_mono hsub₂, fun i ↦ ?_⟩⟩
    have hy₁_img : y₁ '' {j | j ≤ i} = f '' (x₁ '' {j | j ≤ i}) := (Set.image_image f x₁ _).symm
    have hy₂_img : y₂ '' {j | j ≤ i} = f '' (x₂ '' {j | j ≤ i}) := (Set.image_image f x₂ _).symm
    rw [hy₁_img, hy₂_img, ← image_sdiff f.injective, ← image_union, ← image_sdiff f.injective,
      ← image_union, isBase_image_linearEquiv_iff, isBase_image_linearEquiv_iff]
    exact hstep i
  exact ⟨fun h ↦ by simpa [image_image] using imp e.symm h, imp e⟩

/-- Left-multiplying both `U` and `V` by `G ∈ GL(n, 𝔽)` leaves `indX` invariant. -/
@[simp] theorem indX_mul_left (hk : k ≤ n) (r : Fin (n / k))
    (G U V : GeneralLinearGroup (Fin n) 𝔽) : indX hk r (G * U, G * V) = indX hk r (U, V) := by
  dsimp [indX, propInd]
  rw [orderedBasisSet_mul_left, firstBlockSet_mul_left, orderedBasisSet_mul_left,
    blockBasisSet_mul_left]
  congr 1; exact propext (canExchangeInto_image_linearEquiv_iff _)

/-- Left-multiplying both `U` and `V` by `G ∈ GL(n, 𝔽)` leaves `indY` invariant. -/
@[simp] theorem indY_mul_left (hk : k ≤ n) (r : Fin (n / k))
    (G U V : GeneralLinearGroup (Fin n) 𝔽) : indY hk r (G * U, G * V) = indY hk r (U, V) := by
  dsimp [indY, propInd]
  rw [orderedBasisSet_mul_left, firstBlockSet_mul_left, orderedBasisSet_mul_left,
    blockBasisSet_mul_left]
  congr 1; exact propext (canExchangeFrom_image_linearEquiv_iff _)

/-- Left-multiplying both `U` and `V` by `G ∈ GL(n, 𝔽)` leaves `indZ` invariant. -/
@[simp] theorem indZ_mul_left (hk : k ≤ n) (r : Fin (n / k))
    (G U V : GeneralLinearGroup (Fin n) 𝔽) : indZ hk r (G * U, G * V) = indZ hk r (U, V) := by
  dsimp [indZ, propInd]
  rw [orderedBasisSet_mul_left, firstBlockSet_mul_left, orderedBasisSet_mul_left,
    blockBasisSet_mul_left]
  congr 1; exact propext (isSymmExchangeableSet_image_linearEquiv_iff _)

/-- Left-multiplying both `U` and `V` by `G ∈ GL(n, 𝔽)` leaves `indZPrime` invariant. -/
@[simp] theorem indZPrime_mul_left (hk : k ≤ n) (r : Fin (n / k))
    (G U V : GeneralLinearGroup (Fin n) 𝔽) :
    indZPrime hk r (G * U, G * V) = indZPrime hk r (U, V) := by
  dsimp [indZPrime, propInd]
  rw [orderedBasisSet_mul_left, firstBlockSet_mul_left, orderedBasisSet_mul_left,
    blockBasisSet_mul_left]
  congr 1; exact propext (isSeriallyExchangeable_image_linearEquiv_iff _)

end OrderedBasisModel

/-! ### Section 2: Submatrix Characterizations of Block and Serial Exchanges -/

section SubmatrixCharacterizations

variable {𝔽 : Type*} [Field 𝔽] {n k m : ℕ}

private noncomputable def replaceCols (M : Matrix (Fin n) (Fin n) 𝔽)
    (c : Fin m ↪ Fin n) (w : Fin m → (Fin n → 𝔽)) : Matrix (Fin n) (Fin n) 𝔽 :=
  Matrix.of fun i j ↦ Function.extend c w M.col j i

private lemma range_replaceCols_col (V : GeneralLinearGroup (Fin n) 𝔽) (c : Fin m ↪ Fin n)
    (w : Fin m → (Fin n → 𝔽)) :
    Set.range (replaceCols V.1 c w).col =
      (orderedBasisSet V \ (V.1.col '' Set.range c)) ∪ Set.range w := by
  have hcol : (replaceCols V.1 c w).col = Function.extend c w V.1.col := rfl
  rw [hcol, orderedBasisSet_def]; ext v
  simp only [mem_range, mem_union, mem_sdiff, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, rfl⟩
    by_cases hj : j ∈ Set.range c
    · obtain ⟨t, rfl⟩ := hj; exact Or.inr ⟨t, (c.injective.extend_apply w V.1.col t).symm⟩
    · rw [Function.extend_apply' _ _ _ hj]
      exact Or.inl ⟨⟨j, rfl⟩, fun ⟨_, ⟨t, rfl⟩, huv⟩ ↦ hj ⟨t, col_injective V huv⟩⟩
  · rintro (⟨⟨j, rfl⟩, hnot⟩ | ⟨t, rfl⟩)
    · exact ⟨j, Function.extend_apply' _ _ _
        fun ⟨t, htc⟩ ↦ hnot ⟨c t, ⟨t, rfl⟩, congr_arg V.1.col htc⟩⟩
    · exact ⟨c t, c.injective.extend_apply w V.1.col t⟩

private lemma mul_replaceCols (G M : Matrix (Fin n) (Fin n) 𝔽) (c : Fin m ↪ Fin n)
    (w : Fin m → (Fin n → 𝔽)) :
    G * replaceCols M c w = replaceCols (G * M) c (fun t ↦ G.mulVec (w t)) := by
  ext i j
  change ∑ r, G i r * Function.extend c w M.col j r =
    Function.extend c (fun t ↦ G.mulVec (w t)) (G * M).col j i
  by_cases hj : j ∈ Set.range c
  · obtain ⟨t, rfl⟩ := hj; rw [c.injective.extend_apply, c.injective.extend_apply]; rfl
  · rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj]; rfl

private lemma det_replaceCols_one (c : Fin m ↪ Fin n) (w : Fin m → (Fin n → 𝔽)) :
    (replaceCols (1 : Matrix (Fin n) (Fin n) 𝔽) c w).det =
      (Matrix.of fun t₁ t₂ : Fin m ↦ w t₂ (c t₁)).det := by
  classical
  let e : Fin m ⊕ ↥(Set.range c)ᶜ ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective c c.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range c))
  let A : Matrix (Fin m) (Fin m) 𝔽 := Matrix.of fun t₁ t₂ ↦ w t₂ (c t₁)
  let C : Matrix ↥(Set.range c)ᶜ (Fin m) 𝔽 := Matrix.of fun i t₂ ↦ w t₂ i.1
  have hsub : (replaceCols (1 : Matrix (Fin n) (Fin n) 𝔽) c w).submatrix e e =
      Matrix.fromBlocks A 0 C 1 := by
    ext x y
    rcases x with t₁ | i <;> rcases y with t₂ | j
    · exact congr_fun (c.injective.extend_apply w _ t₂) (c t₁)
    · change Function.extend c w (1 : Matrix (Fin n) (Fin n) 𝔽).col j.1 (c t₁) = 0
      rw [congr_fun (Function.extend_apply' _ _ _ j.2) (c t₁)]
      exact Matrix.one_apply_ne fun h ↦ j.2 ⟨t₁, h⟩
    · exact congr_fun (c.injective.extend_apply w _ t₂) i.1
    · change Function.extend c w (1 : Matrix (Fin n) (Fin n) 𝔽).col j.1 i.1 = _
      rw [congr_fun (Function.extend_apply' _ _ _ j.2) i.1]
      simp [Matrix.one_apply, Subtype.ext_iff]
  rw [← Matrix.det_submatrix_equiv_self e, hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    mul_one]

/-- Replacing columns `c : Fin m ↪ Fin n` of `V ∈ GL(n, 𝔽)` by columns `d : Fin m → Fin n` of
`U ∈ GL(n, 𝔽)` yields a base of `spaceMatroid 𝔽 n` iff `IsUnit ((V⁻¹ * U).1.submatrix c d).det`. -/
theorem isBase_exchange_cols_iff (U V : GeneralLinearGroup (Fin n) 𝔽) (c : Fin m ↪ Fin n)
    (d : Fin m → Fin n) :
    (spaceMatroid 𝔽 n).IsBase
        ((orderedBasisSet V \ (V.1.col '' Set.range c)) ∪ Set.range (U.1.col ∘ d)) ↔
      IsUnit ((V⁻¹ * U).1.submatrix c d).det := by
  rw [← range_replaceCols_col V c (U.1.col ∘ d), spaceMatroid_isBase_range_col_iff]
  have hVinv : IsUnit (V⁻¹ : GeneralLinearGroup (Fin n) 𝔽).1.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (V⁻¹).isUnit
  rw [← hVinv.mul_left_iff, ← Matrix.det_mul, mul_replaceCols, Units.inv_mul, det_replaceCols_one]
  have hmat : (Matrix.of fun t₁ t₂ : Fin m ↦ (V⁻¹.1.mulVec ((U.1.col ∘ d) t₂)) (c t₁)) =
      (V⁻¹ * U).1.submatrix c d := by
    ext t₁ t₂; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [hmat]

/-- Forward block exchange `indX hk r (U, V) = 1` holds iff the `r`-th `k × k` row block of the
first `k` columns of `V⁻¹ * U` has unit determinant. -/
theorem canExchangeInto_iff_isUnit_submatrix (hk : k ≤ n) (r : Fin (n / k))
    (U V : GeneralLinearGroup (Fin n) 𝔽) :
    indX hk r (U, V) = 1 ↔ IsUnit ((V⁻¹ * U).1.submatrix (blockIndex r) (Fin.castLE hk)).det := by
  rw [indX_eq_one_iff, canExchangeInto_def, and_iff_right (orderedBasisSet_isBase U),
    and_iff_right (orderedBasisSet_isBase V), and_iff_right (firstBlockSet_subset k hk U),
    and_iff_right (blockBasisSet_subset V r), blockBasisSet_eq_image, firstBlockSet_def]
  exact isBase_exchange_cols_iff U V (blockIndex r) (Fin.castLE hk)

/-- Reverse block exchange `indY hk r (U, V) = 1` holds iff the top-`k` row, `r`-th `k`-column
submatrix of `U⁻¹ * V` has unit determinant. -/
theorem canExchangeFrom_iff_isUnit_submatrix (hk : k ≤ n) (r : Fin (n / k))
    (U V : GeneralLinearGroup (Fin n) 𝔽) :
    indY hk r (U, V) = 1 ↔ IsUnit ((U⁻¹ * V).1.submatrix (Fin.castLE hk) (blockIndex r)).det := by
  rw [indY_eq_one_iff, canExchangeFrom_def, and_iff_right (orderedBasisSet_isBase U),
    and_iff_right (orderedBasisSet_isBase V), and_iff_right (firstBlockSet_subset k hk U),
    and_iff_right (blockBasisSet_subset V r)]
  have himg : firstBlockSet k hk U = U.1.col '' Set.range (Fin.castLEEmb hk) := by
    rw [firstBlockSet_def, Set.range_comp]; rfl
  rw [himg, blockBasisSet_def]
  exact isBase_exchange_cols_iff V U (Fin.castLEEmb hk) (blockIndex r)

/-- Symmetric block exchange `indZ hk r (U, V) = 1` holds iff both corresponding `k × k` blocks of
`V⁻¹ * U` and `U⁻¹ * V` have unit determinant. -/
theorem isSymmExchangeableSet_iff_isUnit_submatrix (hk : k ≤ n) (r : Fin (n / k))
    (U V : GeneralLinearGroup (Fin n) 𝔽) :
    indZ hk r (U, V) = 1 ↔
      IsUnit ((V⁻¹ * U).1.submatrix (blockIndex r) (Fin.castLE hk)).det ∧
      IsUnit ((U⁻¹ * V).1.submatrix (Fin.castLE hk) (blockIndex r)).det := by
  rw [indZ_eq_one_iff, canExchangeInto_iff_isUnit_submatrix, canExchangeFrom_iff_isUnit_submatrix]

/-- Two `Fin k ↪ α` embeddings with equal range differ by a unique domain permutation `π`. -/
theorem exists_perm_of_range_eq {α : Type*} {f g : Fin k ↪ α}
    (h : Set.range f = Set.range g) :
    ∃ π : Equiv.Perm (Fin k), g = π.toEmbedding.trans f := by
  let eF : Fin k ≃ Set.range f := Equiv.ofInjective f f.injective
  let eG : Fin k ≃ Set.range g := Equiv.ofInjective g g.injective
  let eSet : Set.range g ≃ Set.range f := Equiv.subtypeEquivRight fun x ↦ by rw [h]
  refine ⟨(eG.trans eSet).trans eF.symm, ?_⟩
  ext i
  change g i = (eF (eF.symm (eSet (eG i)))).1
  rw [Equiv.apply_symm_apply]; rfl

/-- Image of `{j : Fin k | j ≤ i}` under `g : Fin k → α` equals
`Set.range (g ∘ Fin.castLE i.isLt)`. -/
theorem image_le_eq_range_castLE {α : Type*} (g : Fin k → α) (i : Fin k) :
    g '' {j : Fin k | j ≤ i} = Set.range (g ∘ Fin.castLE i.isLt) := by
  ext a; simp only [mem_image, mem_ofPred_eq, mem_range, comp_apply]
  exact ⟨fun ⟨j, hj, ha⟩ ↦ ⟨⟨j.val, Nat.lt_succ_of_le hj⟩, ha⟩,
    fun ⟨t, ha⟩ ↦ ⟨Fin.castLE i.isLt t, Nat.le_of_lt_succ t.isLt, ha⟩⟩

/-- Serial block exchange `indZPrime hk r (U, V) = 1` holds iff there exist permutations
`π, σ : Equiv.Perm (Fin k)` such that both
`((U⁻¹ * V).1.submatrix (Fin.castLE hk) (blockIndex r)).submatrix π σ` and
`((V⁻¹ * U).1.submatrix (blockIndex r) (Fin.castLE hk)).submatrix σ π` have sequential full rank. -/
theorem isSeriallyExchangeable_iff_exists_perm_hasSeqFullRank (hk : k ≤ n) (r : Fin (n / k))
    (U V : GeneralLinearGroup (Fin n) 𝔽) :
    indZPrime hk r (U, V) = 1 ↔
      ∃ π σ : Equiv.Perm (Fin k),
        HasSeqFullRank (((U⁻¹ * V).1.submatrix (Fin.castLE hk) (blockIndex r)).submatrix π σ) ∧
        HasSeqFullRank (((V⁻¹ * U).1.submatrix (blockIndex r) (Fin.castLE hk)).submatrix σ π) := by
  rw [indZPrime_eq_one_iff]
  let f₁ : Fin k ↪ (Fin n → 𝔽) := (Fin.castLEEmb hk).trans ⟨U.1.col, col_injective U⟩
  let f₂ : Fin k ↪ (Fin n → 𝔽) := (blockIndex r).trans ⟨V.1.col, col_injective V⟩
  have hf₁ : Set.range f₁ = firstBlockSet k hk U := firstBlockSet_def k hk U |>.symm
  have hf₂ : Set.range f₂ = blockBasisSet V r := blockBasisSet_def V r |>.symm
  constructor
  · intro h
    obtain ⟨m, x₁, x₂, hx₁, hx₂, hord⟩ := (isSeriallyExchangeable_def _ _ _ _ _).mp h
    have hm : m = k := by
      have hc := congr_arg Set.ncard hx₁
      rw [Set.ncard_range_of_injective x₁.injective, Nat.card_fin, firstBlockSet_ncard_eq] at hc
      exact hc
    subst hm
    obtain ⟨π, rfl⟩ := exists_perm_of_range_eq (hf₁.trans hx₁.symm)
    obtain ⟨σ, rfl⟩ := exists_perm_of_range_eq (hf₂.trans hx₂.symm)
    obtain ⟨_, _, _, _, hstep⟩ := (isSeriallyExchangeableWithOrderings_def _ _ _ _ _ _).mp hord
    refine ⟨π, σ, (hasSeqFullRank_def _).mpr fun i ↦ ?_, (hasSeqFullRank_def _).mpr fun i ↦ ?_⟩
    · have hb₁ := (hstep i).1
      rw [image_le_eq_range_castLE, image_le_eq_range_castLE] at hb₁
      have hc₁ : Set.range (⇑(π.toEmbedding.trans f₁) ∘ Fin.castLE i.isLt) =
          U.1.col '' Set.range ((Fin.castLEEmb i.isLt).trans
            (π.toEmbedding.trans (Fin.castLEEmb hk))) := by
        rw [← Set.range_comp]; rfl
      have hd₁ : Set.range (⇑(σ.toEmbedding.trans f₂) ∘ Fin.castLE i.isLt) =
          Set.range (V.1.col ∘ (blockIndex r ∘ σ ∘ Fin.castLE i.isLt)) := rfl
      rw [hc₁, hd₁] at hb₁
      exact (isBase_exchange_cols_iff V U _ (blockIndex r ∘ σ ∘ Fin.castLE i.isLt)).mp hb₁
    · have hb₂ := (hstep i).2
      rw [image_le_eq_range_castLE, image_le_eq_range_castLE] at hb₂
      have hc₂ : Set.range (⇑(σ.toEmbedding.trans f₂) ∘ Fin.castLE i.isLt) =
          V.1.col '' Set.range ((Fin.castLEEmb i.isLt).trans
            (σ.toEmbedding.trans (blockIndex r))) := by
        rw [← Set.range_comp]; rfl
      have hd₂ : Set.range (⇑(π.toEmbedding.trans f₁) ∘ Fin.castLE i.isLt) =
          Set.range (U.1.col ∘ (Fin.castLE hk ∘ π ∘ Fin.castLE i.isLt)) := rfl
      rw [hc₂, hd₂] at hb₂
      exact (isBase_exchange_cols_iff U V _ (Fin.castLE hk ∘ π ∘ Fin.castLE i.isLt)).mp hb₂
  · rintro ⟨π, σ, hseq₁, hseq₂⟩
    let x₁ : Fin k ↪ (Fin n → 𝔽) := π.toEmbedding.trans f₁
    let x₂ : Fin k ↪ (Fin n → 𝔽) := σ.toEmbedding.trans f₂
    have hx₁ : Set.range x₁ = firstBlockSet k hk U := by
      rw [← hf₁]; ext v; simp only [x₁, mem_range, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding]
      exact ⟨fun ⟨t, h⟩ ↦ ⟨π t, h⟩, fun ⟨t, h⟩ ↦ ⟨π.symm t, by simpa using h⟩⟩
    have hx₂ : Set.range x₂ = blockBasisSet V r := by
      rw [← hf₂]; ext v; simp only [x₂, mem_range, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding]
      exact ⟨fun ⟨t, h⟩ ↦ ⟨σ t, h⟩, fun ⟨t, h⟩ ↦ ⟨σ.symm t, by simpa using h⟩⟩
    refine (isSeriallyExchangeable_def _ _ _ _ _).mpr ⟨k, x₁, x₂, hx₁, hx₂,
      (isSeriallyExchangeableWithOrderings_def _ _ _ _ _ _).mpr
        ⟨orderedBasisSet_isBase U, orderedBasisSet_isBase V,
          hx₁ ▸ firstBlockSet_subset k hk U, hx₂ ▸ blockBasisSet_subset V r, fun i ↦ ⟨?_, ?_⟩⟩⟩
    · rw [image_le_eq_range_castLE, image_le_eq_range_castLE]
      have hc₁ : Set.range (⇑x₁ ∘ Fin.castLE i.isLt) =
          U.1.col '' Set.range ((Fin.castLEEmb i.isLt).trans
            (π.toEmbedding.trans (Fin.castLEEmb hk))) := by
        rw [← Set.range_comp]; rfl
      have hd₁ : Set.range (⇑x₂ ∘ Fin.castLE i.isLt) =
          Set.range (V.1.col ∘ (blockIndex r ∘ σ ∘ Fin.castLE i.isLt)) := rfl
      rw [hc₁, hd₁]
      exact (isBase_exchange_cols_iff V U _ (blockIndex r ∘ σ ∘ Fin.castLE i.isLt)).mpr
        ((hasSeqFullRank_def _).mp hseq₁ i)
    · rw [image_le_eq_range_castLE, image_le_eq_range_castLE]
      have hc₂ : Set.range (⇑x₂ ∘ Fin.castLE i.isLt) =
          V.1.col '' Set.range ((Fin.castLEEmb i.isLt).trans
            (σ.toEmbedding.trans (blockIndex r))) := by
        rw [← Set.range_comp]; rfl
      have hd₂ : Set.range (⇑x₁ ∘ Fin.castLE i.isLt) =
          Set.range (U.1.col ∘ (Fin.castLE hk ∘ π ∘ Fin.castLE i.isLt)) := rfl
      rw [hc₂, hd₂]
      exact (isBase_exchange_cols_iff U V _ (Fin.castLE hk ∘ π ∘ Fin.castLE i.isLt)).mpr
        ((hasSeqFullRank_def _).mp hseq₂ i)

end SubmatrixCharacterizations

end Papers.arxiv_2305_01085
