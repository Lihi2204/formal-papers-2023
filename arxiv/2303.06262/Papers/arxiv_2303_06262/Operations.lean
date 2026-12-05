module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Cervantes, Mike Krebs, "Chromatic
   numbers of Cayley graphs of abelian groups: A matrix method", arXiv:2303.06262,
   https://arxiv.org/abs/2303.06262, DOI: https://doi.org/10.1016/j.laa.2023.07.016. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06262.Isomorphisms
public import PaperLib.Combinatorics.Digraph.ProperColoring
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Block Structure, Zero-Row Deletion, and Graph Homomorphisms for SACGs

This module formalizes Sections 2.2 and 2.3 of Cervantes and Krebs
(*Chromatic numbers of Cayley graphs of abelian groups: A matrix method*, `arXiv:2303.06262`)
under standard Lean axioms:

1. **Block-diagonal matrices and box products** (Section 2.2, `\label{equation-chi-of-box}`,
   `\label{lemma-block-structure}`): the direct-sum matrix `blockDiagHeuberger M₁ M₂`, the
   isomorphism `(M₁ ⊕ M₂)^SACG ≅ M₁^SACG □ M₂^SACG`, and Sabidussi's formula
   `χ((M₁ ⊕ M₂)^SACG) = max χ(M₁^SACG) χ(M₂^SACG)`.
2. **Deleting an all-zero row** (Section 2.2, `\label{lemma-delete-row-all-zeroes}`): for `m ≥ 2`,
   deleting an all-zero row preserves `properChromaticNumber`.
3. **Pullback and Cayley homomorphism criteria** (Section 2.3, `\label{lemma-pullback}`,
   `\label{equation-column-condition}`, `\label{equation-generator-condition}`): chromatic-number
   monotonicity under digraph homomorphisms, Cayley group-homomorphism sufficiency, and the
   exact `ColumnCondition` / `GeneratorCondition` equivalence for SACG homomorphisms.
4. **Standard SACG homomorphisms** (Section 2.3, `\label{lemma-homomorphisms}`, compiled items
   1–6, and row-collapsing remark): isomorphism homomorphisms, column-factor reduction,
   collapsing top rows, appending columns, appending/inserting a zero row, composition, and
   generalized signed row-collapsing and column-sum homomorphisms.

## Main declarations

- `Papers.arxiv_2303_06262.blockDiagHeuberger`,
  `Papers.arxiv_2303_06262.heubergerGraph_blockDiag_iso`,
  `Papers.arxiv_2303_06262.lemma_block_structure`
- `Papers.arxiv_2303_06262.deleteRow`,
  `Papers.arxiv_2303_06262.two_le_properChromaticNumber_heubergerGraph_succ`,
  `Papers.arxiv_2303_06262.lemma_delete_row_all_zeroes`
- `Papers.arxiv_2303_06262.lemma_pullback`,
  `Papers.arxiv_2303_06262.cayleyHom_of_subset`,
  `Papers.arxiv_2303_06262.addCayleyHom_of_subset`,
  `Papers.arxiv_2303_06262.sacgHom_of_addMonoidHom`,
  `Papers.arxiv_2303_06262.heubergerGraphHom_of_addMonoidHom`,
  `Papers.arxiv_2303_06262.heubergerGraphHom_of_subgroup_le`
- `Papers.arxiv_2303_06262.ColumnCondition`,
  `Papers.arxiv_2303_06262.GeneratorCondition`,
  `Papers.arxiv_2303_06262.sacgAddMonoidHomOfColumnCondition`,
  `Papers.arxiv_2303_06262.sacgHomOfConditions`,
  `Papers.arxiv_2303_06262.sacgHomOfLift`,
  `Papers.arxiv_2303_06262.exists_sacg_addMonoidHom_and_digraphHom_iff`
- `Papers.arxiv_2303_06262.scaleCol`,
  `Papers.arxiv_2303_06262.lemma_homomorphisms_reduce_factor`,
  `Papers.arxiv_2303_06262.collapseTopRows`,
  `Papers.arxiv_2303_06262.lemma_homomorphisms_add_rows`,
  `Papers.arxiv_2303_06262.appendCol`,
  `Papers.arxiv_2303_06262.lemma_homomorphisms_append_columns`,
  `Papers.arxiv_2303_06262.lemma_homomorphisms_append_zero_row`,
  `Papers.arxiv_2303_06262.insertZeroRowAt`,
  `Papers.arxiv_2303_06262.heubergerGraph_hom_insertZeroRowAt`,
  `Papers.arxiv_2303_06262.lemma_homomorphisms_composition`
- `Papers.arxiv_2303_06262.signedRowMapMatrix`,
  `Papers.arxiv_2303_06262.heubergerGraph_hom_signedRowMap`,
  `Papers.arxiv_2303_06262.signedRowSumMatrix`,
  `Papers.arxiv_2303_06262.heubergerGraph_hom_signedRowSum`,
  `Papers.arxiv_2303_06262.rowSumMatrix`,
  `Papers.arxiv_2303_06262.heubergerGraph_hom_rowSum`

## Source correspondence

- `main.tex` (arXiv:2303.06262, lines 453–582, ignoring the
  `\begin{comment}...\end{comment}` block at lines 524–552).
-/

public section

namespace Papers.arxiv_2303_06262

open Matrix

section BlockStructureAndDeletion

/-- Block-diagonal direct sum `M₁ ⊕ M₂` of two integer matrices. -/
def blockDiagHeuberger {m₁ m₂ r₁ r₂ : ℕ} (M₁ : Matrix (Fin m₁) (Fin r₁) ℤ)
    (M₂ : Matrix (Fin m₂) (Fin r₂) ℤ) : Matrix (Fin (m₁ + m₂)) (Fin (r₁ + r₂)) ℤ :=
  (Matrix.fromBlocks M₁ 0 0 M₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- Definitional unfolding of `blockDiagHeuberger`. -/
theorem blockDiagHeuberger_def {m₁ m₂ r₁ r₂ : ℕ} (M₁ : Matrix (Fin m₁) (Fin r₁) ℤ)
    (M₂ : Matrix (Fin m₂) (Fin r₂) ℤ) :
    blockDiagHeuberger M₁ M₂ =
      (Matrix.fromBlocks M₁ 0 0 M₂).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  rfl

/-- Top-left block entry evaluation of `blockDiagHeuberger`. -/
@[simp] theorem blockDiagHeuberger_castAdd_castAdd {m₁ m₂ r₁ r₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin r₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin r₂) ℤ)
    (i : Fin m₁) (j : Fin r₁) :
    blockDiagHeuberger M₁ M₂ (Fin.castAdd m₂ i) (Fin.castAdd r₂ j) = M₁ i j := by
  simp [blockDiagHeuberger_def, finSumFinEquiv_symm_apply_castAdd]

/-- Top-right block entry evaluation of `blockDiagHeuberger`. -/
@[simp] theorem blockDiagHeuberger_castAdd_natAdd {m₁ m₂ r₁ r₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin r₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin r₂) ℤ)
    (i : Fin m₁) (j : Fin r₂) :
    blockDiagHeuberger M₁ M₂ (Fin.castAdd m₂ i) (Fin.natAdd r₁ j) = 0 := by
  simp [blockDiagHeuberger_def, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]

/-- Bottom-left block entry evaluation of `blockDiagHeuberger`. -/
@[simp] theorem blockDiagHeuberger_natAdd_castAdd {m₁ m₂ r₁ r₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin r₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin r₂) ℤ)
    (i : Fin m₂) (j : Fin r₁) :
    blockDiagHeuberger M₁ M₂ (Fin.natAdd m₁ i) (Fin.castAdd r₂ j) = 0 := by
  simp [blockDiagHeuberger_def, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd]

/-- Bottom-right block entry evaluation of `blockDiagHeuberger`. -/
@[simp] theorem blockDiagHeuberger_natAdd_natAdd {m₁ m₂ r₁ r₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin r₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin r₂) ℤ)
    (i : Fin m₂) (j : Fin r₂) :
    blockDiagHeuberger M₁ M₂ (Fin.natAdd m₁ i) (Fin.natAdd r₁ j) = M₂ i j := by
  simp [blockDiagHeuberger_def, finSumFinEquiv_symm_apply_natAdd]

private def splitVecEquiv (m₁ m₂ : ℕ) :
    (Fin (m₁ + m₂) → ℤ) ≃+ ((Fin m₁ → ℤ) × (Fin m₂ → ℤ)) where
  toFun v := (fun i ↦ v (Fin.castAdd m₂ i), fun i ↦ v (Fin.natAdd m₁ i))
  invFun p k := Sum.elim p.1 p.2 (finSumFinEquiv.symm k)
  left_inv v := by
    ext k
    have hk : k = finSumFinEquiv (finSumFinEquiv.symm k) :=
      (finSumFinEquiv.apply_symm_apply k).symm
    cases hs : finSumFinEquiv.symm k with
    | inl i =>
      dsimp only
      rw [hs, Sum.elim_inl]
      conv_rhs => rw [hk, hs, finSumFinEquiv_apply_left]
    | inr i =>
      dsimp only
      rw [hs, Sum.elim_inr]
      conv_rhs => rw [hk, hs, finSumFinEquiv_apply_right]
  right_inv p := by
    ext i <;> simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  map_add' _ _ := rfl

private lemma splitVecEquiv_mulVec_blockDiag {m₁ m₂ r₁ r₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin r₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin r₂) ℤ)
    (c : Fin (r₁ + r₂) → ℤ) :
    splitVecEquiv m₁ m₂ (blockDiagHeuberger M₁ M₂ *ᵥ c) =
      (M₁ *ᵥ (splitVecEquiv r₁ r₂ c).1, M₂ *ᵥ (splitVecEquiv r₁ r₂ c).2) := by
  ext i
  · change (∑ j : Fin (r₁ + r₂),
        blockDiagHeuberger M₁ M₂ (Fin.castAdd m₂ i) j * c j) =
      ∑ j : Fin r₁, M₁ i j * c (Fin.castAdd r₂ j)
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  · change (∑ j : Fin (r₁ + r₂),
        blockDiagHeuberger M₁ M₂ (Fin.natAdd m₁ i) j * c j) =
      ∑ j : Fin r₂, M₂ i j * c (Fin.natAdd r₁ j)
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

private lemma mem_heubergerSubgroup_blockDiag_iff {m₁ m₂ r₁ r₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin r₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin r₂) ℤ)
    (v : Fin (m₁ + m₂) → ℤ) :
    v ∈ heubergerSubgroup (blockDiagHeuberger M₁ M₂) ↔
      (splitVecEquiv m₁ m₂ v).1 ∈ heubergerSubgroup M₁ ∧
        (splitVecEquiv m₁ m₂ v).2 ∈ heubergerSubgroup M₂ := by
  simp only [mem_heubergerSubgroup_iff]
  constructor
  · rintro ⟨c, rfl⟩
    rw [splitVecEquiv_mulVec_blockDiag]
    exact ⟨⟨(splitVecEquiv r₁ r₂ c).1, rfl⟩, ⟨(splitVecEquiv r₁ r₂ c).2, rfl⟩⟩
  · rintro ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    refine ⟨(splitVecEquiv r₁ r₂).symm (c₁, c₂), (splitVecEquiv m₁ m₂).injective ?_⟩
    rw [splitVecEquiv_mulVec_blockDiag, (splitVecEquiv r₁ r₂).apply_symm_apply]
    exact Prod.ext hc₁ hc₂

private def sacgBlockDiagEquiv {m₁ m₂ r₁ r₂ : ℕ} (M₁ : Matrix (Fin m₁) (Fin r₁) ℤ)
    (M₂ : Matrix (Fin m₂) (Fin r₂) ℤ) :
    sacgGroup (blockDiagHeuberger M₁ M₂) ≃+ sacgGroup M₁ × sacgGroup M₂ :=
  let Φ : (Fin (m₁ + m₂) → ℤ) →+ sacgGroup M₁ × sacgGroup M₂ :=
    (AddMonoidHom.prod
      ((QuotientAddGroup.mk' (heubergerSubgroup M₁)).comp
        (AddMonoidHom.fst (Fin m₁ → ℤ) (Fin m₂ → ℤ)))
      ((QuotientAddGroup.mk' (heubergerSubgroup M₂)).comp
        (AddMonoidHom.snd (Fin m₁ → ℤ) (Fin m₂ → ℤ)))).comp
      (splitVecEquiv m₁ m₂).toAddMonoidHom
  let hΦ : heubergerSubgroup (blockDiagHeuberger M₁ M₂) ≤ Φ.ker := fun v hv ↦ by
    have hmem := (mem_heubergerSubgroup_blockDiag_iff M₁ M₂ v).mp hv
    rw [AddMonoidHom.mem_ker]
    ext
    · change (QuotientAddGroup.mk (splitVecEquiv m₁ m₂ v).1 : sacgGroup M₁) = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr hmem.1
    · change (QuotientAddGroup.mk (splitVecEquiv m₁ m₂ v).2 : sacgGroup M₂) = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr hmem.2
  let fwd : sacgGroup (blockDiagHeuberger M₁ M₂) →+ sacgGroup M₁ × sacgGroup M₂ :=
    QuotientAddGroup.lift (heubergerSubgroup (blockDiagHeuberger M₁ M₂)) Φ hΦ
  let ψ₁ : (Fin m₁ → ℤ) →+ sacgGroup (blockDiagHeuberger M₁ M₂) :=
    (QuotientAddGroup.mk' (heubergerSubgroup (blockDiagHeuberger M₁ M₂))).comp
      ((splitVecEquiv m₁ m₂).symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _))
  let liftLeft : sacgGroup M₁ →+ sacgGroup (blockDiagHeuberger M₁ M₂) :=
    QuotientAddGroup.lift (heubergerSubgroup M₁) ψ₁ fun v₁ hv₁ ↦ by
      rw [AddMonoidHom.mem_ker]
      change (QuotientAddGroup.mk ((splitVecEquiv m₁ m₂).symm (v₁, 0)) :
        sacgGroup (blockDiagHeuberger M₁ M₂)) = 0
      rw [QuotientAddGroup.eq_zero_iff, mem_heubergerSubgroup_blockDiag_iff,
        (splitVecEquiv m₁ m₂).apply_symm_apply]
      exact ⟨hv₁, zero_mem _⟩
  let ψ₂ : (Fin m₂ → ℤ) →+ sacgGroup (blockDiagHeuberger M₁ M₂) :=
    (QuotientAddGroup.mk' (heubergerSubgroup (blockDiagHeuberger M₁ M₂))).comp
      ((splitVecEquiv m₁ m₂).symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _))
  let liftRight : sacgGroup M₂ →+ sacgGroup (blockDiagHeuberger M₁ M₂) :=
    QuotientAddGroup.lift (heubergerSubgroup M₂) ψ₂ fun v₂ hv₂ ↦ by
      rw [AddMonoidHom.mem_ker]
      change (QuotientAddGroup.mk ((splitVecEquiv m₁ m₂).symm (0, v₂)) :
        sacgGroup (blockDiagHeuberger M₁ M₂)) = 0
      rw [QuotientAddGroup.eq_zero_iff, mem_heubergerSubgroup_blockDiag_iff,
        (splitVecEquiv m₁ m₂).apply_symm_apply]
      exact ⟨zero_mem _, hv₂⟩
  let bwd : sacgGroup M₁ × sacgGroup M₂ →+ sacgGroup (blockDiagHeuberger M₁ M₂) :=
    liftLeft.coprod liftRight
  { toFun := fwd
    invFun := bwd
    left_inv x := QuotientAddGroup.induction_on x fun v ↦ by
      have hfwd : fwd (QuotientAddGroup.mk v) =
          (QuotientAddGroup.mk (splitVecEquiv m₁ m₂ v).1,
            QuotientAddGroup.mk (splitVecEquiv m₁ m₂ v).2) :=
        QuotientAddGroup.lift_mk (heubergerSubgroup (blockDiagHeuberger M₁ M₂)) hΦ v
      rw [hfwd]
      change liftLeft (QuotientAddGroup.mk (splitVecEquiv m₁ m₂ v).1) +
        liftRight (QuotientAddGroup.mk (splitVecEquiv m₁ m₂ v).2) = QuotientAddGroup.mk v
      rw [QuotientAddGroup.lift_mk (heubergerSubgroup M₁) _ _,
        QuotientAddGroup.lift_mk (heubergerSubgroup M₂) _ _]
      change (QuotientAddGroup.mk
          ((splitVecEquiv m₁ m₂).symm ((splitVecEquiv m₁ m₂ v).1, 0)) :
          sacgGroup (blockDiagHeuberger M₁ M₂)) +
        QuotientAddGroup.mk
          ((splitVecEquiv m₁ m₂).symm (0, (splitVecEquiv m₁ m₂ v).2)) =
        QuotientAddGroup.mk v
      rw [← QuotientAddGroup.mk_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add,
        (splitVecEquiv m₁ m₂).symm_apply_apply]
    right_inv p := by
      rcases p with ⟨x₁, x₂⟩
      refine QuotientAddGroup.induction_on x₁ fun v₁ ↦ ?_
      refine QuotientAddGroup.induction_on x₂ fun v₂ ↦ ?_
      change fwd (liftLeft (QuotientAddGroup.mk v₁) + liftRight (QuotientAddGroup.mk v₂)) =
        (QuotientAddGroup.mk v₁, QuotientAddGroup.mk v₂)
      rw [QuotientAddGroup.lift_mk (heubergerSubgroup M₁) _ v₁,
        QuotientAddGroup.lift_mk (heubergerSubgroup M₂) _ v₂]
      change fwd (QuotientAddGroup.mk ((splitVecEquiv m₁ m₂).symm (v₁, 0)) +
        QuotientAddGroup.mk ((splitVecEquiv m₁ m₂).symm (0, v₂))) =
        (QuotientAddGroup.mk v₁, QuotientAddGroup.mk v₂)
      rw [← QuotientAddGroup.mk_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
      have hfwd := QuotientAddGroup.lift_mk (heubergerSubgroup (blockDiagHeuberger M₁ M₂)) hΦ
        ((splitVecEquiv m₁ m₂).symm (v₁, v₂))
      change fwd (QuotientAddGroup.mk ((splitVecEquiv m₁ m₂).symm (v₁, v₂))) =
        (QuotientAddGroup.mk
            (splitVecEquiv m₁ m₂ ((splitVecEquiv m₁ m₂).symm (v₁, v₂))).1,
          QuotientAddGroup.mk
            (splitVecEquiv m₁ m₂ ((splitVecEquiv m₁ m₂).symm (v₁, v₂))).2)
        at hfwd
      rw [hfwd, (splitVecEquiv m₁ m₂).apply_symm_apply]
    map_add' := fwd.map_add }

private lemma sacgBlockDiagEquiv_apply_mk {m₁ m₂ r₁ r₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin r₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin r₂) ℤ)
    (v : Fin (m₁ + m₂) → ℤ) :
    sacgBlockDiagEquiv M₁ M₂ (QuotientAddGroup.mk v) =
      (QuotientAddGroup.mk (splitVecEquiv m₁ m₂ v).1,
        QuotientAddGroup.mk (splitVecEquiv m₁ m₂ v).2) := by rfl

private lemma splitVecEquiv_single_castAdd {m₁ m₂ : ℕ} (i : Fin m₁) :
    splitVecEquiv m₁ m₂ (Pi.single (Fin.castAdd m₂ i) (1 : ℤ)) =
      (Pi.single i (1 : ℤ), 0) := by
  ext k
  · by_cases hk : k = i
    · subst hk; simp [splitVecEquiv, Pi.single_apply]
    · simp [splitVecEquiv, Pi.single_apply, hk]
  · simp [splitVecEquiv, Pi.single_apply, Fin.ext_iff]
    omega

private lemma splitVecEquiv_single_natAdd {m₁ m₂ : ℕ} (i : Fin m₂) :
    splitVecEquiv m₁ m₂ (Pi.single (Fin.natAdd m₁ i) (1 : ℤ)) =
      (0, Pi.single i (1 : ℤ)) := by
  ext k
  · have hne : Fin.castAdd m₂ k ≠ Fin.natAdd m₁ i := by
      simp [Fin.ext_iff]
      omega
    simp [splitVecEquiv, Pi.single_apply, hne]
  · by_cases hk : k = i
    · subst hk; simp [splitVecEquiv, Pi.single_apply]
    · simp [splitVecEquiv, Pi.single_apply, hk]

/-- Canonical graph isomorphism `(M₁ ⊕ M₂)^SACG ≅ M₁^SACG □ M₂^SACG`
(`\label{lemma-block-structure}`). -/
def heubergerGraph_blockDiag_iso {m₁ m₂ r₁ r₂ : ℕ} (M₁ : Matrix (Fin m₁) (Fin r₁) ℤ)
    (M₂ : Matrix (Fin m₂) (Fin r₂) ℤ) :
    (heubergerGraph (blockDiagHeuberger M₁ M₂)).Iso
      ((heubergerGraph M₁).boxProd (heubergerGraph M₂)) where
  toEquiv := (sacgBlockDiagEquiv M₁ M₂).toEquiv
  map_rel_iff' {x y} := by
    let e := sacgBlockDiagEquiv M₁ M₂
    change ((heubergerGraph M₁).boxProd (heubergerGraph M₂)).Adj (e x) (e y) ↔
      (heubergerGraph (blockDiagHeuberger M₁ M₂)).Adj x y
    rw [Digraph.boxProd_adj, heubergerGraph_adj, heubergerGraph_adj, heubergerGraph_adj,
      mem_sacgGenSet_iff, mem_sacgGenSet_iff, mem_sacgGenSet_iff]
    have hdiff : e (-x + y) = (-(e x).1 + (e y).1, -(e x).2 + (e y).2) := by
      rw [map_add, map_neg]
      rfl
    constructor
    · rintro (⟨⟨k, hk⟩, h2⟩ | ⟨h1, ⟨k, hk⟩⟩)
      · refine ⟨Fin.castAdd m₂ k, ?_⟩
        have hmk : e (QuotientAddGroup.mk (Pi.single (Fin.castAdd m₂ k) (1 : ℤ))) =
            (QuotientAddGroup.mk (Pi.single k (1 : ℤ)), 0) := by
          rw [sacgBlockDiagEquiv_apply_mk, splitVecEquiv_single_castAdd]
          rfl
        have hpair : e (-x + y) = (-(e x).1 + (e y).1, 0) := by
          rw [hdiff, h2, neg_add_cancel]
        rcases hk with hk | hk
        · left; apply e.injective; rw [hpair, hk, hmk]
        · right; apply e.injective; rw [hpair, hk, map_neg, hmk, Prod.neg_mk, neg_zero]
      · refine ⟨Fin.natAdd m₁ k, ?_⟩
        have hmk : e (QuotientAddGroup.mk (Pi.single (Fin.natAdd m₁ k) (1 : ℤ))) =
            (0, QuotientAddGroup.mk (Pi.single k (1 : ℤ))) := by
          rw [sacgBlockDiagEquiv_apply_mk, splitVecEquiv_single_natAdd]
          rfl
        have hpair : e (-x + y) = (0, -(e x).2 + (e y).2) := by
          rw [hdiff, h1, neg_add_cancel]
        rcases hk with hk | hk
        · left; apply e.injective; rw [hpair, hk, hmk]
        · right; apply e.injective; rw [hpair, hk, map_neg, hmk, Prod.neg_mk, neg_zero]
    · rintro ⟨k, hk⟩
      cases hks : finSumFinEquiv.symm k with
      | inl i =>
        have hki : k = Fin.castAdd m₂ i := by
          have := congrArg finSumFinEquiv hks
          simpa [finSumFinEquiv_apply_left] using this
        subst hki
        have hmk : e (QuotientAddGroup.mk (Pi.single (Fin.castAdd m₂ i) (1 : ℤ))) =
            (QuotientAddGroup.mk (Pi.single i (1 : ℤ)), 0) := by
          rw [sacgBlockDiagEquiv_apply_mk, splitVecEquiv_single_castAdd]
          rfl
        rcases hk with hk | hk
        · have hpair := congrArg e hk
          rw [hdiff, hmk, Prod.ext_iff] at hpair
          exact Or.inl ⟨⟨i, Or.inl hpair.1⟩, neg_add_eq_zero.mp hpair.2⟩
        · have hpair := congrArg e hk
          rw [hdiff, map_neg, hmk, Prod.neg_mk, neg_zero, Prod.ext_iff] at hpair
          exact Or.inl ⟨⟨i, Or.inr hpair.1⟩, neg_add_eq_zero.mp hpair.2⟩
      | inr i =>
        have hki : k = Fin.natAdd m₁ i := by
          have := congrArg finSumFinEquiv hks
          simpa [finSumFinEquiv_apply_right] using this
        subst hki
        have hmk : e (QuotientAddGroup.mk (Pi.single (Fin.natAdd m₁ i) (1 : ℤ))) =
            (0, QuotientAddGroup.mk (Pi.single i (1 : ℤ))) := by
          rw [sacgBlockDiagEquiv_apply_mk, splitVecEquiv_single_natAdd]
          rfl
        rcases hk with hk | hk
        · have hpair := congrArg e hk
          rw [hdiff, hmk, Prod.ext_iff] at hpair
          exact Or.inr ⟨neg_add_eq_zero.mp hpair.1, ⟨i, Or.inl hpair.2⟩⟩
        · have hpair := congrArg e hk
          rw [hdiff, map_neg, hmk, Prod.neg_mk, neg_zero, Prod.ext_iff] at hpair
          exact Or.inr ⟨neg_add_eq_zero.mp hpair.1, ⟨i, Or.inr hpair.2⟩⟩

/-- Evaluation of `heubergerGraph_blockDiag_iso` on a coset `QuotientAddGroup.mk v`. -/
@[simp] theorem heubergerGraph_blockDiag_iso_apply_mk {m₁ m₂ r₁ r₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin r₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin r₂) ℤ)
    (v : Fin (m₁ + m₂) → ℤ) :
    heubergerGraph_blockDiag_iso M₁ M₂ (QuotientAddGroup.mk v) =
      (QuotientAddGroup.mk (fun i ↦ v (Fin.castAdd m₂ i)),
        QuotientAddGroup.mk (fun i ↦ v (Fin.natAdd m₁ i))) := by
  dsimp only [heubergerGraph_blockDiag_iso]
  exact sacgBlockDiagEquiv_apply_mk M₁ M₂ v

/-- **Block-structure lemma** (`\label{lemma-block-structure}`): the proper chromatic number of
`(M₁ ⊕ M₂)^SACG` equals `max χ(M₁^SACG) χ(M₂^SACG)`. -/
theorem lemma_block_structure {m₁ m₂ r₁ r₂ : ℕ} (M₁ : Matrix (Fin m₁) (Fin r₁) ℤ)
    (M₂ : Matrix (Fin m₂) (Fin r₂) ℤ) :
    (heubergerGraph (blockDiagHeuberger M₁ M₂)).properChromaticNumber =
      max (heubergerGraph M₁).properChromaticNumber
        (heubergerGraph M₂).properChromaticNumber := by
  rw [Digraph.Iso.properChromaticNumber_eq (heubergerGraph_blockDiag_iso M₁ M₂)]
  exact Digraph.properChromaticNumber_boxProd (heubergerGraph M₁) (heubergerGraph M₂)

/-- Delete row `k` from an `(m + 1) × r` integer matrix. -/
def deleteRow {m r : ℕ} (M : Matrix (Fin (m + 1)) (Fin r) ℤ) (k : Fin (m + 1)) :
    Matrix (Fin m) (Fin r) ℤ :=
  M.submatrix k.succAbove id

/-- Definitional unfolding of `deleteRow`. -/
theorem deleteRow_def {m r : ℕ} (M : Matrix (Fin (m + 1)) (Fin r) ℤ) (k : Fin (m + 1)) :
    deleteRow M k = M.submatrix k.succAbove id := by rfl

/-- Entrywise evaluation of `deleteRow`. -/
@[simp] theorem deleteRow_apply {m r : ℕ} (M : Matrix (Fin (m + 1)) (Fin r) ℤ)
    (k : Fin (m + 1)) (i : Fin m) (j : Fin r) :
    deleteRow M k i j = M (k.succAbove i) j := by rfl

/-- Every SACG with at least one row (`m + 1 ≥ 1`) has proper chromatic number at least `2`. -/
theorem two_le_properChromaticNumber_heubergerGraph_succ {m r : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin r) ℤ) :
    2 ≤ (heubergerGraph M).properChromaticNumber :=
  Digraph.two_le_properChromaticNumber_of_adj
    (u := (0 : sacgGroup M)) (v := QuotientAddGroup.mk (Pi.single 0 (1 : ℤ)))
    (by
      rw [heubergerGraph_adj, neg_zero, zero_add, mem_sacgGenSet_iff]
      exact ⟨0, Or.inl rfl⟩)

private def moveRowToLastPerm {n : ℕ} (k : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases k k.succAbove
  invFun := k.succAboveCases (Fin.last n) Fin.castSucc
  left_inv x := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · simp
    · simp
  right_inv y := by
    refine k.succAboveCases ?_ (fun i ↦ ?_) y
    · simp
    · simp

private lemma moveRowToLastPerm_last {n : ℕ} (k : Fin (n + 1)) :
    moveRowToLastPerm k (Fin.last n) = k := by
  simp [moveRowToLastPerm]

private lemma moveRowToLastPerm_castSucc {n : ℕ} (k : Fin (n + 1)) (i : Fin n) :
    moveRowToLastPerm k i.castSucc = k.succAbove i := by
  simp [moveRowToLastPerm]

private lemma appendZeroCol_moveRowToLast_eq_blockDiag {m r : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin r) ℤ) (k : Fin (m + 2)) (hk : ∀ j : Fin r, M k j = 0) :
    appendZeroCol (M.submatrix (moveRowToLastPerm k) id) =
      blockDiagHeuberger (deleteRow M k) (cycleMatrix 0) := by
  ext a b
  refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
  · change appendZeroCol (M.submatrix (moveRowToLastPerm k) id) (Fin.last (m + 1)) (Fin.last r) =
      blockDiagHeuberger (deleteRow M k) (cycleMatrix 0) (Fin.natAdd (m + 1) 0) (Fin.natAdd r 0)
    simp
  · change appendZeroCol (M.submatrix (moveRowToLastPerm k) id) (Fin.last (m + 1)) j.castSucc =
      blockDiagHeuberger (deleteRow M k) (cycleMatrix 0) (Fin.natAdd (m + 1) 0) (Fin.castAdd 1 j)
    simp [moveRowToLastPerm_last, hk j]
  · change appendZeroCol (M.submatrix (moveRowToLastPerm k) id) i.castSucc (Fin.last r) =
      blockDiagHeuberger (deleteRow M k) (cycleMatrix 0) (Fin.castAdd 1 i) (Fin.natAdd r 0)
    simp
  · change appendZeroCol (M.submatrix (moveRowToLastPerm k) id) i.castSucc j.castSucc =
      blockDiagHeuberger (deleteRow M k) (cycleMatrix 0) (Fin.castAdd 1 i) (Fin.castAdd 1 j)
    simp [moveRowToLastPerm_castSucc]

/-- **Deleting an all-zero row** (`\label{lemma-delete-row-all-zeroes}`): for `m + 2 ≥ 2`,
deleting an all-zero row `k` from `M` preserves the proper chromatic number. -/
theorem lemma_delete_row_all_zeroes {m r : ℕ} (M : Matrix (Fin (m + 2)) (Fin r) ℤ)
    (k : Fin (m + 2)) (hk : ∀ j : Fin r, M k j = 0) :
    (heubergerGraph M).properChromaticNumber =
      (heubergerGraph (deleteRow M k)).properChromaticNumber := by
  let M' := M.submatrix (moveRowToLastPerm k) id
  have hperm : (heubergerGraph M).properChromaticNumber =
      (heubergerGraph M').properChromaticNumber :=
    Digraph.Iso.properChromaticNumber_eq
      (heubergerGraph_iso_permuteRows M (moveRowToLastPerm k))
  have happend : (heubergerGraph M').properChromaticNumber =
      (heubergerGraph (appendZeroCol M')).properChromaticNumber :=
    Digraph.Iso.properChromaticNumber_eq (heubergerGraph_iso_appendZeroCol M')
  rw [hperm, happend, appendZeroCol_moveRowToLast_eq_blockDiag M k hk, lemma_block_structure,
    example_cycle_zero_iso.2]
  exact max_eq_left (two_le_properChromaticNumber_heubergerGraph_succ (deleteRow M k))

end BlockStructureAndDeletion

section PullbackAndCriteria

/-- **Pullback lemma** (`\label{lemma-pullback}`): if `f : D.Hom E` is a digraph homomorphism,
then `D.properChromaticNumber ≤ E.properChromaticNumber`. -/
theorem lemma_pullback {V W : Type*} {D : Digraph V} {E : Digraph W} (f : D.Hom E) :
    D.properChromaticNumber ≤ E.properChromaticNumber :=
  Digraph.properChromaticNumber_le_of_hom f

/-- A multiplicative group homomorphism `ψ : G₁ →* G₂` satisfying `ψ '' S₁ ⊆ S₂` induces a
digraph homomorphism between Cayley digraphs (`main.tex:489`). -/
def cayleyHom_of_subset {G₁ G₂ : Type*} [Group G₁] [Group G₂] {S₁ : Set G₁} {S₂ : Set G₂}
    (ψ : G₁ →* G₂) (hψ : ψ '' S₁ ⊆ S₂) :
    (Digraph.cayley G₁ S₁).Hom (Digraph.cayley G₂ S₂) :=
  Digraph.cayleyHom ψ hψ

/-- Evaluation of `cayleyHom_of_subset`. -/
@[simp] theorem cayleyHom_of_subset_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂] {S₁ : Set G₁}
    {S₂ : Set G₂} (ψ : G₁ →* G₂) (hψ : ψ '' S₁ ⊆ S₂) (x : G₁) :
    cayleyHom_of_subset ψ hψ x = ψ x := by
  dsimp only [cayleyHom_of_subset]
  exact Digraph.cayleyHom_apply ψ hψ x

/-- An additive group homomorphism `ψ : G₁ →+ G₂` satisfying `ψ '' S₁ ⊆ S₂` induces a digraph
homomorphism between additive Cayley digraphs (`main.tex:489`). -/
def addCayleyHom_of_subset {G₁ G₂ : Type*} [AddGroup G₁] [AddGroup G₂] {S₁ : Set G₁}
    {S₂ : Set G₂} (ψ : G₁ →+ G₂) (hψ : ψ '' S₁ ⊆ S₂) :
    (Digraph.addCayley G₁ S₁).Hom (Digraph.addCayley G₂ S₂) :=
  Digraph.addCayleyHom ψ hψ

/-- Evaluation of `addCayleyHom_of_subset`. -/
@[simp] theorem addCayleyHom_of_subset_apply {G₁ G₂ : Type*} [AddGroup G₁] [AddGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} (ψ : G₁ →+ G₂) (hψ : ψ '' S₁ ⊆ S₂) (x : G₁) :
    addCayleyHom_of_subset ψ hψ x = ψ x := by
  dsimp only [addCayleyHom_of_subset]
  exact Digraph.addCayleyHom_apply ψ hψ x

/-- An additive group homomorphism between SACG quotient groups mapping `sacgGenSet H` into
`sacgGenSet H'` defines a digraph homomorphism `(sacg H).Hom (sacg H')`. -/
def sacgHom_of_addMonoidHom {m l : ℕ} {H : AddSubgroup (Fin m → ℤ)}
    {H' : AddSubgroup (Fin l → ℤ)} (ψ : ((Fin m → ℤ) ⧸ H) →+ ((Fin l → ℤ) ⧸ H'))
    (hψ : ψ '' sacgGenSet H ⊆ sacgGenSet H') :
    (sacg H).Hom (sacg H') where
  toFun := ψ
  map_rel' {x y} hxy := by
    rw [sacg_adj] at hxy ⊢
    rw [← map_neg, ← map_add]
    exact hψ ⟨-x + y, hxy, rfl⟩

/-- Evaluation of `sacgHom_of_addMonoidHom`. -/
@[simp] theorem sacgHom_of_addMonoidHom_apply {m l : ℕ} {H : AddSubgroup (Fin m → ℤ)}
    {H' : AddSubgroup (Fin l → ℤ)} (ψ : ((Fin m → ℤ) ⧸ H) →+ ((Fin l → ℤ) ⧸ H'))
    (hψ : ψ '' sacgGenSet H ⊆ sacgGenSet H') (x : (Fin m → ℤ) ⧸ H) :
    sacgHom_of_addMonoidHom ψ hψ x = ψ x := by rfl

/-- An additive group homomorphism `ψ : sacgGroup M →+ sacgGroup N` sending `sacgGenSet` of `M`
into `sacgGenSet` of `N` defines a digraph homomorphism `(heubergerGraph M).Hom
(heubergerGraph N)`. -/
def heubergerGraphHom_of_addMonoidHom {m r l r' : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    {N : Matrix (Fin l) (Fin r') ℤ} (ψ : sacgGroup M →+ sacgGroup N)
    (hψ : ψ '' sacgGenSet (heubergerSubgroup M) ⊆ sacgGenSet (heubergerSubgroup N)) :
    (heubergerGraph M).Hom (heubergerGraph N) where
  toFun := ψ
  map_rel' {x y} hxy := by
    rw [heubergerGraph_adj] at hxy ⊢
    rw [← map_neg, ← map_add]
    exact hψ ⟨-x + y, hxy, rfl⟩

/-- Evaluation of `heubergerGraphHom_of_addMonoidHom`. -/
@[simp] theorem heubergerGraphHom_of_addMonoidHom_apply {m r l r' : ℕ}
    {M : Matrix (Fin m) (Fin r) ℤ} {N : Matrix (Fin l) (Fin r') ℤ}
    (ψ : sacgGroup M →+ sacgGroup N)
    (hψ : ψ '' sacgGenSet (heubergerSubgroup M) ⊆ sacgGenSet (heubergerSubgroup N))
    (x : sacgGroup M) :
    heubergerGraphHom_of_addMonoidHom ψ hψ x = ψ x := by rfl

/-- Inclusion `heubergerSubgroup M ≤ heubergerSubgroup N` induces a canonical digraph homomorphism
`(heubergerGraph M).Hom (heubergerGraph N)` mapping `mk v ↦ mk v`. -/
def heubergerGraphHom_of_subgroup_le {m r r' : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    {N : Matrix (Fin m) (Fin r') ℤ} (hle : heubergerSubgroup M ≤ heubergerSubgroup N) :
    (heubergerGraph M).Hom (heubergerGraph N) :=
  heubergerGraphHom_of_addMonoidHom
    (QuotientAddGroup.map (heubergerSubgroup M) (heubergerSubgroup N) (AddMonoidHom.id _)
      (hle.trans (AddSubgroup.comap_id (heubergerSubgroup N)).ge))
    (Set.subset_def.mpr (by
      rintro _ ⟨q, hq, rfl⟩
      rw [mem_sacgGenSet_iff] at hq ⊢
      rcases hq with ⟨k, rfl | rfl⟩
      · exact ⟨k, Or.inl rfl⟩
      · exact ⟨k, Or.inr rfl⟩))

/-- Evaluation of `heubergerGraphHom_of_subgroup_le` on a coset `QuotientAddGroup.mk v`. -/
@[simp] theorem heubergerGraphHom_of_subgroup_le_apply_mk {m r r' : ℕ}
    {M : Matrix (Fin m) (Fin r) ℤ} {N : Matrix (Fin m) (Fin r') ℤ}
    (hle : heubergerSubgroup M ≤ heubergerSubgroup N) (v : Fin m → ℤ) :
    heubergerGraphHom_of_subgroup_le hle (QuotientAddGroup.mk v) = QuotientAddGroup.mk v := by
  dsimp only [heubergerGraphHom_of_subgroup_le]
  rw [heubergerGraphHom_of_addMonoidHom_apply]
  exact QuotientAddGroup.map_mk _ _ _ _ v

/-- The **Column Condition** (`\label{equation-column-condition}`): every column `j` of `M`
vanishes when evaluated against the target generator images `τ₀ : Fin m → (Fin l → ℤ) ⧸ H'`. -/
def ColumnCondition {m r l : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (H' : AddSubgroup (Fin l → ℤ)) (τ₀ : Fin m → (Fin l → ℤ) ⧸ H') : Prop :=
  ∀ j : Fin r, (∑ i : Fin m, M i j • τ₀ i) = 0

/-- Definitional unfolding of `ColumnCondition`. -/
theorem columnCondition_def {m r l : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (H' : AddSubgroup (Fin l → ℤ)) (τ₀ : Fin m → (Fin l → ℤ) ⧸ H') :
    ColumnCondition M H' τ₀ = ∀ j : Fin r, (∑ i : Fin m, M i j • τ₀ i) = 0 := by rfl

/-- Characterization of `ColumnCondition`. -/
theorem columnCondition_iff {m r l : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (H' : AddSubgroup (Fin l → ℤ)) (τ₀ : Fin m → (Fin l → ℤ) ⧸ H') :
    ColumnCondition M H' τ₀ ↔ ∀ j : Fin r, (∑ i : Fin m, M i j • τ₀ i) = 0 := by rfl

/-- The **Generator Condition** (`\label{equation-generator-condition}`): each `τ₀ i` lies in
`sacgGenSet H'`, i.e., equals `± e_k` in `(Fin l → ℤ) ⧸ H'`. -/
def GeneratorCondition {m l : ℕ} (H' : AddSubgroup (Fin l → ℤ))
    (τ₀ : Fin m → (Fin l → ℤ) ⧸ H') : Prop :=
  ∀ i : Fin m, τ₀ i ∈ sacgGenSet H'

/-- Definitional unfolding of `GeneratorCondition`. -/
theorem generatorCondition_def {m l : ℕ} (H' : AddSubgroup (Fin l → ℤ))
    (τ₀ : Fin m → (Fin l → ℤ) ⧸ H') :
    GeneratorCondition H' τ₀ = ∀ i : Fin m, τ₀ i ∈ sacgGenSet H' := by rfl

/-- Characterization of `GeneratorCondition`. -/
theorem generatorCondition_iff {m l : ℕ} (H' : AddSubgroup (Fin l → ℤ))
    (τ₀ : Fin m → (Fin l → ℤ) ⧸ H') :
    GeneratorCondition H' τ₀ ↔ ∀ i : Fin m, τ₀ i ∈ sacgGenSet H' := by rfl

/-- Explicit `± e_k` characterization of `GeneratorCondition`. -/
theorem generatorCondition_iff_exists {m l : ℕ} (H' : AddSubgroup (Fin l → ℤ))
    (τ₀ : Fin m → (Fin l → ℤ) ⧸ H') :
    GeneratorCondition H' τ₀ ↔
      ∀ i : Fin m, ∃ k : Fin l,
        τ₀ i = (QuotientAddGroup.mk (Pi.single k (1 : ℤ)) : (Fin l → ℤ) ⧸ H') ∨
          τ₀ i = -(QuotientAddGroup.mk (Pi.single k (1 : ℤ)) : (Fin l → ℤ) ⧸ H') := by
  simp only [generatorCondition_iff, mem_sacgGenSet_iff]

/-- Construct the unique additive group homomorphism `sacgGroup M →+ (Fin l → ℤ) ⧸ H'`
extending `e_i ↦ τ₀ i` from `ColumnCondition M H' τ₀`. -/
def sacgAddMonoidHomOfColumnCondition {m r l : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (H' : AddSubgroup (Fin l → ℤ)) (τ₀ : Fin m → (Fin l → ℤ) ⧸ H')
    (hcol : ColumnCondition M H' τ₀) :
    sacgGroup M →+ (Fin l → ℤ) ⧸ H' :=
  QuotientAddGroup.lift (heubergerSubgroup M) (stdBasisToGroup τ₀) (by
    rw [heubergerSubgroup_def, AddSubgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    simpa [AddMonoidHom.mem_ker, stdBasisToGroup_apply] using hcol j)

/-- Evaluation of `sacgAddMonoidHomOfColumnCondition` on a coset `QuotientAddGroup.mk v`. -/
@[simp] theorem sacgAddMonoidHomOfColumnCondition_apply_mk {m r l : ℕ}
    (M : Matrix (Fin m) (Fin r) ℤ) (H' : AddSubgroup (Fin l → ℤ))
    (τ₀ : Fin m → (Fin l → ℤ) ⧸ H') (hcol : ColumnCondition M H' τ₀) (v : Fin m → ℤ) :
    sacgAddMonoidHomOfColumnCondition M H' τ₀ hcol (QuotientAddGroup.mk v) =
      ∑ i : Fin m, v i • τ₀ i := by
  dsimp only [sacgAddMonoidHomOfColumnCondition]
  rw [QuotientAddGroup.lift_mk, stdBasisToGroup_apply]

/-- Evaluation of `sacgAddMonoidHomOfColumnCondition` on a generator `e_i`. -/
theorem sacgAddMonoidHomOfColumnCondition_apply_single {m r l : ℕ}
    (M : Matrix (Fin m) (Fin r) ℤ) (H' : AddSubgroup (Fin l → ℤ))
    (τ₀ : Fin m → (Fin l → ℤ) ⧸ H') (hcol : ColumnCondition M H' τ₀) (i : Fin m) :
    sacgAddMonoidHomOfColumnCondition M H' τ₀ hcol
        (QuotientAddGroup.mk (Pi.single i (1 : ℤ))) = τ₀ i := by
  dsimp only [sacgAddMonoidHomOfColumnCondition]
  rw [QuotientAddGroup.lift_mk, stdBasisToGroup_single]

/-- Any additive group homomorphism out of `sacgGroup M` is uniquely determined by its values on
the generator cosets `e_i`. -/
theorem sacgAddMonoidHom_ext_single {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    {A : Type*} [AddCommGroup A] {ψ₁ ψ₂ : sacgGroup M →+ A}
    (h : ∀ i : Fin m,
      ψ₁ (QuotientAddGroup.mk (Pi.single i (1 : ℤ))) =
        ψ₂ (QuotientAddGroup.mk (Pi.single i (1 : ℤ)))) :
    ψ₁ = ψ₂ := by
  refine QuotientAddGroup.addMonoidHom_ext _ (AddMonoidHom.ext fun v ↦ ?_)
  have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℤ) := by
    ext k
    simp [Pi.single_apply]
  change ψ₁ (QuotientAddGroup.mk v) = ψ₂ (QuotientAddGroup.mk v)
  rw [hv]
  have hmk : QuotientAddGroup.mk (∑ i : Fin m, v i • Pi.single i (1 : ℤ)) =
      ∑ i : Fin m, v i • (QuotientAddGroup.mk (Pi.single i (1 : ℤ)) : sacgGroup M) := by
    simp
  rw [hmk, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, map_zsmul, h i]

/-- Construct the digraph homomorphism `(heubergerGraph M).Hom (heubergerGraph N)` from
`ColumnCondition` and `GeneratorCondition`. -/
def sacgHomOfConditions {m r l r' : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (N : Matrix (Fin l) (Fin r') ℤ) (τ₀ : Fin m → sacgGroup N)
    (hcol : ColumnCondition M (heubergerSubgroup N) τ₀)
    (hgen : GeneratorCondition (heubergerSubgroup N) τ₀) :
    (heubergerGraph M).Hom (heubergerGraph N) :=
  heubergerGraphHom_of_addMonoidHom
    (sacgAddMonoidHomOfColumnCondition M (heubergerSubgroup N) τ₀ hcol)
    (Set.subset_def.mpr (by
      rintro _ ⟨q, hq, rfl⟩
      rw [mem_sacgGenSet_iff] at hq
      rcases hq with ⟨i, rfl | rfl⟩
      · simpa using hgen i
      · rw [map_neg, sacgAddMonoidHomOfColumnCondition_apply_single]
        exact neg_mem_sacgGenSet _ (hgen i)))

/-- Evaluation of `sacgHomOfConditions` on a coset `QuotientAddGroup.mk v`. -/
@[simp] theorem sacgHomOfConditions_apply_mk {m r l r' : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (N : Matrix (Fin l) (Fin r') ℤ) (τ₀ : Fin m → sacgGroup N)
    (hcol : ColumnCondition M (heubergerSubgroup N) τ₀)
    (hgen : GeneratorCondition (heubergerSubgroup N) τ₀) (v : Fin m → ℤ) :
    sacgHomOfConditions M N τ₀ hcol hgen (QuotientAddGroup.mk v) = ∑ i : Fin m, v i • τ₀ i := by
  dsimp only [sacgHomOfConditions]
  rw [heubergerGraphHom_of_addMonoidHom_apply, sacgAddMonoidHomOfColumnCondition_apply_mk]

/-- Evaluation of `sacgHomOfConditions` on a generator `e_i`. -/
theorem sacgHomOfConditions_apply_single {m r l r' : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (N : Matrix (Fin l) (Fin r') ℤ) (τ₀ : Fin m → sacgGroup N)
    (hcol : ColumnCondition M (heubergerSubgroup N) τ₀)
    (hgen : GeneratorCondition (heubergerSubgroup N) τ₀) (i : Fin m) :
    sacgHomOfConditions M N τ₀ hcol hgen (QuotientAddGroup.mk (Pi.single i (1 : ℤ))) = τ₀ i := by
  dsimp only [sacgHomOfConditions]
  rw [heubergerGraphHom_of_addMonoidHom_apply, sacgAddMonoidHomOfColumnCondition_apply_single]

/-- Helper constructing a digraph homomorphism `(heubergerGraph M).Hom (heubergerGraph N)` from
an integer-lifted basis map `τ_lift : Fin m → Fin l → ℤ`. -/
def sacgHomOfLift {m r l r' : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (N : Matrix (Fin l) (Fin r') ℤ) (τ_lift : Fin m → Fin l → ℤ)
    (hcol : ∀ j : Fin r, (∑ i : Fin m, M i j • τ_lift i) ∈ heubergerSubgroup N)
    (hgen : ∀ i : Fin m, τ_lift i ∈ symmGenSet (fun k : Fin l ↦ Pi.single k (1 : ℤ))) :
    (heubergerGraph M).Hom (heubergerGraph N) :=
  sacgHomOfConditions M N (fun i ↦ QuotientAddGroup.mk (τ_lift i))
    ((columnCondition_iff M (heubergerSubgroup N) _).mpr fun j ↦ by
      have hmk : (∑ i : Fin m, M i j • (QuotientAddGroup.mk (τ_lift i) : sacgGroup N)) =
          QuotientAddGroup.mk (∑ i : Fin m, M i j • τ_lift i) := by
        simp
      rw [hmk, QuotientAddGroup.eq_zero_iff]
      exact hcol j)
    ((generatorCondition_iff (heubergerSubgroup N) _).mpr fun i ↦ by
      rw [sacgGenSet_eq_image]
      exact ⟨τ_lift i, hgen i, rfl⟩)

/-- Evaluation of `sacgHomOfLift` on a coset `QuotientAddGroup.mk v`. -/
@[simp] theorem sacgHomOfLift_apply_mk {m r l r' : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (N : Matrix (Fin l) (Fin r') ℤ) (τ_lift : Fin m → Fin l → ℤ)
    (hcol : ∀ j : Fin r, (∑ i : Fin m, M i j • τ_lift i) ∈ heubergerSubgroup N)
    (hgen : ∀ i : Fin m, τ_lift i ∈ symmGenSet (fun k : Fin l ↦ Pi.single k (1 : ℤ)))
    (v : Fin m → ℤ) :
    sacgHomOfLift M N τ_lift hcol hgen (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (∑ i : Fin m, v i • τ_lift i) := by
  dsimp only [sacgHomOfLift]
  rw [sacgHomOfConditions_apply_mk]
  simp

/-- Evaluation of `sacgHomOfLift` on a generator `e_i`. -/
theorem sacgHomOfLift_apply_single {m r l r' : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (N : Matrix (Fin l) (Fin r') ℤ) (τ_lift : Fin m → Fin l → ℤ)
    (hcol : ∀ j : Fin r, (∑ i : Fin m, M i j • τ_lift i) ∈ heubergerSubgroup N)
    (hgen : ∀ i : Fin m, τ_lift i ∈ symmGenSet (fun k : Fin l ↦ Pi.single k (1 : ℤ)))
    (i : Fin m) :
    sacgHomOfLift M N τ_lift hcol hgen (QuotientAddGroup.mk (Pi.single i (1 : ℤ))) =
      QuotientAddGroup.mk (τ_lift i) := by
  dsimp only [sacgHomOfLift]
  exact sacgHomOfConditions_apply_single M N _ _ _ i

/-- **SACG Homomorphism Extension Theorem** (`main.tex:493`, `\label{equation-column-condition}`
and `\label{equation-generator-condition}`): a function `τ₀ : Fin m → sacgGroup N` extends to an
additive group homomorphism that is also a digraph homomorphism
`(heubergerGraph M).Hom (heubergerGraph N)` if and only if `τ₀` satisfies `ColumnCondition` and
`GeneratorCondition`. -/
theorem exists_sacg_addMonoidHom_and_digraphHom_iff {m r l r' : ℕ}
    (M : Matrix (Fin m) (Fin r) ℤ) (N : Matrix (Fin l) (Fin r') ℤ)
    (τ₀ : Fin m → sacgGroup N) :
    (∃ (ψ : sacgGroup M →+ sacgGroup N) (φ : (heubergerGraph M).Hom (heubergerGraph N)),
      (∀ x, φ x = ψ x) ∧
      ∀ i : Fin m, ψ (QuotientAddGroup.mk (Pi.single i (1 : ℤ))) = τ₀ i) ↔
      ColumnCondition M (heubergerSubgroup N) τ₀ ∧
      GeneratorCondition (heubergerSubgroup N) τ₀ := by
  constructor
  · rintro ⟨ψ, φ, hφ, hsingle⟩
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · have hcol_vec : heubergerCol M j = ∑ i : Fin m, M i j • Pi.single i (1 : ℤ) := by
        ext k
        simp [heubergerCol_apply, Finset.sum_apply, Pi.single_apply]
      have hzero : (QuotientAddGroup.mk (heubergerCol M j) : sacgGroup M) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr (heubergerCol_mem_heubergerSubgroup M j)
      have hsum : (QuotientAddGroup.mk (heubergerCol M j) : sacgGroup M) =
          ∑ i : Fin m, M i j • (QuotientAddGroup.mk (Pi.single i (1 : ℤ)) : sacgGroup M) := by
        rw [hcol_vec]
        simp
      have hψ0 : ψ (QuotientAddGroup.mk (heubergerCol M j)) = 0 := by rw [hzero, map_zero]
      rw [hsum, map_sum] at hψ0
      simpa [map_zsmul, hsingle] using hψ0
    · have hadj : (heubergerGraph M).Adj 0 (QuotientAddGroup.mk (Pi.single i (1 : ℤ))) := by
        rw [heubergerGraph_adj, neg_zero, zero_add, mem_sacgGenSet_iff]
        exact ⟨i, Or.inl rfl⟩
      have hadj' := φ.map_rel hadj
      rw [hφ 0, hφ _, map_zero, hsingle i, heubergerGraph_adj, neg_zero, zero_add] at hadj'
      exact hadj'
  · rintro ⟨hcol, hgen⟩
    refine ⟨sacgAddMonoidHomOfColumnCondition M (heubergerSubgroup N) τ₀ hcol,
      sacgHomOfConditions M N τ₀ hcol hgen, fun x ↦ by
        dsimp only [sacgHomOfConditions]
        rw [heubergerGraphHom_of_addMonoidHom_apply],
      fun i ↦
        sacgAddMonoidHomOfColumnCondition_apply_single M (heubergerSubgroup N) τ₀ hcol i⟩

end PullbackAndCriteria

section StandardHomomorphisms

/-- Item 1 (`\label{lemma-homomorphisms}`): every digraph isomorphism defines a digraph
homomorphism. -/
def heubergerGraph_hom_of_iso {V W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.Hom E :=
  φ.toRelEmbedding.toRelHom

/-- Evaluation of `heubergerGraph_hom_of_iso`. -/
@[simp] theorem heubergerGraph_hom_of_iso_apply {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (x : V) : heubergerGraph_hom_of_iso φ x = φ x := by rfl

/-- Permuting columns induces a digraph homomorphism (`\label{lemma-homomorphisms}`, item 1). -/
def heubergerGraph_hom_permuteCols {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (σ : Equiv.Perm (Fin r)) :
    (heubergerGraph M).Hom (heubergerGraph (M.submatrix id σ)) :=
  heubergerGraph_hom_of_iso (heubergerGraph_iso_permuteCols M σ)

/-- Evaluation of `heubergerGraph_hom_permuteCols` on a coset. -/
@[simp] theorem heubergerGraph_hom_permuteCols_apply_mk {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (σ : Equiv.Perm (Fin r)) (v : Fin m → ℤ) :
    heubergerGraph_hom_permuteCols M σ (QuotientAddGroup.mk v) = QuotientAddGroup.mk v :=
  heubergerGraph_iso_permuteCols_apply_mk M σ v

/-- Swapping two columns induces a digraph homomorphism (`\label{lemma-homomorphisms}`, item 1).
-/
def heubergerGraph_hom_swapCols {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (j₁ j₂ : Fin r) :
    (heubergerGraph M).Hom (heubergerGraph (M.swapCols j₁ j₂)) :=
  heubergerGraph_hom_of_iso (heubergerGraph_iso_swapCols M j₁ j₂)

/-- Evaluation of `heubergerGraph_hom_swapCols` on a coset. -/
@[simp] theorem heubergerGraph_hom_swapCols_apply_mk {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (j₁ j₂ : Fin r) (v : Fin m → ℤ) :
    heubergerGraph_hom_swapCols M j₁ j₂ (QuotientAddGroup.mk v) = QuotientAddGroup.mk v :=
  heubergerGraph_iso_swapCols_apply_mk M j₁ j₂ v

/-- Negating a column induces a digraph homomorphism (`\label{lemma-homomorphisms}`, item 1). -/
def heubergerGraph_hom_negCol {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (j : Fin r) :
    (heubergerGraph M).Hom (heubergerGraph (negCol M j)) :=
  heubergerGraph_hom_of_iso (heubergerGraph_iso_negCol M j)

/-- Evaluation of `heubergerGraph_hom_negCol` on a coset. -/
@[simp] theorem heubergerGraph_hom_negCol_apply_mk {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (j : Fin r) (v : Fin m → ℤ) :
    heubergerGraph_hom_negCol M j (QuotientAddGroup.mk v) = QuotientAddGroup.mk v :=
  heubergerGraph_iso_negCol_apply_mk M j v

/-- Adding an integer multiple of one column to another induces a digraph homomorphism
(`\label{lemma-homomorphisms}`, item 1). -/
def heubergerGraph_hom_addCol {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (a : ℤ) {i j : Fin r}
    (hij : i ≠ j) : (heubergerGraph M).Hom (heubergerGraph (M.addCol a i j)) :=
  heubergerGraph_hom_of_iso (heubergerGraph_iso_addCol M a hij)

/-- Evaluation of `heubergerGraph_hom_addCol` on a coset. -/
@[simp] theorem heubergerGraph_hom_addCol_apply_mk {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (a : ℤ) {i j : Fin r} (hij : i ≠ j) (v : Fin m → ℤ) :
    heubergerGraph_hom_addCol M a hij (QuotientAddGroup.mk v) = QuotientAddGroup.mk v :=
  heubergerGraph_iso_addCol_apply_mk M a hij v

/-- Deleting a column in the `ℤ`-span of the remaining columns induces a digraph homomorphism
(`\label{lemma-homomorphisms}`, item 1). -/
def heubergerGraph_hom_deleteCol {m r : ℕ} (M : Matrix (Fin m) (Fin (r + 1)) ℤ)
    (j₀ : Fin (r + 1))
    (hj₀ : heubergerCol M j₀ ∈ heubergerSubgroup (M.submatrix id j₀.succAbove)) :
    (heubergerGraph M).Hom (heubergerGraph (M.submatrix id j₀.succAbove)) :=
  heubergerGraph_hom_of_iso (heubergerGraph_iso_deleteCol M j₀ hj₀)

/-- Evaluation of `heubergerGraph_hom_deleteCol` on a coset. -/
@[simp] theorem heubergerGraph_hom_deleteCol_apply_mk {m r : ℕ}
    (M : Matrix (Fin m) (Fin (r + 1)) ℤ) (j₀ : Fin (r + 1))
    (hj₀ : heubergerCol M j₀ ∈ heubergerSubgroup (M.submatrix id j₀.succAbove))
    (v : Fin m → ℤ) :
    heubergerGraph_hom_deleteCol M j₀ hj₀ (QuotientAddGroup.mk v) = QuotientAddGroup.mk v :=
  heubergerGraph_iso_deleteCol_apply_mk M j₀ hj₀ v

/-- Deleting an all-zero column induces a digraph homomorphism (`\label{lemma-homomorphisms}`,
item 1). -/
def heubergerGraph_hom_deleteCol_zero {m r : ℕ} (M : Matrix (Fin m) (Fin (r + 1)) ℤ)
    (j₀ : Fin (r + 1)) (hj₀ : heubergerCol M j₀ = 0) :
    (heubergerGraph M).Hom (heubergerGraph (M.submatrix id j₀.succAbove)) :=
  heubergerGraph_hom_of_iso (heubergerGraph_iso_deleteCol_zero M j₀ hj₀)

/-- Evaluation of `heubergerGraph_hom_deleteCol_zero` on a coset. -/
@[simp] theorem heubergerGraph_hom_deleteCol_zero_apply_mk {m r : ℕ}
    (M : Matrix (Fin m) (Fin (r + 1)) ℤ) (j₀ : Fin (r + 1)) (hj₀ : heubergerCol M j₀ = 0)
    (v : Fin m → ℤ) :
    heubergerGraph_hom_deleteCol_zero M j₀ hj₀ (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk v :=
  heubergerGraph_iso_deleteCol_zero_apply_mk M j₀ hj₀ v

/-- Permuting rows induces a digraph homomorphism (`\label{lemma-homomorphisms}`, item 1). -/
def heubergerGraph_hom_permuteRows {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (σ : Equiv.Perm (Fin m)) :
    (heubergerGraph M).Hom (heubergerGraph (M.submatrix σ id)) :=
  heubergerGraph_hom_of_iso (heubergerGraph_iso_permuteRows M σ)

/-- Evaluation of `heubergerGraph_hom_permuteRows` on a coset. -/
@[simp] theorem heubergerGraph_hom_permuteRows_apply_mk {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (σ : Equiv.Perm (Fin m)) (v : Fin m → ℤ) :
    heubergerGraph_hom_permuteRows M σ (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (v ∘ σ) :=
  heubergerGraph_iso_permuteRows_apply_mk M σ v

/-- Swapping two rows induces a digraph homomorphism (`\label{lemma-homomorphisms}`, item 1). -/
def heubergerGraph_hom_swapRows {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (i₁ i₂ : Fin m) :
    (heubergerGraph M).Hom (heubergerGraph (M.swapRows i₁ i₂)) :=
  heubergerGraph_hom_of_iso (heubergerGraph_iso_swapRows M i₁ i₂)

/-- Evaluation of `heubergerGraph_hom_swapRows` on a coset. -/
@[simp] theorem heubergerGraph_hom_swapRows_apply_mk {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (i₁ i₂ : Fin m) (v : Fin m → ℤ) :
    heubergerGraph_hom_swapRows M i₁ i₂ (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (v ∘ Equiv.swap i₁ i₂) :=
  heubergerGraph_iso_swapRows_apply_mk M i₁ i₂ v

/-- Multiplying a row by `-1` induces a digraph homomorphism (`\label{lemma-homomorphisms}`,
item 1). -/
def heubergerGraph_hom_scaleRow_neg_one {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (i₀ : Fin m) :
    (heubergerGraph M).Hom (heubergerGraph (M.scaleRow (-1 : ℤˣ) i₀)) :=
  heubergerGraph_hom_of_iso (heubergerGraph_iso_scaleRow_neg_one M i₀)

/-- Evaluation of `heubergerGraph_hom_scaleRow_neg_one` on a coset. -/
@[simp] theorem heubergerGraph_hom_scaleRow_neg_one_apply_mk {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℤ) (i₀ : Fin m) (v : Fin m → ℤ) :
    heubergerGraph_hom_scaleRow_neg_one M i₀ (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (fun i ↦ if i = i₀ then -v i else v i) :=
  heubergerGraph_iso_scaleRow_neg_one_apply_mk M i₀ v

/-- Left multiplication by a signed permutation matrix induces a digraph homomorphism. -/
def heubergerGraph_hom_signedPerm_mul {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (p : SignedPerm m) :
    (heubergerGraph M).Hom (heubergerGraph (signedPermMatrix p * M)) :=
  heubergerGraph_hom_of_iso (heubergerGraphIsoSignedPermMul M p)

/-- Evaluation of `heubergerGraph_hom_signedPerm_mul` on a coset. -/
@[simp] theorem heubergerGraph_hom_signedPerm_mul_apply_mk {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℤ) (p : SignedPerm m) (v : Fin m → ℤ) :
    heubergerGraph_hom_signedPerm_mul M p (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (signedPermMatrix p *ᵥ v) :=
  heubergerGraphIsoSignedPermMul_apply_mk M p v

/-- Multiply column `j₀` of `M` by `a : ℤ`. -/
def scaleCol {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (a : ℤ) (j₀ : Fin r) :
    Matrix (Fin m) (Fin r) ℤ :=
  M.updateCol j₀ (fun i ↦ a * M i j₀)

/-- Definitional unfolding of `scaleCol`. -/
theorem scaleCol_def {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (a : ℤ) (j₀ : Fin r) :
    scaleCol M a j₀ = M.updateCol j₀ (fun i ↦ a * M i j₀) := by rfl

/-- Entrywise evaluation of `scaleCol`. -/
@[simp] theorem scaleCol_apply {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (a : ℤ)
    (j₀ : Fin r) (i : Fin m) (j : Fin r) :
    scaleCol M a j₀ i j = if j = j₀ then a * M i j₀ else M i j := by
  simp [scaleCol_def, Matrix.updateCol_apply]

/-- Evaluation of `scaleCol` at the scaled column `j₀`. -/
theorem scaleCol_apply_same {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (a : ℤ) (j₀ : Fin r)
    (i : Fin m) : scaleCol M a j₀ i j₀ = a * M i j₀ := by simp

/-- Evaluation of `scaleCol` at any column `j ≠ j₀`. -/
theorem scaleCol_apply_ne {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (a : ℤ) {j₀ j : Fin r}
    (hj : j ≠ j₀) (i : Fin m) : scaleCol M a j₀ i j = M i j := by simp [hj]

/-- The `j₀`-th column of `scaleCol M a j₀` equals `a • heubergerCol M j₀`. -/
theorem heubergerCol_scaleCol_same {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (a : ℤ)
    (j₀ : Fin r) : heubergerCol (scaleCol M a j₀) j₀ = a • heubergerCol M j₀ := by
  ext i
  simp

/-- Columns `j ≠ j₀` of `scaleCol M a j₀` coincide with those of `M`. -/
theorem heubergerCol_scaleCol_ne {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (a : ℤ)
    {j₀ j : Fin r} (hj : j ≠ j₀) : heubergerCol (scaleCol M a j₀) j = heubergerCol M j := by
  ext i
  simp [hj]

/-- Multiplying column `j₀` by `a` shrinks `heubergerSubgroup`. -/
theorem heubergerSubgroup_scaleCol_le {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (a : ℤ)
    (j₀ : Fin r) : heubergerSubgroup (scaleCol M a j₀) ≤ heubergerSubgroup M := by
  rw [heubergerSubgroup_def, AddSubgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  by_cases hj : j = j₀
  · subst hj
    rw [heubergerCol_scaleCol_same]
    exact AddSubgroup.zsmul_mem _ (heubergerCol_mem_heubergerSubgroup M j) a
  · rw [heubergerCol_scaleCol_ne M a hj]
    exact heubergerCol_mem_heubergerSubgroup M j

/-- Item 2 (`\label{lemma-homomorphisms-reduce-factor}`): reducing a column by a factor `a : ℤ`
yields a digraph homomorphism `(heubergerGraph (scaleCol M a j₀)).Hom (heubergerGraph M)` sending
`e_i ↦ e_i`. -/
def lemma_homomorphisms_reduce_factor {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (a : ℤ)
    (j₀ : Fin r) : (heubergerGraph (scaleCol M a j₀)).Hom (heubergerGraph M) :=
  heubergerGraphHom_of_subgroup_le (heubergerSubgroup_scaleCol_le M a j₀)

/-- Evaluation of `lemma_homomorphisms_reduce_factor` on a coset `QuotientAddGroup.mk v`. -/
@[simp] theorem lemma_homomorphisms_reduce_factor_apply_mk {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℤ) (a : ℤ) (j₀ : Fin r) (v : Fin m → ℤ) :
    lemma_homomorphisms_reduce_factor M a j₀ (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk v := by
  dsimp only [lemma_homomorphisms_reduce_factor]
  exact heubergerGraphHom_of_subgroup_le_apply_mk _ v

/-- Collapse the top two rows of an `(m + 2) × r` matrix by adding them into row `0`. -/
def collapseTopRows {m r : ℕ} (M : Matrix (Fin (m + 2)) (Fin r) ℤ) :
    Matrix (Fin (m + 1)) (Fin r) ℤ :=
  Matrix.of (Fin.cases (M 0 + M 1) (fun i ↦ M i.succ.succ))

/-- Definitional unfolding of `collapseTopRows`. -/
theorem collapseTopRows_def {m r : ℕ} (M : Matrix (Fin (m + 2)) (Fin r) ℤ) :
    collapseTopRows M = Matrix.of (Fin.cases (M 0 + M 1) (fun i ↦ M i.succ.succ)) := by rfl

/-- Top row of `collapseTopRows M`. -/
@[simp] theorem collapseTopRows_zero {m r : ℕ} (M : Matrix (Fin (m + 2)) (Fin r) ℤ)
    (j : Fin r) : collapseTopRows M 0 j = M 0 j + M 1 j := by
  simp [collapseTopRows_def]

/-- Shifted rows `i.succ` of `collapseTopRows M`. -/
@[simp] theorem collapseTopRows_succ {m r : ℕ} (M : Matrix (Fin (m + 2)) (Fin r) ℤ)
    (i : Fin m) (j : Fin r) : collapseTopRows M i.succ j = M i.succ.succ j := by
  simp [collapseTopRows_def]

private def topCollapseIdx {m : ℕ} : Fin (m + 2) → Fin (m + 1) :=
  Fin.cases (0 : Fin (m + 1)) id

private lemma topCollapseIdx_zero (m : ℕ) : topCollapseIdx (0 : Fin (m + 2)) = 0 := by rfl

private lemma topCollapseIdx_one (m : ℕ) : topCollapseIdx (1 : Fin (m + 2)) = 0 := by rfl

private lemma topCollapseIdx_succ_succ {m : ℕ} (i : Fin m) :
    topCollapseIdx i.succ.succ = i.succ := by rfl

private lemma sum_topCollapse_single {m : ℕ} (v : Fin (m + 2) → ℤ) :
    (∑ k : Fin (m + 2), v k • Pi.single (topCollapseIdx k) (1 : ℤ)) =
      Fin.cases (motive := fun _ ↦ ℤ) (v 0 + v 1) (fun i : Fin m ↦ v i.succ.succ) := by
  ext r
  rw [Finset.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i ↦ ?_) r
  · have hrest : ∑ x : Fin m, v x.succ.succ *
        (Pi.single (topCollapseIdx x.succ.succ) (1 : ℤ) : Fin (m + 1) → ℤ) 0 = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [topCollapseIdx_succ_succ, Fin.succ_ne_zero]
    simp [topCollapseIdx_zero, topCollapseIdx_one, hrest]
  · have hrest : ∑ x : Fin m, v x.succ.succ *
        (Pi.single (topCollapseIdx x.succ.succ) (1 : ℤ) : Fin (m + 1) → ℤ) i.succ =
        v i.succ.succ := by
      rw [Finset.sum_eq_single i]
      · simp [topCollapseIdx_succ_succ]
      · intro x _ hxi
        have hne : x.succ ≠ i.succ := fun h ↦ hxi (Fin.succ_inj.mp h)
        simp [topCollapseIdx_succ_succ, hne.symm]
      · intro hmem
        exact absurd (Finset.mem_univ i) hmem
    simp [topCollapseIdx_zero, topCollapseIdx_one, hrest, Fin.succ_ne_zero]

/-- Item 3 (`\label{lemma-homomorphisms-add-rows}`): collapsing the top two rows of `M` by
addition yields a digraph homomorphism `(heubergerGraph M).Hom (heubergerGraph
(collapseTopRows M))` mapping `e_0, e_1 ↦ e_0` and `e_{j+2} ↦ e_{j+1}`. -/
def lemma_homomorphisms_add_rows {m r : ℕ} (M : Matrix (Fin (m + 2)) (Fin r) ℤ) :
    (heubergerGraph M).Hom (heubergerGraph (collapseTopRows M)) :=
  sacgHomOfLift M (collapseTopRows M) (fun k ↦ Pi.single (topCollapseIdx k) (1 : ℤ))
    (fun j ↦ by
      have hsum : (∑ k : Fin (m + 2), M k j • Pi.single (topCollapseIdx k) (1 : ℤ)) =
          heubergerCol (collapseTopRows M) j := by
        rw [sum_topCollapse_single]
        ext r
        refine Fin.cases ?_ (fun i ↦ ?_) r <;> simp
      rw [hsum]
      exact heubergerCol_mem_heubergerSubgroup (collapseTopRows M) j)
    (fun k ↦ (mem_symmGenSet_iff _ _).mpr ⟨topCollapseIdx k, Or.inl rfl⟩)

/-- Evaluation of `lemma_homomorphisms_add_rows` on a coset `QuotientAddGroup.mk v`. -/
@[simp] theorem lemma_homomorphisms_add_rows_apply_mk {m r : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin r) ℤ) (v : Fin (m + 2) → ℤ) :
    lemma_homomorphisms_add_rows M (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (Fin.cases (motive := fun _ ↦ ℤ) (v 0 + v 1)
        (fun i : Fin m ↦ v i.succ.succ)) := by
  dsimp only [lemma_homomorphisms_add_rows]
  rw [sacgHomOfLift_apply_mk, sum_topCollapse_single]

/-- `lemma_homomorphisms_add_rows` sends `e_0` to `e_0`. -/
theorem lemma_homomorphisms_add_rows_apply_single_zero {m r : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin r) ℤ) :
    lemma_homomorphisms_add_rows M (QuotientAddGroup.mk (Pi.single 0 (1 : ℤ))) =
      QuotientAddGroup.mk (Pi.single 0 (1 : ℤ)) := by
  dsimp only [lemma_homomorphisms_add_rows]
  rw [sacgHomOfLift_apply_single, topCollapseIdx_zero]

/-- `lemma_homomorphisms_add_rows` sends `e_1` to `e_0`. -/
theorem lemma_homomorphisms_add_rows_apply_single_one {m r : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin r) ℤ) :
    lemma_homomorphisms_add_rows M (QuotientAddGroup.mk (Pi.single 1 (1 : ℤ))) =
      QuotientAddGroup.mk (Pi.single 0 (1 : ℤ)) := by
  dsimp only [lemma_homomorphisms_add_rows]
  rw [sacgHomOfLift_apply_single, topCollapseIdx_one]

/-- `lemma_homomorphisms_add_rows` sends `e_{i+2}` to `e_{i+1}`. -/
theorem lemma_homomorphisms_add_rows_apply_single_succ_succ {m r : ℕ}
    (M : Matrix (Fin (m + 2)) (Fin r) ℤ) (i : Fin m) :
    lemma_homomorphisms_add_rows M (QuotientAddGroup.mk (Pi.single i.succ.succ (1 : ℤ))) =
      QuotientAddGroup.mk (Pi.single i.succ (1 : ℤ)) := by
  dsimp only [lemma_homomorphisms_add_rows]
  rw [sacgHomOfLift_apply_single, topCollapseIdx_succ_succ]

/-- Append an arbitrary column `y` on the right of `M`. -/
def appendCol {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (y : Fin m → ℤ) :
    Matrix (Fin m) (Fin (r + 1)) ℤ :=
  Matrix.of fun i ↦ Fin.snoc (M i) (y i)

/-- Definitional unfolding of `appendCol`. -/
theorem appendCol_def {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (y : Fin m → ℤ) :
    appendCol M y = Matrix.of (fun i ↦ Fin.snoc (M i) (y i)) := by rfl

/-- Entry of `appendCol M y` in the original columns `j.castSucc`. -/
@[simp] theorem appendCol_castSucc {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (y : Fin m → ℤ)
    (i : Fin m) (j : Fin r) : appendCol M y i j.castSucc = M i j := by
  simp [appendCol_def]

/-- Entry of `appendCol M y` in the appended last column `Fin.last r`. -/
@[simp] theorem appendCol_last {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (y : Fin m → ℤ)
    (i : Fin m) : appendCol M y i (Fin.last r) = y i := by
  simp [appendCol_def]

/-- Appending a column enlarges `heubergerSubgroup`. -/
theorem heubergerSubgroup_le_appendCol {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (y : Fin m → ℤ) :
    heubergerSubgroup M ≤ heubergerSubgroup (appendCol M y) := by
  rw [heubergerSubgroup_def, AddSubgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  have hcol : heubergerCol M j = heubergerCol (appendCol M y) j.castSucc := by
    ext i
    simp
  rw [hcol]
  exact heubergerCol_mem_heubergerSubgroup (appendCol M y) j.castSucc

/-- Item 4 (`\label{lemma-homomorphisms-append-columns}`): appending an arbitrary column `y`
yields a digraph homomorphism `(heubergerGraph M).Hom (heubergerGraph (appendCol M y))`. -/
def lemma_homomorphisms_append_columns {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (y : Fin m → ℤ) : (heubergerGraph M).Hom (heubergerGraph (appendCol M y)) :=
  heubergerGraphHom_of_subgroup_le (heubergerSubgroup_le_appendCol M y)

/-- Evaluation of `lemma_homomorphisms_append_columns` on a coset `QuotientAddGroup.mk v`. -/
@[simp] theorem lemma_homomorphisms_append_columns_apply_mk {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℤ) (y : Fin m → ℤ) (v : Fin m → ℤ) :
    lemma_homomorphisms_append_columns M y (QuotientAddGroup.mk v) = QuotientAddGroup.mk v := by
  dsimp only [lemma_homomorphisms_append_columns]
  exact heubergerGraphHom_of_subgroup_le_apply_mk _ v

private lemma sum_castSucc_single {m : ℕ} (v : Fin m → ℤ) :
    (∑ i : Fin m, v i • Pi.single (i.castSucc : Fin (m + 1)) (1 : ℤ)) =
      Fin.snoc (α := fun _ ↦ ℤ) v 0 := by
  ext r
  rw [Finset.sum_apply]
  refine Fin.lastCases ?_ (fun k ↦ ?_) r
  · simp [Fin.castSucc_ne_last]
  · rw [Fin.snoc_castSucc, Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      have hne : i.castSucc ≠ k.castSucc := fun h ↦ hik (Fin.castSucc_inj.mp h)
      simp [hne.symm]
    · intro hmem
      exact absurd (Finset.mem_univ k) hmem

/-- Item 5 (`\label{lemma-homomorphisms-append-zero-row}`): appending an all-zero row at the
bottom via `Matrix.insertZeroRow` yields a digraph homomorphism
`(heubergerGraph M).Hom (heubergerGraph M.insertZeroRow)` sending `e_i ↦ e_i`. -/
def lemma_homomorphisms_append_zero_row {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    (heubergerGraph M).Hom (heubergerGraph M.insertZeroRow) :=
  sacgHomOfLift M M.insertZeroRow (fun i ↦ Pi.single i.castSucc (1 : ℤ))
    (fun j ↦ by
      have hsum : (∑ i : Fin m, M i j • Pi.single i.castSucc (1 : ℤ)) =
          heubergerCol M.insertZeroRow j := by
        rw [sum_castSucc_single]
        ext r
        refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> simp
      rw [hsum]
      exact heubergerCol_mem_heubergerSubgroup M.insertZeroRow j)
    (fun i ↦ (mem_symmGenSet_iff _ _).mpr ⟨i.castSucc, Or.inl rfl⟩)

/-- Evaluation of `lemma_homomorphisms_append_zero_row` on a coset `QuotientAddGroup.mk v`. -/
@[simp] theorem lemma_homomorphisms_append_zero_row_apply_mk {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℤ) (v : Fin m → ℤ) :
    lemma_homomorphisms_append_zero_row M (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (Fin.snoc (α := fun _ ↦ ℤ) v 0) := by
  dsimp only [lemma_homomorphisms_append_zero_row]
  rw [sacgHomOfLift_apply_mk, sum_castSucc_single]

/-- `lemma_homomorphisms_append_zero_row` sends `e_i` to `e_{i.castSucc}`. -/
theorem lemma_homomorphisms_append_zero_row_apply_single {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℤ) (i : Fin m) :
    lemma_homomorphisms_append_zero_row M (QuotientAddGroup.mk (Pi.single i (1 : ℤ))) =
      QuotientAddGroup.mk (Pi.single i.castSucc (1 : ℤ)) := by
  dsimp only [lemma_homomorphisms_append_zero_row]
  exact sacgHomOfLift_apply_single M M.insertZeroRow _ _ _ i

/-- Insert an all-zero row at row index `k : Fin (m + 1)`. -/
def insertZeroRowAt {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (k : Fin (m + 1)) :
    Matrix (Fin (m + 1)) (Fin r) ℤ :=
  Matrix.of (k.insertNth (0 : Fin r → ℤ) (fun i ↦ M i))

/-- Definitional unfolding of `insertZeroRowAt`. -/
theorem insertZeroRowAt_def {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (k : Fin (m + 1)) :
    insertZeroRowAt M k = Matrix.of (k.insertNth (0 : Fin r → ℤ) (fun i ↦ M i)) := by rfl

/-- The inserted row `k` of `insertZeroRowAt M k` is all zeroes. -/
@[simp] theorem insertZeroRowAt_self {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (k : Fin (m + 1)) (j : Fin r) : insertZeroRowAt M k k j = 0 := by
  rw [insertZeroRowAt_def, Matrix.of_apply, Fin.insertNth_apply_same]
  rfl

/-- The remaining rows `k.succAbove i` of `insertZeroRowAt M k` agree with `M i`. -/
@[simp] theorem insertZeroRowAt_succAbove {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (k : Fin (m + 1)) (i : Fin m) (j : Fin r) :
    insertZeroRowAt M k (k.succAbove i) j = M i j := by
  rw [insertZeroRowAt_def, Matrix.of_apply, Fin.insertNth_apply_succAbove]

/-- Deleting the inserted zero row `k` from `insertZeroRowAt M k` recovers `M`. -/
@[simp] theorem deleteRow_insertZeroRowAt {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (k : Fin (m + 1)) : deleteRow (insertZeroRowAt M k) k = M := by
  ext i j
  simp

private lemma insertZeroRow_submatrix_symm_eq {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (k : Fin (m + 1)) :
    M.insertZeroRow.submatrix (moveRowToLastPerm k).symm id = insertZeroRowAt M k := by
  ext a j
  refine k.succAboveCases ?_ (fun i ↦ ?_) a
  · simp [moveRowToLastPerm]
  · simp [moveRowToLastPerm]

/-- Inserting an all-zero row at any position `k : Fin (m + 1)` yields a digraph homomorphism
`(heubergerGraph M).Hom (heubergerGraph (insertZeroRowAt M k))` sending `e_i ↦ e_{k.succAbove i}`
(obtained by composing `lemma_homomorphisms_append_zero_row` with a row permutation). -/
def heubergerGraph_hom_insertZeroRowAt {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (k : Fin (m + 1)) :
    (heubergerGraph M).Hom (heubergerGraph (insertZeroRowAt M k)) :=
  (heubergerGraph_hom_of_iso (isoOfSubgroupEq (by
    rw [insertZeroRow_submatrix_symm_eq M k]))).comp
      ((heubergerGraph_hom_permuteRows M.insertZeroRow (moveRowToLastPerm k).symm).comp
        (lemma_homomorphisms_append_zero_row M))

/-- Evaluation of `heubergerGraph_hom_insertZeroRowAt` on a coset `QuotientAddGroup.mk v`. -/
@[simp] theorem heubergerGraph_hom_insertZeroRowAt_apply_mk {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℤ) (k : Fin (m + 1)) (v : Fin m → ℤ) :
    heubergerGraph_hom_insertZeroRowAt M k (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (k.insertNth (0 : ℤ) v) := by
  change (isoOfSubgroupEq (by rw [insertZeroRow_submatrix_symm_eq M k]))
      (heubergerGraph_hom_permuteRows M.insertZeroRow (moveRowToLastPerm k).symm
        (lemma_homomorphisms_append_zero_row M (QuotientAddGroup.mk v))) =
    QuotientAddGroup.mk (k.insertNth (0 : ℤ) v)
  rw [lemma_homomorphisms_append_zero_row_apply_mk, heubergerGraph_hom_permuteRows_apply_mk,
    isoOfSubgroupEq_apply_mk]
  congr 1
  ext a
  refine k.succAboveCases ?_ (fun i ↦ ?_) a
  · simp [moveRowToLastPerm, Fin.insertNth_apply_same]
  · simp [moveRowToLastPerm, Fin.insertNth_apply_succAbove]

/-- `heubergerGraph_hom_insertZeroRowAt` sends `e_i` to `e_{k.succAbove i}`. -/
theorem heubergerGraph_hom_insertZeroRowAt_apply_single {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℤ) (k : Fin (m + 1)) (i : Fin m) :
    heubergerGraph_hom_insertZeroRowAt M k (QuotientAddGroup.mk (Pi.single i (1 : ℤ))) =
      QuotientAddGroup.mk (Pi.single (k.succAbove i) (1 : ℤ)) := by
  rw [heubergerGraph_hom_insertZeroRowAt_apply_mk]
  congr 1
  ext a
  refine k.succAboveCases ?_ (fun x ↦ ?_) a
  · simp [Fin.insertNth_apply_same, (Fin.succAbove_ne k i).symm]
  · simp [Fin.insertNth_apply_succAbove, Pi.single_apply, (k.succAbove_right_injective).eq_iff]

/-- Item 6 (`\label{lemma-homomorphisms-composition}`): composition of digraph homomorphisms
is a digraph homomorphism. -/
def lemma_homomorphisms_composition {V₁ V₂ V₃ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {D₃ : Digraph V₃} (g : D₂.Hom D₃) (f : D₁.Hom D₂) : D₁.Hom D₃ :=
  g.comp f

/-- Evaluation of `lemma_homomorphisms_composition`. -/
@[simp] theorem lemma_homomorphisms_composition_apply {V₁ V₂ V₃ : Type*} {D₁ : Digraph V₁}
    {D₂ : Digraph V₂} {D₃ : Digraph V₃} (g : D₂.Hom D₃) (f : D₁.Hom D₂) (x : V₁) :
    lemma_homomorphisms_composition g f x = g (f x) := by rfl

end StandardHomomorphisms

section RowCollapsingHelpers

/-- Target matrix obtained by collapsing rows along `f : Fin m → Fin l` with signs `ε : Fin m → ℤˣ`,
so row `k` is `∑_{f i = k} ε i * row_i(M)` (`main.tex:581`). -/
def signedRowMapMatrix {m l r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (f : Fin m → Fin l)
    (ε : Fin m → ℤˣ) : Matrix (Fin l) (Fin r) ℤ :=
  Matrix.of fun k j ↦ ∑ i : Fin m, if f i = k then (ε i : ℤ) * M i j else 0

/-- Definitional unfolding of `signedRowMapMatrix`. -/
theorem signedRowMapMatrix_def {m l r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (f : Fin m → Fin l)
    (ε : Fin m → ℤˣ) :
    signedRowMapMatrix M f ε =
      Matrix.of fun k j ↦ ∑ i : Fin m, if f i = k then (ε i : ℤ) * M i j else 0 := by rfl

/-- Entrywise evaluation of `signedRowMapMatrix`. -/
@[simp] theorem signedRowMapMatrix_apply {m l r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (f : Fin m → Fin l) (ε : Fin m → ℤˣ) (k : Fin l) (j : Fin r) :
    signedRowMapMatrix M f ε k j =
      ∑ i : Fin m, if f i = k then (ε i : ℤ) * M i j else 0 := by rfl

private lemma sum_signed_single {m l : ℕ} (f : Fin m → Fin l) (ε : Fin m → ℤˣ)
    (v : Fin m → ℤ) :
    (∑ i : Fin m, v i • ((ε i : ℤ) • Pi.single (f i) (1 : ℤ))) =
      fun k ↦ ∑ i : Fin m, if f i = k then (ε i : ℤ) * v i else 0 := by
  ext k
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hfk : f i = k
  · subst hfk
    simp [mul_comm]
  · simp [hfk]

/-- Generalized signed row-collapsing homomorphism (`main.tex:581`): for any `f : Fin m → Fin l`
and `ε : Fin m → ℤˣ`, mapping `e_i ↦ (ε i : ℤ) • e_{f i}` defines a digraph homomorphism
`(heubergerGraph M).Hom (heubergerGraph (signedRowMapMatrix M f ε))`. -/
def heubergerGraph_hom_signedRowMap {m l r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (f : Fin m → Fin l) (ε : Fin m → ℤˣ) :
    (heubergerGraph M).Hom (heubergerGraph (signedRowMapMatrix M f ε)) :=
  sacgHomOfLift M (signedRowMapMatrix M f ε)
    (fun i ↦ (ε i : ℤ) • Pi.single (f i) (1 : ℤ))
    (fun j ↦ by
      have hsum : (∑ i : Fin m, M i j • ((ε i : ℤ) • Pi.single (f i) (1 : ℤ))) =
          heubergerCol (signedRowMapMatrix M f ε) j := by
        rw [sum_signed_single]
        ext k
        rw [heubergerCol_apply, signedRowMapMatrix_apply]
      rw [hsum]
      exact heubergerCol_mem_heubergerSubgroup (signedRowMapMatrix M f ε) j)
    (fun i ↦ by
      rw [mem_symmGenSet_iff]
      refine ⟨f i, ?_⟩
      rcases Int.units_eq_one_or (ε i) with h1 | h1 <;> simp [h1])

/-- Evaluation of `heubergerGraph_hom_signedRowMap` on a coset `QuotientAddGroup.mk v`. -/
@[simp] theorem heubergerGraph_hom_signedRowMap_apply_mk {m l r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℤ) (f : Fin m → Fin l) (ε : Fin m → ℤˣ) (v : Fin m → ℤ) :
    heubergerGraph_hom_signedRowMap M f ε (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (fun k ↦ ∑ i : Fin m, if f i = k then (ε i : ℤ) * v i else 0) := by
  dsimp only [heubergerGraph_hom_signedRowMap]
  rw [sacgHomOfLift_apply_mk, sum_signed_single]

/-- `heubergerGraph_hom_signedRowMap` sends `e_i` to `ε i • e_{f i}`. -/
theorem heubergerGraph_hom_signedRowMap_apply_single {m l r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℤ) (f : Fin m → Fin l) (ε : Fin m → ℤˣ) (i : Fin m) :
    heubergerGraph_hom_signedRowMap M f ε (QuotientAddGroup.mk (Pi.single i (1 : ℤ))) =
      (ε i : ℤ) • (QuotientAddGroup.mk (Pi.single (f i) (1 : ℤ)) :
        sacgGroup (signedRowMapMatrix M f ε)) := by
  dsimp only [heubergerGraph_hom_signedRowMap]
  rw [sacgHomOfLift_apply_single, QuotientAddGroup.mk_zsmul]

/-- The `1 × r` signed row-sum matrix of `M` with row signs `ε : Fin m → ℤˣ`. -/
def signedRowSumMatrix {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (ε : Fin m → ℤˣ) :
    Matrix (Fin 1) (Fin r) ℤ :=
  Matrix.of fun (_ : Fin 1) j ↦ ∑ i : Fin m, (ε i : ℤ) * M i j

/-- Definitional unfolding of `signedRowSumMatrix`. -/
theorem signedRowSumMatrix_def {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (ε : Fin m → ℤˣ) :
    signedRowSumMatrix M ε =
      Matrix.of fun (_ : Fin 1) j ↦ ∑ i : Fin m, (ε i : ℤ) * M i j := by rfl

/-- Entrywise evaluation of `signedRowSumMatrix`. -/
@[simp] theorem signedRowSumMatrix_apply {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (ε : Fin m → ℤˣ) (k : Fin 1) (j : Fin r) :
    signedRowSumMatrix M ε k j = ∑ i : Fin m, (ε i : ℤ) * M i j := by rfl

private lemma signedRowMapMatrix_const_zero {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (ε : Fin m → ℤˣ) :
    signedRowMapMatrix M (fun _ ↦ (0 : Fin 1)) ε = signedRowSumMatrix M ε := by
  ext k j
  fin_cases k
  simp

/-- Signed column-sum collapsing homomorphism `(heubergerGraph M).Hom (heubergerGraph
(signedRowSumMatrix M ε))`, sending `e_i ↦ (ε i : ℤ) • e_0`. -/
def heubergerGraph_hom_signedRowSum {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (ε : Fin m → ℤˣ) :
    (heubergerGraph M).Hom (heubergerGraph (signedRowSumMatrix M ε)) :=
  (heubergerGraph_hom_of_iso (isoOfSubgroupEq (by rw [signedRowMapMatrix_const_zero]))).comp
    (heubergerGraph_hom_signedRowMap M (fun _ ↦ (0 : Fin 1)) ε)

/-- Evaluation of `heubergerGraph_hom_signedRowSum` on a coset `QuotientAddGroup.mk v`. -/
@[simp] theorem heubergerGraph_hom_signedRowSum_apply_mk {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℤ) (ε : Fin m → ℤˣ) (v : Fin m → ℤ) :
    heubergerGraph_hom_signedRowSum M ε (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (fun _ : Fin 1 ↦ ∑ i : Fin m, (ε i : ℤ) * v i) := by
  change (isoOfSubgroupEq (by rw [signedRowMapMatrix_const_zero]))
      (heubergerGraph_hom_signedRowMap M (fun _ ↦ (0 : Fin 1)) ε (QuotientAddGroup.mk v)) =
    QuotientAddGroup.mk (fun _ : Fin 1 ↦ ∑ i : Fin m, (ε i : ℤ) * v i)
  rw [heubergerGraph_hom_signedRowMap_apply_mk, isoOfSubgroupEq_apply_mk]
  congr 1
  ext k
  fin_cases k
  simp

/-- `heubergerGraph_hom_signedRowSum` sends `e_i` to `(ε i : ℤ) • e_0`. -/
theorem heubergerGraph_hom_signedRowSum_apply_single {m r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℤ) (ε : Fin m → ℤˣ) (i : Fin m) :
    heubergerGraph_hom_signedRowSum M ε (QuotientAddGroup.mk (Pi.single i (1 : ℤ))) =
      (ε i : ℤ) • (QuotientAddGroup.mk (Pi.single 0 (1 : ℤ)) :
        sacgGroup (signedRowSumMatrix M ε)) := by
  rw [heubergerGraph_hom_signedRowSum_apply_mk]
  have hv : (fun _ : Fin 1 ↦ ∑ k : Fin m, (ε k : ℤ) * (Pi.single i (1 : ℤ) : Fin m → ℤ) k) =
      (ε i : ℤ) • Pi.single (0 : Fin 1) (1 : ℤ) := by
    ext r
    fin_cases r
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [Pi.single_eq_of_ne hki]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  rw [hv, QuotientAddGroup.mk_zsmul]

/-- The `1 × r` column-sum matrix `(s₁ ... s_r)` obtained by summing all rows of `M`. -/
def rowSumMatrix {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) : Matrix (Fin 1) (Fin r) ℤ :=
  Matrix.of fun (_ : Fin 1) j ↦ ∑ i : Fin m, M i j

/-- Definitional unfolding of `rowSumMatrix`. -/
theorem rowSumMatrix_def {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    rowSumMatrix M = Matrix.of fun (_ : Fin 1) j ↦ ∑ i : Fin m, M i j := by rfl

/-- Entrywise evaluation of `rowSumMatrix`. -/
@[simp] theorem rowSumMatrix_apply {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (k : Fin 1) (j : Fin r) : rowSumMatrix M k j = ∑ i : Fin m, M i j := by rfl

private lemma signedRowSumMatrix_one {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    signedRowSumMatrix M (fun _ ↦ 1) = rowSumMatrix M := by
  ext k j
  simp

/-- Collapsing all rows of `M` by summation yields a digraph homomorphism
`(heubergerGraph M).Hom (heubergerGraph (rowSumMatrix M))` sending every `e_i ↦ e_0`. -/
def heubergerGraph_hom_rowSum {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    (heubergerGraph M).Hom (heubergerGraph (rowSumMatrix M)) :=
  (heubergerGraph_hom_of_iso (isoOfSubgroupEq (by rw [signedRowSumMatrix_one]))).comp
    (heubergerGraph_hom_signedRowSum M (fun _ ↦ 1))

/-- Evaluation of `heubergerGraph_hom_rowSum` on a coset `QuotientAddGroup.mk v`. -/
@[simp] theorem heubergerGraph_hom_rowSum_apply_mk {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (v : Fin m → ℤ) :
    heubergerGraph_hom_rowSum M (QuotientAddGroup.mk v) =
      QuotientAddGroup.mk (fun _ : Fin 1 ↦ ∑ i : Fin m, v i) := by
  change (isoOfSubgroupEq (by rw [signedRowSumMatrix_one]))
      (heubergerGraph_hom_signedRowSum M (fun _ ↦ 1) (QuotientAddGroup.mk v)) =
    QuotientAddGroup.mk (fun _ : Fin 1 ↦ ∑ i : Fin m, v i)
  rw [heubergerGraph_hom_signedRowSum_apply_mk, isoOfSubgroupEq_apply_mk]
  simp

/-- `heubergerGraph_hom_rowSum` sends every `e_i` to `e_0`. -/
theorem heubergerGraph_hom_rowSum_apply_single {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (i : Fin m) :
    heubergerGraph_hom_rowSum M (QuotientAddGroup.mk (Pi.single i (1 : ℤ))) =
      QuotientAddGroup.mk (Pi.single 0 (1 : ℤ)) := by
  rw [heubergerGraph_hom_rowSum_apply_mk]
  congr 1
  ext r
  fin_cases r
  simp

end RowCollapsingHelpers

end Papers.arxiv_2303_06262
