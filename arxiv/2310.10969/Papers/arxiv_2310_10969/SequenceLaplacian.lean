module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Santa Cruz Baur, Vladimir Itskov,
   "On the spectrum of the Hodge Laplacian on sequences", arXiv:2310.10969,
   https://arxiv.org/abs/2310.10969. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10969.SequenceComplex

import Mathlib.Data.Fintype.BigOperators

/-!
# Hodge Laplacian Formulas on Sequence Complexes

Explicit coboundary and adjoint formulas on full sequence complexes, the general weighted Hodge
Laplacian formula (repaired to `j < i` together with a concrete counterexample to the printed
`j ≤ i` bound), and its specialization to the independent vertices model.

## Main declarations

- `Papers.arxiv_2310_10969.coboundaryOp_fullSeq_basisVec`,
  `Papers.arxiv_2310_10969.coboundaryOp_adjoint_fullSeq_basisVec`: explicit coboundary and
  adjoint action on basis cochains.
- `Papers.arxiv_2310_10969.hodgeLaplacian_fullSeq_basisVec`,
  `Papers.arxiv_2310_10969.erratum_propLaplacian_counterexample`: general weighted Hodge
  Laplacian formula (repaired to `j < i`) and counterexample to the printed `j ≤ i` bound.
- `Papers.arxiv_2310_10969.hodgeLaplacian_indSeq_basisVec`,
  `Papers.arxiv_2310_10969.hodgeLaplacian_indSeq_neg_one`,
  `Papers.arxiv_2310_10969.hodgeLaplacian_indSeq_basisVec_nat`,
  `Papers.arxiv_2310_10969.hodgeLaplacian_indSeq_apply`,
  `Papers.arxiv_2310_10969.hodgeLaplacian_indSeq_apply_sum_all`: independent vertices Laplacian
  formulas.

## Source correspondence

- `main.tex` (`arXiv:2310.10969`):
  - Section 4.1 (unnumbered Observation):
    `coboundaryOp_fullSeq_basisVec`, `coboundaryOp_adjoint_fullSeq_basisVec`,
    `hodgeLaplacian_fullSeq_basisVec`, `hodgeLaplacian_indSeq_basisVec`,
    `hodgeLaplacian_indSeq_neg_one`.
  - Section 4.2: `hodgeLaplacian_indSeq_apply`,
    `hodgeLaplacian_indSeq_apply_sum_all`.

## Formalization Notes

In `main.tex` (`arXiv:2310.10969`), the statement of Proposition
`\label{prop:Laplacian}` writes the second sum with upper limit `j = i` (`j ≤ i`), whereas its
own proof derives `j ≤ i - 1` (`j < i`). `hodgeLaplacian_fullSeq_basisVec` proves the repaired
formula with `j < i`, and `erratum_propLaplacian_counterexample` refutes the printed `j ≤ i`
statement on a layer-normalized positive weight over `Fin 2` at degree `0`. See
`README.md#formalization-notes`.
-/

universe u

namespace Papers.arxiv_2310_10969

public section

/-! ### 5. Explicit coboundary and adjoint on full sequence complexes (Observation, Section 4.1) -/

private lemma cellAt_ext_cellList {V : Type u} [Fintype V] {n : ℤ}
    {σ τ : (fullSeqCellComplex V).CellAt n} (h : cellList σ = cellList τ) : σ = τ :=
  AbstractCellComplex.CellAt.ext h

private lemma removeCell_glueCell_self {V : Type u} [Fintype V] {m : ℕ}
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) (i : Fin (m + 1)) (a : V) :
    removeCell (glueCell σ i a) i = σ := by
  apply cellAt_ext_cellList
  rw [removeCell_val]
  have h1 : removeSeq (cellList (glueCell σ i a)) (i.cast (by rw [length_cellList_succ])) =
      removeSeq (glueSeq (cellList σ) (i.cast (by rw [length_cellList_length])) a)
        ⟨i.1, by rw [length_glueSeq, length_cellList_length]; exact i.2⟩ := by
    generalize_proofs hL hG
    have heq := glueCell_val σ i a
    revert hL
    rw [heq]
    intro hL
    rfl
  rw [h1]
  exact removeSeq_glueSeq_eq (cellList σ) (i.cast (by rw [length_cellList_length])) a
    ⟨i.1, by rw [length_glueSeq, length_cellList_length]; exact i.2⟩ rfl

private lemma fullSeq_kappa_eq_sum {V : Type u} [Fintype V] {m : ℕ}
    (τ : (fullSeqCellComplex V).CellAt (((m : ℤ) - 1) + 1))
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) :
    ((fullSeqCellComplex V).kappa τ.val σ.val : ℝ) =
      ∑ i : Fin (m + 1),
        by classical exact if removeCell τ i = σ then (-1 : ℝ) ^ (i : ℕ) else 0 := by
  classical
  have hτlen : (cellList τ).length = m + 1 := length_cellList_succ τ
  have hkap : (fullSeqCellComplex V).kappa τ.val σ.val = seqKappa (cellList τ) (cellList σ) := rfl
  rw [hkap, seqKappa_def, Int.cast_sum]
  refine Fintype.sum_equiv (finCongr hτlen) _ _ fun i ↦ ?_
  have heq_iff : (cellList τ).eraseIdx i.1 = cellList σ ↔ removeCell τ (finCongr hτlen i) = σ := by
    constructor
    · intro h; apply cellAt_ext_cellList; simpa [removeCell_val, removeSeq_def] using h
    · intro h; simpa [removeCell_val, removeSeq_def] using congrArg cellList h
  by_cases h : (cellList τ).eraseIdx i.1 = cellList σ
  · have h' : removeCell τ (Fin.cast hτlen i) = σ := by
      simpa [finCongr_apply] using heq_iff.mp h
    simp only [h, h', ↓reduceIte, Int.cast_pow, Int.cast_neg, Int.cast_one, finCongr_apply,
      Fin.val_cast]
  · have h' : removeCell τ (Fin.cast hτlen i) ≠ σ := fun hc ↦
      h (heq_iff.mpr (by simpa [finCongr_apply] using hc))
    simp only [h, h', ↓reduceIte, Int.cast_zero, finCongr_apply]

/-- Explicit coboundary formula `δ_n e_σ = ∑_{i=0}^{n+1} ∑_{a ∈ V} (-1)^i e_{σ^{+_i:a}}`
(Section 4.1). -/
theorem coboundaryOp_fullSeq_basisVec {V : Type u} [Fintype V]
    (w : PositiveCellWeight (fullSeqCellComplex V)) (m : ℕ)
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) :
    coboundaryOp (fullSeqCellComplex V) w ((m : ℤ) - 1) (((m : ℤ) - 1) + 1)
        (WeightedCochain.basisVec (w := w) σ) =
      ∑ i : Fin (m + 1), ∑ a : V,
        ((-1 : ℝ) ^ (i : ℕ)) • WeightedCochain.basisVec (w := w) (glueCell σ i a) := by
  classical
  rw [coboundaryOp_basisVec]
  simp_rw [fullSeq_kappa_eq_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1) × V ≃
      (fullSeqCellComplex V).CellAt (((m : ℤ) - 1) + 1) :=
    { toFun := fun p ↦ glueCell p.1 i p.2
      invFun := fun τ ↦
        (removeCell τ i, (cellList τ)[i.1]'(by rw [length_cellList_succ]; exact i.2))
      left_inv := fun p ↦ by
        apply Prod.ext
        · exact removeCell_glueCell_self p.1 i p.2
        · simpa [glueCell_val] using
            getElem_glueSeq_eq (cellList p.1) (i.cast (by rw [length_cellList_length])) p.2
      right_inv := fun τ ↦ by
        apply cellAt_ext_cellList
        rw [glueCell_val]
        have hτlen : (cellList τ).length = m + 1 := length_cellList_succ τ
        have h1 : glueSeq (cellList (removeCell τ i))
            (i.cast (by rw [length_cellList_length]))
            ((cellList τ)[i.1]'(by omega)) =
            glueSeq (removeSeq (cellList τ) (i.cast hτlen.symm))
              ⟨i.1, by rw [length_removeSeq]; omega⟩ ((cellList τ)[i.1]'(by omega)) := by
          generalize_proofs hL1 hL2 hL3
          have heq := removeCell_val τ i
          revert hL1
          rw [heq]
          intro hL1
          rfl
        rw [h1]
        exact (swapSeq_eq_glue_remove (cellList τ) (i.cast hτlen.symm)
          ((cellList τ)[i.1]'(by omega))).symm.trans
            (swapSeq_self (cellList τ) (i.cast hτlen.symm)) }
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_eq_single σ]
  · refine Finset.sum_congr rfl fun a _ ↦ by simp [e, removeCell_glueCell_self]
  · intro η _ hη
    exact Finset.sum_eq_zero fun a _ ↦ by simp [e, removeCell_glueCell_self, hη]
  · intro hmem; exact absurd (Finset.mem_univ σ) hmem

/-- Explicit adjoint formula
`δ_n^* e_τ = ∑_{i=0}^{n+1} (w(τ)/w(τ^{\times_i})) (-1)^i e_{τ^{\times_i}}` (Section 4.1). -/
theorem coboundaryOp_adjoint_fullSeq_basisVec {V : Type u} [Fintype V]
    (w : PositiveCellWeight (fullSeqCellComplex V)) (m : ℕ)
    (τ : (fullSeqCellComplex V).CellAt (((m : ℤ) - 1) + 1)) :
    ContinuousLinearMap.adjoint
        (coboundaryOp (fullSeqCellComplex V) w ((m : ℤ) - 1) (((m : ℤ) - 1) + 1))
        (WeightedCochain.basisVec (w := w) τ) =
      ∑ i : Fin (m + 1),
        ((w.weight τ.val / w.weight (removeCell τ i).val) * (-1 : ℝ) ^ (i : ℕ)) •
          WeightedCochain.basisVec (w := w) (removeCell τ i) := by
  classical
  rw [coboundaryOp_adjoint_basisVec]
  simp_rw [fullSeq_kappa_eq_sum, Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (removeCell τ i)]
  · simp
  · intro σ _ hσ; simp [Ne.symm hσ]
  · intro hmem; exact absurd (Finset.mem_univ (removeCell τ i)) hmem

/-! ### 6. General Hodge Laplacian formula (`prop:Laplacian`) and Erratum #1 counterexample -/

private lemma sum_fin_split_lt_eq_gt {M : Type*} [AddCommMonoid M] {n : ℕ}
    (i : Fin n) (g : Fin n → M) :
    ∑ j : Fin n, g j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1), g j) + g i +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1), g j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < i.1) g, add_assoc]
  congr 1
  have hmem : i ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < i.1) := by simp
  rw [← Finset.add_sum_erase _ _ hmem]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]; omega

private lemma neg_sum_sub_sum {M : Type*} [AddCommGroup M] {ι : Type*} [Fintype ι]
    (a b : ι → M) :
    -(∑ i, a i) - ∑ i, b i = ∑ i, (-a i + -b i) := by
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]

private lemma downLaplacian_fullSeq_basisVec {V : Type u} [Fintype V]
    (w : PositiveCellWeight (fullSeqCellComplex V)) (m : ℕ)
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) :
    downLaplacian (fullSeqCellComplex V) w ((m : ℤ) - 1)
        (WeightedCochain.basisVec (w := w) σ) =
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), ∑ a : V,
        ((-1 : ℝ) ^ (i.1 + j.1) * (w.weight σ.val / w.weight (removeCellPrev σ j).val)) •
          WeightedCochain.basisVec (w := w) (glueRemoveCell σ j i a)) +
      (∑ i : Fin m, ∑ a : V,
        (w.weight σ.val / w.weight (removeCellPrev σ i).val) •
          WeightedCochain.basisVec (w := w) (swapCell σ i a)) +
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i.1 < j.1), ∑ a : V,
        ((-1 : ℝ) ^ (i.1 + j.1) * (w.weight σ.val / w.weight (removeCellPrev σ j).val)) •
          WeightedCochain.basisVec (w := w) (glueRemoveCell σ j i a)) := by
  cases m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [downLaplacian_def, ContinuousLinearMap.comp_apply]
    have hempty : IsEmpty ((fullSeqCellComplex V).CellAt (((0 : ℕ) : ℤ) - 1 - 1)) :=
      ⟨fun c ↦ by have := cellList_dim_eq c; omega⟩
    have hzero : ContinuousLinearMap.adjoint
        (coboundaryOp (fullSeqCellComplex V) w (((0 : ℕ) : ℤ) - 1 - 1) (((0 : ℕ) : ℤ) - 1))
        (WeightedCochain.basisVec (w := w) σ) = 0 := by ext c; exact isEmptyElim c
    rw [hzero, map_zero]
  | succ k =>
    have hdeg2 : (((k + 1 : ℕ) : ℤ) - 1) = ((k : ℤ) - 1) + 1 := by omega
    have hdown :
        downLaplacian (fullSeqCellComplex V) w (((k + 1 : ℕ) : ℤ) - 1)
            (WeightedCochain.basisVec (w := w) σ) =
          ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), ∑ a : V,
            ((-1 : ℝ) ^ (i.1 + j.1) * (w.weight σ.val / w.weight (removeCellPrev σ j).val)) •
              WeightedCochain.basisVec (w := w) (glueRemoveCell σ j i a) := by
      have haux : ∀ {d : ℤ} (_ : d = ((k : ℤ) - 1) + 1) (τ : (fullSeqCellComplex V).CellAt d),
          downLaplacian (fullSeqCellComplex V) w d (WeightedCochain.basisVec (w := w) τ) =
            ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), ∑ a : V,
              ((-1 : ℝ) ^ (i.1 + j.1) *
                (w.weight τ.val /
                  w.weight (removeSeq (cellList τ)
                    (j.cast (by have := cellList_dim_eq τ; omega))))) •
                WeightedCochain.basisVec (w := w)
                  ⟨glueSeq (removeSeq (cellList τ)
                      (j.cast (by have := cellList_dim_eq τ; omega)))
                    (i.cast (by have := cellList_dim_eq τ; rw [length_removeSeq]; omega)) a,
                    by
                      rw [fullSeqCellComplex_dim, length_glueSeq, length_removeSeq]
                      have := cellList_dim_eq τ; omega⟩ := by
        rintro d rfl τ
        rw [downLaplacian_add_one, ContinuousLinearMap.comp_apply,
          coboundaryOp_adjoint_fullSeq_basisVec, map_sum]
        simp_rw [map_smul, coboundaryOp_fullSeq_basisVec, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun a _ ↦ ?_
        have hsign : (w.weight τ.val / w.weight (removeCell τ j).val) * (-1 : ℝ) ^ (j : ℕ) *
            (-1 : ℝ) ^ (i : ℕ) =
            (-1 : ℝ) ^ (i.1 + j.1) * (w.weight τ.val / w.weight (removeCell τ j).val) := by
          rw [pow_add]; ring
        have hrem_eq : (removeCell τ j).val =
            removeSeq (cellList τ) (j.cast (by rw [length_cellList_succ])) := removeCell_val τ j
        have hcell_eq :
            glueCell (removeCell τ j) i a =
              ⟨glueSeq (removeSeq (cellList τ) (j.cast (by rw [length_cellList_succ])))
                (i.cast (by rw [length_removeSeq, length_cellList_succ]; omega)) a,
                by
                  rw [fullSeqCellComplex_dim, length_glueSeq, length_removeSeq]
                  have := cellList_dim_eq τ; omega⟩ := by
          apply cellAt_ext_cellList
          rw [glueCell_val]
          change glueSeq (cellList (removeCell τ j)) _ a =
            glueSeq (removeSeq (cellList τ) _) _ a
          generalize_proofs p1 p2 p3
          have hr : cellList (removeCell τ j) = removeSeq (cellList τ) (j.cast p2) :=
            removeCell_val τ j
          revert p1
          rw [hr]
          intro p1
          rfl
        rw [hsign, hrem_eq, hcell_eq]
      have hres := haux hdeg2 σ
      rw [hres]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun a _ ↦ ?_
      have hcell :
          (⟨glueSeq
              (removeSeq (cellList σ) (j.cast (by rw [length_cellList_length])))
              (i.cast (by rw [length_removeSeq, length_cellList_length]; omega)) a,
            by
              rw [fullSeqCellComplex_dim, length_glueSeq, length_removeSeq]
              have := cellList_dim_eq σ; omega⟩ :
              (fullSeqCellComplex V).CellAt (((k + 1 : ℕ) : ℤ) - 1)) =
            glueRemoveCell σ j i a := by
        apply cellAt_ext_cellList
        change glueSeq (removeSeq (cellList σ) _) _ a = cellList (glueRemoveCell σ j i a)
        rw [glueRemoveCell_val]
        generalize_proofs p1 p2 p3
        have heq : cellList (removeCellPrev σ j) =
            removeSeq (cellList σ) (j.cast (by rw [length_cellList_length])) :=
          removeCellPrev_val σ j
        revert p3
        rw [heq]
        intro p3
        rfl
      have hrem :
          removeSeq (cellList σ) (j.cast (by rw [length_cellList_length])) =
            (removeCellPrev σ j).val := (removeCellPrev_val σ j).symm
      rw [hcell]
      have hwt : w.weight (removeSeq (cellList σ) (j.cast (by rw [length_cellList_length]))) =
          w.weight (removeCellPrev σ j).val := congrArg w.weight hrem
      rw [hwt]
    rw [hdown, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_fin_split_lt_eq_gt i]
    congr 1; congr 1
    simp only [glueRemoveCell_diag]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have heven : (-1 : ℝ) ^ (i.1 + i.1) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [heven, one_mul]

private lemma removeCell_glueCell_lt {V : Type u} [Fintype V] {m : ℕ}
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) (i j : Fin m) (a : V) (hji : j.1 ≤ i.1) :
    removeCell (glueCell σ i.succ a) j.castSucc = glueRemoveCell σ j i a := by
  apply cellAt_ext_cellList
  rw [removeCell_val, glueRemoveCell_val]
  have hlt : j.castSucc.1 < i.succ.1 := by simp; omega
  have hlen : (glueSeq (cellList σ) (i.succ.cast (by rw [length_cellList_length])) a).length =
      m + 1 := by rw [length_glueSeq, length_cellList_length]
  have h1 : removeSeq (cellList (glueCell σ i.succ a))
      (j.castSucc.cast (by rw [length_cellList_succ])) =
      removeSeq (glueSeq (cellList σ) (i.succ.cast (by rw [length_cellList_length])) a)
        ⟨j.castSucc.1, by rw [hlen]; exact j.castSucc.2⟩ := by
    generalize_proofs hL hG
    have heq := glueCell_val σ i.succ a
    revert hL
    rw [heq]
    intro hL
    rfl
  have h2 : glueSeq (cellList (removeCellPrev σ j))
      (i.cast (by rw [removeCellPrev_val, length_removeSeq, length_cellList_length]; omega)) a =
      glueSeq (removeSeq (cellList σ) (j.cast (by rw [length_cellList_length])))
        ⟨i.1, by rw [length_removeSeq, length_cellList_length]; omega⟩ a := by
    generalize_proofs hL hG
    have heq := removeCellPrev_val σ j
    revert hL
    rw [heq]
    intro hL
    rfl
  rw [h1, h2]
  exact removeSeq_glueSeq_lt (cellList σ) (i.succ.cast (by rw [length_cellList_length])) a
    ⟨j.castSucc.1, by rw [hlen]; exact j.castSucc.2⟩ hlt

private lemma removeCell_glueCell_gt {V : Type u} [Fintype V] {m : ℕ}
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) (i j : Fin m) (a : V) (hij : i.1 ≤ j.1) :
    removeCell (glueCell σ i.castSucc a) j.succ = glueRemoveCell σ j i a := by
  apply cellAt_ext_cellList
  rw [removeCell_val, glueRemoveCell_val]
  have hlt : i.castSucc.1 < j.succ.1 := by simp; omega
  have hlen : (glueSeq (cellList σ) (i.castSucc.cast (by rw [length_cellList_length])) a).length =
      m + 1 := by rw [length_glueSeq, length_cellList_length]
  have h1 : removeSeq (cellList (glueCell σ i.castSucc a))
      (j.succ.cast (by rw [length_cellList_succ])) =
      removeSeq (glueSeq (cellList σ) (i.castSucc.cast (by rw [length_cellList_length])) a)
        ⟨j.succ.1, by rw [hlen]; exact j.succ.2⟩ := by
    generalize_proofs hL hG
    have heq := glueCell_val σ i.castSucc a
    revert hL
    rw [heq]
    intro hL
    rfl
  have h2 : glueSeq (cellList (removeCellPrev σ j))
      (i.cast (by rw [removeCellPrev_val, length_removeSeq, length_cellList_length]; omega)) a =
      glueSeq (removeSeq (cellList σ) (j.cast (by rw [length_cellList_length])))
        ⟨i.1, by rw [length_removeSeq, length_cellList_length]; omega⟩ a := by
    generalize_proofs hL hG
    have heq := removeCellPrev_val σ j
    revert hL
    rw [heq]
    intro hL
    rfl
  rw [h1, h2]
  exact removeSeq_glueSeq_gt (cellList σ) (i.castSucc.cast (by rw [length_cellList_length])) a
    ⟨j.succ.1, by rw [hlen]; exact j.succ.2⟩ hlt

private lemma upLaplacian_fullSeq_basisVec {V : Type u} [Fintype V]
    (w : PositiveCellWeight (fullSeqCellComplex V)) (m : ℕ)
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) :
    upLaplacian (fullSeqCellComplex V) w ((m : ℤ) - 1)
        (WeightedCochain.basisVec (w := w) σ) =
      (∑ i : Fin (m + 1), ∑ a : V,
        (w.weight (glueCell σ i a).val / w.weight σ.val) •
          WeightedCochain.basisVec (w := w) σ) -
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), ∑ a : V,
        ((-1 : ℝ) ^ (i.1 + j.1) *
          (w.weight (glueCell σ i.succ a).val / w.weight (glueRemoveCell σ j i a).val)) •
          WeightedCochain.basisVec (w := w) (glueRemoveCell σ j i a)) -
      (∑ i : Fin m, ∑ a : V,
        (w.weight (glueCell σ i.castSucc a).val / w.weight (swapCell σ i a).val +
         w.weight (glueCell σ i.succ a).val / w.weight (swapCell σ i a).val) •
          WeightedCochain.basisVec (w := w) (swapCell σ i a)) -
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i.1 < j.1), ∑ a : V,
        ((-1 : ℝ) ^ (i.1 + j.1) *
          (w.weight (glueCell σ i.castSucc a).val / w.weight (glueRemoveCell σ j i a).val)) •
          WeightedCochain.basisVec (w := w) (glueRemoveCell σ j i a)) := by
  rw [upLaplacian_def, ContinuousLinearMap.comp_apply, coboundaryOp_fullSeq_basisVec, map_sum]
  simp_rw [map_sum, map_smul, coboundaryOp_adjoint_fullSeq_basisVec, Finset.smul_sum, smul_smul]
  let F : Fin (m + 1) → Fin (m + 1) →
      WeightedCochain (fullSeqCellComplex V) w ((m : ℤ) - 1) :=
    fun i j ↦ ∑ a : V,
      ((-1 : ℝ) ^ (i.1 + j.1) *
        (w.weight (glueCell σ i a).val / w.weight (removeCell (glueCell σ i a) j).val)) •
        WeightedCochain.basisVec (w := w) (removeCell (glueCell σ i a) j)
  have hF_eq :
      ∑ i : Fin (m + 1), ∑ a : V, ∑ j : Fin (m + 1),
        ((-1 : ℝ) ^ (i : ℕ) *
          ((w.weight (glueCell σ i a).val / w.weight (removeCell (glueCell σ i a) j).val) *
            (-1 : ℝ) ^ (j : ℕ))) •
          WeightedCochain.basisVec (w := w) (removeCell (glueCell σ i a) j) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), F i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1; rw [pow_add]; ring
  rw [hF_eq]
  have hsplit : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), F i j =
      (∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 < i.1), F i j) +
      (∑ i : Fin (m + 1), F i i) +
      (∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i.1 < j.1), F i j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ sum_fin_split_lt_eq_gt i (F i)
  rw [hsplit]
  have hdiag : ∑ i : Fin (m + 1), F i i =
      ∑ i : Fin (m + 1), ∑ a : V,
        (w.weight (glueCell σ i a).val / w.weight σ.val) •
          WeightedCochain.basisVec (w := w) σ := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have heven : (-1 : ℝ) ^ (i.1 + i.1) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [removeCell_glueCell_self, heven, one_mul]
  have hlt_sum :
      ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 < i.1), F i j =
        -(∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), ∑ a : V,
          ((-1 : ℝ) ^ (i.1 + j.1) *
            (w.weight (glueCell σ i.succ a).val / w.weight (glueRemoveCell σ j i a).val)) •
            WeightedCochain.basisVec (w := w) (glueRemoveCell σ j i a)) -
        (∑ i : Fin m, ∑ a : V,
          (w.weight (glueCell σ i.succ a).val / w.weight (swapCell σ i a).val) •
            WeightedCochain.basisVec (w := w) (swapCell σ i a)) := by
    rw [Fin.sum_univ_succ]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 < (0 : Fin (m + 1)).1),
        F 0 j = 0 := Finset.sum_eq_zero fun j hj ↦ by simp at hj
    rw [h0, zero_add, neg_sum_sub_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfilt :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 < i.succ.1), F i.succ j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ i.1), F i.succ j.castSucc := by
      refine Finset.sum_nbij' (fun j ↦ ⟨min j.1 (m - 1), by have := i.2; omega⟩)
        (fun j ↦ j.castSucc) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hj ⊢
        have := i.2; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
          Fin.val_succ] at hj ⊢; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hj
        ext; simp; have := i.2; omega
      · intro j hj
        ext; simp; have := j.2; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hj
        congr 1; ext; simp; have := i.2; omega
    rw [hfilt]
    have hmem : i ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ i.1) := by simp
    rw [← Finset.add_sum_erase _ _ hmem]
    have herase : (Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ i.1)).erase i =
        Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [herase, add_comm]
    have hpair : ∀ j : Fin m, j.1 ≤ i.1 →
        F i.succ j.castSucc =
          -(∑ a : V,
            ((-1 : ℝ) ^ (i.1 + j.1) *
              (w.weight (glueCell σ i.succ a).val / w.weight (glueRemoveCell σ j i a).val)) •
              WeightedCochain.basisVec (w := w) (glueRemoveCell σ j i a)) := fun j hj ↦ by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [removeCell_glueCell_lt σ i j a hj, ← neg_smul]
      congr 1
      have hexp : i.succ.1 + j.castSucc.1 = (i.1 + j.1) + 1 := by simp; omega
      rw [hexp, pow_succ]; ring
    congr 1
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hpair j (le_of_lt hj)
    · rw [hpair i le_rfl]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have heven : (-1 : ℝ) ^ (i.1 + i.1) = 1 := by rw [← two_mul, pow_mul]; norm_num
      rw [heven, one_mul, glueRemoveCell_diag]
  have hgt_sum :
      ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i.1 < j.1), F i j =
        -(∑ i : Fin m, ∑ a : V,
          (w.weight (glueCell σ i.castSucc a).val / w.weight (swapCell σ i a).val) •
            WeightedCochain.basisVec (w := w) (swapCell σ i a)) -
        (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i.1 < j.1), ∑ a : V,
          ((-1 : ℝ) ^ (i.1 + j.1) *
            (w.weight (glueCell σ i.castSucc a).val / w.weight (glueRemoveCell σ j i a).val)) •
            WeightedCochain.basisVec (w := w) (glueRemoveCell σ j i a)) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ (Fin.last m).1 < j.1),
        F (Fin.last m) j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last] at hj; omega
    rw [hlast, add_zero, neg_sum_sub_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfilt :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ i.castSucc.1 < j.1), F i.castSucc j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i.1 ≤ j.1), F i.castSucc j.succ := by
      refine Finset.sum_nbij' (fun j ↦ ⟨j.1 - 1, by have := j.2; have := i.2; omega⟩)
        (fun j ↦ j.succ) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hj ⊢; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
          Fin.val_succ] at hj ⊢; omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hj
        ext; simp; omega
      · intro j _; ext; simp
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hj
        congr 1; ext; simp; omega
    rw [hfilt]
    have hmem : i ∈ Finset.univ.filter (fun j : Fin m ↦ i.1 ≤ j.1) := by simp
    rw [← Finset.add_sum_erase _ _ hmem]
    have herase : (Finset.univ.filter (fun j : Fin m ↦ i.1 ≤ j.1)).erase i =
        Finset.univ.filter (fun j : Fin m ↦ i.1 < j.1) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [herase]
    have hpair : ∀ j : Fin m, i.1 ≤ j.1 →
        F i.castSucc j.succ =
          -(∑ a : V,
            ((-1 : ℝ) ^ (i.1 + j.1) *
              (w.weight (glueCell σ i.castSucc a).val / w.weight (glueRemoveCell σ j i a).val)) •
              WeightedCochain.basisVec (w := w) (glueRemoveCell σ j i a)) := fun j hj ↦ by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [removeCell_glueCell_gt σ i j a hj, ← neg_smul]
      congr 1
      have hexp : i.castSucc.1 + j.succ.1 = (i.1 + j.1) + 1 := by simp; omega
      rw [hexp, pow_succ]; ring
    congr 1
    · rw [hpair i le_rfl]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have heven : (-1 : ℝ) ^ (i.1 + i.1) = 1 := by rw [← two_mul, pow_mul]; norm_num
      rw [heven, one_mul, glueRemoveCell_diag]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hpair j (le_of_lt hj)
  rw [hdiag, hlt_sum, hgt_sum]
  have hcombine :
      ∑ i : Fin m, ∑ a : V,
        (w.weight (glueCell σ i.castSucc a).val / w.weight (swapCell σ i a).val +
         w.weight (glueCell σ i.succ a).val / w.weight (swapCell σ i a).val) •
          WeightedCochain.basisVec (w := w) (swapCell σ i a) =
      (∑ i : Fin m, ∑ a : V,
        (w.weight (glueCell σ i.castSucc a).val / w.weight (swapCell σ i a).val) •
          WeightedCochain.basisVec (w := w) (swapCell σ i a)) +
      (∑ i : Fin m, ∑ a : V,
        (w.weight (glueCell σ i.succ a).val / w.weight (swapCell σ i a).val) •
          WeightedCochain.basisVec (w := w) (swapCell σ i a)) := by
    simp_rw [add_smul, Finset.sum_add_distrib]
  rw [hcombine]
  abel

/-- Explicit Hodge Laplacian formula on a weighted full sequence complex (repaired statement of
`prop:Laplacian`, with strict bound `j < i` in the second sum). -/
theorem hodgeLaplacian_fullSeq_basisVec {V : Type u} [Fintype V]
    (w : PositiveCellWeight (fullSeqCellComplex V)) (m : ℕ)
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) :
    hodgeLaplacian (fullSeqCellComplex V) w ((m : ℤ) - 1)
        (WeightedCochain.basisVec (w := w) σ) =
      (∑ i : Fin (m + 1), ∑ a : V,
        (w.weight (glueCell σ i a).val / w.weight σ.val) •
          WeightedCochain.basisVec (w := w) σ) +
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), ∑ a : V,
        ((-1 : ℝ) ^ (i.1 + j.1) *
          (w.weight σ.val / w.weight (removeCellPrev σ j).val -
           w.weight (glueCell σ i.succ a).val / w.weight (glueRemoveCell σ j i a).val)) •
          WeightedCochain.basisVec (w := w) (glueRemoveCell σ j i a)) -
      (∑ i : Fin m, ∑ a : V,
        (w.weight (glueCell σ i.castSucc a).val / w.weight (swapCell σ i a).val +
         w.weight (glueCell σ i.succ a).val / w.weight (swapCell σ i a).val -
         w.weight σ.val / w.weight (removeCellPrev σ i).val) •
          WeightedCochain.basisVec (w := w) (swapCell σ i a)) +
      (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i.1 < j.1), ∑ a : V,
        ((-1 : ℝ) ^ (i.1 + j.1) *
          (w.weight σ.val / w.weight (removeCellPrev σ j).val -
           w.weight (glueCell σ i.castSucc a).val / w.weight (glueRemoveCell σ j i a).val)) •
          WeightedCochain.basisVec (w := w) (glueRemoveCell σ j i a)) := by
  rw [hodgeLaplacian_apply, upLaplacian_fullSeq_basisVec, downLaplacian_fullSeq_basisVec]
  simp_rw [mul_sub, sub_smul, Finset.sum_sub_distrib]
  abel

private noncomputable def erratumWeightFun : List (Fin 2) → ℝ
  | [] => 1
  | [_] => (1 : ℝ) / 2
  | [a, b] => ((2 * a.1 + b.1 + 1 : ℕ) : ℝ) / 10
  | σ => ((1 : ℝ) / 2) ^ σ.length

/-- A concrete strictly positive, layer-normalized weight function on `fullSeqCellComplex (Fin 2)`
used to refute the printed `j ≤ i` bound in `prop:Laplacian`. -/
noncomputable def erratumWeight : PositiveCellWeight (fullSeqCellComplex (Fin 2)) where
  weight := erratumWeightFun
  pos σ := by
    match σ with
    | [] => simp [erratumWeightFun]
    | [_] => simp [erratumWeightFun]
    | [_, _] => simp only [erratumWeightFun]; positivity
    | _ :: _ :: _ :: _ => simp only [erratumWeightFun]; positivity

/-- `erratumWeight` sums to `1` on every dimension layer `X_{m-1}` (`m : ℕ`). -/
theorem sum_erratumWeight_eq_one (m : ℕ) :
    ∑ σ : (fullSeqCellComplex (Fin 2)).CellAt ((m : ℤ) - 1), erratumWeight.weight σ.val = 1 := by
  rw [Fintype.sum_equiv (fullSeqCellLengthEquiv (Fin 2) m)
    (fun σ ↦ erratumWeight.weight σ.val)
    (fun f : Fin m → Fin 2 ↦ erratumWeight.weight (List.ofFn f))
    (fun σ ↦ by
      have h : σ.val = List.ofFn (fullSeqCellLengthEquiv (Fin 2) m σ) := by
        rw [← cellList_def, ← fullSeqCellLengthEquiv_symm_val (Fin 2) m,
          (fullSeqCellLengthEquiv (Fin 2) m).symm_apply_apply]
      exact congrArg erratumWeight.weight h)]
  match m with
  | 0 => simp [erratumWeight, erratumWeightFun]
  | 1 =>
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)) _ (fun _ : Fin 2 ↦ (1 : ℝ) / 2)
      (fun f ↦ by simp [List.ofFn_succ, erratumWeight, erratumWeightFun])]
    norm_num
  | 2 =>
    let e2 : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
      { toFun := fun f ↦ (f 0, f 1)
        invFun := fun p i ↦ if i = 0 then p.1 else p.2
        left_inv := fun _ ↦ by funext i; fin_cases i <;> rfl
        right_inv := fun _ ↦ by ext <;> rfl }
    rw [Fintype.sum_equiv e2 _ (fun p : Fin 2 × Fin 2 ↦ erratumWeight.weight [p.1, p.2])
      (fun _ ↦ by simp [e2, List.ofFn_succ]), Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, erratumWeight, erratumWeightFun]; norm_num
  | k + 3 =>
    have hconst : ∀ f : Fin (k + 3) → Fin 2,
        erratumWeight.weight (List.ofFn f) = ((1 : ℝ) / 2) ^ (k + 3) := fun f ↦ by
      have hlen : (List.ofFn f).length = k + 3 := List.length_ofFn
      rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_eq_add_one hlen) with ⟨a, l1, h1⟩
      have hlen1 : l1.length = k + 2 := by rw [h1] at hlen; simpa using hlen
      rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_eq_add_one hlen1) with ⟨b, l2, h2⟩
      have hlen2 : l2.length = k + 1 := by rw [h2] at hlen1; simpa using hlen1
      rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_eq_add_one hlen2) with ⟨c, l3, h3⟩
      have hlen3 : (a :: b :: c :: l3).length = k + 3 := by rw [← h3, ← h2, ← h1]; exact hlen
      rw [h1, h2, h3]
      change erratumWeightFun (a :: b :: c :: l3) = ((1 : ℝ) / 2) ^ (k + 3)
      simp only [erratumWeightFun, hlen3]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num

/-- Counterexample refuting the printed `j ≤ i` upper bound in `prop:Laplacian`
(`arXiv:2310.10969`): at `m = 1` (`n = 0`) and `σ = [0]` with the layer-normalized weight
`erratumWeight` on `Fin 2`, the printed formula with `j ≤ i` differs from
`hodgeLaplacian (fullSeqCellComplex (Fin 2)) erratumWeight 0 (basisVec σ)`. -/
theorem erratum_propLaplacian_counterexample :
    let σ : (fullSeqCellComplex (Fin 2)).CellAt (((1 : ℕ) : ℤ) - 1) :=
      ⟨[(0 : Fin 2)], by rw [fullSeqCellComplex_dim]; simp⟩
    hodgeLaplacian (fullSeqCellComplex (Fin 2)) erratumWeight (((1 : ℕ) : ℤ) - 1)
        (WeightedCochain.basisVec (w := erratumWeight) σ) ≠
      (∑ i : Fin 2, ∑ a : Fin 2,
        (erratumWeight.weight (glueCell σ i a).val / erratumWeight.weight σ.val) •
          WeightedCochain.basisVec (w := erratumWeight) σ) +
      (∑ i : Fin 1, ∑ j ∈ Finset.univ.filter (fun j : Fin 1 ↦ j.1 ≤ i.1), ∑ a : Fin 2,
        ((-1 : ℝ) ^ (i.1 + j.1) *
          (erratumWeight.weight σ.val / erratumWeight.weight (removeCellPrev σ j).val -
           erratumWeight.weight (glueCell σ i.succ a).val /
             erratumWeight.weight (glueRemoveCell σ j i a).val)) •
          WeightedCochain.basisVec (w := erratumWeight) (glueRemoveCell σ j i a)) -
      (∑ i : Fin 1, ∑ a : Fin 2,
        (erratumWeight.weight (glueCell σ i.castSucc a).val /
            erratumWeight.weight (swapCell σ i a).val +
         erratumWeight.weight (glueCell σ i.succ a).val /
            erratumWeight.weight (swapCell σ i a).val -
         erratumWeight.weight σ.val / erratumWeight.weight (removeCellPrev σ i).val) •
          WeightedCochain.basisVec (w := erratumWeight) (swapCell σ i a)) +
      (∑ i : Fin 1, ∑ j ∈ Finset.univ.filter (fun j : Fin 1 ↦ i.1 < j.1), ∑ a : Fin 2,
        ((-1 : ℝ) ^ (i.1 + j.1) *
          (erratumWeight.weight σ.val / erratumWeight.weight (removeCellPrev σ j).val -
           erratumWeight.weight (glueCell σ i.castSucc a).val /
             erratumWeight.weight (glueRemoveCell σ j i a).val)) •
          WeightedCochain.basisVec (w := erratumWeight) (glueRemoveCell σ j i a)) := by
  intro σ heq
  rw [hodgeLaplacian_fullSeq_basisVec erratumWeight 1 σ] at heq
  have hlt0 :
      ∑ i : Fin 1, ∑ j ∈ Finset.univ.filter (fun j : Fin 1 ↦ j.1 < i.1), ∑ a : Fin 2,
        ((-1 : ℝ) ^ (i.1 + j.1) *
          (erratumWeight.weight σ.val / erratumWeight.weight (removeCellPrev σ j).val -
           erratumWeight.weight (glueCell σ i.succ a).val /
             erratumWeight.weight (glueRemoveCell σ j i a).val)) •
          WeightedCochain.basisVec (w := erratumWeight) (glueRemoveCell σ j i a) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
  rw [hlt0] at heq
  have hdiff :
      ∑ i : Fin 1, ∑ j ∈ Finset.univ.filter (fun j : Fin 1 ↦ j.1 ≤ i.1), ∑ a : Fin 2,
        ((-1 : ℝ) ^ (i.1 + j.1) *
          (erratumWeight.weight σ.val / erratumWeight.weight (removeCellPrev σ j).val -
           erratumWeight.weight (glueCell σ i.succ a).val /
             erratumWeight.weight (glueRemoveCell σ j i a).val)) •
          WeightedCochain.basisVec (w := erratumWeight) (glueRemoveCell σ j i a) = 0 := by
    have h1 := add_right_cancel heq
    have h2 := sub_left_inj.mp h1
    exact (add_left_cancel h2).symm
  have hfilt1 : Finset.univ.filter (fun j : Fin 1 ↦ j.1 ≤ (0 : Fin 1).1) = Finset.univ := by
    ext j; simp
  rw [Fin.sum_univ_one, hfilt1, Fin.sum_univ_one, Fin.sum_univ_two] at hdiff
  have heval := congrArg (fun f ↦ f σ) hdiff
  simp only [WeightedCochain.add_apply, WeightedCochain.smul_apply, WeightedCochain.zero_apply,
    glueRemoveCell_diag] at heval
  have hswap0 : swapCell σ 0 0 = σ := by
    apply cellAt_ext_cellList; rw [swapCell_val]; simp [σ, cellList_def, swapSeq_def]
  have hswap1 : swapCell σ 0 1 ≠ σ := fun h ↦ by
    have hv := congrArg cellList h
    rw [swapCell_val] at hv
    simp [σ, cellList_def, swapSeq_def] at hv
  have hg10 : cellList (glueCell σ (0 : Fin 1).succ 0) = [0, 0] := by
    rw [glueCell_val]; simp [σ, cellList_def, glueSeq_def]
  have hr0 : cellList (removeCellPrev σ 0) = [] := by
    rw [removeCellPrev_val]; simp [σ, cellList_def, removeSeq_def]
  rw [hswap0, WeightedCochain.basisVec_apply_self,
    WeightedCochain.basisVec_apply_of_ne hswap1] at heval
  change ((-1 : ℝ) ^ (0 + 0) *
      (erratumWeight.weight (cellList σ) / erratumWeight.weight (cellList (removeCellPrev σ 0)) -
       erratumWeight.weight (cellList (glueCell σ (0 : Fin 1).succ 0)) /
         erratumWeight.weight (cellList σ))) * 1 + _ * 0 = 0 at heval
  rw [hg10, hr0] at heval
  simp [σ, cellList_def, erratumWeight, erratumWeightFun] at heval
  norm_num at heval

/-! ### 7. Hodge Laplacian for the independent vertices model (`cor:IndLaplacian`, `eigvec`) -/

/-- Unsplit form of the independent vertices Hodge Laplacian on basis cochains `e_σ`
(length `m`, dimension `m - 1`). -/
theorem hodgeLaplacian_indSeq_basisVec_sum_all {V : Type u} [Fintype V]
    (w : PositiveSeqWeight V) (m : ℕ)
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) :
    hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight ((m : ℤ) - 1)
        (WeightedCochain.basisVec (w := w.toCellWeight) σ) =
      (m + 1 : ℝ) • WeightedCochain.basisVec (w := w.toCellWeight) σ -
        ∑ i : Fin m, ∑ a : V,
          w.vertexWeight (fullSeqCellLengthEquiv V m σ i) •
            WeightedCochain.basisVec (w := w.toCellWeight) (swapCell σ i a) := by
  rw [hodgeLaplacian_fullSeq_basisVec]
  have hratio_glue : ∀ (i : Fin (m + 1)) (a : V),
      w.toCellWeight.weight (glueCell σ i a).val / w.toCellWeight.weight σ.val =
        w.vertexWeight a := fun i a ↦ by
    have hg : w.toCellWeight.weight (glueCell σ i a).val =
        w.vertexWeight a * w.toCellWeight.weight σ.val := by
      change w.toCellWeight.weight (cellList (glueCell σ i a)) =
        w.vertexWeight a * w.toCellWeight.weight (cellList σ)
      rw [glueCell_val, w.toCellWeight_glueSeq]
    rw [hg, mul_div_cancel_right₀ _ (ne_of_gt (w.toCellWeight.pos _))]
  have hratio_rem : ∀ (j : Fin m),
      w.toCellWeight.weight σ.val / w.toCellWeight.weight (removeCellPrev σ j).val =
        w.vertexWeight (fullSeqCellLengthEquiv V m σ j) := fun j ↦ by
    change w.toCellWeight.weight (cellList σ) /
      w.toCellWeight.weight (cellList (removeCellPrev σ j)) = _
    rw [removeCellPrev_val, fullSeqCellLengthEquiv_apply]
    have hmul := w.toCellWeight_removeSeq (cellList σ) (j.cast (by rw [length_cellList_length]))
    have hpos : w.toCellWeight.weight (removeSeq (cellList σ)
        (j.cast (by rw [length_cellList_length]))) ≠ 0 := ne_of_gt (w.toCellWeight.pos _)
    rw [← hmul, mul_div_cancel_right₀ _ hpos]; rfl
  have hratio_gr : ∀ (j i : Fin m) (k : Fin (m + 1)) (a : V),
      w.toCellWeight.weight (glueCell σ k a).val /
          w.toCellWeight.weight (glueRemoveCell σ j i a).val =
        w.vertexWeight (fullSeqCellLengthEquiv V m σ j) := fun j i k a ↦ by
    have h1 : w.toCellWeight.weight (glueCell σ k a).val =
        w.vertexWeight a * w.toCellWeight.weight σ.val := by
      change w.toCellWeight.weight (cellList (glueCell σ k a)) =
        w.vertexWeight a * w.toCellWeight.weight (cellList σ)
      rw [glueCell_val, w.toCellWeight_glueSeq]
    have h2 : w.toCellWeight.weight (glueRemoveCell σ j i a).val =
        w.vertexWeight a * w.toCellWeight.weight (removeCellPrev σ j).val := by
      change w.toCellWeight.weight (cellList (glueRemoveCell σ j i a)) =
        w.vertexWeight a * w.toCellWeight.weight (cellList (removeCellPrev σ j))
      rw [glueRemoveCell_val, w.toCellWeight_glueSeq]
    rw [h1, h2, mul_div_mul_left _ _ (ne_of_gt (w.pos a)), hratio_rem j]
  have hterm1 :
      ∑ i : Fin (m + 1), ∑ a : V,
        (w.toCellWeight.weight (glueCell σ i a).val / w.toCellWeight.weight σ.val) •
          WeightedCochain.basisVec (w := w.toCellWeight) σ =
      (m + 1 : ℝ) • WeightedCochain.basisVec (w := w.toCellWeight) σ := by
    simp_rw [hratio_glue, ← Finset.sum_smul, w.sum_eq_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one]
  have hterm2 :
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1), ∑ a : V,
        ((-1 : ℝ) ^ (i.1 + j.1) *
          (w.toCellWeight.weight σ.val / w.toCellWeight.weight (removeCellPrev σ j).val -
           w.toCellWeight.weight (glueCell σ i.succ a).val /
             w.toCellWeight.weight (glueRemoveCell σ j i a).val)) •
          WeightedCochain.basisVec (w := w.toCellWeight) (glueRemoveCell σ j i a) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun a _ ↦ by
      rw [hratio_rem j, hratio_gr j i i.succ a, sub_self, mul_zero, zero_smul]
  have hterm4 :
      ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i.1 < j.1), ∑ a : V,
        ((-1 : ℝ) ^ (i.1 + j.1) *
          (w.toCellWeight.weight σ.val / w.toCellWeight.weight (removeCellPrev σ j).val -
           w.toCellWeight.weight (glueCell σ i.castSucc a).val /
             w.toCellWeight.weight (glueRemoveCell σ j i a).val)) •
          WeightedCochain.basisVec (w := w.toCellWeight) (glueRemoveCell σ j i a) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun a _ ↦ by
      rw [hratio_rem j, hratio_gr j i i.castSucc a, sub_self, mul_zero, zero_smul]
  have hterm3 :
      ∑ i : Fin m, ∑ a : V,
        (w.toCellWeight.weight (glueCell σ i.castSucc a).val /
            w.toCellWeight.weight (swapCell σ i a).val +
         w.toCellWeight.weight (glueCell σ i.succ a).val /
            w.toCellWeight.weight (swapCell σ i a).val -
         w.toCellWeight.weight σ.val / w.toCellWeight.weight (removeCellPrev σ i).val) •
          WeightedCochain.basisVec (w := w.toCellWeight) (swapCell σ i a) =
      ∑ i : Fin m, ∑ a : V,
        w.vertexWeight (fullSeqCellLengthEquiv V m σ i) •
          WeightedCochain.basisVec (w := w.toCellWeight) (swapCell σ i a) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← glueRemoveCell_diag σ i a, hratio_gr i i i.castSucc a, hratio_gr i i i.succ a,
      hratio_rem i, add_sub_cancel_right]
  rw [hterm1, hterm2, hterm3, hterm4, add_zero, add_zero]

/-- Hodge Laplacian on basis cochains for the independent vertices model (`cor:IndLaplacian`),
valid for all `m : ℕ` (dimension `n = m - 1 ≥ -1`). -/
theorem hodgeLaplacian_indSeq_basisVec {V : Type u} [Fintype V] [DecidableEq V]
    (w : PositiveSeqWeight V) (m : ℕ)
    (σ : (fullSeqCellComplex V).CellAt ((m : ℤ) - 1)) :
    hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight ((m : ℤ) - 1)
        (WeightedCochain.basisVec (w := w.toCellWeight) σ) =
      ((m + 1 : ℝ) - ∑ i : Fin m, w.vertexWeight (fullSeqCellLengthEquiv V m σ i)) •
        WeightedCochain.basisVec (w := w.toCellWeight) σ -
      ∑ i : Fin m, ∑ a ∈ Finset.univ.erase (fullSeqCellLengthEquiv V m σ i),
        w.vertexWeight (fullSeqCellLengthEquiv V m σ i) •
          WeightedCochain.basisVec (w := w.toCellWeight) (swapCell σ i a) := by
  rw [hodgeLaplacian_indSeq_basisVec_sum_all]
  have hsplit :
      ∑ i : Fin m, ∑ a : V,
        w.vertexWeight (fullSeqCellLengthEquiv V m σ i) •
          WeightedCochain.basisVec (w := w.toCellWeight) (swapCell σ i a) =
      (∑ i : Fin m, w.vertexWeight (fullSeqCellLengthEquiv V m σ i)) •
        WeightedCochain.basisVec (w := w.toCellWeight) σ +
      ∑ i : Fin m, ∑ a ∈ Finset.univ.erase (fullSeqCellLengthEquiv V m σ i),
        w.vertexWeight (fullSeqCellLengthEquiv V m σ i) •
          WeightedCochain.basisVec (w := w.toCellWeight) (swapCell σ i a) := by
    rw [Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fullSeqCellLengthEquiv V m σ i)),
      swapCell_self]
  rw [hsplit, sub_smul]; abel

/-- At degree `n = -1`, the independent vertices Hodge Laplacian is the identity operator. -/
theorem hodgeLaplacian_indSeq_neg_one {V : Type u} [Fintype V] (w : PositiveSeqWeight V) :
    hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight (-1) =
      ContinuousLinearMap.id ℝ _ := by
  ext v σ
  conv_lhs => rw [WeightedCochain.eq_sum_smul_basisVec v]
  rw [map_sum, WeightedCochain.sum_apply]
  have hbasis : ∀ τ : (fullSeqCellComplex V).CellAt (-1),
      hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight (-1)
        (WeightedCochain.basisVec (w := w.toCellWeight) τ) =
      WeightedCochain.basisVec (w := w.toCellWeight) τ := fun τ ↦ by
    simpa using hodgeLaplacian_indSeq_basisVec_sum_all w 0 τ
  simp_rw [map_smul, hbasis]
  rw [← WeightedCochain.sum_apply, ← WeightedCochain.eq_sum_smul_basisVec v]; rfl

private lemma hodgeLaplacian_indSeq_basisVec_nat_sum_all {V : Type u} [Fintype V]
    (w : PositiveSeqWeight V) (n : ℕ) (σ : (fullSeqCellComplex V).CellAt (n : ℤ)) :
    hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight (n : ℤ)
        (WeightedCochain.basisVec (w := w.toCellWeight) σ) =
      (n + 2 : ℝ) • WeightedCochain.basisVec (w := w.toCellWeight) σ -
        ∑ i : Fin (n + 1), ∑ a : V,
          w.vertexWeight (fullSeqCellEquiv V n σ i) •
            WeightedCochain.basisVec (w := w.toCellWeight) (swapCellNat σ i a) := by
  have haux : ∀ {d : ℤ} (_ : d = ((n + 1 : ℕ) : ℤ) - 1)
      (τ : (fullSeqCellComplex V).CellAt d),
      hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight d
          (WeightedCochain.basisVec (w := w.toCellWeight) τ) =
        (n + 2 : ℝ) • WeightedCochain.basisVec (w := w.toCellWeight) τ -
          ∑ i : Fin (n + 1), ∑ a : V,
            w.vertexWeight ((cellList τ)[i.1]'(by have := cellList_dim_eq τ; omega)) •
              WeightedCochain.basisVec (w := w.toCellWeight)
                ⟨swapSeq (cellList τ) (i.cast (by have := cellList_dim_eq τ; omega)) a,
                  by rw [fullSeqCellComplex_dim, length_swapSeq]; exact cellList_dim_eq τ⟩ := by
    rintro d rfl τ
    have h := hodgeLaplacian_indSeq_basisVec_sum_all w (n + 1) τ
    have hc : (((n + 1 : ℕ) : ℝ) + 1) = (n + 2 : ℝ) := by push_cast; ring
    rw [hc] at h
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hcell :
        swapCell τ i a =
          ⟨swapSeq (cellList τ) (i.cast (by rw [length_cellList_length])) a,
            by rw [fullSeqCellComplex_dim, length_swapSeq]; exact cellList_dim_eq τ⟩ := by
      apply cellAt_ext_cellList; rw [swapCell_val]; rfl
    rw [fullSeqCellLengthEquiv_apply, hcell]
  have hd : (n : ℤ) = ((n + 1 : ℕ) : ℤ) - 1 := by omega
  rw [haux hd σ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hcell :
      (⟨swapSeq (cellList σ) (i.cast (by rw [length_cellList])) a,
        by rw [fullSeqCellComplex_dim, length_swapSeq]; exact cellList_dim_eq σ⟩ :
          (fullSeqCellComplex V).CellAt (n : ℤ)) = swapCellNat σ i a := by
    apply cellAt_ext_cellList; rw [swapCellNat_val]; rfl
  rw [fullSeqCellEquiv_apply, hcell]

/-- Hodge Laplacian on basis cochains for the independent vertices model at degree `n : ℕ`
(`cor:IndLaplacian`). -/
theorem hodgeLaplacian_indSeq_basisVec_nat {V : Type u} [Fintype V] [DecidableEq V]
    (w : PositiveSeqWeight V) (n : ℕ) (σ : (fullSeqCellComplex V).CellAt (n : ℤ)) :
    hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight (n : ℤ)
        (WeightedCochain.basisVec (w := w.toCellWeight) σ) =
      ((n + 2 : ℝ) - ∑ i : Fin (n + 1), w.vertexWeight (fullSeqCellEquiv V n σ i)) •
        WeightedCochain.basisVec (w := w.toCellWeight) σ -
      ∑ i : Fin (n + 1), ∑ a ∈ Finset.univ.erase (fullSeqCellEquiv V n σ i),
        w.vertexWeight (fullSeqCellEquiv V n σ i) •
          WeightedCochain.basisVec (w := w.toCellWeight) (swapCellNat σ i a) := by
  rw [hodgeLaplacian_indSeq_basisVec_nat_sum_all]
  have hsplit :
      ∑ i : Fin (n + 1), ∑ a : V,
        w.vertexWeight (fullSeqCellEquiv V n σ i) •
          WeightedCochain.basisVec (w := w.toCellWeight) (swapCellNat σ i a) =
      (∑ i : Fin (n + 1), w.vertexWeight (fullSeqCellEquiv V n σ i)) •
        WeightedCochain.basisVec (w := w.toCellWeight) σ +
      ∑ i : Fin (n + 1), ∑ a ∈ Finset.univ.erase (fullSeqCellEquiv V n σ i),
        w.vertexWeight (fullSeqCellEquiv V n σ i) •
          WeightedCochain.basisVec (w := w.toCellWeight) (swapCellNat σ i a) := by
    rw [Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fullSeqCellEquiv V n σ i)),
      swapCellNat_self]
  rw [hsplit, sub_smul]; abel

/-- Collapsed coordinate formula `(L_n v)(τ) = (n + 2) v(τ) - ∑_i ∑_y w_y v(τ^{±_i:y})` for the
independent vertices Hodge Laplacian. -/
theorem hodgeLaplacian_indSeq_apply_sum_all {V : Type u} [Fintype V]
    (w : PositiveSeqWeight V) (n : ℕ)
    (v : WeightedCochain (fullSeqCellComplex V) w.toCellWeight (n : ℤ))
    (τ : (fullSeqCellComplex V).CellAt (n : ℤ)) :
    hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight (n : ℤ) v τ =
      (n + 2 : ℝ) * v τ -
        ∑ i : Fin (n + 1), ∑ y : V, w.vertexWeight y * v (swapCellNat τ i y) := by
  conv_lhs => rw [WeightedCochain.eq_sum_smul_basisVec v]
  rw [map_sum, WeightedCochain.sum_apply]
  simp_rw [map_smul, WeightedCochain.smul_apply, hodgeLaplacian_indSeq_basisVec_nat_sum_all,
    WeightedCochain.sub_apply, WeightedCochain.smul_apply, WeightedCochain.sum_apply, mul_sub,
    Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single τ]
    · simp [mul_comm]
    · intro σ _ hσ; simp [WeightedCochain.basisVec_apply_of_ne hσ]
    · intro hmem; exact absurd (Finset.mem_univ τ) hmem
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let ψ : (fullSeqCellComplex V).CellAt (n : ℤ) × V ≃
        (fullSeqCellComplex V).CellAt (n : ℤ) × V :=
      { toFun := fun p ↦ (swapCellNat p.1 i p.2, fullSeqCellEquiv V n p.1 i)
        invFun := fun p ↦ (swapCellNat p.1 i p.2, fullSeqCellEquiv V n p.1 i)
        left_inv := fun _ ↦ by ext <;> simp
        right_inv := fun _ ↦ by ext <;> simp }
    have hprod1 :
        ∑ σ : (fullSeqCellComplex V).CellAt (n : ℤ), ∑ a : V,
          v σ * (w.vertexWeight (fullSeqCellEquiv V n σ i) *
            WeightedCochain.basisVec (w := w.toCellWeight) (swapCellNat σ i a) τ) =
        ∑ p : (fullSeqCellComplex V).CellAt (n : ℤ) × V,
          v p.1 * (w.vertexWeight (fullSeqCellEquiv V n p.1 i) *
            WeightedCochain.basisVec (w := w.toCellWeight) (swapCellNat p.1 i p.2) τ) :=
      (Fintype.sum_prod_type (fun p : (fullSeqCellComplex V).CellAt (n : ℤ) × V ↦
        v p.1 * (w.vertexWeight (fullSeqCellEquiv V n p.1 i) *
          WeightedCochain.basisVec (w := w.toCellWeight) (swapCellNat p.1 i p.2) τ))).symm
    simp_rw [WeightedCochain.smul_apply]
    rw [hprod1]
    have hψ :
        ∑ p : (fullSeqCellComplex V).CellAt (n : ℤ) × V,
          v p.1 * (w.vertexWeight (fullSeqCellEquiv V n p.1 i) *
            WeightedCochain.basisVec (w := w.toCellWeight) (swapCellNat p.1 i p.2) τ) =
        ∑ p : (fullSeqCellComplex V).CellAt (n : ℤ) × V,
          v (swapCellNat p.1 i p.2) * (w.vertexWeight p.2 *
            WeightedCochain.basisVec (w := w.toCellWeight) p.1 τ) := by
      refine (Fintype.sum_equiv ψ _ _ fun p ↦ ?_).symm; simp [ψ]
    rw [hψ, Fintype.sum_prod_type, Finset.sum_eq_single τ]
    · refine Finset.sum_congr rfl fun y _ ↦ by simp [mul_comm]
    · intro σ _ hσ
      exact Finset.sum_eq_zero fun y _ ↦ by simp [WeightedCochain.basisVec_apply_of_ne hσ]
    · intro hmem; exact absurd (Finset.mem_univ τ) hmem

/-- Coordinate evaluation formula (`eigvec`, Section 4.2) for the independent vertices Hodge
Laplacian on an arbitrary `n`-cochain `v`. -/
theorem hodgeLaplacian_indSeq_apply {V : Type u} [Fintype V] [DecidableEq V]
    (w : PositiveSeqWeight V) (n : ℕ)
    (v : WeightedCochain (fullSeqCellComplex V) w.toCellWeight (n : ℤ))
    (τ : (fullSeqCellComplex V).CellAt (n : ℤ)) :
    hodgeLaplacian (fullSeqCellComplex V) w.toCellWeight (n : ℤ) v τ =
      ((n + 2 : ℝ) - ∑ i : Fin (n + 1), w.vertexWeight (fullSeqCellEquiv V n τ i)) * v τ -
        ∑ i : Fin (n + 1), ∑ y ∈ Finset.univ.erase (fullSeqCellEquiv V n τ i),
          w.vertexWeight y * v (swapCellNat τ i y) := by
  rw [hodgeLaplacian_indSeq_apply_sum_all]
  have hsplit :
      ∑ i : Fin (n + 1), ∑ y : V, w.vertexWeight y * v (swapCellNat τ i y) =
      (∑ i : Fin (n + 1), w.vertexWeight (fullSeqCellEquiv V n τ i)) * v τ +
        ∑ i : Fin (n + 1), ∑ y ∈ Finset.univ.erase (fullSeqCellEquiv V n τ i),
          w.vertexWeight y * v (swapCellNat τ i y) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fullSeqCellEquiv V n τ i)),
      swapCellNat_self]
  rw [hsplit]; ring

end

end Papers.arxiv_2310_10969
