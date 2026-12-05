module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, "Solving
   high-dimensional Fokker-Planck equation with functional hierarchical tensor",
   arXiv:2312.07455, https://arxiv.org/abs/2312.07455. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_07455.Bipartition.Network

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Concrete FHT Witnesses and Bit-Interleaved Grid Bipartition

Formalization of explicit rank-1 (`rankOne`) and rank-2 (`rankTwoDiagonal`) hierarchical
tensor network constructions, concrete `d = 8` (`L = 3`, `n = 2`) non-vacuity and rank-separation
witnesses, and the multidimensional bit-interleaved grid bipartition equivalence from Section 4
of Xun Tang and Lexing Ying, *Solving high-dimensional Fokker-Planck equation with functional
hierarchical tensor*.

## Main declarations

* `Papers.arxiv_2312_07455.HierarchicalTensorNetwork.rankOne`,
  `Papers.arxiv_2312_07455.contractTensor_rankOne`,
  `Papers.arxiv_2312_07455.evalFHT_rankOne`: separable rank-1 FHT construction.
* `Papers.arxiv_2312_07455.HierarchicalTensorNetwork.rankTwoDiagonal`,
  `Papers.arxiv_2312_07455.contractTensor_rankTwoDiagonal`: rank-2 diagonal sum network.
* `Papers.arxiv_2312_07455.rankOneWitness3`, `Papers.arxiv_2312_07455.rankTwoWitness3`,
  `Papers.arxiv_2312_07455.rankTwoWitness3_unfold_rank_eq_two`: concrete `L = 3, d = 8`
  non-degenerate witnesses.
* `Papers.arxiv_2312_07455.binaryBitsEquiv`, `Papers.arxiv_2312_07455.bitInterleaveEquiv`,
  `Papers.arxiv_2312_07455.mem_dyadicBlock_bitInterleaveEquiv_iff`,
  `Papers.arxiv_2312_07455.bitInterleave_grid_witness_val`:
  Section 4 bit-interleaved grid bipartition and `8 × 8` (`Δ = 2, μ = 3`) witness.

## Source correspondence

* Section 2.2: `rankOne`, `rankTwoDiagonal`, `rankOneWitness3`, `rankTwoWitness3`.
* Section 4 (`main.tex` Figure 1): `binaryBitsEquiv`, `bitInterleaveEquiv`,
  `mem_dyadicBlock_bitInterleaveEquiv_iff`, `bitInterleave_grid_witness_val`,
  `bitInterleave_grid_witness_blocks`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_07455

section Witnesses

/-- Rank-1 separable hierarchical tensor network representing a product tensor
`∏ j, v j (I j)`. -/
def HierarchicalTensorNetwork.rankOne (L n : ℕ) (hL : 0 < L)
    (v : Fin (2 ^ L) → Fin n → ℝ) : HierarchicalTensorNetwork L n (fun _ _ ↦ 1) where
  hL := hL
  leafCore k i _ := v k i
  internalCore _ _ _ _ _ := 1
  rootCore _ _ := 1

private lemma dyadicBlock_leaf_singleton {L : ℕ} (hL : 0 < L) (k : Fin (2 ^ L)) :
    dyadicBlock L ((⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L).1 + 1)
      (Nat.sub_lt hL Nat.one_pos) (finCongr (by rw [Nat.sub_add_cancel hL]) k) = {k} := by
  ext j
  rw [mem_dyadicBlock_iff_div]
  have hl1 : (⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L).1 + 1 = L := Nat.sub_add_cancel hL
  have hdiv1 : L - ((⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L).1 + 1) = 0 := by omega
  simp only [hdiv1, pow_zero, Nat.div_one, Finset.mem_singleton, Fin.ext_iff,
    finCongr_apply, Fin.val_cast]

/-- Subtree vector of `rankOne` equals the product over the corresponding dyadic block. -/
theorem subtreeVec_rankOne {L n : ℕ} (hL : 0 < L) (v : Fin (2 ^ L) → Fin n → ℝ) :
    ∀ (m : ℕ) (l : Fin L), L - 1 - l.1 = m →
      ∀ (k : Fin (2 ^ (l.1 + 1))) (I : Fin (2 ^ L) → Fin n),
        (HierarchicalTensorNetwork.rankOne L n hL v).subtreeVec l k I 0 =
          ∏ j ∈ dyadicBlock L (l.1 + 1) l.2 k, v j (I j) := by
  intro m
  induction m with
  | zero =>
    intro l hm k I
    have hl_eq : l = ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ :=
      Fin.ext (by have := l.2; dsimp; omega)
    subst hl_eq
    let k' : Fin (2 ^ L) := finCongr (by rw [Nat.sub_add_cancel hL]) k
    have hkk' : k = finCongr (by rw [Nat.sub_add_cancel hL]) k' := by ext; simp [k']
    rw [hkk', (HierarchicalTensorNetwork.rankOne L n hL v).subtreeVec_leaf k' I 0,
      dyadicBlock_leaf_singleton hL k', Finset.prod_singleton]
    rfl
  | succ m ih =>
    intro l hm k I
    have hlt : l.1 + 1 < L := by have := l.2; omega
    let l' : Fin L := ⟨l.1 + 1, hlt⟩
    rw [(HierarchicalTensorNetwork.rankOne L n hL v).subtreeVec_step hlt k I 0]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [ih l' (by dsimp [l']; omega) (leftChild k) I,
      ih l' (by dsimp [l']; omega) (rightChild k) I]
    dsimp only [l']
    rw [← Finset.prod_union (disjoint_dyadicBlock_children (l := l.1 + 1) hlt k),
      ← dyadicBlock_eq_union_children (l := l.1 + 1) hlt k]
    simp [HierarchicalTensorNetwork.rankOne]

/-- Contraction of `rankOne L n hL v` equals the separable product tensor `∏ j, v j (I j)`. -/
theorem contractTensor_rankOne {L n : ℕ} (hL : 0 < L) (v : Fin (2 ^ L) → Fin n → ℝ)
    (I : Fin (2 ^ L) → Fin n) :
    (HierarchicalTensorNetwork.rankOne L n hL v).contractTensor I =
      ∏ j : Fin (2 ^ L), v j (I j) := by
  rw [HierarchicalTensorNetwork.contractTensor_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  rw [subtreeVec_rankOne hL v (L - 1) ⟨0, hL⟩ rfl 0 I,
    subtreeVec_rankOne hL v (L - 1) ⟨0, hL⟩ rfl 1 I,
    show (HierarchicalTensorNetwork.rankOne L n hL v).rootCore 0 0 = 1 from rfl,
    mul_one]
  change (∏ j ∈ dyadicBlock L 1 hL 0, v j (I j)) *
      (∏ j ∈ dyadicBlock L 1 hL 1, v j (I j)) = ∏ j : Fin (2 ^ L), v j (I j)
  rw [← Finset.prod_union (disjoint_dyadicBlock hL (by decide : (0 : Fin 2) ≠ 1))]
  have huniv : dyadicBlock L 1 hL 0 ∪ dyadicBlock L 1 hL 1 = Finset.univ := by
    have h1 := (dyadicBlock_zero L).symm.trans (dyadicBlock_eq_union_children hL ⟨0, by positivity⟩)
    have hL0 : leftChild (⟨0, by positivity⟩ : Fin (2 ^ 0)) = (0 : Fin 2) := Fin.ext (by simp)
    have hR0 : rightChild (⟨0, by positivity⟩ : Fin (2 ^ 0)) = (1 : Fin 2) := Fin.ext (by simp)
    exact (h1.trans (by rw [hL0, hR0])).symm
  rw [huniv]

/-- Functional hierarchical evaluation of `rankOne` equals the product of 1D combinations. -/
theorem evalFHT_rankOne {L n : ℕ} (hL : 0 < L) (ψ : Fin n → ℝ → ℝ)
    (v : Fin (2 ^ L) → Fin n → ℝ) (x : Fin (2 ^ L) → ℝ) :
    (HierarchicalTensorNetwork.rankOne L n hL v).evalFHT ψ x =
      ∏ j : Fin (2 ^ L), ∑ i : Fin n, v j i * ψ i (x j) := by
  rw [HierarchicalTensorNetwork.evalFHT_def,
    show (HierarchicalTensorNetwork.rankOne L n hL v).contractTensor =
      fun I ↦ ∏ j : Fin (2 ^ L), v j (I j) from funext (contractTensor_rankOne hL v)]
  exact functionalTensorEval_separable ψ v x

/-- Rank-2 diagonal sum network representing `(∏ j, a j (I j)) + (∏ j, b j (I j))`. -/
def HierarchicalTensorNetwork.rankTwoDiagonal (L : ℕ) (hL : 0 < L)
    (a b : Fin (2 ^ L) → Fin 2 → ℝ) : HierarchicalTensorNetwork L 2 (fun _ _ ↦ 2) where
  hL := hL
  leafCore k i θ := if θ.1 = 0 then a k i else b k i
  internalCore _ _ α β θ := if α.1 = θ.1 ∧ β.1 = θ.1 then 1 else 0
  rootCore α β := if α.1 = β.1 then 1 else 0

/-- Subtree vector of `rankTwoDiagonal` equals the `a`-product at `θ = 0` and `b`-product at
`θ = 1`. -/
theorem subtreeVec_rankTwoDiagonal {L : ℕ} (hL : 0 < L) (a b : Fin (2 ^ L) → Fin 2 → ℝ) :
    ∀ (m : ℕ) (l : Fin L), L - 1 - l.1 = m →
      ∀ (k : Fin (2 ^ (l.1 + 1))) (I : Fin (2 ^ L) → Fin 2) (θ : Fin 2),
        (HierarchicalTensorNetwork.rankTwoDiagonal L hL a b).subtreeVec l k I θ =
          if θ.1 = 0 then ∏ j ∈ dyadicBlock L (l.1 + 1) l.2 k, a j (I j)
          else ∏ j ∈ dyadicBlock L (l.1 + 1) l.2 k, b j (I j) := by
  intro m
  induction m with
  | zero =>
    intro l hm k I θ
    have hl_eq : l = ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ :=
      Fin.ext (by have := l.2; dsimp; omega)
    subst hl_eq
    let k' : Fin (2 ^ L) := finCongr (by rw [Nat.sub_add_cancel hL]) k
    have hkk' : k = finCongr (by rw [Nat.sub_add_cancel hL]) k' := by ext; simp [k']
    rw [hkk', (HierarchicalTensorNetwork.rankTwoDiagonal L hL a b).subtreeVec_leaf k' I θ,
      dyadicBlock_leaf_singleton hL k', Finset.prod_singleton, Finset.prod_singleton]
    rfl
  | succ m ih =>
    intro l hm k I θ
    have hlt : l.1 + 1 < L := by have := l.2; omega
    let l' : Fin L := ⟨l.1 + 1, hlt⟩
    rw [(HierarchicalTensorNetwork.rankTwoDiagonal L hL a b).subtreeVec_step hlt k I θ]
    simp only [Fin.sum_univ_two]
    rw [ih l' (by dsimp [l']; omega) (leftChild k) I 0,
      ih l' (by dsimp [l']; omega) (leftChild k) I 1,
      ih l' (by dsimp [l']; omega) (rightChild k) I 0,
      ih l' (by dsimp [l']; omega) (rightChild k) I 1]
    dsimp only [l', HierarchicalTensorNetwork.rankTwoDiagonal]
    rw [dyadicBlock_eq_union_children (l := l.1 + 1) hlt k,
      Finset.prod_union (disjoint_dyadicBlock_children (l := l.1 + 1) hlt k),
      Finset.prod_union (disjoint_dyadicBlock_children (l := l.1 + 1) hlt k)]
    fin_cases θ <;> simp

/-- Contraction of `rankTwoDiagonal` equals `(∏ j, a j (I j)) + (∏ j, b j (I j))`. -/
theorem contractTensor_rankTwoDiagonal {L : ℕ} (hL : 0 < L)
    (a b : Fin (2 ^ L) → Fin 2 → ℝ) (I : Fin (2 ^ L) → Fin 2) :
    (HierarchicalTensorNetwork.rankTwoDiagonal L hL a b).contractTensor I =
      (∏ j : Fin (2 ^ L), a j (I j)) + (∏ j : Fin (2 ^ L), b j (I j)) := by
  rw [HierarchicalTensorNetwork.contractTensor_def]
  simp only [Fin.sum_univ_two]
  rw [subtreeVec_rankTwoDiagonal hL a b (L - 1) ⟨0, hL⟩ rfl 0 I 0,
    subtreeVec_rankTwoDiagonal hL a b (L - 1) ⟨0, hL⟩ rfl 0 I 1,
    subtreeVec_rankTwoDiagonal hL a b (L - 1) ⟨0, hL⟩ rfl 1 I 0,
    subtreeVec_rankTwoDiagonal hL a b (L - 1) ⟨0, hL⟩ rfl 1 I 1]
  dsimp [HierarchicalTensorNetwork.rankTwoDiagonal]
  have huniv : dyadicBlock L 1 hL 0 ∪ dyadicBlock L 1 hL 1 = Finset.univ := by
    have h1 := (dyadicBlock_zero L).symm.trans (dyadicBlock_eq_union_children hL ⟨0, by positivity⟩)
    have hL0 : leftChild (⟨0, by positivity⟩ : Fin (2 ^ 0)) = (0 : Fin 2) := Fin.ext (by simp)
    have hR0 : rightChild (⟨0, by positivity⟩ : Fin (2 ^ 0)) = (1 : Fin 2) := Fin.ext (by simp)
    exact (h1.trans (by rw [hL0, hR0])).symm
  have hpa := Finset.prod_union (f := fun j ↦ a j (I j))
    (disjoint_dyadicBlock hL (by decide : (0 : Fin 2) ≠ 1))
  have hpb := Finset.prod_union (f := fun j ↦ b j (I j))
    (disjoint_dyadicBlock hL (by decide : (0 : Fin 2) ≠ 1))
  rw [huniv] at hpa hpb
  simp only [mul_one, mul_zero, add_zero, zero_add]
  change (∏ j ∈ dyadicBlock L 1 hL 0, a j (I j)) *
      (∏ j ∈ dyadicBlock L 1 hL 1, a j (I j)) +
    (∏ j ∈ dyadicBlock L 1 hL 0, b j (I j)) *
      (∏ j ∈ dyadicBlock L 1 hL 1, b j (I j)) = _
  rw [← hpa, ← hpb]

/-- Concrete non-degenerate `d = 8` (`L = 3`), `n = 2`, rank-1 witness. -/
def rankOneWitness3 : HierarchicalTensorNetwork 3 2 (fun _ _ ↦ 1) :=
  HierarchicalTensorNetwork.rankOne 3 2 (by decide)
    (fun j i ↦ if i = 0 then 1 else (j.1 : ℝ) + 2)

/-- Parameter count of `rankOneWitness3` is `23 < 2 ^ 8`. -/
theorem rankOneWitness3_paramCount : rankOneWitness3.paramCount = 23 := by
  decide

/-- Concrete non-degenerate `d = 8` (`L = 3`), `n = 2`, rank-2 correlated witness. -/
def rankTwoWitness3 : HierarchicalTensorNetwork 3 2 (fun _ _ ↦ 2) :=
  HierarchicalTensorNetwork.rankTwoDiagonal 3 (by decide)
    (fun _ i ↦ if i = 0 then 1 else 0)
    (fun _ i ↦ if i = 1 then 1 else 0)

/-- Parameter count of `rankTwoWitness3` is `84 < 2 ^ 8`. -/
theorem rankTwoWitness3_paramCount : rankTwoWitness3.paramCount = 84 := by
  decide

/-- Exact root bipartition unfolding rank of `rankTwoWitness3` is `2` (strictly greater than
`1`). -/
theorem rankTwoWitness3_unfold_rank_eq_two :
    (bipartitionUnfold (dyadicBlock 3 1 (by decide) 0)
      rankTwoWitness3.contractTensor).rank = 2 := by
  apply le_antisymm
  · exact rankTwoWitness3.rank_bipartitionUnfold_contractTensor_le ⟨0, by decide⟩ 0
  · let S := dyadicBlock 3 1 (by decide) 0
    let M := bipartitionUnfold S rankTwoWitness3.contractTensor
    let u0 : S → Fin 2 := fun _ ↦ 0
    let u1 : S → Fin 2 := fun _ ↦ 1
    let v0 : (Sᶜ : Finset (Fin 8)) → Fin 2 := fun _ ↦ 0
    let v1 : (Sᶜ : Finset (Fin 8)) → Fin 2 := fun _ ↦ 1
    have hj4 : (4 : Fin 8) ∉ S := by decide
    have hj0 : (0 : Fin 8) ∈ S := by decide
    have h00 : M u0 v0 = 1 := by
      dsimp [M]
      change (HierarchicalTensorNetwork.rankTwoDiagonal 3 (by decide) _ _).contractTensor _ = 1
      rw [contractTensor_rankTwoDiagonal (by decide)]
      simp [u0, v0, glueSubvec_def]
    have h01 : M u0 v1 = 0 := by
      dsimp [M]
      change (HierarchicalTensorNetwork.rankTwoDiagonal 3 (by decide) _ _).contractTensor _ = 0
      rw [contractTensor_rankTwoDiagonal (by decide)]
      have h1 : (∏ j : Fin 8, if glueSubvec S u0 v1 j = 0 then (1 : ℝ) else 0) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ (4 : Fin 8))
        rw [glueSubvec_of_not_mem S u0 v1 hj4]; simp [v1]
      have h2 : (∏ j : Fin 8, if glueSubvec S u0 v1 j = 1 then (1 : ℝ) else 0) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 8))
        rw [glueSubvec_of_mem S u0 v1 hj0]; simp [u0]
      change (∏ j : Fin 8, if glueSubvec S u0 v1 j = 0 then (1 : ℝ) else 0) +
        (∏ j : Fin 8, if glueSubvec S u0 v1 j = 1 then (1 : ℝ) else 0) = 0
      rw [h1, h2, add_zero]
    have h10 : M u1 v0 = 0 := by
      dsimp [M]
      change (HierarchicalTensorNetwork.rankTwoDiagonal 3 (by decide) _ _).contractTensor _ = 0
      rw [contractTensor_rankTwoDiagonal (by decide)]
      have h1 : (∏ j : Fin 8, if glueSubvec S u1 v0 j = 0 then (1 : ℝ) else 0) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 8))
        rw [glueSubvec_of_mem S u1 v0 hj0]; simp [u1]
      have h2 : (∏ j : Fin 8, if glueSubvec S u1 v0 j = 1 then (1 : ℝ) else 0) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ (4 : Fin 8))
        rw [glueSubvec_of_not_mem S u1 v0 hj4]; simp [v0]
      change (∏ j : Fin 8, if glueSubvec S u1 v0 j = 0 then (1 : ℝ) else 0) +
        (∏ j : Fin 8, if glueSubvec S u1 v0 j = 1 then (1 : ℝ) else 0) = 0
      rw [h1, h2, add_zero]
    have h11 : M u1 v1 = 1 := by
      dsimp [M]
      change (HierarchicalTensorNetwork.rankTwoDiagonal 3 (by decide) _ _).contractTensor _ = 1
      rw [contractTensor_rankTwoDiagonal (by decide)]
      simp [u1, v1, glueSubvec_def]
    let c : Fin 2 → (↥S → Fin 2) → ℝ :=
      ![M.mulVecLin (Pi.single v0 1), M.mulVecLin (Pi.single v1 1)]
    have hlin : LinearIndependent ℝ c := by
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      have ha0 := congrFun ha u0
      have ha1 := congrFun ha u1
      simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h00, h01, h10, h11] at ha0 ha1
      fin_cases i <;> dsimp at * <;> linarith
    have hspan_le : Submodule.span ℝ (Set.range c) ≤ LinearMap.range M.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ⟨Pi.single v0 1, rfl⟩
      · exact ⟨Pi.single v1 1, rfl⟩
    have hle : 2 ≤ Module.finrank ℝ (LinearMap.range M.mulVecLin) := by
      have hspan := finrank_span_eq_card hlin
      simp only [Fintype.card_fin] at hspan
      exact hspan.symm.trans_le (Submodule.finrank_mono hspan_le)
    exact hle

end Witnesses

section BitInterleavedGrid

/-- Convert a length-`L` MSB-first bit tuple `b : Fin L → Fin 2` to its natural number value
in `[0, 2 ^ L)`. -/
def bitTupleToNat (L : ℕ) (b : Fin L → Fin 2) : ℕ :=
  ∑ p : Fin L, b p * 2 ^ (L - 1 - p.1)

/-- Extract the length-`L` MSB-first bit tuple of `x : ℕ`. -/
def natToBitTuple (L : ℕ) (x : ℕ) (p : Fin L) : Fin 2 :=
  ⟨(x / 2 ^ (L - 1 - p.1)) % 2, Nat.mod_lt _ (by decide)⟩

private lemma bitTupleToNat_succ (L : ℕ) (b : Fin (L + 1) → Fin 2) :
    bitTupleToNat (L + 1) b = (b 0).1 * 2 ^ L + bitTupleToNat L (fun p ↦ b p.succ) := by
  simp only [bitTupleToNat, Fin.sum_univ_succ, Fin.val_zero, Nat.add_sub_cancel,
    Nat.sub_zero, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [show L - (p.1 + 1) = L - 1 - p.1 by omega]

/-- `bitTupleToNat L b` lies strictly below `2 ^ L`. -/
theorem bitTupleToNat_lt (L : ℕ) (b : Fin L → Fin 2) :
    bitTupleToNat L b < 2 ^ L := by
  induction L with
  | zero => simp [bitTupleToNat]
  | succ L ih =>
    rw [bitTupleToNat_succ]
    have hb0 : (b 0).1 < 2 := (b 0).2
    have hrest : bitTupleToNat L (fun p ↦ b p.succ) < 2 ^ L := ih _
    rw [pow_succ']
    nlinarith

/-- Extracting bits after `bitTupleToNat` recovers the bit tuple `b`. -/
theorem natToBitTuple_bitTupleToNat (L : ℕ) (b : Fin L → Fin 2) :
    natToBitTuple L (bitTupleToNat L b) = b := by
  induction L with
  | zero => ext p; exact Fin.elim0 p
  | succ L ih =>
    ext p
    rw [bitTupleToNat_succ]
    have hrest : bitTupleToNat L (fun q ↦ b q.succ) < 2 ^ L := bitTupleToNat_lt L _
    refine Fin.cases ?_ ?_ p
    · simp only [natToBitTuple, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos L), Nat.div_eq_of_lt hrest,
        zero_add, Nat.mod_eq_of_lt (b 0).2]
    · intro q
      simp only [natToBitTuple, Fin.val_succ]
      rw [show L + 1 - 1 - (q.1 + 1) = L - 1 - q.1 by omega]
      have hsplit : L = (L - 1 - q.1) + (q.1 + 1) := by have := q.2; omega
      have hdiv : ((b 0).1 * 2 ^ L + bitTupleToNat L (fun j ↦ b j.succ)) / 2 ^ (L - 1 - q.1) =
          (b 0).1 * 2 ^ (q.1 + 1) + bitTupleToNat L (fun j ↦ b j.succ) / 2 ^ (L - 1 - q.1) := by
        conv_lhs => lhs; lhs; rhs; rw [hsplit, pow_add, mul_comm]
        rw [← mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
          Nat.add_comm]
      rw [hdiv, show (b 0).1 * 2 ^ (q.1 + 1) = 2 * ((b 0).1 * 2 ^ q.1) by rw [pow_succ']; ring,
        Nat.mul_add_mod]
      exact congrArg Fin.val (congrFun (ih (fun j ↦ b j.succ)) q)

/-- `bitTupleToNat` recovers `x` from `natToBitTuple L x` when `x < 2 ^ L`. -/
theorem bitTupleToNat_natToBitTuple (L : ℕ) {x : ℕ} (hx : x < 2 ^ L) :
    bitTupleToNat L (natToBitTuple L x) = x := by
  induction L generalizing x with
  | zero => simp only [pow_zero] at hx; simp [bitTupleToNat]; omega
  | succ L ih =>
    rw [bitTupleToNat_succ]
    have hq_lt : x / 2 ^ L < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos L), ← pow_succ']
      exact hx
    have h0 : (natToBitTuple (L + 1) x 0).1 = x / 2 ^ L := by
      simp [natToBitTuple, Nat.mod_eq_of_lt hq_lt]
    have hsucc : (fun p : Fin L ↦ natToBitTuple (L + 1) x p.succ) =
        natToBitTuple L (x % 2 ^ L) := by
      ext p
      simp only [natToBitTuple, Fin.val_succ]
      rw [show L + 1 - 1 - (p.1 + 1) = L - 1 - p.1 by omega]
      have hsplit : L = (L - 1 - p.1) + (p.1 + 1) := by have := p.2; omega
      have hdecomp : x = 2 ^ L * (x / 2 ^ L) + x % 2 ^ L := (Nat.div_add_mod x (2 ^ L)).symm
      have hdiv : x / 2 ^ (L - 1 - p.1) =
          2 ^ (p.1 + 1) * (x / 2 ^ L) + (x % 2 ^ L) / 2 ^ (L - 1 - p.1) := by
        conv_lhs => lhs; rw [hdecomp]
        conv_lhs => lhs; lhs; lhs; rw [hsplit, pow_add]
        rw [mul_assoc, mul_comm (2 ^ (L - 1 - p.1)), Nat.add_comm,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_comm]
      rw [hdiv, show 2 ^ (p.1 + 1) * (x / 2 ^ L) = 2 * (2 ^ p.1 * (x / 2 ^ L)) by
        rw [pow_succ']; ring, Nat.mul_add_mod]
    rw [h0, hsucc, ih (Nat.mod_lt x (Nat.two_pow_pos L)), mul_comm, Nat.div_add_mod]

/-- Canonical MSB-first binary representation equivalence `Fin (2 ^ L) ≃ (Fin L → Fin 2)`. -/
def binaryBitsEquiv (L : ℕ) : Fin (2 ^ L) ≃ (Fin L → Fin 2) where
  toFun j := natToBitTuple L j.1
  invFun b := ⟨bitTupleToNat L b, bitTupleToNat_lt L b⟩
  left_inv j := Fin.ext (bitTupleToNat_natToBitTuple L j.2)
  right_inv b := natToBitTuple_bitTupleToNat L b

/-- Prefix-bit agreement of `binaryBitsEquiv`: the top `a` bits of an `(a + b)`-bit number `x`
equal the `a` bits of `x / 2 ^ b`. -/
theorem binaryBitsEquiv_add_prefix (a b : ℕ) (x : ℕ) (hx : x < 2 ^ (a + b)) (p : Fin a) :
    binaryBitsEquiv (a + b) ⟨x, hx⟩ ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.le_add_right a b)⟩ =
      binaryBitsEquiv a ⟨x / 2 ^ b, by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
        exact hx⟩ p := by
  ext
  simp only [binaryBitsEquiv, Equiv.coe_fn_mk, natToBitTuple]
  have hsub : a + b - 1 - p.1 = b + (a - 1 - p.1) := by have := p.2; omega
  rw [hsub, pow_add, ← Nat.div_div_eq_div_mul]

/-- Characterization of dyadic blocks via MSB-first binary prefixes (`\eqref{eqn: bipartition}`):
`j ∈ dyadicBlock L l hl k` iff the first `l` binary bits of `j` equal the `l` bits of `k`. -/
theorem mem_dyadicBlock_iff_binaryBits {L l : ℕ} (hl : l ≤ L) (k : Fin (2 ^ l))
    (j : Fin (2 ^ L)) :
    j ∈ dyadicBlock L l hl k ↔
      ∀ p : Fin l,
        binaryBitsEquiv L j ⟨p.1, Nat.lt_of_lt_of_le p.2 hl⟩ = binaryBitsEquiv l k p := by
  rw [mem_dyadicBlock_iff_div]
  have hL : L = l + (L - l) := (Nat.add_sub_of_le hl).symm
  have hj_lt : j.1 < 2 ^ (l + (L - l)) := hL ▸ j.2
  have hdiv_lt : j.1 / 2 ^ (L - l) < 2 ^ l := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← hL]
    exact j.2
  have hpref (p : Fin l) :
      binaryBitsEquiv (l + (L - l)) ⟨j.1, hj_lt⟩
        ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.le_add_right l (L - l))⟩ =
        binaryBitsEquiv L j ⟨p.1, Nat.lt_of_lt_of_le p.2 hl⟩ := by
    ext
    simp only [binaryBitsEquiv, Equiv.coe_fn_mk, natToBitTuple]
    rw [show l + (L - l) - 1 - p.1 = L - 1 - p.1 by omega]
  constructor
  · intro hdiv p
    have hp := binaryBitsEquiv_add_prefix l (L - l) j.1 hj_lt p
    rw [← hpref p, hp]
    exact congrArg (fun x ↦ binaryBitsEquiv l x p) (Fin.ext hdiv)
  · intro hbits
    have hbin : binaryBitsEquiv l ⟨j.1 / 2 ^ (L - l), hdiv_lt⟩ = binaryBitsEquiv l k := by
      ext p
      have hp := binaryBitsEquiv_add_prefix l (L - l) j.1 hj_lt p
      rw [← hp, hpref p, hbits p]
    exact congrArg Fin.val ((binaryBitsEquiv l).injective hbin)

/-- Bit-interleaving equivalence `Fin Δ → Fin (2 ^ μ) ≃ Fin (2 ^ (μ * Δ))` ordering bits from
most-significant to least-significant grid resolution scale (`s = 0, ..., μ - 1`) and across
axes `δ = 0, ..., Δ - 1` (`main.tex` Section 4). -/
def bitInterleaveEquiv (Δ μ : ℕ) : (Fin Δ → Fin (2 ^ μ)) ≃ Fin (2 ^ (μ * Δ)) :=
  (Equiv.piCongrRight fun _ ↦ binaryBitsEquiv μ)
    |>.trans (Equiv.curry _ _ _).symm
    |>.trans (Equiv.piCongrLeft' (fun _ ↦ Fin 2) (Equiv.prodComm (Fin Δ) (Fin μ)))
    |>.trans (Equiv.piCongrLeft' (fun _ ↦ Fin 2) finProdFinEquiv)
    |>.trans (binaryBitsEquiv (μ * Δ)).symm

/-- Bit `(s, δ)` of `bitInterleaveEquiv Δ μ u` equals bit `s` of axis coordinate `u δ`. -/
@[simp]
theorem binaryBitsEquiv_bitInterleaveEquiv (Δ μ : ℕ) (u : Fin Δ → Fin (2 ^ μ))
    (s : Fin μ) (δ : Fin Δ) :
    binaryBitsEquiv (μ * Δ) (bitInterleaveEquiv Δ μ u) (finProdFinEquiv (s, δ)) =
      binaryBitsEquiv μ (u δ) s := by
  simp [bitInterleaveEquiv]

/-- Pullback of a dyadic bipartition block under bit-interleaving: `bitInterleaveEquiv Δ μ u`
lies in `dyadicBlock (μ * Δ) l hl k` iff every `(s, δ)` with `s.1 * Δ + δ.1 < l` matches the
corresponding bit of `k`. -/
theorem mem_dyadicBlock_bitInterleaveEquiv_iff {Δ μ l : ℕ} (hl : l ≤ μ * Δ)
    (k : Fin (2 ^ l)) (u : Fin Δ → Fin (2 ^ μ)) :
    bitInterleaveEquiv Δ μ u ∈ dyadicBlock (μ * Δ) l hl k ↔
      ∀ (s : Fin μ) (δ : Fin Δ) (hsδ : s.1 * Δ + δ.1 < l),
        binaryBitsEquiv μ (u δ) s = binaryBitsEquiv l k ⟨s.1 * Δ + δ.1, hsδ⟩ := by
  rw [mem_dyadicBlock_iff_binaryBits]
  constructor
  · intro h s δ hsδ
    have h1 := h ⟨s.1 * Δ + δ.1, hsδ⟩
    have hidx : (⟨s.1 * Δ + δ.1, Nat.lt_of_lt_of_le hsδ hl⟩ : Fin (μ * Δ)) =
        finProdFinEquiv (s, δ) :=
      Fin.ext (by change s.1 * Δ + δ.1 = δ.1 + Δ * s.1; ring)
    rwa [hidx, binaryBitsEquiv_bitInterleaveEquiv] at h1
  · intro h p
    have hp : p.1 < μ * Δ := Nat.lt_of_lt_of_le p.2 hl
    let sd := finProdFinEquiv.symm ⟨p.1, hp⟩
    have hsd : finProdFinEquiv sd = ⟨p.1, hp⟩ := finProdFinEquiv.apply_symm_apply _
    have hval : sd.1.1 * Δ + sd.2.1 = p.1 := by
      have hv := congrArg Fin.val hsd
      change sd.2.1 + Δ * sd.1.1 = p.1 at hv
      linarith
    have hsδ : sd.1.1 * Δ + sd.2.1 < l := hval ▸ p.2
    have hp_eq : (⟨p.1, hp⟩ : Fin (μ * Δ)) = finProdFinEquiv (sd.1, sd.2) := hsd.symm
    have hp_eq' : p = ⟨sd.1.1 * Δ + sd.2.1, hsδ⟩ := Fin.ext hval.symm
    rw [hp_eq, binaryBitsEquiv_bitInterleaveEquiv, hp_eq']
    exact h sd.1 sd.2 hsδ

/-- Two grid points in the same bit-interleaved dyadic block share the same axis-wise MSB prefix
bits up to depth `l`. -/
theorem mem_dyadicBlock_bitInterleaveEquiv_axis_prefix {Δ μ l : ℕ} (hl : l ≤ μ * Δ)
    (k : Fin (2 ^ l)) {u₁ u₂ : Fin Δ → Fin (2 ^ μ)}
    (h₁ : bitInterleaveEquiv Δ μ u₁ ∈ dyadicBlock (μ * Δ) l hl k)
    (h₂ : bitInterleaveEquiv Δ μ u₂ ∈ dyadicBlock (μ * Δ) l hl k)
    (s : Fin μ) (δ : Fin Δ) (hsδ : s.1 * Δ + δ.1 < l) :
    binaryBitsEquiv μ (u₁ δ) s = binaryBitsEquiv μ (u₂ δ) s := by
  rw [(mem_dyadicBlock_bitInterleaveEquiv_iff hl k u₁).mp h₁ s δ hsδ,
    (mem_dyadicBlock_bitInterleaveEquiv_iff hl k u₂).mp h₂ s δ hsδ]

/-- Concrete 2D (`Δ = 2`) `8 × 8` (`μ = 3`, `L = 6`, `d = 64`) bit-interleaving witness
(`main.tex` Figure 1): coordinates `(5, 3)` (`101₂`, `011₂`) interleave to `39` (`100111₂`). -/
theorem bitInterleave_grid_witness_val :
    bitInterleaveEquiv 2 3 ![⟨5, by decide⟩, ⟨3, by decide⟩] = ⟨39, by decide⟩ := by
  apply (binaryBitsEquiv 6).injective
  ext p
  fin_cases p <;> decide

/-- Level-1 (`l = 1`) and level-2 (`l = 2`) dyadic block membership of the 2D `8 × 8`
bit-interleaving witness `(5, 3) ↦ 39`. -/
theorem bitInterleave_grid_witness_blocks :
    bitInterleaveEquiv 2 3 ![⟨5, by decide⟩, ⟨3, by decide⟩] ∈ dyadicBlock 6 1 (by decide) 1 ∧
    bitInterleaveEquiv 2 3 ![⟨5, by decide⟩, ⟨3, by decide⟩] ∈ dyadicBlock 6 2 (by decide) 2 ∧
    bitInterleaveEquiv 2 3 ![⟨2, by decide⟩, ⟨7, by decide⟩] ∈ dyadicBlock 6 1 (by decide) 0 := by
  have h39 := bitInterleave_grid_witness_val
  have h29 : bitInterleaveEquiv 2 3 ![⟨2, by decide⟩, ⟨7, by decide⟩] = ⟨29, by decide⟩ := by
    apply (binaryBitsEquiv 6).injective
    ext p
    fin_cases p <;> decide
  rw [h39, h29]
  exact ⟨by decide, by decide, by decide⟩

end BitInterleavedGrid

end Papers.arxiv_2312_07455
