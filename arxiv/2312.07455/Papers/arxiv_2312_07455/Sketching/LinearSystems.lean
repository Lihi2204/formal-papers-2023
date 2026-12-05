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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2312_07455.Bipartition

/-!
# Functional Hierarchical Tensor Linear Systems and Cross-Sketch Factorizations

Formalization of Section 2.3 (block-indexed subtree and environment factor matrices, unsketched and
sketched linear systems, Kronecker formulations, and cross-sketch factorizations) from Xun Tang and
Lexing Ying, *Solving high-dimensional Fokker-Planck equation with functional hierarchical tensor*
(`arXiv:2312.07455v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_07455.subtreeFactorMat`, `Papers.arxiv_2312_07455.envFactorMat`,
  `Papers.arxiv_2312_07455.bipartitionUnfold_contractTensor_eq_mul`,
  `Papers.arxiv_2312_07455.HierarchicalTensorNetwork.contractTensor_eq_internal_sum`,
  `Papers.arxiv_2312_07455.HierarchicalTensorNetwork.contractTensor_eq_root_sum`,
  `Papers.arxiv_2312_07455.HierarchicalTensorNetwork.contractTensor_eq_leaf_sum`:
  block-indexed subtree/environment factor matrices and unsketched linear systems.
* `Papers.arxiv_2312_07455.sketchedSubtreeMat`, `Papers.arxiv_2312_07455.sketchedEnvMat`,
  `Papers.arxiv_2312_07455.crossSketchMat`,
  `Papers.arxiv_2312_07455.sketchedInternalRHS`, `Papers.arxiv_2312_07455.sketchedRootRHS`,
  `Papers.arxiv_2312_07455.sketchedLeafRHS`,
  `Papers.arxiv_2312_07455.sketchedInternalRHS_eq_sum`,
  `Papers.arxiv_2312_07455.kronecker_mulVec_internalCore_eq_sketchedInternalRHS`,
  `Papers.arxiv_2312_07455.kronecker_mulVec_rootCore_eq_sketchedRootRHS`,
  `Papers.arxiv_2312_07455.kronecker_mulVec_leafCore_eq_sketchedLeafRHS`,
  `Papers.arxiv_2312_07455.crossSketchMat_contractTensor_eq_mul`:
  sketched linear systems in scalar, matrix, and Kronecker forms, plus cross-sketch factorization.

## Source correspondence

* Section 2.3, `\label{eqn: unsketched linear system for G}` (`main.tex` lines 258–262, 292):
  `subtreeFactorMat`, `envFactorMat`, `bipartitionUnfold_contractTensor_eq_mul`,
  `HierarchicalTensorNetwork.contractTensor_eq_internal_sum`,
  `HierarchicalTensorNetwork.contractTensor_eq_root_sum`,
  `HierarchicalTensorNetwork.contractTensor_eq_leaf_sum`.
* Section 2.3, `\label{eqn: sketched linear system for G}` and `\label{eqn: eq for Z_ag}`
  (`main.tex` lines 270–293): `sketchedSubtreeMat`, `sketchedEnvMat`, `crossSketchMat`,
  `sketchedInternalRHS`, `sketchedRootRHS`, `sketchedLeafRHS`, `sketchedInternalRHS_eq_sum`,
  `kronecker_mulVec_internalCore_eq_sketchedInternalRHS`,
  `kronecker_mulVec_rootCore_eq_sketchedRootRHS`,
  `kronecker_mulVec_leafCore_eq_sketchedLeafRHS`, `crossSketchMat_contractTensor_eq_mul`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Kronecker Matrix
open Matrix

namespace Papers.arxiv_2312_07455

section PartitionHelpers

/-- Complement of any non-root dyadic block is nonempty. -/
theorem dyadicBlock_compl_nonempty {L : ℕ} (_hL : 0 < L) (l : Fin L)
    (k : Fin (2 ^ (l.1 + 1))) :
    ((dyadicBlock L (l.1 + 1) l.2 k)ᶜ : Finset (Fin (2 ^ L))).Nonempty := by
  have htwo : 2 ≤ 2 ^ (l.1 + 1) := by
    have h1 : 2 ^ 1 ≤ 2 ^ (l.1 + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_pos l.1)
    simpa using h1
  let k' : Fin (2 ^ (l.1 + 1)) :=
    if k.1 = 0 then ⟨1, by omega⟩ else ⟨0, by positivity⟩
  have hk' : k' ≠ k := by
    intro heq
    have hv := congrArg Fin.val heq
    by_cases hk0 : k.1 = 0
    · simp only [k', ite_eq_left hk0, Fin.val_mk] at hv
      omega
    · simp only [k', ite_eq_right hk0, Fin.val_mk] at hv
      exact hk0 hv.symm
  obtain ⟨j, hj⟩ := dyadicBlock_nonempty L (l.1 + 1) l.2 k'
  refine ⟨j, Finset.mem_compl.mpr ?_⟩
  exact Finset.disjoint_left.mp (disjoint_dyadicBlock l.2 hk') hj

private def coverSubvecEquiv {d : ℕ} (α : Type*) {S₁ S₂ : Finset (Fin d)}
    (hdisj : Disjoint S₁ S₂) (huniv : S₁ ∪ S₂ = Finset.univ) :
    (Fin d → α) ≃ (S₁ → α) × (S₂ → α) where
  toFun I := (subvec S₁ I, subvec S₂ I)
  invFun p j :=
    if hj : j ∈ S₁ then p.1 ⟨j, hj⟩
    else p.2 ⟨j, by
      have hm : j ∈ S₁ ∪ S₂ := huniv ▸ Finset.mem_univ j
      exact (Finset.mem_union.mp hm).resolve_left hj⟩
  left_inv I := by
    ext j
    by_cases hj : j ∈ S₁ <;> simp [hj]
  right_inv := fun ⟨u₁, u₂⟩ ↦ by
    refine Prod.ext (funext fun ⟨j, hj⟩ ↦ ?_) (funext fun ⟨j, hj⟩ ↦ ?_)
    · simp [hj]
    · have hj₁ : j ∉ S₁ := Finset.disjoint_right.mp hdisj hj
      simp [hj₁]

private def threeWaySubvecEquiv {d : ℕ} (α : Type*) {S₁ S₂ B : Finset (Fin d)}
    (hdisj : Disjoint S₁ S₂) (hB : S₁ ∪ S₂ = B) :
    (Fin d → α) ≃ (S₁ → α) × (S₂ → α) × ((Bᶜ : Finset (Fin d)) → α) where
  toFun I := (subvec S₁ I, subvec S₂ I, subvec Bᶜ I)
  invFun p j :=
    if hj₁ : j ∈ S₁ then p.1 ⟨j, hj₁⟩
    else if hj₂ : j ∈ S₂ then p.2.1 ⟨j, hj₂⟩
    else p.2.2 ⟨j, Finset.mem_compl.mpr (by
      rw [← hB, Finset.mem_union]
      push Not
      exact ⟨hj₁, hj₂⟩)⟩
  left_inv I := by
    ext j
    by_cases hj₁ : j ∈ S₁
    · simp [hj₁]
    · by_cases hj₂ : j ∈ S₂ <;> simp [hj₁, hj₂]
  right_inv := fun ⟨u₁, u₂, u₃⟩ ↦ by
    refine Prod.ext (funext fun ⟨j, hj⟩ ↦ ?_)
      (Prod.ext (funext fun ⟨j, hj⟩ ↦ ?_) (funext fun ⟨j, hj⟩ ↦ ?_))
    · simp [hj]
    · have hj₁ : j ∉ S₁ := Finset.disjoint_right.mp hdisj hj
      simp [hj₁, hj]
    · have hjB : j ∉ B := Finset.mem_compl.mp hj
      rw [← hB, Finset.mem_union] at hjB
      push Not at hjB
      simp [hjB.1, hjB.2]

private lemma sum_cover_subvec {d : ℕ} {α : Type*} [Fintype α] {S₁ S₂ : Finset (Fin d)}
    (hdisj : Disjoint S₁ S₂) (huniv : S₁ ∪ S₂ = Finset.univ)
    (g₁ : (S₁ → α) → ℝ) (g₂ : (S₂ → α) → ℝ) :
    (∑ I : Fin d → α, g₁ (subvec S₁ I) * g₂ (subvec S₂ I)) =
      (∑ u₁ : S₁ → α, g₁ u₁) * (∑ u₂ : S₂ → α, g₂ u₂) := by
  rw [← (coverSubvecEquiv α hdisj huniv).symm.sum_comp]
  have h1 (p : (S₁ → α) × (S₂ → α)) :
      subvec S₁ ((coverSubvecEquiv α hdisj huniv).symm p) = p.1 :=
    congrArg Prod.fst ((coverSubvecEquiv α hdisj huniv).apply_symm_apply p)
  have h2 (p : (S₁ → α) × (S₂ → α)) :
      subvec S₂ ((coverSubvecEquiv α hdisj huniv).symm p) = p.2 :=
    congrArg Prod.snd ((coverSubvecEquiv α hdisj huniv).apply_symm_apply p)
  simp only [h1, h2, Fintype.sum_prod_type, ← Finset.sum_mul_sum]

private lemma sum_three_subvec {d : ℕ} {α : Type*} [Fintype α] {S₁ S₂ B : Finset (Fin d)}
    (hdisj : Disjoint S₁ S₂) (hB : S₁ ∪ S₂ = B)
    (g₁ : (S₁ → α) → ℝ) (g₂ : (S₂ → α) → ℝ) (g₃ : ((Bᶜ : Finset (Fin d)) → α) → ℝ) :
    (∑ I : Fin d → α, g₁ (subvec S₁ I) * g₂ (subvec S₂ I) * g₃ (subvec Bᶜ I)) =
      (∑ u₁ : S₁ → α, g₁ u₁) * (∑ u₂ : S₂ → α, g₂ u₂) *
        (∑ u₃ : (Bᶜ : Finset (Fin d)) → α, g₃ u₃) := by
  rw [← (threeWaySubvecEquiv α hdisj hB).symm.sum_comp]
  have h1 (p : (S₁ → α) × (S₂ → α) × ((Bᶜ : Finset (Fin d)) → α)) :
      subvec S₁ ((threeWaySubvecEquiv α hdisj hB).symm p) = p.1 :=
    congrArg Prod.fst ((threeWaySubvecEquiv α hdisj hB).apply_symm_apply p)
  have h2 (p : (S₁ → α) × (S₂ → α) × ((Bᶜ : Finset (Fin d)) → α)) :
      subvec S₂ ((threeWaySubvecEquiv α hdisj hB).symm p) = p.2.1 :=
    congrArg (fun q ↦ q.2.1) ((threeWaySubvecEquiv α hdisj hB).apply_symm_apply p)
  have h3 (p : (S₁ → α) × (S₂ → α) × ((Bᶜ : Finset (Fin d)) → α)) :
      subvec Bᶜ ((threeWaySubvecEquiv α hdisj hB).symm p) = p.2.2 :=
    congrArg (fun q ↦ q.2.2) ((threeWaySubvecEquiv α hdisj hB).apply_symm_apply p)
  simp only [h1, h2, h3, Fintype.sum_prod_type]
  calc
    (∑ x, ∑ x_1, ∑ x_2, g₁ x * g₂ x_1 * g₃ x_2)
      = ∑ x, (∑ x_1, g₁ x * g₂ x_1) * (∑ x_2, g₃ x_2) := by
        refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
        rw [← Finset.mul_sum]
    _ = (∑ x, ∑ x_1, g₁ x * g₂ x_1) * ∑ x_2, g₃ x_2 := by
        rw [← Finset.sum_mul]
    _ = (∑ u₁, g₁ u₁) * (∑ u₂, g₂ u₂) * ∑ u₃, g₃ u₃ := by
        rw [← Finset.sum_mul_sum]

/-- Union of the two level-1 dyadic blocks covers `Finset.univ`. -/
theorem dyadicBlock_one_union_univ {L : ℕ} (hL : 0 < L) :
    dyadicBlock L 1 hL 0 ∪ dyadicBlock L 1 hL 1 = Finset.univ := by
  have h1 := (dyadicBlock_zero L).symm.trans (dyadicBlock_eq_union_children hL ⟨0, by positivity⟩)
  have hL0 : leftChild (⟨0, by positivity⟩ : Fin (2 ^ 0)) = (0 : Fin 2) := Fin.ext (by simp)
  have hR0 : rightChild (⟨0, by positivity⟩ : Fin (2 ^ 0)) = (1 : Fin 2) := Fin.ext (by simp)
  exact (h1.trans (by rw [hL0, hR0])).symm

/-- Leaf dyadic block at level `L - 1` equals the singleton `{k}`. -/
theorem dyadicBlock_leaf_eq_singleton {L : ℕ} (hL : 0 < L) (k : Fin (2 ^ L)) :
    dyadicBlock L ((⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L).1 + 1)
      (Nat.sub_lt hL Nat.one_pos) (finCongr (by rw [Nat.sub_add_cancel hL]) k) = {k} := by
  ext j
  rw [mem_dyadicBlock_iff_div]
  have hdiv1 : L - ((⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L).1 + 1) = 0 := by
    have := hL; dsimp; omega
  simp only [hdiv1, pow_zero, Nat.div_one, Finset.mem_singleton, Fin.ext_iff,
    finCongr_apply, Fin.val_cast]

end PartitionHelpers

section LinearSystems

/-- Block-indexed subtree factor matrix `C_S(i_S, θ)` at non-root bond `(l, k)` of a hierarchical
tensor network, depending only on the multi-index restriction to `dyadicBlock L (l.1 + 1) l.2 k`. -/
noncomputable def subtreeFactorMat {L n : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin L) (k : Fin (2 ^ (l.1 + 1))) :
    Matrix (dyadicBlock L (l.1 + 1) l.2 k → Fin n) (Fin (r l k)) ℝ :=
  Matrix.of fun u θ ↦
    let hne := dyadicBlock_nonempty L (l.1 + 1) l.2 k
    htn.subtreeVec l k
      (glueSubvec (dyadicBlock L (l.1 + 1) l.2 k) u (fun _ ↦ u ⟨hne.choose, hne.choose_spec⟩)) θ

/-- Definitional formula for `subtreeFactorMat`. -/
theorem subtreeFactorMat_def {L n : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin L) (k : Fin (2 ^ (l.1 + 1))) :
    subtreeFactorMat htn l k = Matrix.of fun u θ ↦
      let hne := dyadicBlock_nonempty L (l.1 + 1) l.2 k
      htn.subtreeVec l k
        (glueSubvec (dyadicBlock L (l.1 + 1) l.2 k) u
          (fun _ ↦ u ⟨hne.choose, hne.choose_spec⟩)) θ := rfl

@[simp, grind =]
theorem subtreeFactorMat_subvec {L n : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin L) (k : Fin (2 ^ (l.1 + 1)))
    (I : Fin (2 ^ L) → Fin n) (θ : Fin (r l k)) :
    subtreeFactorMat htn l k (subvec (dyadicBlock L (l.1 + 1) l.2 k) I) θ =
      htn.subtreeVec l k I θ := by
  let S := dyadicBlock L (l.1 + 1) l.2 k
  let hne := dyadicBlock_nonempty L (l.1 + 1) l.2 k
  have hsub := htn.subtreeVec_eq_of_eq_on_block (L - 1 - l.1) l rfl k
    (glueSubvec S (subvec S I) (fun _ ↦ subvec S I ⟨hne.choose, hne.choose_spec⟩)) I
    fun j hj ↦ glueSubvec_of_mem S (subvec S I) _ hj
  exact congrFun hsub θ

/-- Block-indexed environment factor matrix `C_{Sᶜ}(θ, i_{Sᶜ})` at non-root bond `(l, k)` of a
hierarchical tensor network, depending only on `(dyadicBlock L (l.1 + 1) l.2 k)ᶜ`. -/
noncomputable def envFactorMat {L n : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin L) (k : Fin (2 ^ (l.1 + 1))) :
    Matrix (Fin (r l k)) (((dyadicBlock L (l.1 + 1) l.2 k)ᶜ : Finset (Fin (2 ^ L))) → Fin n)
      ℝ :=
  Matrix.of fun θ v ↦
    let hne := dyadicBlock_compl_nonempty htn.hL l k
    htn.envVec l k
      (glueSubvec (dyadicBlock L (l.1 + 1) l.2 k) (fun _ ↦ v ⟨hne.choose, hne.choose_spec⟩) v) θ

/-- Definitional formula for `envFactorMat`. -/
theorem envFactorMat_def {L n : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin L) (k : Fin (2 ^ (l.1 + 1))) :
    envFactorMat htn l k = Matrix.of fun θ v ↦
      let hne := dyadicBlock_compl_nonempty htn.hL l k
      htn.envVec l k
        (glueSubvec (dyadicBlock L (l.1 + 1) l.2 k)
          (fun _ ↦ v ⟨hne.choose, hne.choose_spec⟩) v) θ := rfl

@[simp, grind =]
theorem envFactorMat_subvec {L n : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin L) (k : Fin (2 ^ (l.1 + 1)))
    (I : Fin (2 ^ L) → Fin n) (θ : Fin (r l k)) :
    envFactorMat htn l k θ (subvec (dyadicBlock L (l.1 + 1) l.2 k)ᶜ I) =
      htn.envVec l k I θ := by
  let S := dyadicBlock L (l.1 + 1) l.2 k
  let hne := dyadicBlock_compl_nonempty htn.hL l k
  have henv := htn.envVec_eq_of_eq_on_compl l.1 l rfl k
    (glueSubvec S (fun _ ↦ subvec Sᶜ I ⟨hne.choose, hne.choose_spec⟩) (subvec Sᶜ I)) I
    fun j hj ↦ glueSubvec_of_not_mem S _ (subvec Sᶜ I) (Finset.mem_compl.mp hj)
  exact congrFun henv θ

/-- Exact low-rank matrix factorization of every non-root dyadic bipartition unfolding of
`htn.contractTensor` into `subtreeFactorMat htn l k * envFactorMat htn l k`. -/
theorem bipartitionUnfold_contractTensor_eq_mul {L n : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin L) (k : Fin (2 ^ (l.1 + 1))) :
    bipartitionUnfold (dyadicBlock L (l.1 + 1) l.2 k) htn.contractTensor =
      subtreeFactorMat htn l k * envFactorMat htn l k := by
  let S := dyadicBlock L (l.1 + 1) l.2 k
  ext u v
  rw [bipartitionUnfold_apply,
    htn.contractTensor_eq_sum_subtreeVec_mul_envVec l.1 l rfl k (glueSubvec S u v),
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  have h1 := subtreeFactorMat_subvec htn l k (glueSubvec S u v) θ
  have h2 := envFactorMat_subvec htn l k (glueSubvec S u v) θ
  rw [subvec_glueSubvec] at h1
  rw [subvec_compl_glueSubvec] at h2
  rw [h1, h2]

/-- Unsketched three-way linear system for an internal core `htn.internalCore l k`. -/
theorem HierarchicalTensorNetwork.contractTensor_eq_internal_sum {L n : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin (L - 1)) (k : Fin (2 ^ (l.1 + 1)))
    (I : Fin (2 ^ L) → Fin n) :
    htn.contractTensor I =
      ∑ α : Fin (r ⟨l.1 + 1, by omega⟩ (leftChild k)),
      ∑ β : Fin (r ⟨l.1 + 1, by omega⟩ (rightChild k)),
      ∑ θ : Fin (r ⟨l.1, by omega⟩ k),
        htn.subtreeVec ⟨l.1 + 1, by omega⟩ (leftChild k) I α *
        htn.subtreeVec ⟨l.1 + 1, by omega⟩ (rightChild k) I β *
        htn.internalCore l k α β θ *
        htn.envVec ⟨l.1, by omega⟩ k I θ :=
  htn.contractTensor_eq_sum_internalCore l k I

/-- Block-indexed factor-matrix form of the unsketched internal linear system. -/
theorem HierarchicalTensorNetwork.contractTensor_eq_internal_factorMat {L n : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin (L - 1)) (k : Fin (2 ^ (l.1 + 1)))
    (I : Fin (2 ^ L) → Fin n) :
    htn.contractTensor I =
      ∑ α : Fin (r ⟨l.1 + 1, by omega⟩ (leftChild k)),
      ∑ β : Fin (r ⟨l.1 + 1, by omega⟩ (rightChild k)),
      ∑ θ : Fin (r ⟨l.1, by omega⟩ k),
        subtreeFactorMat htn ⟨l.1 + 1, by omega⟩ (leftChild k)
          (subvec (dyadicBlock L (l.1 + 1 + 1) (by omega) (leftChild k)) I) α *
        subtreeFactorMat htn ⟨l.1 + 1, by omega⟩ (rightChild k)
          (subvec (dyadicBlock L (l.1 + 1 + 1) (by omega) (rightChild k)) I) β *
        htn.internalCore l k α β θ *
        envFactorMat htn ⟨l.1, by omega⟩ k θ
          (subvec (dyadicBlock L (l.1 + 1) (by omega) k)ᶜ I) := by
  simp only [subtreeFactorMat_subvec, envFactorMat_subvec]
  exact htn.contractTensor_eq_internal_sum l k I

/-- Unsketched linear system at the root node (`l = 0`) in block-indexed factor-matrix form. -/
theorem HierarchicalTensorNetwork.contractTensor_eq_root_sum {L n : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (I : Fin (2 ^ L) → Fin n) :
    htn.contractTensor I =
      ∑ α : Fin (r ⟨0, htn.hL⟩ 0), ∑ β : Fin (r ⟨0, htn.hL⟩ 1),
        subtreeFactorMat htn ⟨0, htn.hL⟩ 0 (subvec (dyadicBlock L 1 htn.hL 0) I) α *
        subtreeFactorMat htn ⟨0, htn.hL⟩ 1 (subvec (dyadicBlock L 1 htn.hL 1) I) β *
        htn.rootCore α β := by
  simp only [subtreeFactorMat_subvec, htn.contractTensor_def]

/-- Unsketched linear system at leaf node `k : Fin (2 ^ L)` (`l = L`). -/
theorem HierarchicalTensorNetwork.contractTensor_eq_leaf_sum {L n : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (k : Fin (2 ^ L)) (I : Fin (2 ^ L) → Fin n) :
    htn.contractTensor I =
      ∑ θ : Fin (leafRank htn.hL r k),
        htn.leafCore k (I k) θ *
        envFactorMat htn ⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩
          (finCongr (by rw [Nat.sub_add_cancel htn.hL]) k) θ
          (subvec (dyadicBlock L ((⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩ : Fin L).1 + 1)
            (Nat.sub_lt htn.hL Nat.one_pos)
            (finCongr (by rw [Nat.sub_add_cancel htn.hL]) k))ᶜ I) := by
  let l_leaf : Fin L := ⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩
  have hl_eq : l_leaf.1 + 1 = L := by dsimp [l_leaf]; exact Nat.sub_add_cancel htn.hL
  let k_leaf : Fin (2 ^ (l_leaf.1 + 1)) := finCongr (by rw [hl_eq]) k
  rw [htn.contractTensor_eq_sum_subtreeVec_mul_envVec l_leaf.1 l_leaf rfl k_leaf I]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  have hsub := htn.subtreeVec_leaf k I θ
  have henv := envFactorMat_subvec htn l_leaf k_leaf I θ
  change htn.subtreeVec l_leaf k_leaf I θ * htn.envVec l_leaf k_leaf I θ =
    htn.leafCore k (I k) θ * envFactorMat htn l_leaf k_leaf θ
      (subvec (dyadicBlock L (l_leaf.1 + 1) l_leaf.2 k_leaf)ᶜ I)
  rw [hsub, henv]

/-- Sketched subtree factor matrix `A_S = S_subᵀ * subtreeFactorMat htn l k` of shape
`rSketch × r l k` at non-root bond `(l, k)`. -/
noncomputable def sketchedSubtreeMat {L n rSketch : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin L) (k : Fin (2 ^ (l.1 + 1)))
    (Ssub : Matrix (dyadicBlock L (l.1 + 1) l.2 k → Fin n) (Fin rSketch) ℝ) :
    Matrix (Fin rSketch) (Fin (r l k)) ℝ :=
  Ssubᵀ * subtreeFactorMat htn l k

/-- Definitional formula for `sketchedSubtreeMat`. -/
theorem sketchedSubtreeMat_def {L n rSketch : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin L) (k : Fin (2 ^ (l.1 + 1)))
    (Ssub : Matrix (dyadicBlock L (l.1 + 1) l.2 k → Fin n) (Fin rSketch) ℝ) :
    sketchedSubtreeMat htn l k Ssub = Ssubᵀ * subtreeFactorMat htn l k := rfl

@[simp, grind =]
theorem sketchedSubtreeMat_apply {L n rSketch : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin L) (k : Fin (2 ^ (l.1 + 1)))
    (Ssub : Matrix (dyadicBlock L (l.1 + 1) l.2 k → Fin n) (Fin rSketch) ℝ)
    (μ : Fin rSketch) (α : Fin (r l k)) :
    sketchedSubtreeMat htn l k Ssub μ α =
      ∑ u : dyadicBlock L (l.1 + 1) l.2 k → Fin n,
        Ssub u μ * subtreeFactorMat htn l k u α := by
  simp [sketchedSubtreeMat_def, Matrix.mul_apply]

/-- Sketched environment factor matrix `A_f = S_envᵀ * (envFactorMat htn l k)ᵀ` of shape
`rSketch × r l k` at non-root bond `(l, k)`. -/
noncomputable def sketchedEnvMat {L n rSketch : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin L) (k : Fin (2 ^ (l.1 + 1)))
    (Senv : Matrix
      (((dyadicBlock L (l.1 + 1) l.2 k)ᶜ : Finset (Fin (2 ^ L))) → Fin n)
      (Fin rSketch) ℝ) :
    Matrix (Fin rSketch) (Fin (r l k)) ℝ :=
  Senvᵀ * (envFactorMat htn l k)ᵀ

/-- Definitional formula for `sketchedEnvMat`. -/
theorem sketchedEnvMat_def {L n rSketch : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin L) (k : Fin (2 ^ (l.1 + 1)))
    (Senv : Matrix
      (((dyadicBlock L (l.1 + 1) l.2 k)ᶜ : Finset (Fin (2 ^ L))) → Fin n)
      (Fin rSketch) ℝ) :
    sketchedEnvMat htn l k Senv = Senvᵀ * (envFactorMat htn l k)ᵀ := rfl

@[simp, grind =]
theorem sketchedEnvMat_apply {L n rSketch : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin L) (k : Fin (2 ^ (l.1 + 1)))
    (Senv : Matrix
      (((dyadicBlock L (l.1 + 1) l.2 k)ᶜ : Finset (Fin (2 ^ L))) → Fin n)
      (Fin rSketch) ℝ)
    (ζ : Fin rSketch) (θ : Fin (r l k)) :
    sketchedEnvMat htn l k Senv ζ θ =
      ∑ v : ((dyadicBlock L (l.1 + 1) l.2 k)ᶜ : Finset (Fin (2 ^ L))) → Fin n,
        Senv v ζ * envFactorMat htn l k θ v := by
  simp [sketchedEnvMat_def, Matrix.mul_apply]

/-- Cross-sketch matrix `Z_{S; Sᶜ} = S_leftᵀ * bipartitionUnfold S C * S_right` contracting a
tensor `C` across bipartition `(S, Sᶜ)`. -/
def crossSketchMat {d n rSketch₁ rSketch₂ : ℕ} (S : Finset (Fin d))
    (C : (Fin d → Fin n) → ℝ)
    (Sleft : Matrix (S → Fin n) (Fin rSketch₁) ℝ)
    (Sright : Matrix ((Sᶜ : Finset (Fin d)) → Fin n) (Fin rSketch₂) ℝ) :
    Matrix (Fin rSketch₁) (Fin rSketch₂) ℝ :=
  Sleftᵀ * bipartitionUnfold S C * Sright

/-- Definitional formula for `crossSketchMat`. -/
theorem crossSketchMat_def {d n rSketch₁ rSketch₂ : ℕ} (S : Finset (Fin d))
    (C : (Fin d → Fin n) → ℝ)
    (Sleft : Matrix (S → Fin n) (Fin rSketch₁) ℝ)
    (Sright : Matrix ((Sᶜ : Finset (Fin d)) → Fin n) (Fin rSketch₂) ℝ) :
    crossSketchMat S C Sleft Sright = Sleftᵀ * bipartitionUnfold S C * Sright := rfl

/-- Full multi-index sum expansion of `crossSketchMat S C Sleft Sright μ ξ`. -/
theorem crossSketchMat_eq_sum {d n rSketch₁ rSketch₂ : ℕ} (S : Finset (Fin d))
    (C : (Fin d → Fin n) → ℝ)
    (Sleft : Matrix (S → Fin n) (Fin rSketch₁) ℝ)
    (Sright : Matrix ((Sᶜ : Finset (Fin d)) → Fin n) (Fin rSketch₂) ℝ)
    (μ : Fin rSketch₁) (ξ : Fin rSketch₂) :
    crossSketchMat S C Sleft Sright μ ξ =
      ∑ I : Fin d → Fin n, C I * Sleft (subvec S I) μ * Sright (subvec Sᶜ I) ξ := by
  rw [← (splitSubvecEquiv d (Fin n) S).symm.sum_comp]
  simp only [splitSubvecEquiv_symm_apply, subvec_glueSubvec, subvec_compl_glueSubvec,
    Fintype.sum_prod_type, crossSketchMat_def, Matrix.mul_apply, Matrix.transpose_apply,
    bipartitionUnfold_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

/-- Exact factorization of the cross-sketch matrix `Z_{e; eᶜ}` at any non-root bond `(l, k)` of
`htn`: `crossSketchMat = sketchedSubtreeMat * (sketchedEnvMat)ᵀ`. -/
theorem crossSketchMat_contractTensor_eq_mul {L n rSketchSub rSketchEnv : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (l : Fin L) (k : Fin (2 ^ (l.1 + 1)))
    (Ssub : Matrix (dyadicBlock L (l.1 + 1) l.2 k → Fin n) (Fin rSketchSub) ℝ)
    (Senv : Matrix
      (((dyadicBlock L (l.1 + 1) l.2 k)ᶜ : Finset (Fin (2 ^ L))) → Fin n)
      (Fin rSketchEnv) ℝ) :
    crossSketchMat (dyadicBlock L (l.1 + 1) l.2 k) htn.contractTensor Ssub Senv =
      sketchedSubtreeMat htn l k Ssub * (sketchedEnvMat htn l k Senv)ᵀ := by
  rw [crossSketchMat_def, bipartitionUnfold_contractTensor_eq_mul, sketchedSubtreeMat_def,
    sketchedEnvMat_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- Sketched three-way right-hand side tensor `B_q(μ, ν, ζ)` at an internal node `(l, k)` obtained
by contracting `C` against `Sa`, `Sb`, and `Sf`. -/
def sketchedInternalRHS {L n rSketchA rSketchB rSketchF : ℕ}
    (C : (Fin (2 ^ L) → Fin n) → ℝ)
    (l : Fin (L - 1)) (k : Fin (2 ^ (l.1 + 1)))
    (Sa : Matrix (dyadicBlock L (l.1 + 1 + 1) (by omega) (leftChild k) → Fin n)
      (Fin rSketchA) ℝ)
    (Sb : Matrix (dyadicBlock L (l.1 + 1 + 1) (by omega) (rightChild k) → Fin n)
      (Fin rSketchB) ℝ)
    (Sf : Matrix
      (((dyadicBlock L (l.1 + 1) (by omega) k)ᶜ : Finset (Fin (2 ^ L))) → Fin n)
      (Fin rSketchF) ℝ)
    (μ : Fin rSketchA) (ν : Fin rSketchB) (ζ : Fin rSketchF) : ℝ :=
  ∑ I : Fin (2 ^ L) → Fin n,
    C I *
      Sa (subvec (dyadicBlock L (l.1 + 1 + 1) (by omega) (leftChild k)) I) μ *
      Sb (subvec (dyadicBlock L (l.1 + 1 + 1) (by omega) (rightChild k)) I) ν *
      Sf (subvec (dyadicBlock L (l.1 + 1) (by omega) k)ᶜ I) ζ

/-- Definitional formula for `sketchedInternalRHS`. -/
theorem sketchedInternalRHS_def {L n rSketchA rSketchB rSketchF : ℕ}
    (C : (Fin (2 ^ L) → Fin n) → ℝ)
    (l : Fin (L - 1)) (k : Fin (2 ^ (l.1 + 1)))
    (Sa : Matrix (dyadicBlock L (l.1 + 1 + 1) (by omega) (leftChild k) → Fin n)
      (Fin rSketchA) ℝ)
    (Sb : Matrix (dyadicBlock L (l.1 + 1 + 1) (by omega) (rightChild k) → Fin n)
      (Fin rSketchB) ℝ)
    (Sf : Matrix
      (((dyadicBlock L (l.1 + 1) (by omega) k)ᶜ : Finset (Fin (2 ^ L))) → Fin n)
      (Fin rSketchF) ℝ)
    (μ : Fin rSketchA) (ν : Fin rSketchB) (ζ : Fin rSketchF) :
    sketchedInternalRHS C l k Sa Sb Sf μ ν ζ =
      ∑ I : Fin (2 ^ L) → Fin n,
        C I *
          Sa (subvec (dyadicBlock L (l.1 + 1 + 1) (by omega) (leftChild k)) I) μ *
          Sb (subvec (dyadicBlock L (l.1 + 1 + 1) (by omega) (rightChild k)) I) ν *
          Sf (subvec (dyadicBlock L (l.1 + 1) (by omega) k)ᶜ I) ζ := rfl

/-- Sketched right-hand side matrix `B_root(μ, ν)` at the root node (`l = 0`). -/
def sketchedRootRHS {L n rSketch₀ rSketch₁ : ℕ} (hL : 0 < L)
    (C : (Fin (2 ^ L) → Fin n) → ℝ)
    (S₀ : Matrix (dyadicBlock L 1 hL 0 → Fin n) (Fin rSketch₀) ℝ)
    (S₁ : Matrix (dyadicBlock L 1 hL 1 → Fin n) (Fin rSketch₁) ℝ) :
    Matrix (Fin rSketch₀) (Fin rSketch₁) ℝ :=
  Matrix.of fun μ ν ↦
    ∑ I : Fin (2 ^ L) → Fin n,
      C I * S₀ (subvec (dyadicBlock L 1 hL 0) I) μ * S₁ (subvec (dyadicBlock L 1 hL 1) I) ν

/-- Definitional formula for `sketchedRootRHS`. -/
theorem sketchedRootRHS_def {L n rSketch₀ rSketch₁ : ℕ} (hL : 0 < L)
    (C : (Fin (2 ^ L) → Fin n) → ℝ)
    (S₀ : Matrix (dyadicBlock L 1 hL 0 → Fin n) (Fin rSketch₀) ℝ)
    (S₁ : Matrix (dyadicBlock L 1 hL 1 → Fin n) (Fin rSketch₁) ℝ) :
    sketchedRootRHS hL C S₀ S₁ = Matrix.of fun μ ν ↦
      ∑ I : Fin (2 ^ L) → Fin n,
        C I * S₀ (subvec (dyadicBlock L 1 hL 0) I) μ *
          S₁ (subvec (dyadicBlock L 1 hL 1) I) ν := rfl

@[simp, grind =]
theorem sketchedRootRHS_apply {L n rSketch₀ rSketch₁ : ℕ} (hL : 0 < L)
    (C : (Fin (2 ^ L) → Fin n) → ℝ)
    (S₀ : Matrix (dyadicBlock L 1 hL 0 → Fin n) (Fin rSketch₀) ℝ)
    (S₁ : Matrix (dyadicBlock L 1 hL 1 → Fin n) (Fin rSketch₁) ℝ)
    (μ : Fin rSketch₀) (ν : Fin rSketch₁) :
    sketchedRootRHS hL C S₀ S₁ μ ν =
      ∑ I : Fin (2 ^ L) → Fin n,
        C I * S₀ (subvec (dyadicBlock L 1 hL 0) I) μ *
          S₁ (subvec (dyadicBlock L 1 hL 1) I) ν := rfl

/-- Sketched right-hand side matrix `B_leaf(j, ζ)` at leaf node `k : Fin (2 ^ L)` (`l = L`). -/
def sketchedLeafRHS {L n rSketchF : ℕ} (hL : 0 < L)
    (C : (Fin (2 ^ L) → Fin n) → ℝ) (k : Fin (2 ^ L))
    (Sf : Matrix
      (((dyadicBlock L ((⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L).1 + 1)
        (Nat.sub_lt hL Nat.one_pos)
        (finCongr (by rw [Nat.sub_add_cancel hL]) k))ᶜ : Finset (Fin (2 ^ L))) → Fin n)
      (Fin rSketchF) ℝ) :
    Matrix (Fin n) (Fin rSketchF) ℝ :=
  let S_k := dyadicBlock L ((⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L).1 + 1)
    (Nat.sub_lt hL Nat.one_pos) (finCongr (by rw [Nat.sub_add_cancel hL]) k)
  Matrix.of fun j ζ ↦
    ∑ v : (S_kᶜ : Finset (Fin (2 ^ L))) → Fin n,
      C (glueSubvec S_k (fun _ ↦ j) v) * Sf v ζ

/-- Definitional formula for `sketchedLeafRHS`. -/
theorem sketchedLeafRHS_def {L n rSketchF : ℕ} (hL : 0 < L)
    (C : (Fin (2 ^ L) → Fin n) → ℝ) (k : Fin (2 ^ L))
    (Sf : Matrix
      (((dyadicBlock L ((⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L).1 + 1)
        (Nat.sub_lt hL Nat.one_pos)
        (finCongr (by rw [Nat.sub_add_cancel hL]) k))ᶜ : Finset (Fin (2 ^ L))) → Fin n)
      (Fin rSketchF) ℝ) :
    sketchedLeafRHS hL C k Sf =
      let S_k := dyadicBlock L ((⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L).1 + 1)
        (Nat.sub_lt hL Nat.one_pos) (finCongr (by rw [Nat.sub_add_cancel hL]) k)
      Matrix.of fun j ζ ↦
        ∑ v : (S_kᶜ : Finset (Fin (2 ^ L))) → Fin n,
          C (glueSubvec S_k (fun _ ↦ j) v) * Sf v ζ := rfl

@[simp, grind =]
theorem sketchedLeafRHS_apply {L n rSketchF : ℕ} (hL : 0 < L)
    (C : (Fin (2 ^ L) → Fin n) → ℝ) (k : Fin (2 ^ L))
    (Sf : Matrix
      (((dyadicBlock L ((⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L).1 + 1)
        (Nat.sub_lt hL Nat.one_pos)
        (finCongr (by rw [Nat.sub_add_cancel hL]) k))ᶜ : Finset (Fin (2 ^ L))) → Fin n)
      (Fin rSketchF) ℝ)
    (j : Fin n) (ζ : Fin rSketchF) :
    sketchedLeafRHS hL C k Sf j ζ =
      ∑ v : ((dyadicBlock L ((⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L).1 + 1)
        (Nat.sub_lt hL Nat.one_pos)
        (finCongr (by rw [Nat.sub_add_cancel hL]) k))ᶜ : Finset (Fin (2 ^ L))) → Fin n,
        C (glueSubvec _ (fun _ ↦ j) v) * Sf v ζ := rfl

/-- Full-tensor indicator sum representation of `sketchedLeafRHS`. -/
theorem sketchedLeafRHS_eq_sum_ite {L n rSketchF : ℕ} (hL : 0 < L)
    (C : (Fin (2 ^ L) → Fin n) → ℝ) (k : Fin (2 ^ L))
    (Sf : Matrix
      (((dyadicBlock L ((⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L).1 + 1)
        (Nat.sub_lt hL Nat.one_pos)
        (finCongr (by rw [Nat.sub_add_cancel hL]) k))ᶜ : Finset (Fin (2 ^ L))) → Fin n)
      (Fin rSketchF) ℝ)
    (j : Fin n) (ζ : Fin rSketchF) :
    sketchedLeafRHS hL C k Sf j ζ =
      ∑ I : Fin (2 ^ L) → Fin n,
        C I * (if I k = j then
          Sf (subvec (dyadicBlock L ((⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L).1 + 1)
            (Nat.sub_lt hL Nat.one_pos)
            (finCongr (by rw [Nat.sub_add_cancel hL]) k))ᶜ I) ζ else 0) := by
  let S_k := dyadicBlock L ((⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L).1 + 1)
    (Nat.sub_lt hL Nat.one_pos) (finCongr (by rw [Nat.sub_add_cancel hL]) k)
  have hSk : S_k = {k} := dyadicBlock_leaf_eq_singleton hL k
  have hk_mem : k ∈ S_k := hSk ▸ Finset.mem_singleton_self k
  rw [← (splitSubvecEquiv (2 ^ L) (Fin n) S_k).symm.sum_comp]
  simp only [splitSubvecEquiv_symm_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm, sketchedLeafRHS_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hu_iff (u : S_k → Fin n) : glueSubvec S_k u v k = j ↔ u = fun _ ↦ j := by
    rw [glueSubvec_of_mem S_k u v hk_mem]
    constructor
    · intro h
      ext ⟨m, hm⟩
      have hmk : m = k := Finset.mem_singleton.mp (hSk ▸ hm)
      subst hmk
      exact congrArg Fin.val h
    · intro h
      exact congrFun h ⟨k, hk_mem⟩
  simp_rw [hu_iff]
  have hsum :
      (∑ u : S_k → Fin n,
        C (glueSubvec S_k u v) *
          if u = fun _ ↦ j then Sf (subvec S_kᶜ (glueSubvec S_k u v)) ζ else 0) =
      ∑ u : S_k → Fin n,
        if u = fun _ ↦ j then C (glueSubvec S_k (fun _ ↦ j) v) * Sf v ζ else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs with hu
    · subst hu
      rw [subvec_compl_glueSubvec]
    · simp
  change C (glueSubvec S_k (fun _ ↦ j) v) * Sf v ζ =
    ∑ u : S_k → Fin n,
      C (glueSubvec S_k u v) *
        if u = fun _ ↦ j then Sf (subvec S_kᶜ (glueSubvec S_k u v)) ζ else 0
  rw [hsum, Finset.sum_ite_eq']
  simp

/-- Sketched three-way linear system for an internal core `htn.internalCore l k`. -/
theorem sketchedInternalRHS_eq_sum {L n rSketchA rSketchB rSketchF : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r)
    (l : Fin (L - 1)) (k : Fin (2 ^ (l.1 + 1)))
    (Sa : Matrix (dyadicBlock L (l.1 + 1 + 1) (by omega) (leftChild k) → Fin n)
      (Fin rSketchA) ℝ)
    (Sb : Matrix (dyadicBlock L (l.1 + 1 + 1) (by omega) (rightChild k) → Fin n)
      (Fin rSketchB) ℝ)
    (Sf : Matrix
      (((dyadicBlock L (l.1 + 1) (by omega) k)ᶜ : Finset (Fin (2 ^ L))) → Fin n)
      (Fin rSketchF) ℝ)
    (μ : Fin rSketchA) (ν : Fin rSketchB) (ζ : Fin rSketchF) :
    sketchedInternalRHS htn.contractTensor l k Sa Sb Sf μ ν ζ =
      ∑ α : Fin (r ⟨l.1 + 1, by omega⟩ (leftChild k)),
      ∑ β : Fin (r ⟨l.1 + 1, by omega⟩ (rightChild k)),
      ∑ θ : Fin (r ⟨l.1, by omega⟩ k),
        sketchedSubtreeMat htn ⟨l.1 + 1, by omega⟩ (leftChild k) Sa μ α *
        sketchedSubtreeMat htn ⟨l.1 + 1, by omega⟩ (rightChild k) Sb ν β *
        sketchedEnvMat htn ⟨l.1, by omega⟩ k Sf ζ θ *
        htn.internalCore l k α β θ := by
  let la : Fin L := ⟨l.1 + 1, by omega⟩
  let lp : Fin L := ⟨l.1, by omega⟩
  rw [sketchedInternalRHS_def]
  simp_rw [htn.contractTensor_eq_internal_factorMat l k, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  have hdisj : Disjoint (dyadicBlock L (la.1 + 1) la.2 (leftChild k))
      (dyadicBlock L (la.1 + 1) la.2 (rightChild k)) :=
    disjoint_dyadicBlock_children (l := l.1 + 1) la.2 k
  have hunion :
      dyadicBlock L (la.1 + 1) la.2 (leftChild k) ∪
        dyadicBlock L (la.1 + 1) la.2 (rightChild k) =
      dyadicBlock L (lp.1 + 1) lp.2 k :=
    (dyadicBlock_eq_union_children (l := l.1 + 1) la.2 k).symm
  let g₁ : (dyadicBlock L (la.1 + 1) la.2 (leftChild k) → Fin n) → ℝ := fun u ↦
    Sa u μ * subtreeFactorMat htn la (leftChild k) u α
  let g₂ : (dyadicBlock L (la.1 + 1) la.2 (rightChild k) → Fin n) → ℝ := fun u ↦
    Sb u ν * subtreeFactorMat htn la (rightChild k) u β
  let g₃ : (((dyadicBlock L (lp.1 + 1) lp.2 k)ᶜ : Finset (Fin (2 ^ L))) → Fin n) → ℝ :=
    fun v ↦ Sf v ζ * envFactorMat htn lp k θ v
  have hpull :
      (∑ I : Fin (2 ^ L) → Fin n,
        subtreeFactorMat htn la (leftChild k)
          (subvec (dyadicBlock L (la.1 + 1) la.2 (leftChild k)) I) α *
        subtreeFactorMat htn la (rightChild k)
          (subvec (dyadicBlock L (la.1 + 1) la.2 (rightChild k)) I) β *
        htn.internalCore l k α β θ *
        envFactorMat htn lp k θ (subvec (dyadicBlock L (lp.1 + 1) lp.2 k)ᶜ I) *
        Sa (subvec (dyadicBlock L (la.1 + 1) la.2 (leftChild k)) I) μ *
        Sb (subvec (dyadicBlock L (la.1 + 1) la.2 (rightChild k)) I) ν *
        Sf (subvec (dyadicBlock L (lp.1 + 1) lp.2 k)ᶜ I) ζ) =
      (∑ I : Fin (2 ^ L) → Fin n,
        g₁ (subvec (dyadicBlock L (la.1 + 1) la.2 (leftChild k)) I) *
        g₂ (subvec (dyadicBlock L (la.1 + 1) la.2 (rightChild k)) I) *
        g₃ (subvec (dyadicBlock L (lp.1 + 1) lp.2 k)ᶜ I)) *
      htn.internalCore l k α β θ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ ↦ by dsimp [g₁, g₂, g₃]; ring
  rw [hpull, sum_three_subvec hdisj hunion g₁ g₂ g₃]
  dsimp [g₁, g₂, g₃]
  rw [← sketchedSubtreeMat_apply, ← sketchedSubtreeMat_apply, ← sketchedEnvMat_apply]

/-- Kronecker matrix-vector form `((A_a ⊗ₖ A_b ⊗ₖ A_f) *ᵥ coreVec) = rhsVec` of the sketched
linear system for an internal core `htn.internalCore l k`. -/
theorem kronecker_mulVec_internalCore_eq_sketchedInternalRHS {L n rSketchA rSketchB rSketchF : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r)
    (l : Fin (L - 1)) (k : Fin (2 ^ (l.1 + 1)))
    (Sa : Matrix (dyadicBlock L (l.1 + 1 + 1) (by omega) (leftChild k) → Fin n)
      (Fin rSketchA) ℝ)
    (Sb : Matrix (dyadicBlock L (l.1 + 1 + 1) (by omega) (rightChild k) → Fin n)
      (Fin rSketchB) ℝ)
    (Sf : Matrix
      (((dyadicBlock L (l.1 + 1) (by omega) k)ᶜ : Finset (Fin (2 ^ L))) → Fin n)
      (Fin rSketchF) ℝ) :
    ((sketchedSubtreeMat htn ⟨l.1 + 1, by omega⟩ (leftChild k) Sa ⊗ₖ
        sketchedSubtreeMat htn ⟨l.1 + 1, by omega⟩ (rightChild k) Sb ⊗ₖ
        sketchedEnvMat htn ⟨l.1, by omega⟩ k Sf) *ᵥ
      fun p : (Fin (r ⟨l.1 + 1, by omega⟩ (leftChild k)) ×
          Fin (r ⟨l.1 + 1, by omega⟩ (rightChild k))) × Fin (r ⟨l.1, by omega⟩ k) ↦
        htn.internalCore l k p.1.1 p.1.2 p.2) =
    fun q : (Fin rSketchA × Fin rSketchB) × Fin rSketchF ↦
      sketchedInternalRHS htn.contractTensor l k Sa Sb Sf q.1.1 q.1.2 q.2 := by
  ext ⟨⟨μ, ν⟩, ζ⟩
  rw [sketchedInternalRHS_eq_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Fintype.sum_prod_type]

/-- Matrix form `A_0 * G_root * A_1ᵀ = B_root` of the sketched linear system at the root node. -/
theorem sketchedRootRHS_eq_mul {L n rSketch₀ rSketch₁ : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r)
    (S₀ : Matrix (dyadicBlock L 1 htn.hL 0 → Fin n) (Fin rSketch₀) ℝ)
    (S₁ : Matrix (dyadicBlock L 1 htn.hL 1 → Fin n) (Fin rSketch₁) ℝ) :
    sketchedRootRHS htn.hL htn.contractTensor S₀ S₁ =
      sketchedSubtreeMat htn ⟨0, htn.hL⟩ 0 S₀ *
        Matrix.of htn.rootCore *
        (sketchedSubtreeMat htn ⟨0, htn.hL⟩ 1 S₁)ᵀ := by
  let l₀ : Fin L := ⟨0, htn.hL⟩
  ext μ ν
  rw [sketchedRootRHS_apply]
  simp_rw [htn.contractTensor_eq_root_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hdisj : Disjoint (dyadicBlock L (l₀.1 + 1) l₀.2 0) (dyadicBlock L (l₀.1 + 1) l₀.2 1) :=
    disjoint_dyadicBlock l₀.2 (by decide : (0 : Fin 2) ≠ 1)
  have huniv :
      dyadicBlock L (l₀.1 + 1) l₀.2 0 ∪ dyadicBlock L (l₀.1 + 1) l₀.2 1 = Finset.univ :=
    dyadicBlock_one_union_univ l₀.2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  have hswap :
      (∑ α : Fin (r l₀ 0), ∑ I : Fin (2 ^ L) → Fin n,
        (∑ β : Fin (r l₀ 1),
          subtreeFactorMat htn l₀ 0 (subvec (dyadicBlock L (l₀.1 + 1) l₀.2 0) I) α *
          subtreeFactorMat htn l₀ 1 (subvec (dyadicBlock L (l₀.1 + 1) l₀.2 1) I) β *
          htn.rootCore α β) *
        S₀ (subvec (dyadicBlock L (l₀.1 + 1) l₀.2 0) I) μ *
        S₁ (subvec (dyadicBlock L (l₀.1 + 1) l₀.2 1) I) ν) =
      ∑ β : Fin (r l₀ 1), ∑ α : Fin (r l₀ 0),
        (sketchedSubtreeMat htn l₀ 0 S₀ μ α * htn.rootCore α β) *
        sketchedSubtreeMat htn l₀ 1 S₁ ν β := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ I : Fin (2 ^ L) → Fin n, ∑ α, ∑ β,
            subtreeFactorMat htn l₀ 0 (subvec (dyadicBlock L (l₀.1 + 1) l₀.2 0) I) α *
            subtreeFactorMat htn l₀ 1 (subvec (dyadicBlock L (l₀.1 + 1) l₀.2 1) I) β *
            htn.rootCore α β *
            S₀ (subvec (dyadicBlock L (l₀.1 + 1) l₀.2 0) I) μ *
            S₁ (subvec (dyadicBlock L (l₀.1 + 1) l₀.2 1) I) ν := by
          refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
          simp_rw [Finset.sum_mul]
      _ = ∑ α, ∑ β, ∑ I : Fin (2 ^ L) → Fin n,
            subtreeFactorMat htn l₀ 0 (subvec (dyadicBlock L (l₀.1 + 1) l₀.2 0) I) α *
            subtreeFactorMat htn l₀ 1 (subvec (dyadicBlock L (l₀.1 + 1) l₀.2 1) I) β *
            htn.rootCore α β *
            S₀ (subvec (dyadicBlock L (l₀.1 + 1) l₀.2 0) I) μ *
            S₁ (subvec (dyadicBlock L (l₀.1 + 1) l₀.2 1) I) ν := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
      _ = ∑ β, ∑ α, ∑ I : Fin (2 ^ L) → Fin n,
            (S₀ (subvec (dyadicBlock L (l₀.1 + 1) l₀.2 0) I) μ *
              subtreeFactorMat htn l₀ 0 (subvec (dyadicBlock L (l₀.1 + 1) l₀.2 0) I) α) *
            (S₁ (subvec (dyadicBlock L (l₀.1 + 1) l₀.2 1) I) ν *
              subtreeFactorMat htn l₀ 1 (subvec (dyadicBlock L (l₀.1 + 1) l₀.2 1) I) β) *
            htn.rootCore α β := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦
            Finset.sum_congr rfl fun I _ ↦ by ring
      _ = ∑ β, ∑ α,
            (sketchedSubtreeMat htn l₀ 0 S₀ μ α * htn.rootCore α β) *
            sketchedSubtreeMat htn l₀ 1 S₁ ν β := by
          refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
          let g₀ : (dyadicBlock L (l₀.1 + 1) l₀.2 0 → Fin n) → ℝ := fun u ↦
            S₀ u μ * subtreeFactorMat htn l₀ 0 u α
          let g₁ : (dyadicBlock L (l₀.1 + 1) l₀.2 1 → Fin n) → ℝ := fun u ↦
            S₁ u ν * subtreeFactorMat htn l₀ 1 u β
          change (∑ I, g₀ (subvec (dyadicBlock L (l₀.1 + 1) l₀.2 0) I) *
            g₁ (subvec (dyadicBlock L (l₀.1 + 1) l₀.2 1) I) * htn.rootCore α β) = _
          rw [← Finset.sum_mul, sum_cover_subvec hdisj huniv g₀ g₁]
          dsimp [g₀, g₁]
          rw [← sketchedSubtreeMat_apply, ← sketchedSubtreeMat_apply]
          ring
  simpa only [← Finset.sum_mul] using hswap

/-- Kronecker matrix-vector form `(A_0 ⊗ₖ A_1) *ᵥ rootVec = rootRhsVec` of the sketched root
system. -/
theorem kronecker_mulVec_rootCore_eq_sketchedRootRHS {L n rSketch₀ rSketch₁ : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r)
    (S₀ : Matrix (dyadicBlock L 1 htn.hL 0 → Fin n) (Fin rSketch₀) ℝ)
    (S₁ : Matrix (dyadicBlock L 1 htn.hL 1 → Fin n) (Fin rSketch₁) ℝ) :
    ((sketchedSubtreeMat htn ⟨0, htn.hL⟩ 0 S₀ ⊗ₖ
        sketchedSubtreeMat htn ⟨0, htn.hL⟩ 1 S₁) *ᵥ
      fun p : Fin (r ⟨0, htn.hL⟩ 0) × Fin (r ⟨0, htn.hL⟩ 1) ↦ htn.rootCore p.1 p.2) =
    fun q : Fin rSketch₀ × Fin rSketch₁ ↦
      sketchedRootRHS htn.hL htn.contractTensor S₀ S₁ q.1 q.2 := by
  ext ⟨μ, ν⟩
  rw [sketchedRootRHS_eq_mul]
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Fintype.sum_prod_type,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring

/-- Matrix form `leafMat * A_fᵀ = B_leaf` of the sketched linear system at leaf `k : Fin (2 ^ L)`.
-/
theorem sketchedLeafRHS_eq_mul {L n rSketchF : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (k : Fin (2 ^ L))
    (Sf : Matrix
      (((dyadicBlock L ((⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩ : Fin L).1 + 1)
        (Nat.sub_lt htn.hL Nat.one_pos)
        (finCongr (by rw [Nat.sub_add_cancel htn.hL]) k))ᶜ : Finset (Fin (2 ^ L))) → Fin n)
      (Fin rSketchF) ℝ) :
    sketchedLeafRHS htn.hL htn.contractTensor k Sf =
      Matrix.of (htn.leafCore k) *
        (sketchedEnvMat htn ⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩
          (finCongr (by rw [Nat.sub_add_cancel htn.hL]) k) Sf)ᵀ := by
  let l_leaf : Fin L := ⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩
  have hl_eq : l_leaf.1 + 1 = L := by dsimp [l_leaf]; exact Nat.sub_add_cancel htn.hL
  let k_leaf : Fin (2 ^ (l_leaf.1 + 1)) := finCongr (by rw [hl_eq]) k
  let S_k := dyadicBlock L (l_leaf.1 + 1) l_leaf.2 k_leaf
  have hSk : S_k = {k} := by
    have h := dyadicBlock_leaf_eq_singleton htn.hL k
    simpa only [l_leaf, k_leaf] using h
  have hk_mem : k ∈ S_k := by rw [hSk]; exact Finset.mem_singleton_self k
  ext j ζ
  rw [sketchedLeafRHS_apply, Matrix.mul_apply]
  simp_rw [htn.contractTensor_eq_leaf_sum k]
  have hleaf_eq :
      (∑ v : (S_kᶜ : Finset (Fin (2 ^ L))) → Fin n,
        (∑ θ : Fin (leafRank htn.hL r k),
          htn.leafCore k (glueSubvec S_k (fun _ ↦ j) v k) θ *
          envFactorMat htn l_leaf k_leaf θ (subvec S_kᶜ (glueSubvec S_k (fun _ ↦ j) v))) *
        Sf v ζ) =
      ∑ θ : Fin (leafRank htn.hL r k),
        htn.leafCore k j θ *
          ∑ v : (S_kᶜ : Finset (Fin (2 ^ L))) → Fin n,
            Sf v ζ * envFactorMat htn l_leaf k_leaf θ v := by
    simp_rw [glueSubvec_of_mem S_k (fun _ ↦ j) _ hk_mem, subvec_compl_glueSubvec, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  change (∑ v : (S_kᶜ : Finset (Fin (2 ^ L))) → Fin n,
    (∑ θ : Fin (leafRank htn.hL r k),
      htn.leafCore k (glueSubvec S_k (fun _ ↦ j) v k) θ *
      envFactorMat htn l_leaf k_leaf θ (subvec S_kᶜ (glueSubvec S_k (fun _ ↦ j) v))) *
    Sf v ζ) = _
  rw [hleaf_eq]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [Matrix.transpose_apply, Matrix.of_apply, sketchedEnvMat_apply]

/-- Kronecker matrix-vector form `(1 ⊗ₖ A_f) *ᵥ leafVec = leafRhsVec` of the sketched leaf
system. -/
theorem kronecker_mulVec_leafCore_eq_sketchedLeafRHS {L n rSketchF : ℕ}
    {r : (l : Fin L) → Fin (2 ^ (l.1 + 1)) → ℕ}
    (htn : HierarchicalTensorNetwork L n r) (k : Fin (2 ^ L))
    (Sf : Matrix
      (((dyadicBlock L ((⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩ : Fin L).1 + 1)
        (Nat.sub_lt htn.hL Nat.one_pos)
        (finCongr (by rw [Nat.sub_add_cancel htn.hL]) k))ᶜ : Finset (Fin (2 ^ L))) → Fin n)
      (Fin rSketchF) ℝ) :
    (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ
        sketchedEnvMat htn ⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩
          (finCongr (by rw [Nat.sub_add_cancel htn.hL]) k) Sf) *ᵥ
      fun p : Fin n × Fin (leafRank htn.hL r k) ↦ htn.leafCore k p.1 p.2) =
    fun q : Fin n × Fin rSketchF ↦
      sketchedLeafRHS htn.hL htn.contractTensor k Sf q.1 q.2 := by
  ext ⟨j, ζ⟩
  rw [sketchedLeafRHS_eq_mul]
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  have hite :
      (∑ x : Fin n, ∑ x_1 : Fin (leafRank htn.hL r k),
        (if j = x then 1 else 0) *
          sketchedEnvMat htn ⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩
            (finCongr (by rw [Nat.sub_add_cancel htn.hL]) k) Sf ζ x_1 *
          htn.leafCore k x x_1) =
      ∑ x_1 : Fin (leafRank htn.hL r k),
        sketchedEnvMat htn ⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩
          (finCongr (by rw [Nat.sub_add_cancel htn.hL]) k) Sf ζ x_1 * htn.leafCore k j x_1 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
    have hrow (x : Fin n) :
        (if j = x then (1 : ℝ) else 0) *
          sketchedEnvMat htn ⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩
            (finCongr (by rw [Nat.sub_add_cancel htn.hL]) k) Sf ζ x_1 *
          htn.leafCore k x x_1 =
        if j = x then
          sketchedEnvMat htn ⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩
            (finCongr (by rw [Nat.sub_add_cancel htn.hL]) k) Sf ζ x_1 * htn.leafCore k x x_1
        else 0 := by split_ifs <;> ring
    simp_rw [hrow, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change (∑ x : Fin n, ∑ x_1 : Fin (leafRank htn.hL r k),
    (if j = x then 1 else 0) *
      sketchedEnvMat htn ⟨L - 1, Nat.sub_lt htn.hL Nat.one_pos⟩
        (finCongr (by rw [Nat.sub_add_cancel htn.hL]) k) Sf ζ x_1 *
      htn.leafCore k x x_1) = _
  rw [hite]
  exact Finset.sum_congr rfl fun θ _ ↦ mul_comm _ _

end LinearSystems

end Papers.arxiv_2312_07455
