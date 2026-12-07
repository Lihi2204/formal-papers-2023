module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon J. A. Malham, "Coagulation,
   non-associative algebras and binary trees", arXiv:2307.00029 (v2),
   https://arxiv.org/abs/2307.00029. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00029.TreeAlgebra
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Leaf-Attachment, Branching, Budding, and Grading Operators on Planar Binary Trees

This module formalizes the combinatorial leaf-attachment, branching, extended branching, budding,
grading, and graded branching operators of Section 2 and Section 4 of Simon J. A. Malham,
*"Coagulation, non-associative algebras and binary trees"*, `arXiv:2307.00029v2`, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2307_00029.graftAtLeaf`, `Papers.arxiv_2307_00029.attachToTree`:
  combinatorial attachment of a planar binary tree `σ` to the free ends (leaves) of `τ`.
* `Papers.arxiv_2307_00029.treeAttachOp`, `Papers.arxiv_2307_00029.extendedBranchOp`:
  extended branching operators `B_σ` and `s ↦ B_s`.
* `Papers.arxiv_2307_00029.branchOp`, `Papers.arxiv_2307_00029.branchOp_mul`:
  the linear branching operator `B_∨` and its derivation law with respect to root-grafting.
* `Papers.arxiv_2307_00029.buddingOp`, `Papers.arxiv_2307_00029.buddingOp_bullet_eq_branchOp`:
  the bilinear budding operator `𝓑_p` and `𝓑_• = B_∨`.
* `Papers.arxiv_2307_00029.gradeOp`, `Papers.arxiv_2307_00029.gradedBranchOp`,
  `Papers.arxiv_2307_00029.gradedBuddingOp`: the grade operator `G`, graded branching
  `B̂_∨ = G ∘ B_∨`, graded budding `B̂_p = G ∘ 𝓑_p`, and concrete low-grade evaluations.
* `Papers.arxiv_2307_00029.decoratedLeftBud`, `Papers.arxiv_2307_00029.decoratedLeftBudOp`:
  left-budding on leaf-decorated planar binary trees (`FreeMagma α` and
  `FreeNonUnitalNonAssocAlgebra R α`).

## Source correspondence

* Section 2, Procedure `proc:branching` (`coagtrees.tex:365-375`), Definition
  `def:branchingoperator` (`coagtrees.tex:425-430`), Remark `rmk:extend` (`coagtrees.tex:432-436`),
  Example `ex:branching` (`coagtrees.tex:438-455`), Definition `def:gradingoperator` and example
  (`coagtrees.tex:502-511`), Example `ex:adapted` (`coagtrees.tex:513-526`), and Equation
  `eq:derivation` (`coagtrees.tex:536-540`).
* Section 4, Definition `def:budding` and budding examples (`coagtrees.tex:1004-1025`).
* Section 5(v), decorated binary tree left-budding (`coagtrees.tex:1574-1588`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_00029

open scoped BinaryTree

/-! ### Combinatorial leaf-attachment and extended branching -/

/-- Combinatorial attachment of a planar binary tree `σ` to the `i`-th free end (leaf) of `τ`
in left-to-right order. -/
def graftAtLeaf : (τ : BinaryTree Unit) → BinaryTree Unit → Fin τ.numLeaves → BinaryTree Unit
  | .nil, σ, _ => σ
  | .node () l r, σ, i =>
    Fin.addCases
      (fun i₁ : Fin l.numLeaves ↦ graftAtLeaf l σ i₁ △ r)
      (fun i₂ : Fin r.numLeaves ↦ l △ graftAtLeaf r σ i₂)
      (Fin.cast rfl i)

@[simp]
theorem graftAtLeaf_nil (σ : BinaryTree Unit)
    (i : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves) :
    graftAtLeaf .nil σ i = σ := rfl

@[simp]
theorem graftAtLeaf_node_left (l r σ : BinaryTree Unit) (i : Fin l.numLeaves) :
    graftAtLeaf (l △ r) σ (Fin.castAdd r.numLeaves i) = graftAtLeaf l σ i △ r := by
  simp [graftAtLeaf]

@[simp]
theorem graftAtLeaf_node_right (l r σ : BinaryTree Unit) (i : Fin r.numLeaves) :
    graftAtLeaf (l △ r) σ (Fin.natAdd l.numLeaves i) = l △ graftAtLeaf r σ i := by
  simp [graftAtLeaf]

/-- Attaching `σ` at any free end of `τ` produces a planar binary tree of grade `|τ| + |σ|`. -/
@[simp]
theorem numNodes_graftAtLeaf (τ σ : BinaryTree Unit) (i : Fin τ.numLeaves) :
    (graftAtLeaf τ σ i).numNodes = τ.numNodes + σ.numNodes := by
  induction τ with
  | nil => simp
  | node u l r ihl ihr =>
    cases u
    change (graftAtLeaf (l △ r) σ i).numNodes = (l.numNodes + r.numNodes + 1) + σ.numNodes
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · rw [graftAtLeaf_node_left, BinaryTree.numNodes, ihl]; omega
    · rw [graftAtLeaf_node_right, BinaryTree.numNodes, ihr]; omega

/-- Sum of trees obtained by attaching `σ` successively to each free end of a single tree `τ`. -/
def attachToTree (R : Type*) [Semiring R] (σ τ : BinaryTree Unit) : TreeSeries R :=
  ∑ i : Fin τ.numLeaves, basisTree R (graftAtLeaf τ σ i)

@[simp]
theorem attachToTree_bullet (R : Type*) [Semiring R] (σ : BinaryTree Unit) :
    attachToTree R σ bullet = basisTree R σ := by
  rw [bullet_def]
  unfold attachToTree
  exact Fin.sum_univ_one _

/-- Attaching `σ` to all free ends of `τ₁ △ τ₂` satisfies the derivation identity across left
and right subtrees. -/
theorem attachToTree_node (R : Type*) [Semiring R] (σ τ₁ τ₂ : BinaryTree Unit) :
    attachToTree R σ (τ₁ △ τ₂) =
      attachToTree R σ τ₁ * basisTree R τ₂ + basisTree R τ₁ * attachToTree R σ τ₂ := by
  unfold attachToTree
  change (∑ i : Fin (τ₁.numLeaves + τ₂.numLeaves), basisTree R (graftAtLeaf (τ₁ △ τ₂) σ i)) = _
  rw [Fin.sum_univ_add, Finset.sum_mul, Finset.mul_sum]
  simp only [graftAtLeaf_node_left, graftAtLeaf_node_right, basisTree_mul_basisTree]

theorem coeff_attachToTree_eq_zero_of_numNodes_ne (R : Type*) [Semiring R]
    {σ τ ρ : BinaryTree Unit} (h : ρ.numNodes ≠ τ.numNodes + σ.numNodes) :
    (attachToTree R σ τ).coeff ρ = 0 := by
  rw [attachToTree, TreeSeries.coeff_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [coeff_basisTree]
  exact ite_eq_right_iff.mpr fun hρ ↦ absurd (hρ ▸ numNodes_graftAtLeaf τ σ i) h

/-- Extended branching operator `B_σ` on formal tree series `TreeSeries R`, attaching `σ`
additively to every free end of each tree. -/
def treeAttachOp (R : Type*) [CommSemiring R] (σ : BinaryTree Unit) :
    TreeSeries R →ₗ[R] TreeSeries R where
  toFun f :=
    ⟨fun ρ ↦
      if σ.numNodes ≤ ρ.numNodes then
        ∑ τ ∈ BinaryTree.treesOfNumNodesEq (ρ.numNodes - σ.numNodes),
          f.coeff τ * (attachToTree R σ τ).coeff ρ
      else 0⟩
  map_add' f g := by
    ext ρ
    simp only [TreeSeries.coeff_add]
    split_ifs with h
    · simp [add_mul, Finset.sum_add_distrib]
    · simp
  map_smul' c f := by
    ext ρ
    simp only [TreeSeries.coeff_smul, RingHom.id_apply, smul_eq_mul]
    split_ifs with h
    · simp [mul_assoc, Finset.mul_sum]
    · simp

theorem coeff_treeAttachOp (R : Type*) [CommSemiring R] (σ : BinaryTree Unit) (f : TreeSeries R)
    (ρ : BinaryTree Unit) :
    (treeAttachOp R σ f).coeff ρ =
      if σ.numNodes ≤ ρ.numNodes then
        ∑ τ ∈ BinaryTree.treesOfNumNodesEq (ρ.numNodes - σ.numNodes),
          f.coeff τ * (attachToTree R σ τ).coeff ρ
      else 0 := rfl

@[simp]
theorem treeAttachOp_basisTree (R : Type*) [CommSemiring R] (σ τ : BinaryTree Unit) :
    treeAttachOp R σ (basisTree R τ) = attachToTree R σ τ := by
  ext ρ
  rw [coeff_treeAttachOp]
  split_ifs with hle
  · by_cases hnum : ρ.numNodes = τ.numNodes + σ.numNodes
    · have hsub : ρ.numNodes - σ.numNodes = τ.numNodes := by omega
      have hmem : τ ∈ BinaryTree.treesOfNumNodesEq (ρ.numNodes - σ.numNodes) :=
        BinaryTree.mem_treesOfNumNodesEq.mpr hsub.symm
      rw [Finset.sum_eq_single τ]
      · simp
      · intro τ' _ hne
        rw [coeff_basisTree, ite_eq_right_iff.mpr fun hEq ↦ absurd hEq hne, zero_mul]
      · intro hnot; exact absurd hmem hnot
    · rw [coeff_attachToTree_eq_zero_of_numNodes_ne R hnum]
      refine Finset.sum_eq_zero fun τ' _ ↦ ?_
      by_cases hτ : τ' = τ
      · subst hτ
        rw [coeff_attachToTree_eq_zero_of_numNodes_ne R hnum, mul_zero]
      · rw [coeff_basisTree, ite_eq_right_iff.mpr fun hEq ↦ absurd hEq hτ, zero_mul]
  · symm
    refine coeff_attachToTree_eq_zero_of_numNodes_ne R ?_
    omega

/-- Extended branching map `s ↦ B_s` for finite linear combinations `s` of planar binary trees,
satisfying `B_{a τ₁' + b τ₂'} = a B_{τ₁'} + b B_{τ₂'}`. -/
noncomputable def extendedBranchOp :
    FreeNonUnitalNonAssocAlgebra ℝ Unit →ₗ[ℝ] (TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ) where
  toFun s := s.coeff.sum fun m r ↦ r • treeAttachOp ℝ (freeMagmaToTree m)
  map_add' x y := by
    rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro _; exact zero_smul ℝ _
    · intro _ _ _; exact add_smul _ _ _
  map_smul' c x := by
    rw [MonoidAlgebra.coeff_smul, RingHom.id_apply, Finsupp.sum_smul_index]
    · rw [Finsupp.smul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [mul_smul]
    · intro _; exact zero_smul ℝ _

/-! ### Branching operator and derivation identity -/

/-- Linear branching operator `B_∨ : TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ`, attaching `∨` additively
to each free end of every tree. -/
def branchOp : TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ :=
  treeAttachOp ℝ vee

theorem branchOp_def : branchOp = treeAttachOp ℝ vee := rfl

@[simp]
theorem branchOp_basisTree (τ : BinaryTree Unit) :
    branchOp (basisTree ℝ τ) = attachToTree ℝ vee τ :=
  treeAttachOp_basisTree ℝ vee τ

@[simp]
theorem coeff_branchOp_nil (f : TreeSeries ℝ) : (branchOp f).coeff .nil = 0 := by
  rw [branchOp_def, coeff_treeAttachOp]
  simp

@[simp]
theorem coeff_branchOp_bullet (f : TreeSeries ℝ) : (branchOp f).coeff bullet = 0 :=
  coeff_branchOp_nil f

theorem coeff_branchOp_node (f : TreeSeries ℝ) (l r : BinaryTree Unit) :
    (branchOp f).coeff (l △ r) =
      ∑ τ ∈ BinaryTree.treesOfNumNodesEq (l.numNodes + r.numNodes),
        f.coeff τ * (attachToTree ℝ vee τ).coeff (l △ r) := by
  rw [branchOp_def, coeff_treeAttachOp]
  simp

private theorem sum_antidiag_filter_right {R : Type*} [CommSemiring R] (m : ℕ)
    (σ l r : BinaryTree Unit) (f g : TreeSeries R)
    (hm : m + 1 = l.numNodes + r.numNodes + 1 - σ.numNodes)
    (hσ : σ.numNodes ≤ l.numNodes + r.numNodes + 1) :
    (∑ ij ∈ Finset.antidiagonal m,
      ∑ τ₁ ∈ BinaryTree.treesOfNumNodesEq ij.1,
        ∑ τ₂ ∈ BinaryTree.treesOfNumNodesEq ij.2,
          f.coeff τ₁ * g.coeff τ₂ *
            (if τ₂ = r then (attachToTree R σ τ₁).coeff l else 0)) =
      (treeAttachOp R σ f).coeff l * g.coeff r := by
  rw [coeff_treeAttachOp]
  split_ifs with hl
  · rw [Finset.sum_eq_single (l.numNodes - σ.numNodes, r.numNodes)]
    · rw [Finset.sum_comm, Finset.sum_eq_single r]
      · simp only [↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun τ₁ _ ↦ by ring
      · intro τ₂ _ hne; simp [hne]
      · intro hnot; exact absurd (BinaryTree.mem_treesOfNumNodesEq_numNodes r) hnot
    · intro ij hij hne
      refine Finset.sum_eq_zero fun τ₁ _ ↦ Finset.sum_eq_zero fun τ₂ hτ₂ ↦ ?_
      by_cases hτr : τ₂ = r
      · subst hτr; exfalso; apply hne
        have hr2 := BinaryTree.mem_treesOfNumNodesEq.mp hτ₂
        have had := Finset.mem_antidiagonal.mp hij
        ext <;> omega
      · simp [hτr]
    · intro hnot; exfalso; apply hnot
      rw [Finset.mem_antidiagonal]; omega
  · rw [zero_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ Finset.sum_eq_zero fun τ₁ hτ₁ ↦
      Finset.sum_eq_zero fun τ₂ hτ₂ ↦ ?_
    by_cases hτr : τ₂ = r
    · subst hτr; exfalso; apply hl
      have h1 := BinaryTree.mem_treesOfNumNodesEq.mp hτ₁
      have h2 := BinaryTree.mem_treesOfNumNodesEq.mp hτ₂
      have had := Finset.mem_antidiagonal.mp hij
      omega
    · simp [hτr]

private theorem sum_antidiag_filter_left {R : Type*} [CommSemiring R] (m : ℕ)
    (σ l r : BinaryTree Unit) (f g : TreeSeries R)
    (hm : m + 1 = l.numNodes + r.numNodes + 1 - σ.numNodes)
    (hσ : σ.numNodes ≤ l.numNodes + r.numNodes + 1) :
    (∑ ij ∈ Finset.antidiagonal m,
      ∑ τ₁ ∈ BinaryTree.treesOfNumNodesEq ij.1,
        ∑ τ₂ ∈ BinaryTree.treesOfNumNodesEq ij.2,
          f.coeff τ₁ * g.coeff τ₂ *
            (if τ₁ = l then (attachToTree R σ τ₂).coeff r else 0)) =
      f.coeff l * (treeAttachOp R σ g).coeff r := by
  rw [coeff_treeAttachOp]
  split_ifs with hr
  · rw [Finset.sum_eq_single (l.numNodes, r.numNodes - σ.numNodes)]
    · rw [Finset.sum_eq_single l]
      · simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ₂ _ ↦ by ring
      · intro τ₁ _ hne; simp [hne]
      · intro hnot; exact absurd (BinaryTree.mem_treesOfNumNodesEq_numNodes l) hnot
    · intro ij hij hne
      refine Finset.sum_eq_zero fun τ₁ hτ₁ ↦ Finset.sum_eq_zero fun τ₂ _ ↦ ?_
      by_cases hτl : τ₁ = l
      · subst hτl; exfalso; apply hne
        have hl1 := BinaryTree.mem_treesOfNumNodesEq.mp hτ₁
        have had := Finset.mem_antidiagonal.mp hij
        ext <;> omega
      · simp [hτl]
    · intro hnot; exfalso; apply hnot
      rw [Finset.mem_antidiagonal]; omega
  · rw [mul_zero]
    refine Finset.sum_eq_zero fun ij hij ↦ Finset.sum_eq_zero fun τ₁ hτ₁ ↦
      Finset.sum_eq_zero fun τ₂ hτ₂ ↦ ?_
    by_cases hτl : τ₁ = l
    · subst hτl; exfalso; apply hr
      have h1 := BinaryTree.mem_treesOfNumNodesEq.mp hτ₁
      have h2 := BinaryTree.mem_treesOfNumNodesEq.mp hτ₂
      have had := Finset.mem_antidiagonal.mp hij
      omega
    · simp [hτl]

/-- Derivation property of `treeAttachOp` with respect to root-grafting:
`B_σ (f * g) = B_σ f * g + f * B_σ g`. -/
theorem treeAttachOp_mul (R : Type*) [CommSemiring R] (σ : BinaryTree Unit)
    (f g : TreeSeries R) :
    treeAttachOp R σ (f * g) = treeAttachOp R σ f * g + f * treeAttachOp R σ g := by
  ext ρ
  cases ρ with
  | nil =>
    rw [TreeSeries.coeff_add, TreeSeries.coeff_mul_nil, TreeSeries.coeff_mul_nil, add_zero,
      coeff_treeAttachOp]
    split_ifs with h
    · have hsub0 : (BinaryTree.nil : BinaryTree Unit).numNodes - σ.numNodes = 0 := by simp
      rw [hsub0, BinaryTree.treesOfNumNodesEq_zero, Finset.sum_singleton,
        TreeSeries.coeff_mul_nil, zero_mul]
    · rfl
  | node u l r =>
    cases u
    change (treeAttachOp R σ (f * g)).coeff (l △ r) =
      (treeAttachOp R σ f).coeff l * g.coeff r + f.coeff l * (treeAttachOp R σ g).coeff r
    have hcoeff_left : ∀ τ₁ τ₂ : BinaryTree Unit,
        (attachToTree R σ (τ₁ △ τ₂)).coeff (l △ r) =
          (if τ₂ = r then (attachToTree R σ τ₁).coeff l else 0) +
            (if τ₁ = l then (attachToTree R σ τ₂).coeff r else 0) := by
      intro τ₁ τ₂
      rw [attachToTree_node]
      simp only [TreeSeries.coeff_add, TreeSeries.coeff_mul_node, coeff_basisTree,
        mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
      congr 1
      · by_cases h2 : τ₂ = r
        · subst h2; simp
        · have h2' : r ≠ τ₂ := Ne.symm h2; simp [h2, h2']
      · by_cases h1 : τ₁ = l
        · subst h1; simp
        · have h1' : l ≠ τ₁ := Ne.symm h1; simp [h1, h1']
    by_cases hzero : σ.numNodes = 0
    · have hσnil : σ = .nil := by
        cases σ with
        | nil => rfl
        | node u a b => simp at hzero
      subst hσnil
      have hself : ∀ τ : BinaryTree Unit,
          attachToTree R .nil τ = (τ.numLeaves : R) • basisTree R τ := by
        intro τ
        unfold attachToTree
        have hgraft : ∀ i : Fin τ.numLeaves, graftAtLeaf τ .nil i = τ := by
          intro i
          induction τ with
          | nil => rfl
          | node u a b iha ihb =>
            cases u
            refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
            · change graftAtLeaf (a △ b) .nil (Fin.castAdd b.numLeaves i₁) = a △ b
              rw [graftAtLeaf_node_left, iha]
            · change graftAtLeaf (a △ b) .nil (Fin.natAdd a.numLeaves i₂) = a △ b
              rw [graftAtLeaf_node_right, ihb]
        simp [hgraft, Nat.cast_smul_eq_nsmul]
      have heval : ∀ (h : TreeSeries R) (t : BinaryTree Unit),
          (treeAttachOp R .nil h).coeff t = h.coeff t * (t.numLeaves : R) := by
        intro h t
        rw [coeff_treeAttachOp]
        simp only [BinaryTree.numNodes, zero_le, ↓reduceIte, Nat.sub_zero]
        rw [Finset.sum_eq_single t]
        · simp [hself]
        · intro t' _ hne
          rw [hself, TreeSeries.coeff_smul, coeff_basisTree,
            ite_eq_right_iff.mpr fun hEq ↦ absurd hEq.symm hne, smul_zero, mul_zero]
        · intro hnot
          exact absurd (BinaryTree.mem_treesOfNumNodesEq_numNodes t) hnot
      rw [heval (f * g) (l △ r), heval f l, heval g r]
      change (f.coeff l * g.coeff r) * (((l.numLeaves + r.numLeaves : ℕ) : R)) =
        f.coeff l * (l.numLeaves : R) * g.coeff r +
          f.coeff l * (g.coeff r * (r.numLeaves : R))
      push_cast
      ring
    · have hpos : 1 ≤ σ.numNodes := Nat.pos_of_ne_zero hzero
      have hlr : (l △ r).numNodes = l.numNodes + r.numNodes + 1 := rfl
      rw [coeff_treeAttachOp R σ (f * g) (l △ r)]
      by_cases hσ : σ.numNodes ≤ (l △ r).numNodes
      · have hσ' : σ.numNodes ≤ l.numNodes + r.numNodes + 1 := hlr ▸ hσ
        rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hσ hnot]
        by_cases hlt : σ.numNodes < l.numNodes + r.numNodes + 1
        · set m := l.numNodes + r.numNodes + 1 - σ.numNodes - 1
          have hm : m + 1 = l.numNodes + r.numNodes + 1 - σ.numNodes :=
            Nat.sub_add_cancel (Nat.le_sub_of_add_le (by omega))
          have hm' : m + 1 = (l △ r).numNodes - σ.numNodes := by rw [hlr]; exact hm
          rw [← hm', sum_treesOfNumNodesEq_succ]
          have hsplit :
              (∑ ij ∈ Finset.antidiagonal m,
                ∑ τ₁ ∈ BinaryTree.treesOfNumNodesEq ij.1,
                  ∑ τ₂ ∈ BinaryTree.treesOfNumNodesEq ij.2,
                    (f * g).coeff (τ₁ △ τ₂) * (attachToTree R σ (τ₁ △ τ₂)).coeff (l △ r)) =
              (∑ ij ∈ Finset.antidiagonal m,
                ∑ τ₁ ∈ BinaryTree.treesOfNumNodesEq ij.1,
                  ∑ τ₂ ∈ BinaryTree.treesOfNumNodesEq ij.2,
                    f.coeff τ₁ * g.coeff τ₂ *
                      (if τ₂ = r then (attachToTree R σ τ₁).coeff l else 0)) +
              (∑ ij ∈ Finset.antidiagonal m,
                ∑ τ₁ ∈ BinaryTree.treesOfNumNodesEq ij.1,
                  ∑ τ₂ ∈ BinaryTree.treesOfNumNodesEq ij.2,
                    f.coeff τ₁ * g.coeff τ₂ *
                      (if τ₁ = l then (attachToTree R σ τ₂).coeff r else 0)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun ij _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
            change (f.coeff τ₁ * g.coeff τ₂) * (attachToTree R σ (τ₁ △ τ₂)).coeff (l △ r) = _
            rw [hcoeff_left, mul_add]
          rw [hsplit, sum_antidiag_filter_right m σ l r f g hm hσ',
            sum_antidiag_filter_left m σ l r f g hm hσ']
        · have heq : (l △ r).numNodes - σ.numNodes = 0 := by rw [hlr]; omega
          have hl : ¬ σ.numNodes ≤ l.numNodes := by omega
          have hr : ¬ σ.numNodes ≤ r.numNodes := by omega
          rw [heq, BinaryTree.treesOfNumNodesEq_zero, Finset.sum_singleton,
            TreeSeries.coeff_mul_nil, zero_mul, coeff_treeAttachOp, coeff_treeAttachOp,
            ite_eq_right_iff.mpr fun hle ↦ absurd hle hl,
            ite_eq_right_iff.mpr fun hle ↦ absurd hle hr]
          ring
      · have hσ' : ¬ σ.numNodes ≤ l.numNodes + r.numNodes + 1 := hlr ▸ hσ
        rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hσ, coeff_treeAttachOp, coeff_treeAttachOp]
        have hl : ¬ σ.numNodes ≤ l.numNodes := by omega
        have hr : ¬ σ.numNodes ≤ r.numNodes := by omega
        rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle hl,
          ite_eq_right_iff.mpr fun hle ↦ absurd hle hr]
        ring

/-- Derivation law for the branching operator `B_∨` with respect to root-grafting:
`B_∨ (f * g) = B_∨ f * g + f * B_∨ g`. -/
theorem branchOp_mul (f g : TreeSeries ℝ) :
    branchOp (f * g) = branchOp f * g + f * branchOp g :=
  treeAttachOp_mul ℝ vee f g

/-! ### Budding, grading, and graded branching operators -/

/-- Bilinear budding operator `𝓑_p : TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ` on formal tree series
`p, f ∈ TreeSeries ℝ`, replacing each free end of `τ` with `τ' △ •`. -/
def buddingOp : TreeSeries ℝ →ₗ[ℝ] (TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ) where
  toFun p :=
    { toFun := fun f ↦
        ⟨fun ρ ↦
          match ρ with
          | .nil => 0
          | .node () l r =>
            ∑ ij ∈ Finset.antidiagonal (l.numNodes + r.numNodes),
              ∑ τ' ∈ BinaryTree.treesOfNumNodesEq ij.1,
                ∑ τ ∈ BinaryTree.treesOfNumNodesEq ij.2,
                  p.coeff τ' * f.coeff τ * (attachToTree ℝ (τ' △ bullet) τ).coeff (l △ r)⟩
      map_add' := fun f g ↦ by
        ext ρ; cases ρ with
        | nil => simp
        | node u l r =>
          cases u
          simp only [TreeSeries.coeff_add, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        ext ρ; cases ρ with
        | nil => simp
        | node u l r =>
          cases u
          simp only [TreeSeries.coeff_smul, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ij _ ↦ Finset.sum_congr rfl fun τ' _ ↦
            Finset.sum_congr rfl fun τ _ ↦ by ring }
  map_add' p q := by
    ext f ρ
    cases ρ with
    | nil => simp
    | node u l r =>
      cases u
      dsimp
      simp only [add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    ext f ρ
    cases ρ with
    | nil => simp
    | node u l r =>
      cases u
      dsimp
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ij _ ↦ Finset.sum_congr rfl fun τ' _ ↦
        Finset.sum_congr rfl fun τ _ ↦ by ring

theorem coeff_buddingOp_nil (p f : TreeSeries ℝ) :
    (buddingOp p f).coeff .nil = 0 := rfl

theorem coeff_buddingOp_node (p f : TreeSeries ℝ) (l r : BinaryTree Unit) :
    (buddingOp p f).coeff (l △ r) =
      ∑ ij ∈ Finset.antidiagonal (l.numNodes + r.numNodes),
        ∑ τ' ∈ BinaryTree.treesOfNumNodesEq ij.1,
          ∑ τ ∈ BinaryTree.treesOfNumNodesEq ij.2,
            p.coeff τ' * f.coeff τ * (attachToTree ℝ (τ' △ bullet) τ).coeff (l △ r) := rfl

@[simp]
theorem buddingOp_basisTree (τ' : BinaryTree Unit) :
    buddingOp (basisTree ℝ τ') = treeAttachOp ℝ (τ' △ bullet) := by
  ext f ρ
  cases ρ with
  | nil =>
    rw [coeff_buddingOp_nil, coeff_treeAttachOp]
    simp
  | node u l r =>
    cases u
    change (buddingOp (basisTree ℝ τ') f).coeff (l △ r) =
      (treeAttachOp ℝ (τ' △ bullet) f).coeff (l △ r)
    rw [coeff_buddingOp_node, coeff_treeAttachOp]
    split_ifs with hle
    · have hτ' : τ'.numNodes ≤ l.numNodes + r.numNodes := by
        change τ'.numNodes + 0 + 1 ≤ l.numNodes + r.numNodes + 1 at hle; omega
      rw [Finset.sum_eq_single (τ'.numNodes, l.numNodes + r.numNodes - τ'.numNodes)]
      · rw [Finset.sum_eq_single τ']
        · have hsub : (l △ r).numNodes - (τ' △ bullet).numNodes =
              l.numNodes + r.numNodes - τ'.numNodes := by
            change l.numNodes + r.numNodes + 1 - (τ'.numNodes + 0 + 1) = _; omega
          rw [hsub]
          simp
        · intro σ _ hne
          refine Finset.sum_eq_zero fun τ _ ↦ ?_
          rw [coeff_basisTree, ite_eq_right_iff.mpr fun hEq ↦ absurd hEq hne, zero_mul, zero_mul]
        · intro hnot
          exact absurd (BinaryTree.mem_treesOfNumNodesEq_numNodes τ') hnot
      · intro ij hij hne
        refine Finset.sum_eq_zero fun σ hσ ↦ Finset.sum_eq_zero fun τ _ ↦ ?_
        by_cases hστ : σ = τ'
        · subst hστ
          exfalso; apply hne
          have h1 := BinaryTree.mem_treesOfNumNodesEq.mp hσ
          have had := Finset.mem_antidiagonal.mp hij
          ext <;> omega
        · rw [coeff_basisTree, ite_eq_right_iff.mpr fun hEq ↦ absurd hEq hστ, zero_mul, zero_mul]
      · intro hnot
        exfalso; apply hnot
        rw [Finset.mem_antidiagonal]; omega
    · refine Finset.sum_eq_zero fun ij hij ↦ Finset.sum_eq_zero fun σ hσ ↦
        Finset.sum_eq_zero fun τ _ ↦ ?_
      by_cases hστ : σ = τ'
      · subst hστ
        exfalso; apply hle
        have h1 := BinaryTree.mem_treesOfNumNodesEq.mp hσ
        have had := Finset.mem_antidiagonal.mp hij
        change σ.numNodes + 0 + 1 ≤ l.numNodes + r.numNodes + 1
        omega
      · rw [coeff_basisTree, ite_eq_right_iff.mpr fun hEq ↦ absurd hEq hστ, zero_mul, zero_mul]

/-- Budding with the grade-`0` tree `•` coincides with the branching operator `B_∨`. -/
theorem buddingOp_bullet_eq_branchOp : buddingOp (basisTree ℝ bullet) = branchOp :=
  buddingOp_basisTree bullet

/-- Explicit budding evaluations: `𝓑_{τ'}(•) = τ' △ •` and
`𝓑_{τ'}(∨) = (τ' △ •) △ • + • △ (τ' △ •)`. -/
theorem buddingOp_examples (τ' : BinaryTree Unit) :
    buddingOp (basisTree ℝ τ') (basisTree ℝ bullet) = basisTree ℝ (τ' △ bullet) ∧
      buddingOp (basisTree ℝ τ') (basisTree ℝ vee) =
        basisTree ℝ ((τ' △ bullet) △ bullet) + basisTree ℝ (bullet △ (τ' △ bullet)) := by
  rw [buddingOp_basisTree, treeAttachOp_basisTree, treeAttachOp_basisTree, attachToTree_bullet]
  refine ⟨rfl, ?_⟩
  rw [vee_def, attachToTree_node, attachToTree_bullet, basisTree_mul_basisTree,
    basisTree_mul_basisTree]

/-- Grade linear endomorphism `G : TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ`, normalizing every
positive-grade tree `τ` (`0 < |τ|`) by `1 / |τ|` and vanishing on `•`. -/
noncomputable def gradeOp : TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ where
  toFun f := ⟨fun τ ↦ if τ.numNodes = 0 then 0 else (τ.numNodes : ℝ)⁻¹ * f.coeff τ⟩
  map_add' f g := by
    ext τ
    simp only [TreeSeries.coeff_add]
    split_ifs <;> ring
  map_smul' c f := by
    ext τ
    simp only [TreeSeries.coeff_smul, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring

theorem coeff_gradeOp (f : TreeSeries ℝ) (τ : BinaryTree Unit) :
    (gradeOp f).coeff τ = if τ.numNodes = 0 then 0 else (τ.numNodes : ℝ)⁻¹ * f.coeff τ := rfl

@[simp]
theorem coeff_gradeOp_of_pos (f : TreeSeries ℝ) {τ : BinaryTree Unit} (h : 0 < τ.numNodes) :
    (gradeOp f).coeff τ = (τ.numNodes : ℝ)⁻¹ * f.coeff τ := by
  rw [coeff_gradeOp, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.ne_of_gt h)]

@[simp]
theorem gradeOp_basisTree_of_pos {τ : BinaryTree Unit} (h : 0 < τ.numNodes) :
    gradeOp (basisTree ℝ τ) = (τ.numNodes : ℝ)⁻¹ • basisTree ℝ τ := by
  ext σ
  by_cases hστ : σ = τ
  · subst hστ; simp [coeff_gradeOp_of_pos _ h]
  · simp [coeff_gradeOp, coeff_basisTree, hστ]

/-- Explicit grading evaluations on grade-`2` and grade-`3` planar binary trees. -/
theorem gradeOp_examples :
    gradeOp (basisTree ℝ (vee △ bullet)) = (1 / 2 : ℝ) • basisTree ℝ (vee △ bullet) ∧
      gradeOp (basisTree ℝ ((bullet △ vee) △ bullet)) =
        (1 / 3 : ℝ) • basisTree ℝ ((bullet △ vee) △ bullet) := by
  constructor
  · rw [gradeOp_basisTree_of_pos (by simp)]; simp
  · rw [gradeOp_basisTree_of_pos (by simp)]; simp

/-- Graded branching operator `B̂_∨ = G ∘ B_∨`. -/
noncomputable def gradedBranchOp : TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ :=
  gradeOp.comp branchOp

theorem gradedBranchOp_def : gradedBranchOp = gradeOp.comp branchOp := rfl

@[simp]
theorem coeff_gradedBranchOp_nil (f : TreeSeries ℝ) : (gradedBranchOp f).coeff .nil = 0 := by
  rw [gradedBranchOp_def, LinearMap.comp_apply, coeff_gradeOp]
  simp

@[simp]
theorem coeff_gradedBranchOp_of_pos (f : TreeSeries ℝ) {τ : BinaryTree Unit}
    (h : 0 < τ.numNodes) :
    (gradedBranchOp f).coeff τ = (τ.numNodes : ℝ)⁻¹ * (branchOp f).coeff τ := by
  rw [gradedBranchOp_def, LinearMap.comp_apply, coeff_gradeOp_of_pos _ h]

/-- Graded budding operator `B̂_p = G ∘ 𝓑_p`. -/
noncomputable def gradedBuddingOp : TreeSeries ℝ →ₗ[ℝ] (TreeSeries ℝ →ₗ[ℝ] TreeSeries ℝ) where
  toFun p := gradeOp.comp (buddingOp p)
  map_add' p q := by ext f τ; simp
  map_smul' c p := by ext f τ; simp

@[simp]
theorem gradedBuddingOp_bullet_eq_gradedBranchOp :
    gradedBuddingOp (basisTree ℝ bullet) = gradedBranchOp := by
  ext f τ
  change (gradeOp (buddingOp (basisTree ℝ bullet) f)).coeff τ = (gradedBranchOp f).coeff τ
  rw [buddingOp_bullet_eq_branchOp, gradedBranchOp_def, LinearMap.comp_apply]

/-- Explicit evaluations of `B_∨`, `B_∨²`, and `B̂_∨²` on low-grade planar binary trees. -/
theorem branchOp_and_gradedBranchOp_examples :
    branchOp (basisTree ℝ bullet) = basisTree ℝ vee ∧
      branchOp (basisTree ℝ vee) =
        basisTree ℝ (bullet △ vee) + basisTree ℝ (vee △ bullet) ∧
      branchOp (branchOp (basisTree ℝ vee)) =
        basisTree ℝ (bullet △ (bullet △ vee)) +
          basisTree ℝ (bullet △ (vee △ bullet)) +
          (2 : ℝ) • basisTree ℝ (vee △ vee) +
          basisTree ℝ ((bullet △ vee) △ bullet) +
          basisTree ℝ ((vee △ bullet) △ bullet) ∧
      gradedBranchOp (gradedBranchOp (basisTree ℝ vee)) =
        (1 / 6 : ℝ) •
          (basisTree ℝ (bullet △ (bullet △ vee)) +
            basisTree ℝ (bullet △ (vee △ bullet)) +
            (2 : ℝ) • basisTree ℝ (vee △ vee) +
            basisTree ℝ ((bullet △ vee) △ bullet) +
            basisTree ℝ ((vee △ bullet) △ bullet)) := by
  have hb0 : branchOp (basisTree ℝ bullet) = basisTree ℝ vee := by
    rw [branchOp_basisTree, attachToTree_bullet]
  have hb1 : branchOp (basisTree ℝ vee) =
      basisTree ℝ (bullet △ vee) + basisTree ℝ (vee △ bullet) := by
    rw [branchOp_basisTree, vee_def, attachToTree_node, attachToTree_bullet,
      basisTree_mul_basisTree, basisTree_mul_basisTree, add_comm]
  have hb2 : branchOp (branchOp (basisTree ℝ vee)) =
      basisTree ℝ (bullet △ (bullet △ vee)) +
        basisTree ℝ (bullet △ (vee △ bullet)) +
        (2 : ℝ) • basisTree ℝ (vee △ vee) +
        basisTree ℝ ((bullet △ vee) △ bullet) +
        basisTree ℝ ((vee △ bullet) △ bullet) := by
    rw [hb1, map_add, branchOp_basisTree, branchOp_basisTree, attachToTree_node, attachToTree_node,
      attachToTree_bullet]
    have hbv : attachToTree ℝ vee vee =
        basisTree ℝ (bullet △ vee) + basisTree ℝ (vee △ bullet) := by
      rw [← branchOp_basisTree, hb1]
    rw [hbv]
    simp only [add_mul, mul_add, basisTree_mul_basisTree]
    ext τ
    simp only [TreeSeries.coeff_add, TreeSeries.coeff_smul, smul_eq_mul]
    ring
  refine ⟨hb0, hb1, hb2, ?_⟩
  have hg1 : gradedBranchOp (basisTree ℝ vee) =
      (1 / 2 : ℝ) • (basisTree ℝ (bullet △ vee) + basisTree ℝ (vee △ bullet)) := by
    rw [gradedBranchOp_def, LinearMap.comp_apply, hb1, map_add,
      gradeOp_basisTree_of_pos (by simp), gradeOp_basisTree_of_pos (by simp)]
    ext τ
    simp only [TreeSeries.coeff_add, TreeSeries.coeff_smul, coeff_basisTree, smul_eq_mul,
      BinaryTree.numNodes, numNodes_bullet, numNodes_vee]
    split_ifs <;> norm_num
  rw [hg1, map_smul, gradedBranchOp_def, LinearMap.comp_apply, ← hb1, hb2]
  simp only [map_add, map_smul,
    gradeOp_basisTree_of_pos (by simp : 0 < (bullet △ (bullet △ vee)).numNodes),
    gradeOp_basisTree_of_pos (by simp : 0 < (bullet △ (vee △ bullet)).numNodes),
    gradeOp_basisTree_of_pos (by simp : 0 < (vee △ vee).numNodes),
    gradeOp_basisTree_of_pos (by simp : 0 < ((bullet △ vee) △ bullet).numNodes),
    gradeOp_basisTree_of_pos (by simp : 0 < ((vee △ bullet) △ bullet).numNodes)]
  ext τ
  simp only [TreeSeries.coeff_add, TreeSeries.coeff_smul, coeff_basisTree, smul_eq_mul,
    BinaryTree.numNodes, numNodes_bullet, numNodes_vee]
  split_ifs <;> norm_num

/-! ### Leaf-decorated planar binary tree left-budding -/

/-- Left-budding of a leaf-decorated planar binary tree `σ : FreeMagma α` onto `τ : FreeMagma α`
inside `FreeNonUnitalNonAssocAlgebra R α`, extending each leaf `b` of `τ` to `σ * of b` and acting
as a derivation across internal binary graftings. -/
noncomputable def decoratedLeftBud (R : Type*) [CommSemiring R] {α : Type*} (σ : FreeMagma α) :
    FreeMagma α → FreeNonUnitalNonAssocAlgebra R α
  | .of b => MonoidAlgebra.ofMagma R (FreeMagma α) (σ * .of b)
  | x * y =>
    decoratedLeftBud R σ x * MonoidAlgebra.ofMagma R (FreeMagma α) y +
      MonoidAlgebra.ofMagma R (FreeMagma α) x * decoratedLeftBud R σ y

@[simp]
theorem decoratedLeftBud_of (R : Type*) [CommSemiring R] {α : Type*} (σ : FreeMagma α) (b : α) :
    decoratedLeftBud R σ (.of b) = MonoidAlgebra.ofMagma R (FreeMagma α) (σ * .of b) := rfl

@[simp]
theorem decoratedLeftBud_mul (R : Type*) [CommSemiring R] {α : Type*} (σ x y : FreeMagma α) :
    decoratedLeftBud R σ (x * y) =
      decoratedLeftBud R σ x * MonoidAlgebra.ofMagma R (FreeMagma α) y +
        MonoidAlgebra.ofMagma R (FreeMagma α) x * decoratedLeftBud R σ y := rfl

/-- Linear extension of leaf-decorated left-budding `𝓑_σ` to `FreeNonUnitalNonAssocAlgebra R α`. -/
noncomputable def decoratedLeftBudOp (R : Type*) [CommSemiring R] {α : Type*} (σ : FreeMagma α) :
    FreeNonUnitalNonAssocAlgebra R α →ₗ[R] FreeNonUnitalNonAssocAlgebra R α where
  toFun x := x.coeff.sum fun τ r ↦ r • decoratedLeftBud R σ τ
  map_add' x y := by
    rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro _; exact zero_smul R _
    · intro _ _ _; exact add_smul _ _ _
  map_smul' c x := by
    rw [MonoidAlgebra.coeff_smul, RingHom.id_apply, Finsupp.sum_smul_index]
    · rw [Finsupp.smul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp [mul_smul]
    · intro _; exact zero_smul R _

@[simp]
theorem decoratedLeftBudOp_single (R : Type*) [CommSemiring R] {α : Type*} (σ τ : FreeMagma α)
    (r : R) :
    decoratedLeftBudOp R σ (MonoidAlgebra.single τ r) = r • decoratedLeftBud R σ τ := by
  change (MonoidAlgebra.single τ r).coeff.sum (fun m c ↦ c • decoratedLeftBud R σ m) = _
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_smul R (decoratedLeftBud R σ τ))]

/-- Multi-generator decorated left-budding identities `𝓑_∘(•) = [[∘][•]]` and
`𝓑_∘([[•][⋄]]) = [[[∘][•]][⋄]] + [[•][[∘][⋄]]]`. -/
theorem decoratedLeftBud_examples (R : Type*) [CommSemiring R] {α : Type*} (c b d : α) :
    decoratedLeftBudOp R (.of c) (MonoidAlgebra.ofMagma R (FreeMagma α) (.of b)) =
      MonoidAlgebra.ofMagma R (FreeMagma α) (.of c * .of b) ∧
    decoratedLeftBudOp R (.of c) (MonoidAlgebra.ofMagma R (FreeMagma α) (.of b * .of d)) =
      MonoidAlgebra.ofMagma R (FreeMagma α) ((.of c * .of b) * .of d) +
        MonoidAlgebra.ofMagma R (FreeMagma α) (.of b * (.of c * .of d)) := by
  simp [MonoidAlgebra.ofMagma_apply, MonoidAlgebra.single_mul_single]

end Papers.arxiv_2307_00029
