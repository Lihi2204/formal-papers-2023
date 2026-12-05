module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V A Kandappan, Vaishnavi Gujjula, Sivaram
   Ambikasaran, "HODLR3D: Hierarchical matrices for $N$-body problems in three dimensions",
   arXiv:2307.16303 (v1), https://arxiv.org/abs/2307.16303. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16303.PivotAndClusters
public import Papers.arxiv_2307_16303.RankScalingAndErrata

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2307_16303.PairCounts

/-!
# HODLR3D Matrix-Vector Product, Exact Recovery, and 3D Laplace Approximation

Formalizes the HODLR3D matrix-vector product (`hodlr3dMatVec`, `\label{alg:matvec}`) and its
CUR pivot-LU specialization (`hodlr3dCURMatVec`), proves exact recovery of `K *ᵥ ψ` both for
exact interaction-list blocks (`hodlr3dMatVec_exact`) and rank-preserving CUR pivot
factorizations (`hodlr3dCURMatVec_exact_of_blockRank`), derives the rowwise block-residual error
bound, and proves the global `< ε` 3D Laplace approximation (`laplace_hodlr3d_approx`) and
asymptotic $\mathcal{O}(\log^3 N)$ compressed-rank scaling
(`hodlr3d_laplace_quasiUniform_scaling`).

## Main declarations

- `hodlr3dMatVec`, `hodlr3dMatVec_apply`, `hodlr3dMatVec_def`, `hodlr3dCURMatVec`,
  `hodlr3dCURMatVec_apply`, `hodlr3dCURMatVec_def`: HODLR3D and CUR matrix-vector products.
- `hodlr3dMatVec_exact`, `hodlr3dCURMatVec_eq_hodlr3dMatVec`,
  `hodlr3dCURMatVec_exact_of_blockRank`: exact algebraic recovery theorems.
- `hodlr3dMatVec_approx_error_le`, `laplace_hodlr3d_approx`,
  `hodlr3d_laplace_quasiUniform_scaling`: global 3D Laplace approximation error and
  $\mathcal{O}(\log^3 N)$ compressed-rank scaling.

## Source correspondence

- `mainArticle.tex`: `\label{ssec:HODLR3DRepres}` (lines 803–823),
  `\eqref{eq:prank}`, `\eqref{eq:LR}`, `\label{alg:initialization}`, `\label{alg:matvec}`
  (lines 845–876).
-/

@[expose] public section

namespace Papers.arxiv_2307_16303

open scoped Matrix

/-! ### HODLR3D Matrix-Vector Product, Exact Recovery, and Laplace Approximation -/

section HODLR3DAlgorithm

/-- HODLR3D hierarchical matrix-vector product: sums dense leaf interactions over self, edge-, and
face-sharing clusters at level `L`, together with compressed level-`1..L` interaction-list blocks
`M l i j`. -/
noncomputable def hodlr3dMatVec {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (B : Cube3D) (L : ℕ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (M : (l : Fin L) → OctreeCoord (l.val + 1) → OctreeCoord (l.val + 1) →
      Matrix (Fin N) (Fin N) ℝ)
    (ψ : Fin N → ℝ) (p : Fin N) : ℝ :=
  (∑ i : OctreeCoord L, if p ∈ cluster B L r i then
      (∑ q ∈ cluster B L r i, K p q * ψ q) +
        (∑ j ∈ finsetE i, ∑ q ∈ cluster B L r j, K p q * ψ q) +
        (∑ j ∈ finsetF i, ∑ q ∈ cluster B L r j, K p q * ψ q) else 0) +
  ∑ l : Fin L, ∑ i : OctreeCoord (l.val + 1), if p ∈ cluster B (l.val + 1) r i then
      ∑ j ∈ interactionList i, ∑ q ∈ cluster B (l.val + 1) r j, M l i j p q * ψ q else 0

/-- Entrywise characterization of `hodlr3dMatVec` at row `p`. -/
theorem hodlr3dMatVec_apply {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (B : Cube3D) (L : ℕ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (M : (l : Fin L) → OctreeCoord (l.val + 1) → OctreeCoord (l.val + 1) →
      Matrix (Fin N) (Fin N) ℝ)
    (ψ : Fin N → ℝ) (p : Fin N) :
    hodlr3dMatVec K B L r M ψ p =
      (∑ i : OctreeCoord L, if p ∈ cluster B L r i then
          (∑ q ∈ cluster B L r i, K p q * ψ q) +
            (∑ j ∈ finsetE i, ∑ q ∈ cluster B L r j, K p q * ψ q) +
            (∑ j ∈ finsetF i, ∑ q ∈ cluster B L r j, K p q * ψ q) else 0) +
      ∑ l : Fin L, ∑ i : OctreeCoord (l.val + 1), if p ∈ cluster B (l.val + 1) r i then
          ∑ j ∈ interactionList i, ∑ q ∈ cluster B (l.val + 1) r j, M l i j p q * ψ q
        else 0 := rfl

/-- Definitional expansion of `hodlr3dMatVec`. -/
theorem hodlr3dMatVec_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (B : Cube3D) (L : ℕ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (M : (l : Fin L) → OctreeCoord (l.val + 1) → OctreeCoord (l.val + 1) →
      Matrix (Fin N) (Fin N) ℝ)
    (ψ : Fin N → ℝ) :
    hodlr3dMatVec K B L r M ψ = fun p ↦ hodlr3dMatVec K B L r M ψ p := rfl

/-- CUR specialization of the HODLR3D matrix-vector product using stored row/column pivots `σ, τ`
and triangular LU factors `L_fac, R_fac` on each interaction-list block. -/
noncomputable def hodlr3dCURMatVec {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (B : Cube3D) (L : ℕ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (rk : (l : Fin L) → OctreeCoord (l.val + 1) → OctreeCoord (l.val + 1) → ℕ)
    (σ : (l : Fin L) → (i j : OctreeCoord (l.val + 1)) → Fin (rk l i j) → Fin N)
    (τ : (l : Fin L) → (i j : OctreeCoord (l.val + 1)) → Fin (rk l i j) → Fin N)
    (L_fac R_fac : (l : Fin L) → (i j : OctreeCoord (l.val + 1)) →
      Matrix (Fin (rk l i j)) (Fin (rk l i j)) ℝ)
    (ψ : Fin N → ℝ) (p : Fin N) : ℝ :=
  (∑ i : OctreeCoord L, if p ∈ cluster B L r i then
      (∑ q ∈ cluster B L r i, K p q * ψ q) +
        (∑ j ∈ finsetE i, ∑ q ∈ cluster B L r j, K p q * ψ q) +
        (∑ j ∈ finsetF i, ∑ q ∈ cluster B L r j, K p q * ψ q) else 0) +
  ∑ l : Fin L, ∑ i : OctreeCoord (l.val + 1), if p ∈ cluster B (l.val + 1) r i then
      ∑ j ∈ interactionList i, applyPivotLUMatVec K (σ l i j) (τ l i j) (L_fac l i j)
        (R_fac l i j) (fun q ↦ if q ∈ cluster B (l.val + 1) r j then ψ q else 0) p else 0

/-- Entrywise characterization of `hodlr3dCURMatVec`. -/
theorem hodlr3dCURMatVec_apply {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (B : Cube3D) (L : ℕ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (rk : (l : Fin L) → OctreeCoord (l.val + 1) → OctreeCoord (l.val + 1) → ℕ)
    (σ : (l : Fin L) → (i j : OctreeCoord (l.val + 1)) → Fin (rk l i j) → Fin N)
    (τ : (l : Fin L) → (i j : OctreeCoord (l.val + 1)) → Fin (rk l i j) → Fin N)
    (L_fac R_fac : (l : Fin L) → (i j : OctreeCoord (l.val + 1)) →
      Matrix (Fin (rk l i j)) (Fin (rk l i j)) ℝ)
    (ψ : Fin N → ℝ) (p : Fin N) :
    hodlr3dCURMatVec K B L r rk σ τ L_fac R_fac ψ p =
      (∑ i : OctreeCoord L, if p ∈ cluster B L r i then
          (∑ q ∈ cluster B L r i, K p q * ψ q) +
            (∑ j ∈ finsetE i, ∑ q ∈ cluster B L r j, K p q * ψ q) +
            (∑ j ∈ finsetF i, ∑ q ∈ cluster B L r j, K p q * ψ q) else 0) +
      ∑ l : Fin L, ∑ i : OctreeCoord (l.val + 1), if p ∈ cluster B (l.val + 1) r i then
          ∑ j ∈ interactionList i, applyPivotLUMatVec K (σ l i j) (τ l i j) (L_fac l i j)
            (R_fac l i j) (fun q ↦ if q ∈ cluster B (l.val + 1) r j then ψ q else 0) p
        else 0 := rfl

/-- Definitional expansion of `hodlr3dCURMatVec`. -/
theorem hodlr3dCURMatVec_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (B : Cube3D) (L : ℕ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (rk : (l : Fin L) → OctreeCoord (l.val + 1) → OctreeCoord (l.val + 1) → ℕ)
    (σ : (l : Fin L) → (i j : OctreeCoord (l.val + 1)) → Fin (rk l i j) → Fin N)
    (τ : (l : Fin L) → (i j : OctreeCoord (l.val + 1)) → Fin (rk l i j) → Fin N)
    (L_fac R_fac : (l : Fin L) → (i j : OctreeCoord (l.val + 1)) →
      Matrix (Fin (rk l i j)) (Fin (rk l i j)) ℝ)
    (ψ : Fin N → ℝ) :
    hodlr3dCURMatVec K B L r rk σ τ L_fac R_fac ψ =
      fun p ↦ hodlr3dCURMatVec K B L r rk σ τ L_fac R_fac ψ p := rfl

private lemma hodlr3dMatVec_eq_of_block_eq {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (B : Cube3D)
    (L : ℕ) (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (M₁ M₂ : (l : Fin L) → OctreeCoord (l.val + 1) → OctreeCoord (l.val + 1) →
      Matrix (Fin N) (Fin N) ℝ)
    (hM : ∀ (l : Fin L) (i j : OctreeCoord (l.val + 1)), j ∈ interactionList i →
      ∀ p ∈ cluster B (l.val + 1) r i, ∀ q ∈ cluster B (l.val + 1) r j,
        M₁ l i j p q = M₂ l i j p q)
    (ψ : Fin N → ℝ) : hodlr3dMatVec K B L r M₁ ψ = hodlr3dMatVec K B L r M₂ ψ := by
  ext p; simp only [hodlr3dMatVec_apply]; congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hp
  · exact Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun q hq ↦
      by rw [hM l i j hj p hp q hq]
  · rfl

private lemma hodlr3dMatVec_leaf_sum_eq {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (B : Cube3D)
    (L : ℕ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (ψ : Fin N → ℝ) (p : Fin N) :
    let ip := octreeCell B L (r p)
    let Dp := Finset.univ.filter (fun q : Fin N ↦
      let jq := octreeCell B L (r q); ip = jq ∨ jq ∈ finsetE ip ∨ jq ∈ finsetF ip)
    (∑ i : OctreeCoord L, if p ∈ cluster B L r i then
        (∑ q ∈ cluster B L r i, K p q * ψ q) +
          (∑ j ∈ finsetE i, ∑ q ∈ cluster B L r j, K p q * ψ q) +
          (∑ j ∈ finsetF i, ∑ q ∈ cluster B L r j, K p q * ψ q) else 0) =
      ∑ q ∈ Dp, K p q * ψ q := by
  intro ip Dp
  rw [Finset.sum_eq_single ip (fun i _ hne ↦ by
      simp [show p ∉ cluster B L r i by rw [mem_cluster_iff]; exact hne.symm]) (by simp)]
  simp only [show p ∈ cluster B L r ip by simp [ip], ↓reduceIte]
  rw [← Finset.sum_biUnion (fun _ _ _ _ hne ↦ cluster_disjoint hne),
    ← Finset.sum_biUnion (fun _ _ _ _ hne ↦ cluster_disjoint hne)]
  have hdisjEF : Disjoint ((finsetE ip).biUnion (cluster B L r))
      ((finsetF ip).biUnion (cluster B L r)) := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
    simp only [Finset.mem_biUnion, mem_finsetE, mem_finsetF, mem_cluster_iff] at h1 h2
    rcases h1 with ⟨_, hj₁, rfl⟩; rcases h2 with ⟨_, hj₂, h2e⟩; rw [← h2e, hj₁] at hj₂; cases hj₂
  have hdisjS : Disjoint (cluster B L r ip)
      ((finsetE ip).biUnion (cluster B L r) ∪ (finsetF ip).biUnion (cluster B L r)) :=
    Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      simp only [Finset.mem_union, Finset.mem_biUnion, mem_finsetE, mem_finsetF,
        mem_cluster_iff] at h1 h2
      rcases h2 with ⟨_, hj, hqj⟩ | ⟨_, hj, hqj⟩ <;>
        · rw [h1] at hqj; rw [← hqj, classify_self] at hj; cases hj
  have hun : Dp = cluster B L r ip ∪
      ((finsetE ip).biUnion (cluster B L r) ∪ (finsetF ip).biUnion (cluster B L r)) := by
    ext q; simp only [Dp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, mem_finsetE, mem_finsetF, mem_cluster_iff]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl ⟨_, h, rfl⟩)
      · exact Or.inr (Or.inr ⟨_, h, rfl⟩)
    · rintro (h | ⟨_, h, rfl⟩ | ⟨_, h, rfl⟩)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  rw [hun, Finset.sum_union hdisjS, Finset.sum_union hdisjEF, add_assoc]

private lemma hodlr3dMatVec_level_sum_eq {N : ℕ} (B : Cube3D) (L : ℕ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (hr : ∀ j, r j ∈ B.toSet)
    (M : (l : Fin L) → OctreeCoord (l.val + 1) → OctreeCoord (l.val + 1) →
      Matrix (Fin N) (Fin N) ℝ) (ψ : Fin N → ℝ) (p : Fin N) (l : Fin L) :
    let ip := octreeCell B L (r p)
    let i₀ := ancCoord (l.val + 1) l.isLt ip
    let Fp := Finset.univ.filter (fun q : Fin N ↦
      ancCoord (l.val + 1) l.isLt (octreeCell B L (r q)) ∈ interactionList i₀)
    (∑ i : OctreeCoord (l.val + 1), if p ∈ cluster B (l.val + 1) r i then
        ∑ j ∈ interactionList i, ∑ q ∈ cluster B (l.val + 1) r j, M l i j p q * ψ q else 0) =
      ∑ q ∈ Fp, M l i₀ (octreeCell B (l.val + 1) (r q)) p q * ψ q := by
  intro ip i₀ Fp
  have hi₀ : p ∈ cluster B (l.val + 1) r i₀ := by
    rw [mem_cluster_iff]; exact (ancCoord_octreeCell B l.isLt (hr p)).symm
  rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by
      simp [show p ∉ cluster B (l.val + 1) r i by
        rw [mem_cluster_iff]
        exact fun h ↦ hne (h.symm.trans (ancCoord_octreeCell B l.isLt (hr p)).symm)]) (by simp)]
  simp only [hi₀, ↓reduceIte]
  have hcongr : ∑ j ∈ interactionList i₀, ∑ q ∈ cluster B (l.val + 1) r j, M l i₀ j p q * ψ q =
      ∑ j ∈ interactionList i₀, ∑ q ∈ cluster B (l.val + 1) r j,
        M l i₀ (octreeCell B (l.val + 1) (r q)) p q * ψ q :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q hq ↦ by rw [mem_cluster_iff.mp hq]
  rw [hcongr, ← Finset.sum_biUnion fun _ _ _ _ hne ↦ cluster_disjoint hne]
  have hFp : (interactionList i₀).biUnion (cluster B (l.val + 1) r) = Fp := by
    ext q; simp only [Fp, Finset.mem_biUnion, mem_cluster_iff, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rw [ancCoord_octreeCell B l.isLt (hr q)]
    exact ⟨fun ⟨_, hj, hqj⟩ ↦ hqj ▸ hj, fun hq ↦ ⟨_, hq, rfl⟩⟩
  rw [hFp]

private lemma keep_anc_h3d {L a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) {i j : OctreeCoord L}
    (h : classify (ancCoord b hb i) (ancCoord b hb j) = .self ∨
      classify (ancCoord b hb i) (ancCoord b hb j) = .face ∨
      classify (ancCoord b hb i) (ancCoord b hb j) = .edge) :
    classify (ancCoord a (hab.trans hb) i) (ancCoord a (hab.trans hb) j) = .self ∨
      classify (ancCoord a (hab.trans hb) i) (ancCoord a (hab.trans hb) j) = .face ∨
      classify (ancCoord a (hab.trans hb) i) (ancCoord a (hab.trans hb) j) = .edge := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; exact h
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact h
    · have h' := classify_parent_h3d h
      rw [parentCoord_ancCoord hb i, parentCoord_ancCoord hb j] at h'
      exact ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hb) h'

private lemma hodlr3dMatVec_self_eq_mulVec {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (B : Cube3D)
    (L : ℕ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (hr : ∀ j, r j ∈ B.toSet) (ψ : Fin N → ℝ) :
    hodlr3dMatVec K B L r (fun _ _ _ ↦ K) ψ = K *ᵥ ψ := by
  ext p; rw [hodlr3dMatVec_apply]
  let ip := octreeCell B L (r p)
  let Dp := Finset.univ.filter (fun q : Fin N ↦
    let jq := octreeCell B L (r q); ip = jq ∨ jq ∈ finsetE ip ∨ jq ∈ finsetF ip)
  let Fp : Fin L → Finset (Fin N) := fun l ↦ Finset.univ.filter (fun q : Fin N ↦
    ancCoord (l.val + 1) l.isLt (octreeCell B L (r q)) ∈
      interactionList (ancCoord (l.val + 1) l.isLt ip))
  have hlvl : ∀ l : Fin L, (∑ i : OctreeCoord (l.val + 1), if p ∈ cluster B (l.val + 1) r i then
      ∑ j ∈ interactionList i, ∑ q ∈ cluster B (l.val + 1) r j, K p q * ψ q else 0) =
      ∑ q ∈ Fp l, K p q * ψ q :=
    fun l ↦ hodlr3dMatVec_level_sum_eq B L r hr (fun _ _ _ ↦ K) ψ p l
  change _ + ∑ l : Fin L, _ = (K *ᵥ ψ) p
  rw [hodlr3dMatVec_leaf_sum_eq K B L r ψ p]; simp_rw [hlvl]
  have hpart : Dp ∪ Finset.univ.biUnion Fp = Finset.univ := by
    ext q; simp only [Dp, Fp, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    rcases hodlr3d_block_partition ip (octreeCell B L (r q)) with ⟨h, _⟩ | ⟨⟨l, hl, _⟩, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨l, hl⟩
  have hdisjD : Disjoint Dp (Finset.univ.biUnion Fp) := Finset.disjoint_left.mpr fun q hD hF ↦ by
    simp only [Dp, Fp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      mem_finsetE, mem_finsetF, mem_interactionList_iff] at hD hF
    rcases hF with ⟨l, _, hvw⟩
    have hanc := keep_anc_h3d l.isLt le_rfl (by
      simp only [ancCoord_self, classify_eq_self_iff]; tauto :
        classify (ancCoord L le_rfl ip) (ancCoord L le_rfl (octreeCell B L (r q))) = .self ∨ _)
    rcases hvw with hvw | hvw <;> rcases hanc with hc | hc | hc <;> rw [hc] at hvw <;> cases hvw
  have hdisjF : Set.PairwiseDisjoint (Finset.univ : Finset (Fin L)) Fp := by
    intro l₁ _ l₂ _ hne; change Disjoint (Fp l₁) (Fp l₂); rw [Finset.disjoint_left]; intro q h1 h2
    have hc : ∀ (a b : Fin L), a.val < b.val → q ∈ Fp a → q ∈ Fp b → False := fun a b hab ha hb ↦ by
      simp only [Fp, Finset.mem_filter, Finset.mem_univ, true_and, mem_interactionList_iff] at ha hb
      have hpa := hb.1
      rw [parentCoord_ancCoord b.isLt ip, parentCoord_ancCoord b.isLt (octreeCell B L (r q))] at hpa
      have hanc := keep_anc_h3d (show a.val + 1 ≤ b.val by omega) b.isLt.le
        (by rcases hpa with h | h | h <;> simp [h] :
          classify (ancCoord b.val b.isLt.le ip)
            (ancCoord b.val b.isLt.le (octreeCell B L (r q))) = .self ∨ _)
      rcases ha.2 with hvw | hvw <;> rcases hanc with hc | hc | hc <;> rw [hc] at hvw <;> cases hvw
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · exact hc l₁ l₂ hlt h1 h2
    · exact hc l₂ l₁ hgt h2 h1
  rw [← Finset.sum_biUnion (fun a _ b _ hne ↦ hdisjF (Finset.mem_univ a) (Finset.mem_univ b) hne),
    ← Finset.sum_union hdisjD, hpart]; rfl

/-- Exact recovery of `K *ᵥ ψ`: whenever every level-`(l + 1)` interaction-list block matrix
`M l i j` agrees with `K` on `cluster B (l + 1) r i × cluster B (l + 1) r j`, `hodlr3dMatVec`
computes `K *ᵥ ψ` exactly. -/
theorem hodlr3dMatVec_exact {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (B : Cube3D) (L : ℕ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (hr : ∀ j, r j ∈ B.toSet)
    (M : (l : Fin L) → OctreeCoord (l.val + 1) → OctreeCoord (l.val + 1) →
      Matrix (Fin N) (Fin N) ℝ)
    (hM : ∀ (l : Fin L) (i j : OctreeCoord (l.val + 1)), j ∈ interactionList i →
      ∀ p ∈ cluster B (l.val + 1) r i, ∀ q ∈ cluster B (l.val + 1) r j, M l i j p q = K p q)
    (ψ : Fin N → ℝ) : hodlr3dMatVec K B L r M ψ = K *ᵥ ψ := by
  rw [hodlr3dMatVec_eq_of_block_eq K B L r M (fun _ _ _ ↦ K) hM ψ,
    hodlr3dMatVec_self_eq_mulVec K B L r hr ψ]

/-- Equivalence between `hodlr3dCURMatVec` and `hodlr3dMatVec` instantiated with pseudoinverse CUR
approximants `K.pinvCurApprox (σ l i j) (τ l i j)` when each pivot submatrix admits an LU
factorization `L_fac l i j * R_fac l i j`. -/
theorem hodlr3dCURMatVec_eq_hodlr3dMatVec {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (B : Cube3D)
    (L : ℕ) (r : Fin N → EuclideanSpace ℝ (Fin 3))
    (rk : (l : Fin L) → OctreeCoord (l.val + 1) → OctreeCoord (l.val + 1) → ℕ)
    (σ : (l : Fin L) → (i j : OctreeCoord (l.val + 1)) → Fin (rk l i j) → Fin N)
    (τ : (l : Fin L) → (i j : OctreeCoord (l.val + 1)) → Fin (rk l i j) → Fin N)
    (L_fac R_fac : (l : Fin L) → (i j : OctreeCoord (l.val + 1)) →
      Matrix (Fin (rk l i j)) (Fin (rk l i j)) ℝ)
    (hfac : ∀ (l : Fin L) (i j : OctreeCoord (l.val + 1)), j ∈ interactionList i →
      K.submatrix (σ l i j) (τ l i j) = L_fac l i j * R_fac l i j)
    (hL : ∀ (l : Fin L) (i j : OctreeCoord (l.val + 1)), j ∈ interactionList i →
      (L_fac l i j).IsUnitLowerTriangular)
    (hR : ∀ (l : Fin L) (i j : OctreeCoord (l.val + 1)), j ∈ interactionList i →
      (R_fac l i j).IsUpperTriangular)
    (hdiag : ∀ (l : Fin L) (i j : OctreeCoord (l.val + 1)), j ∈ interactionList i →
      ∀ k, R_fac l i j k k ≠ 0) (ψ : Fin N → ℝ) :
    hodlr3dCURMatVec K B L r rk σ τ L_fac R_fac ψ =
      hodlr3dMatVec K B L r (fun l i j ↦ K.pinvCurApprox (σ l i j) (τ l i j)) ψ := by
  ext p; simp only [hodlr3dCURMatVec_apply, hodlr3dMatVec_apply]; congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [applyPivotLUMatVec_eq_pinvCurApprox K (σ l i j) (τ l i j) (hfac l i j hj)
      (hL l i j hj) (hR l i j hj) (hdiag l i j hj)]
    simp only [Matrix.mulVec, dotProduct, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  · rfl

/-- Exact recovery for `hodlr3dCURMatVec`: if for every interaction-list block `(l, i, j)` the
pivots `(σ l i j, τ l i j)` lie in `cluster i × cluster j`, preserve the rank of the restricted
block matrix `K(cluster i, cluster j)`, and factor as `L_fac l i j * R_fac l i j`, then
`hodlr3dCURMatVec` equals `K *ᵥ ψ` exactly. -/
theorem hodlr3dCURMatVec_exact_of_blockRank {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (B : Cube3D)
    (L : ℕ) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (hr : ∀ j, r j ∈ B.toSet)
    (rk : (l : Fin L) → OctreeCoord (l.val + 1) → OctreeCoord (l.val + 1) → ℕ)
    (σ_sub : ∀ (l : Fin L) (i j : OctreeCoord (l.val + 1)),
      Fin (rk l i j) → {p : Fin N // p ∈ cluster B (l.val + 1) r i})
    (τ_sub : ∀ (l : Fin L) (i j : OctreeCoord (l.val + 1)),
      Fin (rk l i j) → {q : Fin N // q ∈ cluster B (l.val + 1) r j})
    (L_fac R_fac : (l : Fin L) → (i j : OctreeCoord (l.val + 1)) →
      Matrix (Fin (rk l i j)) (Fin (rk l i j)) ℝ)
    (hfac : ∀ (l : Fin L) (i j : OctreeCoord (l.val + 1)), j ∈ interactionList i →
      K.submatrix (fun a ↦ (σ_sub l i j a).1) (fun b ↦ (τ_sub l i j b).1) =
        L_fac l i j * R_fac l i j)
    (hL : ∀ (l : Fin L) (i j : OctreeCoord (l.val + 1)), j ∈ interactionList i →
      (L_fac l i j).IsUnitLowerTriangular)
    (hR : ∀ (l : Fin L) (i j : OctreeCoord (l.val + 1)), j ∈ interactionList i →
      (R_fac l i j).IsUpperTriangular)
    (hdiag : ∀ (l : Fin L) (i j : OctreeCoord (l.val + 1)), j ∈ interactionList i →
      ∀ k, R_fac l i j k k ≠ 0)
    (hrank : ∀ (l : Fin L) (i j : OctreeCoord (l.val + 1)), j ∈ interactionList i →
      let Kblk : Matrix {p : Fin N // p ∈ cluster B (l.val + 1) r i}
          {q : Fin N // q ∈ cluster B (l.val + 1) r j} ℝ := K.submatrix Subtype.val Subtype.val
      (Kblk.submatrix (σ_sub l i j) (τ_sub l i j)).rank = Kblk.rank)
    (ψ : Fin N → ℝ) :
    hodlr3dCURMatVec K B L r rk
        (fun l i j a ↦ (σ_sub l i j a).1) (fun l i j b ↦ (τ_sub l i j b).1)
        L_fac R_fac ψ = K *ᵥ ψ := by
  let σ := fun l i j a ↦ (σ_sub l i j a).1
  let τ := fun l i j b ↦ (τ_sub l i j b).1
  rw [hodlr3dCURMatVec_eq_hodlr3dMatVec K B L r rk σ τ L_fac R_fac hfac hL hR hdiag ψ]
  refine hodlr3dMatVec_exact K B L r hr (fun l i j ↦ K.pinvCurApprox (σ l i j) (τ l i j))
    (fun l i j hj p hp q hq ↦ ?_) ψ
  let Kblk : Matrix {p : Fin N // p ∈ cluster B (l.val + 1) r i}
      {q : Fin N // q ∈ cluster B (l.val + 1) r j} ℝ := K.submatrix Subtype.val Subtype.val
  have hent := congrArg (fun A ↦ A ⟨p, hp⟩ ⟨q, hq⟩)
    (Matrix.pinvCurApprox_eq_self_of_rank_eq Kblk (σ_sub l i j) (τ_sub l i j) (hrank l i j hj))
  simpa only [Matrix.pinvCurApprox_def, Matrix.mul_apply, Matrix.submatrix_apply,
    show K.submatrix (σ l i j) (τ l i j) = Kblk.submatrix (σ_sub l i j) (τ_sub l i j) from rfl,
    Kblk, id_eq] using hent

/-- Rowwise error bound for `hodlr3dMatVec` in terms of blockwise residual errors over `(l, c₁, c₂)`
with `p ∈ cluster B (l + 1) r c₁` and `c₂ ∈ interactionList c₁`. -/
theorem hodlr3dMatVec_approx_error_le {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (B : Cube3D) (L : ℕ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (hr : ∀ j, r j ∈ B.toSet)
    (M : (l : Fin L) → OctreeCoord (l.val + 1) → OctreeCoord (l.val + 1) →
      Matrix (Fin N) (Fin N) ℝ) (ψ : Fin N → ℝ) (p : Fin N) :
    |hodlr3dMatVec K B L r M ψ p - (K *ᵥ ψ) p| ≤
      ∑ l : Fin L, ∑ c₁ : OctreeCoord (l.val + 1), if p ∈ cluster B (l.val + 1) r c₁ then
        ∑ c₂ ∈ interactionList c₁, |∑ q ∈ cluster B (l.val + 1) r c₂, (M l c₁ c₂ p q - K p q) * ψ q|
      else 0 := by
  rw [← congrFun (hodlr3dMatVec_self_eq_mulVec K B L r hr ψ) p, hodlr3dMatVec_apply,
    hodlr3dMatVec_apply, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c₁ _ ↦ ?_)
  split_ifs
  · rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c₂ _ ↦ ?_)
    rw [← Finset.sum_sub_distrib]; simp_rw [← sub_mul]; exact le_rfl
  · simp

private lemma concatCoord_lt {d L : ℕ} (hd : d ≤ L) (c : OctreeCoord d) (s : OctreeCoord (L - d))
    (a : Fin 3) : 2 ^ (L - d) * (c a).val + (s a).val < 2 ^ L := by
  have hc : (c a).val + 1 ≤ 2 ^ d := (c a).isLt
  have hs : (s a).val < 2 ^ (L - d) := (s a).isLt
  have h1 : 2 ^ (L - d) * (c a).val + (s a).val < 2 ^ (L - d) * ((c a).val + 1) := by
    rw [mul_add, mul_one]; exact Nat.add_lt_add_left hs _
  have hpow : 2 ^ (L - d) * 2 ^ d = 2 ^ L := by rw [← pow_add, Nat.sub_add_cancel hd]
  have h2 := Nat.mul_le_mul_left (2 ^ (L - d)) hc; omega

private lemma subcube_subcube_eq (B : Cube3D) {d L : ℕ} (hd : d ≤ L) (c : OctreeCoord d)
    (s : OctreeCoord (L - d)) :
    (B.subcube d c).subcube (L - d) s =
      B.subcube L (fun a ↦ ⟨2 ^ (L - d) * (c a).val + (s a).val, concatCoord_lt hd c s a⟩) := by
  have hpow_r : (2 : ℝ) ^ d * (2 : ℝ) ^ (L - d) = (2 : ℝ) ^ L := by
    rw [← pow_add, Nat.add_sub_cancel' hd]
  ext a
  · simp only [Cube3D.subcube_origin_apply, Cube3D.subcube_side]
    have h1 : B.side / 2 ^ d / 2 ^ (L - d) = B.side / 2 ^ L := by rw [div_div, hpow_r]
    have h2 : B.side / 2 ^ d = (2 : ℝ) ^ (L - d) * (B.side / 2 ^ L) := by
      have : (2 : ℝ) ^ d ≠ 0 := by positivity
      have : (2 : ℝ) ^ L ≠ 0 := by positivity
      rw [← hpow_r]; field_simp
    rw [h1, h2]; push_cast; ring
  · simp only [Cube3D.subcube_side, div_div, hpow_r]

private lemma isQuasiUniform_cluster {N L C₀ d : ℕ} {B : Cube3D}
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr : IsQuasiUniformInCube B L C₀ r)
    (hd : d ≤ L) (c : OctreeCoord d) {n : ℕ} (e : Fin n ≃ {j : Fin N // j ∈ cluster B d r c}) :
    IsQuasiUniformInCube (B.subcube d c) (L - d) C₀ (fun k ↦ r (e k).1) := by
  classical
  refine ⟨fun k ↦ ?_, fun s ↦ ?_⟩
  · have hmem := (e k).2; rw [mem_cluster_iff] at hmem
    simpa only [hmem] using mem_subcube_octreeCell (hr.1 (e k).1) d
  · let c_full : OctreeCoord L :=
      fun a ↦ ⟨2 ^ (L - d) * (c a).val + (s a).val, concatCoord_lt hd c s a⟩
    rw [subcube_subcube_eq B hd c s, Nat.card_eq_fintype_card]
    have hcard := hr.2 c_full; rw [Nat.card_eq_fintype_card] at hcard
    exact (Fintype.card_le_of_injective
      (fun k ↦ (⟨(e k.1).1, k.2⟩ : {j : Fin N // r j ∈ (B.subcube L c_full).toSet}))
      fun a b h ↦ Subtype.ext (e.injective (Subtype.ext
        (congrArg (Subtype.val :
          {j : Fin N // r j ∈ (B.subcube L c_full).toSet} → Fin N) h)))).trans hcard

private lemma exists_block_approx_of_interactionList {N L C₀ : ℕ} (B : Cube3D)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : Fin N → ℝ)
    (hr : IsQuasiUniformInCube B L C₀ r) {ε : ℝ} (hε : 0 < ε)
    (l : Fin L) (c₁ c₂ : OctreeCoord (l.val + 1)) (hc : c₂ ∈ interactionList c₁) :
    ∃ Mblk : Matrix (Fin N) (Fin N) ℝ,
      Mblk.rank ≤ tauBound (classify c₁ c₂) (L - (l.val + 1)) C₀
        (∑ j ∈ cluster B (l.val + 1) r c₂, |q j|) ((B.subcube (l.val + 1) c₂).side)
        (ε / (133 * (L : ℝ) + 1)) ∧
      ∀ p ∈ cluster B (l.val + 1) r c₁,
        |∑ j ∈ cluster B (l.val + 1) r c₂,
          (Mblk p j - kernelMatrix (fun t ↦ t⁻¹) r p j) * q j| < ε / (133 * (L : ℝ) + 1) := by
  classical
  let d := l.val + 1; let S₁ := cluster B d r c₁; let S₂ := cluster B d r c₂
  let e₁ : Fin (Fintype.card {p : Fin N // p ∈ S₁}) ≃ {p : Fin N // p ∈ S₁} :=
    (Fintype.equivFin _).symm
  let e₂ : Fin (Fintype.card {j : Fin N // j ∈ S₂}) ≃ {j : Fin N // j ∈ S₂} :=
    (Fintype.equivFin _).symm
  let w : Fin _ → EuclideanSpace ℝ (Fin 3) := fun a ↦ r (e₁ a).1
  let z : Fin _ → EuclideanSpace ℝ (Fin 3) := fun b ↦ r (e₂ b).1
  let q_sub : Fin _ → ℝ := fun b ↦ q (e₂ b).1
  have hz := isQuasiUniform_cluster hr l.isLt c₂ e₂
  have hw : ∀ a, w a ∈ (B.subcube d c₁).toSet := fun a ↦ by
    have ha := (e₁ a).2; rw [mem_cluster_iff] at ha
    simpa only [w, ha] using mem_subcube_octreeCell (hr.1 (e₁ a).1) d
  have hne : c₂ ≠ c₁ := fun h ↦ by
    rw [h, mem_interactionList_iff] at hc; rcases hc.2 with h1 | h1 <;> rw [classify_self] at h1 <;>
      cases h1
  have hε' : 0 < ε / (133 * (L : ℝ) + 1) := div_pos hε (by positivity)
  obtain ⟨Atilde, hrank, herr⟩ := tm_ranks3D (q := q_sub) B c₂ c₁ hne hz hw hε'
  let Mblk : Matrix (Fin N) (Fin N) ℝ :=
    (Matrix.of fun p a ↦ if p = (e₁ a).1 then (1 : ℝ) else 0) * Atilde *
      (Matrix.of fun b j ↦ if (e₂ b).1 = j then (1 : ℝ) else 0)
  have hM_apply : ∀ (p : Fin N) (hp : p ∈ S₁) (b : Fin _),
      Mblk p (e₂ b).1 = Atilde (e₁.symm ⟨p, hp⟩) b := fun p hp b ↦ by
    simp only [Mblk, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by
        simp [show (e₂ b').1 ≠ (e₂ b).1 from fun h ↦ hb' (e₂.injective (Subtype.ext h))]) (by simp)]
    simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (e₁.symm ⟨p, hp⟩) (fun a _ ha ↦ by
        simp [show p ≠ (e₁ a).1 from fun h ↦ ha (e₁.symm_apply_eq.mpr (Subtype.ext h)).symm])
      (by simp)]
    simp
  have hQ_eq : ∑ b, |q_sub b| = ∑ j ∈ S₂, |q j| := by
    rw [← Finset.sum_coe_sort S₂]
    exact Fintype.sum_equiv e₂ (fun b ↦ |q_sub b|) (fun x ↦ |q x.1|) (fun _ ↦ rfl)
  rw [classify_symm, hQ_eq] at hrank
  refine ⟨Mblk, ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans hrank,
    fun p hp ↦ ?_⟩
  have herr_p := herr (e₁.symm ⟨p, hp⟩)
  have hsum_K : laplacePotential q_sub z (w (e₁.symm ⟨p, hp⟩)) =
      ∑ j ∈ S₂, kernelMatrix (fun t ↦ t⁻¹) r p j * q j := by
    rw [show w (e₁.symm ⟨p, hp⟩) = r p by simp [w], laplacePotential_def, ← Finset.sum_coe_sort S₂]
    refine Fintype.sum_equiv e₂ _ _ fun b ↦ ?_
    have hne_pj : p ≠ (e₂ b).1 := fun h ↦
      Finset.disjoint_left.mp (cluster_disjoint hne.symm) hp (h ▸ (e₂ b).2)
    simp only [q_sub, z, kernelMatrix_apply, hne_pj, ↓reduceIte, mul_comm]
  have hsum_M : (Atilde *ᵥ q_sub) (e₁.symm ⟨p, hp⟩) = ∑ j ∈ S₂, Mblk p j * q j := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_coe_sort S₂]
    exact Fintype.sum_equiv e₂ _ _ fun b ↦ by rw [hM_apply p hp b]
  rw [hsum_K, hsum_M] at herr_p
  have hsub : ∑ j ∈ S₂, (Mblk p j - kernelMatrix (fun t ↦ t⁻¹) r p j) * q j =
      -((∑ j ∈ S₂, kernelMatrix (fun t ↦ t⁻¹) r p j * q j) - ∑ j ∈ S₂, Mblk p j * q j) := by
    rw [neg_sub, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  change |∑ j ∈ S₂, (Mblk p j - kernelMatrix (fun t ↦ t⁻¹) r p j) * q j| < _
  rw [hsub, abs_neg]; exact herr_p

private lemma hodlr3dMatVec_approx_error_lt_of_block {N L : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (B : Cube3D) (r : Fin N → EuclideanSpace ℝ (Fin 3)) (hr : ∀ j, r j ∈ B.toSet)
    (M : (l : Fin L) → OctreeCoord (l.val + 1) → OctreeCoord (l.val + 1) →
      Matrix (Fin N) (Fin N) ℝ) (q : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hblk : ∀ (l : Fin L) (c₁ c₂ : OctreeCoord (l.val + 1)), c₂ ∈ interactionList c₁ →
      ∀ p ∈ cluster B (l.val + 1) r c₁,
        |∑ j ∈ cluster B (l.val + 1) r c₂, (M l c₁ c₂ p j - K p j) * q j| <
          ε / (133 * (L : ℝ) + 1)) (p : Fin N) :
    |hodlr3dMatVec K B L r M q p - (K *ᵥ q) p| < ε := by
  have herr := hodlr3dMatVec_approx_error_le K B L r hr M q p
  have hden_pos : (0 : ℝ) < 133 * (L : ℝ) + 1 := by positivity
  have hlvl_le : ∀ l : Fin L, (∑ c₁ : OctreeCoord (l.val + 1),
      if p ∈ cluster B (l.val + 1) r c₁ then ∑ c₂ ∈ interactionList c₁,
        |∑ j ∈ cluster B (l.val + 1) r c₂, (M l c₁ c₂ p j - K p j) * q j| else 0) ≤
      133 * (ε / (133 * (L : ℝ) + 1)) := fun l ↦ by
    let c₀ := octreeCell B (l.val + 1) (r p)
    have hpc₀ : p ∈ cluster B (l.val + 1) r c₀ := by simp [c₀]
    rw [Finset.sum_eq_single c₀ (fun c₁ _ hne ↦ by
        simp [show p ∉ cluster B (l.val + 1) r c₁ by rw [mem_cluster_iff]; exact hne.symm])
      (by simp)]
    simp only [hpc₀, ↓reduceIte]
    calc _ ≤ ∑ _c₂ ∈ interactionList c₀, (ε / (133 * (L : ℝ) + 1)) :=
          Finset.sum_le_sum fun c₂ hc₂ ↦ (hblk l c₀ c₂ hc₂ p hpc₀).le
      _ = ((interactionList c₀).card : ℝ) * (ε / (133 * (L : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 133 * (ε / (133 * (L : ℝ) + 1)) := by gcongr; exact_mod_cast card_interactionList_le c₀
  calc _ ≤ ∑ _l : Fin L, (133 * (ε / (133 * (L : ℝ) + 1))) :=
        herr.trans (Finset.sum_le_sum fun l _ ↦ hlvl_le l)
    _ = (133 * (L : ℝ)) * (ε / (133 * (L : ℝ) + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ < (133 * (L : ℝ) + 1) * (ε / (133 * (L : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hε hden_pos)
    _ = ε := mul_div_cancel₀ ε hden_pos.ne'

/-- 3D Laplace HODLR3D approximation theorem: given a `C₀`-quasi-uniform charge distribution `r`
in `B` at depth `L`, charges `q`, and tolerance `ε > 0`, constructs compressed level-`1..L`
interaction-list block matrices `M l c₁ c₂` via `tm_ranks3D` satisfying the `tauBound` rank
bounds and achieving global `< ε` matrix-vector potential error under `hodlr3dMatVec`. -/
theorem laplace_hodlr3d_approx {N L C₀ : ℕ} (B : Cube3D)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (q : Fin N → ℝ)
    (hr : IsQuasiUniformInCube B L C₀ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : (l : Fin L) → OctreeCoord (l.val + 1) → OctreeCoord (l.val + 1) →
      Matrix (Fin N) (Fin N) ℝ,
      (∀ (l : Fin L) (c₁ c₂ : OctreeCoord (l.val + 1)), c₂ ∈ interactionList c₁ →
        (M l c₁ c₂).rank ≤ tauBound (classify c₁ c₂) (L - (l.val + 1)) C₀
          (∑ j ∈ cluster B (l.val + 1) r c₂, |q j|) ((B.subcube (l.val + 1) c₂).side)
          (ε / (133 * (L : ℝ) + 1))) ∧
      ∀ p : Fin N, |hodlr3dMatVec (kernelMatrix (fun t ↦ t⁻¹) r) B L r M q p -
        (kernelMatrix (fun t ↦ t⁻¹) r *ᵥ q) p| < ε := by
  classical
  let pick : ∀ (l : Fin L) (c₁ c₂ : OctreeCoord (l.val + 1)), Matrix (Fin N) (Fin N) ℝ :=
    fun l c₁ c₂ ↦ if hc : c₂ ∈ interactionList c₁ then
      (exists_block_approx_of_interactionList B r q hr hε l c₁ c₂ hc).choose else 0
  refine ⟨pick, fun l c₁ c₂ hc ↦ ?_, hodlr3dMatVec_approx_error_lt_of_block _ B r hr.1 pick q hε
    fun l c₁ c₂ hc p hp ↦ ?_⟩
  · simp only [pick, hc, ↓reduceDIte]
    exact (exists_block_approx_of_interactionList B r q hr hε l c₁ c₂ hc).choose_spec.1
  · simp only [pick, hc, ↓reduceDIte]
    exact (exists_block_approx_of_interactionList B r q hr hε l c₁ c₂ hc).choose_spec.2 p hp

private lemma max_zero_log_le_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    max 0 (Real.log x) ≤ max 0 (Real.log y) := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  · exact max_le_max le_rfl (Real.log_le_log hxpos hxy)

/-- Asymptotic $\mathcal{O}(\log^3 N)$ compressed-rank scaling for 3D Laplace HODLR3D on
quasi-uniform particle families of depth `L` (`N L ≤ C₀ * 8 ^ L`). -/
theorem hodlr3d_laplace_quasiUniform_scaling {N : ℕ → ℕ} (B : Cube3D) (C₀ : ℕ)
    {Q ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε)
    (r : ∀ L, Fin (N L) → EuclideanSpace ℝ (Fin 3)) (q : ∀ L, Fin (N L) → ℝ)
    (hr : ∀ L, IsQuasiUniformInCube B L C₀ (r L)) (hq : ∀ L, ∑ j : Fin (N L), |q L j| ≤ Q) :
    (∀ L, N L ≤ C₀ * 8 ^ L) ∧
      ((fun L : ℕ ↦ (tauBound .vertex L C₀ Q B.side ε : ℝ)) =O[Filter.atTop]
        (fun L : ℕ ↦ (Real.log ((8 : ℝ) ^ L)) ^ 3)) ∧
      ∃ (M : ∀ L, (l : Fin L) → OctreeCoord (l.val + 1) → OctreeCoord (l.val + 1) →
          Matrix (Fin (N L)) (Fin (N L)) ℝ) (pMax : ℕ → ℕ),
        (∀ L (l : Fin L) (c₁ c₂ : OctreeCoord (l.val + 1)), c₂ ∈ interactionList c₁ →
          (M L l c₁ c₂).rank ≤ pMax L) ∧
        (∀ L (i : Fin (N L)),
          |hodlr3dMatVec (kernelMatrix (fun t ↦ t⁻¹) (r L)) B L (r L) (M L) (q L) i -
            (kernelMatrix (fun t ↦ t⁻¹) (r L) *ᵥ q L) i| < ε) ∧
        ((fun L : ℕ ↦ (pMax L : ℝ)) =O[Filter.atTop]
          (fun L : ℕ ↦ (Real.log ((8 : ℝ) ^ L)) ^ 3)) := by
  classical
  have hB : 0 < B.side := B.side_pos
  refine ⟨fun L ↦ card_le_of_isQuasiUniformInCube (hr L),
    tauBound_vertex_isBigO_log_cube C₀ hQ hB hε, ?_⟩
  obtain ⟨K₁, hK₁, hws⟩ := tauBound_wellSeparated_le
  obtain ⟨K₂, hK₂, hvtx⟩ := tauBound_vertex_le
  let K := max K₁ K₂; have hK_pos : 0 < K := lt_of_lt_of_le hK₁ (le_max_left _ _)
  let Clog : ℝ := 1 + Real.log 4 + 133 + max 0 (Real.log (Q / (B.side * ε)))
  have hClog_ge1 : 1 ≤ Clog := by
    have := le_max_left (0 : ℝ) (Real.log (Q / (B.side * ε)))
    have := (Real.log_pos (by norm_num : (1 : ℝ) < 4)).le; dsimp [Clog]; linarith
  let M := fun L ↦ (laplace_hodlr3d_approx B (r L) (q L) (hr L) hε).choose
  let pMax := fun L : ℕ ↦ Nat.ceil (((C₀ : ℝ) + K) * Clog ^ 2 * (L : ℝ) ^ 3)
  refine ⟨M, pMax, fun L l c₁ c₂ hc ↦ ?_, fun L i ↦
    (laplace_hodlr3d_approx B (r L) (q L) (hr L) hε).choose_spec.2 i, ?_⟩
  · have hM_spec := (laplace_hodlr3d_approx B (r L) (q L) (hr L) hε).choose_spec.1 l c₁ c₂ hc
    have hLr_ge1 : (1 : ℝ) ≤ L := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ by have := l.isLt; omega)
    let d' := L - (l.val + 1); let Qblk := ∑ j ∈ cluster B (l.val + 1) (r L) c₂, |q L j|
    let side_blk := (B.subcube (l.val + 1) c₂).side; let ε_blk := ε / (133 * (L : ℝ) + 1)
    have hQblk_nn : 0 ≤ Qblk := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hQblk_le : Qblk ≤ Q := (Finset.sum_le_univ_sum_of_nonneg fun j ↦ abs_nonneg _).trans (hq L)
    have hside_pos : 0 < side_blk := (B.subcube (l.val + 1) c₂).side_pos
    have hε_pos : 0 < ε_blk := div_pos hε (by positivity)
    have hside_ge : B.side / (2 : ℝ) ^ L ≤ side_blk := div_le_div_of_nonneg_left hB.le
      (by positivity) (by exact_mod_cast Nat.pow_le_pow_right (by decide) l.isLt)
    have harg_le : (2 : ℝ) ^ d' * Qblk / (side_blk * ε_blk) ≤
        (4 : ℝ) ^ L * (133 * (L : ℝ) + 1) * Q / (B.side * ε) := by
      have h2d : (2 : ℝ) ^ d' ≤ (2 : ℝ) ^ L :=
        by exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.sub_le L _)
      have h4 : (2 : ℝ) ^ L * (2 : ℝ) ^ L = (4 : ℝ) ^ L := by rw [← mul_pow]; norm_num
      rw [div_le_div_iff₀ (mul_pos hside_pos hε_pos) (mul_pos hB hε)]
      calc (2 : ℝ) ^ d' * Qblk * (B.side * ε) ≤ (2 : ℝ) ^ L * Q * (B.side * ε) := by gcongr
        _ = ((2 : ℝ) ^ L * (2 : ℝ) ^ L) * (133 * (L : ℝ) + 1) * Q *
              ((B.side / (2 : ℝ) ^ L) * ε_blk) := by dsimp [ε_blk]; field_simp
        _ ≤ (4 : ℝ) ^ L * (133 * (L : ℝ) + 1) * Q * (side_blk * ε_blk) := by rw [h4]; gcongr
    have harg_ws_le : Qblk / (side_blk * ε_blk) ≤
        (4 : ℝ) ^ L * (133 * (L : ℝ) + 1) * Q / (B.side * ε) :=
      (div_le_div_of_nonneg_right (le_mul_of_one_le_left hQblk_nn
        (by exact_mod_cast Nat.one_le_pow d' 2 (by decide))) (by positivity)).trans harg_le
    have hlog_bound :
        1 + max 0 (Real.log ((4 : ℝ) ^ L * (133 * (L : ℝ) + 1) * Q / (B.side * ε))) ≤
          Clog * (L : ℝ) := by
      have hrew : (4 : ℝ) ^ L * (133 * (L : ℝ) + 1) * Q / (B.side * ε) =
          (4 : ℝ) ^ L * (133 * (L : ℝ) + 1) * (Q / (B.side * ε)) := by ring
      rw [hrew, Real.log_mul (by positivity) (div_pos hQ (mul_pos hB hε)).ne',
        Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have hlog_lin := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 133 * (L : ℝ) + 1 by positivity)
      have hmq := le_mul_of_one_le_right (le_max_left (0 : ℝ) (Real.log (Q / (B.side * ε)))) hLr_ge1
      have hm1 : max 0 (↑L * Real.log 4 + Real.log (133 * ↑L + 1) + Real.log (Q / (B.side * ε))) ≤
          (Real.log 4 + 133 + max 0 (Real.log (Q / (B.side * ε)))) * (L : ℝ) :=
        max_le (by positivity) (by linarith [le_max_right (0 : ℝ) (Real.log (Q / (B.side * ε)))])
      dsimp [Clog]; linarith
    have htau_le : (tauBound (classify c₁ c₂) d' C₀ Qblk side_blk ε_blk : ℝ) ≤
        ((C₀ : ℝ) + K) * Clog ^ 2 * (L : ℝ) ^ 3 := by
      rcases (mem_interactionList_iff.mp hc).2 with hv | hw
      · rw [hv]; rcases Nat.eq_zero_or_pos d' with hd0 | hdpos
        · rw [hd0, tauBound_vertex]; simp only [zero_mul, add_zero]
          have h1 : (1 : ℝ) ≤ Clog ^ 2 * (L : ℝ) ^ 3 :=
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ hClog_ge1) (one_le_pow₀ hLr_ge1)
          calc (C₀ : ℝ) ≤ (C₀ : ℝ) + K := le_add_of_nonneg_right hK_pos.le
            _ ≤ ((C₀ : ℝ) + K) * (Clog ^ 2 * (L : ℝ) ^ 3) :=
                le_mul_of_one_le_right (by positivity) h1
            _ = ((C₀ : ℝ) + K) * Clog ^ 2 * (L : ℝ) ^ 3 := by ring
        · have hbd := hvtx hdpos C₀ hQblk_nn hside_pos hε_pos
          have hlogm := max_zero_log_le_of_nonneg (by positivity) harg_le
          have hsq : (1 + max 0 (Real.log ((2 : ℝ) ^ d' * Qblk / (side_blk * ε_blk)))) ^ 2 ≤
              (Clog * (L : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity)
              (show 1 + max 0 (Real.log ((2 : ℝ) ^ d' * Qblk / (side_blk * ε_blk))) ≤
                Clog * (L : ℝ) by linarith) 2
          have hCK : (C₀ : ℝ) + K₂ ≤ (C₀ : ℝ) + K := by have h := le_max_right K₁ K₂; linarith
          have hd_le : (d' : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L (l.val + 1)
          exact hbd.trans ((mul_le_mul (mul_le_mul hCK hd_le (by positivity) (by positivity)) hsq
            (by positivity) (by positivity)).trans_eq (by ring))
      · rw [hw]; have hbd := hws d' C₀ hQblk_nn hside_pos hε_pos
        have hlogm := max_zero_log_le_of_nonneg (by positivity) harg_ws_le
        have hsq : (1 + max 0 (Real.log (Qblk / (side_blk * ε_blk)))) ^ 2 ≤
            (Clog * (L : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            (show 1 + max 0 (Real.log (Qblk / (side_blk * ε_blk))) ≤ Clog * (L : ℝ) by linarith) 2
        have hK1_le : K₁ ≤ ((C₀ : ℝ) + K) * (L : ℝ) := by
          have h := le_max_left K₁ K₂; have hC0 : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg C₀
          exact (show K₁ ≤ (C₀ : ℝ) + K by linarith).trans
            (le_mul_of_one_le_right (by positivity) hLr_ge1)
        exact hbd.trans ((mul_le_mul hK1_le hsq (by positivity) (by positivity)).trans_eq (by ring))
    exact_mod_cast (show ((M L l c₁ c₂).rank : ℝ) ≤ (pMax L : ℝ) from
      (Nat.cast_le.mpr hM_spec).trans (htau_le.trans (Nat.le_ceil _)))
  · have hlog8_pos : 0 < Real.log 8 := Real.log_pos (by norm_num)
    refine Asymptotics.isBigO_iff.mpr ⟨(((C₀ : ℝ) + K) * Clog ^ 2 + 1) / (Real.log 8) ^ 3,
      Filter.eventually_atTop.mpr ⟨1, fun L hL ↦ ?_⟩⟩
    have hceil := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ((C₀ : ℝ) + K) * Clog ^ 2 * (L : ℝ) ^ 3
      by positivity)).le
    have hL3 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hL)
    have hpoly : (pMax L : ℝ) ≤ (((C₀ : ℝ) + K) * Clog ^ 2 + 1) * (L : ℝ) ^ 3 := by nlinarith
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.log_pow, mul_pow,
      Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, mul_div_assoc,
      mul_div_cancel_right₀ ((L : ℝ) ^ 3) (pow_ne_zero 3 hlog8_pos.ne')]
    exact hpoly

end HODLR3DAlgorithm

end Papers.arxiv_2307_16303
