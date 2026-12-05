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

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.NumericalAnalysis.LinearAlgebra.InPlaceLU
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2307_16303.MultipoleRank

import Papers.arxiv_2307_16303.PairCounts

/-!
# Octree Particle Clusters, Uniform `133` Interaction-List Bound, and Pivot CUR Solves

Formalizes particle clusters and leaf-depth selection (`\label{alg:initialization}`,
`\label{table:Notations}`), the uniform upper bound `133` on the HODLR3D interaction list and its
interior sharpness, the uniform upper bound `19` on kept leaf neighbors, and triangular
forward/backward substitution for CUR pivot LU factorization (`\eqref{eq:prank}`, `\eqref{eq:LR}`)
and packed in-place transpose-LU application.

## Main declarations

- `cluster`, `cluster_zero`, `cluster_disjoint`, `cluster_partition`, `cluster_sum_card`,
  `cluster_parent_partition`, `exists_cluster_card_le_one_of_injective`, `minLeafDepth`,
  `minLeafDepth_spec`, `minLeafDepthStrict`: octree particle clusters and leaf depth selection.
- `card_interactionList_eq_of_interior`, `card_interactionList_le`,
  `card_interactionList_eq_133_witness`, `card_insert_finsetE_union_finsetF_le`: sharp uniform
  bounds `133` on `interactionList` and `19` on kept leaf neighbors.
- `forwardSubst`, `backwardSubst`, `forwardSubst_eq_inv_mulVec`, `backwardSubst_eq_inv_mulVec`,
  `applyPivotLUMatVec`, `applyPivotLUMatVec_eq_pinvCurApprox`, `applyPivotInPlace_eq_inv_mulVec`,
  `applyCurInPlace_eq_pinvCurApprox`: pivot CUR and triangular/in-place solves.

## Source correspondence

- `mainArticle.tex`: `\label{sec:OctTree}` (line 212),
  `\label{table:Notations}` (lines 712–733), `\eqref{eq:prank}`, `\eqref{eq:LR}`,
  `\label{alg:initialization}` (lines 807–844).

## Formalization notes

See `ComplexityAndErrata.lean` and `README.md#formalization-notes` for Section 4 Algorithm 1
counterexamples (`minLeafDepthStrict` at `Nmax = 1` and transposed LU target `K(τ, σ)`).
-/

@[expose] public section

namespace Papers.arxiv_2307_16303

open scoped Matrix

/-! ### 1. Particle Clusters and Leaf Depth -/

section ClustersAndDepth

/-- The set of particle indices in `Fin N` lying in the level-`l` octree cell `i`. -/
noncomputable def cluster {N : ℕ} (B : Cube3D) (l : ℕ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : OctreeCoord l) : Finset (Fin N) :=
  Finset.univ.filter (fun j ↦ octreeCell B l (r j) = i)

/-- Definitional expansion of `cluster`. -/
theorem cluster_def {N : ℕ} (B : Cube3D) (l : ℕ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : OctreeCoord l) :
    cluster B l r i = Finset.univ.filter (fun j ↦ octreeCell B l (r j) = i) := rfl

/-- Membership characterization for `cluster`. -/
@[simp, grind =]
theorem mem_cluster_iff {N : ℕ} {B : Cube3D} {l : ℕ}
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} {i : OctreeCoord l} {j : Fin N} :
    j ∈ cluster B l r i ↔ octreeCell B l (r j) = i := by simp [cluster_def]

/-- At level `0`, the root cluster contains every particle index. -/
@[simp]
theorem cluster_zero {N : ℕ} (B : Cube3D)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (i : OctreeCoord 0) :
    cluster B 0 r i = Finset.univ := by
  ext j; simp only [mem_cluster_iff, Finset.mem_univ, iff_true]; exact octreeCoord_zero_eq _ _

/-- Clusters corresponding to distinct level-`l` octree coordinates are disjoint. -/
theorem cluster_disjoint {N : ℕ} {B : Cube3D} {l : ℕ}
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} {i₁ i₂ : OctreeCoord l} (hne : i₁ ≠ i₂) :
    Disjoint (cluster B l r i₁) (cluster B l r i₂) := by
  rw [Finset.disjoint_left]; intro j h1 h2; rw [mem_cluster_iff] at h1 h2
  exact hne (h1.symm.trans h2)

/-- Pairwise disjointness of level-`l` clusters. -/
theorem cluster_pairwiseDisjoint {N : ℕ} (B : Cube3D) (l : ℕ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Set.PairwiseDisjoint (Finset.univ : Finset (OctreeCoord l)) (cluster B l r) :=
  fun _ _ _ _ hne ↦ cluster_disjoint hne

/-- The union of all level-`l` clusters covers `Finset.univ`. -/
theorem cluster_biUnion_eq_univ {N : ℕ} (B : Cube3D) (l : ℕ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Finset.univ.biUnion (cluster B l r) = Finset.univ := by
  ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_cluster_iff, iff_true]
  exact ⟨octreeCell B l (r j), rfl⟩

/-- `Finset.univ` is the disjoint union of all level-`l` clusters. -/
theorem cluster_partition {N : ℕ} (B : Cube3D) (l : ℕ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Set.PairwiseDisjoint (Finset.univ : Finset (OctreeCoord l)) (cluster B l r) ∧
      Finset.univ.biUnion (cluster B l r) = Finset.univ :=
  ⟨cluster_pairwiseDisjoint B l r, cluster_biUnion_eq_univ B l r⟩

/-- The cardinalities of all level-`l` clusters sum to `N`. -/
theorem cluster_sum_card {N : ℕ} (B : Cube3D) (l : ℕ)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ∑ i : OctreeCoord l, (cluster B l r i).card = N := by
  have h := congrArg Finset.card (cluster_biUnion_eq_univ B l r)
  rwa [Finset.card_biUnion (fun _ _ _ _ hne ↦ cluster_disjoint hne),
    Finset.card_univ, Fintype.card_fin] at h

/-- For particles inside `B.toSet`, every level-`l` cluster is the disjoint union of its eight
level-`(l + 1)` child clusters. -/
theorem cluster_parent_partition {N : ℕ} {B : Cube3D} (l : ℕ)
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr : ∀ j, r j ∈ B.toSet)
    (i : OctreeCoord l) :
    Set.PairwiseDisjoint (childCoords i : Set (OctreeCoord (l + 1)))
        (cluster B (l + 1) r) ∧
      (childCoords i).biUnion (cluster B (l + 1) r) = cluster B l r i := by
  refine ⟨fun _ _ _ _ hne ↦ cluster_disjoint hne, ?_⟩
  ext j; simp only [Finset.mem_biUnion, mem_childCoords, mem_cluster_iff]
  constructor
  · rintro ⟨c, hc, hjc⟩; rw [← hc, ← hjc]; exact (parentCoord_octreeCell B l (hr j)).symm
  · intro hj
    refine ⟨octreeCell B (l + 1) (r j), ?_, rfl⟩
    rw [parentCoord_octreeCell B l (hr j), hj]

/-- For any injective configuration of `N` particles in `B.toSet`, there exists a depth `L` at
which every octree cluster contains at most `1` particle. -/
theorem exists_cluster_card_le_one_of_injective {N : ℕ} {B : Cube3D}
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} (hr : ∀ j, r j ∈ B.toSet)
    (hinj : Function.Injective r) :
    ∃ L : ℕ, ∀ i : OctreeCoord L, (cluster B L r i).card ≤ 1 := by
  let S : Finset (Fin N × Fin N) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  by_cases hS : S.Nonempty
  · let dmin : ℝ := S.inf' hS (fun p ↦ dist (r p.1) (r p.2))
    have hdmin_pos : 0 < dmin := (Finset.lt_inf'_iff _).mpr fun p hp ↦
      dist_pos.mpr fun heq ↦ (Finset.mem_filter.mp hp).2 (hinj heq)
    have hdmin_le : ∀ j k : Fin N, j ≠ k → dmin ≤ dist (r j) (r k) := fun j k hjk ↦
      Finset.inf'_le (fun p : Fin N × Fin N ↦ dist (r p.1) (r p.2))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, k), hjk⟩)
    obtain ⟨L, hL⟩ := exists_nat_gt (B.side * Real.sqrt 3 / dmin)
    have hpow_gt : B.side * Real.sqrt 3 / dmin < (2 : ℝ) ^ L :=
      hL.trans (by exact_mod_cast Nat.lt_two_pow_self)
    have hdiam_lt : (B.side / 2 ^ L) * Real.sqrt 3 < dmin := by
      have h2L : (0 : ℝ) < 2 ^ L := by positivity
      rw [div_lt_iff₀ hdmin_pos] at hpow_gt; rw [div_mul_eq_mul_div, div_lt_iff₀ h2L]; linarith
    refine ⟨L, fun i ↦ Finset.card_le_one.mpr fun a ha b hb ↦ ?_⟩
    rw [mem_cluster_iff] at ha hb
    have ha' : r a ∈ (B.subcube L i).toSet := by
      simpa only [ha] using mem_subcube_octreeCell (hr a) L
    have hb' : r b ∈ (B.subcube L i).toSet := by
      simpa only [hb] using mem_subcube_octreeCell (hr b) L
    have hdist := (B.subcube L i).dist_le_side_mul_sqrt_three ha' hb'
    rw [Cube3D.subcube_side] at hdist
    by_contra hne; have := hdmin_le a b hne; linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨0, fun _ ↦ Finset.card_le_one.mpr fun a _ b _ ↦ ?_⟩
    by_contra hne; have : (a, b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [hS] at this; simp at this

/-- Minimum balanced-octree depth `L` at which every cluster contains at most `Nmax` particles
(the repaired leaf-stopping criterion `|C_i^{(l)}| ≤ N_max`). -/
noncomputable def minLeafDepth {N : ℕ} (B : Cube3D)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (Nmax : ℕ) : ℕ :=
  sInf {l : ℕ | ∀ i : OctreeCoord l, (cluster B l r i).card ≤ Nmax}

/-- Definitional expansion of `minLeafDepth`. -/
theorem minLeafDepth_def {N : ℕ} (B : Cube3D)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (Nmax : ℕ) :
    minLeafDepth B r Nmax =
      sInf {l : ℕ | ∀ i : OctreeCoord l, (cluster B l r i).card ≤ Nmax} := rfl

/-- Minimal depth property of `minLeafDepth` for `1 ≤ Nmax` and injective particles inside
`B.toSet`: every leaf cluster has at most `Nmax` particles, and every shallower level has a
cluster with strictly more than `Nmax` particles. -/
theorem minLeafDepth_spec {N : ℕ} {B : Cube3D}
    {r : Fin N → EuclideanSpace ℝ (Fin 3)} {Nmax : ℕ}
    (hNmax : 1 ≤ Nmax) (hr : ∀ j, r j ∈ B.toSet) (hinj : Function.Injective r) :
    (∀ i : OctreeCoord (minLeafDepth B r Nmax),
        (cluster B (minLeafDepth B r Nmax) r i).card ≤ Nmax) ∧
      ∀ l < minLeafDepth B r Nmax, ∃ i : OctreeCoord l, Nmax < (cluster B l r i).card := by
  let S : Set ℕ := {l : ℕ | ∀ i : OctreeCoord l, (cluster B l r i).card ≤ Nmax}
  obtain ⟨L0, hL0⟩ := exists_cluster_card_le_one_of_injective hr hinj
  have hmem : minLeafDepth B r Nmax ∈ S :=
    Nat.sInf_mem (⟨L0, fun i ↦ (hL0 i).trans hNmax⟩ : S.Nonempty)
  refine ⟨hmem, fun l hl ↦ ?_⟩
  by_contra hnot; push Not at hnot
  have hle : minLeafDepth B r Nmax ≤ l := Nat.sInf_le hnot
  omega

/-- Strict `< Nmax` leaf-depth candidate matching the literal wording of Algorithm 1. -/
noncomputable def minLeafDepthStrict {N : ℕ} (B : Cube3D)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (Nmax : ℕ) : ℕ :=
  sInf {l : ℕ | ∀ i : OctreeCoord l, (cluster B l r i).card < Nmax}

/-- Definitional expansion of `minLeafDepthStrict`. -/
theorem minLeafDepthStrict_def {N : ℕ} (B : Cube3D)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) (Nmax : ℕ) :
    minLeafDepthStrict B r Nmax =
      sInf {l : ℕ | ∀ i : OctreeCoord l, (cluster B l r i).card < Nmax} := rfl

/-- When `1 ≤ N`, no octree depth `l` satisfies `∀ i : OctreeCoord l, (cluster B l r i).card < 1`,
and `minLeafDepthStrict B r 1 = 0`. -/
theorem not_forall_cluster_card_lt_one {N : ℕ} (hN : 1 ≤ N) (B : Cube3D)
    (r : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (¬ ∃ l : ℕ, ∀ i : OctreeCoord l, (cluster B l r i).card < 1) ∧
      minLeafDepthStrict B r 1 = 0 := by
  have hno : ¬ ∃ l : ℕ, ∀ i : OctreeCoord l, (cluster B l r i).card < 1 := by
    rintro ⟨l, hl⟩; have hsum := cluster_sum_card B l r
    have h0 : ∑ i : OctreeCoord l, (cluster B l r i).card = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Nat.lt_one_iff.mp (hl i)
    omega
  refine ⟨hno, ?_⟩
  have hempty : {l : ℕ | ∀ i : OctreeCoord l, (cluster B l r i).card < 1} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun l hl ↦ hno ⟨l, hl⟩
  rw [minLeafDepthStrict_def, hempty, Nat.sInf_empty]

end ClustersAndDepth

/-! ### 2. Uniform Interaction List Bound (`≤ 133`), Kept Neighbor Bound (`≤ 19`), and Sharpness -/

section InteractionListBound

private abbrev Offset3 : Type := Fin 3 → Fin 3

private def keepOffsets : Finset Offset3 :=
  Finset.univ.filter (fun δ ↦ (∑ d : Fin 3, Int.natAbs ((δ d : ℤ) - 1)) ≤ 2)

private lemma card_keepOffsets : keepOffsets.card = 19 := by decide
private lemma card_keepOffsets_ne_zero (d₀ : Fin 3) :
    (keepOffsets.filter (fun δ ↦ δ d₀ ≠ 0)).card = 14 := by fin_cases d₀ <;> decide
private lemma card_keepOffsets_ne_two (d₀ : Fin 3) :
    (keepOffsets.filter (fun δ ↦ δ d₀ ≠ 2)).card = 14 := by fin_cases d₀ <;> decide

private def keptNeighbors {l : ℕ} (p : OctreeCoord l) : Finset (OctreeCoord l) :=
  Finset.univ.filter (fun q ↦ classify p q = .self ∨ classify p q = .face ∨ classify p q = .edge)

private lemma mem_keptNeighbors_iff_dist {l : ℕ} {p q : OctreeCoord l} :
    q ∈ keptNeighbors p ↔
      (∀ d : Fin 3, coordAbsDiff p q d ≤ 1) ∧ (∑ d : Fin 3, coordAbsDiff p q d) ≤ 2 := by
  simp only [keptNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (hs | hf | he)
    · obtain rfl := (classify_eq_self_iff p q).mp hs; simp
    · obtain ⟨h1, _⟩ := (classify_eq_face_iff p q).mp hf
      exact ⟨(coordLinfDist_le_iff p q 1).mp h1.le, by change coordL1Dist p q ≤ 2; omega⟩
    · obtain ⟨h1, _⟩ := (classify_eq_edge_iff p q).mp he
      exact ⟨(coordLinfDist_le_iff p q 1).mp h1.le, by change coordL1Dist p q ≤ 2; omega⟩
  · rintro ⟨hle, hsum⟩
    have hlinf : coordLinfDist p q ≤ 1 := (coordLinfDist_le_iff p q 1).mpr hle
    rcases Nat.eq_zero_or_pos (coordLinfDist p q) with hz | _
    · exact Or.inl ((classify_eq_self_iff p q).mpr ((coordLinfDist_eq_zero_iff p q).mp hz))
    · have hlinf1 : coordLinfDist p q = 1 := by omega
      have hl1_pos := (coordL1Dist_bounds_of_linf_eq_one hlinf1).1
      rcases Nat.lt_or_eq_of_le (show coordL1Dist p q ≤ 2 from hsum) with _ | h2
      · exact Or.inr (Or.inl ((classify_eq_face_iff p q).mpr ⟨hlinf1, by omega⟩))
      · exact Or.inr (Or.inr ((classify_eq_edge_iff p q).mpr ⟨hlinf1, h2⟩))

private def offsetMap {l : ℕ} (p q : OctreeCoord l) : Offset3 := fun d ↦
  if h : coordAbsDiff p q d ≤ 1 then
    ⟨((q d : ℤ) - (p d : ℤ) + 1).toNat, by rw [coordAbsDiff_def] at h; omega⟩
  else 1

private lemma offsetMap_val {l : ℕ} {p q : OctreeCoord l}
    (hle : ∀ d : Fin 3, coordAbsDiff p q d ≤ 1) (d : Fin 3) :
    ((offsetMap p q d).val : ℤ) = (q d : ℤ) - (p d : ℤ) + 1 := by
  have hd := hle d; simp only [offsetMap, hd, ↓reduceDIte]; rw [coordAbsDiff_def] at hd; omega

private lemma offsetMap_injOn {l : ℕ} (p : OctreeCoord l) :
    Set.InjOn (offsetMap p) (keptNeighbors p : Set (OctreeCoord l)) := by
  intro q₁ hq₁ q₂ hq₂ heq
  have h1 := (mem_keptNeighbors_iff_dist.mp hq₁).1
  have h2 := (mem_keptNeighbors_iff_dist.mp hq₂).1
  ext d; have hd := congrArg (fun f : Offset3 ↦ (f d).val) heq
  have hv1 := offsetMap_val h1 d; have hv2 := offsetMap_val h2 d; omega

private lemma offsetMap_mem_keepOffsets {l : ℕ} {p q : OctreeCoord l} (hq : q ∈ keptNeighbors p) :
    offsetMap p q ∈ keepOffsets := by
  obtain ⟨h1, hsum⟩ := mem_keptNeighbors_iff_dist.mp hq
  simp only [keepOffsets, Finset.mem_filter, Finset.mem_univ, true_and]
  have hterm : ∀ d : Fin 3, Int.natAbs (((offsetMap p q d).val : ℤ) - 1) = coordAbsDiff p q d :=
    fun d ↦ by rw [offsetMap_val h1 d, coordAbsDiff_def]; omega
  simpa only [hterm] using hsum

private lemma card_keptNeighbors_le {l : ℕ} (p : OctreeCoord l) : (keptNeighbors p).card ≤ 19 := by
  rw [← card_keepOffsets]
  exact Finset.card_le_card_of_injOn (offsetMap p) (fun _ hq ↦ offsetMap_mem_keepOffsets hq)
    (offsetMap_injOn p)

/-- Every level-`l` octree coordinate `i` has at most `19` kept neighbors (itself, edge-sharing,
and face-sharing coordinates). -/
theorem card_insert_finsetE_union_finsetF_le {l : ℕ} (i : OctreeCoord l) :
    (insert i (finsetE i ∪ finsetF i)).card ≤ 19 := by
  refine (Finset.card_le_card fun j hj ↦ ?_).trans (card_keptNeighbors_le i)
  simp only [Finset.mem_insert, Finset.mem_union, mem_finsetE, mem_finsetF, keptNeighbors,
    Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  rcases hj with h | h | h
  · rw [h]; exact Or.inl (classify_self i)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

private lemma card_keptNeighbors_le_of_boundary {l : ℕ} (p : OctreeCoord l)
    (hb : ∃ d₀ : Fin 3, (p d₀).val = 0 ∨ (p d₀).val + 1 = 2 ^ l) :
    (keptNeighbors p).card ≤ 14 := by
  rcases hb with ⟨d₀, hd₀ | hd₀⟩
  · rw [← card_keepOffsets_ne_zero d₀]
    refine Finset.card_le_card_of_injOn (offsetMap p) (fun q hq ↦ ?_) (offsetMap_injOn p)
    simp only [Finset.mem_coe, Finset.mem_filter]
    refine ⟨offsetMap_mem_keepOffsets hq, fun h0 ↦ ?_⟩
    have := offsetMap_val (mem_keptNeighbors_iff_dist.mp hq).1 d₀
    have := congrArg Fin.val h0; omega
  · rw [← card_keepOffsets_ne_two d₀]
    refine Finset.card_le_card_of_injOn (offsetMap p) (fun q hq ↦ ?_) (offsetMap_injOn p)
    simp only [Finset.mem_coe, Finset.mem_filter]
    refine ⟨offsetMap_mem_keepOffsets hq, fun h2 ↦ ?_⟩
    have := offsetMap_val (mem_keptNeighbors_iff_dist.mp hq).1 d₀
    have := (q d₀).isLt; have := congrArg Fin.val h2; omega

private lemma card_keptNeighbors_eq_of_interior {l : ℕ} (p : OctreeCoord l)
    (hint : ∀ d : Fin 3, 1 ≤ (p d).val ∧ (p d).val + 1 < 2 ^ l) :
    (keptNeighbors p).card = 19 := by
  rw [← card_keepOffsets]
  refine Finset.card_bij (fun q _ ↦ offsetMap p q)
    (fun _ hq ↦ offsetMap_mem_keepOffsets hq) (offsetMap_injOn p) fun δ hδ ↦ ?_
  simp only [keepOffsets, Finset.mem_filter, Finset.mem_univ, true_and] at hδ
  let q : OctreeCoord l := fun d ↦ ⟨((p d : ℤ) + (δ d : ℤ) - 1).toNat, by
    have hp := hint d; have hδd := (δ d).isLt; omega⟩
  have hq : q ∈ keptNeighbors p := by
    rw [mem_keptNeighbors_iff_dist]
    have hterm : ∀ d : Fin 3, coordAbsDiff p q d = Int.natAbs ((δ d : ℤ) - 1) := fun d ↦ by
      have hp := hint d; have hδd := (δ d).isLt; rw [coordAbsDiff_def]
      change Int.natAbs ((p d : ℤ) - (((p d : ℤ) + (δ d : ℤ) - 1).toNat : ℤ)) = _; omega
    exact ⟨fun d ↦ by rw [hterm d]; have hδd := (δ d).isLt; omega, by simp_rw [hterm]; exact hδ⟩
  refine ⟨q, hq, ?_⟩
  ext d; have hv := offsetMap_val (mem_keptNeighbors_iff_dist.mp hq).1 d
  have hp := hint d; have hδd := (δ d).isLt; change (offsetMap p q d).val = (δ d).val
  have hqv : (q d).val = ((p d : ℤ) + (δ d : ℤ) - 1).toNat := rfl; omega

private lemma card_interactionList_add_keptNeighbors {l : ℕ} (i : OctreeCoord (l + 1)) :
    (interactionList i).card + (keptNeighbors i).card =
      8 * (keptNeighbors (parentCoord i)).card := by
  let U := (keptNeighbors (parentCoord i)).biUnion childCoords
  have hun : interactionList i ∪ keptNeighbors i = U := by
    ext j; simp only [U, Finset.mem_union, Finset.mem_biUnion, mem_childCoords,
      mem_interactionList_iff, keptNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hp, _⟩ | hj)
      · refine ⟨parentCoord j, ?_, rfl⟩; rcases hp with h | h | h <;> simp [h]
      · exact ⟨parentCoord j, classify_parent_h3d hj, rfl⟩
    · rintro ⟨q, hq, hqj⟩; rw [← hqj] at hq; cases hcl : classify i j <;> simp_all <;> tauto
  have hdisj : Disjoint (interactionList i) (keptNeighbors i) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [mem_interactionList_iff] at hj1
    simp only [keptNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hj2
    rcases hj1.2 with _ | _ <;> rcases hj2 with _ | _ | _ <;> simp_all
  have hdisjC : Set.PairwiseDisjoint (keptNeighbors (parentCoord i) : Set (OctreeCoord l))
      childCoords := fun q₁ _ q₂ _ hne ↦ Finset.disjoint_left.mpr fun c hc1 hc2 ↦ by
    rw [mem_childCoords] at hc1 hc2; exact hne (hc1.symm.trans hc2)
  have hcard_un : (interactionList i).card + (keptNeighbors i).card = U.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hcard_U : U.card = 8 * (keptNeighbors (parentCoord i)).card := by
    rw [Finset.card_biUnion hdisjC]
    simp only [card_childCoords, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  omega

/-- Exact cardinality `133` of `interactionList i` whenever `parentCoord i` is strictly interior to
the level-`l` grid (`1 ≤ (parentCoord i d).val` and `(parentCoord i d).val + 1 < 2 ^ l` for all
`d : Fin 3`). -/
theorem card_interactionList_eq_of_interior {l : ℕ} {i : OctreeCoord (l + 1)}
    (hint : ∀ d : Fin 3, 1 ≤ (parentCoord i d).val ∧ (parentCoord i d).val + 1 < 2 ^ l) :
    (interactionList i).card = 133 := by
  have hint_i : ∀ d : Fin 3, 1 ≤ (i d).val ∧ (i d).val + 1 < 2 ^ (l + 1) := fun d ↦ by
    have hd := hint d; rw [parentCoord_apply] at hd
    have hpow : 2 ^ (l + 1) = 2 * 2 ^ l := pow_succ' 2 l; omega
  have hpar := card_keptNeighbors_eq_of_interior (parentCoord i) hint
  have hch := card_keptNeighbors_eq_of_interior i hint_i
  have hadd := card_interactionList_add_keptNeighbors i; omega

/-- Sharp uniform upper bound: every HODLR3D node at any level has at most `133` entries in its
interaction list. -/
theorem card_interactionList_le {l : ℕ} (i : OctreeCoord (l + 1)) :
    (interactionList i).card ≤ 133 := by
  by_cases hint : ∀ d : Fin 3, 1 ≤ (parentCoord i d).val ∧ (parentCoord i d).val + 1 < 2 ^ l
  · exact (card_interactionList_eq_of_interior hint).le
  · push Not at hint; obtain ⟨d₀, hd₀⟩ := hint
    have hlt := (parentCoord i d₀).isLt
    have hle := card_keptNeighbors_le_of_boundary (parentCoord i) ⟨d₀, by omega⟩
    have hadd := card_interactionList_add_keptNeighbors i; omega

/-- Sharpness witness: at level `3`, the interior coordinate `i = fun _ ↦ 3` achieves the maximum
interaction-list cardinality `133`. -/
theorem card_interactionList_eq_133_witness :
    (interactionList (fun _ : Fin 3 ↦ (3 : Fin (2 ^ 3)))).card = 133 := by
  apply card_interactionList_eq_of_interior; intro d; simp [parentCoord_apply]

end InteractionListBound

/-! ### 3. Triangular Substitutions, Pivot CUR, and In-Place Transpose-LU -/

section PivotCURSolves

private lemma sum_dite_eq_filter {m : ℕ} (p : Fin m → Prop) [DecidablePred p]
    (f : ∀ j : Fin m, p j → ℝ) :
    (∑ j : Fin m, if h : p j then f j h else 0) =
      ∑ j ∈ Finset.univ.filter p, if h : p j then f j h else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
  have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ p j), (if h : p j then f j h else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      split_ifs with h
      · exact absurd h (Finset.mem_filter.mp hj).2
      · rfl
  rw [h0, add_zero]

/-- Forward triangular substitution solving `L *ᵥ x = b` for unit lower-triangular `L`. -/
noncomputable def forwardSubst {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (i : Fin m) : ℝ :=
  b i - ∑ j : Fin m, if _h : j < i then L i j * forwardSubst L b j else 0
termination_by i.val
decreasing_by assumption

/-- Entrywise characterization of `forwardSubst`. -/
theorem forwardSubst_apply {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (i : Fin m) :
    forwardSubst L b i = b i - ∑ j ∈ Finset.univ.filter (· < i), L i j * forwardSubst L b j := by
  rw [forwardSubst, sum_dite_eq_filter]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  split_ifs with h
  · rfl
  · exact absurd (Finset.mem_filter.mp hj).2 h

/-- Definitional expansion of `forwardSubst`. -/
theorem forwardSubst_def {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) :
    forwardSubst L b =
      fun i ↦ b i - ∑ j ∈ Finset.univ.filter (· < i), L i j * forwardSubst L b j :=
  funext (forwardSubst_apply L b)

/-- If `L` is unit lower-triangular, then `forwardSubst L b` solves `L *ᵥ x = b` and equals
`L⁻¹ *ᵥ b`. -/
theorem forwardSubst_eq_inv_mulVec {m : ℕ} {L : Matrix (Fin m) (Fin m) ℝ}
    (hL : L.IsUnitLowerTriangular) (b : Fin m → ℝ) :
    L *ᵥ forwardSubst L b = b ∧ forwardSubst L b = L⁻¹ *ᵥ b := by
  have hmul : L *ᵥ forwardSubst L b = b := by
    ext i; simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (· < i)]
    have hlt_eq : (Finset.univ.erase i).filter (· < i) = Finset.univ.filter (· < i) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.ne, h⟩⟩
    have hgt_eq : (Finset.univ.erase i).filter (fun j ↦ ¬ j < i) = Finset.univ.filter (i < ·) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun ⟨hne, hn⟩ ↦ lt_of_le_of_ne (not_lt.mp hn) hne.symm,
        fun h ↦ ⟨h.ne', not_lt.mpr h.le⟩⟩
    have hgt0 : ∑ j ∈ Finset.univ.filter (i < ·), L i j * forwardSubst L b j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hL.apply_of_lt (Finset.mem_filter.mp hj).2, zero_mul]
    rw [hlt_eq, hgt_eq, hgt0, add_zero, hL.apply_diag i, one_mul, forwardSubst_apply]; ring
  have hdet : IsUnit L.det := by rw [Matrix.det_of_isUnitLowerTriangular hL]; exact isUnit_one
  refine ⟨hmul, ?_⟩
  calc forwardSubst L b = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ forwardSubst L b :=
        (Matrix.one_mulVec _).symm
    _ = (L⁻¹ * L) *ᵥ forwardSubst L b := by rw [Matrix.nonsing_inv_mul L hdet]
    _ = L⁻¹ *ᵥ (L *ᵥ forwardSubst L b) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = L⁻¹ *ᵥ b := by rw [hmul]

/-- Backward triangular substitution solving `R *ᵥ x = b` for upper-triangular `R` with nonzero
diagonal entries. -/
noncomputable def backwardSubst {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (i : Fin m) : ℝ :=
  (b i - ∑ j : Fin m, if _h : i < j then R i j * backwardSubst R b j else 0) / R i i
termination_by m - i.val
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_trans ‹i < j› j.isLt) ‹i < j›

/-- Entrywise characterization of `backwardSubst`. -/
theorem backwardSubst_apply {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) (i : Fin m) :
    backwardSubst R b i =
      (b i - ∑ j ∈ Finset.univ.filter (i < ·), R i j * backwardSubst R b j) / R i i := by
  rw [backwardSubst, sum_dite_eq_filter]; congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  split_ifs with h
  · rfl
  · exact absurd (Finset.mem_filter.mp hj).2 h

/-- Definitional expansion of `backwardSubst`. -/
theorem backwardSubst_def {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) :
    backwardSubst R b =
      fun i ↦ (b i - ∑ j ∈ Finset.univ.filter (i < ·), R i j * backwardSubst R b j) / R i i :=
  funext (backwardSubst_apply R b)

/-- If `R` is upper-triangular with nonzero diagonal entries, then `backwardSubst R b` solves
`R *ᵥ x = b` and equals `R⁻¹ *ᵥ b`. -/
theorem backwardSubst_eq_inv_mulVec {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.IsUpperTriangular) (hdiag : ∀ i : Fin m, R i i ≠ 0) (b : Fin m → ℝ) :
    R *ᵥ backwardSubst R b = b ∧ backwardSubst R b = R⁻¹ *ᵥ b := by
  have hmul : R *ᵥ backwardSubst R b = b := by
    ext i; simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (i < ·)]
    have hgt_eq : (Finset.univ.erase i).filter (i < ·) = Finset.univ.filter (i < ·) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.ne', h⟩⟩
    have hlt_eq : (Finset.univ.erase i).filter (fun j ↦ ¬ i < j) = Finset.univ.filter (· < i) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun ⟨hne, hn⟩ ↦ lt_of_le_of_ne (not_lt.mp hn) hne, fun h ↦ ⟨h.ne, not_lt.mpr h.le⟩⟩
    have hlt0 : ∑ j ∈ Finset.univ.filter (· < i), R i j * backwardSubst R b j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hR (Finset.mem_filter.mp hj).2, zero_mul]
    rw [hgt_eq, hlt_eq, hlt0, add_zero, backwardSubst_apply, mul_div_cancel₀ _ (hdiag i)]; ring
  have hdet : IsUnit R.det := by
    rw [Matrix.det_of_isUpperTriangular hR]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i)
  refine ⟨hmul, ?_⟩
  calc backwardSubst R b = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ backwardSubst R b :=
        (Matrix.one_mulVec _).symm
    _ = (R⁻¹ * R) *ᵥ backwardSubst R b := by rw [Matrix.nonsing_inv_mul R hdet]
    _ = R⁻¹ *ᵥ (R *ᵥ backwardSubst R b) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = R⁻¹ *ᵥ b := by rw [hmul]

/-- Applies a factored pivot CUR approximant `K(·, τ) * R⁻¹ * L⁻¹ * K(σ, ·)` via forward and
backward triangular substitutions. -/
noncomputable def applyPivotLUMatVec {M N r : ℕ} (K : Matrix (Fin M) (Fin N) ℝ)
    (σ : Fin r → Fin M) (τ : Fin r → Fin N) (L R : Matrix (Fin r) (Fin r) ℝ)
    (v : Fin N → ℝ) : Fin M → ℝ :=
  K.submatrix id τ *ᵥ backwardSubst R (forwardSubst L (K.submatrix σ id *ᵥ v))

/-- Definitional expansion of `applyPivotLUMatVec`. -/
theorem applyPivotLUMatVec_def {M N r : ℕ} (K : Matrix (Fin M) (Fin N) ℝ)
    (σ : Fin r → Fin M) (τ : Fin r → Fin N) (L R : Matrix (Fin r) (Fin r) ℝ) (v : Fin N → ℝ) :
    applyPivotLUMatVec K σ τ L R v =
      K.submatrix id τ *ᵥ backwardSubst R (forwardSubst L (K.submatrix σ id *ᵥ v)) := rfl

private lemma isUnit_of_lu {r : ℕ} {L R : Matrix (Fin r) (Fin r) ℝ}
    (hL : L.IsUnitLowerTriangular) (hR : R.IsUpperTriangular) (hdiag : ∀ k, R k k ≠ 0) :
    IsUnit (L * R) ∧ (L * R)⁻¹ = R⁻¹ * L⁻¹ := by
  have hL_det : IsUnit L.det := by rw [Matrix.det_of_isUnitLowerTriangular hL]; exact isUnit_one
  have hR_det : IsUnit R.det := by
    rw [Matrix.det_of_isUpperTriangular hR]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag i)
  have hLR_det : IsUnit (L * R).det := by rw [Matrix.det_mul]; exact hL_det.mul hR_det
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hLR_det, Matrix.inv_eq_left_inv ?_⟩
  calc (R⁻¹ * L⁻¹) * (L * R) = R⁻¹ * (L⁻¹ * L) * R := by simp only [Matrix.mul_assoc]
    _ = R⁻¹ * 1 * R := by rw [Matrix.nonsing_inv_mul L hL_det]
    _ = 1 := by rw [Matrix.mul_one, Matrix.nonsing_inv_mul R hR_det]

/-- Equivalence between `applyPivotLUMatVec` and matrix-vector multiplication by the pseudoinverse
CUR approximant `K.pinvCurApprox σ τ` whenever `K.submatrix σ τ = L * R` with `L` unit
lower-triangular and `R` upper-triangular with nonzero diagonal. -/
theorem applyPivotLUMatVec_eq_pinvCurApprox {M N r : ℕ} (K : Matrix (Fin M) (Fin N) ℝ)
    (σ : Fin r → Fin M) (τ : Fin r → Fin N) {L R : Matrix (Fin r) (Fin r) ℝ}
    (hfac : K.submatrix σ τ = L * R) (hL : L.IsUnitLowerTriangular)
    (hR : R.IsUpperTriangular) (hdiag : ∀ k, R k k ≠ 0) (v : Fin N → ℝ) :
    applyPivotLUMatVec K σ τ L R v = K.pinvCurApprox σ τ *ᵥ v := by
  obtain ⟨hLR_unit, hinv⟩ := isUnit_of_lu hL hR hdiag
  rw [applyPivotLUMatVec_def, Matrix.pinvCurApprox_def,
    show (K.submatrix σ τ).pinv = R⁻¹ * L⁻¹ from by
      rw [hfac, Matrix.IsUnit.pinv_eq_inv hLR_unit, hinv],
    (forwardSubst_eq_inv_mulVec hL _).2, (backwardSubst_eq_inv_mulVec hR hdiag _).2,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Packed in-place transpose-LU application computes `B⁻¹ *ᵥ w` and solves `B *ᵥ x = w` for any
invertible square matrix `B`. -/
theorem applyPivotInPlace_eq_inv_mulVec {r : ℕ} {B : Matrix (Fin r) (Fin r) ℝ} (hB : IsUnit B) :
    ∃ (π : Equiv.Perm (Fin r)) (L U : Matrix (Fin r) (Fin r) ℝ),
      B⁻¹.IsTransposeLU π L U ∧ ∀ w : Fin r → ℝ,
        Matrix.applyMatrixInPlace (Matrix.packTransposeLU L U)
            (Matrix.preparePermutation π⁻¹) w = B⁻¹ *ᵥ w ∧
          B *ᵥ Matrix.applyMatrixInPlace (Matrix.packTransposeLU L U)
            (Matrix.preparePermutation π⁻¹) w = w := by
  obtain ⟨π, L, U, hLU⟩ := Matrix.exists_isTransposeLU B⁻¹
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  refine ⟨π, L, U, hLU, fun w ↦ ⟨hLU.applyMatrixInPlace_eq_mulVec w, ?_⟩⟩
  rw [hLU.applyMatrixInPlace_eq_mulVec w, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv B hdet, Matrix.one_mulVec]

/-- Packed in-place transpose-LU application of `(K.submatrix σ τ)⁻¹` reproduces the CUR
matrix-vector product `K.pinvCurApprox σ τ *ᵥ v`. -/
theorem applyCurInPlace_eq_pinvCurApprox {M N r : ℕ} (K : Matrix (Fin M) (Fin N) ℝ)
    (σ : Fin r → Fin M) (τ : Fin r → Fin N) {L R : Matrix (Fin r) (Fin r) ℝ}
    (hfac : K.submatrix σ τ = L * R) (hL : L.IsUnitLowerTriangular)
    (hR : R.IsUpperTriangular) (hdiag : ∀ k, R k k ≠ 0) :
    ∃ (π : Equiv.Perm (Fin r)) (L_t U_t : Matrix (Fin r) (Fin r) ℝ),
      (K.submatrix σ τ)⁻¹.IsTransposeLU π L_t U_t ∧ ∀ v : Fin N → ℝ,
        K.submatrix id τ *ᵥ Matrix.applyMatrixInPlace (Matrix.packTransposeLU L_t U_t)
            (Matrix.preparePermutation π⁻¹) (K.submatrix σ id *ᵥ v) =
          K.pinvCurApprox σ τ *ᵥ v := by
  obtain ⟨hLR_unit, _⟩ := isUnit_of_lu hL hR hdiag
  have hunit : IsUnit (K.submatrix σ τ) := hfac ▸ hLR_unit
  obtain ⟨π, L_t, U_t, hLU, hinv⟩ := applyPivotInPlace_eq_inv_mulVec hunit
  refine ⟨π, L_t, U_t, hLU, fun v ↦ ?_⟩
  rw [(hinv (K.submatrix σ id *ᵥ v)).1, Matrix.pinvCurApprox_def, Matrix.IsUnit.pinv_eq_inv hunit,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

end PivotCURSolves

end Papers.arxiv_2307_16303
