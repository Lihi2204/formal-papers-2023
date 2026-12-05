module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
László Lovász, "The matroid of a graphing", arXiv:2311.03868, https://arxiv.org/abs/2311.03868
(J. Combin. Theory Ser. B, 2024, https://doi.org/10.1016/j.jctb.2024.08.001). Original paper
copyright (c) 2023–2024 László Lovász, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2311_03868.BernoulliTree
public import Papers.arxiv_2311_03868.CycleMatroid

/-!
# Minorizing Measures, Hyperfinite Forests, and Non-Additivity of the Graphing Matroid Rank

This module formalizes minorizing charges and their automatic countable additivity, hyperfinite
graphings and the edge-measure formula for the cycle matroid rank on hyperfinite forest graphings,
extremal minorizing measures induced by hyperfinite spanning subforests, and the failure of
additivity on non-hyperfinite regular tree graphings, following Section 4.3 ("Bases and minorizing
measures") of László Lovász, *The matroid of a graphing* (`arXiv:2311.03868`, J. Combin. Theory
Ser. B, 2024).

## Main declarations

- `Papers.arxiv_2311_03868.IsAcyclic.sum_one_sub_inv_ncard_reachableComponent`: finite-forest
  Euler–handshake identity `∑ v, (1 - |C_v|⁻¹) = (1 / 2) * ∑ v, deg(v)`.
- `Papers.arxiv_2311_03868.IsMinorizingCharge`,
  `Papers.arxiv_2311_03868.IsMinorizingCharge.mono`,
  `Papers.arxiv_2311_03868.IsMinorizingCharge.map_biUnion_finset`,
  `Papers.arxiv_2311_03868.IsMinorizingCharge.isContinuousFromAbove`,
  `Papers.arxiv_2311_03868.IsMinorizingCharge.tendsto_sum_of_iUnion`,
  `Papers.arxiv_2311_03868.IsMinorizingCharge.hasSum_iUnion`,
  `Papers.arxiv_2311_03868.IsMinorizingCharge.tsum_iUnion`.
- `Papers.arxiv_2311_03868.IsHyperfinite`,
  `Papers.arxiv_2311_03868.isHyperfinite_of_finite_components`,
  `Papers.arxiv_2311_03868.IsHyperfinite.subgraphing`,
  `Papers.arxiv_2311_03868.isHyperfinite_ofFiniteGraph`,
  `matroidRank_eq_half_averageDegree_mul_edgeMeasure_of_finite_components`,
  `Papers.arxiv_2311_03868.matroidRank_eq_half_averageDegree_mul_edgeMeasure`,
  `Papers.arxiv_2311_03868.totalRank_eq_half_averageDegree`,
  `Papers.arxiv_2311_03868.matroidRank_eq_totalRank_mul_edgeMeasure`.
- `Papers.arxiv_2311_03868.IsSpanningSubforest`,
  `Papers.arxiv_2311_03868.forestMinorizingMeasure`,
  `Papers.arxiv_2311_03868.forestMinorizingMeasure_toReal`,
  `Papers.arxiv_2311_03868.forestMinorizingMeasure_toReal_eq_matroidRank_inter`,
  `Papers.arxiv_2311_03868.forestMinorizingMeasure_le_and_eq_totalRank`,
  `Papers.arxiv_2311_03868.isMinorizingCharge_forestMinorizingMeasure`.
- `Papers.arxiv_2311_03868.bernoulliTreeGraphing_totalRank_eq_one`,
  `Papers.arxiv_2311_03868.bernoulliTreeGraphing_matroidRank_biUnion_of_two_le_card`,
  `Papers.arxiv_2311_03868.not_isHyperfinite_bernoulliTreeGraphing`,
  `Papers.arxiv_2311_03868.bernoulliTreeFirstHalf`,
  `Papers.arxiv_2311_03868.bernoulliTreeSecondHalf`,
  `Papers.arxiv_2311_03868.bernoulliTreeGraphing_nonadditive_of_three_le`,
  `Papers.arxiv_2311_03868.completeThreeGraphing_treeOneK3_minorizing_witness`.

## Source correspondence

Formalizes Section 4.3 ("Bases and minorizing measures") of László Lovász, "The matroid of a
graphing" (`arXiv:2311.03868`, J. Combin. Theory Ser. B, 2024):

- Minorizing charges and countable additivity (Section 4.3, lines 857–867):
  `Papers.arxiv_2311_03868.IsMinorizingCharge`,
  `Papers.arxiv_2311_03868.IsMinorizingCharge.tendsto_sum_of_iUnion`,
  `Papers.arxiv_2311_03868.IsMinorizingCharge.hasSum_iUnion`,
  `Papers.arxiv_2311_03868.IsMinorizingCharge.tsum_iUnion`.
- Hyperfiniteness and `LEM:FORESTS` (Section 4.3, lines 875–944):
  `Papers.arxiv_2311_03868.IsHyperfinite`,
  `matroidRank_eq_half_averageDegree_mul_edgeMeasure_of_finite_components`,
  `Papers.arxiv_2311_03868.matroidRank_eq_half_averageDegree_mul_edgeMeasure`,
  `Papers.arxiv_2311_03868.totalRank_eq_half_averageDegree`,
  `Papers.arxiv_2311_03868.matroidRank_eq_totalRank_mul_edgeMeasure`.
- `COR:FORESTS` (Section 4.3, lines 950–969): `Papers.arxiv_2311_03868.IsSpanningSubforest`,
  `Papers.arxiv_2311_03868.forestMinorizingMeasure`,
  `Papers.arxiv_2311_03868.forestMinorizingMeasure_toReal_eq_matroidRank_inter`,
  `Papers.arxiv_2311_03868.forestMinorizingMeasure_le_and_eq_totalRank`,
  `Papers.arxiv_2311_03868.isMinorizingCharge_forestMinorizingMeasure`.
- `EXA:TREE-NONADD` (Section 4.3, lines 971–987):
  `Papers.arxiv_2311_03868.not_isHyperfinite_bernoulliTreeGraphing`,
  `Papers.arxiv_2311_03868.bernoulliTreeFirstHalf`,
  `Papers.arxiv_2311_03868.bernoulliTreeSecondHalf`,
  `Papers.arxiv_2311_03868.bernoulliTreeGraphing_nonadditive_of_three_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set SimpleGraph
open scoped ENNReal Topology

namespace Papers.arxiv_2311_03868

/-! ### Finite-forest Euler–handshake identity -/

section FiniteForestEuler
variable {V : Type*}

private lemma walk_support_subset_of_adj_closed {H : SimpleGraph V} {S : Set V}
    (hclosed : ∀ y ∈ S, ∀ z : V, H.Adj y z → z ∈ S) {u v : V} (hu : u ∈ S) (p : H.Walk u v) :
    ∀ w ∈ p.support, w ∈ S := by
  induction p with
  | nil => intro w hw; rw [Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hu
  | @cons a b _ hadj _ ih =>
    intro w hw; rw [Walk.support_cons, List.mem_cons] at hw
    exact hw.elim (fun h ↦ h ▸ hu) (ih (hclosed a hu b hadj) w)

private lemma induce_reachableSetoid_eq_comap_of_adj_closed {H : SimpleGraph V} {S : Set V}
    (hclosed : ∀ y ∈ S, ∀ z : V, H.Adj y z → z ∈ S) :
    (H.induce S).reachableSetoid = Setoid.comap (Subtype.val : S → V) H.reachableSetoid := by
  ext u v; change (H.induce S).Reachable u v ↔ H.Reachable u.1 v.1
  exact ⟨fun hr ↦ hr.map (Embedding.induce S).toHom,
    fun ⟨p⟩ ↦ ⟨(p.induce S (walk_support_subset_of_adj_closed hclosed u.2 p)).copy rfl rfl⟩⟩

/-- Euler–handshake identity for finite acyclic simple graphs (forests): on a finite vertex type
`V`, if `F : SimpleGraph V` is acyclic, then summing `1 - |C_v|⁻¹` over `v : V` (where `C_v` is the
connected component of `v` in `F`) equals `(1 / 2) * ∑ v : V, |N_F(v)|`. -/
theorem IsAcyclic.sum_one_sub_inv_ncard_reachableComponent [Fintype V] {F : SimpleGraph V}
    (hF : F.IsAcyclic) :
    ∑ v : V, (1 - ((F.reachableComponent v).ncard : ℝ)⁻¹) =
      1 / 2 * ∑ v : V, ((F.neighborSet v).ncard : ℝ) := by
  classical
  have huniv : (Set.univ : Set V).Finite := Set.finite_univ
  have hcomp_sum :
      ∑ v : V, ((F.reachableComponent v).ncard : ℝ)⁻¹ = (Nat.card F.ConnectedComponent : ℝ) := by
    have hterm : ∀ v : V,
        ((F.reachableComponent v).ncard : ℝ)⁻¹ = invClassCard F.reachableSetoid v := fun v ↦ by
      rw [invClassCard_eq_inv_ncard, reachableComponent_def, equivClass_def]; rfl
    simp_rw [hterm]
    have hq := sum_invClassCard_eq_natCard_quotient (R := F.reachableSetoid) huniv
      (fun _ _ ↦ Set.subset_univ _)
    have hcc : F.ConnectedComponent = Quotient F.reachableSetoid := rfl
    rw [Set.Finite.toFinset_univ] at hq; rw [hq, hcc]
    exact congrArg Nat.cast (Nat.card_congr (Quotient.congr (Equiv.Set.univ V) fun _ _ ↦ Iff.rfl))
  have hdeg_sum : ∑ v : V, (F.neighborSet v).ncard = 2 * F.edgeSet.ncard := by
    have hdeg : ∀ v : V, (F.neighborSet v).ncard = F.degree v := fun v ↦ by
      have hc := Set.ncard_coe_finset (F.neighborFinset v)
      rwa [F.coe_neighborFinset v, F.card_neighborFinset_eq_degree v] at hc
    have hedge : F.edgeSet.ncard = F.edgeFinset.card := by
      have hc := Set.ncard_coe_finset F.edgeFinset; rwa [F.coe_edgeFinset] at hc
    simp_rw [hdeg]; rw [hedge, F.sum_degrees_eq_twice_card_edges]
  have heuler : F.edgeSet.ncard + Nat.card F.ConnectedComponent = Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using hF.ncard_edgeSet_add_card_connectedComponent
  have heulerR :
      (F.edgeSet.ncard : ℝ) + (Nat.card F.ConnectedComponent : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast heuler
  have hdegR : ∑ v : V, ((F.neighborSet v).ncard : ℝ) = 2 * (F.edgeSet.ncard : ℝ) := by
    exact_mod_cast hdeg_sum
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    hcomp_sum, hdegR]; linarith

end FiniteForestEuler

/-! ### Minorizing charges and automatic countable additivity -/

section MinorizingChargeBasic
variable {J : Type*} [MeasurableSpace J]

/-- Finite union `⋃ i ∈ s, A i` of symmetric Borel edge sets over a `Finset` is a symmetric Borel
edge set. -/
theorem isBorelEdgeSet_biUnion_finset (G : Graphing J) {ι : Type*} (s : Finset ι)
    {A : ι → Set (J × J)} (hA : ∀ i ∈ s, G.IsBorelEdgeSet (A i)) :
    G.IsBorelEdgeSet (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hA a (Finset.mem_insert_self a t)).union
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))
/-- A set function `α : Set (J × J) → ℝ` is a **minorizing charge** for the cycle matroid rank of a
graphing `G` if `α ∅ = 0` and, on all symmetric Borel edge sets of `G`, `α` is nonnegative, finitely
additive on disjoint pairs, and bounded above by `G.matroidRank`. -/
def IsMinorizingCharge (G : Graphing J) (α : Set (J × J) → ℝ) : Prop :=
  α ∅ = 0 ∧ (∀ ⦃X : Set (J × J)⦄, G.IsBorelEdgeSet X → 0 ≤ α X) ∧
    (∀ ⦃X Y : Set (J × J)⦄, G.IsBorelEdgeSet X → G.IsBorelEdgeSet Y →
      Disjoint X Y → α (X ∪ Y) = α X + α Y) ∧
    (∀ ⦃X : Set (J × J)⦄, G.IsBorelEdgeSet X → α X ≤ matroidRank G X)
theorem isMinorizingCharge_def (G : Graphing J) (α : Set (J × J) → ℝ) :
    IsMinorizingCharge G α =
      (α ∅ = 0 ∧ (∀ ⦃X : Set (J × J)⦄, G.IsBorelEdgeSet X → 0 ≤ α X) ∧
        (∀ ⦃X Y : Set (J × J)⦄, G.IsBorelEdgeSet X → G.IsBorelEdgeSet Y →
          Disjoint X Y → α (X ∪ Y) = α X + α Y) ∧
        (∀ ⦃X : Set (J × J)⦄, G.IsBorelEdgeSet X → α X ≤ matroidRank G X)) := rfl
@[simp, grind =] theorem isMinorizingCharge_iff {G : Graphing J} {α : Set (J × J) → ℝ} :
    IsMinorizingCharge G α ↔
      α ∅ = 0 ∧ (∀ ⦃X : Set (J × J)⦄, G.IsBorelEdgeSet X → 0 ≤ α X) ∧
        (∀ ⦃X Y : Set (J × J)⦄, G.IsBorelEdgeSet X → G.IsBorelEdgeSet Y →
          Disjoint X Y → α (X ∪ Y) = α X + α Y) ∧
        (∀ ⦃X : Set (J × J)⦄, G.IsBorelEdgeSet X → α X ≤ matroidRank G X) := Iff.rfl
/-- A minorizing charge vanishes on the empty set. -/
theorem IsMinorizingCharge.map_empty {G : Graphing J} {α : Set (J × J) → ℝ}
    (hα : IsMinorizingCharge G α) : α ∅ = 0 := hα.1
/-- A minorizing charge is nonnegative on every symmetric Borel edge set of `G`. -/
theorem IsMinorizingCharge.nonneg {G : Graphing J} {α : Set (J × J) → ℝ}
    (hα : IsMinorizingCharge G α) {X : Set (J × J)} (hX : G.IsBorelEdgeSet X) : 0 ≤ α X := hα.2.1 hX
/-- Binary disjoint additivity of a minorizing charge on symmetric Borel edge sets of `G`. -/
theorem IsMinorizingCharge.map_union {G : Graphing J} {α : Set (J × J) → ℝ}
    (hα : IsMinorizingCharge G α) {X Y : Set (J × J)} (hX : G.IsBorelEdgeSet X)
    (hY : G.IsBorelEdgeSet Y) (hd : Disjoint X Y) : α (X ∪ Y) = α X + α Y := hα.2.2.1 hX hY hd
/-- Every minorizing charge is bounded above by `G.matroidRank` on symmetric Borel edge sets. -/
theorem IsMinorizingCharge.le_matroidRank {G : Graphing J} {α : Set (J × J) → ℝ}
    (hα : IsMinorizingCharge G α) {X : Set (J × J)} (hX : G.IsBorelEdgeSet X) :
    α X ≤ matroidRank G X := hα.2.2.2 hX
/-- The identically zero function is a minorizing charge on any graphing `G`. -/
theorem isMinorizingCharge_zero (G : Graphing J) : IsMinorizingCharge G 0 :=
  ⟨rfl, fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ (add_zero 0).symm, fun X _ ↦ matroidRank_nonneg G X⟩
/-- Subtractivity `α (Y \ X) = α Y - α X` of a minorizing charge for nested symmetric Borel edge
sets `X ⊆ Y`. -/
theorem IsMinorizingCharge.map_sdiff_of_subset {G : Graphing J} {α : Set (J × J) → ℝ}
    (hα : IsMinorizingCharge G α) {X Y : Set (J × J)} (hX : G.IsBorelEdgeSet X)
    (hY : G.IsBorelEdgeSet Y) (hXY : X ⊆ Y) : α (Y \ X) = α Y - α X := by
  have hunion := hα.map_union hX (hY.sdiff hX) disjoint_sdiff_self_right
  rw [Set.union_sdiff_cancel hXY] at hunion; linarith
/-- Monotonicity of a minorizing charge under inclusion of symmetric Borel edge sets. -/
theorem IsMinorizingCharge.mono {G : Graphing J} {α : Set (J × J) → ℝ}
    (hα : IsMinorizingCharge G α) {X Y : Set (J × J)} (hX : G.IsBorelEdgeSet X)
    (hY : G.IsBorelEdgeSet Y) (hXY : X ⊆ Y) : α X ≤ α Y := by
  linarith [hα.map_sdiff_of_subset hX hY hXY, hα.nonneg (hY.sdiff hX)]
/-- Finite additivity of a minorizing charge across any `Finset`-indexed family of pairwise disjoint
symmetric Borel edge sets. -/
theorem IsMinorizingCharge.map_biUnion_finset {G : Graphing J} {α : Set (J × J) → ℝ}
    (hα : IsMinorizingCharge G α) {ι : Type*} (s : Finset ι) {A : ι → Set (J × J)}
    (hA : ∀ i ∈ s, G.IsBorelEdgeSet (A i)) (hdisj : (s : Set ι).PairwiseDisjoint A) :
    α (⋃ i ∈ s, A i) = ∑ i ∈ s, α (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hα.map_empty]
  | @insert a t hat ih =>
    have ha : G.IsBorelEdgeSet (A a) := hA a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, G.IsBorelEdgeSet (A i) := fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    have hdisj_t : (t : Set ι).PairwiseDisjoint A :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t))
    have hdisj_at : Disjoint (A a) (⋃ i ∈ t, A i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun heq ↦ hat (heq ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat,
      hα.map_union ha (isBorelEdgeSet_biUnion_finset G t ht) hdisj_at, ih ht hdisj_t]

end MinorizingChargeBasic

section MinorizingChargeCountableAdditivity
variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

/-- Continuity from above at `∅` for any minorizing charge on a standard Borel space: if `R` is an
antitone sequence of symmetric Borel edge sets with empty intersection, then `α (R n) → 0`. -/
theorem IsMinorizingCharge.tendsto_zero_of_iInter_eq_empty {G : Graphing J}
    {α : Set (J × J) → ℝ} (hα : IsMinorizingCharge G α) {R : ℕ → Set (J × J)}
    (hR : ∀ n, G.IsBorelEdgeSet (R n)) (hanti : Antitone R) (hemp : (⋂ n, R n) = ∅) :
    Tendsto (fun n ↦ α (R n)) atTop (nhds 0) := by
  have htend_rank : Tendsto (fun n ↦ matroidRank G (R n)) atTop (nhds 0) := by
    have h := isContinuousFromAbove_matroidRank G hR hanti; rwa [hemp, matroidRank_empty] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rank
    (fun n ↦ hα.nonneg (hR n)) (fun n ↦ hα.le_matroidRank (hR n))
/-- Every minorizing charge for `G.matroidRank` on a standard Borel space is continuous from above
on symmetric Borel edge sets. -/
theorem IsMinorizingCharge.isContinuousFromAbove {G : Graphing J} {α : Set (J × J) → ℝ}
    (hα : IsMinorizingCharge G α) : IsContinuousFromAbove G α := by
  intro A hA hanti
  let A_inf : Set (J × J) := ⋂ n, A n
  have hA_inf : G.IsBorelEdgeSet A_inf := G.isBorelEdgeSet_iInter hA
  let R : ℕ → Set (J × J) := fun n ↦ A n \ A_inf
  have hR_emp : (⋂ n, R n) = ∅ := by
    ext p; simp only [R, Set.mem_iInter, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    exact fun h ↦ (h 0).2 (Set.mem_iInter.mpr fun n ↦ (h n).1)
  have htend0 : Tendsto (fun n ↦ α (R n)) atTop (nhds 0) :=
    hα.tendsto_zero_of_iInter_eq_empty (fun n ↦ (hA n).sdiff hA_inf)
      (fun _ _ hmn _ hp ↦ ⟨hanti hmn hp.1, hp.2⟩) hR_emp
  have heq : ∀ n, α (A n) = α A_inf + α (R n) := fun n ↦ by
    linarith [hα.map_sdiff_of_subset hA_inf (hA n) (Set.iInter_subset A n)]
  simp_rw [heq]; simpa only [add_zero] using tendsto_const_nhds.add htend0
/-- Countable additivity (partial-sum form) of minorizing charges for `G.matroidRank` on a standard
Borel space: for any pairwise disjoint sequence `A : ℕ → Set (J × J)` of symmetric Borel edge sets,
`∑ k ∈ Finset.range N, α (A k)` converges to `α (⋃ k, A k)` as `N → ∞`. -/
theorem IsMinorizingCharge.tendsto_sum_of_iUnion {G : Graphing J} {α : Set (J × J) → ℝ}
    (hα : IsMinorizingCharge G α) {A : ℕ → Set (J × J)} (hA : ∀ k, G.IsBorelEdgeSet (A k))
    (hdisj : Pairwise (Disjoint on A)) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α (A k)) atTop (nhds (α (⋃ k, A k))) := by
  let U : Set (J × J) := ⋃ k, A k
  have hU : G.IsBorelEdgeSet U := G.isBorelEdgeSet_iUnion hA
  let S : ℕ → Set (J × J) := fun N ↦ ⋃ k ∈ Finset.range N, A k
  have hS : ∀ N, G.IsBorelEdgeSet (S N) :=
    fun N ↦ isBorelEdgeSet_biUnion_finset G (Finset.range N) fun k _ ↦ hA k
  have hSU : ∀ N, S N ⊆ U := fun N _ hp ↦ by
    obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.mp hp; exact Set.mem_iUnion.mpr ⟨k, hk⟩
  let R : ℕ → Set (J × J) := fun N ↦ U \ S N
  have hR_anti : Antitone R := fun M N hMN p hp ↦
    ⟨hp.1, fun hpM ↦ hp.2 (Set.biUnion_mono (Finset.range_mono hMN) (fun _ _ ↦ Subset.rfl) hpM)⟩
  have hR_emp : (⋂ N, R N) = ∅ := by
    ext p
    simp only [R, U, S, Set.mem_iInter, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range,
      Set.mem_empty_iff_false, iff_false]
    intro h; obtain ⟨k, hk⟩ := (h 0).1; exact (h (k + 1)).2 ⟨k, Nat.lt_succ_self k, hk⟩
  have htend0 : Tendsto (fun N ↦ α (R N)) atTop (nhds 0) :=
    hα.tendsto_zero_of_iInter_eq_empty (fun N ↦ hU.sdiff (hS N)) hR_anti hR_emp
  have hsum_eq : ∀ N, ∑ k ∈ Finset.range N, α (A k) = α U - α (R N) := fun N ↦ by
    have hfin := hα.map_biUnion_finset (Finset.range N) (fun k _ ↦ hA k)
      (fun i _ j _ hij ↦ hdisj hij)
    have hdiff := hα.map_sdiff_of_subset (hS N) hU (hSU N)
    change ∑ k ∈ Finset.range N, α (A k) = α U - α (U \ S N)
    rw [← hfin, hdiff]; ring
  simp_rw [hsum_eq]; simpa only [sub_zero] using tendsto_const_nhds.sub htend0
/-- Countable additivity (`HasSum` form) of minorizing charges for `G.matroidRank` on a standard
Borel space: for any pairwise disjoint sequence `A : ℕ → Set (J × J)` of symmetric Borel edge sets,
`HasSum (fun k ↦ α (A k)) (α (⋃ k, A k))`. -/
theorem IsMinorizingCharge.hasSum_iUnion {G : Graphing J} {α : Set (J × J) → ℝ}
    (hα : IsMinorizingCharge G α) {A : ℕ → Set (J × J)} (hA : ∀ k, G.IsBorelEdgeSet (A k))
    (hdisj : Pairwise (Disjoint on A)) :
    HasSum (fun k ↦ α (A k)) (α (⋃ k, A k)) :=
  (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ hα.nonneg (hA k)) _).mpr
    (hα.tendsto_sum_of_iUnion hA hdisj)
/-- Countable additivity (`tsum` form) of minorizing charges for `G.matroidRank` on a standard Borel
space. -/
theorem IsMinorizingCharge.tsum_iUnion {G : Graphing J} {α : Set (J × J) → ℝ}
    (hα : IsMinorizingCharge G α) {A : ℕ → Set (J × J)} (hA : ∀ k, G.IsBorelEdgeSet (A k))
    (hdisj : Pairwise (Disjoint on A)) : α (⋃ k, A k) = ∑' k, α (A k) :=
  (hα.hasSum_iUnion hA hdisj).tsum_eq.symm

end MinorizingChargeCountableAdditivity

/-! ### Hyperfinite graphings and the forest rank identity -/

section HyperfiniteForests
variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]

/-- A graphing `G` on a standard Borel space is **hyperfinite** if for every `ε > 0` there exists a
symmetric Borel edge set `X` of `G` with `(G.edgeMeasure X).toReal < ε` such that all connected
components of `G.spanSubgraph (G.graph.adjSet \ X)` are finite. -/
def IsHyperfinite (G : Graphing J) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X : Set (J × J), G.IsBorelEdgeSet X ∧ (G.edgeMeasure X).toReal < ε ∧
    ∀ u : J, ((spanSubgraph G (G.graph.adjSet \ X)).reachableComponent u).Finite
theorem isHyperfinite_def (G : Graphing J) :
    IsHyperfinite G =
      (∀ ε : ℝ, 0 < ε → ∃ X : Set (J × J), G.IsBorelEdgeSet X ∧ (G.edgeMeasure X).toReal < ε ∧
        ∀ u : J, ((spanSubgraph G (G.graph.adjSet \ X)).reachableComponent u).Finite) := rfl
@[simp, grind =] theorem isHyperfinite_iff {G : Graphing J} :
    IsHyperfinite G ↔
      ∀ ε : ℝ, 0 < ε → ∃ X : Set (J × J), G.IsBorelEdgeSet X ∧ (G.edgeMeasure X).toReal < ε ∧
        ∀ u : J, ((spanSubgraph G (G.graph.adjSet \ X)).reachableComponent u).Finite := Iff.rfl
/-- Any graphing all of whose connected components are finite is hyperfinite. -/
theorem isHyperfinite_of_finite_components {G : Graphing J}
    (hfin : ∀ u : J, (G.graph.reachableComponent u).Finite) : IsHyperfinite G := fun _ hε ↦
  ⟨∅, G.isBorelEdgeSet_empty, by simpa using hε,
    fun u ↦ by simpa [Set.sdiff_empty, spanSubgraph_adjSet] using hfin u⟩
/-- Every Borel subgraphing of a hyperfinite graphing on a standard Borel space is hyperfinite. -/
theorem IsHyperfinite.subgraphing {G : Graphing J} (hG : IsHyperfinite G) {F : Set (J × J)}
    (hF : G.IsBorelEdgeSet F) : IsHyperfinite (G.subgraphing F hF) := by
  let H := G.subgraphing F hF
  intro ε hε
  by_cases h0 : H.averageDegree = 0
  · refine ⟨H.graph.adjSet, H.isBorelEdgeSet_adjSet, ?_, fun u ↦ ?_⟩
    · have hed : H.edgeMeasure = 0 := by simp [H.edgeMeasure_def, h0]
      change (H.edgeMeasure H.graph.adjSet).toReal < ε; simpa [hed] using hε
    · have hemp : spanSubgraph H (H.graph.adjSet \ H.graph.adjSet) = ⊥ := by
        rw [Set.sdiff_self, spanSubgraph_empty]
      have hsub : (⊥ : SimpleGraph J).reachableComponent u = {u} := by
        ext v; simp only [mem_reachableComponent, Set.mem_singleton_iff]
        exact ⟨fun ⟨p⟩ ↦ by cases p with | nil => rfl | cons hadj _ => exact False.elim hadj,
          fun h ↦ h ▸ SimpleGraph.Reachable.refl (G := ⊥) u⟩
      rw [hemp, hsub]; exact Set.finite_singleton u
  · have hpos : 0 < H.averageDegree := lt_of_le_of_ne H.averageDegree_nonneg (Ne.symm h0)
    let M : ℝ := G.averageDegree / H.averageDegree + 1
    have hratio_nn : 0 ≤ G.averageDegree / H.averageDegree :=
      div_nonneg G.averageDegree_nonneg hpos.le
    have hM_pos : 0 < M := by positivity
    obtain ⟨X, hX, hX_lt, hX_fin⟩ := hG (ε / M) (div_pos hε hM_pos)
    have hXF_G : G.IsBorelEdgeSet (X ∩ F) := hX.inter hF
    have hXF_H : H.IsBorelEdgeSet (X ∩ F) :=
      ⟨hXF_G.measurableSet, by simp [H], hXF_G.preimage_swap⟩
    refine ⟨X ∩ F, hXF_H, ?_, fun u ↦ ?_⟩
    · have hmeas_eq := edgeMeasure_subgraphing_eq_div_averageDegree_of_subset G hF hpos
        (Set.inter_subset_right (s := X))
      have hle_X : (G.edgeMeasure (X ∩ F)).toReal ≤ (G.edgeMeasure X).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_left)
      calc (H.edgeMeasure (X ∩ F)).toReal
          = G.averageDegree / H.averageDegree * (G.edgeMeasure (X ∩ F)).toReal := hmeas_eq
        _ ≤ M * (G.edgeMeasure X).toReal := by
            nlinarith [ENNReal.toReal_nonneg (a := G.edgeMeasure (X ∩ F))]
        _ < M * (ε / M) := mul_lt_mul_of_pos_left hX_lt hM_pos
        _ = ε := mul_div_cancel₀ ε hM_pos.ne'
    · have hle_graph : spanSubgraph H (H.graph.adjSet \ (X ∩ F)) ≤
          spanSubgraph G (G.graph.adjSet \ X) := by
        intro a b ⟨hadjH, hmem⟩
        refine ⟨hF.subset_adjSet hadjH, hmem.imp ?_ ?_⟩ <;>
          exact fun hp ↦ ⟨hF.subset_adjSet hp.1, fun hpX ↦ hp.2 ⟨hpX, hp.1⟩⟩
      exact (hX_fin u).subset fun _ hv ↦ SimpleGraph.Reachable.mono hle_graph hv
/-- If `G` is an acyclic graphing on a standard Borel space all of whose connected components are
finite, then for every symmetric Borel edge set `U` of `G`,
`G.matroidRank U = (G.averageDegree / 2) * (G.edgeMeasure U).toReal`. -/
theorem matroidRank_eq_half_averageDegree_mul_edgeMeasure_of_finite_components
    (G : Graphing J) (h_acyc : G.graph.IsAcyclic)
    (h_fin : ∀ x : J, (G.graph.reachableComponent x).Finite)
    {U : Set (J × J)} (hU : G.IsBorelEdgeSet U) :
    matroidRank G U = G.averageDegree / 2 * (G.edgeMeasure U).toReal := by
  let P := G.graph.reachableSetoid
  have hP : IsBorelPartition P := isBorelPartition_reachableSetoid G
  have hrr : HasRerandomizingProperty P G.measure := hasRerandomizingProperty_reachableSetoid G
  let PU := compPartition G U
  have hPU : IsBorelPartition PU := isBorelPartition_compPartition G hU
  have hint_rank : Integrable (fun u : J ↦ 1 - invClassCard PU u) G.measure :=
    (integrable_const 1).sub hPU.integrable_invClassCard
  have hint_deg : Integrable (fun u : J ↦ (degEdge U u : ℝ)) G.measure :=
    G.integrable_degEdge hU.measurableSet hU.subset_adjSet
  let f : J → ℝ := fun u ↦ (1 - invClassCard PU u) - 1 / 2 * (degEdge U u : ℝ)
  have hf : Integrable f G.measure := hint_rank.sub (hint_deg.const_mul (1 / 2))
  have hzero : ∫ u, f u ∂G.measure = 0 := by
    refine integral_eq_zero_of_hasRerandomizingProperty hP hrr hf
      (fun x hx_inf ↦ (hx_inf (h_fin x)).elim) (fun x hx_fin ↦ ?_)
    classical
    let Q : Set J := equivClass P x
    have hQ : Q.Finite := hx_fin
    let _ : Fintype Q := hQ.fintype
    let H : SimpleGraph J := spanSubgraph G U
    have hH_le : H ≤ G.graph := spanSubgraph_le G U
    have hQ_closed : ∀ y ∈ Q, ∀ z : J, H.Adj y z → z ∈ Q := fun y hy z hyz ↦
      Reachable.trans hy (hH_le hyz).reachable
    let F : SimpleGraph Q := H.induce Q
    have hF_acyc : F.IsAcyclic := (h_acyc.anti hH_le).induce Q
    have heuler := IsAcyclic.sum_one_sub_inv_ncard_reachableComponent hF_acyc
    have hreach_eq : F.reachableSetoid = Setoid.comap (Subtype.val : Q → J) PU :=
      induce_reachableSetoid_eq_comap_of_adj_closed hQ_closed
    have hcomp_term : ∀ w : Q,
        ((F.reachableComponent w).ncard : ℝ)⁻¹ = invClassCard PU w.1 := fun w ↦ by
      have himg : Subtype.val '' F.reachableComponent w = equivClass PU w.1 := by
        ext z; simp only [Set.mem_image, Subtype.exists]
        change (∃ a, ∃ ha : a ∈ Q, F.reachableSetoid w ⟨a, ha⟩ ∧ a = z) ↔ PU w.1 z
        rw [hreach_eq]
        exact ⟨fun ⟨a, _, hwa, haz⟩ ↦ haz ▸ hwa, fun ⟨p⟩ ↦
          ⟨z, walk_support_subset_of_adj_closed hQ_closed w.2 p z p.end_mem_support, ⟨p⟩, rfl⟩⟩
      rw [invClassCard_eq_inv_ncard PU w.1, ← himg,
        Set.ncard_image_of_injective _ Subtype.val_injective]
    have hdeg_term : ∀ w : Q, (F.neighborSet w).ncard = degEdge U w.1 := fun w ↦ by
      have himg : Subtype.val '' F.neighborSet w = Descriptive.verticalSection U w.1 := by
        ext z; simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Subtype.exists]
        change (∃ a, ∃ _ : a ∈ Q, H.Adj w.1 a ∧ a = z) ↔ z ∈ Descriptive.verticalSection U w.1
        have hHw : ∀ a, H.Adj w.1 a ↔ a ∈ Descriptive.verticalSection U w.1 := fun a ↦ by
          change (spanSubgraph G U).Adj w.1 a ↔ (w.1, a) ∈ U
          rw [spanSubgraph_eq_edgeSubgraph G hU, G.edgeSubgraph_adj]
        exact ⟨fun ⟨a, _, hwa, haz⟩ ↦ haz ▸ (hHw a).mp hwa,
          fun hzw ↦ ⟨z, hQ_closed w.1 w.2 z ((hHw z).mpr hzw), (hHw z).mpr hzw, rfl⟩⟩
      rw [degEdge_def, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    simp_rw [hcomp_term, hdeg_term] at heuler
    have hconv : ∑ y ∈ hQ.toFinset, f y = ∑ w : Q, f w.1 :=
      Finset.sum_bij (fun y hy ↦ ⟨y, hQ.mem_toFinset.mp hy⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun w _ ↦ ⟨w.1, hQ.mem_toFinset.mpr w.2, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hconv]; simp only [f, Finset.sum_sub_distrib, Finset.mul_sum, heuler, sub_self]
  have hrank_eq : matroidRank G U = ∫ u, (1 - invClassCard PU u) ∂G.measure := by
    rw [integral_sub (integrable_const 1) hPU.integrable_invClassCard, integral_const]
    simp [matroidRank_def, psi_def, PU]
  have hunnorm_eq : (G.unnormEdgeMeasure U).toReal = ∫ u, (degEdge U u : ℝ) ∂G.measure :=
    G.unnormEdgeMeasure_toReal_eq_integral_degEdge hU.measurableSet hU.subset_adjSet
  have hint_diff :
      ∫ u, (1 - invClassCard PU u) ∂G.measure -
        1 / 2 * ∫ u, (degEdge U u : ℝ) ∂G.measure = 0 := by
    rw [← integral_const_mul, ← integral_sub hint_rank (hint_deg.const_mul (1 / 2))]; exact hzero
  linarith [G.averageDegree_mul_edgeMeasure_toReal U]
/-- For any hyperfinite graphing `G` on a standard Borel space whose underlying graph is acyclic
(every connected component is a tree) and every symmetric Borel edge set `U` of `G`,
`G.matroidRank U = (G.averageDegree / 2) * (G.edgeMeasure U).toReal`. -/
theorem matroidRank_eq_half_averageDegree_mul_edgeMeasure
    (G : Graphing J) (h_hyp : IsHyperfinite G) (h_acyc : G.graph.IsAcyclic)
    {U : Set (J × J)} (hU : G.IsBorelEdgeSet U) :
    matroidRank G U = G.averageDegree / 2 * (G.edgeMeasure U).toReal := by
  obtain ⟨D, hD⟩ := G.exists_hasBoundedDegree
  have hsand : ∀ δ : ℝ, 0 < δ →
      matroidRank G U ≤ G.averageDegree / 2 * (G.edgeMeasure U).toReal + δ ∧
        G.averageDegree / 2 * (G.edgeMeasure U).toReal - δ ≤ matroidRank G U := by
    intro δ hδ
    let C : ℝ := (D : ℝ) + G.averageDegree / 2 + 1
    have hd_nn : 0 ≤ G.averageDegree / 2 := div_nonneg G.averageDegree_nonneg zero_le_two
    have hD_nn : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have hC_pos : 0 < C := by positivity
    let ε : ℝ := δ / C
    obtain ⟨X, hX, hX_lt, hX_fin⟩ := h_hyp ε (div_pos hδ hC_pos)
    let F : Set (J × J) := G.graph.adjSet \ X
    have hF : G.IsBorelEdgeSet F := G.isBorelEdgeSet_adjSet.sdiff hX
    let H : Graphing J := G.subgraphing F hF
    have hH_fin : ∀ u : J, (H.graph.reachableComponent u).Finite := fun u ↦ by
      have heq : H.graph = spanSubgraph G F := (spanSubgraph_eq_edgeSubgraph G hF).symm
      simpa [heq, F] using hX_fin u
    have hUX_diff_G : G.IsBorelEdgeSet (U \ X) := hU.sdiff hX
    have hUX_inter_G : G.IsBorelEdgeSet (U ∩ X) := hU.inter hX
    have hUX_sub_F : U \ X ⊆ F := fun _ hp ↦ ⟨hU.subset_adjSet hp.1, hp.2⟩
    have hrank_diff : matroidRank G (U \ X) =
        G.averageDegree / 2 * (G.edgeMeasure (U \ X)).toReal := by
      have h1 := (subgraphing_matroidRank_eq G hF hUX_sub_F).symm
      have h2 := matroidRank_eq_half_averageDegree_mul_edgeMeasure_of_finite_components H
        (h_acyc.anti (G.edgeSubgraph_le F hF)) hH_fin
        ⟨hUX_diff_G.measurableSet, hUX_sub_F, hUX_diff_G.preimage_swap⟩
      have h3 := G.averageDegree_mul_edgeMeasure_subgraphing F hF (U \ X)
      rw [Set.inter_eq_left.mpr hUX_sub_F] at h3; linarith
    have hmeas_split : (G.edgeMeasure U).toReal =
        (G.edgeMeasure (U \ X)).toReal + (G.edgeMeasure (U ∩ X)).toReal := by
      have hm : G.edgeMeasure U = G.edgeMeasure (U \ X) + G.edgeMeasure (U ∩ X) := by
        calc G.edgeMeasure U = G.edgeMeasure ((U \ X) ∪ (U ∩ X)) := by
              rw [Set.sdiff_union_inter U X]
          _ = G.edgeMeasure (U \ X) + G.edgeMeasure (U ∩ X) :=
              measure_union Set.disjoint_sdiff_inter hUX_inter_G.measurableSet
      rw [hm, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have hUX_meas_le : (G.edgeMeasure (U ∩ X)).toReal ≤ ε :=
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono Set.inter_subset_right)).trans
        hX_lt.le
    have hUX_meas_nn : 0 ≤ (G.edgeMeasure (U ∩ X)).toReal := ENNReal.toReal_nonneg
    have hsub_rank : matroidRank G U ≤ matroidRank G (U \ X) + matroidRank G (U ∩ X) := by
      simpa only [Set.sdiff_union_inter U X] using matroidRank_subadd G hUX_diff_G hUX_inter_G
    have hcap_bound := matroidRank_le_degree_mul_edgeMeasure G hD hUX_inter_G
    have hmono_rank := matroidRank_mono G hUX_diff_G hU Set.sdiff_subset
    have hCε : C * ε = δ := mul_div_cancel₀ δ hC_pos.ne'
    have hDε : (D : ℝ) * ε ≤ δ := by nlinarith [show (D : ℝ) ≤ C by dsimp only [C]; linarith]
    have hdε : G.averageDegree / 2 * ε ≤ δ := by
      nlinarith [show G.averageDegree / 2 ≤ C by dsimp only [C]; linarith]
    exact ⟨by nlinarith, by nlinarith⟩
  refine le_antisymm (by by_contra! hlt; linarith [(hsand
      ((matroidRank G U - G.averageDegree / 2 * (G.edgeMeasure U).toReal) / 2) (by linarith)).1])
    (by by_contra! hlt; linarith [(hsand
      ((G.averageDegree / 2 * (G.edgeMeasure U).toReal - matroidRank G U) / 2) (by linarith)).2])
/-- Unnormalized edge-measure form of `matroidRank_eq_half_averageDegree_mul_edgeMeasure`: for a
hyperfinite acyclic graphing `G` on a standard Borel space and any symmetric Borel edge set `U`,
`G.matroidRank U = (1 / 2) * (G.unnormEdgeMeasure U).toReal`. -/
theorem matroidRank_eq_half_unnormEdgeMeasure (G : Graphing J) (h_hyp : IsHyperfinite G)
    (h_acyc : G.graph.IsAcyclic) {U : Set (J × J)} (hU : G.IsBorelEdgeSet U) :
    matroidRank G U = 1 / 2 * (G.unnormEdgeMeasure U).toReal := by
  rw [matroidRank_eq_half_averageDegree_mul_edgeMeasure G h_hyp h_acyc hU,
    ← G.averageDegree_mul_edgeMeasure_toReal U]; ring
/-- For any hyperfinite acyclic graphing `G` on a standard Borel space, the total matroid rank
equals half the average degree: `G.totalRank = G.averageDegree / 2`. -/
theorem totalRank_eq_half_averageDegree (G : Graphing J) (h_hyp : IsHyperfinite G)
    (h_acyc : G.graph.IsAcyclic) : totalRank G = G.averageDegree / 2 := by
  have h := matroidRank_eq_half_unnormEdgeMeasure G h_hyp h_acyc G.isBorelEdgeSet_adjSet
  have huniv : G.unnormEdgeMeasure G.graph.adjSet = G.unnormEdgeMeasure Set.univ := by
    rw [G.unnormEdgeMeasure_apply G.isBorelGraph.measurableSet_adjSet,
      G.unnormEdgeMeasure_apply MeasurableSet.univ, Set.inter_self, Set.univ_inter]
  rw [matroidRank_adjSet, huniv, G.unnormEdgeMeasure_univ_toReal] at h; linarith
/-- Total-rank proportional form of the hyperfinite forest identity: for any hyperfinite acyclic
graphing `G` on a standard Borel space and any symmetric Borel edge set `U` of `G`,
`G.matroidRank U = G.totalRank * (G.edgeMeasure U).toReal`. -/
theorem matroidRank_eq_totalRank_mul_edgeMeasure (G : Graphing J) (h_hyp : IsHyperfinite G)
    (h_acyc : G.graph.IsAcyclic) {U : Set (J × J)} (hU : G.IsBorelEdgeSet U) :
    matroidRank G U = totalRank G * (G.edgeMeasure U).toReal := by
  rw [matroidRank_eq_half_averageDegree_mul_edgeMeasure G h_hyp h_acyc hU,
    totalRank_eq_half_averageDegree G h_hyp h_acyc]

end HyperfiniteForests

section FiniteGraphHyperfinite
variable {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
/-- Every uniform finite graphing `Graphing.ofFiniteGraph H` is hyperfinite. -/
theorem isHyperfinite_ofFiniteGraph (H : SimpleGraph V) :
    IsHyperfinite (Graphing.ofFiniteGraph H) :=
  isHyperfinite_of_finite_components fun _ ↦ Set.toFinite _
end FiniteGraphHyperfinite

/-! ### Spanning subforests and minorizing measures -/
section SpanningSubforestDef
variable {J : Type*} [MeasurableSpace J]
/-- A subset `F ⊆ J × J` is a **spanning subforest** of a graphing `G` if `F` is a symmetric Borel
edge set of `G`, `G.spanSubgraph F` is acyclic, and `G.spanSubgraph F` has the same connected
components as `G.graph` (`G.compPartition F = G.graph.reachableSetoid`). -/
def IsSpanningSubforest (G : Graphing J) (F : Set (J × J)) : Prop :=
  G.IsBorelEdgeSet F ∧ (spanSubgraph G F).IsAcyclic ∧ compPartition G F = G.graph.reachableSetoid
theorem isSpanningSubforest_def (G : Graphing J) (F : Set (J × J)) : IsSpanningSubforest G F =
    (G.IsBorelEdgeSet F ∧ (spanSubgraph G F).IsAcyclic ∧
      compPartition G F = G.graph.reachableSetoid) := rfl
@[simp, grind =] theorem isSpanningSubforest_iff {G : Graphing J} {F : Set (J × J)} :
    IsSpanningSubforest G F ↔ G.IsBorelEdgeSet F ∧ (spanSubgraph G F).IsAcyclic ∧
      compPartition G F = G.graph.reachableSetoid := Iff.rfl
/-- Every spanning subforest of `G` is a symmetric Borel edge set of `G`. -/
theorem IsSpanningSubforest.isBorelEdgeSet {G : Graphing J} {F : Set (J × J)}
    (hF : IsSpanningSubforest G F) : G.IsBorelEdgeSet F := hF.1
/-- The spanning subgraph `G.spanSubgraph F` of a spanning subforest `F` is acyclic. -/
theorem IsSpanningSubforest.isAcyclic {G : Graphing J} {F : Set (J × J)}
    (hF : IsSpanningSubforest G F) : (spanSubgraph G F).IsAcyclic := hF.2.1
/-- A spanning subforest induces the same connected-component partition as `G.graph`. -/
theorem IsSpanningSubforest.compPartition_eq {G : Graphing J} {F : Set (J × J)}
    (hF : IsSpanningSubforest G F) : compPartition G F = G.graph.reachableSetoid := hF.2.2
/-- Every spanning subforest `F` of `G` has cycle matroid rank equal to `G.totalRank`. -/
theorem IsSpanningSubforest.matroidRank_eq_totalRank {G : Graphing J} {F : Set (J × J)}
    (hF : IsSpanningSubforest G F) : matroidRank G F = totalRank G := by
  rw [matroidRank_def, hF.compPartition_eq, ← compPartition_adjSet, ← matroidRank_def,
    matroidRank_adjSet]
/-- Every spanning subforest `F` of `G` has the same cycle matroid rank as `G.graph.adjSet`. -/
theorem IsSpanningSubforest.matroidRank_eq_matroidRank_adjSet {G : Graphing J} {F : Set (J × J)}
    (hF : IsSpanningSubforest G F) : matroidRank G F = matroidRank G G.graph.adjSet := by
  rw [hF.matroidRank_eq_totalRank, matroidRank_adjSet]
end SpanningSubforestDef

section ForestMinorizingMeasure
variable {J : Type*} [MeasurableSpace J] [StandardBorelSpace J]
/-- For a spanning subforest `F` of `G` on a standard Borel space, the subgraphing
`G.subgraphing F hF.isBorelEdgeSet` has acyclic underlying graph. -/
theorem IsSpanningSubforest.isAcyclic_subgraphing {G : Graphing J} {F : Set (J × J)}
    (hF : IsSpanningSubforest G F) : (G.subgraphing F hF.isBorelEdgeSet).graph.IsAcyclic := by
  have heq : (G.subgraphing F hF.isBorelEdgeSet).graph = spanSubgraph G F :=
    (spanSubgraph_eq_edgeSubgraph G hF.isBorelEdgeSet).symm
  simpa only [heq] using hF.isAcyclic
/-- Measure `α_F` on `J × J` associated to an edge subset `F` of a graphing `G`, defined as
`ENNReal.ofReal (G.averageDegree / 2) • G.edgeMeasure.restrict F`. -/
noncomputable def forestMinorizingMeasure (G : Graphing J) (F : Set (J × J)) : Measure (J × J) :=
  ENNReal.ofReal (G.averageDegree / 2) • G.edgeMeasure.restrict F
theorem forestMinorizingMeasure_def (G : Graphing J) (F : Set (J × J)) :
    forestMinorizingMeasure G F =
      ENNReal.ofReal (G.averageDegree / 2) • G.edgeMeasure.restrict F := rfl
/-- `G.forestMinorizingMeasure F` is always a finite measure on `J × J`. -/
instance isFiniteMeasure_forestMinorizingMeasure (G : Graphing J) (F : Set (J × J)) :
    IsFiniteMeasure (forestMinorizingMeasure G F) := by
  refine ⟨?_⟩; rw [forestMinorizingMeasure_def, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
/-- Unconditional identity expressing `G.forestMinorizingMeasure F` as half of the restricted
unnormalized edge measure `(2 : ℝ≥0∞)⁻¹ • G.unnormEdgeMeasure.restrict F`. -/
theorem forestMinorizingMeasure_eq_half_unnormEdgeMeasure_restrict (G : Graphing J)
    (F : Set (J × J)) :
    forestMinorizingMeasure G F = (2 : ℝ≥0∞)⁻¹ • G.unnormEdgeMeasure.restrict F := by
  rw [forestMinorizingMeasure_def, G.edgeMeasure_def]; split_ifs with h0
  · simp [h0, G.unnormEdgeMeasure_eq_zero_iff_averageDegree_eq_zero.mpr h0]
  · have hpos : 0 < G.averageDegree := lt_of_le_of_ne G.averageDegree_nonneg (Ne.symm h0)
    rw [Measure.restrict_smul, smul_smul, ENNReal.ofReal_div_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm _ (2 : ℝ≥0∞)⁻¹, mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, mul_one]
/-- Real-valued evaluation formula `(G.forestMinorizingMeasure F X).toReal =
(G.averageDegree / 2) * (G.edgeMeasure (X ∩ F)).toReal` for any measurable set `F`. -/
theorem forestMinorizingMeasure_toReal (G : Graphing J) {F : Set (J × J)} (hF : MeasurableSet F)
    (X : Set (J × J)) : (forestMinorizingMeasure G F X).toReal =
      G.averageDegree / 2 * (G.edgeMeasure (X ∩ F)).toReal := by
  rw [forestMinorizingMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply' hF,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg G.averageDegree_nonneg zero_le_two)]
/-- For a hyperfinite spanning subforest `F` of `G` on a standard Borel space and any symmetric
Borel edge set `X` of `G`, `(G.forestMinorizingMeasure F X).toReal = G.matroidRank (X ∩ F)`. -/
theorem forestMinorizingMeasure_toReal_eq_matroidRank_inter (G : Graphing J) {F : Set (J × J)}
    (hF : IsSpanningSubforest G F) (h_hyp : IsHyperfinite (G.subgraphing F hF.isBorelEdgeSet))
    {X : Set (J × J)} (hX : G.IsBorelEdgeSet X) :
    (forestMinorizingMeasure G F X).toReal = matroidRank G (X ∩ F) := by
  let H := G.subgraphing F hF.isBorelEdgeSet
  have hXF_G : G.IsBorelEdgeSet (X ∩ F) := hX.inter hF.isBorelEdgeSet
  have hscale := G.averageDegree_mul_edgeMeasure_subgraphing F hF.isBorelEdgeSet (X ∩ F)
  rw [Set.inter_assoc, Set.inter_self] at hscale
  have hforest := matroidRank_eq_half_averageDegree_mul_edgeMeasure H h_hyp hF.isAcyclic_subgraphing
    ⟨hXF_G.measurableSet, Set.inter_subset_right, hXF_G.preimage_swap⟩
  have hsub := subgraphing_matroidRank_eq G hF.isBorelEdgeSet (Set.inter_subset_right (s := X))
  linarith [forestMinorizingMeasure_toReal G hF.isBorelEdgeSet.measurableSet X]
/-- If `F` is a hyperfinite spanning subforest of `G` on a standard Borel space, then
`X ↦ (G.forestMinorizingMeasure F X).toReal` is a minorizing charge for `G.matroidRank`. -/
theorem isMinorizingCharge_forestMinorizingMeasure (G : Graphing J) {F : Set (J × J)}
    (hF : IsSpanningSubforest G F) (h_hyp : IsHyperfinite (G.subgraphing F hF.isBorelEdgeSet)) :
    IsMinorizingCharge G (fun X ↦ (forestMinorizingMeasure G F X).toReal) := by
  refine ⟨by simp, fun _ _ ↦ ENNReal.toReal_nonneg, fun X Y _ hY hd ↦ ?_, fun X hX ↦ ?_⟩
  · dsimp only; rw [measure_union hd hY.measurableSet,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  · dsimp only; rw [forestMinorizingMeasure_toReal_eq_matroidRank_inter G hF h_hyp hX]
    exact matroidRank_mono G (hX.inter hF.isBorelEdgeSet) hX Set.inter_subset_left
/-- Hyperfinite spanning subforest minorizing-measure theorem: if `F` is a spanning subforest of a
graphing `G` on a standard Borel space such that `G.subgraphing F hF.isBorelEdgeSet` is hyperfinite,
then `G.forestMinorizingMeasure F` is a finite measure on `J × J` whose real evaluation satisfies
`α(X) = (G.averageDegree / 2) * (G.edgeMeasure (X ∩ F)).toReal ≤ G.matroidRank X` on all symmetric
Borel edge sets `X` of `G`, attains equality `α(E) = G.matroidRank E = G.totalRank` on the full edge
set, and defines a minorizing charge for `G.matroidRank`. -/
theorem forestMinorizingMeasure_le_and_eq_totalRank (G : Graphing J) {F : Set (J × J)}
    (hF : IsSpanningSubforest G F) (h_hyp : IsHyperfinite (G.subgraphing F hF.isBorelEdgeSet)) :
    IsFiniteMeasure (forestMinorizingMeasure G F) ∧
      (∀ ⦃X : Set (J × J)⦄, G.IsBorelEdgeSet X →
        (forestMinorizingMeasure G F X).toReal =
          G.averageDegree / 2 * (G.edgeMeasure (X ∩ F)).toReal ∧
          (forestMinorizingMeasure G F X).toReal ≤ matroidRank G X) ∧
      (forestMinorizingMeasure G F G.graph.adjSet).toReal = matroidRank G G.graph.adjSet ∧
      (forestMinorizingMeasure G F G.graph.adjSet).toReal = totalRank G ∧
      IsMinorizingCharge G (fun X ↦ (forestMinorizingMeasure G F X).toReal) := by
  have hcharge := isMinorizingCharge_forestMinorizingMeasure G hF h_hyp
  have hadj : (forestMinorizingMeasure G F G.graph.adjSet).toReal = totalRank G := by
    rw [forestMinorizingMeasure_toReal_eq_matroidRank_inter G hF h_hyp G.isBorelEdgeSet_adjSet,
      Set.inter_eq_right.mpr hF.isBorelEdgeSet.subset_adjSet, hF.matroidRank_eq_totalRank]
  exact ⟨inferInstance, fun X hX ↦
    ⟨forestMinorizingMeasure_toReal G hF.isBorelEdgeSet.measurableSet X, hcharge.le_matroidRank hX⟩,
    by rw [hadj, matroidRank_adjSet], hadj, hcharge⟩
end ForestMinorizingMeasure
section FiniteSpanningSubforest
variable {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
/-- On a uniform finite graphing `Graphing.ofFiniteGraph H`, every finite spanning forest `T ≤ H`
(`T.IsAcyclic` and `T.reachableSetoid = H.reachableSetoid`) induces a hyperfinite spanning subforest
`T.adjSet`. -/
theorem isSpanningSubforest_ofFiniteGraph (H T : SimpleGraph V) (hTH : T ≤ H)
    (hT_acyc : T.IsAcyclic) (hT_reach : T.reachableSetoid = H.reachableSetoid) :
    ∃ hF : IsSpanningSubforest (Graphing.ofFiniteGraph H) T.adjSet,
      IsHyperfinite ((Graphing.ofFiniteGraph H).subgraphing T.adjSet hF.isBorelEdgeSet) := by
  have hB : (Graphing.ofFiniteGraph H).IsBorelEdgeSet T.adjSet :=
    ⟨(Set.toFinite _).measurableSet, fun _ hp ↦ hTH hp,
      by ext ⟨u, v⟩; exact ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩⟩
  have hspan : spanSubgraph (Graphing.ofFiniteGraph H) T.adjSet = T := by
    ext u v; rw [spanSubgraph_eq_edgeSubgraph _ hB, Graphing.edgeSubgraph_adj]; rfl
  have hF : IsSpanningSubforest (Graphing.ofFiniteGraph H) T.adjSet :=
    ⟨hB, by rw [hspan]; exact hT_acyc,
      by rw [compPartition_def, hspan, Graphing.ofFiniteGraph_graph, hT_reach]⟩
  exact ⟨hF, isHyperfinite_of_finite_components fun _ ↦ Set.toFinite _⟩
/-- Every uniform finite graphing `Graphing.ofFiniteGraph H` admits a hyperfinite spanning
subforest. -/
theorem exists_isSpanningSubforest_ofFiniteGraph (H : SimpleGraph V) :
    ∃ (F : Set (V × V)) (hF : IsSpanningSubforest (Graphing.ofFiniteGraph H) F),
      IsHyperfinite ((Graphing.ofFiniteGraph H).subgraphing F hF.isBorelEdgeSet) := by
  obtain ⟨T, hTH, hT_acyc, hT_reach⟩ := H.exists_isAcyclic_reachable_eq_le
  have hsetoid : T.reachableSetoid = H.reachableSetoid := by
    ext u v; change T.Reachable u v ↔ H.Reachable u v; rw [hT_reach]
  obtain ⟨hF, hhyp⟩ := isSpanningSubforest_ofFiniteGraph H T hTH hT_acyc hsetoid
  exact ⟨T.adjSet, hF, hhyp⟩
end FiniteSpanningSubforest

/-! ### Non-additivity on non-hyperfinite tree graphings and finite witnesses -/
section BernoulliTreeNonAdditivity
/-- For every `D ≥ 2`, the `D`-regular Bernoulli tree graphing `bernoulliTreeGraphing D hD` has
total matroid rank `1` (since every connected component is infinite). -/
theorem bernoulliTreeGraphing_totalRank_eq_one (D : ℕ) (hD : 2 ≤ D) :
    totalRank (bernoulliTreeGraphing D hD) = 1 := by
  have hzero : ∀ x : BernoulliTreeSpace D, invCompCard (bernoulliTreeGraphing D hD) x = 0 :=
    fun x ↦ by
      rw [invCompCard_eq_setoid_invClassCard]
      exact invClassCard_of_infinite (infinite_reachableComponent_bernoulliTreeGraph D hD x)
  rw [totalRank_def]; simp [hzero]
/-- For every `D ≥ 2` and any index subset `I : Finset (Fin D)` of cardinality at least `2`, the
union `⋃ i ∈ I, bernoulliTreeMatching D i` has cycle matroid rank `1` in
`bernoulliTreeGraphing D hD`. -/
theorem bernoulliTreeGraphing_matroidRank_biUnion_of_two_le_card (D : ℕ) (hD : 2 ≤ D)
    {I : Finset (Fin D)} (hI : 2 ≤ I.card) :
    matroidRank (bernoulliTreeGraphing D hD) (⋃ i ∈ I, bernoulliTreeMatching D i) = 1 := by
  let U := ⋃ i ∈ I, bernoulliTreeMatching D i
  have hU : (bernoulliTreeGraphing D hD).IsBorelEdgeSet U :=
    isBorelEdgeSet_biUnion_bernoulliTreeMatching D hD I
  have hinf : ∀ x : BernoulliTreeSpace D,
      (equivClass (compPartition (bernoulliTreeGraphing D hD) U) x).Infinite := fun x ↦ by
    rw [compPartition_eq_subgraphing (bernoulliTreeGraphing D hD) hU]
    exact infinite_reachableComponent_of_two_le_card D hD hI x
  have hzero : ∀ x : BernoulliTreeSpace D,
      invClassCard (compPartition (bernoulliTreeGraphing D hD) U) x = 0 :=
    fun x ↦ invClassCard_of_infinite (hinf x)
  change 1 - ∫ x, invClassCard (compPartition (bernoulliTreeGraphing D hD) U) x
    ∂(bernoulliTreeGraphing D hD).measure = 1
  simp_rw [hzero]; simp
/-- For every `D ≥ 3`, the `D`-regular Bernoulli tree graphing `bernoulliTreeGraphing D` has acyclic
underlying graph, fails hyperfiniteness, and violates the hyperfinite forest identity
`ρ(E) = (d̄ / 2) η(E)`. -/
theorem not_isHyperfinite_bernoulliTreeGraphing (D : ℕ) (hD : 3 ≤ D) :
    let hD2 : 2 ≤ D := by omega
    (bernoulliTreeGraphing D hD2).graph.IsAcyclic ∧
      ¬ IsHyperfinite (bernoulliTreeGraphing D hD2) ∧
      matroidRank (bernoulliTreeGraphing D hD2) (bernoulliTreeGraph D).adjSet ≠
        (bernoulliTreeGraphing D hD2).averageDegree / 2 *
          ((bernoulliTreeGraphing D hD2).edgeMeasure (bernoulliTreeGraph D).adjSet).toReal := by
  intro hD2
  let G := bernoulliTreeGraphing D hD2
  have hacyc : G.graph.IsAcyclic := isAcyclic_bernoulliTreeGraph D
  have htot : totalRank G = 1 := bernoulliTreeGraphing_totalRank_eq_one D hD2
  have havg : G.averageDegree = D := bernoulliTreeGraphing_averageDegree D hD2
  have hpos : 0 < G.averageDegree := by rw [havg]; exact_mod_cast (by omega : 0 < D)
  have _ : IsProbabilityMeasure G.edgeMeasure := G.isProbabilityMeasure_edgeMeasure hpos
  have hed : (G.edgeMeasure G.graph.adjSet).toReal = 1 := by
    have hadd := measure_add_measure_compl (μ := G.edgeMeasure)
      G.isBorelGraph.measurableSet_adjSet
    rw [G.edgeMeasure_compl_adjSet, add_zero, measure_univ] at hadd
    rw [hadd, ENNReal.toReal_one]
  have hne : matroidRank G G.graph.adjSet ≠
      G.averageDegree / 2 * (G.edgeMeasure G.graph.adjSet).toReal := by
    rw [matroidRank_adjSet, htot, havg, hed, mul_one]
    linarith [show (3 : ℝ) ≤ D from Nat.cast_le.mpr hD]
  exact ⟨hacyc,
    fun hhyp ↦ hne (matroidRank_eq_half_averageDegree_mul_edgeMeasure G hhyp hacyc
      G.isBorelEdgeSet_adjSet),
    hne⟩
/-- Union of the first `r` Borel matchings `bernoulliTreeMatching (2 * r - 1) i` (`i.val < r`) in
the `(2r - 1)`-regular Bernoulli tree graphing. -/
def bernoulliTreeFirstHalf (r : ℕ) :
    Set (BernoulliTreeSpace (2 * r - 1) × BernoulliTreeSpace (2 * r - 1)) :=
  ⋃ i ∈ Finset.univ.filter (fun i : Fin (2 * r - 1) ↦ i.val < r),
    bernoulliTreeMatching (2 * r - 1) i
theorem bernoulliTreeFirstHalf_def (r : ℕ) : bernoulliTreeFirstHalf r =
    ⋃ i ∈ Finset.univ.filter (fun i : Fin (2 * r - 1) ↦ i.val < r),
      bernoulliTreeMatching (2 * r - 1) i := rfl
/-- Complementary union `E \ bernoulliTreeFirstHalf r` of the remaining `r - 1` Borel matchings in
the `(2r - 1)`-regular Bernoulli tree graphing. -/
def bernoulliTreeSecondHalf (r : ℕ) :
    Set (BernoulliTreeSpace (2 * r - 1) × BernoulliTreeSpace (2 * r - 1)) :=
  (bernoulliTreeGraph (2 * r - 1)).adjSet \ bernoulliTreeFirstHalf r
theorem bernoulliTreeSecondHalf_def (r : ℕ) : bernoulliTreeSecondHalf r =
    (bernoulliTreeGraph (2 * r - 1)).adjSet \ bernoulliTreeFirstHalf r := rfl
/-- Non-additivity of the cycle matroid rank on non-hyperfinite regular tree graphings: for every
`r ≥ 3`, setting `D = 2 * r - 1`, the `D`-regular acyclic graphing `bernoulliTreeGraphing D` is not
hyperfinite, and its edge set partitions into disjoint symmetric Borel edge sets
`U = bernoulliTreeFirstHalf r` and `W = bernoulliTreeSecondHalf r` satisfying
`ρ(U) + ρ(W) ≥ 2 * (1 - 1 / r) = 2 - 2 / r > 1 = ρ(U ∪ W)` (in fact `ρ(U) = ρ(W) = 1` and
`ρ(U ∪ W) ≠ ρ(U) + ρ(W)`). -/
theorem bernoulliTreeGraphing_nonadditive_of_three_le (r : ℕ) (hr : 3 ≤ r) :
    let hD2 : 2 ≤ 2 * r - 1 := by omega
    let G := bernoulliTreeGraphing (2 * r - 1) hD2
    let U := bernoulliTreeFirstHalf r
    let W := bernoulliTreeSecondHalf r
    G.graph.IsAcyclic ∧ ¬ IsHyperfinite G ∧ G.IsBorelEdgeSet U ∧ G.IsBorelEdgeSet W ∧
      Disjoint U W ∧ U ∪ W = G.graph.adjSet ∧ matroidRank G U = 1 ∧ matroidRank G W = 1 ∧
      matroidRank G (U ∪ W) = 1 ∧ 2 * (1 - 1 / (r : ℝ)) ≤ matroidRank G U + matroidRank G W ∧
      matroidRank G (U ∪ W) < 2 - 2 / (r : ℝ) ∧
      matroidRank G (U ∪ W) ≠ matroidRank G U + matroidRank G W := by
  intro hD2 G U W
  obtain ⟨hacyc, hnot_hyp, -⟩ := not_isHyperfinite_bernoulliTreeGraphing (2 * r - 1) (by omega)
  let I₁ : Finset (Fin (2 * r - 1)) := Finset.univ.filter (fun i : Fin (2 * r - 1) ↦ i.val < r)
  let I₂ : Finset (Fin (2 * r - 1)) := Finset.univ.filter (fun i : Fin (2 * r - 1) ↦ r ≤ i.val)
  have hI₁_card : I₁.card = r := by
    have himg : I₁ = Finset.univ.image (fun j : Fin r ↦ (⟨j.val, by omega⟩ : Fin (2 * r - 1))) := by
      ext ⟨k, hk⟩; simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hkr ↦ ⟨⟨k, hkr⟩, rfl⟩, fun ⟨⟨j, hj⟩, heq⟩ ↦ by cases heq; exact hj⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by simpa using h)),
      Finset.card_univ, Fintype.card_fin]
  have hI₂_card : I₂.card = r - 1 := by
    have hunion_I : I₁ ∪ I₂ = Finset.univ := by
      ext i; simp only [I₁, I₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (lt_or_ge i.val r)
    have hdisj_I : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      simp only [I₁, I₂, Finset.mem_filter] at hi1 hi2; omega
    have hsum := Finset.card_union_of_disjoint hdisj_I
    rw [hunion_I, Finset.card_univ, Fintype.card_fin, hI₁_card] at hsum; omega
  have hU_borel : G.IsBorelEdgeSet U :=
    isBorelEdgeSet_biUnion_bernoulliTreeMatching (2 * r - 1) hD2 I₁
  have hW_borel : G.IsBorelEdgeSet W := G.isBorelEdgeSet_adjSet.sdiff hU_borel
  have hunion : U ∪ W = G.graph.adjSet := Set.union_sdiff_cancel hU_borel.subset_adjSet
  have hW_eq : W = ⋃ i ∈ I₂, bernoulliTreeMatching (2 * r - 1) i := by
    change (bernoulliTreeGraph (2 * r - 1)).adjSet \ bernoulliTreeFirstHalf r =
      ⋃ i ∈ I₂, bernoulliTreeMatching (2 * r - 1) i
    rw [bernoulliTreeFirstHalf_def, ← iUnion_bernoulliTreeMatching_eq_adjSet (2 * r - 1)]
    ext p
    simp only [Set.mem_sdiff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, I₂]
    refine ⟨fun ⟨⟨i, hpi⟩, hnot⟩ ↦ ⟨i, by by_contra! hlt; exact hnot ⟨i, hlt, hpi⟩, hpi⟩,
      fun ⟨i, hi_ge, hpi⟩ ↦ ⟨⟨i, hpi⟩, fun ⟨j, hj_lt, hpj⟩ ↦ ?_⟩⟩
    exact Set.disjoint_left.mp
      (pairwise_disjoint_bernoulliTreeMatching (2 * r - 1) (fun h ↦ by subst h; omega)) hpi hpj
  have hrankU : matroidRank G U = 1 := by
    change matroidRank G (⋃ i ∈ I₁, bernoulliTreeMatching (2 * r - 1) i) = 1
    exact bernoulliTreeGraphing_matroidRank_biUnion_of_two_le_card (2 * r - 1) hD2 (by omega)
  have hrankW : matroidRank G W = 1 := by
    rw [hW_eq]
    exact bernoulliTreeGraphing_matroidRank_biUnion_of_two_le_card (2 * r - 1) hD2 (by omega)
  have hrankUW : matroidRank G (U ∪ W) = 1 := by
    rw [hunion, matroidRank_adjSet]; exact bernoulliTreeGraphing_totalRank_eq_one (2 * r - 1) hD2
  have hr_real : (3 : ℝ) ≤ r := Nat.cast_le.mpr hr
  have hdiv_lt : 2 / (r : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hmul_eq : 2 * (1 - 1 / (r : ℝ)) = 2 - 2 / (r : ℝ) := by ring
  exact ⟨hacyc, hnot_hyp, hU_borel, hW_borel, disjoint_sdiff_self_right, hunion, hrankU, hrankW,
    hrankUW, by linarith [show 0 ≤ 2 / (r : ℝ) by positivity], by linarith, by linarith⟩
end BernoulliTreeNonAdditivity

section CompleteThreeSpanningTreeWitness
private lemma pathThreeGraph_eq_pathGraph_three : Graphing.pathThreeGraph = pathGraph 3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Graphing.pathThreeGraph_adj, pathGraph_adj]
/-- Concrete spanning-tree minorizing measure witness on the complete `3`-vertex graphing
`completeThreeGraphing` (`K₃`): the `2`-edge path `treeOneK3` is a hyperfinite spanning subforest
whose induced minorizing measure `α = completeThreeGraphing.forestMinorizingMeasure treeOneK3`
defines a minorizing charge satisfying `α(X) ≤ ρ(X)` for all symmetric Borel edge sets `X`,
achieves total-rank equality `α(E) = ρ(E) = 2 / 3`, and is strictly smaller than `ρ` on the
complementary spanning tree `treeTwoK3` (`α(treeTwoK3) = 1 / 3 < 2 / 3 = ρ(treeTwoK3)`). -/
theorem completeThreeGraphing_treeOneK3_minorizing_witness :
    ∃ hF : IsSpanningSubforest completeThreeGraphing treeOneK3,
      IsHyperfinite (completeThreeGraphing.subgraphing treeOneK3 hF.isBorelEdgeSet) ∧
      IsMinorizingCharge completeThreeGraphing
        (fun X ↦ (forestMinorizingMeasure completeThreeGraphing treeOneK3 X).toReal) ∧
      (∀ ⦃X : Set (Fin 3 × Fin 3)⦄, completeThreeGraphing.IsBorelEdgeSet X →
        (forestMinorizingMeasure completeThreeGraphing treeOneK3 X).toReal ≤
          matroidRank completeThreeGraphing X) ∧
      (forestMinorizingMeasure completeThreeGraphing treeOneK3
          completeThreeGraphing.graph.adjSet).toReal = 2 / 3 ∧
      matroidRank completeThreeGraphing completeThreeGraphing.graph.adjSet = 2 / 3 ∧
      (forestMinorizingMeasure completeThreeGraphing treeOneK3 treeTwoK3).toReal = 1 / 3 ∧
      (forestMinorizingMeasure completeThreeGraphing treeOneK3 treeTwoK3).toReal <
        matroidRank completeThreeGraphing treeTwoK3 := by
  obtain ⟨hB1, hB2, hr1, hr2, -, hri, -⟩ := strict_submod_matroidRank_completeThreeGraphing
  have hspan : spanSubgraph completeThreeGraphing treeOneK3 = Graphing.pathThreeGraph := by
    ext i j; rw [spanSubgraph_eq_edgeSubgraph completeThreeGraphing hB1, Graphing.edgeSubgraph_adj,
      treeOneK3_def, SimpleGraph.mem_adjSet]
  have htree : Graphing.pathThreeGraph.IsTree :=
    pathThreeGraph_eq_pathGraph_three ▸ isTree_pathGraph_add_one 2
  have hpart : compPartition completeThreeGraphing treeOneK3 =
      completeThreeGraphing.graph.reachableSetoid := by
    rw [compPartition_def, hspan, completeThreeGraphing_def, Graphing.ofFiniteGraph_graph]
    ext i j
    change Graphing.pathThreeGraph.Reachable i j ↔ (⊤ : SimpleGraph (Fin 3)).Reachable i j
    exact ⟨fun _ ↦ SimpleGraph.preconnected_top i j, fun _ ↦ htree.connected.preconnected i j⟩
  have hF : IsSpanningSubforest completeThreeGraphing treeOneK3 :=
    ⟨hB1, hspan ▸ htree.isAcyclic, hpart⟩
  have hhyp : IsHyperfinite (completeThreeGraphing.subgraphing treeOneK3 hF.isBorelEdgeSet) :=
    isHyperfinite_of_finite_components fun _ ↦ Set.toFinite _
  obtain ⟨-, hle, hadj_eq, -, hcharge⟩ :=
    forestMinorizingMeasure_le_and_eq_totalRank completeThreeGraphing hF hhyp
  have hrankE : matroidRank completeThreeGraphing completeThreeGraphing.graph.adjSet = 2 / 3 := by
    rw [← hF.matroidRank_eq_matroidRank_adjSet, hr1]
  have hval2 :
      (forestMinorizingMeasure completeThreeGraphing treeOneK3 treeTwoK3).toReal = 1 / 3 := by
    rw [forestMinorizingMeasure_toReal_eq_matroidRank_inter completeThreeGraphing hF hhyp hB2,
      Set.inter_comm, hri]
  exact ⟨hF, hhyp, hcharge, fun _ hX ↦ (hle hX).2, hadj_eq.trans hrankE, hrankE, hval2,
    by linarith⟩
end CompleteThreeSpanningTreeWitness

end Papers.arxiv_2311_03868
