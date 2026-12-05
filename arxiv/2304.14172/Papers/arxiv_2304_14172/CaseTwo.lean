module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Songling Shan, Gexin Yu, "A
   sufficient condition for a hypergraph to have a Berge-$k$-factor", arXiv:2304.14172,
   https://arxiv.org/abs/2304.14172v3. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_14172/README.md.
-/

public import Papers.arxiv_2304_14172.CaseTwoPartition
public import Papers.arxiv_2304_14172.CaseTwoHelpers

import Mathlib.Tactic.Linarith

/-!
# Case 2 (`k ≥ 2`): Upper Bounds on `|S_i|` and Elimination of Biased Barriers

Formalization under standard Lean axioms of Claims 3.4 and 3.5 and the Case 2 (`k ≥ 2`)
contradiction in Section 3 of *A sufficient condition for a hypergraph to have a Berge-$k$-factor*
(`arXiv:2304.14172v3`, by Yuping Gao, Songling Shan, and Gexin Yu):

- `claim1`: upper bound on `k * |S_1|` (Claim 3.4).
- `claim2`: upper bound on `k * |S_i|` for `i : Fin k` (Claim 3.5, stated for
  `i ∈ [2, k]` in `v3`).
- `case_two_contradiction`: no biased barrier exists for `k ≥ 2` when `G` has no isolated
  `X`-vertices, is `k`-`Y`-tough, admits a `Y`-cutset, and `k * |Y|` is even (yielding a
  `({0,2}, k)`-factor as in Theorem 1.1).
-/

public section

namespace Papers.arxiv_2304_14172

open SimpleGraph

section ClaimOne

variable {V : Type*}

private lemma eq_of_adj_B_of_odd [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    (heven : Even (k * Y.ncard)) {A B : Finset V} (hB : IsBiasedBarrier G X k A B)
    {D : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent}
    (hD : D ∈ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
      (A : Set V) (B : Set V))
    {v : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts}
    (hvD : v ∈ D.supp) {b₁ b₂ : V} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (h1 : G.Adj v.1 b₁) (h2 : G.Adj v.1 b₂) :
    b₁ = b₂ := by
  by_contra hne
  have hle1 := hB.ncard_neighborSet_inter_B_le_one_of_odd hXY hcov heven hD hvD
  have hsub : ({b₁, b₂} : Set V) ⊆ G.neighborSet v.1 ∩ (B : Set V) := by
    rintro w (rfl | rfl)
    · exact ⟨(G.mem_neighborSet v.1 _).mpr h1, hb₁⟩
    · exact ⟨(G.mem_neighborSet v.1 _).mpr h2, hb₂⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair hne] at hle
  omega

private lemma claim1_empty_B2_absurd [Finite V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Set V} [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ)
    {k : ℕ} (hk : 2 ≤ k) (htough : IsYTough G Y k)
    (heven : Even (k * Y.ncard)) {A B B₁ A₂ A₁₁ A₁₂ B₂ : Finset V}
    (hB : IsBiasedBarrier G X k A B) (hB₁ : B₁ ⊆ B)
    (hA₂ : A₂ = A.filter (· ∈ Y)) (hB₂ : B₂ = B \ B₁)
    (hA₁₁ : A₁₁ = (A.filter (· ∈ X)).filter (fun x ↦ ∃ b ∈ B₁, G.Adj x b))
    (hA₁₂ : A₁₂ = (A.filter (· ∈ X)) \ A₁₁)
    (hkB₁ : k * B₁.card ≤ A₁₁.card)
    (hB₂_emp : B₂ = ∅) : False := by
  classical
  have hBY : (B : Set V) ⊆ Y := hB.subset_Y hcov
  have hBB₁ : B = B₁ := Finset.Subset.antisymm
    (Finset.sdiff_eq_empty_iff_subset.mp (hB₂ ▸ hB₂_emp)) hB₁
  let A₁ := A.filter (· ∈ X)
  have hA₁_split : A₁.card = A₁₁.card + A₁₂.card := by
    have hsub : A₁₁ ⊆ A₁ := by rw [hA₁₁]; exact Finset.filter_subset _ _
    rw [hA₁₂, add_comm]
    exact (Finset.card_sdiff_add_card_eq_card hsub).symm
  have hAX_card : ((A : Set V) ∩ X).ncard = A₁.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [A₁]
  have hAY_card : ((A : Set V) ∩ Y).ncard = A₂.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [hA₂]
  have hA₁₂_noB : ∀ x ∈ A₁₂, x ∈ A ∧ x ∈ X ∧ Disjoint (G.neighborSet x) (B : Set V) := by
    intro x hx
    rw [hA₁₂, Finset.mem_sdiff, Finset.mem_filter] at hx
    refine ⟨hx.1.1, hx.1.2, Set.disjoint_left.mpr fun b hxb hbB ↦ ?_⟩
    have hnot := hx.2
    rw [hA₁₁, Finset.mem_filter, Finset.mem_filter] at hnot
    exact hnot ⟨hx.1, b, hBB₁ ▸ hbB, (G.mem_neighborSet x b).mp hxb⟩
  have hA₁₂_step : ∀ x ∈ A₁₂, ∃ y ∈ remVerts A B ∩ Y, G.Adj x y := by
    intro x hx
    obtain ⟨hxA, hxX, hdisj⟩ := hA₁₂_noB x hx
    have hce : G.crossEdgeCount {x} B ≤ 1 := by
      rw [SimpleGraph.crossEdgeCount_def, Finset.sum_singleton,
        Finset.sum_eq_zero fun b hbB ↦ by
          have hna : ¬ G.Adj x b := fun hxb ↦
            Set.disjoint_left.mp hdisj ((G.mem_neighborSet x b).mpr hxb) hbB
          simp [hna]]
      omega
    exact exists_adj_remVerts_Y_of_crossEdgeCount_le_one hXY hcov hB hxA hxX hce
  obtain ⟨U_A, hU_A_sub, hU_A_card, hU_A_cov⟩ := exists_cover_remVerts_Y_of_step hA₁₂_step
  let NFin := (Set.toFinite (nonSingletonOddComps G X k A B)).toFinset
  have hN_card : NFin.card = (nonSingletonOddComps G X k A B).ncard :=
    (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
  have heq6 := barrier_eq_six_lt_zero hXY hcov heven hB
  rw [hAX_card, hAY_card, hA₁_split, ← hN_card] at heq6
  let WFin : Finset V := A₂ ∪ B ∪ U_A
  let W : Set V := (WFin : Set V)
  have hWY : W ⊆ Y := by
    intro v hv
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hAB | hU
    · rcases Finset.mem_union.mp hAB with hA2 | hBv
      · rw [hA₂] at hA2; exact (Finset.mem_filter.mp hA2).2
      · exact hBY hBv
    · exact (hU_A_sub hU).2
  have hW_card : WFin.card ≤ A₂.card + B.card + A₁₂.card := by
    calc WFin.card ≤ (A₂ ∪ B).card + U_A.card := Finset.card_union_le _ _
      _ ≤ A₂.card + B.card + A₁₂.card := by have := Finset.card_union_le A₂ B; omega
  have hA_del : ∀ a ∈ A, a ∈ strongDeleteVerts G W := by
    intro a haA
    have haXY : a ∈ X ∨ a ∈ Y := by rw [← Set.mem_union, hcov]; exact Set.mem_univ _
    rcases haXY with haX | haY
    · have haA₁ : a ∈ A₁ := Finset.mem_filter.mpr ⟨haA, haX⟩
      by_cases ha11 : a ∈ A₁₁
      · rw [hA₁₁] at ha11
        obtain ⟨_, b, hbB₁, hab⟩ := Finset.mem_filter.mp ha11
        exact mem_strongDeleteVerts_iff.mpr (Or.inr ⟨b,
          Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ (hB₁ hbB₁))),
          hab.symm⟩)
      · have ha12 : a ∈ A₁₂ := by rw [hA₁₂]; exact Finset.mem_sdiff.mpr ⟨haA₁, ha11⟩
        obtain ⟨y, hyU, hay⟩ := hU_A_cov a ha12
        exact mem_strongDeleteVerts_iff.mpr (Or.inr ⟨y,
          Finset.mem_coe.mpr (Finset.mem_union_right _ hyU), hay.symm⟩)
    · refine mem_strongDeleteVerts_iff.mpr (Or.inl (Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))))
      rw [hA₂]; exact Finset.mem_filter.mpr ⟨haA, haY⟩
  let N₀ := NFin.filter (fun D ↦ Disjoint (compVerts D) U_A)
  have hN₀_card : NFin.card - A₁₂.card ≤ N₀.card := by
    have h1 := ncard_filter_disjoint_ge NFin compVerts U_A
      (fun _ _ _ _ hne ↦ disjoint_compVerts hne)
    have hfilter : (NFin.filter fun D ↦ Disjoint (compVerts D) U_A) = N₀ := by
      ext D; simp [N₀]
    rw [hfilter] at h1
    omega
  have hcomp : N₀.card ≤ strongDeleteCompCount G W := by
    have h := strongDeleteCompCount_ge_of_A_deleted hXY hcov heven hB (Finset.empty_subset B)
      hWY (by simp) hA_del
      (fun b hbB _ ↦ mem_strongDeleteVerts_iff.mpr (Or.inl
        (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hbB)))))
      (fun D _ ↦ ⟨D.nonempty_supp.some.1, fun _ _ _ s hs _ ↦ (Finset.notMem_empty s hs).elim⟩)
      N₀ (fun D hD ↦ (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hD).1)
      (fun D hD ↦ by
        rw [Finset.disjoint_coe]
        refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩,
          (Finset.mem_filter.mp hD).2⟩
        · refine Finset.disjoint_left.mpr fun v hvD hvA₂ ↦ ?_
          rw [hA₂] at hvA₂
          exact (mem_compVerts_iff.mp hvD).1.2 (Or.inl (Finset.mem_filter.mp hvA₂).1)
        · refine Finset.disjoint_left.mpr fun v hvD hvB ↦ ?_
          exact (mem_compVerts_iff.mp hvD).1.2 (Or.inr hvB))
      (fun _ _ _ _ s hs _ ↦ (Finset.notMem_empty s hs).elim)
    simpa using h
  by_cases hB_empty : B = ∅
  · subst hB_empty
    have hA_ne : A ≠ ∅ := fun hA_emp ↦ by
      subst hA_emp; exact not_isBiasedBarrier_empty_empty hXY hcov htough heven hB
    have hA12_A2_pos : 1 ≤ A₁₂.card + A₂.card := by
      obtain ⟨a, haA⟩ := Finset.nonempty_iff_ne_empty.mpr hA_ne
      have haXY : a ∈ X ∨ a ∈ Y := by rw [← Set.mem_union, hcov]; exact Set.mem_univ _
      rcases haXY with haX | haY
      · have ha12 : a ∈ A₁₂ := by
          rw [hA₁₂, hA₁₁]
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨haA, haX⟩, fun h ↦ ?_⟩
          obtain ⟨b, hbB₁, _⟩ := (Finset.mem_filter.mp h).2
          exact Finset.notMem_empty b (hB₁ hbB₁)
        exact Nat.le_add_right_of_le (Finset.card_pos.mpr ⟨a, ha12⟩)
      · have ha2 : a ∈ A₂ := by rw [hA₂]; exact Finset.mem_filter.mpr ⟨haA, haY⟩
        exact Nat.le_add_left_of_le (Finset.card_pos.mpr ⟨a, ha2⟩)
    have hN_ge : 2 * A₁₂.card + k * A₂.card + 1 ≤ NFin.card := by
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero,
        SimpleGraph.crossEdgeCount_empty_left, add_zero] at heq6
      have hcast : (2 * A₁₂.card + k * A₂.card : ℤ) < (NFin.card : ℤ) := by omega
      exact_mod_cast hcast
    have h2 : 2 ≤ NFin.card - A₁₂.card := by
      have : 2 * A₂.card ≤ k * A₂.card := Nat.mul_le_mul_right _ hk; omega
    have hle := mul_le_ncard_of_isYTough htough hWY h2 (hN₀_card.trans hcomp)
    rw [Set.ncard_coe_finset] at hle
    have hmul : k * A₁₂.card + k * A₂.card < k * (NFin.card - A₁₂.card) := by
      have hsub : A₁₂.card + A₂.card < NFin.card - A₁₂.card := by
        have : 2 * A₂.card ≤ k * A₂.card := Nat.mul_le_mul_right _ hk; omega
      calc k * A₁₂.card + k * A₂.card = k * (A₁₂.card + A₂.card) := by ring
        _ < k * (NFin.card - A₁₂.card) := Nat.mul_lt_mul_of_pos_left hsub (by omega)
    have : A₁₂.card ≤ k * A₁₂.card := Nat.le_mul_of_pos_left _ (by omega)
    have : A₂.card ≤ k * A₂.card := Nat.le_mul_of_pos_left _ (by omega)
    simp only [Finset.card_empty, add_zero] at hW_card
    omega
  · have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB_empty)
    have hkB1' : k * B.card ≤ A₁₁.card := hBB₁ ▸ hkB₁
    have hN_ge : k * B.card + 2 * A₁₂.card + k * A₂.card + 1 ≤ NFin.card := by
      have h1 : (k : ℤ) * (B.card : ℤ) ≤ (A₁₁.card : ℤ) := by exact_mod_cast hkB1'
      have hcast : (k * B.card + 2 * A₁₂.card + k * A₂.card : ℤ) < (NFin.card : ℤ) := by omega
      exact_mod_cast hcast
    have h2 : 2 ≤ NFin.card - A₁₂.card := by
      have : 2 * B.card ≤ k * B.card := Nat.mul_le_mul_right _ hk
      have : 2 * A₂.card ≤ k * A₂.card := Nat.mul_le_mul_right _ hk; omega
    have hle := mul_le_ncard_of_isYTough htough hWY h2 (hN₀_card.trans hcomp)
    rw [Set.ncard_coe_finset] at hle
    have hmul : k * B.card + k * A₁₂.card + k * A₂.card < k * (NFin.card - A₁₂.card) := by
      have hsub : B.card + A₁₂.card + A₂.card < NFin.card - A₁₂.card := by
        have : 2 * B.card ≤ k * B.card := Nat.mul_le_mul_right _ hk
        have : 2 * A₂.card ≤ k * A₂.card := Nat.mul_le_mul_right _ hk; omega
      calc k * B.card + k * A₁₂.card + k * A₂.card
          = k * (B.card + A₁₂.card + A₂.card) := by ring
        _ < k * (NFin.card - A₁₂.card) := Nat.mul_lt_mul_of_pos_left hsub (by omega)
    have : B.card ≤ k * B.card := Nat.le_mul_of_pos_left _ (by omega)
    have : A₁₂.card ≤ k * A₁₂.card := Nat.le_mul_of_pos_left _ (by omega)
    have : A₂.card ≤ k * A₂.card := Nat.le_mul_of_pos_left _ (by omega)
    omega

/-- Claim 3.4 (`\label{claim1}` of `arXiv:2304.14172v3`): upper bound on `k * |S_1|`. -/
theorem claim1 [Finite V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Set V} [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) (hno : NoIsolatedX G X)
    {k : ℕ} (hk : 2 ≤ k) (htough : IsYTough G Y k) (hcut : ∃ S, IsYCutset G Y S)
    (heven : Even (k * Y.ncard)) {A B B₁ A₂ A₁₁ A₁₂ B₂ : Finset V}
    (hB : IsBiasedBarrier G X k A B) (hB₁ : B₁ ⊆ B)
    (hA₂ : A₂ = A.filter (· ∈ Y)) (hB₂ : B₂ = B \ B₁)
    (hA₁₁ : A₁₁ = (A.filter (· ∈ X)).filter (fun x ↦ ∃ b ∈ B₁, G.Adj x b))
    (hA₁₂ : A₁₂ = (A.filter (· ∈ X)) \ A₁₁)
    (hkB₁ : k * B₁.card ≤ A₁₁.card)
    (sp : CaseTwoSplit G A₁₂ B₂ k) :
    (k : ℤ) * ((sp.S ⟨0, by omega⟩).card : ℤ) ≤
      (B₁.card : ℤ) + (A₂.card : ℤ) + ((sp.T 1).card : ℤ) +
        2 * ((C G A₁₂ B₂ sp.S ⟨0, by omega⟩).card : ℤ) +
        2 * ((Z G A₁₂ B₂).card : ℤ) +
        (G.crossEdgeCount (remNonSingletonVerts G X k A B) (sp.S ⟨0, by omega⟩) : ℤ) -
        ((nonSingletonOddComps G X k A B).ncard : ℤ) := by
  classical
  let i₀ : Fin k := ⟨0, by omega⟩
  let S₁ := sp.S i₀
  let T₁ := sp.T 1
  let C₁ := C G A₁₂ B₂ sp.S i₀
  let Z₀ := Z G A₁₂ B₂
  let A₁ := A.filter (· ∈ X)
  have hBY : (B : Set V) ⊆ Y := hB.subset_Y hcov
  have hB₂B : B₂ ⊆ B := by rw [hB₂]; exact Finset.sdiff_subset
  have hS₁B₂ : S₁ ⊆ B₂ := sp.S_subset_B₂ i₀
  have hS₁B : S₁ ⊆ B := hS₁B₂.trans hB₂B
  have hB_eq_union : B = B₁ ∪ B₂ := by
    rw [hB₂]; exact (Finset.union_sdiff_of_subset hB₁).symm
  have hB₂_eq_union : B₂ = S₁ ∪ T₁ := by
    have h1 : T₁ = B₂ \ S₁ := by
      change sp.T (i₀.1 + 1) = B₂ \ S₁; rw [sp.T_succ i₀, sp.T_zero]
    rw [h1]; exact (Finset.union_sdiff_of_subset hS₁B₂).symm
  have hA₁₂_props : ∀ x ∈ A₁₂, x ∈ A ∧ x ∈ X ∧ ∀ b ∈ B₁, ¬ G.Adj x b := by
    intro x hx
    rw [hA₁₂, Finset.mem_sdiff, Finset.mem_filter] at hx
    refine ⟨hx.1.1, hx.1.2, fun b hbB₁ hxb ↦ ?_⟩
    have hnot := hx.2
    rw [hA₁₁, Finset.mem_filter, Finset.mem_filter] at hnot
    exact hnot ⟨hx.1, b, hbB₁, hxb⟩
  have hZ_ce : ∀ x ∈ Z₀, x ∈ A ∧ x ∈ X ∧ G.crossEdgeCount {x} B = 0 := by
    intro x hx
    obtain ⟨hxA₁₂, hxZ⟩ := mem_Z_iff.mp hx
    obtain ⟨hxA, hxX, hnoB₁⟩ := hA₁₂_props x hxA₁₂
    refine ⟨hxA, hxX, ?_⟩
    rw [SimpleGraph.crossEdgeCount_def, Finset.sum_singleton,
      Finset.sum_eq_zero fun b hbB ↦ by
        rw [hB_eq_union, Finset.mem_union] at hbB
        rcases hbB with hbB₁ | hbB₂
        · simp [hnoB₁ b hbB₁]
        · have hna : ¬ G.Adj x b := fun hxb ↦
            Finset.notMem_empty b (hxZ ▸ Finset.mem_filter.mpr ⟨hbB₂, hxb⟩)
          simp [hna]]
  have hC₁_ce : ∀ x ∈ C₁, x ∈ A ∧ x ∈ X ∧ G.crossEdgeCount {x} B ≤ 1 := by
    intro x hx
    obtain ⟨hxA₁₂, y, _, hy_eq⟩ := mem_C_iff.mp hx
    obtain ⟨hxA, hxX, hnoB₁⟩ := hA₁₂_props x hxA₁₂
    refine ⟨hxA, hxX, ?_⟩
    have hdisjB : Disjoint B₁ B₂ := by rw [hB₂]; exact disjoint_sdiff_self_right
    have hle : G.crossEdgeCount {x} B ≤ (B₂.filter (fun z ↦ G.Adj x z)).card := by
      rw [SimpleGraph.crossEdgeCount_def, Finset.sum_singleton, Finset.card_filter,
        hB_eq_union, Finset.sum_union hdisjB,
        Finset.sum_eq_zero fun b hbB₁ ↦ by simp [hnoB₁ b hbB₁], zero_add]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      by_cases hxb : G.Adj x b <;> simp [hxb]
    rw [hy_eq, Finset.card_singleton] at hle
    omega
  obtain ⟨U₁, hU₁_sub, hU₁_card, hU₁_cov⟩ := exists_cover_remVerts_Y_of_step fun x hx ↦
    exists_adj_remVerts_Y_of_crossEdgeCount_le_one hXY hcov hB
      (hZ_ce x hx).1 (hZ_ce x hx).2.1 (by rw [(hZ_ce x hx).2.2]; omega)
  obtain ⟨U_C, hU_C_sub, hU_C_card, hU_C_cov⟩ := exists_cover_remVerts_Y_of_step fun x hx ↦
    exists_adj_remVerts_Y_of_crossEdgeCount_le_one hXY hcov hB
      (hC₁_ce x hx).1 (hC₁_ce x hx).2.1 (hC₁_ce x hx).2.2
  let U₁_star : Finset V := U₁ ∪ U_C
  have hU₁_sub_star : U₁ ⊆ U₁_star := Finset.subset_union_left
  have hU₁_star_sub : (U₁_star : Set V) ⊆ remVerts A B ∩ Y := by
    intro v hv
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with h1 | h2
    · exact hU₁_sub h1
    · exact hU_C_sub h2
  have hU₁_star_card : U₁_star.card ≤ C₁.card + Z₀.card := by
    have h := Finset.card_union_le U₁ U_C
    change U₁_star.card ≤ U₁.card + U_C.card at h
    omega
  let NFin := (Set.toFinite (nonSingletonOddComps G X k A B)).toFinset
  have hN_card : NFin.card = (nonSingletonOddComps G X k A B).ncard :=
    (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
  let N₁ := NFin.filter (fun D ↦ 1 ≤ G.crossEdgeCount (compVerts D) S₁)
  let N₂ := NFin.filter (fun D ↦ 2 ≤ G.crossEdgeCount (compVerts D) S₁)
  have hN₂_sub_N₁ : N₂ ⊆ N₁ := fun D hD ↦ by
    obtain ⟨hDN, h2⟩ := Finset.mem_filter.mp hD
    exact Finset.mem_filter.mpr ⟨hDN, by omega⟩
  have hN₁_sub_N : N₁ ⊆ NFin := Finset.filter_subset _ _
  have hex_WD : ∀ D ∈ NFin, ∃ W_D : Finset V, W_D ⊆ compVerts D ∧ (W_D : Set V) ⊆ Y ∧
      W_D.card ≤ G.crossEdgeCount (compVerts D) S₁ - 1 ∧
      ∃ x₀ : V, ∀ x ∈ compVerts D, x ∉ strongDeleteVerts G (W_D : Set V) →
        ∀ s ∈ S₁, G.Adj x s → x = x₀ := fun D hD ↦
    exists_comp_cut_at_most_one hXY hcov hB hS₁B ((Set.Finite.mem_toFinset _).mp hD)
  let WD : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent →
      Finset V := fun D ↦ if hD : D ∈ NFin then Classical.choose (hex_WD D hD) else ∅
  have hWD_sub : ∀ D ∈ NFin, WD D ⊆ compVerts D := fun D hD ↦ by
    dsimp only [WD]; split_ifs; exact (Classical.choose_spec (hex_WD D hD)).1
  have hWD_Y : ∀ D ∈ NFin, (WD D : Set V) ⊆ Y := fun D hD ↦ by
    dsimp only [WD]; split_ifs; exact (Classical.choose_spec (hex_WD D hD)).2.1
  have hWD_card : ∀ D ∈ NFin, (WD D).card ≤ G.crossEdgeCount (compVerts D) S₁ - 1 := fun D hD ↦ by
    dsimp only [WD]; split_ifs; exact (Classical.choose_spec (hex_WD D hD)).2.2.1
  have hWD_uniq : ∀ D ∈ NFin, ∃ x₀ : V, ∀ x ∈ compVerts D,
      x ∉ strongDeleteVerts G (WD D : Set V) → ∀ s ∈ S₁, G.Adj x s → x = x₀ := fun D hD ↦ by
    dsimp only [WD]; split_ifs; exact (Classical.choose_spec (hex_WD D hD)).2.2.2
  have hWD_sum : (∑ D ∈ N₂, (WD D).card) + N₁.card ≤
      G.crossEdgeCount (remNonSingletonVerts G X k A B) S₁ := by
    have hsplit : ∑ D ∈ N₁, G.crossEdgeCount (compVerts D) S₁ =
        (∑ D ∈ N₂, G.crossEdgeCount (compVerts D) S₁) +
          ∑ D ∈ N₁ \ N₂, G.crossEdgeCount (compVerts D) S₁ := by
      rw [add_comm]
      exact (Finset.sum_sdiff hN₂_sub_N₁).symm
    have h1 : (∑ D ∈ N₂, (WD D).card) + N₂.card ≤ ∑ D ∈ N₂, G.crossEdgeCount (compVerts D) S₁ := by
      have hcard_sum : N₂.card = ∑ _ ∈ N₂, (1 : ℕ) := by simp
      rw [hcard_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun D hD ↦ ?_
      have h2 := (Finset.mem_filter.mp hD).2
      have hc := hWD_card D (hN₁_sub_N (hN₂_sub_N₁ hD))
      omega
    have h2 : (N₁ \ N₂).card ≤ ∑ D ∈ N₁ \ N₂, G.crossEdgeCount (compVerts D) S₁ := by
      have hcard_sum : (N₁ \ N₂).card = ∑ _ ∈ N₁ \ N₂, (1 : ℕ) := by simp
      rw [hcard_sum]
      exact Finset.sum_le_sum fun D hD ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hD).1).2
    have h3 : ∑ D ∈ N₁, G.crossEdgeCount (compVerts D) S₁ ≤
        ∑ D ∈ NFin, G.crossEdgeCount (compVerts D) S₁ :=
      Finset.sum_le_sum_of_subset hN₁_sub_N
    have h4 : G.crossEdgeCount (remNonSingletonVerts G X k A B) S₁ =
        ∑ D ∈ NFin, G.crossEdgeCount (compVerts D) S₁ := by
      simpa [NFin] using
        crossEdgeCount_remNonSingletonVerts_eq_sum_of_subset_B hXY hcov heven hB hS₁B
    have h5 : (N₁ \ N₂).card + N₂.card = N₁.card := Finset.card_sdiff_add_card_eq_card hN₂_sub_N₁
    omega
  let WFin : Finset V := B₁ ∪ A₂ ∪ T₁ ∪ U₁_star ∪ N₂.biUnion WD
  let W : Set V := (WFin : Set V)
  have hWY : W ⊆ Y := by
    intro v hv
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with h1234 | h5
    · rcases Finset.mem_union.mp h1234 with h123 | h4
      · rcases Finset.mem_union.mp h123 with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact hBY (hB₁ h1)
          · rw [hA₂] at h2; exact (Finset.mem_filter.mp h2).2
        · have hT₁B₂ : T₁ ⊆ B₂ := by
            change sp.T (i₀.1 + 1) ⊆ B₂
            rw [sp.T_succ i₀, sp.T_zero]
            exact Finset.sdiff_subset
          exact hBY (hB₂B (hT₁B₂ h3))
      · exact (hU₁_star_sub h4).2
    · obtain ⟨D, hD, hvD⟩ := Finset.mem_biUnion.mp h5
      exact hWD_Y D (hN₁_sub_N (hN₂_sub_N₁ hD)) hvD
  have hW_card : WFin.card ≤ B₁.card + A₂.card + T₁.card + U₁_star.card +
      (G.crossEdgeCount (remNonSingletonVerts G X k A B) S₁ - N₁.card) := by
    have hbi : (N₂.biUnion WD).card ≤ ∑ D ∈ N₂, (WD D).card := Finset.card_biUnion_le
    have u1 := Finset.card_union_le (B₁ ∪ A₂ ∪ T₁ ∪ U₁_star) (N₂.biUnion WD)
    have u2 := Finset.card_union_le (B₁ ∪ A₂ ∪ T₁) U₁_star
    have u3 := Finset.card_union_le (B₁ ∪ A₂) T₁
    have u4 := Finset.card_union_le B₁ A₂
    dsimp only [WFin]
    omega
  have hS₁W_disj : Disjoint (S₁ : Set V) W := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    intro s hsS₁ hsW
    rcases Finset.mem_union.mp hsW with h1234 | h5
    · rcases Finset.mem_union.mp h1234 with h123 | h4
      · rcases Finset.mem_union.mp h123 with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · have hsB₂ := hS₁B₂ hsS₁; rw [hB₂] at hsB₂
            exact (Finset.mem_sdiff.mp hsB₂).2 h1
          · rw [hA₂] at h2
            exact Finset.disjoint_left.mp
              (isBarrier_iff.mp (isBiasedBarrier_def G X k A B ▸ hB).1).1
              (Finset.mem_filter.mp h2).1 (hS₁B hsS₁)
        · have h3' : s ∈ sp.T (i₀.1 + 1) := h3
          rw [sp.T_succ i₀] at h3'; exact (Finset.mem_sdiff.mp h3').2 hsS₁
      · exact (mem_remVerts_iff.mp (hU₁_star_sub h4).1).2 (hS₁B hsS₁)
    · obtain ⟨D, hD, hsD⟩ := Finset.mem_biUnion.mp h5
      exact (mem_compVerts_iff.mp (hWD_sub D (hN₁_sub_N (hN₂_sub_N₁ hD)) hsD)).1.2
        (Or.inr (hS₁B hsS₁))
  have hA_del : ∀ a ∈ A, a ∈ strongDeleteVerts G W := by
    intro a haA
    have haXY : a ∈ X ∨ a ∈ Y := by rw [← Set.mem_union, hcov]; exact Set.mem_univ _
    rcases haXY with haX | haY
    · have haA₁ : a ∈ A₁ := Finset.mem_filter.mpr ⟨haA, haX⟩
      by_cases ha11 : a ∈ A₁₁
      · rw [hA₁₁] at ha11
        obtain ⟨_, b, hbB₁, hab⟩ := Finset.mem_filter.mp ha11
        exact mem_strongDeleteVerts_iff.mpr (Or.inr ⟨b,
          Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ hbB₁)))), hab.symm⟩)
      · have ha12 : a ∈ A₁₂ := by rw [hA₁₂]; exact Finset.mem_sdiff.mpr ⟨haA₁, ha11⟩
        rw [← union_Z_biUnion_C_A₁_star G A₁₂ B₂ sp.S] at ha12
        rcases Finset.mem_union.mp ha12 with hZC | ha_star
        · rcases Finset.mem_union.mp hZC with haZ | haC
          · obtain ⟨y, hyU, hay⟩ := hU₁_cov a haZ
            exact mem_strongDeleteVerts_iff.mpr (Or.inr ⟨y,
              Finset.mem_coe.mpr (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_union_left _ hyU))), hay.symm⟩)
          · obtain ⟨j, _, haCj⟩ := Finset.mem_biUnion.mp haC
            obtain ⟨_, y, hySj, hy_eq⟩ := mem_C_iff.mp haCj
            have hay : G.Adj a y :=
              (Finset.mem_filter.mp (hy_eq ▸ Finset.mem_singleton_self y)).2
            by_cases hj0 : j = i₀
            · subst hj0
              obtain ⟨u, huU, hau⟩ := hU_C_cov a haCj
              exact mem_strongDeleteVerts_iff.mpr (Or.inr ⟨u,
                Finset.mem_coe.mpr (Finset.mem_union_left _
                  (Finset.mem_union_right _ (Finset.mem_union_right _ huU))), hau.symm⟩)
            · have hj1 : 1 ≤ j.1 := by have : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h); omega
              have hyT₁ : y ∈ T₁ :=
                sp.T_antitone_le hj1 (Nat.le_of_lt j.2) (sp.S_subset_T j hySj)
              exact mem_strongDeleteVerts_iff.mpr (Or.inr ⟨y,
                Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ hyT₁))), hay.symm⟩)
        · have h2 := two_le_card_filter_of_mem_A₁_star G A₁₂ B₂ sp.biUnion_S_eq ha_star
          have h0lt : i₀.1 + 1 < k := by dsimp only [i₀]; omega
          have hnot_sub := goodB2Subset_iff.mp (sp.S_good i₀ h0lt) a
            (mem_A₁_star_iff.mp ha_star).1 h2
          rw [Finset.not_subset] at hnot_sub
          obtain ⟨y, hyB₂, hyS₁⟩ := hnot_sub
          have hay : G.Adj a y := (Finset.mem_filter.mp hyB₂).2
          have hyT₁ : y ∈ T₁ := by
            change y ∈ sp.T (i₀.1 + 1); rw [sp.T_succ i₀, sp.T_zero]
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hyB₂).1, hyS₁⟩
          exact mem_strongDeleteVerts_iff.mpr (Or.inr ⟨y,
            Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ hyT₁))), hay.symm⟩)
    · refine mem_strongDeleteVerts_iff.mpr (Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))))))
      rw [hA₂]; exact Finset.mem_filter.mpr ⟨haA, haY⟩
  have hB_del : ∀ b ∈ B, b ∉ S₁ → b ∈ strongDeleteVerts G W := by
    intro b hbB hbS₁
    rw [hB_eq_union, hB₂_eq_union, Finset.mem_union, Finset.mem_union] at hbB
    rcases hbB with hbB₁ | hbS₁' | hbT₁
    · exact mem_strongDeleteVerts_iff.mpr (Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hbB₁))))))
    · exact absurd hbS₁' hbS₁
    · exact mem_strongDeleteVerts_iff.mpr (Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ hbT₁)))))
  have hD_uniq_W : ∀ D ∈ nonSingletonOddComps G X k A B,
      ∃ x₀ : V, ∀ x ∈ compVerts D, x ∉ strongDeleteVerts G W → ∀ s ∈ S₁, G.Adj x s → x = x₀ := by
    intro D hD
    have hDN : D ∈ NFin := (Set.Finite.mem_toFinset _).mpr hD
    obtain ⟨x₀, hx₀⟩ := hWD_uniq D hDN
    refine ⟨x₀, fun x hxD hxnot s hsS₁ hxs ↦ hx₀ x hxD (fun hxWD ↦ hxnot ?_) s hsS₁ hxs⟩
    by_cases hDN₂ : D ∈ N₂
    · rw [mem_strongDeleteVerts_iff] at hxWD ⊢
      rcases hxWD with h1 | ⟨w, hw, hwx⟩
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨D, hDN₂, Finset.mem_coe.mp h1⟩)))
      · exact Or.inr ⟨w, Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨D, hDN₂, Finset.mem_coe.mp hw⟩)), hwx⟩
    · have hlt2 : G.crossEdgeCount (compVerts D) S₁ < 2 := by
        by_contra hle
        exact hDN₂ (Finset.mem_filter.mpr ⟨hDN, not_lt.mp hle⟩)
      have hcard0 : (WD D).card = 0 := by have := hWD_card D hDN; omega
      rw [Finset.card_eq_zero.mp hcard0, Finset.coe_empty, strongDeleteVerts_empty] at hxWD
      exact absurd hxWD (Set.notMem_empty x)
  have hD_one : ∀ D ∈ nonSingletonOddComps G X k A B,
      ∃ s₀ : V, ∀ x ∈ compVerts D, x ∉ strongDeleteVerts G W → ∀ s ∈ S₁, G.Adj x s → s = s₀ := by
    intro D hD
    obtain ⟨x₀, hx₀⟩ := hD_uniq_W D hD
    by_cases hex : ∃ x ∈ compVerts D, x ∉ strongDeleteVerts G W ∧ ∃ s ∈ S₁, G.Adj x s
    · obtain ⟨x₁, hx₁D, hx₁not, s₀, hs₀S₁, hx₁s₀⟩ := hex
      have hx₁_eq : x₁ = x₀ := hx₀ x₁ hx₁D hx₁not s₀ hs₀S₁ hx₁s₀
      subst hx₁_eq
      obtain ⟨_, hx₁Supp⟩ := mem_compVerts_iff.mp hx₁D
      refine ⟨s₀, fun x hxD hxnot s hsS₁ hxs ↦ ?_⟩
      have hx_eq : x = x₁ := hx₀ x hxD hxnot s hsS₁ hxs
      subst hx_eq
      exact eq_of_adj_B_of_odd hXY hcov heven hB (mem_nonSingletonOddComps_iff.mp hD).1
        hx₁Supp (hS₁B hsS₁) (hS₁B hs₀S₁) hxs hx₁s₀
    · push Not at hex
      exact ⟨D.nonempty_supp.some.1, fun x hxD hxnot s hsS₁ hxs ↦
        absurd hxs (hex x hxD hxnot s hsS₁)⟩
  let N₀ := (NFin \ N₁).filter (fun D ↦ Disjoint (compVerts D) U₁_star)
  have hN₀_card : NFin.card - N₁.card - U₁_star.card ≤ N₀.card := by
    have h1 := ncard_filter_disjoint_ge (NFin \ N₁) compVerts U₁_star
      (fun _ _ _ _ hne ↦ disjoint_compVerts hne)
    rw [Finset.card_sdiff_of_subset hN₁_sub_N] at h1
    exact h1
  have hcomp_ge : S₁.card + (NFin.card - N₁.card - U₁_star.card) ≤ strongDeleteCompCount G W := by
    refine le_trans (Nat.add_le_add_left hN₀_card _) ?_
    refine strongDeleteCompCount_ge_of_A_deleted hXY hcov heven hB hS₁B hWY hS₁W_disj
      hA_del hB_del hD_one N₀
      (fun D hD ↦
        (Set.Finite.mem_toFinset _).mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hD).1).1)
      (fun D hD ↦ by
        rw [Finset.disjoint_coe]
        refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_,
          (Finset.mem_filter.mp hD).2⟩, ?_⟩
        · refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
          · refine Finset.disjoint_left.mpr fun v hvD hvB₁ ↦ ?_
            exact (mem_compVerts_iff.mp hvD).1.2 (Or.inr (hB₁ hvB₁))
          · refine Finset.disjoint_left.mpr fun v hvD hvA₂ ↦ ?_
            rw [hA₂] at hvA₂
            exact (mem_compVerts_iff.mp hvD).1.2 (Or.inl (Finset.mem_filter.mp hvA₂).1)
          · refine Finset.disjoint_left.mpr fun v hvD hvT₁ ↦ ?_
            have hT₁B₂ : T₁ ⊆ B₂ := by
              change sp.T (i₀.1 + 1) ⊆ B₂; rw [sp.T_succ i₀, sp.T_zero]; exact Finset.sdiff_subset
            exact (mem_compVerts_iff.mp hvD).1.2 (Or.inr (hB₂B (hT₁B₂ hvT₁)))
        · rw [Finset.disjoint_biUnion_right]
          intro D' hD'
          have hne : D ≠ D' := fun heq ↦
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hD).1).2 (heq ▸ hN₂_sub_N₁ hD')
          exact (disjoint_compVerts hne).mono_right (hWD_sub D' (hN₁_sub_N (hN₂_sub_N₁ hD'))))
      (fun D hD x hxD s hsS₁ hxs ↦ by
        have hDN : D ∈ NFin := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hD).1).1
        have hnotN₁ : D ∉ N₁ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hD).1).2
        have hce0 : G.crossEdgeCount (compVerts D) S₁ = 0 := by
          by_contra hne0; exact hnotN₁ (Finset.mem_filter.mpr ⟨hDN, by omega⟩)
        rw [SimpleGraph.crossEdgeCount_def] at hce0
        have h1 := Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp hce0 x hxD) s hsS₁
        simp only [hxs, ↓reduceIte] at h1; omega)
  by_cases h2comp : 2 ≤ strongDeleteCompCount G W
  · have hle : k * (S₁.card + (NFin.card - N₁.card - U₁_star.card)) ≤ WFin.card := by
      have h1 := (Nat.mul_le_mul_left k hcomp_ge).trans
        (mul_le_ncard_of_isYTough (m := strongDeleteCompCount G W) htough hWY h2comp le_rfl)
      rwa [show W = (WFin : Set V) from rfl, Set.ncard_coe_finset] at h1
    have hk_mul : 2 * (NFin.card - N₁.card - U₁_star.card) ≤
        k * (NFin.card - N₁.card - U₁_star.card) := Nat.mul_le_mul_right _ hk
    have hN₁_le_ce : N₁.card ≤ G.crossEdgeCount (remNonSingletonVerts G X k A B) S₁ := by omega
    have hZ1 : (k : ℤ) * ((S₁.card : ℤ) + ((NFin.card - N₁.card - U₁_star.card : ℕ) : ℤ)) ≤
        (WFin.card : ℤ) := by exact_mod_cast hle
    have hZ2 : (WFin.card : ℤ) ≤ (B₁.card : ℤ) + (A₂.card : ℤ) + (T₁.card : ℤ) +
        (U₁_star.card : ℤ) +
        ((G.crossEdgeCount (remNonSingletonVerts G X k A B) S₁ : ℤ) - (N₁.card : ℤ)) := by
      have hcast : (WFin.card : ℤ) ≤ (B₁.card : ℤ) + (A₂.card : ℤ) + (T₁.card : ℤ) +
          (U₁_star.card : ℤ) +
          ((G.crossEdgeCount (remNonSingletonVerts G X k A B) S₁ - N₁.card : ℕ) : ℤ) := by
        exact_mod_cast hW_card
      have hsub : ((G.crossEdgeCount (remNonSingletonVerts G X k A B) S₁ - N₁.card : ℕ) : ℤ) =
          (G.crossEdgeCount (remNonSingletonVerts G X k A B) S₁ : ℤ) - (N₁.card : ℤ) :=
        Int.ofNat_sub hN₁_le_ce
      omega
    have hZ3 : (U₁_star.card : ℤ) ≤ (C₁.card : ℤ) + (Z₀.card : ℤ) := by exact_mod_cast hU₁_star_card
    have hZ4 : ((NFin.card : ℤ) - (N₁.card : ℤ) - (U₁_star.card : ℤ)) ≤
        ((NFin.card - N₁.card - U₁_star.card : ℕ) : ℤ) := by omega
    have hZ5 : (2 : ℤ) * ((NFin.card - N₁.card - U₁_star.card : ℕ) : ℤ) ≤
        (k : ℤ) * ((NFin.card - N₁.card - U₁_star.card : ℕ) : ℤ) := by exact_mod_cast hk_mul
    rw [mul_add] at hZ1
    rw [← hN_card]; dsimp only [S₁, T₁, C₁, Z₀, i₀] at hZ1 hZ2 hZ3 hZ4 hZ5 ⊢; omega
  · have hcomp_le1 : strongDeleteCompCount G W ≤ 1 := by omega
    have hB₂_ne : B₂ ≠ ∅ := fun hB₂_emp ↦
      claim1_empty_B2_absurd hXY hcov hk htough heven hB hB₁ hA₂ hB₂ hA₁₁ hA₁₂ hkB₁ hB₂_emp
    have hS₁_ne : S₁ ≠ ∅ := by
      intro hS₁_emp
      have hT₁_eq : T₁ = B₂ := by
        change sp.T (i₀.1 + 1) = B₂; rw [sp.T_succ i₀, sp.T_zero]
        have hS₁' : sp.S i₀ = ∅ := hS₁_emp
        rw [hS₁', Finset.sdiff_empty]
      obtain ⟨v, hvB₂⟩ := Finset.nonempty_iff_ne_empty.mpr hB₂_ne
      have h0lt : i₀.1 + 1 < k := by dsimp only [i₀]; omega
      have hvT₁ : v ∈ sp.T (i₀.1 + 1) := by rwa [← hT₁_eq] at hvB₂
      rcases sp.T_maximality i₀ h0lt v hvT₁ with ⟨x, _, h2, _, hsub⟩
      have hle1 : (B₂.filter (fun y ↦ G.Adj x y)).card ≤ 1 := by
        have hS₁' : sp.S i₀ = ∅ := hS₁_emp
        have hsub' : B₂.filter (fun y ↦ G.Adj x y) ⊆ ({v} : Finset V) := by
          simpa [hS₁'] using hsub
        exact (Finset.card_le_card hsub').trans_eq (Finset.card_singleton v)
      omega
    have hS₁_card1 : S₁.card = 1 := by
      have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS₁_ne); omega
    obtain ⟨s₁, hs₁_eq⟩ := Finset.card_eq_one.mp hS₁_card1
    have hs₁S₁ : s₁ ∈ S₁ := hs₁_eq ▸ Finset.mem_singleton_self s₁
    have hdiff_le : NFin.card - N₁.card ≤ U₁_star.card := by omega
    by_contra hnot
    push Not at hnot
    have hN₁_le_ce : N₁.card ≤ G.crossEdgeCount (remNonSingletonVerts G X k A B) S₁ := by omega
    have hW_lt_k : WFin.card ≤ k - 1 := by
      have h1 : (WFin.card : ℤ) ≤ (B₁.card : ℤ) + (A₂.card : ℤ) + (T₁.card : ℤ) +
          (U₁_star.card : ℤ) +
          ((G.crossEdgeCount (remNonSingletonVerts G X k A B) S₁ : ℤ) - (N₁.card : ℤ)) := by
        have hcast : (WFin.card : ℤ) ≤ (B₁.card : ℤ) + (A₂.card : ℤ) + (T₁.card : ℤ) +
            (U₁_star.card : ℤ) +
            ((G.crossEdgeCount (remNonSingletonVerts G X k A B) S₁ - N₁.card : ℕ) : ℤ) := by
          exact_mod_cast hW_card
        have hsub : ((G.crossEdgeCount (remNonSingletonVerts G X k A B) S₁ - N₁.card : ℕ) : ℤ) =
            (G.crossEdgeCount (remNonSingletonVerts G X k A B) S₁ : ℤ) - (N₁.card : ℤ) :=
          Int.ofNat_sub hN₁_le_ce
        omega
      have h2 : (U₁_star.card : ℤ) ≤ (C₁.card : ℤ) + (Z₀.card : ℤ) := by
        exact_mod_cast hU₁_star_card
      have h3 : (NFin.card : ℤ) - (N₁.card : ℤ) ≤ (U₁_star.card : ℤ) := by omega
      have hS₁Z : ((sp.S i₀).card : ℤ) = 1 := by exact_mod_cast hS₁_card1
      rw [← hN_card] at hnot
      rw [hS₁Z, mul_one] at hnot
      dsimp only [S₁, T₁, C₁, Z₀, i₀] at h1 h2 h3 hS₁Z hnot ⊢; omega
    let W'Fin : Finset V := A₂ ∪ B ∪ U₁
    let W' : Set V := (W'Fin : Set V)
    have hW'Y : W' ⊆ Y := by
      intro v hv
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hAB | hU
      · rcases Finset.mem_union.mp hAB with hA2 | hBv
        · rw [hA₂] at hA2; exact (Finset.mem_filter.mp hA2).2
        · exact hBY hBv
      · exact (hU₁_sub hU).2
    have hW'_sub : W'Fin ⊆ insert s₁ WFin := by
      intro v hv
      rcases Finset.mem_union.mp hv with hAB | hU
      · rcases Finset.mem_union.mp hAB with hA2 | hBv
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ hA2))))
        · rw [hB_eq_union, hB₂_eq_union, hs₁_eq, Finset.mem_union, Finset.mem_union,
            Finset.mem_singleton] at hBv
          rcases hBv with hb1 | hvs₁ | ht1
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _ hb1))))
          · exact hvs₁ ▸ Finset.mem_insert_self s₁ WFin
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ ht1)))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_union_right _ (hU₁_sub_star hU)))
    have hW'_card : W'Fin.card ≤ k := by
      have h1 := (Finset.card_le_card hW'_sub).trans (Finset.card_insert_le s₁ WFin); omega
    have hA_del' : ∀ a ∈ A, a ∈ strongDeleteVerts G W' := by
      intro a haA
      have haXY : a ∈ X ∨ a ∈ Y := by rw [← Set.mem_union, hcov]; exact Set.mem_univ _
      rcases haXY with haX | haY
      · have haA₁ : a ∈ A₁ := Finset.mem_filter.mpr ⟨haA, haX⟩
        by_cases ha11 : a ∈ A₁₁
        · rw [hA₁₁] at ha11
          obtain ⟨_, b, hbB₁, hab⟩ := Finset.mem_filter.mp ha11
          exact mem_strongDeleteVerts_iff.mpr (Or.inr ⟨b,
            Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ (hB₁ hbB₁))),
            hab.symm⟩)
        · have ha12 : a ∈ A₁₂ := by rw [hA₁₂]; exact Finset.mem_sdiff.mpr ⟨haA₁, ha11⟩
          by_cases haZ : a ∈ Z₀
          · obtain ⟨y, hyU, hay⟩ := hU₁_cov a haZ
            exact mem_strongDeleteVerts_iff.mpr (Or.inr ⟨y,
              Finset.mem_coe.mpr (Finset.mem_union_right _ hyU), hay.symm⟩)
          · have hne_emp : (B₂.filter (fun y ↦ G.Adj a y)).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]; intro hemp; exact haZ (mem_Z_iff.mpr ⟨ha12, hemp⟩)
            obtain ⟨b, hb⟩ := hne_emp
            exact mem_strongDeleteVerts_iff.mpr (Or.inr ⟨b,
              Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
                (hB₂B (Finset.mem_filter.mp hb).1))), (Finset.mem_filter.mp hb).2.symm⟩)
      · refine mem_strongDeleteVerts_iff.mpr (Or.inl (Finset.mem_coe.mpr
          (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))))
        rw [hA₂]; exact Finset.mem_filter.mpr ⟨haA, haY⟩
    let N₀' := NFin.filter (fun D ↦ Disjoint (compVerts D) U₁)
    have hN₀'_card : NFin.card - Z₀.card ≤ N₀'.card := by
      have h1 := ncard_filter_disjoint_ge NFin compVerts U₁
        (fun _ _ _ _ hne ↦ disjoint_compVerts hne)
      exact (Nat.sub_le_sub_left hU₁_card NFin.card).trans h1
    have hcomp' : N₀'.card ≤ strongDeleteCompCount G W' := by
      have h := strongDeleteCompCount_ge_of_A_deleted hXY hcov heven hB (Finset.empty_subset B)
        hW'Y (by simp) hA_del'
        (fun b hbB _ ↦ mem_strongDeleteVerts_iff.mpr (Or.inl
          (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hbB)))))
        (fun D _ ↦ ⟨D.nonempty_supp.some.1, fun _ _ _ s hs _ ↦ (Finset.notMem_empty s hs).elim⟩)
        N₀' (fun D hD ↦ (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hD).1)
        (fun D hD ↦ by
          rw [Finset.disjoint_coe]
          refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, ?_⟩,
            (Finset.mem_filter.mp hD).2⟩
          · refine Finset.disjoint_left.mpr fun v hvD hvA₂ ↦ ?_
            rw [hA₂] at hvA₂
            exact (mem_compVerts_iff.mp hvD).1.2 (Or.inl (Finset.mem_filter.mp hvA₂).1)
          · refine Finset.disjoint_left.mpr fun v hvD hvB ↦ ?_
            exact (mem_compVerts_iff.mp hvD).1.2 (Or.inr hvB))
        (fun _ _ _ _ s hs _ ↦ (Finset.notMem_empty s hs).elim)
      simpa using h
    have h2Z₀ : 2 * Z₀.card ≤ NFin.card := by
      have hZ_sub : (Z₀ : Set V) ⊆ (A : Set V) ∩ X := fun z hz ↦
        ⟨(hZ_ce z (Finset.mem_coe.mp hz)).1, (hZ_ce z (Finset.mem_coe.mp hz)).2.1⟩
      have hZ_disj : ∀ z ∈ Z₀, Disjoint (G.neighborSet z) (B : Set V) := by
        intro z hz; rw [Set.disjoint_left]; intro b hzb hbB
        have hce0 := (hZ_ce z hz).2.2
        rw [SimpleGraph.crossEdgeCount_eq_sum, Finset.sum_singleton] at hce0
        have h1 : (if G.Adj z b then 1 else 0) ≤ ∑ w ∈ B, if G.Adj z w then 1 else 0 :=
          Finset.single_le_sum (f := fun w ↦ if G.Adj z w then 1 else 0)
            (fun _ _ ↦ Nat.zero_le _) hbB
        have hadj : G.Adj z b := (G.mem_neighborSet z b).mp hzb
        simp only [hadj, ↓reduceIte] at h1; omega
      rw [hN_card]
      exact (hB.two_mul_le_barrierH hZ_sub hZ_disj).trans
        (barrierH_le_nonSingletonOddComps hXY (fun _ h ↦ (hZ_sub h).2) hZ_disj)
    have hNZ_le1 : NFin.card - Z₀.card ≤ 1 := by
      by_contra hgt1
      have h2 : 2 ≤ NFin.card - Z₀.card := by omega
      have hle := mul_le_ncard_of_isYTough htough hW'Y h2 (hN₀'_card.trans hcomp')
      rw [Set.ncard_coe_finset] at hle
      have : k * 2 ≤ k * (NFin.card - Z₀.card) := Nat.mul_le_mul_left k h2; omega
    have hN_le2 : NFin.card ≤ 2 := by omega
    have hex_wstar : ∀ D ∈ N₁, ∃ y ∈ compVerts D, y ∈ Y ∧
        ∀ x ∈ compVerts D, x ∉ strongDeleteVerts G W → G.Adj x s₁ → G.Adj y x := by
      intro D hD
      have hDN : D ∈ NFin := hN₁_sub_N hD
      by_cases hex_x : ∃ x ∈ compVerts D, x ∉ strongDeleteVerts G W ∧ G.Adj x s₁
      · obtain ⟨x₀, hx₀D, hx₀not, hx₀s₁⟩ := hex_x
        obtain ⟨_, hx₀Supp⟩ := mem_compVerts_iff.mp hx₀D
        have hneB : (G.neighborSet x₀ ∩ (B : Set V)).Nonempty :=
          ⟨s₁, (G.mem_neighborSet x₀ s₁).mpr hx₀s₁, hS₁B hs₁S₁⟩
        obtain ⟨_, w, hwSupp, hwY, hx₀w⟩ :=
          nonSingletonOddComps_mem_X_and_exists_Y_neighbor hXY hcov hB
            ((Set.Finite.mem_toFinset _).mp hDN) hx₀Supp hneB
        obtain ⟨x_uniq, hx_uniq⟩ := hD_uniq_W D ((Set.Finite.mem_toFinset _).mp hDN)
        have hx₀_eq : x₀ = x_uniq := hx_uniq x₀ hx₀D hx₀not s₁ hs₁S₁ hx₀s₁
        refine ⟨w.1, mem_compVerts_iff.mpr ⟨w.2, hwSupp⟩, hwY, fun x hxD hxnot hxs₁ ↦ ?_⟩
        have hx_eq : x = x₀ := (hx_uniq x hxD hxnot s₁ hs₁S₁ hxs₁).trans hx₀_eq.symm
        exact hx_eq ▸ hx₀w.symm
      · push Not at hex_x
        obtain ⟨w, hwSupp, hwY⟩ :=
          exists_mem_Y_of_mem_nonSingletonOddComps hXY hcov ((Set.Finite.mem_toFinset _).mp hDN)
        exact ⟨w.1, mem_compVerts_iff.mpr ⟨w.2, hwSupp⟩, hwY,
          fun x hxD hxnot hxs₁ ↦ absurd hxs₁ (hex_x x hxD hxnot)⟩
    let f_star :
        ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent → V :=
      fun D ↦ if hD : D ∈ N₁ then Classical.choose (hex_wstar D hD) else D.nonempty_supp.some.1
    let W_star : Finset V := N₁.image f_star
    have hW_star_card : W_star.card ≤ N₁.card := Finset.card_image_le
    have hW_star_sub : ∀ w ∈ W_star, ∃ D ∈ N₁, w ∈ compVerts D ∧ w ∈ Y := by
      intro w hw
      obtain ⟨D, hDN₁, rfl⟩ := Finset.mem_image.mp hw
      dsimp only [f_star]; split_ifs
      have hspec := Classical.choose_spec (hex_wstar D hDN₁)
      exact ⟨D, hDN₁, hspec.1, hspec.2.1⟩
    let W''Fin : Finset V := WFin ∪ W_star
    let W'' : Set V := (W''Fin : Set V)
    have hW''Y : W'' ⊆ Y := by
      intro v hv
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with h1 | h2
      · exact hWY h1
      · obtain ⟨_, _, _, hvY⟩ := hW_star_sub v h2; exact hvY
    have hW''_card : W''Fin.card ≤ k + 1 := by
      have h1 : W''Fin.card ≤ WFin.card + W_star.card := Finset.card_union_le WFin W_star
      have h2 : N₁.card ≤ NFin.card := Finset.card_le_card hN₁_sub_N
      omega
    have hS₁W''_disj : Disjoint (S₁ : Set V) W'' := by
      rw [Finset.disjoint_coe, Finset.disjoint_left]
      intro s hsS₁ hsW''
      rcases Finset.mem_union.mp hsW'' with h1 | h2
      · exact Finset.disjoint_left.mp (Finset.disjoint_coe.mp hS₁W_disj) hsS₁ h1
      · obtain ⟨D, _, hsD, _⟩ := hW_star_sub s h2
        exact (mem_compVerts_iff.mp hsD).1.2 (Or.inr (hS₁B hsS₁))
    have hY_ge := two_mul_add_two_le_ncard_Y_of_exists_isYCutset hXY hcov hno htough hcut
    have hYW''_ge : 2 ≤ (Y \ W'').ncard := by
      have hadd := Set.ncard_sdiff_add_ncard_of_subset hW''Y (Set.toFinite Y)
      rw [Set.ncard_coe_finset] at hadd; omega
    have hex_y₂ : ∃ y₂ ∈ Y \ W'', y₂ ≠ s₁ := by
      by_contra hall; push Not at hall
      have hsub : Y \ W'' ⊆ ({s₁} : Set V) := fun y hy ↦ Set.mem_singleton_iff.mpr (hall y hy)
      have hle1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_singleton s₁)
      omega
    obtain ⟨y₂, ⟨hy₂Y, hy₂W''⟩, hy₂s₁⟩ := hex_y₂
    have h_sub_sd : strongDeleteVerts G W ⊆ strongDeleteVerts G W'' := by
      intro v hv; rw [mem_strongDeleteVerts_iff] at hv ⊢
      rcases hv with h1 | ⟨w, hw, hvw⟩
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ h1))
      · exact Or.inr ⟨w, Finset.mem_coe.mpr (Finset.mem_union_left _ hw), hvw⟩
    have h2_comp'' : 2 ≤ strongDeleteCompCount G W'' := by
      refine (strongDeleteCompCount_ge_Si hXY hcov heven hB hS₁B hW''Y hS₁W''_disj
        (fun a haA haY ↦ Finset.mem_coe.mpr (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (hA₂ ▸ Finset.mem_filter.mpr ⟨haA, haY⟩)))))))
        (fun s _ a haA _ ↦ h_sub_sd (hA_del a haA))
        (fun D hDS₁ x hxD s hsS₁ hxs ↦ ?_)).2 s₁ y₂ hs₁_eq hy₂Y hy₂W'' hy₂s₁
      have hs_eq : s = s₁ := Finset.mem_singleton.mp (hs₁_eq ▸ hsS₁)
      subst hs_eq
      by_cases hDodd : D ∈ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
          (A : Set V) (B : Set V)
      · have hDN : D ∈ NFin :=
          (Set.Finite.mem_toFinset _).mpr (mem_nonSingletonOddComps_iff.mpr ⟨hDodd, hDS₁⟩)
        have hDN₁ : D ∈ N₁ := by
          refine Finset.mem_filter.mpr ⟨hDN, ?_⟩
          have h1 : 1 ≤ G.crossEdgeCount {x} S₁ := by
            rw [SimpleGraph.crossEdgeCount_eq_sum, Finset.sum_singleton]
            have hle : (if G.Adj x s then 1 else 0) ≤
                ∑ w ∈ S₁, if G.Adj x w then 1 else 0 :=
              Finset.single_le_sum (f := fun w ↦ if G.Adj x w then 1 else 0)
                (fun _ _ ↦ Nat.zero_le _) hsS₁
            simpa only [hxs, ↓reduceIte] using hle
          have h2 : G.crossEdgeCount {x} S₁ ≤ G.crossEdgeCount (compVerts D) S₁ := by
            rw [SimpleGraph.crossEdgeCount_eq_sum, Finset.sum_singleton,
              SimpleGraph.crossEdgeCount_eq_sum]
            exact Finset.single_le_sum (f := fun u ↦ ∑ w ∈ S₁, if G.Adj u w then 1 else 0)
              (fun _ _ ↦ Nat.zero_le _) hxD
          omega
        by_cases hxW : x ∈ strongDeleteVerts G W
        · exact h_sub_sd hxW
        · have hspec := Classical.choose_spec (hex_wstar D hDN₁)
          have hfw : f_star D ∈ W_star := Finset.mem_image_of_mem f_star hDN₁
          have hadj : G.Adj (f_star D) x := by
            dsimp only [f_star]; split_ifs; exact hspec.2.2 x hxD hxW hxs
          exact mem_strongDeleteVerts_iff.mpr
            (Or.inr ⟨f_star D, Finset.mem_coe.mpr (Finset.mem_union_right _ hfw), hadj⟩)
      · obtain ⟨_, hxSupp⟩ := mem_compVerts_iff.mp hxD
        exact absurd (hS₁B hsS₁) (Set.disjoint_left.mp
          (hB.disjoint_neighborSet_B_of_even hXY hcov heven hDodd hxSupp)
          ((G.mem_neighborSet x s).mpr hxs))
    have hle := mul_le_ncard_of_isYTough htough hW''Y le_rfl h2_comp''
    rw [Set.ncard_coe_finset] at hle; omega

end ClaimOne

section ClaimTwo

variable {V : Type*}

/-- Claim 3.5 (`\label{claim2}` of `arXiv:2304.14172v3`, stated for `i ∈ [2, k]` and proved for
all `i : Fin k`): upper bound on `k * |S_i|`. -/
theorem claim2 [Finite V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Set V} [DecidablePred (· ∈ X)] [DecidablePred (· ∈ Y)]
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) (hno : NoIsolatedX G X)
    {k : ℕ} (hk : 2 ≤ k) (htough : IsYTough G Y k) (hcut : ∃ S, IsYCutset G Y S)
    (heven : Even (k * Y.ncard)) {A B B₁ A₂ A₁₁ A₁₂ B₂ : Finset V}
    (hB : IsBiasedBarrier G X k A B) (hB₁ : B₁ ⊆ B)
    (hA₂ : A₂ = A.filter (· ∈ Y)) (hB₂ : B₂ = B \ B₁)
    (hA₁₁ : A₁₁ = (A.filter (· ∈ X)).filter (fun x ↦ ∃ b ∈ B₁, G.Adj x b))
    (hA₁₂ : A₁₂ = (A.filter (· ∈ X)) \ A₁₁)
    (hdeg : ∀ y ∈ B₂, (A₁₂.filter (fun x ↦ G.Adj y x)).card ≤ k - 1)
    (sp : CaseTwoSplit G A₁₂ B₂ k) (i : Fin k) :
    (k : ℤ) * ((sp.S i).card : ℤ) ≤
      (B₁.card : ℤ) + (A₂.card : ℤ) + ((C G A₁₂ B₂ sp.S i).card : ℤ) +
        ((sp.T (i.1 + 1)).card : ℤ) + ((A₁_star_i G A₁₂ B₂ sp.S i).card : ℤ) +
        (G.crossEdgeCount (sp.S i) (remNonSingletonVerts G X k A B) : ℤ) := by
  classical
  let Si := sp.S i
  by_cases hSi_emp : Si = ∅
  · dsimp only [Si] at hSi_emp; rw [hSi_emp, Finset.card_empty, Nat.cast_zero, mul_zero]; positivity
  · let Ci := C G A₁₂ B₂ sp.S i
    let Ti := sp.T (i.1 + 1)
    let Ai_star := A₁_star_i G A₁₂ B₂ sp.S i
    let A₁ := A.filter (· ∈ X)
    have hBY : (B : Set V) ⊆ Y := hB.subset_Y hcov
    have hB₂B : B₂ ⊆ B := by rw [hB₂]; exact Finset.sdiff_subset
    have hSiB₂ : Si ⊆ B₂ := sp.S_subset_B₂ i
    have hSiB : Si ⊆ B := hSiB₂.trans hB₂B
    have hB_eq_union : B = B₁ ∪ B₂ := by
      rw [hB₂]; exact (Finset.union_sdiff_of_subset hB₁).symm
    have hA₁₂_props : ∀ x ∈ A₁₂, x ∈ A ∧ x ∈ X ∧ ∀ b ∈ B₁, ¬ G.Adj x b := by
      intro x hx
      rw [hA₁₂, Finset.mem_sdiff, Finset.mem_filter] at hx
      refine ⟨hx.1.1, hx.1.2, fun b hbB₁ hxb ↦ ?_⟩
      have hnot := hx.2
      rw [hA₁₁, Finset.mem_filter, Finset.mem_filter] at hnot
      exact hnot ⟨hx.1, b, hbB₁, hxb⟩
    have hCi_ce : ∀ x ∈ Ci, x ∈ A ∧ x ∈ X ∧ G.crossEdgeCount {x} B ≤ 1 := by
      intro x hx
      obtain ⟨hxA₁₂, y, _, hy_eq⟩ := mem_C_iff.mp hx
      obtain ⟨hxA, hxX, hnoB₁⟩ := hA₁₂_props x hxA₁₂
      refine ⟨hxA, hxX, ?_⟩
      have hdisjB : Disjoint B₁ B₂ := by rw [hB₂]; exact disjoint_sdiff_self_right
      have hle : G.crossEdgeCount {x} B ≤ (B₂.filter (fun z ↦ G.Adj x z)).card := by
        rw [SimpleGraph.crossEdgeCount_def, Finset.sum_singleton, Finset.card_filter,
          hB_eq_union, Finset.sum_union hdisjB,
          Finset.sum_eq_zero fun b hbB₁ ↦ by simp [hnoB₁ b hbB₁], zero_add]
        refine Finset.sum_le_sum fun b _ ↦ ?_
        by_cases hxb : G.Adj x b <;> simp [hxb]
      rw [hy_eq, Finset.card_singleton] at hle; omega
    obtain ⟨Ui_star, hUi_sub, hUi_card, hUi_cov⟩ := exists_cover_remVerts_Y_of_step fun x hx ↦
      exists_adj_remVerts_Y_of_crossEdgeCount_le_one hXY hcov hB
        (hCi_ce x hx).1 (hCi_ce x hx).2.1 (hCi_ce x hx).2.2
    let prevS : Finset V := (Finset.univ.filter (fun j : Fin k ↦ j < i)).biUnion sp.S
    have hex_Wi : ∀ x ∈ Ai_star, ∃ y ∈ prevS, G.Adj x y := by
      intro x hx
      obtain ⟨_, _, ⟨j, hji, y, hy⟩, _⟩ := mem_A₁_star_i_iff.mp hx
      obtain ⟨hySj, hxy⟩ := Finset.mem_filter.mp hy
      exact ⟨y, Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, hySj⟩,
        hxy⟩
    let f_Wi : V → V := fun x ↦ if hx : x ∈ Ai_star then Classical.choose (hex_Wi x hx) else x
    let Wi_star : Finset V := Ai_star.image f_Wi
    have hWi_sub : Wi_star ⊆ prevS := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      dsimp only [f_Wi]; split_ifs
      exact (Classical.choose_spec (hex_Wi x hx)).1
    have hWi_card : Wi_star.card ≤ Ai_star.card := Finset.card_image_le
    have hWi_cov : ∀ x ∈ Ai_star, ∃ y ∈ Wi_star, G.Adj x y := by
      intro x hx
      refine ⟨f_Wi x, Finset.mem_image_of_mem f_Wi hx, ?_⟩
      dsimp only [f_Wi]; split_ifs
      exact (Classical.choose_spec (hex_Wi x hx)).2
    let NFin := (Set.toFinite (nonSingletonOddComps G X k A B)).toFinset
    have hex_WD : ∀ D ∈ NFin, ∃ W_D : Finset V, W_D ⊆ compVerts D ∧ (W_D : Set V) ⊆ Y ∧
        W_D.card ≤ G.crossEdgeCount (compVerts D) Si ∧
        ∀ x ∈ compVerts D, x ∉ strongDeleteVerts G (W_D : Set V) → ∀ s ∈ Si, ¬ G.Adj x s :=
      fun D hD ↦ exists_comp_cut_all hXY hcov hB hSiB ((Set.Finite.mem_toFinset _).mp hD)
    let WD : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent →
        Finset V := fun D ↦ if hD : D ∈ NFin then Classical.choose (hex_WD D hD) else ∅
    have hWD_sub : ∀ D ∈ NFin, WD D ⊆ compVerts D := fun D hD ↦ by
      dsimp only [WD]; split_ifs; exact (Classical.choose_spec (hex_WD D hD)).1
    have hWD_Y : ∀ D ∈ NFin, (WD D : Set V) ⊆ Y := fun D hD ↦ by
      dsimp only [WD]; split_ifs; exact (Classical.choose_spec (hex_WD D hD)).2.1
    have hWD_card : ∀ D ∈ NFin, (WD D).card ≤ G.crossEdgeCount (compVerts D) Si := fun D hD ↦ by
      dsimp only [WD]; split_ifs; exact (Classical.choose_spec (hex_WD D hD)).2.2.1
    have hWD_cut : ∀ D ∈ NFin, ∀ x ∈ compVerts D,
        x ∉ strongDeleteVerts G (WD D : Set V) → ∀ s ∈ Si, ¬ G.Adj x s := fun D hD ↦ by
      dsimp only [WD]; split_ifs; exact (Classical.choose_spec (hex_WD D hD)).2.2.2
    let WFin : Finset V := B₁ ∪ A₂ ∪ Ui_star ∪ Ti ∪ Wi_star ∪ NFin.biUnion WD
    let W : Set V := (WFin : Set V)
    have hWY : W ⊆ Y := by
      intro v hv
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with h12345 | h6
      · rcases Finset.mem_union.mp h12345 with h1234 | h5
        · rcases Finset.mem_union.mp h1234 with h123 | h4
          · rcases Finset.mem_union.mp h123 with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · exact hBY (hB₁ h1)
              · rw [hA₂] at h2; exact (Finset.mem_filter.mp h2).2
            · exact (hUi_sub h3).2
          · have hTiB₂ : Ti ⊆ B₂ := by
              change sp.T (i.1 + 1) ⊆ B₂; rw [sp.T_succ i]
              exact Finset.sdiff_subset.trans (sp.T_subset_B₂ i)
            exact hBY (hB₂B (hTiB₂ h4))
        · obtain ⟨j, _, hvSj⟩ := Finset.mem_biUnion.mp (hWi_sub h5)
          exact hBY (hB₂B (sp.S_subset_B₂ j hvSj))
      · obtain ⟨D, hD, hvD⟩ := Finset.mem_biUnion.mp h6
        exact hWD_Y D hD hvD
    have hW_card : WFin.card ≤ B₁.card + A₂.card + Ci.card + Ti.card + Ai_star.card +
        G.crossEdgeCount Si (remNonSingletonVerts G X k A B) := by
      have hbi : (NFin.biUnion WD).card ≤ ∑ D ∈ NFin, (WD D).card := Finset.card_biUnion_le
      have hsum : ∑ D ∈ NFin, (WD D).card ≤
          G.crossEdgeCount Si (remNonSingletonVerts G X k A B) := by
        rw [SimpleGraph.crossEdgeCount_comm,
          crossEdgeCount_remNonSingletonVerts_eq_sum_of_subset_B hXY hcov heven hB hSiB]
        exact Finset.sum_le_sum fun D hD ↦ hWD_card D hD
      have u1 := Finset.card_union_le (B₁ ∪ A₂ ∪ Ui_star ∪ Ti ∪ Wi_star) (NFin.biUnion WD)
      have u2 := Finset.card_union_le (B₁ ∪ A₂ ∪ Ui_star ∪ Ti) Wi_star
      have u3 := Finset.card_union_le (B₁ ∪ A₂ ∪ Ui_star) Ti
      have u4 := Finset.card_union_le (B₁ ∪ A₂) Ui_star
      have u5 := Finset.card_union_le B₁ A₂
      change WFin.card ≤ _ at u1
      omega
    have hSiW_disj : Disjoint (Si : Set V) W := by
      rw [Finset.disjoint_coe, Finset.disjoint_left]
      intro s hsSi hsW
      rcases Finset.mem_union.mp hsW with h12345 | h6
      · rcases Finset.mem_union.mp h12345 with h1234 | h5
        · rcases Finset.mem_union.mp h1234 with h123 | h4
          · rcases Finset.mem_union.mp h123 with h12 | h3
            · rcases Finset.mem_union.mp h12 with h1 | h2
              · have hsB₂ := hSiB₂ hsSi; rw [hB₂] at hsB₂
                exact (Finset.mem_sdiff.mp hsB₂).2 h1
              · rw [hA₂] at h2
                exact Finset.disjoint_left.mp
                  (isBarrier_iff.mp (isBiasedBarrier_def G X k A B ▸ hB).1).1
                  (Finset.mem_filter.mp h2).1 (hSiB hsSi)
            · exact (mem_remVerts_iff.mp (hUi_sub h3).1).2 (hSiB hsSi)
          · have h4' : s ∈ sp.T (i.1 + 1) := h4
            rw [sp.T_succ i] at h4'; exact (Finset.mem_sdiff.mp h4').2 hsSi
        · obtain ⟨j, hj, hsSj⟩ := Finset.mem_biUnion.mp (hWi_sub h5)
          have hji : j < i := (Finset.mem_filter.mp hj).2
          exact Finset.disjoint_left.mp
            (sp.S_pairwiseDisjoint (Set.mem_univ j) (Set.mem_univ i) (ne_of_lt hji)) hsSj hsSi
      · obtain ⟨D, hD, hsD⟩ := Finset.mem_biUnion.mp h6
        exact (mem_compVerts_iff.mp (hWD_sub D hD hsD)).1.2 (Or.inr (hSiB hsSi))
    have hSi_comp := strongDeleteCompCount_ge_Si hXY hcov heven hB hSiB hWY hSiW_disj
      (fun a haA haY ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (hA₂ ▸ Finset.mem_filter.mpr ⟨haA, haY⟩)))))))
      (fun s hsSi a haA hsa ↦ by
        have hsY : s ∈ Y := hBY (hSiB hsSi)
        have haX : a ∈ X := hXY.mem_of_mem_adj' hsY hsa.symm
        have haA₁ : a ∈ A₁ := Finset.mem_filter.mpr ⟨haA, haX⟩
        by_cases ha11 : a ∈ A₁₁
        · rw [hA₁₁] at ha11
          obtain ⟨_, b, hbB₁, hab⟩ := Finset.mem_filter.mp ha11
          exact mem_strongDeleteVerts_iff.mpr (Or.inr ⟨b,
            Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ hbB₁))))), hab.symm⟩)
        · have ha12 : a ∈ A₁₂ := by rw [hA₁₂]; exact Finset.mem_sdiff.mpr ⟨haA₁, ha11⟩
          rw [← union_Z_biUnion_C_A₁_star G A₁₂ B₂ sp.S] at ha12
          rcases Finset.mem_union.mp ha12 with hZC | ha_star
          · rcases Finset.mem_union.mp hZC with haZ | haC
            · have hemp := (mem_Z_iff.mp haZ).2
              have hmem_emp : s ∈ (∅ : Finset V) := by
                rw [← hemp, Finset.mem_filter]; exact ⟨hSiB₂ hsSi, hsa.symm⟩
              exact absurd hmem_emp (Finset.notMem_empty s)
            · obtain ⟨j, _, haCj⟩ := Finset.mem_biUnion.mp haC
              obtain ⟨_, y, hySj, hy_eq⟩ := mem_C_iff.mp haCj
              have hsy : s = y := by
                rw [← Finset.mem_singleton, ← hy_eq, Finset.mem_filter]
                exact ⟨hSiB₂ hsSi, hsa.symm⟩
              have hji : j = i := by
                by_contra hne
                exact Finset.disjoint_left.mp
                  (sp.S_pairwiseDisjoint (Set.mem_univ j) (Set.mem_univ i) hne)
                  hySj (hsy ▸ hsSi)
              subst hji
              obtain ⟨u, huU, hau⟩ := hUi_cov a haCj
              exact mem_strongDeleteVerts_iff.mpr (Or.inr ⟨u,
                Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_union_right _ huU)))), hau.symm⟩)
          · have hne_Si : ((sp.S i).filter (fun y ↦ G.Adj a y)).Nonempty :=
              ⟨s, Finset.mem_filter.mpr ⟨hsSi, hsa.symm⟩⟩
            rcases mem_A₁_star_i_or_adj_T_succ hk sp hdeg ha_star i hne_Si with hT | haAi
            · obtain ⟨y, hy⟩ := hT
              obtain ⟨hyT, hay⟩ := Finset.mem_filter.mp hy
              exact mem_strongDeleteVerts_iff.mpr (Or.inr ⟨y,
                Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _ hyT))), hay.symm⟩)
            · obtain ⟨y, hyW, hay⟩ := hWi_cov a haAi
              exact mem_strongDeleteVerts_iff.mpr (Or.inr ⟨y,
                Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _ hyW)),
                hay.symm⟩))
      (fun D hDS₁ x hxD s hsSi hxs ↦ by
        by_cases hDodd : D ∈ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
            (A : Set V) (B : Set V)
        · have hDN : D ∈ NFin :=
            (Set.Finite.mem_toFinset _).mpr (mem_nonSingletonOddComps_iff.mpr ⟨hDodd, hDS₁⟩)
          by_contra hxW
          refine hWD_cut D hDN x hxD (fun hxWD ↦ hxW ?_) s hsSi hxs
          rw [mem_strongDeleteVerts_iff] at hxWD ⊢
          rcases hxWD with h1 | ⟨w, hw, hwx⟩
          · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨D, hDN, Finset.mem_coe.mp h1⟩)))
          · exact Or.inr ⟨w, Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨D, hDN, Finset.mem_coe.mp hw⟩)), hwx⟩
        · obtain ⟨_, hxSupp⟩ := mem_compVerts_iff.mp hxD
          exact absurd (hSiB hsSi) (Set.disjoint_left.mp
            (hB.disjoint_neighborSet_B_of_even hXY hcov heven hDodd hxSupp)
            ((G.mem_neighborSet x s).mpr hxs)))
    by_cases h2Si : 2 ≤ Si.card
    · have hle := mul_le_ncard_of_isYTough htough hWY h2Si hSi_comp.1
      rw [Set.ncard_coe_finset] at hle
      have hZ1 : (k : ℤ) * (Si.card : ℤ) ≤ (WFin.card : ℤ) := by exact_mod_cast hle
      have hZ2 : (WFin.card : ℤ) ≤ (B₁.card : ℤ) + (A₂.card : ℤ) + ((C G A₁₂ B₂ sp.S i).card : ℤ) +
          ((sp.T (i.1 + 1)).card : ℤ) + ((A₁_star_i G A₁₂ B₂ sp.S i).card : ℤ) +
          (G.crossEdgeCount (sp.S i) (remNonSingletonVerts G X k A B) : ℤ) := by
        exact_mod_cast hW_card
      dsimp only [Si] at hZ1; omega
    · have hSi_card1 : Si.card = 1 := by
        have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSi_emp); omega
      obtain ⟨s₀, hs₀_eq⟩ := Finset.card_eq_one.mp hSi_card1
      by_contra hnot
      push Not at hnot
      have hW_lt_k : WFin.card ≤ k - 1 := by
        have h1 : (WFin.card : ℤ) ≤ (B₁.card : ℤ) + (A₂.card : ℤ) +
            ((C G A₁₂ B₂ sp.S i).card : ℤ) + ((sp.T (i.1 + 1)).card : ℤ) +
            ((A₁_star_i G A₁₂ B₂ sp.S i).card : ℤ) +
            (G.crossEdgeCount (sp.S i) (remNonSingletonVerts G X k A B) : ℤ) := by
          exact_mod_cast hW_card
        have hSiZ : ((sp.S i).card : ℤ) = 1 := by exact_mod_cast hSi_card1
        have hW_lt_k_Z : (WFin.card : ℤ) < (k : ℤ) := by
          rw [hSiZ, mul_one] at hnot
          omega
        omega
      have hY_ge := two_mul_add_two_le_ncard_Y_of_exists_isYCutset hXY hcov hno htough hcut
      have hYW_ge : 2 ≤ (Y \ W).ncard := by
        have hadd := Set.ncard_sdiff_add_ncard_of_subset hWY (Set.toFinite Y)
        rw [Set.ncard_coe_finset] at hadd; omega
      have hex_y₂ : ∃ y₂ ∈ Y \ W, y₂ ≠ s₀ := by
        by_contra hall; push Not at hall
        have hsub : Y \ W ⊆ ({s₀} : Set V) := fun y hy ↦ Set.mem_singleton_iff.mpr (hall y hy)
        have hle1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_singleton s₀)
        omega
      obtain ⟨y₂, ⟨hy₂Y, hy₂W⟩, hy₂s₀⟩ := hex_y₂
      have h2comp := hSi_comp.2 s₀ y₂ hs₀_eq hy₂Y hy₂W hy₂s₀
      have hle := mul_le_ncard_of_isYTough htough hWY le_rfl h2comp
      rw [Set.ncard_coe_finset] at hle
      have hmul2 : 2 * k ≤ k * 2 := (Nat.mul_comm 2 k).le
      omega

end ClaimTwo

section CaseTwoMain

variable {V : Type*}

/-- Case 2 (`k ≥ 2`) of Section 3 in `arXiv:2304.14172v3`: no biased barrier exists for `k ≥ 2`
when `G` has no isolated `X`-vertices, is `k`-`Y`-tough, admits a `Y`-cutset, and `k * |Y|` is
even. -/
theorem case_two_contradiction [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) (hno : NoIsolatedX G X)
    {k : ℕ} (hk : 2 ≤ k) (htough : IsYTough G Y k) (hcut : ∃ S, IsYCutset G Y S)
    (heven : Even (k * Y.ncard)) {A B : Finset V} (hB : IsBiasedBarrier G X k A B) :
    False := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidablePred (· ∈ X) := Classical.decPred _
  let _ : DecidablePred (· ∈ Y) := Classical.decPred _
  obtain ⟨B₁, hB₁, hkB₁, hdeg⟩ := exists_greedy_B1 G X k A B
  let A₁ := A.filter (· ∈ X)
  let A₂ := A.filter (· ∈ Y)
  let B₂ := B \ B₁
  let A₁₁ := A₁.filter (fun x ↦ ∃ b ∈ B₁, G.Adj x b)
  let A₁₂ := A₁ \ A₁₁
  obtain ⟨sp⟩ := exists_caseTwoSplit G A₁₂ B₂ hk
  let i₀ : Fin k := ⟨0, by omega⟩
  let tailIdx : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ 1 ≤ i.1)
  have hclaim1 := claim1 hXY hcov hno hk htough hcut heven hB hB₁ rfl rfl rfl rfl hkB₁ sp
  have hclaim2 : ∀ i ∈ tailIdx,
      (k : ℤ) * ((sp.S i).card : ℤ) ≤
        (B₁.card : ℤ) + (A₂.card : ℤ) + ((C G A₁₂ B₂ sp.S i).card : ℤ) +
          ((sp.T (i.1 + 1)).card : ℤ) + ((A₁_star_i G A₁₂ B₂ sp.S i).card : ℤ) +
          (G.crossEdgeCount (sp.S i) (remNonSingletonVerts G X k A B) : ℤ) :=
    fun i _ ↦ claim2 hXY hcov hno hk htough hcut heven hB hB₁ rfl rfl rfl rfl hdeg sp i
  have hsum_tail := Finset.sum_le_sum hclaim2
  have huniv_split : (Finset.univ : Finset (Fin k)) = insert i₀ tailIdx := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, tailIdx, Finset.mem_filter, true_and,
      Fin.ext_iff, i₀]
    rcases i with ⟨v, hv⟩
    rw [true_iff]
    omega
  have hi₀_not_tail : i₀ ∉ tailIdx := by simp [tailIdx, i₀]
  have htail_card : tailIdx.card = k - 1 := by
    have h := Finset.card_insert_of_notMem hi₀_not_tail
    rw [← huniv_split, Finset.card_univ, Fintype.card_fin] at h; omega
  have hLHS_sum :
      (k : ℤ) * ((sp.S i₀).card : ℤ) + ∑ i ∈ tailIdx, (k : ℤ) * ((sp.S i).card : ℤ) =
        (k : ℤ) * ((B.card : ℤ) - (B₁.card : ℤ)) := by
    have hsum_nat : (sp.S i₀).card + ∑ i ∈ tailIdx, (sp.S i).card = B₂.card := by
      trans ∑ i : Fin k, (sp.S i).card
      · rw [huniv_split, Finset.sum_insert hi₀_not_tail]
      · rw [← Finset.card_biUnion (fun i _ j _ hij ↦
            sp.S_pairwiseDisjoint (Set.mem_univ i) (Set.mem_univ j) hij), sp.biUnion_S_eq]
    have hB₂_card : (B₂.card : ℤ) = (B.card : ℤ) - (B₁.card : ℤ) := by
      have h := Finset.card_sdiff_add_card_eq_card hB₁
      change B₂.card + B₁.card = B.card at h; omega
    have hsum_int : ((sp.S i₀).card : ℤ) + ∑ i ∈ tailIdx, ((sp.S i).card : ℤ) =
        (B.card : ℤ) - (B₁.card : ℤ) := by
      have hc : (((sp.S i₀).card + ∑ i ∈ tailIdx, (sp.S i).card : ℕ) : ℤ) = (B₂.card : ℤ) :=
        congrArg Nat.cast hsum_nat
      rw [Nat.cast_add, Nat.cast_sum] at hc
      linarith
    rw [← Finset.mul_sum, ← mul_add, hsum_int]
  have hB₁_sum : (B₁.card : ℤ) + ∑ _ ∈ tailIdx, (B₁.card : ℤ) = (k : ℤ) * (B₁.card : ℤ) := by
    rw [Finset.sum_const, htail_card, nsmul_eq_mul]
    have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Int.ofNat_sub (by omega)
    rw [hk1]; ring
  have hA₂_sum : (A₂.card : ℤ) + ∑ _ ∈ tailIdx, (A₂.card : ℤ) = (k : ℤ) * (A₂.card : ℤ) := by
    rw [Finset.sum_const, htail_card, nsmul_eq_mul]
    have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Int.ofNat_sub (by omega)
    rw [hk1]; ring
  have hC_sum :
      2 * ((C G A₁₂ B₂ sp.S i₀).card : ℤ) + ∑ i ∈ tailIdx, ((C G A₁₂ B₂ sp.S i).card : ℤ) =
        ((C G A₁₂ B₂ sp.S i₀).card : ℤ) + ∑ i : Fin k, ((C G A₁₂ B₂ sp.S i).card : ℤ) := by
    have hsplit : ∑ i : Fin k, ((C G A₁₂ B₂ sp.S i).card : ℤ) =
        ((C G A₁₂ B₂ sp.S i₀).card : ℤ) + ∑ i ∈ tailIdx, ((C G A₁₂ B₂ sp.S i).card : ℤ) := by
      rw [huniv_split, Finset.sum_insert hi₀_not_tail]
    omega
  have hT_sum :
      ((sp.T 1).card : ℤ) + ∑ i ∈ tailIdx, ((sp.T (i.1 + 1)).card : ℤ) =
        ∑ j : Fin (k - 1), ((sp.T (j.1 + 1)).card : ℤ) := by
    have hsplit : ∑ i : Fin k, ((sp.T (i.1 + 1)).card : ℤ) =
        ((sp.T 1).card : ℤ) + ∑ i ∈ tailIdx, ((sp.T (i.1 + 1)).card : ℤ) := by
      rw [huniv_split, Finset.sum_insert hi₀_not_tail]
    rw [← hsplit]
    let iLast : Fin k := ⟨k - 1, by omega⟩
    let initIdx : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ i.1 < k - 1)
    have huniv2 : (Finset.univ : Finset (Fin k)) = insert iLast initIdx := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, initIdx, Finset.mem_filter, true_and,
        Fin.ext_iff, iLast]
      rcases i with ⟨v, hv⟩
      have hlt : v < k := hv
      have hk2 : 2 ≤ k := hk
      rw [true_iff]
      omega
    have hiLast_not : iLast ∉ initIdx := by simp [initIdx, iLast]
    have hlast0 : ((sp.T (iLast.1 + 1)).card : ℤ) = 0 := by
      have heq : iLast.1 + 1 = k := by dsimp [iLast]; omega
      rw [heq, sp.T_last, Finset.card_empty, Nat.cast_zero]
    rw [huniv2, Finset.sum_insert hiLast_not, hlast0, zero_add]
    refine Finset.sum_bij (fun (i : Fin k) (hi : i ∈ initIdx) ↦
        (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin (k - 1))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ heq
      have hval : a.1 = b.1 := Fin.mk.inj heq
      exact Fin.ext hval
    · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
      Fin.ext rfl⟩
    · intro _ _; rfl
  have hAi_sum :
      ∑ i ∈ tailIdx, ((A₁_star_i G A₁₂ B₂ sp.S i).card : ℤ) ≤
        ((A₁_star G A₁₂ B₂ sp.S).card : ℤ) := by
    have hsub : ∑ i ∈ tailIdx, (A₁_star_i G A₁₂ B₂ sp.S i).card ≤
        ∑ i : Fin k, (A₁_star_i G A₁₂ B₂ sp.S i).card :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hle := hsub.trans (sum_card_A₁_star_i_le G A₁₂ B₂ sp.S_subset_B₂ sp.S_pairwiseDisjoint)
    exact_mod_cast hle
  have hce_sum :
      (G.crossEdgeCount (remNonSingletonVerts G X k A B) (sp.S i₀) : ℤ) +
        ∑ i ∈ tailIdx, (G.crossEdgeCount (sp.S i) (remNonSingletonVerts G X k A B) : ℤ) ≤
      (G.crossEdgeCount B (remNonSingletonVerts G X k A B) : ℤ) := by
    have hcomm : ∀ i : Fin k,
        G.crossEdgeCount (sp.S i) (remNonSingletonVerts G X k A B) =
          G.crossEdgeCount (remNonSingletonVerts G X k A B) (sp.S i) :=
      fun i ↦ SimpleGraph.crossEdgeCount_comm G (sp.S i) (remNonSingletonVerts G X k A B)
    simp_rw [hcomm]
    have hnat :
        G.crossEdgeCount (remNonSingletonVerts G X k A B) (sp.S i₀) +
          ∑ i ∈ tailIdx, G.crossEdgeCount (remNonSingletonVerts G X k A B) (sp.S i) ≤
        G.crossEdgeCount B (remNonSingletonVerts G X k A B) := by
      have hsum_eq :
          G.crossEdgeCount (remNonSingletonVerts G X k A B) (sp.S i₀) +
            ∑ i ∈ tailIdx, G.crossEdgeCount (remNonSingletonVerts G X k A B) (sp.S i) =
          ∑ i : Fin k, G.crossEdgeCount (remNonSingletonVerts G X k A B) (sp.S i) := by
        rw [huniv_split, Finset.sum_insert hi₀_not_tail]
      rw [hsum_eq, ← crossEdgeCount_biUnion_right G (remNonSingletonVerts G X k A B) Finset.univ
          sp.S (fun i _ j _ hij ↦ sp.S_pairwiseDisjoint (Set.mem_univ i) (Set.mem_univ j) hij),
        sp.biUnion_S_eq, SimpleGraph.crossEdgeCount_comm]
      have hsub : B₂ ⊆ B := Finset.sdiff_subset
      rw [SimpleGraph.crossEdgeCount_def, SimpleGraph.crossEdgeCount_def]
      exact Finset.sum_le_sum_of_subset hsub
    exact_mod_cast hnat
  have hRHS_expand :
      (∑ i ∈ tailIdx,
        ((B₁.card : ℤ) + (A₂.card : ℤ) + ((C G A₁₂ B₂ sp.S i).card : ℤ) +
          ((sp.T (i.1 + 1)).card : ℤ) + ((A₁_star_i G A₁₂ B₂ sp.S i).card : ℤ) +
          (G.crossEdgeCount (sp.S i) (remNonSingletonVerts G X k A B) : ℤ))) =
      (∑ _ ∈ tailIdx, (B₁.card : ℤ)) +
      (∑ _ ∈ tailIdx, (A₂.card : ℤ)) +
      (∑ i ∈ tailIdx, ((C G A₁₂ B₂ sp.S i).card : ℤ)) +
      (∑ i ∈ tailIdx, ((sp.T (i.1 + 1)).card : ℤ)) +
      (∑ i ∈ tailIdx, ((A₁_star_i G A₁₂ B₂ sp.S i).card : ℤ)) +
      (∑ i ∈ tailIdx, (G.crossEdgeCount (sp.S i) (remNonSingletonVerts G X k A B) : ℤ)) := by
    simp only [Finset.sum_add_distrib]
  have hcomb :
      (k : ℤ) * ((B.card : ℤ) - (B₁.card : ℤ)) ≤
        (k : ℤ) * (B₁.card : ℤ) + (k : ℤ) * (A₂.card : ℤ) +
          (∑ j : Fin (k - 1), ((sp.T (j.1 + 1)).card : ℤ)) +
          ((C G A₁₂ B₂ sp.S i₀).card : ℤ) +
          (∑ i : Fin k, ((C G A₁₂ B₂ sp.S i).card : ℤ)) +
          2 * ((Z G A₁₂ B₂).card : ℤ) +
          ((A₁_star G A₁₂ B₂ sp.S).card : ℤ) +
          (G.crossEdgeCount B (remNonSingletonVerts G X k A B) : ℤ) -
          ((nonSingletonOddComps G X k A B).ncard : ℤ) := by
    rw [hRHS_expand] at hsum_tail
    linarith [hclaim1, hsum_tail, hLHS_sum, hB₁_sum, hA₂_sum, hC_sum, hT_sum, hAi_sum, hce_sum]
  have heq6 := barrier_eq_six_lt_zero hXY hcov heven hB
  have hAX_card : ((A : Set V) ∩ X).ncard = A₁.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [A₁]
  have hAY_card : ((A : Set V) ∩ Y).ncard = A₂.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [A₂]
  have hA₁_split : (A₁.card : ℤ) = (A₁₁.card : ℤ) + (A₁₂.card : ℤ) := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A₁ : A₁₁ ⊆ A₁)
    change A₁₂.card + A₁₁.card = A₁.card at h; omega
  have hA₁₂_decomp :
      (A₁₂.card : ℤ) =
        ((Z G A₁₂ B₂).card : ℤ) +
          (∑ i : Fin k, ((C G A₁₂ B₂ sp.S i).card : ℤ)) +
          ((A₁_star G A₁₂ B₂ sp.S).card : ℤ) := by
    have h := card_A₁₂_eq G A₁₂ B₂ sp.S_pairwiseDisjoint; exact_mod_cast h
  have hkB₁Z : (k : ℤ) * (B₁.card : ℤ) ≤ (A₁₁.card : ℤ) := by exact_mod_cast hkB₁
  have hT_le_Astar :
      ∑ j : Fin (k - 1), ((sp.T (j.1 + 1)).card : ℤ) ≤ ((A₁_star G A₁₂ B₂ sp.S).card : ℤ) := by
    have h := sum_card_T_succ_le hk sp; exact_mod_cast h
  rw [hAX_card, hAY_card, hA₁_split, hA₁₂_decomp] at heq6
  have hC₀_nonneg : (0 : ℤ) ≤ ((C G A₁₂ B₂ sp.S i₀).card : ℤ) := Nat.cast_nonneg _
  have hCsum_ge : ((C G A₁₂ B₂ sp.S i₀).card : ℤ) ≤ ∑ i : Fin k, ((C G A₁₂ B₂ sp.S i).card : ℤ) :=
    Finset.single_le_sum (f := fun i : Fin k ↦ ((C G A₁₂ B₂ sp.S i).card : ℤ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i₀)
  linarith [hcomb, heq6, hkB₁Z, hT_le_Astar, hC₀_nonneg, hCsum_ge]

end CaseTwoMain

end Papers.arxiv_2304_14172
