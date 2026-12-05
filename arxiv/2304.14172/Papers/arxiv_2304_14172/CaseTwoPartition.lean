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

public import Papers.arxiv_2304_14172.OddComponents

/-!
# Case 2 (`k ≥ 2`): Greedy Peeling, Maximal Partition of `B₂`, and Claim 3.3

Formalization under standard Lean axioms of the Case 2 (`k ≥ 2`) partition setup and Claim 3.3
from Section 3 of *A sufficient condition for a hypergraph to have a
Berge-$k$-factor* (`arXiv:2304.14172v3`, by Yuping Gao, Songling Shan, and Gexin Yu):

- `exists_adj_remVerts_Y_of_crossEdgeCount_le_one`: every vertex `x ∈ A ∩ X` with at most one
  edge to `B` under a biased barrier has a neighbor in `U ∩ Y`.
- `exists_greedy_B1`: greedy peeling `B₁ ⊆ B`, `B₂ = B \ B₁`, `A₁₁`, `A₁₂` satisfying Eqs. (7)
  and (8).
- `GoodB2Subset`, `CaseTwoSplit`, `exists_caseTwoSplit`: iterative maximal subsets `S_1, ..., S_k`
  partitioning `B₂` with remainders `T_1, ..., T_k`.
- `A₁₂_one`, `A₁₂_stage`, `CaseTwoSplit.T_maximality_stage`: staged subsets `A_{12}^{m+1}` and the
  stage-refined maximality witness (`x ∈ A_{12}^{i+1}` for `v ∈ T_{i+1}`).
- `claim_Sk_ind`: Claim 3.3 (`\label{claim:Sk-ind}`, `N_G(A_{12}^k) ∩ S_k = ∅`) for
  `A_{12}^k = A₁₂_stage G A₁₂ B₂ sp.S (k - 1)`, plus `not_B2_filter_subset_Sk_of_mem_A₁_star`.
- `S1`, `C`, `Z`, `A₁_star`, `A₁_star_i`, `A₁₂_one_eq_A₁_star`: finer partition of `A₁₂` with
  `A₁₂^1 = A₁*`, Eq. (10) (`\label{eqn:sum-of-A_{1i}}`, `∑ i, |A₁ᵢ*| ≤ |A₁*|`), and the
  maximality bound `∑ j, |T_{j+1}| ≤ |A₁*|`.
-/

public section

namespace Papers.arxiv_2304_14172

open SimpleGraph

section BiasedBarrierRemNeighbor

variable {V : Type*}

private lemma reach_avoid_of_isolated_vert [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} {x : V}
    (hxn : ∀ z : V, z ∉ ((A.erase x : Set V) ∪ (B : Set V)) → ¬ G.Adj x z)
    {a b : ((⊤ : G.Subgraph).deleteVerts ((A.erase x : Set V) ∪ (B : Set V))).verts}
    (hr : ((⊤ : G.Subgraph).deleteVerts ((A.erase x : Set V) ∪ (B : Set V))).coe.Reachable a b)
    (ha : a.1 ≠ x) :
    b.1 ≠ x ∧
      ∃ (ha₁ : a.1 ∈ ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts)
        (hb₁ : b.1 ∈ ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts),
        ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.Reachable
          ⟨a.1, ha₁⟩ ⟨b.1, hb₁⟩ := by
  have hmem : ∀ {w : ((⊤ : G.Subgraph).deleteVerts ((A.erase x : Set V) ∪ (B : Set V))).verts},
      w.1 ≠ x → w.1 ∈ ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts := by
    intro w hw
    refine ⟨Set.mem_univ _, ?_⟩
    rintro (hA | hB)
    · exact w.2.2 (Or.inl (Finset.mem_erase.mpr ⟨hw, hA⟩))
    · exact w.2.2 (Or.inr hB)
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact ⟨ha, hmem ha, hmem ha, Reachable.refl _⟩
  | @cons a m b hadj _ ih =>
    have hadjG : G.Adj a.1 m.1 := deleteVerts_top_coe_adj.mp hadj
    have hm : m.1 ≠ x := fun hmx ↦
      hxn a.1 a.2.2 (Eq.subst (motive := fun z ↦ G.Adj z a.1) hmx hadjG.symm)
    obtain ⟨hb, hm₁, hb₁, hreach⟩ := ih hm
    have hadj₁ : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.Adj
        ⟨a.1, hmem ha⟩ ⟨m.1, hm₁⟩ := deleteVerts_top_coe_adj.mpr hadjG
    exact ⟨hb, hmem ha, hb₁, hadj₁.reachable.trans hreach⟩

/-- Every vertex `x ∈ A ∩ X` with at most one neighbor in `B` under a biased barrier `(A, B)` has
at least one neighbor in `U ∩ Y = remVerts A B ∩ Y`. -/
theorem exists_adj_remVerts_Y_of_crossEdgeCount_le_one [Finite V] {G : SimpleGraph V}
    {X Y : Set V} (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    {A B : Finset V} (hB : IsBiasedBarrier G X k A B) {x : V} (hxA : x ∈ A)
    (hxX : x ∈ X) (hxB : G.crossEdgeCount {x} B ≤ 1) :
    ∃ y ∈ remVerts A B ∩ Y, G.Adj x y := by
  classical
  by_contra hno
  push Not at hno
  rw [isBiasedBarrier_def] at hB
  have hbar0 := isBarrier_iff.mp hB.1
  let A' : Finset V := A.erase x
  have hdisj' : Disjoint A' B := hbar0.1.mono_left (Finset.erase_subset x A)
  have hxB_not : x ∉ B := Finset.disjoint_left.mp hbar0.1 hxA
  have hxn : ∀ z : V, z ∉ ((A' : Set V) ∪ (B : Set V)) → ¬ G.Adj x z := by
    intro z hz hadj
    have hzY : z ∈ Y := (hcov ▸ Set.mem_univ z : z ∈ X ∪ Y).resolve_left fun hzX ↦
      Set.disjoint_left.mp hXY.disjoint hzX (hXY.mem_of_mem_adj hxX hadj)
    have hz_not_rem : z ∉ remVerts A B := fun hrem ↦ hno z ⟨hrem, hzY⟩ hadj
    rw [mem_remVerts_iff, not_and_or, not_not, not_not] at hz_not_rem
    rcases hz_not_rem with hzA | hzB
    · exact hz (Or.inl (Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, hzA⟩))
    · exact hz (Or.inr hzB)
  have hsumA : ∑ v ∈ A', twoKUpper X k v = ∑ v ∈ A, twoKUpper X k v - 2 := by
    have h := Finset.add_sum_erase A (twoKUpper X k) hxA
    rw [twoKUpper_of_mem k hxX] at h
    dsimp only [A']
    omega
  have hsumB : ∑ y ∈ B, ((G.neighborSet y \ (A' : Set V)).ncard : ℤ) =
      ∑ y ∈ B, ((G.neighborSet y \ (A : Set V)).ncard : ℤ) +
        (G.crossEdgeCount {x} B : ℤ) := by
    have hce : (G.crossEdgeCount {x} B : ℤ) = ∑ y ∈ B, if G.Adj x y then (1 : ℤ) else 0 := by
      rw [SimpleGraph.crossEdgeCount_eq_sum, Finset.sum_singleton, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> rfl
    rw [hce, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hadj : G.Adj x y
    · have hset : G.neighborSet y \ (A' : Set V) = insert x (G.neighborSet y \ (A : Set V)) := by
        ext w
        simp only [A', Set.mem_sdiff, SimpleGraph.mem_neighborSet, Finset.mem_coe,
          Finset.mem_erase, Set.mem_insert_iff]
        exact ⟨fun ⟨hyw, hw⟩ ↦ if hwx : w =
          x then Or.inl hwx else Or.inr ⟨hyw, fun hA ↦ hw ⟨hwx, hA⟩⟩,
          fun h ↦ by
            rcases h with rfl | ⟨hyw, hwA⟩
            · exact ⟨hadj.symm, fun h ↦ h.1 rfl⟩
            · exact ⟨hyw, fun h ↦ hwA h.2⟩⟩
      have hnotmem : x ∉ G.neighborSet y \ (A : Set V) := fun h ↦ h.2 hxA
      rw [hset, Set.ncard_insert_of_notMem hnotmem (Set.toFinite _)]
      simp only [hadj, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    · have hset : G.neighborSet y \ (A' : Set V) = G.neighborSet y \ (A : Set V) := by
        ext w
        simp only [A', Set.mem_sdiff, SimpleGraph.mem_neighborSet, Finset.mem_coe, Finset.mem_erase]
        refine ⟨fun ⟨hyw, hw⟩ ↦ ⟨hyw, fun hwA ↦ ?_⟩, fun ⟨hyw, hwA⟩ ↦ ⟨hyw, fun h ↦ hwA h.2⟩⟩
        exact if hwx : w = x then hadj (hwx ▸ hyw.symm) else hw ⟨hwx, hwA⟩
      rw [hset]
      simp only [hadj, ↓reduceIte, add_zero]
  let H := ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe
  let H' := ((⊤ : G.Subgraph).deleteVerts ((A' : Set V) ∪ (B : Set V))).coe
  let O := G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
    (A : Set V) (B : Set V)
  let O' := G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
    (A' : Set V) (B : Set V)
  have hmem' : ∀ {w : V}, w ∈ ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts →
      w ∈ ((⊤ : G.Subgraph).deleteVerts ((A' : Set V) ∪ (B : Set V))).verts := by
    intro w hw
    refine ⟨Set.mem_univ _, ?_⟩
    rintro (hA' | hB)
    · exact hw.2 (Or.inl (Finset.erase_subset x A hA'))
    · exact hw.2 (Or.inr hB)
  have hxH' : x ∈ ((⊤ : G.Subgraph).deleteVerts ((A' : Set V) ∪ (B : Set V))).verts :=
    ⟨Set.mem_univ _, by simp [A', hxB_not]⟩
  let x₀ : ((⊤ : G.Subgraph).deleteVerts ((A' : Set V) ∪ (B : Set V))).verts := ⟨x, hxH'⟩
  let Dx := H'.connectedComponentMk x₀
  have hDx_supp : Dx.supp = {x₀} := by
    ext w
    rw [ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
    refine ⟨fun hr ↦ ?_, fun h ↦ h ▸ rfl⟩
    obtain ⟨p⟩ := ConnectedComponent.eq.mp hr.symm
    cases p with
    | nil => rfl
    | @cons _ m _ hadj _ => exact absurd (deleteVerts_top_coe_adj.mp hadj) (hxn m.1 m.2.2)
  have hDx_cv : compVerts Dx = {x} := by
    apply Finset.coe_injective
    rw [coe_compVerts, hDx_supp, Set.image_singleton, Finset.coe_singleton]
  let φ : H.ConnectedComponent → H'.ConnectedComponent := fun C ↦
    H'.connectedComponentMk ⟨C.nonempty_supp.some.1, hmem' C.nonempty_supp.some.2⟩
  have hφ_verts : ∀ C : H.ConnectedComponent, Subtype.val '' (φ C).supp =
    Subtype.val '' C.supp := by
    intro C
    let u := C.nonempty_supp.some
    have huC : u ∈ C.supp := C.nonempty_supp.some_mem
    have hux : u.1 ≠ x := fun h ↦ u.2.2 (Or.inl (h ▸ hxA))
    ext w
    simp only [Set.mem_image, Subtype.exists]
    constructor
    · rintro ⟨w', hw', hmem, rfl⟩
      rw [ConnectedComponent.mem_supp_iff] at hmem
      obtain ⟨_, hu₁, hw₁, hr₁⟩ :=
        reach_avoid_of_isolated_vert hxn (ConnectedComponent.eq.mp hmem.symm) hux
      refine ⟨w', hw₁, ?_, rfl⟩
      rw [ConnectedComponent.mem_supp_iff] at huC ⊢
      exact (ConnectedComponent.sound hr₁).symm.trans huC
    · rintro ⟨w', hw₁, hwC, rfl⟩
      refine ⟨w', hmem' hw₁, ?_, rfl⟩
      rw [ConnectedComponent.mem_supp_iff] at huC hwC ⊢
      obtain ⟨p⟩ := ConnectedComponent.eq.mp (huC.trans hwC.symm)
      have hlift : ∀ {a b : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts},
          ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.Walk a b →
          H'.Reachable ⟨a.1, hmem' a.2⟩ ⟨b.1, hmem' b.2⟩ := by
        intro a b q
        induction q with
        | nil => exact Reachable.refl _
        | @cons a m b hadj _ ih =>
          have hadjG : G.Adj a.1 m.1 := deleteVerts_top_coe_adj.mp hadj
          have hadj' : H'.Adj ⟨a.1, hmem' a.2⟩ ⟨m.1, hmem' m.2⟩ :=
            deleteVerts_top_coe_adj.mpr hadjG
          exact hadj'.reachable.trans ih
      exact (ConnectedComponent.sound (hlift p)).symm
  have hφ_cv : ∀ C : H.ConnectedComponent, compVerts (φ C) = compVerts C := fun C ↦ by
    apply Finset.coe_injective
    rw [coe_compVerts, coe_compVerts, hφ_verts C]
  have hφ_odd : ∀ C ∈ O, φ C ∈ O' := by
    intro C hC
    rw [SimpleGraph.mem_partialParityOddComponents_iff, isPartialParityOddComponent_twoK_iff,
      partialParityCompWeight_eq_compVerts, hφ_cv C, ← partialParityCompWeight_eq_compVerts]
    exact (isPartialParityOddComponent_twoK_iff G X k _ _ C).mp hC
  have hφ_ne_Dx : ∀ C : H.ConnectedComponent, φ C ≠ Dx := by
    intro C heq
    have hx_in : x ∈ Subtype.val '' (φ C).supp := by rw [heq, hDx_supp]; exact ⟨x₀, rfl, rfl⟩
    rw [hφ_verts C] at hx_in
    obtain ⟨u, _, hux⟩ := hx_in
    exact u.2.2 (Or.inl (hux ▸ hxA))
  have hφ_inj : Function.Injective φ := by
    intro C₁ C₂ heq
    have hv : Subtype.val '' C₁.supp = Subtype.val '' C₂.supp :=
      (hφ_verts C₁).symm.trans ((congrArg (fun D ↦ Subtype.val '' D.supp) heq).trans (hφ_verts C₂))
    obtain ⟨u, hu⟩ := C₁.nonempty_supp
    have hu₂ : u.1 ∈ Subtype.val '' C₂.supp := hv ▸ ⟨u, hu, rfl⟩
    obtain ⟨w, hw, hwu⟩ := hu₂
    exact ConnectedComponent.eq_of_common_vertex hu (Subtype.ext hwu.symm ▸ hw)
  have hO_le : (O.ncard : ℤ) + (G.crossEdgeCount {x} B : ℤ) ≤ O'.ncard := by
    rcases (by omega : G.crossEdgeCount {x} B = 0 ∨ G.crossEdgeCount {x} B = 1) with hc0 | hc1
    · rw [hc0, Nat.cast_zero, add_zero]
      refine Nat.cast_le.mpr ?_
      rw [← Set.ncard_image_of_injective _ hφ_inj]
      exact Set.ncard_le_ncard (by rintro _ ⟨C, hC, rfl⟩; exact hφ_odd C hC) (Set.toFinite _)
    · rw [hc1, Nat.cast_one]
      have hDx_odd : Dx ∈ O' := by
        rw [SimpleGraph.mem_partialParityOddComponents_iff, isPartialParityOddComponent_twoK_iff,
          partialParityCompWeight_eq_compVerts, hDx_cv, hc1, Finset.sum_singleton,
          twoKUpper_of_mem k hxX]
        decide
      have hsub : φ '' O ⊆ O' \ {Dx} := by
        rintro _ ⟨C, hC, rfl⟩
        exact ⟨hφ_odd C hC, fun h ↦ hφ_ne_Dx C (Set.mem_singleton_iff.mp h)⟩
      have hle1 : O.ncard ≤ (O' \ {Dx}).ncard := by
        rw [← Set.ncard_image_of_injective _ hφ_inj]
        exact Set.ncard_le_ncard hsub (Set.toFinite _)
      have hadd := Set.ncard_sdiff_add_ncard_of_subset
        (Set.singleton_subset_iff.mpr hDx_odd) (Set.toFinite O')
      rw [Set.ncard_singleton] at hadd
      dsimp only [O, O'] at hle1 hadd ⊢
      omega
  have hδ_lt : G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A' B <
      G.partialParityDelta X (twoKLower X k) (twoKUpper X k) A B := by
    rw [SimpleGraph.partialParityDelta_def, SimpleGraph.partialParityDelta_def,
      SimpleGraph.partialParityOddComponentsCard_def,
      SimpleGraph.partialParityOddComponentsCard_def, hsumA, hsumB]
    change _ - (O'.ncard : ℤ) < _ - (O.ncard : ℤ)
    omega
  have hbar' : IsBarrier G X k A' B := isBarrier_iff.mpr ⟨hdisj', lt_trans hδ_lt hbar0.2⟩
  have hδ_ge := hB.2.1 A' B hbar'
  omega

end BiasedBarrierRemNeighbor

section GreedyB1

variable {V : Type*}

private lemma exists_greedy_B1_aux [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (A₁ B : Finset V) :
    ∀ m : ℕ, ∀ B₁ : Finset V, B₁ ⊆ B → (B \ B₁).card = m →
      k * B₁.card ≤ (A₁.filter (fun x ↦ ∃ b ∈ B₁, G.Adj x b)).card →
      ∃ B₁' ⊆ B,
        let A₁₁ := A₁.filter (fun x ↦ ∃ b ∈ B₁', G.Adj x b)
        let A₁₂ := A₁ \ A₁₁
        k * B₁'.card ≤ A₁₁.card ∧
          ∀ y ∈ B \ B₁', (A₁₂.filter (fun x ↦ G.Adj y x)).card ≤ k - 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro B₁ hB₁ hm hcard
    let A₁₁ := A₁.filter (fun x ↦ ∃ b ∈ B₁, G.Adj x b)
    let A₁₂ := A₁ \ A₁₁
    by_cases hex : ∃ y ∈ B \ B₁, k ≤ (A₁₂.filter (fun x ↦ G.Adj y x)).card
    · obtain ⟨y, hy, hky⟩ := hex
      have hyB : y ∈ B := (Finset.mem_sdiff.mp hy).1
      have hyB₁ : y ∉ B₁ := (Finset.mem_sdiff.mp hy).2
      let B₁' := insert y B₁
      have hB₁' : B₁' ⊆ B := Finset.insert_subset hyB hB₁
      have hsdiff_eq : B \ B₁' = (B \ B₁).erase y := by
        ext z
        simp only [B₁', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        tauto
      have hlt : (B \ B₁').card < m := by
        rw [hsdiff_eq, ← hm]
        exact Finset.card_erase_lt_of_mem hy
      let A₁₁' := A₁.filter (fun x ↦ ∃ b ∈ B₁', G.Adj x b)
      let Ny := A₁₂.filter (fun x ↦ G.Adj y x)
      have hdisj : Disjoint A₁₁ Ny := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx₂).1).2 hx₁
      have hunion_sub : A₁₁ ∪ Ny ⊆ A₁₁' := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx₁ | hx₂
        · obtain ⟨hxA₁, b, hb, hxb⟩ := Finset.mem_filter.mp hx₁
          exact Finset.mem_filter.mpr ⟨hxA₁, b, Finset.mem_insert_of_mem hb, hxb⟩
        · obtain ⟨hxA₁₂, hyx⟩ := Finset.mem_filter.mp hx₂
          exact Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp hxA₁₂).1, y, Finset.mem_insert_self y B₁, hyx.symm⟩
      have hcard' : k * B₁'.card ≤ A₁₁'.card := by
        have hle := Finset.card_le_card hunion_sub
        rw [Finset.card_union_of_disjoint hdisj] at hle
        have hB₁'_card : B₁'.card = B₁.card + 1 := Finset.card_insert_of_notMem hyB₁
        rw [hB₁'_card, Nat.mul_add, mul_one]
        dsimp only [A₁₁, Ny] at hle hcard hky
        omega
      exact ih (B \ B₁').card hlt B₁' hB₁' rfl hcard'
    · push Not at hex
      exact ⟨B₁, hB₁, hcard, fun y hy ↦ Nat.le_pred_of_lt (hex y hy)⟩

/-- Greedy peeling of `B₁ ⊆ B` (Eqs. (7) and (8), `\label{eqn-R12}` and `\label{eqn-R1b2}` of
`arXiv:2304.14172v3`): there exists `B₁ ⊆ B` such that `k * |B₁| ≤ |A₁₁|` and every `y ∈ B \ B₁`
has at most `k - 1` neighbors in `A₁₂`. -/
theorem exists_greedy_B1 [DecidableEq V] (G : SimpleGraph V) (X : Set V)
    [DecidablePred (· ∈ X)] [DecidableRel G.Adj] (k : ℕ) (A B : Finset V) :
    ∃ B₁ ⊆ B,
      let A₁ := A.filter (· ∈ X)
      let B₂ := B \ B₁
      let A₁₁ := A₁.filter (fun x ↦ ∃ b ∈ B₁, G.Adj x b)
      let A₁₂ := A₁ \ A₁₁
      k * B₁.card ≤ A₁₁.card ∧
        ∀ y ∈ B₂, (A₁₂.filter (fun x ↦ G.Adj y x)).card ≤ k - 1 := by
  let A₁ := A.filter (· ∈ X)
  have h0 : k * (∅ : Finset V).card ≤ (A₁.filter (fun x ↦ ∃ b ∈ (∅ : Finset V), G.Adj x b)).card :=
    by simp
  obtain ⟨B₁, hB₁, h1, h2⟩ :=
    exists_greedy_B1_aux G k A₁ B (B \ ∅).card ∅ (Finset.empty_subset B) rfl h0
  exact ⟨B₁, hB₁, h1, h2⟩

end GreedyB1

section CaseTwoPartitionSetup

variable {V : Type*}

/-- A subset `S ⊆ B₂` is `GoodB2Subset` if no vertex `x ∈ A₁₂` with at least two neighbors in `B₂`
has its entire `B₂`-neighborhood contained in `S`. -/
def GoodB2Subset (G : SimpleGraph V) [DecidableRel G.Adj] (A₁₂ B₂ S : Finset V) : Prop :=
  ∀ x ∈ A₁₂, 2 ≤ (B₂.filter (fun y ↦ G.Adj x y)).card →
    ¬ (B₂.filter (fun y ↦ G.Adj x y) ⊆ S)

/-- Definitional unfolding of `GoodB2Subset`. -/
theorem goodB2Subset_def (G : SimpleGraph V) [DecidableRel G.Adj] (A₁₂ B₂ S : Finset V) :
    GoodB2Subset G A₁₂ B₂ S =
      (∀ x ∈ A₁₂, 2 ≤ (B₂.filter (fun y ↦ G.Adj x y)).card →
        ¬ (B₂.filter (fun y ↦ G.Adj x y) ⊆ S)) := (rfl)

/-- Characterization of `GoodB2Subset`. -/
@[simp, grind =]
theorem goodB2Subset_iff {G : SimpleGraph V} [DecidableRel G.Adj] {A₁₂ B₂ S : Finset V} :
    GoodB2Subset G A₁₂ B₂ S ↔
      ∀ x ∈ A₁₂, 2 ≤ (B₂.filter (fun y ↦ G.Adj x y)).card →
        ¬ (B₂.filter (fun y ↦ G.Adj x y) ⊆ S) := Iff.rfl

private lemma goodB2Subset_empty (G : SimpleGraph V) [DecidableRel G.Adj] (A₁₂ B₂ : Finset V) :
    GoodB2Subset G A₁₂ B₂ ∅ := by
  intro x _ h2 hsub
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h2)
  exact Finset.notMem_empty y (hsub hy)

private lemma exists_maximal_goodB2Subset_aux [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A₁₂ B₂ T : Finset V) :
    ∀ m : ℕ, ∀ S : Finset V, S ⊆ T → (T \ S).card = m → GoodB2Subset G A₁₂ B₂ S →
      ∃ S' ⊆ T, GoodB2Subset G A₁₂ B₂ S' ∧
        ∀ v ∈ T \ S', ¬ GoodB2Subset G A₁₂ B₂ (insert v S') := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hST hm hgood
    by_cases hex : ∃ v ∈ T \ S, GoodB2Subset G A₁₂ B₂ (insert v S)
    · obtain ⟨v, hv, hgood'⟩ := hex
      have hvT : v ∈ T := (Finset.mem_sdiff.mp hv).1
      let S₁ := insert v S
      have hS₁T : S₁ ⊆ T := Finset.insert_subset hvT hST
      have hsdiff : T \ S₁ = (T \ S).erase v := by
        ext w
        simp only [S₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        tauto
      have hlt : (T \ S₁).card < m := by
        rw [hsdiff, ← hm]
        exact Finset.card_erase_lt_of_mem hv
      exact ih (T \ S₁).card hlt S₁ hS₁T rfl hgood'
    · push Not at hex
      exact ⟨S, hST, hgood, hex⟩

private lemma exists_maximal_goodB2Subset [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A₁₂ B₂ T : Finset V) :
    ∃ S ⊆ T, GoodB2Subset G A₁₂ B₂ S ∧
      ∀ v ∈ T \ S, ¬ GoodB2Subset G A₁₂ B₂ (insert v S) :=
  exists_maximal_goodB2Subset_aux G A₁₂ B₂ T (T \ ∅).card ∅ (Finset.empty_subset T) rfl
    (goodB2Subset_empty G A₁₂ B₂)

private lemma biUnion_lt_union_T [DecidableEq V] {k : ℕ} {S : Fin k → Finset V}
    {T : ℕ → Finset V} (hT_succ : ∀ i : Fin k, T (i.1 + 1) = T i.1 \ S i)
    (hS_sub_T : ∀ i : Fin k, S i ⊆ T i.1) :
    ∀ m ≤ k, (Finset.univ.filter (fun j : Fin k ↦ j.1 < m)).biUnion S ∪ T m = T 0 := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < k := Nat.lt_of_succ_le hm
    let i : Fin k := ⟨m, hm_lt⟩
    have hfilt : Finset.univ.filter (fun j : Fin k ↦ j.1 < m + 1) =
        insert i (Finset.univ.filter (fun j : Fin k ↦ j.1 < m)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i]
      omega
    have hTi : S i ∪ T (m + 1) = T m := by
      rw [show T (m + 1) = T i.1 \ S i from hT_succ i]
      exact Finset.union_sdiff_of_subset (hS_sub_T i)
    rw [hfilt, Finset.biUnion_insert, Finset.union_comm (S i), Finset.union_assoc, hTi]
    exact ih (Nat.le_of_lt hm_lt)

/-- The Case 2 iterative partition `S : Fin k → Finset V` of `B₂` together with the nested
remainders `T : ℕ → Finset V`. -/
structure CaseTwoSplit [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A₁₂ B₂ : Finset V) (k : ℕ) where
  /-- Disjoint parts `S₁, …, S_k` partitioning `B₂`. -/
  S : Fin k → Finset V
  /-- Nested remainder sets `T_i = B₂ \ (S₁ ∪ … ∪ S_i)` with `T₀ = B₂` and `T_k = ∅`. -/
  T : ℕ → Finset V
  /-- Each part `S_i` is a subset of `B₂`. -/
  S_subset_B₂ : ∀ i : Fin k, S i ⊆ B₂
  /-- The parts `S_i` are pairwise disjoint. -/
  S_pairwiseDisjoint : (Set.univ : Set (Fin k)).PairwiseDisjoint S
  /-- The parts `S_i` cover `B₂`. -/
  biUnion_S_eq : Finset.univ.biUnion S = B₂
  /-- Initial remainder `T 0 = B₂`. -/
  T_zero : T 0 = B₂
  /-- Inductive step `T (i + 1) = T i \ S i`. -/
  T_succ : ∀ i : Fin k, T (i.1 + 1) = T i.1 \ S i
  /-- Each part `S_i` is contained in `T_i`. -/
  S_subset_T : ∀ i : Fin k, S i ⊆ T i.1
  /-- The final part `S_k` equals `T_{k-1}`. -/
  S_last : ∀ i : Fin k, i.1 + 1 = k → S i = T i.1
  /-- The final remainder `T_k` is empty. -/
  T_last : T k = ∅
  /-- Good-subset condition for every non-final part `S_i`. -/
  S_good : ∀ i : Fin k, i.1 + 1 < k → GoodB2Subset G A₁₂ B₂ (S i)
  /-- Maximality witness for every `v ∈ T_{i+1}` with `i + 1 < k`. -/
  T_maximality : ∀ i : Fin k, i.1 + 1 < k → ∀ v ∈ T (i.1 + 1),
    ∃ x ∈ A₁₂, 2 ≤ (B₂.filter (fun y ↦ G.Adj x y)).card ∧
      G.Adj x v ∧ B₂.filter (fun y ↦ G.Adj x y) ⊆ insert v (S i)

/-- Existence of the iterative maximal partition `CaseTwoSplit` for `2 ≤ k`. -/
theorem exists_caseTwoSplit [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A₁₂ B₂ : Finset V) {k : ℕ} (hk : 2 ≤ k) :
    Nonempty (CaseTwoSplit G A₁₂ B₂ k) := by
  let stepS : Finset V → Finset V := fun U ↦
    Classical.choose (exists_maximal_goodB2Subset G A₁₂ B₂ U)
  have hstep_sub : ∀ U, stepS U ⊆ U := fun U ↦
    (Classical.choose_spec (exists_maximal_goodB2Subset G A₁₂ B₂ U)).1
  have hstep_good : ∀ U, GoodB2Subset G A₁₂ B₂ (stepS U) := fun U ↦
    (Classical.choose_spec (exists_maximal_goodB2Subset G A₁₂ B₂ U)).2.1
  have hstep_max : ∀ U, ∀ v ∈ U \ stepS U, ¬ GoodB2Subset G A₁₂ B₂ (insert v (stepS U)) := fun U ↦
    (Classical.choose_spec (exists_maximal_goodB2Subset G A₁₂ B₂ U)).2.2
  let T : ℕ → Finset V := Nat.rec B₂ fun n Tn ↦
    Tn \ (if n + 1 < k then stepS Tn else Tn)
  let S : Fin k → Finset V := fun i ↦
    if i.1 + 1 < k then stepS (T i.1) else T i.1
  have hT_zero : T 0 = B₂ := rfl
  have hS_sub_T : ∀ i : Fin k, S i ⊆ T i.1 := by
    intro i; dsimp only [S]; split_ifs
    · exact hstep_sub _
    · exact Finset.Subset.rfl
  have hT_succ : ∀ i : Fin k, T (i.1 + 1) = T i.1 \ S i := fun _ ↦ rfl
  have hT_sub_B₂ : ∀ n : ℕ, T n ⊆ B₂ := by
    intro n
    induction n with
    | zero => exact Finset.Subset.rfl
    | succ n ih => exact Finset.sdiff_subset.trans ih
  have hS_sub_B₂ : ∀ i : Fin k, S i ⊆ B₂ := fun i ↦ (hS_sub_T i).trans (hT_sub_B₂ i.1)
  have hT_anti : ∀ {m n : ℕ}, m ≤ n → T n ⊆ T m := by
    intro m n hmn
    induction hmn with
    | refl => exact Finset.Subset.rfl
    | @step n' _ ih => exact Finset.sdiff_subset.trans ih
  have hS_disj : (Set.univ : Set (Fin k)).PairwiseDisjoint S := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine Finset.disjoint_left.mpr fun v hvi hvj ↦ ?_
      have hv_in : v ∈ T (i.1 + 1) := (hT_anti (Nat.succ_le_of_lt hlt)) (hS_sub_T j hvj)
      rw [hT_succ i] at hv_in
      exact (Finset.mem_sdiff.mp hv_in).2 hvi
    · refine Finset.disjoint_left.mpr fun v hvi hvj ↦ ?_
      have hv_in : v ∈ T (j.1 + 1) := (hT_anti (Nat.succ_le_of_lt hgt)) (hS_sub_T i hvi)
      rw [hT_succ j] at hv_in
      exact (Finset.mem_sdiff.mp hv_in).2 hvj
  have hS_last : ∀ i : Fin k, i.1 + 1 = k → S i = T i.1 := fun i hi ↦ by
    dsimp only [S]; exact ite_eq_right_iff.mpr fun hlt ↦ by omega
  have hT_last : T k = ∅ := by
    rw [show k = (k - 1) + 1 by omega]
    change T (k - 1) \ (if (k - 1) + 1 < k then stepS (T (k - 1)) else T (k - 1)) = ∅
    rw [ite_eq_right_iff.mpr (fun hlt ↦ by omega), Finset.sdiff_self]
  have hbiUnion : Finset.univ.biUnion S = B₂ := by
    have h := biUnion_lt_union_T hT_succ hS_sub_T k le_rfl
    have huniv : Finset.univ.filter (fun j : Fin k ↦ j.1 < k) = Finset.univ := by
      ext j; simp
    rwa [huniv, hT_last, Finset.union_empty, hT_zero] at h
  have hS_good : ∀ i : Fin k, i.1 + 1 < k → GoodB2Subset G A₁₂ B₂ (S i) := fun i hi ↦ by
    dsimp only [S]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]; exact hstep_good _
  have hT_max : ∀ i : Fin k, i.1 + 1 < k → ∀ v ∈ T (i.1 + 1),
      ∃ x ∈ A₁₂, 2 ≤ (B₂.filter (fun y ↦ G.Adj x y)).card ∧
        G.Adj x v ∧ B₂.filter (fun y ↦ G.Adj x y) ⊆ insert v (S i) := by
    intro i hi v hv
    have hSi_eq : stepS (T i.1) = S i := by
      dsimp only [S]; exact (ite_eq_left_iff.mpr (fun h ↦ absurd hi h)).symm
    have hv_sdiff : v ∈ T i.1 \ stepS (T i.1) := by
      rw [hSi_eq, ← hT_succ i]; exact hv
    have hnot := hstep_max (T i.1) v hv_sdiff
    rw [hSi_eq] at hnot
    simp only [goodB2Subset_iff, not_forall, not_not] at hnot
    obtain ⟨x, hxA, h2, hsub⟩ := hnot
    have hadj : G.Adj x v := by
      by_contra hnv
      apply hS_good i hi x hxA h2
      intro w hw
      rcases Finset.mem_insert.mp (hsub hw) with rfl | hwS
      · exact absurd (Finset.mem_filter.mp hw).2 hnv
      · exact hwS
    exact ⟨x, hxA, h2, hadj, hsub⟩
  exact ⟨⟨S, T, hS_sub_B₂, hS_disj, hbiUnion, hT_zero, hT_succ, hS_sub_T, hS_last,
    hT_last, hS_good, hT_max⟩⟩

theorem CaseTwoSplit.T_antitone_le [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A₁₂ B₂ : Finset V} {k : ℕ} (sp : CaseTwoSplit G A₁₂ B₂ k) {m n : ℕ}
    (hmn : m ≤ n) (hn : n ≤ k) :
    sp.T n ⊆ sp.T m := by
  induction hmn with
  | refl => exact Finset.Subset.rfl
  | @step n' hle ih =>
    have hn'_lt : n' < k := Nat.lt_of_succ_le hn
    let j : Fin k := ⟨n', hn'_lt⟩
    change sp.T (j.1 + 1) ⊆ sp.T m
    rw [sp.T_succ j]
    exact Finset.sdiff_subset.trans (ih (Nat.le_of_lt hn'_lt))

theorem CaseTwoSplit.T_subset_B₂ [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A₁₂ B₂ : Finset V} {k : ℕ} (sp : CaseTwoSplit G A₁₂ B₂ k) (i : Fin k) :
    sp.T i.1 ⊆ B₂ := by
  exact (sp.T_antitone_le (Nat.zero_le i.1) (Nat.le_of_lt i.2)).trans_eq sp.T_zero

theorem CaseTwoSplit.T_succ_eq_biUnion [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A₁₂ B₂ : Finset V} {k : ℕ} (sp : CaseTwoSplit G A₁₂ B₂ k) (i : Fin k) :
    sp.T (i.1 + 1) = (Finset.univ.filter (fun j : Fin k ↦ i < j)).biUnion sp.S := by
  let L := (Finset.univ.filter (fun j : Fin k ↦ j.1 < i.1 + 1)).biUnion sp.S
  have h1 : L ∪ sp.T (i.1 + 1) = B₂ := by
    have h := biUnion_lt_union_T sp.T_succ sp.S_subset_T (i.1 + 1) i.2
    rwa [sp.T_zero] at h
  have h2 : L ∪ (Finset.univ.filter (fun j : Fin k ↦ i < j)).biUnion sp.S = B₂ := by
    have h2' : L ∪ (Finset.univ.filter (fun j : Fin k ↦ i < j)).biUnion sp.S =
        Finset.univ.biUnion sp.S := by
      ext y
      simp only [L, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Fin.lt_def]
      constructor
      · rintro (⟨j, _, hy⟩ | ⟨j, _, hy⟩) <;> exact ⟨j, hy⟩
      · rintro ⟨j, hy⟩
        by_cases hlt : j.1 < i.1 + 1
        · exact Or.inl ⟨j, hlt, hy⟩
        · exact Or.inr ⟨j, by omega, hy⟩
    exact h2'.trans sp.biUnion_S_eq
  have hd1 : Disjoint L (sp.T (i.1 + 1)) := by
    refine Finset.disjoint_left.mpr fun y hyL hyT ↦ ?_
    obtain ⟨j, hj, hySj⟩ := Finset.mem_biUnion.mp hyL
    have hj_lt : j.1 < i.1 + 1 := (Finset.mem_filter.mp hj).2
    have hyTj : y ∈ sp.T (j.1 + 1) :=
      sp.T_antitone_le (by omega) i.2 hyT
    rw [sp.T_succ j] at hyTj
    exact (Finset.mem_sdiff.mp hyTj).2 hySj
  have hd2 : Disjoint L ((Finset.univ.filter (fun j : Fin k ↦ i < j)).biUnion sp.S) := by
    refine Finset.disjoint_left.mpr fun y hyL hyR ↦ ?_
    obtain ⟨j₁, hj₁, hy₁⟩ := Finset.mem_biUnion.mp hyL
    obtain ⟨j₂, hj₂, hy₂⟩ := Finset.mem_biUnion.mp hyR
    have h1' : j₁.1 < i.1 + 1 := (Finset.mem_filter.mp hj₁).2
    have h2' : i < j₂ := (Finset.mem_filter.mp hj₂).2
    have hne : j₁ ≠ j₂ := Fin.ne_of_val_ne (by rw [Fin.lt_def] at h2'; omega)
    exact Finset.disjoint_left.mp
      (sp.S_pairwiseDisjoint (Set.mem_univ j₁) (Set.mem_univ j₂) hne) hy₁ hy₂
  ext y
  constructor
  · intro hy
    have hyB : y ∈ B₂ := by rw [← h1]; exact Finset.mem_union_right _ hy
    rw [← h2, Finset.mem_union] at hyB
    exact hyB.resolve_left (Finset.disjoint_right.mp hd1 hy)
  · intro hy
    have hyB : y ∈ B₂ := by rw [← h2]; exact Finset.mem_union_right _ hy
    rw [← h1, Finset.mem_union] at hyB
    exact hyB.resolve_left (Finset.disjoint_right.mp hd2 hy)

/-- First-stage subset `A_{12}^1` of `A₁₂` consisting of vertices with at least two neighbors in
`B₂`. -/
def A₁₂_one (G : SimpleGraph V) [DecidableRel G.Adj] (A₁₂ B₂ : Finset V) : Finset V :=
  A₁₂.filter fun x ↦ 2 ≤ (B₂.filter (fun y ↦ G.Adj x y)).card

/-- Definitional unfolding of `A₁₂_one`. -/
theorem A₁₂_one_def (G : SimpleGraph V) [DecidableRel G.Adj] (A₁₂ B₂ : Finset V) :
    A₁₂_one G A₁₂ B₂ =
      A₁₂.filter (fun x ↦ 2 ≤ (B₂.filter (fun y ↦ G.Adj x y)).card) := (rfl)

/-- Membership characterization for `A₁₂_one`. -/
@[simp, grind =]
theorem mem_A₁₂_one_iff {G : SimpleGraph V} [DecidableRel G.Adj] {A₁₂ B₂ : Finset V} {x : V} :
    x ∈ A₁₂_one G A₁₂ B₂ ↔ x ∈ A₁₂ ∧ 2 ≤ (B₂.filter (fun y ↦ G.Adj x y)).card :=
  Finset.mem_filter

/-- Staged subset `A_{12}^{m+1}` of `A₁₂^1` consisting of vertices with no neighbors in
`S_0, …, S_{m-1}` (so `m = 0` gives `A_{12}^1` and `m = k - 1` gives `A_{12}^k`). -/
def A₁₂_stage [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A₁₂ B₂ : Finset V)
    {k : ℕ} (S : Fin k → Finset V) (m : ℕ) : Finset V :=
  (A₁₂_one G A₁₂ B₂).filter fun x ↦
    ∀ j : Fin k, j.1 < m → Disjoint (S j) (B₂.filter (fun y ↦ G.Adj x y))

/-- Definitional unfolding of `A₁₂_stage`. -/
theorem A₁₂_stage_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A₁₂ B₂ : Finset V) {k : ℕ} (S : Fin k → Finset V) (m : ℕ) :
    A₁₂_stage G A₁₂ B₂ S m =
      (A₁₂_one G A₁₂ B₂).filter (fun x ↦
        ∀ j : Fin k, j.1 < m → Disjoint (S j) (B₂.filter (fun y ↦ G.Adj x y))) := (rfl)

/-- Membership characterization for `A₁₂_stage`. -/
@[simp, grind =]
theorem mem_A₁₂_stage_iff [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A₁₂ B₂ : Finset V} {k : ℕ} {S : Fin k → Finset V} {m : ℕ} {x : V} :
    x ∈ A₁₂_stage G A₁₂ B₂ S m ↔
      x ∈ A₁₂_one G A₁₂ B₂ ∧
        ∀ j : Fin k, j.1 < m → Disjoint (S j) (B₂.filter (fun y ↦ G.Adj x y)) :=
  Finset.mem_filter

/-- Stage-refined maximality witness: for `v ∈ T_{i+1}` with `i + 1 < k`, there exists
`x ∈ A_{12}^{i+1}` adjacent to `v` with `N_G(x) ∩ B₂ ⊆ S_i ∪ {v}`. -/
theorem CaseTwoSplit.T_maximality_stage [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A₁₂ B₂ : Finset V} {k : ℕ} (sp : CaseTwoSplit G A₁₂ B₂ k)
    (i : Fin k) (hi : i.1 + 1 < k) (v : V) (hv : v ∈ sp.T (i.1 + 1)) :
    ∃ x ∈ A₁₂_stage G A₁₂ B₂ sp.S i.1,
      G.Adj x v ∧ B₂.filter (fun y ↦ G.Adj x y) ⊆ insert v (sp.S i) := by
  obtain ⟨x, hxA₁₂, h2, hxv, hsub⟩ := sp.T_maximality i hi v hv
  refine ⟨x, mem_A₁₂_stage_iff.mpr ⟨mem_A₁₂_one_iff.mpr ⟨hxA₁₂, h2⟩, fun j hj ↦ ?_⟩, hxv, hsub⟩
  refine Finset.disjoint_left.mpr fun w hwSj hwNx ↦ ?_
  have hvTi : v ∈ sp.T i.1 := by
    rw [sp.T_succ i] at hv
    exact (Finset.mem_sdiff.mp hv).1
  have hwTi : w ∈ sp.T i.1 := Finset.insert_subset hvTi (sp.S_subset_T i) (hsub hwNx)
  have hwTj : w ∈ sp.T (j.1 + 1) := sp.T_antitone_le hj (Nat.le_of_lt i.2) hwTi
  rw [sp.T_succ j] at hwTj
  exact (Finset.mem_sdiff.mp hwTj).2 hwSj

/-- Claim 3.3 (`\label{claim:Sk-ind}` of `arXiv:2304.14172v3`, `N_G(A_{12}^k) ∩ S_k = ∅`): no
vertex in `A_{12}^k` is adjacent to any vertex in `S_k`. -/
theorem claim_Sk_ind [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A₁₂ B₂ : Finset V} {k : ℕ} (hk : 2 ≤ k) (sp : CaseTwoSplit G A₁₂ B₂ k)
    (hdeg : ∀ y ∈ B₂, (A₁₂.filter (fun x ↦ G.Adj y x)).card ≤ k - 1) :
    ∀ x ∈ A₁₂_stage G A₁₂ B₂ sp.S (k - 1),
      ∀ v ∈ sp.S ⟨k - 1, by omega⟩, ¬ G.Adj x v := by
  intro x hx v hv hxv
  let iLast : Fin k := ⟨k - 1, by omega⟩
  have hvB₂ : v ∈ B₂ := sp.S_subset_B₂ iLast hv
  have hvT_last : v ∈ sp.T (k - 1) := sp.S_subset_T iLast hv
  have hex : ∀ j : Fin (k - 1),
      ∃ xj ∈ A₁₂_stage G A₁₂ B₂ sp.S j.1,
        G.Adj xj v ∧ B₂.filter (fun y ↦ G.Adj xj y) ⊆ insert v (sp.S ⟨j.1, by omega⟩) := by
    intro j
    have hvTj : v ∈ sp.T (j.1 + 1) :=
      sp.T_antitone_le (by omega) (by omega) hvT_last
    exact sp.T_maximality_stage ⟨j.1, by omega⟩ (by dsimp only; omega) v hvTj
  let f : Fin (k - 1) → V := fun j ↦ Classical.choose (hex j)
  have hf_spec : ∀ j, f j ∈ A₁₂_stage G A₁₂ B₂ sp.S j.1 ∧
      G.Adj (f j) v ∧
      B₂.filter (fun y ↦ G.Adj (f j) y) ⊆ insert v (sp.S ⟨j.1, by omega⟩) :=
    fun j ↦ Classical.choose_spec (hex j)
  have hw_ex : ∀ j : Fin (k - 1), ∃ w ∈ B₂.filter (fun y ↦ G.Adj (f j) y), w ≠ v := by
    intro j
    by_contra hall
    push Not at hall
    have hle1 := (Finset.card_le_card (fun w hw ↦ Finset.mem_singleton.mpr (hall w hw))).trans_eq
      (Finset.card_singleton v)
    have h2 := (mem_A₁₂_one_iff.mp (mem_A₁₂_stage_iff.mp (hf_spec j).1).1).2
    omega
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    obtain ⟨w, hw₁, hwv⟩ := hw_ex j₁
    have hw_in₁ : w ∈ sp.S ⟨j₁.1, by omega⟩ :=
      (Finset.mem_insert.mp ((hf_spec j₁).2.2 hw₁)).resolve_left hwv
    have hw_in₂ : w ∈ sp.S ⟨j₂.1, by omega⟩ :=
      (Finset.mem_insert.mp ((hf_spec j₂).2.2 (heq ▸ hw₁))).resolve_left hwv
    by_contra hne_j
    have hne_fin : (⟨j₁.1, by omega⟩ : Fin k) ≠ ⟨j₂.1, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp only; exact Fin.val_ne_of_ne hne_j)
    exact Finset.disjoint_left.mp
      (sp.S_pairwiseDisjoint (Set.mem_univ _) (Set.mem_univ _) hne_fin) hw_in₁ hw_in₂
  let Nv := A₁₂.filter (fun u ↦ G.Adj v u)
  have himg_sub : Finset.univ.image f ⊆ Nv := by
    intro u hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    have hfA₁₂ : f j ∈ A₁₂ := (mem_A₁₂_one_iff.mp (mem_A₁₂_stage_iff.mp (hf_spec j).1).1).1
    exact Finset.mem_filter.mpr ⟨hfA₁₂, (hf_spec j).2.1.symm⟩
  have himg_eq : Finset.univ.image f = Nv := by
    refine Finset.eq_of_subset_of_card_le himg_sub ?_
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    exact hdeg v hvB₂
  have hxA₁₂ : x ∈ A₁₂ := (mem_A₁₂_one_iff.mp (mem_A₁₂_stage_iff.mp hx).1).1
  have hx_in : x ∈ Finset.univ.image f := himg_eq ▸ Finset.mem_filter.mpr ⟨hxA₁₂, hxv.symm⟩
  obtain ⟨j, _, hfj⟩ := Finset.mem_image.mp hx_in
  obtain ⟨w, hwj, hwv⟩ := hw_ex j
  have hw_in_Sj : w ∈ sp.S ⟨j.1, by omega⟩ :=
    (Finset.mem_insert.mp ((hf_spec j).2.2 hwj)).resolve_left hwv
  have hdisj : Disjoint (sp.S ⟨j.1, by omega⟩) (B₂.filter (fun y ↦ G.Adj x y)) :=
    (mem_A₁₂_stage_iff.mp hx).2 ⟨j.1, by omega⟩ (by dsimp only; omega)
  exact Finset.disjoint_left.mp hdisj hw_in_Sj (hfj ▸ hwj)

/-- Subset `S_i^1` of `S i`: vertices `y ∈ S i` that are the unique `B₂`-neighbor of some
`x ∈ A₁₂`. -/
def S1 [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A₁₂ B₂ : Finset V) {k : ℕ}
    (S : Fin k → Finset V) (i : Fin k) : Finset V :=
  (S i).filter fun y ↦ ∃ x ∈ A₁₂, B₂.filter (fun z ↦ G.Adj x z) = {y}

/-- Definitional unfolding of `S1`. -/
theorem S1_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A₁₂ B₂ : Finset V)
    {k : ℕ} (S : Fin k → Finset V) (i : Fin k) :
    S1 G A₁₂ B₂ S i =
      (S i).filter (fun y ↦ ∃ x ∈ A₁₂, B₂.filter (fun z ↦ G.Adj x z) = {y}) := (rfl)

/-- Membership characterization for `S1`. -/
@[simp, grind =]
theorem mem_S1_iff [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A₁₂ B₂ : Finset V}
    {k : ℕ} {S : Fin k → Finset V} {i : Fin k} {y : V} :
    y ∈ S1 G A₁₂ B₂ S i ↔
      y ∈ S i ∧ ∃ x ∈ A₁₂, B₂.filter (fun z ↦ G.Adj x z) = {y} :=
  Finset.mem_filter

/-- Subset `C_i` of `A₁₂`: vertices `x ∈ A₁₂` whose unique `B₂`-neighbor lies in `S i`. -/
def C [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A₁₂ B₂ : Finset V) {k : ℕ}
    (S : Fin k → Finset V) (i : Fin k) : Finset V :=
  A₁₂.filter fun x ↦ ∃ y ∈ S i, B₂.filter (fun z ↦ G.Adj x z) = {y}

/-- Definitional unfolding of `C`. -/
theorem C_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A₁₂ B₂ : Finset V)
    {k : ℕ} (S : Fin k → Finset V) (i : Fin k) :
    C G A₁₂ B₂ S i =
      A₁₂.filter (fun x ↦ ∃ y ∈ S i, B₂.filter (fun z ↦ G.Adj x z) = {y}) := (rfl)

/-- Membership characterization for `C`. -/
@[simp, grind =]
theorem mem_C_iff [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A₁₂ B₂ : Finset V}
    {k : ℕ} {S : Fin k → Finset V} {i : Fin k} {x : V} :
    x ∈ C G A₁₂ B₂ S i ↔
      x ∈ A₁₂ ∧ ∃ y ∈ S i, B₂.filter (fun z ↦ G.Adj x z) = {y} :=
  Finset.mem_filter

/-- Subset `Z` of `A₁₂`: vertices `x ∈ A₁₂` with no neighbors in `B₂`. -/
def Z [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A₁₂ B₂ : Finset V) : Finset V :=
  A₁₂.filter fun x ↦ B₂.filter (fun y ↦ G.Adj x y) = ∅

/-- Definitional unfolding of `Z`. -/
theorem Z_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A₁₂ B₂ : Finset V) :
    Z G A₁₂ B₂ = A₁₂.filter (fun x ↦ B₂.filter (fun y ↦ G.Adj x y) = ∅) := (rfl)

/-- Membership characterization for `Z`. -/
@[simp, grind =]
theorem mem_Z_iff [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {A₁₂ B₂ : Finset V}
    {x : V} :
    x ∈ Z G A₁₂ B₂ ↔ x ∈ A₁₂ ∧ B₂.filter (fun y ↦ G.Adj x y) = ∅ :=
  Finset.mem_filter

/-- Residual subset `A₁* = A₁₂ \ (Z ∪ ⋃_{i} C_i)` of `A₁₂`. -/
def A₁_star [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A₁₂ B₂ : Finset V)
    {k : ℕ} (S : Fin k → Finset V) : Finset V :=
  A₁₂ \ (Z G A₁₂ B₂ ∪ Finset.univ.biUnion (C G A₁₂ B₂ S))

/-- Definitional unfolding of `A₁_star`. -/
theorem A₁_star_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A₁₂ B₂ : Finset V) {k : ℕ} (S : Fin k → Finset V) :
    A₁_star G A₁₂ B₂ S =
      A₁₂ \ (Z G A₁₂ B₂ ∪ Finset.univ.biUnion (C G A₁₂ B₂ S)) := (rfl)

/-- Membership characterization for `A₁_star`. -/
@[simp, grind =]
theorem mem_A₁_star_iff [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A₁₂ B₂ : Finset V} {k : ℕ} {S : Fin k → Finset V} {x : V} :
    x ∈ A₁_star G A₁₂ B₂ S ↔
      x ∈ A₁₂ ∧ x ∉ Z G A₁₂ B₂ ∧ ∀ i : Fin k, x ∉ C G A₁₂ B₂ S i := by
  rw [A₁_star_def, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion, not_or, not_exists]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun i hiC ↦ h3 i ⟨Finset.mem_univ i, hiC⟩⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun i ⟨_, hiC⟩ ↦ h3 i hiC⟩⟩

/-- Subset `A_{1i}^*` of `A₁*`: vertices in `A₁*` whose `B₂`-neighbors lie in `⋃_{j ≤ i} S_j`
and meet both `⋃_{j < i} S_j` and `S_i`. -/
def A₁_star_i [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (A₁₂ B₂ : Finset V)
    {k : ℕ} (S : Fin k → Finset V) (i : Fin k) : Finset V :=
  (A₁_star G A₁₂ B₂ S).filter fun x ↦
    (B₂.filter (fun y ↦ G.Adj x y) ⊆
      Finset.univ.biUnion (fun j : Fin k ↦ if j ≤ i then S j else ∅)) ∧
    (∃ j < i, ((S j).filter (fun y ↦ G.Adj x y)).Nonempty) ∧
    ((S i).filter (fun y ↦ G.Adj x y)).Nonempty

/-- Definitional unfolding of `A₁_star_i`. -/
theorem A₁_star_i_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A₁₂ B₂ : Finset V) {k : ℕ} (S : Fin k → Finset V) (i : Fin k) :
    A₁_star_i G A₁₂ B₂ S i =
      (A₁_star G A₁₂ B₂ S).filter (fun x ↦
        (B₂.filter (fun y ↦ G.Adj x y) ⊆
          Finset.univ.biUnion (fun j : Fin k ↦ if j ≤ i then S j else ∅)) ∧
        (∃ j < i, ((S j).filter (fun y ↦ G.Adj x y)).Nonempty) ∧
        ((S i).filter (fun y ↦ G.Adj x y)).Nonempty) := (rfl)

/-- Membership characterization for `A₁_star_i`. -/
@[simp, grind =]
theorem mem_A₁_star_i_iff [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A₁₂ B₂ : Finset V} {k : ℕ} {S : Fin k → Finset V} {i : Fin k} {x : V} :
    x ∈ A₁_star_i G A₁₂ B₂ S i ↔
      x ∈ A₁_star G A₁₂ B₂ S ∧
        (B₂.filter (fun y ↦ G.Adj x y) ⊆
          Finset.univ.biUnion (fun j : Fin k ↦ if j ≤ i then S j else ∅)) ∧
        (∃ j < i, ((S j).filter (fun y ↦ G.Adj x y)).Nonempty) ∧
        ((S i).filter (fun y ↦ G.Adj x y)).Nonempty :=
  Finset.mem_filter

/-- Cardinality inequality `|S_i^1| ≤ |C_i|`. -/
theorem card_S1_le_card_C [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A₁₂ B₂ : Finset V) {k : ℕ} (S : Fin k → Finset V) (i : Fin k) :
    (S1 G A₁₂ B₂ S i).card ≤ (C G A₁₂ B₂ S i).card := by
  classical
  have hex : ∀ y ∈ S1 G A₁₂ B₂ S i, ∃ x ∈ A₁₂, B₂.filter (fun z ↦ G.Adj x z) = {y} :=
    fun y hy ↦ (mem_S1_iff.mp hy).2
  let f : V → V := fun y ↦ if hy : y ∈ S1 G A₁₂ B₂ S i then Classical.choose (hex y hy) else y
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro y hy
    have hy' : y ∈ S1 G A₁₂ B₂ S i := Finset.mem_coe.mp hy
    have hspec := Classical.choose_spec (hex y hy')
    dsimp only [f]
    rw [dite_eq_left hy']
    exact Finset.mem_coe.mpr (mem_C_iff.mpr ⟨hspec.1, y, (mem_S1_iff.mp hy').1, hspec.2⟩)
  · intro y₁ hy₁ y₂ hy₂ heq
    have hy₁' : y₁ ∈ S1 G A₁₂ B₂ S i := Finset.mem_coe.mp hy₁
    have hy₂' : y₂ ∈ S1 G A₁₂ B₂ S i := Finset.mem_coe.mp hy₂
    dsimp only [f] at heq
    rw [dite_eq_left hy₁', dite_eq_left hy₂'] at heq
    have h1 := (Classical.choose_spec (hex y₁ hy₁')).2
    have h2 := (Classical.choose_spec (hex y₂ hy₂')).2
    rw [heq] at h1
    exact Finset.singleton_injective (h1.symm.trans h2)

/-- Pairwise disjointness of `C_i` for `i : Fin k`. -/
theorem C_pairwiseDisjoint [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A₁₂ B₂ : Finset V) {k : ℕ} {S : Fin k → Finset V}
    (hS_disj : (Set.univ : Set (Fin k)).PairwiseDisjoint S) :
    (Set.univ : Set (Fin k)).PairwiseDisjoint (C G A₁₂ B₂ S) := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
  obtain ⟨_, y₁, hy₁S, hy₁_eq⟩ := mem_C_iff.mp hxi
  obtain ⟨_, y₂, hy₂S, hy₂_eq⟩ := mem_C_iff.mp hxj
  have hy_eq : y₁ = y₂ := Finset.singleton_injective (hy₁_eq.symm.trans hy₂_eq)
  exact Finset.disjoint_left.mp (hS_disj (Set.mem_univ i) (Set.mem_univ j) hij)
    hy₁S (hy_eq ▸ hy₂S)

/-- Disjointness of `Z` and `⋃_i C_i`. -/
theorem disjoint_Z_biUnion_C [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A₁₂ B₂ : Finset V) {k : ℕ} (S : Fin k → Finset V) :
    Disjoint (Z G A₁₂ B₂) (Finset.univ.biUnion (C G A₁₂ B₂ S)) := by
  refine Finset.disjoint_left.mpr fun x hxZ hxC ↦ ?_
  obtain ⟨_, y, _, hy_eq⟩ := mem_C_iff.mp (Finset.mem_biUnion.mp hxC).choose_spec.2
  have hemp := (mem_Z_iff.mp hxZ).2
  rw [hy_eq] at hemp
  exact Finset.singleton_ne_empty y hemp

/-- Exact partition of `A₁₂` into `Z`, `C_i` (`i : Fin k`), and `A₁*`. -/
theorem union_Z_biUnion_C_A₁_star [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A₁₂ B₂ : Finset V) {k : ℕ} (S : Fin k → Finset V) :
    Z G A₁₂ B₂ ∪ Finset.univ.biUnion (C G A₁₂ B₂ S) ∪ A₁_star G A₁₂ B₂ S = A₁₂ := by
  rw [A₁_star_def]
  refine Finset.union_sdiff_of_subset (Finset.union_subset ?_ ?_)
  · rw [Z_def]; exact Finset.filter_subset _ _
  · exact Finset.biUnion_subset.mpr fun _ _ ↦ by rw [C_def]; exact Finset.filter_subset _ _

/-- Cardinality decomposition `|A₁₂| = |Z| + ∑ i, |C_i| + |A₁*|`. -/
theorem card_A₁₂_eq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A₁₂ B₂ : Finset V) {k : ℕ} {S : Fin k → Finset V}
    (hS_disj : (Set.univ : Set (Fin k)).PairwiseDisjoint S) :
    A₁₂.card =
      (Z G A₁₂ B₂).card + (∑ i : Fin k, (C G A₁₂ B₂ S i).card) +
        (A₁_star G A₁₂ B₂ S).card := by
  have hd1 := disjoint_Z_biUnion_C G A₁₂ B₂ S
  have hd2 : Disjoint (Z G A₁₂ B₂ ∪ Finset.univ.biUnion (C G A₁₂ B₂ S))
      (A₁_star G A₁₂ B₂ S) := Finset.disjoint_sdiff
  have hunion := union_Z_biUnion_C_A₁_star G A₁₂ B₂ S
  conv_lhs => rw [← hunion]
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_biUnion fun i _ j _ hij ↦
      C_pairwiseDisjoint G A₁₂ B₂ hS_disj (Set.mem_univ i) (Set.mem_univ j) hij]

/-- Every vertex in `A₁*` has at least two neighbors in `B₂`. -/
theorem two_le_card_filter_of_mem_A₁_star [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A₁₂ B₂ : Finset V) {k : ℕ} {S : Fin k → Finset V}
    (hS_union : Finset.univ.biUnion S = B₂) {x : V} (hx : x ∈ A₁_star G A₁₂ B₂ S) :
    2 ≤ (B₂.filter (fun y ↦ G.Adj x y)).card := by
  obtain ⟨hxA₁₂, hxZ, hxC⟩ := mem_A₁_star_iff.mp hx
  let Nx := B₂.filter (fun y ↦ G.Adj x y)
  have hne : Nx.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hxZ (mem_Z_iff.mpr ⟨hxA₁₂, hemp⟩)
  by_contra hlt
  have h1 : Nx.card = 1 := by
    have hpos := Finset.card_pos.mpr hne
    dsimp only [Nx] at hpos hlt ⊢
    omega
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp h1
  have hyB₂ : y ∈ B₂ := (Finset.mem_filter.mp (hy_eq ▸ Finset.mem_singleton_self y)).1
  rw [← hS_union, Finset.mem_biUnion] at hyB₂
  obtain ⟨i, _, hyS⟩ := hyB₂
  exact hxC i (mem_C_iff.mpr ⟨hxA₁₂, y, hyS, hy_eq⟩)

/-- Identity `A_{12}^1 = A₁*` whenever the parts `S_i` cover `B₂`. -/
theorem A₁₂_one_eq_A₁_star [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A₁₂ B₂ : Finset V) {k : ℕ} {S : Fin k → Finset V}
    (hS_union : Finset.univ.biUnion S = B₂) :
    A₁₂_one G A₁₂ B₂ = A₁_star G A₁₂ B₂ S := by
  ext x
  rw [mem_A₁₂_one_iff]
  constructor
  · rintro ⟨hxA₁₂, h2⟩
    refine mem_A₁_star_iff.mpr ⟨hxA₁₂, ?_, ?_⟩
    · intro hxZ
      have hemp := (mem_Z_iff.mp hxZ).2
      rw [hemp, Finset.card_empty] at h2
      omega
    · intro i hxC
      obtain ⟨_, y, _, hy_eq⟩ := mem_C_iff.mp hxC
      rw [hy_eq, Finset.card_singleton] at h2
      omega
  · intro hx
    exact ⟨(mem_A₁_star_iff.mp hx).1,
      two_le_card_filter_of_mem_A₁_star G A₁₂ B₂ hS_union hx⟩

/-- No vertex in `A₁*` has its entire `B₂`-neighborhood contained in `S_k`, derived from
`claim_Sk_ind` (`N_G(A_{12}^k) ∩ S_k = ∅`). -/
theorem not_B2_filter_subset_Sk_of_mem_A₁_star [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A₁₂ B₂ : Finset V} {k : ℕ} (hk : 2 ≤ k)
    (sp : CaseTwoSplit G A₁₂ B₂ k)
    (hdeg : ∀ y ∈ B₂, (A₁₂.filter (fun x ↦ G.Adj y x)).card ≤ k - 1)
    {x : V} (hx : x ∈ A₁_star G A₁₂ B₂ sp.S) :
    ¬ (B₂.filter (fun y ↦ G.Adj x y) ⊆ sp.S ⟨k - 1, by omega⟩) := by
  intro hsub
  have hx_one : x ∈ A₁₂_one G A₁₂ B₂ :=
    (A₁₂_one_eq_A₁_star G A₁₂ B₂ sp.biUnion_S_eq).symm ▸ hx
  have hx_stage : x ∈ A₁₂_stage G A₁₂ B₂ sp.S (k - 1) := by
    refine mem_A₁₂_stage_iff.mpr ⟨hx_one, fun j hj ↦ ?_⟩
    have hj_ne : j ≠ ⟨k - 1, by omega⟩ := Fin.ne_of_val_ne (Nat.ne_of_lt hj)
    exact (sp.S_pairwiseDisjoint (Set.mem_univ j) (Set.mem_univ ⟨k - 1, by omega⟩)
      hj_ne).mono_right hsub
  have h2 : 2 ≤ (B₂.filter (fun y ↦ G.Adj x y)).card := (mem_A₁₂_one_iff.mp hx_one).2
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (B₂.filter (fun y ↦ G.Adj x y)).card)
  exact claim_Sk_ind hk sp hdeg x hx_stage v (hsub hv) (Finset.mem_filter.mp hv).2

/-- Pairwise disjointness of `A_{1i}^*` for `i : Fin k`. -/
theorem A₁_star_i_pairwiseDisjoint [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A₁₂ B₂ : Finset V) {k : ℕ} {S : Fin k → Finset V}
    (hS_sub : ∀ i : Fin k, S i ⊆ B₂)
    (hS_disj : (Set.univ : Set (Fin k)).PairwiseDisjoint S) :
    (Set.univ : Set (Fin k)).PairwiseDisjoint (A₁_star_i G A₁₂ B₂ S) := by
  have hlt_disj : ∀ {i₁ i₂ : Fin k}, i₁ < i₂ →
      Disjoint (A₁_star_i G A₁₂ B₂ S i₁) (A₁_star_i G A₁₂ B₂ S i₂) := by
    intro i₁ i₂ hlt
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have hsub₁ := (mem_A₁_star_i_iff.mp hx₁).2.1
    obtain ⟨y, hy₂⟩ := (mem_A₁_star_i_iff.mp hx₂).2.2.2
    have hyS₂ : y ∈ S i₂ := (Finset.mem_filter.mp hy₂).1
    have hxy : G.Adj x y := (Finset.mem_filter.mp hy₂).2
    have hy_in := hsub₁ (Finset.mem_filter.mpr ⟨hS_sub i₂ hyS₂, hxy⟩)
    obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp hy_in
    split_ifs at hyj with hji
    · have hj_ne : j ≠ i₂ := ne_of_lt (lt_of_le_of_lt hji hlt)
      exact Finset.disjoint_left.mp
        (hS_disj (Set.mem_univ j) (Set.mem_univ i₂) hj_ne) hyj hyS₂
    · exact Finset.notMem_empty y hyj
  intro i₁ _ i₂ _ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_disj hlt
  · exact (hlt_disj hgt).symm

/-- Eq. (10) (`\label{eqn:sum-of-A_{1i}}` of `arXiv:2304.14172v3`):
`∑ i : Fin k, |A_{1i}^*| ≤ |A₁*|`. -/
theorem sum_card_A₁_star_i_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A₁₂ B₂ : Finset V) {k : ℕ} {S : Fin k → Finset V}
    (hS_sub : ∀ i : Fin k, S i ⊆ B₂)
    (hS_disj : (Set.univ : Set (Fin k)).PairwiseDisjoint S) :
    ∑ i : Fin k, (A₁_star_i G A₁₂ B₂ S i).card ≤ (A₁_star G A₁₂ B₂ S).card := by
  rw [← Finset.card_biUnion fun i _ j _ hij ↦
    A₁_star_i_pairwiseDisjoint G A₁₂ B₂ hS_sub hS_disj (Set.mem_univ i) (Set.mem_univ j) hij]
  refine Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ ↦ ?_)
  rw [A₁_star_i_def]
  exact Finset.filter_subset _ _

/-- Dichotomy for `x ∈ A₁*` with a neighbor in `S i`: either `x` has a neighbor in `T (i.1 + 1)`
or `x ∈ A_{1i}^*`. -/
theorem mem_A₁_star_i_or_adj_T_succ [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A₁₂ B₂ : Finset V} {k : ℕ} (hk : 2 ≤ k) (sp : CaseTwoSplit G A₁₂ B₂ k)
    (hdeg : ∀ y ∈ B₂, (A₁₂.filter (fun x ↦ G.Adj y x)).card ≤ k - 1)
    {x : V} (hx : x ∈ A₁_star G A₁₂ B₂ sp.S) (i : Fin k)
    (hne_Si : ((sp.S i).filter (fun y ↦ G.Adj x y)).Nonempty) :
    ((sp.T (i.1 + 1)).filter (fun y ↦ G.Adj x y)).Nonempty ∨
      x ∈ A₁_star_i G A₁₂ B₂ sp.S i := by
  by_cases hT : ((sp.T (i.1 + 1)).filter (fun y ↦ G.Adj x y)).Nonempty
  · exact Or.inl hT
  · right
    rw [Finset.not_nonempty_iff_eq_empty] at hT
    have hsub_le : B₂.filter (fun y ↦ G.Adj x y) ⊆
        Finset.univ.biUnion (fun j : Fin k ↦ if j ≤ i then sp.S j else ∅) := by
      intro y hy
      have hyB₂ : y ∈ B₂ := (Finset.mem_filter.mp hy).1
      have hxy : G.Adj x y := (Finset.mem_filter.mp hy).2
      rw [← sp.biUnion_S_eq, Finset.mem_biUnion] at hyB₂
      obtain ⟨j, _, hySj⟩ := hyB₂
      have hji : j ≤ i := by
        by_contra hnot
        have hij : i < j := lt_of_not_ge hnot
        have hyT : y ∈ sp.T (i.1 + 1) := by
          rw [sp.T_succ_eq_biUnion i]
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, hySj⟩
        have hy_in : y ∈ (sp.T (i.1 + 1)).filter (fun z ↦ G.Adj x z) :=
          Finset.mem_filter.mpr ⟨hyT, hxy⟩
        rw [hT] at hy_in
        exact Finset.notMem_empty y hy_in
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        by rw [ite_eq_left_iff.mpr (fun h ↦ absurd hji h)]; exact hySj⟩
    have hex_lt : ∃ j < i, ((sp.S j).filter (fun y ↦ G.Adj x y)).Nonempty := by
      by_contra hno
      push Not at hno
      have hsub_Si : B₂.filter (fun y ↦ G.Adj x y) ⊆ sp.S i := by
        intro y hy
        obtain ⟨j, _, hyj⟩ := Finset.mem_biUnion.mp (hsub_le hy)
        split_ifs at hyj with hji
        · rcases eq_or_lt_of_le hji with rfl | hlt
          · exact hyj
          · have hxy : G.Adj x y := (Finset.mem_filter.mp hy).2
            have hy_in : y ∈ (sp.S j).filter (fun z ↦ G.Adj x z) :=
              Finset.mem_filter.mpr ⟨hyj, hxy⟩
            rw [hno j hlt] at hy_in
            exact (Finset.notMem_empty y hy_in).elim
        · exact absurd hyj (Finset.notMem_empty y)
      by_cases hilt : i.1 + 1 < k
      · exact sp.S_good i hilt x (mem_A₁_star_iff.mp hx).1
          (two_le_card_filter_of_mem_A₁_star G A₁₂ B₂ sp.biUnion_S_eq hx) hsub_Si
      · have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        exact not_B2_filter_subset_Sk_of_mem_A₁_star hk sp hdeg hx (hi_eq ▸ hsub_Si)
    exact mem_A₁_star_i_iff.mpr ⟨hx, hsub_le, hex_lt, hne_Si⟩

/-- Maximality injection bound (`arxiv.tex:851-859` of `arXiv:2304.14172v3`):
`∑ j : Fin (k - 1), |T_{j+1}| ≤ |A₁*|`. -/
theorem sum_card_T_succ_le [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A₁₂ B₂ : Finset V} {k : ℕ} (hk : 2 ≤ k) (sp : CaseTwoSplit G A₁₂ B₂ k) :
    ∑ j : Fin (k - 1), (sp.T (j.1 + 1)).card ≤ (A₁_star G A₁₂ B₂ sp.S).card := by
  classical
  let P : Finset (Σ _ : Fin (k - 1), V) :=
    (Finset.univ : Finset (Fin (k - 1))).sigma fun j ↦ sp.T (j.1 + 1)
  have hP_card : P.card = ∑ j : Fin (k - 1), (sp.T (j.1 + 1)).card := Finset.card_sigma _ _
  have hex : ∀ p ∈ P, ∃ x ∈ A₁₂, 2 ≤ (B₂.filter (fun y ↦ G.Adj x y)).card ∧
      G.Adj x p.2 ∧ B₂.filter (fun y ↦ G.Adj x y) ⊆ insert p.2 (sp.S ⟨p.1.1, by omega⟩) := by
    intro ⟨j, v⟩ hp
    have hv : v ∈ sp.T (j.1 + 1) := (Finset.mem_sigma.mp hp).2
    exact sp.T_maximality ⟨j.1, by omega⟩ (by dsimp only; omega) v hv
  let f : (Σ _ : Fin (k - 1), V) → V := fun p ↦
    if hp : p ∈ P then Classical.choose (hex p hp) else p.2
  rw [← hP_card]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro p hp
    have hp' : p ∈ P := Finset.mem_coe.mp hp
    have hspec := Classical.choose_spec (hex p hp')
    dsimp only [f]
    rw [dite_eq_left hp']
    refine Finset.mem_coe.mpr (mem_A₁_star_iff.mpr ⟨hspec.1, ?_, ?_⟩)
    · intro hxZ
      have hemp := (mem_Z_iff.mp hxZ).2
      have h2 := hspec.2.1
      rw [hemp, Finset.card_empty] at h2
      omega
    · intro i hxC
      obtain ⟨_, y, _, hy_eq⟩ := mem_C_iff.mp hxC
      have h2 := hspec.2.1
      rw [hy_eq, Finset.card_singleton] at h2
      omega
  · intro ⟨j₁, v₁⟩ hp₁ ⟨j₂, v₂⟩ hp₂ heq
    have hp₁' : (⟨j₁, v₁⟩ : Σ _ : Fin (k - 1), V) ∈ P := Finset.mem_coe.mp hp₁
    have hp₂' : (⟨j₂, v₂⟩ : Σ _ : Fin (k - 1), V) ∈ P := Finset.mem_coe.mp hp₂
    dsimp only [f] at heq
    rw [dite_eq_left hp₁', dite_eq_left hp₂'] at heq
    have h1 := Classical.choose_spec (hex ⟨j₁, v₁⟩ hp₁')
    have h2 := Classical.choose_spec (hex ⟨j₂, v₂⟩ hp₂')
    set x := Classical.choose (hex ⟨j₁, v₁⟩ hp₁')
    have h2' : x ∈ A₁₂ ∧ 2 ≤ (B₂.filter (fun y ↦ G.Adj x y)).card ∧
        G.Adj x v₂ ∧ B₂.filter (fun y ↦ G.Adj x y) ⊆ insert v₂ (sp.S ⟨j₂.1, by omega⟩) :=
      heq ▸ h2
    have hv₁T : v₁ ∈ sp.T (j₁.1 + 1) := (Finset.mem_sigma.mp hp₁').2
    have hv₂T : v₂ ∈ sp.T (j₂.1 + 1) := (Finset.mem_sigma.mp hp₂').2
    have hv₁B₂ : v₁ ∈ B₂ :=
      sp.T_subset_B₂ ⟨j₁.1, by omega⟩
        (sp.T_antitone_le (by dsimp only; omega) (by omega) hv₁T)
    have hlt_absurd : ∀ {a b : Fin (k - 1)} {va vb : V},
        va ∈ sp.T (a.1 + 1) → vb ∈ sp.T (b.1 + 1) →
        2 ≤ (B₂.filter (fun y ↦ G.Adj x y)).card →
        (B₂.filter (fun y ↦ G.Adj x y) ⊆ insert va (sp.S ⟨a.1, by omega⟩)) →
        (B₂.filter (fun y ↦ G.Adj x y) ⊆ insert vb (sp.S ⟨b.1, by omega⟩)) →
        a < b → False := by
      intro a b va vb _ hvbT h2x hsub_a hsub_b hlt
      have hw_ex : ∃ w ∈ B₂.filter (fun y ↦ G.Adj x y), w ≠ va := by
        by_contra hall
        push Not at hall
        have hle1 :=
          (Finset.card_le_card (fun w hw ↦ Finset.mem_singleton.mpr (hall w hw))).trans_eq
            (Finset.card_singleton va)
        omega
      obtain ⟨w, hw, hwva⟩ := hw_ex
      have hwSa : w ∈ sp.S ⟨a.1, by omega⟩ :=
        (Finset.mem_insert.mp (hsub_a hw)).resolve_left hwva
      have hw_eq_vb : w = vb := by
        rcases Finset.mem_insert.mp (hsub_b hw) with rfl | hwSb
        · rfl
        · have hne_fin : (⟨a.1, by omega⟩ : Fin k) ≠ ⟨b.1, by omega⟩ :=
            Fin.ne_of_val_ne (by dsimp only; exact Nat.ne_of_lt hlt)
          exact absurd hwSb (Finset.disjoint_left.mp
            (sp.S_pairwiseDisjoint (Set.mem_univ _) (Set.mem_univ _) hne_fin) hwSa)
      have hvb_in : vb ∈ sp.T (a.1 + 1) :=
        sp.T_antitone_le (by omega) (by omega) hvbT
      rw [sp.T_succ ⟨a.1, by omega⟩] at hvb_in
      exact (Finset.mem_sdiff.mp hvb_in).2 (hw_eq_vb ▸ hwSa)
    have hj_eq : j₁ = j₂ := by
      by_contra hne_j
      rcases lt_or_gt_of_ne hne_j with hlt | hgt
      · exact hlt_absurd hv₁T hv₂T h1.2.1 h1.2.2.2 h2'.2.2.2 hlt
      · exact hlt_absurd hv₂T hv₁T h2'.2.1 h2'.2.2.2 h1.2.2.2 hgt
    subst hj_eq
    have hv₁_not_S : v₁ ∉ sp.S ⟨j₁.1, by omega⟩ := by
      have h := hv₁T
      rw [sp.T_succ ⟨j₁.1, by omega⟩] at h
      exact (Finset.mem_sdiff.mp h).2
    have hv₁_mem : v₁ ∈ B₂.filter (fun y ↦ G.Adj x y) := Finset.mem_filter.mpr ⟨hv₁B₂, h1.2.2.1⟩
    have hv_eq : v₁ = v₂ :=
      (Finset.mem_insert.mp (h2'.2.2.2 hv₁_mem)).resolve_right hv₁_not_S
    subst hv_eq
    rfl

end CaseTwoPartitionSetup

end Papers.arxiv_2304_14172
