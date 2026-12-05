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

public import Papers.arxiv_2304_14172.CaseOne

/-!
# Case 2 (`k ≥ 2`): Covering, Component-Cut, and Strong-Deletion Helpers

Reusable auxiliary lemmas for Claims 3.4 and 3.5 in Section 3 of *A sufficient condition for a
hypergraph to have a Berge-$k$-factor* (`arXiv:2304.14172v3`, by Yuping Gao, Songling Shan, and
Gexin Yu):

- Cross-edge decomposition over `nonSingletonOddComps` for subsets `S ⊆ B`.
- Covering lemmas in `U ∩ Y = remVerts A B ∩ Y` (`exists_cover_remVerts_Y_of_step`) and vertex-cut
  lemmas inside non-singleton odd components (`exists_comp_cut_all`,
  `exists_comp_cut_at_most_one`).
- Strong-deletion component-count lower bounds (`strongDeleteCompCount_ge_of_A_deleted` and
  `strongDeleteCompCount_ge_Si`).
- Disjoint-family cardinality bound (`ncard_filter_disjoint_ge`) and `barrierH` (`q(Z)`) bound
  (`barrierH_le_nonSingletonOddComps`).
-/

public section

namespace Papers.arxiv_2304_14172

open SimpleGraph

section CaseTwoHelpers

variable {V : Type*}

private lemma not_adj_of_mem_Y {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) {u v : V} (hu : u ∈ Y) (hv : v ∈ Y) :
    ¬ G.Adj u v := fun hadj ↦
  Set.disjoint_left.mp hXY.disjoint (hXY.mem_of_mem_adj' hv hadj) hu

private lemma notMem_strongDeleteVerts_of_mem_Y {G : SimpleGraph V} {X Y W : Set V}
    (hXY : G.IsBipartiteWith X Y) (hWY : W ⊆ Y) {y : V} (hyY : y ∈ Y) (hyW : y ∉ W) :
    y ∉ strongDeleteVerts G W := by
  rw [mem_strongDeleteVerts_iff]
  rintro (h | ⟨w, hwW, hwy⟩)
  · exact hyW h
  · exact not_adj_of_mem_Y hXY (hWY hwW) hyY hwy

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

/-- Cross-edges between `remNonSingletonVerts` (`U \ U₀`) and any `S ⊆ B` decompose as the sum
over `nonSingletonOddComps`. -/
theorem crossEdgeCount_remNonSingletonVerts_eq_sum_of_subset_B [Finite V]
    {G : SimpleGraph V} {X Y : Set V} (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ)
    {k : ℕ} (heven : Even (k * Y.ncard)) {A B S : Finset V} (hB : IsBiasedBarrier G X k A B)
    (hSB : S ⊆ B) :
    G.crossEdgeCount (remNonSingletonVerts G X k A B) S =
      ∑ D ∈ (Set.toFinite (nonSingletonOddComps G X k A B)).toFinset,
        G.crossEdgeCount (compVerts D) S := by
  classical
  let H := ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe
  have _ : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk fun C ↦ C.ind fun x ↦ ⟨x, rfl⟩
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let nonS1 : Finset H.ConnectedComponent :=
    Finset.univ.filter (· ∉ singletonXOddComps G X k A B)
  have hbiUnion : remNonSingletonVerts G X k A B = nonS1.biUnion compVerts := by
    ext v
    simp only [mem_remNonSingletonVerts_iff, mem_remVerts_iff, mem_singletonXVerts_iff,
      Finset.mem_biUnion, nonS1, Finset.mem_filter, Finset.mem_univ, true_and, mem_compVerts_iff]
    constructor
    · rintro ⟨⟨hvA, hvB⟩, hvU₀⟩
      have hv' : v ∈ ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts :=
        ⟨Set.mem_univ v, by simp [hvA, hvB]⟩
      let C := H.connectedComponentMk ⟨v, hv'⟩
      have hvC : ⟨v, hv'⟩ ∈ C.supp := (ConnectedComponent.mem_supp_iff _ _).mpr rfl
      refine ⟨C, fun hCS₁ ↦ hvU₀ ⟨C, hCS₁, ⟨v, hv'⟩, hvC, rfl⟩, hv', hvC⟩
    · rintro ⟨C, hCnS₁, hv', hvC⟩
      refine ⟨⟨fun h ↦ hv'.2 (Or.inl h), fun h ↦ hv'.2 (Or.inr h)⟩, ?_⟩
      rintro ⟨D, hDS₁, u, huD, huv⟩
      have hEq : (⟨v, hv'⟩ : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts) =
          u := Subtype.ext huv.symm
      have hCD : C = D := ConnectedComponent.eq_of_common_vertex hvC (hEq ▸ huD)
      exact hCnS₁ (hCD ▸ hDS₁)
  have hdisj : ∀ C₁ ∈ nonS1, ∀ C₂ ∈ nonS1, C₁ ≠ C₂ → Disjoint (compVerts C₁) (compVerts C₂) :=
    fun _ _ _ _ hne ↦ disjoint_compVerts hne
  rw [hbiUnion, SimpleGraph.crossEdgeCount_comm,
    crossEdgeCount_biUnion_right G S nonS1 compVerts hdisj]
  let nonSingFin := (Set.toFinite (nonSingletonOddComps G X k A B)).toFinset
  have hsub : nonSingFin ⊆ nonS1 := by
    intro D hD
    simp only [nonSingFin, Set.Finite.mem_toFinset, mem_nonSingletonOddComps_iff] at hD
    simp only [nonS1, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hD.2
  simp_rw [SimpleGraph.crossEdgeCount_comm G S]
  symm
  refine Finset.sum_subset (f := fun D ↦ G.crossEdgeCount (compVerts D) S) hsub fun D hD1 hDnot ↦ ?_
  have hDeven : D ∉ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
      (A : Set V) (B : Set V) := by
    intro hDodd
    apply hDnot
    rw [Set.Finite.mem_toFinset]
    exact mem_nonSingletonOddComps_iff.mpr ⟨hDodd, (Finset.mem_filter.mp hD1).2⟩
  rw [SimpleGraph.crossEdgeCount_def (G := G)]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  obtain ⟨_, hvD⟩ := mem_compVerts_iff.mp hv
  have h0 := hB.crossEdgeCount_eq_zero_of_even hXY hcov heven hDeven hvD
  rw [SimpleGraph.crossEdgeCount_def, Finset.sum_singleton] at h0
  have h1 := Finset.sum_eq_zero_iff.mp h0 s (hSB hs)
  by_cases hadj : G.Adj v s
  · simp only [hadj, ↓reduceIte] at h1
    omega
  · simp [hadj]

private lemma card_filter_adj_le_crossEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (D S : Finset V) :
    (D.filter (fun x ↦ ∃ s ∈ S, G.Adj x s)).card ≤ G.crossEdgeCount D S := by
  classical
  let M := D.filter (fun x ↦ ∃ s ∈ S, G.Adj x s)
  have h1 : M.card = ∑ x ∈ D, if ∃ s ∈ S, G.Adj x s then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
  rw [h1, SimpleGraph.crossEdgeCount_eq_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  split_ifs with hex
  · obtain ⟨s, hsS, hxs⟩ := hex
    have hle : (if G.Adj x s then 1 else 0) ≤ ∑ w ∈ S, if G.Adj x w then 1 else 0 :=
      Finset.single_le_sum (f := fun w ↦ if G.Adj x w then 1 else 0)
        (fun _ _ ↦ Nat.zero_le _) hsS
    simpa only [hxs, ↓reduceIte] using hle
  · exact Nat.zero_le _

/-- Every subset `F ⊆ A ∩ X` whose elements each admit a neighbor in `remVerts A B ∩ Y` can be
covered by a set `U ⊆ remVerts A B ∩ Y` of size at most `F.card`. -/
theorem exists_cover_remVerts_Y_of_step {G : SimpleGraph V}
    {A B F : Finset V} {Y : Set V}
    (hstep : ∀ x ∈ F, ∃ y ∈ remVerts A B ∩ Y, G.Adj x y) :
    ∃ U : Finset V, (U : Set V) ⊆ remVerts A B ∩ Y ∧ U.card ≤ F.card ∧
      ∀ x ∈ F, ∃ y ∈ U, G.Adj x y := by
  classical
  let f : V → V := fun x ↦ if hx : x ∈ F then Classical.choose (hstep x hx) else x
  refine ⟨F.image f, ?_, Finset.card_image_le, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    dsimp only [f]
    split_ifs
    exact (Classical.choose_spec (hstep x hx)).1
  · intro x hx
    refine ⟨f x, Finset.mem_image_of_mem f hx, ?_⟩
    dsimp only [f]
    split_ifs
    exact (Classical.choose_spec (hstep x hx)).2

/-- For a non-singleton odd component `D` and `S ⊆ B`, there is `W_D ⊆ compVerts D ∩ Y` of size
at most `e_G(D, S)` cutting all edges between `compVerts D \ (W_D ∪ N_G(W_D))` and `S`. -/
theorem exists_comp_cut_all [Finite V] {G : SimpleGraph V}
    {X Y : Set V} (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    {A B S : Finset V} (hB : IsBiasedBarrier G X k A B) (hSB : S ⊆ B)
    {D : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent}
    (hD : D ∈ nonSingletonOddComps G X k A B) :
    ∃ W_D : Finset V, W_D ⊆ compVerts D ∧ (W_D : Set V) ⊆ Y ∧
      W_D.card ≤ G.crossEdgeCount (compVerts D) S ∧
      ∀ x ∈ compVerts D, x ∉ strongDeleteVerts G (W_D : Set V) → ∀ s ∈ S, ¬ G.Adj x s := by
  classical
  let M := (compVerts D).filter (fun x ↦ ∃ s ∈ S, G.Adj x s)
  have hex : ∀ x ∈ M, ∃ y ∈ compVerts D, y ∈ Y ∧ G.Adj x y := by
    intro x hx
    obtain ⟨hxD, s, hsS, hxs⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hxSupp⟩ := mem_compVerts_iff.mp hxD
    have hne : (G.neighborSet x ∩ (B : Set V)).Nonempty :=
      ⟨s, (G.mem_neighborSet x s).mpr hxs, hSB hsS⟩
    obtain ⟨_, w, hwSupp, hwY, hxw⟩ :=
      nonSingletonOddComps_mem_X_and_exists_Y_neighbor hXY hcov hB hD hxSupp hne
    exact ⟨w.1, mem_compVerts_iff.mpr ⟨w.2, hwSupp⟩, hwY, hxw⟩
  let f : V → V := fun x ↦ if hx : x ∈ M then Classical.choose (hex x hx) else x
  refine ⟨M.image f, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    dsimp only [f]
    split_ifs
    exact (Classical.choose_spec (hex x hx)).1
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    dsimp only [f]
    split_ifs
    exact (Classical.choose_spec (hex x hx)).2.1
  · exact Finset.card_image_le.trans (card_filter_adj_le_crossEdgeCount G (compVerts D) S)
  · intro x hxD hxnot s hsS hxs
    have hxM : x ∈ M := Finset.mem_filter.mpr ⟨hxD, s, hsS, hxs⟩
    have hspec := Classical.choose_spec (hex x hxM)
    have hfx : f x ∈ M.image f := Finset.mem_image_of_mem f hxM
    have hadj : G.Adj (f x) x := by
      dsimp only [f]
      split_ifs
      exact hspec.2.2.symm
    exact hxnot (mem_strongDeleteVerts_iff.mpr (Or.inr ⟨f x, Finset.mem_coe.mpr hfx, hadj⟩))

/-- For a non-singleton odd component `D` and `S ⊆ B`, there is `W_D ⊆ compVerts D ∩ Y` of size
at most `e_G(D, S) - 1` such that at most one vertex of `compVerts D \ (W_D ∪ N_G(W_D))` is
adjacent to `S`. -/
theorem exists_comp_cut_at_most_one [Finite V] {G : SimpleGraph V}
    {X Y : Set V} (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    {A B S : Finset V} (hB : IsBiasedBarrier G X k A B) (hSB : S ⊆ B)
    {D : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent}
    (hD : D ∈ nonSingletonOddComps G X k A B) :
    ∃ W_D : Finset V, W_D ⊆ compVerts D ∧ (W_D : Set V) ⊆ Y ∧
      W_D.card ≤ G.crossEdgeCount (compVerts D) S - 1 ∧
      ∃ x₀ : V, ∀ x ∈ compVerts D, x ∉ strongDeleteVerts G (W_D : Set V) →
        ∀ s ∈ S, G.Adj x s → x = x₀ := by
  classical
  let M := (compVerts D).filter (fun x ↦ ∃ s ∈ S, G.Adj x s)
  by_cases hM : M.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hM
    let M' := M.erase x₀
    have hex : ∀ x ∈ M', ∃ y ∈ compVerts D, y ∈ Y ∧ G.Adj x y := by
      intro x hx
      obtain ⟨hxD, s, hsS, hxs⟩ := Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)
      obtain ⟨_, hxSupp⟩ := mem_compVerts_iff.mp hxD
      have hne : (G.neighborSet x ∩ (B : Set V)).Nonempty :=
        ⟨s, (G.mem_neighborSet x s).mpr hxs, hSB hsS⟩
      obtain ⟨_, w, hwSupp, hwY, hxw⟩ :=
        nonSingletonOddComps_mem_X_and_exists_Y_neighbor hXY hcov hB hD hxSupp hne
      exact ⟨w.1, mem_compVerts_iff.mpr ⟨w.2, hwSupp⟩, hwY, hxw⟩
    let f : V → V := fun x ↦ if hx : x ∈ M' then Classical.choose (hex x hx) else x
    have hM_le := card_filter_adj_le_crossEdgeCount G (compVerts D) S
    have hM'_card : M'.card = M.card - 1 := Finset.card_erase_of_mem hx₀
    refine ⟨M'.image f, ?_, ?_, ?_, x₀, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      dsimp only [f]
      split_ifs
      exact (Classical.choose_spec (hex x hx)).1
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      dsimp only [f]
      split_ifs
      exact (Classical.choose_spec (hex x hx)).2.1
    · calc (M'.image f).card ≤ M'.card := Finset.card_image_le
        _ = M.card - 1 := hM'_card
        _ ≤ G.crossEdgeCount (compVerts D) S - 1 := Nat.sub_le_sub_right hM_le 1
    · intro x hxD hxnot s hsS hxs
      have hxM : x ∈ M := Finset.mem_filter.mpr ⟨hxD, s, hsS, hxs⟩
      by_contra hne
      have hxM' : x ∈ M' := Finset.mem_erase.mpr ⟨hne, hxM⟩
      have hspec := Classical.choose_spec (hex x hxM')
      have hadj : G.Adj (f x) x := by
        dsimp only [f]
        split_ifs
        exact hspec.2.2.symm
      exact hxnot (mem_strongDeleteVerts_iff.mpr
        (Or.inr ⟨f x, Finset.mem_coe.mpr (Finset.mem_image_of_mem f hxM'), hadj⟩))
  · rw [Finset.not_nonempty_iff_eq_empty] at hM
    refine ⟨∅, Finset.empty_subset _, by simp, by simp, D.nonempty_supp.some.1, ?_⟩
    intro x hxD _ s hsS hxs
    have hxM : x ∈ M := Finset.mem_filter.mpr ⟨hxD, s, hsS, hxs⟩
    rw [hM] at hxM
    exact (Finset.notMem_empty x hxM).elim

/-- Component-count lower bound in `G ⊖ W` when all of `A` and `B \ S` are strongly deleted and
each non-singleton odd component sends edges to at most one vertex of `S`. -/
theorem strongDeleteCompCount_ge_of_A_deleted [Finite V]
    {G : SimpleGraph V} {X Y : Set V} (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ)
    {k : ℕ} (heven : Even (k * Y.ncard)) {A B S : Finset V} (hB : IsBiasedBarrier G X k A B)
    (hSB : S ⊆ B) {W : Set V} (hWY : W ⊆ Y) (hSW : Disjoint (S : Set V) W)
    (hA_del : ∀ a ∈ A, a ∈ strongDeleteVerts G W)
    (hB_del : ∀ b ∈ B, b ∉ S → b ∈ strongDeleteVerts G W)
    (hD_one : ∀ D ∈ nonSingletonOddComps G X k A B,
      ∃ s₀ : V, ∀ x ∈ compVerts D, x ∉ strongDeleteVerts G W → ∀ s ∈ S, G.Adj x s → s = s₀)
    (N₀ : Finset ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent)
    (hN₀_mem : ∀ D ∈ N₀, D ∈ nonSingletonOddComps G X k A B)
    (hN₀_disj : ∀ D ∈ N₀, Disjoint (compVerts D : Set V) W)
    (hN₀_noS : ∀ D ∈ N₀, ∀ x ∈ compVerts D, ∀ s ∈ S, ¬ G.Adj x s) :
    S.card + N₀.card ≤ strongDeleteCompCount G W := by
  classical
  let H := ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe
  have _ : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk fun C ↦ C.ind fun x ↦ ⟨x, rfl⟩
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hBY : (B : Set V) ⊆ Y := hB.subset_Y hcov
  have hcomp_one : ∀ D : H.ConnectedComponent,
      ∃ s₀ : V, ∀ x ∈ compVerts D, x ∉ strongDeleteVerts G W → ∀ s ∈ S, G.Adj x s → s = s₀ := by
    intro D
    by_cases hD : D ∈ nonSingletonOddComps G X k A B
    · exact hD_one D hD
    · by_cases hDS₁ : D ∈ singletonXOddComps G X k A B
      · obtain ⟨hDS₁_odd, hDS₁_card, _⟩ := mem_singletonXOddComps_iff.mp hDS₁
        obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hDS₁_card
        have hvD : v ∈ D.supp := by rw [hv]; exact Set.mem_singleton v
        by_cases hexS : ∃ s ∈ S, G.Adj v.1 s
        · obtain ⟨s₀, hs₀S, hvs₀⟩ := hexS
          refine ⟨s₀, fun x hxD _ s hsS hxs ↦ ?_⟩
          obtain ⟨_, hxSupp⟩ := mem_compVerts_iff.mp hxD
          rw [hv, Set.mem_singleton_iff] at hxSupp
          have hxv : x = v.1 := congrArg Subtype.val hxSupp
          exact eq_of_adj_B_of_odd hXY hcov heven hB hDS₁_odd hvD (hSB hsS) (hSB hs₀S)
            (hxv ▸ hxs) hvs₀
        · push Not at hexS
          refine ⟨D.nonempty_supp.some.1, fun x hxD _ s hsS hxs ↦ ?_⟩
          obtain ⟨_, hxSupp⟩ := mem_compVerts_iff.mp hxD
          rw [hv, Set.mem_singleton_iff] at hxSupp
          have hxv : x = v.1 := congrArg Subtype.val hxSupp
          exact absurd (hxv ▸ hxs) (hexS s hsS)
      · refine ⟨D.nonempty_supp.some.1, fun x hxD _ s hsS hxs ↦ ?_⟩
        obtain ⟨_, hxSupp⟩ := mem_compVerts_iff.mp hxD
        have hDeven : D ∉ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
            (A : Set V) (B : Set V) := fun hodd ↦ hD (mem_nonSingletonOddComps_iff.mpr ⟨hodd, hDS₁⟩)
        exact absurd (hSB hsS) (Set.disjoint_left.mp
          (hB.disjoint_neighborSet_B_of_even hXY hcov heven hDeven hxSupp)
          ((G.mem_neighborSet x s).mpr hxs))
  have hnot_in_AB : ∀ u : ↥(strongDeleteVerts G W)ᶜ, u.1 ∉ S →
      u.1 ∈ ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts := by
    intro u huS
    refine ⟨Set.mem_univ _, ?_⟩
    rintro (huA | huB)
    · exact u.2 (hA_del u.1 huA)
    · exact u.2 (hB_del u.1 huB huS)
  let compOf : ∀ u : ↥(strongDeleteVerts G W)ᶜ, u.1 ∉ S → H.ConnectedComponent := fun u huS ↦
    H.connectedComponentMk ⟨u.1, hnot_in_AB u huS⟩
  let color : ↥(strongDeleteVerts G W)ᶜ → V ⊕ H.ConnectedComponent := fun u ↦
    if huS : u.1 ∈ S then Sum.inl u.1
    else
      let D := compOf u huS
      if ∃ x ∈ compVerts D, x ∉ strongDeleteVerts G W ∧ ∃ s ∈ S, G.Adj x s then
        Sum.inl (Classical.choose (hcomp_one D))
      else
        Sum.inr D
  have hcolor_S : ∀ {u : ↥(strongDeleteVerts G W)ᶜ} (huS : u.1 ∈ S), color u = Sum.inl u.1 := by
    intro u huS; dsimp only [color]; split_ifs; rfl
  have hcolor_comp : ∀ {u : ↥(strongDeleteVerts G W)ᶜ} (huS : u.1 ∉ S),
      color u =
        if ∃ x ∈ compVerts (compOf u huS), x ∉ strongDeleteVerts G W ∧ ∃ s ∈ S, G.Adj x s then
          Sum.inl (Classical.choose (hcomp_one (compOf u huS)))
        else
          Sum.inr (compOf u huS) := by
    intro u huS; dsimp only [color]; split_ifs <;> rfl
  have hcolor_step : ∀ {u v : ↥(strongDeleteVerts G W)ᶜ},
      (G.induce (strongDeleteVerts G W)ᶜ).Adj u v → color u = color v := by
    intro u v huv
    have hadj : G.Adj u.1 v.1 := SimpleGraph.induce_adj.mp huv
    by_cases huS : u.1 ∈ S
    · have hvS : v.1 ∉ S := fun hvS ↦
        not_adj_of_mem_Y hXY (hBY (hSB huS)) (hBY (hSB hvS)) hadj
      let D := compOf v hvS
      have hvD : v.1 ∈ compVerts D :=
        mem_compVerts_iff.mpr ⟨hnot_in_AB v hvS, (ConnectedComponent.mem_supp_iff D _).mpr rfl⟩
      have hex : ∃ x ∈ compVerts D, x ∉ strongDeleteVerts G W ∧ ∃ s ∈ S, G.Adj x s :=
        ⟨v.1, hvD, v.2, u.1, huS, hadj.symm⟩
      have hu_eq : u.1 = Classical.choose (hcomp_one D) :=
        Classical.choose_spec (hcomp_one D) v.1 hvD v.2 u.1 huS hadj.symm
      rw [hcolor_S huS, hcolor_comp hvS, ite_eq_left_iff.mpr (fun h ↦ absurd hex h), hu_eq]
    · by_cases hvS : v.1 ∈ S
      · let D := compOf u huS
        have huD : u.1 ∈ compVerts D :=
          mem_compVerts_iff.mpr ⟨hnot_in_AB u huS, (ConnectedComponent.mem_supp_iff D _).mpr rfl⟩
        have hex : ∃ x ∈ compVerts D, x ∉ strongDeleteVerts G W ∧ ∃ s ∈ S, G.Adj x s :=
          ⟨u.1, huD, u.2, v.1, hvS, hadj⟩
        have hv_eq : v.1 = Classical.choose (hcomp_one D) :=
          Classical.choose_spec (hcomp_one D) u.1 huD u.2 v.1 hvS hadj
        rw [hcolor_S hvS, hcolor_comp huS, ite_eq_left_iff.mpr (fun h ↦ absurd hex h), hv_eq]
      · have hDeq : compOf u huS = compOf v hvS :=
          ConnectedComponent.sound (Adj.reachable (deleteVerts_top_coe_adj.mpr hadj))
        rw [hcolor_comp huS, hcolor_comp hvS]
        simp only [hDeq]
  let Colors : Finset (V ⊕ H.ConnectedComponent) := S.image Sum.inl ∪ N₀.image Sum.inr
  have hColors_card : Colors.card = S.card + N₀.card := by
    have hdisj : Disjoint (S.image Sum.inl) (N₀.image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
      cases h
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  rw [← hColors_card]
  refine le_strongDeleteCompCount_of_color color (fun _ _ huv ↦ hcolor_step huv)
    Colors fun c hc ↦ ?_
  rcases Finset.mem_union.mp hc with hS_img | hN_img
  · obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.mp hS_img
    have hs_not : s ∉ strongDeleteVerts G W :=
      notMem_strongDeleteVerts_of_mem_Y hXY hWY (hBY (hSB hsS))
        (Set.disjoint_left.mp hSW (Finset.mem_coe.mpr hsS))
    exact ⟨⟨s, hs_not⟩, hcolor_S hsS⟩
  · obtain ⟨D, hDN₀, rfl⟩ := Finset.mem_image.mp hN_img
    obtain ⟨w, hwD, hwY⟩ := exists_mem_Y_of_mem_nonSingletonOddComps hXY hcov (hN₀_mem D hDN₀)
    have hw_cv : w.1 ∈ compVerts D := mem_compVerts_iff.mpr ⟨w.2, hwD⟩
    have hw_notW : w.1 ∉ W :=
      Set.disjoint_left.mp (hN₀_disj D hDN₀) (Finset.mem_coe.mpr hw_cv)
    have hw_not : w.1 ∉ strongDeleteVerts G W :=
      notMem_strongDeleteVerts_of_mem_Y hXY hWY hwY hw_notW
    have hwS : w.1 ∉ S := fun hwS ↦ w.2.2 (Or.inr (hSB hwS))
    have hDeq : compOf ⟨w.1, hw_not⟩ hwS = D :=
      (ConnectedComponent.mem_supp_iff D _).mp hwD
    have hno_ex : ¬ ∃ x ∈ compVerts D, x ∉ strongDeleteVerts G W ∧ ∃ s ∈ S, G.Adj x s := by
      rintro ⟨x, hxD, _, s, hsS, hxs⟩
      exact hN₀_noS D hDN₀ x hxD s hsS hxs
    refine ⟨⟨w.1, hw_not⟩, ?_⟩
    rw [hcolor_comp hwS]
    simp only [hDeq, hno_ex, ↓reduceIte]

/-- Component-count lower bound in `G ⊖ W` for `S ⊆ B` when `A ∩ Y ⊆ W` and all neighbors of `S` in
`A` or outside `singletonXOddComps` are strongly deleted. -/
theorem strongDeleteCompCount_ge_Si [Finite V]
    {G : SimpleGraph V} {X Y : Set V} (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ)
    {k : ℕ} (heven : Even (k * Y.ncard)) {A B S : Finset V} (hB : IsBiasedBarrier G X k A B)
    (hSB : S ⊆ B) {W : Set V} (hWY : W ⊆ Y) (hSW : Disjoint (S : Set V) W)
    (hA2_W : ∀ a ∈ A, a ∈ Y → a ∈ W)
    (hSA_del : ∀ s ∈ S, ∀ a ∈ A, G.Adj s a → a ∈ strongDeleteVerts G W)
    (hSD_del :
      ∀ D : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe.ConnectedComponent,
        D ∉ singletonXOddComps G X k A B →
        ∀ x ∈ compVerts D, ∀ s ∈ S, G.Adj x s → x ∈ strongDeleteVerts G W) :
    S.card ≤ strongDeleteCompCount G W ∧
      (∀ s₀ y₂, S = {s₀} → y₂ ∈ Y → y₂ ∉ W → y₂ ≠ s₀ → 2 ≤ strongDeleteCompCount G W) := by
  classical
  let H := ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe
  have _ : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk fun C ↦ C.ind fun x ↦ ⟨x, rfl⟩
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hBY : (B : Set V) ⊆ Y := hB.subset_Y hcov
  have hu_of_adj_S : ∀ {s x : V}, s ∈ S → x ∉ strongDeleteVerts G W → G.Adj s x →
      x ∈ singletonXVerts G X k A B := by
    intro s x hsS hxnot hsx
    have hsY : s ∈ Y := hBY (hSB hsS)
    have hxX : x ∈ X := hXY.mem_of_mem_adj' hsY hsx.symm
    have hxA : x ∉ A := fun hxA ↦ hxnot (hSA_del s hsS x hxA hsx)
    have hxB : x ∉ B := fun hxB ↦ Set.disjoint_left.mp hXY.disjoint hxX (hBY hxB)
    have hxV : x ∈ ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts :=
      ⟨Set.mem_univ _, by simp [hxA, hxB]⟩
    let D := H.connectedComponentMk ⟨x, hxV⟩
    have hxD : x ∈ compVerts D :=
      mem_compVerts_iff.mpr ⟨hxV, (ConnectedComponent.mem_supp_iff D _).mpr rfl⟩
    by_cases hDS₁ : D ∈ singletonXOddComps G X k A B
    · exact mem_singletonXVerts_iff.mpr ⟨D, hDS₁, ⟨x, hxV⟩,
      (ConnectedComponent.mem_supp_iff D _).mpr rfl, rfl⟩
    · exact absurd (hSD_del D hDS₁ x hxD s hsS hsx.symm) hxnot
  have h_adj_of_singX : ∀ {u v : V}, u ∈ singletonXVerts G X k A B →
      v ∉ strongDeleteVerts G W → G.Adj u v → v ∈ B := by
    intro u v huU₀ hvnot huv
    obtain ⟨D, hDS₁, w, hwD, rfl⟩ := mem_singletonXVerts_iff.mp huU₀
    obtain ⟨_, hDS₁_card, hDS₁_X⟩ := mem_singletonXOddComps_iff.mp hDS₁
    have hwX : w.1 ∈ X := hDS₁_X w hwD
    have hvY : v ∈ Y := hXY.mem_of_mem_adj hwX huv
    have hvAB : v ∈ (A : Set V) ∪ (B : Set V) := by
      by_contra hvAB
      have hvV : v ∈ ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts :=
        ⟨Set.mem_univ _, hvAB⟩
      have hreach : H.Reachable ⟨v, hvV⟩ w :=
        Adj.reachable (deleteVerts_top_coe_adj.mpr huv.symm)
      have hvD : ⟨v, hvV⟩ ∈ D.supp :=
        (ConnectedComponent.mem_supp_iff D _).mpr ((ConnectedComponent.sound hreach).trans
          ((ConnectedComponent.mem_supp_iff D w).mp hwD))
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hDS₁_card
      have hv_eq_z : (⟨v, hvV⟩ : ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts) =
        z := by
        rw [hz, Set.mem_singleton_iff] at hvD; exact hvD
      have hw_eq_z : w = z := by
        rw [hz, Set.mem_singleton_iff] at hwD; exact hwD
      have hvw : v = w.1 := congrArg Subtype.val (hv_eq_z.trans hw_eq_z.symm)
      exact G.loopless.irrefl v (hvw ▸ huv)
    rcases hvAB with hvA | hvB
    · exact absurd (mem_strongDeleteVerts_iff.mpr (Or.inl (hA2_W v hvA hvY))) hvnot
    · exact hvB
  have hsing_unique : ∀ {u b₁ b₂ : V}, u ∈ singletonXVerts G X k A B →
      b₁ ∈ B → b₂ ∈ B → G.Adj u b₁ → G.Adj u b₂ → b₁ = b₂ := by
    intro u b₁ b₂ huU₀ hb₁ hb₂ h1 h2
    obtain ⟨D, hDS₁, w, hwD, rfl⟩ := mem_singletonXVerts_iff.mp huU₀
    exact eq_of_adj_B_of_odd hXY hcov heven hB (mem_singletonXOddComps_iff.mp hDS₁).1
      hwD hb₁ hb₂ h1 h2
  let color : ↥(strongDeleteVerts G W)ᶜ → Option V := fun u ↦
    if u.1 ∈ S then some u.1
    else if hex : ∃ s ∈ S, G.Adj u.1 s then some (Classical.choose hex)
    else none
  have hcolor_step : ∀ {u v : ↥(strongDeleteVerts G W)ᶜ},
      (G.induce (strongDeleteVerts G W)ᶜ).Adj u v → color u = color v := by
    intro u v huv
    have hadj : G.Adj u.1 v.1 := SimpleGraph.induce_adj.mp huv
    by_cases huS : u.1 ∈ S
    · have hvS : v.1 ∉ S := fun hvS ↦
        not_adj_of_mem_Y hXY (hBY (hSB huS)) (hBY (hSB hvS)) hadj
      have hvU₀ : v.1 ∈ singletonXVerts G X k A B := hu_of_adj_S huS v.2 hadj
      have hex : ∃ s ∈ S, G.Adj v.1 s := ⟨u.1, huS, hadj.symm⟩
      have hspec := Classical.choose_spec hex
      have hcu : color u = some u.1 := by dsimp only [color]; split_ifs; rfl
      have hcv : color v = some (Classical.choose hex) := by
        dsimp only [color]; split_ifs; rfl
      rw [hcu, hcv, hsing_unique hvU₀ (hSB huS) (hSB hspec.1) hadj.symm hspec.2]
    · by_cases hvS : v.1 ∈ S
      · have huU₀ : u.1 ∈ singletonXVerts G X k A B := hu_of_adj_S hvS u.2 hadj.symm
        have hex : ∃ s ∈ S, G.Adj u.1 s := ⟨v.1, hvS, hadj⟩
        have hspec := Classical.choose_spec hex
        have hcv : color v = some v.1 := by dsimp only [color]; split_ifs; rfl
        have hcu : color u = some (Classical.choose hex) := by
          dsimp only [color]; split_ifs; rfl
        rw [hcu, hcv, hsing_unique huU₀ (hSB hspec.1) (hSB hvS) hspec.2 hadj]
      · have hno_u : ¬ ∃ s ∈ S, G.Adj u.1 s := by
          rintro ⟨s, hsS, hus⟩
          have huU₀ := hu_of_adj_S hsS u.2 hus.symm
          have hvB := h_adj_of_singX huU₀ v.2 hadj
          have hvs_eq : v.1 = s := hsing_unique huU₀ hvB (hSB hsS) hadj hus
          exact hvS (hvs_eq ▸ hsS)
        have hno_v : ¬ ∃ s ∈ S, G.Adj v.1 s := by
          rintro ⟨s, hsS, hvs⟩
          have hvU₀ := hu_of_adj_S hsS v.2 hvs.symm
          have huB := h_adj_of_singX hvU₀ u.2 hadj.symm
          have hus_eq : u.1 = s := hsing_unique hvU₀ huB (hSB hsS) hadj.symm hvs
          exact huS (hus_eq ▸ hsS)
        have hcu : color u = none := by dsimp only [color]; split_ifs; rfl
        have hcv : color v = none := by dsimp only [color]; split_ifs; rfl
        rw [hcu, hcv]
  refine ⟨?_, ?_⟩
  · rw [← Finset.card_image_of_injective S (Option.some_injective V)]
    refine le_strongDeleteCompCount_of_color color (fun _ _ huv ↦ hcolor_step huv)
      (S.image some) fun c hc ↦ ?_
    obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.mp hc
    have hs_not : s ∉ strongDeleteVerts G W :=
      notMem_strongDeleteVerts_of_mem_Y hXY hWY (hBY (hSB hsS))
        (Set.disjoint_left.mp hSW (Finset.mem_coe.mpr hsS))
    refine ⟨⟨s, hs_not⟩, ?_⟩
    dsimp only [color]; split_ifs; rfl
  · intro s₀ y₂ hSeq hy₂Y hy₂W hy₂s₀
    have hs₀S : s₀ ∈ S := hSeq ▸ Finset.mem_singleton_self s₀
    have hs₀_not : s₀ ∉ strongDeleteVerts G W :=
      notMem_strongDeleteVerts_of_mem_Y hXY hWY (hBY (hSB hs₀S))
        (Set.disjoint_left.mp hSW (Finset.mem_coe.mpr hs₀S))
    have hy₂_not : y₂ ∉ strongDeleteVerts G W :=
      notMem_strongDeleteVerts_of_mem_Y hXY hWY hy₂Y hy₂W
    have hy₂S : y₂ ∉ S := by rw [hSeq, Finset.mem_singleton]; exact hy₂s₀
    have hy₂_no : ¬ ∃ s ∈ S, G.Adj y₂ s := by
      rintro ⟨s, hsS, hys⟩
      exact not_adj_of_mem_Y hXY hy₂Y (hBY (hSB hsS)) hys
    have hcard : ({some s₀, none} : Finset (Option V)).card ≤ strongDeleteCompCount G W := by
      refine le_strongDeleteCompCount_of_color color (fun _ _ huv ↦ hcolor_step huv)
        {some s₀, none} fun c hc ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · refine ⟨⟨s₀, hs₀_not⟩, ?_⟩
        dsimp only [color]; split_ifs; rfl
      · refine ⟨⟨y₂, hy₂_not⟩, ?_⟩
        dsimp only [color]; split_ifs; rfl
    simpa using hcard

/-- Lower bound on the number of sets in a pairwise-disjoint family `f` disjoint from `U`. -/
theorem ncard_filter_disjoint_ge {ι : Type*}
    (N : Finset ι) (f : ι → Finset V) (U : Finset V)
    [DecidablePred fun D ↦ Disjoint (f D) U]
    (hdisj : ∀ D₁ ∈ N, ∀ D₂ ∈ N, D₁ ≠ D₂ → Disjoint (f D₁) (f D₂)) :
    N.card - U.card ≤ (N.filter (fun D ↦ Disjoint (f D) U)).card := by
  classical
  let Good := N.filter (fun D ↦ Disjoint (f D) U)
  let Bad := N \ Good
  have hGood_sub : Good ⊆ N := Finset.filter_subset _ _
  have hcard_eq : Bad.card + Good.card = N.card := Finset.card_sdiff_add_card_eq_card hGood_sub
  have hex : ∀ D ∈ Bad, ∃ u, u ∈ U ∧ u ∈ f D := by
    intro D hD
    have hDN : D ∈ N := (Finset.mem_sdiff.mp hD).1
    have hnot : ¬ Disjoint (f D) U := fun hd ↦
      (Finset.mem_sdiff.mp hD).2 (Finset.mem_filter.mpr ⟨hDN, hd⟩)
    rw [Finset.not_disjoint_iff] at hnot
    obtain ⟨u, huD, huU⟩ := hnot
    exact ⟨u, huU, huD⟩
  let g : ↥Bad → V := fun D ↦ Classical.choose (hex D.1 D.2)
  have hg_inj : Function.Injective g := by
    intro D₁ D₂ heq
    apply Subtype.ext
    have heq' : Classical.choose (hex D₁.1 D₁.2) = Classical.choose (hex D₂.1 D₂.2) := heq
    have hu₁ : Classical.choose (hex D₁.1 D₁.2) ∈ f D₁.1 :=
      (Classical.choose_spec (hex D₁.1 D₁.2)).2
    have hu₂ : Classical.choose (hex D₂.1 D₂.2) ∈ f D₂.1 :=
      (Classical.choose_spec (hex D₂.1 D₂.2)).2
    by_contra hne
    exact Finset.disjoint_left.mp
      (hdisj D₁.1 (Finset.mem_sdiff.mp D₁.2).1 D₂.1 (Finset.mem_sdiff.mp D₂.2).1 hne)
      hu₁ (heq' ▸ hu₂)
  have hBad_le : Bad.card ≤ U.card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe U]
    refine Fintype.card_le_of_injective (fun D : ↥Bad ↦
      (⟨g D, (Classical.choose_spec (hex D.1 D.2)).1⟩ : ↥U)) ?_
    intro D₁ D₂ heq
    exact hg_inj (congrArg Subtype.val heq)
  change N.card - U.card ≤ Good.card
  omega

/-- For `Z ⊆ X` with no neighbors in `B`, `barrierH` counts only components in
`nonSingletonOddComps`. -/
theorem barrierH_le_nonSingletonOddComps [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) {k : ℕ} {A B Z : Finset V}
    (hZX : (Z : Set V) ⊆ X) (hZB : ∀ z ∈ Z, Disjoint (G.neighborSet z) (B : Set V)) :
    barrierH G X k A B Z ≤ (nonSingletonOddComps G X k A B).ncard := by
  rw [barrierH_def]
  have h1 : ((⋃ z ∈ (Z : Set V), G.neighborSet z) ∩ (B : Set V)).ncard = 0 := by
    have hemp : (⋃ z ∈ (Z : Set V), G.neighborSet z) ∩ (B : Set V) = ∅ := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_coe, SimpleGraph.mem_neighborSet,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨z, hzZ, hzw⟩ hwB
      exact Set.disjoint_left.mp (hZB z hzZ) ((G.mem_neighborSet z w).mpr hzw) hwB
    rw [hemp, Set.ncard_empty]
  have hsub : {D ∈ G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
      (A : Set V) (B : Set V) | ∃ z ∈ Z, ∃ v ∈ D.supp, G.Adj z v.1} ⊆
      nonSingletonOddComps G X k A B := by
    rintro D ⟨hDodd, z, hzZ, v, hvD, hzv⟩
    refine mem_nonSingletonOddComps_iff.mpr ⟨hDodd, fun hDS₁ ↦ ?_⟩
    exact Set.disjoint_left.mp hXY.disjoint (hZX hzZ)
      (hXY.mem_of_mem_adj ((mem_singletonXOddComps_iff.mp hDS₁).2.2 v hvD) hzv.symm)
  rw [h1, zero_add]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

end CaseTwoHelpers

end Papers.arxiv_2304_14172
