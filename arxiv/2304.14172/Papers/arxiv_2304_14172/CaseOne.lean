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
# Case 1 (`k = 1`): Elimination of Biased Barriers

Formalization under standard Lean axioms of Case 1 (`k = 1`) in Section 3 of *A sufficient
condition for a hypergraph to have a Berge-$k$-factor* (`arXiv:2304.14172v3`, by Yuping Gao,
Songling Shan, and Gexin Yu):

- `not_isBiasedBarrier_empty_empty`: `(∅, ∅)` cannot be a biased barrier under `k`-`Y`-toughness
  and even `k * |Y|`.
- `case_one_contradiction`: no biased barrier exists for `k = 1` when `G` has no isolated
  `X`-vertices, is `1`-`Y`-tough, admits a `Y`-cutset, and `1 * |Y|` is even (yielding a
  `({0,2}, 1)`-factor as in Theorem 1.1).
-/

public section

namespace Papers.arxiv_2304_14172

open SimpleGraph

section CaseOne

variable {V : Type*}

/-- Every vertex in an odd component of `G - (A ∪ B)` has at most one neighbor in `B`. -/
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

/-- No two vertices in `Y` can be adjacent in a bipartite graph with bipartition `(X, Y)`. -/
private lemma not_adj_of_mem_Y {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) {u v : V} (hu : u ∈ Y) (hv : v ∈ Y) :
    ¬ G.Adj u v := fun hadj ↦
  Set.disjoint_left.mp hXY.disjoint (hXY.mem_of_mem_adj' hv hadj) hu

/-- A vertex `y ∈ Y \ W` with `W ⊆ Y` survives the strong deletion `G ⊖ W`. -/
private lemma notMem_strongDeleteVerts_of_mem_Y {G : SimpleGraph V} {X Y W : Set V}
    (hXY : G.IsBipartiteWith X Y) (hWY : W ⊆ Y) {y : V} (hyY : y ∈ Y) (hyW : y ∉ W) :
    y ∉ strongDeleteVerts G W := by
  rw [mem_strongDeleteVerts_iff]
  rintro (h | ⟨w, hwW, hwy⟩)
  · exact hyW h
  · exact not_adj_of_mem_Y hXY (hWY hwW) hyY hwy

/-- The empty pair `(∅, ∅)` cannot be a biased barrier when `G` is `k`-`Y`-tough and `k * |Y|`
is even. -/
theorem not_isBiasedBarrier_empty_empty [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) {k : ℕ}
    (htough : IsYTough G Y k) (heven : Even (k * Y.ncard)) :
    ¬ IsBiasedBarrier G X k ∅ ∅ := by
  classical
  intro hB
  have hbar : IsBarrier G X k ∅ ∅ := (isBiasedBarrier_def G X k ∅ ∅ ▸ hB).1
  have hlt : G.partialParityDelta X (twoKLower X k) (twoKUpper X k) ∅ ∅ < 0 :=
    (isBarrier_iff.mp hbar).2
  have hevδ := partialParityDelta_twoK_even hXY hcov heven (Finset.disjoint_empty_left ∅)
  have hδeq : G.partialParityDelta X (twoKLower X k) (twoKUpper X k) ∅ ∅ =
      -(G.partialParityOddComponentsCard X (twoKLower X k) (twoKUpper X k)
        (∅ : Finset V) (∅ : Finset V) : ℤ) := by
    rw [SimpleGraph.partialParityDelta_def]
    simp
  rw [hδeq] at hlt hevδ
  obtain ⟨q, hq⟩ := hevδ
  set O := G.partialParityOddComponents X (twoKLower X k) (twoKUpper X k)
    ((∅ : Finset V) : Set V) ((∅ : Finset V) : Set V)
  have hO2 : 2 ≤ O.ncard := by
    rw [SimpleGraph.partialParityOddComponentsCard_def] at hlt hq
    change -(O.ncard : ℤ) < 0 at hlt
    change -(O.ncard : ℤ) = q + q at hq
    omega
  by_cases hk : k = 0
  · subst hk
    have hOne : O.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨D, hD⟩ := hOne
    have hodd := (isPartialParityOddComponent_twoK_iff G X 0 _ _ D).mp hD
    rw [partialParityCompWeight_eq_compVerts, sum_twoKUpper_eq hXY.disjoint hcov 0 (compVerts D),
      SimpleGraph.crossEdgeCount_empty_right] at hodd
    rw [Int.ModEq] at hodd
    omega
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hle1 : strongDeleteCompCount G ∅ ≤ 1 := strongDeleteCompCount_empty_le_one hk1 htough
    let H := ((⊤ : G.Subgraph).deleteVerts (((∅ : Finset V) : Set V) ∪
      ((∅ : Finset V) : Set V))).coe
    let color : ↥(strongDeleteVerts G ∅)ᶜ → H.ConnectedComponent := fun u ↦
      H.connectedComponentMk ⟨u.1, ⟨Set.mem_univ _, by simp⟩⟩
    have hcolor : ∀ u v, (G.induce (strongDeleteVerts G ∅)ᶜ).Adj u v → color u = color v := by
      intro u v huv
      exact ConnectedComponent.sound
        (Adj.reachable (deleteVerts_top_coe_adj.mpr (SimpleGraph.induce_adj.mp huv)))
    let S : Finset H.ConnectedComponent := (Set.toFinite O).toFinset
    have hS : ∀ D ∈ S, ∃ u, color u = D := by
      intro D hD
      obtain ⟨v, hvD⟩ := D.nonempty_supp
      have hv_not : v.1 ∉ strongDeleteVerts G ∅ := by simp
      refine ⟨⟨v.1, hv_not⟩, ?_⟩
      change H.connectedComponentMk ⟨v.1, _⟩ = D
      exact (ConnectedComponent.mem_supp_iff D _).mp hvD
    have hcard := le_strongDeleteCompCount_of_color color hcolor S hS
    rw [← Set.ncard_eq_toFinset_card O (Set.toFinite O)] at hcard
    omega

/-- Subcase of Case 1 where `A = ∅`, `B = {b₀}`, no zero-edge non-singleton odd components
exist, and `e_G(B, U \ U₀) = |C \ C₁|`. -/
private lemma case_one_empty_A_singleton_B [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) (hno : NoIsolatedX G X)
    (htough : IsYTough G Y 1) (hcut : ∃ S, IsYCutset G Y S)
    (heven : Even (1 * Y.ncard)) {b₀ : V}
    (hB : IsBiasedBarrier G X 1 ∅ {b₀})
    (he_eq : G.crossEdgeCount {b₀} (remNonSingletonVerts G X 1 ∅ {b₀}) =
      (nonSingletonOddComps G X 1 ∅ {b₀}).ncard) :
    False := by
  classical
  have htough' : IsYTough G Y ((1 : ℕ) : ℝ) := by simpa only [Nat.cast_one] using htough
  let A : Finset V := ∅
  let B : Finset V := {b₀}
  let H := ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe
  let N := nonSingletonOddComps G X 1 A B
  let Nfin := (Set.toFinite N).toFinset
  have hBY : (B : Set V) ⊆ Y := hB.subset_Y hcov
  have hb₀Y : b₀ ∈ Y := hBY (Finset.mem_singleton_self b₀)
  have hY4 : 4 ≤ Y.ncard := by
    have h := two_mul_add_two_le_ncard_Y_of_exists_isYCutset hXY hcov hno htough' hcut
    omega
  have hNcard : Nfin.card = N.ncard := (Set.ncard_eq_toFinset_card N (Set.toFinite N)).symm
  have hvH_iff : ∀ v : V,
      v ∈ ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts ↔ v ≠ b₀ := by
    intro v
    simp [A, B]
  by_cases h0 : Nfin.card = 0
  · have hsub_b₀ : ({b₀} : Set V) ⊆ Y := Set.singleton_subset_iff.mpr hb₀Y
    have hsdiff := Set.ncard_sdiff_add_ncard_of_subset hsub_b₀ (Set.toFinite Y)
    rw [Set.ncard_singleton] at hsdiff
    obtain ⟨y, hyY, hyb₀⟩ := Set.nonempty_of_ncard_ne_zero (s := Y \ {b₀}) (by omega)
    have hyne : y ≠ b₀ := fun h ↦ hyb₀ (Set.mem_singleton_iff.mpr h)
    have hyH : y ∈ ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts :=
      (hvH_iff y).mpr hyne
    let D := H.connectedComponentMk ⟨y, hyH⟩
    have hyD : ⟨y, hyH⟩ ∈ D.supp := (ConnectedComponent.mem_supp_iff D _).mpr rfl
    by_cases hDodd : D ∈ G.partialParityOddComponents X (twoKLower X 1) (twoKUpper X 1)
        (A : Set V) (B : Set V)
    · have hDnS₁ : D ∉ singletonXOddComps G X 1 A B := fun hS₁ ↦
        Set.disjoint_left.mp hXY.disjoint
          ((mem_singletonXOddComps_iff.mp hS₁).2.2 ⟨y, hyH⟩ hyD) hyY
      have hDN : D ∈ Nfin :=
        (Set.Finite.mem_toFinset _).mpr (mem_nonSingletonOddComps_iff.mpr ⟨hDodd, hDnS₁⟩)
      exact absurd (Finset.card_pos.mpr ⟨D, hDN⟩) (by omega)
    · have hdisj_D : ∀ u ∈ compVerts D, ¬ G.Adj u b₀ := by
        intro u hu hadj
        obtain ⟨huH, huD⟩ := mem_compVerts_iff.mp hu
        have hdisj := hB.disjoint_neighborSet_B_of_even hXY hcov heven hDodd huD
        exact Set.disjoint_left.mp hdisj ((G.mem_neighborSet u b₀).mpr hadj)
          (Finset.mem_singleton_self b₀)
      let color : ↥(strongDeleteVerts G ∅)ᶜ → Bool := fun u ↦ decide (u.1 ∈ compVerts D)
      have hstep : ∀ {u v : ↥(strongDeleteVerts G ∅)ᶜ},
          (G.induce (strongDeleteVerts G ∅)ᶜ).Adj u v → u.1 ∈ compVerts D → v.1 ∈ compVerts D := by
        intro u v huv huD
        have hadjG : G.Adj u.1 v.1 := SimpleGraph.induce_adj.mp huv
        have hvne : v.1 ≠ b₀ := fun h ↦ hdisj_D u.1 huD (h ▸ hadjG)
        have hvH : v.1 ∈ ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts :=
          (hvH_iff v.1).mpr hvne
        obtain ⟨huH, huDs⟩ := mem_compVerts_iff.mp huD
        refine mem_compVerts_iff.mpr ⟨hvH, ?_⟩
        rw [ConnectedComponent.mem_supp_iff] at huDs ⊢
        exact (ConnectedComponent.sound
          (Adj.reachable (deleteVerts_top_coe_adj.mpr hadjG))).symm.trans huDs
      have hcolor : ∀ u v, (G.induce (strongDeleteVerts G ∅)ᶜ).Adj u v → color u = color v := by
        intro u v huv
        simp only [color, decide_eq_decide]
        exact ⟨hstep huv, hstep huv.symm⟩
      have h2comp : 2 ≤ strongDeleteCompCount G ∅ := by
        have hc := le_strongDeleteCompCount_of_color color hcolor {true, false} (by
          intro c hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl
          · refine ⟨⟨y, by simp⟩, ?_⟩
            simp only [color, decide_eq_true_eq]
            exact mem_compVerts_iff.mpr ⟨hyH, hyD⟩
          · refine ⟨⟨b₀, by simp⟩, ?_⟩
            have hb₀not : b₀ ∉ compVerts D := fun h ↦ by
              obtain ⟨hbH, _⟩ := mem_compVerts_iff.mp h
              exact ((hvH_iff b₀).mp hbH) rfl
            simp only [color, decide_eq_false_iff_not]
            exact hb₀not)
        simpa using hc
      have hle1 := strongDeleteCompCount_empty_le_one le_rfl htough'
      omega
  · by_cases h2 : 2 ≤ Nfin.card
    · let color : ↥(strongDeleteVerts G (B : Set V))ᶜ → H.ConnectedComponent := fun u ↦
        have huH : u.1 ∈ ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts :=
          (hvH_iff u.1).mpr fun h ↦ u.2 (mem_strongDeleteVerts_iff.mpr (Or.inl (h ▸
            Finset.mem_singleton_self b₀)))
        H.connectedComponentMk ⟨u.1, huH⟩
      have hcolor : ∀ u v, (G.induce (strongDeleteVerts G (B : Set V))ᶜ).Adj u v →
          color u = color v := by
        intro u v huv
        exact ConnectedComponent.sound
          (Adj.reachable (deleteVerts_top_coe_adj.mpr (SimpleGraph.induce_adj.mp huv)))
      have hS : ∀ D ∈ Nfin, ∃ u, color u = D := by
        intro D hD
        have hDN : D ∈ N := (Set.Finite.mem_toFinset _).mp hD
        obtain ⟨w, hwD, hwY⟩ := exists_mem_Y_of_mem_nonSingletonOddComps hXY hcov hDN
        have hwnotB : w.1 ∉ (B : Set V) := fun h ↦ w.2.2 (Or.inr h)
        have hwnot : w.1 ∉ strongDeleteVerts G (B : Set V) :=
          notMem_strongDeleteVerts_of_mem_Y hXY hBY hwY hwnotB
        refine ⟨⟨w.1, hwnot⟩, ?_⟩
        exact (ConnectedComponent.mem_supp_iff D _).mp hwD
      have hcomp := le_strongDeleteCompCount_of_color color hcolor Nfin hS
      have hle := mul_le_ncard_of_isYTough htough' hBY h2 hcomp
      rw [Set.ncard_coe_finset, Finset.card_singleton] at hle
      omega
    · have h1 : Nfin.card = 1 := by omega
      obtain ⟨D₁, hD₁eq⟩ := Finset.card_eq_one.mp h1
      have hD₁N : D₁ ∈ N := (Set.Finite.mem_toFinset _).mp (hD₁eq ▸ Finset.mem_singleton_self D₁)
      have hce1 : G.crossEdgeCount B (compVerts D₁) = 1 := by
        have hsum := crossEdgeCount_B_remNonSingletonVerts_eq_sum hXY hcov heven hB
        change G.crossEdgeCount B (remNonSingletonVerts G X 1 A B) =
          ∑ D ∈ Nfin, G.crossEdgeCount B (compVerts D) at hsum
        rw [hD₁eq, Finset.sum_singleton] at hsum
        change G.crossEdgeCount B (remNonSingletonVerts G X 1 A B) = N.ncard at he_eq
        rw [← hNcard, h1] at he_eq
        omega
      have hnc1 := crossEdgeCount_B_compVerts_eq_ncard_inter hXY hcov heven hB
        (mem_nonSingletonOddComps_iff.mp hD₁N).1
      rw [hce1] at hnc1
      obtain ⟨x, hxset⟩ := Set.ncard_eq_one.mp hnc1.symm
      have hxmem : x ∈ Subtype.val '' D₁.supp ∩ ⋃ b ∈ (B : Set V), G.neighborSet b :=
        hxset ▸ Set.mem_singleton x
      obtain ⟨⟨x', hx'D₁, hx'val⟩, hxnb⟩ := hxmem
      subst hx'val
      have hxneB : (G.neighborSet x'.1 ∩ (B : Set V)).Nonempty := by
        simp only [Set.mem_iUnion, Finset.mem_coe, SimpleGraph.mem_neighborSet] at hxnb
        obtain ⟨b, hbB, hbx⟩ := hxnb
        exact ⟨b, (G.mem_neighborSet x'.1 b).mpr hbx.symm, hbB⟩
      obtain ⟨_, y, hyD₁, hyY, hxy_adj⟩ :=
        nonSingletonOddComps_mem_X_and_exists_Y_neighbor hXY hcov hB hD₁N hx'D₁ hxneB
      have hx_uniq : ∀ u ∈ compVerts D₁, G.Adj u b₀ → u = x'.1 := by
        intro u huD₁ hub₀
        have hu_mem : u ∈ Subtype.val '' D₁.supp ∩ ⋃ b ∈ (B : Set V), G.neighborSet b := by
          refine ⟨(coe_compVerts D₁) ▸ huD₁, Set.mem_iUnion₂.mpr ⟨b₀,
            Finset.mem_singleton_self b₀, (G.mem_neighborSet b₀ u).mpr hub₀.symm⟩⟩
        exact Set.mem_singleton_iff.mp (hxset ▸ hu_mem)
      have hy_ne_b₀ : y.1 ≠ b₀ := (hvH_iff y.1).mp y.2
      let yVal : V := y.1
      have hWy : ({yVal} : Set V) ⊆ Y := Set.singleton_subset_iff.mpr hyY
      have hx_del : x'.1 ∈ strongDeleteVerts G {yVal} :=
        mem_strongDeleteVerts_iff.mpr (Or.inr ⟨yVal, Set.mem_singleton _, hxy_adj.symm⟩)
      let color : ↥(strongDeleteVerts G {yVal})ᶜ → Bool :=
        fun u ↦ decide (u.1 = b₀ ∨ G.Adj u.1 b₀)
      have hstep : ∀ {u v : ↥(strongDeleteVerts G {yVal})ᶜ},
          (G.induce (strongDeleteVerts G {yVal})ᶜ).Adj u v →
          (u.1 = b₀ ∨ G.Adj u.1 b₀) → (v.1 = b₀ ∨ G.Adj v.1 b₀) := by
        intro u v huv hu
        have hadjG : G.Adj u.1 v.1 := SimpleGraph.induce_adj.mp huv
        rcases hu with hub₀ | hub₀
        · refine Or.inr ?_
          conv_rhs => rw [← hub₀]
          exact hadjG.symm
        · left
          by_contra hvne
          have hune : u.1 ≠ b₀ := G.ne_of_adj hub₀
          have huH : u.1 ∈ ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts :=
            (hvH_iff u.1).mpr hune
          have hvH : v.1 ∈ ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts :=
            (hvH_iff v.1).mpr hvne
          let C := H.connectedComponentMk ⟨u.1, huH⟩
          have huC : ⟨u.1, huH⟩ ∈ C.supp := (ConnectedComponent.mem_supp_iff C _).mpr rfl
          have hCodd : C ∈ G.partialParityOddComponents X (twoKLower X 1) (twoKUpper X 1)
              (A : Set V) (B : Set V) := by
            by_contra hCe
            have hdisj := hB.disjoint_neighborSet_B_of_even hXY hcov heven hCe huC
            exact Set.disjoint_left.mp hdisj ((G.mem_neighborSet u.1 b₀).mpr hub₀)
              (Finset.mem_singleton_self b₀)
          have hCS₁ : C ∈ singletonXOddComps G X 1 A B := by
            by_contra hCnS₁
            have hCN : C ∈ Nfin :=
              (Set.Finite.mem_toFinset _).mpr (mem_nonSingletonOddComps_iff.mpr ⟨hCodd, hCnS₁⟩)
            have hCD₁ : C = D₁ := Finset.mem_singleton.mp (hD₁eq ▸ hCN)
            have huD₁ : u.1 ∈ compVerts D₁ := mem_compVerts_iff.mpr ⟨huH, hCD₁ ▸ huC⟩
            exact u.2 ((hx_uniq u.1 huD₁ hub₀).symm ▸ hx_del)
          obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (mem_singletonXOddComps_iff.mp hCS₁).2.1
          have hvC : ⟨v.1, hvH⟩ ∈ C.supp := by
            rw [ConnectedComponent.mem_supp_iff]
            exact (ConnectedComponent.sound
              (Adj.reachable (deleteVerts_top_coe_adj.mpr hadjG))).symm
          have huv_eq : (⟨u.1, huH⟩ :
              ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts) =
              ⟨v.1, hvH⟩ := by
            have h1 := Set.mem_singleton_iff.mp (hz ▸ huC)
            have h2 := Set.mem_singleton_iff.mp (hz ▸ hvC)
            exact h1.trans h2.symm
          exact G.ne_of_adj hadjG (Subtype.mk.inj huv_eq)
      have hcolor : ∀ u v, (G.induce (strongDeleteVerts G {yVal})ᶜ).Adj u v →
          color u = color v := by
        intro u v huv
        simp only [color, decide_eq_decide]
        exact ⟨hstep huv, hstep huv.symm⟩
      have hb₀_not : b₀ ∉ strongDeleteVerts G {yVal} :=
        notMem_strongDeleteVerts_of_mem_Y hXY hWy hb₀Y
          (fun h ↦ hy_ne_b₀ (Set.mem_singleton_iff.mp h).symm)
      have hpair_sub : ({b₀, yVal} : Set V) ⊆ Y := by
        rintro z (rfl | rfl) <;> assumption
      have hsdiff := Set.ncard_sdiff_add_ncard_of_subset hpair_sub (Set.toFinite Y)
      rw [Set.ncard_pair hy_ne_b₀.symm] at hsdiff
      obtain ⟨y', hy'Y, hy'not⟩ := Set.nonempty_of_ncard_ne_zero (s := Y \ {b₀, yVal}) (by omega)
      have hy'_ne_b₀ : y' ≠ b₀ := fun h ↦ hy'not (h ▸ Set.mem_insert _ _)
      have hy'_ne_y : y' ≠ yVal := fun h ↦
        hy'not (h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hy'_not : y' ∉ strongDeleteVerts G {yVal} :=
        notMem_strongDeleteVerts_of_mem_Y hXY hWy hy'Y
          (fun h ↦ hy'_ne_y (Set.mem_singleton_iff.mp h))
      have h2comp : 2 ≤ strongDeleteCompCount G {yVal} := by
        have hc := le_strongDeleteCompCount_of_color color hcolor {true, false} (by
          intro c hc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl
          · exact ⟨⟨b₀, hb₀_not⟩, by simp [color]⟩
          · refine ⟨⟨y', hy'_not⟩, ?_⟩
            simp only [color, decide_eq_false_iff_not, not_or]
            exact ⟨hy'_ne_b₀, not_adj_of_mem_Y hXY hy'Y hb₀Y⟩)
        simpa using hc
      have hle := mul_le_ncard_of_isYTough htough' hWy le_rfl h2comp
      rw [Set.ncard_singleton] at hle
      omega

/-- Case 1 (`k = 1`): under `1`-`Y`-toughness, existence of a `Y`-cutset, no isolated `X`-vertices,
and even `1 * |Y|`, no biased barrier can exist. -/
theorem case_one_contradiction [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : G.IsBipartiteWith X Y) (hcov : X ∪ Y = Set.univ) (hno : NoIsolatedX G X)
    (htough : IsYTough G Y 1) (hcut : ∃ S, IsYCutset G Y S)
    (heven : Even (1 * Y.ncard)) {A B : Finset V} (hB : IsBiasedBarrier G X 1 A B) :
    False := by
  classical
  have htough' : IsYTough G Y ((1 : ℕ) : ℝ) := by simpa only [Nat.cast_one] using htough
  let H := ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).coe
  have hBY : (B : Set V) ⊆ Y := hB.subset_Y hcov
  have hdisjAB : Disjoint A B := (isBarrier_iff.mp (isBiasedBarrier_def G X 1 A B ▸ hB).1).1
  let A₁ : Finset V := A.filter (· ∈ X)
  let A₂ : Finset V := A.filter (· ∈ Y)
  have hA₁_card : A₁.card = ((A : Set V) ∩ X).ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [A₁]
  have hA₂_card : A₂.card = ((A : Set V) ∩ Y).ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [A₂]
  have hEq6 : 2 * (A₁.card : ℤ) + (A₂.card : ℤ) - (B.card : ℤ) +
      (G.crossEdgeCount B (remNonSingletonVerts G X 1 A B) : ℤ) -
      ((nonSingletonOddComps G X 1 A B).ncard : ℤ) < 0 := by
    have h := barrier_eq_six_lt_zero hXY hcov heven hB
    rw [← hA₁_card, ← hA₂_card] at h
    simpa only [Nat.cast_one, one_mul] using h
  -- Step 1: construct `B₁ ⊆ Y` with `B₁.card ≤ A₁.card` covering all `x ∈ A₁` adjacent to `B ∪ U`.
  let A₁_act : Finset V := A₁.filter fun x ↦
    (G.neighborSet x ∩ (B : Set V)).Nonempty ∨ (G.neighborSet x ∩ remVerts A B).Nonempty
  let vx : V → V := fun x ↦
    if h1 : (G.neighborSet x ∩ (B : Set V)).Nonempty then Classical.choose h1
    else if h2 : (G.neighborSet x ∩ remVerts A B).Nonempty then Classical.choose h2
    else x
  let B₁ : Finset V := A₁_act.image vx
  have hB₁_card : B₁.card ≤ A₁.card :=
    Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have hB₁_Y : (B₁ : Set V) ⊆ Y := by
    intro y hy
    obtain ⟨x, hxact, rfl⟩ := Finset.mem_image.mp hy
    have hxX : x ∈ X := (Finset.mem_filter.mp (Finset.mem_filter.mp hxact).1).2
    have hcases := (Finset.mem_filter.mp hxact).2
    by_cases h1 : (G.neighborSet x ∩ (B : Set V)).Nonempty
    · have hspec := Classical.choose_spec h1
      simpa only [vx, h1, ↓reduceDIte] using hBY hspec.2
    · have h2 : (G.neighborSet x ∩ remVerts A B).Nonempty := hcases.resolve_left h1
      have hspec := Classical.choose_spec h2
      have hadj : G.Adj x (Classical.choose h2) := (G.mem_neighborSet x _).mp hspec.1
      simpa only [vx, h1, h2, ↓reduceDIte] using hXY.mem_of_mem_adj hxX hadj
  have hA₁_del : ∀ x ∈ A₁, ∃ y ∈ (A₂ : Set V) ∪ (B₁ : Set V), G.Adj y x := by
    intro x hx
    have hxX : x ∈ X := (Finset.mem_filter.mp hx).2
    obtain ⟨y, hyN⟩ := (noIsolatedX_iff.mp hno) x hxX
    have hxy : G.Adj x y := (G.mem_neighborSet x y).mp hyN
    have hyY : y ∈ Y := hXY.mem_of_mem_adj hxX hxy
    by_cases hyA : y ∈ A
    · exact ⟨y, Or.inl (Finset.mem_filter.mpr ⟨hyA, hyY⟩), hxy.symm⟩
    · by_cases hyB : y ∈ B
      · have h1 : (G.neighborSet x ∩ (B : Set V)).Nonempty := ⟨y, hyN, hyB⟩
        have hxact : x ∈ A₁_act := Finset.mem_filter.mpr ⟨hx, Or.inl h1⟩
        have hspec := Classical.choose_spec h1
        refine ⟨vx x, Or.inr (Finset.mem_image_of_mem vx hxact), ?_⟩
        simpa only [vx, h1, ↓reduceDIte] using ((G.mem_neighborSet x _).mp hspec.1).symm
      · have h2 : (G.neighborSet x ∩ remVerts A B).Nonempty :=
          ⟨y, hyN, mem_remVerts_iff.mpr ⟨hyA, hyB⟩⟩
        have hxact : x ∈ A₁_act := Finset.mem_filter.mpr ⟨hx, Or.inr h2⟩
        refine ⟨vx x, Or.inr (Finset.mem_image_of_mem vx hxact), ?_⟩
        by_cases h1 : (G.neighborSet x ∩ (B : Set V)).Nonempty
        · have hspec := Classical.choose_spec h1
          simpa only [vx, h1, ↓reduceDIte] using ((G.mem_neighborSet x _).mp hspec.1).symm
        · have hspec := Classical.choose_spec h2
          simpa only [vx, h1, h2, ↓reduceDIte] using ((G.mem_neighborSet x _).mp hspec.1).symm
  -- Step 2: construct `Wcomp D ⊆ Y ∩ compVerts D` for each non-singleton odd component `D`.
  let N := nonSingletonOddComps G X 1 A B
  let Nfin := (Set.toFinite N).toFinset
  have hNcard : Nfin.card = N.ncard := (Set.ncard_eq_toFinset_card N (Set.toFinite N)).symm
  let SD : H.ConnectedComponent → Finset V := fun D ↦
    (compVerts D).filter fun u ↦ u ∈ ⋃ b ∈ (B : Set V), G.neighborSet b
  have hSD_card : ∀ D ∈ N, (SD D).card = G.crossEdgeCount B (compVerts D) := by
    intro D hD
    rw [crossEdgeCount_B_compVerts_eq_ncard_inter hXY hcov heven hB
      (mem_nonSingletonOddComps_iff.mp hD).1, ← Set.ncard_coe_finset]
    congr 1; ext u; simp [SD]
  let pickY : H.ConnectedComponent → V → V := fun D u ↦
    if hex : ∃ w : V, w ∈ compVerts D ∧ w ∈ Y ∧ G.Adj u w then Classical.choose hex else u
  have hex_pickY : ∀ D ∈ N, ∀ u ∈ SD D, ∃ w : V, w ∈ compVerts D ∧ w ∈ Y ∧ G.Adj u w := by
    intro D hD u hu
    obtain ⟨huD, hunb⟩ := Finset.mem_filter.mp hu
    obtain ⟨huH, huDs⟩ := mem_compVerts_iff.mp huD
    have hne : (G.neighborSet u ∩ (B : Set V)).Nonempty := by
      simp only [Set.mem_iUnion, Finset.mem_coe, SimpleGraph.mem_neighborSet] at hunb
      obtain ⟨b, hbB, hbu⟩ := hunb
      exact ⟨b, (G.mem_neighborSet u b).mpr hbu.symm, hbB⟩
    obtain ⟨_, w, hwD, hwY, huw⟩ :=
      nonSingletonOddComps_mem_X_and_exists_Y_neighbor hXY hcov hB hD huDs hne
    exact ⟨w.1, mem_compVerts_iff.mpr ⟨w.2, hwD⟩, hwY, huw⟩
  let Wcomp : H.ConnectedComponent → Finset V := fun D ↦
    if h : D ∈ N ∧ 2 ≤ G.crossEdgeCount B (compVerts D) then
      have hne : (SD D).Nonempty := Finset.card_pos.mp (by rw [hSD_card D h.1]; omega)
      ((SD D).erase (Classical.choose hne)).image (pickY D)
    else ∅
  have hWcomp_sub : ∀ D ∈ N, (Wcomp D : Set V) ⊆ Y ∩ (compVerts D : Set V) := by
    intro D hD w hw
    by_cases h : D ∈ N ∧ 2 ≤ G.crossEdgeCount B (compVerts D)
    · simp only [Wcomp, dite_eq_left h, Finset.mem_coe, Finset.mem_image] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      have huSD : u ∈ SD D := Finset.mem_of_mem_erase hu
      have hex := hex_pickY D hD u huSD
      have hspec := Classical.choose_spec hex
      simpa only [pickY, hex, ↓reduceDIte] using ⟨hspec.2.1, hspec.1⟩
    · simp only [Wcomp, dite_eq_right h, Finset.coe_empty, Set.mem_empty_iff_false] at hw
  have hWcomp_card : ∀ D ∈ N, (Wcomp D).card ≤ G.crossEdgeCount B (compVerts D) - 1 := by
    intro D hD
    by_cases h : D ∈ N ∧ 2 ≤ G.crossEdgeCount B (compVerts D)
    · simp only [Wcomp, dite_eq_left h]
      have hne : (SD D).Nonempty := Finset.card_pos.mp (by rw [hSD_card D h.1]; omega)
      calc (((SD D).erase (Classical.choose hne)).image (pickY D)).card
          ≤ ((SD D).erase (Classical.choose hne)).card := Finset.card_image_le
        _ = (SD D).card - 1 := Finset.card_erase_of_mem (Classical.choose_spec hne)
        _ = G.crossEdgeCount B (compVerts D) - 1 := by rw [hSD_card D h.1]
    · simp only [Wcomp, dite_eq_right h, Finset.card_empty, Nat.zero_le]
  -- Step 3: zero-edge odd components `Cstar` and size bound on `W`.
  let Cstar : Finset H.ConnectedComponent :=
    Nfin.filter fun D ↦ G.crossEdgeCount B (compVerts D) = 0
  let Cpos : Finset H.ConnectedComponent :=
    Nfin.filter fun D ↦ G.crossEdgeCount B (compVerts D) ≠ 0
  have hCsplit : Cstar.card + Cpos.card = Nfin.card :=
    Finset.card_filter_add_card_filter_not (fun D ↦ G.crossEdgeCount B (compVerts D) = 0)
  have hsum_W_add : (∑ D ∈ Nfin, (Wcomp D).card) + Cpos.card ≤
      G.crossEdgeCount B (remNonSingletonVerts G X 1 A B) := by
    have hsum_ce := crossEdgeCount_B_remNonSingletonVerts_eq_sum hXY hcov heven hB
    change G.crossEdgeCount B (remNonSingletonVerts G X 1 A B) =
      ∑ D ∈ Nfin, G.crossEdgeCount B (compVerts D) at hsum_ce
    rw [hsum_ce]
    have hW_zero : ∑ D ∈ Cstar, (Wcomp D).card = 0 := by
      refine Finset.sum_eq_zero fun D hD ↦ ?_
      have h0 : G.crossEdgeCount B (compVerts D) = 0 := (Finset.mem_filter.mp hD).2
      have hnot : ¬ (D ∈ N ∧ 2 ≤ G.crossEdgeCount B (compVerts D)) := fun h ↦ by omega
      simp [Wcomp, hnot]
    have hN_part : Nfin = Cstar ∪ Cpos := by
      ext D
      simp only [Cstar, Cpos, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hD ↦ by by_cases h0 : G.crossEdgeCount B (compVerts D) = 0
          <;> [exact Or.inl ⟨hD, h0⟩; exact Or.inr ⟨hD, h0⟩],
        fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1)⟩
    have hdisj_C : Disjoint Cstar Cpos := Finset.disjoint_left.mpr fun D h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hle_pos : ∑ D ∈ Cpos, ((Wcomp D).card + 1) ≤
        ∑ D ∈ Cpos, G.crossEdgeCount B (compVerts D) := by
      refine Finset.sum_le_sum fun D hD ↦ ?_
      have hDN : D ∈ N := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hD).1
      have hne0 : G.crossEdgeCount B (compVerts D) ≠ 0 := (Finset.mem_filter.mp hD).2
      have hle := hWcomp_card D hDN
      omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hle_pos
    have hsum_W_eq : ∑ D ∈ Nfin, (Wcomp D).card = ∑ D ∈ Cpos, (Wcomp D).card := by
      conv_lhs => rw [hN_part, Finset.sum_union hdisj_C, hW_zero, zero_add]
    have hce_pos_le : ∑ D ∈ Cpos, G.crossEdgeCount B (compVerts D) ≤
        ∑ D ∈ Nfin, G.crossEdgeCount B (compVerts D) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  let Wfin : Finset V := A₂ ∪ B₁ ∪ Nfin.biUnion Wcomp
  let W : Set V := (Wfin : Set V)
  have hWY : W ⊆ Y := by
    intro w hw
    simp only [W, Wfin, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion] at hw
    rcases hw with (hwA₂ | hwB₁) | ⟨D, hD, hwD⟩
    · exact (Finset.mem_filter.mp hwA₂).2
    · exact hB₁_Y hwB₁
    · exact (hWcomp_sub D ((Set.Finite.mem_toFinset _).mp hD) hwD).1
  have hW_ncard : W.ncard + Nfin.card ≤
      A₂.card + A₁.card + G.crossEdgeCount B (remNonSingletonVerts G X 1 A B) + Cstar.card := by
    have h1 : W.ncard = Wfin.card := Set.ncard_coe_finset Wfin
    have h2 : Wfin.card ≤ A₂.card + B₁.card + (Nfin.biUnion Wcomp).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h3 : (Nfin.biUnion Wcomp).card ≤ ∑ D ∈ Nfin, (Wcomp D).card := Finset.card_biUnion_le
    omega
  have hW_lt : (W.ncard : ℤ) < (B.card : ℤ) - (A₁.card : ℤ) + (Cstar.card : ℤ) := by
    change 2 * (A₁.card : ℤ) + (A₂.card : ℤ) - (B.card : ℤ) +
      (G.crossEdgeCount B (remNonSingletonVerts G X 1 A B) : ℤ) - (N.ncard : ℤ) < 0 at hEq6
    rw [← hNcard] at hEq6
    omega
  -- Step 4: coloring lower bound `b - a₁ + ℓ* ≤ strongDeleteCompCount G W`.
  let B_rem : Finset V := B \ B₁
  let Cstar_rem : Finset H.ConnectedComponent := Cstar.filter fun D ↦ Disjoint B₁ (compVerts D)
  let Cstar_hit : Finset H.ConnectedComponent := Cstar.filter fun D ↦ ¬ Disjoint B₁ (compVerts D)
  have hCstar_split : Cstar_rem.card + Cstar_hit.card = Cstar.card :=
    Finset.card_filter_add_card_filter_not (fun D ↦ Disjoint B₁ (compVerts D))
  have hB_split : B_rem.card + (B₁ ∩ B).card = B.card := by
    have hu : B_rem ∪ (B₁ ∩ B) = B := by
      ext v; simp only [B_rem, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
    have hd : Disjoint B_rem (B₁ ∩ B) := Finset.disjoint_left.mpr fun v h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hhit_le : Cstar_hit.card ≤ (B₁ \ B).card := by
    have hex : ∀ D ∈ Cstar_hit, ∃ v ∈ B₁, v ∈ compVerts D := fun D hD ↦
      Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hD).2
    let f : H.ConnectedComponent → V := fun D ↦
      if hD : D ∈ Cstar_hit then Classical.choose (hex D hD) else D.nonempty_supp.some.1
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro D hD
      have hspec := Classical.choose_spec (hex D hD)
      have hv_notB : Classical.choose (hex D hD) ∉ B := fun hBmem ↦ by
        obtain ⟨hvH, _⟩ := mem_compVerts_iff.mp hspec.2
        exact hvH.2 (Or.inr hBmem)
      dsimp only [f]
      rw [dite_eq_left (Finset.mem_coe.mp hD)]
      exact Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hspec.1, hv_notB⟩)
    · intro D₁ hD₁ D₂ hD₂ hEq
      have h1 := (Classical.choose_spec (hex D₁ hD₁)).2
      have h2 := (Classical.choose_spec (hex D₂ hD₂)).2
      dsimp only [f] at hEq
      rw [dite_eq_left (Finset.mem_coe.mp hD₁), dite_eq_left (Finset.mem_coe.mp hD₂)] at hEq
      by_contra hne
      exact Finset.disjoint_left.mp (disjoint_compVerts hne) h1 (hEq ▸ h2)
  have hB₁_split : (B₁ ∩ B).card + (B₁ \ B).card = B₁.card := by
    have hu : (B₁ ∩ B) ∪ (B₁ \ B) = B₁ := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hd : Disjoint (B₁ ∩ B) (B₁ \ B) := Finset.disjoint_left.mpr fun v h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    rw [← Finset.card_union_of_disjoint hd, hu]
  have hcount_le : B.card + Cstar.card ≤ B_rem.card + Cstar_rem.card + A₁.card := by omega
  have hA_del : ∀ v ∈ A, v ∈ strongDeleteVerts G W := by
    intro v hvA
    have hvXY : v ∈ X ∨ v ∈ Y := by rw [← Set.mem_union, hcov]; exact Set.mem_univ _
    rcases hvXY with hvX | hvY
    · obtain ⟨y, hy, hyv⟩ := hA₁_del v (Finset.mem_filter.mpr ⟨hvA, hvX⟩)
      refine mem_strongDeleteVerts_iff.mpr (Or.inr ⟨y, ?_, hyv⟩)
      simp only [W, Wfin, Finset.mem_coe, Finset.mem_union]
      rcases hy with hyA₂ | hyB₁
      · exact Or.inl (Or.inl hyA₂)
      · exact Or.inl (Or.inr hyB₁)
    · refine mem_strongDeleteVerts_iff.mpr (Or.inl ?_)
      simp only [W, Wfin, Finset.mem_coe, Finset.mem_union]
      exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hvA, hvY⟩))
  have hB₁_del : ∀ v ∈ B₁, v ∈ strongDeleteVerts G W := fun v hv ↦ by
    refine mem_strongDeleteVerts_iff.mpr (Or.inl ?_)
    simp only [W, Wfin, Finset.mem_coe, Finset.mem_union]
    exact Or.inl (Or.inr hv)
  have hWcomp_sub_W : ∀ D ∈ Nfin, (Wcomp D : Set V) ⊆ W := fun D hD w hw ↦ by
    simp only [W, Wfin, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inr ⟨D, hD, hw⟩
  -- Uniqueness: every component `D` has at most one `B`-neighbor among vertices surviving `G ⊖ W`.
  have hcomp_B_uniq : ∀ (D : H.ConnectedComponent) {v₁ v₂ b₁ b₂ : V},
      v₁ ∈ compVerts D → v₁ ∉ strongDeleteVerts G W → b₁ ∈ B → G.Adj v₁ b₁ →
      v₂ ∈ compVerts D → v₂ ∉ strongDeleteVerts G W → b₂ ∈ B → G.Adj v₂ b₂ →
      b₁ = b₂ := by
    intro D v₁ v₂ b₁ b₂ hv₁D hv₁W hb₁ h1 hv₂D hv₂W hb₂ h2
    obtain ⟨hv₁H, hv₁Ds⟩ := mem_compVerts_iff.mp hv₁D
    obtain ⟨hv₂H, hv₂Ds⟩ := mem_compVerts_iff.mp hv₂D
    have hDodd : D ∈ G.partialParityOddComponents X (twoKLower X 1) (twoKUpper X 1)
        (A : Set V) (B : Set V) := by
      by_contra hDe
      exact Set.disjoint_left.mp (hB.disjoint_neighborSet_B_of_even hXY hcov heven hDe hv₁Ds)
        ((G.mem_neighborSet v₁ b₁).mpr h1) hb₁
    have hv₁₂ : v₁ = v₂ := by
      by_cases hS₁ : D ∈ singletonXOddComps G X 1 A B
      · obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (mem_singletonXOddComps_iff.mp hS₁).2.1
        have hz1 := Set.mem_singleton_iff.mp (hz ▸ hv₁Ds)
        have hz2 := Set.mem_singleton_iff.mp (hz ▸ hv₂Ds)
        exact congrArg Subtype.val (hz1.trans hz2.symm)
      · have hDN : D ∈ N := mem_nonSingletonOddComps_iff.mpr ⟨hDodd, hS₁⟩
        have hDNfin : D ∈ Nfin := (Set.Finite.mem_toFinset _).mpr hDN
        have hv₁SD : v₁ ∈ SD D := Finset.mem_filter.mpr ⟨hv₁D,
          Set.mem_iUnion₂.mpr ⟨b₁, hb₁, (G.mem_neighborSet b₁ v₁).mpr h1.symm⟩⟩
        have hv₂SD : v₂ ∈ SD D := Finset.mem_filter.mpr ⟨hv₂D,
          Set.mem_iUnion₂.mpr ⟨b₂, hb₂, (G.mem_neighborSet b₂ v₂).mpr h2.symm⟩⟩
        by_cases hge2 : 2 ≤ G.crossEdgeCount B (compVerts D)
        · have hcond : D ∈ N ∧ 2 ≤ G.crossEdgeCount B (compVerts D) := ⟨hDN, hge2⟩
          have hne : (SD D).Nonempty := Finset.card_pos.mp (by rw [hSD_card D hDN]; omega)
          have heq_u₀ : ∀ u ∈ SD D, u ∉ strongDeleteVerts G W → u = Classical.choose hne := by
            intro u huSD huW
            by_contra hune
            have huer : u ∈ (SD D).erase (Classical.choose hne) :=
              Finset.mem_erase.mpr ⟨hune, huSD⟩
            have hw_mem : pickY D u ∈ Wcomp D := by
              simp only [Wcomp, dite_eq_left hcond]
              exact Finset.mem_image_of_mem (pickY D) huer
            have hex := hex_pickY D hDN u huSD
            have hspec := Classical.choose_spec hex
            have hadj_uy : G.Adj (pickY D u) u := by
              simpa only [pickY, hex, ↓reduceDIte] using hspec.2.2.symm
            exact huW (mem_strongDeleteVerts_iff.mpr
              (Or.inr ⟨pickY D u, hWcomp_sub_W D hDNfin hw_mem, hadj_uy⟩))
          exact (heq_u₀ v₁ hv₁SD hv₁W).trans (heq_u₀ v₂ hv₂SD hv₂W).symm
        · have hle1 : (SD D).card ≤ 1 := by rw [hSD_card D hDN]; omega
          exact Finset.card_le_one.mp hle1 v₁ hv₁SD v₂ hv₂SD
    exact eq_of_adj_B_of_odd hXY hcov heven hB hDodd hv₁Ds hb₁ hb₂ h1 (hv₁₂ ▸ h2)
  let compColor : H.ConnectedComponent → Option (Sum V H.ConnectedComponent) := fun D ↦
    if D ∈ Cstar_rem then some (Sum.inr D)
    else if h : ∃ v ∈ compVerts D, v ∉ strongDeleteVerts G W ∧ ∃ b ∈ B_rem, G.Adj v b then
      some (Sum.inl (Classical.choose (Classical.choose_spec h).2.2))
    else none
  have hcompColor_adj : ∀ (D : H.ConnectedComponent) {v b : V},
      v ∈ compVerts D → v ∉ strongDeleteVerts G W → b ∈ B_rem → G.Adj v b →
      compColor D = some (Sum.inl b) := by
    intro D v b hvD hvW hbRem hvb
    have hbB : b ∈ B := (Finset.mem_sdiff.mp hbRem).1
    have hDnot_star : D ∉ Cstar_rem := by
      intro hmem
      have h0 : G.crossEdgeCount B (compVerts D) = 0 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1).2
      rw [SimpleGraph.crossEdgeCount_def] at h0
      have h1 := Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp h0 b hbB) v hvD
      have hbv : G.Adj b v := hvb.symm
      simp only [hbv, ↓reduceIte] at h1
      exact one_ne_zero h1
    have hex : ∃ u ∈ compVerts D, u ∉ strongDeleteVerts G W ∧ ∃ b' ∈ B_rem, G.Adj u b' :=
      ⟨v, hvD, hvW, b, hbRem, hvb⟩
    simp only [compColor, hDnot_star, ↓reduceIte, hex, ↓reduceDIte]
    have hv' := Classical.choose_spec hex
    have hb' := Classical.choose_spec hv'.2.2
    congr 2
    exact hcomp_B_uniq D hv'.1 hv'.2.1 (Finset.mem_sdiff.mp hb'.1).1 hb'.2 hvD hvW hbB hvb
  let color : ↥(strongDeleteVerts G W)ᶜ → Option (Sum V H.ConnectedComponent) := fun u ↦
    if u.1 ∈ B_rem then some (Sum.inl u.1)
    else if hu : u.1 ∈ ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts then
      compColor (H.connectedComponentMk ⟨u.1, hu⟩)
    else none
  have hmem_H : ∀ u : ↥(strongDeleteVerts G W)ᶜ, u.1 ∉ B_rem →
      u.1 ∈ ((⊤ : G.Subgraph).deleteVerts ((A : Set V) ∪ (B : Set V))).verts := by
    intro u hu
    refine ⟨Set.mem_univ _, ?_⟩
    rintro (huA | huB)
    · exact u.2 (hA_del u.1 huA)
    · by_cases huB₁ : u.1 ∈ B₁
      · exact u.2 (hB₁_del u.1 huB₁)
      · exact hu (Finset.mem_sdiff.mpr ⟨huB, huB₁⟩)
  have hcolor : ∀ u v, (G.induce (strongDeleteVerts G W)ᶜ).Adj u v → color u = color v := by
    intro u v huv
    have hadj : G.Adj u.1 v.1 := SimpleGraph.induce_adj.mp huv
    by_cases huB : u.1 ∈ B_rem <;> by_cases hvB : v.1 ∈ B_rem
    · exfalso
      exact not_adj_of_mem_Y hXY (hBY (Finset.mem_sdiff.mp huB).1)
        (hBY (Finset.mem_sdiff.mp hvB).1) hadj
    · have hvH := hmem_H v hvB
      simp only [color, huB, hvB, hvH, ↓reduceIte, ↓reduceDIte]
      exact (hcompColor_adj (H.connectedComponentMk ⟨v.1, hvH⟩)
        (mem_compVerts_iff.mpr ⟨hvH, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩)
        v.2 huB hadj.symm).symm
    · have huH := hmem_H u huB
      simp only [color, huB, hvB, huH, ↓reduceIte, ↓reduceDIte]
      exact hcompColor_adj (H.connectedComponentMk ⟨u.1, huH⟩)
        (mem_compVerts_iff.mpr ⟨huH, (ConnectedComponent.mem_supp_iff _ _).mpr rfl⟩)
        u.2 hvB hadj
    · have huH := hmem_H u huB
      have hvH := hmem_H v hvB
      simp only [color, huB, hvB, huH, hvH, ↓reduceIte, ↓reduceDIte]
      congr 1
      exact ConnectedComponent.sound (Adj.reachable (deleteVerts_top_coe_adj.mpr hadj))
  let S : Finset (Option (Sum V H.ConnectedComponent)) :=
    B_rem.image (fun b ↦ some (Sum.inl b)) ∪ Cstar_rem.image (fun D ↦ some (Sum.inr D))
  have hS_card : S.card = B_rem.card + Cstar_rem.card := by
    have hdisjS : Disjoint (B_rem.image (fun b ↦ (some (Sum.inl b) :
        Option (Sum V H.ConnectedComponent))))
        (Cstar_rem.image (fun D ↦ some (Sum.inr D))) := by
      refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨D, _, hEq⟩ := Finset.mem_image.mp h2
      exact absurd hEq (by simp)
    rw [Finset.card_union_of_disjoint hdisjS,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
      Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h)]
  have hS_att : ∀ c ∈ S, ∃ u, color u = c := by
    intro c hc
    rcases Finset.mem_union.mp hc with h1 | h2
    · obtain ⟨b, hbRem, rfl⟩ := Finset.mem_image.mp h1
      have hbB : b ∈ B := (Finset.mem_sdiff.mp hbRem).1
      have hb_notW : b ∉ W := by
        simp only [W, Wfin, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion, not_or,
          not_exists, not_and]
        refine ⟨⟨fun hbA₂ ↦ Finset.disjoint_right.mp hdisjAB hbB (Finset.mem_filter.mp hbA₂).1,
          (Finset.mem_sdiff.mp hbRem).2⟩, fun D hD hbW ↦ ?_⟩
        have hbD := (hWcomp_sub D ((Set.Finite.mem_toFinset _).mp hD) hbW).2
        obtain ⟨hbH, _⟩ := mem_compVerts_iff.mp hbD
        exact hbH.2 (Or.inr hbB)
      have hb_surv : b ∉ strongDeleteVerts G W :=
        notMem_strongDeleteVerts_of_mem_Y hXY hWY (hBY hbB) hb_notW
      exact ⟨⟨b, hb_surv⟩, by simp only [color, hbRem, ↓reduceIte]⟩
    · obtain ⟨D, hDrem, rfl⟩ := Finset.mem_image.mp h2
      have hDstar : D ∈ Cstar := (Finset.mem_filter.mp hDrem).1
      have hDN : D ∈ N := (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hDstar).1
      obtain ⟨w, hwD, hwY⟩ := exists_mem_Y_of_mem_nonSingletonOddComps hXY hcov hDN
      have hw_notW : w.1 ∉ W := by
        simp only [W, Wfin, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion, not_or,
          not_exists, not_and]
        refine ⟨⟨fun hwA₂ ↦ w.2.2 (Or.inl (Finset.mem_filter.mp hwA₂).1),
          fun hwB₁ ↦ Finset.disjoint_left.mp (Finset.mem_filter.mp hDrem).2 hwB₁
            (mem_compVerts_iff.mpr ⟨w.2, hwD⟩)⟩,
          fun D' hD' hwW ↦ ?_⟩
        by_cases hDD' : D' = D
        · subst hDD'
          have h0 : G.crossEdgeCount B (compVerts D') = 0 := (Finset.mem_filter.mp hDstar).2
          have hnot : ¬ (D' ∈ N ∧ 2 ≤ G.crossEdgeCount B (compVerts D')) := fun h ↦ by omega
          simp [Wcomp, hnot] at hwW
        · have hwD' := (hWcomp_sub D' ((Set.Finite.mem_toFinset _).mp hD') hwW).2
          exact Finset.disjoint_left.mp (disjoint_compVerts hDD') hwD'
            (mem_compVerts_iff.mpr ⟨w.2, hwD⟩)
      have hw_surv : w.1 ∉ strongDeleteVerts G W :=
        notMem_strongDeleteVerts_of_mem_Y hXY hWY hwY hw_notW
      have hw_notB : w.1 ∉ B_rem := fun h ↦ w.2.2 (Or.inr (Finset.mem_sdiff.mp h).1)
      refine ⟨⟨w.1, hw_surv⟩, ?_⟩
      simp only [color, hw_notB, w.2, ↓reduceIte, ↓reduceDIte]
      have hmk : H.connectedComponentMk w = D := (ConnectedComponent.mem_supp_iff D w).mp hwD
      simp only [hmk, compColor, hDrem, ↓reduceIte]
  have hcomp_ge : B_rem.card + Cstar_rem.card ≤ strongDeleteCompCount G W := by
    rw [← hS_card]
    exact le_strongDeleteCompCount_of_color color hcolor S hS_att
  -- Step 5: finish Case 1.
  by_cases h2 : 2 ≤ (B.card : ℤ) - (A₁.card : ℤ) + (Cstar.card : ℤ)
  · let m : ℕ := B.card + Cstar.card - A₁.card
    have hm2 : 2 ≤ m := by omega
    have hm_le : m ≤ strongDeleteCompCount G W := by omega
    have hW_ge := mul_le_ncard_of_isYTough htough' hWY hm2 hm_le
    omega
  · change 2 * (A₁.card : ℤ) + (A₂.card : ℤ) - (B.card : ℤ) +
      (G.crossEdgeCount B (remNonSingletonVerts G X 1 A B) : ℤ) - (N.ncard : ℤ) < 0 at hEq6
    rw [← hNcard] at hEq6
    have hA₁_zero : A₁.card = 0 := by omega
    have hA₂_zero : A₂.card = 0 := by omega
    have hB_star : B.card + Cstar.card = 1 := by omega
    have he_star :
        G.crossEdgeCount B (remNonSingletonVerts G X 1 A B) + Cstar.card = Nfin.card := by
      omega
    have hA_empty : A = ∅ := by
      ext v
      simp only [Finset.notMem_empty, iff_false]
      intro hvA
      have hvXY : v ∈ X ∨ v ∈ Y := by rw [← Set.mem_union, hcov]; exact Set.mem_univ _
      rcases hvXY with hvX | hvY
      · have hpos : 0 < A₁.card := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvA, hvX⟩⟩
        omega
      · have hpos : 0 < A₂.card := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvA, hvY⟩⟩
        omega
    by_cases hB0 : B.card = 0
    · have hB_empty : B = ∅ := Finset.card_eq_zero.mp hB0
      subst hA_empty hB_empty
      exact not_isBiasedBarrier_empty_empty hXY hcov htough' heven hB
    · have hB1 : B.card = 1 := by omega
      have hstar0 : Cstar.card = 0 := by omega
      obtain ⟨b₀, hB_eq⟩ := Finset.card_eq_one.mp hB1
      have he_eq : G.crossEdgeCount B (remNonSingletonVerts G X 1 A B) = N.ncard := by omega
      subst hA_empty hB_eq
      exact case_one_empty_A_singleton_B hXY hcov hno htough hcut heven hB he_eq

end CaseOne

end Papers.arxiv_2304_14172
