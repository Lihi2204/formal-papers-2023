module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Klyachko, Mikhail S. Terekhov,
   "Invariant systems of weighted representatives", arXiv:2306.11883 (v3),
   https://arxiv.org/abs/2306.11883, DOI: https://doi.org/10.1007/s10801-025-01400-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11883.Defs
public import PaperLib.Combinatorics.SimpleGraph.PanDiamondFree

/-!
# Mader 1-Edge Deletion Connectivity and Tadpole Graph Structure (`arXiv:2306.11883v3`)

Structural lemmas for tadpole graphs (`IsTadpoleGraph`) and Mader single-edge deletion
connectivity for Klyachko–Terekhov, *Invariant systems of weighted representatives*
(`arXiv:2306.11883v3`, `DOR-PR-E.TEX`, lines 328–397, 446–537):

1. Mader's single-edge deletion connectivity lemma
   (`connected_deleteEdges_singleton_of_ncard`, `connected_deleteEdges_singleton`).
2. Degree characterization and isomorphism invariance of `IsTadpoleGraph`
   (`isTadpoleGraph_iff_degree`, `iso_isTadpoleGraph_iff`).
3. Structural properties in `IsTadpoleGraph` (finiteness, connectedness, unique degree-`1` vertex,
   core vertex-transitivity, core connectedness, core minimum degree `≥ 2`, vertex/edge counts,
   core `2`-edge-connectivity, `K ≠ ⊥`, and core-to-tadpole edge extension).
4. Concrete cycle and pan graph witnesses (`isVertexTransitive_cycleGraph`,
   `isTadpoleGraph_panGraph`, `isTadpoleGraph_panGraph_three`,
   `not_isTadpoleGraph_cycleGraph_three`).
-/

public section

namespace Papers.arxiv_2306_11883

open SimpleGraph

/-! ### 1. Mader 1-Edge Deletion Connectivity and Tadpole Graphs -/

section Tadpole

variable {V W : Type*}

private lemma iso_isVertexTransitive_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.IsVertexTransitive ↔ H.IsVertexTransitive := by
  simp only [isVertexTransitive_iff]
  refine ⟨fun h x y ↦ ?_, fun h u v ↦ ?_⟩
  · obtain ⟨ψ, hψ⟩ := h (φ.symm x) (φ.symm y)
    exact ⟨(φ.symm.trans ψ).trans φ, by simp [hψ]⟩
  · obtain ⟨ψ, hψ⟩ := h (φ u) (φ v)
    exact ⟨(φ.trans ψ).trans φ.symm, by simp [hψ]⟩

/-- `ncard`-based version of `connected_deleteEdges_singleton` requiring no `Fintype` or
`DecidableRel` instances. -/
theorem connected_deleteEdges_singleton_of_ncard [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) {v₀ : V}
    (hdeg : 2 ≤ (G.neighborSet v₀).ncard) (e : Sym2 V) : (G.deleteEdges {e}).Connected := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine { preconnected := fun x y ↦ ?_, nonempty := hconn.nonempty }
  by_contra hnot
  let C := (G.deleteEdges {e}).connectedComponentMk x
  let S : Finset V := C.supp.toFinset
  have hxS : x ∈ S := Set.mem_toFinset.mpr (by rw [ConnectedComponent.mem_supp_iff])
  have hySc : y ∈ Sᶜ := by
    rw [Finset.mem_compl, Set.mem_toFinset, ConnectedComponent.mem_supp_iff,
      ConnectedComponent.eq]
    exact fun hxy ↦ hnot hxy.symm
  have hcut : G.degree v₀ ≤ directedCutCard G S :=
    hvt.degree_le_directedCutCard hconn v₀ ⟨x, hxS⟩ ⟨y, hySc⟩
  have hcut_le : directedCutCard G S ≤ 1 := by
    rw [directedCutCard_def, Finset.card_le_one]
    intro p₁ hp₁ p₂ hp₂
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl] at hp₁ hp₂
    have hmem_e : ∀ {a b : V}, a ∈ S → b ∉ S → G.Adj a b → s(a, b) = e := by
      intro a b ha hb hadj
      by_contra hne
      rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at ha
      have hb' : (G.deleteEdges {e}).Reachable x b :=
        ha.symm.trans (deleteEdges_adj.mpr ⟨hadj, hne⟩).reachable
      exact hb (Set.mem_toFinset.mpr
        (by rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]; exact hb'.symm))
    have heq : s(p₁.1, p₁.2) = s(p₂.1, p₂.2) :=
      (hmem_e hp₁.1.1 hp₁.1.2 hp₁.2).trans (hmem_e hp₂.1.1 hp₂.1.2 hp₂.2).symm
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact (hp₂.1.2 (h1 ▸ hp₁.1.1)).elim
  rw [← G.ncard_neighborSet v₀] at hcut
  omega

/-- **Mader 1-edge deletion connectivity lemma**: in a finite connected vertex-transitive simple
graph `G` where some vertex `v₀` has degree at least `2`, deleting any single pair `e : Sym2 V`
leaves `G.deleteEdges {e}` connected. -/
theorem connected_deleteEdges_singleton [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) {v₀ : V} [Fintype (G.neighborSet v₀)]
    (hdeg : 2 ≤ G.degree v₀) (e : Sym2 V) : (G.deleteEdges {e}).Connected :=
  connected_deleteEdges_singleton_of_ncard hconn hvt
    (by rwa [G.ncard_neighborSet v₀]) e

/-- Degree-based characterization of `IsTadpoleGraph` for finite decidable graphs. -/
theorem isTadpoleGraph_iff_degree {W : Type*} [Fintype W] {K : SimpleGraph W}
    [DecidableRel K.Adj] :
    IsTadpoleGraph K ↔
      K.Connected ∧ (∃! v₀ : W, K.degree v₀ = 1) ∧
        ∀ v₀ : W, K.degree v₀ = 1 → (K.induce ({v₀}ᶜ : Set W)).IsVertexTransitive := by
  simp only [isTadpoleGraph_iff, K.ncard_neighborSet, and_iff_right (inferInstance : Finite W)]

private def isoInduceCompl {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (v : V) :
    G.induce ({v}ᶜ : Set V) ≃g H.induce ({φ v}ᶜ : Set W) where
  toEquiv :=
    { toFun := fun x ↦ ⟨φ x.1, fun h ↦ x.2 (φ.injective h)⟩
      invFun := fun y ↦ ⟨φ.symm y.1, fun h ↦ y.2 (by simpa using congrArg φ h)⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (φ.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.apply_symm_apply y) }
  map_rel_iff' := φ.map_rel_iff

private lemma isTadpoleGraph_of_iso {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (ψ : GA ≃g GB) (h : IsTadpoleGraph GA) : IsTadpoleGraph GB := by
  rcases isTadpoleGraph_iff.mp h with ⟨_, hconn, ⟨v₀, hv₀, huniq⟩, hvt⟩
  have hnb : ∀ a : A, (GB.neighborSet (ψ a)).ncard = (GA.neighborSet a).ncard := fun a ↦ by
    rw [← ψ.image_neighborSet, Set.ncard_image_of_injective _ ψ.injective]
  refine isTadpoleGraph_iff.mpr ⟨Finite.of_equiv A ψ.toEquiv, ψ.connected_iff.mp hconn,
    ⟨ψ v₀, (hnb v₀).trans hv₀, fun w hw ↦ ?_⟩, fun w hw ↦ ?_⟩
  · have hw' : (GA.neighborSet (ψ.symm w)).ncard = 1 := by
      rw [← hnb (ψ.symm w), ψ.apply_symm_apply]; exact hw
    rw [← huniq (ψ.symm w) hw', ψ.apply_symm_apply]
  · have hw' : (GA.neighborSet (ψ.symm w)).ncard = 1 := by
      rw [← hnb (ψ.symm w), ψ.apply_symm_apply]; exact hw
    have hiso := isoInduceCompl ψ (ψ.symm w)
    rw [ψ.apply_symm_apply] at hiso
    exact (iso_isVertexTransitive_iff hiso).mp (hvt (ψ.symm w) hw')

/-- Graph isomorphisms preserve and reflect `IsTadpoleGraph`. -/
theorem iso_isTadpoleGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    IsTadpoleGraph G ↔ IsTadpoleGraph H :=
  ⟨isTadpoleGraph_of_iso φ, isTadpoleGraph_of_iso φ.symm⟩

namespace IsTadpoleGraph

variable {K : SimpleGraph W}

/-- Finiteness of the vertex type of a tadpole graph. -/
theorem finite (hK : IsTadpoleGraph K) : Finite W :=
  (isTadpoleGraph_iff.mp hK).1

/-- Connectedness of a tadpole graph. -/
theorem connected (hK : IsTadpoleGraph K) : K.Connected :=
  (isTadpoleGraph_iff.mp hK).2.1

/-- Existence and uniqueness of the degree-`1` vertex of a tadpole graph. -/
theorem existsUnique_ncard_neighborSet_eq_one (hK : IsTadpoleGraph K) :
    ∃! v₀ : W, (K.neighborSet v₀).ncard = 1 :=
  (isTadpoleGraph_iff.mp hK).2.2.1

/-- Vertex-transitivity of `K.induce ({v₀}ᶜ)` at the degree-`1` vertex `v₀` of a tadpole graph. -/
theorem isVertexTransitive_induce_compl (hK : IsTadpoleGraph K) {v₀ : W}
    (hv₀ : (K.neighborSet v₀).ncard = 1) :
    (K.induce ({v₀}ᶜ : Set W)).IsVertexTransitive :=
  (isTadpoleGraph_iff.mp hK).2.2.2 v₀ hv₀

private lemma existsUnique_adj_of_ncard_eq_one {v₀ : W} (hv₀ : (K.neighborSet v₀).ncard = 1) :
    ∃! u₀ : W, K.Adj v₀ u₀ := by
  rw [Set.ncard_eq_one] at hv₀
  obtain ⟨u₀, hu₀⟩ := hv₀
  refine ⟨u₀, ?_, fun y hy ↦ ?_⟩
  · change u₀ ∈ K.neighborSet v₀
    rw [hu₀]
    exact Set.mem_singleton u₀
  · have hy' : y ∈ K.neighborSet v₀ := hy
    rw [hu₀, Set.mem_singleton_iff] at hy'
    exact hy'

/-- Deleting the unique degree-`1` vertex `v₀` of a tadpole graph `K` leaves a connected induced
subgraph `K.induce ({v₀}ᶜ)`. -/
theorem connected_induce_compl (hK : IsTadpoleGraph K) {v₀ : W}
    (hv₀ : (K.neighborSet v₀).ncard = 1) :
    (K.induce ({v₀}ᶜ : Set W)).Connected := by
  obtain ⟨u₀, hu₀, hu₀_uniq⟩ := existsUnique_adj_of_ncard_eq_one hv₀
  have hne : Nonempty ({v₀}ᶜ : Set W) := ⟨⟨u₀, (K.ne_of_adj hu₀).symm⟩⟩
  refine { preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_, nonempty := hne }
  obtain ⟨p, hp⟩ := (hK.connected.preconnected x y).exists_isPath
  have aux : ∀ {a b : W} (q : K.Walk a b), q.IsPath →
      ∀ (ha : a ∈ ({v₀}ᶜ : Set W)) (hb : b ∈ ({v₀}ᶜ : Set W)),
        (K.induce ({v₀}ᶜ : Set W)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b q hq ha hb
    induction q with
    | nil => exact Reachable.rfl
    | @cons a c b hac r ih =>
      by_cases hc : c = v₀
      · subst hc
        cases r with
        | nil => exact (hb rfl).elim
        | @cons _ d _ hvd s =>
          exfalso
          have hnodup : (Walk.cons hac (Walk.cons hvd s)).support.Nodup := hq.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnodup
          have ha_eq : a = u₀ := hu₀_uniq a hac.symm
          have hd_eq : d = u₀ := hu₀_uniq d hvd
          exact hnodup.1 (List.mem_cons_of_mem c (ha_eq ▸ hd_eq ▸ s.start_mem_support))
      · have hadj : (K.induce ({v₀}ᶜ : Set W)).Adj ⟨a, ha⟩ ⟨c, hc⟩ := hac
        exact hadj.reachable.trans (ih hq.of_cons hc hb)
  exact aux p hp hx hy

private lemma ncard_neighborSet_eq_compl_of_not_adj {v₀ : W} {u : ({v₀}ᶜ : Set W)}
    (hnadj : ¬ K.Adj v₀ u.1) :
    (K.neighborSet u.1).ncard = ((K.induce ({v₀}ᶜ : Set W)).neighborSet u).ncard := by
  have himg : Subtype.val '' (K.induce ({v₀}ᶜ : Set W)).neighborSet u = K.neighborSet u.1 := by
    ext w
    simp only [Set.mem_image, mem_neighborSet, induce_adj, Subtype.exists, Set.mem_compl_iff,
      Set.mem_singleton_iff, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨fun h ↦ hnadj (h ▸ hadj.symm), hadj⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma ncard_neighborSet_eq_compl_add_one (hfin : Finite W) {v₀ : W} {u : ({v₀}ᶜ : Set W)}
    (hadj : K.Adj v₀ u.1) :
    (K.neighborSet u.1).ncard = ((K.induce ({v₀}ᶜ : Set W)).neighborSet u).ncard + 1 := by
  classical
  have hsub : K.neighborSet u.1 =
      insert v₀ (Subtype.val '' (K.induce ({v₀}ᶜ : Set W)).neighborSet u) := by
    ext w
    simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_image, induce_adj, Subtype.exists,
      Set.mem_compl_iff, Set.mem_singleton_iff, exists_and_right, exists_eq_right]
    exact ⟨fun huw ↦ if hw : w = v₀ then Or.inl hw else Or.inr ⟨hw, huw⟩,
      fun h ↦ h.elim (fun hw ↦ hw ▸ hadj.symm) fun ⟨_, huw⟩ ↦ huw⟩
  have hv₀_not : v₀ ∉ Subtype.val '' (K.induce ({v₀}ᶜ : Set W)).neighborSet u := by
    rintro ⟨⟨w, hw⟩, _, h⟩; exact hw h
  rw [hsub, Set.ncard_insert_of_notMem hv₀_not (Set.toFinite _),
    Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma ncard_neighborSet_const_of_isVertexTransitive [Finite V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (x y : V) :
    (G.neighborSet x).ncard = (G.neighborSet y).ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  simpa [G.ncard_neighborSet] using hvt.degree_eq x y

/-- Every vertex of the vertex-transitive core `K.induce ({v₀}ᶜ)` of a tadpole graph has degree
at least `2`. -/
theorem two_le_ncard_neighborSet_induce_compl (hK : IsTadpoleGraph K) {v₀ : W}
    (hv₀ : (K.neighborSet v₀).ncard = 1) (u : ({v₀}ᶜ : Set W)) :
    2 ≤ ((K.induce ({v₀}ᶜ : Set W)).neighborSet u).ncard := by
  have hfin : Finite W := hK.finite
  have hvt : (K.induce ({v₀}ᶜ : Set W)).IsVertexTransitive :=
    hK.isVertexTransitive_induce_compl hv₀
  obtain ⟨u₀, hu₀, hu₀_uniq⟩ := existsUnique_adj_of_ncard_eq_one hv₀
  have hu₀_ne : u₀ ∈ ({v₀}ᶜ : Set W) := (K.ne_of_adj hu₀).symm
  let u₀' : ({v₀}ᶜ : Set W) := ⟨u₀, hu₀_ne⟩
  have hconst : ∀ x : ({v₀}ᶜ : Set W),
      ((K.induce ({v₀}ᶜ : Set W)).neighborSet x).ncard =
        ((K.induce ({v₀}ᶜ : Set W)).neighborSet u₀').ncard :=
    fun x ↦ ncard_neighborSet_const_of_isVertexTransitive hvt x u₀'
  by_contra hlt
  have h01 : ((K.induce ({v₀}ᶜ : Set W)).neighborSet u₀').ncard = 0 ∨
      ((K.induce ({v₀}ᶜ : Set W)).neighborSet u₀').ncard = 1 := by
    have := hconst u; omega
  obtain ⟨_, _, hv₀_uniq⟩ := hK.existsUnique_ncard_neighborSet_eq_one
  rcases h01 with h0 | h1
  · have hu₀_deg : (K.neighborSet u₀).ncard = 1 := by
      rw [ncard_neighborSet_eq_compl_add_one hfin (u := u₀') hu₀, h0]
    exact hu₀_ne ((hv₀_uniq u₀ hu₀_deg).trans (hv₀_uniq v₀ hv₀).symm)
  · obtain ⟨u₁', hu₁'⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
      ((K.induce ({v₀}ᶜ : Set W)).neighborSet u₀').ncard ≠ 0)
    have hu₁_ne_u₀ : u₁'.1 ≠ u₀ := fun h ↦ by
      have heq : u₁' = u₀' := Subtype.ext h
      rw [heq] at hu₁'
      exact (K.induce ({v₀}ᶜ : Set W)).loopless.irrefl u₀' hu₁'
    have hnadj_v₀ : ¬ K.Adj v₀ u₁'.1 := fun h ↦ hu₁_ne_u₀ (hu₀_uniq u₁'.1 h)
    have hu₁_deg : (K.neighborSet u₁'.1).ncard = 1 := by
      rw [ncard_neighborSet_eq_compl_of_not_adj hnadj_v₀, hconst u₁', h1]
    exact u₁'.2 ((hv₀_uniq u₁'.1 hu₁_deg).trans (hv₀_uniq v₀ hv₀).symm)

/-- `degree`-based form of `IsTadpoleGraph.two_le_ncard_neighborSet_induce_compl`. -/
theorem two_le_degree_induce_compl (hK : IsTadpoleGraph K) {v₀ : W}
    (hv₀ : (K.neighborSet v₀).ncard = 1) (u : ({v₀}ᶜ : Set W))
    [Fintype ((K.induce ({v₀}ᶜ : Set W)).neighborSet u)] :
    2 ≤ (K.induce ({v₀}ᶜ : Set W)).degree u := by
  rw [← (K.induce ({v₀}ᶜ : Set W)).ncard_neighborSet u]
  exact hK.two_le_ncard_neighborSet_induce_compl hv₀ u

/-- The vertex-transitive core `K.induce ({v₀}ᶜ)` of a tadpole graph has at least `3` vertices. -/
theorem three_le_card_compl (hK : IsTadpoleGraph K) {v₀ : W}
    (hv₀ : (K.neighborSet v₀).ncard = 1) :
    3 ≤ Nat.card ({v₀}ᶜ : Set W) := by
  have hfin : Finite W := hK.finite
  obtain ⟨u₀, hu₀, _⟩ := existsUnique_adj_of_ncard_eq_one hv₀
  let u₀' : ({v₀}ᶜ : Set W) := ⟨u₀, (K.ne_of_adj hu₀).symm⟩
  let K₀ := K.induce ({v₀}ᶜ : Set W)
  have hdeg : 2 ≤ (K₀.neighborSet u₀').ncard :=
    hK.two_le_ncard_neighborSet_induce_compl hv₀ u₀'
  have hnot : u₀' ∉ K₀.neighborSet u₀' := fun h ↦ K₀.loopless.irrefl u₀' h
  have hcard : 3 ≤ (insert u₀' (K₀.neighborSet u₀')).ncard := by
    rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _)]; omega
  have hle : (insert u₀' (K₀.neighborSet u₀')).ncard ≤ (Set.univ : Set ({v₀}ᶜ : Set W)).ncard :=
    Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  rw [Set.ncard_univ] at hle
  omega

/-- The vertex-transitive core `K.induce ({v₀}ᶜ)` of a tadpole graph has at least `2` vertices. -/
theorem two_le_card_compl (hK : IsTadpoleGraph K) {v₀ : W}
    (hv₀ : (K.neighborSet v₀).ncard = 1) :
    2 ≤ Nat.card ({v₀}ᶜ : Set W) :=
  Nat.le_trans (by omega) (hK.three_le_card_compl hv₀)

/-- Every tadpole graph has at least `4` vertices. -/
theorem four_le_card (hK : IsTadpoleGraph K) : 4 ≤ Nat.card W := by
  have hfin : Finite W := hK.finite
  obtain ⟨v₀, hv₀, _⟩ := hK.existsUnique_ncard_neighborSet_eq_one
  have h3 := hK.three_le_card_compl hv₀
  rw [Nat.card_coe_set_eq ({v₀}ᶜ : Set W)] at h3
  have hsum : ({v₀} : Set W).ncard + ({v₀}ᶜ : Set W).ncard = Nat.card W :=
    Set.ncard_add_ncard_compl {v₀}
  rw [Set.ncard_singleton] at hsum
  omega

/-- Every tadpole graph has at least `3` vertices. -/
theorem three_le_card (hK : IsTadpoleGraph K) : 3 ≤ Nat.card W :=
  Nat.le_trans (by omega) hK.four_le_card

/-- Deleting any single edge from the vertex-transitive core `K.induce ({v₀}ᶜ)` of a tadpole
graph leaves it connected. -/
theorem connected_deleteEdges_singleton_induce_compl (hK : IsTadpoleGraph K) {v₀ : W}
    (hv₀ : (K.neighborSet v₀).ncard = 1) (e : Sym2 ({v₀}ᶜ : Set W)) :
    ((K.induce ({v₀}ᶜ : Set W)).deleteEdges {e}).Connected := by
  have hfin : Finite W := hK.finite
  obtain ⟨u₀, hu₀, _⟩ := existsUnique_adj_of_ncard_eq_one hv₀
  exact connected_deleteEdges_singleton_of_ncard
    (hK.connected_induce_compl hv₀)
    (hK.isVertexTransitive_induce_compl hv₀)
    (hK.two_le_ncard_neighborSet_induce_compl hv₀ ⟨u₀, (K.ne_of_adj hu₀).symm⟩) e

/-- Deleting the unique degree-`1` vertex `v₀` removes exactly one edge from a tadpole graph `K`.
-/
theorem ncard_edgeSet_eq (hK : IsTadpoleGraph K) {v₀ : W}
    (hv₀ : (K.neighborSet v₀).ncard = 1) :
    K.edgeSet.ncard = (K.induce ({v₀}ᶜ : Set W)).edgeSet.ncard + 1 := by
  have hfin : Finite W := hK.finite
  obtain ⟨u₀, hu₀, hu₀_uniq⟩ := existsUnique_adj_of_ncard_eq_one hv₀
  have hset : K.edgeSet =
      insert s(v₀, u₀) (Sym2.map Subtype.val '' (K.induce ({v₀}ᶜ : Set W)).edgeSet) := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [mem_edgeSet, Set.mem_insert_iff, Set.mem_image, Sym2.eq_iff]
    constructor
    · intro hab
      by_cases ha : a = v₀
      · exact Or.inl (.inl ⟨ha, hu₀_uniq b (ha ▸ hab)⟩)
      · by_cases hb : b = v₀
        · exact Or.inl (.inr ⟨hu₀_uniq a (hb ▸ hab.symm), hb⟩)
        · exact Or.inr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
    · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨e', he', heq⟩)
      · exact hu₀
      · exact hu₀.symm
      · exact K.mem_edgeSet.mp (heq ▸ (Embedding.induce ({v₀}ᶜ : Set W)).toHom.map_mem_edgeSet he')
  have hnot : s(v₀, u₀) ∉ Sym2.map Subtype.val '' (K.induce ({v₀}ᶜ : Set W)).edgeSet := by
    rintro ⟨e', _, heq⟩
    induction e' using Sym2.ind with | _ x y =>
    rw [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨hx, _⟩ | ⟨_, hy⟩ <;> [exact x.2 hx; exact y.2 hy]
  rw [hset, Set.ncard_insert_of_notMem hnot (Set.toFinite _),
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

/-- The vertex-transitive core `K.induce ({v₀}ᶜ)` of a tadpole graph has at least `3` edges. -/
theorem three_le_ncard_edgeSet_induce_compl (hK : IsTadpoleGraph K) {v₀ : W}
    (hv₀ : (K.neighborSet v₀).ncard = 1) :
    3 ≤ (K.induce ({v₀}ᶜ : Set W)).edgeSet.ncard := by
  have hfin : Finite W := hK.finite
  set K₀ := K.induce ({v₀}ᶜ : Set W)
  obtain ⟨u₀, hu₀, _⟩ := existsUnique_adj_of_ncard_eq_one hv₀
  let u₀' : ({v₀}ᶜ : Set W) := ⟨u₀, (K.ne_of_adj hu₀).symm⟩
  have h2u : 2 ≤ (K₀.neighborSet u₀').ncard := hK.two_le_ncard_neighborSet_induce_compl hv₀ u₀'
  obtain ⟨a, ha⟩ :=
    Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_two h2u))
  have hdiff_ne : (K₀.neighborSet u₀' \ {a}).Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    have hcard : (K₀.neighborSet u₀' \ {a}).ncard + ({a} : Set ({v₀}ᶜ : Set W)).ncard =
        (K₀.neighborSet u₀').ncard :=
      Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr ha) (Set.toFinite _)
    rw [Set.ncard_singleton] at hcard
    omega
  obtain ⟨b, hb, hba⟩ := hdiff_ne
  have hc_ex : ∃ c, c ∈ K₀.neighborSet a ∧ c ≠ u₀' := by
    by_contra hnone
    push Not at hnone
    have hle := Set.ncard_le_ncard (fun z hz ↦ Set.mem_singleton_iff.mpr (hnone z hz))
      (Set.toFinite ({u₀'} : Set ({v₀}ᶜ : Set W)))
    rw [Set.ncard_singleton] at hle
    have h2 : 2 ≤ (K₀.neighborSet a).ncard := hK.two_le_ncard_neighborSet_induce_compl hv₀ a
    omega
  obtain ⟨c, hc, hcu⟩ := hc_ex
  have h12 : s(u₀', a) ≠ s(u₀', b) := fun h ↦ by
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, rfl⟩ | ⟨hu, _⟩
    · exact hba rfl
    · exact K₀.ne_of_adj hb hu
  have h13 : s(u₀', a) ≠ s(a, c) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left u₀' a) with rfl | rfl
    · exact K₀.ne_of_adj ha rfl
    · exact hcu rfl
  have h23 : s(u₀', b) ≠ s(a, c) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left u₀' b) with rfl | rfl
    · exact K₀.ne_of_adj ha rfl
    · exact hcu rfl
  have hsub : ({s(u₀', a), s(u₀', b), s(a, c)} : Set (Sym2 ({v₀}ᶜ : Set W))) ⊆ K₀.edgeSet := by
    rintro e (rfl | rfl | rfl) <;> assumption
  have hcard : ({s(u₀', a), s(u₀', b), s(a, c)} : Set (Sym2 ({v₀}ᶜ : Set W))).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h12, h13]) (Set.toFinite _), Set.ncard_pair h23]
  exact hcard ▸ Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Every tadpole graph has at least `4` edges. -/
theorem four_le_ncard_edgeSet (hK : IsTadpoleGraph K) : 4 ≤ K.edgeSet.ncard := by
  obtain ⟨v₀, hv₀, _⟩ := hK.existsUnique_ncard_neighborSet_eq_one
  rw [hK.ncard_edgeSet_eq hv₀]
  have := hK.three_le_ncard_edgeSet_induce_compl hv₀
  omega

/-- Every tadpole graph has at least one edge (`K ≠ ⊥`). -/
theorem ne_bot (hK : IsTadpoleGraph K) : K ≠ ⊥ := fun hbot ↦ by
  have h4 := hK.four_le_ncard_edgeSet
  simp [hbot] at h4

/-- **Tadpole extension lemma (explicit subgraph form)**: attaching a new vertex `w ∉ S.verts`
along a single edge `huw : Γ.Adj u w` from any vertex `u ∈ S.verts` of a subgraph `S` isomorphic
to the core `K.induce ({v₀}ᶜ)` produces `S ⊔ Γ.subgraphOfAdj huw` isomorphic to `K`. -/
theorem nonempty_iso_sup_subgraphOfAdj {Γ : SimpleGraph V} (hK : IsTadpoleGraph K) {v₀ : W}
    (hv₀ : (K.neighborSet v₀).ncard = 1) {S : Γ.Subgraph}
    (hS : Nonempty (S.coe ≃g K.induce ({v₀}ᶜ : Set W))) {u w : V}
    (hu : u ∈ S.verts) (hw : w ∉ S.verts) (huw : Γ.Adj u w) :
    Nonempty ((S ⊔ Γ.subgraphOfAdj huw).coe ≃g K) := by
  classical
  obtain ⟨e₀⟩ := hS
  obtain ⟨u₀, hu₀, hu₀_uniq⟩ := existsUnique_adj_of_ncard_eq_one hv₀
  let u₀' : ({v₀}ᶜ : Set W) := ⟨u₀, (K.ne_of_adj hu₀).symm⟩
  obtain ⟨ψ, hψ⟩ := hK.isVertexTransitive_induce_compl hv₀ (e₀ ⟨u, hu⟩) u₀'
  let φ : S.coe ≃g K.induce ({v₀}ᶜ : Set W) := e₀.trans ψ
  have hφu : φ ⟨u, hu⟩ = u₀' := hψ
  let S' := S ⊔ Γ.subgraphOfAdj huw
  have hS'_mem : ∀ x ∈ S.verts, x ∈ S'.verts := fun _ hx ↦ Or.inl hx
  have hw_mem : w ∈ S'.verts := Or.inr (Or.inr rfl)
  have hS'_verts : ∀ x ∈ S'.verts, x ∉ S.verts → x = w := by
    rintro x (hx | hx | hx) hnot
    · exact (hnot hx).elim
    · exact (hnot (hx ▸ hu)).elim
    · exact hx
  let toFun : S'.verts → W := fun x ↦
    if hx : x.1 ∈ S.verts then (φ ⟨x.1, hx⟩).1 else v₀
  let invFun : W → S'.verts := fun y ↦
    if hy : y = v₀ then ⟨w, hw_mem⟩
    else ⟨(φ.symm ⟨y, hy⟩).1, hS'_mem _ (φ.symm ⟨y, hy⟩).2⟩
  have hcross : ∀ {a b : S'.verts}, a.1 ∈ S.verts → b.1 ∉ S.verts →
      (K.Adj (toFun a) (toFun b) ↔ S'.Adj a.1 b.1) := by
    intro a b ha hb
    have hbw : b.1 = w := hS'_verts b.1 b.2 hb
    simp only [toFun, ha, hb, ↓reduceDIte]
    have hleft : K.Adj (φ ⟨a.1, ha⟩).1 v₀ ↔ a.1 = u := by
      rw [adj_comm]
      refine ⟨fun hadj ↦ ?_, fun hau ↦ ?_⟩
      · have hsub : φ ⟨a.1, ha⟩ = φ ⟨u, hu⟩ := by
          rw [hφu]; exact Subtype.ext (hu₀_uniq _ hadj)
        exact congrArg Subtype.val (φ.injective hsub)
      · have hau' : (⟨a.1, ha⟩ : S.verts) = ⟨u, hu⟩ := Subtype.ext hau
        have hval : (φ ⟨a.1, ha⟩).1 = u₀ := hau' ▸ congrArg Subtype.val hφu
        simpa [hval] using hu₀
    have hright : S'.Adj a.1 b.1 ↔ a.1 = u := by
      rw [hbw]
      simp only [S', Subgraph.sup_adj, subgraphOfAdj_adj, Sym2.eq_iff]
      refine ⟨?_, fun hau ↦ Or.inr (.inl ⟨hau.symm, trivial⟩)⟩
      rintro (hSab | ⟨hau, _⟩ | ⟨haw, _⟩)
      · exact (hw hSab.snd_mem).elim
      · exact hau.symm
      · exact (hw (haw ▸ hu)).elim
    rw [hleft, hright]
  refine ⟨{
    toEquiv :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun ⟨x, hx⟩ ↦ by
          dsimp only [toFun, invFun]
          by_cases hxS : x ∈ S.verts
          · have hne : (φ ⟨x, hxS⟩).1 ≠ v₀ := (φ ⟨x, hxS⟩).2
            simp only [hxS, ↓reduceDIte, hne, Subtype.ext_iff]
            simp
          · simp only [hxS, ↓reduceDIte]
            exact Subtype.ext (hS'_verts x hx hxS).symm
        right_inv := fun y ↦ by
          dsimp only [toFun, invFun]
          by_cases hy : y = v₀
          · subst hy; simp [hw]
          · simp only [hy, ↓reduceDIte, Subtype.coe_prop]
            change (φ ⟨(φ.symm ⟨y, hy⟩).1, _⟩).1 = y
            simp }
    map_rel_iff' := fun {x y} ↦ ?_
  }⟩
  change K.Adj (toFun x) (toFun y) ↔ S'.Adj x.1 y.1
  by_cases hxS : x.1 ∈ S.verts <;> by_cases hyS : y.1 ∈ S.verts
  · simp only [toFun, hxS, hyS, ↓reduceDIte]
    have hK0 : K.Adj (φ ⟨x.1, hxS⟩).1 (φ ⟨y.1, hyS⟩).1 ↔ S.Adj x.1 y.1 :=
      φ.map_rel_iff
    rw [hK0]
    simp only [S', Subgraph.sup_adj, subgraphOfAdj_adj, Sym2.eq_iff, iff_self_or]
    rintro (⟨_, hwy⟩ | ⟨_, hwx⟩)
    · exact (hw (hwy ▸ hyS)).elim
    · exact (hw (hwx ▸ hxS)).elim
  · exact hcross hxS hyS
  · rw [adj_comm, S'.adj_comm]
    exact hcross hyS hxS
  · have hxw : x.1 = w := hS'_verts x.1 x.2 hxS
    have hyw : y.1 = w := hS'_verts y.1 y.2 hyS
    simp only [toFun, hxS, hyS, ↓reduceDIte, K.loopless.irrefl, false_iff]
    intro hS'
    rw [hxw, hyw] at hS'
    exact S'.loopless.irrefl w hS'

/-- **Tadpole extension lemma (existential edge-set form)**: for any subgraph `S : Γ.Subgraph`
isomorphic to `K.induce ({v₀}ᶜ)` and any edge `s(u, w) ∈ Γ.edgeSet` with `u ∈ S.verts` and
`w ∉ S.verts`, there exists `S' : Γ.Subgraph` isomorphic to `K` with
`S'.edgeSet = insert s(u, w) S.edgeSet` and `S'.verts = insert w S.verts`. -/
theorem exists_iso_extend_edge {Γ : SimpleGraph V} (hK : IsTadpoleGraph K) {v₀ : W}
    (hv₀ : (K.neighborSet v₀).ncard = 1) {S : Γ.Subgraph}
    (hS : Nonempty (S.coe ≃g K.induce ({v₀}ᶜ : Set W))) {u w : V}
    (hu : u ∈ S.verts) (hw : w ∉ S.verts) (huw : s(u, w) ∈ Γ.edgeSet) :
    ∃ S' : Γ.Subgraph,
      Nonempty (S'.coe ≃g K) ∧ S'.edgeSet = insert s(u, w) S.edgeSet ∧
        S'.verts = insert w S.verts := by
  have hadj : Γ.Adj u w := Γ.mem_edgeSet.mp huw
  refine ⟨S ⊔ Γ.subgraphOfAdj hadj,
    hK.nonempty_iso_sup_subgraphOfAdj hv₀ hS hu hw hadj, ?_, ?_⟩
  · rw [Subgraph.edgeSet_sup, edgeSet_subgraphOfAdj, Set.union_singleton]
  · simp only [Subgraph.verts_sup, subgraphOfAdj_verts]
    ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun hz ↦ hz.elim Or.inr (fun hz' ↦ hz'.elim (fun hzu ↦ Or.inr (hzu ▸ hu)) Or.inl),
      fun hz ↦ hz.elim (fun hzw ↦ Or.inr (Or.inr hzw)) Or.inl⟩

end IsTadpoleGraph

end Tadpole

/-! ### 2. Non-Vacuity Benchmark Witnesses -/

section Witnesses

/-- Every cycle graph `cycleGraph n` is vertex-transitive via modular translations. -/
theorem isVertexTransitive_cycleGraph (n : ℕ) : (cycleGraph n).IsVertexTransitive := by
  cases n with
  | zero => intro u; exact u.elim0
  | succ m =>
    intro u v
    refine ⟨{ toEquiv := Equiv.addRight (v - u), map_rel_iff' := fun {a b} ↦ ?_ }, by simp⟩
    simp [cycleGraph_adj']

private def panGraphComplNoneIsoCycleGraph (n : ℕ) :
    ((panGraph n).induce ({none}ᶜ : Set (Option (Fin n)))) ≃g cycleGraph n where
  toEquiv :=
    { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
        | none, hx => (hx rfl).elim
        | some i, _ => i
      invFun := fun i ↦ ⟨some i, Option.some_ne_none i⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with | none => exact (hx rfl).elim | some i => rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {u v} := by
    rcases u with ⟨_ | i, hu⟩
    · exact (hu rfl).elim
    · rcases v with ⟨_ | j, hv⟩
      · exact (hv rfl).elim
      · exact panGraph_adj_some_some

/-- Positive benchmark witness: for every `n ≥ 3`, `panGraph n` is a tadpole graph. -/
theorem isTadpoleGraph_panGraph {n : ℕ} (hn : 3 ≤ n) : IsTadpoleGraph (panGraph n) := by
  have hnb_none : (panGraph n).neighborSet none = {some ⟨0, by omega⟩} := by
    ext x
    cases x with
    | none => simp
    | some i => simp [Fin.ext_iff]
  have hcard_none : ((panGraph n).neighborSet none).ncard = 1 := by
    rw [hnb_none, Set.ncard_singleton]
  have hcard_some : ∀ i : Fin n, 2 ≤ ((panGraph n).neighborSet (some i)).ncard := by
    intro i
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hsub : Option.some '' (cycleGraph (m + 3)).neighborSet i ⊆
        (panGraph (m + 3)).neighborSet (some i) := by
      rintro _ ⟨j, hj, rfl⟩
      exact panGraph_adj_some_some.mpr ((mem_neighborSet _ _ _).mp hj)
    have hcyc : ((cycleGraph (m + 3)).neighborSet i).ncard = 2 := by
      rw [SimpleGraph.ncard_neighborSet, cycleGraph_degree_three_le]
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rwa [Set.ncard_image_of_injective _ (@Option.some_injective (Fin (m + 3))), hcyc] at hle
  refine isTadpoleGraph_iff.mpr
    ⟨inferInstance, connected_panGraph n, ⟨none, hcard_none, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · cases x with
    | none => rfl
    | some i => have := hcard_some i; omega
  · have hx_none : x = none := by
      cases x with
      | none => rfl
      | some i => have := hcard_some i; omega
    subst hx_none
    exact (iso_isVertexTransitive_iff (panGraphComplNoneIsoCycleGraph n)).mpr
      (isVertexTransitive_cycleGraph n)

/-- Positive benchmark witness (tailed triangle, Fig. 1 and Fig. 2): `panGraph 3` is a tadpole
graph. -/
theorem isTadpoleGraph_panGraph_three : IsTadpoleGraph (panGraph 3) :=
  isTadpoleGraph_panGraph le_rfl

/-- Negative benchmark witness: `cycleGraph 3` is `2`-regular and therefore not a tadpole graph. -/
theorem not_isTadpoleGraph_cycleGraph_three : ¬ IsTadpoleGraph (cycleGraph 3) := by
  intro hK
  obtain ⟨v₀, hv₀, _⟩ := hK.existsUnique_ncard_neighborSet_eq_one
  have h2 : ((cycleGraph 3).neighborSet v₀).ncard = 2 := by
    rw [SimpleGraph.ncard_neighborSet, cycleGraph_degree_three_le]
  omega

end Witnesses

end Papers.arxiv_2306_11883
