module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navaneetha Madaparambu Rajan, "A Study of
   Abstract Elementary Classes in the context of Graphs", arXiv:2311.09801,
   https://arxiv.org/abs/2311.09801. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09801.Defs

/-!
# Graph Abstract Elementary Classes (Section 2)

This module formalizes Section 2 of Navaneetha Madaparambu Rajan,
*A Study of Abstract Elementary Classes in the context of Graphs* (`arXiv:2311.09801`),
covering Propositions 2.5, 2.6, Remark 2.7, and Proposition 2.8.

For Definition 2.4's literal relation `⪯` (`CompPreservingStrong`), we prove all sound AEC axioms
(isomorphism closure, partial order, Tarski–Vaught union, smoothness, coherence, disjoint
amalgamation, and no maximal models on nonempty graphs) alongside literal refutations of LST and
JEP in Propositions 2.5–2.6, plus sharp repairs for `allGraphsInduced` and
`allGraphsCompNonMerging`.

All declarations live strictly in `namespace Papers.arxiv_2311_09801`.
-/

namespace Papers.arxiv_2311_09801

public section

open SimpleGraph Cardinal

universe u

/-! ## Private Reachability, Component, Embedding, and Chain Helpers -/

private lemma reachable_of_emb_range {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {u v : V}
    (h : (H.induce (Set.range f)).Reachable ⟨f u, ⟨u, rfl⟩⟩ ⟨f v, ⟨v, rfl⟩⟩) :
    G.Reachable u v := by
  let e : H.induce (Set.range f) →g G :=
    { toFun := fun x => x.2.choose
      map_rel' := fun {a b} hab => f.map_rel_iff.1 (by rwa [a.2.choose_spec, b.2.choose_spec]) }
  have hmap := h.map e
  have hu : e ⟨f u, ⟨u, rfl⟩⟩ = u := f.injective (Exists.choose_spec (⟨u, rfl⟩ : f u ∈ Set.range f))
  have hv : e ⟨f v, ⟨v, rfl⟩⟩ = v := f.injective (Exists.choose_spec (⟨v, rfl⟩ : f v ∈ Set.range f))
  rwa [hu, hv] at hmap

private lemma reachable_induce_range {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {u v : V} (h : G.Reachable u v) :
    (H.induce (Set.range f)).Reachable ⟨f u, ⟨u, rfl⟩⟩ ⟨f v, ⟨v, rfl⟩⟩ :=
  h.map ({ toFun := fun x => ⟨f x, ⟨x, rfl⟩⟩
           map_rel' := fun hab => f.map_rel_iff.2 hab } : G →g H.induce (Set.range f))

private lemma reachable_induce_mono {V : Type*} {G : SimpleGraph V} {S T : Set V}
    (hST : S ⊆ T) {u v : S} (h : (G.induce S).Reachable u v) :
    (G.induce T).Reachable ⟨u.1, hST u.2⟩ ⟨v.1, hST v.2⟩ :=
  h.map ({ toFun := fun x => ⟨x.1, hST x.2⟩
           map_rel' := fun hab => hab } : G.induce S →g G.induce T)

private lemma compNonMerging_of_emb {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) :
    CompNonMergingStrong H (Set.range f) ↔
      ∀ u v : V, H.Reachable (f u) (f v) → G.Reachable u v := by
  rw [compNonMergingStrong_iff]
  refine ⟨fun h u v huv => reachable_of_emb_range f (h ⟨f u, ⟨u, rfl⟩⟩ ⟨f v, ⟨v, rfl⟩⟩ huv), ?_⟩
  rintro h ⟨_, u, rfl⟩ ⟨_, v, rfl⟩ huv
  exact reachable_induce_range f (h u v huv)

private lemma reachable_eq_of_const_on_adj {V α : Type*} {G : SimpleGraph V} (φ : V → α)
    (hφ : ∀ {u v : V}, G.Adj u v → φ u = φ v) {u v : V} (h : G.Reachable u v) :
    φ u = φ v := by
  rcases h with ⟨p⟩
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hφ hadj).trans ih

private lemma reachable_bot_iff {V : Type*} {u v : V} :
    (⊥ : SimpleGraph V).Reachable u v ↔ u = v :=
  ⟨reachable_eq_of_const_on_adj id (fun hadj => False.elim hadj), fun h => h ▸ Reachable.refl u⟩

private def connectedComponentBotEquiv (V : Type*) :
    (⊥ : SimpleGraph V).ConnectedComponent ≃ V where
  toFun := ConnectedComponent.lift id (fun _ _ p _ => reachable_bot_iff.1 ⟨p⟩)
  invFun := (⊥ : SimpleGraph V).connectedComponentMk
  left_inv c := c.ind (fun _ => rfl)
  right_inv _ := rfl

private lemma mk_connectedComponent_top {V : Type u} [Nonempty V] :
    #(⊤ : SimpleGraph V).ConnectedComponent = 1 := by
  have hsub : Subsingleton (⊤ : SimpleGraph V).ConnectedComponent :=
    ⟨fun c₁ c₂ => c₁.ind (fun u => c₂.ind (fun v => ConnectedComponent.eq.2 <| by
      by_cases h : u = v
      · exact h ▸ Reachable.refl u
      · exact Adj.reachable h))⟩
  let c₀ : (⊤ : SimpleGraph V).ConnectedComponent :=
    (⊤ : SimpleGraph V).connectedComponentMk (Classical.arbitrary V)
  have heq : (⊤ : SimpleGraph V).ConnectedComponent ≃ PUnit.{u + 1} :=
    { toFun := fun _ => PUnit.unit, invFun := fun _ => c₀,
      left_inv := fun _ => hsub.allEq _ _, right_inv := fun _ => rfl }
  exact (Cardinal.mk_congr heq).trans Cardinal.mk_punit

private lemma mk_connectedComponent_bot {V : Type u} :
    #(⊥ : SimpleGraph V).ConnectedComponent = #V :=
  Cardinal.mk_congr (connectedComponentBotEquiv V)

private def sumInlEmb {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁ ↪g (G₁ ⊕g G₂) where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

private def sumInrEmb {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₂ ↪g (G₁ ⊕g G₂) where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' := Iff.rfl

private lemma sum_compNonMerging_inl {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    CompNonMergingStrong (G₁ ⊕g G₂) (Set.range (sumInlEmb G₁ G₂)) := by
  rw [compNonMerging_of_emb]
  let φ : V₁ ⊕ V₂ → Option G₁.ConnectedComponent :=
    Sum.elim (fun u => some (G₁.connectedComponentMk u)) (fun _ => none)
  have hφ : ∀ {a b}, (G₁ ⊕g G₂).Adj a b → φ a = φ b := by
    rintro (a | a) (b | b) h
    · exact congrArg some (ConnectedComponent.eq.2 (SimpleGraph.sum_adj_inl.1 h).reachable)
    · simp at h
    · simp at h
    · rfl
  intro u v huv
  exact ConnectedComponent.eq.1 (Option.some.inj (reachable_eq_of_const_on_adj φ hφ huv))

private lemma sum_compNonMerging_inr {V₁ V₂ : Type u} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    CompNonMergingStrong (G₁ ⊕g G₂) (Set.range (sumInrEmb G₁ G₂)) := by
  rw [compNonMerging_of_emb]
  let φ : V₁ ⊕ V₂ → Option G₂.ConnectedComponent :=
    Sum.elim (fun _ => none) (fun u => some (G₂.connectedComponentMk u))
  have hφ : ∀ {a b}, (G₁ ⊕g G₂).Adj a b → φ a = φ b := by
    rintro (a | a) (b | b) h
    · rfl
    · simp at h
    · simp at h
    · exact congrArg some (ConnectedComponent.eq.2 (SimpleGraph.sum_adj_inr.1 h).reachable)
  intro u v huv
  exact ConnectedComponent.eq.1 (Option.some.inj (reachable_eq_of_const_on_adj φ hφ huv))

private lemma chainUnion_walk_lift {K : GraphClass.{u}} {ι : Type u}
    [LinearOrder ι] [WellFoundedLT ι] [Nonempty ι] (C : GraphChain K ι)
    {a b : ChainUnionVert C} (p : (chainUnionGraph C).Walk a b) :
    ∃ (k : ι) (a' b' : (C.models k).V),
      chainUnionOf C k a' = a ∧ chainUnionOf C k b' = b ∧ (C.models k).graph.Reachable a' b' := by
  induction p with
  | @nil u =>
    rcases exists_chainUnionOf C u with ⟨k, a', ha⟩
    exact ⟨k, a', a', ha, ha, Reachable.refl a'⟩
  | @cons a b c hadj _ ih =>
    rcases ih with ⟨k₂, b₂, c₂, hb₂, hc₂, hreach⟩
    rcases exists_chainUnionOf C a with ⟨k₁, a₁, ha₁⟩
    let k := max k₁ k₂
    have hk₁ : k₁ ≤ k := le_max_left _ _
    have hk₂ : k₂ ≤ k := le_max_right _ _
    refine ⟨k, C.trans hk₁ a₁, C.trans hk₂ c₂, by rw [chainUnionOf_trans, ha₁],
      by rw [chainUnionOf_trans, hc₂], ?_⟩
    have hadj' : (C.models k).graph.Adj (C.trans hk₁ a₁) (C.trans hk₂ b₂) := by
      rw [← (chainUnionOf C k).map_rel_iff, chainUnionOf_trans, chainUnionOf_trans, ha₁, hb₂]
      exact hadj
    exact hadj'.reachable.trans (hreach.map (C.trans hk₂).toHom)

private lemma reachable_induce_of_mem_support {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : V} (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ S) {x : V} (hx : x ∈ p.support) :
    (G.induce S).Reachable ⟨u, hp u p.start_mem_support⟩ ⟨x, hp x hx⟩ := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx
    subst hx; exact Reachable.refl _
  | @cons a b c hadj q ih =>
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · exact Reachable.refl _
    · have hpq : ∀ z ∈ q.support, z ∈ S := fun z hz => hp z (List.mem_cons_of_mem a hz)
      have hab : (G.induce S).Adj ⟨a, hp a List.mem_cons_self⟩
          ⟨b, hpq b q.start_mem_support⟩ := hadj
      exact hab.reachable.trans (ih hpq hxq)

private lemma amalgam_compNonMerging_inl {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀}
    {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂} (e₁ : M₀ ↪g M₁) (e₂ : M₀ ↪g M₂)
    (h₂ : CompNonMergingStrong M₂ (Set.range e₂)) :
    CompNonMergingStrong (amalgamGraph e₁ e₂) (Set.range (amalgamInl e₁ e₂)) := by
  rw [compNonMerging_of_emb]
  have h₂' := (compNonMerging_of_emb e₂).1 h₂
  let φ : AmalgamVert V₁ e₂ → Option M₁.ConnectedComponent := fun z =>
    match z with
    | Sum.inl u => some (M₁.connectedComponentMk u)
    | Sum.inr y =>
      let _ := Classical.dec (∃ x : V₀, M₂.Reachable y.1 (e₂ x))
      if h : ∃ x : V₀, M₂.Reachable y.1 (e₂ x) then
        some (M₁.connectedComponentMk (e₁ h.choose)) else none
  have hφ : ∀ {a b}, (amalgamGraph e₁ e₂).Adj a b → φ a = φ b := by
    rintro (u | y) (v | y₂) hadj
    · rw [amalgamGraph_adj_inl_inl] at hadj
      exact congrArg some (ConnectedComponent.eq.2 hadj.reachable)
    · rw [amalgamGraph_adj_inl_inr] at hadj
      rcases hadj with ⟨x, rfl, hxy⟩
      dsimp only [φ]; split_ifs with h
      · exact congrArg some (ConnectedComponent.eq.2
          ((h₂' x h.choose (hxy.reachable.trans h.choose_spec)).map e₁.toHom))
      · exact absurd ⟨x, hxy.symm.reachable⟩ h
    · rw [amalgamGraph_adj_inr_inl] at hadj
      rcases hadj with ⟨x, rfl, hxy⟩
      dsimp only [φ]; split_ifs with h
      · exact congrArg some (ConnectedComponent.eq.2
          ((h₂' h.choose x (h.choose_spec.symm.trans hxy.reachable)).map e₁.toHom))
      · exact absurd ⟨x, hxy.reachable⟩ h
    · rw [amalgamGraph_adj_inr_inr] at hadj
      have hr := hadj.reachable
      dsimp only [φ]; split_ifs with h1 h2 h2
      · exact congrArg some (ConnectedComponent.eq.2
          ((h₂' h1.choose h2.choose (h1.choose_spec.symm.trans (hr.trans h2.choose_spec))).map
            e₁.toHom))
      · exact absurd ⟨h1.choose, hr.symm.trans h1.choose_spec⟩ h2
      · exact absurd ⟨h2.choose, hr.trans h2.choose_spec⟩ h1
      · rfl
  intro u v huv
  have heq := reachable_eq_of_const_on_adj φ hφ huv
  rw [amalgamInl_apply, amalgamInl_apply] at heq
  exact ConnectedComponent.eq.1 (Option.some.inj heq)

private lemma amalgam_compNonMerging_inr {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀}
    {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂} (e₁ : M₀ ↪g M₁) (e₂ : M₀ ↪g M₂)
    (h₁ : CompNonMergingStrong M₁ (Set.range e₁)) :
    CompNonMergingStrong (amalgamGraph e₁ e₂) (Set.range (amalgamInr e₁ e₂)) := by
  rw [compNonMerging_of_emb]
  have h₁' := (compNonMerging_of_emb e₁).1 h₁
  let ψ : AmalgamVert V₁ e₂ → Option M₂.ConnectedComponent := fun z =>
    match z with
    | Sum.inr y => some (M₂.connectedComponentMk y.1)
    | Sum.inl u =>
      let _ := Classical.dec (∃ x : V₀, M₁.Reachable u (e₁ x))
      if h : ∃ x : V₀, M₁.Reachable u (e₁ x) then
        some (M₂.connectedComponentMk (e₂ h.choose)) else none
  have hψ : ∀ {a b}, (amalgamGraph e₁ e₂).Adj a b → ψ a = ψ b := by
    rintro (u | y) (v | y₂) hadj
    · rw [amalgamGraph_adj_inl_inl] at hadj
      have hr := hadj.reachable
      dsimp only [ψ]; split_ifs with h1 h2 h2
      · exact congrArg some (ConnectedComponent.eq.2
          ((h₁' h1.choose h2.choose (h1.choose_spec.symm.trans (hr.trans h2.choose_spec))).map
            e₂.toHom))
      · exact absurd ⟨h1.choose, hr.symm.trans h1.choose_spec⟩ h2
      · exact absurd ⟨h2.choose, hr.trans h2.choose_spec⟩ h1
      · rfl
    · rw [amalgamGraph_adj_inl_inr] at hadj
      rcases hadj with ⟨x, rfl, hxy⟩
      dsimp only [ψ]; split_ifs with h
      · exact congrArg some (ConnectedComponent.eq.2
          (((h₁' h.choose x h.choose_spec.symm).map e₂.toHom).trans hxy.reachable))
      · exact absurd ⟨x, Reachable.refl _⟩ h
    · rw [amalgamGraph_adj_inr_inl] at hadj
      rcases hadj with ⟨x, rfl, hxy⟩
      dsimp only [ψ]; split_ifs with h
      · exact congrArg some (ConnectedComponent.eq.2
          (hxy.reachable.trans ((h₁' x h.choose h.choose_spec).map e₂.toHom)))
      · exact absurd ⟨x, Reachable.refl _⟩ h
    · rw [amalgamGraph_adj_inr_inr] at hadj
      exact congrArg some (ConnectedComponent.eq.2 hadj.reachable)
  have hψ_inr : ∀ y : V₂, ψ (amalgamInr e₁ e₂ y) = some (M₂.connectedComponentMk y) := by
    intro y
    by_cases hy : y ∈ Set.range e₂
    · rcases hy with ⟨x, rfl⟩
      rw [amalgamInr_apply_eq]
      dsimp only [ψ]; split_ifs with h
      · exact congrArg some (ConnectedComponent.eq.2
          ((h₁' h.choose x h.choose_spec.symm).map e₂.toHom))
      · exact absurd ⟨x, Reachable.refl _⟩ h
    · rw [amalgamInr_apply_notMem _ _ hy]
  intro y₁ y₂ hy
  have heq := reachable_eq_of_const_on_adj ψ hψ hy
  rw [hψ_inr, hψ_inr] at heq
  exact ConnectedComponent.eq.1 (Option.some.inj heq)

/-! ## Section 2: Characterization of Definition 2.4 (`CompPreservingStrong`) -/

/-- Definition 2.4 (`CompPreservingStrong G S`) holds if and only if the induced map on
connected components `(G.induce S).ConnectedComponent → G.ConnectedComponent` is bijective. -/
theorem compPreservingStrong_iff_bijective_connectedComponent {V : Type u}
    (G : SimpleGraph V) (S : Set V) :
    CompPreservingStrong G S ↔
      Function.Bijective (ConnectedComponent.map (induceEmb G S).toHom) := by
  rw [compPreservingStrong_iff]
  constructor
  · rintro ⟨hsurj, hinj⟩
    refine ⟨fun c₁ c₂ => c₁.ind fun y => c₂.ind fun z h => by
        simp only [ConnectedComponent.map_mk, ConnectedComponent.eq] at h ⊢
        have h' : G.Reachable y.1 z.1 := by simpa [induceEmb_apply] using h
        exact hinj y z h',
      fun c => c.ind fun x => by
        by_cases hx : x ∈ S
        · exact ⟨(G.induce S).connectedComponentMk ⟨x, hx⟩, by
            simp only [ConnectedComponent.map_mk, ConnectedComponent.eq]
            simp [induceEmb_apply]⟩
        · rcases hsurj x hx with ⟨y, hy, hxy⟩
          exact ⟨(G.induce S).connectedComponentMk ⟨y, hy⟩, by
            simp only [ConnectedComponent.map_mk, ConnectedComponent.eq]
            simpa [induceEmb_apply] using hxy.symm⟩⟩
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun x _ => ?_, fun y z hyz => ?_⟩
    · rcases hsurj (G.connectedComponentMk x) with ⟨c, hc⟩
      refine c.ind (fun y hc => ?_) hc
      simp only [ConnectedComponent.map_mk, ConnectedComponent.eq] at hc
      have hc' : G.Reachable y.1 x := by simpa [induceEmb_apply] using hc
      exact ⟨y.1, y.2, hc'.symm⟩
    · exact ConnectedComponent.eq.1 (hinj (by
        simp only [ConnectedComponent.map_mk, ConnectedComponent.eq]
        simpa [induceEmb_apply] using hyz))

/-- Any embedding `e : G ↪g H` with `CompPreservingStrong H (Set.range e)` induces an
equivalence `G.ConnectedComponent ≃ H.ConnectedComponent`. -/
noncomputable def compPreserving_connectedComponentEquiv {V W : Type u}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) (h : CompPreservingStrong H (Set.range e)) :
    G.ConnectedComponent ≃ H.ConnectedComponent := by
  rw [compPreservingStrong_iff] at h
  refine Equiv.ofBijective (ConnectedComponent.map e.toHom) ⟨?_, ?_⟩
  · intro c₁ c₂
    refine c₁.ind fun u => c₂.ind fun v heq => ?_
    simp only [ConnectedComponent.map_mk, ConnectedComponent.eq] at heq ⊢
    exact (compNonMerging_of_emb e).1 (compNonMergingStrong_iff.2 h.2) u v heq
  · intro c
    refine c.ind (fun x => ?_)
    by_cases hx : x ∈ Set.range e
    · rcases hx with ⟨u, rfl⟩; exact ⟨G.connectedComponentMk u, rfl⟩
    · rcases h.1 x hx with ⟨_, ⟨u, rfl⟩, hxu⟩
      exact ⟨G.connectedComponentMk u, by
        simp only [ConnectedComponent.map_mk, ConnectedComponent.eq]; exact hxu.symm⟩

/-- A strong embedding in `allGraphsCompPreserving` induces an equivalence of connected
components. -/
noncomputable def strongEmb_connectedComponentEquiv {V W : Type u}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : StrongEmb allGraphsCompPreserving G H) :
    G.ConnectedComponent ≃ H.ConnectedComponent :=
  compPreserving_connectedComponentEquiv e.toEmbedding
    (allGraphsCompPreserving_strong.1 e.strong_range)

/-- A strong embedding in `allGraphsCompPreserving` preserves `#ConnectedComponent`. -/
theorem strongEmb_mk_connectedComponent_eq {V W : Type u}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : StrongEmb allGraphsCompPreserving G H) :
    #G.ConnectedComponent = #H.ConnectedComponent :=
  Cardinal.mk_congr (strongEmb_connectedComponentEquiv e)

/-- A strong embedding in `nonemptyGraphsCompPreserving` preserves `#ConnectedComponent`. -/
theorem strongEmb_nonempty_mk_connectedComponent_eq {V W : Type u}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : StrongEmb nonemptyGraphsCompPreserving G H) :
    #G.ConnectedComponent = #H.ConnectedComponent :=
  Cardinal.mk_congr (compPreserving_connectedComponentEquiv e.toEmbedding
    (nonemptyGraphsCompPreserving_strong.1 e.strong_range).2.2)

/-! ## Section 2, Proposition 2.5: Sound Axioms, Refutation of LST, and Sharp Repairs -/

/-- Axiom (1) of Definition 2.1 holds for `allGraphsCompPreserving`. -/
theorem isoClosed_allGraphsCompPreserving : IsoClosed allGraphsCompPreserving.{u} := by
  rw [isoClosed_iff]
  refine ⟨fun _ _ => allGraphsCompPreserving_mem.2 trivial, ?_⟩
  intro V W G H S e h
  rcases compPreservingStrong_iff.1 (allGraphsCompPreserving_strong.1 h) with ⟨hsurj, hinj⟩
  rw [allGraphsCompPreserving_strong, compPreservingStrong_iff]
  refine ⟨fun x hx => ?_, fun ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩ hreach => ?_⟩
  · have hpre : e.symm x ∉ S := fun hm => hx ⟨e.symm x, hm, e.apply_symm_apply x⟩
    rcases hsurj (e.symm x) hpre with ⟨y, hy, hreach⟩
    exact ⟨e y, ⟨y, hy, rfl⟩, by simpa [e.apply_symm_apply] using hreach.map e.toHom⟩
  · have hG : G.Reachable u v := by simpa [e.symm_apply_apply] using hreach.map e.symm.toHom
    exact (hinj ⟨u, hu⟩ ⟨v, hv⟩ hG).map
      ({ toFun := fun a => ⟨e a.1, ⟨a.1, a.2, rfl⟩⟩
         map_rel' := fun hab => e.map_rel_iff.2 hab } : G.induce S →g H.induce (e '' S))

/-- Axiom (2) of Definition 2.1 holds for `allGraphsCompPreserving`. -/
theorem isStrongPartialOrder_allGraphsCompPreserving :
    IsStrongPartialOrder allGraphsCompPreserving.{u} := by
  rw [isStrongPartialOrder_iff]
  refine ⟨fun _ => ⟨allGraphsCompPreserving_mem.2 trivial, allGraphsCompPreserving_mem.2 trivial⟩,
    fun {V G} _ => allGraphsCompPreserving_strong.2 (compPreservingStrong_iff.2
      ⟨fun x hx => absurd (Set.mem_univ x) hx,
       fun _ _ h => h.map
         ({ toFun := fun x => ⟨x, Set.mem_univ x⟩
            map_rel' := id } : G →g G.induce Set.univ)⟩), ?_⟩
  intro V G S T hST hSTs hTs
  rcases compPreservingStrong_iff.1 (allGraphsCompPreserving_strong.1 hSTs) with ⟨hST₁, hST₂⟩
  rcases compPreservingStrong_iff.1 (allGraphsCompPreserving_strong.1 hTs) with ⟨hT₁, hT₂⟩
  rw [allGraphsCompPreserving_strong, compPreservingStrong_iff]
  refine ⟨fun x hx => ?_, fun y z hyz => ?_⟩
  · by_cases hxT : x ∈ T
    · rcases hST₁ ⟨x, hxT⟩ hx with ⟨y, hyS, hxy⟩
      exact ⟨y.1, hyS, by simpa [induceEmb_apply] using hxy.map (induceEmb G T).toHom⟩
    · rcases hT₁ x hxT with ⟨t, htT, hxt⟩
      by_cases htS : t ∈ S
      · exact ⟨t, htS, hxt⟩
      · rcases hST₁ ⟨t, htT⟩ htS with ⟨y, hyS, hty⟩
        have hty' : G.Reachable t y.1 := by
          simpa [induceEmb_apply] using hty.map (induceEmb G T).toHom
        exact ⟨y.1, hyS, hxt.trans hty'⟩
  · have hT := hT₂ ⟨y.1, hST y.2⟩ ⟨z.1, hST z.2⟩ hyz
    exact (hST₂ ⟨⟨y.1, hST y.2⟩, y.2⟩ ⟨⟨z.1, hST z.2⟩, z.2⟩ hT).map
      ({ toFun := fun a => ⟨a.1.1, a.2⟩
         map_rel' := id } : (G.induce T).induce {x : T | (x : V) ∈ S} →g G.induce S)

/-- Axiom (3)(a) (Tarski–Vaught union) holds for `allGraphsCompPreserving`. -/
theorem tarskiVaughtUnion_allGraphsCompPreserving :
    TarskiVaughtUnion allGraphsCompPreserving.{u} := by
  rw [tarskiVaughtUnion_iff]
  intro ι _ _ _ C
  refine ⟨allGraphsCompPreserving_mem.2 trivial,
    allGraphsCompPreserving_strong.2 (compPreservingStrong_iff.2 ⟨?_, ?_⟩)⟩
  · intro z hz
    rcases exists_chainUnionOf C z with ⟨j, x, rfl⟩
    let i₀ := chainMinIdx ι
    have hij : i₀ ≤ j := chainMinIdx_le j
    by_cases hx : x ∈ Set.range (C.trans hij)
    · rcases hx with ⟨y, rfl⟩
      rw [chainUnionOf_trans] at hz
      exact absurd ⟨y, rfl⟩ hz
    · rcases (compPreservingStrong_iff.1 (allGraphsCompPreserving_strong.1
          (C.trans_strong hij))).1 x hx with ⟨_, ⟨y, rfl⟩, hxy⟩
      exact ⟨chainUnionOf C i₀ y, ⟨y, rfl⟩,
        by simpa [chainUnionOf_trans] using hxy.map (chainUnionOf C j).toHom⟩
  · rw [← compNonMergingStrong_iff, compNonMerging_of_emb]
    intro y₀ z₀ ⟨p⟩
    rcases chainUnion_walk_lift C p with ⟨k, a', b', ha', hb', hk⟩
    have hik : chainMinIdx ι ≤ k := chainMinIdx_le k
    have ha : a' = C.trans hik y₀ := (chainUnionOf C k).injective (by rw [ha', chainUnionOf_trans])
    have hb : b' = C.trans hik z₀ := (chainUnionOf C k).injective (by rw [hb', chainUnionOf_trans])
    subst ha; subst hb
    have hcm := compNonMergingStrong_iff.2
      (compPreservingStrong_iff.1 (allGraphsCompPreserving_strong.1 (C.trans_strong hik))).2
    exact (compNonMerging_of_emb (C.trans hik)).1 hcm y₀ z₀ hk

/-- Axiom (3)(b) (Smoothness) holds for `allGraphsCompPreserving`. -/
theorem smoothness_allGraphsCompPreserving : Smoothness allGraphsCompPreserving.{u} := by
  rw [smoothness_iff]
  intro ι _ _ _ C W N g hcompat _ hg
  rw [range_chainUnionLift, allGraphsCompPreserving_strong, compPreservingStrong_iff]
  refine ⟨fun x hx => ?_, fun y z hyz => ?_⟩
  · let i₀ := chainMinIdx ι
    rcases (compPreservingStrong_iff.1 (allGraphsCompPreserving_strong.1 (hg i₀))).1 x
      (fun h => hx (Set.mem_iUnion.2 ⟨i₀, h⟩)) with ⟨y, hy, hxy⟩
    exact ⟨y, Set.mem_iUnion.2 ⟨i₀, hy⟩, hxy⟩
  · rcases Set.mem_iUnion.1 y.2 with ⟨i₁, y₁, hy₁⟩
    rcases Set.mem_iUnion.1 z.2 with ⟨i₂, z₂, hz₂⟩
    let k := max i₁ i₂
    have hyk : y.1 ∈ Set.range (g k) := ⟨C.trans (le_max_left _ _) y₁, by rw [hcompat, hy₁]⟩
    have hzk : z.1 ∈ Set.range (g k) := ⟨C.trans (le_max_right _ _) z₂, by rw [hcompat, hz₂]⟩
    have hk := (compPreservingStrong_iff.1 (allGraphsCompPreserving_strong.1 (hg k))).2
      ⟨y.1, hyk⟩ ⟨z.1, hzk⟩ hyz
    exact reachable_induce_mono (Set.subset_iUnion (fun i => Set.range (g i)) k) hk

/-- Axiom (4) (Coherence) holds for `allGraphsCompPreserving`. -/
theorem coherence_allGraphsCompPreserving : Coherence allGraphsCompPreserving.{u} := by
  rw [coherence_iff]
  intro V G S T hST hS hT
  rcases compPreservingStrong_iff.1 (allGraphsCompPreserving_strong.1 hS) with ⟨hS₁, hS₂⟩
  rcases compPreservingStrong_iff.1 (allGraphsCompPreserving_strong.1 hT) with ⟨_, hT₂⟩
  rw [allGraphsCompPreserving_strong, compPreservingStrong_iff]
  refine ⟨fun x hx => ?_, fun y z hyz => ?_⟩
  · rcases hS₁ x.1 hx with ⟨y, hyS, hxy⟩
    exact ⟨⟨y, hST hyS⟩, hyS, hT₂ x ⟨y, hST hyS⟩ hxy⟩
  · have hG : G.Reachable y.1.1 z.1.1 := by
      simpa [induceEmb_apply] using hyz.map (induceEmb G T).toHom
    exact (hS₂ ⟨y.1.1, y.2⟩ ⟨z.1.1, z.2⟩ hG).map
      ({ toFun := fun a => ⟨⟨a.1, hST a.2⟩, a.2⟩
         map_rel' := id } : G.induce S →g (G.induce T).induce {x : T | (x : V) ∈ S})

/-- Refutation of Proposition 2.5 (`main.tex:357–364`) on nonempty graphs: `CompPreservingStrong`
has no LST number, because any strong substructure of an edgeless graph must be `Set.univ`. -/
theorem not_hasLST_nonemptyGraphsCompPreserving :
    ¬ HasLST nonemptyGraphsCompPreserving.{u} := by
  rw [hasLST_iff]
  rintro ⟨lam, hlam⟩
  rw [isLSTBound_iff] at hlam
  let κ : Cardinal.{u} := Order.succ (lam + 1)
  let V : Type u := κ.out
  have hmkV : #V = κ := Cardinal.mk_out κ
  have hpos : (0 : Cardinal.{u}) < #V :=
    hmkV ▸ lt_of_le_of_lt zero_le (Order.lt_succ (lam + 1))
  have hne : Nonempty V := Cardinal.mk_ne_zero_iff.1 (ne_of_gt hpos)
  let v₀ : V := Classical.arbitrary V
  rcases hlam (⊥ : SimpleGraph V) (nonemptyGraphsCompPreserving_mem.2 hne) {v₀} with
    ⟨S, _, hS, hcard⟩
  have hcomp := compPreservingStrong_iff.1 (nonemptyGraphsCompPreserving_strong.1 hS).2.2
  have hSuniv : S = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true]
    by_contra hx
    rcases hcomp.1 x hx with ⟨y, hy, hxy⟩
    exact hx (reachable_bot_iff.1 hxy ▸ hy)
  rw [hSuniv, Cardinal.mk_univ, hmkV, Cardinal.mk_singleton] at hcard
  exact not_le_of_gt (Order.lt_succ (lam + 1)) hcard

/-- Refutation of Proposition 2.5 on `nonemptyGraphsCompPreserving`: it is not an AEC. -/
theorem not_isAEC_nonemptyGraphsCompPreserving :
    ¬ IsAEC nonemptyGraphsCompPreserving.{u} :=
  fun h => not_hasLST_nonemptyGraphsCompPreserving h.hasLST

/-- Refutation of Proposition 2.5 (`main.tex:357–364`) on `allGraphsCompPreserving`: `(K^G, ⪯)`
has no Löwenheim–Skolem–Tarski number. -/
theorem not_hasLST_allGraphsCompPreserving : ¬ HasLST allGraphsCompPreserving.{u} := by
  rw [hasLST_iff]
  rintro ⟨lam, hlam⟩
  rw [isLSTBound_iff] at hlam
  apply not_hasLST_nonemptyGraphsCompPreserving
  rw [hasLST_iff]
  refine ⟨lam, isLSTBound_iff.2 (fun {V} N hne A => ?_)⟩
  have hne' : Nonempty V := nonemptyGraphsCompPreserving_mem.1 hne
  rcases hlam N (allGraphsCompPreserving_mem.2 trivial) A with ⟨S, hAS, hcomp, hcard⟩
  have hcomp' := allGraphsCompPreserving_strong.1 hcomp
  have hSne : Nonempty S := by
    let v₀ : V := Classical.arbitrary V
    by_cases hv : v₀ ∈ S
    · exact ⟨⟨v₀, hv⟩⟩
    · rcases (compPreservingStrong_iff.1 hcomp').1 v₀ hv with ⟨y, hy, _⟩
      exact ⟨⟨y, hy⟩⟩
  exact ⟨S, hAS, nonemptyGraphsCompPreserving_strong.2 ⟨hSne, hne', hcomp'⟩, hcard⟩

/-- Refutation of Proposition 2.5 (`main.tex:357–364`): `(K^G, ⪯)` is not an AEC. -/
theorem not_isAEC_allGraphsCompPreserving : ¬ IsAEC allGraphsCompPreserving.{u} :=
  fun h => not_hasLST_allGraphsCompPreserving h.hasLST

/-- Non-vacuity witness for `nonemptyGraphsCompPreserving`: `K₂ ⪯ K₃` is a proper strong
embedding between nontrivial graphs in the class. -/
theorem nonemptyGraphsCompPreserving_nonvacuous :
    ∃ (V₁ V₂ : Type u) (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
      (e : StrongEmb nonemptyGraphsCompPreserving G₁ G₂),
      Set.range e.toEmbedding ≠ Set.univ := by
  let e : (⊤ : SimpleGraph (ULift.{u} (Fin 2))) ↪g (⊤ : SimpleGraph (ULift.{u} (Fin 3))) :=
    { toFun := fun x => ⟨⟨x.down.1, Nat.lt_trans x.down.2 (by decide)⟩⟩
      inj' := fun ⟨_⟩ ⟨_⟩ h => congrArg ULift.up (Fin.ext (Fin.mk.inj (ULift.up.inj h)))
      map_rel_iff' := fun {a b} =>
        ⟨fun h hab => h (by subst hab; rfl),
         fun h heq => h (by
           cases a with | up a => cases b with | up b =>
           exact congrArg ULift.up (Fin.ext (Fin.mk.inj (ULift.up.inj heq))))⟩ }
  have hcomp : CompPreservingStrong (⊤ : SimpleGraph (ULift.{u} (Fin 3))) (Set.range e) :=
    compPreservingStrong_iff.2
      ⟨fun x hx => ⟨e ⟨0⟩, ⟨⟨0⟩, rfl⟩, Adj.reachable (fun h => hx ⟨⟨0⟩, h.symm⟩)⟩,
       fun y z _ => if h : y = z then h ▸ Reachable.refl y
         else Adj.reachable (fun heq => h (Subtype.ext heq))⟩
  refine ⟨ULift.{u} (Fin 2), ULift.{u} (Fin 3), ⊤, ⊤,
    ⟨e, nonemptyGraphsCompPreserving_mem.2 ⟨⟨0⟩⟩, nonemptyGraphsCompPreserving_mem.2 ⟨⟨0⟩⟩,
      nonemptyGraphsCompPreserving_strong.2 ⟨⟨⟨e ⟨0⟩, ⟨⟨0⟩, rfl⟩⟩⟩, ⟨⟨0⟩⟩, hcomp⟩⟩, ?_⟩
  intro huniv
  rcases (huniv.symm ▸ Set.mem_univ (⟨2⟩ : ULift.{u} (Fin 3)) : _ ∈ Set.range e) with ⟨⟨i⟩, hi⟩
  have hlt := i.2
  have heq : i.1 = 2 := congrArg (fun x : ULift (Fin 3) => x.down.1) hi
  omega

/-- Sharp repair (1) of Proposition 2.5: `allGraphsInduced` has LST bound `0`. -/
theorem isLSTBound_allGraphsInduced_zero : IsLSTBound allGraphsInduced.{u} 0 :=
  isLSTBound_iff.2 fun _ _ A => ⟨A, Set.Subset.rfl, allGraphsInduced_strong.2 trivial, by simp⟩

/-- Sharp repair (1) of Proposition 2.5: `allGraphsInduced` has LST bound `ℵ₀`. -/
theorem isLSTBound_allGraphsInduced_aleph0 : IsLSTBound allGraphsInduced.{u} ℵ₀ :=
  isLSTBound_iff.2 fun _ _ A =>
    ⟨A, Set.Subset.rfl, allGraphsInduced_strong.2 trivial, le_add_left le_rfl⟩

/-- Sharp repair (1) of Proposition 2.5: `(K^G, ⊆)` is an AEC. -/
theorem isAEC_allGraphsInduced : IsAEC allGraphsInduced.{u} where
  isoClosed := isoClosed_iff.2 ⟨fun _ _ => allGraphsInduced_mem.2 trivial,
    fun _ _ => allGraphsInduced_strong.2 trivial⟩
  isPartialOrder := isStrongPartialOrder_iff.2
    ⟨fun _ => ⟨allGraphsInduced_mem.2 trivial, allGraphsInduced_mem.2 trivial⟩,
     fun _ => allGraphsInduced_strong.2 trivial, fun _ _ _ => allGraphsInduced_strong.2 trivial⟩
  tarskiVaughtUnion := tarskiVaughtUnion_iff.2 fun _ =>
    ⟨allGraphsInduced_mem.2 trivial, allGraphsInduced_strong.2 trivial⟩
  smoothness := by
    rw [smoothness_iff]
    intro _ _ _ _ _ _ _ _ _ _ _
    exact allGraphsInduced_strong.2 trivial
  coherence := coherence_iff.2 fun _ _ _ => allGraphsInduced_strong.2 trivial
  hasLST := hasLST_iff.2 ⟨ℵ₀, isLSTBound_allGraphsInduced_aleph0⟩

/-- Sharp repair (2) of Proposition 2.5: `allGraphsCompNonMerging` has LST bound `ℵ₀`. -/
theorem isLSTBound_allGraphsCompNonMerging_aleph0 :
    IsLSTBound allGraphsCompNonMerging.{u} ℵ₀ := by
  rw [isLSTBound_iff]
  intro V N _ A
  let walkVerts : A × A → Set V := fun p =>
    let _ := Classical.dec (N.Reachable p.1.1 p.2.1)
    if h : N.Reachable p.1.1 p.2.1 then {v : V | v ∈ h.some.support} else ∅
  let S : Set V := A ∪ ⋃ p : A × A, walkVerts p
  have hAS : A ⊆ S := Set.subset_union_left
  have htoA : ∀ v : S, ∃ a : A, (N.induce S).Reachable v ⟨a.1, hAS a.2⟩ := by
    rintro ⟨v, hvA | hvU⟩
    · exact ⟨⟨v, hvA⟩, Reachable.refl _⟩
    · rcases Set.mem_iUnion.1 hvU with ⟨p, hvp⟩
      dsimp only [walkVerts] at hvp; split_ifs at hvp with h
      · have hsupp : ∀ z ∈ h.some.support, z ∈ S := fun z hz =>
          Set.subset_union_right (Set.mem_iUnion.2
            ⟨p, by dsimp only [walkVerts]; split_ifs; exact hz⟩)
        exact ⟨p.1, (reachable_induce_of_mem_support h.some hsupp hvp).symm⟩
      · exact False.elim hvp
  refine ⟨S, hAS, allGraphsCompNonMerging_strong.2
    (compNonMergingStrong_iff.2 fun y z hyz => ?_), ?_⟩
  · rcases htoA y with ⟨a₁, ha₁⟩
    rcases htoA z with ⟨a₂, ha₂⟩
    have ha₁' : N.Reachable a₁.1 y.1 := by
      simpa [induceEmb_apply] using ha₁.symm.map (induceEmb N S).toHom
    have ha₂' : N.Reachable z.1 a₂.1 := by
      simpa [induceEmb_apply] using ha₂.map (induceEmb N S).toHom
    have ha₁₂ : N.Reachable a₁.1 a₂.1 := ha₁'.trans (hyz.trans ha₂')
    have hsupp : ∀ v ∈ ha₁₂.some.support, v ∈ S := fun v hv =>
      Set.subset_union_right (Set.mem_iUnion.2 ⟨(a₁, a₂), by
        dsimp only [walkVerts]; split_ifs; exact hv⟩)
    exact ha₁.trans ((reachable_induce_of_mem_support ha₁₂.some hsupp
      ha₁₂.some.end_mem_support).trans ha₂.symm)
  · let κ : Cardinal.{u} := ℵ₀ + #A
    have hle_a0 : ℵ₀ ≤ κ := le_add_right le_rfl
    have hle_A : #A ≤ κ := le_add_left le_rfl
    have hwalk_le : ∀ p : A × A, #(walkVerts p) ≤ ℵ₀ := fun p => by
      dsimp only [walkVerts]; split_ifs with h
      · exact le_of_lt (Cardinal.lt_aleph0_iff_set_finite.2 h.some.support.finite_toSet)
      · simp
    have hunion : #(⋃ p : A × A, walkVerts p) ≤ #(A × A) * ℵ₀ :=
      (Cardinal.mk_iUnion_le_sum_mk).trans <|
        (Cardinal.sum_le_sum _ _ hwalk_le).trans (by simp [Cardinal.sum_const])
    calc #S ≤ #A + #(⋃ p : A × A, walkVerts p) := Cardinal.mk_union_le _ _
      _ ≤ #A + #(A × A) * ℵ₀ := by gcongr
      _ = #A + (#A * #A) * ℵ₀ := by rw [Cardinal.mk_prod, Cardinal.lift_id]
      _ ≤ κ + (κ * κ) * κ := by gcongr
      _ = κ := by rw [Cardinal.mul_eq_self hle_a0, Cardinal.mul_eq_self hle_a0,
          Cardinal.add_eq_self hle_a0]

/-- Sharp repair (2) of Proposition 2.5: `(K^G, CompNonMergingStrong)` is an AEC with
`LST ≤ ℵ₀`. -/
theorem isAEC_allGraphsCompNonMerging : IsAEC allGraphsCompNonMerging.{u} where
  isoClosed := isoClosed_iff.2 ⟨fun _ _ => allGraphsCompNonMerging_mem.2 trivial,
    fun {V W G H S} e h => allGraphsCompNonMerging_strong.2 (compNonMergingStrong_iff.2
      fun ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩ hreach =>
        have hG : G.Reachable u v := by simpa [e.symm_apply_apply] using hreach.map e.symm.toHom
        (compNonMergingStrong_iff.1 (allGraphsCompNonMerging_strong.1 h) ⟨u, hu⟩ ⟨v, hv⟩ hG).map
          ({ toFun := fun a => ⟨e a.1, ⟨a.1, a.2, rfl⟩⟩
             map_rel' := fun hab => e.map_rel_iff.2 hab } : G.induce S →g H.induce (e '' S)))⟩
  isPartialOrder := isStrongPartialOrder_iff.2
    ⟨fun _ => ⟨allGraphsCompNonMerging_mem.2 trivial, allGraphsCompNonMerging_mem.2 trivial⟩,
     fun {V G} _ => allGraphsCompNonMerging_strong.2 (compNonMergingStrong_iff.2 fun _ _ h =>
       h.map ({ toFun := fun x => ⟨x, Set.mem_univ x⟩
                map_rel' := id } : G →g G.induce Set.univ)),
     fun {V G S T} hST hSTs hTs => allGraphsCompNonMerging_strong.2 (compNonMergingStrong_iff.2
       fun y z hyz =>
         have hT := compNonMergingStrong_iff.1 (allGraphsCompNonMerging_strong.1 hTs)
           ⟨y.1, hST y.2⟩ ⟨z.1, hST z.2⟩ hyz
         (compNonMergingStrong_iff.1 (allGraphsCompNonMerging_strong.1 hSTs)
           ⟨⟨y.1, hST y.2⟩, y.2⟩ ⟨⟨z.1, hST z.2⟩, z.2⟩ hT).map
           ({ toFun := fun a => ⟨a.1.1, a.2⟩
              map_rel' := id } : (G.induce T).induce {x : T | (x : V) ∈ S} →g G.induce S))⟩
  tarskiVaughtUnion := tarskiVaughtUnion_iff.2 fun C => by
    refine ⟨allGraphsCompNonMerging_mem.2 trivial, allGraphsCompNonMerging_strong.2 ?_⟩
    rw [compNonMerging_of_emb]
    intro y₀ z₀ ⟨p⟩
    rcases chainUnion_walk_lift C p with ⟨k, a', b', ha', hb', hk⟩
    have hik := chainMinIdx_le k
    have ha : a' = C.trans hik y₀ := (chainUnionOf C k).injective (by rw [ha', chainUnionOf_trans])
    have hb : b' = C.trans hik z₀ := (chainUnionOf C k).injective (by rw [hb', chainUnionOf_trans])
    subst ha; subst hb
    exact (compNonMerging_of_emb (C.trans hik)).1
      (allGraphsCompNonMerging_strong.1 (C.trans_strong hik)) y₀ z₀ hk
  smoothness := by
    rw [smoothness_iff]
    intro ι _ _ _ C W N g hcompat _ hg
    rw [range_chainUnionLift, allGraphsCompNonMerging_strong, compNonMergingStrong_iff]
    intro y z hyz
    rcases Set.mem_iUnion.1 y.2 with ⟨i₁, y₁, hy₁⟩
    rcases Set.mem_iUnion.1 z.2 with ⟨i₂, z₂, hz₂⟩
    let k := max i₁ i₂
    have hyk : y.1 ∈ Set.range (g k) := ⟨C.trans (le_max_left _ _) y₁, by rw [hcompat, hy₁]⟩
    have hzk : z.1 ∈ Set.range (g k) := ⟨C.trans (le_max_right _ _) z₂, by rw [hcompat, hz₂]⟩
    exact reachable_induce_mono (Set.subset_iUnion (fun i => Set.range (g i)) k)
      (compNonMergingStrong_iff.1 (allGraphsCompNonMerging_strong.1 (hg k))
        ⟨y.1, hyk⟩ ⟨z.1, hzk⟩ hyz)
  coherence := coherence_iff.2 fun {V G S T} hST hS _ =>
    allGraphsCompNonMerging_strong.2 (compNonMergingStrong_iff.2 fun y z hyz =>
      have hG : G.Reachable y.1.1 z.1.1 := by
        simpa [induceEmb_apply] using hyz.map (induceEmb G T).toHom
      (compNonMergingStrong_iff.1 (allGraphsCompNonMerging_strong.1 hS)
        ⟨y.1.1, y.2⟩ ⟨z.1.1, z.2⟩ hG).map
        ({ toFun := fun a => ⟨⟨a.1, hST a.2⟩, a.2⟩
           map_rel' := id } : G.induce S →g (G.induce T).induce {x : T | (x : V) ∈ S}))
  hasLST := hasLST_iff.2 ⟨ℵ₀, isLSTBound_allGraphsCompNonMerging_aleph0⟩

/-! ## Section 2, Proposition 2.6: AP, NMM, Refutation of JEP, and Sharp Repairs -/

/-- Sound part of Proposition 2.6 (`main.tex:366–370`): `allGraphsCompPreserving` satisfies
disjoint amalgamation via `amalgamGraph`. -/
theorem hasDisjointAP_allGraphsCompPreserving :
    HasDisjointAP allGraphsCompPreserving.{u} := by
  rw [hasDisjointAP_iff]
  intro V₀ V₁ V₂ M₀ M₁ M₂ e₁ e₂
  let M₃ := amalgamGraph e₁.toEmbedding e₂.toEmbedding
  let f₁ := amalgamInl e₁.toEmbedding e₂.toEmbedding
  let f₂ := amalgamInr e₁.toEmbedding e₂.toEmbedding
  have he₁ := compPreservingStrong_iff.1 (allGraphsCompPreserving_strong.1 e₁.strong_range)
  have he₂ := compPreservingStrong_iff.1 (allGraphsCompPreserving_strong.1 e₂.strong_range)
  have hf₁_surj : ∀ z, z ∉ Set.range f₁ → ∃ w ∈ Set.range f₁, M₃.Reachable z w := by
    rintro (u | y) hz
    · exact absurd ⟨u, amalgamInl_apply _ _ u⟩ hz
    · rcases he₂.1 y.1 y.2 with ⟨_, ⟨x, rfl⟩, hreach⟩
      refine ⟨f₁ (e₁.toEmbedding x), ⟨e₁.toEmbedding x, rfl⟩, ?_⟩
      have h : M₃.Reachable (amalgamInr e₁.toEmbedding e₂.toEmbedding y.1)
          (amalgamInr e₁.toEmbedding e₂.toEmbedding (e₂.toEmbedding x)) := hreach.map f₂.toHom
      rw [← amalgam_comm e₁.toEmbedding e₂.toEmbedding x, amalgamInr_apply_notMem _ _ y.2] at h
      exact h
  have hf₂_surj : ∀ z, z ∉ Set.range f₂ → ∃ w ∈ Set.range f₂, M₃.Reachable z w := by
    rintro (u | y) hz
    · have hu : u ∉ Set.range e₁.toEmbedding := by
        rintro ⟨x, rfl⟩
        exact hz ⟨e₂.toEmbedding x, by
          rw [← amalgam_comm e₁.toEmbedding e₂.toEmbedding x, amalgamInl_apply]⟩
      rcases he₁.1 u hu with ⟨_, ⟨x, rfl⟩, hreach⟩
      refine ⟨f₂ (e₂.toEmbedding x), ⟨e₂.toEmbedding x, rfl⟩, ?_⟩
      have h : M₃.Reachable (amalgamInl e₁.toEmbedding e₂.toEmbedding u)
          (amalgamInl e₁.toEmbedding e₂.toEmbedding (e₁.toEmbedding x)) := hreach.map f₁.toHom
      rwa [amalgam_comm e₁.toEmbedding e₂.toEmbedding x, amalgamInl_apply] at h
    · exact absurd ⟨y.1, amalgamInr_apply_notMem _ _ y.2⟩ hz
  refine ⟨AmalgamVert V₁ e₂.toEmbedding, M₃,
    ⟨f₁, allGraphsCompPreserving_mem.2 trivial, allGraphsCompPreserving_mem.2 trivial,
      allGraphsCompPreserving_strong.2 (compPreservingStrong_iff.2 ⟨hf₁_surj,
        compNonMergingStrong_iff.1 (amalgam_compNonMerging_inl _ _
          (compNonMergingStrong_iff.2 he₂.2))⟩)⟩,
    ⟨f₂, allGraphsCompPreserving_mem.2 trivial, allGraphsCompPreserving_mem.2 trivial,
      allGraphsCompPreserving_strong.2 (compPreservingStrong_iff.2 ⟨hf₂_surj,
        compNonMergingStrong_iff.1 (amalgam_compNonMerging_inr _ _
          (compNonMergingStrong_iff.2 he₁.2))⟩)⟩,
    amalgam_comm _ _, amalgam_disjoint _ _⟩

/-- Sound part of Proposition 2.6: `allGraphsCompPreserving` satisfies AP. -/
theorem hasAP_allGraphsCompPreserving : HasAP allGraphsCompPreserving.{u} :=
  hasAP_iff.2 fun e₁ e₂ =>
    let ⟨V₃, M₃, f₁, f₂, hcomm, _⟩ :=
      hasDisjointAP_iff.1 hasDisjointAP_allGraphsCompPreserving e₁ e₂
    ⟨V₃, M₃, f₁, f₂, hcomm⟩

/-- Sound part of Proposition 2.6 on nonempty graphs: `nonemptyGraphsCompPreserving` satisfies
disjoint amalgamation. -/
theorem hasDisjointAP_nonemptyGraphsCompPreserving :
    HasDisjointAP nonemptyGraphsCompPreserving.{u} := by
  rw [hasDisjointAP_iff]
  intro V₀ V₁ V₂ M₀ M₁ M₂ e₁ e₂
  have hv₁ : Nonempty V₁ := nonemptyGraphsCompPreserving_mem.1 e₁.mem_cod
  have hv₂ : Nonempty V₂ := nonemptyGraphsCompPreserving_mem.1 e₂.mem_cod
  let e₁' : StrongEmb allGraphsCompPreserving M₀ M₁ :=
    ⟨e₁.toEmbedding, allGraphsCompPreserving_mem.2 trivial, allGraphsCompPreserving_mem.2 trivial,
      allGraphsCompPreserving_strong.2 (nonemptyGraphsCompPreserving_strong.1 e₁.strong_range).2.2⟩
  let e₂' : StrongEmb allGraphsCompPreserving M₀ M₂ :=
    ⟨e₂.toEmbedding, allGraphsCompPreserving_mem.2 trivial, allGraphsCompPreserving_mem.2 trivial,
      allGraphsCompPreserving_strong.2 (nonemptyGraphsCompPreserving_strong.1 e₂.strong_range).2.2⟩
  rcases hasDisjointAP_iff.1 hasDisjointAP_allGraphsCompPreserving e₁' e₂' with
    ⟨V₃, M₃, f₁, f₂, hcomm, hdisj⟩
  have hne₃ : Nonempty V₃ := ⟨f₁.toEmbedding (Classical.arbitrary V₁)⟩
  have hr₁ : Nonempty (Set.range f₁.toEmbedding) :=
    ⟨⟨f₁.toEmbedding (Classical.arbitrary V₁), ⟨Classical.arbitrary V₁, rfl⟩⟩⟩
  have hr₂ : Nonempty (Set.range f₂.toEmbedding) :=
    ⟨⟨f₂.toEmbedding (Classical.arbitrary V₂), ⟨Classical.arbitrary V₂, rfl⟩⟩⟩
  exact ⟨V₃, M₃,
    ⟨f₁.toEmbedding, e₁.mem_cod, nonemptyGraphsCompPreserving_mem.2 hne₃,
      nonemptyGraphsCompPreserving_strong.2
        ⟨hr₁, hne₃, allGraphsCompPreserving_strong.1 f₁.strong_range⟩⟩,
    ⟨f₂.toEmbedding, e₂.mem_cod, nonemptyGraphsCompPreserving_mem.2 hne₃,
      nonemptyGraphsCompPreserving_strong.2
        ⟨hr₂, hne₃, allGraphsCompPreserving_strong.1 f₂.strong_range⟩⟩,
    hcomm, hdisj⟩

/-- Sound part of Proposition 2.6 on nonempty graphs: `nonemptyGraphsCompPreserving` satisfies
AP. -/
theorem hasAP_nonemptyGraphsCompPreserving : HasAP nonemptyGraphsCompPreserving.{u} :=
  hasAP_iff.2 fun e₁ e₂ =>
    let ⟨V₃, M₃, f₁, f₂, hcomm, _⟩ :=
      hasDisjointAP_iff.1 hasDisjointAP_nonemptyGraphsCompPreserving e₁ e₂
    ⟨V₃, M₃, f₁, f₂, hcomm⟩

/-- Sound part of Proposition 2.6: `nonemptyGraphsCompPreserving` has no maximal models. -/
theorem hasNoMaximalModels_nonemptyGraphsCompPreserving :
    HasNoMaximalModels nonemptyGraphsCompPreserving.{u} := by
  rw [hasNoMaximalModels_iff]
  intro V M hne
  have hne' : Nonempty V := nonemptyGraphsCompPreserving_mem.1 hne
  let v₀ : V := Classical.arbitrary V
  let N : SimpleGraph (Option V) :=
    { Adj := fun a b => match a, b with
        | some u, some v => M.Adj u v
        | none, some u => u = v₀
        | some u, none => u = v₀
        | none, none => False
      symm := ⟨fun a b h => by
        cases a <;> cases b <;> first | exact False.elim h | exact h | exact M.symm.symm _ _ h⟩
      loopless := ⟨fun a h => by
        cases a with
        | none => exact h
        | some u => exact M.loopless.irrefl u h⟩ }
  let f : M ↪g N :=
    { toFun := Option.some, inj' := Option.some_injective V, map_rel_iff' := Iff.rfl }
  have hcomp : CompPreservingStrong N (Set.range f) := compPreservingStrong_iff.2
    ⟨fun x hx => match x with
       | some u => absurd ⟨u, rfl⟩ hx
       | none => ⟨some v₀, ⟨v₀, rfl⟩, Adj.reachable (rfl : v₀ = v₀)⟩,
     compNonMergingStrong_iff.1 ((compNonMerging_of_emb f).2 fun u v huv => by
       let ρ : Option V → M.ConnectedComponent :=
         Option.elim' (M.connectedComponentMk v₀) M.connectedComponentMk
       have hρ : ∀ {a b}, N.Adj a b → ρ a = ρ b := by
         rintro (_ | a) (_ | b) h
         · exact False.elim h
         · subst h; rfl
         · subst h; rfl
         · have hm : M.Adj a b := h
           exact ConnectedComponent.eq.2 hm.reachable
       exact ConnectedComponent.eq.1 (reachable_eq_of_const_on_adj ρ hρ huv))⟩
  refine ⟨Option V, N, ⟨f, hne, nonemptyGraphsCompPreserving_mem.2 ⟨none⟩,
    nonemptyGraphsCompPreserving_strong.2 ⟨⟨⟨some v₀, ⟨v₀, rfl⟩⟩⟩, ⟨none⟩, hcomp⟩⟩, ?_⟩
  intro huniv
  rcases (huniv.symm ▸ Set.mem_univ none : none ∈ Set.range f) with ⟨_, hu⟩
  cases hu

/-- Refutation of Proposition 2.6 (`main.tex:366–370`): `nonemptyGraphsCompPreserving` fails
JEP because strong embeddings preserve `#ConnectedComponent`. -/
theorem not_hasJEP_nonemptyGraphsCompPreserving :
    ¬ HasJEP nonemptyGraphsCompPreserving.{u} := by
  rw [hasJEP_iff]; intro hjep
  rcases hjep (M₁ := (⊤ : SimpleGraph PUnit.{u + 1})) (M₂ := (⊥ : SimpleGraph (ULift.{u} Bool)))
      (nonemptyGraphsCompPreserving_mem.2 ⟨PUnit.unit⟩)
      (nonemptyGraphsCompPreserving_mem.2 ⟨⟨true⟩⟩) with ⟨_, _, ⟨e₁⟩, ⟨e₂⟩⟩
  have h1 : #(⊤ : SimpleGraph PUnit.{u + 1}).ConnectedComponent = 1 := mk_connectedComponent_top
  have h2 : #(⊥ : SimpleGraph (ULift.{u} Bool)).ConnectedComponent = 2 := by
    rw [mk_connectedComponent_bot, Cardinal.mk_uLift, Cardinal.mk_bool, Cardinal.lift_ofNat]
  exact Cardinal.one_lt_two.ne (by
    rw [← h1, strongEmb_nonempty_mk_connectedComponent_eq e₁,
      ← strongEmb_nonempty_mk_connectedComponent_eq e₂, h2])

/-- Refutation of Proposition 2.6 (`main.tex:366–370`): `allGraphsCompPreserving` fails JEP. -/
theorem not_hasJEP_allGraphsCompPreserving : ¬ HasJEP allGraphsCompPreserving.{u} := by
  rw [hasJEP_iff]; intro hjep
  rcases hjep (M₁ := (⊤ : SimpleGraph PUnit.{u + 1})) (M₂ := (⊥ : SimpleGraph (ULift.{u} Bool)))
      (allGraphsCompPreserving_mem.2 trivial)
      (allGraphsCompPreserving_mem.2 trivial) with ⟨_, _, ⟨e₁⟩, ⟨e₂⟩⟩
  have h1 : #(⊤ : SimpleGraph PUnit.{u + 1}).ConnectedComponent = 1 := mk_connectedComponent_top
  have h2 : #(⊥ : SimpleGraph (ULift.{u} Bool)).ConnectedComponent = 2 := by
    rw [mk_connectedComponent_bot, Cardinal.mk_uLift, Cardinal.mk_bool, Cardinal.lift_ofNat]
  exact Cardinal.one_lt_two.ne (by
    rw [← h1, strongEmb_mk_connectedComponent_eq e₁,
      ← strongEmb_mk_connectedComponent_eq e₂, h2])

/-- Refutation of Proposition 2.6 on fixed-cardinality slices `K_λ`: JEP fails on `K_λ` for
every cardinal `λ ≥ 2`. -/
theorem not_hasJEPAt_allGraphsCompPreserving {lam : Cardinal.{u}} (h : 2 ≤ lam) :
    ¬ HasJEPAt allGraphsCompPreserving.{u} lam := by
  rw [hasJEPAt_iff]; intro hjep
  let V : Type u := lam.out
  have hmk : #V = lam := Cardinal.mk_out lam
  have _ : Nonempty V := Cardinal.mk_ne_zero_iff.1 (ne_of_gt (hmk ▸ lt_of_lt_of_le two_pos h))
  rcases hjep (M₁ := (⊤ : SimpleGraph V)) (M₂ := (⊥ : SimpleGraph V))
      (allGraphsCompPreserving_mem.2 trivial) (allGraphsCompPreserving_mem.2 trivial)
      hmk hmk with ⟨_, _, _, ⟨e₁⟩, ⟨e₂⟩⟩
  have heq : (1 : Cardinal.{u}) = lam := by
    rw [← mk_connectedComponent_top (V := V), strongEmb_mk_connectedComponent_eq e₁,
      ← strongEmb_mk_connectedComponent_eq e₂, mk_connectedComponent_bot, hmk]
  exact not_lt_of_ge (heq ▸ h) Cardinal.one_lt_two

/-- Refutation of Proposition 2.6 on nonempty fixed-cardinality slices `K_λ`: JEP fails on `K_λ`
for every cardinal `λ ≥ 2`. -/
theorem not_hasJEPAt_nonemptyGraphsCompPreserving {lam : Cardinal.{u}} (h : 2 ≤ lam) :
    ¬ HasJEPAt nonemptyGraphsCompPreserving.{u} lam := by
  rw [hasJEPAt_iff]; intro hjep
  let V : Type u := lam.out
  have hmk : #V = lam := Cardinal.mk_out lam
  have hne : Nonempty V := Cardinal.mk_ne_zero_iff.1 (ne_of_gt (hmk ▸ lt_of_lt_of_le two_pos h))
  rcases hjep (M₁ := (⊤ : SimpleGraph V)) (M₂ := (⊥ : SimpleGraph V))
      (nonemptyGraphsCompPreserving_mem.2 hne) (nonemptyGraphsCompPreserving_mem.2 hne)
      hmk hmk with ⟨_, _, _, ⟨e₁⟩, ⟨e₂⟩⟩
  have heq : (1 : Cardinal.{u}) = lam := by
    rw [← mk_connectedComponent_top (V := V), strongEmb_nonempty_mk_connectedComponent_eq e₁,
      ← strongEmb_nonempty_mk_connectedComponent_eq e₂, mk_connectedComponent_bot, hmk]
  exact not_lt_of_ge (heq ▸ h) Cardinal.one_lt_two

/-- Sharp repair of Proposition 2.6: `allGraphsCompNonMerging` satisfies disjoint AP. -/
theorem hasDisjointAP_allGraphsCompNonMerging :
    HasDisjointAP allGraphsCompNonMerging.{u} :=
  hasDisjointAP_iff.2 fun e₁ e₂ =>
    ⟨AmalgamVert _ e₂.toEmbedding, amalgamGraph e₁.toEmbedding e₂.toEmbedding,
     ⟨amalgamInl _ _, allGraphsCompNonMerging_mem.2 trivial, allGraphsCompNonMerging_mem.2 trivial,
       allGraphsCompNonMerging_strong.2 (amalgam_compNonMerging_inl _ _
         (allGraphsCompNonMerging_strong.1 e₂.strong_range))⟩,
     ⟨amalgamInr _ _, allGraphsCompNonMerging_mem.2 trivial, allGraphsCompNonMerging_mem.2 trivial,
       allGraphsCompNonMerging_strong.2 (amalgam_compNonMerging_inr _ _
         (allGraphsCompNonMerging_strong.1 e₁.strong_range))⟩,
     amalgam_comm _ _, amalgam_disjoint _ _⟩

/-- Sharp repair of Proposition 2.6: `allGraphsCompNonMerging` satisfies JEP via `G₁ ⊕g G₂`. -/
theorem hasJEP_allGraphsCompNonMerging : HasJEP allGraphsCompNonMerging.{u} :=
  hasJEP_iff.2 fun {V₁ V₂ M₁ M₂} _ _ =>
    ⟨V₁ ⊕ V₂, M₁ ⊕g M₂,
     ⟨⟨sumInlEmb M₁ M₂, allGraphsCompNonMerging_mem.2 trivial,
       allGraphsCompNonMerging_mem.2 trivial,
       allGraphsCompNonMerging_strong.2 (sum_compNonMerging_inl M₁ M₂)⟩⟩,
     ⟨⟨sumInrEmb M₁ M₂, allGraphsCompNonMerging_mem.2 trivial,
       allGraphsCompNonMerging_mem.2 trivial,
       allGraphsCompNonMerging_strong.2 (sum_compNonMerging_inr M₁ M₂)⟩⟩⟩

/-- Sharp repair of Proposition 2.6: `allGraphsCompNonMerging` has no maximal models. -/
theorem hasNoMaximalModels_allGraphsCompNonMerging :
    HasNoMaximalModels allGraphsCompNonMerging.{u} :=
  hasNoMaximalModels_iff.2 fun {V M} _ =>
    ⟨V ⊕ PUnit.{u + 1}, M ⊕g (⊥ : SimpleGraph PUnit.{u + 1}),
     ⟨sumInlEmb M _, allGraphsCompNonMerging_mem.2 trivial, allGraphsCompNonMerging_mem.2 trivial,
       allGraphsCompNonMerging_strong.2 (sum_compNonMerging_inl M _)⟩,
     fun h => by
       rcases (h.symm ▸ Set.mem_univ (Sum.inr PUnit.unit) : _ ∈ Set.range _) with ⟨_, hu⟩
       cases hu⟩

/-- Sharp repair of Proposition 2.6: `allGraphsInduced` satisfies disjoint AP. -/
theorem hasDisjointAP_allGraphsInduced : HasDisjointAP allGraphsInduced.{u} :=
  hasDisjointAP_iff.2 fun e₁ e₂ =>
    ⟨AmalgamVert _ e₂.toEmbedding, amalgamGraph e₁.toEmbedding e₂.toEmbedding,
     ⟨amalgamInl _ _, allGraphsInduced_mem.2 trivial, allGraphsInduced_mem.2 trivial,
       allGraphsInduced_strong.2 trivial⟩,
     ⟨amalgamInr _ _, allGraphsInduced_mem.2 trivial, allGraphsInduced_mem.2 trivial,
       allGraphsInduced_strong.2 trivial⟩,
     amalgam_comm _ _, amalgam_disjoint _ _⟩

/-- Sharp repair of Proposition 2.6: `allGraphsInduced` satisfies JEP. -/
theorem hasJEP_allGraphsInduced : HasJEP allGraphsInduced.{u} :=
  hasJEP_iff.2 fun {V₁ V₂ M₁ M₂} _ _ =>
    ⟨V₁ ⊕ V₂, M₁ ⊕g M₂,
     ⟨⟨sumInlEmb M₁ M₂, allGraphsInduced_mem.2 trivial, allGraphsInduced_mem.2 trivial,
       allGraphsInduced_strong.2 trivial⟩⟩,
     ⟨⟨sumInrEmb M₁ M₂, allGraphsInduced_mem.2 trivial, allGraphsInduced_mem.2 trivial,
       allGraphsInduced_strong.2 trivial⟩⟩⟩

/-- Sharp repair of Proposition 2.6: `allGraphsInduced` has no maximal models. -/
theorem hasNoMaximalModels_allGraphsInduced : HasNoMaximalModels allGraphsInduced.{u} :=
  hasNoMaximalModels_iff.2 fun {V M} _ =>
    ⟨V ⊕ PUnit.{u + 1}, M ⊕g (⊥ : SimpleGraph PUnit.{u + 1}),
     ⟨sumInlEmb M _, allGraphsInduced_mem.2 trivial, allGraphsInduced_mem.2 trivial,
       allGraphsInduced_strong.2 trivial⟩,
     fun h => by
       rcases (h.symm ▸ Set.mem_univ (Sum.inr PUnit.unit) : _ ∈ Set.range _) with ⟨_, hu⟩
       cases hu⟩

/-! ## Section 2, Remark 2.7 and Proposition 2.8 -/

/-- Remark 2.7 (`main.tex:374–376`): the class of nonempty complete graphs with the restriction
of Definition 2.4's relation `⪯`. -/
def completeGraphsCompPreserving : GraphClass.{u} where
  mem {V} G := Nonempty V ∧ G = ⊤
  strong {V} G S := Nonempty S ∧ Nonempty V ∧ G = ⊤ ∧ CompPreservingStrong G S

@[simp]
lemma completeGraphsCompPreserving_mem {V : Type u} {G : SimpleGraph V} :
    completeGraphsCompPreserving.mem G ↔ Nonempty V ∧ G = ⊤ := by rfl

@[simp]
lemma completeGraphsCompPreserving_strong {V : Type u} {G : SimpleGraph V} {S : Set V} :
    completeGraphsCompPreserving.strong G S ↔
      Nonempty S ∧ Nonempty V ∧ G = ⊤ ∧ CompPreservingStrong G S := by rfl

private lemma compPreservingStrong_top {V : Type u} {S : Set V} (hS : Nonempty S) :
    CompPreservingStrong (⊤ : SimpleGraph V) S := by
  rcases hS with ⟨⟨y, hy⟩⟩
  exact compPreservingStrong_iff.2
    ⟨fun x hx => ⟨y, hy, Adj.reachable (fun h => hx (h ▸ hy))⟩,
     fun a b _ => by
       by_cases h : a = b
       · exact h ▸ Reachable.refl a
       · exact Adj.reachable (fun heq => h (Subtype.ext heq))⟩

private lemma compPreservingStrong_of_eq_top {V : Type u} {G : SimpleGraph V} {S : Set V}
    (hG : G = ⊤) (hS : Nonempty S) : CompPreservingStrong G S := by
  subst hG
  exact compPreservingStrong_top hS

private lemma induce_top_eq_top {V : Type u} (S : Set V) :
    (⊤ : SimpleGraph V).induce S = ⊤ := by
  ext a b; exact Subtype.coe_ne_coe

/-- Remark 2.7: `completeGraphsCompPreserving` has LST bound `1`. -/
theorem isLSTBound_completeGraphsCompPreserving_one :
    IsLSTBound completeGraphsCompPreserving.{u} 1 := by
  rw [isLSTBound_iff]
  rintro V _ ⟨hne, rfl⟩ A
  by_cases hA : A.Nonempty
  · rcases hA with ⟨a, ha⟩
    exact ⟨A, Set.Subset.rfl, ⟨⟨⟨a, ha⟩⟩, hne, rfl, compPreservingStrong_top ⟨⟨a, ha⟩⟩⟩,
      le_add_left le_rfl⟩
  · let v₀ : V := Classical.arbitrary V
    refine ⟨{v₀}, by rw [Set.not_nonempty_iff_eq_empty.1 hA]; exact Set.empty_subset _,
      ⟨⟨⟨v₀, Set.mem_singleton v₀⟩⟩, hne, rfl,
        compPreservingStrong_top ⟨⟨v₀, Set.mem_singleton v₀⟩⟩⟩,
      by rw [Cardinal.mk_singleton]; exact le_add_right le_rfl⟩

/-- Remark 2.7: `completeGraphsCompPreserving` has LST bound `ℵ₀`. -/
theorem isLSTBound_completeGraphsCompPreserving_aleph0 :
    IsLSTBound completeGraphsCompPreserving.{u} ℵ₀ :=
  isLSTBound_iff.2 fun N hN A =>
    let ⟨S, hAS, hS, hc⟩ := isLSTBound_iff.1 isLSTBound_completeGraphsCompPreserving_one N hN A
    ⟨S, hAS, hS, hc.trans (by gcongr; exact le_of_lt Cardinal.one_lt_aleph0)⟩

/-- Remark 2.7 (`main.tex:374–376`): the class of nonempty complete graphs with `⪯` is an
AEC (with `LST ≤ 1 ≤ ℵ₀`). -/
theorem isAEC_completeGraphsCompPreserving : IsAEC completeGraphsCompPreserving.{u} where
  isoClosed := isoClosed_iff.2
    ⟨by rintro V W _ H ⟨⟨v⟩, rfl⟩ ⟨e⟩
        refine ⟨⟨e v⟩, ?_⟩
        ext x y; change H.Adj x y ↔ x ≠ y
        rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, e.map_rel_iff]
        exact e.injective.ne_iff.symm,
     by rintro V W _ H S e ⟨⟨⟨s, hs⟩⟩, ⟨v⟩, rfl, hcomp⟩
        have hH : H = ⊤ := by
          ext x y; change H.Adj x y ↔ x ≠ y
          rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, e.map_rel_iff]
          exact e.injective.ne_iff.symm
        exact ⟨⟨⟨e s, ⟨s, hs, rfl⟩⟩⟩, ⟨e v⟩, hH, allGraphsCompPreserving_strong.1
          ((isoClosed_iff.1 isoClosed_allGraphsCompPreserving).2 e
            (allGraphsCompPreserving_strong.2 hcomp))⟩⟩
  isPartialOrder := isStrongPartialOrder_iff.2
    ⟨by rintro V _ S ⟨hS, hV, rfl, _⟩; exact ⟨⟨hS, induce_top_eq_top S⟩, ⟨hV, rfl⟩⟩,
     by rintro V _ ⟨⟨v⟩, rfl⟩
        exact ⟨⟨⟨v, Set.mem_univ v⟩⟩, ⟨v⟩, rfl, allGraphsCompPreserving_strong.1
          ((isStrongPartialOrder_iff.1 isStrongPartialOrder_allGraphsCompPreserving).2.1
            (allGraphsCompPreserving_mem.2 trivial))⟩,
     by rintro V _ S T hST ⟨⟨⟨s, hs⟩⟩, _, _, hSTc⟩ ⟨_, hV, rfl, hTc⟩
        exact ⟨⟨⟨s.1, hs⟩⟩, hV, rfl, allGraphsCompPreserving_strong.1
          ((isStrongPartialOrder_iff.1 isStrongPartialOrder_allGraphsCompPreserving).2.2 hST
            (allGraphsCompPreserving_strong.2 hSTc) (allGraphsCompPreserving_strong.2 hTc))⟩⟩
  tarskiVaughtUnion := by
    rw [tarskiVaughtUnion_iff]
    intro ι _ _ _ C
    let i₀ := chainMinIdx ι
    rcases completeGraphsCompPreserving_mem.1 (C.mem_models i₀) with ⟨⟨v₀⟩, _⟩
    have htop : chainUnionGraph C = ⊤ := by
      ext a b; change (chainUnionGraph C).Adj a b ↔ a ≠ b
      refine ⟨fun h => h.ne, fun hne => ?_⟩
      rcases exists_chainUnionOf C a with ⟨i, x, rfl⟩
      rcases exists_chainUnionOf C b with ⟨j, y, rfl⟩
      let k := max i j
      rw [← chainUnionOf_trans C (le_max_left i j) x,
          ← chainUnionOf_trans C (le_max_right i j) y,
          (chainUnionOf C k).map_rel_iff]
      let u : (C.models k).V := C.trans (le_max_left i j) x
      let v : (C.models k).V := C.trans (le_max_right i j) y
      have htop_k : (C.models k).graph = ⊤ :=
        (completeGraphsCompPreserving_mem.1 (C.mem_models k)).2
      change (C.models k).graph.Adj u v
      rw [htop_k]
      intro hxy
      exact hne (by
        rw [← chainUnionOf_trans C (le_max_left i j) x,
            ← chainUnionOf_trans C (le_max_right i j) y]
        exact congrArg (chainUnionOf C k) hxy)
    have hne : Nonempty (ChainUnionVert C) := ⟨chainUnionOf C i₀ v₀⟩
    have hSne : Nonempty (Set.range (chainUnionOf C i₀)) := ⟨⟨chainUnionOf C i₀ v₀, ⟨v₀, rfl⟩⟩⟩
    exact ⟨⟨hne, htop⟩, ⟨hSne, hne, htop, compPreservingStrong_of_eq_top htop hSne⟩⟩
  smoothness := by
    rw [smoothness_iff]
    intro ι _ _ _ C W N g hcompat hN _
    rcases completeGraphsCompPreserving_mem.1 hN with ⟨hV, htop⟩
    let i₀ := chainMinIdx ι
    rcases completeGraphsCompPreserving_mem.1 (C.mem_models i₀) with ⟨⟨v₀⟩, _⟩
    have hSne : Nonempty (Set.range (chainUnionLift C g hcompat)) :=
      ⟨⟨chainUnionLift C g hcompat (chainUnionOf C i₀ v₀), ⟨chainUnionOf C i₀ v₀, rfl⟩⟩⟩
    exact ⟨hSne, hV, htop, compPreservingStrong_of_eq_top htop hSne⟩
  coherence := coherence_iff.2 fun hST hS hT => by
    rcases hS with ⟨⟨⟨s, hs⟩⟩, _, rfl, hSc⟩
    rcases hT with ⟨hTne, _, _, hTc⟩
    exact ⟨⟨⟨⟨s, hST hs⟩, hs⟩⟩, hTne, induce_top_eq_top _, allGraphsCompPreserving_strong.1
      (coherence_iff.1 coherence_allGraphsCompPreserving hST
        (allGraphsCompPreserving_strong.2 hSc) (allGraphsCompPreserving_strong.2 hTc))⟩
  hasLST := hasLST_iff.2 ⟨ℵ₀, isLSTBound_completeGraphsCompPreserving_aleph0⟩

/-- Proposition 2.8 (`main.tex:379–384`): the class of all graphs `K^G` is a universal class. -/
theorem isUniversalClass_allGraphs :
    IsUniversalClass (fun {_ : Type u} (_ : SimpleGraph _) => True) :=
  isUniversalClass_iff.2 ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ => trivial⟩

end

end Papers.arxiv_2311_09801
