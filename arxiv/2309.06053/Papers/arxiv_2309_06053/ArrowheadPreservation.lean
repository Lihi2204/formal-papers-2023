module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Richard Guo, Qingyuan Zhao, "Confounder
   selection via iterative graph expansion", arXiv:2309.06053, https://arxiv.org/abs/2309.06053,
   DOI: https://doi.org/10.1214/25-aos2577. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.LatentProjection
public import Papers.arxiv_2309_06053.Defs
public import Papers.arxiv_2309_06053.Preservation

/-!
# Walk Transport and Endpoint-Arrowhead Preservation under Marginalization

This module provides graph-homomorphism walk transport lemmas and formalizes the positive half of
`Remark 3` in Section 4 (`arXiv:2309.06053`, *Confounder selection via iterative graph expansion*
by F. Richard Guo and Qingyuan Zhao): marginalizing an ADMG `G` onto `V'` preserves the existence
of an ancestrally unblocked path starting with a tail at `A` and ending with an arrowhead into `B`
in the weakened form of an ancestrally unblocked path ending with an arrowhead into `B` (allowing
the initial mark at `A` to turn into an arrowhead).

## Main declarations

- Graph-homomorphism walk transport and latent-projection isomorphism transport:
  `mapStepHom`, `mapWalkHom`, `mapWalkHom_props`, `castWalk_exists`,
  `transport_latentProjection_adj`.
- Positive half of `Remark 3`: `remark3_tailHead_to_anyHead`.
-/

public section

namespace Papers.arxiv_2309_06053

open Statistics Statistics.DirectedMixedGraph Relation Set

/-! ### Walk transport along adjacency-preserving vertex maps and equivalences -/

section WalkTransport

/-- Transport a single `DirectedMixedGraph.Step` along a vertex map preserving directed and
bidirected adjacencies. -/
def mapStepHom {W₁ W₂ : Type*} {H₁ : DirectedMixedGraph W₁}
    {H₂ : DirectedMixedGraph W₂} (f : W₁ → W₂)
    (hd : ∀ a b, H₁.directed.Adj a b → H₂.directed.Adj (f a) (f b))
    (hb : ∀ a b, H₁.bidirected.Adj a b → H₂.bidirected.Adj (f a) (f b))
    {x y : W₁} : H₁.Step x y → H₂.Step (f x) (f y)
  | .fwd h => .fwd (hd x y h)
  | .bwd h => .bwd (hd y x h)
  | .bidir h => .bidir (hb x y h)

@[simp] theorem mapStepHom_hasInitHead {W₁ W₂ : Type*} {H₁ : DirectedMixedGraph W₁}
    {H₂ : DirectedMixedGraph W₂} (f : W₁ → W₂)
    (hd : ∀ a b, H₁.directed.Adj a b → H₂.directed.Adj (f a) (f b))
    (hb : ∀ a b, H₁.bidirected.Adj a b → H₂.bidirected.Adj (f a) (f b))
    {x y : W₁} (s : H₁.Step x y) :
    (mapStepHom f hd hb s).hasInitHead = s.hasInitHead := by
  cases s <;> simp [mapStepHom]

@[simp] theorem mapStepHom_hasTermHead {W₁ W₂ : Type*} {H₁ : DirectedMixedGraph W₁}
    {H₂ : DirectedMixedGraph W₂} (f : W₁ → W₂)
    (hd : ∀ a b, H₁.directed.Adj a b → H₂.directed.Adj (f a) (f b))
    (hb : ∀ a b, H₁.bidirected.Adj a b → H₂.bidirected.Adj (f a) (f b))
    {x y : W₁} (s : H₁.Step x y) :
    (mapStepHom f hd hb s).hasTermHead = s.hasTermHead := by
  cases s <;> simp [mapStepHom]

theorem mapStepHom_isFwd {W₁ W₂ : Type*} {H₁ : DirectedMixedGraph W₁}
    {H₂ : DirectedMixedGraph W₂} (f : W₁ → W₂)
    (hd : ∀ a b, H₁.directed.Adj a b → H₂.directed.Adj (f a) (f b))
    (hb : ∀ a b, H₁.bidirected.Adj a b → H₂.bidirected.Adj (f a) (f b))
    {x y : W₁} {s : H₁.Step x y} (hs : s.IsFwd) :
    (mapStepHom f hd hb s).IsFwd := by
  rw [← Step.hasInitHead_eq_false_iff, mapStepHom_hasInitHead, Step.hasInitHead_eq_false_iff]
  exact hs

/-- Transport a `DirectedMixedGraph.Walk` along a vertex map preserving directed and bidirected
adjacencies. -/
def mapWalkHom {W₁ W₂ : Type*} {H₁ : DirectedMixedGraph W₁}
    {H₂ : DirectedMixedGraph W₂} (f : W₁ → W₂)
    (hd : ∀ a b, H₁.directed.Adj a b → H₂.directed.Adj (f a) (f b))
    (hb : ∀ a b, H₁.bidirected.Adj a b → H₂.bidirected.Adj (f a) (f b)) :
    ∀ {x y : W₁}, H₁.Walk x y → H₂.Walk (f x) (f y)
  | _, _, .nil => .nil
  | _, _, .cons s q => .cons (mapStepHom f hd hb s) (mapWalkHom f hd hb q)

/-- Length, support, interior support, endpoint arrowheads, colliders, non-colliders, and
directedness are preserved by `mapWalkHom`. -/
theorem mapWalkHom_props {W₁ W₂ : Type*} {H₁ : DirectedMixedGraph W₁}
    {H₂ : DirectedMixedGraph W₂} (f : W₁ → W₂)
    (hd : ∀ a b, H₁.directed.Adj a b → H₂.directed.Adj (f a) (f b))
    (hb : ∀ a b, H₁.bidirected.Adj a b → H₂.bidirected.Adj (f a) (f b))
    {x y : W₁} (w : H₁.Walk x y) :
    (mapWalkHom f hd hb w).length = w.length ∧
      (mapWalkHom f hd hb w).support = w.support.map f ∧
      (mapWalkHom f hd hb w).interiorSupport = w.interiorSupport.map f ∧
      (mapWalkHom f hd hb w).hasInitHead = w.hasInitHead ∧
      (mapWalkHom f hd hb w).hasTermHead = w.hasTermHead ∧
      (mapWalkHom f hd hb w).colliders = w.colliders.map f ∧
      (mapWalkHom f hd hb w).nonColliders = w.nonColliders.map f ∧
      (w.IsDirected → (mapWalkHom f hd hb w).IsDirected) := by
  induction w with
  | nil => simp [mapWalkHom]
  | cons s₁ q ih =>
    obtain ⟨hl, hsupp, hint, _, ht, hcol, hnc, hdir⟩ := ih
    refine ⟨by simp [mapWalkHom, hl], by simp [mapWalkHom, hsupp], ?_, by simp [mapWalkHom], ?_,
      ?_, ?_, ?_⟩
    · cases q with
      | nil => simp [mapWalkHom]
      | cons s₂ r =>
        simp only [mapWalkHom, Walk.interiorSupport_cons_cons, List.map_cons] at hint ⊢
        exact congrArg (List.cons _) hint
    · cases q with
      | nil => simp [mapWalkHom]
      | cons s₂ r =>
        simp only [mapWalkHom, Walk.hasTermHead_cons_cons] at ht ⊢
        exact ht
    · cases q with
      | nil => simp [mapWalkHom]
      | cons s₂ r =>
        simp only [mapWalkHom] at hcol ⊢
        rw [Walk.colliders_cons_cons, Walk.colliders_cons_cons, mapStepHom_hasTermHead,
          mapStepHom_hasInitHead, hcol]
        cases s₁.hasTermHead && s₂.hasInitHead <;> simp
    · cases q with
      | nil => simp [mapWalkHom]
      | cons s₂ r =>
        simp only [mapWalkHom] at hnc ⊢
        rw [Walk.nonColliders_cons_cons, Walk.nonColliders_cons_cons, mapStepHom_hasTermHead,
          mapStepHom_hasInitHead, hnc]
        cases s₁.hasTermHead && s₂.hasInitHead <;> simp
    · intro hd_w
      obtain ⟨hs₁, hq⟩ := Walk.isDirected_cons.mp hd_w
      exact Walk.isDirected_cons.mpr ⟨mapStepHom_isFwd f hd hb hs₁, hdir hq⟩

/-- Rewriting endpoints of a walk `w : H.Walk a b` along equalities `a = a'` and `b = b'`
yields a walk with identical structural invariants. -/
theorem castWalk_exists {W : Type*} {H : DirectedMixedGraph W} {a a' b b' : W}
    (ha : a = a') (hb : b = b') (w : H.Walk a b) :
    ∃ w' : H.Walk a' b',
      w'.length = w.length ∧ w'.support = w.support ∧
      w'.interiorSupport = w.interiorSupport ∧ w'.hasInitHead = w.hasInitHead ∧
      w'.hasTermHead = w.hasTermHead ∧ w'.colliders = w.colliders ∧
      w'.nonColliders = w.nonColliders ∧ (w.IsDirected → w'.IsDirected) := by
  subst ha; subst hb
  exact ⟨w, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩

private lemma ofInduce_extra_props {W : Type*} {H : DirectedMixedGraph W} {S : Set W}
    {u v : S} (q : (H.induce S).Walk u v) :
    q.ofInduce.hasInitHead = q.hasInitHead ∧
      q.ofInduce.hasTermHead = q.hasTermHead ∧
      (q.ofInduce.IsDirected ↔ q.IsDirected) := by
  induction q with
  | nil => simp
  | cons s₁ r ih =>
    obtain ⟨_, ht, hdir⟩ := ih
    refine ⟨by simp, ?_, ?_⟩
    · cases r with
      | nil => simp
      | cons s₂ r₂ =>
        rw [Walk.ofInduce_cons, Walk.ofInduce_cons, Walk.hasTermHead_cons_cons,
          Walk.hasTermHead_cons_cons, ← Walk.ofInduce_cons, ht]
    · rw [Walk.ofInduce_cons, Walk.isDirected_cons, Walk.isDirected_cons, hdir,
        ← Step.hasInitHead_eq_false_iff, ← Step.hasInitHead_eq_false_iff,
        Step.hasInitHead_ofInduce]

/-- A graph equivalence `e : W₁ ≃ W₂` induces an adjacency isomorphism between the latent
projections `H₁.latentProjection S` and `H₂.latentProjection (e '' S)`. -/
theorem transport_latentProjection_adj {W₁ W₂ : Type*} {H₁ : DirectedMixedGraph W₁}
    {H₂ : DirectedMixedGraph W₂} (e : W₁ ≃ W₂)
    (hdir : ∀ a b, H₁.directed.Adj a b ↔ H₂.directed.Adj (e a) (e b))
    (hbi : ∀ a b, H₁.bidirected.Adj a b ↔ H₂.bidirected.Adj (e a) (e b))
    (S : Set W₁) (a b : S) :
    ((H₁.latentProjection S).directed.Adj a b ↔
        (H₂.latentProjection (e '' S)).directed.Adj ⟨e a.1, a.1, a.2, rfl⟩
          ⟨e b.1, b.1, b.2, rfl⟩) ∧
      ((H₁.latentProjection S).bidirected.Adj a b ↔
        (H₂.latentProjection (e '' S)).bidirected.Adj ⟨e a.1, a.1, a.2, rfl⟩
          ⟨e b.1, b.1, b.2, rfl⟩) := by
  have fd₁ : ∀ x y, H₁.directed.Adj x y → H₂.directed.Adj (e x) (e y) :=
    fun x y h ↦ (hdir x y).mp h
  have fb₁ : ∀ x y, H₁.bidirected.Adj x y → H₂.bidirected.Adj (e x) (e y) :=
    fun x y h ↦ (hbi x y).mp h
  have fd₂ : ∀ x y, H₂.directed.Adj x y → H₁.directed.Adj (e.symm x) (e.symm y) := by
    intro x y h; rw [hdir]; simpa using h
  have fb₂ : ∀ x y, H₂.bidirected.Adj x y → H₁.bidirected.Adj (e.symm x) (e.symm y) := by
    intro x y h; rw [hbi]; simpa using h
  simp only [latentProjection_directed_adj, latentProjection_bidirected_adj]
  refine ⟨⟨fun ⟨p, hl, hp, hd, hint⟩ ↦ ?_, fun ⟨q, hl, hq, hd, hint⟩ ↦ ?_⟩,
    ⟨fun ⟨p, hl, hp, hcf, hi, ht, hint⟩ ↦ ?_, fun ⟨q, hl, hq, hcf, hi, ht, hint⟩ ↦ ?_⟩⟩
  · let q := mapWalkHom e fd₁ fb₁ p
    obtain ⟨hql, hqs, hqi, _, _, _, _, hqd⟩ := mapWalkHom_props e fd₁ fb₁ p
    refine ⟨q, hql.symm ▸ hl, Walk.isPath_iff.mpr (hqs ▸ (Walk.isPath_iff.mp hp).map e.injective),
      hqd hd, ?_⟩
    rintro _ hz ⟨x, hxS, rfl⟩
    rw [hqi, List.mem_map] at hz
    obtain ⟨x', hx', hxeq⟩ := hz
    exact hint x' hx' (e.injective hxeq ▸ hxS)
  · let p₀ := mapWalkHom e.symm fd₂ fb₂ q
    obtain ⟨hpl, hps, hpi, _, _, _, _, hpd⟩ := mapWalkHom_props e.symm fd₂ fb₂ q
    obtain ⟨p, hpl', hps', hpi', _, _, _, _, hpd'⟩ :=
      castWalk_exists (e.symm_apply_apply a.1) (e.symm_apply_apply b.1) p₀
    refine ⟨p, hpl'.symm ▸ hpl.symm ▸ hl, ?_, hpd' (hpd hd), fun x hx hxS ↦ ?_⟩
    · rw [Walk.isPath_iff, hps', hps]
      exact (Walk.isPath_iff.mp hq).map e.symm.injective
    · rw [hpi', hpi, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hint y hy ⟨e.symm y, hxS, e.apply_symm_apply y⟩
  · let q := mapWalkHom e fd₁ fb₁ p
    obtain ⟨hql, hqs, hqi, hqinit, hqterm, hqcol, _, _⟩ := mapWalkHom_props e fd₁ fb₁ p
    refine ⟨q, hql.symm ▸ hl, Walk.isPath_iff.mpr (hqs ▸ (Walk.isPath_iff.mp hp).map e.injective),
      Walk.isColliderFree_iff.mpr (by rw [hqcol, Walk.isColliderFree_iff.mp hcf, List.map_nil]),
      hqinit.trans hi, hqterm.trans ht, ?_⟩
    rintro _ hz ⟨x, hxS, rfl⟩
    rw [hqi, List.mem_map] at hz
    obtain ⟨x', hx', hxeq⟩ := hz
    exact hint x' hx' (e.injective hxeq ▸ hxS)
  · let p₀ := mapWalkHom e.symm fd₂ fb₂ q
    obtain ⟨hpl, hps, hpi, hpinit, hpterm, hpcol, _, _⟩ := mapWalkHom_props e.symm fd₂ fb₂ q
    obtain ⟨p, hpl', hps', hpi', hpi_init, hpi_term, hpi_col, _, _⟩ :=
      castWalk_exists (e.symm_apply_apply a.1) (e.symm_apply_apply b.1) p₀
    refine ⟨p, hpl'.symm ▸ hpl.symm ▸ hl, ?_, ?_, hpi_init.trans (hpinit.trans hi),
      hpi_term.trans (hpterm.trans ht), fun x hx hxS ↦ ?_⟩
    · rw [Walk.isPath_iff, hps', hps]
      exact (Walk.isPath_iff.mp hq).map e.symm.injective
    · rw [Walk.isColliderFree_iff, hpi_col, hpcol, Walk.isColliderFree_iff.mp hcf, List.map_nil]
    · rw [hpi', hpi, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact hint y hy ⟨e.symm y, hxS, e.apply_symm_apply y⟩

end WalkTransport

/-! ### Endpoint-arrowhead preservation (`Remark 3`) -/

section ArrowheadPreservation
variable {V : Type*}

private def adjoinPhantom (G : DirectedMixedGraph V) (A : V) : DirectedMixedGraph (Option V) where
  directed := ⟨fun u v ↦ ∃ a b : V, u = some a ∧ v = some b ∧ G.directed.Adj a b⟩
  bidirected :=
    { Adj := fun u v ↦
        (u = none ∧ v = some A) ∨ (u = some A ∧ v = none) ∨
          ∃ a b : V, u = some a ∧ v = some b ∧ G.bidirected.Adj a b
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, hab⟩
        · exact .inr (.inl ⟨rfl, rfl⟩)
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr (.inr ⟨b, a, rfl, rfl, hab.symm⟩)⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨rfl, h'⟩ | ⟨h', rfl⟩ | ⟨a, b, rfl, heq, hab⟩
        · cases h'
        · cases h'
        · exact hab.ne (Option.some.inj heq)⟩ }

private lemma adjoinPhantom_directed_adj {G : DirectedMixedGraph V} {A : V} (u v : Option V) :
    (adjoinPhantom G A).directed.Adj u v ↔
      ∃ a b : V, u = some a ∧ v = some b ∧ G.directed.Adj a b := by rfl

private lemma adjoinPhantom_bidirected_adj {G : DirectedMixedGraph V} {A : V} (u v : Option V) :
    (adjoinPhantom G A).bidirected.Adj u v ↔
      (u = none ∧ v = some A) ∨ (u = some A ∧ v = none) ∨
        ∃ a b : V, u = some a ∧ v = some b ∧ G.bidirected.Adj a b := by rfl

private lemma transGen_adjoinPhantom_directed {G : DirectedMixedGraph V} {A : V} {u v : Option V}
    (h : TransGen (adjoinPhantom G A).directed.Adj u v) :
    ∃ a b : V, u = some a ∧ v = some b ∧ TransGen G.directed.Adj a b := by
  induction h with
  | single hadj =>
    obtain ⟨a, b, rfl, rfl, hab⟩ := (adjoinPhantom_directed_adj _ _).mp hadj
    exact ⟨a, b, rfl, rfl, .single hab⟩
  | tail _ hadj ih =>
    obtain ⟨a, m, rfl, hm, ham⟩ := ih
    obtain ⟨m', b, hm', rfl, hmb⟩ := (adjoinPhantom_directed_adj _ _).mp hadj
    cases Option.some.inj (hm.symm.trans hm')
    exact ⟨a, b, rfl, rfl, ham.tail hmb⟩

private lemma isADMG_adjoinPhantom {G : DirectedMixedGraph V} (hG : G.IsADMG) (A : V) :
    (adjoinPhantom G A).IsADMG := by
  rw [isADMG_iff_forall_not_transGen]
  intro u hu
  obtain ⟨a, b, hu₁, hu₂, hab⟩ := transGen_adjoinPhantom_directed hu
  cases Option.some.inj (hu₁.symm.trans hu₂)
  exact isADMG_iff_forall_not_transGen.mp hG a hab

private lemma reflTransGen_adjoinPhantom_some_iff {G : DirectedMixedGraph V} {A a b : V} :
    ReflTransGen (adjoinPhantom G A).directed.Adj (some a) (some b) ↔
      ReflTransGen G.directed.Adj a b := by
  rw [reflTransGen_iff_eq_or_transGen, reflTransGen_iff_eq_or_transGen]
  refine or_congr Option.some_inj ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a', b', ha, hb, hab⟩ := transGen_adjoinPhantom_directed h
    cases Option.some.inj ha
    cases Option.some.inj hb
    exact hab
  · induction h with
    | single hab => exact .single ((adjoinPhantom_directed_adj _ _).mpr ⟨a, _, rfl, rfl, hab⟩)
    | tail _ hmb ih =>
      exact ih.tail ((adjoinPhantom_directed_adj _ _).mpr ⟨_, _, rfl, rfl, hmb⟩)

private def unliftNonNone (z : {x : Option V | x ≠ none}) : V :=
  Option.get z.1 (Option.ne_none_iff_isSome.mp z.2)

@[simp] private lemma some_unliftNonNone (z : {x : Option V | x ≠ none}) :
    some (unliftNonNone z) = z.1 := by
  exact Option.some_get (Option.ne_none_iff_isSome.mp z.2)

private lemma induce_adjoinPhantom_directed_adj {G : DirectedMixedGraph V} {A : V}
    (x y : {z : Option V | z ≠ none}) :
    ((adjoinPhantom G A).induce {z : Option V | z ≠ none}).directed.Adj x y →
      G.directed.Adj (unliftNonNone x) (unliftNonNone y) := by
  intro h
  have h' : (adjoinPhantom G A).directed.Adj x.1 y.1 :=
    Digraph.induce_adj.mp (((adjoinPhantom G A).induce_directed _) ▸ h)
  obtain ⟨a, b, hx, hy, hab⟩ := (adjoinPhantom_directed_adj _ _).mp h'
  have ha : unliftNonNone x = a := Option.some.inj ((some_unliftNonNone x).trans hx)
  have hb : unliftNonNone y = b := Option.some.inj ((some_unliftNonNone y).trans hy)
  rwa [ha, hb]

private lemma induce_adjoinPhantom_bidirected_adj {G : DirectedMixedGraph V} {A : V}
    (x y : {z : Option V | z ≠ none}) :
    ((adjoinPhantom G A).induce {z : Option V | z ≠ none}).bidirected.Adj x y →
      G.bidirected.Adj (unliftNonNone x) (unliftNonNone y) := by
  intro h
  have h' : (adjoinPhantom G A).bidirected.Adj x.1 y.1 :=
    SimpleGraph.induce_adj.mp (((adjoinPhantom G A).induce_bidirected _) ▸ h)
  rcases (adjoinPhantom_bidirected_adj _ _).mp h' with
      ⟨hx, _⟩ | ⟨_, hy⟩ | ⟨a, b, hx, hy, hab⟩
  · exact (x.2 hx).elim
  · exact (y.2 hy).elim
  · have ha : unliftNonNone x = a := Option.some.inj ((some_unliftNonNone x).trans hx)
    have hb : unliftNonNone y = b := Option.some.inj ((some_unliftNonNone y).trans hy)
    rwa [ha, hb]

private lemma unlift_phantom_walk_props {G : DirectedMixedGraph V} {A u v : V}
    (w : (adjoinPhantom G A).Walk (some u) (some v)) (hnot : none ∉ w.support) :
    ∃ w₀ : G.Walk u v,
      w₀.length = w.length ∧
      w₀.support.map some = w.support ∧
      w₀.interiorSupport.map some = w.interiorSupport ∧
      w₀.hasInitHead = w.hasInitHead ∧
      w₀.hasTermHead = w.hasTermHead ∧
      w₀.colliders.map some = w.colliders ∧
      (w.IsDirected → w₀.IsDirected) := by
  have hwS : ∀ z ∈ w.support, z ∈ ({x : Option V | x ≠ none} : Set (Option V)) :=
    fun z hz hnone ↦ hnot (hnone ▸ hz)
  let q := w.toInduce hwS
  have hq_of : q.ofInduce = w := Walk.ofInduce_toInduce w hwS
  obtain ⟨hq_init, hq_term, hq_dir⟩ := ofInduce_extra_props q
  let w₀' := mapWalkHom unliftNonNone induce_adjoinPhantom_directed_adj
    induce_adjoinPhantom_bidirected_adj q
  obtain ⟨hl, hsupp, hint, hi, ht, hcol, _, hdir⟩ :=
    mapWalkHom_props unliftNonNone induce_adjoinPhantom_directed_adj
      induce_adjoinPhantom_bidirected_adj q
  obtain ⟨w₀, hl', hsupp', hint', hi', ht', hcol', _, hdir'⟩ :=
    castWalk_exists (Option.some.inj (some_unliftNonNone ⟨some u, by simp⟩))
      (Option.some.inj (some_unliftNonNone ⟨some v, by simp⟩)) w₀'
  have hmap_some : some ∘ (unliftNonNone (V := V)) = Subtype.val :=
    funext (some_unliftNonNone (V := V))
  refine ⟨w₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl', hl, ← Walk.length_ofInduce q, hq_of]
  · rw [hsupp', hsupp, List.map_map, hmap_some, ← Walk.support_ofInduce q, hq_of]
  · rw [hint', hint, List.map_map, hmap_some, ← Walk.interiorSupport_ofInduce q, hq_of]
  · rw [hi', hi, ← hq_init, hq_of]
  · rw [ht', ht, ← hq_term, hq_of]
  · rw [hcol', hcol, List.map_map, hmap_some, ← Walk.colliders_ofInduce q, hq_of]
  · intro hd_w
    exact hdir' (hdir (hq_dir.mp (hq_of.symm ▸ hd_w)))

private def insertNoneImg (V' : Set V) : Set (Option V) :=
  insert none (some '' V')

private lemma phantom_step_from_none_eq {G : DirectedMixedGraph V} {A : V} {V' : Set V}
    (hAV' : A ∈ V') {y : insertNoneImg V'}
    (s : ((adjoinPhantom G A).latentProjection (insertNoneImg V')).Step ⟨none, Or.inl rfl⟩ y) :
    y = ⟨some A, Or.inr ⟨A, hAV', rfl⟩⟩ := by
  cases s with
  | fwd h =>
    obtain ⟨w, hl, _, hdir, _⟩ := (latentProjection_directed_adj _ _ _ _).mp h
    obtain ⟨_, _, hnone, _, _⟩ := transGen_adjoinPhantom_directed (hdir.transGen hl)
    cases hnone
  | bwd h =>
    obtain ⟨w, hl, _, hdir, _⟩ := (latentProjection_directed_adj _ _ _ _).mp h
    obtain ⟨_, _, _, hnone, _⟩ := transGen_adjoinPhantom_directed (hdir.transGen hl)
    cases hnone
  | bidir h =>
    obtain ⟨w, hl, _, _, _, _, hint⟩ := (latentProjection_bidirected_adj _ _ _ _).mp h
    generalize hy : y.1 = y₁ at w
    cases w with
    | nil => simp at hl
    | @cons _ m _ t r =>
      have hm : m = some A := by
        cases t with
        | fwd ht =>
          obtain ⟨_, _, hnone, _, _⟩ := (adjoinPhantom_directed_adj _ _).mp ht
          cases hnone
        | bwd ht =>
          obtain ⟨_, _, _, hnone, _⟩ := (adjoinPhantom_directed_adj _ _).mp ht
          cases hnone
        | bidir ht =>
          rcases (adjoinPhantom_bidirected_adj _ _).mp ht with
              ⟨_, rfl⟩ | ⟨hnone, _⟩ | ⟨_, _, hnone, _, _⟩
          · rfl
          · cases hnone
          · cases hnone
      subst hm
      cases r with
      | nil => exact Subtype.ext hy
      | cons _ _ =>
        exact (hint (some A) (by simp) (Or.inr ⟨A, hAV', rfl⟩)).elim

private def unliftProjNonNone {V' : Set V}
    (z : {x : insertNoneImg V' | x.1 ≠ none}) : V' :=
  ⟨Option.get z.1.1 (Option.ne_none_iff_isSome.mp z.2), by
    rcases z.1.2 with hnone | ⟨w, hwV', hw⟩
    · exact (z.2 hnone).elim
    · have hget : Option.get z.1.1 (Option.ne_none_iff_isSome.mp z.2) = w :=
        Option.some.inj ((Option.some_get _).trans hw.symm)
      exact hget ▸ hwV'⟩

private lemma some_unliftProjNonNone {V' : Set V}
    (z : {x : insertNoneImg V' | x.1 ≠ none}) :
    some (unliftProjNonNone z).1 = z.1.1 :=
  Option.some_get (Option.ne_none_iff_isSome.mp z.2)

private lemma induce_proj_phantom_directed_adj {G : DirectedMixedGraph V} {A : V} {V' : Set V}
    (x y : {z : insertNoneImg V' | z.1 ≠ none}) :
    (((adjoinPhantom G A).latentProjection (insertNoneImg V')).induce
        {z | z.1 ≠ none}).directed.Adj x y →
      (G.latentProjection V').directed.Adj (unliftProjNonNone x) (unliftProjNonNone y) := by
  intro h
  have h' := Digraph.induce_adj.mp
    ((((adjoinPhantom G A).latentProjection (insertNoneImg V')).induce_directed _) ▸ h)
  obtain ⟨w, hl, hp, hdir, hint⟩ := (latentProjection_directed_adj _ _ _ _).mp h'
  obtain ⟨w', hl', hsupp', hint', _, _, _, _, hdir'⟩ :=
    castWalk_exists (some_unliftProjNonNone x).symm (some_unliftProjNonNone y).symm w
  have hnot : none ∉ w'.support := by
    rw [Walk.support_eq_cons_interiorSupport_concat (hl'.symm ▸ hl)]
    simp only [List.mem_cons, List.mem_append, reduceCtorEq, false_or]
    rintro (hm | hsome)
    · exact hint none (hint' ▸ hm) (Or.inl rfl)
    · simp at hsome
  obtain ⟨w₀, hl₀, hsupp₀, hint₀, _, _, _, hdir₀⟩ := unlift_phantom_walk_props w' hnot
  rw [latentProjection_directed_adj]
  refine ⟨w₀, ?_, ?_, hdir₀ (hdir' hdir), fun z hz hzV' ↦ ?_⟩
  · rw [hl₀, hl']; exact hl
  · rw [Walk.isPath_iff] at hp ⊢
    exact List.Nodup.of_map some (hsupp₀.trans (hsupp'.trans rfl) ▸ hp)
  · exact hint (some z) (hint' ▸ hint₀ ▸ List.mem_map_of_mem hz) (Or.inr ⟨z, hzV', rfl⟩)

private lemma induce_proj_phantom_bidirected_adj {G : DirectedMixedGraph V} {A : V} {V' : Set V}
    (x y : {z : insertNoneImg V' | z.1 ≠ none}) :
    (((adjoinPhantom G A).latentProjection (insertNoneImg V')).induce
        {z | z.1 ≠ none}).bidirected.Adj x y →
      (G.latentProjection V').bidirected.Adj (unliftProjNonNone x) (unliftProjNonNone y) := by
  intro h
  have h' := SimpleGraph.induce_adj.mp
    ((((adjoinPhantom G A).latentProjection (insertNoneImg V')).induce_bidirected _) ▸ h)
  obtain ⟨w, hl, hp, hcf, hi, ht, hint⟩ := (latentProjection_bidirected_adj _ _ _ _).mp h'
  obtain ⟨w', hl', hsupp', hint', hi', ht', hcol', _, _⟩ :=
    castWalk_exists (some_unliftProjNonNone x).symm (some_unliftProjNonNone y).symm w
  have hnot : none ∉ w'.support := by
    rw [Walk.support_eq_cons_interiorSupport_concat (hl'.symm ▸ hl)]
    simp only [List.mem_cons, List.mem_append, reduceCtorEq, false_or]
    rintro (hm | hsome)
    · exact hint none (hint' ▸ hm) (Or.inl rfl)
    · simp at hsome
  obtain ⟨w₀, hl₀, hsupp₀, hint₀, hi₀, ht₀, hcol₀, _⟩ := unlift_phantom_walk_props w' hnot
  rw [latentProjection_bidirected_adj]
  refine ⟨w₀, ?_, ?_, ?_, hi₀.trans (hi'.trans hi), ht₀.trans (ht'.trans ht), fun z hz hzV' ↦ ?_⟩
  · rw [hl₀, hl']; exact hl
  · rw [Walk.isPath_iff] at hp ⊢
    exact List.Nodup.of_map some (hsupp₀.trans (hsupp'.trans rfl) ▸ hp)
  · rw [Walk.isColliderFree_iff] at hcf ⊢
    exact List.map_eq_nil_iff.mp (hcol₀.trans (hcol'.trans hcf))
  · exact hint (some z) (hint' ▸ hint₀ ▸ List.mem_map_of_mem hz) (Or.inr ⟨z, hzV', rfl⟩)

/-- Marginalizing an ADMG `G` onto `V'` (`A, B ∈ V'`, `C ⊆ V'`, `A ∉ C`) maps any ancestrally
unblocked path starting with a tail at `A` and ending with an arrowhead into `B` to an ancestrally
unblocked path in `G.latentProjection V'` retaining the terminal arrowhead into `B`. -/
theorem remark3_tailHead_to_anyHead {G : DirectedMixedGraph V} (hG : G.IsADMG) {A B : V}
    {C V' : Set V} (hAC : A ∉ C) (hAV' : A ∈ V') (hBV' : B ∈ V') (hCV' : C ⊆ V')
    (h : (unblockedTailHeadPaths G A B C).Nonempty) :
    (unblockedAnyHeadPaths (G.latentProjection V') ⟨A, hAV'⟩ ⟨B, hBV'⟩
      {x : V' | x.1 ∈ C}).Nonempty := by
  obtain ⟨p, hp_mem⟩ := h
  rw [mem_unblockedTailHeadPaths_iff, mem_tailHeadPaths_iff] at hp_mem
  obtain ⟨⟨hl, hp_path, hp_init, hp_term⟩, hp_unb⟩ := hp_mem
  have hne : A ≠ B := hp_path.ne_of_length_pos hl
  have hG_ext : (adjoinPhantom G A).IsADMG := isADMG_adjoinPhantom hG A
  have hd_some : ∀ x y, G.directed.Adj x y →
      (adjoinPhantom G A).directed.Adj (some x) (some y) :=
    fun x y hxy ↦ (adjoinPhantom_directed_adj _ _).mpr ⟨x, y, rfl, rfl, hxy⟩
  have hb_some : ∀ x y, G.bidirected.Adj x y →
      (adjoinPhantom G A).bidirected.Adj (some x) (some y) :=
    fun x y hxy ↦ (adjoinPhantom_bidirected_adj _ _).mpr (.inr (.inr ⟨x, y, rfl, rfl, hxy⟩))
  let p_some := mapWalkHom some hd_some hb_some p
  obtain ⟨hl_s, hsupp_s, _, hi_s, ht_s, hcol_s, hnc_s, _⟩ :=
    mapWalkHom_props some hd_some hb_some p
  have hl_s_pos : 0 < p_some.length := hl_s.symm ▸ hl
  let s₀ : (adjoinPhantom G A).Step none (some A) :=
    .bidir ((adjoinPhantom_bidirected_adj _ _).mpr (.inl ⟨rfl, rfl⟩))
  let p_ext : (adjoinPhantom G A).Walk none (some B) := .cons s₀ p_some
  have hp_ext_conf : p_ext ∈ unblockedConfoundingPaths (adjoinPhantom G A) none (some B)
      (some '' C) := by
    rw [mem_unblockedConfoundingPaths_iff, mem_confoundingPaths_iff,
      Walk.isAncestrallyUnblocked_iff]
    have hp_unb' := Walk.isAncestrallyUnblocked_iff.mp hp_unb
    have hcons_eq : p_ext = (Walk.single s₀).append p_some := by simp [p_ext]
    refine ⟨⟨by simp [p_ext], ?_, by simp [p_ext, s₀], ?_⟩, ?_, ?_⟩
    · rw [Walk.isPath_iff, Walk.support_cons, hsupp_s, List.nodup_cons]
      exact ⟨by simp, (Walk.isPath_iff.mp hp_path).map (Option.some_injective V)⟩
    · rw [Walk.hasTermHead_cons_of_length_pos _ hl_s_pos, ht_s, hp_term]
    · rw [hcons_eq, Walk.nonColliders_append (by simp) hl_s_pos, Walk.nonColliders_cons_nil,
        List.nil_append, Walk.hasTermHead_cons_nil, show s₀.hasTermHead = true by simp [s₀],
        hi_s, hp_init, Bool.and_false, ite_eq_right Bool.false_ne_true,
        List.singleton_append, hnc_s]
      rintro z hz ⟨c, hc, rfl⟩
      rw [List.mem_cons, List.mem_map] at hz
      rcases hz with hA_eq | ⟨x, hx, hxc⟩
      · exact hAC (Option.some.inj hA_eq ▸ hc)
      · exact hp_unb'.1 x hx (Option.some.inj hxc ▸ hc)
    · rw [hcons_eq, Walk.colliders_append (by simp) hl_s_pos, Walk.colliders_cons_nil,
        List.nil_append, Walk.hasTermHead_cons_nil, show s₀.hasTermHead = true by simp [s₀],
        hi_s, hp_init, Bool.and_false, ite_eq_right Bool.false_ne_true, List.nil_append, hcol_s]
      intro z hz
      rw [List.mem_map] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      obtain ⟨c, hc, hxc⟩ := mem_ancestorSet_iff_reflTransGen.mp (hp_unb'.2 x hx)
      exact mem_ancestorSet_iff_reflTransGen.mpr
        ⟨some c, ⟨c, hc, rfl⟩, reflTransGen_adjoinPhantom_some_iff.mpr hxc⟩
  have hC_ext : some '' C ⊆ insertNoneImg V' := fun _ ⟨c, hc, hce⟩ ↦ Or.inr ⟨c, hCV' hc, hce⟩
  have hconn_proj := (thm2_preserve_confPath hG_ext (Or.inl rfl)
    (Or.inr ⟨B, hBV', rfl⟩) hC_ext).mp (hasConfPathConn_iff.mpr ⟨p_ext, hp_ext_conf⟩)
  obtain ⟨q_ext, hq_ext_mem⟩ := hasConfPathConn_iff.mp hconn_proj
  rw [mem_unblockedConfoundingPaths_iff, mem_confoundingPaths_iff] at hq_ext_mem
  obtain ⟨⟨hq_pos, hq_path, _, hq_term⟩, hq_unb⟩ := hq_ext_mem
  cases q_ext with
  | @cons _ m _ sq rq =>
    have hm : m = ⟨some A, Or.inr ⟨A, hAV', rfl⟩⟩ := phantom_step_from_none_eq hAV' sq
    subst hm
    have hrq_pos : 0 < rq.length :=
      Walk.length_pos_of_ne (fun hAB ↦ hne (Option.some.inj (congrArg Subtype.val hAB))) rq
    have hnone_not : (⟨none, Or.inl rfl⟩ : insertNoneImg V') ∉ rq.support := by
      rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons] at hq_path
      exact hq_path.1
    have hrq_term : rq.hasTermHead = true := by
      rwa [Walk.hasTermHead_cons_of_length_pos sq hrq_pos] at hq_term
    have hrq_sub : rq.IsSubwalk (.cons sq rq) :=
      Walk.isSubwalk_iff.mpr ⟨.single sq, .nil, by simp⟩
    have hrq_unb := Walk.isAncestrallyUnblocked_iff.mp (hrq_sub.isAncestrallyUnblocked hq_unb)
    have hrq_S : ∀ z ∈ rq.support, z ∈ ({x : insertNoneImg V' | x.1 ≠ none} : Set _) := by
      intro z hz hnone
      exact hnone_not ((Subtype.ext hnone : z = ⟨none, Or.inl rfl⟩) ▸ hz)
    let rq_ind := rq.toInduce hrq_S
    have hrq_of : rq_ind.ofInduce = rq := Walk.ofInduce_toInduce rq hrq_S
    obtain ⟨_, hrq_ind_term, _⟩ := ofInduce_extra_props rq_ind
    let q'₀ := mapWalkHom unliftProjNonNone induce_proj_phantom_directed_adj
      induce_proj_phantom_bidirected_adj rq_ind
    obtain ⟨hl', hsupp', _, _, ht', hcol', hnc', _⟩ :=
      mapWalkHom_props unliftProjNonNone induce_proj_phantom_directed_adj
        induce_proj_phantom_bidirected_adj rq_ind
    obtain ⟨q', hl'', hsupp'', _, _, ht'', hcol'', hnc'', _⟩ :=
      castWalk_exists
        (Subtype.ext (Option.some.inj (some_unliftProjNonNone ⟨⟨some A, Or.inr ⟨A, hAV', rfl⟩⟩,
          by simp⟩)) : unliftProjNonNone ⟨⟨some A, Or.inr ⟨A, hAV', rfl⟩⟩, _⟩ = ⟨A, hAV'⟩)
        (Subtype.ext (Option.some.inj (some_unliftProjNonNone ⟨⟨some B, Or.inr ⟨B, hBV', rfl⟩⟩,
          by simp⟩)) : unliftProjNonNone ⟨⟨some B, Or.inr ⟨B, hBV', rfl⟩⟩, _⟩ = ⟨B, hBV'⟩) q'₀
    have hl'_eq : q'.length = rq.length := by
      rw [hl'', hl', ← Walk.length_ofInduce rq_ind, hrq_of]
    have ht'_eq : q'.hasTermHead = rq.hasTermHead := by
      rw [ht'', ht', ← hrq_ind_term, hrq_of]
    let toExt : V' → insertNoneImg V' := fun d ↦ ⟨some d.1, Or.inr ⟨d.1, d.2, rfl⟩⟩
    have hcomp : toExt ∘ unliftProjNonNone = Subtype.val := by
      funext z
      exact Subtype.ext (some_unliftProjNonNone z)
    have hsupp'_eq : q'.support.map toExt = rq.support := by
      rw [hsupp'', hsupp', List.map_map, hcomp, ← Walk.support_ofInduce rq_ind, hrq_of]
    have hcol'_eq : q'.colliders.map toExt = rq.colliders := by
      rw [hcol'', hcol', List.map_map, hcomp, ← Walk.colliders_ofInduce rq_ind, hrq_of]
    have hnc'_eq : q'.nonColliders.map toExt = rq.nonColliders := by
      rw [hnc'', hnc', List.map_map, hcomp, ← Walk.nonColliders_ofInduce rq_ind, hrq_of]
    refine ⟨q', mem_unblockedAnyHeadPaths_iff.mpr
      ⟨mem_anyHeadPaths_iff.mpr ⟨hl'_eq.symm ▸ hrq_pos, ?_, ht'_eq.trans hrq_term⟩, ?_⟩⟩
    · rw [Walk.isPath_iff]
      rw [Walk.isPath_iff, Walk.support_cons, List.nodup_cons] at hq_path
      exact List.Nodup.of_map toExt (hsupp'_eq.symm ▸ hq_path.2)
    · rw [Walk.isAncestrallyUnblocked_iff]
      refine ⟨fun d hd hdC ↦ ?_, fun d hd ↦ ?_⟩
      · have hd_mem : toExt d ∈ rq.nonColliders := hnc'_eq ▸ List.mem_map_of_mem hd
        exact hrq_unb.1 (toExt d) hd_mem ⟨d.1, hdC, rfl⟩
      · have hd_mem : toExt d ∈ rq.colliders := hcol'_eq ▸ List.mem_map_of_mem hd
        obtain ⟨c_ext, hc_ext, hdc⟩ :=
          mem_ancestorSet_iff_reflTransGen.mp (hrq_unb.2 (toExt d) hd_mem)
        obtain ⟨c, hcC, hc_eq⟩ := hc_ext
        have hrel_ext : ReflTransGen (adjoinPhantom G A).directed.Adj (some d.1) (some c) :=
          hc_eq ▸ (hG_ext.reflTransGen_latentProjection_directed_iff.mp hdc)
        have hrel_G : ReflTransGen G.directed.Adj d.1 c :=
          reflTransGen_adjoinPhantom_some_iff.mp hrel_ext
        exact mem_ancestorSet_iff_reflTransGen.mpr
          ⟨⟨c, hCV' hcC⟩, hcC, hG.reflTransGen_latentProjection_directed_iff.mpr hrel_G⟩

end ArrowheadPreservation

end Papers.arxiv_2309_06053
