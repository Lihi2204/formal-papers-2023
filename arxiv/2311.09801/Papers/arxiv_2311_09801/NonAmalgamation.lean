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
# Classes of Graphs Contradicting the Amalgamation Property (Section 3)

This module formalizes Section 3 of Navaneetha Madaparambu Rajan,
*A Study of Abstract Elementary Classes in the context of Graphs* (`arXiv:2311.09801`),
covering the introductory two-type non-amalgamation example, Examples 3.1–3.4 (including boundary
counterexamples and sharp repairs), and Remark 3.5 (Boolean combinations of graph embeddability).

All declarations live strictly in `namespace Papers.arxiv_2311_09801`.
-/

namespace Papers.arxiv_2311_09801

public section

open SimpleGraph Cardinal

universe u

/-! ## Private Reachability and Component Helpers -/

private lemma reachable_of_emb_range {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {u v : V}
    (h : (H.induce (Set.range f)).Reachable ⟨f u, ⟨u, rfl⟩⟩ ⟨f v, ⟨v, rfl⟩⟩) :
    G.Reachable u v := by
  let e : H.induce (Set.range f) →g G :=
    { toFun := fun x => x.2.choose
      map_rel' := fun {a b} hab => f.map_rel_iff.1 (by rwa [a.2.choose_spec, b.2.choose_spec]) }
  have hmap := h.map e
  have hu : e ⟨f u, ⟨u, rfl⟩⟩ = u :=
    f.injective (Exists.choose_spec (⟨u, rfl⟩ : f u ∈ Set.range f))
  have hv : e ⟨f v, ⟨v, rfl⟩⟩ = v :=
    f.injective (Exists.choose_spec (⟨v, rfl⟩ : f v ∈ Set.range f))
  rwa [hu, hv] at hmap

private lemma reachable_induce_range {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {u v : V} (h : G.Reachable u v) :
    (H.induce (Set.range f)).Reachable ⟨f u, ⟨u, rfl⟩⟩ ⟨f v, ⟨v, rfl⟩⟩ := by
  let e : G →g H.induce (Set.range f) :=
    { toFun := fun x => ⟨f x, ⟨x, rfl⟩⟩
      map_rel' := fun hab => f.map_rel_iff.2 hab }
  exact h.map e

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

private lemma mk_ulift_fin (m : ℕ) : #(ULift.{u} (Fin m)) = (m : Cardinal.{u}) := by
  rw [Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast]

private lemma card_le_of_fin_inj {V : Type u} {S : Set V} {m : ℕ}
    (f : Fin m → V) (hinj : Function.Injective f) (hmem : ∀ i, f i ∈ S) :
    (m : Cardinal.{u}) ≤ #S := by
  rw [← mk_ulift_fin.{u} m]
  exact Cardinal.mk_le_of_injective
    (f := fun i : ULift.{u} (Fin m) => (⟨f i.down, hmem i.down⟩ : S))
    (fun ⟨_⟩ ⟨_⟩ h => congrArg ULift.up (hinj (congrArg Subtype.val h)))

private noncomputable def embRangeIso {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) : G ≃g H.induce (Set.range f) where
  toEquiv := Equiv.ofBijective (fun x => ⟨f x, ⟨x, rfl⟩⟩)
    ⟨fun _ _ h => f.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  map_rel_iff' := f.map_rel_iff

private noncomputable def compPreservingCompEquiv {V W : Type u}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ↪g H) (h : CompPreservingStrong H (Set.range e)) :
    G.ConnectedComponent ≃ H.ConnectedComponent := by
  rw [compPreservingStrong_iff] at h
  refine Equiv.ofBijective (ConnectedComponent.map e.toHom) ⟨?_, ?_⟩
  · intro c₁ c₂ heq
    revert heq
    refine c₁.ind (fun u => c₂.ind (fun v heq => ?_))
    simp only [ConnectedComponent.map_mk, ConnectedComponent.eq] at heq ⊢
    exact (compNonMerging_of_emb e).1 (compNonMergingStrong_iff.2 h.2) u v heq
  · intro c
    refine c.ind (fun x => ?_)
    by_cases hx : x ∈ Set.range e
    · rcases hx with ⟨u, rfl⟩; exact ⟨G.connectedComponentMk u, rfl⟩
    · rcases h.1 x hx with ⟨_, ⟨u, rfl⟩, hxu⟩
      exact ⟨G.connectedComponentMk u, by
        simp only [ConnectedComponent.map_mk, ConnectedComponent.eq]; exact hxu.symm⟩

private def isoCompEquiv {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.ConnectedComponent ≃ H.ConnectedComponent where
  toFun := ConnectedComponent.map e.toHom
  invFun := ConnectedComponent.map e.symm.toHom
  left_inv c := c.ind (fun v => by simp [ConnectedComponent.map_mk])
  right_inv c := c.ind (fun v => by simp [ConnectedComponent.map_mk])

private lemma isoCompEquiv_mk_supp {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (C : G.ConnectedComponent) :
    #(isoCompEquiv e C).supp = #C.supp := by
  refine Cardinal.mk_congr
    { toFun := fun x => ⟨e.symm x.1, by
        have hx : H.connectedComponentMk x.1 = ConnectedComponent.map e.toHom C := x.2
        have h2 := congrArg (ConnectedComponent.map e.symm.toHom) hx
        simpa [isoCompEquiv, ConnectedComponent.map_mk] using h2⟩
      invFun := fun y => ⟨e y.1, by
        have hy : G.connectedComponentMk y.1 = C := y.2
        have h2 := congrArg (ConnectedComponent.map e.toHom) hy
        simpa [isoCompEquiv, ConnectedComponent.map_mk] using h2⟩
      left_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
      right_inv := fun y => Subtype.ext (e.symm_apply_apply y.1) }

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


/-! ## Section 3: Introductory Two-Type Example (`main.tex:395`) -/

/-- Section 3 introductory class (`main.tex:395`): graphs avoiding the simultaneous realization
of two quantifier-free 1-types `tp_qf(x₁ / A₁; N₁)` and `tp_qf(x₂ / A₂; N₂)`. -/
def avoidingTwoQFTypesClass {V₁ V₂ : Type u}
    (N₁ : SimpleGraph V₁) (A₁ : Set V₁) (x₁ : V₁)
    (N₂ : SimpleGraph V₂) (A₂ : Set V₂) (x₂ : V₂) : GraphClass.{u} :=
  inducedClass (fun G => ¬ (QFTypeRealizedIn N₁ A₁ x₁ G ∧ QFTypeRealizedIn N₂ A₂ x₂ G))

/-- Section 3 (`main.tex:395`): the class of graphs not simultaneously realizing the adjacent
and non-adjacent quantifier-free 1-types over a single vertex `K₁` fails AP. -/
theorem not_hasAP_avoidingTwoTypes :
    ¬ HasAP (avoidingTwoQFTypesClass.{u}
      (⊤ : SimpleGraph (ULift.{u} (Fin 2))) {⟨0⟩} ⟨1⟩
      (⊥ : SimpleGraph (ULift.{u} (Fin 2))) {⟨0⟩} ⟨1⟩) := by
  let N₁ : SimpleGraph (ULift.{u} (Fin 2)) := ⊤
  let N₂ : SimpleGraph (ULift.{u} (Fin 2)) := ⊥
  let A : Set (ULift.{u} (Fin 2)) := {⟨0⟩}
  let K := avoidingTwoQFTypesClass.{u} N₁ A ⟨1⟩ N₂ A ⟨1⟩
  have hfg : ∀ {W : Type u} (N : SimpleGraph (ULift.{u} (Fin 2))) (G : SimpleGraph W)
      (h : N.induce A ↪g G) (a b : A),
      ((a : ULift (Fin 2)) = b ↔ h a = h b) ∧ (N.Adj a.1 b.1 ↔ G.Adj (h a) (h b)) :=
    fun _ _ h a b => ⟨⟨fun hab => congrArg h (Subtype.ext hab),
      fun hab => congrArg Subtype.val (h.injective hab)⟩, h.map_rel_iff.symm⟩
  let hconst : ∀ {W : Type u} (N : SimpleGraph (ULift.{u} (Fin 2))) (G : SimpleGraph W) (v : W),
      N.induce A ↪g G := fun N G v =>
    { toFun := fun _ => v
      inj' := fun a b _ => Subtype.ext (a.2.trans b.2.symm)
      map_rel_iff' := fun {a b} => by
        have hab : a = b := Subtype.ext (a.2.trans b.2.symm); subst hab
        exact ⟨fun h => False.elim (G.loopless.irrefl _ h),
          fun h => False.elim ((N.induce A).loopless.irrefl _ h)⟩ }
  have hreal1 : ∀ {W : Type u} (G : SimpleGraph W),
      QFTypeRealizedIn N₁ A ⟨1⟩ G ↔ ∃ u v : W, G.Adj u v := fun G => by
    rw [qfTypeRealizedIn_iff]; constructor
    · rintro ⟨h, y, heq⟩
      have hiff := (graphQFType_eq_iff N₁ G ((↑) : A → _) (fun a => h a) ⟨1⟩ y
        (hfg N₁ G h)).1 heq ⟨⟨0⟩, Set.mem_singleton _⟩
      exact ⟨y, h ⟨⟨0⟩, Set.mem_singleton _⟩, hiff.2.1 (by decide)⟩
    · rintro ⟨u, v, huv⟩
      refine ⟨hconst N₁ G v, u, (graphQFType_eq_iff N₁ G _ _ ⟨1⟩ u (hfg N₁ G _)).2 ?_⟩
      rintro ⟨a, ha⟩
      have ha' : a = ⟨0⟩ := Set.mem_singleton_iff.1 ha
      subst ha'
      change ((⟨1⟩ : ULift.{u} (Fin 2)) = ⟨0⟩ ↔ u = v) ∧ (N₁.Adj ⟨1⟩ ⟨0⟩ ↔ G.Adj u v)
      exact ⟨⟨fun h1 => absurd h1 (by decide), fun h1 => absurd h1 huv.ne⟩,
        ⟨fun _ => huv, fun _ => by decide⟩⟩
  have hreal2 : ∀ {W : Type u} (G : SimpleGraph W),
      QFTypeRealizedIn N₂ A ⟨1⟩ G ↔ ∃ u v : W, u ≠ v ∧ ¬ G.Adj u v := fun G => by
    rw [qfTypeRealizedIn_iff]; constructor
    · rintro ⟨h, y, heq⟩
      have hiff := (graphQFType_eq_iff N₂ G ((↑) : A → _) (fun a => h a) ⟨1⟩ y
        (hfg N₂ G h)).1 heq ⟨⟨0⟩, Set.mem_singleton _⟩
      exact ⟨y, h ⟨⟨0⟩, Set.mem_singleton _⟩,
        fun hy => absurd (hiff.1.2 hy) (by decide), fun hadj => hiff.2.2 hadj⟩
    · rintro ⟨u, v, huv, hnot⟩
      refine ⟨hconst N₂ G v, u, (graphQFType_eq_iff N₂ G _ _ ⟨1⟩ u (hfg N₂ G _)).2 ?_⟩
      rintro ⟨a, ha⟩
      have ha' : a = ⟨0⟩ := Set.mem_singleton_iff.1 ha
      subst ha'
      change ((⟨1⟩ : ULift.{u} (Fin 2)) = ⟨0⟩ ↔ u = v) ∧ (N₂.Adj ⟨1⟩ ⟨0⟩ ↔ G.Adj u v)
      exact ⟨⟨fun h1 => absurd h1 (by decide), fun h1 => absurd h1 huv⟩,
        ⟨False.elim, fun h1 => absurd h1 hnot⟩⟩
  rw [hasAP_iff]; intro hap
  let M₀ : SimpleGraph PUnit.{u + 1} := ⊥
  have hM₀ : K.mem M₀ := inducedClass_mem.2 fun ⟨h1, _⟩ => by
    rcases (hreal1 M₀).1 h1 with ⟨_, _, hadj⟩; exact hadj
  have hM₁ : K.mem N₁ := inducedClass_mem.2 fun ⟨_, h2⟩ => by
    rcases (hreal2 N₁).1 h2 with ⟨_, _, huv, hnot⟩; exact hnot huv
  have hM₂ : K.mem N₂ := inducedClass_mem.2 fun ⟨h1, _⟩ => by
    rcases (hreal1 N₂).1 h1 with ⟨_, _, hadj⟩; exact hadj
  let e₁ : M₀ ↪g N₁ :=
    { toFun := fun _ => ⟨0⟩
      inj' := fun _ _ _ => rfl
      map_rel_iff' := ⟨fun h => absurd rfl h, False.elim⟩ }
  let e₂ : M₀ ↪g N₂ :=
    { toFun := fun _ => ⟨0⟩
      inj' := fun _ _ _ => rfl
      map_rel_iff' := Iff.rfl }
  have hS₁ : K.strong N₁ (Set.range e₁) := inducedClass_strong.2
    ⟨fun ⟨h1, _⟩ => by rcases (hreal1 _).1 h1 with ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, h⟩; exact h rfl,
     inducedClass_mem.1 hM₁⟩
  have hS₂ : K.strong N₂ (Set.range e₂) := inducedClass_strong.2
    ⟨fun ⟨h1, _⟩ => by rcases (hreal1 _).1 h1 with ⟨_, _, h⟩; exact h,
     inducedClass_mem.1 hM₂⟩
  rcases hap ⟨e₁, hM₀, hM₁, hS₁⟩ ⟨e₂, hM₀, hM₂, hS₂⟩ with ⟨_, M₃, f₁, f₂, _⟩
  exact inducedClass_mem.1 f₁.mem_cod
    ⟨(hreal1 M₃).2 ⟨f₁.toEmbedding ⟨0⟩, f₁.toEmbedding ⟨1⟩,
        f₁.toEmbedding.map_rel_iff.2 (by decide)⟩,
     (hreal2 M₃).2 ⟨f₂.toEmbedding ⟨0⟩, f₂.toEmbedding ⟨1⟩,
        fun h => absurd (f₂.toEmbedding.injective h) (by decide),
        fun h => f₂.toEmbedding.map_rel_iff.1 h⟩⟩

/-! ## Section 3, Example 3.1: Bounded Connected Components (`main.tex:399–400`) -/

/-- Example 3.1 (`main.tex:399–400`): the class `(K, ⊆)` of graphs whose connected components
all have cardinality at most `n`. -/
def boundedCompClass (n : ℕ) : GraphClass.{u} :=
  inducedClass (fun G => ∀ C : G.ConnectedComponent, #C.supp ≤ n)

private lemma boundedComp_hereditary {n : ℕ} {V : Type u} {G : SimpleGraph V}
    (hG : ∀ C : G.ConnectedComponent, #C.supp ≤ n) (S : Set V) :
    ∀ C : (G.induce S).ConnectedComponent, #C.supp ≤ n := by
  intro C
  let C' := ConnectedComponent.map (induceEmb G S).toHom C
  have hsub : (Subtype.val '' C.supp) ⊆ C'.supp := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' : (G.induce S).connectedComponentMk x = C := hx
    change G.connectedComponentMk x.1 = ConnectedComponent.map (induceEmb G S).toHom C
    rw [← hx', ConnectedComponent.map_mk]
    exact congrArg G.connectedComponentMk (induceEmb_apply G S x).symm
  exact (Cardinal.mk_image_eq Subtype.val_injective).symm.le.trans
    ((Cardinal.mk_le_mk_of_subset hsub).trans (hG C'))

/-- Example 3.1 (`main.tex:399–400`, sharp bound `n ≥ 3`): `boundedCompClass n` fails AP
whenever `3 ≤ n`. -/
theorem not_hasAP_boundedCompClass {n : ℕ} (hn : 3 ≤ n) :
    ¬ HasAP (boundedCompClass.{u} n) := by
  rw [hasAP_iff]; intro hap
  let M₀ : SimpleGraph (ULift.{u} (Fin 2)) := ⊥
  let M₁ : SimpleGraph (ULift.{u} (Fin n)) :=
    { Adj := fun a b => a ≠ b ∧ ¬ (a.down.1 < 2 ∧ b.down.1 < 2)
      symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, fun ⟨hb, ha⟩ => h ⟨ha, hb⟩⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  let M₂ : SimpleGraph (ULift.{u} (Fin 3)) :=
    { Adj := fun a b => (a.down.1 = 0 ∧ b.down.1 = 2) ∨ (a.down.1 = 2 ∧ b.down.1 = 0)
      symm := ⟨fun _ _ h =>
        h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun a h => by rcases h with ⟨h0, h2⟩ | ⟨h2, h0⟩ <;> omega⟩ }
  have hM₀ : (boundedCompClass.{u} n).mem M₀ := inducedClass_mem.2 fun _ =>
    (Cardinal.mk_subtype_le _).trans (by rw [mk_ulift_fin]; exact_mod_cast (by omega : 2 ≤ n))
  have hM₁ : (boundedCompClass.{u} n).mem M₁ := inducedClass_mem.2 fun _ =>
    (Cardinal.mk_subtype_le _).trans (by rw [mk_ulift_fin])
  have hM₂ : (boundedCompClass.{u} n).mem M₂ := inducedClass_mem.2 fun _ =>
    (Cardinal.mk_subtype_le _).trans (by rw [mk_ulift_fin]; exact_mod_cast hn)
  let e₁ : M₀ ↪g M₁ :=
    { toFun := fun a => ⟨⟨a.down.1, lt_of_lt_of_le a.down.2 (by omega)⟩⟩
      inj' := fun ⟨_⟩ ⟨_⟩ h => congrArg ULift.up (Fin.ext (Fin.mk.inj (ULift.up.inj h)))
      map_rel_iff' := fun {a b} => ⟨fun ⟨_, h⟩ => h ⟨a.down.2, b.down.2⟩, False.elim⟩ }
  let e₂ : M₀ ↪g M₂ :=
    { toFun := fun a => ⟨⟨a.down.1, lt_trans a.down.2 (by decide)⟩⟩
      inj' := fun ⟨_⟩ ⟨_⟩ h => congrArg ULift.up (Fin.ext (Fin.mk.inj (ULift.up.inj h)))
      map_rel_iff' := fun {a b} =>
        ⟨fun h => by
          have ha := a.down.2; have hb := b.down.2
          change (a.down.1 = 0 ∧ b.down.1 = 2) ∨ (a.down.1 = 2 ∧ b.down.1 = 0) at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega,
         False.elim⟩ }
  rcases hap
      ⟨e₁, hM₀, hM₁, inducedClass_strong.2
        ⟨boundedComp_hereditary (inducedClass_mem.1 hM₁) _, inducedClass_mem.1 hM₁⟩⟩
      ⟨e₂, hM₀, hM₂, inducedClass_strong.2
        ⟨boundedComp_hereditary (inducedClass_mem.1 hM₂) _, inducedClass_mem.1 hM₂⟩⟩ with
    ⟨V₃, M₃, f₁, f₂, hcomm⟩
  let v0 : ULift.{u} (Fin n) := ⟨⟨0, by omega⟩⟩
  let v1 : ULift.{u} (Fin n) := ⟨⟨1, by omega⟩⟩
  let v2 : ULift.{u} (Fin n) := ⟨⟨2, by omega⟩⟩
  let d : ULift.{u} (Fin 3) := ⟨⟨2, by decide⟩⟩
  have hcomm0 : f₁.toEmbedding v0 = f₂.toEmbedding ⟨0⟩ := hcomm ⟨0⟩
  have hcomm1 : f₁.toEmbedding v1 = f₂.toEmbedding ⟨1⟩ := hcomm ⟨1⟩
  have hd_not : ∀ i : Fin n, f₂.toEmbedding d ≠ f₁.toEmbedding ⟨i⟩ := by
    intro i heq
    by_cases hi0 : i.1 = 0
    · rw [show (⟨i⟩ : ULift (Fin n)) = v0 from congrArg ULift.up (Fin.ext hi0), hcomm0] at heq
      exact absurd (congrArg (fun x : ULift (Fin 3) => x.down.1) (f₂.toEmbedding.injective heq))
        (by decide)
    · by_cases hi1 : i.1 = 1
      · rw [show (⟨i⟩ : ULift (Fin n)) = v1 from congrArg ULift.up (Fin.ext hi1), hcomm1] at heq
        exact absurd (congrArg (fun x : ULift (Fin 3) => x.down.1) (f₂.toEmbedding.injective heq))
          (by decide)
      · have hadj1 : M₁.Adj ⟨i⟩ v1 :=
          ⟨fun h => hi1 (congrArg (fun x : ULift (Fin n) => x.down.1) h),
           fun ⟨h, _⟩ => by dsimp at h; omega⟩
        have hadj2 : M₂.Adj d ⟨1⟩ := f₂.toEmbedding.map_rel_iff.1
          (by rw [heq, ← hcomm1]; exact f₁.toEmbedding.map_rel_iff.2 hadj1)
        rcases hadj2 with ⟨h0, _⟩ | ⟨_, h0⟩ <;> simp [d] at h0
  have hM₁_conn : ∀ i : Fin n, M₁.Reachable v0 ⟨i⟩ := fun i => by
    by_cases hi0 : i.1 = 0
    · rw [show (⟨i⟩ : ULift (Fin n)) = v0 from congrArg ULift.up (Fin.ext hi0)]
    · by_cases hi1 : i.1 = 1
      · rw [show (⟨i⟩ : ULift (Fin n)) = v1 from congrArg ULift.up (Fin.ext hi1)]
        have h02 : M₁.Adj v0 v2 :=
          ⟨fun h => by simp [v0, v2] at h, fun ⟨_, h⟩ => by simp [v2] at h⟩
        have h21 : M₁.Adj v2 v1 :=
          ⟨fun h => by simp [v1, v2] at h, fun ⟨h, _⟩ => by simp [v2] at h⟩
        exact h02.reachable.trans h21.reachable
      · exact Adj.reachable ⟨fun h => hi0 (congrArg (fun x : ULift (Fin n) => x.down.1) h).symm,
          fun ⟨_, h⟩ => by dsimp at h; omega⟩
  let C := M₃.connectedComponentMk (f₁.toEmbedding v0)
  let seq : Fin (n + 1) → V₃ := fun j =>
    if h : j.1 < n then f₁.toEmbedding ⟨⟨j.1, h⟩⟩ else f₂.toEmbedding d
  have hseq_inj : Function.Injective seq := fun a b hab => by
    dsimp only [seq] at hab; split_ifs at hab with ha hb hb
    · have h : (⟨⟨a.1, ha⟩⟩ : ULift.{u} (Fin n)) = ⟨⟨b.1, hb⟩⟩ := f₁.toEmbedding.injective hab
      exact Fin.ext (Fin.mk.inj (ULift.up.inj h))
    · exact False.elim (hd_not ⟨a.1, ha⟩ hab.symm)
    · exact False.elim (hd_not ⟨b.1, hb⟩ hab)
    · exact Fin.ext (by omega)
  have hseq_mem : ∀ j : Fin (n + 1), seq j ∈ C.supp := fun j => by
    dsimp only [seq]; split_ifs with hj
    · exact ConnectedComponent.eq.2 ((hM₁_conn ⟨j.1, hj⟩).map f₁.toEmbedding.toHom).symm
    · change M₃.connectedComponentMk (f₂.toEmbedding d) =
        M₃.connectedComponentMk (f₁.toEmbedding v0)
      rw [hcomm0]
      exact ConnectedComponent.eq.2
        (f₂.toEmbedding.map_rel_iff.2 (Or.inl ⟨rfl, rfl⟩ : M₂.Adj ⟨0⟩ d)).symm.reachable
  have hbad : (n + 1 : ℕ) ≤ n := by
    exact_mod_cast
      (card_le_of_fin_inj seq hseq_inj hseq_mem).trans (inducedClass_mem.1 f₁.mem_cod C)
  omega

/-- Example 3.1: `boundedCompClass n` fails disjoint AP whenever `2 ≤ n`. -/
theorem not_hasDisjointAP_boundedCompClass {n : ℕ} (hn : 2 ≤ n) :
    ¬ HasDisjointAP (boundedCompClass.{u} n) := by
  rw [hasDisjointAP_iff]; intro hap
  let M₀ : SimpleGraph PUnit.{u + 1} := ⊤
  let M₁ : SimpleGraph (ULift.{u} (Fin n)) := ⊤
  let M₂ : SimpleGraph (ULift.{u} (Fin 2)) := ⊤
  have hM₀ : (boundedCompClass.{u} n).mem M₀ := inducedClass_mem.2 fun _ =>
    (Cardinal.mk_subtype_le _).trans
      (by rw [Cardinal.mk_punit]; exact_mod_cast (by omega : 1 ≤ n))
  have hM₁ : (boundedCompClass.{u} n).mem M₁ := inducedClass_mem.2 fun _ =>
    (Cardinal.mk_subtype_le _).trans (by rw [mk_ulift_fin])
  have hM₂ : (boundedCompClass.{u} n).mem M₂ := inducedClass_mem.2 fun _ =>
    (Cardinal.mk_subtype_le _).trans (by rw [mk_ulift_fin]; exact_mod_cast hn)
  let v0 : ULift.{u} (Fin n) := ⟨⟨0, by omega⟩⟩
  let e₁ : M₀ ↪g M₁ :=
    { toFun := fun _ => v0
      inj' := fun _ _ _ => rfl
      map_rel_iff' := ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩ }
  let e₂ : M₀ ↪g M₂ :=
    { toFun := fun _ => ⟨0⟩
      inj' := fun _ _ _ => rfl
      map_rel_iff' := ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩ }
  rcases hap
      ⟨e₁, hM₀, hM₁, inducedClass_strong.2
        ⟨boundedComp_hereditary (inducedClass_mem.1 hM₁) _, inducedClass_mem.1 hM₁⟩⟩
      ⟨e₂, hM₀, hM₂, inducedClass_strong.2
        ⟨boundedComp_hereditary (inducedClass_mem.1 hM₂) _, inducedClass_mem.1 hM₂⟩⟩ with
    ⟨V₃, M₃, f₁, f₂, hcomm, hdisj⟩
  have hcomm0 : f₁.toEmbedding v0 = f₂.toEmbedding ⟨0⟩ := hcomm PUnit.unit
  have hd_not : ∀ i : Fin n, f₂.toEmbedding ⟨1⟩ ≠ f₁.toEmbedding ⟨i⟩ := fun i heq => by
    have hmem : f₂.toEmbedding ⟨1⟩ ∈ Set.range f₁.toEmbedding ∩ Set.range f₂.toEmbedding :=
      ⟨⟨⟨i⟩, heq.symm⟩, ⟨⟨1⟩, rfl⟩⟩
    rw [hdisj] at hmem
    rcases hmem with ⟨u, hu⟩
    have hu' : f₁.toEmbedding v0 = f₂.toEmbedding ⟨1⟩ := hu
    rw [hcomm0] at hu'
    exact absurd (f₂.toEmbedding.injective hu') (by decide)
  let C := M₃.connectedComponentMk (f₁.toEmbedding v0)
  let seq : Fin (n + 1) → V₃ := fun j =>
    if h : j.1 < n then f₁.toEmbedding ⟨⟨j.1, h⟩⟩ else f₂.toEmbedding ⟨1⟩
  have hseq_inj : Function.Injective seq := fun a b hab => by
    dsimp only [seq] at hab; split_ifs at hab with ha hb hb
    · have h : (⟨⟨a.1, ha⟩⟩ : ULift.{u} (Fin n)) = ⟨⟨b.1, hb⟩⟩ := f₁.toEmbedding.injective hab
      exact Fin.ext (Fin.mk.inj (ULift.up.inj h))
    · exact False.elim (hd_not ⟨a.1, ha⟩ hab.symm)
    · exact False.elim (hd_not ⟨b.1, hb⟩ hab)
    · exact Fin.ext (by omega)
  have hseq_mem : ∀ j : Fin (n + 1), seq j ∈ C.supp := fun j => by
    dsimp only [seq]; split_ifs with hj
    · by_cases h0 : j.1 = 0
      · rw [show (⟨⟨j.1, hj⟩⟩ : ULift (Fin n)) = v0 from congrArg ULift.up (Fin.ext h0)]; rfl
      · exact ConnectedComponent.eq.2 (f₁.toEmbedding.map_rel_iff.2
          (fun h => h0 (congrArg (fun x : ULift (Fin n) => x.down.1) h))).reachable
    · change M₃.connectedComponentMk (f₂.toEmbedding ⟨1⟩) =
        M₃.connectedComponentMk (f₁.toEmbedding v0)
      rw [hcomm0]
      exact ConnectedComponent.eq.2 (f₂.toEmbedding.map_rel_iff.2 (by decide)).reachable
  have hbad : (n + 1 : ℕ) ≤ n := by
    exact_mod_cast
      (card_le_of_fin_inj seq hseq_inj hseq_mem).trans (inducedClass_mem.1 f₁.mem_cod C)
  omega

private lemma boundedComp_two_iff_unique_neighbor {V : Type u} (G : SimpleGraph V) :
    (∀ C : G.ConnectedComponent, #C.supp ≤ 2) ↔
      ∀ v u₁ u₂ : V, G.Adj v u₁ → G.Adj v u₂ → u₁ = u₂ := by
  constructor
  · intro hG v u₁ u₂ h₁ h₂
    by_contra hne
    let seq : Fin 3 → V := ![v, u₁, u₂]
    have hinj : Function.Injective seq := fun a b hab => by
      fin_cases a <;> fin_cases b
      · rfl
      · exact False.elim (h₁.ne hab)
      · exact False.elim (h₂.ne hab)
      · exact False.elim (h₁.ne hab.symm)
      · rfl
      · exact False.elim (hne hab)
      · exact False.elim (h₂.ne hab.symm)
      · exact False.elim (hne hab.symm)
      · rfl
    have hmem : ∀ i : Fin 3, seq i ∈ (G.connectedComponentMk v).supp := fun i => by
      fin_cases i
      · exact rfl
      · exact ConnectedComponent.eq.2 h₁.symm.reachable
      · exact ConnectedComponent.eq.2 h₂.symm.reachable
    have hbad : (3 : ℕ) ≤ 2 := by
      exact_mod_cast (card_le_of_fin_inj seq hinj hmem).trans (hG (G.connectedComponentMk v))
    omega
  · intro hdeg C
    refine C.ind (fun v => ?_)
    have hinv : ∀ {a b : V}, G.Walk a b → (a = v ∨ G.Adj v a) → (b = v ∨ G.Adj v b) := by
      intro a b p; induction p with
      | nil => exact id
      | @cons a b c hadj _ ih =>
        intro ha; apply ih
        rcases ha with rfl | hva
        · exact Or.inr hadj
        · exact Or.inl (hdeg a b v hadj hva.symm)
    by_cases hex : ∃ u : V, G.Adj v u
    · rcases hex with ⟨u, hu⟩
      have hsub : (G.connectedComponentMk v).supp ⊆ ({v, u} : Set V) := fun w hw => by
        rcases (ConnectedComponent.eq.1 hw).symm with ⟨p⟩
        rcases hinv p (Or.inl rfl) with rfl | hvw
        · exact Set.mem_insert w {u}
        · exact Set.mem_insert_of_mem v (Set.mem_singleton_iff.2 (hdeg v w u hvw hu))
      calc #(G.connectedComponentMk v).supp
          ≤ #({v, u} : Set V) := Cardinal.mk_le_mk_of_subset hsub
        _ ≤ #({v} : Set V) + #({u} : Set V) := Cardinal.mk_union_le _ _
        _ = 2 := by rw [Cardinal.mk_singleton, Cardinal.mk_singleton, one_add_one_eq_two]
    · have hsub : (G.connectedComponentMk v).supp ⊆ ({v} : Set V) := fun w hw => by
        rcases (ConnectedComponent.eq.1 hw).symm with ⟨p⟩
        rcases hinv p (Or.inl rfl) with rfl | hvw
        · exact Set.mem_singleton w
        · exact False.elim (hex ⟨w, hvw⟩)
      calc #(G.connectedComponentMk v).supp
          ≤ #({v} : Set V) := Cardinal.mk_le_mk_of_subset hsub
        _ = 1 := Cardinal.mk_singleton v
        _ ≤ 2 := one_le_two

/-- Boundary counterexample for Example 3.1: `boundedCompClass n` satisfies AP whenever
`n ≤ 2`. -/
theorem hasAP_boundedCompClass_le_two {n : ℕ} (hn : n ≤ 2) :
    HasAP (boundedCompClass.{u} n) := by
  rw [hasAP_iff]
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · -- Case n = 0: empty graphs
    intro V₀ V₁ V₂ M₀ M₁ M₂ e₁ e₂
    have hempty : ∀ {W : Type u} {G : SimpleGraph W},
        (boundedCompClass.{u} 0).mem G → IsEmpty W := fun {W} {G} hG =>
      ⟨fun v => by
        have h1 : (1 : Cardinal.{u}) ≤ #(G.connectedComponentMk v).supp := by
          rw [← Cardinal.mk_singleton v]
          exact Cardinal.mk_le_mk_of_subset (Set.singleton_subset_iff.2 rfl)
        have hbad : (1 : ℕ) ≤ 0 := by
          exact_mod_cast h1.trans (inducedClass_mem.1 hG (G.connectedComponentMk v))
        omega⟩
    have _ : IsEmpty V₀ := hempty e₁.mem_dom
    have _ : IsEmpty V₁ := hempty e₁.mem_cod
    have _ : IsEmpty V₂ := hempty e₂.mem_cod
    let M₃ : SimpleGraph PEmpty.{u + 1} := ⊥
    have hM₃ : (boundedCompClass.{u} 0).mem M₃ :=
      inducedClass_mem.2 fun C => C.ind (fun v => PEmpty.elim v)
    let f₁ : M₁ ↪g M₃ :=
      { toFun := IsEmpty.elim inferInstance
        inj' := fun a => IsEmpty.elim inferInstance a
        map_rel_iff' := fun {a} => IsEmpty.elim inferInstance a }
    let f₂ : M₂ ↪g M₃ :=
      { toFun := IsEmpty.elim inferInstance
        inj' := fun a => IsEmpty.elim inferInstance a
        map_rel_iff' := fun {a} => IsEmpty.elim inferInstance a }
    exact ⟨PEmpty.{u + 1}, M₃,
      ⟨f₁, e₁.mem_cod, hM₃, inducedClass_strong.2
        ⟨boundedComp_hereditary (inducedClass_mem.1 hM₃) _, inducedClass_mem.1 hM₃⟩⟩,
      ⟨f₂, e₂.mem_cod, hM₃, inducedClass_strong.2
        ⟨boundedComp_hereditary (inducedClass_mem.1 hM₃) _, inducedClass_mem.1 hM₃⟩⟩,
      fun x => IsEmpty.elim inferInstance x⟩
  · -- Case n = 1: edgeless graphs
    intro V₀ V₁ V₂ M₀ M₁ M₂ e₁ e₂
    have hedgeless : ∀ {W : Type u} {G : SimpleGraph W},
        (boundedCompClass.{u} 1).mem G → ∀ u v : W, ¬ G.Adj u v := fun {W} {G} hG u v huv => by
      let seq : Fin 2 → W := ![u, v]
      have hinj : Function.Injective seq := fun a b hab => by
        fin_cases a <;> fin_cases b
        · rfl
        · exact False.elim (huv.ne hab)
        · exact False.elim (huv.ne hab.symm)
        · rfl
      have hmem : ∀ i : Fin 2, seq i ∈ (G.connectedComponentMk u).supp := fun i => by
        fin_cases i
        · exact rfl
        · exact ConnectedComponent.eq.2 huv.symm.reachable
      have hbad : (2 : ℕ) ≤ 1 := by
        exact_mod_cast (card_le_of_fin_inj seq hinj hmem).trans
          (inducedClass_mem.1 hG (G.connectedComponentMk u))
      omega
    have h1 := hedgeless e₁.mem_cod
    have h2 := hedgeless e₂.mem_cod
    let M₃ := amalgamGraph e₁.toEmbedding e₂.toEmbedding
    have hM₃_no : ∀ a b, ¬ M₃.Adj a b := by
      rintro (u | y₁) (v | y₂) hab
      · exact h1 u v ((amalgamGraph_adj_inl_inl _ _).1 hab)
      · rcases (amalgamGraph_adj_inl_inr _ _).1 hab with ⟨_, _, ha⟩; exact h2 _ _ ha
      · rcases (amalgamGraph_adj_inr_inl _ _).1 hab with ⟨_, _, ha⟩; exact h2 _ _ ha
      · exact h2 _ _ ((amalgamGraph_adj_inr_inr _ _).1 hab)
    have hM₃ : (boundedCompClass.{u} 1).mem M₃ := inducedClass_mem.2 fun C => C.ind fun v => by
      have hsub : (M₃.connectedComponentMk v).supp ⊆ ({v} : Set _) := fun w hw => by
        rcases (ConnectedComponent.eq.1 hw).symm with ⟨p⟩
        cases p with
        | nil => exact Set.mem_singleton v
        | cons hadj _ => exact False.elim (hM₃_no _ _ hadj)
      exact (Cardinal.mk_le_mk_of_subset hsub).trans (by rw [Cardinal.mk_singleton, Nat.cast_one])
    exact ⟨AmalgamVert V₁ e₂.toEmbedding, M₃,
      ⟨amalgamInl _ _, e₁.mem_cod, hM₃, inducedClass_strong.2
        ⟨boundedComp_hereditary (inducedClass_mem.1 hM₃) _, inducedClass_mem.1 hM₃⟩⟩,
      ⟨amalgamInr _ _, e₂.mem_cod, hM₃, inducedClass_strong.2
        ⟨boundedComp_hereditary (inducedClass_mem.1 hM₃) _, inducedClass_mem.1 hM₃⟩⟩,
      amalgam_comm _ _⟩
  · -- Case n = 2: identify competing neighbors of isolated vertices of M₀
    intro V₀ V₁ V₂ M₀ M₁ M₂ e₁ e₂
    have hdeg₁ := (boundedComp_two_iff_unique_neighbor M₁).1 (inducedClass_mem.1 e₁.mem_cod)
    have hdeg₂ := (boundedComp_two_iff_unique_neighbor M₂).1 (inducedClass_mem.1 e₂.mem_cod)
    let Match₂ : V₂ → Prop := fun y =>
      ∃ x : V₀, M₂.Adj (e₂.toEmbedding x) y ∧ ∃ u : V₁, M₁.Adj (e₁.toEmbedding x) u
    let Rem := {y : V₂ // y ∉ Set.range e₂.toEmbedding ∧ ¬ Match₂ y}
    let M₃ : SimpleGraph (V₁ ⊕ Rem) :=
      { Adj := fun a b => match a, b with
          | Sum.inl u, Sum.inl v => M₁.Adj u v
          | Sum.inr y₁, Sum.inr y₂ => M₂.Adj y₁.1 y₂.1
          | Sum.inl u, Sum.inr y => ∃ x, e₁.toEmbedding x = u ∧ M₂.Adj (e₂.toEmbedding x) y.1
          | Sum.inr y, Sum.inl u => ∃ x, e₁.toEmbedding x = u ∧ M₂.Adj y.1 (e₂.toEmbedding x)
        symm := ⟨fun a b h => by
          cases a <;> cases b
          · exact M₁.symm.symm _ _ h
          · rcases h with ⟨x, hx, ha⟩; exact ⟨x, hx, M₂.symm.symm _ _ ha⟩
          · rcases h with ⟨x, hx, ha⟩; exact ⟨x, hx, M₂.symm.symm _ _ ha⟩
          · exact M₂.symm.symm _ _ h⟩
        loopless := ⟨fun a h => by
          cases a
          · exact M₁.loopless.irrefl _ h
          · exact M₂.loopless.irrefl _ h⟩ }
    have hmatch_not_range : ∀ {y : V₂} {x : V₀} {u : V₁},
        y ∉ Set.range e₂.toEmbedding → M₂.Adj (e₂.toEmbedding x) y →
        M₁.Adj (e₁.toEmbedding x) u → u ∉ Set.range e₁.toEmbedding := by
      rintro y x u hy hxy hxu ⟨x', rfl⟩
      exact hy ⟨x',
        hdeg₂ _ _ _ (e₂.toEmbedding.map_rel_iff.2 (e₁.toEmbedding.map_rel_iff.1 hxu)) hxy⟩
    have hM₃_deg : ∀ a b₁ b₂ : V₁ ⊕ Rem, M₃.Adj a b₁ → M₃.Adj a b₂ → b₁ = b₂ := by
      rintro (u | y) (v₁ | y₁) (v₂ | y₂) h₁ h₂
      · exact congrArg Sum.inl (hdeg₁ u v₁ v₂ h₁ h₂)
      · rcases h₂ with ⟨x, rfl, hxy⟩; exact False.elim (y₂.2.2 ⟨x, hxy, v₁, h₁⟩)
      · rcases h₁ with ⟨x, rfl, hxy⟩; exact False.elim (y₁.2.2 ⟨x, hxy, v₂, h₂⟩)
      · rcases h₁ with ⟨x₁, hx₁, hxy₁⟩; rcases h₂ with ⟨x₂, hx₂, hxy₂⟩
        have hxeq : x₁ = x₂ := e₁.toEmbedding.injective (hx₁.trans hx₂.symm); subst hxeq
        exact congrArg Sum.inr (Subtype.ext (hdeg₂ _ y₁.1 y₂.1 hxy₁ hxy₂))
      · rcases h₁ with ⟨x₁, rfl, hxy₁⟩; rcases h₂ with ⟨x₂, rfl, hxy₂⟩
        rw [e₂.toEmbedding.injective (hdeg₂ y.1 _ _ hxy₁ hxy₂)]
      · rcases h₁ with ⟨x₁, _, hxy₁⟩
        exact False.elim (y₂.2.1 ⟨x₁, (hdeg₂ y.1 y₂.1 _ h₂ hxy₁).symm⟩)
      · rcases h₂ with ⟨x₂, _, hxy₂⟩
        exact False.elim (y₁.2.1 ⟨x₂, (hdeg₂ y.1 y₁.1 _ h₁ hxy₂).symm⟩)
      · exact congrArg Sum.inr (Subtype.ext (hdeg₂ y.1 y₁.1 y₂.1 h₁ h₂))
    have hM₃ : (boundedCompClass.{u} 2).mem M₃ :=
      inducedClass_mem.2 ((boundedComp_two_iff_unique_neighbor M₃).2 hM₃_deg)
    let f₁ : M₁ ↪g M₃ := { toFun := Sum.inl, inj' := Sum.inl_injective, map_rel_iff' := Iff.rfl }
    let f₂Fun : V₂ → V₁ ⊕ Rem := fun y =>
      let _ := Classical.dec (y ∈ Set.range e₂.toEmbedding)
      let _ := Classical.dec (Match₂ y)
      if h1 : y ∈ Set.range e₂.toEmbedding then Sum.inl (e₁.toEmbedding h1.choose)
      else if h2 : Match₂ y then Sum.inl h2.choose_spec.2.choose
      else Sum.inr ⟨y, h1, h2⟩
    have hf₂_eq : ∀ x : V₀, f₂Fun (e₂.toEmbedding x) = Sum.inl (e₁.toEmbedding x) := fun x => by
      dsimp only [f₂Fun]
      split_ifs with h1
      · exact congrArg (fun z => Sum.inl (e₁.toEmbedding z))
          (e₂.toEmbedding.injective h1.choose_spec)
      · exact False.elim (h1 ⟨x, rfl⟩)
      · exact False.elim (h1 ⟨x, rfl⟩)
    have hf₂_match : ∀ {y : V₂} (hy : y ∉ Set.range e₂.toEmbedding) (hm : Match₂ y),
        ∃ u : V₁, f₂Fun y = Sum.inl u ∧ u ∉ Set.range e₁.toEmbedding ∧
          ∃ x : V₀, M₂.Adj (e₂.toEmbedding x) y ∧ M₁.Adj (e₁.toEmbedding x) u := fun hy hm =>
      ⟨hm.choose_spec.2.choose,
       by dsimp only [f₂Fun]; split_ifs; rfl,
       hmatch_not_range hy hm.choose_spec.1 hm.choose_spec.2.choose_spec,
       hm.choose, hm.choose_spec.1, hm.choose_spec.2.choose_spec⟩
    have hf₂_rem : ∀ {y : V₂} (hy : y ∉ Set.range e₂.toEmbedding) (hm : ¬ Match₂ y),
        f₂Fun y = Sum.inr ⟨y, hy, hm⟩ := fun hy hm => by
      dsimp only [f₂Fun]; split_ifs; rfl
    have hf₂_adj_range : ∀ (x₁ : V₀) (y₂ : V₂),
        M₃.Adj (f₂Fun (e₂.toEmbedding x₁)) (f₂Fun y₂) ↔ M₂.Adj (e₂.toEmbedding x₁) y₂ := by
      intro x₁ y₂; rw [hf₂_eq]
      by_cases h2 : y₂ ∈ Set.range e₂.toEmbedding
      · rcases h2 with ⟨x₂, rfl⟩; rw [hf₂_eq]
        exact e₁.toEmbedding.map_rel_iff.trans e₂.toEmbedding.map_rel_iff.symm
      · by_cases hm2 : Match₂ y₂
        · rcases hf₂_match h2 hm2 with ⟨u₂, hu₂, _, x₂, hxy₂, hxu₂⟩; rw [hu₂]
          exact ⟨fun hadj => e₁.toEmbedding.injective (hdeg₁ u₂ _ _ hadj.symm hxu₂.symm) ▸ hxy₂,
            fun hadj => e₂.toEmbedding.injective (hdeg₂ y₂ _ _ hadj.symm hxy₂.symm) ▸ hxu₂⟩
        · rw [hf₂_rem h2 hm2]
          exact ⟨fun ⟨x, hx, ha⟩ => e₁.toEmbedding.injective hx ▸ ha, fun ha => ⟨x₁, rfl, ha⟩⟩
    let f₂ : M₂ ↪g M₃ :=
      { toFun := f₂Fun
        inj' := fun y₁ y₂ h => by
          by_cases h1 : y₁ ∈ Set.range e₂.toEmbedding <;>
            by_cases h2 : y₂ ∈ Set.range e₂.toEmbedding
          · rcases h1 with ⟨x₁, rfl⟩; rcases h2 with ⟨x₂, rfl⟩
            rw [hf₂_eq, hf₂_eq] at h; rw [e₁.toEmbedding.injective (Sum.inl.inj h)]
          · rcases h1 with ⟨x₁, rfl⟩; rw [hf₂_eq] at h
            by_cases hm2 : Match₂ y₂
            · rcases hf₂_match h2 hm2 with ⟨u₂, hu₂, hunot, _⟩; rw [hu₂] at h
              exact False.elim (hunot ⟨x₁, Sum.inl.inj h⟩)
            · rw [hf₂_rem h2 hm2] at h; cases h
          · rcases h2 with ⟨x₂, rfl⟩; rw [hf₂_eq] at h
            by_cases hm1 : Match₂ y₁
            · rcases hf₂_match h1 hm1 with ⟨u₁, hu₁, hunot, _⟩; rw [hu₁] at h
              exact False.elim (hunot ⟨x₂, (Sum.inl.inj h).symm⟩)
            · rw [hf₂_rem h1 hm1] at h; cases h
          · by_cases hm1 : Match₂ y₁ <;> by_cases hm2 : Match₂ y₂
            · rcases hf₂_match h1 hm1 with ⟨u₁, hu₁, _, x₁, hxy₁, hxu₁⟩
              rcases hf₂_match h2 hm2 with ⟨u₂, hu₂, _, x₂, hxy₂, hxu₂⟩
              rw [hu₁, hu₂] at h; have hueq := Sum.inl.inj h; subst hueq
              have hxeq := e₁.toEmbedding.injective (hdeg₁ u₁ _ _ hxu₁.symm hxu₂.symm); subst hxeq
              exact hdeg₂ (e₂.toEmbedding x₁) y₁ y₂ hxy₁ hxy₂
            · rcases hf₂_match h1 hm1 with ⟨_, hu₁, _⟩; rw [hu₁, hf₂_rem h2 hm2] at h; cases h
            · rcases hf₂_match h2 hm2 with ⟨_, hu₂, _⟩; rw [hf₂_rem h1 hm1, hu₂] at h; cases h
            · rw [hf₂_rem h1 hm1, hf₂_rem h2 hm2] at h; exact congrArg Subtype.val (Sum.inr.inj h)
        map_rel_iff' := fun {y₁ y₂} => by
          change M₃.Adj (f₂Fun y₁) (f₂Fun y₂) ↔ M₂.Adj y₁ y₂
          by_cases h1 : y₁ ∈ Set.range e₂.toEmbedding
          · rcases h1 with ⟨x₁, rfl⟩; exact hf₂_adj_range x₁ y₂
          · by_cases h2 : y₂ ∈ Set.range e₂.toEmbedding
            · rcases h2 with ⟨x₂, rfl⟩
              exact (M₃.adj_comm _ _).trans ((hf₂_adj_range x₂ y₁).trans (M₂.adj_comm _ _))
            · by_cases hm1 : Match₂ y₁ <;> by_cases hm2 : Match₂ y₂
              · rcases hf₂_match h1 hm1 with ⟨u₁, hu₁, _, x₁, hxy₁, hxu₁⟩
                rcases hf₂_match h2 hm2 with ⟨u₂, hu₂, hunot₂, _⟩
                rw [hu₁, hu₂]
                exact ⟨fun ha => False.elim (hunot₂ ⟨x₁, (hdeg₁ u₁ u₂ _ ha hxu₁.symm).symm⟩),
                  fun ha => False.elim (h2 ⟨x₁, (hdeg₂ y₁ y₂ _ ha hxy₁.symm).symm⟩)⟩
              · rcases hf₂_match h1 hm1 with ⟨u₁, hu₁, hunot₁, x₁, hxy₁, _⟩
                rw [hu₁, hf₂_rem h2 hm2]
                exact ⟨fun ⟨x, hx, _⟩ => False.elim (hunot₁ ⟨x, hx⟩),
                  fun ha => False.elim (h2 ⟨x₁, (hdeg₂ y₁ y₂ _ ha hxy₁.symm).symm⟩)⟩
              · rcases hf₂_match h2 hm2 with ⟨u₂, hu₂, hunot₂, x₂, hxy₂, _⟩
                rw [hf₂_rem h1 hm1, hu₂]
                exact ⟨fun ⟨x, hx, _⟩ => False.elim (hunot₂ ⟨x, hx⟩),
                  fun ha => False.elim (h1 ⟨x₂, (hdeg₂ y₂ y₁ _ ha.symm hxy₂.symm).symm⟩)⟩
              · rw [hf₂_rem h1 hm1, hf₂_rem h2 hm2] }
    exact ⟨V₁ ⊕ Rem, M₃,
      ⟨f₁, e₁.mem_cod, hM₃, inducedClass_strong.2
        ⟨boundedComp_hereditary (inducedClass_mem.1 hM₃) _, inducedClass_mem.1 hM₃⟩⟩,
      ⟨f₂, e₂.mem_cod, hM₃, inducedClass_strong.2
        ⟨boundedComp_hereditary (inducedClass_mem.1 hM₃) _, inducedClass_mem.1 hM₃⟩⟩,
      fun x => (hf₂_eq x).symm⟩

/-! ## Section 3, Example 3.2: Conditional Bounded Components (`main.tex:403–405`) -/

/-- Example 3.2 (`main.tex:403–405`): if a graph has at least `k` connected components, then
every connected component has size at most `n`. -/
def condBoundedCompPred (k n : ℕ) {V : Type u} (G : SimpleGraph V) : Prop :=
  (k : Cardinal.{u}) ≤ #G.ConnectedComponent → ∀ C : G.ConnectedComponent, #C.supp ≤ n

private lemma condBoundedCompPred_of_iso {k n : ℕ} {V W : Type u} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (hG : condBoundedCompPred.{u} k n G) :
    condBoundedCompPred.{u} k n H := by
  intro hcard C
  have hcardG : (k : Cardinal.{u}) ≤ #G.ConnectedComponent := by
    rwa [Cardinal.mk_congr (isoCompEquiv e)]
  have hsupp : #C.supp = #((isoCompEquiv e).symm C).supp := by
    have := isoCompEquiv_mk_supp e ((isoCompEquiv e).symm C)
    simpa using this
  rw [hsupp]
  exact hG hcardG _

/-- Disproof of Example 3.2 under `⊆` for `k ≥ 2`: adding an apex vertex makes the free amalgam
connected (`1 < k` components), so disjoint AP holds. -/
theorem hasDisjointAP_condBoundedComp_induced {k n : ℕ} (hk : 2 ≤ k) :
    HasDisjointAP (inducedClass (condBoundedCompPred.{u} k n)) := by
  rw [hasDisjointAP_iff]
  intro V₀ V₁ V₂ M₀ M₁ M₂ e₁ e₂
  let A := amalgamGraph e₁.toEmbedding e₂.toEmbedding
  let M₃ := graphJoin A (⊥ : SimpleGraph PUnit.{u + 1})
  let f₁ := (graphJoinInl A (⊥ : SimpleGraph PUnit.{u + 1})).comp
    (amalgamInl e₁.toEmbedding e₂.toEmbedding)
  let f₂ := (graphJoinInl A (⊥ : SimpleGraph PUnit.{u + 1})).comp
    (amalgamInr e₁.toEmbedding e₂.toEmbedding)
  have hM₃_one : #M₃.ConnectedComponent = 1 := by
    have hsub : Subsingleton M₃.ConnectedComponent :=
      ⟨fun c₁ c₂ => c₁.ind fun a => c₂.ind fun b => by
        have ha : M₃.Reachable a (Sum.inr PUnit.unit) := match a with
          | Sum.inl _ => Adj.reachable (graphJoin_adj_inl_inr (G := A) (H := ⊥))
          | Sum.inr PUnit.unit => Reachable.refl _
        have hb : M₃.Reachable b (Sum.inr PUnit.unit) := match b with
          | Sum.inl _ => Adj.reachable (graphJoin_adj_inl_inr (G := A) (H := ⊥))
          | Sum.inr PUnit.unit => Reachable.refl _
        exact ConnectedComponent.eq.2 (ha.trans hb.symm)⟩
    let c₀ := M₃.connectedComponentMk (Sum.inr PUnit.unit)
    let eqv : M₃.ConnectedComponent ≃ PUnit.{u + 1} :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => c₀
        left_inv := fun _ => hsub.allEq _ _
        right_inv := fun _ => rfl }
    exact (Cardinal.mk_congr eqv).trans Cardinal.mk_punit
  have hM₃ : condBoundedCompPred.{u} k n M₃ := fun hle => by
    rw [hM₃_one] at hle
    have hk1 : k ≤ 1 := by exact_mod_cast hle
    omega
  have hf₁_apply : ∀ v, f₁ v = Sum.inl (amalgamInl e₁.toEmbedding e₂.toEmbedding v) := fun v =>
    graphJoinInl_apply A (⊥ : SimpleGraph PUnit.{u + 1}) _
  have hf₂_apply : ∀ v, f₂ v = Sum.inl (amalgamInr e₁.toEmbedding e₂.toEmbedding v) := fun v =>
    graphJoinInl_apply A (⊥ : SimpleGraph PUnit.{u + 1}) _
  refine ⟨AmalgamVert V₁ e₂.toEmbedding ⊕ PUnit.{u + 1}, M₃,
    ⟨f₁, e₁.mem_cod, inducedClass_mem.2 hM₃, inducedClass_strong.2
      ⟨condBoundedCompPred_of_iso (embRangeIso f₁) (inducedClass_mem.1 e₁.mem_cod), hM₃⟩⟩,
    ⟨f₂, e₂.mem_cod, inducedClass_mem.2 hM₃, inducedClass_strong.2
      ⟨condBoundedCompPred_of_iso (embRangeIso f₂) (inducedClass_mem.1 e₂.mem_cod), hM₃⟩⟩,
    fun x => by
      change f₁ (e₁.toEmbedding x) = f₂ (e₂.toEmbedding x)
      rw [hf₁_apply, hf₂_apply, amalgam_comm], ?_⟩
  ext z; constructor
  · rintro ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
    change f₁ v₁ = z at hv₁
    change f₂ v₂ = z at hv₂
    rw [hf₁_apply] at hv₁
    rw [hf₂_apply] at hv₂
    cases z with
    | inr _ => cases hv₁
    | inl a =>
      have hmem : a ∈ Set.range (amalgamInl e₁.toEmbedding e₂.toEmbedding) ∩
          Set.range (amalgamInr e₁.toEmbedding e₂.toEmbedding) :=
        ⟨⟨v₁, Sum.inl.inj hv₁⟩, ⟨v₂, Sum.inl.inj hv₂⟩⟩
      rw [amalgam_disjoint] at hmem
      rcases hmem with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      change f₁ (e₁.toEmbedding x) = Sum.inl a
      rw [hf₁_apply]
      exact congrArg Sum.inl hx
  · rintro ⟨x, rfl⟩
    refine ⟨⟨e₁.toEmbedding x, rfl⟩, ⟨e₂.toEmbedding x, ?_⟩⟩
    change f₂ (e₂.toEmbedding x) = f₁ (e₁.toEmbedding x)
    rw [hf₁_apply, hf₂_apply, amalgam_comm]

/-- Sharp repair of Example 3.2 (`main.tex:403–405`): `condBoundedCompPred k n` equipped with
Definition 2.4's component-preserving strong substructure relation `⪯`. -/
def condBoundedCompClass (k n : ℕ) : GraphClass.{u} where
  mem G := condBoundedCompPred k n G
  strong G S :=
    condBoundedCompPred k n (G.induce S) ∧ condBoundedCompPred k n G ∧ CompPreservingStrong G S

/-- Sharp repair of Example 3.2: under Definition 2.4's relation `⪯`, `condBoundedCompClass k n`
fails AP whenever `1 ≤ k` and `3 ≤ n`. -/
theorem not_hasAP_condBoundedCompClass {k n : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ n) :
    ¬ HasAP (condBoundedCompClass.{u} k n) := by
  rw [hasAP_iff]; intro hap
  let B : SimpleGraph (ULift.{u} (Fin (k - 1))) := ⊥
  let P₃ : SimpleGraph (ULift.{u} (Fin 3)) :=
    { Adj := fun a b =>
        (a.down.1 = 0 ∧ b.down.1 = 1) ∨ (a.down.1 = 1 ∧ b.down.1 = 0) ∨
        (a.down.1 = 0 ∧ b.down.1 = 2) ∨ (a.down.1 = 2 ∧ b.down.1 = 0)
      symm := ⟨fun _ _ h => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h2, h1⟩)
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))⟩
      loopless := ⟨fun a h => by rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩ }
  let M₀ := B ⊕g (⊤ : SimpleGraph (ULift.{u} (Fin 2)))
  let M₁ := B ⊕g (⊤ : SimpleGraph (ULift.{u} (Fin n)))
  let M₂ := B ⊕g P₃
  let e₁ : M₀ ↪g M₁ :=
    { toFun := Sum.map id (fun j => ⟨⟨j.down.1, lt_of_lt_of_le j.down.2 (by omega)⟩⟩)
      inj' := by
        rintro (a | a) (b | b) h
        · exact congrArg Sum.inl (Sum.inl.inj h)
        · cases h
        · cases h
        · exact congrArg Sum.inr (ULift.ext (Fin.ext (Fin.mk.inj (ULift.up.inj (Sum.inr.inj h)))))
      map_rel_iff' := by
        rintro (a | a) (b | b)
        · exact Iff.rfl
        · exact Iff.rfl
        · exact Iff.rfl
        · change (⟨⟨a.down.1, _⟩⟩ : ULift.{u} (Fin n)) ≠ ⟨⟨b.down.1, _⟩⟩ ↔ a ≠ b
          exact ⟨fun h hab => h (by subst hab; rfl),
            fun h hab => h (ULift.ext (Fin.ext (Fin.mk.inj (ULift.up.inj hab))))⟩ }
  let e₂ : M₀ ↪g M₂ :=
    { toFun := Sum.map id (fun j => ⟨⟨j.down.1, lt_trans j.down.2 (by decide)⟩⟩)
      inj' := by
        rintro (a | a) (b | b) h
        · exact congrArg Sum.inl (Sum.inl.inj h)
        · cases h
        · cases h
        · exact congrArg Sum.inr (ULift.ext (Fin.ext (Fin.mk.inj (ULift.up.inj (Sum.inr.inj h)))))
      map_rel_iff' := by
        rintro (a | a) (b | b)
        · exact Iff.rfl
        · exact Iff.rfl
        · exact Iff.rfl
        · change P₃.Adj ⟨⟨a.down.1, _⟩⟩ ⟨⟨b.down.1, _⟩⟩ ↔ a ≠ b
          have ha := a.down.2; have hb := b.down.2
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) h <;> subst h <;> omega
          · intro hne
            have hv : a.down.1 ≠ b.down.1 := fun h => hne (ULift.ext (Fin.ext h))
            dsimp only [P₃]
            omega }
  have hcomp_bound : ∀ {m : ℕ} (G : SimpleGraph (ULift.{u} (Fin m))), m ≤ n →
      condBoundedCompPred.{u} k n (B ⊕g G) := fun {m} G hm _ C => C.ind fun v => by
    cases v with
    | inl i =>
      have hsub : ((B ⊕g G).connectedComponentMk (Sum.inl i)).supp ⊆ {Sum.inl i} := fun w hw => by
        rcases (ConnectedComponent.eq.1 hw).symm with ⟨p⟩
        cases p with
        | nil => exact Set.mem_singleton _
        | @cons _ u _ hadj _ => cases u <;> simp [B] at hadj
      exact (Cardinal.mk_le_mk_of_subset hsub).trans
        (by rw [Cardinal.mk_singleton]; exact_mod_cast (by omega : 1 ≤ n))
    | inr j =>
      have hsub : ((B ⊕g G).connectedComponentMk (Sum.inr j)).supp ⊆ Set.range Sum.inr := by
        intro w hw
        cases w with
        | inr y => exact ⟨y, rfl⟩
        | inl i =>
          rcases ConnectedComponent.eq.1 hw with ⟨p⟩
          cases p with
          | @cons _ u _ hadj _ => cases u <;> simp [B] at hadj
      exact (Cardinal.mk_le_mk_of_subset hsub).trans
        (Cardinal.mk_range_le.trans (by rw [mk_ulift_fin]; exact_mod_cast hm))
  have hM₀ : condBoundedCompPred.{u} k n M₀ := hcomp_bound ⊤ (by omega)
  have hM₁ : condBoundedCompPred.{u} k n M₁ := hcomp_bound ⊤ le_rfl
  have hM₂ : condBoundedCompPred.{u} k n M₂ := hcomp_bound P₃ hn
  have hstrong₁ : CompPreservingStrong M₁ (Set.range e₁) := compPreservingStrong_iff.2
    ⟨fun x hx => match x with
       | Sum.inl i => absurd ⟨Sum.inl i, rfl⟩ hx
       | Sum.inr j => ⟨e₁ (Sum.inr ⟨0⟩), ⟨Sum.inr ⟨0⟩, rfl⟩,
           if hj : j.down.1 = 0 then
             (show Sum.inr j = e₁ (Sum.inr ⟨0⟩) from congrArg Sum.inr (ULift.ext (Fin.ext hj))) ▸
               Reachable.refl _
           else Adj.reachable (fun h => hj (congrArg (fun x : ULift (Fin n) => x.down.1) h))⟩,
     compNonMergingStrong_iff.1 ((compNonMerging_of_emb e₁).2 fun a b hr => by
       let φ : ULift.{u} (Fin (k - 1)) ⊕ ULift.{u} (Fin n) → Option (Fin (k - 1)) :=
         Sum.elim (fun i => some i.down) (fun _ => none)
       have hφ : ∀ {u v}, M₁.Adj u v → φ u = φ v := by
         rintro (u | u) (v | v) h <;> simp [M₁, B] at h; rfl
       have heq := reachable_eq_of_const_on_adj φ hφ hr
       cases a <;> cases b
       · rename_i x y
         change some x.down = some y.down at heq
         have hxy : x = y := ULift.ext (Option.some.inj heq)
         rw [hxy]
       · change some _ = none at heq; cases heq
       · change none = some _ at heq; cases heq
       · rename_i x y
         exact if hxy : x = y then hxy ▸ Reachable.refl _ else Adj.reachable hxy)⟩
  have hstrong₂ : CompPreservingStrong M₂ (Set.range e₂) := compPreservingStrong_iff.2
    ⟨fun x hx => match x with
       | Sum.inl i => absurd ⟨Sum.inl i, rfl⟩ hx
       | Sum.inr j => ⟨e₂ (Sum.inr ⟨0⟩), ⟨Sum.inr ⟨0⟩, rfl⟩, by
           have hj : j.down.1 = 0 ∨ j.down.1 = 1 ∨ j.down.1 = 2 := by have := j.down.2; omega
           rcases hj with h0 | h1 | h2
           · exact (show Sum.inr j = e₂ (Sum.inr ⟨0⟩) from
               congrArg Sum.inr (ULift.ext (Fin.ext h0))) ▸ Reachable.refl _
           · exact Adj.reachable (Or.inr (Or.inl ⟨h1, rfl⟩))
           · exact Adj.reachable (Or.inr (Or.inr (Or.inr ⟨h2, rfl⟩)))⟩,
     compNonMergingStrong_iff.1 ((compNonMerging_of_emb e₂).2 fun a b hr => by
       let φ : ULift.{u} (Fin (k - 1)) ⊕ ULift.{u} (Fin 3) → Option (Fin (k - 1)) :=
         Sum.elim (fun i => some i.down) (fun _ => none)
       have hφ : ∀ {u v}, M₂.Adj u v → φ u = φ v := by
         rintro (u | u) (v | v) h <;> simp [M₂, B] at h; rfl
       have heq := reachable_eq_of_const_on_adj φ hφ hr
       cases a <;> cases b
       · rename_i x y
         change some x.down = some y.down at heq
         have hxy : x = y := ULift.ext (Option.some.inj heq)
         rw [hxy]
       · change some _ = none at heq; cases heq
       · change none = some _ at heq; cases heq
       · rename_i x y
         exact if hxy : x = y then hxy ▸ Reachable.refl _ else Adj.reachable hxy)⟩
  rcases hap ⟨e₁, hM₀, hM₁, ⟨condBoundedCompPred_of_iso (embRangeIso e₁) hM₀, hM₁, hstrong₁⟩⟩
      ⟨e₂, hM₀, hM₂, ⟨condBoundedCompPred_of_iso (embRangeIso e₂) hM₀, hM₂, hstrong₂⟩⟩ with
    ⟨V₃, M₃, f₁, f₂, hcomm⟩
  have hM₁_comps : (k : Cardinal.{u}) ≤ #M₁.ConnectedComponent := by
    let φ : ULift.{u} (Fin (k - 1)) ⊕ ULift.{u} (Fin n) → Option (Fin (k - 1)) :=
      Sum.elim (fun i => some i.down) (fun _ => none)
    have hφ : ∀ {u v}, M₁.Adj u v → φ u = φ v := by
      rintro (u | u) (v | v) h <;> simp [M₁, B] at h; rfl
    let inj : Option (Fin (k - 1)) → M₁.ConnectedComponent :=
      Option.elim' (M₁.connectedComponentMk (Sum.inr ⟨⟨0, by omega⟩⟩))
        (fun i => M₁.connectedComponentMk (Sum.inl ⟨i⟩))
    have hinj : Function.Injective inj := fun a b hab => by
      cases a <;> cases b <;> dsimp only [inj, Option.elim'] at hab
      · rfl
      · have h := reachable_eq_of_const_on_adj φ hφ (ConnectedComponent.eq.1 hab); simp [φ] at h
      · have h := reachable_eq_of_const_on_adj φ hφ (ConnectedComponent.eq.1 hab); simp [φ] at h
      · have h := reachable_eq_of_const_on_adj φ hφ (ConnectedComponent.eq.1 hab); simpa [φ] using h
    calc (k : Cardinal.{u}) = ((k - 1 + 1 : ℕ) : Cardinal.{u}) := by congr 1; omega
      _ = #(ULift.{u} (Option (Fin (k - 1)))) := by
          rw [Cardinal.mk_uLift, Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin,
            Cardinal.lift_natCast]
      _ ≤ #M₁.ConnectedComponent :=
          Cardinal.mk_le_of_injective
            (f := fun x : ULift.{u} (Option (Fin (k - 1))) => inj x.down)
            (fun ⟨_⟩ ⟨_⟩ h => congrArg ULift.up (hinj h))
  have hM₃_comps : (k : Cardinal.{u}) ≤ #M₃.ConnectedComponent := by
    rwa [← Cardinal.mk_congr
      (compPreservingCompEquiv f₁.toEmbedding f₁.strong_range.2.2)]
  let v0 : ULift.{u} (Fin (k - 1)) ⊕ ULift.{u} (Fin n) := Sum.inr ⟨⟨0, by omega⟩⟩
  let v1 : ULift.{u} (Fin (k - 1)) ⊕ ULift.{u} (Fin n) := Sum.inr ⟨⟨1, by omega⟩⟩
  let d : ULift.{u} (Fin (k - 1)) ⊕ ULift.{u} (Fin 3) := Sum.inr ⟨⟨2, by decide⟩⟩
  have hcomm0 : f₁.toEmbedding v0 = f₂.toEmbedding (Sum.inr ⟨0⟩) := hcomm (Sum.inr ⟨0⟩)
  have hcomm1 : f₁.toEmbedding v1 = f₂.toEmbedding (Sum.inr ⟨1⟩) := hcomm (Sum.inr ⟨1⟩)
  have hd_not : ∀ j : Fin n, f₂.toEmbedding d ≠ f₁.toEmbedding (Sum.inr ⟨j⟩) := fun j heq => by
    by_cases hj0 : j.1 = 0
    · rw [show Sum.inr ⟨j⟩ = v0 from congrArg Sum.inr (ULift.ext (Fin.ext hj0)), hcomm0] at heq
      have h := f₂.toEmbedding.injective heq; simp [d] at h
    · by_cases hj1 : j.1 = 1
      · rw [show Sum.inr ⟨j⟩ = v1 from congrArg Sum.inr (ULift.ext (Fin.ext hj1)), hcomm1] at heq
        have h := f₂.toEmbedding.injective heq; simp [d] at h
      · have hadj1 : M₁.Adj (Sum.inr ⟨j⟩) v1 :=
          fun h => hj1 (congrArg (fun x : ULift (Fin n) => x.down.1) h)
        have hadj2 : M₂.Adj d (Sum.inr ⟨1⟩) := f₂.toEmbedding.map_rel_iff.1
          (by rw [heq, ← hcomm1]; exact f₁.toEmbedding.map_rel_iff.2 hadj1)
        simp [M₂, P₃, d] at hadj2
  let C := M₃.connectedComponentMk (f₁.toEmbedding v0)
  let seq : Fin (n + 1) → V₃ := fun j =>
    if h : j.1 < n then f₁.toEmbedding (Sum.inr ⟨⟨j.1, h⟩⟩) else f₂.toEmbedding d
  have hseq_inj : Function.Injective seq := fun a b hab => by
    dsimp only [seq] at hab; split_ifs at hab with ha hb hb
    · have h := f₁.toEmbedding.injective hab; exact Fin.ext (by simpa using h)
    · exact False.elim (hd_not ⟨a.1, ha⟩ hab.symm)
    · exact False.elim (hd_not ⟨b.1, hb⟩ hab)
    · exact Fin.ext (by omega)
  have hseq_mem : ∀ j : Fin (n + 1), seq j ∈ C.supp := fun j => by
    dsimp only [seq]; split_ifs with hj
    · by_cases h0 : j.1 = 0
      · rw [show Sum.inr ⟨⟨j.1, hj⟩⟩ = v0 from congrArg Sum.inr (ULift.ext (Fin.ext h0))]; rfl
      · exact ConnectedComponent.eq.2 (f₁.toEmbedding.map_rel_iff.2
          (show M₁.Adj (Sum.inr ⟨⟨j.1, hj⟩⟩) v0 from
            fun h => h0 (congrArg (fun x : ULift (Fin n) => x.down.1) h))).reachable
    · change M₃.connectedComponentMk (f₂.toEmbedding d) =
        M₃.connectedComponentMk (f₁.toEmbedding v0)
      rw [hcomm0]
      exact ConnectedComponent.eq.2 (f₂.toEmbedding.map_rel_iff.2
        (show M₂.Adj d (Sum.inr ⟨0⟩) from Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))).reachable
  have hbad : (n + 1 : ℕ) ≤ n := by
    exact_mod_cast (card_le_of_fin_inj seq hseq_inj hseq_mem).trans (f₁.mem_cod hM₃_comps C)
  omega

/-! ## Section 3, Example 3.3: Forbidding All Three Graphs (`main.tex:408–410`) -/

/-- Example 3.3 (`main.tex:408–410`): the class `(K, ⊆)` of graphs into which at least one of
three fixed graphs `G₀, G₁, G₂` does not embed. -/
def forbidAllThreeClass (G₀ G₁ G₂ : GraphModel.{u}) : GraphClass.{u} :=
  inducedClass (fun G =>
    IsEmpty (G₀.graph ↪g G) ∨ IsEmpty (G₁.graph ↪g G) ∨ IsEmpty (G₂.graph ↪g G))

/-- Boundary counterexample for Example 3.3: for `K₁ ↪g K₂ ↪g K₃`, `forbidAllThreeClass` reduces
to triangle-free graphs and satisfies AP. -/
theorem hasAP_forbidAllThree_chain :
    HasAP (forbidAllThreeClass.{u}
      ⟨PUnit.{u + 1}, ⊤⟩ ⟨ULift.{u} (Fin 2), ⊤⟩ ⟨ULift.{u} (Fin 3), ⊤⟩) := by
  let K₁ : GraphModel.{u} := ⟨PUnit.{u + 1}, ⊤⟩
  let K₂ : GraphModel.{u} := ⟨ULift.{u} (Fin 2), ⊤⟩
  let K₃ : GraphModel.{u} := ⟨ULift.{u} (Fin 3), ⊤⟩
  let h13 : K₁.graph ↪g K₃.graph :=
    { toFun := fun _ => ⟨0⟩
      inj' := fun _ _ _ => rfl
      map_rel_iff' := ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩ }
  let h23 : K₂.graph ↪g K₃.graph :=
    { toFun := fun x => ⟨⟨x.down.1, lt_trans x.down.2 (by decide)⟩⟩
      inj' := fun ⟨_⟩ ⟨_⟩ h => congrArg ULift.up (Fin.ext (Fin.mk.inj (ULift.up.inj h)))
      map_rel_iff' := fun {a b} =>
        ⟨fun h hab => h (by subst hab; rfl), fun h hab => h (by
          cases a; cases b; exact congrArg ULift.up (Fin.ext (Fin.mk.inj (ULift.up.inj hab))))⟩ }
  have hmem_iff : ∀ {V : Type u} (G : SimpleGraph V),
      (forbidAllThreeClass K₁ K₂ K₃).mem G ↔ IsEmpty (K₃.graph ↪g G) := fun G => by
    rw [forbidAllThreeClass, inducedClass_mem]
    exact ⟨fun h => match h with
      | Or.inl h1 => ⟨fun f => h1.false (f.comp h13)⟩
      | Or.inr (Or.inl h2) => ⟨fun f => h2.false (f.comp h23)⟩
      | Or.inr (Or.inr h3) => h3, fun h3 => Or.inr (Or.inr h3)⟩
  rw [hasAP_iff]; intro V₀ V₁ V₂ M₀ M₁ M₂ e₁ e₂
  let M₃ := amalgamGraph e₁.toEmbedding e₂.toEmbedding
  have hM₁ := (hmem_iff M₁).1 e₁.mem_cod
  have hM₂ := (hmem_iff M₂).1 e₂.mem_cod
  have hM₃ : IsEmpty (K₃.graph ↪g M₃) := ⟨fun f => by
    by_cases h1 : ∀ i, f i ∈ Set.range (amalgamInl e₁.toEmbedding e₂.toEmbedding)
    · exact hM₁.false
        { toFun := fun i => (h1 i).choose
          inj' := fun a b hab => by
            dsimp only at hab
            exact f.injective (by rw [← (h1 a).choose_spec, ← (h1 b).choose_spec, hab])
          map_rel_iff' := fun {a b} => by
            change M₁.Adj (h1 a).choose (h1 b).choose ↔ K₃.graph.Adj a b
            rw [← (amalgamInl e₁.toEmbedding e₂.toEmbedding).map_rel_iff,
              (h1 a).choose_spec, (h1 b).choose_spec, f.map_rel_iff] }
    · push Not at h1; rcases h1 with ⟨i₀, hi₀⟩
      have h2 : ∀ i, f i ∈ Set.range (amalgamInr e₁.toEmbedding e₂.toEmbedding) := fun i => by
        cases hfi : f i with
        | inr y => exact ⟨y.1, amalgamInr_apply_notMem _ _ y.2⟩
        | inl u =>
          have hne : i ≠ i₀ := fun h =>
            hi₀ ⟨u, (amalgamInl_apply e₁.toEmbedding e₂.toEmbedding u).trans (h ▸ hfi.symm)⟩
          have hadj : M₃.Adj (f i) (f i₀) := f.map_rel_iff.2 hne
          cases hfi0 : f i₀ with
          | inl v =>
            exact False.elim
              (hi₀ ⟨v, (amalgamInl_apply e₁.toEmbedding e₂.toEmbedding v).trans hfi0.symm⟩)
          | inr y =>
            rw [hfi, hfi0, amalgamGraph_adj_inl_inr] at hadj
            rcases hadj with ⟨x, rfl, _⟩
            exact ⟨e₂.toEmbedding x,
              (amalgam_comm e₁.toEmbedding e₂.toEmbedding x).symm.trans
                (amalgamInl_apply e₁.toEmbedding e₂.toEmbedding (e₁.toEmbedding x))⟩
      exact hM₂.false
        { toFun := fun i => (h2 i).choose
          inj' := fun a b hab => by
            dsimp only at hab
            exact f.injective (by rw [← (h2 a).choose_spec, ← (h2 b).choose_spec, hab])
          map_rel_iff' := fun {a b} => by
            change M₂.Adj (h2 a).choose (h2 b).choose ↔ K₃.graph.Adj a b
            rw [← (amalgamInr e₁.toEmbedding e₂.toEmbedding).map_rel_iff,
              (h2 a).choose_spec, (h2 b).choose_spec, f.map_rel_iff] }⟩
  have hM₃_mem := (hmem_iff M₃).2 hM₃
  have hhered : ∀ S, (forbidAllThreeClass K₁ K₂ K₃).mem (M₃.induce S) := fun S =>
    (hmem_iff _).2 ⟨fun f => hM₃.false ((induceEmb M₃ S).comp f)⟩
  exact ⟨AmalgamVert V₁ e₂.toEmbedding, M₃,
    ⟨amalgamInl _ _, e₁.mem_cod, hM₃_mem, inducedClass_strong.2 ⟨inducedClass_mem.1 (hhered _),
      inducedClass_mem.1 hM₃_mem⟩⟩,
    ⟨amalgamInr _ _, e₂.mem_cod, hM₃_mem, inducedClass_strong.2 ⟨inducedClass_mem.1 (hhered _),
      inducedClass_mem.1 hM₃_mem⟩⟩,
    amalgam_comm _ _⟩

/-- Sharp theorem for Example 3.3: `forbidAllThreeClass G₀ G₁ G₂` fails AP whenever there exist
models `M₀, M₁, M₂` in the class with `M₀ ↪g M₁`, `M₀ ↪g M₂`, `G₀ ↪g M₀`, `G₁ ↪g M₁`, and
`G₂ ↪g M₂`. -/
theorem not_hasAP_forbidAllThree {G₀ G₁ G₂ : GraphModel.{u}}
    {V₀ V₁ V₂ : Type u} {M₀ : SimpleGraph V₀} {M₁ : SimpleGraph V₁} {M₂ : SimpleGraph V₂}
    (hM₀ : (forbidAllThreeClass G₀ G₁ G₂).mem M₀)
    (hM₁ : (forbidAllThreeClass G₀ G₁ G₂).mem M₁)
    (hM₂ : (forbidAllThreeClass G₀ G₁ G₂).mem M₂)
    (e₁ : M₀ ↪g M₁) (e₂ : M₀ ↪g M₂)
    (h₀ : G₀.graph ↪g M₀) (h₁ : G₁.graph ↪g M₁) (h₂ : G₂.graph ↪g M₂) :
    ¬ HasAP (forbidAllThreeClass G₀ G₁ G₂) := by
  rw [hasAP_iff]; intro hap
  have hhered : ∀ {V : Type u} {G : SimpleGraph V} (S : Set V),
      (forbidAllThreeClass G₀ G₁ G₂).mem G → (forbidAllThreeClass G₀ G₁ G₂).mem (G.induce S) := by
    intro V G S hG; rw [forbidAllThreeClass, inducedClass_mem] at hG ⊢
    rcases hG with ha | hb | hc
    · exact Or.inl ⟨fun f => ha.false ((induceEmb G S).comp f)⟩
    · exact Or.inr (Or.inl ⟨fun f => hb.false ((induceEmb G S).comp f)⟩)
    · exact Or.inr (Or.inr ⟨fun f => hc.false ((induceEmb G S).comp f)⟩)
  rcases hap ⟨e₁, hM₀, hM₁, inducedClass_strong.2
      ⟨inducedClass_mem.1 (hhered _ hM₁), inducedClass_mem.1 hM₁⟩⟩
      ⟨e₂, hM₀, hM₂, inducedClass_strong.2
      ⟨inducedClass_mem.1 (hhered _ hM₂), inducedClass_mem.1 hM₂⟩⟩ with ⟨_, _, f₁, f₂, _⟩
  rcases inducedClass_mem.1 f₁.mem_cod with ha | hb | hc
  · exact ha.false ((f₁.toEmbedding.comp e₁).comp h₀)
  · exact hb.false (f₁.toEmbedding.comp h₁)
  · exact hc.false (f₂.toEmbedding.comp h₂)

private lemma emb_sum_of_connected {V W₁ W₂ : Type u} {G : SimpleGraph V}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hconn : G.Connected) (f : G ↪g (H₁ ⊕g H₂)) :
    Nonempty (G ↪g H₁) ∨ Nonempty (G ↪g H₂) := by
  let _ : Nonempty V := hconn.nonempty
  let v₀ : V := Classical.arbitrary V
  let φ : W₁ ⊕ W₂ → Bool := Sum.elim (fun _ => true) (fun _ => false)
  have hφ : ∀ {a b}, (H₁ ⊕g H₂).Adj a b → φ a = φ b := by
    rintro (a | a) (b | b) h <;> simp at h <;> rfl
  cases hv : f v₀ with
  | inl _ =>
    have hall : ∀ v, ∃ w, f v = Sum.inl w := fun v => by
      have heq : φ (f v₀) = φ (f v) :=
        reachable_eq_of_const_on_adj φ hφ ((hconn.preconnected v₀ v).map f.toHom)
      rw [hv] at heq
      cases hfv : f v with
      | inl w => exact ⟨w, rfl⟩
      | inr _ => rw [hfv] at heq; cases heq
    exact Or.inl
      ⟨{ toFun := fun v => (hall v).choose
         inj' := fun a b h => by
           dsimp only at h
           exact f.injective (by rw [(hall a).choose_spec, (hall b).choose_spec, h])
         map_rel_iff' := fun {a b} => by
           rw [← f.map_rel_iff, (hall a).choose_spec, (hall b).choose_spec]; rfl }⟩
  | inr _ =>
    have hall : ∀ v, ∃ w, f v = Sum.inr w := fun v => by
      have heq : φ (f v₀) = φ (f v) :=
        reachable_eq_of_const_on_adj φ hφ ((hconn.preconnected v₀ v).map f.toHom)
      rw [hv] at heq
      cases hfv : f v with
      | inl _ => rw [hfv] at heq; cases heq
      | inr w => exact ⟨w, rfl⟩
    exact Or.inr
      ⟨{ toFun := fun v => (hall v).choose
         inj' := fun a b h => by
           dsimp only at h
           exact f.injective (by rw [(hall a).choose_spec, (hall b).choose_spec, h])
         map_rel_iff' := fun {a b} => by
           rw [← f.map_rel_iff, (hall a).choose_spec, (hall b).choose_spec]; rfl }⟩

/-- Corollary for Example 3.3: if `G₁, G₂` are connected and `G₀, G₁, G₂` are pairwise
non-embeddable, then `forbidAllThreeClass G₀ G₁ G₂` fails AP. -/
theorem not_hasAP_forbidAllThree_of_connected {G₀ G₁ G₂ : GraphModel.{u}}
    (hconn₁ : G₁.graph.Connected) (hconn₂ : G₂.graph.Connected)
    (h10 : IsEmpty (G₁.graph ↪g G₀.graph)) (h20 : IsEmpty (G₂.graph ↪g G₀.graph))
    (h21 : IsEmpty (G₂.graph ↪g G₁.graph)) (h12 : IsEmpty (G₁.graph ↪g G₂.graph)) :
    ¬ HasAP (forbidAllThreeClass G₀ G₁ G₂) :=
  not_hasAP_forbidAllThree
    (inducedClass_mem.2 (Or.inr (Or.inl h10)))
    (inducedClass_mem.2 (Or.inr (Or.inr ⟨fun f =>
      (emb_sum_of_connected hconn₂ f).elim
        (fun ⟨f₀⟩ => h20.false f₀) (fun ⟨f₁⟩ => h21.false f₁)⟩)))
    (inducedClass_mem.2 (Or.inr (Or.inl ⟨fun f =>
      (emb_sum_of_connected hconn₁ f).elim
        (fun ⟨f₀⟩ => h10.false f₀) (fun ⟨f₂⟩ => h12.false f₂)⟩)))
    (sumInlEmb G₀.graph G₁.graph) (sumInlEmb G₀.graph G₂.graph)
    (RelEmbedding.refl _) (sumInrEmb G₀.graph G₁.graph) (sumInrEmb G₀.graph G₂.graph)

/-- Concrete witness for Example 3.3: `(K₃, C₄, P₄)` yields a `forbidAllThreeClass` failing AP. -/
theorem exists_triple_not_hasAP_forbidAllThree :
    ∃ G₀ G₁ G₂ : GraphModel.{u}, ¬ HasAP (forbidAllThreeClass G₀ G₁ G₂) := by
  let K₃ : SimpleGraph (ULift.{u} (Fin 3)) := ⊤
  let C₄ : SimpleGraph (ULift.{u} (Fin 4)) :=
    { Adj := fun a b => (a.down.1 + 1) % 4 = b.down.1 ∨ (b.down.1 + 1) % 4 = a.down.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => by have := a.down.2; rcases h with h | h <;> omega⟩ }
  let P₄ : SimpleGraph (ULift.{u} (Fin 4)) :=
    { Adj := fun a b => a.down.1 + 1 = b.down.1 ∨ b.down.1 + 1 = a.down.1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun a h => by rcases h with h | h <;> omega⟩ }
  have hconnC4 : C₄.Connected := ⟨fun a b => by
    have h0 : ∀ x : ULift.{u} (Fin 4), C₄.Reachable ⟨0⟩ x := fun ⟨x⟩ => by
      fin_cases x
      · exact Reachable.refl _
      · exact Adj.reachable (Or.inl rfl)
      · exact (Adj.reachable (Or.inl rfl : C₄.Adj ⟨0⟩ ⟨1⟩)).trans
          (Adj.reachable (Or.inl rfl : C₄.Adj ⟨1⟩ ⟨2⟩))
      · exact Adj.reachable (Or.inr rfl)
    exact (h0 a).symm.trans (h0 b)⟩
  have hconnP4 : P₄.Connected := ⟨fun a b => by
    have h0 : ∀ x : ULift.{u} (Fin 4), P₄.Reachable ⟨0⟩ x := fun ⟨x⟩ => by
      fin_cases x
      · exact Reachable.refl _
      · exact Adj.reachable (Or.inl rfl)
      · exact (Adj.reachable (Or.inl rfl : P₄.Adj ⟨0⟩ ⟨1⟩)).trans
          (Adj.reachable (Or.inl rfl : P₄.Adj ⟨1⟩ ⟨2⟩))
      · exact ((Adj.reachable (Or.inl rfl : P₄.Adj ⟨0⟩ ⟨1⟩)).trans
          (Adj.reachable (Or.inl rfl : P₄.Adj ⟨1⟩ ⟨2⟩))).trans
          (Adj.reachable (Or.inl rfl : P₄.Adj ⟨2⟩ ⟨3⟩))
    exact (h0 a).symm.trans (h0 b)⟩
  have hcard_no : ∀ (f : ULift.{u} (Fin 4) → ULift.{u} (Fin 3)), ¬ Function.Injective f :=
    fun f hinj => by
      have h := Fintype.card_le_of_injective (fun x : Fin 4 => (f ⟨x⟩).down)
        (fun _ _ hab => ULift.up.inj (hinj (ULift.ext hab)))
      simp at h
  have hC4_deg2 : ∀ v : ULift.{u} (Fin 4),
      ∃ u₁ u₂ : ULift.{u} (Fin 4), u₁ ≠ u₂ ∧ C₄.Adj v u₁ ∧ C₄.Adj v u₂ := fun ⟨v⟩ => by
    fin_cases v
    · exact ⟨⟨1⟩, ⟨3⟩, by decide, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨⟨0⟩, ⟨2⟩, by decide, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨⟨1⟩, ⟨3⟩, by decide, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨⟨0⟩, ⟨2⟩, by decide, Or.inl rfl, Or.inr rfl⟩
  have hP4_deg1 : ∀ u₁ u₂ : ULift.{u} (Fin 4), P₄.Adj ⟨0⟩ u₁ → P₄.Adj ⟨0⟩ u₂ → u₁ = u₂ := by
    rintro ⟨u₁⟩ ⟨u₂⟩ h₁ h₂
    have hu1 : u₁.1 = 1 := by rcases h₁ with h | h <;> simp at h; omega
    have hu2 : u₂.1 = 1 := by rcases h₂ with h | h <;> simp at h; omega
    exact congrArg ULift.up (Fin.ext (hu1.trans hu2.symm))
  have h12 : IsEmpty (C₄ ↪g P₄) := ⟨fun f => by
    have hbij : Function.Bijective (fun x : Fin 4 => (f ⟨x⟩).down) :=
      Finite.injective_iff_bijective.1 (fun _ _ h => ULift.up.inj (f.injective (ULift.ext h)))
    rcases hbij.2 0 with ⟨x, hx⟩
    have hfx : f ⟨x⟩ = ⟨0⟩ := ULift.ext hx
    rcases hC4_deg2 ⟨x⟩ with ⟨u₁, u₂, hne, ha₁, ha₂⟩
    exact hne (f.injective
      (hP4_deg1 _ _ (hfx ▸ f.map_rel_iff.2 ha₁) (hfx ▸ f.map_rel_iff.2 ha₂)))⟩
  have h21 : IsEmpty (P₄ ↪g C₄) := ⟨fun f => by
    have hbij : Function.Bijective (fun x : Fin 4 => (f ⟨x⟩).down) :=
      Finite.injective_iff_bijective.1 (fun _ _ h => ULift.up.inj (f.injective (ULift.ext h)))
    rcases hC4_deg2 (f ⟨0⟩) with ⟨u₁, u₂, hne, ha₁, ha₂⟩
    rcases hbij.2 u₁.down with ⟨x₁, hx₁⟩
    rcases hbij.2 u₂.down with ⟨x₂, hx₂⟩
    have hfx₁ : f ⟨x₁⟩ = u₁ := ULift.ext hx₁
    have hfx₂ : f ⟨x₂⟩ = u₂ := ULift.ext hx₂
    have heq := hP4_deg1 ⟨x₁⟩ ⟨x₂⟩
      (f.map_rel_iff.1 (hfx₁.symm ▸ ha₁)) (f.map_rel_iff.1 (hfx₂.symm ▸ ha₂))
    exact hne (by rw [← hfx₁, ← hfx₂, heq])⟩
  exact ⟨⟨ULift.{u} (Fin 3), K₃⟩, ⟨ULift.{u} (Fin 4), C₄⟩, ⟨ULift.{u} (Fin 4), P₄⟩,
    not_hasAP_forbidAllThree_of_connected hconnC4 hconnP4
      ⟨fun f => hcard_no f f.injective⟩ ⟨fun f => hcard_no f f.injective⟩ h21 h12⟩

/-! ## Section 3, Example 3.4: Infinitely Many Components (`main.tex:413–415`) -/

/-- Example 3.4 (`main.tex:413–415`): the class `(K, ⊆)` of graphs `G` such that if `G` has
infinitely many connected components then every connected component has size at most `n`. -/
def infCompBoundedClass (n : ℕ) : GraphClass.{u} :=
  inducedClass (fun G => Infinite G.ConnectedComponent → ∀ C : G.ConnectedComponent, #C.supp ≤ n)

/-- Example 3.4 (`main.tex:413–415`): `infCompBoundedClass n` fails Tarski–Vaught closure
under unions of increasing chains. -/
theorem not_tarskiVaughtUnion_infCompBoundedClass (n : ℕ) :
    ¬ TarskiVaughtUnion (infCompBoundedClass.{u} n) := by
  rw [tarskiVaughtUnion_iff]; intro htv
  let V := ULift.{u} (Fin (n + 1)) ⊕ ULift.{u} ℕ
  let N : SimpleGraph V :=
    (⊤ : SimpleGraph (ULift.{u} (Fin (n + 1)))) ⊕g (⊥ : SimpleGraph (ULift.{u} ℕ))
  let _ : LinearOrder (ULift.{u} ℕ) := LinearOrder.lift' ULift.down ULift.down_injective
  have _ : WellFoundedLT (ULift.{u} ℕ) :=
    ⟨(InvImage.wf ULift.down (wellFounded_lt (α := ℕ))).apply⟩
  let S : ULift.{u} ℕ → Set V := fun m =>
    {v : V | match v with | Sum.inl _ => True | Sum.inr k => k.down < m.down}
  have hmono : Monotone S := fun a b hab v hv => by
    cases v with
    | inl _ => trivial
    | inr k => exact lt_of_lt_of_le hv hab
  have hfin : ∀ m : ULift.{u} ℕ, (S m).Finite := fun m => by
    let f : Fin (n + 1) ⊕ Fin m.down → V :=
      Sum.elim (fun i => Sum.inl ⟨i⟩) (fun k => Sum.inr ⟨k.1⟩)
    refine (Set.finite_range f).subset fun v hv => ?_
    cases v with
    | inl i => exact ⟨Sum.inl i.down, rfl⟩
    | inr k => exact ⟨Sum.inr ⟨k.down, hv⟩, rfl⟩
  have hmem_of_fin : ∀ {W : Type u} (G : SimpleGraph W), Finite W →
      (infCompBoundedClass.{u} n).mem G := fun G _ => inducedClass_mem.2 fun _ => by
    have _ : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk
      (fun c => c.ind (fun w => ⟨w, rfl⟩))
    exact False.elim (not_finite G.ConnectedComponent)
  have hmem : ∀ m, (infCompBoundedClass.{u} n).mem (N.induce (S m)) := fun m =>
    hmem_of_fin _ (hfin m).to_subtype
  have hstrong : ∀ {i j : ULift.{u} ℕ}, i ≤ j →
      (infCompBoundedClass.{u} n).strong (N.induce (S j)) {x : S j | (x : V) ∈ S i} := by
    intro i j _
    have _ : Finite (S j) := (hfin j).to_subtype
    exact inducedClass_strong.2 ⟨inducedClass_mem.1 (hmem_of_fin _ inferInstance),
      inducedClass_mem.1 (hmem j)⟩
  have hcont : ∀ j : ULift.{u} ℕ, Order.IsSuccLimit j → S j = ⋃ i < j, S i := by
    rintro ⟨j⟩ hlim
    cases j with
    | zero => exact False.elim (hlim.not_isMin (fun ⟨k⟩ _ => Nat.zero_le k))
    | succ m =>
      have hcov : CovBy (⟨m⟩ : ULift.{u} ℕ) ⟨m + 1⟩ :=
        ⟨Nat.lt_succ_self m, fun ⟨k⟩ h1 h2 => by
          change m < k at h1; change k < m + 1 at h2; omega⟩
      exact False.elim (hlim.isSuccPrelimit ⟨m⟩ hcov)
  let C := mkSubsetChain (infCompBoundedClass.{u} n) N S hmono hmem hstrong hcont
  have hUmem := inducedClass_mem.1 (htv C).1
  have huniv : (⋃ m : ULift.{u} ℕ, S m) = Set.univ := by
    ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    cases v with
    | inl _ => exact ⟨⟨0⟩, trivial⟩
    | inr k => exact ⟨⟨k.down + 1⟩, Nat.lt_succ_self k.down⟩
  let iso : chainUnionGraph C ≃g N :=
    (mkSubsetChainIso (infCompBoundedClass.{u} n) N S hmono hmem hstrong hcont).trans
      { toEquiv := Equiv.ofBijective Subtype.val
          ⟨Subtype.val_injective, fun v => ⟨⟨v, huniv.symm ▸ Set.mem_univ v⟩, rfl⟩⟩
        map_rel_iff' := Iff.rfl }
  have hN_inf : Infinite N.ConnectedComponent := by
    let φ : V → Option ℕ := Sum.elim (fun _ => none) (fun k => some k.down)
    have hφ : ∀ {a b}, N.Adj a b → φ a = φ b := by
      rintro (a | a) (b | b) h <;> simp [N] at h; rfl
    refine Infinite.of_injective
      (fun k : ℕ => N.connectedComponentMk (Sum.inr ⟨k⟩)) fun k₁ k₂ h =>
      Option.some.inj (reachable_eq_of_const_on_adj φ hφ (ConnectedComponent.eq.1 h))
  have hC_inf : Infinite (chainUnionGraph C).ConnectedComponent :=
    (Equiv.infinite_iff (isoCompEquiv iso)).2 hN_inf
  let cN : N.ConnectedComponent := N.connectedComponentMk (Sum.inl ⟨⟨0, Nat.zero_lt_succ n⟩⟩)
  let cU := (isoCompEquiv iso).symm cN
  have hsupp_eq : #cN.supp = #cU.supp := by
    have := isoCompEquiv_mk_supp iso cU; simpa [cU] using this
  have hle : ((n + 1 : ℕ) : Cardinal.{u}) ≤ #cN.supp := by
    refine card_le_of_fin_inj (fun i : Fin (n + 1) => (Sum.inl ⟨i⟩ : V))
      (fun _ _ h => ULift.up.inj (Sum.inl.inj h)) (fun i => ?_)
    change N.connectedComponentMk (Sum.inl ⟨i⟩) = cN
    by_cases h0 : i = ⟨0, Nat.zero_lt_succ n⟩
    · rw [h0]
    · exact ConnectedComponent.eq.2 (Adj.reachable (fun h => h0 (ULift.up.inj h)))
  have hbad : (n + 1 : ℕ) ≤ n := by
    exact_mod_cast hle.trans (hsupp_eq.le.trans (hUmem hC_inf cU))
  omega

/-- Example 3.4 (`main.tex:413–415`): `(infCompBoundedClass n, ⊆)` is not an AEC. -/
theorem not_isAEC_infCompBoundedClass (n : ℕ) : ¬ IsAEC (infCompBoundedClass.{u} n) :=
  fun h => not_tarskiVaughtUnion_infCompBoundedClass n h.tarskiVaughtUnion

/-! ## Section 3, Remark 3.5: Boolean Combinations of Embeddability (`main.tex:419–420`) -/

/-- Remark 3.5 (`main.tex:419–420`): propositional formulas generated by graph embeddability
atoms `embed i` (`G_i ↪g G`) and Boolean connectives. -/
inductive EmbedFormula (ι : Type u) : Type u
  | embed (i : ι) : EmbedFormula ι
  | not (φ : EmbedFormula ι) : EmbedFormula ι
  | and (φ ψ : EmbedFormula ι) : EmbedFormula ι
  | or (φ ψ : EmbedFormula ι) : EmbedFormula ι
  | imp (φ ψ : EmbedFormula ι) : EmbedFormula ι
  | iff (φ ψ : EmbedFormula ι) : EmbedFormula ι

/-- Satisfaction of an `EmbedFormula` in a graph `G` relative to a family of test graphs `F`. -/
def EmbedFormula.eval {ι : Type u} (F : ι → GraphModel.{u}) {V : Type u}
    (G : SimpleGraph V) : EmbedFormula ι → Prop
  | .embed i => Nonempty ((F i).graph ↪g G)
  | .not φ => ¬ φ.eval F G
  | .and φ ψ => φ.eval F G ∧ ψ.eval F G
  | .or φ ψ => φ.eval F G ∨ ψ.eval F G
  | .imp φ ψ => φ.eval F G → ψ.eval F G
  | .iff φ ψ => φ.eval F G ↔ ψ.eval F G

/-- Evaluation of an `EmbedFormula` is invariant under graph isomorphism. -/
theorem EmbedFormula.eval_iff_of_iso {ι : Type u} (F : ι → GraphModel.{u})
    {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (φ : EmbedFormula ι) :
    φ.eval F G ↔ φ.eval F H := by
  induction φ with
  | embed i =>
    exact ⟨fun ⟨f⟩ => ⟨f.trans e.toRelEmbedding⟩, fun ⟨f⟩ => ⟨f.trans e.symm.toRelEmbedding⟩⟩
  | not _ ih => exact not_congr ih
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact or_congr ih₁ ih₂
  | imp _ _ ih₁ ih₂ => exact imp_congr ih₁ ih₂
  | iff _ _ ih₁ ih₂ => exact iff_congr ih₁ ih₂

/-- Remark 3.5 (`main.tex:419–420`): the class of graphs satisfying a set `A` of embeddability
formulas relative to a family `F`. -/
def embedTheoryClass {ι : Type u} (F : ι → GraphModel.{u})
    (A : Set (EmbedFormula ι)) : GraphClass.{u} :=
  inducedClass (fun G => ∀ φ ∈ A, φ.eval F G)

/-- Every `embedTheoryClass F A` is closed under graph isomorphisms. -/
theorem isoClosed_embedTheoryClass {ι : Type u} (F : ι → GraphModel.{u})
    (A : Set (EmbedFormula ι)) : IsoClosed (embedTheoryClass F A) := by
  rw [isoClosed_iff]
  refine ⟨?_, ?_⟩
  · rintro V W G H hG ⟨e⟩
    rw [embedTheoryClass, inducedClass_mem] at hG ⊢
    exact fun φ hφ => (φ.eval_iff_of_iso F e).1 (hG φ hφ)
  · rintro V W G H S e hS
    rcases inducedClass_strong.1 hS with ⟨hS', hG'⟩
    let eS : G.induce S ≃g H.induce (e '' S) :=
      { toEquiv := Equiv.ofBijective (fun x => ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩)
          ⟨fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)),
           fun ⟨_, u, hu, h⟩ => ⟨⟨u, hu⟩, Subtype.ext h⟩⟩
        map_rel_iff' := e.map_rel_iff }
    exact inducedClass_strong.2 ⟨fun φ hφ => (φ.eval_iff_of_iso F eS).1 (hS' φ hφ),
      fun φ hφ => (φ.eval_iff_of_iso F e).1 (hG' φ hφ)⟩

end

end Papers.arxiv_2311_09801
