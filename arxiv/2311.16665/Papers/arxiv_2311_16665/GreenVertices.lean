module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriëlle Zwaneveld, "Recognizing Trees
   From Incomplete Decks", arXiv:2311.16665, https://arxiv.org/abs/2311.16665, DOI:
   https://doi.org/10.1002/jgt.23274. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_16665.CycleLengthBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Intrinsic Green Vertices, Component Depth, and Tree Spine (`arXiv:2311.16665`, Section 3.1.2)

This module develops the intrinsic component characterizations (`IsLongComp`, `IsIntrinsicGreen`,
`IsHeavySpine`, `compDepth`) and the leaf-card tree spine decomposition used to prove Theorem 1
of Gabriëlle Zwaneveld, *"Recognizing Trees From Incomplete Decks"*,
`arXiv:2311.16665`, under standard Lean axioms.

## Source correspondence (`main.tex`)

* Lines 326–341: `IsIntrinsicGreen`, `IsHeavySpine`, `compDepth`, `isHeavySpine_tree_sides`,
  `card_isHeavySpine_tree_le` (with walk/spine helpers `walk_induce_support_map` and
  `exists_walk_leafBlueVert_segment`).
-/

public section

namespace Papers.arxiv_2311_16665

open SimpleGraph

/-! ### 1. Induced Subgraphs, Subtree Components, Intrinsic Green Vertices, and Depth -/

theorem walk_induce_support_map {W : Type*} {G : SimpleGraph W} {U : Set W}
    {x y : W} (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ∈ U) :
    (p.induce U hp).support.map Subtype.val = p.support := by
  rw [Walk.support_induce, List.map_attachWith]; simp

private lemma walk_induce_map_eq {W : Type*} {G : SimpleGraph W} {U : Set W}
    {x y : W} (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ∈ U) :
    (p.induce U hp).map ⟨Subtype.val, fun h ↦ h⟩ = p :=
  Walk.ext_support ((Walk.support_map _ _).trans (walk_induce_support_map p hp))

theorem walk_induce_isPath {W : Type*} {G : SimpleGraph W} {U : Set W}
    {x y : W} {p : G.Walk x y} (hp_path : p.IsPath) (hp : ∀ z ∈ p.support, z ∈ U) :
    (p.induce U hp).IsPath := by
  rw [Walk.isPath_def]
  exact List.Nodup.of_map Subtype.val (by rw [walk_induce_support_map]; exact hp_path.support_nodup)

theorem walk_induce_length {W : Type*} {G : SimpleGraph W} {U : Set W}
    {x y : W} (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ∈ U) :
    (p.induce U hp).length = p.length := by
  have := congrArg Walk.length (walk_induce_map_eq p hp)
  rwa [Walk.length_map] at this

/-- Every non-start vertex along a simple path `p` from `x` to `y` lies in `y`'s component of
`X.deleteVertex x`. -/
theorem mem_supp_of_isPath_end_mem_supp {U : Type*} {X : SimpleGraph U} {x : U}
    {c : (X.deleteVertex x).ConnectedComponent} {y : {u : U // u ≠ x}} (hy : y ∈ c.supp)
    {p : X.Walk x y.1} (hp : p.IsPath) {z : U} (hz : z ∈ p.support) (hzx : z ≠ x) :
    ∃ hne : z ≠ x, ⟨z, hne⟩ ∈ c.supp := by
  classical
  have hx_not_drop : x ∉ (p.dropUntil z hz).support := fun hxm ↦ by
    have hsup : p.support = (p.takeUntil z hz).support ++ (p.dropUntil z hz).support.tail := by
      conv_lhs => rw [← Walk.take_spec p hz]
      exact Walk.support_append _ _
    have hnd := hp.support_nodup
    rw [hsup, List.nodup_append] at hnd
    have hx_tail : x ∈ (p.dropUntil z hz).support.tail := by
      cases hs : (p.dropUntil z hz).support with
      | nil => rw [hs] at hxm; simp at hxm
      | cons a tl =>
        have ha : a = z := by simpa [hs] using Walk.head_support (p.dropUntil z hz)
        subst ha; rw [hs, List.mem_cons] at hxm
        exact hxm.resolve_left (fun h ↦ hzx h.symm)
    exact hnd.2.2 x (p.takeUntil z hz).start_mem_support x hx_tail rfl
  let q := liftWalkDeleteVertex (p.dropUntil z hz) hzx y.2 hx_not_drop
  refine ⟨hzx, ?_⟩
  rw [ConnectedComponent.mem_supp_iff] at hy ⊢
  exact (ConnectedComponent.eq.mpr q.reachable).trans hy

/-- In any tree `T`, vertex deletion on a connected induced subtree `T.induce M` preserves
reachability equivalence with `T.deleteVertex x`. -/
theorem reachable_induce_deleteVertex_iff {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {M : Set V} (hM : (T.induce M).Connected) {x : V} (hx : x ∈ M)
    {y z : V} (hy : y ∈ M) (hz : z ∈ M) (hyx : y ≠ x) (hzx : z ≠ x) :
    ((T.induce M).deleteVertex ⟨x, hx⟩).Reachable
      ⟨⟨y, hy⟩, fun h ↦ hyx (congrArg Subtype.val h)⟩
      ⟨⟨z, hz⟩, fun h ↦ hzx (congrArg Subtype.val h)⟩ ↔
    (T.deleteVertex x).Reachable ⟨y, hyx⟩ ⟨z, hzx⟩ := by
  classical
  constructor
  · rintro ⟨p⟩
    let emb : (T.induce M).deleteVertex ⟨x, hx⟩ ↪g T.deleteVertex x :=
      { toFun := fun u ↦ ⟨u.1.1, fun h ↦ u.2 (Subtype.ext h)⟩
        inj' := fun a b h ↦ Subtype.ext (Subtype.ext
          (congrArg (Subtype.val : {v : V // v ≠ x} → V) h))
        map_rel_iff' := Iff.rfl }
    exact ⟨(p.map emb.toHom).copy rfl rfl⟩
  · rintro ⟨p⟩
    let p_T : T.Walk y z := p.toPath.1.map ⟨Subtype.val, fun h ↦ h⟩
    have hx_not_pT : x ∉ p_T.support := fun hm ↦ by
      rw [Walk.support_map] at hm; rcases List.mem_map.mp hm with ⟨u, _, hu⟩; exact u.2 hu
    obtain ⟨q₀⟩ := hM.preconnected ⟨y, hy⟩ ⟨z, hz⟩
    let q_path := q₀.toPath.1
    let q_T : T.Walk y z := q_path.map ⟨Subtype.val, fun h ↦ h⟩
    have hpq : p_T = q_T := (hT.existsUnique_path y z).unique
      (p.toPath.2.map Subtype.val_injective) (q₀.toPath.2.map Subtype.val_injective)
    have hx_not_q : (⟨x, hx⟩ : M) ∉ q_path.support := fun hm ↦ hx_not_pT (by
      rw [hpq, Walk.support_map]; exact List.mem_map_of_mem (f := Subtype.val) hm)
    exact ⟨liftWalkDeleteVertex q_path
      (fun h ↦ hyx (congrArg Subtype.val h))
      (fun h ↦ hzx (congrArg Subtype.val h)) hx_not_q⟩

theorem maxPathVerts_toSimpleGraph_le_of_subset {U : Type*} [Finite U]
    {X : SimpleGraph U} {x : U} (c : (X.deleteVertex x).ConnectedComponent)
    {S : Set U} (hsub : Subtype.val '' c.supp ⊆ S) :
    maxPathVerts c.toSimpleGraph ≤ maxPathVerts (X.induce S) := by
  refine maxPathVerts_le_of_embedding
    { toFun := fun u ↦ ⟨u.1.1, hsub ⟨u.1, u.2, rfl⟩⟩
      inj' := fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥S → U) h))
      map_rel_iff' := fun {a b} ↦ by rw [ConnectedComponent.toSimpleGraph_adj]; rfl }

theorem maxPathVerts_induce_le_of_subset {U : Type*} [Finite U]
    {X : SimpleGraph U} {S₁ S₂ : Set U} (hsub : S₁ ⊆ S₂) :
    maxPathVerts (X.induce S₁) ≤ maxPathVerts (X.induce S₂) :=
  maxPathVerts_le_of_embedding
    { toFun := fun u ↦ ⟨u.1, hsub u.2⟩
      inj' := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥S₂ → U) h)
      map_rel_iff' := Iff.rfl }

/-- Edge lengths of simple paths in `X` starting at `x` and ending in component `c` of
`X.deleteVertex x`. -/
def compDepthSet {U : Type*} (X : SimpleGraph U) (x : U)
    (c : (X.deleteVertex x).ConnectedComponent) : Set ℕ :=
  {k : ℕ | ∃ (y : {u : U // u ≠ x}) (p : X.Walk x y.1), y ∈ c.supp ∧ p.IsPath ∧ p.length = k}

@[simp, grind =]
theorem mem_compDepthSet_iff {U : Type*} {X : SimpleGraph U} {x : U}
    {c : (X.deleteVertex x).ConnectedComponent} {k : ℕ} :
    k ∈ compDepthSet X x c ↔
      ∃ (y : {u : U // u ≠ x}) (p : X.Walk x y.1), y ∈ c.supp ∧ p.IsPath ∧ p.length = k := by
  unfold compDepthSet; rfl

private lemma compDepthSet_bddAbove {U : Type*} [Finite U] (X : SimpleGraph U) (x : U)
    (c : (X.deleteVertex x).ConnectedComponent) : BddAbove (compDepthSet X x c) := by
  have := Fintype.ofFinite U
  refine ⟨Fintype.card U, ?_⟩
  rintro k ⟨y, p, _, hp, rfl⟩
  exact Nat.le_of_lt hp.length_lt

/-- Maximum edge length of a simple path in `X` starting at `x` and entering component `c` of
`X.deleteVertex x`. -/
noncomputable def compDepth {U : Type*} (X : SimpleGraph U) (x : U)
    (c : (X.deleteVertex x).ConnectedComponent) : ℕ :=
  sSup (compDepthSet X x c)

theorem compDepth_def {U : Type*} (X : SimpleGraph U) (x : U)
    (c : (X.deleteVertex x).ConnectedComponent) :
    compDepth X x c = sSup (compDepthSet X x c) := by
  unfold compDepth; rfl

theorem le_compDepth_of_isPath {U : Type*} [Finite U] {X : SimpleGraph U} {x : U}
    {c : (X.deleteVertex x).ConnectedComponent} {y : {u : U // u ≠ x}} (hy : y ∈ c.supp)
    {p : X.Walk x y.1} (hp : p.IsPath) :
    p.length ≤ compDepth X x c := by
  rw [compDepth_def]
  exact le_csSup (compDepthSet_bddAbove X x c) ((mem_compDepthSet_iff).mpr ⟨y, p, hy, hp, rfl⟩)

theorem exists_isPath_length_eq_compDepth {U : Type*} [Finite U] {X : SimpleGraph U}
    (hX : X.Connected) (x : U) (c : (X.deleteVertex x).ConnectedComponent) :
    ∃ (y : {u : U // u ≠ x}) (p : X.Walk x y.1),
      y ∈ c.supp ∧ p.IsPath ∧ p.length = compDepth X x c := by
  classical
  obtain ⟨y₀, hy₀⟩ := c.nonempty_supp
  obtain ⟨w₀⟩ := hX.preconnected x y₀.1
  have hne : (compDepthSet X x c).Nonempty :=
    ⟨w₀.toPath.1.length, (mem_compDepthSet_iff).mpr ⟨y₀, w₀.toPath.1, hy₀, w₀.toPath.2, rfl⟩⟩
  rw [compDepth_def]
  exact (mem_compDepthSet_iff).mp (Nat.sSup_mem hne (compDepthSet_bddAbove X x c))

/-- A connected component `c` of `X.deleteVertex x` is *long* if it contains a simple path on at
least `29` vertices. -/
def IsLongComp {U : Type*} (X : SimpleGraph U) (x : U)
    (c : (X.deleteVertex x).ConnectedComponent) : Prop :=
  29 ≤ maxPathVerts c.toSimpleGraph

@[simp, grind =]
theorem isLongComp_iff {U : Type*} {X : SimpleGraph U} {x : U}
    {c : (X.deleteVertex x).ConnectedComponent} :
    IsLongComp X x c ↔ 29 ≤ maxPathVerts c.toSimpleGraph := by
  unfold IsLongComp; rfl

/-- Intrinsic predicate asserting that `X.deleteVertex x` has at least two distinct long
components. -/
def HasTwoLongComps {U : Type*} (X : SimpleGraph U) (x : U) : Prop :=
  ∃ c₁ c₂ : (X.deleteVertex x).ConnectedComponent,
    c₁ ≠ c₂ ∧ IsLongComp X x c₁ ∧ IsLongComp X x c₂

@[simp, grind =]
theorem hasTwoLongComps_iff {U : Type*} {X : SimpleGraph U} {x : U} :
    HasTwoLongComps X x ↔
      ∃ c₁ c₂ : (X.deleteVertex x).ConnectedComponent,
        c₁ ≠ c₂ ∧ IsLongComp X x c₁ ∧ IsLongComp X x c₂ := by
  unfold HasTwoLongComps; rfl

/-- Total number of vertices in short (non-long) components of `X.deleteVertex x`. -/
noncomputable def shortCompVerts {U : Type*} (X : SimpleGraph U) (x : U) : ℕ :=
  {z : {u : U // u ≠ x} | ¬ IsLongComp X x ((X.deleteVertex x).connectedComponentMk z)}.ncard

theorem shortCompVerts_def {U : Type*} (X : SimpleGraph U) (x : U) :
    shortCompVerts X x =
      {z : {u : U // u ≠ x} |
        ¬ IsLongComp X x ((X.deleteVertex x).connectedComponentMk z)}.ncard := by
  unfold shortCompVerts; rfl

/-- Intrinsic green predicate at parameter `K`: `X.deleteVertex x` has at least two long
components and exactly `K` vertices in short components. -/
def IsIntrinsicGreen {U : Type*} (X : SimpleGraph U) (K : ℕ) (x : U) : Prop :=
  HasTwoLongComps X x ∧ shortCompVerts X x = K

@[simp, grind =]
theorem isIntrinsicGreen_iff {U : Type*} {X : SimpleGraph U} {K : ℕ} {x : U} :
    IsIntrinsicGreen X K x ↔ HasTwoLongComps X x ∧ shortCompVerts X x = K := by
  unfold IsIntrinsicGreen; rfl

/-- Heavy-spine predicate at parameter `K`: `X.deleteVertex x` has at least two long components
and at least `K` vertices in short components. -/
def IsHeavySpine {U : Type*} (X : SimpleGraph U) (K : ℕ) (x : U) : Prop :=
  HasTwoLongComps X x ∧ K ≤ shortCompVerts X x

@[simp, grind =]
theorem isHeavySpine_iff {U : Type*} {X : SimpleGraph U} {K : ℕ} {x : U} :
    IsHeavySpine X K x ↔ HasTwoLongComps X x ∧ K ≤ shortCompVerts X x := by
  unfold IsHeavySpine; rfl

theorem isLongComp_congr {U₁ U₂ : Type*} [Finite U₁] [Finite U₂]
    {X₁ : SimpleGraph U₁} {X₂ : SimpleGraph U₂} (e : X₁ ≃g X₂) (x : U₁)
    (c : (X₁.deleteVertex x).ConnectedComponent) :
    IsLongComp X₂ (e x) ((e.deleteVertex x).connectedComponentEquiv c) ↔ IsLongComp X₁ x c := by
  obtain ⟨iso⟩ := Iso.connectedComponent_toSimpleGraph_iso (e.deleteVertex x) c
  rw [isLongComp_iff, isLongComp_iff, maxPathVerts_eq_of_iso iso]

theorem hasTwoLongComps_congr {U₁ U₂ : Type*} [Finite U₁] [Finite U₂]
    {X₁ : SimpleGraph U₁} {X₂ : SimpleGraph U₂} (e : X₁ ≃g X₂) (x : U₁) :
    HasTwoLongComps X₂ (e x) ↔ HasTwoLongComps X₁ x := by
  let ccEq := (e.deleteVertex x).connectedComponentEquiv
  constructor
  · rintro ⟨d₁, d₂, hne, hd₁, hd₂⟩
    refine ⟨ccEq.symm d₁, ccEq.symm d₂, fun h ↦ hne (ccEq.symm.injective h), ?_, ?_⟩
    · rwa [← isLongComp_congr e x (ccEq.symm d₁), ccEq.apply_symm_apply]
    · rwa [← isLongComp_congr e x (ccEq.symm d₂), ccEq.apply_symm_apply]
  · rintro ⟨c₁, c₂, hne, hc₁, hc₂⟩
    exact ⟨ccEq c₁, ccEq c₂, fun h ↦ hne (ccEq.injective h),
      (isLongComp_congr e x c₁).mpr hc₁, (isLongComp_congr e x c₂).mpr hc₂⟩

theorem shortCompVerts_congr {U₁ U₂ : Type*} [Finite U₁] [Finite U₂]
    {X₁ : SimpleGraph U₁} {X₂ : SimpleGraph U₂} (e : X₁ ≃g X₂) (x : U₁) :
    shortCompVerts X₂ (e x) = shortCompVerts X₁ x := by
  let e_del := e.deleteVertex x
  let S₁ : Set {u : U₁ // u ≠ x} :=
    {z | ¬ IsLongComp X₁ x ((X₁.deleteVertex x).connectedComponentMk z)}
  let S₂ : Set {u : U₂ // u ≠ e x} :=
    {z | ¬ IsLongComp X₂ (e x) ((X₂.deleteVertex (e x)).connectedComponentMk z)}
  have himg : S₂ = e_del '' S₁ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image, S₁, S₂]
    constructor
    · intro hz
      refine ⟨e_del.symm z, ?_, e_del.apply_symm_apply z⟩
      have hcc : e_del.connectedComponentEquiv ((X₁.deleteVertex x).connectedComponentMk
          (e_del.symm z)) = (X₂.deleteVertex (e x)).connectedComponentMk z := by
        change (X₂.deleteVertex (e x)).connectedComponentMk (e_del (e_del.symm z)) = _
        rw [e_del.apply_symm_apply z]
      rwa [← isLongComp_congr e x, hcc]
    · rintro ⟨w, hw, rfl⟩
      have hcc : e_del.connectedComponentEquiv ((X₁.deleteVertex x).connectedComponentMk w) =
          (X₂.deleteVertex (e x)).connectedComponentMk (e_del w) := rfl
      rwa [← hcc, isLongComp_congr e x]
  rw [shortCompVerts_def, shortCompVerts_def]
  change S₂.ncard = S₁.ncard
  rw [himg, Set.ncard_image_of_injective S₁ e_del.injective]

theorem isIntrinsicGreen_congr {U₁ U₂ : Type*} [Finite U₁] [Finite U₂]
    {X₁ : SimpleGraph U₁} {X₂ : SimpleGraph U₂} (e : X₁ ≃g X₂) (K : ℕ) (x : U₁) :
    IsIntrinsicGreen X₂ K (e x) ↔ IsIntrinsicGreen X₁ K x := by
  rw [isIntrinsicGreen_iff, isIntrinsicGreen_iff, hasTwoLongComps_congr e x,
    shortCompVerts_congr e x]

theorem isHeavySpine_congr {U₁ U₂ : Type*} [Finite U₁] [Finite U₂]
    {X₁ : SimpleGraph U₁} {X₂ : SimpleGraph U₂} (e : X₁ ≃g X₂) (K : ℕ) (x : U₁) :
    IsHeavySpine X₂ K (e x) ↔ IsHeavySpine X₁ K x := by
  rw [isHeavySpine_iff, isHeavySpine_iff, hasTwoLongComps_congr e x, shortCompVerts_congr e x]

theorem compDepth_congr {U₁ U₂ : Type*}
    {X₁ : SimpleGraph U₁} {X₂ : SimpleGraph U₂} (e : X₁ ≃g X₂) (x : U₁)
    (c : (X₁.deleteVertex x).ConnectedComponent) :
    compDepth X₂ (e x) ((e.deleteVertex x).connectedComponentEquiv c) = compDepth X₁ x c := by
  let e_del := e.deleteVertex x
  have heq : compDepthSet X₂ (e x) (e_del.connectedComponentEquiv c) = compDepthSet X₁ x c := by
    ext k
    simp only [mem_compDepthSet_iff]
    constructor
    · rintro ⟨y, p, hy, hp, rfl⟩
      let y₁ : {u : U₁ // u ≠ x} := e_del.symm y
      have hy₁ : y₁ ∈ c.supp := by
        rw [ConnectedComponent.mem_supp_iff] at hy ⊢
        refine e_del.connectedComponentEquiv.injective ?_
        have hmk : e_del.connectedComponentEquiv ((X₁.deleteVertex x).connectedComponentMk y₁) =
            (X₂.deleteVertex (e x)).connectedComponentMk y := by
          change (X₂.deleteVertex (e x)).connectedComponentMk (e_del (e_del.symm y)) = _
          rw [e_del.apply_symm_apply]
        rw [hmk]; exact hy
      have hy1_val : e y₁.1 = y.1 := congrArg Subtype.val (e_del.apply_symm_apply y)
      let p₁ : X₁.Walk x y₁.1 := (p.map e.symm.toHom).copy (e.symm_apply_apply x)
        (by change e.symm y.1 = y₁.1; rw [← hy1_val, e.symm_apply_apply])
      exact ⟨y₁, p₁, hy₁, by simp only [p₁, Walk.isPath_copy]; exact hp.map e.symm.injective,
        by simp [p₁]⟩
    · rintro ⟨y, p, hy, hp, rfl⟩
      have hy₂ : e_del y ∈ (e_del.connectedComponentEquiv c).supp := by
        rw [ConnectedComponent.mem_supp_iff] at hy ⊢
        change e_del.connectedComponentEquiv ((X₁.deleteVertex x).connectedComponentMk y) =
          e_del.connectedComponentEquiv c
        rw [hy]
      exact ⟨e_del y, p.map e.toHom, hy₂, hp.map e.injective, Walk.length_map e.toHom p⟩
  rw [compDepth_def, compDepth_def, heq]

/-- An untouched component `d` of `T.deleteVertex x` lying wholly inside a connected subtree
`T.induce M` yields a component `c` of `(T.induce M).deleteVertex ⟨x, hx⟩` with identical
support, longness, and `compDepth`. -/
theorem exists_untouched_comp_of_subtree {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {M : Set V} (hM : (T.induce M).Connected) {x : V} (hx : x ∈ M)
    (d : (T.deleteVertex x).ConnectedComponent) (hsub : Subtype.val '' d.supp ⊆ M) :
    ∃ c : ((T.induce M).deleteVertex ⟨x, hx⟩).ConnectedComponent,
      (∀ z : {u : M // u ≠ ⟨x, hx⟩}, z ∈ c.supp ↔ ∃ hz : z.1.1 ≠ x, ⟨z.1.1, hz⟩ ∈ d.supp) ∧
      (IsLongComp (T.induce M) ⟨x, hx⟩ c ↔ IsLongComp T x d) ∧
      compDepth (T.induce M) ⟨x, hx⟩ c = compDepth T x d := by
  obtain ⟨y₀, hy₀⟩ := d.nonempty_supp
  have hy₀M : y₀.1 ∈ M := hsub ⟨y₀, hy₀, rfl⟩
  let y₀' : {u : M // u ≠ ⟨x, hx⟩} := ⟨⟨y₀.1, hy₀M⟩, fun h ↦ y₀.2 (congrArg Subtype.val h)⟩
  let c := ((T.induce M).deleteVertex ⟨x, hx⟩).connectedComponentMk y₀'
  have hmem : ∀ z : {u : M // u ≠ ⟨x, hx⟩},
      z ∈ c.supp ↔ ∃ hz : z.1.1 ≠ x, ⟨z.1.1, hz⟩ ∈ d.supp := fun z ↦ by
    have hzx : z.1.1 ≠ x := fun h ↦ z.2 (Subtype.ext h)
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    have hreach_iff := reachable_induce_deleteVertex_iff hT hM hx z.1.2 hy₀M hzx y₀.2
    have hz_eq : (⟨⟨z.1.1, z.1.2⟩, fun h ↦ hzx (congrArg Subtype.val h)⟩ :
        {u : M // u ≠ ⟨x, hx⟩}) = z := Subtype.ext (Subtype.ext rfl)
    have hy_eq : (⟨⟨y₀.1, hy₀M⟩, fun h ↦ y₀.2 (congrArg Subtype.val h)⟩ :
        {u : M // u ≠ ⟨x, hx⟩}) = y₀' := Subtype.ext (Subtype.ext rfl)
    rw [hz_eq, hy_eq] at hreach_iff
    rw [hreach_iff, ← ConnectedComponent.eq, ← ConnectedComponent.mem_supp_iff]
    constructor
    · intro hd; exact ⟨hzx, hd.trans ((ConnectedComponent.mem_supp_iff d y₀).mp hy₀)⟩
    · rintro ⟨hz', hd'⟩
      have heq : (⟨z.1.1, hz'⟩ : {u : V // u ≠ x}) = ⟨z.1.1, hzx⟩ := Subtype.ext rfl
      rw [heq] at hd'
      exact ((ConnectedComponent.mem_supp_iff d _).mp hd').trans
        ((ConnectedComponent.mem_supp_iff d y₀).mp hy₀).symm
  let iso : c.toSimpleGraph ≃g d.toSimpleGraph :=
    { toFun := fun u ↦ let hu := (hmem u.1).mp u.2; ⟨⟨u.1.1.1, hu.1⟩, hu.2⟩
      invFun := fun v ↦
        let v' : {u : M // u ≠ ⟨x, hx⟩} :=
          ⟨⟨v.1.1, hsub ⟨v.1, v.2, rfl⟩⟩, fun h ↦ v.1.2 (congrArg Subtype.val h)⟩
        ⟨v', (hmem v').mpr ⟨v.1.2, v.2⟩⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext (Subtype.ext rfl))
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := fun {a b} ↦ by
        rw [ConnectedComponent.toSimpleGraph_adj, ConnectedComponent.toSimpleGraph_adj]; rfl }
  have hlong : IsLongComp (T.induce M) ⟨x, hx⟩ c ↔ IsLongComp T x d := by
    rw [isLongComp_iff, isLongComp_iff, maxPathVerts_eq_of_iso iso]
  have hdepth : compDepth (T.induce M) ⟨x, hx⟩ c = compDepth T x d := by
    have hset : compDepthSet (T.induce M) ⟨x, hx⟩ c = compDepthSet T x d := by
      ext k; simp only [mem_compDepthSet_iff]
      constructor
      · rintro ⟨y, p, hy, hp, rfl⟩
        obtain ⟨hyx, hyd⟩ := (hmem y).mp hy
        exact ⟨⟨y.1.1, hyx⟩, p.map ⟨fun u ↦ u.1, fun h ↦ h⟩, hyd,
          hp.map (fun _ _ h ↦ Subtype.ext h), by simp⟩
      · rintro ⟨y, p, hy, hp, rfl⟩
        have hpM : ∀ z ∈ p.support, z ∈ M := fun z hz ↦ by
          by_cases hzx : z = x
          · exact hzx ▸ hx
          · obtain ⟨_, hzd⟩ := mem_supp_of_isPath_end_mem_supp hy hp hz hzx
            exact hsub ⟨_, hzd, rfl⟩
        let y' : {u : M // u ≠ ⟨x, hx⟩} :=
          ⟨⟨y.1, hpM y.1 p.end_mem_support⟩, fun h ↦ y.2 (congrArg Subtype.val h)⟩
        exact ⟨y', p.induce M hpM, (hmem y').mpr ⟨y.2, hy⟩, walk_induce_isPath hp hpM,
          walk_induce_length p hpM⟩
    rw [compDepth_def, compDepth_def, hset]
  exact ⟨c, hmem, hlong, hdepth⟩

/-! ### 2. Leaf Decomposition on `T`, `maxCompSize` Count `≤ 3`, and `THeavy` -/

/-- A degree-2 cycle vertex `w` in a unicyclic graph has no non-root branch vertices. -/
theorem branchNonRoot_eq_empty_of_degree_eq_two {W : Type*} [Fintype W] {G : SimpleGraph W}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {w : W} (hw : w ∈ cycleSet G)
    (hdeg : G.degree w = 2) : branchNonRoot G w = ∅ := by
  classical
  have hL := three_le_cycleLen_of_isUnicyclic hG
  have hLpos := cycleLen_pos hG
  have := neZero_cycleLen hG
  have h1val : (1 : Fin (cycleLen G)).1 = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨cycIso, h0⟩ := exists_cycleGraph_iso_induce_cycleSet_at hG hw
  by_contra hne
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨hz_br, hzw⟩ := mem_branchNonRoot_iff.mp hz
  obtain ⟨p, -, hp_br⟩ := exists_branchSet_path hG hw (self_mem_branchSet hG hw)
    (mem_branchSet_iff.mpr hz_br)
  cases hcons : p with
  | nil => exact hzw rfl
  | @cons _ y _ hadj_wy q =>
    have hy_ne : y ≠ w := (G.ne_of_adj hadj_wy).symm
    have hy_br : y ∈ branchNonRoot G w :=
      mem_branchNonRoot_iff.mpr ⟨mem_branchSet_iff.mp (hp_br y
        (by rw [hcons, Walk.support_cons]; exact List.mem_cons_of_mem _ q.start_mem_support)),
        hy_ne⟩
    have hy_not_cyc : y ∉ cycleSet G := not_mem_cycleSet_of_mem_branchNonRoot hG hy_br
    let i₀ : Fin (cycleLen G) := ⟨0, hLpos⟩
    let i₁ : Fin (cycleLen G) := ⟨1, by omega⟩
    let i₂ : Fin (cycleLen G) := ⟨cycleLen G - 1, by omega⟩
    have hne12 : i₁ ≠ i₂ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [i₁, i₂] at hv; omega
    have hadj01 : (cycleGraph (cycleLen G)).Adj i₀ i₁ := by
      have h := TauCeti.cycleGraph_adj_add_one hL i₀
      rwa [show i₀ + 1 = i₁ by
        ext; simp [i₀, i₁, Nat.mod_eq_of_lt (by omega : 1 < cycleLen G)]] at h
    have hadj02 : (cycleGraph (cycleLen G)).Adj i₀ i₂ := by
      have h := (TauCeti.cycleGraph_adj_add_one hL i₂).symm
      rwa [show i₂ + 1 = i₀ by
        ext; rw [Fin.val_add, h1val]; dsimp [i₂, i₀]
        rw [show cycleLen G - 1 + 1 = cycleLen G by omega, Nat.mod_self]] at h
    let w₁ := (cycIso i₁).1
    let w₂ := (cycIso i₂).1
    have hw₁_adj : G.Adj w w₁ := h0 ▸ cycIso.map_adj_iff.mpr hadj01
    have hw₂_adj : G.Adj w w₂ := h0 ▸ cycIso.map_adj_iff.mpr hadj02
    have hw₁₂ : w₁ ≠ w₂ := fun h ↦ hne12 (cycIso.injective (Subtype.ext h))
    have hw₁y : w₁ ≠ y := fun h ↦ hy_not_cyc (h ▸ (cycIso i₁).2)
    have hw₂y : w₂ ≠ y := fun h ↦ hy_not_cyc (h ▸ (cycIso i₂).2)
    have hsub : ({w₁, w₂, y} : Finset W) ⊆ G.neighborFinset w := fun u hu ↦ by
      rw [G.mem_neighborFinset]
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hw₁_adj
      · rcases Finset.mem_insert.mp hu' with rfl | hu''
        · exact hw₂_adj
        · rw [Finset.mem_singleton.mp hu'']; exact hadj_wy
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hw₁₂, hw₁y]), Finset.card_pair hw₂y,
      G.card_neighborFinset_eq_degree, hdeg] at hle
    omega

/-- Cycle-index root of a vertex `x : V` of tree `T` obtained via a leaf common card
`e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀`. -/
noncomputable def leafTRoot {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (u₀ : {x : V // x ≠ v₀}) (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)) (x : V) :
    Fin (cycleLen G) := by
  classical
  exact if hx : x = v₀ then cycIso0.symm ⟨cycRoot G (e₀ u₀).1, cycRoot_mem_cycleSet hG _⟩
  else cycIso0.symm ⟨cycRoot G (e₀ ⟨x, hx⟩).1, cycRoot_mem_cycleSet hG _⟩

theorem leafTRoot_spec {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (u₀ : {x : V // x ≠ v₀}) (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)) {x : V} (hx : x ≠ v₀) :
    (cycIso0 (leafTRoot hG u₀ e₀ cycIso0 x)).1 = cycRoot G (e₀ ⟨x, hx⟩).1 := by
  unfold leafTRoot; split_ifs with h
  · exact (hx h).elim
  · exact Subtype.ext_iff.mp (cycIso0.apply_symm_apply _)

theorem leafTRoot_v₀ {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (u₀ : {x : V // x ≠ v₀}) (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)) :
    leafTRoot hG u₀ e₀ cycIso0 v₀ = leafTRoot hG u₀ e₀ cycIso0 u₀.1 := by
  unfold leafTRoot; split_ifs with h1 h2
  · exact (u₀.2 h2).elim
  · rfl
  · exact (h1 rfl).elim
  · exact (h1 rfl).elim

theorem one_le_leafTRoot {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (hbnr0 : branchNonRoot G w₀ = ∅) (u₀ : {x : V // x ≠ v₀})
    (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀) (x : V) :
    1 ≤ (leafTRoot hG u₀ e₀ cycIso0 x).1 := by
  have hne0 : ∀ {y : V} (hy : y ≠ v₀), leafTRoot hG u₀ e₀ cycIso0 y ≠ ⟨0, cycleLen_pos hG⟩ := by
    intro y hy heq
    have hv := congrArg (fun j ↦ (cycIso0 j).1) heq
    rw [leafTRoot_spec hG u₀ e₀ cycIso0 hy, h0] at hv
    have hy_mem : (e₀ ⟨y, hy⟩).1 ∈ branchNonRoot G w₀ :=
      mem_branchNonRoot_iff.mpr ⟨hv, (e₀ ⟨y, hy⟩).2⟩
    rw [hbnr0] at hy_mem; exact hy_mem
  by_cases hx : x = v₀
  · rw [hx, leafTRoot_v₀]; exact Nat.pos_of_ne_zero fun h ↦ hne0 u₀.2 (Fin.ext h)
  · exact Nat.pos_of_ne_zero fun h ↦ hne0 hx (Fin.ext h)

/-- Blue spine vertex of `T` corresponding to cycle index `j` (`1 ≤ j.1`) via `e₀`. -/
noncomputable def leafBlueVert {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀) (j : Fin (cycleLen G)) (hj : 1 ≤ j.1) : V :=
  (e₀.symm ⟨(cycIso0 j).1, fun h ↦ by
    have := congrArg Fin.val (cycIso0.injective (Subtype.ext (h.trans h0.symm)))
    dsimp at this; omega⟩).1

theorem leafBlueVert_ne_v₀ {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀) (j : Fin (cycleLen G)) (hj : 1 ≤ j.1) :
    leafBlueVert hG e₀ cycIso0 h0 j hj ≠ v₀ := by
  unfold leafBlueVert; exact (e₀.symm _).2

theorem e₀_leafBlueVert {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀) (j : Fin (cycleLen G)) (hj : 1 ≤ j.1) :
    (e₀ ⟨leafBlueVert hG e₀ cycIso0 h0 j hj,
      leafBlueVert_ne_v₀ hG e₀ cycIso0 h0 j hj⟩).1 = (cycIso0 j).1 := by
  have hs : (⟨leafBlueVert hG e₀ cycIso0 h0 j hj,
      leafBlueVert_ne_v₀ hG e₀ cycIso0 h0 j hj⟩ : {u : V // u ≠ v₀}) = e₀.symm _ :=
    Subtype.ext (by unfold leafBlueVert; rfl)
  rw [hs, e₀.apply_symm_apply]

theorem leafTRoot_leafBlueVert {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (u₀ : {x : V // x ≠ v₀}) (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀) (j : Fin (cycleLen G)) (hj : 1 ≤ j.1) :
    leafTRoot hG u₀ e₀ cycIso0 (leafBlueVert hG e₀ cycIso0 h0 j hj) = j := by
  apply cycIso0.injective; apply Subtype.ext
  rw [leafTRoot_spec hG u₀ e₀ cycIso0 (leafBlueVert_ne_v₀ hG e₀ cycIso0 h0 j hj),
    e₀_leafBlueVert hG e₀ cycIso0 h0 j hj, cycRoot_of_mem_cycleSet hG (cycIso0 j).2]

theorem leafBlueVert_inj {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀) {j₁ j₂ : Fin (cycleLen G)}
    (h₁ : 1 ≤ j₁.1) (h₂ : 1 ≤ j₂.1)
    (heq : leafBlueVert hG e₀ cycIso0 h0 j₁ h₁ = leafBlueVert hG e₀ cycIso0 h0 j₂ h₂) :
    j₁ = j₂ := by
  have hs : (⟨leafBlueVert hG e₀ cycIso0 h0 j₁ h₁,
      leafBlueVert_ne_v₀ hG e₀ cycIso0 h0 j₁ h₁⟩ : {u : V // u ≠ v₀}) =
      ⟨leafBlueVert hG e₀ cycIso0 h0 j₂ h₂,
        leafBlueVert_ne_v₀ hG e₀ cycIso0 h0 j₂ h₂⟩ := Subtype.ext heq
  have hw := congrArg (fun z ↦ (e₀ z).1) hs
  rw [e₀_leafBlueVert, e₀_leafBlueVert] at hw
  exact cycIso0.injective (Subtype.ext hw)

private lemma leafTRoot_adj_cases {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (hbnr0 : branchNonRoot G w₀ = ∅) (u₀ : {x : V // x ≠ v₀})
    (huniq : ∀ z : V, T.Adj v₀ z → z = u₀.1)
    (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀) {x y : V} (hadj : T.Adj x y) :
    leafTRoot hG u₀ e₀ cycIso0 x = leafTRoot hG u₀ e₀ cycIso0 y ∨
      ∃ (j₁ j₂ : Fin (cycleLen G)) (h₁ : 1 ≤ j₁.1) (h₂ : 1 ≤ j₂.1),
        x = leafBlueVert hG e₀ cycIso0 h0 j₁ h₁ ∧
        y = leafBlueVert hG e₀ cycIso0 h0 j₂ h₂ ∧
        (j₂.1 = j₁.1 + 1 ∨ j₁.1 = j₂.1 + 1) := by
  by_cases hxv : x = v₀
  · subst hxv; left; have hyu := huniq y hadj; subst hyu; exact leafTRoot_v₀ hG u₀ e₀ cycIso0
  · by_cases hyv : y = v₀
    · subst hyv; left; have hxu := huniq x hadj.symm; subst hxu
      exact (leafTRoot_v₀ hG u₀ e₀ cycIso0).symm
    · have hadj_G : G.Adj (e₀ ⟨x, hxv⟩).1 (e₀ ⟨y, hyv⟩).1 := e₀.map_adj_iff.mpr hadj
      by_cases hboth : (e₀ ⟨x, hxv⟩).1 ∈ cycleSet G ∧ (e₀ ⟨y, hyv⟩).1 ∈ cycleSet G
      · right
        let j₁ := leafTRoot hG u₀ e₀ cycIso0 x
        let j₂ := leafTRoot hG u₀ e₀ cycIso0 y
        have hj₁ := one_le_leafTRoot hG hbnr0 u₀ e₀ cycIso0 h0 x
        have hj₂ := one_le_leafTRoot hG hbnr0 u₀ e₀ cycIso0 h0 y
        have hxj : (e₀ ⟨x, hxv⟩).1 = (cycIso0 j₁).1 := by
          rw [leafTRoot_spec hG u₀ e₀ cycIso0 hxv, cycRoot_of_mem_cycleSet hG hboth.1]
        have hyj : (e₀ ⟨y, hyv⟩).1 = (cycIso0 j₂).1 := by
          rw [leafTRoot_spec hG u₀ e₀ cycIso0 hyv, cycRoot_of_mem_cycleSet hG hboth.2]
        have to_blue : ∀ {z : V} (hz : z ≠ v₀) {j : Fin (cycleLen G)} (hj : 1 ≤ j.1),
            (e₀ ⟨z, hz⟩).1 = (cycIso0 j).1 → z = leafBlueVert hG e₀ cycIso0 h0 j hj :=
          fun {z} hz {j} hj hzj ↦ congrArg Subtype.val (e₀.injective (Subtype.ext
            (hzj.trans (e₀_leafBlueVert hG e₀ cycIso0 h0 j hj).symm)))
        have hadj_c : (cycleGraph (cycleLen G)).Adj j₁ j₂ := by
          rw [← cycIso0.map_adj_iff]
          change G.Adj (cycIso0 j₁).1 (cycIso0 j₂).1
          rw [← hxj, ← hyj]; exact hadj_G
        have hL := three_le_cycleLen_of_isUnicyclic hG
        have := neZero_cycleLen hG
        have h1val : (1 : Fin (cycleLen G)).1 = 1 := by
          rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
        refine ⟨j₁, j₂, hj₁, hj₂, to_blue hxv hj₁ hxj, to_blue hyv hj₂ hyj, ?_⟩
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj_c with h | h
        · left
          have hv := congrArg Fin.val h; rw [Fin.val_add, h1val] at hv
          by_cases hwrap : j₁.1 + 1 < cycleLen G
          · rwa [Nat.mod_eq_of_lt hwrap] at hv
          · have hjL : j₁.1 + 1 = cycleLen G := by have := j₁.2; omega
            rw [hjL, Nat.mod_self] at hv; omega
        · right
          have hv := congrArg Fin.val h; rw [Fin.val_add, h1val] at hv
          by_cases hwrap : j₂.1 + 1 < cycleLen G
          · rwa [Nat.mod_eq_of_lt hwrap] at hv
          · have hjL : j₂.1 + 1 = cycleLen G := by have := j₂.2; omega
            rw [hjL, Nat.mod_self] at hv; omega
      · left
        have hcr := cycRoot_eq_of_adj_not_both_cycleSet hG hadj_G hboth
        apply cycIso0.injective; apply Subtype.ext
        rw [leafTRoot_spec hG u₀ e₀ cycIso0 hxv, leafTRoot_spec hG u₀ e₀ cycIso0 hyv, hcr]

/-- Non-root branch fiber in `T` at blue spine index `j`. -/
def leafBranchNonRoot {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (u₀ : {x : V // x ≠ v₀}) (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀) (j : Fin (cycleLen G)) (hj : 1 ≤ j.1) :
    Set V :=
  {x : V | leafTRoot hG u₀ e₀ cycIso0 x = j ∧ x ≠ leafBlueVert hG e₀ cycIso0 h0 j hj}

@[simp, grind =]
theorem mem_leafBranchNonRoot_iff {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] {hG : G.IsUnicyclic} {v₀ : V} {w₀ : W}
    {u₀ : {x : V // x ≠ v₀}} {e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀}
    {cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)}
    {h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀} {j : Fin (cycleLen G)} {hj : 1 ≤ j.1}
    {x : V} :
    x ∈ leafBranchNonRoot hG u₀ e₀ cycIso0 h0 j hj ↔
      leafTRoot hG u₀ e₀ cycIso0 x = j ∧ x ≠ leafBlueVert hG e₀ cycIso0 h0 j hj := by
  unfold leafBranchNonRoot; rfl

theorem ncard_leafBranchNonRoot {V W : Type*} [Finite V] [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (u₀ : {x : V // x ≠ v₀}) (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀) (j : Fin (cycleLen G)) (hj : 1 ≤ j.1) :
    (leafBranchNonRoot hG u₀ e₀ cycIso0 h0 j hj).ncard =
      (branchNonRoot G (cycIso0 j).1).ncard +
        (if j = leafTRoot hG u₀ e₀ cycIso0 v₀ then 1 else 0) := by
  classical
  let S_br := leafBranchNonRoot hG u₀ e₀ cycIso0 h0 j hj
  let S' := S_br \ {v₀}
  have hS'_eq : S'.ncard = (branchNonRoot G (cycIso0 j).1).ncard := by
    let f : ↥S' → ↥(branchNonRoot G (cycIso0 j).1) := fun x ↦ by
      have hxv : x.1 ≠ v₀ := x.2.2
      obtain ⟨hroot, hneb⟩ := mem_leafBranchNonRoot_iff.mp x.2.1
      have hcr : cycRoot G (e₀ ⟨x.1, hxv⟩).1 = (cycIso0 j).1 := by
        rw [← leafTRoot_spec hG u₀ e₀ cycIso0 hxv, hroot]
      have hne_c : (e₀ ⟨x.1, hxv⟩).1 ≠ (cycIso0 j).1 := fun heq ↦ hneb (by
        have hsub : (⟨x.1, hxv⟩ : {u : V // u ≠ v₀}) =
            ⟨leafBlueVert hG e₀ cycIso0 h0 j hj, leafBlueVert_ne_v₀ hG e₀ cycIso0 h0 j hj⟩ :=
          e₀.injective (Subtype.ext (heq.trans (e₀_leafBlueVert hG e₀ cycIso0 h0 j hj).symm))
        exact congrArg Subtype.val hsub)
      exact ⟨(e₀ ⟨x.1, hxv⟩).1, mem_branchNonRoot_iff.mpr ⟨hcr, hne_c⟩⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun x₁ x₂ heq ↦ Subtype.ext (congrArg (Subtype.val : {u : V // u ≠ v₀} → V)
        (e₀.injective (Subtype.ext
          (congrArg (Subtype.val : ↥(branchNonRoot G (cycIso0 j).1) → W) heq)))),
        fun ⟨w, hw⟩ ↦ ?_⟩
      obtain ⟨hcr, hne_c⟩ := mem_branchNonRoot_iff.mp hw
      have hww₀ : w ≠ w₀ := fun h ↦ by
        rw [h, cycRoot_of_mem_cycleSet hG (h0 ▸ (cycIso0 ⟨0, cycleLen_pos hG⟩).2)] at hcr
        have := congrArg Fin.val (cycIso0.injective (Subtype.ext (h0.trans hcr)))
        dsimp at this; omega
      let x_sub := e₀.symm ⟨w, hww₀⟩
      have hx_eq : (e₀ x_sub).1 = w := congrArg Subtype.val (e₀.apply_symm_apply ⟨w, hww₀⟩)
      have hx_root : leafTRoot hG u₀ e₀ cycIso0 x_sub.1 = j := by
        apply cycIso0.injective; apply Subtype.ext
        rw [leafTRoot_spec hG u₀ e₀ cycIso0 x_sub.2,
          show (⟨x_sub.1, x_sub.2⟩ : {u : V // u ≠ v₀}) = x_sub from Subtype.ext rfl, hx_eq, hcr]
      have hx_neb : x_sub.1 ≠ leafBlueVert hG e₀ cycIso0 h0 j hj := fun h ↦ hne_c (by
        have hs : x_sub = ⟨leafBlueVert hG e₀ cycIso0 h0 j hj,
            leafBlueVert_ne_v₀ hG e₀ cycIso0 h0 j hj⟩ := Subtype.ext h
        have hw' := congrArg (fun z ↦ (e₀ z).1) hs
        rw [hx_eq, e₀_leafBlueVert] at hw'; exact hw')
      refine ⟨⟨x_sub.1, mem_leafBranchNonRoot_iff.mpr ⟨hx_root, hx_neb⟩, x_sub.2⟩,
        Subtype.ext ?_⟩
      change (e₀ ⟨x_sub.1, x_sub.2⟩).1 = w
      rwa [show (⟨x_sub.1, x_sub.2⟩ : {u : V // u ≠ v₀}) = x_sub from Subtype.ext rfl]
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.ofBijective f hbij)
  have hv₀_mem : v₀ ∈ S_br ↔ j = leafTRoot hG u₀ e₀ cycIso0 v₀ := by
    simp only [S_br, mem_leafBranchNonRoot_iff]
    exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, (leafBlueVert_ne_v₀ hG e₀ cycIso0 h0 j hj).symm⟩⟩
  by_cases hj₀ : j = leafTRoot hG u₀ e₀ cycIso0 v₀
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hj₀).elim), ← hS'_eq]
    exact (Set.ncard_sdiff_singleton_add_one (hv₀_mem.mpr hj₀) (Set.toFinite S_br)).symm
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hj₀ h).elim), add_zero, ← hS'_eq]
    have hdiff : S' = S_br := Set.sdiff_singleton_eq_self (mt hv₀_mem.mp hj₀)
    rw [hdiff]

theorem maxPathVerts_leafBranchNonRoot_le_28 {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) {v₀ : V} {w₀ : W} (u₀ : {x : V // x ≠ v₀})
    (huniq : ∀ z : V, T.Adj v₀ z → z = u₀.1)
    (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀) {j : Fin (cycleLen G)} (hj : 1 ≤ j.1) :
    maxPathVerts (T.induce (leafBranchNonRoot hG u₀ e₀ cycIso0 h0 j hj)) ≤ 28 := by
  classical
  have avoid_le_27 : ∀ {x y : V} {q : T.Walk x y}, q.IsPath → v₀ ∉ q.support →
      (∀ z ∈ q.support, z ∈ leafBranchNonRoot hG u₀ e₀ cycIso0 h0 j hj) →
      q.support.length ≤ 27 := fun {x y} q hq hv₀_not hq_br ↦ by
    have hx : x ≠ v₀ := fun h ↦ hv₀_not (h ▸ q.start_mem_support)
    have hy : y ≠ v₀ := fun h ↦ hv₀_not (h ▸ q.end_mem_support)
    let q_del := liftWalkDeleteVertex q hx hy hv₀_not
    let q_G_del := q_del.map e₀.toHom
    let q_G : G.Walk (e₀ ⟨x, hx⟩).1 (e₀ ⟨y, hy⟩).1 := q_G_del.map ⟨Subtype.val, fun h ↦ h⟩
    have hqG_path : q_G.IsPath := ((liftWalkDeleteVertex_isPath hq hx hy hv₀_not).map
      e₀.injective).map Subtype.val_injective
    have hqG_br : ∀ w ∈ q_G.support, w ∈ branchNonRoot G (cycIso0 j).1 := fun w hw ↦ by
      dsimp only [q_G, q_G_del, q_del] at hw
      rw [Walk.support_map, Walk.support_map, List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩; rcases List.mem_map.mp hu with ⟨z, hz, rfl⟩
      have hzv : z.1 ∈ q.support := by
        rw [← liftWalkDeleteVertex_support_map q hx hy hv₀_not]; exact List.mem_map_of_mem hz
      obtain ⟨hroot, hneb⟩ := mem_leafBranchNonRoot_iff.mp (hq_br z.1 hzv)
      have hcr : cycRoot G (e₀ z).1 = (cycIso0 j).1 := by
        rw [← leafTRoot_spec hG u₀ e₀ cycIso0 z.2, hroot]
      have hne_c : (e₀ z).1 ≠ (cycIso0 j).1 := fun heq ↦ hneb (by
        have hsub : z = ⟨leafBlueVert hG e₀ cycIso0 h0 j hj,
            leafBlueVert_ne_v₀ hG e₀ cycIso0 h0 j hj⟩ :=
          e₀.injective (Subtype.ext (heq.trans (e₀_leafBlueVert hG e₀ cycIso0 h0 j hj).symm))
        exact congrArg Subtype.val hsub)
      exact mem_branchNonRoot_iff.mpr ⟨hcr, hne_c⟩
    have h27 := support_length_le_27_of_isPath_branchNonRoot hT hG hk hcomm (cycIso0 j).2
      hqG_path hqG_br
    have hlen : q_G.support.length = q.support.length := by
      dsimp only [q_G, q_G_del, q_del]
      rw [Walk.length_support, Walk.length_map, Walk.length_map, liftWalkDeleteVertex_length,
        Walk.length_support]
    omega
  have head_le_28 : ∀ {y : V} {p : T.Walk v₀ y}, p.IsPath →
      (∀ z ∈ p.support, z ∈ leafBranchNonRoot hG u₀ e₀ cycIso0 h0 j hj) →
      p.support.length ≤ 28 := fun {y} p hp hbr ↦ by
    cases p with
    | nil => simp
    | @cons _ w _ _ q =>
      have hq_not : v₀ ∉ q.support :=
        (List.nodup_cons.mp (Walk.support_cons _ _ ▸ hp.support_nodup)).1
      have hq27 := avoid_le_27 hp.of_cons hq_not fun z hz ↦ hbr z (List.mem_cons_of_mem _ hz)
      simp only [Walk.support_cons, List.length_cons] at hq27 ⊢; omega
  have path_le_28 : ∀ {a b : V} {p : T.Walk a b}, p.IsPath →
      (∀ z ∈ p.support, z ∈ leafBranchNonRoot hG u₀ e₀ cycIso0 h0 j hj) →
      p.support.length ≤ 28 := fun {a b} p hp hbr ↦ by
    by_cases hv₀ : v₀ ∈ p.support
    · have h_end : a = v₀ ∨ b = v₀ := by
        by_contra! hne
        let p₁ := p.takeUntil v₀ hv₀; let p₂ := p.dropUntil v₀ hv₀
        cases h1 : p₁.reverse with
        | nil =>
          exact hne.1 (Walk.eq_of_length_eq_zero (by simpa using congrArg Walk.length h1))
        | @cons _ y₁ _ hadj₁ _ =>
          cases h2 : p₂ with
          | nil => exact hne.2 rfl
          | @cons _ y₂ _ hadj₂ _ =>
            have hy₁_p₁ : y₁ ∈ p₁.support := by
              have : y₁ ∈ p₁.reverse.support := by rw [h1]; simp
              rwa [Walk.support_reverse, List.mem_reverse] at this
            have hy₂_p₂ : y₂ ∈ p₂.support.tail := by rw [h2]; simp
            have hsup : p.support = p₁.support ++ p₂.support.tail := by
              conv_lhs => rw [← Walk.take_spec p hv₀]; exact Walk.support_append _ _
            have hnd := hp.support_nodup
            rw [hsup, List.nodup_append] at hnd
            exact hnd.2.2 y₁ hy₁_p₁ y₂ hy₂_p₂ ((huniq y₁ hadj₁).trans (huniq y₂ hadj₂).symm)
      rcases h_end with rfl | rfl
      · exact head_le_28 hp hbr
      · have hrev := head_le_28 hp.reverse fun z hz ↦
          hbr z (by rwa [Walk.support_reverse, List.mem_reverse] at hz)
        rwa [Walk.support_reverse, List.length_reverse] at hrev
    · exact (avoid_le_27 hp hv₀ hbr).trans (by omega)
  set S := leafBranchNonRoot hG u₀ e₀ cycIso0 h0 j hj
  by_cases hne : Nonempty S
  · rw [maxPathVerts_eq_add_one]
    have hle : maxPathEdges (T.induce S) ≤ 27 := by
      rw [maxPathEdges_le_iff]
      intro a b p hp
      let p_T := p.map ⟨Subtype.val, fun h ↦ h⟩
      have hbr : ∀ z ∈ p_T.support, z ∈ S := fun z hz ↦ by
        rw [Walk.support_map] at hz; rcases List.mem_map.mp hz with ⟨u, _, rfl⟩; exact u.2
      have h28 := path_le_28 (hp.map Subtype.val_injective) hbr
      rw [Walk.length_support, Walk.length_map] at h28; omega
    omega
  · rw [maxPathVerts_def, ite_eq_right_iff.mpr fun h ↦ (hne h).elim]; omega

/-- Left side of the tree spine `T` at blue index `j`. -/
def leafLeftSet {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (u₀ : {x : V // x ≠ v₀}) (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (j : Fin (cycleLen G)) : Set V :=
  {x : V | (leafTRoot hG u₀ e₀ cycIso0 x).1 < j.1}

@[simp, grind =]
theorem mem_leafLeftSet_iff {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] {hG : G.IsUnicyclic} {v₀ : V} {w₀ : W}
    {u₀ : {x : V // x ≠ v₀}} {e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀}
    {cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)}
    {j : Fin (cycleLen G)} {x : V} :
    x ∈ leafLeftSet hG u₀ e₀ cycIso0 j ↔ (leafTRoot hG u₀ e₀ cycIso0 x).1 < j.1 := by
  unfold leafLeftSet; rfl

/-- Right side of the tree spine `T` at blue index `j`. -/
def leafRightSet {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (u₀ : {x : V // x ≠ v₀}) (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (j : Fin (cycleLen G)) : Set V :=
  {x : V | j.1 < (leafTRoot hG u₀ e₀ cycIso0 x).1}

@[simp, grind =]
theorem mem_leafRightSet_iff {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] {hG : G.IsUnicyclic} {v₀ : V} {w₀ : W}
    {u₀ : {x : V // x ≠ v₀}} {e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀}
    {cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G)}
    {j : Fin (cycleLen G)} {x : V} :
    x ∈ leafRightSet hG u₀ e₀ cycIso0 j ↔ j.1 < (leafTRoot hG u₀ e₀ cycIso0 x).1 := by
  unfold leafRightSet; rfl

private lemma exists_walk_leafBlueVert_of_leafTRoot_eq {V W : Type*} [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {v₀ : V} {w₀ : W} (u₀ : {x : V // x ≠ v₀}) (hu₀_adj : T.Adj v₀ u₀.1)
    (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀) {j : Fin (cycleLen G)} (hj : 1 ≤ j.1)
    {x : V} (hx : leafTRoot hG u₀ e₀ cycIso0 x = j) :
    ∃ p : T.Walk x (leafBlueVert hG e₀ cycIso0 h0 j hj),
      ∀ z ∈ p.support, leafTRoot hG u₀ e₀ cycIso0 z = j := by
  have walk_ne_v₀ : ∀ {y : V} (hy : y ≠ v₀), leafTRoot hG u₀ e₀ cycIso0 y = j →
      ∃ p : T.Walk y (leafBlueVert hG e₀ cycIso0 h0 j hj),
        ∀ z ∈ p.support, leafTRoot hG u₀ e₀ cycIso0 z = j := fun {y} hy hy_root ↦ by
    have hy_br : (e₀ ⟨y, hy⟩).1 ∈ branchSet G (cycIso0 j).1 := by
      rw [mem_branchSet_iff, ← leafTRoot_spec hG u₀ e₀ cycIso0 hy, hy_root]
    obtain ⟨pG, -, hpG_br⟩ := exists_branchSet_path hG (cycIso0 j).2 hy_br
      (self_mem_branchSet hG (cycIso0 j).2)
    have hw₀_not : w₀ ∉ pG.support := fun hm ↦ by
      have hcr : cycRoot G w₀ = (cycIso0 j).1 := mem_branchSet_iff.mp (hpG_br w₀ hm)
      rw [cycRoot_of_mem_cycleSet hG (h0 ▸ (cycIso0 ⟨0, cycleLen_pos hG⟩).2)] at hcr
      have := congrArg Fin.val (cycIso0.injective (Subtype.ext (h0.trans hcr)))
      dsimp at this; omega
    have hc_ne : (cycIso0 j).1 ≠ w₀ := fun h ↦ by
      have := congrArg Fin.val (cycIso0.injective (Subtype.ext (h.trans h0.symm)))
      dsimp at this; omega
    let p_del := liftWalkDeleteVertex pG (e₀ ⟨y, hy⟩).2 hc_ne hw₀_not
    let p_T := ((p_del.map e₀.symm.toHom).map ⟨Subtype.val, fun h ↦ h⟩).copy
      (congrArg Subtype.val (e₀.symm_apply_apply ⟨y, hy⟩))
      (by change (e₀.symm ⟨(cycIso0 j).1, hc_ne⟩).1 = leafBlueVert hG e₀ cycIso0 h0 j hj
          exact congrArg Subtype.val (e₀.injective (Subtype.ext
            ((congrArg Subtype.val (e₀.apply_symm_apply _)).trans
              (e₀_leafBlueVert hG e₀ cycIso0 h0 j hj).symm))))
    refine ⟨p_T, fun z hz ↦ ?_⟩
    dsimp only [p_T] at hz
    rw [Walk.support_copy, Walk.support_map, Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨u, hu, rfl⟩; rcases List.mem_map.mp hu with ⟨z', hz', rfl⟩
    have hmem_pG : z'.1 ∈ pG.support := by
      rw [← liftWalkDeleteVertex_support_map pG (e₀ ⟨y, hy⟩).2 hc_ne hw₀_not]
      exact List.mem_map_of_mem hz'
    have hne_v : (e₀.symm z').1 ≠ v₀ := (e₀.symm z').2
    change leafTRoot hG u₀ e₀ cycIso0 (e₀.symm z').1 = j
    apply cycIso0.injective; apply Subtype.ext
    rw [leafTRoot_spec hG u₀ e₀ cycIso0 hne_v]
    change cycRoot G (e₀ ⟨(e₀.symm z').1, hne_v⟩).1 = (cycIso0 j).1
    rw [show (⟨(e₀.symm z').1, hne_v⟩ : {u : V // u ≠ v₀}) = e₀.symm z' from Subtype.ext rfl,
      e₀.apply_symm_apply]
    exact mem_branchSet_iff.mp (hpG_br z'.1 hmem_pG)
  by_cases hxv : x = v₀
  · subst hxv
    obtain ⟨q, hq⟩ := walk_ne_v₀ u₀.2 ((leafTRoot_v₀ hG u₀ e₀ cycIso0).symm.trans hx)
    exact ⟨Walk.cons hu₀_adj q, fun z hz ↦ (List.mem_cons.mp hz).elim
      (fun h ↦ h ▸ hx) (fun h ↦ hq z h)⟩
  · exact walk_ne_v₀ hxv hx

/-- Simple walk along blue spine vertices of `T` from cycle index `a` to `b`. -/
theorem exists_walk_leafBlueVert_segment {V W : Type*} [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {v₀ : V} {w₀ : W} (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀)
    (a b : ℕ) (ha1 : 1 ≤ a) (hab : a ≤ b) (hbL : b < cycleLen G) :
    ∃ p : T.Walk
        (leafBlueVert hG e₀ cycIso0 h0 ⟨a, lt_of_le_of_lt hab hbL⟩ ha1)
        (leafBlueVert hG e₀ cycIso0 h0 ⟨b, hbL⟩ (le_trans ha1 hab)),
      ∀ z ∈ p.support, ∃ (t : Fin (cycleLen G)) (ht : 1 ≤ t.1),
        a ≤ t.1 ∧ t.1 ≤ b ∧ z = leafBlueVert hG e₀ cycIso0 h0 t ht := by
  have hL := three_le_cycleLen_of_isUnicyclic hG
  have := neZero_cycleLen hG
  have adj_step : ∀ (t : ℕ) (ht1 : 1 ≤ t) (htL : t + 1 < cycleLen G),
      T.Adj (leafBlueVert hG e₀ cycIso0 h0 ⟨t, lt_of_le_of_lt (Nat.le_succ t) htL⟩ ht1)
            (leafBlueVert hG e₀ cycIso0 h0 ⟨t + 1, htL⟩ (le_trans ht1 (Nat.le_succ t))) := by
    intro t ht1 htL
    let jt : Fin (cycleLen G) := ⟨t, by omega⟩
    let jt1 : Fin (cycleLen G) := ⟨t + 1, htL⟩
    have hjt1 : 1 ≤ jt1.1 := by dsimp [jt1]; omega
    have hadj_c : (cycleGraph (cycleLen G)).Adj jt jt1 := by
      have h := TauCeti.cycleGraph_adj_add_one hL jt
      rwa [show jt + 1 = jt1 by
        ext; rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < cycleLen G)]
        exact Nat.mod_eq_of_lt htL] at h
    have hadj_del : (G.deleteVertex w₀).Adj
        (e₀ ⟨leafBlueVert hG e₀ cycIso0 h0 jt ht1,
          leafBlueVert_ne_v₀ hG e₀ cycIso0 h0 jt ht1⟩)
        (e₀ ⟨leafBlueVert hG e₀ cycIso0 h0 jt1 hjt1,
          leafBlueVert_ne_v₀ hG e₀ cycIso0 h0 jt1 hjt1⟩) := by
      rw [deleteVertex_adj]
      rw [e₀_leafBlueVert, e₀_leafBlueVert]
      exact cycIso0.map_adj_iff.mpr hadj_c
    exact e₀.map_adj_iff.mp hadj_del
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero =>
    refine ⟨Walk.nil, fun z hz ↦ ?_⟩
    rw [List.mem_singleton.mp hz]
    exact ⟨⟨a, hbL⟩, ha1, le_rfl, Nat.le_add_right a 0, rfl⟩
  | succ d ih =>
    have h2 : a ≤ a + d := Nat.le_add_right a d
    have h3 : a + d < cycleLen G := Nat.lt_of_succ_lt hbL
    obtain ⟨p, hp⟩ := ih h2 h3
    refine ⟨p.concat (adj_step (a + d) (le_trans ha1 h2) hbL), fun z hz ↦ ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hzp | rfl
    · obtain ⟨t, ht, hta, htb, rfl⟩ := hp z hzp
      exact ⟨t, ht, hta, le_trans htb (Nat.le_succ _), rfl⟩
    · exact ⟨⟨a + d + 1, hbL⟩, le_trans ha1 (Nat.le_add_right a (d + 1)),
        Nat.le_add_right a (d + 1), le_rfl, rfl⟩

private lemma leafLeftSet_closed_of_adj {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (hbnr0 : branchNonRoot G w₀ = ∅) (u₀ : {x : V // x ≠ v₀})
    (huniq : ∀ z : V, T.Adj v₀ z → z = u₀.1)
    (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀) {j : Fin (cycleLen G)} (hj : 1 ≤ j.1)
    {a b : V} (hadj : T.Adj a b) (hb_ne : b ≠ leafBlueVert hG e₀ cycIso0 h0 j hj)
    (ha : a ∈ leafLeftSet hG u₀ e₀ cycIso0 j) :
    b ∈ leafLeftSet hG u₀ e₀ cycIso0 j := by
  rw [mem_leafLeftSet_iff] at ha ⊢
  rcases leafTRoot_adj_cases hG hbnr0 u₀ huniq e₀ cycIso0 h0 hadj with heq |
      ⟨j₁, j₂, h₁, h₂, rfl, rfl, hstep⟩
  · rwa [← heq]
  · rw [leafTRoot_leafBlueVert] at ha ⊢
    rcases hstep with h12 | h21
    · by_contra! hle
      have hj₂ : j₂ = j := Fin.ext (by omega)
      exact hb_ne (by subst hj₂; rfl)
    · omega

private lemma leafRightSet_closed_of_adj {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (hbnr0 : branchNonRoot G w₀ = ∅) (u₀ : {x : V // x ≠ v₀})
    (huniq : ∀ z : V, T.Adj v₀ z → z = u₀.1)
    (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀) {j : Fin (cycleLen G)} (hj : 1 ≤ j.1)
    {a b : V} (hadj : T.Adj a b) (hb_ne : b ≠ leafBlueVert hG e₀ cycIso0 h0 j hj)
    (ha : a ∈ leafRightSet hG u₀ e₀ cycIso0 j) :
    b ∈ leafRightSet hG u₀ e₀ cycIso0 j := by
  rw [mem_leafRightSet_iff] at ha ⊢
  rcases leafTRoot_adj_cases hG hbnr0 u₀ huniq e₀ cycIso0 h0 hadj with heq |
      ⟨j₁, j₂, h₁, h₂, rfl, rfl, hstep⟩
  · rwa [← heq]
  · rw [leafTRoot_leafBlueVert] at ha ⊢
    rcases hstep with h12 | h21
    · omega
    · by_contra! hle
      have hj₂ : j₂ = j := Fin.ext (by omega)
      exact hb_ne (by subst hj₂; rfl)

theorem leafLeftSet_component {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (hbnr0 : branchNonRoot G w₀ = ∅) (u₀ : {x : V // x ≠ v₀}) (hu₀_adj : T.Adj v₀ u₀.1)
    (huniq : ∀ z : V, T.Adj v₀ z → z = u₀.1)
    (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀) {j : Fin (cycleLen G)} (hj : 2 ≤ j.1) :
    ∃ c : (T.deleteVertex (leafBlueVert hG e₀ cycIso0 h0 j (by omega))).ConnectedComponent,
      ∀ z : {u : V // u ≠ leafBlueVert hG e₀ cycIso0 h0 j (by omega)},
        z ∈ c.supp ↔ z.1 ∈ leafLeftSet hG u₀ e₀ cycIso0 j := by
  let b := leafBlueVert hG e₀ cycIso0 h0 j (by omega)
  let b₁ := leafBlueVert hG e₀ cycIso0 h0 ⟨1, by omega⟩ le_rfl
  have hb₁_ne : b₁ ≠ b := fun h ↦ by
    have := congrArg Fin.val (leafBlueVert_inj hG e₀ cycIso0 h0 le_rfl (by omega) h)
    dsimp at this; omega
  let c := (T.deleteVertex b).connectedComponentMk ⟨b₁, hb₁_ne⟩
  refine ⟨c, fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
  · rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hz
    obtain ⟨p⟩ := hz.symm
    have hwalk : ∀ {u v : {x : V // x ≠ b}}, (T.deleteVertex b).Walk u v →
        u.1 ∈ leafLeftSet hG u₀ e₀ cycIso0 j → v.1 ∈ leafLeftSet hG u₀ e₀ cycIso0 j := by
      intro u v q hu; induction q with
      | nil => exact hu
      | @cons x y _ hadj _ ih =>
        exact ih (leafLeftSet_closed_of_adj hG hbnr0 u₀ huniq e₀ cycIso0 h0 (by omega) hadj y.2 hu)
    exact hwalk p (by rw [mem_leafLeftSet_iff, leafTRoot_leafBlueVert]; exact hj)
  · rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    rw [mem_leafLeftSet_iff] at hz
    let jz := leafTRoot hG u₀ e₀ cycIso0 z.1
    have hjz : 1 ≤ jz.1 := one_le_leafTRoot hG hbnr0 u₀ e₀ cycIso0 h0 z.1
    obtain ⟨p₁, hp₁⟩ := exists_walk_leafBlueVert_of_leafTRoot_eq hG u₀ hu₀_adj e₀ cycIso0 h0
      hjz rfl
    obtain ⟨p₂, hp₂⟩ := exists_walk_leafBlueVert_segment hG e₀ cycIso0 h0 1 jz.1 le_rfl hjz jz.2
    let p_all := p₁.append p₂.reverse
    have hb_not : b ∉ p_all.support := fun hm ↦ by
      rw [Walk.support_append, List.mem_append] at hm
      rcases hm with hm₁ | hm₂
      · have hr := hp₁ b hm₁
        rw [leafTRoot_leafBlueVert] at hr
        have : j.1 = jz.1 := congrArg Fin.val hr; omega
      · have hm₂' : b ∈ p₂.support := by
          have := List.mem_of_mem_tail hm₂; rwa [Walk.support_reverse, List.mem_reverse] at this
        obtain ⟨t, ht, _, htb, hbt⟩ := hp₂ b hm₂'
        have := congrArg Fin.val (leafBlueVert_inj hG e₀ cycIso0 h0 (by omega) ht hbt)
        omega
    exact ⟨liftWalkDeleteVertex p_all z.2 hb₁_ne hb_not⟩

theorem leafRightSet_component {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (hbnr0 : branchNonRoot G w₀ = ∅) (u₀ : {x : V // x ≠ v₀}) (hu₀_adj : T.Adj v₀ u₀.1)
    (huniq : ∀ z : V, T.Adj v₀ z → z = u₀.1)
    (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀) {j : Fin (cycleLen G)}
    (hj1 : 1 ≤ j.1) (hjL : j.1 + 1 < cycleLen G) :
    ∃ c : (T.deleteVertex (leafBlueVert hG e₀ cycIso0 h0 j hj1)).ConnectedComponent,
      ∀ z : {u : V // u ≠ leafBlueVert hG e₀ cycIso0 h0 j hj1},
        z ∈ c.supp ↔ z.1 ∈ leafRightSet hG u₀ e₀ cycIso0 j := by
  let b := leafBlueVert hG e₀ cycIso0 h0 j hj1
  let j_last : Fin (cycleLen G) := ⟨cycleLen G - 1, by omega⟩
  let b_last := leafBlueVert hG e₀ cycIso0 h0 j_last (by dsimp [j_last]; omega)
  have hb_last_ne : b_last ≠ b := fun h ↦ by
    have := congrArg Fin.val (leafBlueVert_inj hG e₀ cycIso0 h0 (by dsimp [j_last]; omega) hj1 h)
    dsimp [j_last] at this; omega
  let c := (T.deleteVertex b).connectedComponentMk ⟨b_last, hb_last_ne⟩
  refine ⟨c, fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
  · rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hz
    obtain ⟨p⟩ := hz.symm
    have hwalk : ∀ {u v : {x : V // x ≠ b}}, (T.deleteVertex b).Walk u v →
        u.1 ∈ leafRightSet hG u₀ e₀ cycIso0 j → v.1 ∈ leafRightSet hG u₀ e₀ cycIso0 j := by
      intro u v q hu; induction q with
      | nil => exact hu
      | @cons x y _ hadj _ ih =>
        exact ih (leafRightSet_closed_of_adj hG hbnr0 u₀ huniq e₀ cycIso0 h0 hj1 hadj y.2 hu)
    exact hwalk p (by rw [mem_leafRightSet_iff, leafTRoot_leafBlueVert]; dsimp [j_last]; omega)
  · rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    rw [mem_leafRightSet_iff] at hz
    let jz := leafTRoot hG u₀ e₀ cycIso0 z.1
    have hjz : 1 ≤ jz.1 := one_le_leafTRoot hG hbnr0 u₀ e₀ cycIso0 h0 z.1
    obtain ⟨p₁, hp₁⟩ := exists_walk_leafBlueVert_of_leafTRoot_eq hG u₀ hu₀_adj e₀ cycIso0 h0
      hjz rfl
    obtain ⟨p₂, hp₂⟩ := exists_walk_leafBlueVert_segment hG e₀ cycIso0 h0 jz.1 (cycleLen G - 1)
      hjz (by have := jz.2; omega) (by omega)
    let p_all := p₁.append p₂
    have hb_not : b ∉ p_all.support := fun hm ↦ by
      rw [Walk.support_append, List.mem_append] at hm
      rcases hm with hm₁ | hm₂
      · have hr := hp₁ b hm₁
        rw [leafTRoot_leafBlueVert] at hr
        have : j.1 = jz.1 := congrArg Fin.val hr; omega
      · obtain ⟨t, ht, _, _, hbt⟩ := hp₂ b (List.mem_of_mem_tail hm₂)
        have := congrArg Fin.val (leafBlueVert_inj hG e₀ cycIso0 h0 hj1 ht hbt)
        omega
    exact ⟨liftWalkDeleteVertex p_all z.2 hb_last_ne hb_not⟩

theorem reachable_leafBlueVert_of_nonBlue {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (hbnr0 : branchNonRoot G w₀ = ∅) (u₀ : {x : V // x ≠ v₀}) (hu₀_adj : T.Adj v₀ u₀.1)
    (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀) {x : V}
    (hx_nonblue : ∀ (j : Fin (cycleLen G)) (hj : 1 ≤ j.1), x ≠ leafBlueVert hG e₀ cycIso0 h0 j hj)
    {y : V} (hy_root : leafTRoot hG u₀ e₀ cycIso0 y ≠ leafTRoot hG u₀ e₀ cycIso0 x) :
    let jx := leafTRoot hG u₀ e₀ cycIso0 x
    have hjx : 1 ≤ jx.1 := one_le_leafTRoot hG hbnr0 u₀ e₀ cycIso0 h0 x
    have hyx : y ≠ x := fun h ↦ hy_root (congrArg _ h)
    (T.deleteVertex x).Reachable ⟨y, hyx⟩
      ⟨leafBlueVert hG e₀ cycIso0 h0 jx hjx, (hx_nonblue jx hjx).symm⟩ := by
  intro jx hjx hyx
  let jy := leafTRoot hG u₀ e₀ cycIso0 y
  have hjy : 1 ≤ jy.1 := one_le_leafTRoot hG hbnr0 u₀ e₀ cycIso0 h0 y
  obtain ⟨p₁, hp₁⟩ := exists_walk_leafBlueVert_of_leafTRoot_eq hG u₀ hu₀_adj e₀ cycIso0 h0 hjy rfl
  have hx_not_p₁ : x ∉ p₁.support := fun hm ↦ hy_root (hp₁ x hm).symm
  have hblue_seg : (T.deleteVertex x).Reachable
      ⟨leafBlueVert hG e₀ cycIso0 h0 jy hjy, (hx_nonblue jy hjy).symm⟩
      ⟨leafBlueVert hG e₀ cycIso0 h0 jx hjx, (hx_nonblue jx hjx).symm⟩ := by
    rcases lt_or_gt_of_ne (fun h ↦ hy_root (Fin.ext h)) with hlt | hgt
    · obtain ⟨p₂, hp₂⟩ := exists_walk_leafBlueVert_segment hG e₀ cycIso0 h0 jy.1 jx.1 hjy
        hlt.le jx.2
      have hx_not : x ∉ p₂.support := fun hm ↦ by
        obtain ⟨t, ht, _, _, rfl⟩ := hp₂ x hm; exact hx_nonblue t ht rfl
      exact ⟨liftWalkDeleteVertex p₂ (hx_nonblue jy hjy).symm (hx_nonblue jx hjx).symm hx_not⟩
    · obtain ⟨p₂, hp₂⟩ := exists_walk_leafBlueVert_segment hG e₀ cycIso0 h0 jx.1 jy.1 hjx
        hgt.le jy.2
      have hx_not : x ∉ p₂.reverse.support := fun hm ↦ by
        rw [Walk.support_reverse, List.mem_reverse] at hm
        obtain ⟨t, ht, _, _, rfl⟩ := hp₂ x hm; exact hx_nonblue t ht rfl
      exact ⟨liftWalkDeleteVertex p₂.reverse (hx_nonblue jy hjy).symm (hx_nonblue jx hjx).symm
        hx_not⟩
  exact Reachable.trans ⟨liftWalkDeleteVertex p₁ hyx (hx_nonblue jy hjy).symm hx_not_p₁⟩ hblue_seg

theorem deleteVertex_v₀_connected {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (hbnr0 : branchNonRoot G w₀ = ∅) (hw₀ : w₀ ∈ cycleSet G)
    (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀) :
    (T.deleteVertex v₀).Connected := by
  classical
  have hsum := ncard_cycRootNeComp_add_ncard_branchNonRoot hG hw₀
  rw [hbnr0, Set.ncard_empty, add_zero] at hsum
  have huniv : (cycRootNeComp hG hw₀).supp = Set.univ := by
    by_contra hne
    have hlt : (cycRootNeComp hG hw₀).supp.ncard < Fintype.card {u : W // u ≠ w₀} := by
      have hss : (cycRootNeComp hG hw₀).supp.toFinset ⊂ Finset.univ := by
        rw [Finset.ssubset_univ_iff]; intro hu; apply hne
        ext z; rw [← Set.mem_toFinset, hu]; simp
      have hlt' := Finset.card_lt_card hss
      rwa [← Set.ncard_coe_finset, Set.coe_toFinset, Finset.card_univ] at hlt'
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hlt
    omega
  obtain ⟨y_w, _⟩ := (cycRootNeComp hG hw₀).nonempty_supp
  have hne_w : Nonempty {u : W // u ≠ w₀} := ⟨y_w⟩
  have hconn_G : (G.deleteVertex w₀).Connected := by
    refine ⟨fun a b ↦ ?_⟩
    have ha : a ∈ (cycRootNeComp hG hw₀).supp := by rw [huniv]; trivial
    have hb : b ∈ (cycRootNeComp hG hw₀).supp := by rw [huniv]; trivial
    rw [ConnectedComponent.mem_supp_iff] at ha hb
    exact ConnectedComponent.eq.mp (ha.trans hb.symm)
  have hne_v : Nonempty {u : V // u ≠ v₀} := ⟨e₀.symm y_w⟩
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨p⟩ := hconn_G.preconnected (e₀ a) (e₀ b)
  exact ⟨(p.map e₀.symm.toHom).copy (e₀.symm_apply_apply a) (e₀.symm_apply_apply b)⟩

theorem blue_comp_subset_leafBranchNonRoot {V W : Type*} [Fintype W] {T : SimpleGraph V}
    {G : SimpleGraph W} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v₀ : V} {w₀ : W}
    (hbnr0 : branchNonRoot G w₀ = ∅) (u₀ : {x : V // x ≠ v₀})
    (huniq : ∀ z : V, T.Adj v₀ z → z = u₀.1)
    (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀) {j : Fin (cycleLen G)} (hj : 1 ≤ j.1)
    (c : (T.deleteVertex (leafBlueVert hG e₀ cycIso0 h0 j hj)).ConnectedComponent)
    {y₀ : {u : V // u ≠ leafBlueVert hG e₀ cycIso0 h0 j hj}} (hy₀ : y₀ ∈ c.supp)
    (hy₀_r : leafTRoot hG u₀ e₀ cycIso0 y₀.1 = j) :
    Subtype.val '' c.supp ⊆ leafBranchNonRoot hG u₀ e₀ cycIso0 h0 j hj := by
  rintro y ⟨z, hz, rfl⟩
  have hwalk_eq : ∀ {a d : {u : V // u ≠ leafBlueVert hG e₀ cycIso0 h0 j hj}},
      (T.deleteVertex (leafBlueVert hG e₀ cycIso0 h0 j hj)).Walk a d →
      leafTRoot hG u₀ e₀ cycIso0 a.1 = j → leafTRoot hG u₀ e₀ cycIso0 d.1 = j := by
    intro a d q ha; induction q with
    | nil => exact ha
    | @cons u v _ hadj _ ih =>
      apply ih
      rcases leafTRoot_adj_cases hG hbnr0 u₀ huniq e₀ cycIso0 h0 hadj with heqr |
          ⟨j₁, _, h₁, _, hu_b, _, _⟩
      · exact heqr ▸ ha
      · exfalso
        change u.1 = leafBlueVert hG e₀ cycIso0 h0 j₁ h₁ at hu_b
        have hj₁ : j₁ = j := by rw [← ha, hu_b, leafTRoot_leafBlueVert]
        subst hj₁; exact u.2 hu_b
  rw [ConnectedComponent.mem_supp_iff] at hy₀ hz
  obtain ⟨q⟩ := ConnectedComponent.eq.mp (hy₀.trans hz.symm)
  exact mem_leafBranchNonRoot_iff.mpr ⟨hwalk_eq q hy₀_r, z.2⟩

theorem ncard_comp_eq_of_supp_iff {V : Type*} {T : SimpleGraph V} {x : V}
    (c : (T.deleteVertex x).ConnectedComponent) (S : Set V) (hxS : x ∉ S)
    (hiff : ∀ z : {u : V // u ≠ x}, z ∈ c.supp ↔ z.1 ∈ S) :
    c.supp.ncard = S.ncard := by
  have himg : Subtype.val '' c.supp = S := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact (hiff z).mp hz
    · intro hy; exact ⟨⟨y, fun h ↦ hxS (h ▸ hy)⟩, (hiff _).mpr hy, rfl⟩
  rw [← Set.ncard_image_of_injective c.supp Subtype.val_injective, himg]

/-- Every heavy-spine vertex `x` of `T` lies on `leafBlueVert` (`2 ≤ j.1`, `j.1 + 1 < cycleLen G`)
with `T.deleteVertex x` having exactly two long components (left and right spine sides) and
`shortCompVerts T x = (leafBranchNonRoot ... j hj).ncard`. -/
theorem isHeavySpine_tree_sides {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) {K : ℕ} {v₀ : V} {w₀ : W}
    (hbnr0 : branchNonRoot G w₀ = ∅) (u₀ : {x : V // x ≠ v₀})
    (hu₀_adj : T.Adj v₀ u₀.1) (huniq : ∀ z : V, T.Adj v₀ z → z = u₀.1)
    (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀) {x : V} (hx : IsHeavySpine T K x) :
    ∃ (j : Fin (cycleLen G)) (hj : 1 ≤ j.1),
      x = leafBlueVert hG e₀ cycIso0 h0 j hj ∧ 2 ≤ j.1 ∧ j.1 + 1 < cycleLen G ∧
      shortCompVerts T x = (leafBranchNonRoot hG u₀ e₀ cycIso0 h0 j hj).ncard ∧
      ∃ cL cR : (T.deleteVertex x).ConnectedComponent,
        (∀ z : {u : V // u ≠ x}, z ∈ cL.supp ↔ z.1 ∈ leafLeftSet hG u₀ e₀ cycIso0 j) ∧
        (∀ z : {u : V // u ≠ x}, z ∈ cR.supp ↔ z.1 ∈ leafRightSet hG u₀ e₀ cycIso0 j) ∧
        IsLongComp T x cL ∧ IsLongComp T x cR ∧
        ∀ c : (T.deleteVertex x).ConnectedComponent,
          c = cL ∨ c = cR ∨
            (Subtype.val '' c.supp ⊆ leafBranchNonRoot hG u₀ e₀ cycIso0 h0 j hj ∧
              ¬ IsLongComp T x c) := by
  classical
  rw [isHeavySpine_iff, hasTwoLongComps_iff] at hx
  rcases hx with ⟨⟨c₁, c₂, hc₁₂, hc₁, hc₂⟩, _⟩
  have hxv₀ : x ≠ v₀ := by
    rintro rfl
    have hconn_T := deleteVertex_v₀_connected hG hbnr0
      (h0 ▸ (cycIso0 ⟨0, cycleLen_pos hG⟩).2) e₀
    obtain ⟨y₁, hy₁⟩ := c₁.nonempty_supp; obtain ⟨y₂, hy₂⟩ := c₂.nonempty_supp
    rw [ConnectedComponent.mem_supp_iff] at hy₁ hy₂
    exact hc₁₂ (hy₁.symm.trans ((ConnectedComponent.eq.mpr (hconn_T.preconnected y₁ y₂)).trans hy₂))
  have hx_blue : ∃ (j : Fin (cycleLen G)) (hj : 1 ≤ j.1),
      x = leafBlueVert hG e₀ cycIso0 h0 j hj := by
    by_contra hx_nb; push Not at hx_nb
    let jx := leafTRoot hG u₀ e₀ cycIso0 x
    have hjx := one_le_leafTRoot hG hbnr0 u₀ e₀ cycIso0 h0 x
    let cb := (T.deleteVertex x).connectedComponentMk
      ⟨leafBlueVert hG e₀ cycIso0 h0 jx hjx, (hx_nb jx hjx).symm⟩
    have not_long : ∀ c : (T.deleteVertex x).ConnectedComponent,
        c ≠ cb → ¬ IsLongComp T x c := fun c hne hlong ↦ by
      have hsub : Subtype.val '' c.supp ⊆ leafBranchNonRoot hG u₀ e₀ cycIso0 h0 jx hjx := by
        rintro y ⟨z, hz, rfl⟩
        have hz_r : leafTRoot hG u₀ e₀ cycIso0 z.1 = jx := by
          by_contra hr
          rw [ConnectedComponent.mem_supp_iff] at hz
          exact hne (hz.symm.trans (ConnectedComponent.eq.mpr
            (reachable_leafBlueVert_of_nonBlue hG hbnr0 u₀ hu₀_adj e₀ cycIso0 h0 hx_nb hr)))
        exact mem_leafBranchNonRoot_iff.mpr ⟨hz_r, fun hzb ↦ by
          rw [ConnectedComponent.mem_supp_iff] at hz
          exact hne (hz.symm.trans
            (by rw [show z = ⟨_, (hx_nb jx hjx).symm⟩ from Subtype.ext hzb]))⟩
      have hle := (maxPathVerts_toSimpleGraph_le_of_subset c hsub).trans
        (maxPathVerts_leafBranchNonRoot_le_28 hT hG hk hcomm u₀ huniq e₀ cycIso0 h0 hjx)
      rw [isLongComp_iff] at hlong; omega
    by_cases h1 : c₁ = cb
    · exact not_long c₂ (fun h ↦ hc₁₂ (h1.trans h.symm)) hc₂
    · exact not_long c₁ h1 hc₁
  rcases hx_blue with ⟨j, hj, rfl⟩
  let b := leafBlueVert hG e₀ cycIso0 h0 j hj
  have hcomp_br_short : ∀ c : (T.deleteVertex b).ConnectedComponent,
      (∃ y ∈ c.supp, leafTRoot hG u₀ e₀ cycIso0 y.1 = j) → ¬ IsLongComp T b c := by
    intro c ⟨y₀, hy₀, hy₀_r⟩ hlong
    have hsub := blue_comp_subset_leafBranchNonRoot hG hbnr0 u₀ huniq e₀ cycIso0 h0 hj c hy₀ hy₀_r
    have hle := (maxPathVerts_toSimpleGraph_le_of_subset c hsub).trans
      (maxPathVerts_leafBranchNonRoot_le_28 hT hG hk hcomm u₀ huniq e₀ cycIso0 h0 hj)
    rw [isLongComp_iff] at hlong; omega
  have hside_of_long : ∀ c : (T.deleteVertex b).ConnectedComponent, IsLongComp T b c →
      (∀ z ∈ c.supp, z.1 ∈ leafLeftSet hG u₀ e₀ cycIso0 j) ∨
      (∀ z ∈ c.supp, z.1 ∈ leafRightSet hG u₀ e₀ cycIso0 j) := by
    intro c hlong; obtain ⟨y₀, hy₀⟩ := c.nonempty_supp
    rcases lt_trichotomy (leafTRoot hG u₀ e₀ cycIso0 y₀.1).1 j.1 with hlt | heqj | hgt
    · left
      have hj2 : 2 ≤ j.1 := by have := one_le_leafTRoot hG hbnr0 u₀ e₀ cycIso0 h0 y₀.1; omega
      obtain ⟨cL, hcL⟩ := leafLeftSet_component hG hbnr0 u₀ hu₀_adj huniq e₀ cycIso0 h0 hj2
      have hceq : c = cL := by
        rw [← (ConnectedComponent.mem_supp_iff c y₀).mp hy₀,
          ← (ConnectedComponent.mem_supp_iff cL y₀).mp ((hcL y₀).mpr hlt)]
      intro z hz; exact (hcL z).mp (hceq ▸ hz)
    · exact absurd hlong (hcomp_br_short c ⟨y₀, hy₀, Fin.ext heqj⟩)
    · right
      have hjL : j.1 + 1 < cycleLen G := by have := (leafTRoot hG u₀ e₀ cycIso0 y₀.1).2; omega
      obtain ⟨cR, hcR⟩ := leafRightSet_component hG hbnr0 u₀ hu₀_adj huniq e₀ cycIso0 h0 hj hjL
      have hceq : c = cR := by
        rw [← (ConnectedComponent.mem_supp_iff c y₀).mp hy₀,
          ← (ConnectedComponent.mem_supp_iff cR y₀).mp ((hcR y₀).mpr hgt)]
      intro z hz; exact (hcR z).mp (hceq ▸ hz)
  have hL_ex : ∃ c, IsLongComp T b c ∧ ∀ z ∈ c.supp, z.1 ∈ leafLeftSet hG u₀ e₀ cycIso0 j := by
    rcases hside_of_long c₁ hc₁ with h1L | h1R
    · exact ⟨c₁, hc₁, h1L⟩
    · rcases hside_of_long c₂ hc₂ with h2L | h2R
      · exact ⟨c₂, hc₂, h2L⟩
      · exfalso; obtain ⟨y₁, hy₁⟩ := c₁.nonempty_supp; obtain ⟨y₂, hy₂⟩ := c₂.nonempty_supp
        have hjL : j.1 + 1 < cycleLen G := by
          have := (leafTRoot hG u₀ e₀ cycIso0 y₁.1).2
          have := h1R y₁ hy₁; rw [mem_leafRightSet_iff] at this; omega
        obtain ⟨cR, hcR⟩ := leafRightSet_component hG hbnr0 u₀ hu₀_adj huniq e₀ cycIso0 h0 hj hjL
        have hc₁_eq : c₁ = cR := by
          rw [← (ConnectedComponent.mem_supp_iff c₁ y₁).mp hy₁,
            ← (ConnectedComponent.mem_supp_iff cR y₁).mp ((hcR y₁).mpr (h1R y₁ hy₁))]
        have hc₂_eq : c₂ = cR := by
          rw [← (ConnectedComponent.mem_supp_iff c₂ y₂).mp hy₂,
            ← (ConnectedComponent.mem_supp_iff cR y₂).mp ((hcR y₂).mpr (h2R y₂ hy₂))]
        exact hc₁₂ (hc₁_eq.trans hc₂_eq.symm)
  have hR_ex : ∃ c, IsLongComp T b c ∧ ∀ z ∈ c.supp, z.1 ∈ leafRightSet hG u₀ e₀ cycIso0 j := by
    rcases hside_of_long c₁ hc₁ with h1L | h1R
    · rcases hside_of_long c₂ hc₂ with h2L | h2R
      · exfalso; obtain ⟨y₁, hy₁⟩ := c₁.nonempty_supp; obtain ⟨y₂, hy₂⟩ := c₂.nonempty_supp
        have hj2 : 2 ≤ j.1 := by
          have := one_le_leafTRoot hG hbnr0 u₀ e₀ cycIso0 h0 y₁.1
          have := h1L y₁ hy₁; rw [mem_leafLeftSet_iff] at this; omega
        obtain ⟨cL, hcL⟩ := leafLeftSet_component hG hbnr0 u₀ hu₀_adj huniq e₀ cycIso0 h0 hj2
        have hc₁_eq : c₁ = cL := by
          rw [← (ConnectedComponent.mem_supp_iff c₁ y₁).mp hy₁,
            ← (ConnectedComponent.mem_supp_iff cL y₁).mp ((hcL y₁).mpr (h1L y₁ hy₁))]
        have hc₂_eq : c₂ = cL := by
          rw [← (ConnectedComponent.mem_supp_iff c₂ y₂).mp hy₂,
            ← (ConnectedComponent.mem_supp_iff cL y₂).mp ((hcL y₂).mpr (h2L y₂ hy₂))]
        exact hc₁₂ (hc₁_eq.trans hc₂_eq.symm)
      · exact ⟨c₂, hc₂, h2R⟩
    · exact ⟨c₁, hc₁, h1R⟩
  obtain ⟨cL_long, hcL_long, hcL_mem⟩ := hL_ex
  obtain ⟨cR_long, hcR_long, hcR_mem⟩ := hR_ex
  obtain ⟨yL, hyL⟩ := cL_long.nonempty_supp; obtain ⟨yR, hyR⟩ := cR_long.nonempty_supp
  have hj2 : 2 ≤ j.1 := by
    have := one_le_leafTRoot hG hbnr0 u₀ e₀ cycIso0 h0 yL.1
    have := hcL_mem yL hyL; rw [mem_leafLeftSet_iff] at this; omega
  have hjL : j.1 + 1 < cycleLen G := by
    have := (leafTRoot hG u₀ e₀ cycIso0 yR.1).2
    have := hcR_mem yR hyR; rw [mem_leafRightSet_iff] at this; omega
  obtain ⟨cL, hcL⟩ := leafLeftSet_component hG hbnr0 u₀ hu₀_adj huniq e₀ cycIso0 h0 hj2
  obtain ⟨cR, hcR⟩ := leafRightSet_component hG hbnr0 u₀ hu₀_adj huniq e₀ cycIso0 h0 hj hjL
  have hcL_eq : cL_long = cL := by
    rw [← (ConnectedComponent.mem_supp_iff cL_long yL).mp hyL,
      ← (ConnectedComponent.mem_supp_iff cL yL).mp ((hcL yL).mpr (hcL_mem yL hyL))]
  have hcR_eq : cR_long = cR := by
    rw [← (ConnectedComponent.mem_supp_iff cR_long yR).mp hyR,
      ← (ConnectedComponent.mem_supp_iff cR yR).mp ((hcR yR).mpr (hcR_mem yR hyR))]
  have hcomp_cases : ∀ c : (T.deleteVertex b).ConnectedComponent,
      c = cL ∨ c = cR ∨
        (Subtype.val '' c.supp ⊆ leafBranchNonRoot hG u₀ e₀ cycIso0 h0 j hj ∧
          ¬ IsLongComp T b c) := fun c ↦ by
    obtain ⟨y, hy⟩ := c.nonempty_supp
    rcases lt_trichotomy (leafTRoot hG u₀ e₀ cycIso0 y.1).1 j.1 with hlt | heqj | hgt
    · left; rw [← (ConnectedComponent.mem_supp_iff c y).mp hy,
        ← (ConnectedComponent.mem_supp_iff cL y).mp ((hcL y).mpr hlt)]
    · right; right
      exact ⟨blue_comp_subset_leafBranchNonRoot hG hbnr0 u₀ huniq e₀ cycIso0 h0 hj c hy
        (Fin.ext heqj), hcomp_br_short c ⟨y, hy, Fin.ext heqj⟩⟩
    · right; left; rw [← (ConnectedComponent.mem_supp_iff c y).mp hy,
        ← (ConnectedComponent.mem_supp_iff cR y).mp ((hcR y).mpr hgt)]
  have hshort_eq : shortCompVerts T b = (leafBranchNonRoot hG u₀ e₀ cycIso0 h0 j hj).ncard := by
    rw [shortCompVerts_def]
    let S_sh : Set {u : V // u ≠ b} :=
      {z | ¬ IsLongComp T b ((T.deleteVertex b).connectedComponentMk z)}
    have hmem_iff : ∀ z : {u : V // u ≠ b},
        z ∈ S_sh ↔ z.1 ∈ leafBranchNonRoot hG u₀ e₀ cycIso0 h0 j hj := fun z ↦ by
      simp only [S_sh, Set.mem_ofPred_eq]
      constructor
      · intro hz; by_contra hnot
        have hne : leafTRoot hG u₀ e₀ cycIso0 z.1 ≠ j :=
          fun h ↦ hnot (mem_leafBranchNonRoot_iff.mpr ⟨h, z.2⟩)
        rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
        · exact hz ((ConnectedComponent.mem_supp_iff cL z).mp ((hcL z).mpr hlt) ▸
            hcL_eq ▸ hcL_long)
        · exact hz ((ConnectedComponent.mem_supp_iff cR z).mp ((hcR z).mpr hgt) ▸
            hcR_eq ▸ hcR_long)
      · intro hz
        exact hcomp_br_short ((T.deleteVertex b).connectedComponentMk z)
          ⟨z, (ConnectedComponent.mem_supp_iff _ z).mpr rfl, (mem_leafBranchNonRoot_iff.mp hz).1⟩
    have himg : Subtype.val '' S_sh = leafBranchNonRoot hG u₀ e₀ cycIso0 h0 j hj := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩; exact (hmem_iff z).mp hz
      · intro hy; have hyb := (mem_leafBranchNonRoot_iff.mp hy).2
        exact ⟨⟨y, hyb⟩, (hmem_iff ⟨y, hyb⟩).mpr hy, rfl⟩
    change S_sh.ncard = _
    rw [← Set.ncard_image_of_injective S_sh Subtype.val_injective, himg]
  exact ⟨j, hj, rfl, hj2, hjL, hshort_eq, cL, cR, hcL, hcR, hcL_eq ▸ hcL_long, hcR_eq ▸ hcR_long,
    hcomp_cases⟩

theorem card_isHeavySpine_tree_le {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {G : SimpleGraph W} [DecidableRel G.Adj]
    (hT : T.IsTree) (hG : G.IsUnicyclic) {k : ℕ} (hk : Fintype.card V / 2 + 2 ≤ k)
    (hcomm : T.HasCommonCards G k) {K : ℕ} {v₀ : V} {w₀ : W}
    (hbnr0 : branchNonRoot G w₀ = ∅) (u₀ : {x : V // x ≠ v₀})
    (hu₀_adj : T.Adj v₀ u₀.1) (huniq : ∀ z : V, T.Adj v₀ z → z = u₀.1)
    (e₀ : T.deleteVertex v₀ ≃g G.deleteVertex w₀)
    (cycIso0 : cycleGraph (cycleLen G) ≃g G.induce (cycleSet G))
    (h0 : (cycIso0 ⟨0, cycleLen_pos hG⟩).1 = w₀)
    (hbr_le : ∀ (j : Fin (cycleLen G)), 1 ≤ j.1 → (branchNonRoot G (cycIso0 j).1).ncard ≤ K)
    (greenFinset : Finset W)
    (hgreen : ∀ w : W, w ∈ greenFinset ↔ w ∈ cycleSet G ∧ (branchNonRoot G w).ncard = K) :
    {x : V | IsHeavySpine T K x}.ncard ≤ greenFinset.card + 1 := by
  classical
  let TH := Finset.univ.filter fun x : V ↦ IsHeavySpine T K x
  let j₀ := leafTRoot hG u₀ e₀ cycIso0 v₀
  let G_img := insert (cycIso0 j₀).1 greenFinset
  have hTH_eq : {x : V | IsHeavySpine T K x}.ncard = TH.card := by
    rw [← Set.ncard_coe_finset TH]; congr 1; ext x; simp [TH]
  have hsub : TH.image (fun x ↦ (cycIso0 (leafTRoot hG u₀ e₀ cycIso0 x)).1) ⊆ G_img := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    have hxH := (Finset.mem_filter.mp hx).2
    obtain ⟨j, hj, rfl, _, _, hshort, _⟩ := isHeavySpine_tree_sides hT hG hk hcomm hbnr0 u₀
      hu₀_adj huniq e₀ cycIso0 h0 hxH
    rw [leafTRoot_leafBlueVert]
    rw [isHeavySpine_iff] at hxH
    have hnc := ncard_leafBranchNonRoot hG u₀ e₀ cycIso0 h0 j hj
    by_cases hj_eq : j = j₀
    · rw [hj_eq]; exact Finset.mem_insert_self _ _
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hj_eq h).elim), add_zero] at hnc
      have hK_eq : (branchNonRoot G (cycIso0 j).1).ncard = K := by
        have := hbr_le j hj; omega
      exact Finset.mem_insert_of_mem ((hgreen _).mpr ⟨(cycIso0 j).2, hK_eq⟩)
  have hinj : Set.InjOn (fun x ↦ (cycIso0 (leafTRoot hG u₀ e₀ cycIso0 x)).1) (TH : Set V) := by
    intro x₁ hx₁ x₂ hx₂ heq
    obtain ⟨j₁, h₁, rfl, _⟩ := isHeavySpine_tree_sides hT hG hk hcomm hbnr0 u₀ hu₀_adj huniq e₀
      cycIso0 h0 (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).2
    obtain ⟨j₂, h₂, rfl, _⟩ := isHeavySpine_tree_sides hT hG hk hcomm hbnr0 u₀ hu₀_adj huniq e₀
      cycIso0 h0 (Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)).2
    dsimp only at heq
    rw [leafTRoot_leafBlueVert, leafTRoot_leafBlueVert] at heq
    have hj_eq := cycIso0.injective (Subtype.ext heq)
    subst hj_eq; rfl
  rw [hTH_eq, ← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

end Papers.arxiv_2311_16665
