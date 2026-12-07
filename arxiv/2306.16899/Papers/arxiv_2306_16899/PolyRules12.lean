module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, Anthony Perez, "An improved
   kernelization algorithm for Trivially Perfect Editing", arXiv:2306.16899v2,
   https://arxiv.org/abs/2306.16899. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2306_16899.Rules123

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# Executable Polynomial-Time Primitives and Rules 1–2

This module implements executable, polynomial-time graph primitives on `Cslib.Complexity.Graph`
restricted to an active vertex sublist `vs : List ℕ`, together with executable versions of
**Rules 1 and 2** (`stepRule1`, `stepRule2`) and proofs of their:

* polynomial-time computability (`ComputableInPolyTime`),
* sublist monotonicity (strictly shrinking `vs.length` whenever a rule fires),
* soundness for `HasKEditing`, `HasKDeletion`, and `HasKCompletion` (via Lemma 2),
* completeness (`stepRule{1,2} = vs ↔ ReducedRule{1,2}`).
-/

public section

namespace Papers.arxiv_2306_16899

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Graph-isomorphism invariance and active-vertex induced graphs -/

/-- The simple graph induced by `G : Cslib.Complexity.Graph` on the vertices listed in `vs`. -/
@[expose] def inducedVerts (G : Cslib.Complexity.Graph) (vs : List ℕ) :
    SimpleGraph {v : ℕ // v ∈ vs} :=
  G.toSimpleGraph.induce {v : ℕ | v ∈ vs}

theorem inducedVerts_adj {G : Cslib.Complexity.Graph} {vs : List ℕ}
    {u v : {x : ℕ // x ∈ vs}} :
    (inducedVerts G vs).Adj u v ↔ G.toSimpleGraph.Adj u.1 v.1 := Iff.rfl

/-- Transfer `IsKEditing` across a graph isomorphism. -/
theorem isKEditing_map_iso {V W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} {F : Finset (Sym2 V)}
    (hF : IsKEditing G k F) :
    IsKEditing H k (F.image (Sym2.map e)) ∧
      ((∀ p ∈ F, p ∈ G.edgeSet) → ∀ q ∈ F.image (Sym2.map e), q ∈ H.edgeSet) ∧
      ((∀ p ∈ F, p ∉ G.edgeSet) → ∀ q ∈ F.image (Sym2.map e), q ∉ H.edgeSet) := by
  classical
  let F' := F.image (Sym2.map e)
  have hmem_F' : ∀ x y : W, s(x, y) ∈ F' ↔ s(e.symm x, e.symm y) ∈ F := by
    intro x y
    simp only [F', Finset.mem_image]
    constructor
    · rintro ⟨p, hp, hpe⟩
      rcases p with ⟨a, b⟩
      simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hpe
      rcases hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa using hp
      · simpa [Sym2.eq_swap] using hp
    · intro h
      refine ⟨s(e.symm x, e.symm y), h, ?_⟩
      simp [Sym2.map_mk]
  have hnd : ∀ q ∈ F', ¬ q.IsDiag := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases p with ⟨a, b⟩
    simp only [Sym2.map_mk, Sym2.mk_isDiag_iff]
    intro h
    exact hF.1 s(a, b) hp (Sym2.mk_isDiag_iff.mpr (e.injective h))
  have hcard : F'.card ≤ k := Finset.card_image_le.trans hF.2.1
  have hiso_edit : editGraph G F ≃g editGraph H F' := {
    toEquiv := e.toEquiv
    map_rel_iff' := by
      intro a b
      simp only [editGraph_adj, RelIso.coe_fn_toEquiv, hmem_F', RelIso.symm_apply_apply,
        e.injective.ne_iff, e.map_rel_iff] }
  have htp : IsTriviallyPerfect (editGraph H F') :=
    hF.2.2.of_embedding hiso_edit.symm.toEmbedding
  refine ⟨⟨hnd, hcard, htp⟩, ?_, ?_⟩
  · intro hdel q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases p with ⟨a, b⟩
    simpa [SimpleGraph.mem_edgeSet, Sym2.map_mk, e.map_rel_iff] using hdel s(a, b) hp
  · intro hcomp q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases p with ⟨a, b⟩
    simpa [SimpleGraph.mem_edgeSet, Sym2.map_mk, e.map_rel_iff] using hcomp s(a, b) hp

/-- `HasKEditing`, `HasKDeletion`, and `HasKCompletion` are invariant under graph isomorphism. -/
theorem hasKProblems_iff_of_iso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    (HasKEditing G k ↔ HasKEditing H k) ∧
    (HasKDeletion G k ↔ HasKDeletion H k) ∧
    (HasKCompletion G k ↔ HasKCompletion H k) := by
  classical
  refine ⟨⟨fun ⟨F, hF⟩ ↦ ⟨_, (isKEditing_map_iso e hF).1⟩,
           fun ⟨F, hF⟩ ↦ ⟨_, (isKEditing_map_iso e.symm hF).1⟩⟩,
          ⟨fun ⟨F, hF, hd⟩ ↦ ⟨_, (isKEditing_map_iso e hF).1, (isKEditing_map_iso e hF).2.1 hd⟩,
           fun ⟨F, hF, hd⟩ ↦
             ⟨_, (isKEditing_map_iso e.symm hF).1, (isKEditing_map_iso e.symm hF).2.1 hd⟩⟩,
          ⟨fun ⟨F, hF, hc⟩ ↦ ⟨_, (isKEditing_map_iso e hF).1, (isKEditing_map_iso e hF).2.2 hc⟩,
           fun ⟨F, hF, hc⟩ ↦
             ⟨_, (isKEditing_map_iso e.symm hF).1, (isKEditing_map_iso e.symm hF).2.2 hc⟩⟩⟩

/-- Deleting `del` from `vs` yields a graph isomorphic to inducing `(inducedVerts G vs)` on
`{x | x.1 ∉ del}`. -/
def isoInducedFilterNotContains (G : Cslib.Complexity.Graph) (vs del : List ℕ) :
    (inducedVerts G vs).induce ({x : {v : ℕ // v ∈ vs} | x.1 ∈ del}ᶜ) ≃g
      inducedVerts G (vs.filter fun v => !del.contains v) where
  toFun x := ⟨x.1.1, List.mem_filter.mpr ⟨x.1.2, by
    have hx : x.1.1 ∉ del := x.2
    simp [hx]⟩⟩
  invFun y := ⟨⟨y.1, (List.mem_filter.mp y.2).1⟩, by
    have hy := (List.mem_filter.mp y.2).2
    simpa using hy⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl
  map_rel_iff' := Iff.rfl

/-- `inducedVerts G G.distinctVertices` is isomorphic to `G.induced`. -/
def isoInducedDistinctVertices (G : Cslib.Complexity.Graph) :
    inducedVerts G G.distinctVertices ≃g G.induced where
  toFun x := ⟨x.1, Graph.mem_distinctVertices.mp x.2⟩
  invFun y := ⟨y.1, Graph.mem_distinctVertices.mpr y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- `Fintype` instance on `{v : ℕ // v ∈ vs}`. -/
@[instance_reducible, expose] def fintypeMemList (vs : List ℕ) : Fintype {v : ℕ // v ∈ vs} where
  elems := vs.toFinset.attach.map
    ⟨fun x : {v : ℕ // v ∈ vs.toFinset} ↦ (⟨x.1, List.mem_toFinset.mp x.2⟩ : {v : ℕ // v ∈ vs}),
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  complete := fun ⟨v, hv⟩ ↦ Finset.mem_map.mpr
    ⟨⟨v, List.mem_toFinset.mpr hv⟩, Finset.mem_attach _ _, rfl⟩

attribute [local instance] fintypeMemList

theorem card_subtype_mem_list {vs : List ℕ} (hnd : vs.Nodup) :
    Fintype.card {v : ℕ // v ∈ vs} = vs.length := by
  change (vs.toFinset.attach.map _).card = vs.length
  rw [Finset.card_map, Finset.card_attach, List.toFinset_card_of_nodup hnd]

theorem ncard_sublist_eq_length {vs sub : List ℕ} (hsub : sub.Sublist vs) (hnd : vs.Nodup) :
    ({x : {v : ℕ // v ∈ vs} | x.1 ∈ sub} : Set {v : ℕ // v ∈ vs}).ncard = sub.length := by
  classical
  have hnd_sub : sub.Nodup := hnd.sublist hsub
  have hcard : ({x : {v : ℕ // v ∈ vs} | x.1 ∈ sub} : Set {v : ℕ // v ∈ vs}).ncard =
      (Finset.univ.filter fun x : {v : ℕ // v ∈ vs} ↦ x.1 ∈ sub).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  rw [hcard]
  have hbij : (Finset.univ.filter fun x : {v : ℕ // v ∈ vs} ↦ x.1 ∈ sub).card =
      sub.toFinset.card :=
    Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2)
      (fun x _ y _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, hsub.subset (List.mem_toFinset.mp hv)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_toFinset.mp hv⟩, rfl⟩)
  rw [hbij, List.toFinset_card_of_nodup hnd_sub]

/-- Two sublists of a duplicate-free list with the same elements are equal. -/
theorem eq_of_sublist_nodup {vs l₁ l₂ : List ℕ} (hnd : vs.Nodup)
    (h1 : l₁.Sublist vs) (h2 : l₂.Sublist vs) (hiff : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction vs generalizing l₁ l₂ with
  | nil => cases h1; cases h2; rfl
  | cons a as ih =>
    have hnd_a := List.nodup_cons.mp hnd
    cases h1 with
    | cons _ h1' =>
      cases h2 with
      | cons _ h2' => exact ih hnd_a.2 h1' h2' hiff
      | cons_cons _ h2' =>
        exfalso
        exact hnd_a.1 (h1'.subset ((hiff a).mpr List.mem_cons_self))
    | cons_cons _ h1' =>
      cases h2 with
      | cons _ h2' =>
        exfalso
        exact hnd_a.1 (h2'.subset ((hiff a).mp List.mem_cons_self))
      | cons_cons _ h2' =>
        congr 1
        refine ih hnd_a.2 h1' h2' fun x ↦ ?_
        by_cases hxa : x = a
        · subst hxa
          exact iff_of_false (fun h ↦ hnd_a.1 (h1'.subset h)) (fun h ↦ hnd_a.1 (h2'.subset h))
        · simpa [List.mem_cons, hxa] using hiff x

/-- If `u ∈ vs` and `u ∈ del`, then filtering `!del.contains` strictly shrinks `vs.length`. -/
theorem length_filter_not_contains_lt {vs del : List ℕ} {u : ℕ}
    (hu_vs : u ∈ vs) (hu_del : u ∈ del) :
    (vs.filter fun v => !del.contains v).length < vs.length := by
  have hle := List.length_filter_le (fun v => !del.contains v) vs
  have hne : (vs.filter fun v => !del.contains v).length ≠ vs.length := by
    intro heq
    have hall : ∀ v ∈ vs, (!del.contains v) = true := List.length_filter_eq_length_iff.mp heq
    have h1 := hall u hu_vs
    simp [hu_del] at h1
  omega

/-- A sublist `sub` of `vs` missing some `u ∈ vs` has strictly smaller length. -/
theorem length_sublist_lt_of_not_mem {vs sub : List ℕ} (hsub : sub.Sublist vs) {u : ℕ}
    (hu_vs : u ∈ vs) (hu_not : u ∉ sub) : sub.length < vs.length := by
  have hle := hsub.length_le
  have hne : sub.length ≠ vs.length := by
    intro heq
    exact hu_not ((hsub.eq_of_length heq).symm ▸ hu_vs)
  omega

/-! ### Executable graph primitives and polynomial-time proofs -/

/-- Direct `{P_4, C_4}`-freeness test on `G` induced on `vs`. -/
@[expose] def isTPBool (G : Cslib.Complexity.Graph) (vs : List ℕ) : Bool :=
  !vs.any fun a => vs.any fun b =>
    G.adjBool a b &&
    vs.any fun c =>
      G.adjBool b c && !G.adjBool a c && decide (a ≠ c) &&
      vs.any fun d =>
        G.adjBool c d && !G.adjBool b d && decide (b ≠ d) && decide (a ≠ d)

theorem isTPBool_eq_true_iff (G : Cslib.Complexity.Graph) (vs : List ℕ) :
    isTPBool G vs = true ↔ IsTriviallyPerfect (inducedVerts G vs) := by
  rw [isTriviallyPerfect_iff_isP4C4Free]
  have hiff : isTPBool G vs = true ↔
      ¬ ∃ a ∈ vs, ∃ b ∈ vs, G.toSimpleGraph.Adj a b ∧
        ∃ c ∈ vs, G.toSimpleGraph.Adj b c ∧ ¬ G.toSimpleGraph.Adj a c ∧ a ≠ c ∧
          ∃ d ∈ vs, G.toSimpleGraph.Adj c d ∧ ¬ G.toSimpleGraph.Adj b d ∧ b ≠ d ∧ a ≠ d := by
    simp only [isTPBool, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
      Bool.and_eq_true, Graph.adjBool_eq_true_iff, decide_eq_true_eq, and_assoc]
  rw [hiff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨hab, hbc, hcd, hac, had, hbd⟩
      simp only [inducedVerts_adj] at hab hbc hcd hac had hbd
      have hne_ac : a ≠ c := fun heq ↦ by subst heq; exact had hcd
      have hne_bd : b ≠ d := fun heq ↦ by subst heq; exact had hab
      have hne_ad : a ≠ d := fun heq ↦ by subst heq; exact hbd hab.symm
      exact h ⟨a, ha, b, hb, hab, c, hc, hbc, hac, hne_ac, d, hd, hcd, hbd, hne_bd, hne_ad⟩
    · intro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨hab, hbc, hcd, hda, hac, hbd, hne_ac, hne_bd⟩
      simp only [inducedVerts_adj] at hab hbc hcd hda hac hbd
      have hne_ad : a ≠ d := hda.ne.symm
      exact h ⟨a, ha, b, hb, hab, c, hc, hbc, hac, Subtype.coe_ne_coe.mpr hne_ac,
        d, hd, hcd, hbd, Subtype.coe_ne_coe.mpr hne_bd, hne_ad⟩
  · rintro ⟨hnoP4, hnoC4⟩ ⟨a, ha, b, hb, hab, c, hc, hbc, hac, hne_ac, d, hd, hcd, hbd, hne_bd,
      hne_ad⟩
    by_cases had : G.toSimpleGraph.Adj a d
    · exact hnoC4 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩
        ⟨hab, hbc, hcd, had.symm, hac, hbd,
          Subtype.coe_ne_coe.mp hne_ac, Subtype.coe_ne_coe.mp hne_bd⟩
    · exact hnoP4 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ ⟨hab, hbc, hcd, hac, had, hbd⟩

@[fun_prop]
theorem computableInPolyTime_isTPBool :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => isTPBool p.1 p.2)
      (encPair encGraph (encList encNat)) encBool := by
  unfold isTPBool
  fun_prop

/-- One BFS expansion step inside `vs`. -/
@[expose] def reachStep (G : Cslib.Complexity.Graph) (vs S : List ℕ) : List ℕ :=
  vs.filter fun v => S.any fun x => decide (v = x) || G.adjBool x v

theorem reachStep_sublist (G : Cslib.Complexity.Graph) (vs S : List ℕ) :
    (reachStep G vs S).Sublist vs :=
  List.filter_sublist

theorem reachStep_iter_sublist (G : Cslib.Complexity.Graph) (vs S : List ℕ)
    (hS : S.Sublist vs) (t : ℕ) : ((reachStep G vs)^[t] S).Sublist vs := by
  induction t generalizing S with
  | zero => exact hS
  | succ t ih => exact ih _ (reachStep_sublist G vs S)

@[fun_prop]
theorem computableInPolyTime_reachStep :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × List ℕ =>
      reachStep p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
  unfold reachStep
  fun_prop

/-- Connected component of `u` inside `G` induced on `vs`. -/
@[expose] def compOf (G : Cslib.Complexity.Graph) (vs : List ℕ) (u : ℕ) : List ℕ :=
  (reachStep G vs)^[vs.length] (vs.filter fun x => decide (x = u))

theorem compOf_sublist (G : Cslib.Complexity.Graph) (vs : List ℕ) (u : ℕ) :
    (compOf G vs u).Sublist vs :=
  reachStep_iter_sublist G vs _ List.filter_sublist vs.length

theorem mem_reachStep_iff (G : Cslib.Complexity.Graph) (vs S : List ℕ) (v : ℕ) :
    v ∈ reachStep G vs S ↔ v ∈ vs ∧ (v ∈ S ∨ ∃ x ∈ S, G.toSimpleGraph.Adj x v) := by
  simp only [reachStep, List.mem_filter, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨hv, x, hxS, rfl | hxv⟩
    · exact ⟨hv, Or.inl hxS⟩
    · exact ⟨hv, Or.inr ⟨x, hxS, hxv⟩⟩
  · rintro ⟨hv, hvS | ⟨x, hxS, hxv⟩⟩
    · exact ⟨hv, v, hvS, Or.inl rfl⟩
    · exact ⟨hv, x, hxS, Or.inr hxv⟩

theorem mem_compOf_iff (G : Cslib.Complexity.Graph) {vs : List ℕ} {u v : ℕ}
    (hu : u ∈ vs) :
    v ∈ compOf G vs u ↔ ∃ hv : v ∈ vs, (inducedVerts G vs).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  have hwalk_in : ∀ (t : ℕ) {w : ℕ} (hw : w ∈ vs),
      w ∈ (reachStep G vs)^[t] (vs.filter fun x => decide (x = u)) →
      (inducedVerts G vs).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
    intro t
    induction t with
    | zero =>
      intro w hw hmem
      simp only [Function.iterate_zero, id_eq, List.mem_filter, decide_eq_true_eq] at hmem
      have hwu : w = u := hmem.2
      subst hwu; exact SimpleGraph.Reachable.refl _
    | succ t ih =>
      intro w hw hmem
      rw [Function.iterate_succ_apply'] at hmem
      rcases (mem_reachStep_iff G vs _ w).mp hmem with ⟨_, hprev | ⟨x, hx, hxw⟩⟩
      · exact ih hw hprev
      · have hxvs : x ∈ vs := (reachStep_iter_sublist G vs _ List.filter_sublist t).subset hx
        exact (ih hxvs hx).trans (SimpleGraph.Adj.reachable hxw)
  have hdist_in : ∀ (n : ℕ) {a b : {x : ℕ // x ∈ vs}} (p : (inducedVerts G vs).Walk a b),
      a.1 = u → p.length ≤ n →
      b.1 ∈ (reachStep G vs)^[n] (vs.filter fun x => decide (x = u)) := by
    intro n
    induction n with
    | zero =>
      intro a b p ha hlen
      cases p with
      | nil =>
        simp only [Function.iterate_zero, id_eq, List.mem_filter, decide_eq_true_eq]
        exact ⟨a.2, ha⟩
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro a b p ha hlen
      rw [Function.iterate_succ_apply']
      cases hw : p.reverse with
      | nil =>
        have hlen0 : p.length = 0 := by
          have := congrArg SimpleGraph.Walk.length hw
          simpa using this
        cases p with
        | nil =>
          exact (mem_reachStep_iff G vs _ a.1).mpr
            ⟨a.2, Or.inl (ih SimpleGraph.Walk.nil ha (Nat.zero_le n))⟩
        | cons _ _ => simp at hlen0
      | @cons _ y' _ hby' q' =>
        have hq'len : q'.reverse.length ≤ n := by
          have h1 := congrArg SimpleGraph.Walk.length hw
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at h1
          simp only [SimpleGraph.Walk.length_reverse]
          omega
        have hy'mem := ih q'.reverse ha hq'len
        exact (mem_reachStep_iff G vs _ b.1).mpr ⟨b.2, Or.inr ⟨y'.1, hy'mem, hby'.symm⟩⟩
  constructor
  · intro hv
    have hvvs : v ∈ vs := (compOf_sublist G vs u).subset hv
    exact ⟨hvvs, hwalk_in vs.length hvvs hv⟩
  · rintro ⟨hv, ⟨p⟩⟩
    let q := p.toPath
    have hqlen : q.1.length ≤ vs.length := by
      have h1 : q.1.support.Nodup := q.2.support_nodup
      have hsub : q.1.support.map Subtype.val ⊆ vs := fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨y, _, rfl⟩; exact y.2
      have hnd_map : (q.1.support.map Subtype.val).Nodup := h1.map Subtype.val_injective
      have hle : (q.1.support.map Subtype.val).length ≤ vs.toFinset.card := by
        rw [← List.toFinset_card_of_nodup hnd_map]
        exact Finset.card_le_card fun x hx ↦ List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))
      have hcard_le : vs.toFinset.card ≤ vs.length := List.toFinset_card_le vs
      simp only [List.length_map, SimpleGraph.Walk.length_support] at hle
      omega
    exact hdist_in vs.length q.1 rfl hqlen

@[fun_prop]
theorem computableInPolyTime_compOf :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => compOf p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
  unfold compOf
  refine ComputableInPolyTime.iterateWith
    (encPar := encPair encGraph (encList encNat))
    (encState := encList encNat)
    (par := fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.1)
    (count := fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.1.2.length)
    (init := fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
      p.1.2.filter fun x => decide (x = p.2))
    (step := fun q S => reachStep q.1 q.2 S)
    (by fun_prop) (by fun_prop) (by fun_prop) computableInPolyTime_reachStep
    (bound := fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => (encList encNat p.1.2).length)
    ?_ ?_
  · have h : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.1.2)
        (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by fun_prop
    exact h.polyBounded_length
  · intro p i _
    exact length_encList_sublist encNat (reachStep_iter_sublist p.1.1 p.1.2 _ List.filter_sublist i)

/-- Closed neighborhood of `u` inside `vs`. -/
@[expose] def closedNbr (G : Cslib.Complexity.Graph) (vs : List ℕ) (u : ℕ) : List ℕ :=
  vs.filter fun w => decide (w = u) || G.adjBool u w

theorem mem_closedNbr {G : Cslib.Complexity.Graph} {vs : List ℕ} {u w : ℕ} :
    w ∈ closedNbr G vs u ↔ w ∈ vs ∧ (w = u ∨ G.toSimpleGraph.Adj u w) := by
  simp only [closedNbr, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq,
    Graph.adjBool_eq_true_iff]

@[fun_prop]
theorem computableInPolyTime_closedNbr :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
      closedNbr p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
  unfold closedNbr; fun_prop

/-- Executable true-twin test on `G` induced on `vs`. -/
@[expose] def isTrueTwin (G : Cslib.Complexity.Graph) (vs : List ℕ) (u v : ℕ) : Bool :=
  vs.all fun w =>
    decide ((decide (w = u) || G.adjBool u w) = (decide (w = v) || G.adjBool v w))

theorem isTrueTwin_eq_true_iff (G : Cslib.Complexity.Graph) {vs : List ℕ} {u v : ℕ}
    (hu : u ∈ vs) (hv : v ∈ vs) :
    isTrueTwin G vs u v = true ↔ TrueTwinEq (inducedVerts G vs) ⟨u, hu⟩ ⟨v, hv⟩ := by
  have htw : TrueTwinEq (inducedVerts G vs) ⟨u, hu⟩ ⟨v, hv⟩ ↔
      ∀ w : {x : ℕ // x ∈ vs},
        w ∈ closedNeighborSet (inducedVerts G vs) ⟨u, hu⟩ ↔
        w ∈ closedNeighborSet (inducedVerts G vs) ⟨v, hv⟩ := Set.ext_iff
  rw [htw]
  simp only [isTrueTwin, List.all_eq_true, decide_eq_true_eq, mem_closedNeighborSet,
    inducedVerts_adj, Subtype.forall, Subtype.mk.injEq]
  constructor
  · intro h w hw
    have h1 := h w hw
    simpa [Bool.or_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff] using
      congrArg (· = true) h1
  · intro h w hw
    have h1 := h w hw
    apply Bool.eq_iff_iff.mpr
    simpa [Bool.or_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff] using h1

@[fun_prop]
theorem computableInPolyTime_isTrueTwin :
    ComputableInPolyTime (fun p : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ =>
      isTrueTwin p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encBool := by
  unfold isTrueTwin; fun_prop

/-- Critical clique of `u` inside `G` induced on `vs`. -/
@[expose] def critClique (G : Cslib.Complexity.Graph) (vs : List ℕ) (u : ℕ) : List ℕ :=
  vs.filter (isTrueTwin G vs u)

theorem critClique_sublist (G : Cslib.Complexity.Graph) (vs : List ℕ) (u : ℕ) :
    (critClique G vs u).Sublist vs :=
  List.filter_sublist

theorem mem_critClique_iff (G : Cslib.Complexity.Graph) {vs : List ℕ} {u v : ℕ}
    (hu : u ∈ vs) :
    v ∈ critClique G vs u ↔
      ∃ hv : v ∈ vs, ⟨v, hv⟩ ∈ criticalCliqueOf (inducedVerts G vs) ⟨u, hu⟩ := by
  simp only [critClique, List.mem_filter, mem_criticalCliqueOf]
  constructor
  · rintro ⟨hv, ht⟩; exact ⟨hv, (isTrueTwin_eq_true_iff G hu hv).mp ht⟩
  · rintro ⟨hv, ht⟩; exact ⟨hv, (isTrueTwin_eq_true_iff G hu hv).mpr ht⟩

@[fun_prop]
theorem computableInPolyTime_critClique :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
      critClique p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
  unfold critClique
  exact ComputableInPolyTime.filterWithInput (by fun_prop) computableInPolyTime_isTrueTwin

/-- Executable module test for a vertex subset `M` inside `vs`. -/
@[expose] def isModuleBool (G : Cslib.Complexity.Graph) (vs M : List ℕ) : Bool :=
  vs.all fun x => M.contains x || (M.all (G.adjBool x) || M.all fun y => !G.adjBool x y)

theorem isModuleBool_eq_true_iff (G : Cslib.Complexity.Graph) {vs M : List ℕ}
    (hM : ∀ v ∈ M, v ∈ vs) :
    isModuleBool G vs M = true ↔
      (inducedVerts G vs).IsModule {x : {v : ℕ // v ∈ vs} | x.1 ∈ M} := by
  simp only [isModuleBool, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    Bool.not_eq_true', Graph.adjBool_eq_true_iff, Graph.adjBool_eq_false_iff]
  constructor
  · intro h ⟨x, hx⟩ hxM ⟨u, hu⟩ ⟨v, hv⟩ huM hvM
    simp only [Set.mem_ofPred_eq] at hxM huM hvM
    simp only [inducedVerts_adj]
    rcases h x hx with hcontra | h1 | h2
    · exact (hxM hcontra).elim
    · exact iff_of_true (h1 u huM) (h1 v hvM)
    · exact iff_of_false (h2 u huM) (h2 v hvM)
  · intro h x hx
    by_cases hxM : x ∈ M
    · exact Or.inl hxM
    · right
      by_cases hex : ∃ u ∈ M, G.toSimpleGraph.Adj x u
      · left
        rcases hex with ⟨u, huM, hxu⟩
        intro v hvM
        exact (inducedVerts_adj.mp <|
          (h (x := ⟨x, hx⟩) hxM (u := ⟨u, hM u huM⟩) (v := ⟨v, hM v hvM⟩) huM hvM).mp
            (inducedVerts_adj.mpr hxu))
      · right
        push Not at hex
        exact hex

@[fun_prop]
theorem computableInPolyTime_isModuleBool :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × List ℕ =>
      isModuleBool p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) encBool := by
  unfold isModuleBool
  have h1 : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => p.1.2.contains p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encNat) encBool := by
    fun_prop
  have h2 : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ =>
        p.1.2.all (p.1.1.1.adjBool p.2))
      (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encNat) encBool :=
    ComputableInPolyTime.allWith
      (encP := encPair encGraph encNat)
      (par := fun p : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => (p.1.1.1, p.2))
      (list := fun p : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => p.1.2)
      (test := fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => q.1.1.adjBool q.1.2 q.2)
      (by fun_prop) (by fun_prop) (by fun_prop)
  have h3 : ComputableInPolyTime
      (fun p : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ =>
        p.1.2.all fun y => !p.1.1.1.adjBool p.2 y)
      (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encNat) encBool :=
    ComputableInPolyTime.allWith
      (encP := encPair encGraph encNat)
      (par := fun p : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => (p.1.1.1, p.2))
      (list := fun p : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => p.1.2)
      (test := fun q : (Cslib.Complexity.Graph × ℕ) × ℕ => !q.1.1.adjBool q.1.2 q.2)
      (by fun_prop) (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.allWith
    (encP := encPair (encPair encGraph (encList encNat)) (encList encNat))
    (par := fun p : (Cslib.Complexity.Graph × List ℕ) × List ℕ => p)
    (list := fun p : (Cslib.Complexity.Graph × List ℕ) × List ℕ => p.1.2)
    (test := fun q : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ =>
      q.1.2.contains q.2 || (q.1.2.all (q.1.1.1.adjBool q.2) ||
        q.1.2.all fun y => !q.1.1.1.adjBool q.2 y))
    (ComputableInPolyTime.bool_or.comp (h1.prod (ComputableInPolyTime.bool_or.comp (h2.prod h3))))
    (by fun_prop) (by fun_prop)

/-! ### Executable Rule 1 (`stepRule1`) -/

/-- One step of **Rule 1**: if any connected component of `G[vs]` is trivially perfect, remove the
first such component; otherwise return `vs`. -/
@[expose] def stepRule1 (G : Cslib.Complexity.Graph) (vs : List ℕ) : List ℕ :=
  match vs.find? (fun u => isTPBool G (compOf G vs u)) with
  | some u =>
    let C := compOf G vs u
    vs.filter fun v => !C.contains v
  | none => vs

theorem stepRule1_sublist (G : Cslib.Complexity.Graph) (vs : List ℕ) :
    (stepRule1 G vs).Sublist vs := by
  unfold stepRule1
  cases vs.find? (fun u => isTPBool G (compOf G vs u)) with
  | none => exact List.Sublist.refl vs
  | some u => exact List.filter_sublist

theorem stepRule1_length_lt_of_ne (G : Cslib.Complexity.Graph) {vs : List ℕ}
    (hne : stepRule1 G vs ≠ vs) : (stepRule1 G vs).length < vs.length := by
  unfold stepRule1 at hne ⊢
  cases hfind : vs.find? (fun u => isTPBool G (compOf G vs u)) with
  | none => rw [hfind] at hne; exact (hne rfl).elim
  | some u =>
    have hu : u ∈ vs := List.mem_of_find?_eq_some hfind
    have huC : u ∈ compOf G vs u :=
      (mem_compOf_iff G hu).mpr ⟨hu, SimpleGraph.Reachable.refl _⟩
    exact length_filter_not_contains_lt hu huC

private theorem compSupp_eq_mem_compOf (G : Cslib.Complexity.Graph) {vs : List ℕ} {u : ℕ}
    (hu : u ∈ vs) :
    ((inducedVerts G vs).connectedComponentMk ⟨u, hu⟩).supp =
      {x : {v : ℕ // v ∈ vs} | x.1 ∈ compOf G vs u} := by
  ext ⟨v, hv⟩
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq, Set.mem_ofPred_eq, mem_compOf_iff G hu]
  exact ⟨fun h ↦ ⟨hv, h.symm⟩, fun ⟨_, h⟩ ↦ h.symm⟩

private def isoCompOf (G : Cslib.Complexity.Graph) {vs : List ℕ} {u : ℕ} (hu : u ∈ vs) :
    inducedVerts G (compOf G vs u) ≃g
      (inducedVerts G vs).induce ((inducedVerts G vs).connectedComponentMk ⟨u, hu⟩).supp where
  toFun x :=
    ⟨⟨x.1, (compOf_sublist G vs u).subset x.2⟩,
      (Set.ext_iff.mp (compSupp_eq_mem_compOf G hu)
        ⟨x.1, (compOf_sublist G vs u).subset x.2⟩).mpr x.2⟩
  invFun y := ⟨y.1.1, (Set.ext_iff.mp (compSupp_eq_mem_compOf G hu) y.1).mp y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem stepRule1_safe (G : Cslib.Complexity.Graph) (vs : List ℕ) (k : ℕ) :
    (HasKEditing (inducedVerts G vs) k ↔ HasKEditing (inducedVerts G (stepRule1 G vs)) k) ∧
    (HasKDeletion (inducedVerts G vs) k ↔ HasKDeletion (inducedVerts G (stepRule1 G vs)) k) ∧
    (HasKCompletion (inducedVerts G vs) k ↔
      HasKCompletion (inducedVerts G (stepRule1 G vs)) k) := by
  unfold stepRule1
  cases hfind : vs.find? (fun u => isTPBool G (compOf G vs u)) with
  | none => exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  | some u =>
    have hu : u ∈ vs := List.mem_of_find?_eq_some hfind
    have htp_b : isTPBool G (compOf G vs u) = true :=
      List.find?_some (p := fun w => isTPBool G (compOf G vs w)) hfind
    let C : (inducedVerts G vs).ConnectedComponent :=
      (inducedVerts G vs).connectedComponentMk ⟨u, hu⟩
    have hC_tp : IsTriviallyPerfect ((inducedVerts G vs).induce C.supp) :=
      ((isTPBool_eq_true_iff G _).mp htp_b).of_embedding (isoCompOf G hu).symm.toEmbedding
    have hsafe := rule1_safe (k := k) C hC_tp
    have hiso_rem : (inducedVerts G vs).induce C.suppᶜ ≃g
        inducedVerts G (vs.filter fun v => !(compOf G vs u).contains v) := by
      rw [compSupp_eq_mem_compOf G hu]
      exact isoInducedFilterNotContains G vs (compOf G vs u)
    have htr := hasKProblems_iff_of_iso hiso_rem k
    exact ⟨hsafe.1.trans htr.1, hsafe.2.1.trans htr.2.1, hsafe.2.2.trans htr.2.2⟩

theorem stepRule1_fixed_iff (G : Cslib.Complexity.Graph) (vs : List ℕ) :
    stepRule1 G vs = vs ↔ ReducedRule1 (inducedVerts G vs) := by
  constructor
  · intro hfix C htp
    obtain ⟨⟨u, hu⟩, rfl⟩ := C.exists_rep
    have htp_b : isTPBool G (compOf G vs u) = true :=
      (isTPBool_eq_true_iff G _).mpr (htp.of_embedding (isoCompOf G hu).toEmbedding)
    have hsome : (vs.find? (fun w => isTPBool G (compOf G vs w))).isSome = true :=
      List.find?_isSome.mpr ⟨u, hu, htp_b⟩
    cases hfind : vs.find? (fun w => isTPBool G (compOf G vs w)) with
    | none => simp [hfind] at hsome
    | some w =>
      have hw : w ∈ vs := List.mem_of_find?_eq_some hfind
      have hwC : w ∈ compOf G vs w :=
        (mem_compOf_iff G hw).mpr ⟨hw, SimpleGraph.Reachable.refl _⟩
      have hlt := length_filter_not_contains_lt hw hwC
      have heq : vs.filter (fun v => !(compOf G vs w).contains v) = vs := by
        simpa [stepRule1, hfind] using hfix
      rw [heq] at hlt; omega
  · intro hR1
    unfold stepRule1
    cases hfind : vs.find? (fun u => isTPBool G (compOf G vs u)) with
    | none => rfl
    | some u =>
      exfalso
      have hu : u ∈ vs := List.mem_of_find?_eq_some hfind
      have htp_b : isTPBool G (compOf G vs u) = true :=
        List.find?_some (p := fun w => isTPBool G (compOf G vs w)) hfind
      let C := (inducedVerts G vs).connectedComponentMk ⟨u, hu⟩
      exact hR1 C (((isTPBool_eq_true_iff G _).mp htp_b).of_embedding
        (isoCompOf G hu).symm.toEmbedding)

@[fun_prop]
theorem computableInPolyTime_stepRule1 :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => stepRule1 p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  have hfind : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ =>
        p.2.find? fun u => isTPBool p.1 (compOf p.1 p.2 u))
      (encPair encGraph (encList encNat)) (encOption encNat) :=
    ComputableInPolyTime.findWithInput (by fun_prop) (by fun_prop)
  have hu : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ =>
        (p.2.find? fun u => isTPBool p.1 (compOf p.1 p.2 u)).getD 0)
      (encPair encGraph (encList encNat)) encNat :=
    hfind.optionGetDWithInput (ComputableInPolyTime.const 0)
  have hC : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ =>
        compOf p.1 p.2 ((p.2.find? fun u => isTPBool p.1 (compOf p.1 p.2 u)).getD 0))
      (encPair encGraph (encList encNat)) (encList encNat) :=
    computableInPolyTime_compOf.comp (ComputableInPolyTime.id'.prod hu)
  have hfilt : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ =>
        let u := (p.2.find? fun u => isTPBool p.1 (compOf p.1 p.2 u)).getD 0
        let C := compOf p.1 p.2 u
        p.2.filter fun v => !C.contains v)
      (encPair encGraph (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.filterWith
      (encP := encList encNat)
      (par := fun p : Cslib.Complexity.Graph × List ℕ =>
        compOf p.1 p.2 ((p.2.find? fun u => isTPBool p.1 (compOf p.1 p.2 u)).getD 0))
      (list := fun p : Cslib.Complexity.Graph × List ℕ => p.2)
      (test := fun q : List ℕ × ℕ => !q.1.contains q.2)
      (by fun_prop) hC (by fun_prop)
  have hstep : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ =>
        if (p.2.find? fun u => isTPBool p.1 (compOf p.1 p.2 u)).isSome then
          let u := (p.2.find? fun u => isTPBool p.1 (compOf p.1 p.2 u)).getD 0
          let C := compOf p.1 p.2 u
          p.2.filter fun v => !C.contains v
        else p.2)
      (encPair encGraph (encList encNat)) (encList encNat) :=
    hfind.optionIsSome.ite hfilt (by fun_prop)
  convert hstep using 1
  funext p
  unfold stepRule1
  cases p.2.find? (fun u => isTPBool p.1 (compOf p.1 p.2 u)) <;> rfl

/-! ### Executable Rule 2 (`stepRule2`) -/

/-- One step of **Rule 2**: if any critical clique of `G[vs]` has size `> k_cap + 1`, remove its
first vertex; otherwise return `vs`. -/
@[expose] def stepRule2 (G : Cslib.Complexity.Graph) (k_cap : ℕ) (vs : List ℕ) : List ℕ :=
  match vs.find? (fun u => decide (k_cap + 1 < (critClique G vs u).length)) with
  | some u => vs.filter fun v => decide (v ≠ u)
  | none => vs

theorem stepRule2_sublist (G : Cslib.Complexity.Graph) (k_cap : ℕ) (vs : List ℕ) :
    (stepRule2 G k_cap vs).Sublist vs := by
  unfold stepRule2
  cases vs.find? (fun u => decide (k_cap + 1 < (critClique G vs u).length)) with
  | none => exact List.Sublist.refl vs
  | some u => exact List.filter_sublist

theorem stepRule2_length_lt_of_ne (G : Cslib.Complexity.Graph) (k_cap : ℕ) {vs : List ℕ}
    (hne : stepRule2 G k_cap vs ≠ vs) : (stepRule2 G k_cap vs).length < vs.length := by
  unfold stepRule2 at hne ⊢
  cases hfind : vs.find? (fun u => decide (k_cap + 1 < (critClique G vs u).length)) with
  | none => rw [hfind] at hne; exact (hne rfl).elim
  | some u =>
    dsimp only
    have hu : u ∈ vs := List.mem_of_find?_eq_some hfind
    have hle := List.length_filter_le (fun v => decide (v ≠ u)) vs
    have hne' : (vs.filter fun v => decide (v ≠ u)).length ≠ vs.length := by
      intro heq
      have hall := List.length_filter_eq_length_iff.mp heq u hu
      simp at hall
    omega

theorem stepRule2_safe (G : Cslib.Complexity.Graph) {n k : ℕ} {vs : List ℕ}
    (hnd : vs.Nodup) (hlen : vs.length ≤ n) :
    let k_cap := min n k
    (HasKEditing (inducedVerts G vs) k ↔ HasKEditing (inducedVerts G (stepRule2 G k_cap vs)) k) ∧
    (HasKDeletion (inducedVerts G vs) k ↔ HasKDeletion (inducedVerts G (stepRule2 G k_cap vs)) k) ∧
    (HasKCompletion (inducedVerts G vs) k ↔
      HasKCompletion (inducedVerts G (stepRule2 G k_cap vs)) k) := by
  intro k_cap
  unfold stepRule2
  cases hfind : vs.find? (fun u => decide (k_cap + 1 < (critClique G vs u).length)) with
  | none => exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  | some u =>
    have hu : u ∈ vs := List.mem_of_find?_eq_some hfind
    have hgt : k_cap + 1 < (critClique G vs u).length := by
      simpa using List.find?_some
        (p := fun w => decide (k_cap + 1 < (critClique G vs w).length)) hfind
    have hle_vs : (critClique G vs u).length ≤ vs.length := (critClique_sublist G vs u).length_le
    have hk_eq : k_cap = k := by simp only [k_cap]; omega
    let K : Set {v : ℕ // v ∈ vs} := criticalCliqueOf (inducedVerts G vs) ⟨u, hu⟩
    have hK_eq : K = {x : {v : ℕ // v ∈ vs} | x.1 ∈ critClique G vs u} := by
      ext ⟨v, hv⟩
      simp only [K, Set.mem_ofPred_eq, mem_critClique_iff G hu]
      exact ⟨fun h ↦ ⟨hv, h⟩, fun ⟨_, h⟩ ↦ h⟩
    have hK_card : K.ncard = (critClique G vs u).length := by
      rw [hK_eq]; exact ncard_sublist_eq_length (critClique_sublist G vs u) hnd
    let S : Set {v : ℕ // v ∈ vs} := ({⟨u, hu⟩} : Set {v : ℕ // v ∈ vs})ᶜ
    have huK : (⟨u, hu⟩ : {v : ℕ // v ∈ vs}) ∈ K := rfl
    have hS_out : Kᶜ ⊆ S := fun x hx hxu ↦ hx (hxu ▸ huK)
    have hKS_eq : K ∩ S = K \ {⟨u, hu⟩} := by ext x; rfl
    have hKS_card : k + 1 ≤ (K ∩ S).ncard := by
      rw [hKS_eq, Set.ncard_sdiff_singleton_of_mem huK, hK_card]; omega
    have hK_cc : IsCriticalClique (inducedVerts G vs) K :=
      isCriticalClique_iff_exists_eq.mpr ⟨⟨u, hu⟩, rfl⟩
    have hsafe := rule2_safe (k := k) hK_cc hS_out hKS_card
    have hS_eq : S = ({x : {v : ℕ // v ∈ vs} | x.1 ∈ [u]}ᶜ) := by
      ext x
      simp only [S, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        List.mem_singleton, Subtype.ext_iff]
    have hiso_rem : (inducedVerts G vs).induce S ≃g
        inducedVerts G (vs.filter fun v => decide (v ≠ u)) := by
      rw [hS_eq]
      have hfilt : (vs.filter fun v => !([u].contains v)) =
          (vs.filter fun v => decide (v ≠ u)) := by
        congr 1; ext v; simp
      rw [← hfilt]
      exact isoInducedFilterNotContains G vs [u]
    have htr := hasKProblems_iff_of_iso hiso_rem k
    exact ⟨hsafe.1.trans htr.1, hsafe.2.1.trans htr.2.1, hsafe.2.2.trans htr.2.2⟩

theorem stepRule2_fixed_iff (G : Cslib.Complexity.Graph) {n k : ℕ} {vs : List ℕ}
    (hnd : vs.Nodup) (hlen : vs.length ≤ n) :
    stepRule2 G (min n k) vs = vs ↔ ReducedRule2 (inducedVerts G vs) k := by
  set k_cap := min n k
  constructor
  · intro hfix K hK
    obtain ⟨⟨u, hu⟩, rfl⟩ := isCriticalClique_iff_exists_eq.mp hK
    have hK_eq : criticalCliqueOf (inducedVerts G vs) ⟨u, hu⟩ =
        {x : {v : ℕ // v ∈ vs} | x.1 ∈ critClique G vs u} := by
      ext ⟨v, hv⟩
      simp only [Set.mem_ofPred_eq, mem_critClique_iff G hu]
      exact ⟨fun h ↦ ⟨hv, h⟩, fun ⟨_, h⟩ ↦ h⟩
    rw [hK_eq, ncard_sublist_eq_length (critClique_sublist G vs u) hnd]
    by_contra hgt; push Not at hgt
    have hle_vs : (critClique G vs u).length ≤ vs.length := (critClique_sublist G vs u).length_le
    have hgt_cap : k_cap + 1 < (critClique G vs u).length := by omega
    have hsome : (vs.find? (fun w => decide (k_cap + 1 < (critClique G vs w).length))).isSome =
        true := List.find?_isSome.mpr ⟨u, hu, decide_eq_true hgt_cap⟩
    cases hfind : vs.find? (fun w => decide (k_cap + 1 < (critClique G vs w).length)) with
    | none => simp [hfind] at hsome
    | some w =>
      have hw : w ∈ vs := List.mem_of_find?_eq_some hfind
      have hne : stepRule2 G k_cap vs ≠ vs := fun heq ↦ by
        have hlt : (vs.filter fun v => decide (v ≠ w)).length < vs.length := by
          have := List.length_filter_le (fun v => decide (v ≠ w)) vs
          have hne' : (vs.filter fun v => decide (v ≠ w)).length ≠ vs.length := fun hlen' ↦ by
            have := List.length_filter_eq_length_iff.mp hlen' w hw; simp at this
          omega
        have heq' : vs.filter (fun v => decide (v ≠ w)) = vs := by
          simpa [stepRule2, hfind] using heq
        rw [heq'] at hlt; omega
      exact hne hfix
  · intro hR2
    unfold stepRule2
    cases hfind : vs.find? (fun u => decide (k_cap + 1 < (critClique G vs u).length)) with
    | none => rfl
    | some u =>
      exfalso
      have hu : u ∈ vs := List.mem_of_find?_eq_some hfind
      have hgt_cap : k_cap + 1 < (critClique G vs u).length := by
        simpa using List.find?_some
          (p := fun w => decide (k_cap + 1 < (critClique G vs w).length)) hfind
      have hle_vs : (critClique G vs u).length ≤ vs.length := (critClique_sublist G vs u).length_le
      have hK_eq : criticalCliqueOf (inducedVerts G vs) ⟨u, hu⟩ =
          {x : {v : ℕ // v ∈ vs} | x.1 ∈ critClique G vs u} := by
        ext ⟨v, hv⟩
        simp only [Set.mem_ofPred_eq, mem_critClique_iff G hu]
        exact ⟨fun h ↦ ⟨hv, h⟩, fun ⟨_, h⟩ ↦ h⟩
      have hbound := hR2 _ (isCriticalClique_iff_exists_eq.mpr ⟨⟨u, hu⟩, rfl⟩)
      rw [hK_eq, ncard_sublist_eq_length (critClique_sublist G vs u) hnd] at hbound
      omega

@[fun_prop]
theorem computableInPolyTime_stepRule2 :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ =>
      stepRule2 p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encUnary) (encList encNat)) (encList encNat) := by
  have hpred : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ =>
        decide (q.1.1.2 + 1 < (critClique q.1.1.1 q.1.2 q.2).length))
      (encPair (encPair (encPair encGraph encUnary) (encList encNat)) encNat) encBool := by
    have hcc : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ =>
          critClique q.1.1.1 q.1.2 q.2)
        (encPair (encPair (encPair encGraph encUnary) (encList encNat)) encNat) (encList encNat) :=
      computableInPolyTime_critClique.comp
        (((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
            (ComputableInPolyTime.fst _ _))).prod
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) |>.prod
          (ComputableInPolyTime.snd _ _))
    have hlen : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ =>
          (critClique q.1.1.1 q.1.2 q.2).length)
        (encPair (encPair (encPair encGraph encUnary) (encList encNat)) encNat) encUnary :=
      (ComputableInPolyTime.length_list encNat).comp hcc
    have hlhs : ComputableInPolyTime
        (fun q : ((Cslib.Complexity.Graph × ℕ) × List ℕ) × ℕ => q.1.1.2 + 1)
        (encPair (encPair (encPair encGraph encUnary) (encList encNat)) encNat) encUnary :=
      ComputableInPolyTime.unary_add' (by fun_prop) (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.unary_lt' hlhs hlen
  have hfind : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ =>
        p.2.find? fun u => decide (p.1.2 + 1 < (critClique p.1.1 p.2 u).length))
      (encPair (encPair encGraph encUnary) (encList encNat)) (encOption encNat) :=
    ComputableInPolyTime.findWithInput (by fun_prop) hpred
  have hu : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ =>
        (p.2.find? fun u => decide (p.1.2 + 1 < (critClique p.1.1 p.2 u).length)).getD 0)
      (encPair (encPair encGraph encUnary) (encList encNat)) encNat :=
    hfind.optionGetDWithInput (ComputableInPolyTime.const 0)
  have hfilt : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ =>
        let u := (p.2.find? fun u => decide (p.1.2 + 1 < (critClique p.1.1 p.2 u).length)).getD 0
        p.2.filter fun v => decide (v ≠ u))
      (encPair (encPair encGraph encUnary) (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.filterWith
      (encP := encNat)
      (par := fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ =>
        (p.2.find? fun u => decide (p.1.2 + 1 < (critClique p.1.1 p.2 u).length)).getD 0)
      (list := fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ => p.2)
      (test := fun q : ℕ × ℕ => decide (q.2 ≠ q.1))
      (by fun_prop) hu (by fun_prop)
  have hstep : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × List ℕ =>
        if (p.2.find? fun u => decide (p.1.2 + 1 < (critClique p.1.1 p.2 u).length)).isSome then
          let u := (p.2.find? fun u => decide (p.1.2 + 1 < (critClique p.1.1 p.2 u).length)).getD 0
          p.2.filter fun v => decide (v ≠ u)
        else p.2)
      (encPair (encPair encGraph encUnary) (encList encNat)) (encList encNat) :=
    hfind.optionIsSome.ite hfilt (by fun_prop)
  convert hstep using 1
  funext p
  unfold stepRule2
  cases p.2.find? (fun u => decide (p.1.2 + 1 < (critClique p.1.1 p.2 u).length)) <;> rfl

end Papers.arxiv_2306_16899

end
