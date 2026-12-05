module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Chen, Zihan Tan, "An
   $\tilde\Omega\big(\sqrt{\log |T|}\big)$ Lower Bound for Steiner Point Removal",
   arXiv:2310.07862, https://arxiv.org/abs/2310.07862. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07862.Defs
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pendant-Terminal Graph Construction (`arXiv:2310.07862`, Section 3)

This module formalizes the hard-instance graph construction from Section 3 of Yu Chen and Zihan Tan,
*"An $\tilde\Omega\big(\sqrt{\log |T|}\big)$ Lower Bound for Steiner Point Removal"*
(`arXiv:2310.07862`, `main.tex`, lines 248–253):

Given a base graph `G'` on `V'`, a terminal type `T`, an attachment map `attach : T → V'`, and a
pendant weight `M : ℝ`, `pendantGraph G' attach` is the simple graph on `V' ⊕ T` obtained by
attaching each terminal `.inr t` to `.inl (attach t)` by a single edge of weight `M`, while edges
of `G'` have weight `1` (`pendantWeight M`). For even `k`, `T = V' = Fin k` with `attach = id`
reproduces the paper's exact graph on `2k` vertices; for odd `k = 2n + 1`, taking
`V' = Fin (2 * n)` and `T = Fin (2 * n + 1)` attaches one extra pendant terminal to a base vertex
so that all distance, girth, and edge-count properties carry over uniformly.

## Main definitions and results

* `pendantGraph`, `pendantWeight`, `terminalSet`, `terminalEquiv`, `pendantInlHom`
* `pendantGraph_connected`, `ncard_edgeSet_pendantGraph`, `ncard_edgeSet_of_isRegularOfDegree`
* `le_weightedGirth_pendantGraph_of_le_egirth`
* `vertexDist_pendantGraph_inl_inl`, `vertexDist_pendantGraph_inr_inr`
* `pendant_terminal_walk_decomp`, `exists_shortest_terminal_walk`
-/

public section

namespace Papers.arxiv_2310_07862

open SimpleGraph

section Construction

variable {V' T : Type*}

/-- The simple graph on `V' ⊕ T` obtained from a base graph `G'` on `V'` by attaching each
terminal `.inr t` via a single pendant edge to `.inl (attach t)`. -/
def pendantGraph (G' : SimpleGraph V') (attach : T → V') : SimpleGraph (V' ⊕ T) where
  Adj x y :=
    match x, y with
    | .inl u, .inl v => G'.Adj u v
    | .inl u, .inr t => attach t = u
    | .inr t, .inl u => attach t = u
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (u | t) (v | s) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.elim⟩
  loopless := ⟨by
    rintro (u | t) h
    · exact G'.loopless.irrefl u h
    · exact h⟩

/-- Edge weight function on `V' ⊕ T`: base edges in `V'` have weight `1`, and pendant edges
between `V'` and `T` have weight `M`. -/
def pendantWeight (M : ℝ) : Sym2 (V' ⊕ T) → ℝ :=
  Sym2.lift ⟨fun x y ↦
    match x, y with
    | .inl _, .inl _ => 1
    | .inl _, .inr _ => M
    | .inr _, .inl _ => M
    | .inr _, .inr _ => 1,
    by rintro (u | t) (v | s) <;> rfl⟩

/-- The terminal subset `T` embedded as `Set.range Sum.inr` in `V' ⊕ T`. -/
def terminalSet (V' T : Type*) : Set (V' ⊕ T) :=
  Set.range Sum.inr

/-- Equivalence between `T` and the subtype `terminalSet V' T`. -/
noncomputable def terminalEquiv (V' T : Type*) : T ≃ terminalSet V' T where
  toFun t := ⟨.inr t, t, rfl⟩
  invFun x := x.property.choose
  left_inv t := Sum.inr.inj (⟨.inr t, t, rfl⟩ : terminalSet V' T).property.choose_spec
  right_inv x := Subtype.ext x.property.choose_spec

/-- The underlying vertex of `terminalEquiv V' T t` is `Sum.inr t`. -/
@[simp]
theorem terminalEquiv_apply_val (V' T : Type*) (t : T) :
    (terminalEquiv V' T t).val = Sum.inr t := by
  rfl

/-- Cardinality of `terminalSet V' T` equals `Nat.card T`. -/
theorem ncard_terminalSet (V' T : Type*) : (terminalSet V' T).ncard = Nat.card T := by
  exact Set.ncard_range_of_injective Sum.inr_injective

@[simp]
theorem pendantGraph_adj_inl_inl (G' : SimpleGraph V') (attach : T → V') (u v : V') :
    (pendantGraph G' attach).Adj (.inl u) (.inl v) ↔ G'.Adj u v := by
  exact Iff.rfl

@[simp]
theorem pendantGraph_adj_inl_inr (G' : SimpleGraph V') (attach : T → V') (u : V') (t : T) :
    (pendantGraph G' attach).Adj (.inl u) (.inr t) ↔ attach t = u := by
  exact Iff.rfl

@[simp]
theorem pendantGraph_adj_inr_inl (G' : SimpleGraph V') (attach : T → V') (t : T) (u : V') :
    (pendantGraph G' attach).Adj (.inr t) (.inl u) ↔ attach t = u := by
  exact Iff.rfl

@[simp]
theorem pendantGraph_adj_inr_inr (G' : SimpleGraph V') (attach : T → V') (t₁ t₂ : T) :
    ¬ (pendantGraph G' attach).Adj (.inr t₁) (.inr t₂) := by
  exact not_false

/-- Canonical graph homomorphism embedding `G'` into `pendantGraph G' attach` via `Sum.inl`. -/
abbrev pendantInlHom (G' : SimpleGraph V') (attach : T → V') : G' →g pendantGraph G' attach where
  toFun := Sum.inl
  map_rel' h := (pendantGraph_adj_inl_inl G' attach _ _).mpr h

/-- Underlying vertex map of `pendantInlHom G' attach` is `Sum.inl`. -/
@[simp]
theorem pendantInlHom_apply (G' : SimpleGraph V') (attach : T → V') (u : V') :
    pendantInlHom G' attach u = Sum.inl u := by
  rfl

@[simp]
theorem pendantWeight_inl_inl (M : ℝ) (u v : V') :
    pendantWeight (V' := V') (T := T) M s(.inl u, .inl v) = 1 := by
  rfl

@[simp]
theorem pendantWeight_inl_inr (M : ℝ) (u : V') (t : T) :
    pendantWeight (V' := V') (T := T) M s(.inl u, .inr t) = M := by
  rfl

@[simp]
theorem pendantWeight_inr_inl (M : ℝ) (t : T) (u : V') :
    pendantWeight (V' := V') (T := T) M s(.inr t, .inl u) = M := by
  rfl

/-- Every edge of `pendantGraph G' attach` has positive weight when `0 < M`. -/
theorem pendantWeight_pos (G' : SimpleGraph V') (attach : T → V') {M : ℝ} (hM : 0 < M) :
    ∀ ⦃x y : V' ⊕ T⦄, (pendantGraph G' attach).Adj x y → 0 < pendantWeight M s(x, y) := by
  rintro (u | t) (v | s) h
  · simp
  · simpa using hM
  · simpa using hM
  · exact h.elim

/-- Every edge of `pendantGraph G' attach` has nonnegative weight when `0 ≤ M`. -/
theorem pendantWeight_nonneg (G' : SimpleGraph V') (attach : T → V') {M : ℝ} (hM : 0 ≤ M) :
    ∀ ⦃x y : V' ⊕ T⦄, (pendantGraph G' attach).Adj x y →
      0 ≤ pendantWeight M s(x, y) := by
  rintro (u | t) (v | s) h
  · simp
  · simpa using hM
  · simpa using hM
  · exact h.elim

/-- Every terminal vertex `.inr t` has unique neighbor `.inl (attach t)` in
`pendantGraph G' attach`. -/
theorem pendantGraph_neighborSet_inr (G' : SimpleGraph V') (attach : T → V') (t : T) :
    (pendantGraph G' attach).neighborSet (.inr t) = { .inl (attach t) } := by
  ext (u | s)
  · simp [eq_comm]
  · simp

/-- Each terminal vertex `.inr t` has subsingleton neighbor set (degree `1`). -/
theorem pendantGraph_neighborSet_inr_subsingleton (G' : SimpleGraph V') (attach : T → V')
    (t : T) : ((pendantGraph G' attach).neighborSet (.inr t)).Subsingleton := by
  rw [pendantGraph_neighborSet_inr]
  exact Set.subsingleton_singleton

/-- `pendantGraph G' attach` is connected whenever `G'` is connected. -/
theorem pendantGraph_connected {G' : SimpleGraph V'} (attach : T → V') (hG' : G'.Connected) :
    (pendantGraph G' attach).Connected := by
  have hne : Nonempty (V' ⊕ T) := ⟨.inl hG'.nonempty.some⟩
  refine ⟨fun x y ↦ ?_⟩
  have htoInl : ∀ z : V' ⊕ T, ∃ u : V', (pendantGraph G' attach).Reachable z (.inl u) := by
    rintro (u | t)
    · exact ⟨u, Reachable.refl _⟩
    · exact ⟨attach t,
        (show (pendantGraph G' attach).Adj (.inr t) (.inl (attach t)) from rfl).reachable⟩
  obtain ⟨u, hxu⟩ := htoInl x
  obtain ⟨v, hyv⟩ := htoInl y
  have huv : (pendantGraph G' attach).Reachable (.inl u) (.inl v) :=
    (hG' u v).map (pendantInlHom G' attach)
  exact (hxu.trans huv).trans hyv.symm

/-- Mapping a walk in `G'` into `pendantGraph G' attach` preserves its weight as its combinatorial
length. -/
theorem walkLength_map_pendantInlHom {G' : SimpleGraph V'} (attach : T → V') (M : ℝ)
    {u v : V'} (p : G'.Walk u v) :
    SimpleGraph.walkLength (pendantWeight M) (p.map (pendantInlHom G' attach)) =
      (p.length : ℝ) := by
  induction p with
  | nil => simp
  | cons hadj q ih =>
    rw [Walk.map_cons, SimpleGraph.walkLength_cons, Walk.length_cons, ih,
      pendantInlHom_apply, pendantInlHom_apply, pendantWeight_inl_inl]
    push_cast
    ring

/-- The number of edges of `pendantGraph G' attach` is `|E(G')| + |T|`. -/
theorem ncard_edgeSet_pendantGraph [Finite V'] [Finite T]
    (G' : SimpleGraph V') (attach : T → V') :
    (pendantGraph G' attach).edgeSet.ncard = G'.edgeSet.ncard + Nat.card T := by
  let E₁ : Set (Sym2 (V' ⊕ T)) := Sym2.map Sum.inl '' G'.edgeSet
  let E₂ : Set (Sym2 (V' ⊕ T)) := Set.range (fun t : T ↦ s(.inl (attach t), .inr t))
  have hunion : (pendantGraph G' attach).edgeSet = E₁ ∪ E₂ := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rcases x with u | t <;> rcases y with v | s
      · simp only [mem_edgeSet, pendantGraph_adj_inl_inl, Set.mem_union, E₁, E₂, Set.mem_image,
          Set.mem_range]
        constructor
        · intro h
          left
          exact ⟨s(u, v), h, rfl⟩
        · rintro (⟨e', he', heq⟩ | ⟨r, hr⟩)
          · induction e' using Sym2.ind with
            | _ a b =>
              change s(Sum.inl a, Sum.inl b) = s(Sum.inl u, Sum.inl v) at heq
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · cases Sum.inl.inj h1; cases Sum.inl.inj h2; exact he'
              · cases Sum.inl.inj h1; cases Sum.inl.inj h2; exact he'.symm
          · rcases Sym2.eq_iff.mp hr with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp at h2
      · simp only [mem_edgeSet, pendantGraph_adj_inl_inr, Set.mem_union, E₁, E₂, Set.mem_image,
          Set.mem_range]
        constructor
        · intro h
          right
          exact ⟨s, by rw [h]⟩
        · rintro (⟨e', _, heq⟩ | ⟨r, hr⟩)
          · induction e' using Sym2.ind with
            | _ a b =>
              change s(Sum.inl a, Sum.inl b) = s(Sum.inl u, Sum.inr s) at heq
              rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
              · simp at h2
              · simp at h1
          · rcases Sym2.eq_iff.mp hr with ⟨h1, h2⟩ | ⟨h1, _⟩
            · rw [← Sum.inr.inj h2, Sum.inl.inj h1]
            · simp at h1
      · simp only [mem_edgeSet, pendantGraph_adj_inr_inl, Set.mem_union, E₁, E₂, Set.mem_image,
          Set.mem_range]
        constructor
        · intro h
          right
          exact ⟨t, by rw [h, Sym2.eq_swap]⟩
        · rintro (⟨e', _, heq⟩ | ⟨r, hr⟩)
          · induction e' using Sym2.ind with
            | _ a b =>
              change s(Sum.inl a, Sum.inl b) = s(Sum.inr t, Sum.inl v) at heq
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
              · simp at h1
              · simp at h2
          · rcases Sym2.eq_iff.mp hr with ⟨h1, _⟩ | ⟨h1, h2⟩
            · simp at h1
            · rw [← Sum.inr.inj h2, Sum.inl.inj h1]
      · simp only [mem_edgeSet, pendantGraph_adj_inr_inr, Set.mem_union, E₁, E₂, Set.mem_image,
          Set.mem_range, false_iff, not_or]
        constructor
        · rintro ⟨e', _, heq⟩
          induction e' using Sym2.ind with
          | _ a b =>
            change s(Sum.inl a, Sum.inl b) = s(Sum.inr t, Sum.inr s) at heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
        · rintro ⟨r, hr⟩
          rcases Sym2.eq_iff.mp hr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
  have hdisj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    rintro e ⟨e', _, rfl⟩ ⟨r, hr⟩
    induction e' using Sym2.ind with
    | _ a b =>
      change s(Sum.inl (attach r), Sum.inr r) = s(Sum.inl a, Sum.inl b) at hr
      rcases Sym2.eq_iff.mp hr with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp at h2
  have hcard1 : E₁.ncard = G'.edgeSet.ncard :=
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective)
  have hinj2 :
      Function.Injective (fun t : T ↦ s((Sum.inl (attach t) : V' ⊕ T), Sum.inr t)) := by
    intro t₁ t₂ h
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Sum.inr.inj h2
    · simp at h1
  have hcard2 : E₂.ncard = Nat.card T := Set.ncard_range_of_injective hinj2
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hcard1, hcard2]

/-- Handshaking identity for edge cardinality of a `d`-regular finite graph:
`2 * |E(G')| = d * |V'|`. -/
theorem two_mul_ncard_edgeSet_of_isRegularOfDegree [Fintype V'] {G' : SimpleGraph V'}
    [DecidableRel G'.Adj] {d : ℕ} (hreg : G'.IsRegularOfDegree d) :
    2 * G'.edgeSet.ncard = d * Fintype.card V' := by
  have hsum := G'.sum_degrees_eq_twice_card_edges
  have hregSum : ∑ v : V', G'.degree v = d * Fintype.card V' := by
    rw [Finset.sum_congr rfl fun v _ ↦ hreg v]
    simp [mul_comm]
  have hcard : G'.edgeSet.ncard = G'.edgeFinset.card := by
    rw [← Set.ncard_coe_finset G'.edgeFinset, coe_edgeFinset]
  omega

/-- Every walk in `pendantGraph G' attach` whose support contains no terminal `.inr t` lifts to a
walk in `G'` with the same length and mapped edges. -/
private def liftWalkOfNoInr {G' : SimpleGraph V'} {attach : T → V'} :
    ∀ {u v : V'} (p : (pendantGraph G' attach).Walk (.inl u) (.inl v)),
      (∀ t : T, Sum.inr t ∉ p.support) →
      { q : G'.Walk u v // q.map (pendantInlHom G' attach) = p }
  | _, _, .nil, _ => ⟨.nil, rfl⟩
  | u, v, .cons (v := .inl w) hadj r, hno =>
    let ⟨q, hq⟩ := liftWalkOfNoInr r (fun t ht ↦ hno t (List.mem_cons_of_mem _ ht))
    ⟨.cons ((pendantGraph_adj_inl_inl G' attach u w).mp hadj) q, by rw [Walk.map_cons, hq]⟩
  | _, _, .cons (v := .inr t) _ _, hno =>
    False.elim (hno t (List.mem_cons_of_mem _ (Walk.start_mem_support _)))

/-- Any trail in `pendantGraph G' attach` between two base vertices `.inl u` and `.inl v` contains
no terminal vertex `.inr t` in its support. -/
theorem notMem_support_inr_of_isTrail {G' : SimpleGraph V'} {attach : T → V'}
    {u v : V'} {p : (pendantGraph G' attach).Walk (.inl u) (.inl v)}
    (hp : p.IsTrail) (t : T) : Sum.inr t ∉ p.support :=
  hp.notMem_support_of_subsingleton_neighborSet (by simp) (by simp)
    (pendantGraph_neighborSet_inr_subsingleton G' attach t)

/-- Any simple cycle in `pendantGraph G' attach` cannot start at a terminal vertex `.inr t`. -/
theorem cycle_start_not_inr {G' : SimpleGraph V'} {attach : T → V'}
    {t : T} {c : (pendantGraph G' attach).Walk (.inr t) (.inr t)} (hc : c.IsCycle) : False := by
  have h1 : c.snd ∈ (pendantGraph G' attach).neighborSet (.inr t) :=
    c.adj_snd hc.not_nil
  have h2 : c.penultimate ∈ (pendantGraph G' attach).neighborSet (.inr t) :=
    (c.adj_penultimate hc.not_nil).symm
  have heq : c.snd = c.penultimate :=
    pendantGraph_neighborSet_inr_subsingleton G' attach t h1 h2
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.support.dropLast.Nodup := hc.nodup_dropLast_support
  have hlt1 : 1 < c.support.dropLast.length := by
    simp only [List.length_dropLast, Walk.length_support]; omega
  have hlt2 : c.length - 1 < c.support.dropLast.length := by
    simp only [List.length_dropLast, Walk.length_support]; omega
  have hget1 : c.support.dropLast[1]'hlt1 = c.snd := by
    rw [List.getElem_dropLast, Walk.support_getElem_eq_getVert]
  have hget2 : c.support.dropLast[c.length - 1]'hlt2 = c.penultimate := by
    rw [List.getElem_dropLast, Walk.support_getElem_eq_getVert, Walk.penultimate]
  have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
    (a₁ := ⟨1, hlt1⟩) (a₂ := ⟨c.length - 1, hlt2⟩) (by simpa [hget1, hget2] using heq)
  have h1eq : 1 = c.length - 1 := congrArg Fin.val hidx
  omega

/-- The weighted girth of `(pendantGraph G' attach, pendantWeight M)` is at least `(g : EReal)`
whenever `G'` has extended girth at least `g`. -/
theorem le_weightedGirth_pendantGraph_of_le_egirth {G' : SimpleGraph V'} (attach : T → V')
    (M : ℝ) {g : ℕ} (hg : (g : ℕ∞) ≤ G'.egirth) :
    ((g : ℝ) : EReal) ≤ weightedGirth (pendantGraph G' attach) (pendantWeight M) := by
  rw [le_weightedGirth_iff]
  rintro (u | t) c hc
  · obtain ⟨q, hq⟩ := liftWalkOfNoInr c (notMem_support_inr_of_isTrail hc.isTrail)
    have hqcyc : q.IsCycle := by
      have hmap : (q.map (pendantInlHom G' attach)).IsCycle := hq.symm ▸ hc
      exact hmap.of_map
    have hglen : (g : ℕ∞) ≤ q.length := hg.trans hqcyc.egirth_le_length
    have hgNat : g ≤ q.length := Nat.cast_le.mp hglen
    rw [← hq, walkLength_map_pendantInlHom]
    exact EReal.coe_le_coe_iff.mpr (Nat.cast_le.mpr hgNat)
  · exact False.elim (cycle_start_not_inr hc)

/-- Shortest-path distance between two base vertices `.inl u` and `.inl v` in
`(pendantGraph G' attach, pendantWeight M)` equals `G'.dist u v` (for `0 ≤ M`). -/
theorem vertexDist_pendantGraph_inl_inl [Finite V'] [Finite T]
    {G' : SimpleGraph V'} (attach : T → V')
    {M : ℝ} (hM : 0 ≤ M) {u v : V'} (hr : G'.Reachable u v) :
    SimpleGraph.vertexDist (pendantGraph G' attach) (pendantWeight M) (.inl u) (.inl v) =
      (G'.dist u v : ℝ) := by
  classical
  have hw := pendantWeight_nonneg G' attach hM
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have hle := SimpleGraph.vertexDist_le hw (p.map (pendantInlHom G' attach))
    rwa [walkLength_map_pendantInlHom, hp] at hle
  · have hreach : (pendantGraph G' attach).Reachable (.inl u) (.inl v) :=
      hr.map (pendantInlHom G' attach)
    obtain ⟨p, hpPath, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw hreach
    rw [← hp]
    obtain ⟨q, hq⟩ := liftWalkOfNoInr p (notMem_support_inr_of_isTrail hpPath.isTrail)
    have hlen : SimpleGraph.walkLength (pendantWeight M) p = (q.length : ℝ) := by
      rw [← hq, walkLength_map_pendantInlHom]
    rw [hlen]
    exact Nat.cast_le.mpr (G'.dist_le q)

/-- Any walk in `pendantGraph G' attach` between two distinct terminals `.inr t₁` and `.inr t₂`
decomposes into the initial pendant edge `(.inr t₁, .inl (attach t₁))`, an interior walk `q`
between `.inl (attach t₁)` and `.inl (attach t₂)`, and the final pendant edge
`(.inl (attach t₂), .inr t₂)`. -/
theorem pendant_terminal_walk_decomp {G' : SimpleGraph V'} {attach : T → V'}
    (M : ℝ) {t₁ t₂ : T} (hne : t₁ ≠ t₂)
    (p : (pendantGraph G' attach).Walk (.inr t₁) (.inr t₂)) :
    ∃ q : (pendantGraph G' attach).Walk (.inl (attach t₁)) (.inl (attach t₂)),
      SimpleGraph.walkLength (pendantWeight M) p =
        2 * M + SimpleGraph.walkLength (pendantWeight M) q ∧
      (∀ e ∈ q.edges, e ∈ p.edges) := by
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj₁ r =>
    rename_i y
    rcases y with u | s
    · have hu : attach t₁ = u := hadj₁
      subst hu
      cases hrr : r.reverse with
      | cons hadj₂ qrev =>
        rename_i z
        rcases z with v | s'
        · have hv : attach t₂ = v := hadj₂
          subst hv
          refine ⟨qrev.reverse, ?_, ?_⟩
          · rw [SimpleGraph.walkLength_cons, pendantWeight_inr_inl]
            have hrevLen : SimpleGraph.walkLength (pendantWeight M) r =
                SimpleGraph.walkLength (pendantWeight M) (Walk.cons hadj₂ qrev) := by
              rw [← hrr, SimpleGraph.walkLength_reverse]
            rw [hrevLen, SimpleGraph.walkLength_cons, pendantWeight_inr_inl,
              SimpleGraph.walkLength_reverse]
            ring
          · intro e he
            rw [Walk.edges_cons]
            apply List.mem_cons_of_mem
            have he' : e ∈ qrev.edges := by simpa [Walk.edges_reverse] using he
            have hmem : e ∈ r.reverse.edges := by
              rw [hrr, Walk.edges_cons]
              exact List.mem_cons_of_mem _ he'
            simpa [Walk.edges_reverse] using hmem
        · exact hadj₂.elim
    · exact hadj₁.elim

/-- Exact shortest-path distance between two distinct terminals `.inr t₁` and `.inr t₂` in
`(pendantGraph G' attach, pendantWeight M)`:
`dist(.inr t₁, .inr t₂) = 2 * M + G'.dist (attach t₁) (attach t₂)`. -/
theorem vertexDist_pendantGraph_inr_inr [Finite V'] [Finite T]
    {G' : SimpleGraph V'} (attach : T → V')
    {M : ℝ} (hM : 0 ≤ M) {t₁ t₂ : T} (hne : t₁ ≠ t₂)
    (hr : G'.Reachable (attach t₁) (attach t₂)) :
    SimpleGraph.vertexDist (pendantGraph G' attach) (pendantWeight M) (.inr t₁) (.inr t₂) =
      2 * M + (G'.dist (attach t₁) (attach t₂) : ℝ) := by
  have hw := pendantWeight_nonneg G' attach hM
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    have h₁ : (pendantGraph G' attach).Adj (.inr t₁) (.inl (attach t₁)) := rfl
    have h₂ : (pendantGraph G' attach).Adj (.inl (attach t₂)) (.inr t₂) := rfl
    let w : (pendantGraph G' attach).Walk (.inr t₁) (.inr t₂) :=
      Walk.cons h₁ ((p.map (pendantInlHom G' attach)).concat h₂)
    have hlen : SimpleGraph.walkLength (pendantWeight M) w = 2 * M + (p.length : ℝ) := by
      dsimp only [w]
      rw [Walk.concat_eq_append, SimpleGraph.walkLength_cons, SimpleGraph.walkLength_append,
        walkLength_map_pendantInlHom, SimpleGraph.walkLength_cons, SimpleGraph.walkLength_nil,
        pendantInlHom_apply, pendantWeight_inr_inl, pendantWeight_inl_inr]
      ring
    exact (SimpleGraph.vertexDist_le hw w).trans (by rw [hlen, hp])
  · have hreach : (pendantGraph G' attach).Reachable (.inr t₁) (.inr t₂) := by
      have h₁ : (pendantGraph G' attach).Adj (.inr t₁) (.inl (attach t₁)) := rfl
      have h₂ : (pendantGraph G' attach).Adj (.inl (attach t₂)) (.inr t₂) := rfl
      exact (h₁.reachable.trans (hr.map (pendantInlHom G' attach))).trans h₂.reachable
    obtain ⟨p, -, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw hreach
    rw [← hp]
    obtain ⟨q, hqLen, -⟩ := pendant_terminal_walk_decomp M hne p
    have hqge : (G'.dist (attach t₁) (attach t₂) : ℝ) ≤
        SimpleGraph.walkLength (pendantWeight M) q := by
      rw [← vertexDist_pendantGraph_inl_inl attach hM hr]
      exact SimpleGraph.vertexDist_le hw q
    linarith

/-- Lower bound `2 * M ≤ dist(.inr t₁, .inr t₂)` for any two distinct terminals. -/
theorem two_mul_le_vertexDist_pendantGraph_inr_inr [Finite V'] [Finite T]
    {G' : SimpleGraph V'} (attach : T → V')
    {M : ℝ} (hM : 0 ≤ M) {t₁ t₂ : T} (hne : t₁ ≠ t₂)
    (hr : G'.Reachable (attach t₁) (attach t₂)) :
    2 * M ≤ SimpleGraph.vertexDist (pendantGraph G' attach) (pendantWeight M)
      (.inr t₁) (.inr t₂) := by
  rw [vertexDist_pendantGraph_inr_inr attach hM hne hr]
  have hnn : (0 : ℝ) ≤ (G'.dist (attach t₁) (attach t₂) : ℝ) := Nat.cast_nonneg _
  linarith

/-- Every pair of distinct terminals `.inr t₁` and `.inr t₂` (with `attach t₁` and `attach t₂`
connected in `G'`) admits a shortest path in `pendantGraph G' attach` formed by the two pendant
edges and a simple shortest path `q'` in `G'` of length `G'.dist (attach t₁) (attach t₂)`. -/
theorem exists_shortest_terminal_walk [Finite V'] [Finite T]
    {G' : SimpleGraph V'} (attach : T → V')
    {M : ℝ} (hM : 0 ≤ M) {t₁ t₂ : T} (hne : t₁ ≠ t₂)
    (hr : G'.Reachable (attach t₁) (attach t₂)) :
    ∃ (q' : G'.Walk (attach t₁) (attach t₂)),
      q'.IsPath ∧
      q'.length = G'.dist (attach t₁) (attach t₂) ∧
      let h₁ : (pendantGraph G' attach).Adj (.inr t₁) (.inl (attach t₁)) :=
        (pendantGraph_adj_inr_inl G' attach t₁ (attach t₁)).mpr rfl
      let h₂ : (pendantGraph G' attach).Adj (.inl (attach t₂)) (.inr t₂) :=
        (pendantGraph_adj_inl_inr G' attach (attach t₂) t₂).mpr rfl
      let Q := Walk.cons h₁ ((q'.map (pendantInlHom G' attach)).concat h₂)
      SimpleGraph.walkLength (pendantWeight M) Q =
        SimpleGraph.vertexDist (pendantGraph G' attach) (pendantWeight M)
          (.inr t₁) (.inr t₂) ∧
      ∀ (u v : V'),
        s((Sum.inl u : V' ⊕ T), Sum.inl v) ∈ Q.edges ↔ s(u, v) ∈ q'.edges := by
  classical
  obtain ⟨q₀, hq₀⟩ := hr.exists_walk_length_eq_dist
  let q' := q₀.bypass
  have hq'path : q'.IsPath := q₀.bypass_isPath
  have hq'len : q'.length = G'.dist (attach t₁) (attach t₂) :=
    le_antisymm (q₀.length_bypass_le_length.trans_eq hq₀) (G'.dist_le q')
  refine ⟨q', hq'path, hq'len, ?_, ?_⟩
  · rw [vertexDist_pendantGraph_inr_inr attach hM hne hr]
    simp only [Walk.concat_eq_append, SimpleGraph.walkLength_cons,
      SimpleGraph.walkLength_append, walkLength_map_pendantInlHom,
      SimpleGraph.walkLength_nil, pendantInlHom_apply, pendantWeight_inr_inl,
      pendantWeight_inl_inr, hq'len]
    ring
  · intro u v
    simp only [Walk.concat_eq_append, Walk.edges_cons, Walk.edges_append, Walk.edges_nil,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false, pendantInlHom_apply]
    have hnot1 : s((Sum.inl u : V' ⊕ T), Sum.inl v) ≠ s(.inr t₁, .inl (attach t₁)) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp at h1
      · simp at h2
    have hnot2 : s((Sum.inl u : V' ⊕ T), Sum.inl v) ≠ s(.inl (attach t₂), .inr t₂) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · simp at h2
      · simp at h1
    rw [or_iff_right hnot1, or_iff_left hnot2, Walk.edges_map]
    have hfn : (⇑(pendantInlHom G' attach) : V' → V' ⊕ T) = Sum.inl :=
      funext (pendantInlHom_apply G' attach)
    rw [hfn, List.mem_map]
    constructor
    · rintro ⟨e, he, heq⟩
      have hinj : Function.Injective (Sym2.map (Sum.inl : V' → V' ⊕ T)) :=
        Sym2.map.injective Sum.inl_injective
      have : e = s(u, v) := hinj (by simpa using heq)
      rwa [← this]
    · intro hmem
      exact ⟨s(u, v), hmem, rfl⟩

end Construction

end Papers.arxiv_2310_07862
