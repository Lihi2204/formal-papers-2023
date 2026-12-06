module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Haeupler, D Ellis Hershkowitz,
   Zihan Tan, "Parallel Greedy Spanners", arXiv:2304.08892v1, https://arxiv.org/abs/2304.08892.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_08892.Defs

/-!
# High-Girth Regular Bipartite Graphs and Matching Decompositions

Combinatorial helper constructions supporting the counterexample to the literal statement of
Theorem 3 (`main.tex:404-409`) in `Counterexample.lean`:

## Main results

* `Papers.arxiv_2304_08892.exists_k_disjoint_d_regular_high_girth`: via a bipartite Erdős–Sachs
  extremal construction and Hall's marriage decomposition, produces `k` pairwise edge-disjoint
  `d`-regular bipartite graphs on `Fin M ⊕ Fin M` (`M = 4 * (k * d + 1)^(s + 1)`) whose union has
  girth at least `s + 2`.
* `Papers.arxiv_2304_08892.card_filter_mod_add_lt`: exact degree `r` of the modular bipartite
  relation `(a + b) % B < r` on `Fin B`.
-/

public section

open scoped Finset SimpleGraph

namespace Papers.arxiv_2304_08892

/-- A simple graph on `Fin M ⊕ Fin M` is bipartite across the two summands. -/
@[nolint defsWithUnderscore]
def IsSumBipartite {M : ℕ} (H : SimpleGraph (Fin M ⊕ Fin M)) : Prop :=
  ∀ x y, H.Adj x y → (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)

/-- Every edge of a sum-bipartite graph connects a left vertex to a right vertex. -/
theorem IsSumBipartite.adj {M : ℕ} {H : SimpleGraph (Fin M ⊕ Fin M)}
    (hH : IsSumBipartite H) {x y : Fin M ⊕ Fin M} (hxy : H.Adj x y) :
    (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft) :=
  hH x y hxy

/-- Bypassing repeated vertices in a walk does not increase its length. -/
private lemma walk_toPath_length_le {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : p.toPath.1.length ≤ p.length := by
  have h := p.darts_bypass_sublist_darts.length_le
  simpa [SimpleGraph.Walk.toPath, SimpleGraph.Walk.length_darts] using h

/-- Finite ball of radius `r` around `v` in `H` (defined via walk lengths). -/
private noncomputable def walkBall {V : Type*} [Fintype V] (H : SimpleGraph V) (v : V) (r : ℕ) :
    Finset V := by
  classical
  exact Finset.univ.filter fun w ↦ ∃ p : H.Walk v w, p.length ≤ r

private lemma mem_walkBall {V : Type*} [Fintype V] {H : SimpleGraph V} {v w : V} {r : ℕ} :
    w ∈ walkBall H v r ↔ ∃ p : H.Walk v w, p.length ≤ r := by
  classical
  simp [walkBall]

/-- If every vertex of `H` has degree at most `D`, then `|walkBall H v r| ≤ (D + 1)^r`. -/
private lemma card_walkBall_le {V : Type*} [Fintype V] {H : SimpleGraph V} {D : ℕ}
    (hD : ∀ u : V, (H.neighborSet u).ncard ≤ D) (v : V) (r : ℕ) :
    (walkBall H v r).card ≤ (D + 1) ^ r := by
  classical
  induction r with
  | zero =>
    have hsub : walkBall H v 0 ⊆ {v} := fun w hw ↦ by
      obtain ⟨p, hp⟩ := mem_walkBall.mp hw
      cases p with
      | nil => exact Finset.mem_singleton_self v
      | cons _ _ => simp at hp
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ r ih =>
    have hsub : walkBall H v (r + 1) ⊆
        walkBall H v r ∪ (walkBall H v r).biUnion fun u ↦ H.neighborFinset u := by
      intro w hw
      obtain ⟨p, hp⟩ := mem_walkBall.mp hw
      cases hrev : p.reverse with
      | nil =>
        exact Finset.mem_union_left _ (mem_walkBall.mpr ⟨.nil, by simp⟩)
      | cons hwu q =>
        rename_i u
        have hlen : q.length + 1 = p.length := by
          have := congrArg SimpleGraph.Walk.length hrev
          simpa [SimpleGraph.Walk.length_reverse] using this.symm
        have hu : u ∈ walkBall H v r := mem_walkBall.mpr ⟨q.reverse, by
          rw [SimpleGraph.Walk.length_reverse]; omega⟩
        exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨u, hu, (H.mem_neighborFinset u w).mpr hwu.symm⟩)
    calc (walkBall H v (r + 1)).card
        ≤ (walkBall H v r ∪ (walkBall H v r).biUnion fun u ↦ H.neighborFinset u).card :=
          Finset.card_le_card hsub
      _ ≤ (walkBall H v r).card +
            ((walkBall H v r).biUnion fun u ↦ H.neighborFinset u).card :=
          Finset.card_union_le _ _
      _ ≤ (walkBall H v r).card + ∑ u ∈ walkBall H v r, (H.neighborFinset u).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ (walkBall H v r).card + ∑ _u ∈ walkBall H v r, D := by
          refine Nat.add_le_add_left (Finset.sum_le_sum fun u _ ↦ ?_) _
          have h1 := hD u
          rwa [ncard_neighborSet_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree] at h1
      _ = (walkBall H v r).card * (D + 1) := by
          rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ (D + 1) ^ r * (D + 1) := Nat.mul_le_mul_right _ ih
      _ = (D + 1) ^ (r + 1) := by ring

/-- Splitting a trail `p` at an edge `s(u, v) ∈ p.edges` decomposes `p` into two prefix/suffix
walks avoiding `s(u, v)` whose lengths sum to `p.length - 1`. -/
private lemma split_trail_at_edge' {V : Type*} {G : SimpleGraph V} {a b u v : V}
    (p : G.Walk a b) (hp : p.IsTrail) (hmem : s(u, v) ∈ p.edges) :
    (∃ (q₁ : (G.deleteEdges {s(u, v)}).Walk a u) (q₂ : (G.deleteEdges {s(u, v)}).Walk v b),
        q₁.length + 1 + q₂.length = p.length) ∨
    (∃ (r₁ : (G.deleteEdges {s(u, v)}).Walk a v) (r₂ : (G.deleteEdges {s(u, v)}).Walk u b),
        r₁.length + 1 + r₂.length = p.length) := by
  induction p with
  | nil => simp at hmem
  | @cons a x b hax q ih =>
    have hnodup := hp.edges_nodup
    simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup hmem
    rcases hmem with heq | hmq
    · have hq_not : s(u, v) ∉ q.edges := by rw [heq]; exact hnodup.1
      have hq_del : ∀ e ∈ q.edges, e ∈ (G.deleteEdges {s(u, v)}).edgeSet := fun e he ↦ by
        rw [SimpleGraph.edgeSet_deleteEdges]
        exact ⟨SimpleGraph.Walk.edges_subset_edgeSet q he, fun hm ↦ hq_not (hm ▸ he)⟩
      let q' : (G.deleteEdges {s(u, v)}).Walk x b := q.transfer _ hq_del
      have hq'_len : q'.length = q.length := SimpleGraph.Walk.length_transfer q _
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨.nil, q', by simp [hq'_len]; omega⟩
      · right; exact ⟨.nil, q', by simp [hq'_len]; omega⟩
    · have hne : s(a, x) ≠ s(u, v) := fun h ↦ hnodup.1 (h.symm ▸ hmq)
      have hax_del : (G.deleteEdges {s(u, v)}).Adj a x := by
        rw [SimpleGraph.deleteEdges_adj]; exact ⟨hax, hne⟩
      rcases ih hp.of_cons hmq with ⟨q₁, q₂, hlen⟩ | ⟨r₁, r₂, hlen⟩
      · left; exact ⟨SimpleGraph.Walk.cons hax_del q₁, q₂, by simp; omega⟩
      · right; exact ⟨SimpleGraph.Walk.cons hax_del r₁, r₂, by simp; omega⟩

/-- Sum of left degrees equals sum of right degrees in a bipartite graph on `Fin M ⊕ Fin M`. -/
private lemma sum_left_deg_eq_right_deg {M : ℕ} {H : SimpleGraph (Fin M ⊕ Fin M)}
    (hbip : IsSumBipartite H) :
    (∑ a : Fin M, (H.neighborSet (.inl a)).ncard) =
      ∑ b : Fin M, (H.neighborSet (.inr b)).ncard := by
  classical
  have hL : (∑ a : Fin M, (H.neighborSet (.inl a)).ncard) =
      ((Finset.univ : Finset (Fin M × Fin M)).filter fun p ↦ H.Adj (.inl p.1) (.inr p.2)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.card_filter, ncard_neighborSet_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun b _ ↦ Sum.inr b) ?_ ?_ ?_
    · intro b hb
      exact (H.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hb).2
    · intro _ _ _ _ h; exact Sum.inr.inj h
    · intro w hw
      have hadj : H.Adj (.inl a) w := (H.mem_neighborFinset _ _).mp hw
      cases w with
      | inl _ =>
        rcases hbip _ _ hadj with ⟨_, hr⟩ | ⟨hr, _⟩ <;> simp at hr
      | inr b =>
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  have hR : (∑ b : Fin M, (H.neighborSet (.inr b)).ncard) =
      ((Finset.univ : Finset (Fin M × Fin M)).filter fun p ↦ H.Adj (.inl p.1) (.inr p.2)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.card_filter, ncard_neighborSet_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun a _ ↦ Sum.inl a) ?_ ?_ ?_
    · intro a ha
      exact (H.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp ha).2.symm
    · intro _ _ _ _ h; exact Sum.inl.inj h
    · intro w hw
      have hadj : H.Adj (.inr b) w := (H.mem_neighborFinset _ _).mp hw
      cases w with
      | inl a =>
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩, rfl⟩
      | inr _ =>
        rcases hbip _ _ hadj with ⟨hl, _⟩ | ⟨_, hl⟩ <;> simp at hl
  rw [hL, hR]

/-- **Bipartite Erdős–Sachs**: for every `D ≥ 1` and `s ≥ 2`, setting `M = 4 * (D + 1)^(s + 1)`,
there exists a `D`-regular bipartite simple graph `H` on `Fin M ⊕ Fin M` of girth at least `s + 2`
(meaning every walk between endpoints of an edge `e` in `H - e` has length `> s`). -/
private theorem exists_regular_bipartite_high_girth {D s : ℕ} (hD : 1 ≤ D) (hs : 2 ≤ s) :
    let M : ℕ := 4 * (D + 1) ^ (s + 1)
    ∃ H : SimpleGraph (Fin M ⊕ Fin M),
      IsSumBipartite H ∧
      (∀ v, (H.neighborSet v).ncard = D) ∧
      (∀ x y, H.Adj x y → ∀ p : (H.deleteEdges {s(x, y)}).Walk x y, s < p.length) := by
  classical
  intro M
  let Good : SimpleGraph (Fin M ⊕ Fin M) → Prop := fun H ↦
    IsSumBipartite H ∧
    (∀ v, (H.neighborSet v).ncard ≤ D) ∧
    (∀ x y, H.Adj x y → ∀ p : (H.deleteEdges {s(x, y)}).Walk x y, s < p.length)
  let N : ℕ := Fintype.card (Sym2 (Fin M ⊕ Fin M))
  let P : ℕ → Prop := fun m ↦ ∃ H : SimpleGraph (Fin M ⊕ Fin M), Good H ∧ H.edgeSet.ncard = m
  have hP0 : P 0 := by
    refine ⟨⊥, ⟨fun _ _ h ↦ False.elim h, fun v ↦ by simp, fun _ _ h ↦ False.elim h⟩, by simp⟩
  let mMax : ℕ := Nat.findGreatest P N
  have hPm : P mMax := Nat.findGreatest_spec (Nat.zero_le N) hP0
  obtain ⟨H, hHgood, hHcard⟩ := hPm
  have hHmax : ∀ H' : SimpleGraph (Fin M ⊕ Fin M), Good H' → H'.edgeSet.ncard ≤ mMax :=
    fun H' hH' ↦ Nat.le_findGreatest
      (by rw [← H'.coe_edgeFinset, Set.ncard_coe_finset]; exact Finset.card_le_univ _)
      ⟨H', hH', rfl⟩
  refine ⟨H, hHgood.1, ?_, hHgood.2.2⟩
  -- Prove H is D-regular by maximality of |E(H)|.
  by_contra hnotreg
  push Not at hnotreg
  obtain ⟨v₀, hv₀_ne⟩ := hnotreg
  have hv₀_lt : (H.neighborSet v₀).ncard < D := lt_of_le_of_ne (hHgood.2.1 v₀) hv₀_ne
  -- Both sides must have a vertex of degree < D (since left and right degree sums match).
  have hsum_eq := sum_left_deg_eq_right_deg hHgood.1
  have hex_left : ∃ a₀ : Fin M, (H.neighborSet (.inl a₀)).ncard < D := by
    by_contra hall
    push Not at hall
    have hL : ∑ a : Fin M, (H.neighborSet (.inl a)).ncard = M * D := by
      have h1 : ∀ a : Fin M, (H.neighborSet (.inl a)).ncard = D := fun a ↦
        le_antisymm (hHgood.2.1 (.inl a)) (hall a)
      simp_rw [h1]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hR : ∀ b : Fin M, (H.neighborSet (.inr b)).ncard = D := by
      intro b
      by_contra hne
      have hlt : (H.neighborSet (.inr b)).ncard < D :=
        lt_of_le_of_ne (hHgood.2.1 (.inr b)) hne
      have hlt_sum : ∑ b' : Fin M, (H.neighborSet (.inr b')).ncard < ∑ _b' : Fin M, D :=
        Finset.sum_lt_sum (fun b' _ ↦ hHgood.2.1 (.inr b')) ⟨b, Finset.mem_univ b, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt_sum
      omega
    cases v₀ with
    | inl a => exact hv₀_ne (le_antisymm (hHgood.2.1 (.inl a)) (hall a))
    | inr b => exact hv₀_ne (hR b)
  have hex_right : ∃ b₀ : Fin M, (H.neighborSet (.inr b₀)).ncard < D := by
    by_contra hall
    push Not at hall
    have hR : ∑ b : Fin M, (H.neighborSet (.inr b)).ncard = M * D := by
      have h1 : ∀ b : Fin M, (H.neighborSet (.inr b)).ncard = D := fun b ↦
        le_antisymm (hHgood.2.1 (.inr b)) (hall b)
      simp_rw [h1]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hL : ∀ a : Fin M, (H.neighborSet (.inl a)).ncard = D := by
      intro a
      by_contra hne
      have hlt : (H.neighborSet (.inl a)).ncard < D :=
        lt_of_le_of_ne (hHgood.2.1 (.inl a)) hne
      have hlt_sum : ∑ a' : Fin M, (H.neighborSet (.inl a')).ncard < ∑ _a' : Fin M, D :=
        Finset.sum_lt_sum (fun a' _ ↦ hHgood.2.1 (.inl a')) ⟨a, Finset.mem_univ a, hlt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt_sum
      omega
    cases v₀ with
    | inl a => exact hv₀_ne (hL a)
    | inr b => exact hv₀_ne (le_antisymm (hHgood.2.1 (.inr b)) (hall b))
  obtain ⟨a₀, ha₀_lt⟩ := hex_left
  obtain ⟨b₀, hb₀_lt⟩ := hex_right
  -- Pick b₁ such that inr b₁ is outside both balls of radius s + 1 around inl a₀ and inr b₀.
  let badR : Finset (Fin M) := Finset.univ.filter fun b ↦
    Sum.inr b ∈ walkBall H (.inl a₀) (s + 1) ∪ walkBall H (.inr b₀) (s + 1)
  have hbad_card : badR.card < M := by
    have hinj : badR.card ≤ (walkBall H (.inl a₀) (s + 1) ∪ walkBall H (.inr b₀) (s + 1)).card := by
      calc badR.card = (badR.image Sum.inr).card :=
            (Finset.card_image_of_injective badR Sum.inr_injective).symm
        _ ≤ (walkBall H (.inl a₀) (s + 1) ∪ walkBall H (.inr b₀) (s + 1)).card := by
            refine Finset.card_le_card fun w hw ↦ ?_
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
            exact (Finset.mem_filter.mp hb).2
    have hu := Finset.card_union_le (walkBall H (.inl a₀) (s + 1)) (walkBall H (.inr b₀) (s + 1))
    have h1 := card_walkBall_le hHgood.2.1 (.inl a₀) (s + 1)
    have h2 := card_walkBall_le hHgood.2.1 (.inr b₀) (s + 1)
    have hpos : 0 < (D + 1) ^ (s + 1) := by positivity
    dsimp only [M]
    omega
  have hex_b₁ : ∃ b₁ : Fin M, b₁ ∉ badR := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin M)) ⊆ badR := fun b _ ↦ hall b
    have := Finset.card_le_card hsub
    simp at this
    omega
  obtain ⟨b₁, hb₁_not⟩ := hex_b₁
  have hb₁_far_a₀ : ∀ p : H.Walk (.inl a₀) (.inr b₁), s + 1 < p.length := fun p ↦ by
    by_contra hle
    exact hb₁_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_union_left _ (mem_walkBall.mpr ⟨p, by omega⟩)⟩)
  have hb₁_far_b₀ : ∀ p : H.Walk (.inr b₀) (.inr b₁), s + 1 < p.length := fun p ↦ by
    by_contra hle
    exact hb₁_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_union_right _ (mem_walkBall.mpr ⟨p, by omega⟩)⟩)
  have hnot_adj_a₀b₁ : ¬ H.Adj (.inl a₀) (.inr b₁) := fun hadj ↦ by
    have := hb₁_far_a₀ (SimpleGraph.Walk.cons hadj .nil)
    simp at this
  -- Case 1: deg(inr b₁) < D — simply add the edge {inl a₀, inr b₁}.
  by_cases hb₁_lt : (H.neighborSet (.inr b₁)).ncard < D
  · let H' : SimpleGraph (Fin M ⊕ Fin M) := H ⊔ SimpleGraph.fromEdgeSet {s(.inl a₀, .inr b₁)}
    have hH'_good : Good H' := by
      refine ⟨?_, ?_, ?_⟩
      · intro x y hxy
        rcases hxy with h | h
        · exact hHgood.1 x y h
        · rw [SimpleGraph.fromEdgeSet_adj] at h
          rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp
      · intro v
        have hsub : H'.neighborSet v ⊆ H.neighborSet v ∪
            (if v = .inl a₀ then {.inr b₁} else if v = .inr b₁ then {.inl a₀} else ∅) := by
          intro w hw
          rcases hw with h | h
          · exact Or.inl h
          · rw [SimpleGraph.fromEdgeSet_adj] at h
            rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr (by simp)
            · exact Or.inr (by simp)
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        by_cases hv1 : v = .inl a₀
        · subst hv1
          have h1 := Set.ncard_union_le (H.neighborSet (.inl a₀)) {.inr b₁}
          simp only [↓reduceIte, Set.ncard_singleton] at hle h1
          omega
        · by_cases hv2 : v = .inr b₁
          · subst hv2
            have h1 := Set.ncard_union_le (H.neighborSet (.inr b₁)) {.inl a₀}
            simp only [hv1, ↓reduceIte, Set.ncard_singleton] at hle h1
            omega
          · simp only [hv1, hv2, ↓reduceIte, Set.union_empty] at hle
            exact hle.trans (hHgood.2.1 v)
      · intro x y hxy p
        by_contra hle
        push Not at hle
        let q := p.toPath
        have hq_len : q.1.length ≤ s := (walk_toPath_length_le p).trans hle
        by_cases heq : s(x, y) = s(.inl a₀, .inr b₁)
        · have hsubH : H'.deleteEdges {s(x, y)} ≤ H := fun u w huw ↦ by
            rw [SimpleGraph.deleteEdges_adj] at huw
            rcases huw.1 with h | h
            · exact h
            · rw [SimpleGraph.fromEdgeSet_adj] at h
              exact absurd ((Set.mem_singleton_iff.mp h.1).trans heq.symm) huw.2
          let qH : H.Walk x y := q.1.mapLe hsubH
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have := hb₁_far_a₀ qH; rw [SimpleGraph.Walk.length_mapLe] at this; omega
          · have := hb₁_far_a₀ qH.reverse
            rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_mapLe] at this; omega
        · have hxyH : H.Adj x y := by
            rcases hxy with h | h
            · exact h
            · rw [SimpleGraph.fromEdgeSet_adj] at h
              exact absurd (Set.mem_singleton_iff.mp h.1) heq
          by_cases hmem : s(.inl a₀, .inr b₁) ∈ q.1.edges
          · have hsubH : (H'.deleteEdges {s(x, y)}).deleteEdges {s(.inl a₀, .inr b₁)} ≤ H :=
              fun u w huw ↦ by
                rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj] at huw
                rcases huw.1.1 with h | h
                · exact h
                · rw [SimpleGraph.fromEdgeSet_adj] at h
                  exact absurd (Set.mem_singleton_iff.mp h.1) huw.2
            rcases split_trail_at_edge' q.1 q.2.isTrail hmem with ⟨q₁, q₂, hlen⟩ | ⟨r₁, r₂, hlen⟩
            · let w := (q₁.mapLe hsubH).reverse.append
                ((SimpleGraph.Walk.cons hxyH .nil).append (q₂.mapLe hsubH).reverse)
              have := hb₁_far_a₀ w
              simp [w, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at this
              omega
            · let w := (r₂.mapLe hsubH).append
                ((SimpleGraph.Walk.cons hxyH.symm .nil).append (r₁.mapLe hsubH))
              have := hb₁_far_a₀ w
              simp [w, SimpleGraph.Walk.length_append] at this
              omega
          · have hq_in_H : ∀ e ∈ q.1.edges, e ∈ (H.deleteEdges {s(x, y)}).edgeSet := fun e he ↦ by
              have hm := SimpleGraph.Walk.edges_subset_edgeSet q.1 he
              rw [SimpleGraph.edgeSet_deleteEdges] at hm ⊢
              refine ⟨?_, hm.2⟩
              have hm1 := hm.1
              rw [SimpleGraph.edgeSet_sup] at hm1
              rcases hm1 with h | h
              · exact h
              · rw [SimpleGraph.edgeSet_fromEdgeSet] at h
                exact absurd (Set.mem_singleton_iff.mp h.1 ▸ he) hmem
            have := hHgood.2.2 x y hxyH (q.1.transfer _ hq_in_H)
            rw [SimpleGraph.Walk.length_transfer] at this
            omega
    have hcard_gt : H.edgeSet.ncard < H'.edgeSet.ncard := by
      refine Set.ncard_lt_ncard ⟨SimpleGraph.edgeSet_mono le_sup_left, ?_⟩ (Set.toFinite _)
      intro hsub
      have hm : s(.inl a₀, .inr b₁) ∈ H'.edgeSet :=
        Or.inr (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨rfl, by simp⟩)
      exact hnot_adj_a₀b₁ (hsub hm)
    have := hHmax H' hH'_good
    omega
  -- Case 2: deg(inr b₁) = D ≥ 1 — pick neighbor inl a₁, delete {a₁, b₁}, add {a₀, b₁}, {a₁, b₀}.
  · have hb₁_deg : (H.neighborSet (.inr b₁)).ncard = D :=
      le_antisymm (hHgood.2.1 (.inr b₁)) (Nat.le_of_not_lt hb₁_lt)
    have hb₁_ne : (H.neighborSet (.inr b₁)).Nonempty :=
      (Set.ncard_pos (Set.toFinite _)).mp (by omega)
    obtain ⟨v₁, hv₁⟩ := hb₁_ne
    have hv₁_left : ∃ a₁ : Fin M, v₁ = .inl a₁ := by
      cases v₁ with
      | inl a₁ => exact ⟨a₁, rfl⟩
      | inr b' => rcases hHgood.1 _ _ hv₁ with ⟨hl, _⟩ | ⟨_, hl⟩ <;> simp at hl
    obtain ⟨a₁, rfl⟩ := hv₁_left
    have ha₁b₁ : H.Adj (.inl a₁) (.inr b₁) := hv₁.symm
    have ha₁_far_a₀ : ∀ p : H.Walk (.inl a₀) (.inl a₁), s < p.length := fun p ↦ by
      have := hb₁_far_a₀ (p.append (SimpleGraph.Walk.cons ha₁b₁ .nil))
      simp [SimpleGraph.Walk.length_append] at this; omega
    have ha₁_far_b₀ : ∀ p : H.Walk (.inr b₀) (.inl a₁), s < p.length := fun p ↦ by
      have := hb₁_far_b₀ (p.append (SimpleGraph.Walk.cons ha₁b₁ .nil))
      simp [SimpleGraph.Walk.length_append] at this; omega
    have ha₀_ne_a₁ : a₀ ≠ a₁ := fun h ↦ by
      subst h; have := ha₁_far_a₀ .nil; simp at this
    have hb₀_ne_b₁ : b₀ ≠ b₁ := fun h ↦ by
      subst h; have := hb₁_far_b₀ .nil; simp at this
    have hnot_adj_a₁b₀ : ¬ H.Adj (.inl a₁) (.inr b₀) := fun hadj ↦ by
      have := ha₁_far_b₀ (SimpleGraph.Walk.cons hadj.symm .nil); simp at this; omega
    let eDel : Sym2 (Fin M ⊕ Fin M) := s(.inl a₁, .inr b₁)
    let e₁ : Sym2 (Fin M ⊕ Fin M) := s(.inl a₀, .inr b₁)
    let e₂ : Sym2 (Fin M ⊕ Fin M) := s(.inl a₁, .inr b₀)
    let H₀ : SimpleGraph (Fin M ⊕ Fin M) := H.deleteEdges {eDel}
    let H' : SimpleGraph (Fin M ⊕ Fin M) := H₀ ⊔ SimpleGraph.fromEdgeSet {e₁, e₂}
    have he₁_ne_e₂ : e₁ ≠ e₂ := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact ha₀_ne_a₁ (Sum.inl.inj h1)
      · simp at h1
    have hH'_good : Good H' := by
      refine ⟨?_, ?_, ?_⟩
      · intro x y hxy
        rcases hxy with h | h
        · exact hHgood.1 x y h.1
        · rw [SimpleGraph.fromEdgeSet_adj] at h
          rcases h.1 with h1 | h2
          · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · intro v
        have hdeg_le : ∀ (u w_add : Fin M ⊕ Fin M), (H.neighborSet u).ncard < D →
            H'.neighborSet u ⊆ H.neighborSet u ∪ {w_add} → (H'.neighborSet u).ncard ≤ D := by
          intro u w_add hlt hsub
          have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
          simp only [Set.ncard_singleton] at h1
          omega
        have hdeg_swap : ∀ (u w_del w_add : Fin M ⊕ Fin M), H.Adj u w_del →
            H'.neighborSet u ⊆ (H.neighborSet u \ {w_del}) ∪ {w_add} →
            (H'.neighborSet u).ncard ≤ D := by
          intro u w_del w_add hadj hsub
          have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
          have h2 : (H.neighborSet u \ {w_del}).ncard + 1 = (H.neighborSet u).ncard :=
            Set.ncard_sdiff_singleton_add_one (s := H.neighborSet u) (a := w_del) hadj
              (Set.toFinite _)
          have h3 := hHgood.2.1 u
          simp only [Set.ncard_singleton] at h1
          omega
        by_cases hv1 : v = .inl a₀
        · subst hv1
          refine hdeg_le (.inl a₀) (.inr b₁) ha₀_lt fun w hw ↦ ?_
          rcases hw with h | h
          · exact Or.inl h.1
          · rw [SimpleGraph.fromEdgeSet_adj] at h
            rcases h.1 with h1 | h2
            · rcases Sym2.eq_iff.mp h1 with ⟨_, rfl⟩ | ⟨h', _⟩
              · exact Or.inr rfl
              · simp at h'
            · rcases Sym2.eq_iff.mp h2 with ⟨h', _⟩ | ⟨h', _⟩
              · exact absurd (Sum.inl.inj h') ha₀_ne_a₁
              · simp at h'
        · by_cases hv2 : v = .inr b₀
          · subst hv2
            refine hdeg_le (.inr b₀) (.inl a₁) hb₀_lt fun w hw ↦ ?_
            rcases hw with h | h
            · exact Or.inl h.1
            · rw [SimpleGraph.fromEdgeSet_adj] at h
              rcases h.1 with h1 | h2
              · rcases Sym2.eq_iff.mp h1 with ⟨h', _⟩ | ⟨h', _⟩
                · simp at h'
                · exact absurd (Sum.inr.inj h') hb₀_ne_b₁
              · rcases Sym2.eq_iff.mp h2 with ⟨h', _⟩ | ⟨_, rfl⟩
                · simp at h'
                · exact Or.inr rfl
          · by_cases hv3 : v = .inl a₁
            · subst hv3
              refine hdeg_swap (.inl a₁) (.inr b₁) (.inr b₀) ha₁b₁ fun w hw ↦ ?_
              rcases hw with h | h
              · rw [SimpleGraph.deleteEdges_adj] at h
                refine Or.inl ⟨h.1, fun hw_eq ↦ h.2 ?_⟩
                rw [Set.mem_singleton_iff] at hw_eq
                subst hw_eq; rfl
              · rw [SimpleGraph.fromEdgeSet_adj] at h
                rcases h.1 with h1 | h2
                · rcases Sym2.eq_iff.mp h1 with ⟨h', _⟩ | ⟨h', _⟩
                  · exact absurd (Sum.inl.inj h').symm ha₀_ne_a₁
                  · simp at h'
                · rcases Sym2.eq_iff.mp h2 with ⟨_, rfl⟩ | ⟨h', _⟩
                  · exact Or.inr rfl
                  · simp at h'
            · by_cases hv4 : v = .inr b₁
              · subst hv4
                refine hdeg_swap (.inr b₁) (.inl a₁) (.inl a₀) ha₁b₁.symm fun w hw ↦ ?_
                rcases hw with h | h
                · rw [SimpleGraph.deleteEdges_adj] at h
                  refine Or.inl ⟨h.1, fun hw_eq ↦ h.2 ?_⟩
                  rw [Set.mem_singleton_iff] at hw_eq
                  subst hw_eq; exact Sym2.eq_swap
                · rw [SimpleGraph.fromEdgeSet_adj] at h
                  rcases h.1 with h1 | h2
                  · rcases Sym2.eq_iff.mp h1 with ⟨h', _⟩ | ⟨_, rfl⟩
                    · simp at h'
                    · exact Or.inr rfl
                  · rcases Sym2.eq_iff.mp h2 with ⟨h', _⟩ | ⟨h', _⟩
                    · simp at h'
                    · exact absurd (Sum.inr.inj h').symm hb₀_ne_b₁
              · have hsub : H'.neighborSet v ⊆ H.neighborSet v := fun w hw ↦ by
                  rcases hw with h | h
                  · exact h.1
                  · rw [SimpleGraph.fromEdgeSet_adj] at h
                    rcases h.1 with h1 | h2
                    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
                      · exact absurd rfl hv1
                      · exact absurd rfl hv4
                    · rcases Sym2.eq_iff.mp h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩
                      · exact absurd rfl hv3
                      · exact absurd rfl hv2
                exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hHgood.2.1 v)
      · -- Girth ≥ s + 2 in H': analyze how many of {e₁, e₂} appear in the cycle {x, y} ∪ q.
        intro x y hxy p
        by_contra hle
        push Not at hle
        let q := p.toPath
        have hq_len : q.1.length ≤ s := (walk_toPath_length_le p).trans hle
        have hno_e₁ : ∀ (r : (H'.deleteEdges {e₁}).Walk (.inl a₀) (.inr b₁)),
            r.IsTrail → ¬ r.length ≤ s := by
          intro r hr hlen
          by_cases hm2 : e₂ ∈ r.edges
          · rcases split_trail_at_edge' r hr hm2 with ⟨r₁, r₂, hrlen⟩ | ⟨r₁, r₂, hrlen⟩
            · have hsub : (H'.deleteEdges {e₁}).deleteEdges {e₂} ≤ H := fun u w huw ↦ by
                rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj] at huw
                rcases huw.1.1 with h | h
                · exact h.1
                · rw [SimpleGraph.fromEdgeSet_adj] at h
                  rcases h.1 with h1 | h2
                  · exact absurd h1 huw.1.2
                  · exact absurd h2 huw.2
              have := ha₁_far_a₀ (r₁.mapLe hsub)
              rw [SimpleGraph.Walk.length_mapLe] at this
              omega
            · have hsub : (H'.deleteEdges {e₁}).deleteEdges {e₂} ≤ H₀ := fun u w huw ↦ by
                rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj] at huw
                rcases huw.1.1 with h | h
                · exact h
                · rw [SimpleGraph.fromEdgeSet_adj] at h
                  rcases h.1 with h1 | h2
                  · exact absurd h1 huw.1.2
                  · exact absurd h2 huw.2
              have := hHgood.2.2 (.inl a₁) (.inr b₁) ha₁b₁ (r₂.mapLe hsub)
              rw [SimpleGraph.Walk.length_mapLe] at this
              omega
          · have hsub : ∀ e ∈ r.edges, e ∈ H.edgeSet := fun e he ↦ by
              have hm := SimpleGraph.Walk.edges_subset_edgeSet r he
              rw [SimpleGraph.edgeSet_deleteEdges] at hm
              have hm1 := hm.1
              rw [SimpleGraph.edgeSet_sup] at hm1
              rcases hm1 with h | h
              · rw [SimpleGraph.edgeSet_deleteEdges] at h; exact h.1
              · rw [SimpleGraph.edgeSet_fromEdgeSet] at h
                rcases h.1 with h1 | h2
                · exact absurd h1 hm.2
                · exact absurd (h2 ▸ he) hm2
            have := hb₁_far_a₀ (r.transfer H hsub)
            rw [SimpleGraph.Walk.length_transfer] at this
            omega
        have hno_e₂ : ∀ (r : (H'.deleteEdges {e₂}).Walk (.inl a₁) (.inr b₀)),
            r.IsTrail → ¬ r.length ≤ s := by
          intro r hr hlen
          by_cases hm1 : e₁ ∈ r.edges
          · rcases split_trail_at_edge' r hr hm1 with ⟨r₁, r₂, hrlen⟩ | ⟨r₁, r₂, hrlen⟩
            · have hsub : (H'.deleteEdges {e₂}).deleteEdges {e₁} ≤ H := fun u w huw ↦ by
                rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj] at huw
                rcases huw.1.1 with h | h
                · exact h.1
                · rw [SimpleGraph.fromEdgeSet_adj] at h
                  rcases h.1 with h1 | h2
                  · exact absurd h1 huw.2
                  · exact absurd h2 huw.1.2
              have := ha₁_far_a₀ (r₁.mapLe hsub).reverse
              rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_mapLe] at this
              omega
            · have hsub : (H'.deleteEdges {e₂}).deleteEdges {e₁} ≤ H₀ := fun u w huw ↦ by
                rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj] at huw
                rcases huw.1.1 with h | h
                · exact h
                · rw [SimpleGraph.fromEdgeSet_adj] at h
                  rcases h.1 with h1 | h2
                  · exact absurd h1 huw.2
                  · exact absurd h2 huw.1.2
              have := hHgood.2.2 (.inl a₁) (.inr b₁) ha₁b₁ (r₁.mapLe hsub)
              rw [SimpleGraph.Walk.length_mapLe] at this
              omega
          · have hsub : ∀ e ∈ r.edges, e ∈ H.edgeSet := fun e he ↦ by
              have hm := SimpleGraph.Walk.edges_subset_edgeSet r he
              rw [SimpleGraph.edgeSet_deleteEdges] at hm
              have hm1 := hm.1
              rw [SimpleGraph.edgeSet_sup] at hm1
              rcases hm1 with h | h
              · rw [SimpleGraph.edgeSet_deleteEdges] at h; exact h.1
              · rw [SimpleGraph.edgeSet_fromEdgeSet] at h
                rcases h.1 with h1 | h2
                · exact absurd (h1 ▸ he) hm1
                · exact absurd h2 hm.2
            have := ha₁_far_b₀ (r.transfer H hsub).reverse
            rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_transfer] at this
            omega
        by_cases hx1 : s(x, y) = e₁
        · rcases Sym2.eq_iff.mp hx1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hno_e₁ q.1 q.2.isTrail hq_len
          · have hle_g : H'.deleteEdges {s(.inr b₁, .inl a₀)} ≤ H'.deleteEdges {e₁} :=
              fun _ _ h ↦ by
                rw [SimpleGraph.deleteEdges_adj] at h ⊢
                exact ⟨h.1, by simpa [e₁, Sym2.eq_swap] using h.2⟩
            let hw := (q.1.reverse.mapLe hle_g).toPath
            exact hno_e₁ hw.1 hw.2.isTrail ((walk_toPath_length_le _).trans (by
              rw [SimpleGraph.Walk.length_mapLe, SimpleGraph.Walk.length_reverse]; exact hq_len))
        · by_cases hx2 : s(x, y) = e₂
          · rcases Sym2.eq_iff.mp hx2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hno_e₂ q.1 q.2.isTrail hq_len
            · have hle_g : H'.deleteEdges {s(.inr b₀, .inl a₁)} ≤ H'.deleteEdges {e₂} :=
                fun _ _ h ↦ by
                  rw [SimpleGraph.deleteEdges_adj] at h ⊢
                  exact ⟨h.1, by simpa [e₂, Sym2.eq_swap] using h.2⟩
              let hw := (q.1.reverse.mapLe hle_g).toPath
              exact hno_e₂ hw.1 hw.2.isTrail ((walk_toPath_length_le _).trans (by
                rw [SimpleGraph.Walk.length_mapLe, SimpleGraph.Walk.length_reverse]; exact hq_len))
          · have hxyH₀ : H₀.Adj x y := by
              rcases hxy with h | h
              · exact h
              · rw [SimpleGraph.fromEdgeSet_adj] at h
                rcases h.1 with h1 | h2
                · exact absurd h1 hx1
                · exact absurd h2 hx2
            by_cases hm1 : e₁ ∈ q.1.edges
            · rcases split_trail_at_edge' q.1 q.2.isTrail hm1 with ⟨q₁, q₂, hlen⟩ | ⟨q₁, q₂, hlen⟩
              · have hsub1 : (H'.deleteEdges {s(x, y)}).deleteEdges {e₁} ≤ H'.deleteEdges {e₁} :=
                  fun _ _ h ↦ by
                    rw [SimpleGraph.deleteEdges_adj] at h ⊢
                    exact ⟨SimpleGraph.deleteEdges_le _ h.1, h.2⟩
                have hxy_e₁ : (H'.deleteEdges {e₁}).Adj x y := by
                  rw [SimpleGraph.deleteEdges_adj]; exact ⟨Or.inl hxyH₀, hx1⟩
                let w := ((q₁.mapLe hsub1).reverse.append
                  ((SimpleGraph.Walk.cons hxy_e₁ .nil).append (q₂.mapLe hsub1).reverse)).toPath
                have hw_len : w.1.length ≤ s := (walk_toPath_length_le _).trans (by
                  simp [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega)
                exact hno_e₁ w.1 w.2.isTrail hw_len
              · have hsub1 : (H'.deleteEdges {s(x, y)}).deleteEdges {e₁} ≤ H'.deleteEdges {e₁} :=
                  fun _ _ h ↦ by
                    rw [SimpleGraph.deleteEdges_adj] at h ⊢
                    exact ⟨SimpleGraph.deleteEdges_le _ h.1, h.2⟩
                have hxy_e₁ : (H'.deleteEdges {e₁}).Adj y x := by
                  rw [SimpleGraph.deleteEdges_adj]
                  exact ⟨Or.inl hxyH₀.symm, by simpa [Sym2.eq_swap] using hx1⟩
                let w := ((q₂.mapLe hsub1).append
                  ((SimpleGraph.Walk.cons hxy_e₁ .nil).append (q₁.mapLe hsub1))).toPath
                have hw_len : w.1.length ≤ s := (walk_toPath_length_le _).trans (by
                  simp [SimpleGraph.Walk.length_append]; omega)
                exact hno_e₁ w.1 w.2.isTrail hw_len
            · by_cases hm2 : e₂ ∈ q.1.edges
              · rcases split_trail_at_edge' q.1 q.2.isTrail hm2 with ⟨q₁, q₂, hlen⟩ | ⟨q₁, q₂, hlen⟩
                · have hsub2 : (H'.deleteEdges {s(x, y)}).deleteEdges {e₂} ≤ H'.deleteEdges {e₂} :=
                    fun _ _ h ↦ by
                      rw [SimpleGraph.deleteEdges_adj] at h ⊢
                      exact ⟨SimpleGraph.deleteEdges_le _ h.1, h.2⟩
                  have hxy_e₂ : (H'.deleteEdges {e₂}).Adj x y := by
                    rw [SimpleGraph.deleteEdges_adj]; exact ⟨Or.inl hxyH₀, hx2⟩
                  let w := ((q₁.mapLe hsub2).reverse.append
                    ((SimpleGraph.Walk.cons hxy_e₂ .nil).append (q₂.mapLe hsub2).reverse)).toPath
                  have hw_len : w.1.length ≤ s := (walk_toPath_length_le _).trans (by
                    simp [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega)
                  exact hno_e₂ w.1 w.2.isTrail hw_len
                · have hsub2 : (H'.deleteEdges {s(x, y)}).deleteEdges {e₂} ≤ H'.deleteEdges {e₂} :=
                    fun _ _ h ↦ by
                      rw [SimpleGraph.deleteEdges_adj] at h ⊢
                      exact ⟨SimpleGraph.deleteEdges_le _ h.1, h.2⟩
                  have hxy_e₂ : (H'.deleteEdges {e₂}).Adj y x := by
                    rw [SimpleGraph.deleteEdges_adj]
                    exact ⟨Or.inl hxyH₀.symm, by simpa [Sym2.eq_swap] using hx2⟩
                  let w := ((q₂.mapLe hsub2).append
                    ((SimpleGraph.Walk.cons hxy_e₂ .nil).append (q₁.mapLe hsub2))).toPath
                  have hw_len : w.1.length ≤ s := (walk_toPath_length_le _).trans (by
                    simp [SimpleGraph.Walk.length_append]; omega)
                  exact hno_e₂ w.1 w.2.isTrail hw_len
              · have hin : ∀ e ∈ q.1.edges, e ∈ (H.deleteEdges {s(x, y)}).edgeSet := fun e he ↦ by
                  have hm := SimpleGraph.Walk.edges_subset_edgeSet q.1 he
                  rw [SimpleGraph.edgeSet_deleteEdges] at hm ⊢
                  refine ⟨?_, hm.2⟩
                  have hm1 := hm.1
                  rw [SimpleGraph.edgeSet_sup] at hm1
                  rcases hm1 with h | h
                  · rw [SimpleGraph.edgeSet_deleteEdges] at h; exact h.1
                  · rw [SimpleGraph.edgeSet_fromEdgeSet] at h
                    rcases h.1 with h1 | h2
                    · exact absurd (h1 ▸ he) hm1
                    · exact absurd (h2 ▸ he) hm2
                have := hHgood.2.2 x y hxyH₀.1 (q.1.transfer _ hin)
                rw [SimpleGraph.Walk.length_transfer] at this
                omega
    -- Show |E(H')| = |E(H)| + 1 > mMax!
    have hH'_edges : H'.edgeFinset = insert e₁ (insert e₂ (H.edgeFinset.erase eDel)) := by
      ext e
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, Finset.mem_erase]
      induction e using Sym2.ind with
      | _ u w =>
        change H'.Adj u w ↔ s(u, w) = e₁ ∨ s(u, w) = e₂ ∨ s(u, w) ≠ eDel ∧ H.Adj u w
        simp only [H', H₀, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
          SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Set.mem_insert_iff]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1 | h2, _⟩)
          · exact Or.inr (Or.inr ⟨h2, h1⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
        · rintro (h1 | h2 | ⟨h2, h1⟩)
          · exact Or.inr ⟨Or.inl h1, by
              rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
          · exact Or.inr ⟨Or.inr h2, by
              rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
          · exact Or.inl ⟨h1, h2⟩
    have heDel_mem : eDel ∈ H.edgeFinset := H.mem_edgeFinset.mpr ha₁b₁
    have he₁_not : e₁ ∉ H.edgeFinset := fun h ↦ hnot_adj_a₀b₁ (H.mem_edgeFinset.mp h)
    have he₂_not : e₂ ∉ H.edgeFinset := fun h ↦ hnot_adj_a₁b₀ (H.mem_edgeFinset.mp h)
    have hcard_eq : H'.edgeSet.ncard = H.edgeSet.ncard + 1 := by
      rw [← H'.coe_edgeFinset, Set.ncard_coe_finset, ← H.coe_edgeFinset, Set.ncard_coe_finset,
        hH'_edges,
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_erase, not_or]
          exact ⟨he₁_ne_e₂, fun h ↦ he₁_not h.2⟩),
        Finset.card_insert_of_notMem (fun h ↦ he₂_not (Finset.mem_erase.mp h).2),
        Finset.card_erase_of_mem heDel_mem]
      have hpos : 1 ≤ H.edgeFinset.card := Finset.card_pos.mpr ⟨eDel, heDel_mem⟩
      omega
    have := hHmax H' hH'_good
    omega

/-! ### Hall's Marriage Decomposition of `D`-Regular Bipartite Graphs -/

/-- Every `D`-regular bipartite graph on `Fin M ⊕ Fin M` decomposes into `D` edge-disjoint
`1`-regular bipartite graphs (perfect matchings), proved via Hall's Marriage Theorem. -/
private theorem bipartite_regular_decomp_matchings {M : ℕ} :
    ∀ {D : ℕ} (H : SimpleGraph (Fin M ⊕ Fin M)),
      IsSumBipartite H → (∀ v, (H.neighborSet v).ncard = D) →
      ∃ F : Fin D → SimpleGraph (Fin M ⊕ Fin M),
        (∀ j, IsSumBipartite (F j)) ∧
        (∀ j, F j ≤ H) ∧
        (⨆ j, F j = H) ∧
        Pairwise (fun j₁ j₂ ↦ Disjoint (F j₁).edgeSet (F j₂).edgeSet) ∧
        (∀ j v, ((F j).neighborSet v).ncard = 1) := by
  classical
  intro D
  induction D with
  | zero =>
    intro H _ hdeg
    refine ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, ?_, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
    refine le_antisymm (iSup_le fun j ↦ j.elim0) fun u v huv ↦ ?_
    have hpos : 0 < (H.neighborSet u).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, huv⟩
    rw [hdeg u] at hpos
    omega
  | succ D ih =>
    intro H hbip hdeg
    let t : Fin M → Finset (Fin M) := fun a ↦ Finset.univ.filter fun b ↦ H.Adj (.inl a) (.inr b)
    have ht_card : ∀ a : Fin M, (t a).card = D + 1 := fun a ↦ by
      have h1 : (t a).card = (H.neighborFinset (.inl a)).card := by
        refine Finset.card_bij (fun b _ ↦ Sum.inr b)
          (fun b hb ↦ (H.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hb).2)
          (fun _ _ _ _ h ↦ Sum.inr.inj h) (fun w hw ↦ ?_)
        have hadj : H.Adj (.inl a) w := (H.mem_neighborFinset _ _).mp hw
        cases w with
        | inl _ => rcases hbip _ _ hadj with ⟨_, hr⟩ | ⟨hr, _⟩ <;> simp at hr
        | inr b => exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
      rw [h1, SimpleGraph.card_neighborFinset_eq_degree, ← ncard_neighborSet_eq_degree]
      exact hdeg (.inl a)
    have hhall : ∀ S : Finset (Fin M), S.card ≤ (S.biUnion t).card := by
      intro S
      let E_S := (S ×ˢ S.biUnion t).filter fun p ↦ H.Adj (.inl p.1) (.inr p.2)
      have hE_eq : E_S.card = S.card * (D + 1) := by
        rw [Finset.card_filter, Finset.sum_product]
        calc ∑ a ∈ S, ∑ b ∈ S.biUnion t, (if H.Adj (.inl a) (.inr b) then 1 else 0)
            = ∑ a ∈ S, (t a).card := by
              refine Finset.sum_congr rfl fun a ha ↦ ?_
              rw [← Finset.card_filter]
              congr 1; ext b
              simp only [Finset.mem_filter, Finset.mem_biUnion, t, Finset.mem_univ, true_and]
              exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨a, ha, h⟩, h⟩⟩
          _ = ∑ _a ∈ S, (D + 1) := Finset.sum_congr rfl fun a _ ↦ ht_card a
          _ = S.card * (D + 1) := by simp
      have hE_le : E_S.card ≤ (S.biUnion t).card * (D + 1) := by
        rw [Finset.card_filter, Finset.sum_product_right]
        calc ∑ b ∈ S.biUnion t, ∑ a ∈ S, (if H.Adj (.inl a) (.inr b) then 1 else 0)
            ≤ ∑ b ∈ S.biUnion t, (H.neighborFinset (.inr b)).card := by
              refine Finset.sum_le_sum fun b _ ↦ ?_
              rw [← Finset.card_filter]
              let inlF : Fin M → Fin M ⊕ Fin M := Sum.inl
              have hinj : ((S.filter fun a ↦ H.Adj (.inl a) (.inr b)).image inlF).card =
                  (S.filter fun a ↦ H.Adj (.inl a) (.inr b)).card :=
                Finset.card_image_of_injective _ Sum.inl_injective
              rw [← hinj]
              refine Finset.card_le_card fun w hw ↦ ?_
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
              exact (H.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp ha).2.symm
          _ = ∑ _b ∈ S.biUnion t, (D + 1) := Finset.sum_congr rfl fun b _ ↦ by
              rw [SimpleGraph.card_neighborFinset_eq_degree, ← ncard_neighborSet_eq_degree]
              exact hdeg (.inr b)
          _ = (S.biUnion t).card * (D + 1) := by simp
      have hpos : 0 < D + 1 := Nat.succ_pos D
      exact Nat.le_of_mul_le_mul_right (hE_eq ▸ hE_le) hpos
    obtain ⟨f, hf_inj, hf_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
    have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
    have hf_adj : ∀ a : Fin M, H.Adj (.inl a) (.inr (f a)) := fun a ↦
      (Finset.mem_filter.mp (hf_mem a)).2
    let M₀ : SimpleGraph (Fin M ⊕ Fin M) :=
      { Adj := fun x y ↦
          (∃ a, x = .inl a ∧ y = .inr (f a)) ∨ (∃ a, x = .inr (f a) ∧ y = .inl a)
        symm := ⟨fun _ _ h ↦ by
          rcases h with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ <;> [right; left] <;> exact ⟨a, rfl, rfl⟩⟩
        loopless := ⟨fun x h ↦ by
          rcases h with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩ <;> simp_all⟩ }
    have hM₀_bip : IsSumBipartite M₀ := fun x y h ↦ by
      rcases h with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ <;> simp
    have hM₀_le : M₀ ≤ H := fun x y h ↦ by
      rcases h with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
      · exact hf_adj a
      · exact (hf_adj a).symm
    have hM₀_deg : ∀ v, (M₀.neighborSet v).ncard = 1 := fun v ↦ by
      cases v with
      | inl a =>
        have hset : M₀.neighborSet (.inl a) = {.inr (f a)} := by
          ext w
          simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff, M₀]
          constructor
          · rintro (⟨a', h1, rfl⟩ | ⟨_, h1, _⟩)
            · rw [Sum.inl.inj h1]
            · simp at h1
          · rintro rfl; exact Or.inl ⟨a, rfl, rfl⟩
        rw [hset, Set.ncard_singleton]
      | inr b =>
        obtain ⟨a, rfl⟩ := hf_surj b
        have hset : M₀.neighborSet (.inr (f a)) = {.inl a} := by
          ext w
          simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff, M₀]
          constructor
          · rintro (⟨_, h1, _⟩ | ⟨a', h1, rfl⟩)
            · simp at h1
            · rw [hf_inj (Sum.inr.inj h1)]
          · rintro rfl; exact Or.inr ⟨a, rfl, rfl⟩
        rw [hset, Set.ncard_singleton]
    let H₁ : SimpleGraph (Fin M ⊕ Fin M) := H.deleteEdges M₀.edgeSet
    have hH₁_bip : IsSumBipartite H₁ := fun x y h ↦ hbip x y h.1
    have hH₁_deg : ∀ v, (H₁.neighborSet v).ncard = D := fun v ↦ by
      have hdisj : Disjoint (H₁.neighborSet v) (M₀.neighborSet v) :=
        Set.disjoint_left.mpr fun w hw1 hw2 ↦ by
          rw [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj] at hw1
          exact hw1.2 hw2
      have hunion : H₁.neighborSet v ∪ M₀.neighborSet v = H.neighborSet v := by
        ext w
        simp only [Set.mem_union, SimpleGraph.mem_neighborSet, H₁, SimpleGraph.deleteEdges_adj]
        constructor
        · rintro (⟨h, _⟩ | h)
          · exact h
          · exact hM₀_le h
        · intro h
          by_cases hm : M₀.Adj v w
          · exact Or.inr hm
          · exact Or.inl ⟨h, hm⟩
      have hcard := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
      rw [hunion, hdeg v, hM₀_deg v] at hcard
      omega
    obtain ⟨F₁, hF₁_bip, hF₁_le, hF₁_sup, hF₁_disj, hF₁_deg⟩ := ih H₁ hH₁_bip hH₁_deg
    let F : Fin (D + 1) → SimpleGraph (Fin M ⊕ Fin M) := Fin.cons M₀ F₁
    refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; refine Fin.cases hM₀_bip hF₁_bip j
    · intro j; refine Fin.cases hM₀_le (fun i ↦ (hF₁_le i).trans (SimpleGraph.deleteEdges_le _)) j
    · refine le_antisymm (iSup_le fun j ↦ Fin.cases hM₀_le
        (fun i ↦ (hF₁_le i).trans (SimpleGraph.deleteEdges_le _)) j) fun u v huv ↦ ?_
      rw [SimpleGraph.iSup_adj]
      by_cases hm : M₀.Adj u v
      · exact ⟨0, hm⟩
      · have huv1 : H₁.Adj u v := by rw [SimpleGraph.deleteEdges_adj]; exact ⟨huv, hm⟩
        rw [← hF₁_sup, SimpleGraph.iSup_adj] at huv1
        obtain ⟨i, hi⟩ := huv1
        exact ⟨i.succ, hi⟩
    · intro j₁ j₂
      refine Fin.cases ?_ ?_ j₁ <;> refine Fin.cases ?_ ?_ j₂
      · intro hne; exact absurd rfl hne
      · intro i _
        rw [Set.disjoint_left]
        intro e he0 hei
        have hm1 : e ∈ H₁.edgeSet := SimpleGraph.edgeSet_mono (hF₁_le i) hei
        rw [SimpleGraph.edgeSet_deleteEdges] at hm1
        exact hm1.2 he0
      · intro i _
        rw [Set.disjoint_left]
        intro e hei he0
        have hm1 : e ∈ H₁.edgeSet := SimpleGraph.edgeSet_mono (hF₁_le i) hei
        rw [SimpleGraph.edgeSet_deleteEdges] at hm1
        exact hm1.2 he0
      · intro i₁ i₂ hne
        exact hF₁_disj (fun h ↦ hne (congrArg Fin.succ h))
    · intro j v; refine Fin.cases (hM₀_deg v) (fun i ↦ hF₁_deg i v) j

/-- Grouping `k * d` edge-disjoint perfect matchings into `k` pairwise edge-disjoint `d`-regular
bipartite graphs on `Fin M ⊕ Fin M` (`M = 4 * (k * d + 1)^(s + 1)`) of joint girth at least
`s + 2`. -/
theorem exists_k_disjoint_d_regular_high_girth {k d s : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) (hs : 2 ≤ s) :
    let M : ℕ := 4 * (k * d + 1) ^ (s + 1)
    ∃ H : Fin k → SimpleGraph (Fin M ⊕ Fin M),
      (∀ i, IsSumBipartite (H i)) ∧
      (∀ i v, ((H i).neighborSet v).ncard = d) ∧
      Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) ∧
      (∀ x y, (⨆ i, H i).Adj x y →
        ∀ p : ((⨆ i, H i).deleteEdges {s(x, y)}).Walk x y, s < p.length) := by
  classical
  intro M
  have hD : 1 ≤ k * d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨Htot, hbip, hdeg, hgirth⟩ := exists_regular_bipartite_high_girth (D := k * d) hD hs
  obtain ⟨F, hF_bip, hF_le, hF_sup, hF_disj, hF_deg⟩ :=
    bipartite_regular_decomp_matchings Htot hbip hdeg
  let H : Fin k → SimpleGraph (Fin M ⊕ Fin M) := fun i ↦
    ⨆ r : Fin d, F ⟨i.1 * d + r.1, by nlinarith [i.2, r.2]⟩
  have hH_sup : (⨆ i, H i) = Htot := by
    rw [← hF_sup]
    refine le_antisymm (iSup_le fun i ↦ iSup_le fun r ↦ le_iSup F _)
      (iSup_le fun j ↦ ?_)
    have hj_lt : j.1 < d * k := mul_comm k d ▸ j.2
    have hdiv : j.1 / d < k := Nat.div_lt_of_lt_mul hj_lt
    have hmod : j.1 % d < d := Nat.mod_lt j.1 (by omega)
    refine le_iSup_of_le ⟨j.1 / d, hdiv⟩ (le_iSup_of_le ⟨j.1 % d, hmod⟩ ?_)
    have heq : (⟨j.1 / d * d + j.1 % d, by nlinarith⟩ : Fin (k * d)) = j := by
      apply Fin.ext
      dsimp
      rw [mul_comm]
      exact Nat.div_add_mod j.1 d
    rw [heq]
  have hH_bip : ∀ i, IsSumBipartite (H i) := fun i x y hxy ↦ by
    rw [SimpleGraph.iSup_adj] at hxy
    obtain ⟨r, hr⟩ := hxy
    exact hF_bip _ x y hr
  have hH_disj : Pairwise (fun i j ↦ Disjoint (H i).edgeSet (H j).edgeSet) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro e hei hej
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.iSup_adj] at hei hej
      obtain ⟨r₁, hr₁⟩ := hei
      obtain ⟨r₂, hr₂⟩ := hej
      have hne : (⟨i.1 * d + r₁.1, by nlinarith [i.2, r₁.2]⟩ : Fin (k * d)) ≠
          ⟨j.1 * d + r₂.1, by nlinarith [j.2, r₂.2]⟩ := by
        intro h
        have hv : i.1 * d + r₁.1 = j.1 * d + r₂.1 := congrArg Fin.val h
        have hq : i.1 = j.1 := by
          have h1 : (i.1 * d + r₁.1) / d = (j.1 * d + r₂.1) / d := congrArg (· / d) hv
          have h2 : (i.1 * d + r₁.1) / d = i.1 + r₁.1 / d := by
            rw [mul_comm, Nat.mul_add_div (by omega : 0 < d)]
          have h3 : (j.1 * d + r₂.1) / d = j.1 + r₂.1 / d := by
            rw [mul_comm, Nat.mul_add_div (by omega : 0 < d)]
          rw [h2, h3, Nat.div_eq_of_lt r₁.2, Nat.div_eq_of_lt r₂.2] at h1
          omega
        exact hij (Fin.ext hq)
      exact Set.disjoint_left.mp (hF_disj hne)
        (show s(x, y) ∈ (F _).edgeSet from hr₁) (show s(x, y) ∈ (F _).edgeSet from hr₂)
  have hH_deg : ∀ i v, ((H i).neighborSet v).ncard = d := fun i v ↦ by
    have hunion : (H i).neighborSet v =
        ⋃ r ∈ (Finset.univ : Finset (Fin d)),
          (F ⟨i.1 * d + r.1, by nlinarith [i.2, r.2]⟩).neighborSet v := by
      ext w
      simp [H, SimpleGraph.mem_neighborSet]
    have hcoe : (⋃ r ∈ (Finset.univ : Finset (Fin d)),
          (F ⟨i.1 * d + r.1, by nlinarith [i.2, r.2]⟩).neighborSet v) =
        (((Finset.univ : Finset (Fin d)).biUnion fun r ↦
          ((F ⟨i.1 * d + r.1, by nlinarith [i.2, r.2]⟩).neighborSet v).toFinset) : Set _) := by
      ext w; simp
    rw [hunion, hcoe, Set.ncard_coe_finset, Finset.card_biUnion]
    · calc ∑ r : Fin d,
              (((F ⟨i.1 * d + r.1, by nlinarith [i.2, r.2]⟩).neighborSet v).toFinset).card
          = ∑ r : Fin d, ((F ⟨i.1 * d + r.1, by nlinarith [i.2, r.2]⟩).neighborSet v).ncard :=
            Finset.sum_congr rfl fun r _ ↦ (Set.ncard_eq_toFinset_card' _).symm
        _ = ∑ _r : Fin d, 1 := Finset.sum_congr rfl fun r _ ↦ hF_deg _ v
        _ = d := by simp
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have h1 : (F ⟨i.1 * d + r₁.1, by nlinarith [i.2, r₁.2]⟩).Adj v w :=
        Set.mem_toFinset.mp hw1
      have h2 : (F ⟨i.1 * d + r₂.1, by nlinarith [i.2, r₂.2]⟩).Adj v w :=
        Set.mem_toFinset.mp hw2
      have hidx : (⟨i.1 * d + r₁.1, by nlinarith [i.2, r₁.2]⟩ : Fin (k * d)) ≠
          ⟨i.1 * d + r₂.1, by nlinarith [i.2, r₂.2]⟩ := fun h ↦ by
        have hv : i.1 * d + r₁.1 = i.1 * d + r₂.1 := congrArg Fin.val h
        exact hne (Fin.ext (by omega))
      exact Set.disjoint_left.mp (hF_disj hidx)
        (show s(v, w) ∈ (F _).edgeSet from h1) (show s(v, w) ∈ (F _).edgeSet from h2)
  refine ⟨H, hH_bip, hH_deg, hH_disj, ?_⟩
  rw [hH_sup]
  exact hgirth

/-- Exact degree `r` of the modular bipartite relation `(a + b) % B < r` on `Fin B`. -/
lemma card_filter_mod_add_lt {B r : ℕ} (hB : 0 < B) (hr : r ≤ B) (a : Fin B) :
    (Finset.univ.filter fun b : Fin B ↦ (a.1 + b.1) % B < r).card = r := by
  let shift : Fin B ≃ Fin B :=
    { toFun := fun b ↦ ⟨(a.1 + b.1) % B, Nat.mod_lt _ hB⟩
      invFun := fun c ↦ ⟨(B + c.1 - a.1) % B, Nat.mod_lt _ hB⟩
      left_inv := fun b ↦ by
        apply Fin.ext; dsimp
        have hmod : (B + (a.1 + b.1) % B - a.1) % B = b.1 % B := by
          have ha := a.2; have hb := b.2
          by_cases hab : a.1 + b.1 < B
          · rw [Nat.mod_eq_of_lt hab]
            have : B + (a.1 + b.1) - a.1 = B + b.1 := by omega
            rw [this, Nat.add_mod_left]
          · have hlt : a.1 + b.1 - B < B := by omega
            have heq : (a.1 + b.1) % B = a.1 + b.1 - B := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt]
            rw [heq]
            have : B + (a.1 + b.1 - B) - a.1 = b.1 := by omega
            rw [this]
        rw [hmod, Nat.mod_eq_of_lt b.2]
      right_inv := fun c ↦ by
        apply Fin.ext; dsimp
        have ha := a.2; have hc := c.2
        have hmod : (a.1 + (B + c.1 - a.1) % B) % B = c.1 % B := by
          by_cases hca : c.1 < a.1
          · have hlt : B + c.1 - a.1 < B := by omega
            rw [Nat.mod_eq_of_lt hlt]
            have : a.1 + (B + c.1 - a.1) = B + c.1 := by omega
            rw [this, Nat.add_mod_left]
          · have hlt : c.1 - a.1 < B := by omega
            have heq : (B + c.1 - a.1) % B = c.1 - a.1 := by
              have : B + c.1 - a.1 = B + (c.1 - a.1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
            rw [heq]
            have : a.1 + (c.1 - a.1) = c.1 := by omega
            rw [this]
        rw [hmod, Nat.mod_eq_of_lt c.2] }
  have hbij : (Finset.univ.filter fun b : Fin B ↦ (a.1 + b.1) % B < r).card =
      (Finset.univ.filter fun c : Fin B ↦ c.1 < r).card := by
    refine Finset.card_bij (fun b _ ↦ shift b)
      (fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩)
      (fun _ _ _ _ h ↦ shift.injective h)
      (fun c hc ↦ ⟨shift.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hv : (a.1 + (shift.symm c).1) % B = c.1 := congrArg Fin.val (shift.apply_symm_apply c)
        rw [hv]
        exact (Finset.mem_filter.mp hc).2⟩, shift.apply_symm_apply c⟩)
  rw [hbij]
  exact (Finset.card_bij (fun c _ ↦ c.1)
    (fun c hc ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)).trans
    (Finset.card_range r)

end Papers.arxiv_2304_08892
