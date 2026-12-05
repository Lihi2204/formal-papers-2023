module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad B. Ebrahimi, Alireza Tofighi
   Mohammadi, Fatemeh Kermani, "Differentially Private All-Pairs Shortest Distances for Low
   Tree-Width Graphs", arXiv:2306.05916, https://arxiv.org/abs/2306.05916. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Order.Real

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weighted Hop-Bounded Shortest Distances and Sensitivity

This module builds hop-bounded shortest-walk distances `hopDist` and `hopDistReal` on top of
`SimpleGraph.walkLength` and `SimpleGraph.vertexDist` from
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic`:

* `hopDist`: `WithTop ℝ`-valued minimum walk weight over at most `k`-hop walks, defined directly by
  the Bellman–Ford dynamic programming recurrence (working uniformly for arbitrary, possibly
  negative, Laplace-perturbed edge weights).
* Exact walk attainment (`hopDist_le_walkLength`, `exists_walk_of_hopDist_eq_coe`,
  `hopDist_ne_top_iff`), hop monotonicity, triangle inequality, symmetry, and bridge to
  `SimpleGraph.vertexDist`.
* `abs_vertexDist_sub_le`: `ℓ₁`-sensitivity `≤ 1` of each shortest-path distance under unit `ℓ₁`
  edge-weight perturbations.
* `abs_hopDistReal_sub_le`: stability `≤ k * M` of `k`-hop shortest distances under coordinatewise
  `ℓ∞` noise bounded by `M`.
* `continuous_hopDistReal` and `measurable_hopDistReal`: continuity and measurability of the `k`-hop
  APSD map for differential-privacy post-processing.
-/

public section

namespace Papers.arxiv_2306_05916

open SimpleGraph
open scoped BigOperators

section WalkLengthHelpers

variable {V : Type*}

private lemma walkLength_concat {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v z : V}
    (p : G.Walk u v) (h : G.Adj v z) :
    SimpleGraph.walkLength w (p.concat h) = SimpleGraph.walkLength w p + w s(v, z) := by
  rw [Walk.concat_eq_append, SimpleGraph.walkLength_append, SimpleGraph.walkLength_toWalk]

private lemma walkLength_mapLe {H G : SimpleGraph V} (hHG : H ≤ G) (w : Sym2 V → ℝ)
    {u v : V} (p : H.Walk u v) :
    SimpleGraph.walkLength w (p.mapLe hHG) = SimpleGraph.walkLength w p := by
  induction p with
  | nil => simp [Walk.mapLe, SimpleGraph.walkLength_nil]
  | cons _ _ ih => simp [Walk.mapLe, SimpleGraph.walkLength_cons, ih]

private lemma walkLength_eq_sum_edges {G : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V}
    (p : G.Walk u v) :
    SimpleGraph.walkLength w p = (p.edges.map w).sum := by
  induction p with
  | nil => simp [SimpleGraph.walkLength_nil]
  | cons _ _ ih => simp [SimpleGraph.walkLength_cons, ih]

private lemma abs_walkLength_sub_le {G : SimpleGraph V} {w₁ w₂ : Sym2 V → ℝ} {M : ℝ}
    (hM : ∀ ⦃a b : V⦄, G.Adj a b → |w₁ s(a, b) - w₂ s(a, b)| ≤ M)
    {u v : V} (p : G.Walk u v) :
    |SimpleGraph.walkLength w₁ p - SimpleGraph.walkLength w₂ p| ≤ (p.length : ℝ) * M := by
  induction p with
  | nil => simp [SimpleGraph.walkLength_nil]
  | @cons a b c hadj q ih =>
    simp only [SimpleGraph.walkLength_cons, Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 : w₁ s(a, b) + SimpleGraph.walkLength w₁ q -
        (w₂ s(a, b) + SimpleGraph.walkLength w₂ q) =
        (w₁ s(a, b) - w₂ s(a, b)) +
        (SimpleGraph.walkLength w₁ q - SimpleGraph.walkLength w₂ q) := by
      ring
    rw [h1]
    calc |(w₁ s(a, b) - w₂ s(a, b)) +
            (SimpleGraph.walkLength w₁ q - SimpleGraph.walkLength w₂ q)|
        ≤ |w₁ s(a, b) - w₂ s(a, b)| +
            |SimpleGraph.walkLength w₁ q - SimpleGraph.walkLength w₂ q| := abs_add_le _ _
      _ ≤ M + (q.length : ℝ) * M := add_le_add (hM hadj) ih
      _ = ((q.length : ℝ) + 1) * M := by ring

/-- If every edge `(a, b)` of `G'` connects vertices reachable in `G` and has weight at least
`G.vertexDist w a b`, then every walk in `G'` has weight at least `G.vertexDist w u v`. -/
theorem vertexDist_le_walkLength_of_edge_ge {G G' : SimpleGraph V} {w w' : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (hreach : ∀ ⦃a b : V⦄, G'.Adj a b → G.Reachable a b)
    (hge : ∀ ⦃a b : V⦄, G'.Adj a b → G.vertexDist w a b ≤ w' s(a, b))
    {u v : V} (p : G'.Walk u v) :
    G.Reachable u v ∧ G.vertexDist w u v ≤ SimpleGraph.walkLength w' p := by
  induction p with
  | nil =>
    exact ⟨Reachable.refl _, by rw [SimpleGraph.walkLength_nil, SimpleGraph.vertexDist_self hw]⟩
  | @cons a b c hadj q ih =>
    refine ⟨(hreach hadj).trans ih.1, ?_⟩
    rw [SimpleGraph.walkLength_cons]
    calc G.vertexDist w a c
        ≤ G.vertexDist w a b + G.vertexDist w b c :=
          SimpleGraph.vertexDist_triangle hw (hreach hadj) ih.1
      _ ≤ w' s(a, b) + SimpleGraph.walkLength w' q := add_le_add (hge hadj) ih.2

/-- Subgraph antitonicity of `SimpleGraph.vertexDist`. -/
theorem vertexDist_le_of_le [Finite V] {H G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hHG : H ≤ G) (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {u v : V} (hr : H.Reachable u v) :
    G.vertexDist w u v ≤ H.vertexDist w u v := by
  have hwH : ∀ ⦃a b : V⦄, H.Adj a b → 0 ≤ w s(a, b) := fun _ _ h => hw (hHG h)
  obtain ⟨p, _, hp⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hwH hr
  rw [← hp, ← walkLength_mapLe hHG w p]
  exact SimpleGraph.vertexDist_le hw (p.mapLe hHG)

private lemma walkLength_sub_le_l1 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (w₁ w₂ : Sym2 V → ℝ) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    SimpleGraph.walkLength w₁ p - SimpleGraph.walkLength w₂ p ≤
      ∑ e ∈ G.edgeFinset, |w₁ e - w₂ e| := by
  classical
  rw [walkLength_eq_sum_edges, walkLength_eq_sum_edges]
  have hnodup : p.edges.Nodup := hp.isTrail.edges_nodup
  have hsub : p.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    exact mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
  have hsum1 : (p.edges.map w₁).sum = ∑ e ∈ p.edges.toFinset, w₁ e :=
    (List.sum_toFinset w₁ hnodup).symm
  have hsum2 : (p.edges.map w₂).sum = ∑ e ∈ p.edges.toFinset, w₂ e :=
    (List.sum_toFinset w₂ hnodup).symm
  rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
  calc ∑ e ∈ p.edges.toFinset, (w₁ e - w₂ e)
      ≤ ∑ e ∈ p.edges.toFinset, |w₁ e - w₂ e| :=
        Finset.sum_le_sum fun e _ => le_abs_self _
    _ ≤ ∑ e ∈ G.edgeFinset, |w₁ e - w₂ e| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)

/-- **Sensitivity of shortest-path distance** (used in Lemma 3): changing edge weights on `G`
changes each pairwise shortest distance by at most the `ℓ₁` edge-weight change on `G.edgeFinset`. -/
theorem abs_vertexDist_sub_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w₁ w₂ : Sym2 V → ℝ}
    (hw₁ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w₁ s(a, b))
    (hw₂ : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w₂ s(a, b))
    {u v : V} (hr : G.Reachable u v) :
    |G.vertexDist w₁ u v - G.vertexDist w₂ u v| ≤ ∑ e ∈ G.edgeFinset, |w₁ e - w₂ e| := by
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨p, hp, hpw⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw₂ hr
    have h1 := SimpleGraph.vertexDist_le hw₁ p
    have h2 := walkLength_sub_le_l1 w₁ w₂ hp
    linarith
  · obtain ⟨p, hp, hpw⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist hw₁ hr
    have h1 := SimpleGraph.vertexDist_le hw₂ p
    have h2 := walkLength_sub_le_l1 w₂ w₁ hp
    have hsymm : ∑ e ∈ G.edgeFinset, |w₂ e - w₁ e| = ∑ e ∈ G.edgeFinset, |w₁ e - w₂ e| :=
      Finset.sum_congr rfl fun e _ => abs_sub_comm _ _
    linarith

end WalkLengthHelpers

section HopDistDefs

/-- Classical edge finset of a finite graph `G` without requiring an explicit `DecidableRel`. -/
noncomputable def graphEdgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V) : Finset (Sym2 V) :=
  by classical exact G.edgeFinset

@[simp] lemma mem_graphEdgeFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ graphEdgeFinset G ↔ e ∈ G.edgeSet := by
  classical
  simp [graphEdgeFinset]

lemma graphEdgeFinset_eq_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    graphEdgeFinset G = G.edgeFinset := by
  ext e
  simp [mem_graphEdgeFinset]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `k`-hop shortest walk distance in `(G, w)` taking values in `WithTop ℝ`, defined by the
dynamic-programming recurrence from Section 5.1 (Theorem 2) of `arXiv:2306.05916`.
Valid for arbitrary real edge weights (including negative noisy weights). -/
noncomputable def hopDist (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    ℕ → V → V → WithTop ℝ
  | 0, u, v => if u = v then ((0 : ℝ) : WithTop ℝ) else ⊤
  | k + 1, u, v => by
      classical
      exact min (hopDist G w k u v)
        (Finset.univ.inf fun z : V =>
          if G.Adj z v then hopDist G w k u z + (w s(z, v) : WithTop ℝ) else ⊤)

/-- Real-valued `k`-hop distance (returning `0` when no walk of at most `k` hops exists). -/
noncomputable def hopDistReal (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (k : ℕ) (u v : V) : ℝ :=
  (hopDist G w k u v).untopD 0

/-- Extend an edge-weight vector indexed by `graphEdgeFinset G` to `Sym2 V → ℝ` by `0` off `G`. -/
noncomputable def extendEdgeWeight (G : SimpleGraph V) (w : graphEdgeFinset G → ℝ)
    (e : Sym2 V) : ℝ :=
  if h : e ∈ graphEdgeFinset G then w ⟨e, h⟩ else 0

lemma extendEdgeWeight_of_adj {G : SimpleGraph V} (w : graphEdgeFinset G → ℝ)
    {u v : V} (hadj : G.Adj u v) :
    extendEdgeWeight G w s(u, v) = w ⟨s(u, v), mem_graphEdgeFinset.mpr hadj⟩ := by
  simp [extendEdgeWeight, mem_graphEdgeFinset.mpr (show s(u, v) ∈ G.edgeSet from hadj)]

lemma hopDist_zero (G : SimpleGraph V) (w : Sym2 V → ℝ) (u v : V) :
    hopDist G w 0 u v = if u = v then ((0 : ℝ) : WithTop ℝ) else ⊤ := by
  rw [hopDist]

lemma hopDist_succ (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (k : ℕ) (u v : V) :
    hopDist G w (k + 1) u v =
      min (hopDist G w k u v)
        (Finset.univ.inf fun z : V =>
          if G.Adj z v then hopDist G w k u z + (w s(z, v) : WithTop ℝ) else ⊤) := by
  rw [hopDist]
  congr 1
  refine Finset.inf_congr rfl fun z _ => ?_
  by_cases h : G.Adj z v <;> simp [h]

lemma hopDist_succ_le (G : SimpleGraph V) (w : Sym2 V → ℝ) (k : ℕ) (u v : V) :
    hopDist G w (k + 1) u v ≤ hopDist G w k u v := by
  classical
  rw [hopDist_succ]
  exact min_le_left _ _

theorem hopDist_mono_hops (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (u v : V) :
    hopDist G w k₂ u v ≤ hopDist G w k₁ u v := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact (hopDist_succ_le G w _ u v).trans ih

lemma hopDist_succ_le_add_adj (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (k : ℕ) {u z v : V} (hadj : G.Adj z v) :
    hopDist G w (k + 1) u v ≤ hopDist G w k u z + (w s(z, v) : WithTop ℝ) := by
  classical
  rw [hopDist_succ]
  refine (min_le_right _ _).trans ?_
  calc Finset.univ.inf (fun x : V =>
          if G.Adj x v then hopDist G w k u x + (w s(x, v) : WithTop ℝ) else ⊤)
      ≤ if G.Adj z v then hopDist G w k u z + (w s(z, v) : WithTop ℝ) else ⊤ :=
        Finset.inf_le (Finset.mem_univ z)
    _ = hopDist G w k u z + (w s(z, v) : WithTop ℝ) := by simp [hadj]

lemma hopDist_self_le_zero (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (k : ℕ) (u : V) : hopDist G w k u u ≤ ((0 : ℝ) : WithTop ℝ) := by
  calc hopDist G w k u u
      ≤ hopDist G w 0 u u := hopDist_mono_hops G w (Nat.zero_le k) u u
    _ = ((0 : ℝ) : WithTop ℝ) := by simp [hopDist_zero]

/-- Every walk of length at most `k` upper-bounds `hopDist G w k u v`. -/
theorem hopDist_le_walkLength (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {k : ℕ} {u v : V} (p : G.Walk u v) (hp : p.length ≤ k) :
    hopDist G w k u v ≤ (SimpleGraph.walkLength w p : WithTop ℝ) := by
  induction k generalizing v with
  | zero =>
    have hlen : p.length = 0 := Nat.eq_zero_of_le_zero hp
    cases p with
    | nil => simp [hopDist_zero, SimpleGraph.walkLength_nil]
    | cons _ _ => simp at hlen
  | succ k ih =>
    by_cases hle : p.length ≤ k
    · exact (hopDist_succ_le G w k u v).trans (ih p hle)
    · have hpos : 0 < p.length := by omega
      cases p using Walk.concatRec with
      | Hnil => simp at hpos
      | Hconcat q hadj =>
        have hq : q.length ≤ k := by simp at hp; omega
        calc hopDist G w (k + 1) u v
            ≤ hopDist G w k u _ + (w s(_, v) : WithTop ℝ) :=
              hopDist_succ_le_add_adj G w k hadj
          _ ≤ (SimpleGraph.walkLength w q : WithTop ℝ) + (w s(_, v) : WithTop ℝ) := by
              gcongr
              exact ih q hq
          _ = (SimpleGraph.walkLength w (q.concat hadj) : WithTop ℝ) := by
              rw [walkLength_concat, WithTop.coe_add]

/-- Every finite value `hopDist G w k u v = d` is attained by a walk of length at most `k`. -/
theorem exists_walk_of_hopDist_eq_coe (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {k : ℕ} {u v : V} {d : ℝ} (hd : hopDist G w k u v = (d : WithTop ℝ)) :
    ∃ p : G.Walk u v, p.length ≤ k ∧ SimpleGraph.walkLength w p = d := by
  classical
  induction k generalizing v d with
  | zero =>
    rw [hopDist_zero] at hd
    split_ifs at hd with huv
    · subst huv
      have hd0 : d = 0 := WithTop.coe_injective hd.symm
      exact ⟨Walk.nil, le_rfl, by simp [SimpleGraph.walkLength_nil, hd0]⟩
    · exact (WithTop.top_ne_coe hd).elim
  | succ k ih =>
    rw [hopDist_succ] at hd
    rcases min_cases (hopDist G w k u v)
        (Finset.univ.inf fun z : V =>
          if G.Adj z v then hopDist G w k u z + (w s(z, v) : WithTop ℝ) else ⊤) with
      ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin] at hd
      obtain ⟨p, hplen, hpw⟩ := ih hd
      exact ⟨p, Nat.le_succ_of_le hplen, hpw⟩
    · rw [hmin] at hd
      have hne : (Finset.univ : Finset V).Nonempty := ⟨v, Finset.mem_univ v⟩
      obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_inf Finset.univ hne
        (fun z : V => if G.Adj z v then hopDist G w k u z + (w s(z, v) : WithTop ℝ) else ⊤)
      rw [hz] at hd
      split_ifs at hd with hadj
      · cases hprev : hopDist G w k u z with
        | top => rw [hprev, WithTop.top_add] at hd; exact (WithTop.top_ne_coe hd).elim
        | coe d' =>
          rw [hprev, ← WithTop.coe_add] at hd
          have hdeq : d' + w s(z, v) = d := WithTop.coe_injective hd
          obtain ⟨q, hqlen, hqw⟩ := ih hprev
          refine ⟨q.concat hadj, by simp; omega, ?_⟩
          rw [walkLength_concat, hqw, hdeq]
      · exact (WithTop.top_ne_coe hd).elim

theorem hopDist_ne_top_iff (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (k : ℕ) (u v : V) :
    hopDist G w k u v ≠ ⊤ ↔ ∃ p : G.Walk u v, p.length ≤ k := by
  constructor
  · intro hne
    obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hne
    obtain ⟨p, hlen, _⟩ := exists_walk_of_hopDist_eq_coe G w hd.symm
    exact ⟨p, hlen⟩
  · rintro ⟨p, hlen⟩ htop
    have hle := hopDist_le_walkLength G w p hlen
    rw [htop] at hle
    exact WithTop.coe_ne_top (top_le_iff.mp hle)

theorem hopDist_eq_coe_hopDistReal (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {k : ℕ} {u v : V} (h : ∃ p : G.Walk u v, p.length ≤ k) :
    hopDist G w k u v = (hopDistReal G w k u v : WithTop ℝ) := by
  have hne : hopDist G w k u v ≠ ⊤ := (hopDist_ne_top_iff G w k u v).mpr h
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hne
  simp [hopDistReal, ← hd]

theorem hopDist_triangle (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (k₁ k₂ : ℕ) (u v z : V) :
    hopDist G w (k₁ + k₂) u z ≤ hopDist G w k₁ u v + hopDist G w k₂ v z := by
  cases h1 : hopDist G w k₁ u v with
  | top => simp
  | coe d₁ =>
    cases h2 : hopDist G w k₂ v z with
    | top => simp
    | coe d₂ =>
      obtain ⟨p₁, hp₁, hw₁⟩ := exists_walk_of_hopDist_eq_coe G w h1
      obtain ⟨p₂, hp₂, hw₂⟩ := exists_walk_of_hopDist_eq_coe G w h2
      have hlen : (p₁.append p₂).length ≤ k₁ + k₂ := by
        rw [Walk.length_append]; omega
      calc hopDist G w (k₁ + k₂) u z
          ≤ (SimpleGraph.walkLength w (p₁.append p₂) : WithTop ℝ) :=
            hopDist_le_walkLength G w (p₁.append p₂) hlen
        _ = ((d₁ + d₂ : ℝ) : WithTop ℝ) := by
            rw [SimpleGraph.walkLength_append, hw₁, hw₂]
        _ = (d₁ : WithTop ℝ) + (d₂ : WithTop ℝ) := WithTop.coe_add d₁ d₂

theorem hopDist_comm (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (k : ℕ) (u v : V) : hopDist G w k u v = hopDist G w k v u := by
  suffices h : ∀ a b, hopDist G w k a b ≤ hopDist G w k b a from le_antisymm (h u v) (h v u)
  intro a b
  cases hba : hopDist G w k b a with
  | top => exact le_top
  | coe d =>
    obtain ⟨p, hlen, hw⟩ := exists_walk_of_hopDist_eq_coe G w hba
    calc hopDist G w k a b
        ≤ (SimpleGraph.walkLength w p.reverse : WithTop ℝ) :=
          hopDist_le_walkLength G w p.reverse (by simpa using hlen)
      _ = (d : WithTop ℝ) := by rw [SimpleGraph.walkLength_reverse, hw]

theorem hopDist_mono_graph_weight {H G : SimpleGraph V}
    {w₁ w₂ : Sym2 V → ℝ} (hHG : H ≤ G) (hw : ∀ ⦃a b : V⦄, H.Adj a b → w₁ s(a, b) ≤ w₂ s(a, b))
    (k : ℕ) (u v : V) :
    hopDist G w₁ k u v ≤ hopDist H w₂ k u v := by
  cases hH : hopDist H w₂ k u v with
  | top => exact le_top
  | coe d =>
    obtain ⟨p, hlen, hp⟩ := exists_walk_of_hopDist_eq_coe H w₂ hH
    have hmap_len : (p.mapLe hHG).length ≤ k := by simpa using hlen
    have hmap_w : SimpleGraph.walkLength w₁ (p.mapLe hHG) ≤ SimpleGraph.walkLength w₂ p := by
      clear hH hlen hp hmap_len
      induction p with
      | nil => simp [Walk.mapLe, SimpleGraph.walkLength_nil]
      | cons hadj q ih =>
        simp only [Walk.mapLe, Walk.map_cons, SimpleGraph.walkLength_cons]
        exact add_le_add (hw hadj) ih
    calc hopDist G w₁ k u v
        ≤ (SimpleGraph.walkLength w₁ (p.mapLe hHG) : WithTop ℝ) :=
          hopDist_le_walkLength G w₁ (p.mapLe hHG) hmap_len
      _ ≤ (SimpleGraph.walkLength w₂ p : WithTop ℝ) := WithTop.coe_le_coe.mpr hmap_w
      _ = (d : WithTop ℝ) := by rw [hp]

/-- For non-negative weights, `G.vertexDist w u v` lower-bounds every `k`-hop distance. -/
theorem coe_vertexDist_le_hopDist (G : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b)) (k : ℕ) (u v : V) :
    (G.vertexDist w u v : WithTop ℝ) ≤ hopDist G w k u v := by
  cases hk : hopDist G w k u v with
  | top => exact le_top
  | coe d =>
    obtain ⟨p, _, hp⟩ := exists_walk_of_hopDist_eq_coe G w hk
    exact WithTop.coe_le_coe.mpr (hp ▸ SimpleGraph.vertexDist_le hw p)

/-- Lower bound half of Lemmas 4 & 5: if every edge of `G'` has weight at least the shortest
distance in `G`, then `G.vertexDist w u v ≤ hopDist G' w' k u v` for all `k`. -/
theorem coe_vertexDist_le_hopDist_of_edge_ge {G G' : SimpleGraph V}
    {w w' : Sym2 V → ℝ} (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    (hreach : ∀ ⦃a b : V⦄, G'.Adj a b → G.Reachable a b)
    (hge : ∀ ⦃a b : V⦄, G'.Adj a b → G.vertexDist w a b ≤ w' s(a, b))
    (k : ℕ) (u v : V) :
    (G.vertexDist w u v : WithTop ℝ) ≤ hopDist G' w' k u v := by
  cases hk : hopDist G' w' k u v with
  | top => exact le_top
  | coe d =>
    obtain ⟨p, _, hp⟩ := exists_walk_of_hopDist_eq_coe G' w' hk
    exact WithTop.coe_le_coe.mpr (hp ▸ (vertexDist_le_walkLength_of_edge_ge hw hreach hge p).2)

/-- **Stage-3 perturbation stability**: if every edge weight changes by at most `M ≥ 0` (even when
the perturbed weights become negative), every reachable `k`-hop shortest distance changes by at
most `k * M`. -/
theorem abs_hopDistReal_sub_le (G : SimpleGraph V)
    {w₁ w₂ : Sym2 V → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ ⦃a b : V⦄, G.Adj a b → |w₁ s(a, b) - w₂ s(a, b)| ≤ M)
    {k : ℕ} {u v : V} (hwalk : ∃ p : G.Walk u v, p.length ≤ k) :
    |hopDistReal G w₁ k u v - hopDistReal G w₂ k u v| ≤ (k : ℝ) * M := by
  have heq₁ := hopDist_eq_coe_hopDistReal G w₁ hwalk
  have heq₂ := hopDist_eq_coe_hopDistReal G w₂ hwalk
  obtain ⟨p₁, hp₁len, hp₁w⟩ := exists_walk_of_hopDist_eq_coe G w₁ heq₁
  obtain ⟨p₂, hp₂len, hp₂w⟩ := exists_walk_of_hopDist_eq_coe G w₂ heq₂
  have h12 : hopDistReal G w₁ k u v ≤ hopDistReal G w₂ k u v + (k : ℝ) * M := by
    have hle : hopDist G w₁ k u v ≤ (SimpleGraph.walkLength w₁ p₂ : WithTop ℝ) :=
      hopDist_le_walkLength G w₁ p₂ hp₂len
    rw [heq₁, WithTop.coe_le_coe] at hle
    have habs := abs_walkLength_sub_le hM p₂
    have hdiff := (abs_sub_le_iff.mp habs).1
    have hlen : (p₂.length : ℝ) * M ≤ (k : ℝ) * M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp₂len) hM0
    linarith
  have h21 : hopDistReal G w₂ k u v ≤ hopDistReal G w₁ k u v + (k : ℝ) * M := by
    have hle : hopDist G w₂ k u v ≤ (SimpleGraph.walkLength w₂ p₁ : WithTop ℝ) :=
      hopDist_le_walkLength G w₂ p₁ hp₁len
    rw [heq₂, WithTop.coe_le_coe] at hle
    have hM' : ∀ ⦃a b : V⦄, G.Adj a b → |w₂ s(a, b) - w₁ s(a, b)| ≤ M :=
      fun _ _ hadj => by rw [abs_sub_comm]; exact hM hadj
    have habs := abs_walkLength_sub_le hM' p₁
    have hdiff := (abs_sub_le_iff.mp habs).1
    have hlen : (p₁.length : ℝ) * M ≤ (k : ℝ) * M :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hp₁len) hM0
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Continuity of each coordinate `(u, v)` of `hopDistReal` as a function of edge weights
`w : graphEdgeFinset G → ℝ`. -/
theorem continuous_hopDistReal_apply (G : SimpleGraph V) (k : ℕ) (u v : V) :
    Continuous (fun w : graphEdgeFinset G → ℝ => hopDistReal G (extendEdgeWeight G w) k u v) := by
  by_cases hwalk : ∃ p : G.Walk u v, p.length ≤ k
  · rw [Metric.continuous_iff]
    intro w₀ ε hε
    by_cases hk : k = 0
    · refine ⟨1, zero_lt_one, fun w _ => ?_⟩
      simp [hk, hopDistReal, hopDist_zero, hε]
    · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      refine ⟨ε / (2 * (k : ℝ)), by positivity, fun w hw => ?_⟩
      rw [Real.dist_eq]
      have hM : ∀ ⦃a b : V⦄, G.Adj a b →
          |extendEdgeWeight G w s(a, b) - extendEdgeWeight G w₀ s(a, b)| ≤ ε / (2 * (k : ℝ)) := by
        intro a b hadj
        rw [extendEdgeWeight_of_adj w hadj, extendEdgeWeight_of_adj w₀ hadj]
        have hmem : s(a, b) ∈ graphEdgeFinset G :=
          mem_graphEdgeFinset.mpr (show s(a, b) ∈ G.edgeSet from hadj)
        have hcoord : dist (w ⟨s(a, b), hmem⟩) (w₀ ⟨s(a, b), hmem⟩) ≤ dist w w₀ :=
          dist_le_pi_dist w w₀ ⟨s(a, b), hmem⟩
        rw [Real.dist_eq] at hcoord
        exact hcoord.trans hw.le
      have hbound := abs_hopDistReal_sub_le G (by positivity) hM hwalk
      have hlt : (k : ℝ) * (ε / (2 * (k : ℝ))) < ε := by
        have : (k : ℝ) * (ε / (2 * (k : ℝ))) = ε / 2 := by field_simp [hkpos.ne']
        linarith
      exact hbound.trans_lt hlt
  · have hconst : (fun w : graphEdgeFinset G → ℝ => hopDistReal G (extendEdgeWeight G w) k u v) =
        fun _ => (0 : ℝ) := by
      funext w
      have htop : hopDist G (extendEdgeWeight G w) k u v = ⊤ :=
        not_not.mp fun hne => hwalk ((hopDist_ne_top_iff G _ k u v).mp hne)
      simp [hopDistReal, htop]
    rw [hconst]
    exact continuous_const

/-- Continuity of the full `k`-hop APSD matrix map `(graphEdgeFinset G → ℝ) → (V × V → ℝ)`. -/
theorem continuous_hopDistReal (G : SimpleGraph V) (k : ℕ) :
    Continuous (fun w : graphEdgeFinset G → ℝ =>
      fun p : V × V => hopDistReal G (extendEdgeWeight G w) k p.1 p.2) :=
  continuous_pi fun p => continuous_hopDistReal_apply G k p.1 p.2

/-- Measurability of the full `k`-hop APSD matrix map `(graphEdgeFinset G → ℝ) → (V × V → ℝ)`. -/
theorem measurable_hopDistReal (G : SimpleGraph V) (k : ℕ) :
    Measurable (fun w : graphEdgeFinset G → ℝ =>
      fun p : V × V => hopDistReal G (extendEdgeWeight G w) k p.1 p.2) :=
  (continuous_hopDistReal G k).measurable

end HopDistDefs

end Papers.arxiv_2306_05916
