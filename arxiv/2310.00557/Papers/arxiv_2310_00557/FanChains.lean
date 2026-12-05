module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Guilherme Zeus Dantas e Moura,
   Runtian Zhou, "Outerplanar Tur\'an number of a cycle", arXiv:2310.00557,
   https://arxiv.org/abs/2310.00557v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Noncrossing
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.FinCases
import Papers.arxiv_2310_00557.Defs

/-!
# Fan Triangulations, End-to-End Fan Chains, and Outer-Edge Closing

This module builds the reusable finite-chain outerplanar graph primitives used to construct the
extremal `C_k`-free outerplanar graphs for Ervin Győri, Guilherme Zeus Dantas e Moura, and
Runtian Zhou, *"Outerplanar Tur\'an number of a cycle"* (`arXiv:2310.00557v1`), under standard
Lean axioms:

1. **Order-embedding pushforwards and `graphCast`**: preservation of `HasNoncrossingEdges`,
   edge counts, `cycleGraph`-freeness, and walk pullbacks under embeddings and `Fin` casts.
2. **Fan triangulations**: `fanGraph m` on `Fin m` with `2 * m - 3` edges, non-crossing
   outerplanarity, and `C_k`-freeness for `m ≤ k - 1`.
3. **Cycle splitting, fan chains, and outer-edge closing**: `split_cycle_at`, `IsNoJump`,
   end-to-end vertex-cut gluing (`fanChainAux`), and `addOuterEdge` closing a chain into a
   `(k + 1)`-gon-type outerplanar graph while preserving `C_k`-freeness.

## Main declarations

- `Papers.arxiv_2310_00557.graphCast`, `Papers.arxiv_2310_00557.fanGraph`
- `Papers.arxiv_2310_00557.split_cycle_at`, `Papers.arxiv_2310_00557.IsNoJump`
- `Papers.arxiv_2310_00557.fanChainAux`, `Papers.arxiv_2310_00557.fanChainAux_props`
- `Papers.arxiv_2310_00557.addOuterEdge`

## Source correspondence

- `outerplanarck.tex`, lines 356–442 (Section 4).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_00557

open Function Set SimpleGraph

/-! ### 1. Order-embedding graph pushforwards and `graphCast` -/

/-- Pushing a graph on `Fin m` forward along an order embedding `Fin m ↪o Fin n` preserves
`HasNoncrossingEdges`. -/
theorem map_hasNoncrossingEdges {m n : ℕ} (f : Fin m ↪o Fin n) {G : SimpleGraph (Fin m)}
    (h : G.HasNoncrossingEdges) : (G.map f.toEmbedding).HasNoncrossingEdges := by
  rw [hasNoncrossingEdges_iff]
  rintro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd⟩
  rw [map_adj] at hac hbd
  rcases hac with ⟨a', c', hac', rfl, rfl⟩
  rcases hbd with ⟨b', d', hbd', rfl, rfl⟩
  exact h.not_adj_of_lt (f.lt_iff_lt.mp hab) (f.lt_iff_lt.mp hbc) (f.lt_iff_lt.mp hcd) hac' hbd'

private lemma ncard_edgeSet_map {V W : Type*} (f : V ↪ W) (G : SimpleGraph V) :
    (G.map f).edgeSet.ncard = G.edgeSet.ncard := by
  rw [edgeSet_map, Set.ncard_image_of_injective _ f.sym2Map.injective]

/-- Mapping a graph along an injection preserves `cycleGraph k`-freeness (`3 ≤ k`). -/
theorem cycleGraph_free_map {V W : Type*} {k : ℕ} (hk : 3 ≤ k) (f : V ↪ W)
    {G : SimpleGraph V} (hF : (cycleGraph k).Free G) : (cycleGraph k).Free (G.map f) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
  rintro ⟨g⟩
  have hmem : ∀ i : Fin (d + 3), ∃ u : V, f u = g i := fun i ↦ by
    have hadj : (cycleGraph (d + 3)).Adj i (i + 1) :=
      cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left i 1))
    obtain ⟨u, _, _, hu, _⟩ := (map_adj f G _ _).mp (g.toHom.map_adj hadj)
    exact ⟨u, hu⟩
  choose w hw using hmem
  refine hF ⟨⟨⟨w, fun {a b} hab ↦ ?_⟩, fun a b heq ↦ g.injective ?_⟩⟩
  · exact (map_adj_apply (G := G) (f := f)).mp (by rw [hw, hw]; exact g.toHom.map_adj hab)
  · exact (hw a).symm.trans ((congrArg f heq).trans (hw b))

/-- Pulling back a walk in `G.map f` along `f` preserves walk length and lifts the edge list. -/
theorem walk_pullback_map {V W : Type*} {G : SimpleGraph V} (f : V ↪ W) :
    ∀ {x y : W} (p : (G.map f).Walk x y) {u v : V}, f u = x → f v = y →
      ∃ q : G.Walk u v, q.length = p.length ∧ q.edges.map f.sym2Map = p.edges
  | _, _, .nil, _, _, hu, hv => by
      obtain rfl := f.injective (hu.trans hv.symm)
      exact ⟨.nil, rfl, rfl⟩
  | _, _, .cons hadj r, _, _, hu, hv => by
      obtain ⟨a, b, hab, ha, hb⟩ := (map_adj f G _ _).mp hadj
      obtain rfl := f.injective (hu.trans ha.symm)
      obtain ⟨q, hlen, hedges⟩ := walk_pullback_map f r hb hv
      exact ⟨.cons hab q, congrArg (· + 1) hlen, by simp [hu, hb, hedges]⟩

/-- Transport a simple graph on `Fin a` across an equality `a = b` via `Fin.castOrderIso`. -/
def graphCast {a b : ℕ} (hab : a = b) (G : SimpleGraph (Fin a)) : SimpleGraph (Fin b) :=
  G.map (Fin.castOrderIso hab).toOrderEmbedding.toEmbedding

/-- Unapplied unfolding of `graphCast`. -/
theorem graphCast_def {a b : ℕ} (hab : a = b) (G : SimpleGraph (Fin a)) :
    graphCast hab G = G.map (Fin.castOrderIso hab).toOrderEmbedding.toEmbedding := by rfl

/-- `graphCast` preserves `HasNoncrossingEdges`. -/
theorem graphCast_hasNoncrossingEdges {a b : ℕ} (hab : a = b) {G : SimpleGraph (Fin a)}
    (h : G.HasNoncrossingEdges) : (graphCast hab G).HasNoncrossingEdges :=
  map_hasNoncrossingEdges (Fin.castOrderIso hab).toOrderEmbedding h

/-- `graphCast` preserves edge-set cardinality. -/
theorem graphCast_ncard_edgeSet {a b : ℕ} (hab : a = b) (G : SimpleGraph (Fin a)) :
    (graphCast hab G).edgeSet.ncard = G.edgeSet.ncard :=
  ncard_edgeSet_map _ G

/-- `graphCast` preserves `cycleGraph k`-freeness (`3 ≤ k`). -/
theorem graphCast_cycleGraph_free {a b k : ℕ} (hk : 3 ≤ k) (hab : a = b)
    {G : SimpleGraph (Fin a)} (h : (cycleGraph k).Free G) :
    (cycleGraph k).Free (graphCast hab G) :=
  cycleGraph_free_map hk _ h

/-- Adjacency pushforward along `graphCast`. -/
theorem graphCast_adj_mk {a b : ℕ} (hab : a = b) {G : SimpleGraph (Fin a)}
    {i j : ℕ} (hi : i < a) (hj : j < a) (h : G.Adj ⟨i, hi⟩ ⟨j, hj⟩) :
    (graphCast hab G).Adj ⟨i, hab ▸ hi⟩ ⟨j, hab ▸ hj⟩ :=
  (map_adj_apply (G := G) (f := (Fin.castOrderIso hab).toOrderEmbedding.toEmbedding)).mpr h

/-- Pulling back a walk in `graphCast hab G` preserves length and lifts the edge list. -/
theorem graphCast_walk_pullback {a b : ℕ} (hab : a = b) {G : SimpleGraph (Fin a)}
    {u₀ v₀ : Fin a} {u₁ v₁ : Fin b} (hu : u₀.val = u₁.val) (hv : v₀.val = v₁.val)
    (w : (graphCast hab G).Walk u₁ v₁) :
    ∃ w' : G.Walk u₀ v₀, w'.length = w.length ∧
      w'.edges.map (Fin.castOrderIso hab).toOrderEmbedding.toEmbedding.sym2Map = w.edges :=
  walk_pullback_map _ w (Fin.ext hu) (Fin.ext hv)

/-! ### 2. Edge-maximal outerplanar fan triangulations -/

/-- Edge-maximal outerplanar **fan triangulation** on `Fin m`: vertices `0, 1, ..., m - 1` form a
consecutive path and vertex `0` is adjacent to every vertex `2, ..., m - 1`. -/
def fanGraph (m : ℕ) : SimpleGraph (Fin m) where
  Adj u v :=
    (u.val + 1 = v.val ∨ v.val + 1 = u.val) ∨
      (u.val = 0 ∧ 2 ≤ v.val) ∨ (v.val = 0 ∧ 2 ≤ u.val)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Unapplied adjacency characterization of `fanGraph`. -/
theorem fanGraph_def (m : ℕ) :
    (fanGraph m).Adj = fun u v ↦
      (u.val + 1 = v.val ∨ v.val + 1 = u.val) ∨
        (u.val = 0 ∧ 2 ≤ v.val) ∨ (v.val = 0 ∧ 2 ≤ u.val) := by rfl

/-- Pointwise adjacency characterization for `fanGraph`. -/
@[simp, grind =]
theorem fanGraph_adj {m : ℕ} {u v : Fin m} :
    (fanGraph m).Adj u v ↔
      (u.val + 1 = v.val ∨ v.val + 1 = u.val) ∨
        (u.val = 0 ∧ 2 ≤ v.val) ∨ (v.val = 0 ∧ 2 ≤ u.val) := by rfl

/-- `fanGraph m` has non-crossing edges along the standard ordering of `Fin m`. -/
theorem hasNoncrossingEdges_fanGraph (m : ℕ) : (fanGraph m).HasNoncrossingEdges := by
  rw [hasNoncrossingEdges_iff]
  rintro ⟨a, b, c, d, hab, hbc, hcd, _, hbd⟩
  rw [fanGraph_adj] at hbd
  change a.val < b.val at hab; change b.val < c.val at hbc; change c.val < d.val at hcd; omega

/-- `fanGraph m` is combinatorially outerplanar. -/
theorem isOuterplanar_fanGraph (m : ℕ) : (fanGraph m).IsOuterplanar :=
  (hasNoncrossingEdges_fanGraph m).isOuterplanar

/-- Vertices `0` and `1` are adjacent in `fanGraph m` whenever `2 ≤ m`. -/
theorem fanGraph_adj_zero_one {m : ℕ} (hm : 2 ≤ m) :
    (fanGraph m).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  rw [fanGraph_adj]; left; left; rfl

/-- For `2 ≤ m`, `fanGraph m` has `2 * m - 3` edges. -/
theorem ncard_edgeSet_fanGraph {m : ℕ} (hm : 2 ≤ m) :
    (fanGraph m).edgeSet.ncard = 2 * m - 3 := by
  let f₁ : Fin (m - 1) → Sym2 (Fin m) := fun i ↦ s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩)
  let f₂ : Fin (m - 2) → Sym2 (Fin m) := fun j ↦ s(⟨0, by omega⟩, ⟨j.val + 2, by omega⟩)
  have hf₁ : Injective f₁ := fun i i' h ↦ by
    simp only [f₁, Sym2.eq_iff, Fin.ext_iff] at h; omega
  have hf₂ : Injective f₂ := fun j j' h ↦ by
    simp only [f₂, Sym2.eq_iff, Fin.ext_iff] at h; omega
  have heq : (fanGraph m).edgeSet = range f₁ ∪ range f₂ := by
    ext e; induction e using Sym2.ind with | _ u v =>
    change (fanGraph m).Adj u v ↔ s(u, v) ∈ range f₁ ∨ s(u, v) ∈ range f₂
    simp only [fanGraph_adj, mem_range, f₁, f₂, Sym2.eq_iff, Fin.ext_iff]
    refine ⟨?_, ?_⟩
    · rintro ((h | h) | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨⟨u.val, by omega⟩, Or.inl ⟨rfl, h⟩⟩
      · exact Or.inl ⟨⟨v.val, by omega⟩, Or.inr ⟨rfl, h⟩⟩
      · exact Or.inr ⟨⟨v.val - 2, by omega⟩, Or.inl ⟨h1.symm, by dsimp; omega⟩⟩
      · exact Or.inr ⟨⟨u.val - 2, by omega⟩, Or.inr ⟨h1.symm, by dsimp; omega⟩⟩
    · rintro (⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩) <;> omega
  have hdisj : Disjoint (range f₁) (range f₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    simp only [f₁, f₂, Sym2.eq_iff, Fin.ext_iff] at hj; omega
  rw [heq, Set.ncard_union_eq hdisj, ← image_univ, ← image_univ,
    Set.ncard_image_of_injective _ hf₁, Set.ncard_image_of_injective _ hf₂,
    Set.ncard_univ, Set.ncard_univ, Nat.card_fin, Nat.card_fin]
  omega

/-- When `m ≤ k - 1` (`3 ≤ k`), `fanGraph m` is `C_k`-free. -/
theorem cycleGraph_free_fanGraph {m k : ℕ} (hk : 3 ≤ k) (hm : m ≤ k - 1) :
    (cycleGraph k).Free (fanGraph m) := by
  rw [cycleGraph_free_iff_forall_isCycle hk]
  intro v c hc hlen
  have hcard : c.support.tail.toFinset.card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support,
    Fintype.card_fin] at hcard
  omega

/-! ### 3. Walk support splitting and cycle rotation helpers -/

/-- The terminal vertex of a walk with distinct endpoints belongs to `q.support.tail`. -/
theorem end_mem_tail_of_ne {V : Type*} {G : SimpleGraph V} {x y : V}
    (hne : x ≠ y) (q : G.Walk x y) : y ∈ q.support.tail := by
  cases q with
  | nil => exact absurd rfl hne
  | cons _ r => exact r.end_mem_support

/-- Any vertex `z ≠ x` in `q.support` belongs to `q.support.tail`. -/
theorem mem_tail_of_ne_head {V : Type*} {G : SimpleGraph V} {x y z : V}
    {q : G.Walk x y} (hne : z ≠ x) (hz : z ∈ q.support) : z ∈ q.support.tail := by
  cases q with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; exact absurd hz hne
  | cons _ _ =>
      simp only [Walk.support_cons, List.mem_cons] at hz
      exact hz.elim (fun h ↦ absurd h hne) id

/-- Rotating a non-nil closed walk `c` to `u ∈ c.support` preserves support membership. -/
theorem mem_support_rotate_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v u x : V}
    {c : G.Walk v v} (hc : c ≠ .nil) (hu : u ∈ c.support) :
    x ∈ (c.rotate u hu).support ↔ x ∈ c.support := by
  have htail : ∀ {w : V} (d : G.Walk w w), d ≠ .nil → (x ∈ d.support ↔ x ∈ d.support.tail) := by
    intro w d hd
    cases d with
    | nil => exact absurd rfl hd
    | cons _ p =>
        simp only [Walk.support_cons, List.tail_cons, List.mem_cons]
        exact ⟨fun h ↦ h.elim (fun hx ↦ hx ▸ p.end_mem_support) id, Or.inr⟩
  have hrot_ne : c.rotate u hu ≠ .nil := by
    intro h; have := congrArg Walk.length h; rw [Walk.length_rotate] at this
    cases c with | nil => exact hc rfl | cons _ _ => simp at this
  rw [htail _ hrot_ne, htail _ hc]
  exact (c.support_rotate u hu).perm.mem_iff

/-- Splitting a cycle `c` based at `x` at a distinct vertex `y ∈ c.support` yields two
internally disjoint nodup paths `takeUntil y hy` and `dropUntil y hy` partitioning `c`. -/
theorem split_cycle_at {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    {c : G.Walk x x} (hc : c.IsCycle) (hne : x ≠ y) (hy : y ∈ c.support) :
    let q₁ := c.takeUntil y hy
    let q₂ := c.dropUntil y hy
    q₁.append q₂ = c ∧
      q₁.support.Nodup ∧
      q₂.reverse.support.Nodup ∧
      (∀ z, z ∈ q₁.support.tail → z ∉ q₂.support.tail) ∧
      (∀ z ∈ c.support, z ∈ q₁.support ∨ z ∈ q₂.reverse.support) := by
  let q₁ := c.takeUntil y hy
  let q₂ := c.dropUntil y hy
  have hq_eq : q₁.append q₂ = c := Walk.take_spec c hy
  have htail_eq : c.support.tail = q₁.support.tail ++ q₂.support.tail := by
    rw [← hq_eq, Walk.support_append]
    cases hp1 : q₁.support with
    | nil => exact absurd hp1 (Walk.support_ne_nil q₁)
    | cons _ _ => rfl
  have hnd := hc.support_nodup
  rw [htail_eq, List.nodup_append] at hnd
  have hx_in_q₂ : x ∈ q₂.support.tail := end_mem_tail_of_ne hne.symm q₂
  have hy_in_q₁ : y ∈ q₁.support.tail := end_mem_tail_of_ne hne q₁
  have hq₁_nd : q₁.support.Nodup := by
    cases h1 : q₁.support with
    | nil => exact absurd h1 (Walk.support_ne_nil q₁)
    | cons a as =>
        have ha : a = x := by simpa [h1] using Walk.head_support q₁
        have has : as = q₁.support.tail := by simp [h1]
        rw [List.nodup_cons, ha, has]
        exact ⟨fun hm ↦ hnd.2.2 x hm x hx_in_q₂ rfl, hnd.1⟩
  have hq₂_nd : q₂.reverse.support.Nodup := by
    rw [Walk.support_reverse, List.nodup_reverse]
    cases h2 : q₂.support with
    | nil => exact absurd h2 (Walk.support_ne_nil q₂)
    | cons a as =>
        have ha : a = y := by simpa [h2] using Walk.head_support q₂
        have has : as = q₂.support.tail := by simp [h2]
        rw [List.nodup_cons, ha, has]
        exact ⟨fun hm ↦ hnd.2.2 y hy_in_q₁ y hm rfl, hnd.2.1⟩
  refine ⟨hq_eq, hq₁_nd, hq₂_nd, fun z h1 h2 ↦ hnd.2.2 z h1 z h2 rfl, fun z hz ↦ ?_⟩
  rw [← hq_eq, Walk.support_append, List.mem_append] at hz
  exact hz.imp id fun h ↦ by
    rw [Walk.support_reverse, List.mem_reverse]; exact List.mem_of_mem_tail h

/-! ### 4. Cut-vertex chains (`fanChainAux`) and outer-edge closing (`addOuterEdge`) -/

/-- Cut-vertex predicate on `Fin n`: no edge of `G` jumps strictly across `m`. -/
def IsNoJump {n : ℕ} (G : SimpleGraph (Fin n)) (m : Fin n) : Prop :=
  ∀ u v : Fin n, G.Adj u v → ¬ (u < m ∧ m < v)

/-- Unapplied unfolding of `IsNoJump`. -/
theorem isNoJump_def {n : ℕ} (G : SimpleGraph (Fin n)) (m : Fin n) :
    IsNoJump G m ↔ ∀ u v : Fin n, G.Adj u v → ¬ (u < m ∧ m < v) := by rfl

/-- Pointwise characterization of `IsNoJump`. -/
@[simp, grind =]
theorem isNoJump_iff {n : ℕ} {G : SimpleGraph (Fin n)} {m : Fin n} :
    IsNoJump G m ↔ ∀ u v : Fin n, G.Adj u v → ¬ (u < m ∧ m < v) := by rfl

private lemma mem_support_of_isNoJump {n : ℕ} {G : SimpleGraph (Fin n)} {m : Fin n}
    (hJ : IsNoJump G m) {u v : Fin n} (w : G.Walk u v) (hu : u ≤ m) (hv : m ≤ v) :
    m ∈ w.support := by
  induction w with
  | nil => simp [le_antisymm hv hu]
  | @cons a b _ hadj p ih =>
      by_cases hbm : b ≤ m
      · exact List.mem_cons_of_mem a (ih hbm hv)
      · have ham : a = m := by
          rcases lt_or_eq_of_le hu with hlt_a | rfl
          · exact absurd ⟨hlt_a, not_le.mp hbm⟩ (hJ a b hadj)
          · rfl
        simp [ham]

private def chainLeftEmb {n₁ n₂ : ℕ} (hn₂ : 2 ≤ n₂) : Fin n₁ ↪o Fin (n₁ + n₂ - 1) :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.val, by omega⟩) fun _ _ h ↦ h

private def chainRightEmb {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) : Fin n₂ ↪o Fin (n₁ + n₂ - 1) :=
  OrderEmbedding.ofStrictMono (fun j ↦ ⟨(n₁ - 1) + j.val, by omega⟩) fun a b h ↦ by
    change (n₁ - 1) + a.val < (n₁ - 1) + b.val; change a.val < b.val at h; omega

private def chainGlue {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂)) :
    SimpleGraph (Fin (n₁ + n₂ - 1)) :=
  G₁.map (chainLeftEmb hn₂).toEmbedding ⊔ G₂.map (chainRightEmb hn₁).toEmbedding

private lemma chainLeft_bounds {n₁ n₂ : ℕ} {hn₂ : 2 ≤ n₂} {G₁ : SimpleGraph (Fin n₁)}
    {u v : Fin (n₁ + n₂ - 1)} (h : (G₁.map (chainLeftEmb hn₂).toEmbedding).Adj u v) :
    u.val < n₁ ∧ v.val < n₁ ∧ u ≠ v := by
  have hne := h.ne
  rw [map_adj] at h
  rcases h with ⟨a, b, _, rfl, rfl⟩
  exact ⟨a.isLt, b.isLt, hne⟩

private lemma chainRight_bounds {n₁ n₂ : ℕ} {hn₁ : 2 ≤ n₁} {G₂ : SimpleGraph (Fin n₂)}
    {u v : Fin (n₁ + n₂ - 1)} (h : (G₂.map (chainRightEmb hn₁).toEmbedding).Adj u v) :
    n₁ - 1 ≤ u.val ∧ n₁ - 1 ≤ v.val ∧ u ≠ v := by
  have hne := h.ne
  rw [map_adj] at h
  rcases h with ⟨a, b, _, rfl, rfl⟩
  exact ⟨by change n₁ - 1 ≤ (n₁ - 1) + a.val; omega,
    by change n₁ - 1 ≤ (n₁ - 1) + b.val; omega, hne⟩

private lemma chainGlue_hasNoncrossingEdges {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (h1 : G₁.HasNoncrossingEdges) (h2 : G₂.HasNoncrossingEdges) :
    (chainGlue hn₁ hn₂ G₁ G₂).HasNoncrossingEdges := by
  rw [hasNoncrossingEdges_iff]
  rintro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd⟩
  change a.val < b.val at hab; change b.val < c.val at hbc; change c.val < d.val at hcd
  rcases hac with hac1 | hac2 <;> rcases hbd with hbd1 | hbd2
  · exact (map_hasNoncrossingEdges _ h1).not_adj_of_lt hab hbc hcd hac1 hbd1
  · have := chainLeft_bounds hac1; have := chainRight_bounds hbd2; omega
  · have := chainRight_bounds hac2; have := chainLeft_bounds hbd1; omega
  · exact (map_hasNoncrossingEdges _ h2).not_adj_of_lt hab hbc hcd hac2 hbd2

private lemma chainGlue_adj_zero_one {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    {G₁ : SimpleGraph (Fin n₁)} (G₂ : SimpleGraph (Fin n₂))
    (h01 : G₁.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) :
    (chainGlue hn₁ hn₂ G₁ G₂).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
  Or.inl ((map_adj_apply (G := G₁) (f := (chainLeftEmb hn₂).toEmbedding)).mpr h01)

private lemma chainGlue_isNoJump_pivot {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂)) :
    IsNoJump (chainGlue hn₁ hn₂ G₁ G₂) ⟨n₁ - 1, by omega⟩ := by
  rintro u v (h1 | h2) ⟨hlt, hgt⟩
  · have := chainLeft_bounds h1; change n₁ - 1 < v.val at hgt; omega
  · have := chainRight_bounds h2; change u.val < n₁ - 1 at hlt; omega

private lemma chainGlue_isNoJump_left {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    {G₁ : SimpleGraph (Fin n₁)} (G₂ : SimpleGraph (Fin n₂)) {m : Fin n₁}
    (hm : IsNoJump G₁ m) :
    IsNoJump (chainGlue hn₁ hn₂ G₁ G₂) ⟨m.val, by omega⟩ := by
  rintro u v (h1 | h2) ⟨hlt, hgt⟩
  · rw [map_adj] at h1
    rcases h1 with ⟨a, b, hab, rfl, rfl⟩
    exact hm a b hab ⟨hlt, hgt⟩
  · have := chainRight_bounds h2; change u.val < m.val at hlt; have := m.isLt; omega

private lemma chainGlue_ncard_edgeSet {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (G₁ : SimpleGraph (Fin n₁)) (G₂ : SimpleGraph (Fin n₂)) :
    (chainGlue hn₁ hn₂ G₁ G₂).edgeSet.ncard = G₁.edgeSet.ncard + G₂.edgeSet.ncard := by
  have hdisj : Disjoint (G₁.map (chainLeftEmb hn₂).toEmbedding).edgeSet
      (G₂.map (chainRightEmb hn₁).toEmbedding).edgeSet := by
    rw [Set.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with | _ u v =>
    obtain ⟨hu1, hv1, hne⟩ := chainLeft_bounds he1
    obtain ⟨hu2, hv2, _⟩ := chainRight_bounds he2
    exact hne (Fin.ext (by omega))
  rw [chainGlue, edgeSet_sup, Set.ncard_union_eq hdisj, ncard_edgeSet_map, ncard_edgeSet_map]

private lemma chainGlue_cycleGraph_free {n₁ n₂ k : ℕ} (hk : 3 ≤ k) (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (hF1 : (cycleGraph k).Free G₁) (hF2 : (cycleGraph k).Free G₂) :
    (cycleGraph k).Free (chainGlue hn₁ hn₂ G₁ G₂) := by
  let H₁ := G₁.map (chainLeftEmb hn₂).toEmbedding
  let H₂ := G₂.map (chainRightEmb hn₁).toEmbedding
  rw [cycleGraph_free_iff_forall_isCycle hk]
  intro v c hc hlen
  by_cases hleft : ∀ x ∈ c.support, x.val < n₁
  · have hedges : ∀ e ∈ c.edges, e ∈ H₁.edgeSet := fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
      have ha := hleft a (Walk.fst_mem_support_of_mem_edges c he)
      have hb := hleft b (Walk.snd_mem_support_of_mem_edges c he)
      exact (c.adj_of_mem_edges he).elim id fun h2 ↦ by
        obtain ⟨ha2, hb2, hne⟩ := chainRight_bounds h2
        exact absurd (Fin.ext (by omega)) hne
    exact (cycleGraph_free_iff_forall_isCycle hk).mp (cycleGraph_free_map hk _ hF1) v
      (c.transfer H₁ hedges) (hc.transfer hedges) ((c.length_transfer hedges).trans hlen)
  · by_cases hright : ∀ x ∈ c.support, n₁ - 1 ≤ x.val
    · have hedges : ∀ e ∈ c.edges, e ∈ H₂.edgeSet := fun e he ↦ by
        induction e using Sym2.ind with | _ a b =>
        have ha := hright a (Walk.fst_mem_support_of_mem_edges c he)
        have hb := hright b (Walk.snd_mem_support_of_mem_edges c he)
        exact (c.adj_of_mem_edges he).elim (fun h1 ↦ by
          obtain ⟨ha1, hb1, hne⟩ := chainLeft_bounds h1
          exact absurd (Fin.ext (by omega)) hne) id
      exact (cycleGraph_free_iff_forall_isCycle hk).mp (cycleGraph_free_map hk _ hF2) v
        (c.transfer H₂ hedges) (hc.transfer hedges) ((c.length_transfer hedges).trans hlen)
    · push Not at hleft hright
      obtain ⟨x₂, hx₂, hx₂_gt⟩ := hleft
      obtain ⟨x₁, hx₁, hx₁_lt⟩ := hright
      let piv : Fin (n₁ + n₂ - 1) := ⟨n₁ - 1, by omega⟩
      have hx₂' : x₂ ∈ (c.rotate x₁ hx₁).support :=
        (mem_support_rotate_iff hc.ne_nil hx₁).mpr hx₂
      obtain ⟨_, _, _, hdisj, _⟩ := split_cycle_at (hc.rotate hx₁)
        (Fin.ne_of_lt (by change x₁.val < x₂.val; omega)) hx₂'
      have hpiv1 : piv ∈ ((c.rotate x₁ hx₁).takeUntil x₂ hx₂').support.tail :=
        mem_tail_of_ne_head (Fin.ne_of_gt (by change x₁.val < n₁ - 1; omega))
          (mem_support_of_isNoJump (chainGlue_isNoJump_pivot hn₁ hn₂ G₁ G₂) _
            (by change x₁.val ≤ n₁ - 1; omega) (by change n₁ - 1 ≤ x₂.val; omega))
      have hpiv2 : piv ∈ ((c.rotate x₁ hx₁).dropUntil x₂ hx₂').support.tail := by
        have hm := mem_support_of_isNoJump (chainGlue_isNoJump_pivot hn₁ hn₂ G₁ G₂)
          ((c.rotate x₁ hx₁).dropUntil x₂ hx₂').reverse
          (by change x₁.val ≤ n₁ - 1; omega) (by change n₁ - 1 ≤ x₂.val; omega)
        rw [Walk.support_reverse, List.mem_reverse] at hm
        exact mem_tail_of_ne_head (Fin.ne_of_lt (by change n₁ - 1 < x₂.val; omega)) hm
      exact hdisj piv hpiv1 hpiv2

/-- Every fan chain on block sizes `s i ≥ 2` has at least `2` vertices. -/
theorem fanChain_pos_sum {r : ℕ} (s : Fin (r + 1) → ℕ) (hs : ∀ i, 2 ≤ s i) :
    2 ≤ 1 + ∑ i : Fin (r + 1), (s i - 1) := by
  have h0 : 1 ≤ s 0 - 1 := by have := hs 0; omega
  have hle := Finset.single_le_sum (f := fun i : Fin (r + 1) ↦ s i - 1)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (r + 1)))
  omega

private lemma fanChain_step_size {r : ℕ} (s : Fin (r + 2) → ℕ) (hs : ∀ i, 2 ≤ s i) :
    (1 + ∑ i : Fin (r + 1), (s i.castSucc - 1)) + s (Fin.last (r + 1)) - 1 =
      1 + ∑ i : Fin (r + 2), (s i - 1) := by
  have hsl := hs (Fin.last (r + 1))
  calc (1 + ∑ i : Fin (r + 1), (s i.castSucc - 1)) + s (Fin.last (r + 1)) - 1
      = 1 + ((∑ i : Fin (r + 1), (s i.castSucc - 1)) + (s (Fin.last (r + 1)) - 1)) := by omega
    _ = 1 + ∑ i : Fin (r + 2), (s i - 1) := by
      rw [Fin.sum_univ_castSucc (fun i ↦ s i - 1)]

/-- End-to-end chain of `r + 1` fan blocks `fanGraph (s 0), ..., fanGraph (s r)` glued at
consecutive endpoints, on `1 + ∑ i, (s i - 1)` vertices. -/
def fanChainAux :
    (r : ℕ) → (s : Fin (r + 1) → ℕ) → (∀ i, 2 ≤ s i) →
      SimpleGraph (Fin (1 + ∑ i : Fin (r + 1), (s i - 1)))
  | 0, s, hs => graphCast (by simp; have := hs 0; omega) (fanGraph (s 0))
  | r + 1, s, hs =>
      let s' : Fin (r + 1) → ℕ := fun i ↦ s i.castSucc
      let hs' : ∀ i, 2 ≤ s' i := fun i ↦ hs i.castSucc
      graphCast (fanChain_step_size s hs)
        (chainGlue (fanChain_pos_sum s' hs') (hs (Fin.last (r + 1)))
          (fanChainAux r s' hs') (fanGraph (s (Fin.last (r + 1)))))

/-- Structural invariants of `fanChainAux`: non-crossing outerplanarity, boundary edge `0–1`,
exact edge count, `C_k`-freeness when `s i ≤ k - 1`, and an increasing `IsNoJump` cut chain. -/
theorem fanChainAux_props {k : ℕ} (hk : 3 ≤ k) :
    ∀ (r : ℕ) (s : Fin (r + 1) → ℕ) (hs : ∀ i, 2 ≤ s i), (∀ i, s i ≤ k - 1) →
      let N := 1 + ∑ i : Fin (r + 1), (s i - 1)
      let G := fanChainAux r s hs
      have _hN : 2 ≤ N := fanChain_pos_sum s hs
      G.HasNoncrossingEdges ∧
        G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
        G.edgeSet.ncard = (∑ i : Fin (r + 1), (2 * s i - 3)) ∧
        (cycleGraph k).Free G ∧
        (∃ p : Fin (r + 2) ↪o Fin N,
          p 0 = ⟨0, by omega⟩ ∧ p (Fin.last (r + 1)) = ⟨N - 1, by omega⟩ ∧
          ∀ j : Fin (r + 2), IsNoJump G (p j)) := by
  intro r
  induction r with
  | zero =>
      intro s hs hub
      have hs0 := hs 0
      have heq : s 0 = 1 + ∑ i : Fin 1, (s i - 1) := by simp; omega
      refine ⟨graphCast_hasNoncrossingEdges heq (hasNoncrossingEdges_fanGraph _),
        graphCast_adj_mk heq (by omega) (by omega) (fanGraph_adj_zero_one hs0), ?_,
        graphCast_cycleGraph_free hk heq (cycleGraph_free_fanGraph hk (hub 0)), ?_⟩
      · dsimp only [fanChainAux]; rw [graphCast_ncard_edgeSet, ncard_edgeSet_fanGraph hs0]; simp
      · let N := 1 + ∑ i : Fin (0 + 1), (s i - 1)
        have hN : 2 ≤ N := fanChain_pos_sum s hs
        let p : Fin 2 ↪o Fin N := OrderEmbedding.ofStrictMono
          (fun j ↦ if j.val = 0 then ⟨0, by omega⟩ else ⟨N - 1, by omega⟩)
          (fun i j hij ↦ by
            fin_cases i <;> fin_cases j
            · exact absurd hij (lt_irrefl _)
            · change (⟨0, by omega⟩ : Fin N) < ⟨N - 1, by omega⟩
              change 0 < N - 1; omega
            · exact absurd hij (by decide)
            · exact absurd hij (lt_irrefl _))
        refine ⟨p, rfl, rfl, fun j u v _ ⟨h1, h2⟩ ↦ ?_⟩
        change u.val < (if j.val = 0 then (⟨0, by omega⟩ : Fin N)
          else ⟨N - 1, by omega⟩).val at h1
        change (if j.val = 0 then (⟨0, by omega⟩ : Fin N)
          else ⟨N - 1, by omega⟩).val < v.val at h2
        split_ifs at h1 h2 with hj
        · have h0 : (⟨0, by omega⟩ : Fin N).val = 0 := rfl
          rw [h0] at h1
          omega
        · have hlast : (⟨N - 1, by omega⟩ : Fin N).val = N - 1 := rfl
          rw [hlast] at h2
          dsimp only [N] at h2
          have := v.isLt
          omega
  | succ r ih =>
      intro s hs hub
      let s' : Fin (r + 1) → ℕ := fun i ↦ s i.castSucc
      let hs' : ∀ i, 2 ≤ s' i := fun i ↦ hs i.castSucc
      obtain ⟨hnc_p, hadj_p, hcard_p, hfree_p, p_p, hp0, hplast, hJ_p⟩ :=
        ih s' hs' (fun i ↦ hub i.castSucc)
      have hN_p : 2 ≤ 1 + ∑ i : Fin (r + 1), (s' i - 1) := fanChain_pos_sum s' hs'
      have hsl : 2 ≤ s (Fin.last (r + 1)) := hs (Fin.last (r + 1))
      have hsize := fanChain_step_size s hs
      have hN : 2 ≤ 1 + ∑ i : Fin (r + 2), (s i - 1) := fanChain_pos_sum s hs
      refine ⟨graphCast_hasNoncrossingEdges hsize
          (chainGlue_hasNoncrossingEdges hN_p hsl hnc_p (hasNoncrossingEdges_fanGraph _)),
        graphCast_adj_mk hsize (by omega) (by omega)
          (chainGlue_adj_zero_one hN_p hsl _ hadj_p),
        ?_,
        graphCast_cycleGraph_free hk hsize (chainGlue_cycleGraph_free hk hN_p hsl hfree_p
          (cycleGraph_free_fanGraph hk (hub (Fin.last (r + 1))))), ?_⟩
      · dsimp only [fanChainAux]
        rw [graphCast_ncard_edgeSet, chainGlue_ncard_edgeSet, hcard_p, ncard_edgeSet_fanGraph hsl]
        symm
        exact Fin.sum_univ_castSucc fun i ↦ 2 * s i - 3
      · set N := 1 + ∑ i : Fin (r + 2), (s i - 1)
        have hNp_le : 1 + ∑ i : Fin (r + 1), (s' i - 1) ≤ N - 1 := by
          change 1 + ∑ i : Fin (r + 1), (s i.castSucc - 1) ≤ _
          omega
        let f : Fin (r + 3) → Fin N := fun j ↦
          if hj : j.val < r + 2 then
            ⟨(p_p ⟨j.val, hj⟩).val, by have := (p_p ⟨j.val, hj⟩).isLt; omega⟩
          else ⟨N - 1, by omega⟩
        have hf_mono : StrictMono f := fun a b hab ↦ by
          change a.val < b.val at hab; dsimp only [f]
          split_ifs with ha hb hb
          · exact p_p.strictMono hab
          · change (p_p ⟨a.val, ha⟩).val < N - 1
            have := (p_p ⟨a.val, ha⟩).isLt
            omega
          · omega
          · omega
        refine ⟨OrderEmbedding.ofStrictMono f hf_mono, ?_, ?_, ?_⟩
        · apply Fin.ext
          change (f 0).val = 0
          dsimp only [f]
          rw [dite_eq_left (by simp : (0 : Fin (r + 3)).val < r + 2)]
          exact congrArg Fin.val hp0
        · apply Fin.ext
          change (f (Fin.last (r + 2))).val = N - 1
          dsimp only [f]
          rw [dite_eq_right (by simp : ¬ (Fin.last (r + 2)).val < r + 2)]
        · intro j u v hadj ⟨h1, h2⟩
          change u.val < (f j).val at h1; change (f j).val < v.val at h2
          dsimp only [f] at h1 h2
          split_ifs at h1 h2 with hj
          · dsimp at h1 h2
            rw [fanChainAux, graphCast, map_adj] at hadj
            rcases hadj with ⟨u', v', hadj', rfl, rfl⟩
            exact chainGlue_isNoJump_left hN_p hsl (fanGraph _) (hJ_p ⟨j.val, hj⟩) u' v' hadj'
              ⟨h1, h2⟩
          · have hlast : (⟨N - 1, by omega⟩ : Fin N).val = N - 1 := rfl
            rw [hlast] at h2
            dsimp only [N] at h2
            have hlt : v.val < N := v.isLt
            dsimp only [N] at hlt
            omega

/-- Every walk between the two end vertices of `fanChainAux r s hs` has length at least
`r + 1`. -/
theorem fanChainAux_walk_length {k r : ℕ} (hk : 3 ≤ k)
    (s : Fin (r + 1) → ℕ) (hs : ∀ i, 2 ≤ s i) (hub : ∀ i, s i ≤ k - 1)
    (w : (fanChainAux r s hs).Walk ⟨0, by have := fanChain_pos_sum s hs; omega⟩
      ⟨1 + (∑ i, (s i - 1)) - 1, by have := fanChain_pos_sum s hs; omega⟩) :
    r + 1 ≤ w.length := by
  obtain ⟨_, _, _, _, p, hp0, hplast, hJ⟩ := fanChainAux_props hk r s hs hub
  have hsub : Finset.univ.map p.toEmbedding ⊆ w.support.toFinset := by
    intro x hx; simp only [Finset.mem_map, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨j, rfl⟩; rw [List.mem_toFinset]
    have h0j : p 0 ≤ p j := p.monotone (Fin.zero_le j)
    have hjlast : p j ≤ p (Fin.last (r + 1)) := p.monotone (Fin.le_last j)
    rw [hp0] at h0j; rw [hplast] at hjlast
    exact mem_support_of_isNoJump (hJ j) w h0j hjlast
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard
  have hlen : w.support.toFinset.card ≤ w.support.length := List.toFinset_card_le _
  rw [Walk.length_support] at hlen; omega

/-- Add the closing outer boundary edge between `0` and `N - 1` on `Fin N` (`3 ≤ N`). -/
def addOuterEdge {N : ℕ} (hN : 3 ≤ N) (G : SimpleGraph (Fin N)) : SimpleGraph (Fin N) :=
  G ⊔ SimpleGraph.fromEdgeSet {s(⟨0, by omega⟩, ⟨N - 1, by omega⟩)}

/-- Unapplied unfolding of `addOuterEdge`. -/
theorem addOuterEdge_def {N : ℕ} (hN : 3 ≤ N) (G : SimpleGraph (Fin N)) :
    addOuterEdge hN G =
      G ⊔ SimpleGraph.fromEdgeSet {s(⟨0, by omega⟩, ⟨N - 1, by omega⟩)} := by rfl

/-- `addOuterEdge` preserves adjacency between `0` and `1`. -/
theorem addOuterEdge_adj_zero_one {N : ℕ} (hN : 3 ≤ N) {G : SimpleGraph (Fin N)}
    (h : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) :
    (addOuterEdge hN G).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := Or.inl h

/-- `0` and `N - 1` are adjacent in `addOuterEdge hN G`. -/
theorem addOuterEdge_adj_zero_last {N : ℕ} (hN : 3 ≤ N) (G : SimpleGraph (Fin N)) :
    (addOuterEdge hN G).Adj ⟨0, by omega⟩ ⟨N - 1, by omega⟩ :=
  Or.inr ⟨rfl, Fin.ne_of_lt (by change 0 < N - 1; omega)⟩

/-- `addOuterEdge` preserves `HasNoncrossingEdges`. -/
theorem addOuterEdge_hasNoncrossingEdges {N : ℕ} (hN : 3 ≤ N) {G : SimpleGraph (Fin N)}
    (hG : G.HasNoncrossingEdges) : (addOuterEdge hN G).HasNoncrossingEdges := by
  rw [hasNoncrossingEdges_iff]
  rintro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd⟩
  change a.val < b.val at hab; change b.val < c.val at hbc; change c.val < d.val at hcd
  have := d.isLt
  have hacG : G.Adj a c := hac.elim id fun ⟨h, _⟩ ↦ by
    change s(a, c) ∈ ({s(⟨0, by omega⟩, ⟨N - 1, by omega⟩)} : Set (Sym2 (Fin N))) at h
    simp only [Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff] at h
    rcases h with ⟨ha, hc⟩ | ⟨ha, hc⟩ <;> omega
  have hbdG : G.Adj b d := hbd.elim id fun ⟨h, _⟩ ↦ by
    change s(b, d) ∈ ({s(⟨0, by omega⟩, ⟨N - 1, by omega⟩)} : Set (Sym2 (Fin N))) at h
    simp only [Set.mem_singleton_iff, Sym2.eq_iff, Fin.ext_iff] at h
    rcases h with ⟨hb, hd⟩ | ⟨hb, hd⟩ <;> omega
  exact hG.not_adj_of_lt hab hbc hcd hacG hbdG

/-- Adding the outer boundary edge `0–(N - 1)` increases `edgeSet.ncard` by `1` whenever `0`
and `N - 1` are non-adjacent in `G`. -/
theorem addOuterEdge_ncard_edgeSet {N : ℕ} (hN : 3 ≤ N) {G : SimpleGraph (Fin N)}
    (hnadj : ¬ G.Adj ⟨0, by omega⟩ ⟨N - 1, by omega⟩) :
    (addOuterEdge hN G).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  let e₀ : Sym2 (Fin N) := s(⟨0, by omega⟩, ⟨N - 1, by omega⟩)
  have heq : (addOuterEdge hN G).edgeSet = insert e₀ G.edgeSet := by
    ext e; induction e using Sym2.ind with | _ u v =>
    change (addOuterEdge hN G).Adj u v ↔ s(u, v) = e₀ ∨ G.Adj u v
    refine ⟨fun h ↦ h.elim Or.inr fun ⟨h1, _⟩ ↦ Or.inl h1, fun h ↦ h.elim (fun h1 ↦ ?_) Or.inl⟩
    refine Or.inr ⟨h1, ?_⟩
    rw [Sym2.eq_iff] at h1
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Fin.ne_of_lt (by change 0 < N - 1; omega)
    · exact (Fin.ne_of_lt (by change 0 < N - 1; omega)).symm
  exact heq ▸ Set.ncard_insert_of_notMem (show e₀ ∉ G.edgeSet from hnadj) (Set.toFinite _)

/-- Any walk in `addOuterEdge hN G` avoiding `s(0, N - 1)` uses only edges of `G`. -/
theorem addOuterEdge_edges_sub {N : ℕ} (hN : 3 ≤ N) {G : SimpleGraph (Fin N)}
    {u v : Fin N} (w : (addOuterEdge hN G).Walk u v)
    (havoid : s(⟨0, by omega⟩, ⟨N - 1, by omega⟩) ∉ w.edges) :
    ∀ e ∈ w.edges, e ∈ G.edgeSet := fun e he ↦ by
  induction e using Sym2.ind with | _ a b =>
  exact (w.adj_of_mem_edges he).elim id fun ⟨heq, _⟩ ↦ absurd (heq ▸ he) havoid

/-- Closing a `C_k`-free graph whose `0–(N - 1)` walks all have length at least `k` produces a
`C_k`-free graph. -/
theorem addOuterEdge_cycleGraph_free {N k : ℕ} (hk : 3 ≤ k) (hN : 3 ≤ N)
    {G : SimpleGraph (Fin N)} (hFree : (cycleGraph k).Free G)
    (hlong : ∀ w : G.Walk ⟨0, by omega⟩ ⟨N - 1, by omega⟩, k ≤ w.length) :
    (cycleGraph k).Free (addOuterEdge hN G) := by
  rw [cycleGraph_free_iff_forall_isCycle hk]
  intro v c hc hlen
  let u₀ : Fin N := ⟨0, by omega⟩
  let v₀ : Fin N := ⟨N - 1, by omega⟩
  let e₀ : Sym2 (Fin N) := s(u₀, v₀)
  by_cases hmem : e₀ ∈ c.edges
  · have hu₀ : u₀ ∈ c.support := Walk.fst_mem_support_of_mem_edges c hmem
    have hv₀ : v₀ ∈ c.support := Walk.snd_mem_support_of_mem_edges c hmem
    let c₀ := c.rotate u₀ hu₀
    have hc₀ : c₀.IsCycle := hc.rotate hu₀
    have hv₀' : v₀ ∈ c₀.support := (mem_support_rotate_iff hc.ne_nil hu₀).mpr hv₀
    let q₁ := c₀.takeUntil v₀ hv₀'
    let q₂ := c₀.dropUntil v₀ hv₀'
    have hq_eq : q₁.append q₂ = c₀ := Walk.take_spec c₀ hv₀'
    have hlen_c₀ : q₁.length + q₂.length = c.length := by
      rw [← Walk.length_append, hq_eq, Walk.length_rotate]
    have hedges_nd : (q₁.edges ++ q₂.edges).Nodup := by
      rw [← Walk.edges_append, hq_eq]; exact hc₀.isTrail.edges_nodup
    have hne_uv : u₀ ≠ v₀ := Fin.ne_of_lt (by change 0 < N - 1; omega)
    have hq1_pos : 1 ≤ q₁.length := by
      have := List.length_pos_of_mem (end_mem_tail_of_ne hne_uv q₁)
      simp [Walk.length_support] at this; omega
    have hq2_pos : 1 ≤ q₂.length := by
      have := List.length_pos_of_mem (end_mem_tail_of_ne hne_uv.symm q₂)
      simp [Walk.length_support] at this; omega
    by_cases he1 : e₀ ∈ q₁.edges
    · have he2 : e₀ ∉ q₂.reverse.edges := by
        rw [Walk.edges_reverse, List.mem_reverse]
        exact fun h2 ↦ (List.nodup_append.mp hedges_nd).2.2 e₀ he1 e₀ h2 rfl
      have hsub2 := addOuterEdge_edges_sub hN q₂.reverse he2
      have hlen2 := hlong (q₂.reverse.transfer G hsub2)
      rw [Walk.length_transfer, Walk.length_reverse] at hlen2; omega
    · have hsub1 := addOuterEdge_edges_sub hN q₁ he1
      have hlen1 := hlong (q₁.transfer G hsub1)
      rw [Walk.length_transfer] at hlen1; omega
  · have hsub := addOuterEdge_edges_sub hN c hmem
    exact (cycleGraph_free_iff_forall_isCycle hk).mp hFree v
      (c.transfer G hsub) (hc.transfer hsub) ((c.length_transfer hsub).trans hlen)

end Papers.arxiv_2310_00557
