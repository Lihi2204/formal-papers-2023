module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsvi Kopelowitz, Ariel Korin, Liam Roditty,
   "On the Space Usage of Approximate Distance Oracles with Sub-2 Stretch", arXiv:2310.12239,
   https://arxiv.org/abs/2310.12239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12239.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 Infrastructure: Layered Graphs, Butterfly Graphs, and Specialized Unions

This module formalizes the butterfly infrastructure graph $\mathcal{L}$, Claim 5.1 (`clm:layers`),
the copy subgraphs $G_x$, the specialized union $G$ (`main.tex:650-702`), and the endpoint-tree
butterfly variant used in the high-$k$ regime ($N^{1/k} < |X|$) of Lemma 1.7 and Theorem 1.5 of
`arXiv:2310.12239`.

## Main definitions

- `Papers.arxiv_2310_12239.MixedRadixLabel`, `mixedRadixButterfly`, `butterflyGraphBase`:
  mixed-radix and uniform base-$B$ $(k+1)$-layered butterfly infrastructure graphs.
- `Papers.arxiv_2310_12239.setCopyGraph`: subgraph $G_x$ for $x \in X$ (`main.tex:672-681`).
- `Papers.arxiv_2310_12239.UnionVert`, `setUnionGraph`: specialized union $G$ of
  $\{G_x\}_{x\in X}$ (`main.tex:684-693`).
- `Papers.arxiv_2310_12239.TreeBflyVert`, `treeButterflyGraph`: endpoint-tree butterfly gadget
  eliminating the $|X|$ degree multiplier when $k \ge 2h + 2$.

## Main results

- `Papers.arxiv_2310_12239.layered_walk_length_ge_and_parity`,
  `Papers.arxiv_2310_12239.layered_walk_getVert_layer_eq`: general distance, parity, and
  monotone-layer lemmas for any layered graph.
- `Papers.arxiv_2310_12239.mixedRadixButterfly_exists_path_length_k`,
  `Papers.arxiv_2310_12239.butterfly_exists_path_length_k`: **Claim 5.1** (`clm:layers`,
  `main.tex:659-669`).
- `Papers.arxiv_2310_12239.setUnionGraph_edist_eq_k`,
  `Papers.arxiv_2310_12239.setUnionGraph_edist_ge_k_add_two`,
  `Papers.arxiv_2310_12239.setUnionGraph_degree_le`: distance dichotomy and degree bounds for $G$.
- `Papers.arxiv_2310_12239.treeButterflyGraph_edist_eq`,
  `Papers.arxiv_2310_12239.treeButterflyGraph_edist_ge_add_two`,
  `Papers.arxiv_2310_12239.treeButterflyGraph_degree_le`: distance dichotomy and $|X|$-free
  degree bound for `treeButterflyGraph`.
-/

public section

namespace Papers.arxiv_2310_12239

open SimpleGraph Finset

/-! ### General walk and layered-graph lemmas -/

/-- If every walk from `u` to `v` has length at least `m`, then `(m : ℕ∞) ≤ G.edist u v`. -/
theorem le_edist_of_forall_walk_length {V : Type*} {G : SimpleGraph V} {u v : V} {m : ℕ}
    (h : ∀ p : G.Walk u v, m ≤ p.length) : (m : ℕ∞) ≤ G.edist u v := by
  by_cases hr : G.Reachable u v
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    rw [← hr.coe_dist_eq_edist, ← hp]
    exact_mod_cast h p
  · rw [G.edist_eq_top_of_not_reachable hr]
    exact le_top

/-- Transporting a walk's start vertex along an equality preserves its length. -/
theorem walk_length_cast_left {V : Type*} {G : SimpleGraph V} {u₁ u₂ v : V} (h : u₁ = u₂)
    (p : G.Walk u₁ v) : (h ▸ p).length = p.length := by
  cases h; rfl

/-- Transporting a walk's end vertex along an equality preserves its length. -/
theorem walk_length_cast_right {V : Type*} {G : SimpleGraph V} {u v₁ v₂ : V} (h : v₁ = v₂)
    (p : G.Walk u v₁) : (h ▸ p).length = p.length := by
  cases h; rfl

/-- In any graph with a layer map `L : V → ℕ` whose edges change `L` by `±1`, every walk from `u`
to `v` has length at least `|L v - L u|` and satisfies `(L u + p.length) % 2 = L v % 2`. -/
theorem layered_walk_length_ge_and_parity {V : Type*} {G : SimpleGraph V} (L : V → ℕ)
    (hL : ∀ u v, G.Adj u v → L u + 1 = L v ∨ L v + 1 = L u) {u v : V} (p : G.Walk u v) :
    L v ≤ L u + p.length ∧ L u ≤ L v + p.length ∧ (L u + p.length) % 2 = L v % 2 := by
  induction p with
  | nil => exact ⟨le_rfl, le_rfl, rfl⟩
  | @cons a b c hadj rest ih =>
    rcases hL a b hadj with hab | hab
    · simp only [SimpleGraph.Walk.length_cons]
      exact ⟨by omega, by omega, by omega⟩
    · simp only [SimpleGraph.Walk.length_cons]
      exact ⟨by omega, by omega, by omega⟩

/-- If a walk in a layered graph goes from layer `a` to layer `a + m` in exactly `m` steps, then
its `r`-th vertex lies in layer `a + r` for every `r ≤ m`. -/
theorem layered_walk_getVert_layer_eq {V : Type*} {G : SimpleGraph V} (L : V → ℕ)
    (hL : ∀ u v, G.Adj u v → L u + 1 = L v ∨ L v + 1 = L u) {u v : V} (p : G.Walk u v)
    (hlen : L v = L u + p.length) :
    ∀ r ≤ p.length, L (p.getVert r) = L u + r := by
  induction p with
  | nil =>
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0; simp
  | @cons a b c hadj rest ih =>
    intro r hr
    have hrest := layered_walk_length_ge_and_parity L hL rest
    have hstep : L b = L a + 1 := by
      rcases hL a b hadj with h1 | h2
      · omega
      · simp only [SimpleGraph.Walk.length_cons] at hlen; omega
    have hlen' : L c = L b + rest.length := by
      simp only [SimpleGraph.Walk.length_cons] at hlen; omega
    cases r with
    | zero => simp
    | succ r =>
      simp only [SimpleGraph.Walk.length_cons] at hr
      simp only [SimpleGraph.Walk.getVert_cons_succ]
      have := ih hlen' r (by omega)
      omega

/-! ### Mixed-radix and uniform base-`B` butterfly infrastructure graphs (Claim 5.1) -/

/-- A `k`-digit mixed-radix label with digit `i` in `Fin (d i)`. -/
abbrev MixedRadixLabel {k : ℕ} (d : Fin k → ℕ) : Type :=
  ∀ i : Fin k, Fin (d i)

theorem card_mixedRadixLabel {k : ℕ} (d : Fin k → ℕ) :
    Fintype.card (MixedRadixLabel d) = ∏ i : Fin k, d i := by
  simp [MixedRadixLabel]

/-- The `(k + 1)`-layered mixed-radix butterfly graph on `Fin (k + 1) × MixedRadixLabel d`
(`main.tex:651-656`). Vertices `(t, a)` and `(t + 1, b)` are adjacent iff `a` and `b` agree on
all coordinates except possibly coordinate `t`. -/
def mixedRadixButterfly {k : ℕ} (d : Fin k → ℕ) :
    SimpleGraph (Fin (k + 1) × MixedRadixLabel d) where
  Adj u v :=
    (u.1.1 + 1 = v.1.1 ∧ ∀ j : Fin k, j.1 ≠ u.1.1 → u.2 j = v.2 j) ∨
    (v.1.1 + 1 = u.1.1 ∧ ∀ j : Fin k, j.1 ≠ v.1.1 → v.2 j = u.2 j)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩

/-- The uniform base-`B` `(k + 1)`-layered butterfly infrastructure graph $\mathcal{L}$
(`main.tex:651-656`). -/
abbrev butterflyGraphBase (B k : ℕ) :
    SimpleGraph (Fin (k + 1) × MixedRadixLabel (fun _ : Fin k => B)) :=
  mixedRadixButterfly (fun _ : Fin k => B)

/-- **Claim 5.1 (mixed-radix form)** (`clm:layers`, `main.tex:659-669`): for any vertex `(0, a)` in
layer `0` and any vertex `(Fin.last k, b)` in layer `k` of `mixedRadixButterfly d`, there exists a
walk of length `k` from `(0, a)` to `(Fin.last k, b)`. -/
theorem mixedRadixButterfly_exists_path_length_k {k : ℕ} (d : Fin k → ℕ)
    (a b : MixedRadixLabel d) :
    ∃ p : (mixedRadixButterfly d).Walk (0, a) (Fin.last k, b), p.length = k := by
  let lbl : ℕ → MixedRadixLabel d := fun r m => if m.1 < r then b m else a m
  have hwalk : ∀ (r : ℕ) (hr : r ≤ k),
      ∃ q : (mixedRadixButterfly d).Walk (⟨r, by omega⟩, lbl r) (Fin.last k, b),
        q.length = k - r := by
    intro r
    induction hm : k - r generalizing r with
    | zero =>
      intro hr
      have hrk : r = k := by omega
      have heq : ((⟨r, by omega⟩, lbl r) : Fin (k + 1) × MixedRadixLabel d) =
          (Fin.last k, b) := by
        apply Prod.ext
        · exact Fin.ext hrk
        · funext m; simp [lbl, show m.1 < r by omega]
      exact ⟨heq ▸ SimpleGraph.Walk.nil, walk_length_cast_right heq SimpleGraph.Walk.nil⟩
    | succ m ih =>
      intro hr
      obtain ⟨rest, hrest⟩ := ih (r + 1) (by omega) (by omega)
      have hadj : (mixedRadixButterfly d).Adj
          (⟨r, by omega⟩, lbl r) (⟨r + 1, by omega⟩, lbl (r + 1)) :=
        Or.inl ⟨rfl, fun q hq => by
          dsimp only at hq
          have hiff : q.1 < r ↔ q.1 < r + 1 := by omega
          simp only [lbl, hiff]⟩
      exact ⟨SimpleGraph.Walk.cons hadj rest, by simp [hrest]⟩
  obtain ⟨p, hp⟩ := hwalk 0 (Nat.zero_le k)
  have h0 : ((⟨0, Nat.zero_lt_succ k⟩, lbl 0) : Fin (k + 1) × MixedRadixLabel d) = (0, a) := by
    apply Prod.ext
    · rfl
    · funext j; simp [lbl]
  exact ⟨h0 ▸ p, (walk_length_cast_left h0 p).trans (by simpa using hp)⟩

/-- **Claim 5.1** (`clm:layers`, `main.tex:659-669`): for any vertex `(0, a)` in the first layer
and `(Fin.last k, b)` in the last layer of the uniform base-`B` butterfly infrastructure graph
$\mathcal{L}$, there exists a walk (hence path) of length `k` between them. -/
theorem butterfly_exists_path_length_k (B k : ℕ)
    (a b : MixedRadixLabel (fun _ : Fin k => B)) :
    ∃ p : (butterflyGraphBase B k).Walk (0, a) (Fin.last k, b), p.length = k :=
  mixedRadixButterfly_exists_path_length_k (fun _ : Fin k => B) a b

/-- Counting neighbors differing only at coordinate `idx`: there are exactly `d idx` such labels. -/
private theorem card_filter_eq_off_coord {k : ℕ} {d : Fin k → ℕ}
    (a : MixedRadixLabel d) (idx : Fin k) :
    (Finset.univ.filter fun b : MixedRadixLabel d => ∀ j : Fin k, j ≠ idx → a j = b j).card =
      d idx := by
  classical
  let f : Fin (d idx) → MixedRadixLabel d := fun c j => if h : j = idx then h ▸ c else a j
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ h
    have := congrFun h idx
    simpa [f] using this
  have himg : Finset.univ.image f =
      Finset.univ.filter (fun b : MixedRadixLabel d => ∀ j : Fin k, j ≠ idx → a j = b j) := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨c, rfl⟩ j hj
      simp [f, hj]
    · intro hb
      refine ⟨b idx, ?_⟩
      funext j
      by_cases hj : j = idx
      · subst hj; simp [f]
      · simp [f, hj, hb j hj]
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- Degree bound in `mixedRadixButterfly d`: layer `0` has degree `≤ d 0`, layer `k` has degree
`≤ d (k - 1)`, and every inner layer `t` has degree `≤ d (t - 1) + d t`. -/
theorem mixedRadixButterfly_degree_le {k : ℕ} (d : Fin k → ℕ)
    [DecidableRel (mixedRadixButterfly d).Adj] (u : Fin (k + 1) × MixedRadixLabel d) :
    (mixedRadixButterfly d).degree u ≤
      (if h : u.1.1 < k then d ⟨u.1.1, h⟩ else 0) +
      (if h : 0 < u.1.1 then d ⟨u.1.1 - 1, by omega⟩ else 0) := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let S_hi : Finset (Fin (k + 1) × MixedRadixLabel d) :=
    if h : u.1.1 < k then
      (Finset.univ.filter fun b : MixedRadixLabel d =>
        ∀ j : Fin k, j ≠ ⟨u.1.1, h⟩ → u.2 j = b j).image fun b => (⟨u.1.1 + 1, by omega⟩, b)
    else ∅
  let S_lo : Finset (Fin (k + 1) × MixedRadixLabel d) :=
    if h : 0 < u.1.1 then
      (Finset.univ.filter fun b : MixedRadixLabel d =>
        ∀ j : Fin k, j ≠ ⟨u.1.1 - 1, by omega⟩ → u.2 j = b j).image fun b =>
          (⟨u.1.1 - 1, by omega⟩, b)
    else ∅
  have hsub : (mixedRadixButterfly d).neighborFinset u ⊆ S_hi ∪ S_lo := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    rcases hv with ⟨hstep, hagree⟩ | ⟨hstep, hagree⟩
    · have hlt : u.1.1 < k := by omega
      refine Finset.mem_union_left _ ?_
      simp only [S_hi, dite_eq_left hlt, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨v.2, fun j hj => hagree j (fun h => hj (Fin.ext h)), ?_⟩
      exact Prod.ext (Fin.ext (by omega)) rfl
    · have hpos : 0 < u.1.1 := by omega
      refine Finset.mem_union_right _ ?_
      simp only [S_lo, dite_eq_left hpos, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      refine ⟨v.2, fun j hj => (hagree j (fun h => hj (Fin.ext (by dsimp only; omega)))).symm, ?_⟩
      exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
  have hhi_card : S_hi.card ≤ if h : u.1.1 < k then d ⟨u.1.1, h⟩ else 0 := by
    dsimp only [S_hi]
    split_ifs with hlt
    · exact Finset.card_image_le.trans (card_filter_eq_off_coord u.2 ⟨u.1.1, hlt⟩).le
    · simp
  have hlo_card : S_lo.card ≤ if h : 0 < u.1.1 then d ⟨u.1.1 - 1, by omega⟩ else 0 := by
    dsimp only [S_lo]
    split_ifs with hpos
    · exact Finset.card_image_le.trans (card_filter_eq_off_coord u.2 ⟨u.1.1 - 1, by omega⟩).le
    · simp
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hhi_card hlo_card))

/-! ### Copy subgraph $G_x$ and specialized union $G$ (`main.tex:672-702`) -/

/-- Copy subgraph $G_x$ (`main.tex:672-681`): edges of `mixedRadixButterfly d` except those
incident to a layer-`0` or layer-`k` vertex `a` not representing a set containing `x`. -/
def setCopyGraph {N X k : ℕ} (inst : SetIntersectionInstance N X) (d : Fin k → ℕ)
    (ι : Fin N ↪ MixedRadixLabel d) (x : Fin X) :
    SimpleGraph (Fin (k + 1) × MixedRadixLabel d) where
  Adj u v :=
    (mixedRadixButterfly d).Adj u v ∧
    (u.1 = 0 ∨ u.1 = Fin.last k → ∃ i : Fin N, ι i = u.2 ∧ x ∈ inst i) ∧
    (v.1 = 0 ∨ v.1 = Fin.last k → ∃ i : Fin N, ι i = v.2 ∧ x ∈ inst i)
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun _ ⟨h1, _, _⟩ => (mixedRadixButterfly d).ne_of_adj h1 rfl⟩

/-- If `x ∈ S_i ∩ S_j`, then `setCopyGraph inst d ι x` has a length-`k` walk from `(0, ι i)` to
`(Fin.last k, ι j)` (`main.tex:680`). -/
theorem setCopyGraph_exists_path_length_k {N X k : ℕ} (_hk : 1 ≤ k)
    (inst : SetIntersectionInstance N X) (d : Fin k → ℕ) (ι : Fin N ↪ MixedRadixLabel d)
    {x : Fin X} {i j : Fin N} (hi : x ∈ inst i) (hj : x ∈ inst j) :
    ∃ p : (setCopyGraph inst d ι x).Walk (0, ι i) (Fin.last k, ι j), p.length = k := by
  let a := ι i
  let b := ι j
  let lbl : ℕ → MixedRadixLabel d := fun r m => if m.1 < r then b m else a m
  have hwalk : ∀ (r : ℕ) (hr : r ≤ k),
      ∃ q : (setCopyGraph inst d ι x).Walk (⟨r, by omega⟩, lbl r) (Fin.last k, b),
        q.length = k - r := by
    intro r
    induction hm : k - r generalizing r with
    | zero =>
      intro hr
      have hrk : r = k := by omega
      have heq : ((⟨r, by omega⟩, lbl r) : Fin (k + 1) × MixedRadixLabel d) =
          (Fin.last k, b) := by
        apply Prod.ext
        · exact Fin.ext hrk
        · funext m; simp [lbl, show m.1 < r by omega]
      exact ⟨heq ▸ SimpleGraph.Walk.nil, walk_length_cast_right heq SimpleGraph.Walk.nil⟩
    | succ m ih =>
      intro hr
      obtain ⟨rest, hrest⟩ := ih (r + 1) (by omega) (by omega)
      have hadj : (setCopyGraph inst d ι x).Adj
          (⟨r, by omega⟩, lbl r) (⟨r + 1, by omega⟩, lbl (r + 1)) := by
        refine ⟨Or.inl ⟨rfl, fun q hq => by
            dsimp only at hq
            have hiff : q.1 < r ↔ q.1 < r + 1 := by omega
            simp only [lbl, hiff]⟩, ?_, ?_⟩
        · rintro (hr0 | hrk)
          · have hr_zero : r = 0 := by simpa using congrArg Fin.val hr0
            exact ⟨i, by funext q; simp [lbl, hr_zero, a], hi⟩
          · have : r = k := by simpa using congrArg Fin.val hrk
            omega
        · rintro (hr0 | hrk)
          · have : r + 1 = 0 := by simpa using congrArg Fin.val hr0
            omega
          · have : r + 1 = k := by simpa using congrArg Fin.val hrk
            exact ⟨j, by funext q; simp [lbl, show q.1 < r + 1 by omega, b], hj⟩
      exact ⟨SimpleGraph.Walk.cons hadj rest, by simp [hrest]⟩
  obtain ⟨p, hp⟩ := hwalk 0 (Nat.zero_le k)
  have h0 : ((⟨0, by omega⟩, lbl 0) : Fin (k + 1) × MixedRadixLabel d) = (0, a) := by
    apply Prod.ext
    · rfl
    · funext q; simp [lbl]
  exact ⟨h0 ▸ p, (walk_length_cast_left h0 p).trans (by simpa using hp)⟩

/-- Vertices of the specialized union graph $G$ (`main.tex:684-693`): shared outer layers `left`
(layer `0`) and `right` (layer `k`), and disjoint inner layers `mid t x a` (`1 ≤ t + 1 ≤ k - 1`)
for each `x : Fin X`. -/
inductive UnionVert (k : ℕ) (d : Fin k → ℕ) (X : ℕ) : Type where
  | left (a : MixedRadixLabel d)
  | right (a : MixedRadixLabel d)
  | mid (t : Fin (k - 1)) (x : Fin X) (a : MixedRadixLabel d)
  deriving DecidableEq

instance {k : ℕ} {d : Fin k → ℕ} {X : ℕ} : Fintype (UnionVert k d X) :=
  Fintype.ofEquiv
    (MixedRadixLabel d ⊕ MixedRadixLabel d ⊕ (Fin (k - 1) × Fin X × MixedRadixLabel d))
    { toFun := fun
        | .inl a => .left a
        | .inr (.inl a) => .right a
        | .inr (.inr (t, x, a)) => .mid t x a
      invFun := fun
        | .left a => .inl a
        | .right a => .inr (.inl a)
        | .mid t x a => .inr (.inr (t, x, a))
      left_inv := fun s => by rcases s with a | a | ⟨t, x, a⟩ <;> rfl
      right_inv := fun v => by cases v <;> rfl }

theorem card_unionVert {k : ℕ} (d : Fin k → ℕ) (X : ℕ) :
    Fintype.card (UnionVert k d X) = (2 + (k - 1) * X) * (∏ i : Fin k, d i) := by
  let e : UnionVert k d X ≃
      (MixedRadixLabel d ⊕ MixedRadixLabel d ⊕ (Fin (k - 1) × Fin X × MixedRadixLabel d)) :=
    { toFun := fun
        | .left a => .inl a
        | .right a => .inr (.inl a)
        | .mid t x a => .inr (.inr (t, x, a))
      invFun := fun
        | .inl a => .left a
        | .inr (.inl a) => .right a
        | .inr (.inr (t, x, a)) => .mid t x a
      left_inv := fun v => by cases v <;> rfl
      right_inv := fun s => by rcases s with a | a | ⟨t, x, a⟩ <;> rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_mixedRadixLabel]
  ring

/-- Layer index of a vertex in `UnionVert k d X`: `left ↦ 0`, `mid t _ _ ↦ t + 1`, `right ↦ k`. -/
def unionLayer {k : ℕ} {d : Fin k → ℕ} {X : ℕ} : UnionVert k d X → ℕ
  | .left _ => 0
  | .right _ => k
  | .mid t _ _ => t.1 + 1

/-- Directed edge predicate from a lower layer to the next layer in `setUnionGraph`. -/
private def unionStep {N X k : ℕ} (inst : SetIntersectionInstance N X) (d : Fin k → ℕ)
    (ι : Fin N ↪ MixedRadixLabel d) : UnionVert k d X → UnionVert k d X → Prop
  | .left a, .mid t x b =>
      t.1 = 0 ∧ (∃ i : Fin N, ι i = a ∧ x ∈ inst i) ∧ ∀ j : Fin k, j.1 ≠ 0 → a j = b j
  | .mid t₁ x₁ a, .mid t₂ x₂ b =>
      x₁ = x₂ ∧ t₁.1 + 1 = t₂.1 ∧ ∀ j : Fin k, j.1 ≠ t₁.1 + 1 → a j = b j
  | .mid t x a, .right b =>
      t.1 + 2 = k ∧ (∃ j : Fin N, ι j = b ∧ x ∈ inst j) ∧ ∀ m : Fin k, m.1 ≠ k - 1 → a m = b m
  | _, _ => False

/-- Specialized union graph $G$ (`main.tex:684-693`) for `k ≥ 2`. -/
def setUnionGraph {N X k : ℕ} (inst : SetIntersectionInstance N X) (d : Fin k → ℕ)
    (ι : Fin N ↪ MixedRadixLabel d) : SimpleGraph (UnionVert k d X) where
  Adj u v := unionStep inst d ι u v ∨ unionStep inst d ι v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with h | h <;> cases u <;> simp only [unionStep] at h
    all_goals omega⟩

private theorem unionLayer_adj {N X k : ℕ} (inst : SetIntersectionInstance N X) (d : Fin k → ℕ)
    (ι : Fin N ↪ MixedRadixLabel d) (u v : UnionVert k d X)
    (h : (setUnionGraph inst d ι).Adj u v) :
    unionLayer u + 1 = unionLayer v ∨ unionLayer v + 1 = unionLayer u := by
  have hstep : ∀ a b, unionStep inst d ι a b → unionLayer a + 1 = unionLayer b := by
    intro a b hab
    cases a <;> cases b <;> simp only [unionStep] at hab
    · simp only [unionLayer]; omega
    · simp only [unionLayer]; omega
    · simp only [unionLayer]; omega
  rcases h with h1 | h2
  · exact Or.inl (hstep u v h1)
  · exact Or.inr (hstep v u h2)

/-- If `S_i ∩ S_j ≠ ∅`, then `d_G(v_i, u_j) = k` in `setUnionGraph` (`main.tex:695`). -/
theorem setUnionGraph_edist_eq_k {N X k : ℕ} (hk : 2 ≤ k) (inst : SetIntersectionInstance N X)
    (d : Fin k → ℕ) (ι : Fin N ↪ MixedRadixLabel d) {i j : Fin N}
    (hne : (inst i ∩ inst j).Nonempty) :
    (setUnionGraph inst d ι).edist (.left (ι i)) (.right (ι j)) = (k : ℕ∞) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hx
  let a := ι i
  let b := ι j
  let lbl : ℕ → MixedRadixLabel d := fun r m => if m.1 < r then b m else a m
  -- Build walk from `mid t x (lbl (t + 1))` to `right b` of length `k - 1 - t`.
  have hmid_walk : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ k - 1),
      ∃ p : (setUnionGraph inst d ι).Walk (.mid ⟨r - 1, by omega⟩ x (lbl r)) (.right b),
        p.length = k - r := by
    intro r
    induction hm : k - 1 - r generalizing r with
    | zero =>
      intro hr1 hrk
      have hr_eq : r = k - 1 := by omega
      have hadj : (setUnionGraph inst d ι).Adj (.mid ⟨r - 1, by omega⟩ x (lbl r)) (.right b) :=
        Or.inl ⟨by dsimp only; omega, ⟨j, rfl, hj⟩, fun m hm => by
          have : m.1 < r := by omega
          simp [lbl, this]⟩
      exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp; omega⟩
    | succ m ih =>
      intro hr1 hrk
      have hnext : r + 1 ≤ k - 1 := by omega
      obtain ⟨rest, hrest⟩ := ih (r + 1) (by omega) (by omega) hnext
      have hadj : (setUnionGraph inst d ι).Adj
          (.mid ⟨r - 1, by omega⟩ x (lbl r)) (.mid ⟨r, by omega⟩ x (lbl (r + 1))) :=
        Or.inl ⟨rfl, by dsimp only; omega, fun q hq => by
          dsimp only at hq
          have hiff : q.1 < r ↔ q.1 < r + 1 := by omega
          simp only [lbl, hiff]⟩
      refine ⟨SimpleGraph.Walk.cons hadj rest, ?_⟩
      simp only [SimpleGraph.Walk.length_cons]
      omega
  obtain ⟨pMid, hpMid⟩ := hmid_walk 1 le_rfl (by omega)
  have hfirst : (setUnionGraph inst d ι).Adj (.left a) (.mid ⟨0, by omega⟩ x (lbl 1)) :=
    Or.inl ⟨rfl, ⟨i, rfl, hi⟩, fun m hm => by
      have : ¬ m.1 < 1 := by omega
      simp [lbl, this]⟩
  let pFull : (setUnionGraph inst d ι).Walk (.left a) (.right b) :=
    SimpleGraph.Walk.cons hfirst pMid
  have hlen : pFull.length = k := by simp [pFull, hpMid]; omega
  refine le_antisymm ?_ ?_
  · calc (setUnionGraph inst d ι).edist (.left a) (.right b)
        ≤ (pFull.length : ℕ∞) := SimpleGraph.edist_le pFull
      _ = (k : ℕ∞) := by rw [hlen]
  · refine le_edist_of_forall_walk_length fun q => ?_
    have hL := layered_walk_length_ge_and_parity unionLayer (unionLayer_adj inst d ι) q
    simpa [unionLayer] using hL.1

/-- If `S_i ∩ S_j = ∅`, then `d_G(v_i, u_j) ≥ k + 2` in `setUnionGraph` (`main.tex:696-701`). -/
theorem setUnionGraph_edist_ge_k_add_two {N X k : ℕ} (hk : 2 ≤ k)
    (inst : SetIntersectionInstance N X) (d : Fin k → ℕ) (ι : Fin N ↪ MixedRadixLabel d)
    {i j : Fin N} (hdisj : ¬ (inst i ∩ inst j).Nonempty) :
    ((k + 2 : ℕ) : ℕ∞) ≤ (setUnionGraph inst d ι).edist (.left (ι i)) (.right (ι j)) := by
  refine le_edist_of_forall_walk_length fun p => ?_
  have hL := layered_walk_length_ge_and_parity unionLayer (unionLayer_adj inst d ι) p
  simp only [unionLayer, zero_add] at hL
  by_contra hlt
  have hlen : p.length = k := by omega
  have hgetL := layered_walk_getVert_layer_eq unionLayer (unionLayer_adj inst d ι) p
    (by simp [unionLayer, hlen])
  -- Extract the copy index `x` at step 1 and show it persists through step `k - 1`.
  have hstep_adj : ∀ r (hr : r < p.length),
      unionStep inst d ι (p.getVert r) (p.getVert (r + 1)) := by
    intro r hr
    have hadj : (setUnionGraph inst d ι).Adj (p.getVert r) (p.getVert (r + 1)) :=
      p.adj_getVert_succ hr
    have hrL : unionLayer (p.getVert r) = r := by simpa [unionLayer] using hgetL r (by omega)
    have hr1L : unionLayer (p.getVert (r + 1)) = r + 1 := by
      simpa [unionLayer] using hgetL (r + 1) (by omega)
    rcases hadj with h1 | h2
    · exact h1
    · exfalso
      have hback : unionLayer (p.getVert (r + 1)) + 1 = unionLayer (p.getVert r) := by
        cases h0 : p.getVert (r + 1) <;> cases h1 : p.getVert r <;>
          rw [h0, h1] at h2 <;> simp only [unionStep] at h2 <;>
          simp only [unionLayer] <;> omega
      omega
  have hfirst := hstep_adj 0 (by omega)
  have hv0 : p.getVert 0 = .left (ι i) := by simp
  rw [hv0] at hfirst
  cases hv1 : p.getVert 1 with
  | left _ => rw [hv1] at hfirst; simp [unionStep] at hfirst
  | right _ => rw [hv1] at hfirst; simp [unionStep] at hfirst
  | mid t₁ x b₁ =>
    rw [hv1] at hfirst
    obtain ⟨_, ⟨i', hi'Eq, hx_i'⟩, _⟩ := hfirst
    have hi_eq : i' = i := ι.injective hi'Eq
    have hx_i : x ∈ inst i := hi_eq ▸ hx_i'
    -- Show by induction on `r` (`1 ≤ r ≤ k - 1`) that `p.getVert r` is `.mid _ x _`.
    have hcopy : ∀ r, 1 ≤ r → r ≤ k - 1 → ∃ t b, p.getVert r = .mid t x b := by
      intro r hr1 hrk
      induction r with
      | zero => omega
      | succ r ih =>
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · exact ⟨t₁, b₁, hv1⟩
        · obtain ⟨t', b', hprev⟩ := ih hr_pos (by omega)
          have hst := hstep_adj r (by omega)
          rw [hprev] at hst
          cases hv : p.getVert (r + 1) with
          | left _ => rw [hv] at hst; simp [unionStep] at hst
          | right _ =>
            have hLr := hgetL (r + 1) (by omega)
            rw [hv] at hLr
            simp only [unionLayer, zero_add] at hLr
            omega
          | mid t'' x'' b'' =>
            rw [hv] at hst
            exact ⟨t'', b'', by rw [← hst.1]⟩
    obtain ⟨tLast, bLast, hvLast⟩ := hcopy (k - 1) (by omega) le_rfl
    have hlast := hstep_adj (k - 1) (by omega)
    have hvk : p.getVert (k - 1 + 1) = .right (ι j) := by
      have : k - 1 + 1 = p.length := by omega
      rw [this, SimpleGraph.Walk.getVert_length]
    rw [hvLast, hvk] at hlast
    obtain ⟨_, ⟨j', hj'Eq, hx_j'⟩, _⟩ := hlast
    have hj_eq : j' = j := ι.injective hj'Eq
    have hx_j : x ∈ inst j := hj_eq ▸ hx_j'
    exact hdisj ⟨x, Finset.mem_inter.mpr ⟨hx_i, hx_j⟩⟩

/-- Degree bound for every vertex in `setUnionGraph`:
outer vertices have degree `≤ X * d 0` / `≤ X * d (k - 1)`, and inner vertices `mid t` have degree
`≤ d t + d (t + 1)` (`main.tex:681, 692`). -/
theorem setUnionGraph_degree_le {N X k : ℕ} (hk : 2 ≤ k) (inst : SetIntersectionInstance N X)
    (d : Fin k → ℕ) (ι : Fin N ↪ MixedRadixLabel d)
    [DecidableRel (setUnionGraph inst d ι).Adj] (u : UnionVert k d X) :
    (setUnionGraph inst d ι).degree u ≤
      match u with
      | .left _ => X * d ⟨0, by omega⟩
      | .right _ => X * d ⟨k - 1, by omega⟩
      | .mid t _ _ => d ⟨t.1, by omega⟩ + d ⟨t.1 + 1, by omega⟩ := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  cases u with
  | left a =>
    let S := (Finset.univ : Finset (Fin X)) ×ˢ
      (Finset.univ.filter fun b : MixedRadixLabel d =>
        ∀ j : Fin k, j ≠ ⟨0, by omega⟩ → a j = b j)
    let f : Fin X × MixedRadixLabel d → UnionVert k d X := fun p => .mid ⟨0, by omega⟩ p.1 p.2
    have hsub : (setUnionGraph inst d ι).neighborFinset (.left a) ⊆ S.image f := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hv with h1 | h2
      · cases v with
        | left _ => simp [unionStep] at h1
        | right _ => simp [unionStep] at h1
        | mid t x b =>
          obtain ⟨ht0, _, hagree⟩ := h1
          refine Finset.mem_image.mpr ⟨(x, b), Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj =>
              hagree j (fun h => hj (Fin.ext h))⟩⟩, ?_⟩
          simp only [f]
          congr 1
          exact Fin.ext ht0.symm
      · cases v <;> simp [unionStep] at h2
    calc ((setUnionGraph inst d ι).neighborFinset (.left a)).card
        ≤ (S.image f).card := Finset.card_le_card hsub
      _ ≤ S.card := Finset.card_image_le
      _ = X * d ⟨0, by omega⟩ := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_filter_eq_off_coord]
  | right b =>
    let S := (Finset.univ : Finset (Fin X)) ×ˢ
      (Finset.univ.filter fun a : MixedRadixLabel d =>
        ∀ j : Fin k, j ≠ ⟨k - 1, by omega⟩ → b j = a j)
    let f : Fin X × MixedRadixLabel d → UnionVert k d X := fun p => .mid ⟨k - 2, by omega⟩ p.1 p.2
    have hsub : (setUnionGraph inst d ι).neighborFinset (.right b) ⊆ S.image f := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hv with h1 | h2
      · cases v <;> simp [unionStep] at h1
      · cases v with
        | left _ => simp [unionStep] at h2
        | right _ => simp [unionStep] at h2
        | mid t x a =>
          obtain ⟨htk, _, hagree⟩ := h2
          refine Finset.mem_image.mpr ⟨(x, a), Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj =>
              (hagree j (fun h => hj (Fin.ext h))).symm⟩⟩, ?_⟩
          simp only [f]
          congr 1
          exact Fin.ext (by dsimp only; omega)
    calc ((setUnionGraph inst d ι).neighborFinset (.right b)).card
        ≤ (S.image f).card := Finset.card_le_card hsub
      _ ≤ S.card := Finset.card_image_le
      _ = X * d ⟨k - 1, by omega⟩ := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_filter_eq_off_coord]
  | mid t x a =>
    let Slo : Finset (UnionVert k d X) :=
      if h0 : t.1 = 0 then
        (Finset.univ.filter fun b : MixedRadixLabel d =>
          ∀ j : Fin k, j ≠ ⟨0, by omega⟩ → a j = b j).image .left
      else
        (Finset.univ.filter fun b : MixedRadixLabel d =>
          ∀ j : Fin k, j ≠ ⟨t.1, by omega⟩ → a j = b j).image fun b =>
            .mid ⟨t.1 - 1, by omega⟩ x b
    let Shi : Finset (UnionVert k d X) :=
      if hk2 : t.1 + 2 = k then
        (Finset.univ.filter fun b : MixedRadixLabel d =>
          ∀ j : Fin k, j ≠ ⟨k - 1, by omega⟩ → a j = b j).image .right
      else
        (Finset.univ.filter fun b : MixedRadixLabel d =>
          ∀ j : Fin k, j ≠ ⟨t.1 + 1, by omega⟩ → a j = b j).image fun b =>
            .mid ⟨t.1 + 1, by omega⟩ x b
    have hsub : (setUnionGraph inst d ι).neighborFinset (.mid t x a) ⊆ Slo ∪ Shi := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hv with h1 | h2
      · cases v with
        | left _ => simp [unionStep] at h1
        | right b =>
          obtain ⟨htk, _, hagree⟩ := h1
          refine Finset.mem_union_right _ ?_
          simp only [Shi, dite_eq_left htk, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨b, fun j hj => hagree j (fun h => hj (Fin.ext h)), rfl⟩
        | mid t₂ x₂ b =>
          obtain ⟨rfl, ht12, hagree⟩ := h1
          have hne : t.1 + 2 ≠ k := by omega
          refine Finset.mem_union_right _ ?_
          simp only [Shi, dite_eq_right hne, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨b, fun j hj => hagree j (fun h => hj (Fin.ext h)), by congr 1; exact Fin.ext ht12⟩
      · cases v with
        | left b =>
          obtain ⟨ht0, _, hagree⟩ := h2
          refine Finset.mem_union_left _ ?_
          simp only [Slo, dite_eq_left ht0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨b, fun j hj => (hagree j (fun h => hj (Fin.ext h))).symm, rfl⟩
        | right _ => simp [unionStep] at h2
        | mid t₁ x₁ b =>
          obtain ⟨rfl, ht12, hagree⟩ := h2
          have hne : t.1 ≠ 0 := by omega
          refine Finset.mem_union_left _ ?_
          simp only [Slo, dite_eq_right hne, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and]
          refine ⟨b, fun j hj => (hagree j (fun h => hj (Fin.ext (by dsimp only; omega)))).symm, ?_⟩
          congr 1; exact Fin.ext (by dsimp only; omega)
    have hlo_card : Slo.card ≤ d ⟨t.1, by omega⟩ := by
      dsimp only [Slo]
      split_ifs with h0
      · have : d ⟨0, by omega⟩ = d ⟨t.1, by omega⟩ := by congr 1; exact Fin.ext h0.symm
        rw [← this]
        exact Finset.card_image_le.trans (card_filter_eq_off_coord a ⟨0, by omega⟩).le
      · exact Finset.card_image_le.trans (card_filter_eq_off_coord a ⟨t.1, by omega⟩).le
    have hhi_card : Shi.card ≤ d ⟨t.1 + 1, by omega⟩ := by
      dsimp only [Shi]
      split_ifs with hk2
      · have : d ⟨k - 1, by omega⟩ = d ⟨t.1 + 1, by omega⟩ := by
          congr 1; exact Fin.ext (by dsimp only; omega)
        rw [← this]
        exact Finset.card_image_le.trans (card_filter_eq_off_coord a ⟨k - 1, by omega⟩).le
      · exact Finset.card_image_le.trans (card_filter_eq_off_coord a ⟨t.1 + 1, by omega⟩).le
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hlo_card hhi_card))

/-! ### Endpoint-tree butterfly gadget for high `k` (`N^{1/k} < |X|`) -/

/-- Vertices of the endpoint-tree butterfly graph `treeButterflyGraph`:
- `leftTree a lvl code`: depth-`h` binary tree rooted at `leftTree a 0 0` (layer `lvl < h`),
- `bfly t x a`: `X` disjoint copies of the `(k' + 1)`-layer butterfly (layer `h + t`),
- `rightTree a lvl code`: depth-`h` binary tree rooted at `rightTree a 0 0` (layer `2h + k' - lvl`).
All tree nodes have degree `≤ 3`, eliminating the `|X|` factor from the maximum degree. -/
inductive TreeBflyVert (h k' : ℕ) (d : Fin k' → ℕ) (X : ℕ) : Type where
  | leftTree (a : MixedRadixLabel d) (lvl : Fin h) (code : Fin (2 ^ lvl.1))
  | bfly (t : Fin (k' + 1)) (x : Fin X) (a : MixedRadixLabel d)
  | rightTree (a : MixedRadixLabel d) (lvl : Fin h) (code : Fin (2 ^ lvl.1))
  deriving DecidableEq

/-- Equivalence decomposing `TreeBflyVert` into a sum of products/sigmas. -/
def treeBflyEquiv (h k' : ℕ) (d : Fin k' → ℕ) (X : ℕ) :
    TreeBflyVert h k' d X ≃
      ((MixedRadixLabel d × Σ lvl : Fin h, Fin (2 ^ lvl.1)) ⊕
       (Fin (k' + 1) × Fin X × MixedRadixLabel d) ⊕
       (MixedRadixLabel d × Σ lvl : Fin h, Fin (2 ^ lvl.1))) where
  toFun
    | .leftTree a lvl code => .inl (a, ⟨lvl, code⟩)
    | .bfly t x a => .inr (.inl (t, x, a))
    | .rightTree a lvl code => .inr (.inr (a, ⟨lvl, code⟩))
  invFun
    | .inl (a, ⟨lvl, code⟩) => .leftTree a lvl code
    | .inr (.inl (t, x, a)) => .bfly t x a
    | .inr (.inr (a, ⟨lvl, code⟩)) => .rightTree a lvl code
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨a, ⟨lvl, code⟩⟩ | ⟨t, x, a⟩ | ⟨a, ⟨lvl, code⟩⟩ <;> rfl

instance {h k' : ℕ} {d : Fin k' → ℕ} {X : ℕ} : Fintype (TreeBflyVert h k' d X) :=
  Fintype.ofEquiv _ (treeBflyEquiv h k' d X).symm

theorem card_treeBflyVert {h k' : ℕ} (d : Fin k' → ℕ) (X : ℕ) :
    Fintype.card (TreeBflyVert h k' d X) ≤
      (2 * 2 ^ h + (k' + 1) * X) * (∏ i : Fin k', d i) := by
  rw [Fintype.card_congr (treeBflyEquiv h k' d X)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin,
    card_mixedRadixLabel]
  have hgeom : ∑ lvl : Fin h, 2 ^ lvl.1 ≤ 2 ^ h := by
    have hsum : ∑ i ∈ Finset.range h, 2 ^ i + 1 = 2 ^ h := by
      induction h with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Nat.pow_succ]
        omega
    have heq : ∑ lvl : Fin h, 2 ^ lvl.1 = ∑ i ∈ Finset.range h, 2 ^ i :=
      Fin.sum_univ_eq_sum_range _ h
    rw [heq]
    omega
  have hmul : (∏ i : Fin k', d i) * ∑ lvl : Fin h, 2 ^ lvl.1 ≤ (∏ i : Fin k', d i) * 2 ^ h :=
    Nat.mul_le_mul_left _ hgeom
  linarith

/-- Layer index in `TreeBflyVert h k' d X` (total layers `0 .. 2 * h + k'`). -/
def treeBflyLayer {h k' : ℕ} {d : Fin k' → ℕ} {X : ℕ} : TreeBflyVert h k' d X → ℕ
  | .leftTree _ lvl _ => lvl.1
  | .bfly t _ _ => h + t.1
  | .rightTree _ lvl _ => 2 * h + k' - lvl.1

private def treeBflyStep {N X h k' : ℕ} (inst : SetIntersectionInstance N X) (d : Fin k' → ℕ)
    (ι : Fin N ↪ MixedRadixLabel d) : TreeBflyVert h k' d X → TreeBflyVert h k' d X → Prop
  | .leftTree a₁ lvl₁ c₁, .leftTree a₂ lvl₂ c₂ =>
      a₁ = a₂ ∧ lvl₁.1 + 1 = lvl₂.1 ∧ c₂.1 / 2 = c₁.1
  | .leftTree a₁ lvl₁ c₁, .bfly t x a₂ =>
      a₁ = a₂ ∧ lvl₁.1 + 1 = h ∧ t.1 = 0 ∧ x.1 / 2 = c₁.1
  | .bfly t₁ x₁ a₁, .bfly t₂ x₂ a₂ =>
      x₁ = x₂ ∧ t₁.1 + 1 = t₂.1 ∧ (setCopyGraph inst d ι x₁).Adj (t₁, a₁) (t₂, a₂)
  | .bfly t x a₁, .rightTree a₂ lvl₂ c₂ =>
      a₁ = a₂ ∧ t.1 = k' ∧ lvl₂.1 + 1 = h ∧ x.1 / 2 = c₂.1
  | .rightTree a₁ lvl₁ c₁, .rightTree a₂ lvl₂ c₂ =>
      a₁ = a₂ ∧ lvl₂.1 + 1 = lvl₁.1 ∧ c₁.1 / 2 = c₂.1
  | _, _ => False

/-- Endpoint-tree butterfly graph for `h ≥ 1`, `X ≤ 2 ^ h`, `k' ≥ 2`. -/
def treeButterflyGraph {N X h k' : ℕ} (inst : SetIntersectionInstance N X) (d : Fin k' → ℕ)
    (ι : Fin N ↪ MixedRadixLabel d) : SimpleGraph (TreeBflyVert h k' d X) where
  Adj u v := treeBflyStep inst d ι u v ∨ treeBflyStep inst d ι v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with h | h <;> cases u <;> simp only [treeBflyStep] at h
    all_goals omega⟩

private theorem treeBflyLayer_adj {N X h k' : ℕ} (inst : SetIntersectionInstance N X)
    (d : Fin k' → ℕ) (ι : Fin N ↪ MixedRadixLabel d) (u v : TreeBflyVert h k' d X)
    (hadj : (treeButterflyGraph inst d ι).Adj u v) :
    treeBflyLayer u + 1 = treeBflyLayer v ∨ treeBflyLayer v + 1 = treeBflyLayer u := by
  have hstep : ∀ a b : TreeBflyVert h k' d X,
      treeBflyStep inst d ι a b → treeBflyLayer a + 1 = treeBflyLayer b := by
    intro a b hab
    cases a <;> cases b <;> simp only [treeBflyStep] at hab
    · simp only [treeBflyLayer]; omega
    · simp only [treeBflyLayer]; omega
    · simp only [treeBflyLayer]; omega
    · simp only [treeBflyLayer]; omega
    · simp only [treeBflyLayer]; omega
  rcases hadj with h1 | h2
  · exact Or.inl (hstep u v h1)
  · exact Or.inr (hstep v u h2)

/-- Root of the left binary tree at label `a`. -/
def treeLeftRoot {h k' : ℕ} (hh : 1 ≤ h) {d : Fin k' → ℕ} {X : ℕ} (a : MixedRadixLabel d) :
    TreeBflyVert h k' d X :=
  .leftTree a ⟨0, hh⟩ ⟨0, by simp⟩

/-- Root of the right binary tree at label `a`. -/
def treeRightRoot {h k' : ℕ} (hh : 1 ≤ h) {d : Fin k' → ℕ} {X : ℕ} (a : MixedRadixLabel d) :
    TreeBflyVert h k' d X :=
  .rightTree a ⟨0, hh⟩ ⟨0, by simp⟩

/-- Existence of a length-`h - lvl` walk down the left binary tree to `.bfly 0 x a`. -/
private theorem exists_leftTreeWalk {N X h k' : ℕ} (inst : SetIntersectionInstance N X)
    (d : Fin k' → ℕ) (ι : Fin N ↪ MixedRadixLabel d) (a : MixedRadixLabel d) (x : Fin X)
    (hX : X ≤ 2 ^ h) :
    ∀ (lvl : ℕ) (hlvl : lvl < h),
      ∃ p : (treeButterflyGraph (h := h) inst d ι).Walk
        (.leftTree a ⟨lvl, hlvl⟩ ⟨x.1 / 2 ^ (h - lvl), by
          have hx : x.1 < 2 ^ h := lt_of_lt_of_le x.2 hX
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
            Nat.add_sub_of_le hlvl.le]
          exact hx⟩)
        (.bfly 0 x a), p.length = h - lvl := by
  intro lvl
  induction hm : h - 1 - lvl generalizing lvl with
  | zero =>
    intro hlvl
    have heq : lvl + 1 = h := by omega
    have hsub : h - lvl = 1 := by omega
    have hdiv : x.1 / 2 = x.1 / 2 ^ (h - lvl) := by rw [hsub, pow_one]
    have hadj : (treeButterflyGraph (h := h) inst d ι).Adj
        (.leftTree a ⟨lvl, hlvl⟩ ⟨x.1 / 2 ^ (h - lvl), by
          have hx : x.1 < 2 ^ h := lt_of_lt_of_le x.2 hX
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
            Nat.add_sub_of_le hlvl.le]
          exact hx⟩)
        (.bfly 0 x a) :=
      Or.inl ⟨rfl, heq, rfl, hdiv⟩
    exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp; omega⟩
  | succ m ih =>
    intro hlvl
    have hnext : lvl + 1 < h := by omega
    obtain ⟨rest, hrest⟩ := ih (lvl + 1) (by omega) hnext
    let c0 : Fin (2 ^ lvl) := ⟨x.1 / 2 ^ (h - lvl), by
      have hx : x.1 < 2 ^ h := lt_of_lt_of_le x.2 hX
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_of_le hlvl.le]
      exact hx⟩
    let c1 : Fin (2 ^ (lvl + 1)) := ⟨x.1 / 2 ^ (h - (lvl + 1)), by
      have hx : x.1 < 2 ^ h := lt_of_lt_of_le x.2 hX
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_of_le hnext.le]
      exact hx⟩
    have hdiv : c1.1 / 2 = c0.1 := by
      dsimp only [c0, c1]
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      congr 2
      omega
    have hadj : (treeButterflyGraph (h := h) inst d ι).Adj
        (.leftTree a ⟨lvl, hlvl⟩ c0) (.leftTree a ⟨lvl + 1, hnext⟩ c1) :=
      Or.inl ⟨rfl, rfl, hdiv⟩
    exact ⟨SimpleGraph.Walk.cons hadj rest, by simp [hrest]; omega⟩

/-- Existence of a length-`lvl` walk up the right binary tree to `treeRightRoot`. -/
private theorem exists_rightTreeWalk {N X h k' : ℕ} (inst : SetIntersectionInstance N X)
    (d : Fin k' → ℕ) (ι : Fin N ↪ MixedRadixLabel d) (a : MixedRadixLabel d) (x : Fin X)
    (hX : X ≤ 2 ^ h) :
    ∀ (lvl : ℕ) (hlvl : lvl < h),
      ∃ p : (treeButterflyGraph (h := h) inst d ι).Walk
        (.rightTree a ⟨lvl, hlvl⟩ ⟨x.1 / 2 ^ (h - lvl), by
          have hx : x.1 < 2 ^ h := lt_of_lt_of_le x.2 hX
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
            Nat.add_sub_of_le hlvl.le]
          exact hx⟩)
        (treeRightRoot (by omega) a), p.length = lvl := by
  intro lvl
  induction lvl with
  | zero =>
    intro hlvl
    have h0 : x.1 / 2 ^ (h - 0) = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le x.2 hX)
    have heq : (TreeBflyVert.rightTree (h := h) (k' := k') (X := X) a ⟨0, hlvl⟩
        ⟨x.1 / 2 ^ (h - 0), by
          have hx : x.1 < 2 ^ h := lt_of_lt_of_le x.2 hX
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
            Nat.add_sub_of_le (Nat.zero_le h)]
          exact hx⟩) = treeRightRoot (by omega) a := by
      dsimp only [treeRightRoot]
      congr 1
      exact Fin.ext h0
    exact ⟨heq ▸ SimpleGraph.Walk.nil, walk_length_cast_right heq SimpleGraph.Walk.nil⟩
  | succ lvl ih =>
    intro hlvl
    have hprev : lvl < h := by omega
    obtain ⟨rest, hrest⟩ := ih hprev
    let c1 : Fin (2 ^ (lvl + 1)) := ⟨x.1 / 2 ^ (h - (lvl + 1)), by
      have hx : x.1 < 2 ^ h := lt_of_lt_of_le x.2 hX
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_of_le hlvl.le]
      exact hx⟩
    let c0 : Fin (2 ^ lvl) := ⟨x.1 / 2 ^ (h - lvl), by
      have hx : x.1 < 2 ^ h := lt_of_lt_of_le x.2 hX
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_sub_of_le hprev.le]
      exact hx⟩
    have hdiv : c1.1 / 2 = c0.1 := by
      dsimp only [c0, c1]
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      congr 2; omega
    have hadj : (treeButterflyGraph (h := h) inst d ι).Adj
        (.rightTree a ⟨lvl + 1, hlvl⟩ c1) (.rightTree a ⟨lvl, hprev⟩ c0) :=
      Or.inl ⟨rfl, rfl, hdiv⟩
    exact ⟨SimpleGraph.Walk.cons hadj rest, by simp [hrest]⟩

/-- If `S_i ∩ S_j ≠ ∅`, then `edist (treeLeftRoot (ι i)) (treeRightRoot (ι j)) = 2 * h + k'`. -/
theorem treeButterflyGraph_edist_eq {N X h k' : ℕ} (hh : 1 ≤ h) (hX : X ≤ 2 ^ h) (_hk' : 1 ≤ k')
    (inst : SetIntersectionInstance N X) (d : Fin k' → ℕ) (ι : Fin N ↪ MixedRadixLabel d)
    {i j : Fin N} (hne : (inst i ∩ inst j).Nonempty) :
    (treeButterflyGraph (h := h) inst d ι).edist
      (treeLeftRoot hh (ι i)) (treeRightRoot hh (ι j)) = ((2 * h + k' : ℕ) : ℕ∞) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hx
  let a := ι i
  let b := ι j
  let lbl : ℕ → MixedRadixLabel d := fun r m => if m.1 < r then b m else a m
  have hbfly : ∀ (r : ℕ) (hr : r ≤ k'),
      ∃ p : (treeButterflyGraph (h := h) inst d ι).Walk (.bfly ⟨r, by omega⟩ x (lbl r))
        (.bfly (Fin.last k') x b), p.length = k' - r := by
    intro r
    induction hm : k' - r generalizing r with
    | zero =>
      intro hr
      have hrk : r = k' := by omega
      have heq : (TreeBflyVert.bfly (h := h) ⟨r, by omega⟩ x (lbl r)) =
          .bfly (Fin.last k') x b := by
        congr 1
        · exact Fin.ext hrk
        · funext m; simp [lbl, show m.1 < r by omega]
      exact ⟨heq ▸ SimpleGraph.Walk.nil, walk_length_cast_right heq SimpleGraph.Walk.nil⟩
    | succ m ih =>
      intro hr
      obtain ⟨rest, hrest⟩ := ih (r + 1) (by omega) (by omega)
      have hadj_bfly : (setCopyGraph inst d ι x).Adj
          (⟨r, by omega⟩, lbl r) (⟨r + 1, by omega⟩, lbl (r + 1)) := by
        refine ⟨Or.inl ⟨rfl, fun q hq => by
            dsimp only at hq
            have hiff : q.1 < r ↔ q.1 < r + 1 := by omega
            simp only [lbl, hiff]⟩, ?_, ?_⟩
        · rintro (hr0 | hrk)
          · have hr_zero : r = 0 := by simpa using congrArg Fin.val hr0
            refine ⟨i, ?_, hi⟩
            funext q; simp [lbl, hr_zero, a]
          · have : r = k' := by simpa using congrArg Fin.val hrk
            omega
        · rintro (hr0 | hrk)
          · have : r + 1 = 0 := by simpa using congrArg Fin.val hr0
            omega
          · have : r + 1 = k' := by simpa using congrArg Fin.val hrk
            refine ⟨j, ?_, hj⟩
            funext q; simp [lbl, show q.1 < r + 1 by omega, b]
      have hadj : (treeButterflyGraph (h := h) inst d ι).Adj
          (.bfly ⟨r, by omega⟩ x (lbl r)) (.bfly ⟨r + 1, by omega⟩ x (lbl (r + 1))) :=
        Or.inl ⟨rfl, rfl, hadj_bfly⟩
      exact ⟨SimpleGraph.Walk.cons hadj rest, by simp [hrest]⟩
  obtain ⟨pB, hpB⟩ := hbfly 0 (Nat.zero_le k')
  have hlbl0 : lbl 0 = a := by funext q; simp [lbl]
  have hbfly0 : (TreeBflyVert.bfly (h := h) ⟨0, by omega⟩ x (lbl 0)) = .bfly 0 x a := by
    rw [hlbl0]; rfl
  obtain ⟨pLeft0, hpLeft0⟩ := exists_leftTreeWalk inst d ι a x hX 0 hh
  have hrootL : (TreeBflyVert.leftTree (k' := k') (X := X) a ⟨0, hh⟩
      ⟨x.1 / 2 ^ (h - 0), by
        have hx : x.1 < 2 ^ h := lt_of_lt_of_le x.2 hX
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
          Nat.add_sub_of_le (Nat.zero_le h)]
        exact hx⟩) = treeLeftRoot hh a := by
    dsimp only [treeLeftRoot]
    congr 1
    exact Fin.ext (Nat.div_eq_of_lt (lt_of_lt_of_le x.2 hX))
  let pLeft : (treeButterflyGraph (h := h) inst d ι).Walk (treeLeftRoot hh a) (.bfly 0 x a) :=
    hrootL ▸ pLeft0
  have hpLeft : pLeft.length = h :=
    (walk_length_cast_left hrootL pLeft0).trans (by simpa using hpLeft0)
  obtain ⟨pRightTail, hpRightTail⟩ := exists_rightTreeWalk inst d ι b x hX (h - 1) (by omega)
  have hstepR : (treeButterflyGraph (h := h) inst d ι).Adj (.bfly (Fin.last k') x b)
      (.rightTree b ⟨h - 1, by omega⟩ ⟨x.1 / 2 ^ (h - (h - 1)), by
        have hx : x.1 < 2 ^ h := lt_of_lt_of_le x.2 hX
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
          Nat.add_sub_of_le (by omega)]
        exact hx⟩) :=
    Or.inl ⟨rfl, rfl, by dsimp only; omega, by
      change x.1 / 2 = x.1 / 2 ^ (h - (h - 1))
      rw [show h - (h - 1) = 1 by omega, pow_one]⟩
  let pRight := SimpleGraph.Walk.cons hstepR pRightTail
  have hpRight : pRight.length = h := by
    simp [pRight, hpRightTail]; omega
  let pFull := (pLeft.append (hbfly0 ▸ pB)).append pRight
  have hlen : pFull.length = 2 * h + k' := by
    have hpB' : (hbfly0 ▸ pB).length = k' :=
      (walk_length_cast_left hbfly0 pB).trans (by simpa using hpB)
    rw [show pFull.length = pLeft.length + (hbfly0 ▸ pB).length + pRight.length by simp [pFull],
      hpLeft, hpB', hpRight]
    omega
  refine le_antisymm ?_ ?_
  · calc (treeButterflyGraph (h := h) inst d ι).edist (treeLeftRoot hh a) (treeRightRoot hh b)
        ≤ (pFull.length : ℕ∞) := SimpleGraph.edist_le pFull
      _ = ((2 * h + k' : ℕ) : ℕ∞) := by rw [hlen]
  · refine le_edist_of_forall_walk_length fun q => ?_
    have hL := layered_walk_length_ge_and_parity treeBflyLayer (treeBflyLayer_adj inst d ι) q
    simpa [treeBflyLayer, treeLeftRoot, treeRightRoot] using hL.1

/-- If `S_i ∩ S_j = ∅`, then `edist ≥ 2 * h + k' + 2` in `treeButterflyGraph`. -/
theorem treeButterflyGraph_edist_ge_add_two {N X h k' : ℕ} (hh : 1 ≤ h) (hk' : 1 ≤ k')
    (inst : SetIntersectionInstance N X) (d : Fin k' → ℕ) (ι : Fin N ↪ MixedRadixLabel d)
    {i j : Fin N} (hdisj : ¬ (inst i ∩ inst j).Nonempty) :
    ((2 * h + k' + 2 : ℕ) : ℕ∞) ≤
      (treeButterflyGraph inst d ι).edist (treeLeftRoot hh (ι i)) (treeRightRoot hh (ι j)) := by
  refine le_edist_of_forall_walk_length fun p => ?_
  set L := p.length with hLdef
  have hL := layered_walk_length_ge_and_parity treeBflyLayer (treeBflyLayer_adj inst d ι) p
  rw [← hLdef] at hL
  simp only [treeBflyLayer, treeLeftRoot, treeRightRoot, zero_add, Nat.sub_zero] at hL
  by_contra hlt
  have hL1 : 2 * h + k' ≤ L := hL.1
  have hL3 : L % 2 = (2 * h + k') % 2 := hL.2.2
  have hlt' : L < 2 * h + k' + 2 := Nat.lt_of_not_ge hlt
  have hlen : p.length = 2 * h + k' := by rw [← hLdef]; omega
  have hgetL := layered_walk_getVert_layer_eq treeBflyLayer (treeBflyLayer_adj inst d ι) p
    (by simp only [treeBflyLayer, treeLeftRoot, treeRightRoot, zero_add]; exact hlen.symm)
  have hstep_adj : ∀ r (hr : r < p.length),
      treeBflyStep inst d ι (p.getVert r) (p.getVert (r + 1)) := by
    intro r hr
    have hadj := p.adj_getVert_succ hr
    have hrL : treeBflyLayer (p.getVert r) = r := by
      simpa [treeBflyLayer, treeLeftRoot] using hgetL r (by omega)
    have hr1L : treeBflyLayer (p.getVert (r + 1)) = r + 1 := by
      simpa [treeBflyLayer, treeLeftRoot] using hgetL (r + 1) (by omega)
    rcases hadj with h1 | h2
    · exact h1
    · exfalso
      have hback : treeBflyLayer (p.getVert (r + 1)) + 1 = treeBflyLayer (p.getVert r) := by
        cases h0 : p.getVert (r + 1) <;> cases h1 : p.getVert r <;>
          rw [h0, h1] at h2 <;> simp only [treeBflyStep] at h2 <;>
          simp only [treeBflyLayer] <;> omega
      omega
  -- 1. Left tree keeps label `ι i` through layer `h - 1`.
  have hleft_lbl : ∀ r, r < h → ∃ lvl c, p.getVert r = .leftTree (ι i) lvl c := by
    intro r hr
    induction r with
    | zero =>
      exact ⟨⟨0, hh⟩, ⟨0, by simp⟩,
        by change p.getVert 0 = treeLeftRoot hh (ι i); exact p.getVert_zero⟩
    | succ r ih =>
      obtain ⟨lvl, c, hprev⟩ := ih (by omega)
      have hst := hstep_adj r (by omega)
      rw [hprev] at hst
      cases hv : p.getVert (r + 1) with
      | leftTree a₂ lvl₂ c₂ =>
        rw [hv] at hst
        exact ⟨lvl₂, c₂, by rw [← hst.1]⟩
      | bfly t x a₂ =>
        have hLr := hgetL (r + 1) (by omega)
        rw [hv] at hLr
        simp only [treeBflyLayer, treeLeftRoot, zero_add] at hLr
        omega
      | rightTree _ _ _ => rw [hv] at hst; simp [treeBflyStep] at hst
  -- 2. At layer `h`, vertex is `.bfly 0 x (ι i)` for some `x : Fin X`.
  obtain ⟨lvlH, cH, hvH1⟩ := hleft_lbl (h - 1) (by omega)
  have hstH := hstep_adj (h - 1) (by omega)
  rw [hvH1] at hstH
  cases hvH : p.getVert h with
  | leftTree a₂ lvl₂ c₂ =>
    have hLr := hgetL h (by omega)
    rw [hvH] at hLr
    simp only [treeBflyLayer, treeLeftRoot, zero_add] at hLr
    have := lvl₂.2; omega
  | rightTree _ _ _ =>
    have : h - 1 + 1 = h := by omega
    rw [this, hvH] at hstH; simp [treeBflyStep] at hstH
  | bfly t₀ x a₀ =>
    have hsub : h - 1 + 1 = h := by omega
    rw [hsub, hvH] at hstH
    obtain ⟨ha₀, _, ht₀, _⟩ := hstH
    have ht₀_eq : t₀ = 0 := Fin.ext ht₀
    -- 3. From layer `h` to `h + k'`, copy `x` is preserved; first step forces `x ∈ inst i`,
    --    last step forces `∃ j', ι j' = a_end ∧ x ∈ inst j'`.
    have hbfly_copy : ∀ r (hr : r ≤ k'), ∃ a, p.getVert (h + r) = .bfly ⟨r, by omega⟩ x a := by
      intro r hr
      induction r with
      | zero => exact ⟨a₀, by simpa [ht₀_eq] using hvH⟩
      | succ r ih =>
        obtain ⟨a', hprev⟩ := ih (by omega)
        have hst := hstep_adj (h + r) (by omega)
        rw [hprev] at hst
        have hidx : h + r + 1 = h + (r + 1) := by omega
        rw [hidx] at hst
        cases hv : p.getVert (h + (r + 1)) with
        | leftTree _ _ _ => rw [hv] at hst; simp [treeBflyStep] at hst
        | rightTree a₂ lvl₂ c₂ =>
          rw [hv] at hst
          have htk' := hst.2.1
          dsimp only at htk'
          omega
        | bfly t₂ x₂ a₂ =>
          rw [hv] at hst
          obtain ⟨rx, rt, _⟩ := hst
          refine ⟨a₂, ?_⟩
          rw [← rx]
          congr 1
          exact Fin.ext rt.symm
    have hfirst_bfly := hstep_adj h (by omega)
    rw [hvH] at hfirst_bfly
    obtain ⟨a₁, hvH_succ⟩ := hbfly_copy 1 hk'
    rw [hvH_succ] at hfirst_bfly
    obtain ⟨_, _, _, ha_ok, _⟩ := hfirst_bfly
    obtain ⟨i', hi'Eq, hx_i'⟩ := ha_ok (Or.inl ht₀_eq)
    have hx_i : x ∈ inst i := (ι.injective (hi'Eq.trans ha₀.symm)) ▸ hx_i'
    obtain ⟨aPrev, hvPrev⟩ := hbfly_copy (k' - 1) (by omega)
    obtain ⟨aEnd, hvEnd⟩ := hbfly_copy k' le_rfl
    have hlast_bfly := hstep_adj (h + (k' - 1)) (by omega)
    have hidx_end : h + (k' - 1) + 1 = h + k' := by omega
    rw [hvPrev, hidx_end, hvEnd] at hlast_bfly
    obtain ⟨_, _, _, _, hb_ok⟩ := hlast_bfly
    obtain ⟨j', hj'Eq, hx_j'⟩ := hb_ok (Or.inr rfl)
    -- 4. Right tree preserves label `aEnd` from layer `h + k'` to `2 * h + k'`, so `aEnd = ι j`.
    have hright_lbl : ∀ r, 1 ≤ r → r ≤ h →
        ∃ lvl c, p.getVert (h + k' + r) = .rightTree aEnd lvl c := by
      intro r hr1 hrh
      induction r with
      | zero => omega
      | succ r ih =>
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · have hst := hstep_adj (h + k') (by omega)
          rw [hvEnd] at hst
          cases hv : p.getVert (h + k' + 1) with
          | leftTree _ _ _ => rw [hv] at hst; simp [treeBflyStep] at hst
          | bfly t₂ _ _ =>
            rw [hv] at hst
            have : t₂.1 = k' + 1 := hst.2.1.symm
            have := t₂.2; omega
          | rightTree a₂ lvl₂ c₂ =>
            rw [hv] at hst
            exact ⟨lvl₂, c₂, by rw [← hst.1]⟩
        · obtain ⟨lvl, c, hprev⟩ := ih hr_pos (by omega)
          have hst := hstep_adj (h + k' + r) (by omega)
          rw [hprev] at hst
          have hidx : h + k' + r + 1 = h + k' + (r + 1) := by omega
          rw [hidx] at hst
          cases hv : p.getVert (h + k' + (r + 1)) with
          | leftTree _ _ _ => rw [hv] at hst; simp [treeBflyStep] at hst
          | bfly _ _ _ => rw [hv] at hst; simp [treeBflyStep] at hst
          | rightTree a₂ lvl₂ c₂ =>
            rw [hv] at hst
            exact ⟨lvl₂, c₂, by rw [← hst.1]⟩
    obtain ⟨lvlR, cR, hvR⟩ := hright_lbl h hh le_rfl
    have hpend : p.getVert (h + k' + h) = treeRightRoot hh (ι j) := by
      have : h + k' + h = p.length := by omega
      rw [this, SimpleGraph.Walk.getVert_length]
    rw [hpend] at hvR
    have haEnd_eq : ι j = aEnd := by
      dsimp only [treeRightRoot] at hvR
      injection hvR
    have hx_j : x ∈ inst j := (ι.injective (hj'Eq.trans haEnd_eq.symm)) ▸ hx_j'
    exact hdisj ⟨x, Finset.mem_inter.mpr ⟨hx_i, hx_j⟩⟩

/-- Degree bound for `treeButterflyGraph`: for `k' ≥ 1`, every vertex has degree at most
`max 3 (2 * maxRadix + 1)`, completely independent of `X`! -/
theorem treeButterflyGraph_degree_le {N X h k' : ℕ} (hk' : 1 ≤ k')
    (inst : SetIntersectionInstance N X) (d : Fin k' → ℕ) (ι : Fin N ↪ MixedRadixLabel d)
    [DecidableRel (treeButterflyGraph (h := h) inst d ι).Adj] {D : ℕ} (hD : ∀ i : Fin k', d i ≤ D)
    (u : TreeBflyVert h k' d X) :
    (treeButterflyGraph (h := h) inst d ι).degree u ≤ max 3 (2 * D + 1) := by
  classical
  rw [← (treeButterflyGraph (h := h) inst d ι).card_neighborFinset_eq_degree u]
  cases u with
  | leftTree a lvl c =>
    -- At most 1 parent (`lvl - 1`) and 2 children (`2*c`, `2*c+1`).
    let Par : Finset (TreeBflyVert h k' d X) :=
      if hp : 0 < lvl.1 then
        {.leftTree a ⟨lvl.1 - 1, by omega⟩ ⟨c.1 / 2, by
          dsimp only
          rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ, Nat.succ_eq_add_one,
            Nat.sub_add_cancel hp]
          exact c.2⟩}
      else ∅
    let Ch : Finset (TreeBflyVert h k' d X) :=
      if hch : lvl.1 + 1 < h then
        ({0, 1} : Finset ℕ).image fun b =>
          if hb : 2 * c.1 + b < 2 ^ (lvl.1 + 1) then
            .leftTree a ⟨lvl.1 + 1, hch⟩ ⟨2 * c.1 + b, hb⟩
          else .leftTree a lvl c
      else
        ({0, 1} : Finset ℕ).image fun b =>
          if hb : 2 * c.1 + b < X then .bfly 0 ⟨2 * c.1 + b, hb⟩ a
          else .leftTree a lvl c
    have hsub : (treeButterflyGraph inst d ι).neighborFinset (.leftTree a lvl c) ⊆ Par ∪ Ch := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hv with h1 | h2
      · cases v with
        | leftTree a₂ lvl₂ c₂ =>
          obtain ⟨rfl, hlvl, hdiv⟩ := h1
          have hch : lvl.1 + 1 < h := by omega
          refine Finset.mem_union_right _ ?_
          simp only [Ch, dite_eq_left hch, Finset.mem_image, Finset.mem_insert,
            Finset.mem_singleton]
          refine ⟨c₂.1 % 2, by omega, ?_⟩
          have hval : 2 * c.1 + c₂.1 % 2 = c₂.1 := by omega
          have hlt : 2 * c.1 + c₂.1 % 2 < 2 ^ (lvl.1 + 1) := by
            rw [hval, hlvl]; exact c₂.2
          rw [dite_eq_left hlt]
          congr 1
          · exact Fin.ext hlvl
          · exact Fin.heq_ext_iff (by rw [hlvl]) |>.mpr hval
        | bfly t x a₂ =>
          obtain ⟨rfl, hlvl, ht0, hdiv⟩ := h1
          have hnot : ¬ lvl.1 + 1 < h := by omega
          refine Finset.mem_union_right _ ?_
          simp only [Ch, dite_eq_right hnot, Finset.mem_image, Finset.mem_insert,
            Finset.mem_singleton]
          refine ⟨x.1 % 2, by omega, ?_⟩
          have hval : 2 * c.1 + x.1 % 2 = x.1 := by omega
          have hlt : 2 * c.1 + x.1 % 2 < X := by rw [hval]; exact x.2
          rw [dite_eq_left hlt]
          congr 1
          · exact Fin.ext ht0.symm
          · exact Fin.ext hval
        | rightTree _ _ _ => simp [treeBflyStep] at h1
      · cases v with
        | leftTree a₁ lvl₁ c₁ =>
          obtain ⟨rfl, hlvl, hdiv⟩ := h2
          have hp : 0 < lvl.1 := by omega
          refine Finset.mem_union_left _ ?_
          simp only [Par, dite_eq_left hp, Finset.mem_singleton]
          congr 1
          · exact Fin.ext (by dsimp only; omega)
          · exact Fin.heq_ext_iff (by congr 1; omega) |>.mpr hdiv.symm
        | bfly _ _ _ => simp [treeBflyStep] at h2
        | rightTree _ _ _ => simp [treeBflyStep] at h2
    have hPar : Par.card ≤ 1 := by dsimp only [Par]; split_ifs <;> simp
    have hCh : Ch.card ≤ 2 := by
      dsimp only [Ch]
      split_ifs
      · exact Finset.card_image_le.trans (by decide)
      · exact Finset.card_image_le.trans (by decide)
    exact ((Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (by omega : Par.card + Ch.card ≤ 3))).trans (le_max_left _ _)
  | rightTree a lvl c =>
    let Par : Finset (TreeBflyVert h k' d X) :=
      if hp : 0 < lvl.1 then
        {.rightTree a ⟨lvl.1 - 1, by omega⟩ ⟨c.1 / 2, by
          dsimp only
          rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ, Nat.succ_eq_add_one,
            Nat.sub_add_cancel hp]
          exact c.2⟩}
      else ∅
    let Ch : Finset (TreeBflyVert h k' d X) :=
      if hch : lvl.1 + 1 < h then
        ({0, 1} : Finset ℕ).image fun b =>
          if hb : 2 * c.1 + b < 2 ^ (lvl.1 + 1) then
            .rightTree a ⟨lvl.1 + 1, hch⟩ ⟨2 * c.1 + b, hb⟩
          else .rightTree a lvl c
      else
        ({0, 1} : Finset ℕ).image fun b =>
          if hb : 2 * c.1 + b < X then .bfly (Fin.last k') ⟨2 * c.1 + b, hb⟩ a
          else .rightTree a lvl c
    have hsub : (treeButterflyGraph inst d ι).neighborFinset (.rightTree a lvl c) ⊆ Par ∪ Ch := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hv with h1 | h2
      · cases v with
        | rightTree a₂ lvl₂ c₂ =>
          obtain ⟨rfl, hlvl, hdiv⟩ := h1
          have hp : 0 < lvl.1 := by omega
          refine Finset.mem_union_left _ ?_
          simp only [Par, dite_eq_left hp, Finset.mem_singleton]
          congr 1
          · exact Fin.ext (by dsimp only; omega)
          · exact Fin.heq_ext_iff (by congr 1; omega) |>.mpr hdiv.symm
        | leftTree _ _ _ => simp [treeBflyStep] at h1
        | bfly _ _ _ => simp [treeBflyStep] at h1
      · cases v with
        | rightTree a₁ lvl₁ c₁ =>
          obtain ⟨rfl, hlvl, hdiv⟩ := h2
          have hch : lvl.1 + 1 < h := by omega
          refine Finset.mem_union_right _ ?_
          simp only [Ch, dite_eq_left hch, Finset.mem_image, Finset.mem_insert,
            Finset.mem_singleton]
          refine ⟨c₁.1 % 2, by omega, ?_⟩
          have hval : 2 * c.1 + c₁.1 % 2 = c₁.1 := by omega
          have hlt : 2 * c.1 + c₁.1 % 2 < 2 ^ (lvl.1 + 1) := by
            rw [hval, hlvl]; exact c₁.2
          rw [dite_eq_left hlt]
          congr 1
          · exact Fin.ext hlvl
          · exact Fin.heq_ext_iff (by rw [hlvl]) |>.mpr hval
        | bfly t x a₁ =>
          obtain ⟨rfl, htk, hlvl, hdiv⟩ := h2
          have hnot : ¬ lvl.1 + 1 < h := by omega
          refine Finset.mem_union_right _ ?_
          simp only [Ch, dite_eq_right hnot, Finset.mem_image, Finset.mem_insert,
            Finset.mem_singleton]
          refine ⟨x.1 % 2, by omega, ?_⟩
          have hval : 2 * c.1 + x.1 % 2 = x.1 := by omega
          have hlt : 2 * c.1 + x.1 % 2 < X := by rw [hval]; exact x.2
          rw [dite_eq_left hlt]
          congr 1
          · exact Fin.ext htk.symm
          · exact Fin.ext hval
        | leftTree _ _ _ => simp [treeBflyStep] at h2
    have hPar : Par.card ≤ 1 := by dsimp only [Par]; split_ifs <;> simp
    have hCh : Ch.card ≤ 2 := by
      dsimp only [Ch]
      split_ifs
      · exact Finset.card_image_le.trans (by decide)
      · exact Finset.card_image_le.trans (by decide)
    exact ((Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (by omega : Par.card + Ch.card ≤ 3))).trans (le_max_left _ _)
  | bfly t x a =>
    let Bnb := ((mixedRadixButterfly d).neighborFinset (t, a)).image fun p =>
      TreeBflyVert.bfly (h := h) p.1 x p.2
    let Tpar : Finset (TreeBflyVert h k' d X) :=
      if hh : 1 ≤ h ∧ x.1 / 2 < 2 ^ (h - 1) then
        if t.1 = 0 then {.leftTree a ⟨h - 1, by omega⟩ ⟨x.1 / 2, hh.2⟩}
        else if t.1 = k' then {.rightTree a ⟨h - 1, by omega⟩ ⟨x.1 / 2, hh.2⟩}
        else ∅
      else ∅
    have hsub : (treeButterflyGraph inst d ι).neighborFinset (.bfly t x a) ⊆ Bnb ∪ Tpar := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      rcases hv with h1 | h2
      · cases v with
        | leftTree _ _ _ => simp [treeBflyStep] at h1
        | bfly t₂ x₂ a₂ =>
          obtain ⟨rfl, _, hadj, _, _⟩ := h1
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(t₂, a₂),
              ((mixedRadixButterfly d).mem_neighborFinset (t, a) (t₂, a₂)).mpr hadj, rfl⟩)
        | rightTree a₂ lvl₂ c₂ =>
          obtain ⟨rfl, htk, hlvl, hdiv⟩ := h1
          have hl : lvl₂.1 = h - 1 := by omega
          have hh : 1 ≤ h ∧ x.1 / 2 < 2 ^ (h - 1) :=
            ⟨by omega, by rw [← hl, hdiv]; exact c₂.2⟩
          refine Finset.mem_union_right _ ?_
          have ht0 : t.1 ≠ 0 := by omega
          simp only [Tpar, dite_eq_left hh, ite_eq_right ht0, ite_eq_left htk,
            Finset.mem_singleton]
          congr 1
          · exact Fin.ext (by dsimp only; omega)
          · exact Fin.heq_ext_iff (congrArg (2 ^ ·) hl) |>.mpr hdiv.symm
      · cases v with
        | leftTree a₁ lvl₁ c₁ =>
          obtain ⟨rfl, hlvl, ht0, hdiv⟩ := h2
          have hl : lvl₁.1 = h - 1 := by omega
          have hh : 1 ≤ h ∧ x.1 / 2 < 2 ^ (h - 1) :=
            ⟨by omega, by rw [← hl, hdiv]; exact c₁.2⟩
          refine Finset.mem_union_right _ ?_
          simp only [Tpar, dite_eq_left hh, ite_eq_left ht0, Finset.mem_singleton]
          congr 1
          · exact Fin.ext (by dsimp only; omega)
          · exact Fin.heq_ext_iff (congrArg (2 ^ ·) hl) |>.mpr hdiv.symm
        | bfly t₁ x₁ a₁ =>
          obtain ⟨rfl, _, hadj, _, _⟩ := h2
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(t₁, a₁),
              ((mixedRadixButterfly d).mem_neighborFinset (t, a) (t₁, a₁)).mpr hadj.symm, rfl⟩)
        | rightTree _ _ _ => simp [treeBflyStep] at h2
    have hBnb : Bnb.card ≤ 2 * D := by
      have hdeg := mixedRadixButterfly_degree_le d (t, a)
      dsimp only at hdeg
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
      have h1 : (if hlt : t.1 < k' then d ⟨t.1, hlt⟩ else 0) ≤ D := by
        split_ifs with hlt
        · exact hD _
        · exact Nat.zero_le _
      have h2 : (if hpos : 0 < t.1 then d ⟨t.1 - 1, by omega⟩ else 0) ≤ D := by
        split_ifs with hpos
        · exact hD _
        · exact Nat.zero_le _
      exact Finset.card_image_le.trans (hdeg.trans (by omega))
    have hTpar : Tpar.card ≤ 1 := by
      dsimp only [Tpar]
      split_ifs <;> simp
    exact ((Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hBnb hTpar))).trans (le_max_right _ _)

end Papers.arxiv_2310_12239
