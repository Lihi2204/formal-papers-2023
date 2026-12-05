module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Munemasa, Yuuho Tanaka, "Convex
   subgraphs and spanning trees of the square cycles", arXiv:2302.09283 (v1),
   https://arxiv.org/abs/2302.09283. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import PaperLib.Probability.Independence.DependencyGraph
public import PaperLib.Probability.RandomWalk.SpanningTreeLaw.Kirchhoff
public import Mathlib.Data.Nat.Fib.Basic

/-!
# Spanning-Tree Counts, Strip Graphs $S_k$, and Squared Fibonacci Identities

This module formalizes the spanning-tree counting API $t(G) = |T_G|$, the strip graph $S_k$ on
$\{1, 2, \dots, k\}$ (`Finset.Icc 1 k`), its isomorphism with `(pathGraph k).graphPower 2`,
small-order tree evaluations ($S_1, S_2$), and the parity-split sum identities for $F_n^2$ from
Section 2 of Akihiro Munemasa and Yuuho Tanaka, *Convex subgraphs and spanning trees of the square
cycles* (`arXiv:2302.09283v1`).

## Main declarations

- `Papers.arxiv_2302_09283.spanningTreeCard`,
  `Papers.arxiv_2302_09283.spanningTreesEquivOfIso`,
  `Papers.arxiv_2302_09283.spanningTreeCard_eq_of_iso`,
  `Papers.arxiv_2302_09283.spanningTreeCard_eq_one_of_isTree`: the spanning-tree count
  $t(G) = |T_G|$, its bridge to `Fintype.card G.SpanningTree`, isomorphism invariance, and
  evaluation on trees and disconnected graphs.
- `Papers.arxiv_2302_09283.stripGraph`, `Papers.arxiv_2302_09283.stripGraphIsoGraphPower`,
  `Papers.arxiv_2302_09283.connected_stripGraph`,
  `Papers.arxiv_2302_09283.isTree_stripGraph_one`,
  `Papers.arxiv_2302_09283.isTree_stripGraph_two`: the strip graph $S_k$, its distance-square
  isomorphism, connectedness, and small-order trees.
- `Papers.arxiv_2302_09283.fib_sq_of_even`, `Papers.arxiv_2302_09283.fib_sq_of_odd`,
  `Papers.arxiv_2302_09283.fib_sq_eq_ite`: parity-split summation formulas for $(F_n)^2$.

## Source correspondence

- `arXiv:2302.09283v1`, Section 2 (`\label{sec:2}`, Preliminaries):
  - Spanning-tree count $t(G) = |T_G|$ (lines 144–152, 243–244): `spanningTreeCard`,
    `spanningTreeCard_eq_card_spanningTree`, `spanningTreesEquivOfIso`,
    `spanningTreeCard_eq_of_iso`, `spanningTreeCard_eq_one_of_isTree`,
    `spanningTreeCard_eq_zero_of_not_connected`.
  - Strip graph $S_k$ (lines 185–190): `stripGraph`, `stripGraph_adj`,
    `stripGraphIsoGraphPower`, `connected_stripGraph`, `isTree_stripGraph_one`,
    `spanningTreeCard_stripGraph_one`, `isTree_stripGraph_two`.
  - `\label{fib3}` (parity-split sum formula for $F_n^2$, lines 203–213): `fib_sq_of_even`,
    `fib_sq_of_odd`, `fib_sq_eq_ite`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2302_09283

open SimpleGraph

/-! ### 1. Spanning-Tree Count $t(G) = |T_G|$ -/

section SpanningTreeCard

variable {V W : Type*}

/-- The number $t(G) = |T_G|$ of spanning trees of a finite simple graph `G`, defined as the
cardinality of `G.spanningTrees`. -/
noncomputable def spanningTreeCard [Fintype V] (G : SimpleGraph V) : ℕ :=
  G.spanningTrees.card

/-- Definitional unfolding of `spanningTreeCard`. -/
theorem spanningTreeCard_def [Fintype V] (G : SimpleGraph V) :
    spanningTreeCard G = G.spanningTrees.card := by
  rfl

/-- `spanningTreeCard G` agrees with `Fintype.card G.SpanningTree` on any finite vertex type. -/
@[simp, grind =]
theorem spanningTreeCard_eq_card_spanningTree [Fintype V] (G : SimpleGraph V) :
    spanningTreeCard G = Fintype.card G.SpanningTree := by
  rw [spanningTreeCard_def, ← Fintype.card_coe]
  exact Fintype.card_congr
    ((Equiv.subtypeEquivRight fun _ ↦ mem_spanningTrees_iff).trans
      (spanningTreeEquivSubtype G).symm)

/-- A graph isomorphism `e : G ≃g H` induces a bijection between the spanning-tree finsets
`G.spanningTrees` and `H.spanningTrees` via vertex pullback along `e.symm` and `e`. -/
def spanningTreesEquivOfIso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.spanningTrees ≃ H.spanningTrees where
  toFun T := ⟨T.1.comap e.symm, by
    obtain ⟨hTG, hTree⟩ := mem_spanningTrees_iff.mp T.2
    refine mem_spanningTrees_iff.mpr
      ⟨fun u v huv ↦ e.symm.map_adj_iff.mp (hTG huv),
        (Iso.comap e.toEquiv.symm T.1).isTree_iff.mpr hTree⟩⟩
  invFun T := ⟨T.1.comap e, by
    obtain ⟨hTH, hTree⟩ := mem_spanningTrees_iff.mp T.2
    refine mem_spanningTrees_iff.mpr
      ⟨fun u v huv ↦ e.map_adj_iff.mp (hTH huv),
        (Iso.comap e.toEquiv T.1).isTree_iff.mpr hTree⟩⟩
  left_inv T := by
    ext u v
    simp
  right_inv T := by
    ext u v
    simp

/-- Forward underlying-graph evaluation of `spanningTreesEquivOfIso`. -/
@[simp, grind =]
theorem coe_spanningTreesEquivOfIso_apply [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (T : G.spanningTrees) :
    (spanningTreesEquivOfIso e T : SimpleGraph W) = (T : SimpleGraph V).comap e.symm := by
  rfl

/-- Inverse underlying-graph evaluation of `spanningTreesEquivOfIso`. -/
@[simp, grind =]
theorem coe_spanningTreesEquivOfIso_symm_apply [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (T : H.spanningTrees) :
    ((spanningTreesEquivOfIso e).symm T : SimpleGraph V) = (T : SimpleGraph W).comap e := by
  rfl

/-- Isomorphic finite simple graphs have the same number of spanning trees. -/
theorem spanningTreeCard_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : spanningTreeCard G = spanningTreeCard H := by
  rw [spanningTreeCard_def, spanningTreeCard_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (spanningTreesEquivOfIso e)

/-- Any finite tree `G` has `spanningTreeCard G = 1`, with `G` itself as its unique spanning
tree. -/
theorem spanningTreeCard_eq_one_of_isTree [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) :
    spanningTreeCard G = 1 := by
  rw [spanningTreeCard_def]
  suffices hsingleton : G.spanningTrees = {G} by
    rw [hsingleton, Finset.card_singleton]
  ext T
  simp only [mem_spanningTrees_iff, Finset.mem_singleton]
  refine ⟨fun ⟨hTG, hT⟩ ↦ ?_, ?_⟩
  · exact (isTree_iff_minimal_connected.mp hG).eq_of_le hT.connected hTG
  · rintro rfl
    exact ⟨le_rfl, hG⟩

/-- Any disconnected finite simple graph `G` has `spanningTreeCard G = 0`. -/
theorem spanningTreeCard_eq_zero_of_not_connected [Fintype V] {G : SimpleGraph V}
    (hG : ¬G.Connected) : spanningTreeCard G = 0 := by
  rw [spanningTreeCard_def, spanningTrees_eq_empty_of_not_connected hG, Finset.card_empty]

end SpanningTreeCard

/-! ### 2. Strip Graph $S_k$ and Distance-Square Isomorphism -/

section StripGraph

/-- The strip graph $S_k$ on the integer interval $\{1, 2, \dots, k\}$ (`Finset.Icc 1 k`), in
which two vertices $u$ and $v$ are adjacent if and only if $1 \le |u - v| \le 2$. -/
def stripGraph (k : ℕ) : SimpleGraph (Finset.Icc 1 k) where
  Adj u v := 1 ≤ |(u.1 : ℤ) - (v.1 : ℤ)| ∧ |(u.1 : ℤ) - (v.1 : ℤ)| ≤ 2
  symm := ⟨fun _ _ h ↦ by rwa [abs_sub_comm]⟩
  loopless := ⟨fun u h ↦ by simp at h⟩

/-- Definitional unfolding of adjacency in `stripGraph`. -/
theorem stripGraph_def (k : ℕ) :
    (stripGraph k).Adj =
      fun u v : Finset.Icc 1 k ↦ 1 ≤ |(u.1 : ℤ) - (v.1 : ℤ)| ∧ |(u.1 : ℤ) - (v.1 : ℤ)| ≤ 2 := by
  rfl

/-- Adjacency characterization $1 \le |u - v| \le 2$ in `stripGraph`. -/
@[simp, grind =]
theorem stripGraph_adj {k : ℕ} {u v : Finset.Icc 1 k} :
    (stripGraph k).Adj u v ↔ 1 ≤ |(u.1 : ℤ) - (v.1 : ℤ)| ∧ |(u.1 : ℤ) - (v.1 : ℤ)| ≤ 2 := by
  exact Iff.rfl

/-- Decidable adjacency instance for `stripGraph k`. -/
scoped instance instDecidableRelStripGraphAdj (k : ℕ) : DecidableRel (stripGraph k).Adj :=
  fun u v ↦
    inferInstanceAs (Decidable (1 ≤ |(u.1 : ℤ) - (v.1 : ℤ)| ∧ |(u.1 : ℤ) - (v.1 : ℤ)| ≤ 2))

private lemma abs_sub_le_walk_length_pathGraph {k : ℕ} {i j : Fin k}
    (p : (pathGraph k).Walk i j) : |(i.1 : ℤ) - (j.1 : ℤ)| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have hab : a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := pathGraph_adj.mp hadj
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have hstep : |(a.1 : ℤ) - (b.1 : ℤ)| ≤ 1 := abs_le.mpr (by omega)
    have hsum : |(a.1 : ℤ) - (b.1 : ℤ)| + |(b.1 : ℤ) - (c.1 : ℤ)| ≤ (q.length : ℤ) + 1 := by
      omega
    exact (abs_sub_le (a.1 : ℤ) (b.1 : ℤ) (c.1 : ℤ)).trans hsum

/-- Adjacency characterization for `(pathGraph k).graphPower 2`. -/
theorem pathGraph_graphPower_two_adj_iff {k : ℕ} {i j : Fin k} :
    ((pathGraph k).graphPower 2).Adj i j ↔
      i.1 ≠ j.1 ∧ i.1 ≤ j.1 + 2 ∧ j.1 ≤ i.1 + 2 := by
  rw [graphPower_adj]
  refine ⟨fun ⟨hne, hed⟩ ↦ ?_, fun ⟨hne, hij, hji⟩ ↦ ⟨Fin.ne_of_val_ne hne, ?_⟩⟩
  · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hed)
    have hplen : p.length ≤ 2 := Nat.cast_le.mp (hp ▸ hed)
    have habs : |(i.1 : ℤ) - (j.1 : ℤ)| ≤ 2 :=
      (abs_sub_le_walk_length_pathGraph p).trans (by exact_mod_cast hplen)
    rw [abs_le] at habs
    have hne' : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
    omega
  · by_cases h1 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    · have hadj : (pathGraph k).Adj i j := pathGraph_adj.mpr h1
      exact (edist_le (Walk.cons hadj .nil)).trans (by norm_num)
    · rcases (by omega : i.1 + 2 = j.1 ∨ j.1 + 2 = i.1) with hij2 | hji2
      · let m : Fin k := ⟨i.1 + 1, by omega⟩
        have ha1 : (pathGraph k).Adj i m := pathGraph_adj.mpr (Or.inl rfl)
        have ha2 : (pathGraph k).Adj m j := pathGraph_adj.mpr (Or.inl (by omega))
        exact edist_le (Walk.cons ha1 (Walk.cons ha2 .nil))
      · let m : Fin k := ⟨j.1 + 1, by omega⟩
        have ha1 : (pathGraph k).Adj i m := pathGraph_adj.mpr (Or.inr (by omega))
        have ha2 : (pathGraph k).Adj m j := pathGraph_adj.mpr (Or.inr rfl)
        exact edist_le (Walk.cons ha1 (Walk.cons ha2 .nil))

/-- Canonical graph isomorphism `stripGraph k ≃g (pathGraph k).graphPower 2` shifting
`{1, …, k}` to `Fin k` via `u ↦ u - 1`. -/
def stripGraphIsoGraphPower (k : ℕ) : stripGraph k ≃g (pathGraph k).graphPower 2 where
  toEquiv :=
    { toFun := fun u ↦ ⟨u.1 - 1, by have := Finset.mem_Icc.mp u.2; omega⟩
      invFun := fun i ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      left_inv := fun u ↦ Subtype.ext (by dsimp only; have := Finset.mem_Icc.mp u.2; omega)
      right_inv := fun i ↦ Fin.ext (by dsimp only; omega) }
  map_rel_iff' {u v} := by
    rw [Equiv.coe_fn_mk, pathGraph_graphPower_two_adj_iff, stripGraph_adj, le_abs, abs_le]
    dsimp only
    have hu := Finset.mem_Icc.mp u.2
    have hv := Finset.mem_Icc.mp v.2
    omega

/-- Forward evaluation of `stripGraphIsoGraphPower`. -/
@[simp, grind =]
theorem stripGraphIsoGraphPower_apply (k : ℕ) (u : Finset.Icc 1 k) :
    stripGraphIsoGraphPower k u = ⟨u.1 - 1, by have := Finset.mem_Icc.mp u.2; omega⟩ := by
  rfl

/-- Inverse evaluation of `stripGraphIsoGraphPower`. -/
@[simp, grind =]
theorem stripGraphIsoGraphPower_symm_apply (k : ℕ) (i : Fin k) :
    (stripGraphIsoGraphPower k).symm i = ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ := by
  rfl

/-- For every `k ≥ 1`, the strip graph `stripGraph k` is connected. -/
theorem connected_stripGraph {k : ℕ} (hk : 1 ≤ k) : (stripGraph k).Connected := by
  refine (stripGraphIsoGraphPower k).connected_iff.mpr ?_
  have hconn : (pathGraph k).Connected := connected_pathGraph.mpr (by omega)
  have hle : pathGraph k ≤ (pathGraph k).graphPower 2 := by
    simpa only [graphPower_one] using graphPower_mono (le_refl (pathGraph k)) (by decide : 1 ≤ 2)
  exact hconn.mono hle

/-- The 1-vertex strip graph `stripGraph 1` is a tree. -/
theorem isTree_stripGraph_one : (stripGraph 1).IsTree := by
  refine (stripGraphIsoGraphPower 1).isTree_iff.mpr ?_
  rw [isTree_iff_connected_and_card]
  refine ⟨(stripGraphIsoGraphPower 1).connected_iff.mp (connected_stripGraph le_rfl), ?_⟩
  have hempty : ((pathGraph 1).graphPower 2).edgeSet = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp [Subsingleton.elim u v]
  simp [hempty]

/-- The 1-vertex strip graph `stripGraph 1` has `1` spanning tree. -/
theorem spanningTreeCard_stripGraph_one : spanningTreeCard (stripGraph 1) = 1 :=
  spanningTreeCard_eq_one_of_isTree isTree_stripGraph_one

/-- The 2-vertex strip graph `stripGraph 2` is a tree. -/
theorem isTree_stripGraph_two : (stripGraph 2).IsTree := by
  refine (stripGraphIsoGraphPower 2).isTree_iff.mpr ?_
  have htop : (pathGraph 2).graphPower 2 = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;> rw [pathGraph_graphPower_two_adj_iff] <;> decide
  rw [htop, isTree_iff_connected_and_card]
  have hconn : (⊤ : SimpleGraph (Fin 2)).Connected := by
    rw [← pathGraph_two_eq_top]
    exact connected_pathGraph.mpr (by decide)
  have hedge : (⊤ : SimpleGraph (Fin 2)).edgeSet = {s((0 : Fin 2), (1 : Fin 2))} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      fin_cases u <;> fin_cases v <;> simp [Sym2.eq_swap]
  refine ⟨hconn, ?_⟩
  rw [Nat.card_coe_set_eq, hedge, Set.ncard_singleton, Nat.card_fin]

end StripGraph

/-! ### 3. Squared Fibonacci Summation Identities -/

section FibonacciSums

private lemma fib_add_two_sq (k : ℕ) :
    (Nat.fib (k + 2)) ^ 2 = (Nat.fib k) ^ 2 + Nat.fib (2 * k + 2) := by
  rw [Nat.fib_add_two, Nat.fib_two_mul_add_two]
  ring

private lemma fib_two_mul_add_two_sq_sum (m : ℕ) :
    (Nat.fib (2 * m + 2)) ^ 2 = ∑ k ∈ Finset.Icc 0 m, Nat.fib (4 * k + 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 2 * (m + 1) + 2 = (2 * m + 2) + 2 := by omega
    have harg : 2 * (2 * m + 2) + 2 = 4 * (m + 1) + 2 := by omega
    rw [hstep, fib_add_two_sq, ih, harg, ← Finset.sum_Icc_succ_top (Nat.zero_le (m + 1))]

private lemma fib_two_mul_add_one_sq_sum (m : ℕ) :
    (Nat.fib (2 * m + 1)) ^ 2 = 1 + ∑ k ∈ Finset.Icc 1 m, Nat.fib (4 * k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    have harg : 2 * (2 * m + 1) + 2 = 4 * (m + 1) := by omega
    rw [hstep, fib_add_two_sq, ih, harg, add_assoc,
      ← Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]

/-- For every even natural number `n ≥ 2`, `(Nat.fib n) ^ 2` equals the sum of
`Nat.fib (4 * k + 2)` for `0 ≤ k ≤ (n - 2) / 2`. -/
theorem fib_sq_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (Nat.fib n) ^ 2 = ∑ k ∈ Finset.Icc 0 ((n - 2) / 2), Nat.fib (4 * k + 2) := by
  obtain ⟨r, rfl⟩ := heven
  rcases r with _ | m
  · omega
  · have h1 : m + 1 + (m + 1) = 2 * m + 2 := by omega
    have h2 : (2 * m + 2 - 2) / 2 = m := by omega
    rw [h1, h2, fib_two_mul_add_two_sq_sum]

/-- For every odd natural number `n`, `(Nat.fib n) ^ 2` equals `1` plus the sum of `Nat.fib (4 * k)`
for `1 ≤ k ≤ (n - 1) / 2`. -/
theorem fib_sq_of_odd {n : ℕ} (hodd : Odd n) :
    (Nat.fib n) ^ 2 = 1 + ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), Nat.fib (4 * k) := by
  obtain ⟨m, rfl⟩ := hodd
  have h : (2 * m + 1 - 1) / 2 = m := by omega
  rw [h, fib_two_mul_add_one_sq_sum]

/-- For every natural number `n ≥ 2`, `(Nat.fib n) ^ 2` equals `∑_{k=0}^{(n-2)/2} F_{4k+2}` when
`n` is even and `1 + ∑_{k=1}^{(n-1)/2} F_{4k}` when `n` is odd. -/
theorem fib_sq_eq_ite {n : ℕ} (hn : 2 ≤ n) :
    (Nat.fib n) ^ 2 =
      if Even n then ∑ k ∈ Finset.Icc 0 ((n - 2) / 2), Nat.fib (4 * k + 2)
      else 1 + ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), Nat.fib (4 * k) := by
  split_ifs with heven
  · exact fib_sq_of_even hn heven
  · exact fib_sq_of_odd (Nat.not_even_iff_odd.mp heven)

end FibonacciSums

end Papers.arxiv_2302_09283

end
