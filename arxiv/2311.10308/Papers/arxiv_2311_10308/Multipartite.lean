module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rian Febrian Umbara, A. N. M. Salman,
   Pritta Etriana Putri, "The Rainbow Connection Number of The Commuting Graph of a Finite
   Nonabelian Group", arXiv:2311.10308v3, https://arxiv.org/abs/2311.10308v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2311_10308.Defs

/-!
# Rainbow Connection Number of Complete Multipartite Graphs (Theorem 2.2)

This module formalizes Theorem 2.2 (`\label{Thm:2}`, `main.tex:92-101`, citing Chartrand et al.
2008) from R. F. Umbara, A. N. M. Salman, and P. E. Putri, *"The Rainbow Connection Number of The
Commuting Graph of a Finite Non-abelian Group"* (`arXiv:2311.10308v3`).

For a complete `k`-partite graph `G = K_{n_0, ..., n_{k-1}}` with `3 ≤ k`, `1 ≤ n i` for all `i`,
and `Monotone n`, setting `iMax = ⟨k - 1, _⟩`, `s = ∑ i ∈ Finset.univ.erase iMax, n i`, and
`t = n iMax`, we prove:
- `rc(G) = 1` if `t = 1`;
- `rc(G) = 2` if `2 ≤ t` and `s > t`;
- `rc(G) = min 3 ⌈t ^ (1 / s)⌉₊` if `s ≤ t` (equivalently `2` if `t ≤ 2 ^ s` and `3` if
  `2 ^ s < t`).

## Main declarations

* `Papers.arxiv_2311_10308.thm2_rainbowConnectionNumber_eq_one`: Case `t = 1`, `rc(G) = 1`.
* `Papers.arxiv_2311_10308.isKRainbowConnected_completeMultipartiteGraph_three`,
  `Papers.arxiv_2311_10308.rainbowConnectionNumber_completeMultipartiteGraph_le_three`:
  universal upper bound `rc(G) ≤ 3` for all `k ≥ 3` and `∀ i, 1 ≤ n i`.
* `Papers.arxiv_2311_10308.two_le_rainbowConnectionNumber_completeMultipartiteGraph`:
  lower bound `2 ≤ rc(G)` whenever `2 ≤ t`.
* `Papers.arxiv_2311_10308.not_isKRainbowConnected_completeMultipartiteGraph_two`,
  `Papers.arxiv_2311_10308.three_le_rainbowConnectionNumber_completeMultipartiteGraph`:
  pigeonhole lower bound `¬ G.IsKRainbowConnected 2` and `3 ≤ rc(G)` whenever `2 ^ s < t`.
* `Papers.arxiv_2311_10308.isKRainbowConnected_completeMultipartiteGraph_two`,
  `Papers.arxiv_2311_10308.rainbowConnectionNumber_completeMultipartiteGraph_le_two`:
  explicit `2`-coloring showing `rc(G) ≤ 2` whenever `t ≤ 2 ^ s`.
* `Papers.arxiv_2311_10308.min_three_ceil_rpow_inv_eq`:
  exact evaluation `min 3 ⌈t ^ (1 / s)⌉₊ = if t ≤ 2 ^ s then 2 else 3` for `2 ≤ s` and `2 ≤ t`.
* `Papers.arxiv_2311_10308.thm2_rainbowConnectionNumber_completeMultipartiteGraph_nat`,
  `Papers.arxiv_2311_10308.thm2_rainbowConnectionNumber_completeMultipartiteGraph`:
  Theorem 2.2 (`\label{Thm:2}`, `main.tex:92-101`) in natural-number and exact piecewise ceiling
  forms.
* `Papers.arxiv_2311_10308.thm2_witness_regime_one`,
  `Papers.arxiv_2311_10308.thm2_witness_regime_two`,
  `Papers.arxiv_2311_10308.thm2_witness_regime_three_two`,
  `Papers.arxiv_2311_10308.thm2_witness_regime_three_three`: concrete non-vacuity witnesses
  covering all regimes of Theorem 2.2.
-/

public section

namespace Papers.arxiv_2311_10308

open SimpleGraph

/-! ### 1. Basic Index and Cardinality Helpers -/

private def firstOther {k : ℕ} (hk : 3 ≤ k) (i : Fin k) : Fin k :=
  if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

private lemma firstOther_ne {k : ℕ} (hk : 3 ≤ k) (i : Fin k) : firstOther hk i ≠ i := by
  unfold firstOther
  split_ifs <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega

private def secondOther {k : ℕ} (hk : 3 ≤ k) (i : Fin k) : Fin k :=
  if i.1 < 2 then ⟨2, by omega⟩ else ⟨1, by omega⟩

private lemma secondOther_ne {k : ℕ} (hk : 3 ≤ k) (i : Fin k) : secondOther hk i ≠ i := by
  unfold secondOther
  split_ifs <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega

private lemma secondOther_ne_firstOther {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    secondOther hk i ≠ firstOther hk i := by
  unfold secondOther firstOther
  split_ifs <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega

private lemma card_otherParts {k : ℕ} (n : Fin k → ℕ) (iMax : Fin k) :
    Fintype.card {v : Σ i : Fin k, Fin (n i) // v.1 ≠ iMax} =
      ∑ i ∈ Finset.univ.erase iMax, n i := by
  let e : {v : Σ i : Fin k, Fin (n i) // v.1 ≠ iMax} ≃
      Σ i : {i : Fin k // i ≠ iMax}, Fin (n i.1) :=
    { toFun := fun ⟨⟨i, m⟩, hi⟩ ↦ ⟨⟨i, hi⟩, m⟩
      invFun := fun ⟨⟨i, hi⟩, m⟩ ↦ ⟨⟨i, m⟩, hi⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (Finset.sum_subtype (Finset.univ.erase iMax) (p := fun i ↦ i ≠ iMax)
    (fun _ ↦ by simp) n).symm

private lemma two_le_sum_erase_last {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (hn : ∀ i : Fin k, 1 ≤ n i) :
    2 ≤ ∑ i ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), n i := by
  have h1 : (Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k)).card ≤
      ∑ i ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), n i := by
    simpa using Finset.sum_le_sum (s := Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k))
      (fun i _ ↦ hn i)
  have h2 : (Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k)).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private lemma le_last_of_monotone {k : ℕ} (hk : 3 ≤ k) {n : Fin k → ℕ}
    (hmono : Monotone n) (i : Fin k) :
    n i ≤ n ⟨k - 1, by omega⟩ :=
  hmono (Fin.mk_le_mk.mpr (by omega))

private lemma walk_three_isRainbow {V α : Type*} {G : SimpleGraph V} {c : G.EdgeLabeling α}
    {u x y v : V} (h₁ : G.Adj u x) (h₂ : G.Adj x y) (h₃ : G.Adj y v)
    (h12 : c ⟨s(u, x), h₁⟩ ≠ c ⟨s(x, y), h₂⟩)
    (h13 : c ⟨s(u, x), h₁⟩ ≠ c ⟨s(y, v), h₃⟩)
    (h23 : c ⟨s(x, y), h₂⟩ ≠ c ⟨s(y, v), h₃⟩) :
    (Walk.cons h₁ (Walk.cons h₂ h₃.toWalk)).IsRainbow c := by
  change (Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ Walk.nil))).IsRainbow c
  simp [h12, h13, h23]

private lemma isKRainbowConnected_completeMultipartiteGraph_of_symm {k m : ℕ} {n : Fin k → ℕ}
    (pairCol : (Σ i : Fin k, Fin (n i)) → (Σ i : Fin k, Fin (n i)) → Fin m)
    (hsymm : ∀ u v, pairCol u v = pairCol v u)
    (hpart : ∀ (i : Fin k) (a b : Fin (n i)), a ≠ b →
      ∃ p : (SimpleGraph.completeMultipartiteGraph (fun r : Fin k ↦ Fin (n r))).Walk
        ⟨i, a⟩ ⟨i, b⟩,
        p.IsRainbow (EdgeLabeling.ofSym2 _ (Sym2.lift ⟨pairCol, hsymm⟩))) :
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).IsKRainbowConnected m := by
  let G := SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))
  let c₀ : Sym2 (Σ i : Fin k, Fin (n i)) → Fin m := Sym2.lift ⟨pairCol, hsymm⟩
  refine isKRainbowConnected_iff.mpr ⟨EdgeLabeling.ofSym2 G c₀, ?_⟩
  rw [isRainbowConnectedColoring_iff]
  rintro ⟨i, a⟩ ⟨j, b⟩ huv
  by_cases hij : i ≠ j
  · have hadj : G.Adj ⟨i, a⟩ ⟨j, b⟩ := hij
    exact ⟨hadj.toWalk, by simp⟩
  · push Not at hij
    subst hij
    exact hpart i a b (fun h ↦ huv (Sigma.ext rfl (heq_of_eq h)))

/-! ### 2. Case `t = 1`: Complete Graph Regime -/

/-- Case 1 of Theorem 2.2 (`\label{Thm:2}`, `main.tex:92-101`): if `n_{k-1} = 1`, then every part
has size `1`, so the complete `k`-partite graph is complete on a nontrivial vertex set and has
rainbow connection number `1`. -/
theorem thm2_rainbowConnectionNumber_eq_one {k : ℕ} (hk : 3 ≤ k) {n : Fin k → ℕ}
    (hn : ∀ i : Fin k, 1 ≤ n i) (hmono : Monotone n) (ht : n ⟨k - 1, by omega⟩ = 1) :
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).rainbowConnectionNumber =
      1 := by
  rw [SimpleGraph.rainbowConnectionNumber_eq_one_iff]
  have hni : ∀ i : Fin k, n i = 1 := fun i ↦ by
    have := le_last_of_monotone hk hmono i; have := hn i; omega
  refine ⟨?_, ?_⟩
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp only [SimpleGraph.completeMultipartiteGraph, SimpleGraph.comap_adj, SimpleGraph.top_adj]
    refine ⟨fun hne huv ↦ hne (congrArg Sigma.fst huv), fun huv heq ↦ huv ?_⟩
    subst heq
    have ha := a.2
    have hb := b.2
    have hi := hni i
    have hab : a.1 = b.1 := by omega
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hab))
  · refine ⟨⟨⟨0, by omega⟩, ⟨0, hn ⟨0, by omega⟩⟩⟩,
      ⟨⟨1, by omega⟩, ⟨0, hn ⟨1, by omega⟩⟩⟩, ?_⟩
    intro heq
    have := congrArg (fun x : Σ i : Fin k, Fin (n i) ↦ x.1.1) heq
    dsimp at this
    omega

/-! ### 3. Universal Upper Bound `rc(G) ≤ 3` -/

private def threeColorPair {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (a b : Σ i : Fin k, Fin (n i)) : Fin 3 :=
  if a.2.1 = 0 ∧ b.2.1 = 0 then 0
  else if a.2.1 = 0 ∧ 0 < b.2.1 then (if a.1 = firstOther hk b.1 then 1 else 2)
  else if 0 < a.2.1 ∧ b.2.1 = 0 then (if b.1 = firstOther hk a.1 then 1 else 2)
  else 0

private lemma threeColorPair_symm {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ)
    (a b : Σ i : Fin k, Fin (n i)) :
    threeColorPair hk n a b = threeColorPair hk n b a := by
  unfold threeColorPair
  by_cases ha : a.2.1 = 0 <;> by_cases hb : b.2.1 = 0
  · simp [ha, hb]
  · simp [ha, hb, Nat.pos_of_ne_zero hb]
  · simp [ha, hb, Nat.pos_of_ne_zero ha]
  · simp [ha, hb]

/-- Every complete `k`-partite graph with `3 ≤ k` and nonempty parts (`∀ i, 1 ≤ n i`) is
`3`-rainbow-connected. -/
theorem isKRainbowConnected_completeMultipartiteGraph_three {k : ℕ} (hk : 3 ≤ k)
    {n : Fin k → ℕ} (hn : ∀ i : Fin k, 1 ≤ n i) :
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).IsKRainbowConnected 3 := by
  refine isKRainbowConnected_completeMultipartiteGraph_of_symm (threeColorPair hk n)
    (threeColorPair_symm hk n) fun i a b hab ↦ ?_
  let G := SimpleGraph.completeMultipartiteGraph (fun r : Fin k ↦ Fin (n r))
  have hvne : a.1 ≠ b.1 := fun heq ↦ hab (Fin.ext heq)
  let p : Fin k := firstOther hk i
  have hp : p ≠ i := firstOther_ne hk i
  let rp : Σ r : Fin k, Fin (n r) := ⟨p, ⟨0, hn p⟩⟩
  by_cases ha0 : a.1 = 0
  · have hbpos : 0 < b.1 := by omega
    have hb0 : b.1 ≠ 0 := Nat.ne_of_gt hbpos
    have h₁ : G.Adj ⟨i, a⟩ rp := hp.symm
    have h₂ : G.Adj rp ⟨i, b⟩ := hp
    refine ⟨Walk.cons h₁ h₂.toWalk, (Walk.isRainbow_cons_toWalk_iff h₁ h₂ _).mpr ?_⟩
    simp [threeColorPair, ha0, hb0, hbpos, rp, p]
  · have hapos : 0 < a.1 := Nat.pos_of_ne_zero ha0
    by_cases hb0 : b.1 = 0
    · have h₁ : G.Adj ⟨i, a⟩ rp := hp.symm
      have h₂ : G.Adj rp ⟨i, b⟩ := hp
      refine ⟨Walk.cons h₁ h₂.toWalk, (Walk.isRainbow_cons_toWalk_iff h₁ h₂ _).mpr ?_⟩
      simp [threeColorPair, ha0, hapos, hb0, rp, p]
    · have hbpos : 0 < b.1 := Nat.pos_of_ne_zero hb0
      let q : Fin k := secondOther hk i
      have hq : q ≠ i := secondOther_ne hk i
      have hqp : q ≠ firstOther hk i := secondOther_ne_firstOther hk i
      let rq : Σ r : Fin k, Fin (n r) := ⟨q, ⟨0, hn q⟩⟩
      have h₁ : G.Adj ⟨i, a⟩ rp := hp.symm
      have h₂ : G.Adj rp rq := hqp.symm
      have h₃ : G.Adj rq ⟨i, b⟩ := hq
      refine ⟨Walk.cons h₁ (Walk.cons h₂ h₃.toWalk), walk_three_isRainbow h₁ h₂ h₃ ?_ ?_ ?_⟩
      · simp [threeColorPair, ha0, hapos, rp, rq, p]
      · simp [threeColorPair, ha0, hapos, hb0, hbpos, rp, rq, p, hqp]
      · simp [threeColorPair, hb0, hbpos, rp, rq, hqp]

/-- Universal upper bound in Theorem 2.2: every complete `k`-partite graph with `3 ≤ k` and
nonempty parts satisfies `rc(G) ≤ 3`. -/
theorem rainbowConnectionNumber_completeMultipartiteGraph_le_three {k : ℕ} (hk : 3 ≤ k)
    {n : Fin k → ℕ} (hn : ∀ i : Fin k, 1 ≤ n i) :
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).rainbowConnectionNumber ≤
      3 :=
  (isKRainbowConnected_completeMultipartiteGraph_three hk hn).rainbowConnectionNumber_le

/-! ### 4. Lower Bounds `rc(G) ≥ 2` and `rc(G) ≥ 3` -/

/-- Whenever the largest part has size `2 ≤ n_{k-1}`, the complete `k`-partite graph is not
complete and satisfies `2 ≤ rc(G)`. -/
theorem two_le_rainbowConnectionNumber_completeMultipartiteGraph {k : ℕ} (hk : 3 ≤ k)
    {n : Fin k → ℕ} (ht : 2 ≤ n ⟨k - 1, by omega⟩) :
    2 ≤ (SimpleGraph.completeMultipartiteGraph
      (fun i : Fin k ↦ Fin (n i))).rainbowConnectionNumber := by
  let G := SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))
  let iMax : Fin k := ⟨k - 1, by omega⟩
  have ht' : 2 ≤ n iMax := ht
  let u : Σ i : Fin k, Fin (n i) := ⟨iMax, ⟨0, by omega⟩⟩
  let v : Σ i : Fin k, Fin (n i) := ⟨iMax, ⟨1, by omega⟩⟩
  have huv : u ≠ v := fun heq ↦ by
    have := congrArg (fun x : Σ i : Fin k, Fin (n i) ↦ x.2.1) heq
    dsimp [u, v] at this
    omega
  have hnot1 : ¬ G.IsKRainbowConnected 1 := by
    rw [isKRainbowConnected_one_iff]
    intro htop
    have hadj : G.Adj u v := by rw [htop]; exact (top_adj u v).mpr huv
    exact hadj rfl
  exact add_one_le_rainbowConnectionNumber_of_not_isKRainbowConnected hnot1

/-- Pigeonhole obstruction for `2`-rainbow-connectedness: if `2 ^ s < t`, then the complete
`k`-partite graph admits no rainbow-connected `2`-edge-coloring. -/
theorem not_isKRainbowConnected_completeMultipartiteGraph_two {k : ℕ} (hk : 3 ≤ k)
    {n : Fin k → ℕ}
    (hgt : 2 ^ (∑ i ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), n i) <
      n ⟨k - 1, by omega⟩) :
    ¬ (SimpleGraph.completeMultipartiteGraph
      (fun i : Fin k ↦ Fin (n i))).IsKRainbowConnected 2 := by
  let G := SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))
  let iMax : Fin k := ⟨k - 1, by omega⟩
  intro h2
  obtain ⟨c, hc⟩ := isKRainbowConnected_iff.mp h2
  let A := {v : Σ i : Fin k, Fin (n i) // v.1 ≠ iMax}
  let f : Fin (n iMax) → (A → Fin 2) := fun j a ↦ c ⟨s(⟨iMax, j⟩, a.1), a.2.symm⟩
  have hcard : Fintype.card (A → Fin 2) < Fintype.card (Fin (n iMax)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, card_otherParts]
    exact hgt
  obtain ⟨j₁, j₂, hjne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let u : Σ i : Fin k, Fin (n i) := ⟨iMax, j₁⟩
  let v : Σ i : Fin k, Fin (n i) := ⟨iMax, j₂⟩
  have huv : u ≠ v := fun heq ↦
    hjne (Fin.ext (congrArg (fun x : Σ i : Fin k, Fin (n i) ↦ x.2.1) heq))
  obtain ⟨w, h₁, h₂, hcol⟩ := hc.exists_common_adj_of_fin_two huv (fun h ↦ h rfl)
  apply hcol
  have hswap : (⟨s(w, v), h₂⟩ : G.edgeSet) = ⟨s(v, w), h₂.symm⟩ := Subtype.ext Sym2.eq_swap
  rw [hswap]
  exact congrFun hfeq ⟨w, h₁.symm⟩

/-- If `2 ^ s < t`, then `3 ≤ rc(G)`. -/
theorem three_le_rainbowConnectionNumber_completeMultipartiteGraph {k : ℕ} (hk : 3 ≤ k)
    {n : Fin k → ℕ}
    (hgt : 2 ^ (∑ i ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), n i) <
      n ⟨k - 1, by omega⟩) :
    3 ≤ (SimpleGraph.completeMultipartiteGraph
      (fun i : Fin k ↦ Fin (n i))).rainbowConnectionNumber :=
  add_one_le_rainbowConnectionNumber_of_not_isKRainbowConnected
    (not_isKRainbowConnected_completeMultipartiteGraph_two hk hgt)

/-! ### 5. Upper Bound `rc(G) ≤ 2` When `t ≤ 2 ^ s` -/

private def partOffset {k : ℕ} (n : Fin k → ℕ) (i : Fin k) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), n j

private lemma partOffset_add_eq_sum_le {k : ℕ} (n : Fin k → ℕ) (i : Fin k) :
    partOffset n i + n i = ∑ j ∈ Finset.univ.filter (· ≤ i), n j := by
  unfold partOffset
  have hfilt : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext j; simp [le_iff_lt_or_eq, or_comm]
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

private lemma exists_otherPart_idx_eq {k : ℕ} (hk : 3 ≤ k) (n : Fin k → ℕ) {r : ℕ}
    (hr : r < ∑ i ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), n i) :
    ∃ a : {v : Σ i : Fin k, Fin (n i) // v.1 ≠ (⟨k - 1, by omega⟩ : Fin k)},
      partOffset n a.1.1 + a.1.2.1 = r := by
  let iMax : Fin k := ⟨k - 1, by omega⟩
  let S : Finset (Fin k) := (Finset.univ.erase iMax).filter (fun i ↦ partOffset n i ≤ r)
  have h0mem : (⟨0, by omega⟩ : Fin k) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp [iMax] at this; omega
    · have hempty : Finset.univ.filter (fun j : Fin k ↦ j < ⟨0, by omega⟩) = ∅ := by
        ext j; simp [Fin.lt_def]
      simp [partOffset, hempty]
  let i : Fin k := S.max' ⟨⟨0, by omega⟩, h0mem⟩
  have hiS : i ∈ S := Finset.max'_mem S ⟨⟨0, by omega⟩, h0mem⟩
  have hi_ne : i ≠ iMax := (Finset.mem_erase.mp (Finset.mem_filter.mp hiS).1).1
  have hi_le : partOffset n i ≤ r := (Finset.mem_filter.mp hiS).2
  have hi_lt_last : i.1 < k - 1 := by
    have := i.2; have : i.1 ≠ k - 1 := fun h ↦ hi_ne (Fin.ext h); omega
  have hr_lt : r < partOffset n i + n i := by
    rw [partOffset_add_eq_sum_le]
    by_cases hnext : i.1 + 1 < k - 1
    · let iNext : Fin k := ⟨i.1 + 1, by omega⟩
      have hiNext_ne : iNext ≠ iMax := fun h ↦ by
        have := congrArg Fin.val h; dsimp [iNext, iMax] at this; omega
      have hi_lt_next : i < iNext := Fin.lt_def.mpr (by dsimp [iNext]; omega)
      have hnotS : iNext ∉ S := fun hmem ↦
        not_le_of_gt hi_lt_next (Finset.le_max' S iNext hmem)
      have hgt_next : r < partOffset n iNext := by
        by_contra hle; push Not at hle
        exact hnotS (Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hiNext_ne, Finset.mem_univ _⟩, hle⟩)
      have hfilt : Finset.univ.filter (· < iNext) = Finset.univ.filter (· ≤ i) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, iNext]
        omega
      simpa [partOffset, hfilt] using hgt_next
    · have hi_eq : i.1 + 1 = k - 1 := by omega
      have hfilt : Finset.univ.filter (· ≤ i) = Finset.univ.erase iMax := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Fin.le_def,
          and_true]
        have hj := j.2
        have hne : (j ≠ iMax) ↔ j.1 ≠ k - 1 := not_congr Fin.ext_iff
        rw [hne]
        omega
      simpa [hfilt] using hr
  exact ⟨⟨⟨i, ⟨r - partOffset n i, by omega⟩⟩, hi_ne⟩, by dsimp; omega⟩

private lemma mod_ne_of_add_of_lt {c m₁ m₂ t : ℕ} (hm₁ : m₁ < t) (hm₂ : m₂ < t)
    (hne : m₁ ≠ m₂) :
    (c + m₁) % t ≠ (c + m₂) % t := by
  intro hmod
  have hmeq' : Nat.ModEq t m₁ m₂ := Nat.ModEq.add_left_cancel' c hmod
  apply hne
  calc m₁ = m₁ % t := (Nat.mod_eq_of_lt hm₁).symm
    _ = m₂ % t := hmeq'
    _ = m₂ := Nat.mod_eq_of_lt hm₂

private lemma isKRainbowConnected_completeMultipartiteGraph_two_of_lt {k : ℕ} (hk : 3 ≤ k)
    {n : Fin k → ℕ} (hmono : Monotone n)
    (hlt : n ⟨k - 1, by omega⟩ <
      ∑ i ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), n i) :
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).IsKRainbowConnected 2 := by
  let G := SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))
  let iMax : Fin k := ⟨k - 1, by omega⟩
  let t : ℕ := n iMax
  let pairCol : (Σ i : Fin k, Fin (n i)) → (Σ i : Fin k, Fin (n i)) → Fin 2 :=
    fun u v ↦
      if u.1 ≠ iMax ∧ v.1 = iMax then
        if (partOffset n u.1 + u.2.1) % t = v.2.1 then 1 else 0
      else if u.1 = iMax ∧ v.1 ≠ iMax then
        if (partOffset n v.1 + v.2.1) % t = u.2.1 then 1 else 0
      else 0
  have hsymm : ∀ u v, pairCol u v = pairCol v u := by
    intro u v; dsimp [pairCol]
    by_cases hu : u.1 = iMax <;> by_cases hv : v.1 = iMax <;> simp [hu, hv]
  refine isKRainbowConnected_completeMultipartiteGraph_of_symm pairCol hsymm fun i a b hab ↦ ?_
  have hvne : a.1 ≠ b.1 := fun heq ↦ hab (Fin.ext heq)
  by_cases hiMax : i = iMax
  · subst hiMax
    have ha_lt_t : a.1 < t := a.2
    obtain ⟨w, hw_idx⟩ := exists_otherPart_idx_eq hk n (lt_trans ha_lt_t hlt)
    have hwne : w.1.1 ≠ iMax := w.2
    have h₁ : G.Adj ⟨iMax, a⟩ w.1 := hwne.symm
    have h₂ : G.Adj w.1 ⟨iMax, b⟩ := hwne
    have hmod : (partOffset n w.1.1 + w.1.2.1) % t = a.1 := by
      rw [hw_idx, Nat.mod_eq_of_lt ha_lt_t]
    refine ⟨Walk.cons h₁ h₂.toWalk, (Walk.isRainbow_cons_toWalk_iff h₁ h₂ _).mpr ?_⟩
    simp [pairCol, hwne, hmod, hvne]
  · have hle_t : n i ≤ t := le_last_of_monotone hk hmono i
    have hmod_ne : (partOffset n i + a.1) % t ≠ (partOffset n i + b.1) % t :=
      mod_ne_of_add_of_lt (lt_of_lt_of_le a.2 hle_t) (lt_of_lt_of_le b.2 hle_t) hvne
    let idx : Fin (n iMax) := ⟨(partOffset n i + a.1) % t, Nat.mod_lt _ (by omega)⟩
    let w : Σ r : Fin k, Fin (n r) := ⟨iMax, idx⟩
    have h₁ : G.Adj ⟨i, a⟩ w := hiMax
    have h₂ : G.Adj w ⟨i, b⟩ := Ne.symm hiMax
    refine ⟨Walk.cons h₁ h₂.toWalk, (Walk.isRainbow_cons_toWalk_iff h₁ h₂ _).mpr ?_⟩
    simp [pairCol, hiMax, w, idx, hmod_ne.symm]

private lemma card_finset_card_ne_one {α : Type*} [Fintype α] :
    Fintype.card {S : Finset α // S.card ≠ 1} = 2 ^ Fintype.card α - Fintype.card α := by
  classical
  have h1 : (Finset.univ.filter (fun S : Finset α ↦ S.card = 1)).card = Fintype.card α := by
    have heq : Finset.univ.filter (fun S : Finset α ↦ S.card = 1) =
        Finset.univ.image (fun a : α ↦ ({a} : Finset α)) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.card_eq_one]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩
    rw [heq, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Finset α))) (p := fun S : Finset α ↦ S.card = 1)
  rw [Finset.card_univ, Fintype.card_finset, h1] at hsum
  have hcard : Fintype.card {S : Finset α // S.card ≠ 1} =
      (Finset.univ.filter (fun S : Finset α ↦ ¬ S.card = 1)).card := by
    rw [Fintype.card_subtype]
  omega

private lemma isKRainbowConnected_completeMultipartiteGraph_two_of_le {k : ℕ} (hk : 3 ≤ k)
    {n : Fin k → ℕ}
    (hle_s : ∑ i ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), n i ≤
      n ⟨k - 1, by omega⟩)
    (hle_pow : n ⟨k - 1, by omega⟩ ≤
      2 ^ (∑ i ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), n i)) :
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).IsKRainbowConnected 2 := by
  classical
  let G := SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))
  let iMax : Fin k := ⟨k - 1, by omega⟩
  let s : ℕ := ∑ i ∈ Finset.univ.erase iMax, n i
  let t : ℕ := n iMax
  have hst : s ≤ t := hle_s
  have htpow : t ≤ 2 ^ s := hle_pow
  let A := {v : Σ i : Fin k, Fin (n i) // v.1 ≠ iMax}
  have hcardA : Fintype.card A = s := card_otherParts n iMax
  let eA : A ≃ Fin s := Fintype.equivFinOfCardEq hcardA
  let NonSingle := {S : Finset A // S.card ≠ 1}
  have hcardNS : Fintype.card NonSingle = 2 ^ s - s := by
    rw [card_finset_card_ne_one, hcardA]
  let eNS : NonSingle ≃ Fin (Fintype.card NonSingle) := Fintype.equivFin NonSingle
  let colSet : Fin t → Finset A := fun j ↦
    if hj : j.1 < s then {eA.symm ⟨j.1, hj⟩}
    else (eNS.symm ⟨j.1 - s, by have := j.2; omega⟩).1
  have hcolSet_inj : Function.Injective colSet := by
    intro j₁ j₂ hEq
    dsimp [colSet] at hEq
    split_ifs at hEq with h1 h2 h2
    · have hfin : (⟨j₁.1, h1⟩ : Fin s) = ⟨j₂.1, h2⟩ :=
        eA.symm.injective (Finset.singleton_injective hEq)
      have hval : j₁.1 = j₂.1 := congrArg (Fin.val : Fin s → ℕ) hfin
      exact Fin.ext hval
    · have hc1 : ({eA.symm ⟨j₁.1, h1⟩} : Finset A).card = 1 := Finset.card_singleton _
      exact ((eNS.symm ⟨j₂.1 - s, by have := j₂.2; omega⟩).2 (hEq ▸ hc1)).elim
    · have hc2 : ({eA.symm ⟨j₂.1, h2⟩} : Finset A).card = 1 := Finset.card_singleton _
      exact ((eNS.symm ⟨j₁.1 - s, by have := j₁.2; omega⟩).2 (hEq.symm ▸ hc2)).elim
    · have hfin := congrArg Fin.val (eNS.symm.injective (Subtype.ext hEq))
      dsimp at hfin
      exact Fin.ext (by omega)
  let toFinT : ∀ v : Σ i : Fin k, Fin (n i), v.1 = iMax → Fin t :=
    fun v hv ↦ ⟨v.2.1, by dsimp [t]; rw [← hv]; exact v.2.2⟩
  let pairCol : (Σ i : Fin k, Fin (n i)) → (Σ i : Fin k, Fin (n i)) → Fin 2 :=
    fun u v ↦
      if h : u.1 ≠ iMax ∧ v.1 = iMax then
        if (⟨u, h.1⟩ : A) ∈ colSet (toFinT v h.2) then 1 else 0
      else if h' : u.1 = iMax ∧ v.1 ≠ iMax then
        if (⟨v, h'.2⟩ : A) ∈ colSet (toFinT u h'.1) then 1 else 0
      else 0
  have hsymm : ∀ u v, pairCol u v = pairCol v u := by
    intro u v; dsimp [pairCol]
    by_cases hu : u.1 = iMax <;> by_cases hv : v.1 = iMax <;> simp [hu, hv]
  refine isKRainbowConnected_completeMultipartiteGraph_of_symm pairCol hsymm fun i a b hab ↦ ?_
  let c₀ : Sym2 (Σ r : Fin k, Fin (n r)) → Fin 2 := Sym2.lift ⟨pairCol, hsymm⟩
  by_cases hiMax : i = iMax
  · subst hiMax
    have hsetne : colSet a ≠ colSet b := fun h ↦ hab (hcolSet_inj h)
    have hex : ∃ w : A, ¬ (w ∈ colSet a ↔ w ∈ colSet b) := by
      by_contra hall; push Not at hall; exact hsetne (Finset.ext hall)
    obtain ⟨w, hw⟩ := hex
    have h₁ : G.Adj ⟨iMax, a⟩ w.1 := w.2.symm
    have h₂ : G.Adj w.1 ⟨iMax, b⟩ := w.2
    have hcol1 : EdgeLabeling.ofSym2 G c₀ ⟨s(⟨iMax, a⟩, w.1), h₁⟩ =
        if w ∈ colSet a then 1 else 0 := by
      simp [c₀, pairCol, w.2, toFinT]
    have hcol2 : EdgeLabeling.ofSym2 G c₀ ⟨s(w.1, ⟨iMax, b⟩), h₂⟩ =
        if w ∈ colSet b then 1 else 0 := by
      simp [c₀, pairCol, w.2, toFinT]
    refine ⟨Walk.cons h₁ h₂.toWalk, (Walk.isRainbow_cons_toWalk_iff h₁ h₂ _).mpr ?_⟩
    rw [hcol1, hcol2]
    by_cases h1 : w ∈ colSet a <;> by_cases h2 : w ∈ colSet b
    · exact (hw ⟨fun _ ↦ h2, fun _ ↦ h1⟩).elim
    · simp [h1, h2]
    · simp [h1, h2]
    · exact (hw ⟨fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim⟩).elim
  · let a₁ : A := ⟨⟨i, a⟩, hiMax⟩
    let a₂ : A := ⟨⟨i, b⟩, hiMax⟩
    have ha_ne : a₁ ≠ a₂ := fun h ↦ hab (by
      have hval := congrArg (fun x : A ↦ x.1.2.1) h
      exact Fin.ext hval)
    let colIdx : Fin t := ⟨(eA a₁).1, lt_of_lt_of_le (eA a₁).2 hst⟩
    let w : Σ r : Fin k, Fin (n r) := ⟨iMax, colIdx⟩
    have h₁ : G.Adj ⟨i, a⟩ w := hiMax
    have h₂ : G.Adj w ⟨i, b⟩ := Ne.symm hiMax
    have hcolj : colSet colIdx = {a₁} := by simp [colSet, colIdx, (eA a₁).2]
    have hcol1 : EdgeLabeling.ofSym2 G c₀ ⟨s(⟨i, a⟩, w), h₁⟩ =
        if a₁ ∈ colSet colIdx then 1 else 0 := by
      simp [c₀, pairCol, hiMax, w, toFinT, a₁]
    have hcol2 : EdgeLabeling.ofSym2 G c₀ ⟨s(w, ⟨i, b⟩), h₂⟩ =
        if a₂ ∈ colSet colIdx then 1 else 0 := by
      simp [c₀, pairCol, hiMax, w, toFinT, a₂]
    refine ⟨Walk.cons h₁ h₂.toWalk, (Walk.isRainbow_cons_toWalk_iff h₁ h₂ _).mpr ?_⟩
    rw [hcol1, hcol2, hcolj]
    simp [ha_ne.symm]

/-- Whenever `t ≤ 2 ^ s`, the complete `k`-partite graph is `2`-rainbow-connected. -/
theorem isKRainbowConnected_completeMultipartiteGraph_two {k : ℕ} (hk : 3 ≤ k)
    {n : Fin k → ℕ} (hmono : Monotone n)
    (hle : n ⟨k - 1, by omega⟩ ≤
      2 ^ (∑ i ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), n i)) :
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).IsKRainbowConnected 2 := by
  by_cases hlt : n ⟨k - 1, by omega⟩ <
      ∑ i ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), n i
  · exact isKRainbowConnected_completeMultipartiteGraph_two_of_lt hk hmono hlt
  · exact isKRainbowConnected_completeMultipartiteGraph_two_of_le hk (not_lt.mp hlt) hle

/-- Whenever `t ≤ 2 ^ s`, `rc(G) ≤ 2`. -/
theorem rainbowConnectionNumber_completeMultipartiteGraph_le_two {k : ℕ} (hk : 3 ≤ k)
    {n : Fin k → ℕ} (hmono : Monotone n)
    (hle : n ⟨k - 1, by omega⟩ ≤
      2 ^ (∑ i ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), n i)) :
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).rainbowConnectionNumber ≤
      2 :=
  (isKRainbowConnected_completeMultipartiteGraph_two hk hmono hle).rainbowConnectionNumber_le

/-! ### 6. Master Theorem 2.2 (Natural-Number and Piecewise Ceiling Forms) -/

/-- Exact evaluation of `min 3 ⌈t ^ (1 / s)⌉₊` for `2 ≤ s` and `2 ≤ t`: it equals `2` when
`t ≤ 2 ^ s` and `3` when `2 ^ s < t`. -/
theorem min_three_ceil_rpow_inv_eq {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    min 3 ⌈(t : ℝ) ^ (1 / (s : ℝ))⌉₊ = if t ≤ 2 ^ s then 2 else 3 := by
  set x : ℝ := (t : ℝ) ^ (1 / (s : ℝ))
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_pos : (0 : ℝ) < 1 / (s : ℝ) := one_div_pos.mpr hs_pos
  have hx_gt_one : (1 : ℝ) < x :=
    Real.one_lt_rpow (Nat.one_lt_cast.mpr (by omega)) hinv_pos
  have hceil_ge_two : 2 ≤ ⌈x⌉₊ := by
    by_contra hlt
    have hx_le1 : x ≤ (1 : ℕ) := Nat.ceil_le.mp (by omega)
    norm_num at hx_le1
    linarith
  have hx_nonneg : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg t) _
  have hpow_eq : ((2 ^ s : ℕ) : ℝ) = (2 : ℝ) ^ (s : ℝ) := by
    rw [Real.rpow_natCast]; norm_cast
  have hx_le_two_iff : x ≤ 2 ↔ t ≤ 2 ^ s := by
    constructor
    · intro hx2
      have h1 : x ^ (s : ℝ) ≤ (2 : ℝ) ^ (s : ℝ) :=
        Real.rpow_le_rpow hx_nonneg hx2 (le_of_lt hs_pos)
      have hxs : x ^ (s : ℝ) = (t : ℝ) := by
        dsimp [x]
        rw [← Real.rpow_mul (Nat.cast_nonneg t), one_div_mul_cancel (ne_of_gt hs_pos),
          Real.rpow_one]
      rw [hxs, ← hpow_eq] at h1
      exact Nat.cast_le.mp h1
    · intro hle
      have h1 : (t : ℝ) ≤ (2 : ℝ) ^ (s : ℝ) := by rw [← hpow_eq]; exact Nat.cast_le.mpr hle
      have h2 : x ≤ ((2 : ℝ) ^ (s : ℝ)) ^ (1 / (s : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg t) h1 (le_of_lt hinv_pos)
      have h2s : ((2 : ℝ) ^ (s : ℝ)) ^ (1 / (s : ℝ)) = 2 := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_one_div_cancel (ne_of_gt hs_pos), Real.rpow_one]
      rwa [h2s] at h2
  have hceil_le_two_iff : ⌈x⌉₊ ≤ 2 ↔ t ≤ 2 ^ s := by
    rw [Nat.ceil_le]; simpa using hx_le_two_iff
  split_ifs with hle
  · have : ⌈x⌉₊ = 2 := by have := hceil_le_two_iff.mpr hle; omega
    rw [this]; rfl
  · have : 3 ≤ ⌈x⌉₊ := by have := mt hceil_le_two_iff.mp hle; omega
    exact min_eq_left this

/-- Theorem 2.2 (`\label{Thm:2}`, `main.tex:92-101`, citing Chartrand et al. 2008), natural-number
threshold form: for a complete `k`-partite graph `G = K_{n_0, ..., n_{k-1}}` with `3 ≤ k`,
`1 ≤ n i`, and `Monotone n`, setting `s = ∑_{i < k-1} n_i` and `t = n_{k-1}`,
`rc(G) = 1` if `t = 1`, `2` if `2 ≤ t ≤ 2 ^ s`, and `3` if `2 ^ s < t`. -/
theorem thm2_rainbowConnectionNumber_completeMultipartiteGraph_nat {k : ℕ} (hk : 3 ≤ k)
    {n : Fin k → ℕ} (hn : ∀ i : Fin k, 1 ≤ n i) (hmono : Monotone n) :
    let iMax : Fin k := ⟨k - 1, by omega⟩
    let s : ℕ := ∑ i ∈ Finset.univ.erase iMax, n i
    let t : ℕ := n iMax
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).rainbowConnectionNumber =
      if t = 1 then 1 else if t ≤ 2 ^ s then 2 else 3 := by
  intro iMax s t
  have ht_pos : 1 ≤ t := hn iMax
  by_cases ht1 : t = 1
  · simp only [ht1, ↓reduceIte]
    exact thm2_rainbowConnectionNumber_eq_one hk hn hmono ht1
  · have ht2 : 2 ≤ t := by omega
    simp only [ht1, ↓reduceIte]
    split_ifs with hpow
    · exact le_antisymm
        (rainbowConnectionNumber_completeMultipartiteGraph_le_two hk hmono hpow)
        (two_le_rainbowConnectionNumber_completeMultipartiteGraph hk ht2)
    · exact le_antisymm
        (rainbowConnectionNumber_completeMultipartiteGraph_le_three hk hn)
        (three_le_rainbowConnectionNumber_completeMultipartiteGraph hk (Nat.lt_of_not_ge hpow))

/-- Theorem 2.2 (`\label{Thm:2}`, `main.tex:92-101`, citing Chartrand et al. 2008):
for a complete `k`-partite graph `G = K_{n_0, ..., n_{k-1}}` with `3 ≤ k`, `1 ≤ n i`, and
`Monotone n`, setting `s = ∑_{i < k-1} n_i` and `t = n_{k-1}`,
`rc(G) = 1` if `t = 1`, `2` if `t ≥ 2` and `s > t`, and `min 3 ⌈t ^ (1 / s)⌉₊` if `s ≤ t`. -/
theorem thm2_rainbowConnectionNumber_completeMultipartiteGraph {k : ℕ} (hk : 3 ≤ k)
    {n : Fin k → ℕ} (hn : ∀ i : Fin k, 1 ≤ n i) (hmono : Monotone n) :
    let iMax : Fin k := ⟨k - 1, by omega⟩
    let s : ℕ := ∑ i ∈ Finset.univ.erase iMax, n i
    let t : ℕ := n iMax
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin k ↦ Fin (n i))).rainbowConnectionNumber =
      if t = 1 then 1
      else if s > t then 2
      else (min 3 ⌈(t : ℝ) ^ (1 / (s : ℝ))⌉₊ : ℕ∞) := by
  intro iMax s t
  have hnat := thm2_rainbowConnectionNumber_completeMultipartiteGraph_nat hk hn hmono
  change (SimpleGraph.completeMultipartiteGraph
      (fun i : Fin k ↦ Fin (n i))).rainbowConnectionNumber =
    if t = 1 then 1 else if t ≤ 2 ^ s then 2 else 3 at hnat
  rw [hnat]
  have hs2 : 2 ≤ s := two_le_sum_erase_last hk n hn
  have ht_pos : 1 ≤ t := hn iMax
  by_cases ht1 : t = 1
  · simp [ht1]
  · have ht2 : 2 ≤ t := by omega
    simp only [ht1, ↓reduceIte]
    by_cases hst : s > t
    · have hpow : t ≤ 2 ^ s := le_of_lt (lt_trans hst (Nat.lt_two_pow_self (n := s)))
      simp [hst, hpow]
    · simp only [hst, ↓reduceIte]
      have hmin : min (3 : ℕ∞) (⌈(t : ℝ) ^ (1 / (s : ℝ))⌉₊ : ℕ∞) =
          ((min 3 ⌈(t : ℝ) ^ (1 / (s : ℝ))⌉₊ : ℕ) : ℕ∞) := by
        rcases le_total 3 ⌈(t : ℝ) ^ (1 / (s : ℝ))⌉₊ with h | h
        · rw [min_eq_left h]
          exact min_eq_left (by exact_mod_cast h)
        · rw [min_eq_right h]
          exact min_eq_right (by exact_mod_cast h)
      rw [hmin, min_three_ceil_rpow_inv_eq hs2 ht2]
      split_ifs <;> norm_cast

/-! ### 7. Concrete Non-Vacuity Witnesses for All Regimes of Theorem 2.2 -/

/-- Non-vacuity witness for Regime 1 (`t = 1`): `rc(K_{1, 1, 1}) = 1`. -/
theorem thm2_witness_regime_one :
    (SimpleGraph.completeMultipartiteGraph
      (fun _ : Fin 3 ↦ Fin 1)).rainbowConnectionNumber = 1 :=
  thm2_rainbowConnectionNumber_eq_one (k := 3) (by decide)
    (n := fun _ ↦ 1) (fun _ ↦ le_rfl) monotone_const rfl

/-- Non-vacuity witness for Regime 2 (`2 ≤ t` and `s > t`): for `K_{2, 2, 2}`, `s = 4 > 2 = t`
and `rc(K_{2, 2, 2}) = 2`. -/
theorem thm2_witness_regime_two :
    (SimpleGraph.completeMultipartiteGraph
      (fun _ : Fin 3 ↦ Fin 2)).rainbowConnectionNumber = 2 := by
  have h := thm2_rainbowConnectionNumber_completeMultipartiteGraph_nat (k := 3) (by decide)
    (n := fun _ ↦ 2) (fun _ ↦ by decide) monotone_const
  simpa [Fin.sum_univ_three] using h

/-- Non-vacuity witness for Regime 3a (`s ≤ t` and `t ≤ 2 ^ s`): for `K_{1, 1, 4}`, `s = 2`,
`t = 4 = 2 ^ 2`, and `rc(K_{1, 1, 4}) = 2`. -/
theorem thm2_witness_regime_three_two :
    (SimpleGraph.completeMultipartiteGraph
      (fun i : Fin 3 ↦ Fin (if i = 2 then 4 else 1))).rainbowConnectionNumber = 2 := by
  have hmono : Monotone (fun i : Fin 3 ↦ if i = 2 then 4 else 1) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have hs : (∑ i ∈ Finset.univ.erase (2 : Fin 3), if i = 2 then 4 else 1) = 2 := by decide
  have h := thm2_rainbowConnectionNumber_completeMultipartiteGraph_nat (k := 3) (by decide)
    (n := fun i : Fin 3 ↦ if i = 2 then 4 else 1) (fun i ↦ by fin_cases i <;> decide) hmono
  simpa [hs] using h

/-- Non-vacuity witness for Regime 3b (`s ≤ t` and `2 ^ s < t`): for `K_{1, 1, 5}`, `s = 2`,
`t = 5 > 2 ^ 2`, and `rc(K_{1, 1, 5}) = 3`. -/
theorem thm2_witness_regime_three_three :
    (SimpleGraph.completeMultipartiteGraph
      (fun i : Fin 3 ↦ Fin (if i = 2 then 5 else 1))).rainbowConnectionNumber = 3 := by
  have hmono : Monotone (fun i : Fin 3 ↦ if i = 2 then 5 else 1) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have hs : (∑ i ∈ Finset.univ.erase (2 : Fin 3), if i = 2 then 5 else 1) = 2 := by decide
  have h := thm2_rainbowConnectionNumber_completeMultipartiteGraph_nat (k := 3) (by decide)
    (n := fun i : Fin 3 ↦ if i = 2 then 5 else 1) (fun i ↦ by fin_cases i <;> decide) hmono
  simpa [hs] using h

end Papers.arxiv_2311_10308
