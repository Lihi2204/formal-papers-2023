module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roldan Pozo, "Approximation algorithms for
   k-median problems on complex networks: theory and practice", arXiv:2312.07644,
   https://arxiv.org/abs/2312.07644. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Notation, Definitions, and Core $k$-Median Identities

This module formalizes the foundational definitions and mathematical identities from Section 2
(`main.tex:107-172`) of Roldan Pozo, *"Approximation algorithms for k-median problems on complex
networks: theory and practice"* (`arXiv:2312.07644`), under standard Lean axioms.

## Main definitions

- `vertexSetDist`: shortest-path distance `d(v, S) = min_{u ∈ S} d(v, u)` from a vertex to a
  finite vertex subset (`main.tex:114, 144`).
- `farness`: farness metric `F(S) = ∑_{v ∈ V \ S} d(v, S)` (`eqn:farness`, `main.tex:116`).
- `avgDist`: normalized farness / average distance `A(S) = F(S) / |V \ S|` (`eq:avgdist`,
  `main.tex:121`).
- `IsKMedianSolution`, `optimalKMedian`, `relativeError`: the $k$-median problem
  (`def:kmedian`, `main.tex:110-113`), optimal value `M*(k)` (`eq:optimal`, `main.tex:129`),
  and relative approximation error (`main.tex:223`).
- `neighborhood`, `vertexShell`, `setShell`: distance-1 neighborhood `N(a)` and $p$-th level
  neighborhood shells `N^{(p)}(a)` and `N^{(p)}(S)` (`main.tex:143-145`).
- `argmaxSet`, `argminSet`, `argmaxK`, `argminK`: single-element and top-$k$ sequence sets
  (`eq:argmax`, `eq:argmaxk`, `main.tex:155-171`).

## Main results

- `isKMedianSolution_iff_avgDist_le`, `isKMedianSolution_iff_avgDist_eq_optimal`,
  `isKMedianSolution_iff_mem_argminSet`: equivalence between minimizing `F(S)` and minimizing
  `A(S)` over $k$-element subsets (`main.tex:124, 132-139`).
- `farness_eq_sum_card_setShell`: shell-decomposition identity `F(S) = ∑_{p=0}^D p · |N^{(p)}(S)|`
  (`eqn:FSp`, `main.tex:149`).
- `avgDist_eq_one_iff_isDominatingSet`: `A(S) = 1` iff `S` is a dominating set
  (`CslibFrontier`'s `SimpleGraph.IsDominatingSet`, corresponding to `main.tex:670`).
- `argmaxK_nonempty`, `argmaxK_image_card`, `argmaxK_one_iff`, `argmaxK_comp_of_strictMono`:
  existence, cardinality, and strict-monotonicity invariance of top-$k$ sequences.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2312_07644

/-! ### Vertex-to-set distance -/

section VertexSetDist

variable {V : Type*} (G : SimpleGraph V)

/-- Shortest-path distance `d(v, S) = min_{u ∈ S} d(v, u)` from a vertex `v` to a finite set of
vertices `S` (`main.tex:114, 144`). Returns `0` when `S` is empty. -/
noncomputable def vertexSetDist (v : V) (S : Finset V) : ℕ :=
  if hS : S.Nonempty then S.inf' hS (fun u ↦ G.dist v u) else 0

/-- Evaluation of `vertexSetDist` on a nonempty finite vertex subset as `Finset.inf'`. -/
theorem vertexSetDist_eq_inf' (v : V) {S : Finset V} (hS : S.Nonempty) :
    vertexSetDist G v S = S.inf' hS (fun u ↦ G.dist v u) := by
  simp only [vertexSetDist, hS, ↓reduceDIte]

/-- Symmetry of vertex-to-set distance: `min_{u ∈ S} d(v, u) = min_{u ∈ S} d(u, v)`
(`main.tex:144`). -/
theorem vertexSetDist_symm (v : V) {S : Finset V} (hS : S.Nonempty) :
    vertexSetDist G v S = S.inf' hS (fun u ↦ G.dist u v) := by
  simp only [vertexSetDist, hS, ↓reduceDIte]
  congr 1
  ext u
  exact SimpleGraph.dist_comm

/-- Distance from `v` to a nonempty set `S` is at most `d(v, u)` for every `u ∈ S`. -/
theorem vertexSetDist_le_dist {v u : V} {S : Finset V} (hu : u ∈ S) :
    vertexSetDist G v S ≤ G.dist v u := by
  have hS : S.Nonempty := ⟨u, hu⟩
  simp only [vertexSetDist, hS, ↓reduceDIte]
  exact Finset.inf'_le (fun w ↦ G.dist v w) hu

/-- Lower bound characterization of `vertexSetDist`. -/
theorem le_vertexSetDist_iff {v : V} {S : Finset V} (hS : S.Nonempty) {m : ℕ} :
    m ≤ vertexSetDist G v S ↔ ∀ u ∈ S, m ≤ G.dist v u := by
  simp only [vertexSetDist, hS, ↓reduceDIte, Finset.le_inf'_iff]

/-- Distance to `S` is achieved by some vertex `u ∈ S`. -/
theorem exists_mem_dist_eq_vertexSetDist (v : V) {S : Finset V} (hS : S.Nonempty) :
    ∃ u ∈ S, G.dist v u = vertexSetDist G v S := by
  simp only [vertexSetDist, hS, ↓reduceDIte]
  obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_inf' hS (fun u ↦ G.dist v u)
  exact ⟨u, hu, heq.symm⟩

/-- Distance from a vertex in `S` to `S` is `0`. -/
theorem vertexSetDist_eq_zero_of_mem {v : V} {S : Finset V} (hv : v ∈ S) :
    vertexSetDist G v S = 0 :=
  Nat.eq_zero_of_le_zero ((vertexSetDist_le_dist G hv).trans_eq SimpleGraph.dist_self)

/-- Distance to a singleton `{u}` equals graph distance `d(v, u)`. -/
@[simp]
theorem vertexSetDist_singleton (v u : V) :
    vertexSetDist G v {u} = G.dist v u := by
  simp only [vertexSetDist, Finset.singleton_nonempty, ↓reduceDIte, Finset.inf'_singleton]

/-- Antitonicity of `vertexSetDist` in the target vertex set `S`. -/
theorem vertexSetDist_anti (v : V) {S T : Finset V} (hS : S.Nonempty) (hST : S ⊆ T) :
    vertexSetDist G v T ≤ vertexSetDist G v S := by
  rw [le_vertexSetDist_iff G hS]
  intro u hu
  exact vertexSetDist_le_dist G (hST hu)

/-- In a connected graph, `d(v, S) = 0` iff `v ∈ S` for nonempty `S`. -/
theorem vertexSetDist_eq_zero_iff {G : SimpleGraph V} (hG : G.Connected) {v : V} {S : Finset V}
    (hS : S.Nonempty) : vertexSetDist G v S = 0 ↔ v ∈ S := by
  constructor
  · intro h0
    obtain ⟨u, hu, hdu⟩ := exists_mem_dist_eq_vertexSetDist G v hS
    rw [h0] at hdu
    have hvu : v = u := (hG.dist_eq_zero_iff).mp hdu
    rwa [hvu]
  · exact vertexSetDist_eq_zero_of_mem G

/-- In a connected graph, every vertex outside nonempty `S` has `d(v, S) ≥ 1`. -/
theorem one_le_vertexSetDist_of_not_mem {G : SimpleGraph V} (hG : G.Connected) {v : V}
    {S : Finset V} (hS : S.Nonempty) (hv : v ∉ S) : 1 ≤ vertexSetDist G v S := by
  have hne : vertexSetDist G v S ≠ 0 := by
    intro h0
    exact hv ((vertexSetDist_eq_zero_iff hG hS).mp h0)
  omega

/-- In a connected graph, `d(v, S) = 1` iff `v ∉ S` and `v` is adjacent to some vertex of `S`. -/
theorem vertexSetDist_eq_one_iff {G : SimpleGraph V} (hG : G.Connected) {v : V} {S : Finset V}
    (hS : S.Nonempty) : vertexSetDist G v S = 1 ↔ v ∉ S ∧ ∃ u ∈ S, G.Adj v u := by
  constructor
  · intro h1
    have hv : v ∉ S := by
      intro hmem
      have := vertexSetDist_eq_zero_of_mem G hmem
      omega
    obtain ⟨u, hu, hdu⟩ := exists_mem_dist_eq_vertexSetDist G v hS
    rw [h1] at hdu
    exact ⟨hv, u, hu, SimpleGraph.dist_eq_one_iff_adj.mp hdu⟩
  · rintro ⟨hv, u, hu, hadj⟩
    have hle : vertexSetDist G v S ≤ 1 := by
      calc vertexSetDist G v S ≤ G.dist v u := vertexSetDist_le_dist G hu
        _ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    have hge : 1 ≤ vertexSetDist G v S := one_le_vertexSetDist_of_not_mem hG hS hv
    omega

/-- In a connected finite graph, `d(v, S) ≤ diam(G)` for every vertex `v` and nonempty set `S`. -/
theorem vertexSetDist_le_diam [Finite V] {G : SimpleGraph V} (hG : G.Connected) (v : V)
    {S : Finset V} (hS : S.Nonempty) : vertexSetDist G v S ≤ G.diam := by
  obtain ⟨u, hu⟩ := hS
  have : Nonempty V := ⟨v⟩
  have hne : G.ediam ≠ ⊤ := (SimpleGraph.connected_iff_ediam_ne_top).mp hG
  exact (vertexSetDist_le_dist G hu).trans (SimpleGraph.dist_le_diam hne)

/-- Adjacent vertices differ in distance to `S` by at most `1`. -/
theorem vertexSetDist_le_add_one_of_adj {G : SimpleGraph V} (hG : G.Connected) {v w : V}
    (hadj : G.Adj v w) {S : Finset V} (hS : S.Nonempty) :
    vertexSetDist G v S ≤ vertexSetDist G w S + 1 := by
  obtain ⟨u, hu, hdu⟩ := exists_mem_dist_eq_vertexSetDist G w hS
  calc vertexSetDist G v S ≤ G.dist v u := vertexSetDist_le_dist G hu
    _ ≤ G.dist v w + G.dist w u := hG.dist_triangle
    _ = 1 + vertexSetDist G w S := by rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj, hdu]
    _ = vertexSetDist G w S + 1 := Nat.add_comm 1 _

/-- If `d(v, S) = t + 1` in a connected graph, then `v` has a neighbor `w` with `d(w, S) = t`. -/
theorem exists_adj_vertexSetDist_eq {G : SimpleGraph V} (hG : G.Connected) {v : V} {S : Finset V}
    (hS : S.Nonempty) {t : ℕ} (hdist : vertexSetDist G v S = t + 1) :
    ∃ w, G.Adj v w ∧ vertexSetDist G w S = t := by
  obtain ⟨u, hu, hdu⟩ := exists_mem_dist_eq_vertexSetDist G v hS
  rw [hdist] at hdu
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v u
  rw [hdu] at hp
  cases p with
  | nil => simp at hp
  | @cons _ w _ hadj q =>
    refine ⟨w, hadj, ?_⟩
    have hq_len : q.length = t := by
      simp only [SimpleGraph.Walk.length_cons] at hp
      omega
    have hle : vertexSetDist G w S ≤ t := by
      calc vertexSetDist G w S ≤ G.dist w u := vertexSetDist_le_dist G hu
        _ ≤ q.length := SimpleGraph.dist_le q
        _ = t := hq_len
    have hge : t ≤ vertexSetDist G w S := by
      have h1 := vertexSetDist_le_add_one_of_adj hG hadj hS
      omega
    omega

/-- Graph isomorphism invariance of `vertexSetDist`. -/
theorem vertexSetDist_iso {W : Type*} [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) (S : Finset V) :
    vertexSetDist H (e v) (S.image e) = vertexSetDist G v S := by
  by_cases hS : S.Nonempty
  · have hSe : (S.image e).Nonempty := hS.image e
    simp only [vertexSetDist, hS, hSe, ↓reduceDIte, Finset.inf'_image]
    congr 1
    ext u
    exact e.dist_eq v u
  · have hSe : ¬ (S.image e).Nonempty := by
      simpa only [Finset.image_nonempty] using hS
    simp only [vertexSetDist, hS, hSe, ↓reduceDIte]

end VertexSetDist

/-! ### Farness, average distance, and the $k$-median problem -/

section FarnessAndKMedian

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The farness metric `F(S) = ∑_{v ∈ V \ S} d(v, S)` (`eqn:farness`, `main.tex:116`). -/
noncomputable def farness (S : Finset V) : ℕ := by
  classical
  exact ∑ v ∈ Finset.univ \ S, vertexSetDist G v S

/-- Explicit formula for `farness` with any `DecidableEq` instance. -/
theorem farness_eq_sum_sdiff [DecidableEq V] (S : Finset V) :
    farness G S = ∑ v ∈ Finset.univ \ S, vertexSetDist G v S := by
  unfold farness
  congr 1
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]

/-- The farness sum over `V \ S` equals the sum over all `v ∈ V`, since `d(v, S) = 0` for
`v ∈ S`. -/
theorem farness_eq_sum_univ (S : Finset V) :
    farness G S = ∑ v : V, vertexSetDist G v S := by
  classical
  rw [farness_eq_sum_sdiff]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro v _ hv
  have hvS : v ∈ S := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hv
    exact hv
  exact vertexSetDist_eq_zero_of_mem G hvS

/-- Farness is antitone in the seed set `S`. -/
theorem farness_anti {S T : Finset V} (hS : S.Nonempty) (hST : S ⊆ T) :
    farness G T ≤ farness G S := by
  rw [farness_eq_sum_univ G T, farness_eq_sum_univ G S]
  exact Finset.sum_le_sum fun v _ ↦ vertexSetDist_anti G v hS hST

/-- Explicit denominator formula `|V \ S| = |V| - |S|`. -/
private theorem card_univ_sdiff [DecidableEq V] (S : Finset V) :
    (Finset.univ \ S).card = Fintype.card V - S.card := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]

/-- In a connected graph, `F(S) ≥ |V| - |S|` for every nonempty `S`. -/
theorem card_sub_le_farness {G : SimpleGraph V} (hG : G.Connected) {S : Finset V}
    (hS : S.Nonempty) : Fintype.card V - S.card ≤ farness G S := by
  classical
  rw [← card_univ_sdiff S, farness_eq_sum_sdiff]
  calc (Finset.univ \ S).card = ∑ _v ∈ Finset.univ \ S, 1 := by simp
    _ ≤ ∑ v ∈ Finset.univ \ S, vertexSetDist G v S := by
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
      exact one_le_vertexSetDist_of_not_mem hG hS hvS

/-- In a connected graph, `F(S) ≤ diam(G) · (|V| - |S|)` for every nonempty `S`. -/
theorem farness_le_diam_mul_card_sub {G : SimpleGraph V} (hG : G.Connected) {S : Finset V}
    (hS : S.Nonempty) : farness G S ≤ G.diam * (Fintype.card V - S.card) := by
  classical
  rw [← card_univ_sdiff S, farness_eq_sum_sdiff]
  calc ∑ v ∈ Finset.univ \ S, vertexSetDist G v S
      ≤ ∑ _v ∈ Finset.univ \ S, G.diam :=
        Finset.sum_le_sum fun v _ ↦ vertexSetDist_le_diam hG v hS
    _ = (Finset.univ \ S).card * G.diam := by simp
    _ = G.diam * (Finset.univ \ S).card := Nat.mul_comm _ _

/-- In a connected graph, `F(S) = |V| - |S|` iff `S` is a dominating set of `G`
(connecting `main.tex:670` to `CslibFrontier`'s `SimpleGraph.IsDominatingSet`). -/
theorem farness_eq_card_sub_iff_isDominatingSet {G : SimpleGraph V} (hG : G.Connected)
    {S : Finset V} (hS : S.Nonempty) :
    farness G S = Fintype.card V - S.card ↔ G.IsDominatingSet (S : Set V) := by
  classical
  rw [← card_univ_sdiff S, farness_eq_sum_sdiff, SimpleGraph.isDominatingSet_iff]
  constructor
  · intro heq v
    by_cases hv : v ∈ S
    · exact Or.inl hv
    · right
      have hge : ∀ w ∈ Finset.univ \ S, 1 ≤ vertexSetDist G w S := fun w hw ↦
        one_le_vertexSetDist_of_not_mem hG hS (Finset.mem_sdiff.mp hw).2
      have hvmem : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      have hsum : ∑ w ∈ Finset.univ \ S, vertexSetDist G w S = ∑ _w ∈ Finset.univ \ S, 1 := by
        simpa using heq
      have h1 : vertexSetDist G v S = 1 := by
        by_contra hne
        have hlt : 1 < vertexSetDist G v S := lt_of_le_of_ne (hge v hvmem) (Ne.symm hne)
        have hstrict := Finset.sum_lt_sum hge ⟨v, hvmem, hlt⟩
        omega
      obtain ⟨_, u, hu, hadj⟩ := (vertexSetDist_eq_one_iff hG hS).mp h1
      exact ⟨u, hu, hadj⟩
  · intro hdom
    have hval : ∀ v ∈ Finset.univ \ S, vertexSetDist G v S = 1 := by
      intro v hv
      have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
      rcases hdom v with hmem | ⟨u, hu, hadj⟩
      · exact (hvS hmem).elim
      · exact (vertexSetDist_eq_one_iff hG hS).mpr ⟨hvS, u, hu, hadj⟩
    rw [Finset.sum_congr rfl hval]
    simp

/-- Graph isomorphism invariance of `farness`. -/
theorem farness_iso {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    farness H (S.image e) = farness G S := by
  rw [farness_eq_sum_univ H (S.image e), farness_eq_sum_univ G S]
  refine Fintype.sum_equiv e.toEquiv.symm _ _ fun w ↦ ?_
  have h := vertexSetDist_iso e (e.symm w) S
  rwa [e.apply_symm_apply] at h

/-- Average distance / normalized farness metric `A(S) = F(S) / |V \ S|` (`eq:avgdist`,
`main.tex:121`). -/
noncomputable def avgDist (S : Finset V) : ℝ :=
  (farness G S : ℝ) / ((Fintype.card V - S.card : ℕ) : ℝ)

/-- Ratio formula `A(S) = F(S) / (|V| - |S|)`. -/
theorem avgDist_eq_div (S : Finset V) :
    avgDist G S = (farness G S : ℝ) / ((Fintype.card V - S.card : ℕ) : ℝ) := by
  rfl

/-- Formula `A(S) = F(S) / |V \ S|` matching `eq:avgdist` (`main.tex:121`). -/
theorem avgDist_eq_farness_div_card_sdiff [DecidableEq V] (S : Finset V) :
    avgDist G S = (farness G S : ℝ) / ((Finset.univ \ S).card : ℝ) := by
  rw [avgDist, card_univ_sdiff]

/-- Nonnegativity of `avgDist`. -/
theorem avgDist_nonneg (S : Finset V) : 0 ≤ avgDist G S := by
  unfold avgDist
  positivity

/-- In a connected graph, `1 ≤ A(S)` for any nonempty proper subset `S ⊂ V` (`main.tex:670`). -/
theorem one_le_avgDist {G : SimpleGraph V} (hG : G.Connected) {S : Finset V} (hS : S.Nonempty)
    (hlt : S.card < Fintype.card V) : 1 ≤ avgDist G S := by
  unfold avgDist
  have hpos : (0 : ℝ) < ((Fintype.card V - S.card : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
  rw [one_le_div hpos]
  exact Nat.cast_le.mpr (card_sub_le_farness hG hS)

/-- In a connected graph, `A(S) ≤ diam(G)` for any nonempty subset `S ⊆ V`. -/
theorem avgDist_le_diam {G : SimpleGraph V} (hG : G.Connected) {S : Finset V} (hS : S.Nonempty) :
    avgDist G S ≤ G.diam := by
  unfold avgDist
  by_cases h0 : Fintype.card V - S.card = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < ((Fintype.card V - S.card : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_iff₀ hpos]
    exact_mod_cast farness_le_diam_mul_card_sub hG hS

/-- In a connected graph, `A(S) = 1` iff `S` is a dominating set (for nonempty proper `S ⊂ V`,
formalizing the minimum-distance remark in `main.tex:670`). -/
theorem avgDist_eq_one_iff_isDominatingSet {G : SimpleGraph V} (hG : G.Connected) {S : Finset V}
    (hS : S.Nonempty) (hlt : S.card < Fintype.card V) :
    avgDist G S = 1 ↔ G.IsDominatingSet (S : Set V) := by
  unfold avgDist
  have hne : ((Fintype.card V - S.card : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hlt)
  rw [div_eq_one_iff_eq hne, Nat.cast_inj]
  exact farness_eq_card_sub_iff_isDominatingSet hG hS

/-- For two proper vertex subsets of equal cardinality, comparing `A` is equivalent to comparing
`F` (`main.tex:124`). -/
theorem avgDist_le_iff_farness_le {S T : Finset V} (hcard : S.card = T.card)
    (hlt : S.card < Fintype.card V) : avgDist G S ≤ avgDist G T ↔ farness G S ≤ farness G T := by
  unfold avgDist
  rw [← hcard]
  have hpos : (0 : ℝ) < ((Fintype.card V - S.card : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
  rw [div_le_div_iff_of_pos_right hpos, Nat.cast_le]

/-- Graph isomorphism invariance of `avgDist`. -/
theorem avgDist_iso {W : Type*} [Fintype W] [DecidableEq W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (S : Finset V) :
    avgDist H (S.image e) = avgDist G S := by
  unfold avgDist
  rw [farness_iso e S, Fintype.card_congr e.toEquiv,
    Finset.card_image_of_injective S e.injective]

/-- The collection `S|_k` of all `k`-element subsets of a finite set `S` (`main.tex:145`). -/
def kSubsets {α : Type*} (k : ℕ) (S : Finset α) : Finset (Finset α) :=
  Finset.powersetCard k S

/-- Equality between `kSubsets` and `Finset.powersetCard`. -/
theorem kSubsets_eq_powersetCard {α : Type*} (k : ℕ) (S : Finset α) :
    kSubsets k S = Finset.powersetCard k S := by
  rfl

/-- Cardinality of `V|_k` equals `binom(|V|, k)` (`main.tex:102`). -/
theorem card_kSubsets_univ (k : ℕ) :
    (kSubsets k (Finset.univ : Finset V)).card = (Fintype.card V).choose k := by
  rw [kSubsets, Finset.card_powersetCard, Finset.card_univ]

/-- Membership in `kSubsets k Finset.univ` is equivalent to having cardinality `k`. -/
theorem mem_kSubsets_univ_iff {k : ℕ} {S : Finset V} :
    S ∈ kSubsets k (Finset.univ : Finset V) ↔ S.card = k := by
  simp only [kSubsets, Finset.mem_powersetCard, Finset.subset_univ, true_and]

/-- `kSubsets k Finset.univ` is nonempty whenever `k ≤ |V|`. -/
theorem kSubsets_univ_nonempty {k : ℕ} (hk : k ≤ Fintype.card V) :
    (kSubsets k (Finset.univ : Finset V)).Nonempty := by
  rw [← Finset.card_pos, card_kSubsets_univ]
  exact Nat.choose_pos hk

/-- Definition 2.1 (`def:kmedian`, `main.tex:110-113`): a `k`-element vertex subset `S` is a
$k$-median solution of `G` if it minimizes the farness metric `F(S)` over all `k`-element
subsets of `V`. -/
def IsKMedianSolution (k : ℕ) (S : Finset V) : Prop :=
  S.card = k ∧ ∀ T : Finset V, T.card = k → farness G S ≤ farness G T

/-- Characterization of `IsKMedianSolution` in terms of farness `F`. -/
theorem isKMedianSolution_iff {k : ℕ} {S : Finset V} :
    IsKMedianSolution G k S ↔ S.card = k ∧ ∀ T : Finset V, T.card = k → farness G S ≤ farness G T
    := by
  rfl

/-- The true optimal $k$-median average-distance value `M*(k) = min_{|S|=k} A(S)`
(`eq:optimal`, `main.tex:129`). Returns `0` when `k > |V|`. -/
noncomputable def optimalKMedian (k : ℕ) : ℝ :=
  if h : (kSubsets k (Finset.univ : Finset V)).Nonempty then
    (kSubsets k (Finset.univ : Finset V)).inf' h (avgDist G)
  else 0

/-- Relative approximation error `(A(S) - M*(k)) / M*(k)` (`main.tex:223`). -/
noncomputable def relativeError (k : ℕ) (S : Finset V) : ℝ :=
  (avgDist G S - optimalKMedian G k) / optimalKMedian G k

/-- `M*(k) ≤ A(S)` for every `k`-element subset `S`. -/
theorem optimalKMedian_le_avgDist {k : ℕ} {S : Finset V} (hS : S.card = k) :
    optimalKMedian G k ≤ avgDist G S := by
  have hmem : S ∈ kSubsets k (Finset.univ : Finset V) := mem_kSubsets_univ_iff.mpr hS
  have hne : (kSubsets k (Finset.univ : Finset V)).Nonempty := ⟨S, hmem⟩
  simp only [optimalKMedian, hne, ↓reduceDIte]
  exact Finset.inf'_le (avgDist G) hmem

/-- `M*(k)` is attained by some `k`-element subset whenever `k ≤ |V|`. -/
theorem exists_avgDist_eq_optimalKMedian {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = k ∧ avgDist G S = optimalKMedian G k := by
  have hne : (kSubsets k (Finset.univ : Finset V)).Nonempty := kSubsets_univ_nonempty hk
  obtain ⟨S, hS, hmin⟩ := Finset.exists_mem_eq_inf' hne (avgDist G)
  refine ⟨S, mem_kSubsets_univ_iff.mp hS, ?_⟩
  simp only [optimalKMedian, hne, ↓reduceDIte, hmin]

/-- For `k < |V|`, minimizing farness `F` is equivalent to minimizing average distance `A`
(`main.tex:124`). -/
theorem isKMedianSolution_iff_avgDist_le {k : ℕ} (hk : k < Fintype.card V) {S : Finset V} :
    IsKMedianSolution G k S ↔ S.card = k ∧ ∀ T : Finset V, T.card = k → avgDist G S ≤ avgDist G T
    := by
  constructor
  · rintro ⟨hS, hmin⟩
    refine ⟨hS, fun T hT ↦ ?_⟩
    rw [avgDist_le_iff_farness_le G (hS.trans hT.symm) (hS ▸ hk)]
    exact hmin T hT
  · rintro ⟨hS, hmin⟩
    refine ⟨hS, fun T hT ↦ ?_⟩
    rw [← avgDist_le_iff_farness_le G (hS.trans hT.symm) (hS ▸ hk)]
    exact hmin T hT

/-- Characterization `main.tex:134`: for `k < |V|`, `S` is a $k$-median solution iff `|S| = k`
and `A(S) = M*(k)`. -/
theorem isKMedianSolution_iff_avgDist_eq_optimal {k : ℕ} (hk : k < Fintype.card V)
    {S : Finset V} : IsKMedianSolution G k S ↔ S.card = k ∧ avgDist G S = optimalKMedian G k := by
  rw [isKMedianSolution_iff_avgDist_le G hk]
  constructor
  · rintro ⟨hS, hmin⟩
    refine ⟨hS, le_antisymm ?_ (optimalKMedian_le_avgDist G hS)⟩
    have hne : (kSubsets k (Finset.univ : Finset V)).Nonempty :=
      kSubsets_univ_nonempty (Nat.le_of_lt hk)
    simp only [optimalKMedian, hne, ↓reduceDIte, Finset.le_inf'_iff]
    intro T hT
    exact hmin T (mem_kSubsets_univ_iff.mp hT)
  · rintro ⟨hS, heq⟩
    refine ⟨hS, fun T hT ↦ ?_⟩
    rw [heq]
    exact optimalKMedian_le_avgDist G hT

/-- Existence of a $k$-median solution for every `k ≤ |V|`. -/
theorem exists_isKMedianSolution {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∃ S : Finset V, IsKMedianSolution G k S := by
  have hne : (kSubsets k (Finset.univ : Finset V)).Nonempty := kSubsets_univ_nonempty hk
  obtain ⟨S, hS, hmin⟩ := Finset.exists_mem_eq_inf' hne (farness G)
  refine ⟨S, mem_kSubsets_univ_iff.mp hS, fun T hT ↦ ?_⟩
  rw [← hmin]
  exact Finset.inf'_le (farness G) (mem_kSubsets_univ_iff.mpr hT)

/-- Lower bound `1 ≤ M*(k)` for a connected graph and `1 ≤ k < |V|`. -/
theorem one_le_optimalKMedian {G : SimpleGraph V} (hG : G.Connected) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k < Fintype.card V) : 1 ≤ optimalKMedian G k := by
  obtain ⟨S, hS, heq⟩ := exists_avgDist_eq_optimalKMedian G (Nat.le_of_lt hk2)
  rw [← heq]
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  exact one_le_avgDist hG hne (hS ▸ hk2)

/-- Upper bound `M*(k) ≤ diam(G)` for a connected graph and `1 ≤ k ≤ |V|`. -/
theorem optimalKMedian_le_diam {G : SimpleGraph V} (hG : G.Connected) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ Fintype.card V) : optimalKMedian G k ≤ G.diam := by
  obtain ⟨S, hS, heq⟩ := exists_avgDist_eq_optimalKMedian G hk2
  rw [← heq]
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  exact avgDist_le_diam hG hne

/-- Nonnegativity of relative approximation error for any `k`-element candidate `S` in a
connected graph (`1 ≤ k < |V|`). -/
theorem relativeError_nonneg {G : SimpleGraph V} (hG : G.Connected) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k < Fintype.card V) {S : Finset V} (hS : S.card = k) :
    0 ≤ relativeError G k S := by
  unfold relativeError
  have hpos : 0 < optimalKMedian G k :=
    lt_of_lt_of_le zero_lt_one (one_le_optimalKMedian hG hk1 hk2)
  have hle : optimalKMedian G k ≤ avgDist G S := optimalKMedian_le_avgDist G hS
  exact div_nonneg (sub_nonneg.mpr hle) hpos.le

end FarnessAndKMedian

/-! ### Neighborhoods, shells, and shell decomposition of farness -/

section NeighborhoodShells

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Distance-1 neighborhood `N(a) = {b ∈ V | d(a, b) = 1}` (`main.tex:143`). -/
noncomputable def neighborhood (a : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun b ↦ G.dist a b = 1)

/-- The distance-1 neighborhood equals Mathlib's `G.neighborFinset a` (`main.tex:143`). -/
theorem neighborhood_eq_neighborFinset [DecidableRel G.Adj] (a : V) :
    neighborhood G a = G.neighborFinset a := by
  classical
  ext b
  simp only [neighborhood, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.mem_neighborFinset, SimpleGraph.dist_eq_one_iff_adj]

/-- Cardinality of `N(a)` equals `G.degree a` (`main.tex:144`). -/
theorem card_neighborhood_eq_degree [DecidableRel G.Adj] (a : V) :
    (neighborhood G a).card = G.degree a := by
  rw [neighborhood_eq_neighborFinset, SimpleGraph.card_neighborFinset_eq_degree]

/-- The $p$-th level neighborhood shell `N^{(p)}(a) = {b ∈ V | d(a, b) = p}` of a single vertex
(`main.tex:144`). -/
noncomputable def vertexShell (p : ℕ) (a : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun b ↦ G.dist a b = p)

/-- The $p$-th level neighborhood shell `N^{(p)}(S) = {b ∈ V | d(S, b) = p}` of a vertex set `S`
(`main.tex:144`). -/
noncomputable def setShell (p : ℕ) (S : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun b ↦ vertexSetDist G b S = p)

/-- Membership characterization of `setShell`. -/
theorem mem_setShell_iff {p : ℕ} {S : Finset V} {b : V} :
    b ∈ setShell G p S ↔ vertexSetDist G b S = p := by
  classical
  simp only [setShell, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `setShell` of a singleton `{a}` agrees with `vertexShell`. -/
theorem setShell_singleton (p : ℕ) (a : V) :
    setShell G p {a} = vertexShell G p a := by
  classical
  ext b
  simp only [setShell, vertexShell, Finset.mem_filter, Finset.mem_univ, true_and,
    vertexSetDist_singleton, SimpleGraph.dist_comm]

/-- In a connected graph, the `0`-th shell `N^{(0)}(S)` is `S` itself for nonempty `S`. -/
theorem setShell_zero {G : SimpleGraph V} (hG : G.Connected) {S : Finset V} (hS : S.Nonempty) :
    setShell G 0 S = S := by
  ext b
  rw [mem_setShell_iff, vertexSetDist_eq_zero_iff hG hS]

/-- In a connected graph, the `1`-st shell `N^{(1)}(S)` consists of all neighbors of `S` outside
`S`. -/
theorem setShell_one [DecidableEq V] [DecidableRel G.Adj] (hG : G.Connected) {S : Finset V}
    (hS : S.Nonempty) :
    setShell G 1 S = S.biUnion (fun u ↦ G.neighborFinset u) \ S := by
  ext b
  rw [mem_setShell_iff, vertexSetDist_eq_one_iff hG hS, Finset.mem_sdiff, Finset.mem_biUnion]
  constructor
  · rintro ⟨hb, u, hu, hadj⟩
    exact ⟨⟨u, hu, (SimpleGraph.mem_neighborFinset G u b).mpr hadj.symm⟩, hb⟩
  · rintro ⟨⟨u, hu, hmem⟩, hb⟩
    exact ⟨hb, u, hu, ((SimpleGraph.mem_neighborFinset G u b).mp hmem).symm⟩

/-- Shells at distinct distances are pairwise disjoint. -/
theorem pairwiseDisjoint_setShell (S : Finset V) :
    (Set.univ : Set ℕ).PairwiseDisjoint (fun p ↦ setShell G p S) := by
  intro p _ q _ hpq
  change Disjoint (setShell G p S) (setShell G q S)
  rw [Finset.disjoint_left]
  intro b hbp hbq
  have hp := (mem_setShell_iff G).mp hbp
  have hq := (mem_setShell_iff G).mp hbq
  exact hpq (hp.symm.trans hq)

/-- In a connected graph, shells for `0 ≤ p ≤ diam(G)` partition `V`. -/
theorem biUnion_setShell_eq_univ [DecidableEq V] {G : SimpleGraph V} (hG : G.Connected)
    {S : Finset V} (hS : S.Nonempty) :
    (Finset.range (G.diam + 1)).biUnion (fun p ↦ setShell G p S) = Finset.univ := by
  ext b
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_setShell_iff, Finset.mem_univ, iff_true]
  exact ⟨vertexSetDist G b S, Nat.lt_succ_of_le (vertexSetDist_le_diam hG b hS), rfl⟩

/-- In a connected graph, the shell cardinalities sum to `|V|`. -/
theorem sum_card_setShell {G : SimpleGraph V} (hG : G.Connected) {S : Finset V} (hS : S.Nonempty) :
    ∑ p ∈ Finset.range (G.diam + 1), (setShell G p S).card = Fintype.card V := by
  classical
  have hdisj :
      (↑(Finset.range (G.diam + 1)) : Set ℕ).PairwiseDisjoint (fun p ↦ setShell G p S) :=
    (pairwiseDisjoint_setShell G S).subset (Set.subset_univ _)
  rw [← Finset.card_biUnion hdisj, biUnion_setShell_eq_univ hG hS, Finset.card_univ]

/-- Equation `eqn:FSp` (`main.tex:149`): the farness metric equals the distance-weighted sum of
neighborhood shell cardinalities `F(S) = ∑_{p=0}^D p · |N^{(p)}(S)|`. -/
theorem farness_eq_sum_card_setShell {G : SimpleGraph V} (hG : G.Connected) {S : Finset V}
    (hS : S.Nonempty) :
    farness G S = ∑ p ∈ Finset.range (G.diam + 1), p * (setShell G p S).card := by
  classical
  rw [farness_eq_sum_univ G S]
  have hdisj :
      (↑(Finset.range (G.diam + 1)) : Set ℕ).PairwiseDisjoint (fun p ↦ setShell G p S) :=
    (pairwiseDisjoint_setShell G S).subset (Set.subset_univ _)
  conv_lhs => rw [← biUnion_setShell_eq_univ hG hS]
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hconst : ∀ v ∈ setShell G p S, vertexSetDist G v S = p := fun v hv ↦
    (mem_setShell_iff G).mp hv
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

end NeighborhoodShells

/-! ### `argmax`, `argmin`, and top-$k$ sequences `argmax[k]`, `argmin[k]` -/

section ArgmaxAndTopK

variable {α β : Type*} [LinearOrder β]

/-- Set of maximizers `argmax_{x ∈ S} f(x)` (`eq:argmax`, `main.tex:158`). -/
def argmaxSet (S : Finset α) (f : α → β) : Finset α :=
  S.filter (fun s ↦ ∀ x ∈ S, f x ≤ f s)

/-- Membership characterization of `argmaxSet`. -/
theorem mem_argmaxSet_iff {S : Finset α} {f : α → β} {s : α} :
    s ∈ argmaxSet S f ↔ s ∈ S ∧ ∀ x ∈ S, f x ≤ f s := by
  simp only [argmaxSet, Finset.mem_filter]

/-- Set of minimizers `argmin_{x ∈ S} f(x)` (`main.tex:138, 170`). -/
def argminSet (S : Finset α) (f : α → β) : Finset α :=
  S.filter (fun s ↦ ∀ x ∈ S, f s ≤ f x)

/-- Membership characterization of `argminSet`. -/
theorem mem_argminSet_iff {S : Finset α} {f : α → β} {s : α} :
    s ∈ argminSet S f ↔ s ∈ S ∧ ∀ x ∈ S, f s ≤ f x := by
  simp only [argminSet, Finset.mem_filter]

/-- Equivalence with the `max f(S)` formulation in `eq:argmax` (`main.tex:158`). -/
theorem mem_argmaxSet_iff_eq_sup' {S : Finset α} (hS : S.Nonempty) {f : α → β} {s : α} :
    s ∈ argmaxSet S f ↔ s ∈ S ∧ f s = S.sup' hS f := by
  simp only [argmaxSet, Finset.mem_filter]
  constructor
  · rintro ⟨hs, hmax⟩
    refine ⟨hs, le_antisymm (Finset.le_sup' f hs) ?_⟩
    exact Finset.sup'_le hS f hmax
  · rintro ⟨hs, heq⟩
    refine ⟨hs, fun x hx ↦ ?_⟩
    rw [heq]
    exact Finset.le_sup' f hx

/-- Equivalence with the `min f(S)` formulation of `argmin`. -/
theorem mem_argminSet_iff_eq_inf' {S : Finset α} (hS : S.Nonempty) {f : α → β} {s : α} :
    s ∈ argminSet S f ↔ s ∈ S ∧ f s = S.inf' hS f := by
  simp only [argminSet, Finset.mem_filter]
  constructor
  · rintro ⟨hs, hmin⟩
    refine ⟨hs, le_antisymm ?_ (Finset.inf'_le f hs)⟩
    exact Finset.le_inf' hS f hmin
  · rintro ⟨hs, heq⟩
    refine ⟨hs, fun x hx ↦ ?_⟩
    rw [heq]
    exact Finset.inf'_le f hx

/-- Every nonempty finite set admits a maximizer. -/
theorem argmaxSet_nonempty {S : Finset α} (hS : S.Nonempty) (f : α → β) :
    (argmaxSet S f).Nonempty := by
  obtain ⟨s, hs, heq⟩ := Finset.exists_mem_eq_sup' hS f
  exact ⟨s, (mem_argmaxSet_iff_eq_sup' hS).mpr ⟨hs, heq.symm⟩⟩

/-- Every nonempty finite set admits a minimizer. -/
theorem argminSet_nonempty {S : Finset α} (hS : S.Nonempty) (f : α → β) :
    (argminSet S f).Nonempty := by
  obtain ⟨s, hs, heq⟩ := Finset.exists_mem_eq_inf' hS f
  exact ⟨s, (mem_argminSet_iff_eq_inf' hS).mpr ⟨hs, heq.symm⟩⟩

/-- Characterization `main.tex:138`: for `k < |V|`, `S` is a $k$-median solution iff
`S ∈ argmin_{|T|=k} A(T)`. -/
theorem isKMedianSolution_iff_mem_argminSet {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : k < Fintype.card V) {S : Finset V} :
    IsKMedianSolution G k S ↔ S ∈ argminSet (kSubsets k (Finset.univ : Finset V)) (avgDist G) := by
  rw [isKMedianSolution_iff_avgDist_le G hk]
  simp only [argminSet, Finset.mem_filter, mem_kSubsets_univ_iff]

/-- Top-`k` sequence set `argmax[k]_{x ∈ S} f(x)` (`eq:argmaxk`, `main.tex:165-168`): all
injective `k`-tuples `(x_1, …, x_k)` in `S` such that at each position `i`, `x_i` maximizes `f`
over the remaining elements `S \ {x_1, …, x_{i-1}}`. -/
def argmaxK (k : ℕ) (S : Finset α) (f : α → β) : Set (Fin k → α) :=
  { x | (∀ i, x i ∈ S) ∧ Function.Injective x ∧
        ∀ i : Fin k, ∀ s ∈ S, (∀ j : Fin k, j < i → s ≠ x j) → f s ≤ f (x i) }

/-- Membership characterization of `argmaxK`. -/
theorem mem_argmaxK_iff {k : ℕ} {S : Finset α} {f : α → β} {x : Fin k → α} :
    x ∈ argmaxK k S f ↔
      (∀ i, x i ∈ S) ∧ Function.Injective x ∧
        ∀ i : Fin k, ∀ s ∈ S, (∀ j : Fin k, j < i → s ≠ x j) → f s ≤ f (x i) := by
  rfl

/-- Bottom-`k` sequence set `argmin[k]_{x ∈ S} f(x)` (`main.tex:170`). -/
def argminK (k : ℕ) (S : Finset α) (f : α → β) : Set (Fin k → α) :=
  { x | (∀ i, x i ∈ S) ∧ Function.Injective x ∧
        ∀ i : Fin k, ∀ s ∈ S, (∀ j : Fin k, j < i → s ≠ x j) → f (x i) ≤ f s }

/-- Membership characterization of `argminK`. -/
theorem mem_argminK_iff {k : ℕ} {S : Finset α} {f : α → β} {x : Fin k → α} :
    x ∈ argminK k S f ↔
      (∀ i, x i ∈ S) ∧ Function.Injective x ∧
        ∀ i : Fin k, ∀ s ∈ S, (∀ j : Fin k, j < i → s ≠ x j) → f (x i) ≤ f s := by
  rfl

/-- Every sequence in `argmaxK k S f` is nonincreasing in `f`-value (`main.tex:166`). -/
theorem argmaxK_antitone {k : ℕ} {S : Finset α} {f : α → β} {x : Fin k → α}
    (hx : x ∈ argmaxK k S f) {i j : Fin k} (hij : i < j) : f (x j) ≤ f (x i) := by
  rcases hx with ⟨hmem, hinj, htop⟩
  refine htop i (x j) (hmem j) fun l hli hEq ↦ ?_
  have hjl : j = l := hinj hEq
  omega

/-- Every sequence in `argminK k S f` is nondecreasing in `f`-value (`main.tex:170`). -/
theorem argminK_monotone {k : ℕ} {S : Finset α} {f : α → β} {x : Fin k → α}
    (hx : x ∈ argminK k S f) {i j : Fin k} (hij : i < j) : f (x i) ≤ f (x j) := by
  rcases hx with ⟨hmem, hinj, hbot⟩
  refine hbot i (x j) (hmem j) fun l hli hEq ↦ ?_
  have hjl : j = l := hinj hEq
  omega

/-- The vertex set `{x_1, …, x_k}` extracted from a sequence in `argmaxK k S f` has cardinality
exactly `k` and is a subset of `S`. -/
theorem argmaxK_image_card [DecidableEq α] {k : ℕ} {S : Finset α} {f : α → β} {x : Fin k → α}
    (hx : x ∈ argmaxK k S f) :
    (Finset.univ.image x).card = k ∧ Finset.univ.image x ⊆ S := by
  rcases hx with ⟨hmem, hinj, _⟩
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hmem i

/-- For `k = 1`, `argmaxK 1 S f` coincides with `argmaxSet S f`. -/
theorem argmaxK_one_iff {S : Finset α} {f : α → β} {x : Fin 1 → α} :
    x ∈ argmaxK 1 S f ↔ x 0 ∈ argmaxSet S f := by
  simp only [argmaxK, argmaxSet, Set.mem_ofPred_eq, Finset.mem_filter]
  constructor
  · rintro ⟨hmem, _, htop⟩
    refine ⟨hmem 0, fun s hs ↦ htop 0 s hs fun j hj ↦ ?_⟩
    exact (Nat.not_lt_zero j.val hj).elim
  · rintro ⟨hmem, hmax⟩
    refine ⟨fun i ↦ ?_, fun i j _ ↦ Subsingleton.elim i j, fun i s hs _ ↦ ?_⟩
    · simpa [Subsingleton.elim i 0] using hmem
    · simpa [Subsingleton.elim i 0] using hmax s hs

/-- Existence of a top-`k` sequence whenever `k ≤ |S|`. -/
theorem argmaxK_nonempty {k : ℕ} {S : Finset α} (hk : k ≤ S.card) (f : α → β) :
    (argmaxK k S f).Nonempty := by
  classical
  induction k generalizing S with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := argmaxSet_nonempty hS f
    have haS : a ∈ S := (Finset.mem_filter.mp ha).1
    have hamax : ∀ s ∈ S, f s ≤ f a := (Finset.mem_filter.mp ha).2
    have hcard' : k ≤ (S.erase a).card := by
      rw [Finset.card_erase_of_mem haS]
      omega
    obtain ⟨y, hy_mem, hy_inj, hy_top⟩ := ih hcard'
    refine ⟨Fin.cons a y, ?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact haS
      | succ j => exact Finset.mem_of_mem_erase (hy_mem j)
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j' =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hij
          exact ((Finset.mem_erase.mp (hy_mem j')).1 hij.symm).elim
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hij
          exact ((Finset.mem_erase.mp (hy_mem i')).1 hij).elim
        | succ j' =>
          simp only [Fin.cons_succ] at hij
          exact congrArg Fin.succ (hy_inj hij)
    · intro i s hs hprev
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        exact hamax s hs
      | succ i' =>
        simp only [Fin.cons_succ]
        have hsa : s ≠ a := hprev 0 (Fin.succ_pos i')
        refine hy_top i' s (Finset.mem_erase.mpr ⟨hsa, hs⟩) fun j hj ↦ ?_
        have hlt : j.succ < i'.succ := Fin.succ_lt_succ_iff.mpr hj
        simpa only [Fin.cons_succ] using hprev j.succ hlt

/-- Existence of a bottom-`k` sequence whenever `k ≤ |S|`. -/
theorem argminK_nonempty {k : ℕ} {S : Finset α} (hk : k ≤ S.card) (f : α → β) :
    (argminK k S f).Nonempty := by
  obtain ⟨x, hx⟩ := argmaxK_nonempty (β := βᵒᵈ) hk (fun a ↦ OrderDual.toDual (f a))
  exact ⟨x, hx⟩

/-- Strictly monotone post-composition preserves `argmaxK` (used to identify Pozo's unnormalized
PageRank ordering with `PaperLib`'s normalized `SimpleGraph.pageRankVec` ordering). -/
theorem argmaxK_comp_of_strictMono {γ : Type*} [LinearOrder γ] {k : ℕ} {S : Finset α}
    {f : α → β} {g : β → γ} (hg : StrictMono g) :
    argmaxK k S (g ∘ f) = argmaxK k S f := by
  ext x
  simp only [argmaxK, Set.mem_ofPred_eq, Function.comp_apply, hg.le_iff_le]

end ArgmaxAndTopK

end Papers.arxiv_2312_07644
