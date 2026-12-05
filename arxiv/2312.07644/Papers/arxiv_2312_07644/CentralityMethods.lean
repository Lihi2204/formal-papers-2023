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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fin.VecNotation
public import PaperLib.Combinatorics.SimpleGraph.Centrality.Basic
public import PaperLib.Combinatorics.SimpleGraph.Centrality.Distance
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Papers.arxiv_2312_07644.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Section 3.1–3.7: Centrality Orderings and the VoteRank Algorithm

This module formalizes the seven deterministic centrality-based $k$-median approximation
algorithms from Sections 3.1–3.7 (`main.tex:227-349`) of Roldan Pozo, *"Approximation algorithms
for k-median problems on complex networks: theory and practice"* (`arXiv:2312.07644`), under
standard Lean axioms, directly reusing `PaperLib` degeneracy, degree centrality, and closeness
centrality APIs.

## Main definitions

- `degreeTopK` (§3.1): top-`k` vertex orderings by degree (`main.tex:231`).
- `extendedDegree`, `extendedDegreeTopK` (§3.2): sum of neighbor degrees `deg^+(v)`
  (`main.tex:243, 247`).
- `pozoPageRankStep`, `pozoPageRank`, `pageRankTopK` (§3.3): Pozo's PageRank fixed-point operator
  and unique stationary centrality via Banach contraction on `PiLp 1` (`main.tex:256, 261`).
- `avgDegree`, `defaultVoteRankPenalty`, `VoteRankState`, `voteRankScore`, `VoteRankStep`,
  `VoteRankRun` (§3.4, Algorithm 1 `algo:VoteRank`, `main.tex:267-300`).
- `corePeelStep`, `kCoreVertices`, `coreNumber`, `coreCentrality`, `coreTopK` (§3.5): iterative
  `i`-core peeling, vertex core-number `c(v)`, and neighbor-sum coreness `C(v)`
  (`main.tex:305-314`).
- `extendedCoreCentrality`, `extendedCoreTopK` (§3.6): extended coreness `C^+(v)`
  (`main.tex:322, 326`).
- `hirschIndex`, `hirschSet`, `vertexHIndex`, `hIndexTopK` (§3.7): general Hirsch index and
  vertex H-index `H(v)` (`main.tex:334-346`).

## Main results

- `unnormalizedClosenessCentrality_eq_inv_farness`,
  `isKMedianSolution_one_iff_mem_argmax_closeness`: 1-median solutions coincide with maximizers
  of `PaperLib`'s `SimpleGraph.unnormalizedClosenessCentrality`.
- `card_setShell_one_le_sum_degree`: universal neighborhood subadditivity
  `|N^{(1)}(S)| ≤ ∑_{a ∈ S} deg(a)` (clarifying the reversed wording in `main.tex:234`).
- `sum_extendedDegree_eq_sum_sq_degree`: `∑_v deg^+(v) = ∑_v deg(v)^2`.
- `pozoPageRank_fixedPoint`, `pozoPageRank_unique_fixedPoint`,
  `l1_dist_iterate_pozoPageRankStep_le`, `sum_pozoPageRank`, `one_sub_le_pozoPageRank`,
  `pozoPageRank_pathGraph_three`, `pozoPageRank_pathGraph_three_damping85`: existence, uniqueness,
  geometric `ℓ¹` convergence, positivity, sum identity, and exact `δ = 0.85` formula on `P_3`.
- `voteRankRun_invariants`, `voteRank_first_step_mem_argmax_degree`, `voteRankRun_exists`:
  invariants, round-1 degree-maximum property, distinctness, and existence for Algorithm 1.
- `mem_kCoreVertices_iff_le_coreNumber`, `sup'_coreNumber_eq_degeneracy`,
  `coreCentrality_eq_degree_of_isTree`: `k`-core characterization and equality between maximum
  core-number and `PaperLib`'s `SimpleGraph.degeneracy`.
- `coreNumber_le_vertexHIndex`, `vertexHIndex_le_degree`, `hirschIndex_paper_example`: the
  sandwich inequality `c(v) ≤ H(v) ≤ deg(v)` (`main.tex:334`) and `[13, 16, 27, 9, 2] ↦ 4`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2312_07644

/-! ### Bridge between 1-median and `PaperLib` closeness centrality -/

section ClosenessBridge

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- For any single vertex `v`, `PaperLib`'s unnormalized closeness centrality is the exact
reciprocal of the singleton farness `F({v})`. -/
theorem unnormalizedClosenessCentrality_eq_inv_farness (v : V) :
    G.unnormalizedClosenessCentrality v = (farness G {v} : ℝ)⁻¹ := by
  rw [G.unnormalizedClosenessCentrality_eq_inv_sum_dist, farness_eq_sum_univ]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [vertexSetDist_singleton, SimpleGraph.dist_comm]

/-- In a connected graph with `|V| ≥ 2`, `{v}` is a `1`-median solution iff `v` maximizes
`PaperLib`'s `SimpleGraph.unnormalizedClosenessCentrality`. -/
theorem isKMedianSolution_one_iff_mem_argmax_closeness {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (v : V) :
    IsKMedianSolution G 1 {v} ↔ v ∈ argmaxSet Finset.univ G.unnormalizedClosenessCentrality := by
  have hpos : ∀ u : V, (0 : ℝ) < (farness G {u} : ℝ) := by
    intro u
    have hge : Fintype.card V - ({u} : Finset V).card ≤ farness G {u} :=
      card_sub_le_farness hG (Finset.singleton_nonempty u)
    rw [Finset.card_singleton] at hge
    exact Nat.cast_pos.mpr (by omega)
  rw [isKMedianSolution_iff, mem_argmaxSet_iff]
  simp only [Finset.card_singleton, Finset.mem_univ, true_and,
    unnormalizedClosenessCentrality_eq_inv_farness]
  constructor
  · intro hmin u _
    have hle : farness G {v} ≤ farness G {u} := hmin {u} (Finset.card_singleton u)
    exact inv_anti₀ (hpos v) (Nat.cast_le.mpr hle)
  · intro hmax T hT
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hT
    have hinv : (farness G {u} : ℝ)⁻¹ ≤ (farness G {v} : ℝ)⁻¹ := hmax u trivial
    have hle : (farness G {v} : ℝ) ≤ (farness G {u} : ℝ) :=
      (inv_le_inv₀ (hpos u) (hpos v)).mp hinv
    exact Nat.cast_le.mp hle

end ClosenessBridge

/-! ### Section 3.1: Degree ordering -/

section DegreeOrdering

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Top-`k` vertex sequences under degree ordering `X_degree(k)` (`main.tex:231`). -/
def degreeTopK (k : ℕ) : Set (Fin k → V) :=
  argmaxK k Finset.univ (fun v ↦ G.degree v)

/-- Membership characterization of `degreeTopK`. -/
theorem mem_degreeTopK_iff {k : ℕ} {x : Fin k → V} :
    x ∈ degreeTopK G k ↔ x ∈ argmaxK k Finset.univ (fun v ↦ G.degree v) := by
  rfl

/-- Degree ordering coincides with ordering by `PaperLib`'s `SimpleGraph.degreeCentrality`. -/
theorem degreeTopK_eq_degreeCentrality_argmaxK (k : ℕ) :
    degreeTopK G k = argmaxK k Finset.univ G.degreeCentrality := by
  have hfn : G.degreeCentrality = (Nat.cast : ℕ → ℝ) ∘ (fun v ↦ G.degree v) := by
    ext v
    exact G.degreeCentrality_apply v
  rw [hfn, argmaxK_comp_of_strictMono Nat.strictMono_cast]
  rfl

end DegreeOrdering

/-- Exact neighborhood subadditivity (`main.tex:234`): the aggregate distance-1 neighborhood
`N^{(1)}(S)` of any nonempty subset `S` has cardinality at most the sum of individual degrees
`∑_{a ∈ S} deg(a)`. (In `main.tex:234`, the prose reverses the comparison direction when describing
neighborhood overlap; see `README.md` `## Formalization Notes`.) -/
theorem card_setShell_one_le_sum_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {S : Finset V} (hS : S.Nonempty) :
    (setShell G 1 S).card ≤ ∑ a ∈ S, G.degree a := by
  classical
  rw [setShell_one G hG hS]
  calc (S.biUnion (fun u ↦ G.neighborFinset u) \ S).card
      ≤ (S.biUnion (fun u ↦ G.neighborFinset u)).card := Finset.card_le_card Finset.sdiff_subset
    _ ≤ ∑ u ∈ S, (G.neighborFinset u).card := Finset.card_biUnion_le
    _ = ∑ u ∈ S, G.degree u := by
      refine Finset.sum_congr rfl fun u _ ↦ G.card_neighborFinset_eq_degree u

/-! ### Section 3.2: Extended degree ordering -/

section ExtendedDegree

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Extended degree centrality `deg^+(v) = ∑_{x ∈ N(v)} deg(x)` (`main.tex:243`). -/
def extendedDegree (v : V) : ℕ :=
  ∑ x ∈ G.neighborFinset v, G.degree x

/-- Sum formula for `extendedDegree`. -/
theorem extendedDegree_eq_sum (v : V) :
    extendedDegree G v = ∑ x ∈ G.neighborFinset v, G.degree x := by
  rfl

/-- Top-`k` vertex sequences under extended degree ordering `X_{degree+}(k)` (`main.tex:247`). -/
def extendedDegreeTopK (k : ℕ) : Set (Fin k → V) :=
  argmaxK k Finset.univ (extendedDegree G)

/-- Membership characterization of `extendedDegreeTopK`. -/
theorem mem_extendedDegreeTopK_iff {k : ℕ} {x : Fin k → V} :
    x ∈ extendedDegreeTopK G k ↔ x ∈ argmaxK k Finset.univ (extendedDegree G) := by
  rfl

/-- Double-counting identity: `∑_{v ∈ V} deg^+(v) = ∑_{v ∈ V} deg(v)^2`. -/
theorem sum_extendedDegree_eq_sum_sq_degree :
    ∑ v : V, extendedDegree G v = ∑ v : V, G.degree v ^ 2 := by
  unfold extendedDegree
  calc ∑ v : V, ∑ x ∈ G.neighborFinset v, G.degree x
      = ∑ v : V, ∑ x : V, if G.Adj v x then G.degree x else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_filter]
        congr 1
        ext x
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    _ = ∑ x : V, ∑ v : V, if G.Adj v x then G.degree x else 0 := Finset.sum_comm
    _ = ∑ x : V, ∑ v ∈ G.neighborFinset x, G.degree x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_filter]
        congr 1
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.adj_comm]
    _ = ∑ x : V, G.degree x ^ 2 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, sq]

/-- On a `d`-regular graph, `deg^+(v) = d^2` for every vertex `v`. -/
theorem extendedDegree_of_isRegularOfDegree {d : ℕ} (hd : G.IsRegularOfDegree d) (v : V) :
    extendedDegree G v = d ^ 2 := by
  unfold extendedDegree
  have hconst : ∀ x ∈ G.neighborFinset v, G.degree x = d := fun x _ ↦ hd x
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, G.card_neighborFinset_eq_degree, hd v,
    smul_eq_mul, sq]

/-- In any finite simple graph, every vertex satisfies `deg(v) ≤ deg^+(v)` (since every neighbor
`x ∈ N(v)` is adjacent to `v`, hence has `deg(x) ≥ 1`). -/
theorem degree_le_extendedDegree (v : V) : G.degree v ≤ extendedDegree G v := by
  unfold extendedDegree
  calc G.degree v = ∑ _x ∈ G.neighborFinset v, 1 := by
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, mul_one]
    _ ≤ ∑ x ∈ G.neighborFinset v, G.degree x := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        have hadj : G.Adj x v := ((SimpleGraph.mem_neighborFinset G v x).mp hx).symm
        have hv : v ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x v).mpr hadj
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, hv⟩

/-- Upper bound `deg^+(v) ≤ deg(v) · Δ(G)`. -/
theorem extendedDegree_le_mul_maxDegree (v : V) :
    extendedDegree G v ≤ G.degree v * G.maxDegree := by
  unfold extendedDegree
  calc ∑ x ∈ G.neighborFinset v, G.degree x
      ≤ ∑ _x ∈ G.neighborFinset v, G.maxDegree :=
        Finset.sum_le_sum fun x _ ↦ G.degree_le_maxDegree x
    _ = G.degree v * G.maxDegree := by
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul]

end ExtendedDegree

/-- Graph isomorphism invariance of `extendedDegree`. -/
theorem extendedDegree_iso {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    extendedDegree H (e v) = extendedDegree G v := by
  classical
  unfold extendedDegree
  have hmap : H.neighborFinset (e v) = (G.neighborFinset v).image e := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    constructor
    · intro hadj
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      have h' : H.Adj (e v) (e (e.symm w)) := by simpa only [e.apply_symm_apply] using hadj
      exact (e.map_rel_iff).mp h'
    · rintro ⟨x, hx, rfl⟩
      exact (e.map_rel_iff).mpr hx
  rw [hmap, Finset.sum_image (fun a _ b _ h ↦ e.injective h)]
  refine Finset.sum_congr rfl fun x _ ↦ e.degree_eq x

/-! ### Section 3.3: PageRank ordering (Banach contraction fixed point of `main.tex:256`) -/

private theorem connected_pos_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (u : V) :
    0 < G.degree u := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hwu⟩ := exists_ne u
  obtain ⟨p, _⟩ := hG.exists_walk_length_eq_dist u w
  cases p with
  | nil => exact (hwu rfl).elim
  | @cons _ x _ hadj _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨x, (SimpleGraph.mem_neighborFinset G u x).mpr hadj⟩

section PageRankOrdering

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One iteration step of Pozo's PageRank recurrence (`main.tex:256`):
`T(p)_v = (1 - δ) + δ · ∑_{u ∈ N(v)} p(u) / deg(u)`. -/
noncomputable def pozoPageRankStep (δ : ℝ) (p : V → ℝ) (v : V) : ℝ :=
  (1 - δ) + δ * ∑ u ∈ G.neighborFinset v, p u / (G.degree u : ℝ)

/-- Exact `ℓ¹` contraction inequality for one step of Pozo's PageRank operator (`main.tex:256`). -/
theorem l1_dist_pozoPageRankStep_le {δ : ℝ} (hδ₀ : 0 ≤ δ) (p q : V → ℝ) :
    ∑ v : V, |pozoPageRankStep G δ p v - pozoPageRankStep G δ q v| ≤
      δ * ∑ u : V, |p u - q u| := by
  have h1 : ∀ v : V,
      |pozoPageRankStep G δ p v - pozoPageRankStep G δ q v| ≤
        δ * ∑ u ∈ G.neighborFinset v, |p u - q u| / (G.degree u : ℝ) := by
    intro v
    have hdiff : pozoPageRankStep G δ p v - pozoPageRankStep G δ q v =
        δ * ∑ u ∈ G.neighborFinset v, (p u - q u) / (G.degree u : ℝ) := by
      unfold pozoPageRankStep
      have hlin :
          (1 - δ + δ * ∑ u ∈ G.neighborFinset v, p u / (G.degree u : ℝ)) -
            (1 - δ + δ * ∑ u ∈ G.neighborFinset v, q u / (G.degree u : ℝ)) =
          δ * (∑ u ∈ G.neighborFinset v, p u / (G.degree u : ℝ) -
            ∑ u ∈ G.neighborFinset v, q u / (G.degree u : ℝ)) := by ring
      rw [hlin, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun u _ ↦ (sub_div _ _ _).symm
    rw [hdiff, abs_mul, abs_of_nonneg hδ₀]
    refine mul_le_mul_of_nonneg_left ?_ hδ₀
    calc |∑ u ∈ G.neighborFinset v, (p u - q u) / (G.degree u : ℝ)|
        ≤ ∑ u ∈ G.neighborFinset v, |(p u - q u) / (G.degree u : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u ∈ G.neighborFinset v, |p u - q u| / (G.degree u : ℝ) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (G.degree u))]
  calc ∑ v : V, |pozoPageRankStep G δ p v - pozoPageRankStep G δ q v|
      ≤ ∑ v : V, (δ * ∑ u ∈ G.neighborFinset v, |p u - q u| / (G.degree u : ℝ)) :=
        Finset.sum_le_sum fun v _ ↦ h1 v
    _ = δ * ∑ v : V, ∑ u ∈ G.neighborFinset v, |p u - q u| / (G.degree u : ℝ) := by
        rw [← Finset.mul_sum]
    _ = δ * ∑ u : V, ∑ v ∈ G.neighborFinset u, |p u - q u| / (G.degree u : ℝ) := by
        congr 1
        calc ∑ v : V, ∑ u ∈ G.neighborFinset v, |p u - q u| / (G.degree u : ℝ)
            = ∑ v : V, ∑ u : V,
                if G.Adj v u then |p u - q u| / (G.degree u : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [← Finset.sum_filter]
              congr 1
              ext u
              simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ,
                true_and]
          _ = ∑ u : V, ∑ v : V,
                if G.Adj v u then |p u - q u| / (G.degree u : ℝ) else 0 := Finset.sum_comm
          _ = ∑ u : V, ∑ v ∈ G.neighborFinset u, |p u - q u| / (G.degree u : ℝ) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [← Finset.sum_filter]
              congr 1
              ext v
              simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ,
                true_and, SimpleGraph.adj_comm]
    _ ≤ δ * ∑ u : V, |p u - q u| := by
        refine mul_le_mul_of_nonneg_left ?_ hδ₀
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
        by_cases hd : G.degree u = 0
        · simp [hd]
        · have hne : (G.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
          rw [mul_div_cancel₀ _ hne]

private noncomputable def pozoPageRankOp (δ : ℝ) :
    PiLp 1 (fun _ : V ↦ ℝ) → PiLp 1 (fun _ : V ↦ ℝ) :=
  fun x ↦ WithLp.toLp 1 (pozoPageRankStep G δ (WithLp.ofLp x))

private theorem contractingWith_pozoPageRankOp {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    ContractingWith ⟨δ, hδ₀⟩ (pozoPageRankOp G δ) := by
  refine ⟨?_, ?_⟩
  · exact_mod_cast hδ₁
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [PiLp.dist_eq_of_L1, PiLp.dist_eq_of_L1]
    have hlhs :
        ∑ i : V, dist (pozoPageRankOp G δ x i) (pozoPageRankOp G δ y i) =
          ∑ i : V, |pozoPageRankStep G δ (WithLp.ofLp x) i -
            pozoPageRankStep G δ (WithLp.ofLp y) i| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [pozoPageRankOp, Real.dist_eq]
    have hrhs :
        ∑ i : V, dist (x i) (y i) = ∑ i : V, |WithLp.ofLp x i - WithLp.ofLp y i| := by
      refine Finset.sum_congr rfl fun i _ ↦ by simp [Real.dist_eq]
    rw [hlhs, hrhs]
    exact l1_dist_pozoPageRankStep_le G hδ₀ (WithLp.ofLp x) (WithLp.ofLp y)

/-- Pozo's PageRank centrality vector (`main.tex:256`), defined for `0 ≤ δ < 1` as the unique
Banach fixed point of `pozoPageRankStep G δ` (and `0` outside `[0, 1)`). -/
noncomputable def pozoPageRank (δ : ℝ) (v : V) : ℝ :=
  if h : 0 ≤ δ ∧ δ < 1 then
    ((contractingWith_pozoPageRankOp G h.1 h.2).fixedPoint (pozoPageRankOp G δ)) v
  else 0

/-- Top-`k` vertex sequences under PageRank ordering `X_PRank(k)` (`main.tex:261`). -/
noncomputable def pageRankTopK (δ : ℝ) (k : ℕ) : Set (Fin k → V) :=
  argmaxK k Finset.univ (pozoPageRank G δ)

/-- Equation (`main.tex:256`): for every `0 ≤ δ < 1`, `pozoPageRank G δ` satisfies Pozo's exact
PageRank fixed-point equation. -/
theorem pozoPageRank_fixedPoint {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (v : V) :
    pozoPageRank G δ v =
      (1 - δ) + δ * ∑ u ∈ G.neighborFinset v, pozoPageRank G δ u / (G.degree u : ℝ) := by
  let x := (contractingWith_pozoPageRankOp G hδ₀ hδ₁).fixedPoint (pozoPageRankOp G δ)
  have hfp : pozoPageRankOp G δ x = x :=
    (contractingWith_pozoPageRankOp G hδ₀ hδ₁).fixedPoint_isFixedPt
  have hx : ∀ u : V, pozoPageRank G δ u = x u := fun u ↦ by
    simp only [pozoPageRank, hδ₀, hδ₁, and_self, ↓reduceDIte, x]
  have hv := congrArg (fun y : PiLp 1 (fun _ : V ↦ ℝ) ↦ y v) hfp
  change pozoPageRankStep G δ (WithLp.ofLp x) v = x v at hv
  rw [hx v, ← hv]
  unfold pozoPageRankStep
  congr 2
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hx u]

/-- Uniqueness of the fixed point of `pozoPageRankStep` for every `0 ≤ δ < 1`. -/
theorem pozoPageRank_unique_fixedPoint {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) {p : V → ℝ}
    (hp : pozoPageRankStep G δ p = p) : p = pozoPageRank G δ := by
  have hfp : Function.IsFixedPt (pozoPageRankOp G δ) (WithLp.toLp 1 p) := by
    ext v
    have hv := congrFun hp v
    simpa [pozoPageRankOp] using hv
  have heq := (contractingWith_pozoPageRankOp G hδ₀ hδ₁).fixedPoint_unique hfp
  ext v
  have hv := congrArg (fun x : PiLp 1 (fun _ : V ↦ ℝ) ↦ x v) heq
  simpa only [pozoPageRank, hδ₀, hδ₁, and_self, ↓reduceDIte] using hv

/-- Geometric `ℓ¹` convergence of Pozo's PageRank iteration (`main.tex:254-256`) at rate `δ^m` for
any initial vector `p : V → ℝ`. -/
theorem l1_dist_iterate_pozoPageRankStep_le {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (p : V → ℝ) (m : ℕ) :
    ∑ v : V, |((pozoPageRankStep G δ)^[m] p) v - pozoPageRank G δ v| ≤
      δ ^ m * ∑ v : V, |p v - pozoPageRank G δ v| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : pozoPageRankStep G δ (pozoPageRank G δ) = pozoPageRank G δ := by
      ext v
      exact (pozoPageRank_fixedPoint G hδ₀ hδ₁ v).symm
    calc ∑ v : V, |((pozoPageRankStep G δ)^[m + 1] p) v - pozoPageRank G δ v|
        = ∑ v : V, |pozoPageRankStep G δ ((pozoPageRankStep G δ)^[m] p) v -
            pozoPageRankStep G δ (pozoPageRank G δ) v| := by
          rw [Function.iterate_succ_apply', hstep]
      _ ≤ δ * ∑ v : V, |((pozoPageRankStep G δ)^[m] p) v - pozoPageRank G δ v| :=
          l1_dist_pozoPageRankStep_le G hδ₀ _ _
      _ ≤ δ * (δ ^ m * ∑ v : V, |p v - pozoPageRank G δ v|) :=
          mul_le_mul_of_nonneg_left ih hδ₀
      _ = δ ^ (m + 1) * ∑ v : V, |p v - pozoPageRank G δ v| := by ring

/-- Nonnegativity of `pozoPageRank G δ` for `0 ≤ δ < 1`. -/
theorem pozoPageRank_nonneg {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (v : V) :
    0 ≤ pozoPageRank G δ v := by
  let S : Set (PiLp 1 (fun _ : V ↦ ℝ)) := { x | ∀ u : V, 0 ≤ x u }
  have hS_closed : IsClosed S := by
    have hEq : S = ⋂ u : V, { x : PiLp 1 (fun _ : V ↦ ℝ) | 0 ≤ x u } := by
      ext x
      simp [S]
    rw [hEq]
    refine isClosed_iInter fun u ↦ ?_
    exact isClosed_le continuous_const (PiLp.continuous_apply 1 (fun _ : V ↦ ℝ) u)
  have hiter_mem : ∀ n : ℕ, ((pozoPageRankOp G δ)^[n] 0) ∈ S := by
    intro n
    induction n with
    | zero =>
      intro u
      simp
    | succ n ih =>
      intro u
      rw [Function.iterate_succ_apply']
      change 0 ≤ (1 - δ) + δ * ∑ w ∈ G.neighborFinset u,
        (((pozoPageRankOp G δ)^[n] 0) w) / (G.degree w : ℝ)
      have hsum : 0 ≤ ∑ w ∈ G.neighborFinset u,
          (((pozoPageRankOp G δ)^[n] 0) w) / (G.degree w : ℝ) :=
        Finset.sum_nonneg fun w _ ↦ div_nonneg (ih w) (Nat.cast_nonneg _)
      nlinarith
  have htend := (contractingWith_pozoPageRankOp G hδ₀ hδ₁).tendsto_iterate_fixedPoint 0
  have hmem : (contractingWith_pozoPageRankOp G hδ₀ hδ₁).fixedPoint (pozoPageRankOp G δ) ∈ S :=
    hS_closed.mem_of_tendsto htend (Filter.Eventually.of_forall hiter_mem)
  simpa only [pozoPageRank, hδ₀, hδ₁, and_self, ↓reduceDIte] using hmem v

/-- Every vertex has PageRank at least `1 - δ`. -/
theorem one_sub_le_pozoPageRank {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (v : V) :
    1 - δ ≤ pozoPageRank G δ v := by
  rw [pozoPageRank_fixedPoint G hδ₀ hδ₁ v]
  have hsum : 0 ≤ ∑ u ∈ G.neighborFinset v, pozoPageRank G δ u / (G.degree u : ℝ) :=
    Finset.sum_nonneg fun u _ ↦ div_nonneg (pozoPageRank_nonneg G hδ₀ hδ₁ u) (Nat.cast_nonneg _)
  nlinarith

/-- Strict positivity of `pozoPageRank` for `0 ≤ δ < 1`. -/
theorem pozoPageRank_pos {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (v : V) :
    0 < pozoPageRank G δ v := by
  have h := one_sub_le_pozoPageRank G hδ₀ hδ₁ v
  linarith

/-- On a `d`-regular graph with `d ≥ 1`, `pozoPageRank G δ v = 1` for every vertex `v`. -/
theorem pozoPageRank_of_isRegularOfDegree {d : ℕ} (hd : G.IsRegularOfDegree d) (hdpos : 0 < d)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (v : V) : pozoPageRank G δ v = 1 := by
  have hfp : pozoPageRankStep G δ (fun _ ↦ 1) = fun _ ↦ 1 := by
    ext u
    unfold pozoPageRankStep
    have hconst : ∀ w ∈ G.neighborFinset u, (1 : ℝ) / (G.degree w : ℝ) = (d : ℝ)⁻¹ := by
      intro w _
      rw [hd w, one_div]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, G.card_neighborFinset_eq_degree, hd u,
      nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdpos))]
    ring
  have heq := pozoPageRank_unique_fixedPoint G hδ₀ hδ₁ hfp
  exact (congrFun heq v).symm

/-- Exact closed-form Pozo PageRank on the 3-vertex path graph `P_3` for any `0 ≤ δ < 1`:
`p(0) = p(2) = (2 + δ) / (2 (1 + δ))` and `p(1) = (1 + 2 δ) / (1 + δ)`. -/
theorem pozoPageRank_pathGraph_three {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    pozoPageRank (pathGraph 3) δ =
      ![(2 + δ) / (2 * (1 + δ)), (1 + 2 * δ) / (1 + δ), (2 + δ) / (2 * (1 + δ))] := by
  symm
  refine pozoPageRank_unique_fixedPoint (pathGraph 3) hδ₀ hδ₁ ?_
  have hden : 1 + δ ≠ 0 := by linarith
  have hn0 : (pathGraph 3).neighborFinset 0 = {1} := by decide
  have hn1 : (pathGraph 3).neighborFinset 1 = {0, 2} := by decide
  have hn2 : (pathGraph 3).neighborFinset 2 = {1} := by decide
  have hd0 : (pathGraph 3).degree 0 = 1 := by decide
  have hd1 : (pathGraph 3).degree 1 = 2 := by decide
  have hd2 : (pathGraph 3).degree 2 = 1 := by decide
  ext v
  fin_cases v
  · change pozoPageRankStep (pathGraph 3) δ _ 0 = (2 + δ) / (2 * (1 + δ))
    simp only [pozoPageRankStep, hn0, Finset.sum_singleton, hd1, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    field_simp [hden]
    ring
  · change pozoPageRankStep (pathGraph 3) δ _ 1 = (1 + 2 * δ) / (1 + δ)
    simp only [pozoPageRankStep, hn1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), hd0, hd2,
      Matrix.cons_val_zero, Matrix.cons_val]
    field_simp [hden]
    ring
  · change pozoPageRankStep (pathGraph 3) δ _ 2 = (2 + δ) / (2 * (1 + δ))
    simp only [pozoPageRankStep, hn2, Finset.sum_singleton, hd1, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    field_simp [hden]
    ring

/-- Specialization to Pozo's canonical damping factor `δ = 0.85 = 17/20` (`main.tex:258`):
on `P_3`, the center vertex `1` has PageRank `54/37`, strictly exceeding the endpoint PageRank
`57/74`. -/
theorem pozoPageRank_pathGraph_three_damping85 :
    pozoPageRank (pathGraph 3) (17 / 20) 0 = 57 / 74 ∧
      pozoPageRank (pathGraph 3) (17 / 20) 1 = 54 / 37 ∧
      pozoPageRank (pathGraph 3) (17 / 20) 2 = 57 / 74 ∧
      pozoPageRank (pathGraph 3) (17 / 20) 0 < pozoPageRank (pathGraph 3) (17 / 20) 1 := by
  have h := pozoPageRank_pathGraph_three (δ := (17 / 20 : ℝ)) (by norm_num) (by norm_num)
  rw [h]
  norm_num

end PageRankOrdering

section PageRankConnected

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a connected graph with `|V| ≥ 2` and `0 ≤ δ < 1`, the sum of Pozo PageRank values equals
`|V|`. -/
theorem sum_pozoPageRank (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    ∑ v : V, pozoPageRank G δ v = (Fintype.card V : ℝ) := by
  have hdeg : ∀ u : V, 0 < G.degree u := connected_pos_degree hG hcard
  have hsum :
      ∑ v : V, pozoPageRank G δ v =
        (Fintype.card V : ℝ) * (1 - δ) + δ * ∑ u : V, pozoPageRank G δ u := by
    calc ∑ v : V, pozoPageRank G δ v
        = ∑ v : V, ((1 - δ) +
            δ * ∑ u ∈ G.neighborFinset v, pozoPageRank G δ u / (G.degree u : ℝ)) :=
          Finset.sum_congr rfl fun v _ ↦ pozoPageRank_fixedPoint G hδ₀ hδ₁ v
      _ = (Fintype.card V : ℝ) * (1 - δ) +
            δ * ∑ v : V, ∑ u ∈ G.neighborFinset v, pozoPageRank G δ u / (G.degree u : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum]
      _ = (Fintype.card V : ℝ) * (1 - δ) +
            δ * ∑ u : V, ∑ v ∈ G.neighborFinset u, pozoPageRank G δ u / (G.degree u : ℝ) := by
          congr 2
          calc ∑ v : V, ∑ u ∈ G.neighborFinset v, pozoPageRank G δ u / (G.degree u : ℝ)
              = ∑ v : V, ∑ u : V,
                  if G.Adj v u then pozoPageRank G δ u / (G.degree u : ℝ) else 0 := by
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                rw [← Finset.sum_filter]
                congr 1
                ext u
                simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ,
                  true_and]
            _ = ∑ u : V, ∑ v : V,
                  if G.Adj v u then pozoPageRank G δ u / (G.degree u : ℝ) else 0 := Finset.sum_comm
            _ = ∑ u : V, ∑ v ∈ G.neighborFinset u, pozoPageRank G δ u / (G.degree u : ℝ) := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [← Finset.sum_filter]
                congr 1
                ext v
                simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ,
                  true_and, SimpleGraph.adj_comm]
      _ = (Fintype.card V : ℝ) * (1 - δ) + δ * ∑ u : V, pozoPageRank G δ u := by
          congr 2
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
            mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdeg u)))]
  have h1 : (1 - δ) * (∑ v : V, pozoPageRank G δ v) = (1 - δ) * (Fintype.card V : ℝ) := by
    linarith
  exact mul_left_cancel₀ (by linarith : (1 - δ : ℝ) ≠ 0) h1

/-- At damping factor `δ = 1`, the PageRank update becomes homogeneous: on any connected graph with
`|V| ≥ 2`, every scalar multiple `v ↦ c · deg(v)` is a fixed point, so uniqueness of the fixed point
fails at `δ = 1` (`main.tex:254-257`). -/
theorem pozoPageRankStep_one_fixedPoint_mul_degree
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (c : ℝ) :
    pozoPageRankStep G 1 (fun v ↦ c * (G.degree v : ℝ)) = fun v ↦ c * (G.degree v : ℝ) := by
  have hdeg := connected_pos_degree hG hcard
  ext v
  simp only [pozoPageRankStep, sub_self, zero_add, one_mul]
  have hterm : ∀ u ∈ G.neighborFinset v, c * (G.degree u : ℝ) / (G.degree u : ℝ) = c := fun u _ ↦
    mul_div_cancel_right₀ c (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hdeg u)))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul,
    mul_comm]

end PageRankConnected

/-- On the connected 3-vertex path graph `P_3`, the PageRank iteration at `δ = 1` oscillates with
period 2 between `![1, 0, 1]` and `![0, 2, 0]` and fails to converge (`main.tex:254-257`). -/
theorem pozoPageRankStep_one_pathGraph_three_period_two :
    (pathGraph 3).Connected ∧
      pozoPageRankStep (pathGraph 3) 1 ![1, 0, 1] = ![0, 2, 0] ∧
      pozoPageRankStep (pathGraph 3) 1 ![0, 2, 0] = ![1, 0, 1] ∧
      ∀ n : ℕ,
        (pozoPageRankStep (pathGraph 3) 1)^[2 * n] ![1, 0, 1] = ![1, 0, 1] ∧
        (pozoPageRankStep (pathGraph 3) 1)^[2 * n + 1] ![1, 0, 1] = ![0, 2, 0] := by
  have hconn : (pathGraph 3).Connected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have h01 : (pathGraph 3).Reachable 0 1 := SimpleGraph.Adj.reachable (by decide)
    have h12 : (pathGraph 3).Reachable 1 2 := SimpleGraph.Adj.reachable (by decide)
    have h02 : (pathGraph 3).Reachable 0 2 := h01.trans h12
    fin_cases u <;> fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h01
    · exact h02
    · exact h01.symm
    · exact SimpleGraph.Reachable.refl _
    · exact h12
    · exact h02.symm
    · exact h12.symm
    · exact SimpleGraph.Reachable.refl _
  have hn0 : (pathGraph 3).neighborFinset 0 = {1} := by decide
  have hn1 : (pathGraph 3).neighborFinset 1 = {0, 2} := by decide
  have hn2 : (pathGraph 3).neighborFinset 2 = {1} := by decide
  have hd0 : (pathGraph 3).degree 0 = 1 := by decide
  have hd1 : (pathGraph 3).degree 1 = 2 := by decide
  have hd2 : (pathGraph 3).degree 2 = 1 := by decide
  have hstep01 : pozoPageRankStep (pathGraph 3) 1 ![1, 0, 1] = ![0, 2, 0] := by
    ext v
    fin_cases v
    · change pozoPageRankStep (pathGraph 3) 1 ![1, 0, 1] 0 = 0
      simp only [pozoPageRankStep, hn0, Finset.sum_singleton, hd1]
      norm_num
    · change pozoPageRankStep (pathGraph 3) 1 ![1, 0, 1] 1 = 2
      simp only [pozoPageRankStep, hn1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), hd0, hd2]
      norm_num
    · change pozoPageRankStep (pathGraph 3) 1 ![1, 0, 1] 2 = 0
      simp only [pozoPageRankStep, hn2, Finset.sum_singleton, hd1]
      norm_num
  have hstep10 : pozoPageRankStep (pathGraph 3) 1 ![0, 2, 0] = ![1, 0, 1] := by
    ext v
    fin_cases v
    · change pozoPageRankStep (pathGraph 3) 1 ![0, 2, 0] 0 = 1
      simp only [pozoPageRankStep, hn0, Finset.sum_singleton, hd1]
      norm_num
    · change pozoPageRankStep (pathGraph 3) 1 ![0, 2, 0] 1 = 0
      simp only [pozoPageRankStep, hn1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), hd0, hd2]
      norm_num
    · change pozoPageRankStep (pathGraph 3) 1 ![0, 2, 0] 2 = 1
      simp only [pozoPageRankStep, hn2, Finset.sum_singleton, hd1]
      norm_num
  refine ⟨hconn, hstep01, hstep10, fun n ↦ ?_⟩
  induction n with
  | zero => exact ⟨rfl, hstep01⟩
  | succ n ih =>
    have heven :
        (pozoPageRankStep (pathGraph 3) 1)^[2 * (n + 1)] ![1, 0, 1] = ![1, 0, 1] := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Function.iterate_succ_apply', ih.2, hstep10]
    refine ⟨heven, ?_⟩
    rw [Function.iterate_succ_apply', heven, hstep01]

/-! ### Section 3.4: VoteRank ordering (Algorithm 1, `algo:VoteRank`) -/

section VoteRankOrdering

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Average degree `⟨d⟩ = (1 / |V|) ∑_{v ∈ V} deg(v)` of a finite simple graph (`main.tex:267`). -/
noncomputable def avgDegree : ℝ :=
  (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)

/-- Ratio formula for `avgDegree`. -/
theorem avgDegree_eq_div :
    avgDegree G = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) := by
  rfl

/-- Handshaking formula `⟨d⟩ = 2 |E| / |V|`. -/
theorem avgDegree_eq_twice_edges_div_card :
    avgDegree G = 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by
  unfold avgDegree
  have hsum : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hsum]

/-- Default VoteRank voting-ability decrement `f = 1 / ⟨d⟩` (`main.tex:267`). -/
noncomputable def defaultVoteRankPenalty : ℝ :=
  (avgDegree G)⁻¹

/-- Inverse-average-degree formula for `defaultVoteRankPenalty`. -/
theorem defaultVoteRankPenalty_eq : defaultVoteRankPenalty G = (avgDegree G)⁻¹ := by
  rfl

/-- State of the VoteRank algorithm (`algo:VoteRank`, `main.tex:267-300`): the ordered list of
vertices selected so far together with each vertex's current outgoing voting ability `T_v`. -/
@[ext]
structure VoteRankState (V : Type*) where
  /-- Ordered list of vertices already selected as spreaders. -/
  selected : List V
  /-- Outgoing voting ability `T_v` of each vertex `v`. -/
  votingAbility : V → ℝ

/-- Initial VoteRank state with no selected vertices and `T_v = 1` for all `v`
(`main.tex:281`). -/
def voteRankInit (V : Type*) : VoteRankState V where
  selected := []
  votingAbility := fun _ ↦ 1

/-- Initial selected list of `voteRankInit` is empty. -/
@[simp]
theorem voteRankInit_selected (V : Type*) : (voteRankInit V).selected = [] := by
  rfl

/-- Initial voting ability of `voteRankInit` is `1` at every vertex. -/
@[simp]
theorem voteRankInit_votingAbility (V : Type*) (v : V) : (voteRankInit V).votingAbility v = 1 := by
  rfl

/-- Incoming vote score `S_v = ∑_{u ∈ N(v)} T_u` for unselected vertices, and `0` for already
selected vertices (`main.tex:267, 287, 291`). -/
def voteRankScore [DecidableEq V] (st : VoteRankState V) (v : V) : ℝ :=
  if v ∈ st.selected then 0 else ∑ u ∈ G.neighborFinset v, st.votingAbility u

/-- Vote score of an unselected vertex equals the sum of its neighbors' voting abilities. -/
theorem voteRankScore_of_not_mem [DecidableEq V] {st : VoteRankState V} {v : V}
    (hv : v ∉ st.selected) :
    voteRankScore G st v = ∑ u ∈ G.neighborFinset v, st.votingAbility u := by
  simp only [voteRankScore, hv, ↓reduceIte]

/-- Vote score of an already-selected vertex is `0`. -/
theorem voteRankScore_of_mem [DecidableEq V] {st : VoteRankState V} {v : V} (hv : v ∈ st.selected) :
    voteRankScore G st v = 0 := by
  simp only [voteRankScore, hv, ↓reduceIte]

/-- One round of Algorithm 1 (`algo:VoteRank`, `main.tex:283-296`): select an unselected vertex
`v*` maximizing `S_v`, set `T_{v*} = 0`, and reduce `T_v` by `f` (clamped at `0`) for all
neighbors `v ∈ N(v*)`. -/
def VoteRankStep [DecidableEq V] (f : ℝ) (st st' : VoteRankState V) : Prop :=
  ∃ vStar : V,
    vStar ∈ argmaxSet (Finset.univ.filter (fun v ↦ v ∉ st.selected)) (voteRankScore G st) ∧
    st'.selected = st.selected ++ [vStar] ∧
    ∀ v : V,
      st'.votingAbility v =
        if v = vStar then 0
        else if G.Adj vStar v then max 0 (st.votingAbility v - f)
        else st.votingAbility v

/-- Characterization of `VoteRankStep`. -/
theorem voteRankStep_iff [DecidableEq V] {f : ℝ} {st st' : VoteRankState V} :
    VoteRankStep G f st st' ↔
      ∃ vStar : V,
        vStar ∈ argmaxSet (Finset.univ.filter (fun v ↦ v ∉ st.selected)) (voteRankScore G st) ∧
        st'.selected = st.selected ++ [vStar] ∧
        ∀ v : V,
          st'.votingAbility v =
            if v = vStar then 0
            else if G.Adj vStar v then max 0 (st.votingAbility v - f)
            else st.votingAbility v := by
  rfl

/-- Inductive `k`-round execution relation for Algorithm 1 (`algo:VoteRank`). -/
inductive VoteRankRun [DecidableEq V] (f : ℝ) : ℕ → VoteRankState V → Prop
  | zero : VoteRankRun f 0 (voteRankInit V)
  | succ {k : ℕ} {st st' : VoteRankState V} :
      VoteRankRun f k st → VoteRankStep G f st st' → VoteRankRun f (k + 1) st'

/-- Invariant of Algorithm 1: after `k` rounds with `f ≥ 0`, every vertex has `0 ≤ T_v ≤ 1`,
every selected vertex has `T_v = 0`, and the selected list has length `k` with no duplicates. -/
theorem voteRankRun_invariants [DecidableEq V] {f : ℝ} (hf : 0 ≤ f) {k : ℕ}
    {st : VoteRankState V} (hrun : VoteRankRun G f k st) :
    st.selected.length = k ∧
      st.selected.Nodup ∧
      (∀ v : V, 0 ≤ st.votingAbility v ∧ st.votingAbility v ≤ 1) ∧
      (∀ v ∈ st.selected, st.votingAbility v = 0) := by
  induction hrun with
  | zero =>
    refine ⟨rfl, List.nodup_nil, fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | succ _ hstep ih =>
    rcases ih with ⟨hlen, hnodup, hbounds, hzero⟩
    rcases hstep with ⟨vStar, hvmax, hsel, hab⟩
    have hvnot : vStar ∉ _ := (Finset.mem_filter.mp (mem_argmaxSet_iff.mp hvmax).1).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsel, List.length_append, List.length_singleton, hlen]
    · rw [hsel, List.nodup_append]
      refine ⟨hnodup, List.nodup_singleton vStar, fun a ha b hb ↦ ?_⟩
      simp only [List.mem_singleton] at hb
      subst hb
      intro heq
      exact hvnot (heq ▸ ha)
    · intro v
      rw [hab v]
      split_ifs with h1 h2
      · exact ⟨le_rfl, zero_le_one⟩
      · refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
        linarith [(hbounds v).2]
      · exact hbounds v
    · intro v hv
      rw [hsel, List.mem_append, List.mem_singleton] at hv
      rw [hab v]
      rcases hv with hvold | rfl
      · have hne : v ≠ vStar := fun h ↦ hvnot (h ▸ hvold)
        simp only [hne, ↓reduceIte]
        split_ifs with hadj
        · rw [hzero v hvold]
          exact max_eq_left (by linarith)
        · exact hzero v hvold
      · simp only [↓reduceIte]

/-- Voting ability is monotonically nonincreasing across any VoteRank step when `f ≥ 0`. -/
theorem voteRankStep_votingAbility_antitone [DecidableEq V] {f : ℝ} (hf : 0 ≤ f)
    {st st' : VoteRankState V} (hstep : VoteRankStep G f st st')
    (hnonneg : ∀ v, 0 ≤ st.votingAbility v) (v : V) :
    st'.votingAbility v ≤ st.votingAbility v := by
  rcases hstep with ⟨vStar, _, _, hab⟩
  rw [hab v]
  split_ifs with h1 h2
  · exact hnonneg v
  · exact max_le (hnonneg v) (by linarith)
  · exact le_rfl

/-- At every VoteRank state with `0 ≤ T_u ≤ 1`, incoming scores satisfy
`0 ≤ S_v ≤ deg(v)`. -/
theorem voteRankScore_bounds [DecidableEq V] {st : VoteRankState V}
    (hbounds : ∀ u : V, 0 ≤ st.votingAbility u ∧ st.votingAbility u ≤ 1) (v : V) :
    0 ≤ voteRankScore G st v ∧ voteRankScore G st v ≤ (G.degree v : ℝ) := by
  unfold voteRankScore
  split_ifs
  · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · refine ⟨Finset.sum_nonneg fun u _ ↦ (hbounds u).1, ?_⟩
    calc ∑ u ∈ G.neighborFinset v, st.votingAbility u
        ≤ ∑ _u ∈ G.neighborFinset v, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ (hbounds u).2
      _ = (G.degree v : ℝ) := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]

/-- In round 1 of VoteRank, `S_v = deg(v)`, so the first selected vertex is always a
maximum-degree vertex. -/
theorem voteRank_first_step_mem_argmax_degree [DecidableEq V] {f : ℝ} {st : VoteRankState V}
    (hstep : VoteRankStep G f (voteRankInit V) st) :
    ∃ vStar : V, st.selected = [vStar] ∧ vStar ∈ argmaxSet Finset.univ (fun v ↦ G.degree v) := by
  rcases hstep with ⟨vStar, hvmax, hsel, _⟩
  refine ⟨vStar, by simpa [voteRankInit] using hsel, ?_⟩
  rw [mem_argmaxSet_iff] at hvmax ⊢
  refine ⟨Finset.mem_univ vStar, fun u _ ↦ ?_⟩
  have hfilt : Finset.univ.filter (fun v : V ↦ v ∉ (voteRankInit V).selected) = Finset.univ := by
    ext v
    simp [voteRankInit]
  have hle := hvmax.2 u (by rw [hfilt]; exact Finset.mem_univ u)
  have hscore : ∀ w : V, voteRankScore G (voteRankInit V) w = (G.degree w : ℝ) := by
    intro w
    simp [voteRankScore, voteRankInit, G.card_neighborFinset_eq_degree]
  rw [hscore u, hscore vStar] at hle
  exact_mod_cast hle

/-- Existence of a valid VoteRank step from any state with at least one unselected vertex. -/
theorem voteRankStep_exists [DecidableEq V] (f : ℝ) {st : VoteRankState V}
    (hrem : ∃ v : V, v ∉ st.selected) :
    ∃ st' : VoteRankState V, VoteRankStep G f st st' := by
  let rem : Finset V := Finset.univ.filter (fun v ↦ v ∉ st.selected)
  have hrem_ne : rem.Nonempty := by
    obtain ⟨v, hv⟩ := hrem
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  obtain ⟨vStar, hvmax⟩ := argmaxSet_nonempty hrem_ne (voteRankScore G st)
  exact ⟨⟨st.selected ++ [vStar], fun v ↦
    if v = vStar then 0
    else if G.Adj vStar v then max 0 (st.votingAbility v - f)
    else st.votingAbility v⟩, vStar, hvmax, rfl, fun _ ↦ rfl⟩

/-- Existence of a `k`-round VoteRank execution for any `k ≤ |V|` and `f ≥ 0`. -/
theorem voteRankRun_exists [DecidableEq V] {f : ℝ} (hf : 0 ≤ f) {k : ℕ}
    (hk : k ≤ Fintype.card V) : ∃ st : VoteRankState V, VoteRankRun G f k st := by
  induction k with
  | zero => exact ⟨voteRankInit V, VoteRankRun.zero⟩
  | succ k ih =>
    obtain ⟨st, hrun⟩ := ih (Nat.le_of_succ_le hk)
    rcases voteRankRun_invariants G hf hrun with ⟨hlen, hnodup, _, _⟩
    have hrem : ∃ v : V, v ∉ st.selected := by
      have hcard_sel : st.selected.toFinset.card = k := by
        rw [List.toFinset_card_of_nodup hnodup, hlen]
      have hne : (Finset.univ \ st.selected.toFinset).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard_sel]
        omega
      obtain ⟨v, hv⟩ := hne
      exact ⟨v, by simpa using (Finset.mem_sdiff.mp hv).2⟩
    obtain ⟨st', hstep⟩ := voteRankStep_exists G f hrem
    exact ⟨st', VoteRankRun.succ hrun hstep⟩

end VoteRankOrdering

/-! ### Section 3.5 & 3.6: Coreness and extended coreness (bridged to `PaperLib` `Degeneracy`) -/

section CorenessOrdering

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One peeling step of the `i`-core computation (`main.tex:305`): retain vertices of `S` having
at least `i` neighbors inside `S`. -/
def corePeelStep (i : ℕ) (S : Finset V) : Finset V :=
  S.filter (fun v ↦ i ≤ (S.filter (G.Adj v)).card)

/-- Vertex set of the `i`-core of `G` (`main.tex:305`), obtained by iterating `corePeelStep`
`|V|` times from `Finset.univ`. -/
def kCoreVertices (i : ℕ) : Finset V :=
  (corePeelStep G i)^[Fintype.card V] Finset.univ

omit [Fintype V] in
private theorem corePeelStep_subset (i : ℕ) (S : Finset V) : corePeelStep G i S ⊆ S :=
  Finset.filter_subset _ _

omit [Fintype V] in
private theorem corePeelStep_mono (i : ℕ) {S T : Finset V} (hST : S ⊆ T) :
    corePeelStep G i S ⊆ corePeelStep G i T := by
  intro v hv
  rcases Finset.mem_filter.mp hv with ⟨hvS, hdeg⟩
  refine Finset.mem_filter.mpr ⟨hST hvS, hdeg.trans ?_⟩
  exact Finset.card_le_card (Finset.filter_subset_filter _ hST)

private theorem corePeelStep_iterate_anti (i : ℕ) (n : ℕ) :
    (corePeelStep G i)^[n + 1] Finset.univ ⊆ (corePeelStep G i)^[n] Finset.univ := by
  rw [Function.iterate_succ_apply']
  exact corePeelStep_subset G i _

private theorem corePeelStep_kCoreVertices (i : ℕ) :
    corePeelStep G i (kCoreVertices G i) = kCoreVertices G i := by
  unfold kCoreVertices
  suffices h : ∀ m : ℕ, (corePeelStep G i)^[m] Finset.univ =
      (corePeelStep G i)^[m + 1] Finset.univ ∨
      ((corePeelStep G i)^[m] Finset.univ).card + m ≤ Fintype.card V by
    rcases h (Fintype.card V) with heq | hcard
    · rw [Function.iterate_succ_apply'] at heq
      exact heq.symm
    · have h0 : ((corePeelStep G i)^[Fintype.card V] Finset.univ).card = 0 := by omega
      rw [Finset.card_eq_zero.mp h0]
      simp [corePeelStep]
  intro m
  induction m with
  | zero =>
    right
    simp
  | succ m ih =>
    rcases ih with heq | hcard
    · left
      rw [Function.iterate_succ_apply' (corePeelStep G i) (m + 1),
        Function.iterate_succ_apply' (corePeelStep G i) m]
      rw [Function.iterate_succ_apply' (corePeelStep G i) m] at heq
      exact congrArg (corePeelStep G i) heq
    · by_cases hsame :
          (corePeelStep G i)^[m + 1] Finset.univ = (corePeelStep G i)^[m] Finset.univ
      · left
        rw [Function.iterate_succ_apply' (corePeelStep G i) (m + 1), hsame]
        rw [Function.iterate_succ_apply' (corePeelStep G i) m] at hsame
        exact hsame.symm
      · right
        have hss : (corePeelStep G i)^[m + 1] Finset.univ ⊂
            (corePeelStep G i)^[m] Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨corePeelStep_iterate_anti G i m, hsame⟩
        have hlt := Finset.card_lt_card hss
        omega

/-- Every vertex in the `i`-core has at least `i` neighbors inside the `i`-core. -/
theorem le_card_filter_adj_kCoreVertices (i : ℕ) {v : V} (hv : v ∈ kCoreVertices G i) :
    i ≤ ((kCoreVertices G i).filter (G.Adj v)).card := by
  rw [← corePeelStep_kCoreVertices G i] at hv
  exact (Finset.mem_filter.mp hv).2

/-- Maximality of the `i`-core: any subset `S` with induced minimum degree `≥ i` is contained in
`kCoreVertices G i`. -/
theorem subset_kCoreVertices_of_minDegree {i : ℕ} {S : Finset V}
    (hmin : ∀ v ∈ S, i ≤ (S.filter (G.Adj v)).card) : S ⊆ kCoreVertices G i := by
  unfold kCoreVertices
  have hfix : corePeelStep G i S = S := by
    ext v
    simp only [corePeelStep, Finset.mem_filter, and_iff_left_iff_imp]
    exact hmin v
  suffices h : ∀ n : ℕ, S ⊆ (corePeelStep G i)^[n] Finset.univ from h (Fintype.card V)
  intro n
  induction n with
  | zero => exact Finset.subset_univ S
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← hfix]
    exact corePeelStep_mono G i ih

/-- The `0`-core is the entire vertex set `Finset.univ`. -/
theorem kCoreVertices_zero_eq_univ : kCoreVertices G 0 = Finset.univ :=
  Finset.Subset.antisymm (Finset.subset_univ _)
    (subset_kCoreVertices_of_minDegree G fun _ _ ↦ Nat.zero_le _)

/-- Higher `i`-cores are nested inside lower `i`-cores. -/
theorem kCoreVertices_anti {i j : ℕ} (hij : i ≤ j) :
    kCoreVertices G j ⊆ kCoreVertices G i :=
  subset_kCoreVertices_of_minDegree G fun _ hv ↦
    hij.trans (le_card_filter_adj_kCoreVertices G j hv)

/-- Membership in the `i`-core forces `i ≤ deg(v)`. -/
theorem le_degree_of_mem_kCoreVertices {i : ℕ} {v : V} (hv : v ∈ kCoreVertices G i) :
    i ≤ G.degree v := by
  calc i ≤ ((kCoreVertices G i).filter (G.Adj v)).card :=
        le_card_filter_adj_kCoreVertices G i hv
    _ ≤ (G.neighborFinset v).card := by
        refine Finset.card_le_card fun w hw ↦ ?_
        rw [SimpleGraph.mem_neighborFinset]
        exact (Finset.mem_filter.mp hw).2
    _ = G.degree v := G.card_neighborFinset_eq_degree v

/-- Vertex core-number `c(v) = max {i | v ∈ i-core}` (`main.tex:305`). -/
noncomputable def coreNumber (v : V) : ℕ := by
  classical
  exact ((Finset.range (G.degree v + 1)).filter (fun i ↦ v ∈ kCoreVertices G i)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by
      rw [kCoreVertices_zero_eq_univ]; exact Finset.mem_univ v⟩⟩

/-- Exact characterization `v ∈ kCoreVertices G i ↔ i ≤ coreNumber G v`. -/
theorem mem_kCoreVertices_iff_le_coreNumber {i : ℕ} {v : V} :
    v ∈ kCoreVertices G i ↔ i ≤ coreNumber G v := by
  classical
  let s := (Finset.range (G.degree v + 1)).filter (fun j ↦ v ∈ kCoreVertices G j)
  have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), by
    rw [kCoreVertices_zero_eq_univ]; exact Finset.mem_univ v⟩⟩
  have hcn : coreNumber G v = s.max' hs := by
    unfold coreNumber
    congr 1
  have hmax_mem : coreNumber G v ∈ s := hcn ▸ Finset.max'_mem s hs
  have hv_max : v ∈ kCoreVertices G (coreNumber G v) := (Finset.mem_filter.mp hmax_mem).2
  constructor
  · intro hv
    have hi : i ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_degree_of_mem_kCoreVertices G hv)), hv⟩
    rw [hcn]
    exact Finset.le_max' s i hi
  · intro hle
    exact kCoreVertices_anti G hle hv_max

/-- Every vertex belongs to its own `coreNumber`-core. -/
theorem mem_kCoreVertices_coreNumber (v : V) : v ∈ kCoreVertices G (coreNumber G v) :=
  (mem_kCoreVertices_iff_le_coreNumber G).mpr le_rfl

/-- Every vertex satisfies `c(v) ≤ deg(v)`. -/
theorem coreNumber_le_degree (v : V) : coreNumber G v ≤ G.degree v :=
  le_degree_of_mem_kCoreVertices G (mem_kCoreVertices_coreNumber G v)

/-- Bridge to `PaperLib.Combinatorics.SimpleGraph.Degeneracy` (`main.tex:305`): on any nonempty
finite graph, the maximum vertex core-number equals `PaperLib`'s `G.degeneracy`. -/
theorem sup'_coreNumber_eq_degeneracy [Nonempty V] :
    (Finset.univ : Finset V).sup' Finset.univ_nonempty (coreNumber G) = G.degeneracy := by
  let m := (Finset.univ : Finset V).sup' Finset.univ_nonempty (coreNumber G)
  have hle1 : m ≤ G.degeneracy := by
    rw [Finset.sup'_le_iff]
    intro v _
    by_contra hgt
    have hsucc : G.degeneracy + 1 ≤ coreNumber G v := by omega
    have hv : v ∈ kCoreVertices G (G.degeneracy + 1) :=
      (mem_kCoreVertices_iff_le_coreNumber G).mpr hsucc
    have hdeg : G.IsSubgraphDegenerate G.degeneracy :=
      SimpleGraph.isSubgraphDegenerate_degeneracy_of_finite G
    have hfin : ((kCoreVertices G (G.degeneracy + 1) : Set V)).Finite := Set.toFinite _
    have hne : ((kCoreVertices G (G.degeneracy + 1) : Set V)).Nonempty := ⟨v, hv⟩
    obtain ⟨w, hw, hwle⟩ := SimpleGraph.isSubgraphDegenerate_iff.mp hdeg _ hfin hne
    have hw_card :
        ({u ∈ (kCoreVertices G (G.degeneracy + 1) : Set V) | G.Adj w u}).ncard =
          ((kCoreVertices G (G.degeneracy + 1)).filter (G.Adj w)).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext u
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe]
    have hge := le_card_filter_adj_kCoreVertices G (G.degeneracy + 1) hw
    omega
  have hle2 : G.degeneracy ≤ m := by
    rw [SimpleGraph.degeneracy_le_iff_of_finite, SimpleGraph.isSubgraphDegenerate_iff]
    intro S _ hSne
    classical
    let Sfin : Finset V := S.toFinset
    have hSfin_ne : Sfin.Nonempty := by
      obtain ⟨x, hx⟩ := hSne
      exact ⟨x, Set.mem_toFinset.mpr hx⟩
    by_contra hall
    push Not at hall
    have hmin : ∀ w ∈ Sfin, m + 1 ≤ (Sfin.filter (G.Adj w)).card := by
      intro w hw
      have hwS : w ∈ S := Set.mem_toFinset.mp hw
      have hgt := hall w hwS
      have hcard_eq :
          ({u ∈ S | G.Adj w u}).ncard = (Sfin.filter (G.Adj w)).card := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext u
        simp only [Sfin, Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_toFinset]
      omega
    have hsub : Sfin ⊆ kCoreVertices G (m + 1) := subset_kCoreVertices_of_minDegree G hmin
    obtain ⟨w, hw⟩ := hSfin_ne
    have hcore : m + 1 ≤ coreNumber G w :=
      (mem_kCoreVertices_iff_le_coreNumber G).mp (hsub hw)
    have hwm : coreNumber G w ≤ m := Finset.le_sup' (coreNumber G) (Finset.mem_univ w)
    omega
  exact le_antisymm hle1 hle2

/-- On a `d`-regular graph, every vertex has core-number `c(v) = d`. -/
theorem coreNumber_of_isRegularOfDegree {d : ℕ} (hd : G.IsRegularOfDegree d) (v : V) :
    coreNumber G v = d := by
  refine le_antisymm ?_ ?_
  · calc coreNumber G v ≤ G.degree v := coreNumber_le_degree G v
      _ = d := hd v
  · rw [← mem_kCoreVertices_iff_le_coreNumber]
    have hsub : (Finset.univ : Finset V) ⊆ kCoreVertices G d := by
      refine subset_kCoreVertices_of_minDegree G fun u _ ↦ ?_
      have hfilt : Finset.univ.filter (G.Adj u) = G.neighborFinset u := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      rw [hfilt, G.card_neighborFinset_eq_degree, hd u]
    exact hsub (Finset.mem_univ v)

/-- Neighborhood coreness centrality `C(v) = ∑_{u ∈ N(v)} c(u)` (`main.tex:309`). -/
noncomputable def coreCentrality (v : V) : ℕ :=
  ∑ u ∈ G.neighborFinset v, coreNumber G u

/-- Sum formula for `coreCentrality`. -/
theorem coreCentrality_eq_sum (v : V) :
    coreCentrality G v = ∑ u ∈ G.neighborFinset v, coreNumber G u := by
  rfl

/-- Top-`k` vertex sequences under coreness ordering `X_core(k)` (`main.tex:313`). -/
noncomputable def coreTopK (k : ℕ) : Set (Fin k → V) :=
  argmaxK k Finset.univ (coreCentrality G)

/-- Membership characterization of `coreTopK`. -/
theorem mem_coreTopK_iff {k : ℕ} {x : Fin k → V} :
    x ∈ coreTopK G k ↔ x ∈ argmaxK k Finset.univ (coreCentrality G) := by
  rfl

/-- Extended coreness centrality `C^+(v) = ∑_{u ∈ N(v)} C(u)` (`main.tex:322`). -/
noncomputable def extendedCoreCentrality (v : V) : ℕ :=
  ∑ u ∈ G.neighborFinset v, coreCentrality G u

/-- Sum formula for `extendedCoreCentrality`. -/
theorem extendedCoreCentrality_eq_sum (v : V) :
    extendedCoreCentrality G v = ∑ u ∈ G.neighborFinset v, coreCentrality G u := by
  rfl

/-- Top-`k` vertex sequences under extended coreness ordering `X_{core+}(k)` (`main.tex:326`). -/
noncomputable def extendedCoreTopK (k : ℕ) : Set (Fin k → V) :=
  argmaxK k Finset.univ (extendedCoreCentrality G)

/-- Membership characterization of `extendedCoreTopK`. -/
theorem mem_extendedCoreTopK_iff {k : ℕ} {x : Fin k → V} :
    x ∈ extendedCoreTopK G k ↔ x ∈ argmaxK k Finset.univ (extendedCoreCentrality G) := by
  rfl

/-- Coreness is bounded above by extended degree: `C(v) ≤ deg^+(v)`. -/
theorem coreCentrality_le_extendedDegree (v : V) :
    coreCentrality G v ≤ extendedDegree G v :=
  Finset.sum_le_sum fun u _ ↦ coreNumber_le_degree G u

/-- On a `d`-regular graph, `C(v) = d^2`. -/
theorem coreCentrality_of_isRegularOfDegree {d : ℕ} (hd : G.IsRegularOfDegree d) (v : V) :
    coreCentrality G v = d ^ 2 := by
  unfold coreCentrality
  have hconst : ∀ u ∈ G.neighborFinset v, coreNumber G u = d := fun u _ ↦
    coreNumber_of_isRegularOfDegree G hd u
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, G.card_neighborFinset_eq_degree, hd v,
    smul_eq_mul, sq]

/-- On a `d`-regular graph, `C^+(v) = d^3`. -/
theorem extendedCoreCentrality_of_isRegularOfDegree {d : ℕ} (hd : G.IsRegularOfDegree d) (v : V) :
    extendedCoreCentrality G v = d ^ 3 := by
  unfold extendedCoreCentrality
  have hconst : ∀ u ∈ G.neighborFinset v, coreCentrality G u = d ^ 2 := fun u _ ↦
    coreCentrality_of_isRegularOfDegree G hd u
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, G.card_neighborFinset_eq_degree, hd v,
    smul_eq_mul]
  ring

/-- Double-counting identity `∑_v C^+(v) = ∑_v deg(v) · C(v)`. -/
theorem sum_extendedCoreCentrality :
    ∑ v : V, extendedCoreCentrality G v = ∑ v : V, G.degree v * coreCentrality G v := by
  unfold extendedCoreCentrality
  calc ∑ v : V, ∑ u ∈ G.neighborFinset v, coreCentrality G u
      = ∑ v : V, ∑ u : V, if G.Adj v u then coreCentrality G u else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_filter]
        congr 1
        ext u
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    _ = ∑ u : V, ∑ v : V, if G.Adj v u then coreCentrality G u else 0 := Finset.sum_comm
    _ = ∑ u : V, ∑ v ∈ G.neighborFinset u, coreCentrality G u := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_filter]
        congr 1
        ext v
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.adj_comm]
    _ = ∑ u : V, G.degree u * coreCentrality G u := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul]

end CorenessOrdering

section CorenessTree

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In any finite tree with at least `2` vertices, every vertex has `c(v) = 1`. -/
theorem coreNumber_eq_one_of_isTree (hT : G.IsTree)
    (hcard : 2 ≤ Fintype.card V) (v : V) : coreNumber G v = 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdeg_le : G.degeneracy ≤ 1 := hT.isAcyclic.degeneracy_le_one
  have hle1 : coreNumber G v ≤ 1 := by
    calc coreNumber G v
        ≤ (Finset.univ : Finset V).sup' Finset.univ_nonempty (coreNumber G) :=
          Finset.le_sup' (coreNumber G) (Finset.mem_univ v)
      _ = G.degeneracy := sup'_coreNumber_eq_degeneracy G
      _ ≤ 1 := hdeg_le
  have hge1 : 1 ≤ coreNumber G v := by
    rw [← mem_kCoreVertices_iff_le_coreNumber]
    have hsub : (Finset.univ : Finset V) ⊆ kCoreVertices G 1 := by
      refine subset_kCoreVertices_of_minDegree G fun u _ ↦ ?_
      have hfilt : Finset.univ.filter (G.Adj u) = G.neighborFinset u := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      rw [hfilt, G.card_neighborFinset_eq_degree]
      exact connected_pos_degree hT.1 hcard u
    exact hsub (Finset.mem_univ v)
  exact le_antisymm hle1 hge1

/-- In any finite tree with at least `2` vertices, coreness equals degree: `C(v) = deg(v)`. -/
theorem coreCentrality_eq_degree_of_isTree
    (hT : G.IsTree) (hcard : 2 ≤ Fintype.card V) (v : V) :
    coreCentrality G v = G.degree v := by
  unfold coreCentrality
  have hconst : ∀ u ∈ G.neighborFinset v, coreNumber G u = 1 := fun u _ ↦
    coreNumber_eq_one_of_isTree hT hcard u
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul,
    mul_one]

/-- In any finite tree with at least `2` vertices, extended coreness equals extended degree:
`C^+(v) = deg^+(v)`. -/
theorem extendedCoreCentrality_eq_extendedDegree_of_isTree
    (hT : G.IsTree) (hcard : 2 ≤ Fintype.card V) (v : V) :
    extendedCoreCentrality G v = extendedDegree G v := by
  unfold extendedCoreCentrality extendedDegree
  exact Finset.sum_congr rfl fun u _ ↦ coreCentrality_eq_degree_of_isTree hT hcard u

end CorenessTree

/-! ### Section 3.7: H-index ordering -/

section HIndexOrdering

/-- General Hirsch index of a function `f : ι → ℕ` over a finite domain `s`: the largest `n`
such that at least `n` elements `x ∈ s` satisfy `f x ≥ n` (`main.tex:334-342`). -/
def hirschIndex {ι : Type*} (s : Finset ι) (f : ι → ℕ) : ℕ :=
  ((Finset.range (s.card + 1)).filter (fun n ↦ n ≤ (s.filter (fun x ↦ n ≤ f x)).card)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), Nat.zero_le _⟩⟩

/-- Exact characterization `n ≤ hirschIndex s f ↔ n ≤ #{x ∈ s | n ≤ f x}`. -/
theorem le_hirschIndex_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ) {n : ℕ} :
    n ≤ hirschIndex s f ↔ n ≤ (s.filter (fun x ↦ n ≤ f x)).card := by
  let S := (Finset.range (s.card + 1)).filter (fun m ↦ m ≤ (s.filter (fun x ↦ m ≤ f x)).card)
  have hS : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), Nat.zero_le _⟩⟩
  have hmax_mem : hirschIndex s f ∈ S := Finset.max'_mem S hS
  have hmax_prop : hirschIndex s f ≤ (s.filter (fun x ↦ hirschIndex s f ≤ f x)).card :=
    (Finset.mem_filter.mp hmax_mem).2
  constructor
  · intro hle
    calc n ≤ hirschIndex s f := hle
      _ ≤ (s.filter (fun x ↦ hirschIndex s f ≤ f x)).card := hmax_prop
      _ ≤ (s.filter (fun x ↦ n ≤ f x)).card :=
          Finset.card_le_card fun x hx ↦ by
            simp only [Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, hle.trans hx.2⟩
  · intro hcount
    have hn_le : n ≤ s.card := hcount.trans (Finset.card_filter_le s _)
    have hn_mem : n ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hn_le), hcount⟩
    exact Finset.le_max' S n hn_mem

/-- Exact verification of the paper's Hirsch-index example (`main.tex:335`): the citation vector
`[13, 16, 27, 9, 2]` has H-index `4`. -/
theorem hirschIndex_paper_example :
    hirschIndex (Finset.univ : Finset (Fin 5)) ![13, 16, 27, 9, 2] = 4 := by
  decide

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The set `h(v, n) = {e ∈ N(v) | deg(e) ≥ n}` (`main.tex:338`). -/
def hirschSet (v : V) (n : ℕ) : Finset V :=
  (G.neighborFinset v).filter (fun e ↦ n ≤ G.degree e)

/-- Filter formula for `hirschSet`. -/
theorem hirschSet_eq_filter (v : V) (n : ℕ) :
    hirschSet G v n = (G.neighborFinset v).filter (fun e ↦ n ≤ G.degree e) := by
  rfl

/-- Vertex Hirsch index `H(v) = max {n | |h(v, n)| ≥ n}` (`main.tex:342`). -/
def vertexHIndex (v : V) : ℕ :=
  hirschIndex (G.neighborFinset v) (fun u ↦ G.degree u)

/-- Top-`k` vertex sequences under H-index ordering `X_{H-index}(k)` (`main.tex:346`). -/
def hIndexTopK (k : ℕ) : Set (Fin k → V) :=
  argmaxK k Finset.univ (vertexHIndex G)

/-- Membership characterization of `hIndexTopK`. -/
theorem mem_hIndexTopK_iff {k : ℕ} {x : Fin k → V} :
    x ∈ hIndexTopK G k ↔ x ∈ argmaxK k Finset.univ (vertexHIndex G) := by
  rfl

/-- Exact characterization `n ≤ H(v) ↔ n ≤ |h(v, n)|` (`main.tex:342`). -/
theorem le_vertexHIndex_iff (v : V) {n : ℕ} :
    n ≤ vertexHIndex G v ↔ n ≤ (hirschSet G v n).card :=
  le_hirschIndex_iff (G.neighborFinset v) (fun u ↦ G.degree u)

/-- Upper bound `H(v) ≤ deg(v)`. -/
theorem vertexHIndex_le_degree (v : V) : vertexHIndex G v ≤ G.degree v := by
  have h := (le_vertexHIndex_iff G v).mp le_rfl
  exact h.trans ((Finset.card_filter_le _ _).trans_eq (G.card_neighborFinset_eq_degree v))

/-- Lü–Zhou–Zhang–Stanley sandwich lower bound (`main.tex:334`, citing `[Hindex02]`): for every
vertex `v` of any finite simple graph, `c(v) ≤ H(v)`. Together with `vertexHIndex_le_degree`,
this establishes `c(v) ≤ H(v) ≤ deg(v)`. -/
theorem coreNumber_le_vertexHIndex (v : V) : coreNumber G v ≤ vertexHIndex G v := by
  rw [le_vertexHIndex_iff]
  have hv : v ∈ kCoreVertices G (coreNumber G v) := mem_kCoreVertices_coreNumber G v
  have hsub : (kCoreVertices G (coreNumber G v)).filter (G.Adj v) ⊆
      hirschSet G v (coreNumber G v) := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨huCore, hadj⟩
    refine Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v u).mpr hadj, ?_⟩
    exact le_degree_of_mem_kCoreVertices G huCore
  exact (le_card_filter_adj_kCoreVertices G (coreNumber G v) hv).trans (Finset.card_le_card hsub)

/-- On a `d`-regular graph, every vertex has `H(v) = d`. -/
theorem vertexHIndex_of_isRegularOfDegree {d : ℕ} (hd : G.IsRegularOfDegree d) (v : V) :
    vertexHIndex G v = d := by
  refine le_antisymm ((vertexHIndex_le_degree G v).trans_eq (hd v)) ?_
  rw [le_vertexHIndex_iff]
  have hfilt : hirschSet G v d = G.neighborFinset v := by
    ext u
    simp only [hirschSet, Finset.mem_filter, hd u, le_refl, and_true]
  rw [hfilt, G.card_neighborFinset_eq_degree, hd v]

end HIndexOrdering

end Papers.arxiv_2312_07644
