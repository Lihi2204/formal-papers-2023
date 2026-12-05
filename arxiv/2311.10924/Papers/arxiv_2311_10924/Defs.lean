module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, "Faster
   Streaming and Scalable Algorithms for Finding Directed Dense Subgraphs in Large Graphs",
   arXiv:2311.10924, https://arxiv.org/abs/2311.10924. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directed Dense Subgraph Preliminaries and Base Peeling Algorithm

Formalizes Section 2 (directed graph notation, directed density, and densest subgraphs) and
Section 3 (`alg:peeling-iteration` / `\VSetsUpdate` and Lemma 3.1 `passes`) of
Slobodan Mitrović and Theodore Pan, *"Faster Streaming and Scalable Algorithms for Finding
Directed Dense Subgraphs in Large Graphs"* (`arXiv:2311.10924`), together with the general
Charikar-style peeling approximation lemma used across the multi-pass, single-pass streaming,
and MPC analyses.

## Main definitions

* `Papers.arxiv_2311_10924.edgesBetween`, `outDegIn`, `inDegIn`, `outDeg`, `inDeg`,
  `edgeFinset`: directed edge sets and degrees on Mathlib's `Digraph V`.
* `Papers.arxiv_2311_10924.density`, `maxDensity`, `IsDensestSubgraph`, `IsApproxDensest`:
  directed subgraph density `|E_G(S, T)| / √(|S| · |T|)` and approximation ratios.
* `Papers.arxiv_2311_10924.threshold`: sampling threshold `ξ = 60 log n / ε²` (`eq:threshold`).
* `Papers.arxiv_2311_10924.peelSetS`, `peelSetT`, `vsetsUpdate`, `peelSeq`:
  Algorithm 1 (`alg:peeling-iteration`, `VSets-Update`) and its iteration sequence.
* `Papers.arxiv_2311_10924.maxPeelSteps`: explicit `O(log n / ε)` pass bound.

## Main results

* `Papers.arxiv_2311_10924.card_sdiff_peelSetS_lt`, `card_sdiff_peelSetT_lt`,
  `peeling_passes_bound`: Lemma 3.1 (`passes`, `main.tex:304-314`).
* `Papers.arxiv_2311_10924.peeling_trace_approx`: master Charikar peeling approximation theorem
  supporting exact peeling, sampled peeling, early-exit exact finishing, and approximate ratio `c`.
* `Papers.arxiv_2311_10924.base_peeling_approx`: deterministic `2(1 + ε)`-approximation for
  iterated `VSets-Update` on `G`.
-/

public section

namespace Papers.arxiv_2311_10924

section DigraphBasic

variable {V : Type*}

/-- Directed edges of `G` from vertex subset `S` to vertex subset `T`, denoted `E_G(S, T)` in
Section 2 (`main.tex:232`). -/
def edgesBetween (G : Digraph V) [DecidableRel G.Adj] (S T : Finset V) : Finset (V × V) :=
  (S ×ˢ T).filter fun e ↦ G.Adj e.1 e.2

/-- Out-degree of vertex `i` into vertex subset `T`, i.e. `|E_G(i, T)|` (`main.tex:233`). -/
def outDegIn (G : Digraph V) [DecidableRel G.Adj] (i : V) (T : Finset V) : ℕ :=
  (edgesBetween G {i} T).card

/-- In-degree of vertex `j` from vertex subset `S`, i.e. `|E_G(S, j)|` (`main.tex:233`). -/
def inDegIn (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) (j : V) : ℕ :=
  (edgesBetween G S {j}).card

/-- Directed graph whose edges are the pairs in a finite set `E`. -/
def digraphOfEdges (E : Finset (V × V)) : Digraph V where
  Adj u v := (u, v) ∈ E

/-- Adjacency in `digraphOfEdges E` is membership in `E`. -/
@[simp]
theorem digraphOfEdges_adj (E : Finset (V × V)) (u v : V) :
    (digraphOfEdges E).Adj u v ↔ (u, v) ∈ E :=
  Iff.rfl

/-- Decidable adjacency for `digraphOfEdges E`. -/
instance instDecidableRelDigraphOfEdges [DecidableEq V] (E : Finset (V × V)) :
    DecidableRel (digraphOfEdges E).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ E))

/-- Membership characterization for `edgesBetween G S T`. -/
theorem mem_edgesBetween {G : Digraph V} [DecidableRel G.Adj] {S T : Finset V} {e : V × V} :
    e ∈ edgesBetween G S T ↔ e.1 ∈ S ∧ e.2 ∈ T ∧ G.Adj e.1 e.2 := by
  simp only [edgesBetween, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- `edgesBetween` is monotone in both vertex subsets. -/
theorem edgesBetween_mono {G : Digraph V} [DecidableRel G.Adj] {S₁ S₂ T₁ T₂ : Finset V}
    (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) : edgesBetween G S₁ T₁ ⊆ edgesBetween G S₂ T₂ := by
  intro e he
  rw [mem_edgesBetween] at he ⊢
  exact ⟨hS he.1, hT he.2.1, he.2.2⟩

/-- `edgesBetween` is monotone in the underlying digraph. -/
theorem edgesBetween_le_of_le {H G : Digraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hHG : H ≤ G) (S T : Finset V) : edgesBetween H S T ⊆ edgesBetween G S T := by
  intro e he
  rw [mem_edgesBetween] at he ⊢
  exact ⟨he.1, he.2.1, hHG he.2.2⟩

/-- `edgesBetween` of `digraphOfEdges E` is `E` intersected with `S ×ˢ T`. -/
theorem edgesBetween_digraphOfEdges [DecidableEq V] (E : Finset (V × V)) (S T : Finset V) :
    edgesBetween (digraphOfEdges E) S T = E.filter fun e ↦ e.1 ∈ S ∧ e.2 ∈ T := by
  ext ⟨u, v⟩
  simp only [mem_edgesBetween, digraphOfEdges_adj, Finset.mem_filter]
  tauto

/-- `edgesBetween G ∅ T` is empty. -/
@[simp]
theorem edgesBetween_empty_left (G : Digraph V) [DecidableRel G.Adj] (T : Finset V) :
    edgesBetween G ∅ T = ∅ := by
  ext e
  simp only [mem_edgesBetween, Finset.notMem_empty, false_and]

/-- `edgesBetween G S ∅` is empty. -/
@[simp]
theorem edgesBetween_empty_right (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) :
    edgesBetween G S ∅ = ∅ := by
  ext e
  simp only [mem_edgesBetween, Finset.notMem_empty, false_and, and_false]

/-- The edge set `edgesBetween G S T` is the disjoint union of `{i} × T`-edges over `i ∈ S`. -/
theorem card_edgesBetween_eq_sum_outDegIn (G : Digraph V) [DecidableRel G.Adj]
    (S T : Finset V) : (edgesBetween G S T).card = ∑ i ∈ S, outDegIn G i T := by
  classical
  have hbi : edgesBetween G S T = S.biUnion (fun i ↦ edgesBetween G {i} T) := by
    ext ⟨u, v⟩
    simp only [mem_edgesBetween, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨hu, hv, hadj⟩
      exact ⟨u, hu, rfl, hv, hadj⟩
    · rintro ⟨i, hi, rfl, hv, hadj⟩
      exact ⟨hi, hv, hadj⟩
  rw [hbi, Finset.card_biUnion]
  · rfl
  · intro i _ j _ hij
    refine Finset.disjoint_left.2 fun ⟨u, v⟩ hu hv ↦ ?_
    rw [mem_edgesBetween, Finset.mem_singleton] at hu hv
    exact hij (hu.1.symm.trans hv.1)

/-- The edge set `edgesBetween G S T` is the disjoint union of `S × {j}`-edges over `j ∈ T`. -/
theorem card_edgesBetween_eq_sum_inDegIn (G : Digraph V) [DecidableRel G.Adj]
    (S T : Finset V) : (edgesBetween G S T).card = ∑ j ∈ T, inDegIn G S j := by
  classical
  have hbi : edgesBetween G S T = T.biUnion (fun j ↦ edgesBetween G S {j}) := by
    ext ⟨u, v⟩
    simp only [mem_edgesBetween, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨hu, hv, hadj⟩
      exact ⟨v, hv, hu, rfl, hadj⟩
    · rintro ⟨j, hj, hu, rfl, hadj⟩
      exact ⟨hu, hj, hadj⟩
  rw [hbi, Finset.card_biUnion]
  · rfl
  · intro i _ j _ hij
    refine Finset.disjoint_left.2 fun ⟨u, v⟩ hu hv ↦ ?_
    rw [mem_edgesBetween, Finset.mem_singleton] at hu hv
    exact hij (hu.2.1.symm.trans hv.2.1)

/-- `outDegIn G i T` equals the number of `j ∈ T` with `G.Adj i j`. -/
theorem outDegIn_eq_card_filter (G : Digraph V) [DecidableRel G.Adj] (i : V) (T : Finset V) :
    outDegIn G i T = (T.filter fun j ↦ G.Adj i j).card := by
  unfold outDegIn
  refine Finset.card_bij (fun e _ ↦ e.2) ?_ ?_ ?_
  · intro ⟨u, v⟩ he
    rw [mem_edgesBetween, Finset.mem_singleton] at he
    rw [Finset.mem_filter]
    exact ⟨he.2.1, he.1 ▸ he.2.2⟩
  · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hv
    rw [mem_edgesBetween, Finset.mem_singleton] at h₁ h₂
    exact Prod.ext (h₁.1.trans h₂.1.symm) hv
  · intro v hv
    rw [Finset.mem_filter] at hv
    exact ⟨(i, v), mem_edgesBetween.2 ⟨Finset.mem_singleton_self i, hv.1, hv.2⟩, rfl⟩

/-- `inDegIn G S j` equals the number of `i ∈ S` with `G.Adj i j`. -/
theorem inDegIn_eq_card_filter (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) (j : V) :
    inDegIn G S j = (S.filter fun i ↦ G.Adj i j).card := by
  unfold inDegIn
  refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
  · intro ⟨u, v⟩ he
    rw [mem_edgesBetween, Finset.mem_singleton] at he
    rw [Finset.mem_filter]
    exact ⟨he.1, he.2.1 ▸ he.2.2⟩
  · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hu
    rw [mem_edgesBetween, Finset.mem_singleton] at h₁ h₂
    exact Prod.ext hu (h₁.2.1.trans h₂.2.1.symm)
  · intro u hu
    rw [Finset.mem_filter] at hu
    exact ⟨(u, j), mem_edgesBetween.2 ⟨hu.1, Finset.mem_singleton_self j, hu.2⟩, rfl⟩

/-- `outDegIn` is monotone in the target set `T`. -/
theorem outDegIn_mono (G : Digraph V) [DecidableRel G.Adj] (i : V) {T₁ T₂ : Finset V}
    (hT : T₁ ⊆ T₂) : outDegIn G i T₁ ≤ outDegIn G i T₂ :=
  Finset.card_le_card (edgesBetween_mono (Finset.Subset.refl _) hT)

/-- `inDegIn` is monotone in the source set `S`. -/
theorem inDegIn_mono (G : Digraph V) [DecidableRel G.Adj] {S₁ S₂ : Finset V} (j : V)
    (hS : S₁ ⊆ S₂) : inDegIn G S₁ j ≤ inDegIn G S₂ j :=
  Finset.card_le_card (edgesBetween_mono hS (Finset.Subset.refl _))

/-- Directed density `ρ(S, T) = |E_G(S, T)| / √(|S| · |T|)` (`main.tex:239`). -/
@[expose] noncomputable def density (G : Digraph V) [DecidableRel G.Adj] (S T : Finset V) : ℝ :=
  ((edgesBetween G S T).card : ℝ) / Real.sqrt ((S.card : ℝ) * (T.card : ℝ))

/-- Density is always nonnegative. -/
theorem density_nonneg (G : Digraph V) [DecidableRel G.Adj] (S T : Finset V) :
    0 ≤ density G S T := by
  unfold density
  positivity

/-- Density with an empty source set is `0`. -/
@[simp]
theorem density_empty_left (G : Digraph V) [DecidableRel G.Adj] (T : Finset V) :
    density G ∅ T = 0 := by
  simp only [density, edgesBetween_empty_left, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Density with an empty target set is `0`. -/
@[simp]
theorem density_empty_right (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) :
    density G S ∅ = 0 := by
  simp only [density, edgesBetween_empty_right, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Formula expressing directed density `ρ(S, T)` as `|E_G(S, T)| / √(|S| · |T|)`. -/
theorem density_eq_div (G : Digraph V) [DecidableRel G.Adj] (S T : Finset V) :
    density G S T =
      ((edgesBetween G S T).card : ℝ) / Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) :=
  rfl

/-- Optimal density of subgraphs contained in `S × T`. -/
noncomputable def maxDensityWithin (G : Digraph V) [DecidableRel G.Adj]
    (S T : Finset V) : ℝ :=
  (S.powerset ×ˢ T.powerset).sup'
    (Finset.Nonempty.product ⟨∅, Finset.empty_mem_powerset S⟩ ⟨∅, Finset.empty_mem_powerset T⟩)
    fun p ↦ density G p.1 p.2

/-- Every `(A, B)` with `A ⊆ S` and `B ⊆ T` has density at most `maxDensityWithin G S T`. -/
theorem density_le_maxDensityWithin {G : Digraph V} [DecidableRel G.Adj] {S T A B : Finset V}
    (hA : A ⊆ S) (hB : B ⊆ T) : density G A B ≤ maxDensityWithin G S T := by
  have hmem : (A, B) ∈ S.powerset ×ˢ T.powerset :=
    Finset.mem_product.2 ⟨Finset.mem_powerset.2 hA, Finset.mem_powerset.2 hB⟩
  unfold maxDensityWithin
  exact Finset.le_sup' (f := fun p : Finset V × Finset V ↦ density G p.1 p.2) hmem

/-- A pair `(A, B)` attaining `maxDensityWithin G S T`. -/
noncomputable def bestSubgraphWithin (G : Digraph V) [DecidableRel G.Adj]
    (S T : Finset V) : Finset V × Finset V :=
  (Finset.exists_mem_eq_sup'
    (Finset.Nonempty.product ⟨∅, Finset.empty_mem_powerset S⟩ ⟨∅, Finset.empty_mem_powerset T⟩)
    (fun p : Finset V × Finset V ↦ density G p.1 p.2)).choose

/-- `bestSubgraphWithin G S T` achieves `maxDensityWithin G S T` and lies inside `S × T`. -/
theorem bestSubgraphWithin_spec (G : Digraph V) [DecidableRel G.Adj] (S T : Finset V) :
    (bestSubgraphWithin G S T).1 ⊆ S ∧ (bestSubgraphWithin G S T).2 ⊆ T ∧
      density G (bestSubgraphWithin G S T).1 (bestSubgraphWithin G S T).2 =
        maxDensityWithin G S T := by
  have h := (Finset.exists_mem_eq_sup'
    (Finset.Nonempty.product ⟨∅, Finset.empty_mem_powerset S⟩ ⟨∅, Finset.empty_mem_powerset T⟩)
    (fun p : Finset V × Finset V ↦ density G p.1 p.2)).choose_spec
  rcases h with ⟨hmem, heq⟩
  rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hmem
  exact ⟨hmem.1, hmem.2, heq.symm⟩

/-- `(S, T)` is a directed densest subgraph of `G` (nonempty vertex subsets maximizing `ρ`,
`main.tex:239`). -/
@[expose] def IsDensestSubgraph (G : Digraph V) [DecidableRel G.Adj] (S T : Finset V) : Prop :=
  S.Nonempty ∧ T.Nonempty ∧ ∀ S' T' : Finset V, density G S' T' ≤ density G S T

/-- The sampling threshold `ξ = 60 log n / ε²` (`eq:threshold`, `main.tex:325`). -/
@[expose] noncomputable def threshold (n : ℕ) (ε : ℝ) : ℝ :=
  60 * Real.log (n : ℝ) / ε ^ 2

/-- `threshold n ε` is nonnegative for `1 ≤ n`. -/
theorem threshold_nonneg {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) : 0 ≤ threshold n ε := by
  unfold threshold
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  positivity

/-- `threshold n ε` is strictly positive for `2 ≤ n` and `0 < ε`. -/
theorem threshold_pos {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε : 0 < ε) : 0 < threshold n ε := by
  unfold threshold
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  positivity

/-- Algebraic identity `ε² · threshold n ε = 60 · log n` for `ε ≠ 0`. -/
theorem sq_mul_threshold {n : ℕ} {ε : ℝ} (hε : ε ≠ 0) :
    ε ^ 2 * threshold n ε = 60 * Real.log (n : ℝ) := by
  unfold threshold
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  field_simp [hε2]

/-- Formula expressing `threshold n ε` as `60 · log n / ε²`. -/
theorem threshold_eq (n : ℕ) (ε : ℝ) : threshold n ε = 60 * Real.log (n : ℝ) / ε ^ 2 := rfl

/-- On a 1-vertex graph, `threshold 1 ε = 0`. -/
@[simp]
theorem threshold_one (ε : ℝ) : threshold 1 ε = 0 := by
  simp [threshold]

end DigraphBasic

section FiniteDigraph

variable {V : Type*} [Fintype V]

/-- The full edge set `E_G` of a finite directed graph `G`. -/
@[expose] def edgeFinset (G : Digraph V) [DecidableRel G.Adj] : Finset (V × V) :=
  edgesBetween G Finset.univ Finset.univ

/-- Total out-degree `d⁺_G(v)` of vertex `v` in `G` (`main.tex:235`). -/
@[expose] def outDeg (G : Digraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  outDegIn G v Finset.univ

/-- Total in-degree `d⁻_G(v)` of vertex `v` in `G` (`main.tex:235`). -/
@[expose] def inDeg (G : Digraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  inDegIn G Finset.univ v

/-- `edgeFinset G` equals `edgesBetween G univ univ`. -/
theorem edgeFinset_eq_edgesBetween (G : Digraph V) [DecidableRel G.Adj] :
    edgeFinset G = edgesBetween G Finset.univ Finset.univ := rfl

/-- `outDeg G v` equals `outDegIn G v univ`. -/
theorem outDeg_eq_outDegIn (G : Digraph V) [DecidableRel G.Adj] (v : V) :
    outDeg G v = outDegIn G v Finset.univ := rfl

/-- `inDeg G v` equals `inDegIn G univ v`. -/
theorem inDeg_eq_inDegIn (G : Digraph V) [DecidableRel G.Adj] (v : V) :
    inDeg G v = inDegIn G Finset.univ v := rfl

/-- Membership characterization for `edgeFinset G`. -/
theorem mem_edgeFinset {G : Digraph V} [DecidableRel G.Adj] {e : V × V} :
    e ∈ edgeFinset G ↔ G.Adj e.1 e.2 := by
  simp only [edgeFinset, mem_edgesBetween, Finset.mem_univ, true_and]

/-- `edgeFinset` of `digraphOfEdges E` equals `E`. -/
@[simp]
theorem edgeFinset_digraphOfEdges [DecidableEq V] (E : Finset (V × V)) :
    edgeFinset (digraphOfEdges E) = E := by
  ext ⟨u, v⟩
  simp only [mem_edgeFinset, digraphOfEdges_adj]

/-- `digraphOfEdges E` is a subgraph of `G` iff `E ⊆ edgeFinset G`. -/
theorem digraphOfEdges_le_iff {E : Finset (V × V)} {G : Digraph V} [DecidableRel G.Adj] :
    digraphOfEdges E ≤ G ↔ E ⊆ edgeFinset G := by
  constructor
  · intro h ⟨u, v⟩ he
    rw [mem_edgeFinset]
    exact h he
  · intro h u v huv
    exact (mem_edgeFinset (G := G)).1 (h huv)

/-- A directed graph on `n` vertices has at most `n²` edges. -/
theorem card_edgeFinset_le_sq (G : Digraph V) [DecidableRel G.Adj] :
    (edgeFinset G).card ≤ (Fintype.card V) ^ 2 := by
  calc (edgeFinset G).card
      ≤ (Finset.univ ×ˢ (Finset.univ : Finset V)).card := Finset.card_filter_le _ _
    _ = (Fintype.card V) ^ 2 := by
        rw [Finset.card_product, Finset.card_univ, sq]

/-- `edgesBetween G S T` is a subset of `edgeFinset G`. -/
theorem edgesBetween_subset_edgeFinset (G : Digraph V) [DecidableRel G.Adj] (S T : Finset V) :
    edgesBetween G S T ⊆ edgeFinset G :=
  edgesBetween_mono (Finset.subset_univ S) (Finset.subset_univ T)

/-- Optimal directed density `ρ*(G) = max_{S, T ⊆ V} ρ(S, T)` (`main.tex:239`). -/
noncomputable def maxDensity (G : Digraph V) [DecidableRel G.Adj] : ℝ :=
  (Finset.univ : Finset (Finset V × Finset V)).sup' Finset.univ_nonempty
    fun p ↦ density G p.1 p.2

/-- Every pair `(S, T)` has density at most `maxDensity G`. -/
theorem density_le_maxDensity (G : Digraph V) [DecidableRel G.Adj] (S T : Finset V) :
    density G S T ≤ maxDensity G :=
  Finset.le_sup' (f := fun p : Finset V × Finset V ↦ density G p.1 p.2) (Finset.mem_univ (S, T))

/-- `maxDensity G` is nonnegative. -/
theorem maxDensity_nonneg (G : Digraph V) [DecidableRel G.Adj] : 0 ≤ maxDensity G :=
  (density_nonneg G ∅ ∅).trans (density_le_maxDensity G ∅ ∅)

/-- `maxDensity G ≤ r` iff every pair `(S, T)` has `density G S T ≤ r`. -/
theorem maxDensity_le_iff {G : Digraph V} [DecidableRel G.Adj] {r : ℝ} :
    maxDensity G ≤ r ↔ ∀ S T : Finset V, density G S T ≤ r := by
  unfold maxDensity
  rw [Finset.sup'_le_iff]
  constructor
  · intro h S T
    exact h (S, T) (Finset.mem_univ _)
  · intro h p _
    exact h p.1 p.2

/-- A densest subgraph achieves `maxDensity G`. -/
theorem IsDensestSubgraph.density_eq_maxDensity {G : Digraph V} [DecidableRel G.Adj]
    {S T : Finset V} (h : IsDensestSubgraph G S T) : density G S T = maxDensity G :=
  le_antisymm (density_le_maxDensity G S T) (maxDensity_le_iff.2 h.2.2)

/-- `(S, T)` is an `α`-approximate directed densest subgraph of `G`: `ρ*(G) ≤ α · ρ(S, T)`. -/
@[expose] def IsApproxDensest (G : Digraph V) [DecidableRel G.Adj] (α : ℝ)
    (S T : Finset V) : Prop :=
  maxDensity G ≤ α * density G S T

/-- Characterization of `IsApproxDensest` in terms of `maxDensity`. -/
theorem isApproxDensest_iff (G : Digraph V) [DecidableRel G.Adj] (α : ℝ) (S T : Finset V) :
    IsApproxDensest G α S T ↔ maxDensity G ≤ α * density G S T := Iff.rfl

end FiniteDigraph

/-- Every digraph on a nonempty finite vertex type admits a directed densest subgraph. -/
theorem exists_isDensestSubgraph {V : Type*} [Finite V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] : ∃ S T : Finset V, IsDensestSubgraph G S T := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨⟨S, T⟩, _, hST⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : Finset V × Finset V ↦ density G p.1 p.2)
  have hmax : maxDensity G = density G S T := hST
  by_cases hne : S.Nonempty ∧ T.Nonempty
  · exact ⟨S, T, hne.1, hne.2, fun S' T' ↦ (density_le_maxDensity G S' T').trans_eq hmax⟩
  · refine ⟨Finset.univ, Finset.univ, Finset.univ_nonempty, Finset.univ_nonempty, fun S' T' ↦ ?_⟩
    have hzero : maxDensity G = 0 := by
      rw [hmax]
      rcases not_and_or.1 hne with hS | hT
      · rw [Finset.not_nonempty_iff_eq_empty.1 hS, density_empty_left]
      · rw [Finset.not_nonempty_iff_eq_empty.1 hT, density_empty_right]
    exact (density_le_maxDensity G S' T').trans (hzero.le.trans (density_nonneg G _ _))

section PeelingAlgorithm

variable {V : Type*}

/-- Vertices `A(S)` peeled from `S` in line 2 of Algorithm 1 (`alg:peeling-iteration`,
`main.tex:284`). Clearing the denominator `|S|` avoids totalized division by `0` when `S = ∅`. -/
noncomputable def peelSetS (H : Digraph V) [DecidableRel H.Adj] (ε : ℝ)
    (S T : Finset V) : Finset V := by
  classical
  exact S.filter fun i ↦
    (outDegIn H i T : ℝ) * (S.card : ℝ) ≤ (1 + ε) * ((edgesBetween H S T).card : ℝ)

/-- Vertices `B(T)` peeled from `T` in line 5 of Algorithm 1 (`alg:peeling-iteration`,
`main.tex:289`). Clearing the denominator `|T|` avoids totalized division by `0` when `T = ∅`. -/
noncomputable def peelSetT (H : Digraph V) [DecidableRel H.Adj] (ε : ℝ)
    (S T : Finset V) : Finset V := by
  classical
  exact T.filter fun j ↦
    (inDegIn H S j : ℝ) * (T.card : ℝ) ≤ (1 + ε) * ((edgesBetween H S T).card : ℝ)

/-- Membership in `peelSetS` matches `|E_H(i, T)| ≤ (1 + ε) |E_H(S, T)| / |S|` when `S` is
nonempty. -/
theorem mem_peelSetS_iff {H : Digraph V} [DecidableRel H.Adj] {ε : ℝ} {S T : Finset V}
    (hS : S.Nonempty) {i : V} :
    i ∈ peelSetS H ε S T ↔
      i ∈ S ∧ (outDegIn H i T : ℝ) ≤ (1 + ε) * ((edgesBetween H S T).card : ℝ) / (S.card : ℝ) := by
  classical
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hS.card_pos
  simp only [peelSetS, Finset.mem_filter, le_div_iff₀ hSpos]

/-- Membership in `peelSetT` matches `|E_H(S, j)| ≤ (1 + ε) |E_H(S, T)| / |T|` when `T` is
nonempty. -/
theorem mem_peelSetT_iff {H : Digraph V} [DecidableRel H.Adj] {ε : ℝ} {S T : Finset V}
    (hT : T.Nonempty) {j : V} :
    j ∈ peelSetT H ε S T ↔
      j ∈ T ∧ (inDegIn H S j : ℝ) ≤ (1 + ε) * ((edgesBetween H S T).card : ℝ) / (T.card : ℝ) := by
  classical
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.2 hT.card_pos
  simp only [peelSetT, Finset.mem_filter, le_div_iff₀ hTpos]

/-- Algorithm 1 (`alg:peeling-iteration`, `\VSetsUpdate`, `main.tex:277-301`): one peeling step
using ratio threshold `c` and approximation parameter `ε` on graph `H`. -/
noncomputable def vsetsUpdate (H : Digraph V) [DecidableRel H.Adj] (c ε : ℝ)
    (S T : Finset V) : Finset V × Finset V := by
  classical
  exact if (S.card : ℝ) ≥ c * (T.card : ℝ) then
    (S \ peelSetS H ε S T, T)
  else
    (S, T \ peelSetT H ε S T)

/-- `vsetsUpdate` branch when `|S| ≥ c · |T|` (equivalently `|S|/|T| ≥ c` for `T.Nonempty`). -/
theorem vsetsUpdate_of_ge [DecidableEq V] (H : Digraph V) [DecidableRel H.Adj] {c ε : ℝ}
    {S T : Finset V} (h : (S.card : ℝ) ≥ c * (T.card : ℝ)) :
    vsetsUpdate H c ε S T = (S \ peelSetS H ε S T, T) := by
  classical
  unfold vsetsUpdate
  rw [ite_eq_left h]
  refine Prod.ext ?_ rfl
  ext x
  simp only [Finset.mem_sdiff]

/-- `vsetsUpdate` branch when `|S| < c · |T|` (equivalently `|S|/|T| < c` for `T.Nonempty`). -/
theorem vsetsUpdate_of_lt [DecidableEq V] (H : Digraph V) [DecidableRel H.Adj] {c ε : ℝ}
    {S T : Finset V} (h : (S.card : ℝ) < c * (T.card : ℝ)) :
    vsetsUpdate H c ε S T = (S, T \ peelSetT H ε S T) := by
  classical
  unfold vsetsUpdate
  rw [ite_eq_right (not_le.2 h)]
  refine Prod.ext rfl ?_
  ext x
  simp only [Finset.mem_sdiff]

/-- `vsetsUpdate` only removes vertices from `S` and `T`. -/
theorem vsetsUpdate_subset (H : Digraph V) [DecidableRel H.Adj] (c ε : ℝ) (S T : Finset V) :
    (vsetsUpdate H c ε S T).1 ⊆ S ∧ (vsetsUpdate H c ε S T).2 ⊆ T := by
  classical
  by_cases h : (S.card : ℝ) ≥ c * (T.card : ℝ)
  · rw [vsetsUpdate_of_ge H h]
    exact ⟨Finset.sdiff_subset, Finset.Subset.refl T⟩
  · rw [vsetsUpdate_of_lt H (lt_of_not_ge h)]
    exact ⟨Finset.Subset.refl S, Finset.sdiff_subset⟩

/-- Peeling `S` strictly reduces `|S|` by a factor greater than `1 + ε` (`main.tex:310-311`). -/
theorem card_sdiff_peelSetS_lt [DecidableEq V] (H : Digraph V) [DecidableRel H.Adj] {ε : ℝ}
    (hε : 0 < ε) {S T : Finset V} (hS : S.Nonempty) :
    ((S \ peelSetS H ε S T).card : ℝ) < (S.card : ℝ) / (1 + ε) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hS.card_pos
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  set S' := S \ peelSetS H ε S T
  by_cases hS' : S'.Nonempty
  · have hEpos : (0 : ℝ) < ((edgesBetween H S T).card : ℝ) := by
      obtain ⟨u, hu⟩ := hS'
      have huS : u ∈ S := (Finset.mem_sdiff.1 hu).1
      have huNot : u ∉ peelSetS H ε S T := (Finset.mem_sdiff.1 hu).2
      rw [mem_peelSetS_iff hS] at huNot
      have hgt : (1 + ε) * ((edgesBetween H S T).card : ℝ) / (S.card : ℝ) <
          (outDegIn H u T : ℝ) :=
        lt_of_not_ge fun hle ↦ huNot ⟨huS, hle⟩
      have hle : (outDegIn H u T : ℝ) ≤ ((edgesBetween H S T).card : ℝ) := by
        exact_mod_cast Finset.single_le_sum (f := fun i ↦ outDegIn H i T)
          (fun _ _ ↦ Nat.zero_le _) huS |>.trans_eq (card_edgesBetween_eq_sum_outDegIn H S T).symm
      by_contra hE0
      have hEeq : ((edgesBetween H S T).card : ℝ) = 0 :=
        le_antisymm (le_of_not_gt hE0) (Nat.cast_nonneg _)
      rw [hEeq] at hgt hle
      simp only [mul_zero, zero_div] at hgt
      linarith
    have hsum_gt : (S'.card : ℝ) * ((1 + ε) * ((edgesBetween H S T).card : ℝ) / (S.card : ℝ)) <
        ∑ u ∈ S', (outDegIn H u T : ℝ) := by
      calc (S'.card : ℝ) * ((1 + ε) * ((edgesBetween H S T).card : ℝ) / (S.card : ℝ))
          = ∑ _u ∈ S', ((1 + ε) * ((edgesBetween H S T).card : ℝ) / (S.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ u ∈ S', (outDegIn H u T : ℝ) := by
            refine Finset.sum_lt_sum_of_nonempty hS' fun u hu ↦ ?_
            have huS : u ∈ S := (Finset.mem_sdiff.1 hu).1
            have huNot : u ∉ peelSetS H ε S T := (Finset.mem_sdiff.1 hu).2
            rw [mem_peelSetS_iff hS] at huNot
            exact lt_of_not_ge fun hle ↦ huNot ⟨huS, hle⟩
    have hsum_le : ∑ u ∈ S', (outDegIn H u T : ℝ) ≤ ((edgesBetween H S T).card : ℝ) := by
      rw [card_edgesBetween_eq_sum_outDegIn, Nat.cast_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ Nat.cast_nonneg _
    have hmul : (S'.card : ℝ) * ((1 + ε) * ((edgesBetween H S T).card : ℝ) / (S.card : ℝ)) <
        ((edgesBetween H S T).card : ℝ) := hsum_gt.trans_le hsum_le
    rw [lt_div_iff₀ h1ε]
    have hmul' : (S'.card : ℝ) * (1 + ε) * ((edgesBetween H S T).card : ℝ) <
        (S.card : ℝ) * ((edgesBetween H S T).card : ℝ) := by
      have := (mul_lt_mul_iff_left₀ hSpos).2 hmul
      have hcancel : (S'.card : ℝ) * ((1 + ε) * ((edgesBetween H S T).card : ℝ) / (S.card : ℝ)) *
          (S.card : ℝ) = (S'.card : ℝ) * (1 + ε) * ((edgesBetween H S T).card : ℝ) := by
        field_simp [hSpos.ne']
      linarith
    exact lt_of_mul_lt_mul_right hmul' hEpos.le
  · rw [Finset.not_nonempty_iff_eq_empty.1 hS', Finset.card_empty, Nat.cast_zero]
    exact div_pos hSpos h1ε

/-- Peeling `T` strictly reduces `|T|` by a factor greater than `1 + ε` (`main.tex:312`). -/
theorem card_sdiff_peelSetT_lt [DecidableEq V] (H : Digraph V) [DecidableRel H.Adj] {ε : ℝ}
    (hε : 0 < ε) {S T : Finset V} (hT : T.Nonempty) :
    ((T \ peelSetT H ε S T).card : ℝ) < (T.card : ℝ) / (1 + ε) := by
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.2 hT.card_pos
  have h1ε : (0 : ℝ) < 1 + ε := by linarith
  set T' := T \ peelSetT H ε S T
  by_cases hT' : T'.Nonempty
  · have hEpos : (0 : ℝ) < ((edgesBetween H S T).card : ℝ) := by
      obtain ⟨v, hv⟩ := hT'
      have hvT : v ∈ T := (Finset.mem_sdiff.1 hv).1
      have hvNot : v ∉ peelSetT H ε S T := (Finset.mem_sdiff.1 hv).2
      rw [mem_peelSetT_iff hT] at hvNot
      have hgt : (1 + ε) * ((edgesBetween H S T).card : ℝ) / (T.card : ℝ) <
          (inDegIn H S v : ℝ) :=
        lt_of_not_ge fun hle ↦ hvNot ⟨hvT, hle⟩
      have hle : (inDegIn H S v : ℝ) ≤ ((edgesBetween H S T).card : ℝ) := by
        exact_mod_cast Finset.single_le_sum (f := fun j ↦ inDegIn H S j)
          (fun _ _ ↦ Nat.zero_le _) hvT |>.trans_eq (card_edgesBetween_eq_sum_inDegIn H S T).symm
      by_contra hE0
      have hEeq : ((edgesBetween H S T).card : ℝ) = 0 :=
        le_antisymm (le_of_not_gt hE0) (Nat.cast_nonneg _)
      rw [hEeq] at hgt hle
      simp only [mul_zero, zero_div] at hgt
      linarith
    have hsum_gt : (T'.card : ℝ) * ((1 + ε) * ((edgesBetween H S T).card : ℝ) / (T.card : ℝ)) <
        ∑ v ∈ T', (inDegIn H S v : ℝ) := by
      calc (T'.card : ℝ) * ((1 + ε) * ((edgesBetween H S T).card : ℝ) / (T.card : ℝ))
          = ∑ _v ∈ T', ((1 + ε) * ((edgesBetween H S T).card : ℝ) / (T.card : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ v ∈ T', (inDegIn H S v : ℝ) := by
            refine Finset.sum_lt_sum_of_nonempty hT' fun v hv ↦ ?_
            have hvT : v ∈ T := (Finset.mem_sdiff.1 hv).1
            have hvNot : v ∉ peelSetT H ε S T := (Finset.mem_sdiff.1 hv).2
            rw [mem_peelSetT_iff hT] at hvNot
            exact lt_of_not_ge fun hle ↦ hvNot ⟨hvT, hle⟩
    have hsum_le : ∑ v ∈ T', (inDegIn H S v : ℝ) ≤ ((edgesBetween H S T).card : ℝ) := by
      rw [card_edgesBetween_eq_sum_inDegIn, Nat.cast_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ Nat.cast_nonneg _
    have hmul : (T'.card : ℝ) * ((1 + ε) * ((edgesBetween H S T).card : ℝ) / (T.card : ℝ)) <
        ((edgesBetween H S T).card : ℝ) := hsum_gt.trans_le hsum_le
    rw [lt_div_iff₀ h1ε]
    have hmul' : (T'.card : ℝ) * (1 + ε) * ((edgesBetween H S T).card : ℝ) <
        (T.card : ℝ) * ((edgesBetween H S T).card : ℝ) := by
      have := (mul_lt_mul_iff_left₀ hTpos).2 hmul
      have hcancel : (T'.card : ℝ) * ((1 + ε) * ((edgesBetween H S T).card : ℝ) / (T.card : ℝ)) *
          (T.card : ℝ) = (T'.card : ℝ) * (1 + ε) * ((edgesBetween H S T).card : ℝ) := by
        field_simp [hTpos.ne']
      linarith
    exact lt_of_mul_lt_mul_right hmul' hEpos.le
  · rw [Finset.not_nonempty_iff_eq_empty.1 hT', Finset.card_empty, Nat.cast_zero]
    exact div_pos hTpos h1ε

/-- One `vsetsUpdate` step on nonempty `(S, T)` strictly shrinks `|S| · |T|` by `> 1 + ε`. -/
theorem vsetsUpdate_prod_card_lt (H : Digraph V) [DecidableRel H.Adj] {c ε : ℝ} (hε : 0 < ε)
    {S T : Finset V} (hS : S.Nonempty) (hT : T.Nonempty) :
    (((vsetsUpdate H c ε S T).1.card * (vsetsUpdate H c ε S T).2.card : ℕ) : ℝ) <
      ((S.card * T.card : ℕ) : ℝ) / (1 + ε) := by
  classical
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hS.card_pos
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.2 hT.card_pos
  by_cases h : (S.card : ℝ) ≥ c * (T.card : ℝ)
  · rw [vsetsUpdate_of_ge H h]
    push_cast
    calc ((S \ peelSetS H ε S T).card : ℝ) * (T.card : ℝ)
        < ((S.card : ℝ) / (1 + ε)) * (T.card : ℝ) :=
          mul_lt_mul_of_pos_right (card_sdiff_peelSetS_lt H hε hS) hTpos
      _ = (S.card : ℝ) * (T.card : ℝ) / (1 + ε) := by ring
  · rw [vsetsUpdate_of_lt H (lt_of_not_ge h)]
    push_cast
    calc (S.card : ℝ) * ((T \ peelSetT H ε S T).card : ℝ)
        < (S.card : ℝ) * ((T.card : ℝ) / (1 + ε)) :=
          mul_lt_mul_of_pos_left (card_sdiff_peelSetT_lt H hε hT) hSpos
      _ = (S.card : ℝ) * (T.card : ℝ) / (1 + ε) := by ring

/-- Iterated `vsetsUpdate` sequence starting from `(V, V)` using subgraph `H t` at step `t`. -/
noncomputable def peelSeq [Fintype V] (H : ℕ → Digraph V) [∀ t, DecidableRel (H t).Adj] (c ε : ℝ) :
    ℕ → Finset V × Finset V
  | 0 => (Finset.univ, Finset.univ)
  | t + 1 => vsetsUpdate (H t) c ε (peelSeq H c ε t).1 (peelSeq H c ε t).2

/-- Explicit pass-count upper bound `⌊2 log_{1+ε} n⌋ + 1` for Lemma 3.1 (`passes`). -/
@[expose] noncomputable def maxPeelSteps (n : ℕ) (ε : ℝ) : ℕ :=
  Nat.floor (2 * Real.logb (1 + ε) (n : ℝ)) + 1

/-- Formula for `maxPeelSteps n ε`. -/
theorem maxPeelSteps_eq (n : ℕ) (ε : ℝ) :
    maxPeelSteps n ε = Nat.floor (2 * Real.logb (1 + ε) (n : ℝ)) + 1 := rfl

/-- `maxPeelSteps n ε` is always strictly positive (`≥ 1`). -/
theorem maxPeelSteps_pos (n : ℕ) (ε : ℝ) : 0 < maxPeelSteps n ε := by
  unfold maxPeelSteps; omega

/-- `2 · log_{1+ε} n` is strictly bounded above by `maxPeelSteps n ε`. -/
theorem two_mul_logb_lt_maxPeelSteps (n : ℕ) (ε : ℝ) :
    2 * Real.logb (1 + ε) (n : ℝ) < (maxPeelSteps n ε : ℝ) := by
  unfold maxPeelSteps; push_cast; exact Nat.lt_floor_add_one _

/-- On a 1-vertex graph, `maxPeelSteps 1 ε = 1`. -/
@[simp]
theorem maxPeelSteps_one (ε : ℝ) : maxPeelSteps 1 ε = 1 := by
  simp [maxPeelSteps, Real.logb]

/-- **Lemma 3.1 (`passes`, `main.tex:304-314`)**: starting from `(V, V)` and repeatedly applying
`VSets-Update` (on any sequence of subgraphs `H t`), one of the two sets becomes empty within at
most `maxPeelSteps n ε = ⌊2 log_{1+ε} n⌋ + 1` iterations. -/
theorem peeling_passes_bound [Fintype V] (H : ℕ → Digraph V) [∀ t, DecidableRel (H t).Adj]
    {c ε : ℝ} (hε : 0 < ε) :
    ∃ t ≤ maxPeelSteps (Fintype.card V) ε,
      (peelSeq H c ε t).1 = ∅ ∨ (peelSeq H c ε t).2 = ∅ := by
  set n := Fintype.card V
  set M := maxPeelSteps n ε
  by_contra hnone
  push Not at hnone
  have h1ε : (1 : ℝ) < 1 + ε := by linarith
  have hprod : ∀ t ≤ M,
      (((peelSeq H c ε t).1.card * (peelSeq H c ε t).2.card : ℕ) : ℝ) ≤
        ((n : ℝ) ^ 2) / (1 + ε) ^ t := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [peelSeq, Finset.card_univ, pow_zero, div_one, Nat.cast_mul, sq]
      exact le_rfl
    | succ k ih =>
      intro hk
      have hkM : k ≤ M := by omega
      have hstep := vsetsUpdate_prod_card_lt (H k) (c := c) hε (hnone k hkM).1 (hnone k hkM).2
      have hih := ih hkM
      have hpos : (0 : ℝ) < 1 + ε := by linarith
      calc (((peelSeq H c ε (k + 1)).1.card * (peelSeq H c ε (k + 1)).2.card : ℕ) : ℝ)
          ≤ (((peelSeq H c ε k).1.card * (peelSeq H c ε k).2.card : ℕ) : ℝ) / (1 + ε) :=
            hstep.le
        _ ≤ ((n : ℝ) ^ 2 / (1 + ε) ^ k) / (1 + ε) := div_le_div_of_nonneg_right hih hpos.le
        _ = (n : ℝ) ^ 2 / (1 + ε) ^ (k + 1) := by rw [div_div, ← pow_succ]
  have hMpos : 1 ≤ M := by simp only [M, maxPeelSteps]; omega
  have hstrict : (((peelSeq H c ε M).1.card * (peelSeq H c ε M).2.card : ℕ) : ℝ) <
      ((n : ℝ) ^ 2) / (1 + ε) ^ M := by
    have hk : M - 1 + 1 = M := by omega
    rw [← hk]
    have hstep := vsetsUpdate_prod_card_lt (H (M - 1)) (c := c) hε
      (hnone (M - 1) (by omega)).1 (hnone (M - 1) (by omega)).2
    have hih := hprod (M - 1) (by omega)
    have hpos : (0 : ℝ) < 1 + ε := by linarith
    calc (((peelSeq H c ε (M - 1 + 1)).1.card * (peelSeq H c ε (M - 1 + 1)).2.card : ℕ) : ℝ)
        < (((peelSeq H c ε (M - 1)).1.card * (peelSeq H c ε (M - 1)).2.card : ℕ) : ℝ) /
            (1 + ε) := hstep
      _ ≤ ((n : ℝ) ^ 2 / (1 + ε) ^ (M - 1)) / (1 + ε) := div_le_div_of_nonneg_right hih hpos.le
      _ = (n : ℝ) ^ 2 / (1 + ε) ^ (M - 1 + 1) := by rw [div_div, ← pow_succ]
  have hge1 : (1 : ℝ) ≤ (((peelSeq H c ε M).1.card * (peelSeq H c ε M).2.card : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (hnone M le_rfl).1.card_pos (hnone M le_rfl).2.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := (hnone 0 (Nat.zero_le _)).1.card_pos.trans_le (Finset.card_le_univ _)
    exact_mod_cast this
  have hlt_pow : (1 + ε) ^ M < (n : ℝ) ^ 2 := by
    have hpos : (0 : ℝ) < (1 + ε) ^ M := pow_pos (by linarith) M
    have h1 := (lt_div_iff₀ hpos).1 (hge1.trans_lt hstrict)
    linarith
  have hM_gt : 2 * Real.logb (1 + ε) (n : ℝ) < (M : ℝ) := by
    simp only [M, maxPeelSteps]
    push_cast
    exact Nat.lt_floor_add_one _
  have hpow_ge : (n : ℝ) ^ 2 ≤ (1 + ε) ^ M := by
    have h1 : (n : ℝ) ^ 2 = (1 + ε) ^ (2 * Real.logb (1 + ε) (n : ℝ)) := by
      rw [mul_comm, Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + ε),
        Real.rpow_logb (by linarith) h1ε.ne' hn_pos, Real.rpow_two]
    rw [h1, ← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_left_iff h1ε).2 hM_gt.le
  linarith

/-- Elementary inequality `ε / 2 ≤ log (1 + ε)` for `ε ∈ [0, 1]`. -/
theorem half_le_log_one_add {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε / 2 ≤ Real.log (1 + ε) := by
  have h1 : 0 < 1 + ε := by linarith
  have h2 := Real.one_sub_inv_le_log_of_pos h1
  have h3 : ε / 2 ≤ 1 - (1 + ε)⁻¹ := by
    have hsub : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by
      field_simp [h1.ne']
      ring
    rw [hsub]
    exact div_le_div_of_nonneg_left hε0 h1 (by linarith)
  exact h3.trans h2

/-- For `n ≥ 2` and `ε ∈ (0, 1]`, `maxPeelSteps n ε ≤ 3 log_{1+ε} n`. -/
theorem maxPeelSteps_le_three_logb {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (maxPeelSteps n ε : ℝ) ≤ 3 * Real.logb (1 + ε) (n : ℝ) := by
  have h1ε : (1 : ℝ) < 1 + ε := by linarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogb_ge1 : 1 ≤ Real.logb (1 + ε) (n : ℝ) := by
    rw [Real.logb, one_le_div (Real.log_pos h1ε)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hfloor : (Nat.floor (2 * Real.logb (1 + ε) (n : ℝ)) : ℝ) ≤
      2 * Real.logb (1 + ε) (n : ℝ) :=
    Nat.floor_le (by linarith)
  simp only [maxPeelSteps, Nat.cast_add, Nat.cast_one]
  linarith

/-- Explicit `O(log n / ε)` bound on `maxPeelSteps n ε` for `n ≥ 2` and `ε ∈ (0, 1]`. -/
theorem maxPeelSteps_le_six_log_div {n : ℕ} {ε : ℝ} (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (maxPeelSteps n ε : ℝ) ≤ 6 * Real.log (n : ℝ) / ε := by
  have h1 := maxPeelSteps_le_three_logb hn hε0 hε1
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlogε : ε / 2 ≤ Real.log (1 + ε) := half_le_log_one_add hε0.le hε1
  have hdiv : Real.logb (1 + ε) (n : ℝ) ≤ Real.log (n : ℝ) / (ε / 2) := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_left hlogn (by linarith) hlogε
  calc (maxPeelSteps n ε : ℝ)
      ≤ 3 * Real.logb (1 + ε) (n : ℝ) := h1
    _ ≤ 3 * (Real.log (n : ℝ) / (ε / 2)) := by linarith
    _ = 6 * Real.log (n : ℝ) / ε := by ring

end PeelingAlgorithm

section PeelingMasterApprox

variable {V : Type*}

/-- Algebraic AM-GM bound `(1 - α) + (1 - β) + √(α β) ≤ 2` for `α, β ≥ 0`, used to combine
peeled vertices with an exact densest subgraph on the surviving vertices without losing any extra
constant factor. -/
theorem one_sub_add_one_sub_add_sqrt_mul_le_two {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (1 - α) + (1 - β) + Real.sqrt (α * β) ≤ 2 := by
  have hsq : 0 ≤ (Real.sqrt α - Real.sqrt β) ^ 2 := sq_nonneg _
  have hmul : Real.sqrt (α * β) = Real.sqrt α * Real.sqrt β := Real.sqrt_mul hα β
  rw [hmul]
  have h1 : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα
  have h2 : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβ
  have h3 : 0 ≤ Real.sqrt α * Real.sqrt β := by positivity
  nlinarith

/-- Helper ratio bound `a / (√c · √(a · b)) ≤ √δ` when `a / b ≤ δ · c`. -/
private theorem div_sqrt_mul_sqrt_le {a b c δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hhi : a / b ≤ δ * c) : a / (Real.sqrt c * Real.sqrt (a * b)) ≤ Real.sqrt δ := by
  have hsqrtc_pos : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have h1 : a / (Real.sqrt c * Real.sqrt (a * b)) = Real.sqrt ((a / b) / c) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
    have hsqA : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
    have hsqA_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
    have hsqB_ne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
    field_simp [hsqrtc_pos.ne', hsqA_ne, hsqB_ne]
    linarith
  rw [h1]
  exact Real.sqrt_le_sqrt ((div_le_iff₀ hc).2 hhi)

/-- Helper ratio bound `√c · b / √(a · b) ≤ √δ` when `c / δ ≤ a / b`. -/
private theorem sqrt_mul_div_sqrt_le {a b c δ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hδ : 0 < δ) (hlo : c / δ ≤ a / b) :
    Real.sqrt c * b / Real.sqrt (a * b) ≤ Real.sqrt δ := by
  have hsqrtc_pos : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have h1 : Real.sqrt c * b / Real.sqrt (a * b) = Real.sqrt (c / (a / b)) := by
    rw [Real.sqrt_div hc.le, Real.sqrt_div ha.le, Real.sqrt_mul ha.le]
    have hsqB : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb.le
    have hsqA_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
    have hsqB_ne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
    field_simp [hsqrtc_pos.ne', hsqA_ne, hsqB_ne]
    linarith
  rw [h1]
  have hab_pos : 0 < a / b := div_pos ha hb
  refine Real.sqrt_le_sqrt ?_
  rw [div_le_iff₀ hab_pos]
  have := (div_le_iff₀ hδ).1 hlo
  linarith

/-- Helper combining the three peeled/surviving edge bounds into the final `2 γ √δ · ρ_best`
density bound. -/
private theorem peeling_combine_density {e s1 s2 s t1 t2 t c δ γ ρ : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hc : 0 < c) (hδ : 1 ≤ δ) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ)
    (hs2_nn : 0 ≤ s2) (ht2_nn : 0 ≤ t2) (hs2_le : s2 ≤ s) (ht2_le : t2 ≤ t)
    (hs_sum : s1 + s2 = s) (ht_sum : t1 + t2 = t)
    (hc_lo : c / δ ≤ s / t) (hc_hi : s / t ≤ δ * c)
    (he : e ≤ s1 * (γ * ρ / Real.sqrt c) + t1 * (Real.sqrt c * (γ * ρ)) +
      Real.sqrt (s2 * t2) * (γ * ρ)) :
    e / Real.sqrt (s * t) ≤ 2 * γ * Real.sqrt δ * ρ := by
  have hsqrtc_pos : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hdenom_pos : 0 < Real.sqrt (s * t) := Real.sqrt_pos.2 (mul_pos hs ht)
  set α : ℝ := s2 / s
  set β : ℝ := t2 / t
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have h1α : 0 ≤ 1 - α := sub_nonneg.2 ((div_le_one hs).2 hs2_le)
  have h1β : 0 ≤ 1 - β := sub_nonneg.2 ((div_le_one ht).2 ht2_le)
  have hs1 : s1 = (1 - α) * s := by
    have : α * s = s2 := div_mul_cancel₀ _ hs.ne'
    linarith
  have ht1 : t1 = (1 - β) * t := by
    have : β * t = t2 := div_mul_cancel₀ _ ht.ne'
    linarith
  have hr1 := div_sqrt_mul_sqrt_le hs ht hc hc_hi
  have hr2 := sqrt_mul_div_sqrt_le hs ht hc (by linarith) hc_lo
  have hr3 : Real.sqrt (s2 * t2) / Real.sqrt (s * t) = Real.sqrt (α * β) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    simp only [α, β]
    ring
  have hsqrtδ_ge1 : 1 ≤ Real.sqrt δ := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hδ
  have hγρ : 0 ≤ γ * ρ := mul_nonneg hγ hρ
  calc e / Real.sqrt (s * t)
      ≤ (s1 * (γ * ρ / Real.sqrt c) + t1 * (Real.sqrt c * (γ * ρ)) +
          Real.sqrt (s2 * t2) * (γ * ρ)) / Real.sqrt (s * t) :=
        div_le_div_of_nonneg_right he hdenom_pos.le
    _ = ((1 - α) * (s / (Real.sqrt c * Real.sqrt (s * t))) +
         (1 - β) * (Real.sqrt c * t / Real.sqrt (s * t)) +
         (Real.sqrt (s2 * t2) / Real.sqrt (s * t))) * (γ * ρ) := by
        rw [hs1, ht1]
        field_simp [hsqrtc_pos.ne', hdenom_pos.ne']
    _ ≤ ((1 - α) * Real.sqrt δ + (1 - β) * Real.sqrt δ +
         Real.sqrt (α * β) * Real.sqrt δ) * (γ * ρ) := by
        rw [hr3]
        refine mul_le_mul_of_nonneg_right ?_ hγρ
        have h3 : Real.sqrt (α * β) ≤ Real.sqrt (α * β) * Real.sqrt δ :=
          le_mul_of_one_le_right (Real.sqrt_nonneg _) hsqrtδ_ge1
        linarith [mul_le_mul_of_nonneg_left hr1 h1α, mul_le_mul_of_nonneg_left hr2 h1β, h3]
    _ = ((1 - α) + (1 - β) + Real.sqrt (α * β)) * Real.sqrt δ * (γ * ρ) := by ring
    _ ≤ 2 * Real.sqrt δ * (γ * ρ) := by
        have h2 := one_sub_add_one_sub_add_sqrt_mul_le_two hα0 hβ0
        have hnn : 0 ≤ Real.sqrt δ * (γ * ρ) := mul_nonneg (Real.sqrt_nonneg _) hγρ
        nlinarith
    _ = 2 * γ * Real.sqrt δ * ρ := by ring

/-- **Master Charikar Peeling Approximation Theorem**:
Given any monotone peeling trace `(S 0, T 0) = (V, V), ..., (S k, T k)` in which every removed
vertex satisfies the degree bound relative to `γ · ρ_best` and the surviving subgraph `(S k, T k)`
has density at most `γ · ρ_best`, every nonempty `(St, Tt)` with aspect ratio `|St|/|Tt|`
within a multiplicative factor `δ ≥ 1` of `c` satisfies `ρ(St, Tt) ≤ 2 γ √δ · ρ_best`. -/
theorem peeling_trace_approx [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {c δ γ ρ_best : ℝ} (hc : 0 < c) (hδ : 1 ≤ δ) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ_best)
    (k : ℕ) (S T : ℕ → Finset V)
    (hinitS : S 0 = Finset.univ) (hinitT : T 0 = Finset.univ)
    (hsubS : ∀ t < k, S (t + 1) ⊆ S t) (hsubT : ∀ t < k, T (t + 1) ⊆ T t)
    (hstep : ∀ t < k,
      (T (t + 1) = T t ∧ ∀ u, u ∈ S t → u ∉ S (t + 1) →
        Real.sqrt c * (outDegIn G u (T t) : ℝ) ≤ γ * ρ_best) ∨
      (S (t + 1) = S t ∧ ∀ v, v ∈ T t → v ∉ T (t + 1) →
        (1 / Real.sqrt c) * (inDegIn G (S t) v : ℝ) ≤ γ * ρ_best))
    (hend : maxDensityWithin G (S k) (T k) ≤ γ * ρ_best)
    {St Tt : Finset V} (hSt : St.Nonempty) (hTt : Tt.Nonempty)
    (hc_lo : c / δ ≤ (St.card : ℝ) / (Tt.card : ℝ))
    (hc_hi : (St.card : ℝ) / (Tt.card : ℝ) ≤ δ * c) :
    density G St Tt ≤ 2 * γ * Real.sqrt δ * ρ_best := by
  classical
  have hmonoS : ∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ k → S b ⊆ S a := by
    intro a b hab hbk
    induction b with
    | zero =>
      obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
      exact Finset.Subset.refl _
    | succ m ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact Finset.Subset.refl _
      · exact (hsubS m (by omega)).trans (ih (by omega) (by omega))
  have hmonoT : ∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ k → T b ⊆ T a := by
    intro a b hab hbk
    induction b with
    | zero =>
      obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
      exact Finset.Subset.refl _
    | succ m ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact Finset.Subset.refl _
      · exact (hsubT m (by omega)).trans (ih (by omega) (by omega))
  have hexS : ∀ u, u ∉ S k → ∃ t < k, u ∈ S t ∧ u ∉ S (t + 1) := by
    intro u hu
    have hP : ∃ m ≤ k, u ∉ S m := ⟨k, le_rfl, hu⟩
    let m := Nat.find hP
    have hm : m ≤ k ∧ u ∉ S m := Nat.find_spec hP
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0, hinitS] at hm
      exact hm.2 (Finset.mem_univ u)
    refine ⟨m - 1, by omega, ?_, ?_⟩
    · by_contra hnot
      exact Nat.find_min hP (show m - 1 < m by omega) ⟨by omega, hnot⟩
    · simpa only [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)] using hm.2
  have hexT : ∀ v, v ∉ T k → ∃ t < k, v ∈ T t ∧ v ∉ T (t + 1) := by
    intro v hv
    have hP : ∃ m ≤ k, v ∉ T m := ⟨k, le_rfl, hv⟩
    let m := Nat.find hP
    have hm : m ≤ k ∧ v ∉ T m := Nat.find_spec hP
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0, hinitT] at hm
      exact hm.2 (Finset.mem_univ v)
    refine ⟨m - 1, by omega, ?_, ?_⟩
    · by_contra hnot
      exact Nat.find_min hP (show m - 1 < m by omega) ⟨by omega, hnot⟩
    · simpa only [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)] using hm.2
  let τS (u : V) : ℕ := if h : u ∉ S k then (hexS u h).choose else k
  let τT (v : V) : ℕ := if h : v ∉ T k then (hexT v h).choose else k
  have hτS_spec : ∀ u, (h : u ∉ S k) → τS u < k ∧ u ∈ S (τS u) ∧ u ∉ S (τS u + 1) := by
    intro u h
    simp only [τS, dite_eq_left h]
    exact (hexS u h).choose_spec
  have hτT_spec : ∀ v, (h : v ∉ T k) → τT v < k ∧ v ∈ T (τT v) ∧ v ∉ T (τT v + 1) := by
    intro v h
    simp only [τT, dite_eq_left h]
    exact (hexT v h).choose_spec
  have hmemS_of_le : ∀ u t, t ≤ k → t ≤ τS u → u ∈ S t := by
    intro u t htk ht
    by_cases h : u ∉ S k
    · exact hmonoS ht (hτS_spec u h).1.le (hτS_spec u h).2.1
    · push Not at h
      exact hmonoS htk le_rfl h
  have hmemT_of_le : ∀ v t, t ≤ k → t ≤ τT v → v ∈ T t := by
    intro v t htk ht
    by_cases h : v ∉ T k
    · exact hmonoT ht (hτT_spec v h).1.le (hτT_spec v h).2.1
    · push Not at h
      exact hmonoT htk le_rfl h
  set St1 := St \ S k
  set St2 := St ∩ S k
  set Tt1 := Tt \ T k
  set Tt2 := Tt ∩ T k
  have hcover : edgesBetween G St Tt ⊆
      (St1.biUnion fun u ↦ edgesBetween G {u} (T (τS u))) ∪
      (Tt1.biUnion fun v ↦ edgesBetween G (S (τT v)) {v}) ∪
      edgesBetween G St2 Tt2 := by
    intro ⟨u, v⟩ he
    rw [mem_edgesBetween] at he
    rcases he with ⟨huSt, hvTt, hadj⟩
    by_cases huSk : u ∈ S k
    · by_cases hvTk : v ∈ T k
      · exact Finset.mem_union_right _
          (mem_edgesBetween.2 ⟨Finset.mem_inter.2 ⟨huSt, huSk⟩,
            Finset.mem_inter.2 ⟨hvTt, hvTk⟩, hadj⟩)
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [Finset.mem_biUnion]
        refine ⟨v, Finset.mem_sdiff.2 ⟨hvTt, hvTk⟩, mem_edgesBetween.2 ?_⟩
        exact ⟨hmonoS (hτT_spec v hvTk).1.le le_rfl huSk, Finset.mem_singleton_self v, hadj⟩
    · by_cases hcmp : τS u ≤ τT v
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        rw [Finset.mem_biUnion]
        refine ⟨u, Finset.mem_sdiff.2 ⟨huSt, huSk⟩, mem_edgesBetween.2 ?_⟩
        exact ⟨Finset.mem_singleton_self u,
          hmemT_of_le v (τS u) (hτS_spec u huSk).1.le hcmp, hadj⟩
      · have hvTk : v ∉ T k := by
          intro hvTk
          have h1 : τT v = k := by simp only [τT, dite_eq_right (not_not.2 hvTk)]
          have h2 : τS u < k := (hτS_spec u huSk).1
          omega
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [Finset.mem_biUnion]
        refine ⟨v, Finset.mem_sdiff.2 ⟨hvTt, hvTk⟩, mem_edgesBetween.2 ?_⟩
        exact ⟨hmemS_of_le u (τT v) (hτT_spec v hvTk).1.le (by omega),
          Finset.mem_singleton_self v, hadj⟩
  have hcard_le : ((edgesBetween G St Tt).card : ℝ) ≤
      (∑ u ∈ St1, (outDegIn G u (T (τS u)) : ℝ)) +
      (∑ v ∈ Tt1, (inDegIn G (S (τT v)) v : ℝ)) +
      ((edgesBetween G St2 Tt2).card : ℝ) := by
    have h0 := Finset.card_le_card hcover
    have hu1 := Finset.card_union_le
      ((St1.biUnion fun u ↦ edgesBetween G {u} (T (τS u))) ∪
        (Tt1.biUnion fun v ↦ edgesBetween G (S (τT v)) {v}))
      (edgesBetween G St2 Tt2)
    have hu2 := Finset.card_union_le
      (St1.biUnion fun u ↦ edgesBetween G {u} (T (τS u)))
      (Tt1.biUnion fun v ↦ edgesBetween G (S (τT v)) {v})
    have h2 : (St1.biUnion fun u ↦ edgesBetween G {u} (T (τS u))).card ≤
        ∑ u ∈ St1, outDegIn G u (T (τS u)) := Finset.card_biUnion_le
    have h3 : (Tt1.biUnion fun v ↦ edgesBetween G (S (τT v)) {v}).card ≤
        ∑ v ∈ Tt1, inDegIn G (S (τT v)) v := Finset.card_biUnion_le
    have h4 : (edgesBetween G St Tt).card ≤
        (∑ u ∈ St1, outDegIn G u (T (τS u))) +
        (∑ v ∈ Tt1, inDegIn G (S (τT v)) v) +
        (edgesBetween G St2 Tt2).card := by omega
    exact_mod_cast h4
  have hsqrtc_pos : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hsumS : ∑ u ∈ St1, (outDegIn G u (T (τS u)) : ℝ) ≤
      (St1.card : ℝ) * (γ * ρ_best / Real.sqrt c) := by
    calc ∑ u ∈ St1, (outDegIn G u (T (τS u)) : ℝ)
        ≤ ∑ _u ∈ St1, (γ * ρ_best / Real.sqrt c) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have huSk : u ∉ S k := (Finset.mem_sdiff.1 hu).2
          obtain ⟨hlt, hmem, hnot⟩ := hτS_spec u huSk
          rcases hstep (τS u) hlt with ⟨_, hSbound⟩ | ⟨hSeq, _⟩
          · rw [le_div_iff₀' hsqrtc_pos]
            exact hSbound u hmem hnot
          · exfalso
            rw [hSeq] at hnot
            exact hnot hmem
      _ = (St1.card : ℝ) * (γ * ρ_best / Real.sqrt c) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsumT : ∑ v ∈ Tt1, (inDegIn G (S (τT v)) v : ℝ) ≤
      (Tt1.card : ℝ) * (Real.sqrt c * (γ * ρ_best)) := by
    calc ∑ v ∈ Tt1, (inDegIn G (S (τT v)) v : ℝ)
        ≤ ∑ _v ∈ Tt1, (Real.sqrt c * (γ * ρ_best)) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hvTk : v ∉ T k := (Finset.mem_sdiff.1 hv).2
          obtain ⟨hlt, hmem, hnot⟩ := hτT_spec v hvTk
          rcases hstep (τT v) hlt with ⟨hTeq, _⟩ | ⟨_, hTbound⟩
          · exfalso
            rw [hTeq] at hnot
            exact hnot hmem
          · have hb := hTbound v hmem hnot
            rw [one_div, inv_mul_le_iff₀ hsqrtc_pos] at hb
            exact hb
      _ = (Tt1.card : ℝ) * (Real.sqrt c * (γ * ρ_best)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsurv : ((edgesBetween G St2 Tt2).card : ℝ) ≤
      Real.sqrt ((St2.card : ℝ) * (Tt2.card : ℝ)) * (γ * ρ_best) := by
    by_cases h2 : St2.Nonempty ∧ Tt2.Nonempty
    · have hSt2_sub : St2 ⊆ S k := Finset.inter_subset_right
      have hTt2_sub : Tt2 ⊆ T k := Finset.inter_subset_right
      have hden : density G St2 Tt2 ≤ γ * ρ_best :=
        (density_le_maxDensityWithin hSt2_sub hTt2_sub).trans hend
      unfold density at hden
      have hsqpos : 0 < Real.sqrt ((St2.card : ℝ) * (Tt2.card : ℝ)) :=
        Real.sqrt_pos.2 (mul_pos (Nat.cast_pos.2 h2.1.card_pos) (Nat.cast_pos.2 h2.2.card_pos))
      rwa [div_le_iff₀ hsqpos, mul_comm (γ * ρ_best)] at hden
    · rcases not_and_or.1 h2 with hS2 | hT2
      · rw [Finset.not_nonempty_iff_eq_empty.1 hS2, edgesBetween_empty_left, Finset.card_empty,
          Nat.cast_zero]
        positivity
      · rw [Finset.not_nonempty_iff_eq_empty.1 hT2, edgesBetween_empty_right, Finset.card_empty,
          Nat.cast_zero]
        positivity
  have hSt_pos : (0 : ℝ) < (St.card : ℝ) := Nat.cast_pos.2 hSt.card_pos
  have hTt_pos : (0 : ℝ) < (Tt.card : ℝ) := Nat.cast_pos.2 hTt.card_pos
  have hSt_sum : (St1.card : ℝ) + (St2.card : ℝ) = (St.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_inter St (S k)
  have hTt_sum : (Tt1.card : ℝ) + (Tt2.card : ℝ) = (Tt.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_inter Tt (T k)
  have hSt2_le : (St2.card : ℝ) ≤ (St.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hTt2_le : (Tt2.card : ℝ) ≤ (Tt.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have he_bound : ((edgesBetween G St Tt).card : ℝ) ≤
      (St1.card : ℝ) * (γ * ρ_best / Real.sqrt c) +
      (Tt1.card : ℝ) * (Real.sqrt c * (γ * ρ_best)) +
      Real.sqrt ((St2.card : ℝ) * (Tt2.card : ℝ)) * (γ * ρ_best) := by
    linarith [hcard_le, hsumS, hsumT, hsurv]
  exact peeling_combine_density hSt_pos hTt_pos hc hδ hγ hρ
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hSt2_le hTt2_le
    hSt_sum hTt_sum hc_lo hc_hi he_bound

/-- Best density observed over steps `0, ..., k` of a peeling trace. -/
noncomputable def bestTraceDensity (G : Digraph V) [DecidableRel G.Adj]
    (S T : ℕ → Finset V) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ k)⟩
    fun t ↦ density G (S t) (T t)

/-- For any `t ≤ k`, `density G (S t) (T t) ≤ bestTraceDensity G S T k`. -/
theorem density_le_bestTraceDensity (G : Digraph V) [DecidableRel G.Adj]
    (S T : ℕ → Finset V) {k t : ℕ} (ht : t ≤ k) :
    density G (S t) (T t) ≤ bestTraceDensity G S T k :=
  Finset.le_sup' (f := fun i ↦ density G (S i) (T i)) (Finset.mem_range.2 (Nat.lt_succ_of_le ht))

/-- `bestTraceDensity` is attained at some step `t ≤ k`. -/
theorem exists_step_eq_bestTraceDensity (G : Digraph V) [DecidableRel G.Adj]
    (S T : ℕ → Finset V) (k : ℕ) :
    ∃ t ≤ k, density G (S t) (T t) = bestTraceDensity G S T k := by
  obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_sup'
    ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ k)⟩ (fun i ↦ density G (S i) (T i))
  exact ⟨t, Nat.lt_succ_iff.1 (Finset.mem_range.1 ht), heq.symm⟩

/-- Deterministic base peeling algorithm (Section 3, `main.tex:315`): running `VSets-Update`
directly on `G` produces a `2(1 + ε)`-approximate directed densest subgraph among its iterates
whenever `c` equals the aspect ratio of a densest subgraph. -/
theorem base_peeling_approx [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hc_opt : ∃ St Tt : Finset V, IsDensestSubgraph G St Tt ∧
      (St.card : ℝ) / (Tt.card : ℝ) = c) :
    ∃ t ≤ maxPeelSteps (Fintype.card V) ε,
      IsApproxDensest G (2 * (1 + ε)) (peelSeq (fun _ ↦ G) c ε t).1
        (peelSeq (fun _ ↦ G) c ε t).2 := by
  classical
  obtain ⟨k, hk, hterm⟩ := peeling_passes_bound (fun _ ↦ G) (c := c) hε
  obtain ⟨St, Tt, hopt, hratio⟩ := hc_opt
  let S (t : ℕ) := (peelSeq (fun _ ↦ G) c ε t).1
  let T (t : ℕ) := (peelSeq (fun _ ↦ G) c ε t).2
  set ρ_best := bestTraceDensity G S T k
  have hρ_nonneg : 0 ≤ ρ_best :=
    (density_nonneg G (S 0) (T 0)).trans (density_le_bestTraceDensity G S T (Nat.zero_le k))
  have hbound : density G St Tt ≤ 2 * (1 + ε) * Real.sqrt 1 * ρ_best := by
    refine peeling_trace_approx G hc le_rfl (by linarith) hρ_nonneg k S T rfl rfl
      (fun t _ ↦ (vsetsUpdate_subset G c ε (S t) (T t)).1)
      (fun t _ ↦ (vsetsUpdate_subset G c ε (S t) (T t)).2)
      ?_ ?_ hopt.1 hopt.2.1 (by rw [div_one, hratio]) (by rw [one_mul, hratio])
    · intro t htk
      by_cases hge : ((S t).card : ℝ) ≥ c * ((T t).card : ℝ)
      · left
        have hupd : peelSeq (fun _ ↦ G) c ε (t + 1) = (S t \ peelSetS G ε (S t) (T t), T t) :=
          vsetsUpdate_of_ge G hge
        have hT1 : T (t + 1) = T t := by simp only [T, hupd]
        refine ⟨hT1, fun u huS huNot ↦ ?_⟩
        have hS' : S (t + 1) = S t \ peelSetS G ε (S t) (T t) := by simp only [S, hupd]
        rw [hS', Finset.mem_sdiff] at huNot
        have hSne : (S t).Nonempty := ⟨u, huS⟩
        have hpeel : u ∈ peelSetS G ε (S t) (T t) := by
          simpa only [huS, true_and, not_not] using huNot
        have hdeg := ((mem_peelSetS_iff hSne).1 hpeel).2
        by_cases hTne : (T t).Nonempty
        · have hSpos : (0 : ℝ) < ((S t).card : ℝ) := Nat.cast_pos.2 hSne.card_pos
          have hTpos : (0 : ℝ) < ((T t).card : ℝ) := Nat.cast_pos.2 hTne.card_pos
          have hsq : Real.sqrt (c * ((S t).card : ℝ) * ((T t).card : ℝ)) ≤ ((S t).card : ℝ) := by
            rw [Real.sqrt_le_left hSpos.le]
            nlinarith
          have hsq' : Real.sqrt c * Real.sqrt (((S t).card : ℝ) * ((T t).card : ℝ)) ≤
              ((S t).card : ℝ) := by
            rw [← Real.sqrt_mul hc.le]
            simpa only [mul_assoc] using hsq
          have hden_le : density G (S t) (T t) ≤ ρ_best :=
            density_le_bestTraceDensity G S T htk.le
          have hsqrt_pos : 0 < Real.sqrt (((S t).card : ℝ) * ((T t).card : ℝ)) :=
            Real.sqrt_pos.2 (mul_pos hSpos hTpos)
          calc Real.sqrt c * (outDegIn G u (T t) : ℝ)
              ≤ Real.sqrt c * ((1 + ε) * ((edgesBetween G (S t) (T t)).card : ℝ) /
                  ((S t).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hdeg (Real.sqrt_nonneg c)
            _ = (1 + ε) * ((edgesBetween G (S t) (T t)).card : ℝ) *
                  (Real.sqrt c / ((S t).card : ℝ)) := by ring
            _ ≤ (1 + ε) * ((edgesBetween G (S t) (T t)).card : ℝ) *
                  (1 / Real.sqrt (((S t).card : ℝ) * ((T t).card : ℝ))) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [div_le_div_iff₀ hSpos hsqrt_pos, one_mul]
                exact hsq'
            _ = (1 + ε) * density G (S t) (T t) := by unfold density; ring
            _ ≤ (1 + ε) * ρ_best := mul_le_mul_of_nonneg_left hden_le (by linarith)
        · rw [Finset.not_nonempty_iff_eq_empty.1 hTne]
          simp only [outDegIn, edgesBetween_empty_right, Finset.card_empty, Nat.cast_zero, mul_zero]
          positivity
      · right
        have hlt : ((S t).card : ℝ) < c * ((T t).card : ℝ) := lt_of_not_ge hge
        have hupd : peelSeq (fun _ ↦ G) c ε (t + 1) = (S t, T t \ peelSetT G ε (S t) (T t)) :=
          vsetsUpdate_of_lt G hlt
        have hS1 : S (t + 1) = S t := by simp only [S, hupd]
        refine ⟨hS1, fun v hvT hvNot ↦ ?_⟩
        have hT' : T (t + 1) = T t \ peelSetT G ε (S t) (T t) := by simp only [T, hupd]
        rw [hT', Finset.mem_sdiff] at hvNot
        have hTne : (T t).Nonempty := ⟨v, hvT⟩
        have hpeel : v ∈ peelSetT G ε (S t) (T t) := by
          simpa only [hvT, true_and, not_not] using hvNot
        have hdeg := ((mem_peelSetT_iff hTne).1 hpeel).2
        by_cases hSne : (S t).Nonempty
        · have hSpos : (0 : ℝ) < ((S t).card : ℝ) := Nat.cast_pos.2 hSne.card_pos
          have hTpos : (0 : ℝ) < ((T t).card : ℝ) := Nat.cast_pos.2 hTne.card_pos
          have hsq : Real.sqrt (((S t).card : ℝ) * ((T t).card : ℝ)) ≤
              Real.sqrt c * ((T t).card : ℝ) := by
            calc Real.sqrt (((S t).card : ℝ) * ((T t).card : ℝ))
                ≤ Real.sqrt (c * ((T t).card : ℝ) * ((T t).card : ℝ)) :=
                  Real.sqrt_le_sqrt (by nlinarith)
              _ = Real.sqrt c * ((T t).card : ℝ) := by
                  rw [mul_assoc, Real.sqrt_mul hc.le, Real.sqrt_mul_self hTpos.le]
          have hden_le : density G (S t) (T t) ≤ ρ_best :=
            density_le_bestTraceDensity G S T htk.le
          have hsqrt_pos : 0 < Real.sqrt (((S t).card : ℝ) * ((T t).card : ℝ)) :=
            Real.sqrt_pos.2 (mul_pos hSpos hTpos)
          calc (1 / Real.sqrt c) * (inDegIn G (S t) v : ℝ)
              ≤ (1 / Real.sqrt c) * ((1 + ε) * ((edgesBetween G (S t) (T t)).card : ℝ) /
                  ((T t).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hdeg (by positivity)
            _ = (1 + ε) * ((edgesBetween G (S t) (T t)).card : ℝ) *
                  (1 / (Real.sqrt c * ((T t).card : ℝ))) := by ring
            _ ≤ (1 + ε) * ((edgesBetween G (S t) (T t)).card : ℝ) *
                  (1 / Real.sqrt (((S t).card : ℝ) * ((T t).card : ℝ))) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact one_div_le_one_div_of_le hsqrt_pos hsq
            _ = (1 + ε) * density G (S t) (T t) := by unfold density; ring
            _ ≤ (1 + ε) * ρ_best := mul_le_mul_of_nonneg_left hden_le (by linarith)
        · rw [Finset.not_nonempty_iff_eq_empty.1 hSne]
          simp only [inDegIn, edgesBetween_empty_left, Finset.card_empty, Nat.cast_zero, mul_zero]
          positivity
    · unfold maxDensityWithin
      rw [Finset.sup'_le_iff]
      rintro ⟨A, B⟩ hAB
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hAB
      rcases hterm with hSk | hTk
      · have hA : A = ∅ := Finset.subset_empty.1 (hAB.1.trans_eq hSk)
        rw [hA, density_empty_left]
        positivity
      · have hB : B = ∅ := Finset.subset_empty.1 (hAB.2.trans_eq hTk)
        rw [hB, density_empty_right]
        positivity
  obtain ⟨t, htk, ht_eq⟩ := exists_step_eq_bestTraceDensity G S T k
  refine ⟨t, htk.trans hk, ?_⟩
  unfold IsApproxDensest
  rw [← hopt.density_eq_maxDensity]
  simpa only [Real.sqrt_one, mul_one, ρ_best, ← ht_eq, S, T] using hbound

end PeelingMasterApprox

end Papers.arxiv_2311_10924

end
