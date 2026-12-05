module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Robust Domination in
   Random Graphs", arXiv:2301.05386, https://arxiv.org/abs/2301.05386. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.EdgeProcess
public import TauCeti.Probability.Concentration.EfronStein

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Robust Domination Foundations: Monotonicity, Deterministic Bounds, and Variance

Foundational deterministic and probabilistic results for robust domination in binomial random
graphs `G \ H` under `G(V, p)`:

1. **Domination monotonicity and stochastic coupling**: antimonotonicity of `G.dominationNumber`,
   upper-set structure of `{G | ((G \ H).dominationNumber : ℝ) ≤ M}`, and monotone coupling in
   `p ∈ [0, 1]`.
2. **Deterministic domination bounds**: edge-count lower bound `|V| - |E(G)| ≤ γ(G)`,
   isolated-vertex lower bound, isolated-edge finset `isolatedEdgeFinset G` with lower and upper
   domination bounds, induced-subgraph restriction of `G \ H`, degree-truncation domination
   decomposition, and the Markov/handshaking degree tail bound.
3. **Vertex-exposure Efron–Stein variance bound**: upper-triangular vertex-exposure construction
   `vertexExposureGraph` and product-Bernoulli law `vertexExposureMeasure`, exact pushforward
   equality to `G(Fin n, p)`, one-vertex update stability `abs_dominationNumber_sdiff_update_le`,
   and the `O(n² p + n³ p²)` Efron–Stein variance bound for `γ(G \ H)` proved under standard Lean
   axioms.

## Main declarations

- `Papers.arxiv_2301_05386.dominationNumber_anti`
- `Papers.arxiv_2301_05386.isUpperSet_dominationNumber_sdiff_le`
- `Papers.arxiv_2301_05386.binomialRandom_real_dominationNumber_sdiff_le_mono`
- `Papers.arxiv_2301_05386.card_sub_card_edgeFinset_le_dominationNumber`
- `Papers.arxiv_2301_05386.card_filter_degree_eq_zero_le_dominationNumber`
- `Papers.arxiv_2301_05386.isolatedEdgeFinset`
- `Papers.arxiv_2301_05386.isolatedEdgeFinset_card_le_dominationNumber`
- `Papers.arxiv_2301_05386.dominationNumber_le_card_sub_isolatedEdgeFinset_card`
- `Papers.arxiv_2301_05386.sdiff_induce_eq`
- `Papers.arxiv_2301_05386.dominationNumber_le_dominationNumber_induce_add`
- `Papers.arxiv_2301_05386.card_filter_degree_gt_mul_le_two_mul_edgeFinset`
- `Papers.arxiv_2301_05386.vertexExposureGraph`
- `Papers.arxiv_2301_05386.vertexExposureMeasure`
- `Papers.arxiv_2301_05386.map_vertexExposureGraph_eq_binomialRandom`
- `Papers.arxiv_2301_05386.abs_dominationNumber_sdiff_update_le`
- `Papers.arxiv_2301_05386.variance_dominationNumber_sdiff_le`

## Source correspondence

Preliminaries and auxiliary estimates for Ghurumuruhan Ganesan, "Robust Domination in Random
Graphs" (`arXiv:2301.05386`):
- Monotonicity and coupling of domination events `{γ(G \ H) ≤ M}` under `G(V, p)`.
- Deterministic bounds on `γ(G)` via edges, isolated vertices, isolated edges, and induced
  subgraphs.
- Vertex-exposure martingale/Efron–Stein variance bound for `γ(G \ H)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_05386

open Filter MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory SimpleGraph

/-! ### 1. Domination monotonicity and coupling for `G \ H` -/

section MonotonicityCoupling

/-- The domination number is antitone with respect to the spanning-subgraph order: adding edges
never increases `G.dominationNumber`. -/
theorem dominationNumber_anti {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    G₂.dominationNumber ≤ G₁.dominationNumber := by
  obtain ⟨S, hS, hcard⟩ := G₁.exists_isDominatingSet_card_eq_dominationNumber
  rw [← hcard]
  exact G₂.dominationNumber_le_of_isDominatingSet (hS.of_le h)

/-- For fixed `H` and threshold `M`, the event `{G | ((G \ H).dominationNumber : ℝ) ≤ M}` is an
upper set in `SimpleGraph V`. -/
theorem isUpperSet_dominationNumber_sdiff_le {V : Type*} [Fintype V]
    (H : SimpleGraph V) (M : ℝ) :
    IsUpperSet {G : SimpleGraph V | ((G \ H).dominationNumber : ℝ) ≤ M} := by
  intro G₁ G₂ hle hG₁
  rw [Set.mem_ofPred_eq] at hG₁ ⊢
  have hsdiff : G₁ \ H ≤ G₂ \ H := sdiff_le_sdiff_right hle
  exact (Nat.cast_le.mpr (dominationNumber_anti hsdiff)).trans hG₁

/-- Monotone stochastic coupling for robust domination: for `p ≤ q` in `[0, 1]`, the probability
that `γ(G \ H) ≤ M` under `G(V, p)` is nondecreasing in `p`. -/
theorem binomialRandom_real_dominationNumber_sdiff_le_mono {V : Type*} [Fintype V]
    (H : SimpleGraph V) (M : ℝ) {p q : unitInterval} (hpq : p ≤ q) :
    (G(V, p)).real {G : SimpleGraph V | ((G \ H).dominationNumber : ℝ) ≤ M} ≤
      (G(V, q)).real {G : SimpleGraph V | ((G \ H).dominationNumber : ℝ) ≤ M} :=
  SimpleGraph.binomialRandom_real_mono_of_isUpperSet
    (isUpperSet_dominationNumber_sdiff_le H M) hpq

end MonotonicityCoupling

/-! ### 2. Deterministic graph domination bounds -/

section DeterministicBounds

/-- Every finite graph satisfies `|V| - |E(G)| ≤ γ(G)`, because each vertex outside a dominating
set contributes an edge to the dominating set. -/
theorem card_sub_card_edgeFinset_le_dominationNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    Fintype.card V - G.edgeFinset.card ≤ G.dominationNumber := by
  classical
  obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  let f : V → Sym2 V := fun u ↦
    if hu : u ∉ D then s(u, (hD u hu).choose) else s(u, u)
  have hmaps : ∀ u ∈ Finset.univ \ D, f u ∈ G.edgeFinset := by
    intro u hu
    have huD : u ∉ D := (Finset.mem_sdiff.mp hu).2
    dsimp only [f]
    rw [dite_eq_left huD, mem_edgeFinset, mem_edgeSet]
    exact (hD u huD).choose_spec.2
  have hinj : Set.InjOn f ↑(Finset.univ \ D) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have hu₁D : u₁ ∉ D := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hu₁)).2
    have hu₂D : u₂ ∉ D := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hu₂)).2
    dsimp only [f] at heq
    rw [dite_eq_left hu₁D, dite_eq_left hu₂D, Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rfl
    · exact absurd (hD u₂ hu₂D).choose_spec.1 hu₁D
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, hcard] at hle
  omega

/-- Every isolated vertex (`G.degree v = 0`) belongs to every dominating set of `G`, so the count
of degree-zero vertices is at most `G.dominationNumber`. -/
theorem card_filter_degree_eq_zero_le_dominationNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Finset.univ.filter fun v : V ↦ G.degree v = 0).card ≤ G.dominationNumber := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have hsub : Finset.univ.filter (fun v : V ↦ G.degree v = 0) ⊆ D := by
    intro v hv
    have hdeg : G.degree v = 0 := (Finset.mem_filter.mp hv).2
    by_contra hvD
    obtain ⟨w, _, hadj⟩ := hD v hvD
    have hpos : 0 < G.degree v := hadj.degree_pos_left
    omega
  exact (Finset.card_le_card hsub).trans_eq hcard

/-- The finset of **isolated edges** of `G`: edges `e ∈ G.edgeFinset` both of whose endpoints have
degree `1` in `G`. -/
def isolatedEdgeFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∀ w ∈ e.toFinset, G.degree w = 1

/-- Definitional unfolding of `isolatedEdgeFinset`. -/
theorem isolatedEdgeFinset_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    isolatedEdgeFinset G = G.edgeFinset.filter fun e ↦ ∀ w ∈ e.toFinset, G.degree w = 1 := rfl

/-- Membership characterization for `isolatedEdgeFinset G`. -/
@[simp]
theorem mem_isolatedEdgeFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : Sym2 V) :
    e ∈ isolatedEdgeFinset G ↔ e ∈ G.edgeSet ∧ ∀ w ∈ e, G.degree w = 1 := by
  simp only [isolatedEdgeFinset_def, Finset.mem_filter, mem_edgeFinset, Sym2.mem_toFinset]

/-- Endpoint-pair membership characterization for `isolatedEdgeFinset G`. -/
theorem mk_mem_isolatedEdgeFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    s(u, v) ∈ isolatedEdgeFinset G ↔ G.Adj u v ∧ G.degree u = 1 ∧ G.degree v = 1 := by
  simp [mem_isolatedEdgeFinset]

/-- Every isolated edge of `G` is an edge of `G`. -/
theorem isolatedEdgeFinset_subset_edgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    isolatedEdgeFinset G ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

private lemma out_fst_mem {V : Type*} (e : Sym2 V) : e.out.1 ∈ e := by
  have h : s(e.out.1, e.out.2) = e := Quot.out_eq e
  exact Eq.mp (congrArg (e.out.1 ∈ ·) h) (by simp)

private lemma out_snd_mem {V : Type*} (e : Sym2 V) : e.out.2 ∈ e := by
  have h : s(e.out.1, e.out.2) = e := Quot.out_eq e
  exact Eq.mp (congrArg (e.out.2 ∈ ·) h) (by simp)

private lemma eq_of_mem_isolatedEdgeFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e₁ e₂ : Sym2 V} {v : V}
    (h₁ : e₁ ∈ isolatedEdgeFinset G) (h₂ : e₂ ∈ isolatedEdgeFinset G)
    (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) : e₁ = e₂ := by
  rw [mem_isolatedEdgeFinset] at h₁ h₂
  have hdeg : G.degree v = 1 := h₁.2 v hv₁
  have hinc₁ : e₁ ∈ G.incidenceFinset v := by
    rw [G.incidenceFinset_eq_filter, Finset.mem_filter, mem_edgeFinset]
    exact ⟨h₁.1, hv₁⟩
  have hinc₂ : e₂ ∈ G.incidenceFinset v := by
    rw [G.incidenceFinset_eq_filter, Finset.mem_filter, mem_edgeFinset]
    exact ⟨h₂.1, hv₂⟩
  exact Finset.card_le_one.mp (by rw [G.card_incidenceFinset_eq_degree v, hdeg]) e₁ hinc₁ e₂ hinc₂

/-- Distinct isolated edges are vertex-disjoint and each requires at least one endpoint in any
dominating set, so `#(isolatedEdgeFinset G) ≤ G.dominationNumber`. -/
theorem isolatedEdgeFinset_card_le_dominationNumber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (isolatedEdgeFinset G).card ≤ G.dominationNumber := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have hsub : isolatedEdgeFinset G ⊆ D.biUnion fun v ↦ (isolatedEdgeFinset G).filter (v ∈ ·) := by
    intro e he
    have he_mem := (mem_isolatedEdgeFinset G e).mp he
    have hu_mem : e.out.1 ∈ e := out_fst_mem e
    rw [Finset.mem_biUnion]
    by_cases huD : e.out.1 ∈ D
    · exact ⟨e.out.1, huD, Finset.mem_filter.mpr ⟨he, hu_mem⟩⟩
    · obtain ⟨v, hvD, hadjv⟩ := hD e.out.1 huD
      have hinc₁ : e ∈ G.incidenceFinset e.out.1 := by
        rw [G.incidenceFinset_eq_filter, Finset.mem_filter, mem_edgeFinset]
        exact ⟨he_mem.1, hu_mem⟩
      have hinc₂ : s(e.out.1, v) ∈ G.incidenceFinset e.out.1 := by
        rw [G.incidenceFinset_eq_filter, Finset.mem_filter, mem_edgeFinset, mem_edgeSet]
        exact ⟨hadjv, by simp⟩
      have hdeg : G.degree e.out.1 = 1 := he_mem.2 e.out.1 hu_mem
      have heq : e = s(e.out.1, v) := Finset.card_le_one.mp
        (by rw [G.card_incidenceFinset_eq_degree e.out.1, hdeg]) e hinc₁ s(e.out.1, v) hinc₂
      have hv_mem : v ∈ e := by rw [heq]; simp
      exact ⟨v, hvD, Finset.mem_filter.mpr ⟨he, hv_mem⟩⟩
  have hle1 : ∀ v ∈ D, ((isolatedEdgeFinset G).filter (v ∈ ·)).card ≤ 1 := by
    intro v _
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
    obtain ⟨h₁, hv₁⟩ := Finset.mem_filter.mp he₁
    obtain ⟨h₂, hv₂⟩ := Finset.mem_filter.mp he₂
    exact eq_of_mem_isolatedEdgeFinset h₁ h₂ hv₁ hv₂
  calc (isolatedEdgeFinset G).card
      ≤ (D.biUnion fun v ↦ (isolatedEdgeFinset G).filter (v ∈ ·)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v ∈ D, ((isolatedEdgeFinset G).filter (v ∈ ·)).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ D, 1 := Finset.sum_le_sum hle1
    _ = G.dominationNumber := by simp [hcard]

/-- Dropping one endpoint from each isolated edge leaves a dominating set of `G`, yielding
`G.dominationNumber ≤ |V| - #(isolatedEdgeFinset G)`. -/
theorem dominationNumber_le_card_sub_isolatedEdgeFinset_card {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.dominationNumber ≤ Fintype.card V - (isolatedEdgeFinset G).card := by
  let R : Finset V := (isolatedEdgeFinset G).image fun e ↦ e.out.1
  have hRcard : R.card = (isolatedEdgeFinset G).card := by
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq ↦ ?_
    exact eq_of_mem_isolatedEdgeFinset he₁ he₂ (out_fst_mem e₁) (heq ▸ out_fst_mem e₂)
  let D : Finset V := Finset.univ \ R
  have hDdom : G.IsDominatingSet (D : Set V) := by
    intro u huD
    rw [Finset.mem_coe, Finset.mem_sdiff, not_and, not_not] at huD
    have huR : u ∈ R := huD (Finset.mem_univ u)
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp huR
    have hout : s(e.out.1, e.out.2) = e := Quot.out_eq e
    have he_mem := (mem_isolatedEdgeFinset G e).mp he
    have hadj : G.Adj e.out.1 e.out.2 := by rw [← mem_edgeSet, hout]; exact he_mem.1
    refine ⟨e.out.2, ?_, hadj⟩
    rw [Finset.mem_coe, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hwR ↦ ?_⟩
    obtain ⟨e', he', heq'⟩ := Finset.mem_image.mp hwR
    have he_eq : e = e' :=
      eq_of_mem_isolatedEdgeFinset he he' (out_snd_mem e) (heq' ▸ out_fst_mem e')
    have hself : e.out.1 = e.out.2 := by rw [← heq', he_eq]
    exact G.ne_of_adj hadj hself
  have hDcard : D.card = Fintype.card V - (isolatedEdgeFinset G).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, hRcard]
  exact (G.dominationNumber_le_of_isDominatingSet hDdom).trans_eq hDcard

/-- Graph difference commutes with vertex-subset restriction `SimpleGraph.induce`. -/
theorem sdiff_induce_eq {V : Type*} (G H : SimpleGraph V) (Q : Set V) :
    (G \ H).induce Q = G.induce Q \ H.induce Q := by
  ext u v; rfl

/-- Bounding `G.dominationNumber` by the domination number of `G.induce Q` plus `|V \ Q|`. -/
theorem dominationNumber_le_dominationNumber_induce_add {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (Q : Finset V) :
    G.dominationNumber ≤ (G.induce (Q : Set V)).dominationNumber + (Finset.univ \ Q).card := by
  obtain ⟨S, hS, hcard⟩ := (G.induce (Q : Set V)).exists_isDominatingSet_card_eq_dominationNumber
  let D : Finset V := S.map (Function.Embedding.subtype _) ∪ (Finset.univ \ Q)
  have hDdom : G.IsDominatingSet (D : Set V) := by
    intro u huD
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_sdiff, not_or] at huD
    have huQ : u ∈ Q := by
      by_contra hnot
      exact huD.2 ⟨Finset.mem_univ u, hnot⟩
    have huS : (⟨u, huQ⟩ : (Q : Set V)) ∉ S := fun hmem ↦ by
      apply huD.1
      rw [Finset.mem_map]
      exact ⟨⟨u, huQ⟩, hmem, rfl⟩
    obtain ⟨v, hvS, hadj⟩ := hS ⟨u, huQ⟩ huS
    refine ⟨v.1, ?_, hadj⟩
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_map]
    exact Or.inl ⟨v, hvS, rfl⟩
  calc G.dominationNumber
      ≤ D.card := G.dominationNumber_le_of_isDominatingSet hDdom
    _ ≤ (S.map (Function.Embedding.subtype _)).card + (Finset.univ \ Q).card :=
        Finset.card_union_le _ _
    _ = (G.induce (Q : Set V)).dominationNumber + (Finset.univ \ Q).card := by
        rw [Finset.card_map, hcard]

/-- Handshaking Markov bound: for `t > 0`, the number of vertices of degree `> t` in `H` is at
most `2 * |E(H)| / t`. -/
theorem card_filter_degree_gt_mul_le_two_mul_edgeFinset {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [Fintype H.edgeSet] {t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter fun v : V ↦ t < (H.degree v : ℝ)).card : ℝ) ≤
      2 * (H.edgeFinset.card : ℝ) / t := by
  let S : Finset V := Finset.univ.filter fun v : V ↦ t < (H.degree v : ℝ)
  have hmul : (S.card : ℝ) * t ≤ 2 * (H.edgeFinset.card : ℝ) := by
    have hsum1 : (S.card : ℝ) * t = ∑ _v ∈ S, t := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ _v ∈ S, t ≤ ∑ v ∈ S, (H.degree v : ℝ) :=
      Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2.le
    have hsum3 : ∑ v ∈ S, (H.degree v : ℝ) ≤ ∑ v : V, (H.degree v : ℝ) :=
      Finset.sum_le_univ_sum_of_nonneg fun v ↦ Nat.cast_nonneg _
    have hhs : ∑ v : V, H.degree v = 2 * H.edgeFinset.card := by
      convert H.sum_degrees_eq_twice_card_edges
    have hcast : ∑ v : V, (H.degree v : ℝ) = 2 * (H.edgeFinset.card : ℝ) := by
      exact_mod_cast hhs
    linarith
  exact (le_div_iff₀ ht).mpr hmul

end DeterministicBounds

/-! ### 3. Vertex-exposure Efron–Stein variance bound for `γ(G \ H)` on `G(Fin n, p)` -/

section VertexExposureVariance

/-- Upper-triangular vertex-exposure construction of a simple graph on `Fin n` from independent
lower-neighbor indicators `x j : {i : Fin n // i < j} → Bool`. -/
def vertexExposureGraph (n : ℕ)
    (x : (j : Fin n) → ({i : Fin n // i < j} → Bool)) : SimpleGraph (Fin n) where
  Adj u v :=
    if h : u < v then x v ⟨u, h⟩ = true
    else if h' : v < u then x u ⟨v, h'⟩ = true
    else False
  symm.symm u v h := by
    rcases lt_trichotomy u v with huv | rfl | hvu
    · rw [dite_eq_left huv] at h
      rw [dite_eq_right (not_lt_of_gt huv), dite_eq_left huv]
      exact h
    · simp at h
    · rw [dite_eq_right (not_lt_of_gt hvu), dite_eq_left hvu] at h
      rw [dite_eq_left hvu]
      exact h
  loopless := ⟨fun u h ↦ by simp at h⟩

/-- Adjacency characterization for `vertexExposureGraph`. -/
theorem vertexExposureGraph_adj (n : ℕ)
    (x : (j : Fin n) → ({i : Fin n // i < j} → Bool)) (u v : Fin n) :
    (vertexExposureGraph n x).Adj u v ↔
      if h : u < v then x v ⟨u, h⟩ = true
      else if h' : v < u then x u ⟨v, h'⟩ = true
      else False := Iff.rfl

/-- Adjacency characterization for `vertexExposureGraph n x` when `u < v`. -/
theorem vertexExposureGraph_adj_of_lt {n : ℕ}
    (x : (j : Fin n) → ({i : Fin n // i < j} → Bool)) {u v : Fin n} (h : u < v) :
    (vertexExposureGraph n x).Adj u v ↔ x v ⟨u, h⟩ = true := by
  change (if h' : u < v then x v ⟨u, h'⟩ = true else _) ↔ _
  rw [dite_eq_left h]

/-- Adjacency characterization for `vertexExposureGraph n x` when `v < u`. -/
theorem vertexExposureGraph_adj_of_gt {n : ℕ}
    (x : (j : Fin n) → ({i : Fin n // i < j} → Bool)) {u v : Fin n} (h : v < u) :
    (vertexExposureGraph n x).Adj u v ↔ x u ⟨v, h⟩ = true := by
  change (if h1 : u < v then x v ⟨u, h1⟩ = true
    else if h2 : v < u then x u ⟨v, h2⟩ = true else False) ↔ _
  rw [dite_eq_right (not_lt_of_gt h), dite_eq_left h]

/-- Product-Bernoulli probability measure for the vertex-exposure coordinates on `Fin n`. -/
noncomputable def vertexExposureMeasure (n : ℕ) (p : unitInterval) :
    Measure ((j : Fin n) → ({i : Fin n // i < j} → Bool)) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦ ProbabilityTheory.bernoulliMeasure true false p

/-- Definitional unfolding of `vertexExposureMeasure`. -/
theorem vertexExposureMeasure_def (n : ℕ) (p : unitInterval) :
    vertexExposureMeasure n p =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ ↦
        ProbabilityTheory.bernoulliMeasure true false p := rfl

/-- `vertexExposureMeasure n p` is a probability measure. -/
instance instIsProbabilityMeasureVertexExposureMeasure (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (vertexExposureMeasure n p) := by
  rw [vertexExposureMeasure_def]
  infer_instance

/-- `vertexExposureGraph n` is measurable from the product σ-algebra to `SimpleGraph (Fin n)`. -/
@[fun_prop]
theorem measurable_vertexExposureGraph (n : ℕ) : Measurable (vertexExposureGraph n) := by
  refine measurable_iff_adj.mpr fun u v ↦ ?_
  by_cases huv : u < v
  · have hfun : (fun x ↦ (vertexExposureGraph n x).Adj u v) =
        (fun b : Bool ↦ b = true) ∘ fun x ↦ x v ⟨u, huv⟩ :=
      funext fun x ↦ propext (vertexExposureGraph_adj_of_lt x huv)
    rw [hfun]
    exact Measurable.of_discrete.comp
      ((measurable_pi_apply (⟨u, huv⟩ : {i : Fin n // i < v})).comp (measurable_pi_apply v))
  · by_cases hvu : v < u
    · have hfun : (fun x ↦ (vertexExposureGraph n x).Adj u v) =
          (fun b : Bool ↦ b = true) ∘ fun x ↦ x u ⟨v, hvu⟩ :=
        funext fun x ↦ propext (vertexExposureGraph_adj_of_gt x hvu)
      rw [hfun]
      exact Measurable.of_discrete.comp
        ((measurable_pi_apply (⟨v, hvu⟩ : {i : Fin n // i < u})).comp (measurable_pi_apply u))
    · have hfun : (fun x ↦ (vertexExposureGraph n x).Adj u v) = fun _ ↦ False :=
        funext fun x ↦ propext <| by
          change (if h1 : u < v then x v ⟨u, h1⟩ = true
            else if h2 : v < u then x u ⟨v, h2⟩ = true else False) ↔ False
          rw [dite_eq_right huv, dite_eq_right hvu]
      rw [hfun]
      exact measurable_const

private lemma vertexExposureGraph_injective (n : ℕ) :
    Function.Injective (vertexExposureGraph n) := by
  intro x y h
  funext j i
  have hiff : x j i = true ↔ y j i = true := by
    rw [← vertexExposureGraph_adj_of_lt x i.2, ← vertexExposureGraph_adj_of_lt y i.2, h]
  cases hx : x j i <;> cases hy : y j i <;> simp_all

private noncomputable def lowerPairEquivSym2 (n : ℕ) :
    (Σ j : Fin n, {i : Fin n // i < j}) ≃ {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
  let toFun : (Σ j : Fin n, {i : Fin n // i < j}) → {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
    fun q ↦ ⟨s(q.2.1, q.1), by simpa using q.2.2.ne⟩
  have hinj : Function.Injective toFun := by
    rintro ⟨j₁, ⟨i₁, h₁⟩⟩ ⟨j₂, ⟨i₂, h₂⟩⟩ heq
    have hsym := Sym2.eq_iff.mp (congrArg Subtype.val heq)
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (lt_trans h₁ h₂) (lt_irrefl i₁)
  have hsurj : Function.Surjective toFun := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ a b =>
    have hne : a ≠ b := by simpa using he
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact ⟨⟨b, ⟨a, hab⟩⟩, rfl⟩
    · exact absurd rfl hne
    · exact ⟨⟨a, ⟨b, hba⟩⟩, Subtype.ext (Sym2.eq_swap)⟩
  Equiv.ofBijective toFun ⟨hinj, hsurj⟩

private lemma lowerPairEquivSym2_apply_val (n : ℕ) (q : Σ j : Fin n, {i : Fin n // i < j}) :
    (lowerPairEquivSym2 n q).1 = s(q.2.1, q.1) := rfl

/-- Pushing `vertexExposureMeasure n p` forward along `vertexExposureGraph n` yields the
binomial random graph distribution `G(Fin n, p)`. -/
theorem map_vertexExposureGraph_eq_binomialRandom (n : ℕ) (p : unitInterval) :
    (vertexExposureMeasure n p).map (vertexExposureGraph n) = G(Fin n, p) := by
  classical
  have hsing : ∀ G : SimpleGraph (Fin n),
      ((vertexExposureMeasure n p).map (vertexExposureGraph n)) {G} = G(Fin n, p) {G} := by
    intro G
    let xG : (j : Fin n) → ({i : Fin n // i < j} → Bool) := fun j i ↦ decide (G.Adj i.1 j)
    have hxG : vertexExposureGraph n xG = G := by
      ext u v
      rcases lt_trichotomy u v with huv | rfl | hvu
      · rw [vertexExposureGraph_adj_of_lt xG huv]; simp [xG]
      · simp
      · rw [vertexExposureGraph_adj_of_gt xG hvu]; simp [xG, G.adj_comm]
    have hpre : vertexExposureGraph n ⁻¹' {G} =
        Set.univ.pi fun j ↦ Set.univ.pi fun i ↦ {xG j i} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi]
      refine ⟨fun hx j i ↦ ?_, fun hx ↦ ?_⟩
      · have hxy := vertexExposureGraph_injective n (hx.trans hxG.symm)
        exact congrFun (congrFun hxy j) i
      · have hxy : x = xG := funext fun j ↦ funext (hx j)
        rw [hxy, hxG]
    rw [Measure.map_apply (measurable_vertexExposureGraph n) (measurableSet_singleton G),
      hpre, vertexExposureMeasure_def, Measure.pi_pi]
    have hpi :
        (∏ j : Fin n,
          (Measure.pi fun _ : {i : Fin n // i < j} ↦
            ProbabilityTheory.bernoulliMeasure true false p)
              (Set.univ.pi fun i ↦ {xG j i})) =
          ∏ j : Fin n, ∏ i : {i : Fin n // i < j},
            ProbabilityTheory.bernoulliMeasure true false p {xG j i} :=
      Finset.prod_congr rfl fun j _ ↦ Measure.pi_pi _ _
    rw [hpi, ← Fintype.prod_sigma']
    have hprod_equiv :
        (∏ q : Σ j : Fin n, {i : Fin n // i < j},
            ProbabilityTheory.bernoulliMeasure true false p {xG q.1 q.2}) =
          ∏ e : {e : Sym2 (Fin n) // ¬ e.IsDiag},
            ProbabilityTheory.bernoulliMeasure true false p {decide (e.1 ∈ G.edgeSet)} := by
      refine Fintype.prod_equiv (lowerPairEquivSym2 n) _ _ fun q ↦ ?_
      rw [lowerPairEquivSym2_apply_val]
      simp [xG, mem_edgeSet]
    rw [hprod_equiv, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun e : {e : Sym2 (Fin n) // ¬ e.IsDiag} ↦ e.1 ∈ G.edgeSet)]
    have h1 :
        (∏ e ∈ Finset.univ.filter (fun e : {e : Sym2 (Fin n) // ¬ e.IsDiag} ↦ e.1 ∈ G.edgeSet),
            ProbabilityTheory.bernoulliMeasure true false p {decide (e.1 ∈ G.edgeSet)}) =
          (unitInterval.toNNReal p : ℝ≥0∞) ^ G.edgeSet.ncard := by
      have hconst :
          (∏ e ∈ Finset.univ.filter (fun e : {e : Sym2 (Fin n) // ¬ e.IsDiag} ↦ e.1 ∈ G.edgeSet),
              ProbabilityTheory.bernoulliMeasure true false p {decide (e.1 ∈ G.edgeSet)}) =
            ∏ _ ∈ Finset.univ.filter (fun e : {e : Sym2 (Fin n) // ¬ e.IsDiag} ↦ e.1 ∈ G.edgeSet),
              (unitInterval.toNNReal p : ℝ≥0∞) := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        rw [decide_eq_true (Finset.mem_filter.mp he).2]
        exact ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem p
          (measurableSet_singleton true) rfl (by simp)
      have hcard1 :
          #(Finset.univ.filter (fun e : {e : Sym2 (Fin n) // ¬ e.IsDiag} ↦ e.1 ∈ G.edgeSet)) =
            G.edgeSet.ncard := by
        let φ : {e : {e : Sym2 (Fin n) // ¬ e.IsDiag} // e.1 ∈ G.edgeSet} ≃ G.edgeSet :=
          { toFun := fun ⟨e, he⟩ ↦ ⟨e.1, he⟩
            invFun := fun ⟨e, he⟩ ↦ ⟨⟨e, G.not_isDiag_of_mem_edgeSet he⟩, he⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← Fintype.card_of_subtype _ (fun e ↦ Finset.mem_filter.trans (and_iff_right
          (Finset.mem_univ e))), ← Nat.card_eq_fintype_card, Nat.card_congr φ,
          Nat.card_coe_set_eq]
      rw [hconst, Finset.prod_const, hcard1]
    have h2 :
        (∏ e ∈ Finset.univ.filter (fun e : {e : Sym2 (Fin n) // ¬ e.IsDiag} ↦ e.1 ∉ G.edgeSet),
            ProbabilityTheory.bernoulliMeasure true false p {decide (e.1 ∈ G.edgeSet)}) =
          (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^
            ((Nat.card (Fin n)).choose 2 - G.edgeSet.ncard) := by
      have hconst :
          (∏ e ∈ Finset.univ.filter (fun e : {e : Sym2 (Fin n) // ¬ e.IsDiag} ↦ e.1 ∉ G.edgeSet),
              ProbabilityTheory.bernoulliMeasure true false p {decide (e.1 ∈ G.edgeSet)}) =
            ∏ _ ∈ Finset.univ.filter (fun e : {e : Sym2 (Fin n) // ¬ e.IsDiag} ↦ e.1 ∉ G.edgeSet),
              (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        rw [decide_eq_false (Finset.mem_filter.mp he).2]
        exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem p
          (measurableSet_singleton false) (by simp) rfl
      have hcard1 :
          #(Finset.univ.filter (fun e : {e : Sym2 (Fin n) // ¬ e.IsDiag} ↦ e.1 ∈ G.edgeSet)) =
            G.edgeSet.ncard := by
        let φ : {e : {e : Sym2 (Fin n) // ¬ e.IsDiag} // e.1 ∈ G.edgeSet} ≃ G.edgeSet :=
          { toFun := fun ⟨e, he⟩ ↦ ⟨e.1, he⟩
            invFun := fun ⟨e, he⟩ ↦ ⟨⟨e, G.not_isDiag_of_mem_edgeSet he⟩, he⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [← Fintype.card_of_subtype _ (fun e ↦ Finset.mem_filter.trans (and_iff_right
          (Finset.mem_univ e))), ← Nat.card_eq_fintype_card, Nat.card_congr φ,
          Nat.card_coe_set_eq]
      have hcard2 :
          #(Finset.univ.filter (fun e : {e : Sym2 (Fin n) // ¬ e.IsDiag} ↦ e.1 ∉ G.edgeSet)) =
            (Nat.card (Fin n)).choose 2 - G.edgeSet.ncard := by
        have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun e : {e : Sym2 (Fin n) // ¬ e.IsDiag} ↦ e.1 ∈ G.edgeSet)
        rw [Finset.card_univ, Sym2.card_subtype_not_diag, hcard1] at htot
        rw [Nat.card_eq_fintype_card]
        omega
      rw [hconst, Finset.prod_const, hcard2]
    rw [h1, h2, binomialRandom_singleton]
  ext s _
  have hfin : s.Finite := Set.toFinite s
  conv_lhs => rw [← Set.Finite.coe_toFinset hfin, ← sum_measure_singleton]
  conv_rhs => rw [← Set.Finite.coe_toFinset hfin, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun G _ ↦ hsing G

/-- Number of lower-indexed neighbors `i < j` incident to vertex `j` in a vertex-exposure vector
`y : {i : Fin n // i < j} → Bool`. -/
def lowerDeg {n : ℕ} {j : Fin n} (y : {i : Fin n // i < j} → Bool) : ℕ :=
  (Finset.univ.filter fun i : {i : Fin n // i < j} ↦ y i = true).card

/-- Definitional unfolding of `lowerDeg`. -/
theorem lowerDeg_def {n : ℕ} {j : Fin n} (y : {i : Fin n // i < j} → Bool) :
    lowerDeg y = (Finset.univ.filter fun i : {i : Fin n // i < j} ↦ y i = true).card := rfl

private lemma vertexExposureGraph_adj_update_of_ne {n : ℕ}
    (x : (j : Fin n) → ({i : Fin n // i < j} → Bool)) (j : Fin n)
    (y y' : {i : Fin n // i < j} → Bool) {u v : Fin n} (hu : u ≠ j) (hv : v ≠ j) :
    (vertexExposureGraph n (Function.update x j y)).Adj u v ↔
      (vertexExposureGraph n (Function.update x j y')).Adj u v := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · rw [vertexExposureGraph_adj_of_lt _ huv, vertexExposureGraph_adj_of_lt _ huv,
      Function.update_of_ne hv, Function.update_of_ne hv]
  · simp
  · rw [vertexExposureGraph_adj_of_gt _ hvu, vertexExposureGraph_adj_of_gt _ hvu,
      Function.update_of_ne hu, Function.update_of_ne hu]

private lemma vertexExposureGraph_adj_update_of_gt {n : ℕ}
    (x : (j : Fin n) → ({i : Fin n // i < j} → Bool)) (j : Fin n)
    (y y' : {i : Fin n // i < j} → Bool) {w : Fin n} (hw : j < w) :
    (vertexExposureGraph n (Function.update x j y)).Adj w j ↔
      (vertexExposureGraph n (Function.update x j y')).Adj w j := by
  rw [vertexExposureGraph_adj_of_gt _ hw, vertexExposureGraph_adj_of_gt _ hw,
    Function.update_of_ne hw.ne', Function.update_of_ne hw.ne']

private lemma dominationNumber_sdiff_update_le {n : ℕ} (H : SimpleGraph (Fin n))
    (x : (j : Fin n) → ({i : Fin n // i < j} → Bool)) (j : Fin n)
    (y y' : {i : Fin n // i < j} → Bool) :
    (vertexExposureGraph n (Function.update x j y') \ H).dominationNumber ≤
      (vertexExposureGraph n (Function.update x j y) \ H).dominationNumber +
        (lowerDeg y + lowerDeg y') := by
  by_cases hy : y = y'
  · subst hy; exact Nat.le_add_right _ _
  have h1 : 1 ≤ lowerDeg y + lowerDeg y' := by
    have hex : ∃ i : {i : Fin n // i < j}, y i ≠ y' i := by
      by_contra hnot
      push Not at hnot
      exact hy (funext hnot)
    obtain ⟨i, hi⟩ := hex
    cases hyi : y i <;> cases hy'i : y' i
    · exact absurd (hyi.trans hy'i.symm) hi
    · have hpos : 0 < lowerDeg y' := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, hy'i⟩⟩
      omega
    · have hpos : 0 < lowerDeg y := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, hyi⟩⟩
      omega
    · exact absurd (hyi.trans hy'i.symm) hi
  let Gy := vertexExposureGraph n (Function.update x j y)
  let Gy' := vertexExposureGraph n (Function.update x j y')
  obtain ⟨D, hD, hcard⟩ := (Gy \ H).exists_isDominatingSet_card_eq_dominationNumber
  by_cases hjD : j ∈ D
  · let Sy : Finset (Fin n) :=
      (Finset.univ.filter fun i : {i : Fin n // i < j} ↦ y i = true).image Subtype.val
    let D' : Finset (Fin n) := D ∪ Sy
    have hD'dom : (Gy' \ H).IsDominatingSet (D' : Set (Fin n)) := by
      intro w hwD'
      rw [Finset.mem_coe, Finset.mem_union, not_or] at hwD'
      have hwD : w ∉ D := hwD'.1
      have hwSy : w ∉ Sy := hwD'.2
      have hwj : w ≠ j := fun h ↦ hwD (h ▸ hjD)
      obtain ⟨v, hvD, hadj⟩ := hD w hwD
      rw [sdiff_adj] at hadj
      refine ⟨v, Finset.mem_coe.mpr (Finset.mem_union_left Sy hvD), ?_⟩
      rw [sdiff_adj]
      refine ⟨?_, hadj.2⟩
      by_cases hvj : v = j
      · have hadjw : Gy.Adj w j := hvj ▸ hadj.1
        have hgt : j < w := by
          rcases lt_trichotomy w j with hwlt | hweq | hwgt
          · exfalso
            have hadj_lt : (Function.update x j y) j ⟨w, hwlt⟩ = true :=
              (vertexExposureGraph_adj_of_lt _ hwlt).mp hadjw
            rw [Function.update_self] at hadj_lt
            apply hwSy
            rw [Finset.mem_image]
            exact ⟨⟨w, hwlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_lt⟩, rfl⟩
          · exact absurd hweq hwj
          · exact hwgt
        exact hvj ▸ (vertexExposureGraph_adj_update_of_gt x j y y' hgt).mp hadjw
      · exact (vertexExposureGraph_adj_update_of_ne x j y y' hwj hvj).mp hadj.1
    have hSy_card : Sy.card ≤ lowerDeg y := by
      rw [lowerDeg_def]
      exact Finset.card_image_le
    calc (Gy' \ H).dominationNumber
        ≤ D'.card := (Gy' \ H).dominationNumber_le_of_isDominatingSet hD'dom
      _ ≤ D.card + Sy.card := Finset.card_union_le D Sy
      _ ≤ (Gy \ H).dominationNumber + (lowerDeg y + lowerDeg y') := by
          rw [hcard]; omega
  · let D' : Finset (Fin n) := insert j D
    have hD'dom : (Gy' \ H).IsDominatingSet (D' : Set (Fin n)) := by
      intro w hwD'
      rw [Finset.mem_coe, Finset.mem_insert, not_or] at hwD'
      have hwj : w ≠ j := hwD'.1
      have hwD : w ∉ D := hwD'.2
      obtain ⟨v, hvD, hadj⟩ := hD w hwD
      have hvj : v ≠ j := fun h ↦ hjD (h ▸ hvD)
      rw [sdiff_adj] at hadj
      refine ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hvD), ?_⟩
      rw [sdiff_adj]
      exact ⟨(vertexExposureGraph_adj_update_of_ne x j y y' hwj hvj).mp hadj.1, hadj.2⟩
    calc (Gy' \ H).dominationNumber
        ≤ D'.card := (Gy' \ H).dominationNumber_le_of_isDominatingSet hD'dom
      _ ≤ D.card + 1 := Finset.card_insert_le j D
      _ ≤ (Gy \ H).dominationNumber + (lowerDeg y + lowerDeg y') := by
          rw [hcard]; omega

/-- **Vertex-update stability bound**: changing the lower-neighbor vector at vertex `j` from `y` to
`y'` changes `γ(G \ H)` by at most `lowerDeg y + lowerDeg y'`. -/
theorem abs_dominationNumber_sdiff_update_le {n : ℕ} (H : SimpleGraph (Fin n))
    (x : (j : Fin n) → ({i : Fin n // i < j} → Bool)) (j : Fin n)
    (y y' : {i : Fin n // i < j} → Bool) :
    |((vertexExposureGraph n (Function.update x j y) \ H).dominationNumber : ℝ) -
        ((vertexExposureGraph n (Function.update x j y') \ H).dominationNumber : ℝ)| ≤
      (lowerDeg y : ℝ) + (lowerDeg y' : ℝ) := by
  have hle1 : ((vertexExposureGraph n (Function.update x j y) \ H).dominationNumber : ℝ) -
      ((vertexExposureGraph n (Function.update x j y') \ H).dominationNumber : ℝ) ≤
      (lowerDeg y : ℝ) + (lowerDeg y' : ℝ) := by
    have hnat : (vertexExposureGraph n (Function.update x j y) \ H).dominationNumber ≤
        (vertexExposureGraph n (Function.update x j y') \ H).dominationNumber +
          (lowerDeg y' + lowerDeg y) :=
      dominationNumber_sdiff_update_le H x j y' y
    have hcast : ((vertexExposureGraph n (Function.update x j y) \ H).dominationNumber : ℝ) ≤
        ((vertexExposureGraph n (Function.update x j y') \ H).dominationNumber : ℝ) +
          ((lowerDeg y' : ℝ) + (lowerDeg y : ℝ)) := by
      exact_mod_cast hnat
    linarith
  have hle2 : ((vertexExposureGraph n (Function.update x j y') \ H).dominationNumber : ℝ) -
      ((vertexExposureGraph n (Function.update x j y) \ H).dominationNumber : ℝ) ≤
      (lowerDeg y : ℝ) + (lowerDeg y' : ℝ) := by
    have hnat := dominationNumber_sdiff_update_le H x j y y'
    have hcast : ((vertexExposureGraph n (Function.update x j y') \ H).dominationNumber : ℝ) ≤
        ((vertexExposureGraph n (Function.update x j y) \ H).dominationNumber : ℝ) +
          ((lowerDeg y : ℝ) + (lowerDeg y' : ℝ)) := by
      exact_mod_cast hnat
    linarith
  exact abs_sub_le_iff.mpr ⟨hle1, hle2⟩

private lemma memLp_lowerDeg (n : ℕ) (p : unitInterval) (j : Fin n) :
    MemLp (fun y : {i : Fin n // i < j} → Bool ↦ (lowerDeg y : ℝ)) 2
      (Measure.pi fun _ ↦ ProbabilityTheory.bernoulliMeasure true false p) := by
  let ι := {i : Fin n // i < j}
  let X : Bool → ℝ := fun b ↦ if b = true then 1 else 0
  have hX_meas : Measurable X := Measurable.of_discrete
  have hlower_fun : (fun y : ι → Bool ↦ (lowerDeg y : ℝ)) =
      fun y : ι → Bool ↦ ∑ i : ι, X (y i) := by
    ext y
    simp only [lowerDeg_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases y i <;> simp [X]
  have hlower_meas : Measurable (fun y : ι → Bool ↦ (lowerDeg y : ℝ)) := by
    rw [hlower_fun]
    exact Finset.measurable_sum (Finset.univ : Finset ι) fun i _ ↦
      hX_meas.comp (measurable_pi_apply i : Measurable fun y : ι → Bool ↦ y i)
  have hlower_bound : ∀ y : ι → Bool, ‖(lowerDeg y : ℝ)‖ ≤ (n : ℝ) := fun y ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hnat : lowerDeg y ≤ n :=
      ((Finset.card_filter_le _ _).trans_eq (Finset.card_univ)).trans
        ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
    exact_mod_cast hnat
  exact MemLp.of_bound hlower_meas.aestronglyMeasurable (n : ℝ) (.of_forall hlower_bound)

private lemma integral_lowerDeg_sq_le (n : ℕ) (p : unitInterval) (j : Fin n) :
    ∫ y : {i : Fin n // i < j} → Bool, (lowerDeg y : ℝ) ^ 2
        ∂(Measure.pi fun _ ↦ ProbabilityTheory.bernoulliMeasure true false p) ≤
      (n : ℝ) * (p : ℝ) + ((n : ℝ) * (p : ℝ)) ^ 2 := by
  let ι := {i : Fin n // i < j}
  let μj : Measure (ι → Bool) :=
    Measure.pi fun _ : ι ↦ ProbabilityTheory.bernoulliMeasure true false p
  let X : Bool → ℝ := fun b ↦ if b = true then 1 else 0
  have hX_meas : Measurable X := Measurable.of_discrete
  have hX_memLp : MemLp X 2 (ProbabilityTheory.bernoulliMeasure true false p) :=
    MemLp.of_bound hX_meas.aestronglyMeasurable 1
      (.of_forall fun b ↦ by cases b <;> norm_num [X])
  have hlower_fun : (fun y : ι → Bool ↦ (lowerDeg y : ℝ)) =
      fun y : ι → Bool ↦ ∑ i : ι, X (y i) := by
    ext y
    simp only [lowerDeg_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases y i <;> simp [X]
  have hlower_sum : (fun y : ι → Bool ↦ (lowerDeg y : ℝ)) =
      ∑ i : ι, fun y : ι → Bool ↦ X (y i) := by
    ext y
    rw [Finset.sum_apply]
    exact congrFun hlower_fun y
  have hcard_le : (Fintype.card ι : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Fintype.card_subtype_le fun i : Fin n ↦ i < j).trans_eq (Fintype.card_fin n)
  have hlower_memLp : MemLp (fun y : ι → Bool ↦ (lowerDeg y : ℝ)) 2 μj :=
    memLp_lowerDeg n p j
  have hmean_X : ∫ b : Bool, X b ∂ProbabilityTheory.bernoulliMeasure true false p = (p : ℝ) := by
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    simp [X]
  have hsq_X : ∫ b : Bool, (X b) ^ 2 ∂ProbabilityTheory.bernoulliMeasure true false p =
      (p : ℝ) := by
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    simp [X]
  have hvar_X : ProbabilityTheory.variance X
      (ProbabilityTheory.bernoulliMeasure true false p) ≤ (p : ℝ) := by
    refine (ProbabilityTheory.variance_le_expectation_sq
      hX_meas.aestronglyMeasurable).trans_eq ?_
    simpa [Pi.pow_apply] using hsq_X
  have hvar_lower : ProbabilityTheory.variance (fun y : ι → Bool ↦ (lowerDeg y : ℝ)) μj ≤
      (n : ℝ) * (p : ℝ) := by
    rw [hlower_sum, ProbabilityTheory.variance_sum_pi (fun _ ↦ hX_memLp)]
    calc ∑ _i : ι, ProbabilityTheory.variance X (ProbabilityTheory.bernoulliMeasure true false p)
        ≤ ∑ _i : ι, (p : ℝ) := Finset.sum_le_sum fun _ _ ↦ hvar_X
      _ = (Fintype.card ι : ℝ) * (p : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hcard_le p.2.1
  have hmean_lower : ∫ y : ι → Bool, (lowerDeg y : ℝ) ∂μj ≤ (n : ℝ) * (p : ℝ) := by
    rw [hlower_fun, integral_finsetSum (Finset.univ : Finset ι)
      (f := fun (i : ι) (y : ι → Bool) ↦ X (y i)) fun i _ ↦
        (hX_memLp.comp_measurePreserving (measurePreserving_eval _ i)).integrable one_le_two]
    have hterm : ∀ i : ι, ∫ y : ι → Bool, X (y i) ∂μj = (p : ℝ) := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : ι ↦
        ProbabilityTheory.bernoulliMeasure true false p) i
      have h1 : ∫ b : Bool, X b ∂((Measure.pi fun _ : ι ↦
          ProbabilityTheory.bernoulliMeasure true false p).map (Function.eval i)) =
          ∫ y : ι → Bool, X (y i) ∂μj :=
        integral_map (measurable_pi_apply i).aemeasurable hX_meas.aestronglyMeasurable
      rw [hmp.map_eq] at h1
      exact h1.symm.trans hmean_X
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard_le p.2.1
  have hmean_nonneg : 0 ≤ ∫ y : ι → Bool, (lowerDeg y : ℝ) ∂μj :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hvar_eq := ProbabilityTheory.variance_eq_sub hlower_memLp
  have hsq_eq : (∫ y : ι → Bool, (lowerDeg y : ℝ) ^ 2 ∂μj) =
      ProbabilityTheory.variance (fun y : ι → Bool ↦ (lowerDeg y : ℝ)) μj +
        (∫ y : ι → Bool, (lowerDeg y : ℝ) ∂μj) ^ 2 := by
    linarith [show μj[(fun y : ι → Bool ↦ (lowerDeg y : ℝ)) ^ 2] =
      ∫ y : ι → Bool, (lowerDeg y : ℝ) ^ 2 ∂μj from rfl]
  rw [hsq_eq]
  have hsq_le : (∫ y : ι → Bool, (lowerDeg y : ℝ) ∂μj) ^ 2 ≤ ((n : ℝ) * (p : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith [mul_nonneg (Nat.cast_nonneg n) p.2.1]) hmean_lower
  exact add_le_add hvar_lower hsq_le

/-- **Efron–Stein variance bound for robust domination**: for any deterministic forbidden graph
`H` on `Fin n` and edge probability `p`,
`Var[γ(G \ H); G(Fin n, p)] ≤ 2 * n * (n * p + (n * p) ^ 2)`. -/
theorem variance_dominationNumber_sdiff_le (n : ℕ) (p : unitInterval)
    (H : SimpleGraph (Fin n)) :
    ProbabilityTheory.variance
        (fun G : SimpleGraph (Fin n) ↦ ((G \ H).dominationNumber : ℝ)) G(Fin n, p) ≤
      2 * (n : ℝ) * ((n : ℝ) * (p : ℝ) + ((n : ℝ) * (p : ℝ)) ^ 2) := by
  let f : SimpleGraph (Fin n) → ℝ := fun G ↦ ((G \ H).dominationNumber : ℝ)
  let μ : ∀ j : Fin n, Measure ({i : Fin n // i < j} → Bool) :=
    fun _ ↦ Measure.pi fun _ ↦ ProbabilityTheory.bernoulliMeasure true false p
  let F : ((j : Fin n) → ({i : Fin n // i < j} → Bool)) → ℝ :=
    fun x ↦ f (vertexExposureGraph n x)
  have hf_meas : Measurable f := measurable_of_fintype_simpleGraph f
  have hF_meas : Measurable F := hf_meas.comp (measurable_vertexExposureGraph n)
  have hF_bound : ∀ x, ‖F x‖ ≤ (n : ℝ) := fun x ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hnat : (vertexExposureGraph n x \ H).dominationNumber ≤ n :=
      (vertexExposureGraph n x \ H).dominationNumber_le_card.trans_eq (Fintype.card_fin n)
    exact_mod_cast hnat
  have hF_memLp : MemLp F 2 (Measure.pi μ) :=
    MemLp.of_bound hF_meas.aestronglyMeasurable (n : ℝ) (.of_forall hF_bound)
  have hvar_map : ProbabilityTheory.variance f G(Fin n, p) =
      ProbabilityTheory.variance F (Measure.pi μ) := by
    rw [← map_vertexExposureGraph_eq_binomialRandom n p, vertexExposureMeasure_def]
    exact ProbabilityTheory.variance_map hf_meas.aemeasurable
      (measurable_vertexExposureGraph n).aemeasurable
  rw [hvar_map]
  have hes := TauCeti.Probability.efronStein μ hF_meas hF_memLp
  have hslice_memLp : ∀ (j : Fin n) (x : (k : Fin n) → ({i : Fin n // i < k} → Bool)),
      MemLp (fun y ↦ F (Function.update x j y)) 2 (μ j) := fun j x ↦ by
    have hm : Measurable (fun y ↦ F (Function.update x j y)) :=
      hF_meas.comp (measurable_update'.comp (measurable_const.prodMk measurable_id))
    exact MemLp.of_bound hm.aestronglyMeasurable (n : ℝ) (.of_forall fun y ↦ hF_bound _)
  have hslice_le : ∀ (j : Fin n) (x : (k : Fin n) → ({i : Fin n // i < k} → Bool)),
      ProbabilityTheory.variance (fun y ↦ F (Function.update x j y)) (μ j) ≤
        2 * ((n : ℝ) * (p : ℝ) + ((n : ℝ) * (p : ℝ)) ^ 2) := by
    intro j x
    let g : ({i : Fin n // i < j} → Bool) → ℝ := fun y ↦ F (Function.update x j y)
    have hg_memLp : MemLp g 2 (μ j) := hslice_memLp j x
    have hprod_id := TauCeti.integral_norm_sub_sq_prod (μ := μ j) hg_memLp
    have hvar_eq : ∫ z : ({i : Fin n // i < j} → Bool) × ({i : Fin n // i < j} → Bool),
        (g z.1 - g z.2) ^ 2 ∂((μ j).prod (μ j)) =
        2 * ProbabilityTheory.variance g (μ j) := by
      rw [ProbabilityTheory.variance_eq_sub hg_memLp]
      simpa [Real.norm_eq_abs, sq_abs, measureReal_def] using hprod_id
    have hl_sq_int : Integrable
        (fun y : {i : Fin n // i < j} → Bool ↦ (lowerDeg y : ℝ) ^ 2) (μ j) :=
      (memLp_lowerDeg n p j).integrable_sq
    have hprod_int : Integrable
        (fun z : ({i : Fin n // i < j} → Bool) × ({i : Fin n // i < j} → Bool) ↦
          2 * ((lowerDeg z.1 : ℝ) ^ 2 + (lowerDeg z.2 : ℝ) ^ 2)) ((μ j).prod (μ j)) :=
      ((hl_sq_int.comp_fst (μ j)).add (hl_sq_int.comp_snd (μ j))).const_mul 2
    have hpt : ∀ z : ({i : Fin n // i < j} → Bool) × ({i : Fin n // i < j} → Bool),
        (g z.1 - g z.2) ^ 2 ≤ 2 * ((lowerDeg z.1 : ℝ) ^ 2 + (lowerDeg z.2 : ℝ) ^ 2) := by
      intro z
      have habs := abs_dominationNumber_sdiff_update_le H x j z.1 z.2
      have hsq : (g z.1 - g z.2) ^ 2 ≤ ((lowerDeg z.1 : ℝ) + (lowerDeg z.2 : ℝ)) ^ 2 := by
        rw [← sq_abs (g z.1 - g z.2)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      nlinarith [sq_nonneg ((lowerDeg z.1 : ℝ) - (lowerDeg z.2 : ℝ))]
    have hg_int : Integrable
        (fun z : ({i : Fin n // i < j} → Bool) × ({i : Fin n // i < j} → Bool) ↦
          (g z.1 - g z.2) ^ 2) ((μ j).prod (μ j)) := by
      have h := hg_memLp.integrable_norm_sub_sq_prod
      simp only [Real.norm_eq_abs, sq_abs] at h
      exact h
    have hint_le : ∫ z, (g z.1 - g z.2) ^ 2 ∂((μ j).prod (μ j)) ≤
        ∫ z, 2 * ((lowerDeg z.1 : ℝ) ^ 2 + (lowerDeg z.2 : ℝ) ^ 2) ∂((μ j).prod (μ j)) :=
      integral_mono hg_int hprod_int hpt
    have hrhs_eq : ∫ z : ({i : Fin n // i < j} → Bool) × ({i : Fin n // i < j} → Bool),
        2 * ((lowerDeg z.1 : ℝ) ^ 2 + (lowerDeg z.2 : ℝ) ^ 2) ∂((μ j).prod (μ j)) =
        4 * ∫ y, (lowerDeg y : ℝ) ^ 2 ∂(μ j) := by
      rw [integral_const_mul, integral_add (hl_sq_int.comp_fst (μ j)) (hl_sq_int.comp_snd (μ j)),
        integral_fun_fst (fun y ↦ (lowerDeg y : ℝ) ^ 2),
        integral_fun_snd (fun y ↦ (lowerDeg y : ℝ) ^ 2)]
      simp [measureReal_def]
      ring
    have hl_le := integral_lowerDeg_sq_le n p j
    linarith
  have hv_int : ∀ j : Fin n,
      Integrable (fun x ↦ ProbabilityTheory.variance (fun y ↦ F (Function.update x j y)) (μ j))
        (Measure.pi μ) := fun j ↦ by
    have hm : Measurable
        (fun x ↦ ProbabilityTheory.variance (fun y ↦ F (Function.update x j y)) (μ j)) :=
      ENNReal.measurable_toReal.comp (TauCeti.Probability.measurable_evariance_update μ j hF_meas)
    have hbd : ∀ x,
        ‖ProbabilityTheory.variance (fun y ↦ F (Function.update x j y)) (μ j)‖ ≤
          2 * ((n : ℝ) * (p : ℝ) + ((n : ℝ) * (p : ℝ)) ^ 2) := fun x ↦ by
      rw [Real.norm_of_nonneg (ProbabilityTheory.variance_nonneg _ _)]
      exact hslice_le j x
    exact (MemLp.of_bound hm.aestronglyMeasurable
      (2 * ((n : ℝ) * (p : ℝ) + ((n : ℝ) * (p : ℝ)) ^ 2)) (.of_forall hbd)).integrable one_le_two
  have hofReal : ENNReal.ofReal (ProbabilityTheory.variance F (Measure.pi μ)) ≤
      ENNReal.ofReal (∑ j : Fin n,
        ∫ x, ProbabilityTheory.variance (fun y ↦ F (Function.update x j y)) (μ j)
          ∂Measure.pi μ) := by
    rw [ProbabilityTheory.ofReal_variance hF_memLp]
    refine hes.trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦
      integral_nonneg fun _ ↦ ProbabilityTheory.variance_nonneg _ _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcongr : (fun x ↦ ProbabilityTheory.evariance (fun y ↦ F (Function.update x j y)) (μ j)) =
        fun x ↦ ENNReal.ofReal
          (ProbabilityTheory.variance (fun y ↦ F (Function.update x j y)) (μ j)) := funext fun x ↦
      (ProbabilityTheory.ofReal_variance (hslice_memLp j x)).symm
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hv_int j)
      (.of_forall fun _ ↦ ProbabilityTheory.variance_nonneg _ _)]
  have hsum_nonneg : 0 ≤ ∑ j : Fin n,
      ∫ x, ProbabilityTheory.variance (fun y ↦ F (Function.update x j y)) (μ j) ∂Measure.pi μ :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ ProbabilityTheory.variance_nonneg _ _
  have hreal := (ENNReal.ofReal_le_ofReal_iff hsum_nonneg).mp hofReal
  refine hreal.trans ?_
  calc ∑ j : Fin n,
        ∫ x, ProbabilityTheory.variance (fun y ↦ F (Function.update x j y)) (μ j) ∂Measure.pi μ
      ≤ ∑ _j : Fin n, 2 * ((n : ℝ) * (p : ℝ) + ((n : ℝ) * (p : ℝ)) ^ 2) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc ∫ x, ProbabilityTheory.variance (fun y ↦ F (Function.update x j y)) (μ j)
              ∂Measure.pi μ
            ≤ ∫ _x, 2 * ((n : ℝ) * (p : ℝ) + ((n : ℝ) * (p : ℝ)) ^ 2) ∂Measure.pi μ :=
              integral_mono (hv_int j) (integrable_const _) (hslice_le j)
          _ = 2 * ((n : ℝ) * (p : ℝ) + ((n : ℝ) * (p : ℝ)) ^ 2) := by simp
    _ = 2 * (n : ℝ) * ((n : ℝ) * (p : ℝ) + ((n : ℝ) * (p : ℝ)) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end VertexExposureVariance

end Papers.arxiv_2301_05386
