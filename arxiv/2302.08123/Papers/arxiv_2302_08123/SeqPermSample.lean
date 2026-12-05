module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, "On the Limit of the
   Positive $\ell$-Degree Turán Problem", arXiv:2302.08123, https://arxiv.org/abs/2302.08123v1,
   DOI: https://doi.org/10.37236/11912. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2302_08123.Defs

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2302_08123.Concentration
import Papers.arxiv_2302_08123.KruskalKatonaBound

/-!
# Existence of the Positive `ℓ`-Degree Turán Density Limit (Proposition 1)

This module formalizes Section 2 (Claims 3 & 4 and Proposition 1) of Oleg Pikhurko,
*On the Limit of the Positive $\ell$-Degree Turán Problem* (`arXiv:2302.08123`):

1. **Induced subhypergraph along an embedding (`inducedEmbed`)** and subset-degree counting
   (`degGiven`), with bounded differences under single-vertex replacement
   (`degGiven_sub_le_of_card_sdiff_le_one`, `abs_degGiven_sub_le`).
2. **Sequential random permutation sampling (`seqSample`, `seqSampleEmbed`)**: sampling `n`
   distinct vertices from `Fin N` using independent uniform permutations on `Fin N`, proving exact
   pushforward to the uniform distribution on `Fin n ↪ Fin N` (`map_seqSampleEmbed_permPiMeasure`)
   and the 1-step coupling bounded-difference property (`seqSampleEmbed_step_sdiff`).
3. **Concentration claims (`claim_small_deg`, `claim_empty`)**: for `0 ≤ ℓ < k`, `0 < ε < γ`, and
   sufficiently large `n`, a uniformly random `n`-vertex induced subhypergraph `H` of a `k`-graph
   `G` on `N ≥ n` vertices with `δ_ℓ^+(G) ≥ (γ - ε / 2) * (N - ℓ).choose (k - ℓ)` has probability
   `< 1 / 2` of containing an `ℓ`-set with `0 < deg_L(H) ≤ ⌊(γ - ε) * (n - ℓ).choose (k - ℓ)⌋`
   and probability `< 1 / 2` of having no edges.
4. **Existence of the limit (`prop_lim_exists`)**: for every family `ℱ` of `k`-graphs and every
   `0 ≤ ℓ < k`, `co^+ex_ℓ(n, ℱ) / (n - ℓ).choose (k - ℓ) → γ_ℓ^+(ℱ)` as `n → ∞`.

## Main declarations

* `Papers.arxiv_2302_08123.inducedEmbed`
* `Papers.arxiv_2302_08123.seqSample`, `Papers.arxiv_2302_08123.seqSampleEmbed`
* `Papers.arxiv_2302_08123.claim_small_deg`, `Papers.arxiv_2302_08123.claim_empty`
* `Papers.arxiv_2302_08123.prop_lim_exists`

## Source correspondence

* `LimitPositiveCodegreeDensity.tex` (`arXiv:2302.08123`):
  - Section 2, Claim 3 (`\label{cl:SmallDeg}`): `claim_small_deg`.
  - Section 2, Claim 4 (`\label{cl:Empty}`): `claim_empty`.
  - Section 1 & Section 2, Proposition 1 (`\label{pr:LimExists}`): `prop_lim_exists`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.UniformHypergraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2302_08123

/-- Local discrete measurable space on `Equiv.Perm (Fin N)` for permutation sampling. -/
local instance instMeasurableSpacePerm (N : ℕ) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
local instance instDiscreteMeasurableSpacePerm (N : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin N)) := ⟨fun _ ↦ trivial⟩
/-- Local discrete measurable space on `Fin n ↪ Fin N` for permutation sampling. -/
local instance instMeasurableSpaceFinEmbed (n N : ℕ) : MeasurableSpace (Fin n ↪ Fin N) := ⊤
local instance instDiscreteMeasurableSpaceFinEmbed (n N : ℕ) :
    DiscreteMeasurableSpace (Fin n ↪ Fin N) := ⟨fun _ ↦ trivial⟩
/-- Local discrete measurable space on `Finset (Fin N)` for permutation sampling. -/
local instance instMeasurableSpaceFinsetFin (N : ℕ) : MeasurableSpace (Finset (Fin N)) := ⊤
local instance instDiscreteMeasurableSpaceFinsetFin (N : ℕ) :
    DiscreteMeasurableSpace (Finset (Fin N)) := ⟨fun _ ↦ trivial⟩

/-! ### Induced subhypergraphs along embeddings and bounded-difference degree counts -/

section InducedEmbed

/-- The `k`-uniform hypergraph on `U` induced by `G : UniformHypergraph k V` along an injective
vertex map `φ : U ↪ V`: a `k`-subset `e ⊆ U` is an edge iff `e.map φ ∈ G.edges`. -/
noncomputable def inducedEmbed {k : ℕ} {U V : Type*} [Fintype U]
    (G : UniformHypergraph k V) (φ : U ↪ V) : UniformHypergraph k U where
  edges := by
    classical
    exact Finset.univ.filter fun e : Finset U ↦ #e = k ∧ e.map φ ∈ G.edges
  edge_card e he := by
    classical
    exact (Finset.mem_filter.mp he).2.1

/-- Edge membership characterization for `inducedEmbed G φ`. -/
lemma mem_inducedEmbed_edges_iff {k : ℕ} {U V : Type*} [Fintype U]
    {G : UniformHypergraph k V} {φ : U ↪ V} {e : Finset U} :
    e ∈ (inducedEmbed G φ).edges ↔ e.map φ ∈ G.edges := by
  classical
  simp only [inducedEmbed, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro h; have hk := G.edge_card _ h; rwa [Finset.card_map] at hk

/-- `inducedEmbed G φ` embeds as an induced subhypergraph into `G` via `φ`. -/
lemma inducedEmbed_isInducedEmbed {k : ℕ} {U V : Type*} [Fintype U] [DecidableEq V]
    (G : UniformHypergraph k V) (φ : U ↪ V) : (inducedEmbed G φ).IsInducedEmbed G φ := by
  refine isInducedEmbed_iff.mpr ⟨φ.injective, fun e _ ↦ ?_⟩
  rw [mem_inducedEmbed_edges_iff, Finset.map_eq_image]

/-- If `G` is `ℱ`-free, then `inducedEmbed G φ` is also `ℱ`-free. -/
lemma inducedEmbed_isFree {k : ℕ} {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    {ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))}
    {G : UniformHypergraph k V} (hfree : G.IsFree ℱ) (φ : U ↪ V) : (inducedEmbed G φ).IsFree ℱ := by
  rw [isFree_iff] at hfree ⊢
  intro F hF hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩
  exact hfree F hF ((inducedEmbed_isInducedEmbed G φ).isEmbed.comp hf).embeds

/-- Number of edges `e ∈ G.edges` containing `A` with `e \ A ⊆ B`. -/
noncomputable def degGiven {k : ℕ} {V : Type*}
    (G : UniformHypergraph k V) (A B : Finset V) : ℕ := by
  classical
  exact #(G.edges.filter fun e ↦ A ⊆ e ∧ e \ A ⊆ B)

lemma degGiven_def {k : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph k V) (A B : Finset V) :
    degGiven G A B = #(G.edges.filter fun e ↦ A ⊆ e ∧ e \ A ⊆ B) := by
  dsimp only [degGiven]; congr 1; ext e; simp only [Finset.mem_filter]; congr! 3; ext x; simp

/-- `subDegree (inducedEmbed G φ) L` equals `degGiven G (L.map φ) ((Finset.univ \ L).map φ)`. -/
lemma subDegree_inducedEmbed_eq_degGiven {k : ℕ} {U V : Type*} [Fintype U] [DecidableEq U]
    (G : UniformHypergraph k V) (φ : U ↪ V) (L : Finset U) :
    subDegree (inducedEmbed G φ) L = degGiven G (L.map φ) ((Finset.univ \ L).map φ) := by
  classical
  rw [subDegree_def, degGiven_def]
  refine Finset.card_bij (fun e _ ↦ e.map φ) (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ Finset.map_injective φ h) (fun e' he' ↦ ?_)
  · rw [Finset.mem_filter, mem_inducedEmbed_edges_iff] at he
    refine Finset.mem_filter.mpr ⟨he.1, Finset.map_subset_map.mpr he.2, fun v hv ↦ ?_⟩
    rcases Finset.mem_sdiff.mp hv with ⟨hv1, hv2⟩
    rcases Finset.mem_map.mp hv1 with ⟨u, _, rfl⟩
    exact Finset.mem_map.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u,
      fun huL ↦ hv2 (Finset.mem_map_of_mem φ huL)⟩, rfl⟩
  · rcases Finset.mem_filter.mp he' with ⟨he'G, hA, hB⟩
    let e : Finset U := Finset.univ.filter fun u ↦ φ u ∈ e'
    have hemap : e.map φ = e' := by
      ext v; simp only [e, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨u, hu, hEq⟩ ↦ hEq ▸ hu, fun hv ↦ ?_⟩
      by_cases hvA : v ∈ L.map φ
      · rcases Finset.mem_map.mp hvA with ⟨u, _, rfl⟩; exact ⟨u, hv, rfl⟩
      · rcases Finset.mem_map.mp (hB (Finset.mem_sdiff.mpr ⟨hv, hvA⟩)) with ⟨u, _, rfl⟩
        exact ⟨u, hv, rfl⟩
    exact ⟨e, Finset.mem_filter.mpr ⟨mem_inducedEmbed_edges_iff.mpr (hemap.symm ▸ he'G),
      fun u huL ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA (Finset.mem_map_of_mem φ huL)⟩⟩,
      hemap⟩

/-- `#(inducedEmbed G φ).edges` equals `degGiven G ∅ (Finset.univ.map φ)`. -/
lemma card_edges_inducedEmbed_eq_degGiven {k : ℕ} {U V : Type*} [Fintype U]
    (G : UniformHypergraph k V) (φ : U ↪ V) :
    #(inducedEmbed G φ).edges = degGiven G ∅ (Finset.univ.map φ) := by
  classical
  have h := subDegree_inducedEmbed_eq_degGiven G φ ∅
  have h0 : subDegree (inducedEmbed G φ) ∅ = #(inducedEmbed G φ).edges := by
    rw [subDegree_def]; simp
  rwa [h0, Finset.map_empty, Finset.sdiff_empty] at h

/-- If `subDegree G (L.map φ) = 0`, then `subDegree (inducedEmbed G φ) L = 0`. -/
lemma subDegree_inducedEmbed_eq_zero_of_subDegree_eq_zero {k : ℕ} {U V : Type*} [Fintype U]
    {G : UniformHypergraph k V} {φ : U ↪ V} {L : Finset U} (h0 : subDegree G (L.map φ) = 0) :
    subDegree (inducedEmbed G φ) L = 0 := by
  classical
  rw [subDegree_inducedEmbed_eq_degGiven, degGiven_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro e he hsub
  rw [subDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0; exact h0 he hsub.1

/-- One-sided bounded-difference estimate for `degGiven G A B` when `#(B \ B') ≤ 1`. -/
lemma degGiven_sub_le_of_card_sdiff_le_one {k : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph k V) (A B B' : Finset V) (hsdiff : #(B \ B') ≤ 1) :
    degGiven G A B - degGiven G A B' ≤ (#B - 1).choose (k - #A - 1) := by
  rw [degGiven_def, degGiven_def]
  let S₁ := G.edges.filter fun e ↦ A ⊆ e ∧ e \ A ⊆ B
  let S₂ := G.edges.filter fun e ↦ A ⊆ e ∧ e \ A ⊆ B'
  have hsub_le : #S₁ - #S₂ ≤ #(S₁ \ S₂) := by
    have h1 : #S₁ ≤ #(S₁ \ S₂) + #S₂ :=
      (Finset.card_le_card fun e he ↦ if he2 : e ∈ S₂ then Finset.mem_union_right _ he2
        else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, he2⟩)).trans
        (Finset.card_union_le _ _)
    omega
  refine hsub_le.trans ?_
  by_cases hempty : (S₁ \ S₂).Nonempty
  · obtain ⟨e₀, he₀⟩ := hempty
    have he₀1 := Finset.mem_filter.mp (Finset.mem_sdiff.mp he₀).1
    obtain ⟨w, hw_sdiff, hw_notB'⟩ := Finset.not_subset.mp
      fun h ↦ (Finset.mem_sdiff.mp he₀).2 (Finset.mem_filter.mpr ⟨he₀1.1, he₀1.2.1, h⟩)
    have hwB : w ∈ B := he₀1.2.2 hw_sdiff
    have hw_mem_BB' : w ∈ B \ B' := Finset.mem_sdiff.mpr ⟨hwB, hw_notB'⟩
    have hBB'_eq : B \ B' = {w} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hw_mem_BB', fun x hx ↦ by
      by_contra hne
      have := Finset.one_lt_card.mpr ⟨w, hw_mem_BB', x, hx, Ne.symm hne⟩; omega⟩
    have hw_notA : w ∉ A := (Finset.mem_sdiff.mp hw_sdiff).2
    have get_Aw : ∀ e ∈ S₁ \ S₂, A ∪ {w} ⊆ e := fun e he ↦ by
      rcases Finset.mem_sdiff.mp he with ⟨he1, he2⟩
      rcases Finset.mem_filter.mp he1 with ⟨heG, hAe, heAB⟩
      obtain ⟨u, hu_eA, hu_notB'⟩ := Finset.not_subset.mp
        fun h ↦ he2 (Finset.mem_filter.mpr ⟨heG, hAe, h⟩)
      have hu_eq : u = w :=
        Finset.mem_singleton.mp (hBB'_eq ▸ Finset.mem_sdiff.mpr ⟨heAB hu_eA, hu_notB'⟩)
      subst hu_eq
      exact Finset.union_subset hAe (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hu_eA).1)
    rw [show (#B - 1).choose (k - #A - 1) = #((B \ {w}).powersetCard (k - #A - 1)) by
      rw [Finset.card_powersetCard,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hwB), Finset.card_singleton]]
    refine Finset.card_le_card_of_injOn (fun e ↦ e \ (A ∪ {w})) (fun e he ↦ ?_)
      (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
    · have hAw := get_Aw e he
      rcases Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1 with ⟨heG, _, heAB⟩
      refine Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩)
      · rcases Finset.mem_sdiff.mp hx with ⟨hxe, hxAw⟩
        rw [Finset.mem_union, Finset.mem_singleton, not_or] at hxAw
        exact Finset.mem_sdiff.mpr
          ⟨heAB (Finset.mem_sdiff.mpr ⟨hxe, hxAw.1⟩), Finset.notMem_singleton.mpr hxAw.2⟩
      · rw [Finset.card_sdiff_of_subset hAw, G.edge_card e heG,
          Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hw_notA),
          Finset.card_singleton]; omega
    · dsimp only at hEq
      rw [← Finset.sdiff_union_of_subset (get_Aw e₁ he₁),
        ← Finset.sdiff_union_of_subset (get_Aw e₂ he₂), hEq]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.card_empty]; exact Nat.zero_le _

/-- Symmetric bounded-difference estimate for `degGiven G A B`. -/
lemma abs_degGiven_sub_le {k : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph k V) (A B B' : Finset V)
    (hcardB : #B' = #B) (h1 : #(B \ B') ≤ 1) (h2 : #(B' \ B) ≤ 1) :
    |(degGiven G A B : ℝ) - (degGiven G A B' : ℝ)| ≤ ((#B - 1).choose (k - #A - 1) : ℝ) := by
  have hd1 := degGiven_sub_le_of_card_sdiff_le_one G A B B' h1
  have hd2 := degGiven_sub_le_of_card_sdiff_le_one G A B' B h2; rw [hcardB] at hd2
  have hc1 : (degGiven G A B : ℝ) ≤ (degGiven G A B' : ℝ) + ((#B - 1).choose (k - #A - 1) : ℝ) := by
    exact_mod_cast (show degGiven G A B ≤ degGiven G A B' + (#B - 1).choose (k - #A - 1) by omega)
  have hc2 : (degGiven G A B' : ℝ) ≤ (degGiven G A B : ℝ) + ((#B - 1).choose (k - #A - 1) : ℝ) := by
    exact_mod_cast (show degGiven G A B' ≤ degGiven G A B + (#B - 1).choose (k - #A - 1) by omega)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end InducedEmbed

/-! ### Uniform finite-set pushforward and permutation extension helpers -/

section FiniteUniform

lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha_mem := Finset.mem_insert_self a t
      exact mul_le_mul (hfg a ha_mem) (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        ((hf a ha_mem).trans (hfg a ha_mem))

lemma map_uniformOfFinset_of_const_fiber {α β : Type*}
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace β] [DecidableEq β]
    {s : Finset α} {t : Finset β} (hs : s.Nonempty) (ht : t.Nonempty)
    (f : α → β) (hmaps : ∀ a ∈ s, f a ∈ t)
    (hconst : ∀ b₁ ∈ t, ∀ b₂ ∈ t, #{a ∈ s | f a = b₁} = #{a ∈ s | f a = b₂}) :
    Measure.map f (Measure.uniformOfFinset s) = Measure.uniformOfFinset t := by
  classical
  obtain ⟨b₀, hb₀⟩ := ht
  let c : ℕ := #{a ∈ s | f a = b₀}
  have hcard_b : ∀ b ∈ t, #{a ∈ s | f a = b} = c := fun b hb ↦ hconst b hb b₀ hb₀
  have htotal : c * #t = #s := by
    calc c * #t = ∑ _b ∈ t, c := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ b ∈ t, #{a ∈ s | f a = b} := Finset.sum_congr rfl fun b hb ↦ (hcard_b b hb).symm
      _ = #s := (Finset.card_eq_sum_card_fiberwise hmaps).symm
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete hE,
    Measure.uniformOfFinset_apply, Measure.uniformOfFinset_apply]
  have hfib : #{a ∈ s | a ∈ f ⁻¹' E} = c * #{b ∈ t | b ∈ E} := by
    let sE := s.filter fun a ↦ f a ∈ t.filter (· ∈ E)
    have hfilt_eq : #{a ∈ s | a ∈ f ⁻¹' E} = #sE := by
      congr 1; ext a; simp only [sE, Finset.mem_filter, Set.mem_preimage]
      exact ⟨fun ⟨ha, hfE⟩ ↦ ⟨ha, hmaps a ha, hfE⟩, fun ⟨ha, _, hfE⟩ ↦ ⟨ha, hfE⟩⟩
    have hfib_b : ∀ b ∈ t.filter (· ∈ E), #{a ∈ sE | f a = b} = c := fun b hb ↦ by
      rw [← hcard_b b (Finset.mem_filter.mp hb).1]; congr 1; ext a
      simp only [sE, Finset.mem_filter]
      exact ⟨fun ⟨⟨ha, _⟩, hfa⟩ ↦ ⟨ha, hfa⟩,
        fun ⟨ha, hfa⟩ ↦ ⟨⟨ha, Finset.mem_filter.mp (hfa ▸ hb)⟩, hfa⟩⟩
    rw [hfilt_eq, Finset.card_eq_sum_card_fiberwise (f := f) (s := sE) (t := t.filter (· ∈ E))
      (fun a ha ↦ (Finset.mem_filter.mp ha).2), Finset.sum_congr rfl hfib_b,
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hfib, ← htotal]; push_cast
  have hc0 : (c : ℝ≥0∞) ≠ 0 := fun h0 ↦ by
    have hcnat : c = 0 := Nat.cast_eq_zero.mp h0
    rw [hcnat, zero_mul] at htotal; exact (Finset.card_pos.mpr hs).ne' htotal.symm
  exact ENNReal.mul_div_mul_left _ _ hc0 (ENNReal.natCast_ne_top c)

lemma integral_uniformOfFinset {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (s : Finset α) (f : α → ℝ) :
    (∫ x, f x ∂Measure.uniformOfFinset s) = (∑ x ∈ s, f x) / (#s : ℝ) := by
  classical
  have hsum : ∀ (c : ℝ≥0∞) (hc : c ≠ ⊤) (t : Finset α),
      Integrable f (∑ a ∈ t, c • Measure.dirac a) ∧
        (∫ x, f x ∂∑ a ∈ t, c • Measure.dirac a) = c.toReal * ∑ a ∈ t, f a := fun c hc t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
        have ha_int : Integrable f (c • Measure.dirac a) :=
          Integrable.smul_measure (integrable_dirac (by simp)) hc
        exact ⟨by rw [Finset.sum_insert ha]; exact ha_int.add_measure ih.1, by
          rw [Finset.sum_insert ha, integral_add_measure ha_int ih.1, integral_smul_measure,
            integral_dirac, smul_eq_mul, ih.2, Finset.sum_insert ha, mul_add]⟩
  by_cases hs : s.Nonempty
  · have hc : ((#s : ℝ≥0∞)⁻¹) ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs))
    rw [Measure.uniformOfFinset, (hsum _ hc s).2, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      inv_mul_eq_div]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp [Measure.uniformOfFinset]

lemma exists_perm_fixing_subset {N m : ℕ} (A U₁ U₂ : Finset (Fin N))
    (hU₁A : Disjoint A U₁) (hU₂A : Disjoint A U₂) (hU₁ : #U₁ = m) (hU₂ : #U₂ = m) :
    ∃ τ : Equiv.Perm (Fin N), (∀ a ∈ A, τ a = a) ∧ U₁.map τ.toEmbedding = U₂ := by
  let e₁ : Fin m ≃ ↥U₁ := (U₁.equivFinOfCardEq hU₁).symm
  let e₂ : Fin m ≃ ↥U₂ := (U₂.equivFinOfCardEq hU₂).symm
  let R₁ : Finset (Fin N) := (Finset.univ \ A) \ U₁
  let R₂ : Finset (Fin N) := (Finset.univ \ A) \ U₂
  have hR₁ : #R₁ = N - #A - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hU₁A.symm⟩),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hU₁]
  have hR₂ : #R₂ = N - #A - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hU₂A.symm⟩),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hU₂]
  let rEquiv : ↥R₁ ≃ ↥R₂ := (R₁.equivFinOfCardEq hR₁).trans (R₂.equivFinOfCardEq hR₂).symm
  let toFun : Fin N → Fin N := fun v ↦ if hvA : v ∈ A then v
    else if hvU : v ∈ U₁ then (e₂ (e₁.symm ⟨v, hvU⟩)).1
    else (rEquiv ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvA⟩, hvU⟩⟩).1
  let invFun : Fin N → Fin N := fun w ↦ if hwA : w ∈ A then w
    else if hwU : w ∈ U₂ then (e₁ (e₂.symm ⟨w, hwU⟩)).1 else
      (rEquiv.symm ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwA⟩, hwU⟩⟩).1
  refine ⟨⟨toFun, invFun, fun v ↦ ?_, fun w ↦ ?_⟩, fun a ha ↦ by simp [toFun, ha], ?_⟩
  · dsimp only [toFun, invFun]; split_ifs with hvA hvU h1 h2 h3 h4
    · rfl
    · exact absurd h1 (Finset.disjoint_right.mp hU₂A (e₂ _).2)
    · have : (⟨(e₂ (e₁.symm ⟨v, hvU⟩)).1, h2⟩ : ↥U₂) = e₂ (e₁.symm ⟨v, hvU⟩) := Subtype.ext rfl
      rw [this, e₂.symm_apply_apply, e₁.apply_symm_apply]
    · exact absurd (e₂ _).2 h2
    · exact absurd h3 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (rEquiv _).2).1).2
    · exact absurd h4 (Finset.mem_sdiff.mp (rEquiv _).2).2
    · exact congrArg Subtype.val (rEquiv.symm_apply_apply _)
  · dsimp only [toFun, invFun]; split_ifs with hwA hwU h1 h2 h3 h4
    · rfl
    · exact absurd h1 (Finset.disjoint_right.mp hU₁A (e₁ _).2)
    · have : (⟨(e₁ (e₂.symm ⟨w, hwU⟩)).1, h2⟩ : ↥U₁) = e₁ (e₂.symm ⟨w, hwU⟩) := Subtype.ext rfl
      rw [this, e₁.symm_apply_apply, e₂.apply_symm_apply]
    · exact absurd (e₁ _).2 h2
    · exact absurd h3 (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (rEquiv.symm _).2).1).2
    · exact absurd h4 (Finset.mem_sdiff.mp (rEquiv.symm _).2).2
    · exact congrArg Subtype.val (rEquiv.apply_symm_apply _)
  · ext w; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨?_, fun hw ↦ ⟨(e₁ (e₂.symm ⟨w, hw⟩)).1, (e₁ _).2, ?_⟩⟩
    · rintro ⟨u, hu, rfl⟩; change toFun u ∈ U₂; dsimp only [toFun]; split_ifs with huA
      · exact absurd hu (Finset.disjoint_left.mp hU₁A huA)
      · exact (e₂ _).2
    · change toFun (e₁ (e₂.symm ⟨w, hw⟩)).1 = w
      have hm : (e₁ (e₂.symm ⟨w, hw⟩)).1 ∈ U₁ := (e₁ _).2
      dsimp only [toFun]; split_ifs with h1
      · exact absurd hm (Finset.disjoint_left.mp hU₁A h1)
      · have : (⟨(e₁ (e₂.symm ⟨w, hw⟩)).1, hm⟩ : ↥U₁) = e₁ (e₂.symm ⟨w, hw⟩) := Subtype.ext rfl
        rw [this, e₁.symm_apply_apply, e₂.apply_symm_apply]

lemma exists_perm_embedding_eq {n N : ℕ} (φ₁ φ₂ : Fin n ↪ Fin N) :
    ∃ τ : Equiv.Perm (Fin N), ∀ i : Fin n, τ (φ₁ i) = φ₂ i := by
  obtain ⟨τ₀, _, hSmap⟩ := exists_perm_fixing_subset (m := n) ∅
    (Finset.univ.map φ₁) (Finset.univ.map φ₂)
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (by simp) (by simp)
  have hex : ∀ i : Fin n, ∃ j : Fin n, φ₂ j = τ₀ (φ₁ i) := fun i ↦ by
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp (hSmap ▸ Finset.mem_map_of_mem τ₀.toEmbedding
      (Finset.mem_map_of_mem φ₁ (Finset.mem_univ i)))
    exact ⟨j, hj⟩
  let g : Fin n ↪ Fin n := ⟨fun i ↦ Classical.choose (hex i), fun i₁ i₂ hEq ↦ by
    dsimp only at hEq
    have h1 := Classical.choose_spec (hex i₁); have h2 := Classical.choose_spec (hex i₂)
    rw [hEq] at h1; exact φ₁.injective (τ₀.injective (h1.symm.trans h2))⟩
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp g.injective)
  let σExt : Equiv.Perm (Fin N) :=
    { toFun := fun v ↦ if hv : ∃ i : Fin n, φ₁ i = v then φ₁ (σ.symm (Classical.choose hv)) else v
      invFun := fun v ↦ if hv : ∃ i : Fin n, φ₁ i = v then φ₁ (σ (Classical.choose hv)) else v
      left_inv := fun v ↦ by
        dsimp only; split_ifs with hv h2
        · rw [φ₁.injective (Classical.choose_spec h2), σ.apply_symm_apply, Classical.choose_spec hv]
        · exact absurd ⟨σ.symm (Classical.choose hv), rfl⟩ h2
        · rfl
      right_inv := fun v ↦ by
        dsimp only; split_ifs with hv h2
        · rw [φ₁.injective (Classical.choose_spec h2), σ.symm_apply_apply, Classical.choose_spec hv]
        · exact absurd ⟨σ (Classical.choose hv), rfl⟩ h2
        · rfl }
  refine ⟨τ₀ * σExt, fun i ↦ ?_⟩
  have hσi : σExt (φ₁ i) = φ₁ (σ.symm i) := by
    change (if hv : ∃ j : Fin n, φ₁ j = φ₁ i then φ₁ (σ.symm (Classical.choose hv)) else φ₁ i) = _
    split_ifs with h2
    · rw [φ₁.injective (Classical.choose_spec h2)]
    · exact absurd ⟨i, rfl⟩ h2
  rw [Equiv.Perm.coe_mul, Function.comp_apply, hσi, ← Classical.choose_spec (hex (σ.symm i))]
  change φ₂ (g (σ.symm i)) = φ₂ i; congr 1; exact σ.apply_symm_apply i

end FiniteUniform

/-! ### Sequential random permutation sampling and 1-step coupling -/

section SequentialSampling

lemma isProbabilityMeasure_uniformOfFinset {α : Type*}
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {s : Finset α} (hs : s.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset s) :=
  ⟨by
    rw [Measure.uniformOfFinset_apply,
      ← ENNReal.div_self (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hs).ne')
        (ENNReal.natCast_ne_top _)]
    congr 1; exact congrArg Nat.cast
      ((@Finset.card_filter_eq_iff _ _ _ (Classical.decPred _)).mpr fun _ _ ↦ Set.mem_univ _)⟩

/-- Uniform probability measure on `Equiv.Perm (Fin N)`. -/
noncomputable def uniformPermMeasure (N : ℕ) : Measure (Equiv.Perm (Fin N)) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin N)))

lemma isProbabilityMeasure_uniformPermMeasure (N : ℕ) :
    IsProbabilityMeasure (uniformPermMeasure N) :=
  isProbabilityMeasure_uniformOfFinset Finset.univ_nonempty

/-- Product uniform probability measure on `Fin n → Equiv.Perm (Fin N)`. -/
noncomputable def permPiMeasure (n N : ℕ) : Measure (Fin n → Equiv.Perm (Fin N)) :=
  Measure.pi fun _ : Fin n ↦ uniformPermMeasure N

/-- Definitional unfolding of `permPiMeasure`. -/
lemma permPiMeasure_def (n N : ℕ) :
    permPiMeasure n N = Measure.pi fun _ : Fin n ↦ uniformPermMeasure N := rfl

/-- Uniform probability measure on `Fin n ↪ Fin N`. -/
noncomputable def uniformEmbedMeasure (n N : ℕ) : Measure (Fin n ↪ Fin N) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Fin n ↪ Fin N))

/-- Definitional unfolding of `uniformEmbedMeasure`. -/
lemma uniformEmbedMeasure_def (n N : ℕ) :
    uniformEmbedMeasure n N = Measure.uniformOfFinset (Finset.univ : Finset (Fin n ↪ Fin N)) :=
  rfl

lemma isProbabilityMeasure_uniformEmbedMeasure {n N : ℕ} (hnN : n ≤ N) :
    IsProbabilityMeasure (uniformEmbedMeasure n N) :=
  isProbabilityMeasure_uniformOfFinset ⟨Fin.castLEEmb hnN, Finset.mem_univ _⟩

lemma permPiMeasure_eq_uniformOfFinset (n N : ℕ) : permPiMeasure n N =
      Measure.uniformOfFinset (Finset.univ : Finset (Fin n → Equiv.Perm (Fin N))) := by
  classical
  have : IsProbabilityMeasure (uniformPermMeasure N) := isProbabilityMeasure_uniformPermMeasure N
  refine Measure.ext fun s _ ↦ ?_
  have hsingle : ∀ π : Fin n → Equiv.Perm (Fin N),
      permPiMeasure n N {π} = (Fintype.card (Fin n → Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹ := fun π ↦ by
    have hpi : ({π} : Set (Fin n → Equiv.Perm (Fin N))) = Set.univ.pi fun i ↦ {π i} := by
      ext x; simp [funext_iff]
    rw [permPiMeasure, hpi, Measure.pi_pi]
    simp only [uniformPermMeasure, Measure.uniformOfFinset_apply_singleton, Finset.mem_univ,
      ↓reduceIte, Finset.card_univ, Finset.prod_const, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, ENNReal.inv_pow]
  have hs_eq : s = ⋃ π ∈ Finset.univ.filter (· ∈ s), ({π} : Set _) := by ext x; simp
  conv_lhs => rw [hs_eq]
  rw [measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
    (fun _ _ ↦ MeasurableSet.of_discrete)]
  simp only [hsingle, Finset.sum_const, nsmul_eq_mul, Measure.uniformOfFinset_apply,
    Finset.card_univ, div_eq_mul_inv]

/-- Pick the first element in `[σ 0, σ 1, ..., σ (N - 1)]` not belonging to `S`. -/
def pickNext {N : ℕ} (hN : 0 < N) (S : Finset (Fin N)) (σ : Equiv.Perm (Fin N)) : Fin N :=
  if h : (Finset.univ.filter fun j : Fin N ↦ σ j ∉ S).Nonempty then
    σ ((Finset.univ.filter fun j : Fin N ↦ σ j ∉ S).min' h) else σ ⟨0, hN⟩

lemma pickNext_filter_nonempty {N : ℕ} {S : Finset (Fin N)} (hS : #S < N) (σ : Equiv.Perm (Fin N)) :
    (Finset.univ.filter fun j : Fin N ↦ σ j ∉ S).Nonempty := by
  have hlt : #S < #(Finset.univ : Finset (Fin N)) := by
    rw [Finset.card_univ, Fintype.card_fin]; exact hS
  obtain ⟨x, _, hxS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨σ.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxS⟩⟩

lemma pickNext_notMem {N : ℕ} (hN : 0 < N) {S : Finset (Fin N)} (hS : #S < N)
    (σ : Equiv.Perm (Fin N)) : pickNext hN S σ ∉ S := by
  have hne := pickNext_filter_nonempty hS σ
  dsimp only [pickNext]; split_ifs; exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

lemma pickNext_equivariant {N : ℕ} (hN : 0 < N) (S : Finset (Fin N)) (σ τ : Equiv.Perm (Fin N)) :
    pickNext hN (S.map τ.toEmbedding) (τ * σ) = τ (pickNext hN S σ) := by
  have hfilt : (Finset.univ.filter fun j : Fin N ↦ (τ * σ) j ∉ S.map τ.toEmbedding) =
      (Finset.univ.filter fun j : Fin N ↦ σ j ∉ S) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.coe_mul,
      Function.comp_apply, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun h hmem ↦ h ⟨σ j, hmem, rfl⟩, fun h ⟨x, hx, heq⟩ ↦ h ((τ.injective heq) ▸ hx)⟩
  dsimp only [pickNext]; simp only [hfilt]; split_ifs <;> rfl

lemma pickNext_step_sdiff_one {N : ℕ} (hN : 0 < N) {S S' : Finset (Fin N)}
    (hS : #S < N) (hS' : #S' < N)
    (h1 : #(S \ S') ≤ 1) (_h2 : #(S' \ S) ≤ 1) (σ : Equiv.Perm (Fin N)) :
    #((insert (pickNext hN S σ) S) \ (insert (pickNext hN S' σ) S')) ≤ 1 := by
  have hne := pickNext_filter_nonempty hS σ
  have hne' := pickNext_filter_nonempty hS' σ
  let P := Finset.univ.filter fun j : Fin N ↦ σ j ∉ S
  let P' := Finset.univ.filter fun j : Fin N ↦ σ j ∉ S'
  let j := P.min' hne
  let j' := P'.min' hne'
  have hx_eq : pickNext hN S σ = σ j := by dsimp only [pickNext, P, j]; split_ifs; rfl
  have hx'_eq : pickNext hN S' σ = σ j' := by dsimp only [pickNext, P', j']; split_ifs; rfl
  have hx_notS : σ j ∉ S := (Finset.mem_filter.mp (Finset.min'_mem P hne)).2
  have hx'_notS' : σ j' ∉ S' := (Finset.mem_filter.mp (Finset.min'_mem P' hne')).2
  rw [hx_eq, hx'_eq]
  rcases le_or_gt j j' with hle | hgt
  · refine (Finset.card_le_card fun z hz ↦ ?_).trans h1
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, not_or] at hz
    rcases hz with ⟨rfl | hzS, hne1, hnotS'⟩
    · exfalso; rcases eq_or_lt_of_le hle with heq_jj | hlt
      · rw [heq_jj] at hne1; exact hne1 rfl
      · have := Finset.min'_le P' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnotS'⟩); omega
    · exact Finset.mem_sdiff.mpr ⟨hzS, hnotS'⟩
  · have hx'_mem_S : σ j' ∈ S := by
      by_contra hnot
      have := Finset.min'_le P j' (Finset.mem_filter.mpr ⟨Finset.mem_univ j', hnot⟩); omega
    have hS_sub : S ⊆ insert (σ j') S' := fun z hzS ↦ by
      by_cases hzS' : z ∈ S'
      · exact Finset.mem_insert_of_mem hzS'
      · by_cases hzeq : z = σ j'
        · exact hzeq ▸ Finset.mem_insert_self _ _
        · exfalso
          have h2' : 2 ≤ #(S \ S') := Finset.one_lt_card.mpr ⟨z,
            Finset.mem_sdiff.mpr ⟨hzS, hzS'⟩, σ j',
            Finset.mem_sdiff.mpr ⟨hx'_mem_S, hx'_notS'⟩, hzeq⟩
          omega
    have hsub1 : (insert (σ j) S) \ (insert (σ j') S') ⊆ {σ j} := fun z hz ↦ by
      rw [Finset.mem_sdiff, Finset.mem_insert] at hz
      rcases hz with ⟨rfl | hzS, hnot⟩
      · exact Finset.mem_singleton_self _
      · exact (hnot (hS_sub hzS)).elim
    exact (Finset.card_le_card hsub1).trans (by simp)

lemma pickNext_step_sdiff {N : ℕ} (hN : 0 < N) {S S' : Finset (Fin N)} (hS : #S < N) (hS' : #S' < N)
    (h1 : #(S \ S') ≤ 1) (h2 : #(S' \ S) ≤ 1) (σ : Equiv.Perm (Fin N)) :
    #((insert (pickNext hN S σ) S) \ (insert (pickNext hN S' σ) S')) ≤ 1 ∧
      #((insert (pickNext hN S' σ) S') \ (insert (pickNext hN S σ) S)) ≤ 1 :=
  ⟨pickNext_step_sdiff_one hN hS hS' h1 h2 σ, pickNext_step_sdiff_one hN hS' hS h2 h1 σ⟩

/-- Iterative prefix construction of `m` distinct vertices from a sequence of permutations. -/
def seqSampleAux {N : ℕ} (hN : 0 < N) (π : ℕ → Equiv.Perm (Fin N)) :
    ℕ → Finset (Fin N) × (ℕ → Fin N)
  | 0 => (∅, fun _ ↦ ⟨0, hN⟩)
  | m + 1 =>
      let prev := seqSampleAux hN π m
      let x := pickNext hN prev.1 (π m)
      (insert x prev.1, Function.update prev.2 m x)

/-- Base case unfolding of `seqSampleAux`. -/
@[simp]
lemma seqSampleAux_zero {N : ℕ} (hN : 0 < N) (π : ℕ → Equiv.Perm (Fin N)) :
    seqSampleAux hN π 0 = (∅, fun _ ↦ ⟨0, hN⟩) := rfl

/-- Step unfolding of `seqSampleAux`. -/
lemma seqSampleAux_succ {N : ℕ} (hN : 0 < N) (π : ℕ → Equiv.Perm (Fin N)) (m : ℕ) :
    seqSampleAux hN π (m + 1) =
      let prev := seqSampleAux hN π m
      let x := pickNext hN prev.1 (π m)
      (insert x prev.1, Function.update prev.2 m x) := rfl

lemma card_seqSampleAux_fst {N : ℕ} (hN : 0 < N) (π : ℕ → Equiv.Perm (Fin N)) {m : ℕ} (hm : m ≤ N) :
    #(seqSampleAux hN π m).1 = m := by
  induction m with
  | zero => simp [seqSampleAux]
  | succ m ih =>
      have hcard := ih (by omega)
      dsimp only [seqSampleAux]
      rw [Finset.card_insert_of_notMem (pickNext_notMem hN (by omega) (π m)), hcard]

lemma seqSampleAux_snd_eq_of_le {N : ℕ} (hN : 0 < N) (π : ℕ → Equiv.Perm (Fin N))
    {r m m' : ℕ} (hrm : r < m) (hmm' : m ≤ m') :
    (seqSampleAux hN π m').2 r = (seqSampleAux hN π m).2 r := by
  induction m', hmm' using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
      dsimp only [seqSampleAux]; rw [Function.update_of_ne (show r ≠ k by omega), ih]

lemma seqSampleAux_fst_eq_image {N : ℕ} (hN : 0 < N) (π : ℕ → Equiv.Perm (Fin N)) (m : ℕ) :
    (seqSampleAux hN π m).1 = (Finset.range m).image (seqSampleAux hN π m).2 := by
  induction m with
  | zero => simp [seqSampleAux]
  | succ m ih =>
      dsimp only [seqSampleAux]
      rw [Finset.range_add_one, Finset.image_insert, Function.update_self, ih]; congr 1
      exact Finset.image_congr fun r hr ↦ by rw [Function.update_of_ne (Finset.mem_range.mp hr).ne]

lemma seqSampleAux_snd_injOn {N : ℕ} (hN : 0 < N) (π : ℕ → Equiv.Perm (Fin N))
    {m : ℕ} (hm : m ≤ N) : Set.InjOn (seqSampleAux hN π m).2 {r : ℕ | r < m} := by
  intro r₁ hr₁ r₂ hr₂ hEq
  wlog hle : r₁ ≤ r₂ generalizing r₁ r₂
  · exact (this hr₂ hr₁ hEq.symm (by omega)).symm
  have hr₁' : r₁ < m := hr₁
  have hr₂' : r₂ < m := hr₂
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · exfalso
    have hmem : (seqSampleAux hN π r₂).2 r₁ ∈ (seqSampleAux hN π r₂).1 := by
      rw [seqSampleAux_fst_eq_image]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hlt)
    have hnotMem := pickNext_notMem hN (S := (seqSampleAux hN π r₂).1)
      (by rw [card_seqSampleAux_fst hN π (by omega)]; omega) (π r₂)
    have h1 := seqSampleAux_snd_eq_of_le hN π hlt (show r₂ ≤ m by omega)
    have h2 : (seqSampleAux hN π m).2 r₂ = pickNext hN (seqSampleAux hN π r₂).1 (π r₂) := by
      simpa [seqSampleAux] using
        seqSampleAux_snd_eq_of_le hN π (Nat.lt_add_one r₂) (show r₂ + 1 ≤ m by omega)
    rw [← h1, hEq, h2] at hmem; exact hnotMem hmem

lemma seqSampleAux_equivariant {N : ℕ} (hN : 0 < N)
    {π₁ π₂ : ℕ → Equiv.Perm (Fin N)} (τ : Equiv.Perm (Fin N)) (m : ℕ)
    (hπ : ∀ r < m, π₁ r = τ * π₂ r) :
    (seqSampleAux hN π₁ m).1 = (seqSampleAux hN π₂ m).1.map τ.toEmbedding ∧
      ∀ r < m, (seqSampleAux hN π₁ m).2 r = τ ((seqSampleAux hN π₂ m).2 r) := by
  induction m with
  | zero => simp [seqSampleAux]
  | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih fun r hr ↦ hπ r (Nat.lt_succ_of_lt hr)
      dsimp only [seqSampleAux]; rw [ih1, hπ m (Nat.lt_succ_self m), pickNext_equivariant]
      refine ⟨by ext v; simp, fun r hr ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · rw [Function.update_of_ne hlt.ne, Function.update_of_ne hlt.ne, ih2 r hlt]
      · simp

lemma seqSampleAux_step_sdiff {N : ℕ} (hN : 0 < N) {π π' : ℕ → Equiv.Perm (Fin N)} {i₀ : ℕ}
    (hdiff : ∀ r ≠ i₀, π r = π' r) {m : ℕ} (hm : m ≤ N) :
    (m ≤ i₀ → (seqSampleAux hN π m).1 = (seqSampleAux hN π' m).1) ∧
      #((seqSampleAux hN π m).1 \ (seqSampleAux hN π' m).1) ≤ 1 ∧
      #((seqSampleAux hN π' m).1 \ (seqSampleAux hN π m).1) ≤ 1 := by
  induction m with
  | zero => simp [seqSampleAux]
  | succ m ih =>
      obtain ⟨ih_eq, ih1, ih2⟩ := ih (by omega)
      dsimp only [seqSampleAux]
      refine ⟨fun hle ↦ by rw [ih_eq (by omega), hdiff m (by omega)], ?_⟩
      by_cases hmi : m = i₀
      · subst hmi; rw [ih_eq le_rfl]
        have hsub : ∀ x y : Fin N,
            (insert x (seqSampleAux hN π' m).1) \ (insert y (seqSampleAux hN π' m).1) ⊆ {x} :=
          fun x y z hz ↦ by
            rw [Finset.mem_sdiff, Finset.mem_insert] at hz
            rcases hz with ⟨rfl | hzS, hnot⟩
            · exact Finset.mem_singleton_self _
            · exact (hnot (Finset.mem_insert_of_mem hzS)).elim
        exact ⟨(Finset.card_le_card (hsub _ _)).trans (by simp),
          (Finset.card_le_card (hsub _ _)).trans (by simp)⟩
      · rw [hdiff m hmi]
        exact pickNext_step_sdiff hN (by rw [card_seqSampleAux_fst hN π (by omega)]; omega)
          (by rw [card_seqSampleAux_fst hN π' (by omega)]; omega) ih1 ih2 (π' m)

/-- Extend a finite tuple `π : Fin n → Equiv.Perm (Fin N)` by `1` on indices `≥ n`. -/
def extPermSeq {n N : ℕ} (π : Fin n → Equiv.Perm (Fin N)) (r : ℕ) : Equiv.Perm (Fin N) :=
  if hr : r < n then π ⟨r, hr⟩ else 1

/-- Pointwise evaluation of `extPermSeq`. -/
lemma extPermSeq_apply {n N : ℕ} (π : Fin n → Equiv.Perm (Fin N)) (r : ℕ) :
    extPermSeq π r = if hr : r < n then π ⟨r, hr⟩ else 1 := rfl

/-- Sequential random permutation sampling of `n` vertices from `Fin N`. -/
def seqSample {n N : ℕ} (hnN : n ≤ N) (π : Fin n → Equiv.Perm (Fin N)) (i : Fin n) : Fin N :=
  (seqSampleAux (lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le i.isLt hnN)) (extPermSeq π) n).2 i.1

/-- Sequential random permutation sampling bundled as an embedding `Fin n ↪ Fin N` for `n ≤ N`. -/
def seqSampleEmbed {n N : ℕ} (hnN : n ≤ N) (π : Fin n → Equiv.Perm (Fin N)) : Fin n ↪ Fin N where
  toFun := seqSample hnN π
  inj' i₁ i₂ hEq := Fin.ext (seqSampleAux_snd_injOn _ (extPermSeq π) hnN i₁.isLt i₂.isLt hEq)

lemma univ_map_seqSampleEmbed {n N : ℕ} (hN : 0 < N) (hnN : n ≤ N)
    (π : Fin n → Equiv.Perm (Fin N)) : (Finset.univ : Finset (Fin n)).map (seqSampleEmbed hnN π) =
      (seqSampleAux hN (extPermSeq π) n).1 := by
  rw [seqSampleAux_fst_eq_image]
  ext v; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.isLt, hi⟩, fun ⟨r, hr, hEq⟩ ↦ ⟨⟨r, hr⟩, hEq⟩⟩

/-- **1-step coupling bounded-difference property**: changing a single permutation coordinate
`π i₀ ↦ π' i₀` changes the sampled `n`-vertex image set by at most one element in each direction.
-/
theorem seqSampleEmbed_step_sdiff {n N : ℕ} (hnN : n ≤ N)
    {π π' : Fin n → Equiv.Perm (Fin N)} {i₀ : Fin n} (hdiff : ∀ l ≠ i₀, π l = π' l) :
    #((Finset.univ.map (seqSampleEmbed hnN π)) \ (Finset.univ.map (seqSampleEmbed hnN π'))) ≤ 1 ∧
      #((Finset.univ.map (seqSampleEmbed hnN π')) \
        (Finset.univ.map (seqSampleEmbed hnN π))) ≤ 1 := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le i₀.isLt hnN)
  rw [univ_map_seqSampleEmbed hN, univ_map_seqSampleEmbed hN]
  have hdiff' : ∀ r ≠ i₀.1, extPermSeq π r = extPermSeq π' r := fun r hr ↦ by
    dsimp only [extPermSeq]; split_ifs with hlt
    · exact hdiff ⟨r, hlt⟩ (fun h ↦ hr (congrArg Fin.val h))
    · rfl
  exact ⟨(seqSampleAux_step_sdiff hN hdiff' hnN).2.1, (seqSampleAux_step_sdiff hN hdiff' hnN).2.2⟩

lemma seqSampleEmbed_equivariant {n N : ℕ} (hnN : n ≤ N) (π : Fin n → Equiv.Perm (Fin N))
    (τ : Equiv.Perm (Fin N)) :
    seqSampleEmbed hnN (fun i ↦ τ * π i) = (seqSampleEmbed hnN π).trans τ.toEmbedding :=
  DFunLike.ext _ _ fun i ↦ by
    dsimp only [seqSampleEmbed, seqSample, Function.Embedding.coeFn_mk,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    exact (seqSampleAux_equivariant _ τ n fun r hr ↦ by simp [extPermSeq, hr]).2 i.1 i.isLt

/-- **Exact pushforward theorem**: sequential random permutation sampling pushes the i.i.d.
product uniform measure on `Fin n → Equiv.Perm (Fin N)` forward to the uniform distribution on
`Fin n ↪ Fin N`. -/
theorem map_seqSampleEmbed_permPiMeasure {n N : ℕ} (hnN : n ≤ N) :
    Measure.map (seqSampleEmbed hnN) (permPiMeasure n N) = uniformEmbedMeasure n N := by
  rw [permPiMeasure_eq_uniformOfFinset, uniformEmbedMeasure]
  refine map_uniformOfFinset_of_const_fiber Finset.univ_nonempty
    ⟨Fin.castLEEmb hnN, Finset.mem_univ _⟩ _ (fun _ _ ↦ Finset.mem_univ _) (fun φ₁ _ φ₂ _ ↦ ?_)
  obtain ⟨τ, hτ⟩ := exists_perm_embedding_eq φ₁ φ₂
  have htrans : φ₁.trans τ.toEmbedding = φ₂ := DFunLike.ext _ _ hτ
  refine Finset.card_bij (fun π _ i ↦ τ * π i)
    (fun π hπ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [seqSampleEmbed_equivariant hnN π τ, (Finset.mem_filter.mp hπ).2, htrans]⟩)
    (fun _ _ _ _ hEq ↦ funext fun i ↦ mul_left_cancel (congrFun hEq i))
    (fun π' hπ' ↦ ⟨fun i ↦ τ⁻¹ * π' i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      funext fun i ↦ mul_inv_cancel_left τ (π' i)⟩)
  have heq := seqSampleEmbed_equivariant hnN (fun i ↦ τ⁻¹ * π' i) τ
  rw [show (fun i ↦ τ * (τ⁻¹ * π' i)) = π' from funext fun i ↦ mul_inv_cancel_left τ (π' i),
    (Finset.mem_filter.mp hπ').2, ← htrans] at heq
  exact DFunLike.ext _ _ fun i ↦ τ.injective (DFunLike.congr_fun heq.symm i)

lemma map_univ_image_uniformEmbedMeasure {n N : ℕ} (hnN : n ≤ N) :
    Measure.map (fun φ : Fin n ↪ Fin N ↦ Finset.univ.map φ) (uniformEmbedMeasure n N) =
      Measure.uniformOfFinset ((Finset.univ : Finset (Fin N)).powersetCard n) := by
  have hne_pow : ((Finset.univ : Finset (Fin N)).powersetCard n).Nonempty := Finset.card_pos.mp
    (by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; exact Nat.choose_pos hnN)
  refine map_uniformOfFinset_of_const_fiber ⟨Fin.castLEEmb hnN, Finset.mem_univ _⟩ hne_pow _
    (fun φ _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩) (fun U₁ hU₁ U₂ hU₂ ↦ ?_)
  obtain ⟨τ, _, hUmap⟩ := exists_perm_fixing_subset (m := n) ∅ U₁ U₂
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    (Finset.mem_powersetCard.mp hU₁).2 (Finset.mem_powersetCard.mp hU₂).2
  refine Finset.card_bij (fun φ _ ↦ φ.trans τ.toEmbedding)
    (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hm : Finset.univ.map (φ.trans τ.toEmbedding) =
          (Finset.univ.map φ).map τ.toEmbedding := by ext v; simp [Equiv.eq_symm_apply]
      rw [hm, (Finset.mem_filter.mp hφ).2, hUmap]⟩)
    (fun _ _ _ _ hEq ↦ DFunLike.ext _ _ fun i ↦ τ.injective (DFunLike.congr_fun hEq i))
    (fun ψ hψ ↦ ⟨ψ.trans τ.symm.toEmbedding, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hm : Finset.univ.map (ψ.trans τ.symm.toEmbedding) =
          (Finset.univ.map ψ).map τ.symm.toEmbedding := by ext v; simp [Equiv.symm_apply_eq]
      rw [hm, (Finset.mem_filter.mp hψ).2, ← hUmap]; ext v; simp⟩,
      DFunLike.ext _ _ fun i ↦ by simp⟩)

end SequentialSampling

end Papers.arxiv_2302_08123
