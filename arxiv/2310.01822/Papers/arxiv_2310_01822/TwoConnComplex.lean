module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Conlon, Simón Piga, Bjarne Schülke,
   "Simplicial Tur\'an problems", arXiv:2310.01822, https://arxiv.org/abs/2310.01822. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01822.AugmentedThreeGraphs
public import Papers.arxiv_2310_01822.Defs

import PaperLib.Combinatorics.BlockDesign.SteinerTripleExistence
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `3`-Uniform Diamond Hypergraph and the `2`-Connected Vertex Complex

Asymptotic Turán bounds for the `3`-uniform diamond hypergraph `diamond3Graph` and the
`5`-vertex `2`-connected simplicial complex `twoConnComplex`, together with a Steiner triple system
joint non-vacuity witness for `theorem_augmentedThreeGraph`, for Conlon, Piga, and Schülke's
*Simplicial Turán problems* (`arXiv:2310.01822`), formalized under standard Lean axioms.

## Main declarations

- `extremalNumber_diamond3Graph_le`, `extremalNumber_diamond3Graph_ge_of_sts`: upper and Bose
  Steiner triple system lower bounds on `\mathrm{ex}^{(3)}(n, \mathrm{diamond3Graph})`.
- `twoConnComplex_lower_bound`, `twoConnComplex_upper_bound`, `corollary_twoConnComplex`:
  asymptotic extremal number `\mathrm{ex}(n, \mathrm{twoConnComplex}) = (4 / 3 \pm \varepsilon)
  \binom{n}{2}`.
- `stsTwoDimComplex`, `augmentedThreeGraph_nonvacuity_sts`: concrete `2`-dimensional Steiner triple
  system simplicial complexes jointly inhabiting all hypotheses of `theorem_augmentedThreeGraph`.

## Source correspondence

`main.tex`: Section 1 and Section 4.

## Formalization Notes

None.
-/

public section

open Finset
open TauCeti (UniformHypergraph)

namespace Papers.arxiv_2310_01822

/-! ### 1. Arithmetic and Small-Vector Helpers -/

private lemma vec4_inj {V : Type*} {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma vec5_inj {V : Type*} {a b c d e : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) : Function.Injective ![a, b, c, d, e] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

private lemma extremalNumber_three_eq_zero_of_all_embeds {W : Type*}
    {F : UniformHypergraph 3 W} {k : ℕ}
    (hall : ∀ H : UniformHypergraph 3 (Fin k), F.Embeds H) :
    UniformHypergraph.extremalNumber 3 k F = 0 := by
  have hemp : {m : ℕ | ∃ H : UniformHypergraph 3 (Fin k), ¬ F.Embeds H ∧ #H.edges = m} = ∅ := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    exact fun H hH _ ↦ hH (hall H)
  rw [UniformHypergraph.extremalNumber_def, hemp, csSup_empty, Nat.bot_eq_zero]

private lemma maxPairDegree_eq_zero_of_forall_card_lt {n i : ℕ} (hn : 2 ≤ n)
    {H : SimplicialComplex (Fin n)} (hle : ∀ e ∈ H.faces, #e < i) :
    H.maxPairDegree i = 0 := by
  obtain ⟨x, y, _, hEq⟩ := H.exists_pair_uniformDegree_eq_maxPairDegree i (by simpa using hn)
  rw [← hEq]; apply Nat.le_zero.mp
  refine (H.uniformDegree_le_layerCount i {x, y}).trans ?_
  rw [SimplicialComplex.layerCount_def, Nat.le_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro e he hc; exact absurd (hle e he) (by omega)

private lemma sum_Ioc_cast (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ioc a b, (k : ℝ) = ((b : ℝ) * ((b : ℝ) + 1) - (a : ℝ) * ((a : ℝ) + 1)) / 2 := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [show Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega, Finset.sum_insert (by simp), ih]
    push_cast; ring

private lemma choose_two_real_eq {n : ℕ} (hn : 1 ≤ n) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hnat : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hcast : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have := congrArg (Nat.cast : ℕ → ℝ) hnat; push_cast [hn] at this; linarith
  linarith

private lemma const_mul_add_lt_eps_choose_two {n : ℕ} (hn4 : 4 ≤ n) {a b ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε) (hlt : 4 * a + 4 * b < ε * (n : ℝ)) :
    a * (n : ℝ) + b < ε * (n.choose 2 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hch2 := choose_two_real_eq (n := n) (by omega)
  have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have h1 : (n : ℝ) ≤ 4 * ((n.choose 2 : ℝ) / (n : ℝ)) := by
    rw [hch2]; field_simp [hn_pos.ne']; nlinarith
  have h2 : (1 : ℝ) ≤ 4 * ((n.choose 2 : ℝ) / (n : ℝ)) := by linarith
  have hpos : 0 < (n.choose 2 : ℝ) / (n : ℝ) := by linarith
  have hmul := mul_lt_mul_of_pos_right hlt hpos
  rw [show (ε * (n : ℝ)) * ((n.choose 2 : ℝ) / (n : ℝ)) = ε * (n.choose 2 : ℝ) by
    field_simp [hn_pos.ne']] at hmul
  nlinarith

private lemma edgeCount_univ_induce_eq {n : ℕ} (H : SimplicialComplex (Fin n)) :
    (H.induce Finset.univ).edgeCount = H.edgeCount := by
  rw [SimplicialComplex.edgeCount_induce_eq, SimplicialComplex.edgeCount_def]; congr 1; ext e; simp

/-! ### 2. Diamond `3`-Graph Turán Bounds and `twoConnComplex` Asymptotics -/

/-- Double-counting upper bound on the `3`-uniform Turán number of `diamond3Graph`:
`\mathrm{ex}^{(3)}(n, \mathrm{diamond3Graph}) \le \binom{n}{2} / 3`. -/
theorem extremalNumber_diamond3Graph_le (n : ℕ) :
    UniformHypergraph.extremalNumber 3 n diamond3Graph ≤ n.choose 2 / 3 := by
  classical
  by_cases hne : ∃ G : UniformHypergraph 3 (Fin n), ¬ diamond3Graph.Embeds G
  · obtain ⟨G, hGfree, hGcard⟩ :=
      UniformHypergraph.exists_not_embeds_card_edges_eq_extremalNumber hne
    have hcod : ∀ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, G.codegree p ≤ 1 := by
      intro p hp
      rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2 with ⟨x, y, hxy, rfl⟩
      by_contra! hge2; rw [UniformHypergraph.codegree_def] at hge2
      obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hge2
      rcases Finset.mem_filter.mp he₁ with ⟨he₁G, hsub₁⟩
      rcases Finset.mem_filter.mp he₂ with ⟨he₂G, hsub₂⟩
      obtain ⟨z₁, hz₁⟩ := Finset.card_eq_one.mp (by
        rw [Finset.card_sdiff_of_subset hsub₁, G.edge_card e₁ he₁G, Finset.card_pair hxy])
      obtain ⟨z₂, hz₂⟩ := Finset.card_eq_one.mp (by
        rw [Finset.card_sdiff_of_subset hsub₂, G.edge_card e₂ he₂G, Finset.card_pair hxy])
      have he₁_eq : e₁ = {z₁, x, y} := by
        have := Finset.sdiff_union_of_subset hsub₁; rw [hz₁] at this
        rw [← this]; ext w; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      have he₂_eq : e₂ = {x, y, z₂} := by
        have := Finset.sdiff_union_of_subset hsub₂; rw [hz₂] at this
        rw [← this]; ext w; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
        tauto
      have hz₁_ne : z₁ ≠ x ∧ z₁ ≠ y := by
        have h := (Finset.mem_sdiff.mp (hz₁ ▸ Finset.mem_singleton_self z₁)).2
        simpa [not_or] using h
      have hz₂_ne : z₂ ≠ x ∧ z₂ ≠ y := by
        have h := (Finset.mem_sdiff.mp (hz₂ ▸ Finset.mem_singleton_self z₂)).2
        simpa [not_or] using h
      have hz₁₂ : z₁ ≠ z₂ := fun hEq ↦ hne (by rw [he₁_eq, he₂_eq, hEq]; ext w; simp; tauto)
      refine hGfree (UniformHypergraph.embeds_iff.mpr ⟨![z₁, x, y, z₂],
        UniformHypergraph.isEmbed_iff.mpr
          ⟨vec4_inj hz₁_ne.1 hz₁_ne.2 hz₁₂ hxy hz₂_ne.1.symm hz₂_ne.2.symm,
            UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩)
      rcases (by revert e he; decide : e = {0, 1, 2} ∨ e = {1, 2, 3}) with rfl | rfl
      · simpa [Finset.image_insert, he₁_eq] using he₁G
      · simpa [Finset.image_insert, he₂_eq] using he₂G
    have hdc1 : ∑ e ∈ G.edges, #(e.powersetCard 2) = 3 * #G.edges := by
      have hc : ∀ e ∈ G.edges, #(e.powersetCard 2) = 3 := fun e he ↦ by
        rw [Finset.card_powersetCard, G.edge_card e he]; decide
      rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, mul_comm]
    have hdc2 : ∑ e ∈ G.edges, #(e.powersetCard 2) =
        ∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, G.codegree p := by
      have hlhs : ∑ e ∈ G.edges, #(e.powersetCard 2) =
          ∑ e ∈ G.edges, ∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
            (if p ⊆ e then 1 else 0) :=
        Finset.sum_congr rfl fun e _ ↦ by
          rw [← Finset.card_filter]; congr 1; ext p
          simp only [Finset.mem_powersetCard, Finset.mem_filter]
          exact ⟨fun ⟨hs, hc⟩ ↦ ⟨⟨Finset.subset_univ _, hc⟩, hs⟩, fun ⟨⟨_, hc⟩, hs⟩ ↦ ⟨hs, hc⟩⟩
      rw [hlhs, Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ by
        rw [UniformHypergraph.codegree_def, Finset.card_filter]
    have hmul3 : 3 * #G.edges ≤ n.choose 2 := by
      rw [← hdc1, hdc2]
      exact (Finset.sum_le_sum hcod).trans (by
        rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin])
    rw [← hGcard]; exact Nat.le_div_iff_mul_le (by decide) |>.mpr (by linarith)
  · rw [extremalNumber_three_eq_zero_of_all_embeds fun G ↦ by by_contra h; exact hne ⟨G, h⟩]
    exact Nat.zero_le _

/-- Bose Steiner triple system lower bound on the `3`-uniform Turán number of `diamond3Graph` for
`n ≥ 9`: `((n - 5) * (n - 6)) / 6 ≤ \mathrm{ex}^{(3)}(n, \mathrm{diamond3Graph})`. -/
theorem extremalNumber_diamond3Graph_ge_of_sts {n : ℕ} (hn : 9 ≤ n) :
    ((n - 5) * (n - 6)) / 6 ≤ UniformHypergraph.extremalNumber 3 n diamond3Graph := by
  let m : ℕ := 6 * ((n - 3) / 6) + 3
  have hm_mod : m % 6 = 3 := by dsimp [m]; omega
  obtain ⟨blocks, hSTS⟩ := SteinerTriple.exists_isSteinerTriple_fin_of_mod_six_eq_three hm_mod
  let emb : Fin m ↪ Fin n := Fin.castLEEmb (by dsimp [m]; omega)
  let G : UniformHypergraph 3 (Fin n) :=
    { edges := blocks.image (Finset.map emb)
      edge_card := fun e he ↦ by
        rcases Finset.mem_image.mp he with ⟨B, hB, rfl⟩
        rw [Finset.card_map, hSTS.card_eq_three B hB] }
  have hGfree : ¬ diamond3Graph.Embeds G := by
    rw [UniformHypergraph.embeds_iff]; rintro ⟨f, hf⟩
    rcases UniformHypergraph.isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    have he1 : ({f 0, f 1, f 2} : Finset (Fin n)) ∈ G.edges := by
      simpa [Finset.image_insert] using
        hfhom.image_mem (by decide : ({0, 1, 2} : Finset (Fin 4)) ∈ _)
    have he2 : ({f 1, f 2, f 3} : Finset (Fin n)) ∈ G.edges := by
      simpa [Finset.image_insert] using
        hfhom.image_mem (by decide : ({1, 2, 3} : Finset (Fin 4)) ∈ _)
    rcases Finset.mem_image.mp he1 with ⟨B₁, hB₁, hB₁_eq⟩
    rcases Finset.mem_image.mp he2 with ⟨B₂, hB₂, hB₂_eq⟩
    obtain ⟨u₁, hu₁, hu₁_eq⟩ := Finset.mem_map.mp (hB₁_eq ▸ by simp : f 1 ∈ B₁.map emb)
    obtain ⟨v₁, hv₁, hv₁_eq⟩ := Finset.mem_map.mp (hB₁_eq ▸ by simp : f 2 ∈ B₁.map emb)
    have hu₂ : u₁ ∈ B₂ := by
      rcases Finset.mem_map.mp (hB₂_eq ▸ by simp : f 1 ∈ B₂.map emb) with ⟨w, hw, hw_eq⟩
      rwa [emb.injective (hw_eq.trans hu₁_eq.symm)] at hw
    have hv₂ : v₁ ∈ B₂ := by
      rcases Finset.mem_map.mp (hB₂_eq ▸ by simp : f 2 ∈ B₂.map emb) with ⟨w, hw, hw_eq⟩
      rwa [emb.injective (hw_eq.trans hv₁_eq.symm)] at hw
    have huv : u₁ ≠ v₁ := fun h ↦ Fin.ne_of_lt (by decide : (1 : Fin 4) < 2)
      (hfinj (hu₁_eq.symm.trans ((congrArg emb h).trans hv₁_eq)))
    have h03 : f 0 ∈ ({f 1, f 2, f 3} : Finset (Fin n)) := by
      have : f 0 ∈ B₁.map emb := hB₁_eq ▸ by simp
      rwa [SteinerTriple.eq_of_mem_of_mem hB₁ hB₂ huv hu₁ hv₁ hu₂ hv₂, hB₂_eq] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at h03
    rcases h03 with h | h | h <;> exact absurd (hfinj h) (by decide)
  have hcard_G : #G.edges = #blocks :=
    Finset.card_image_of_injective _ (Finset.mapEmbedding emb).injective
  have hex := UniformHypergraph.card_edges_le_extremalNumber hGfree
  rw [Fintype.card_fin, hcard_G,
    show #blocks = m.choose 2 / 3 by simpa using SteinerTriple.card_blocks blocks,
    Nat.choose_two_right, Nat.div_div_eq_div_mul] at hex
  exact (Nat.div_le_div_right (Nat.mul_le_mul (by dsimp [m]; omega) (by omega))).trans hex

/-- Asymptotic lower bound for `SimplicialComplex.extremalNumber n twoConnComplex`. -/
theorem twoConnComplex_lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ((4 / 3 : ℝ) - ε) * (n.choose 2 : ℝ) ≤
        (SimplicialComplex.extremalNumber n twoConnComplex : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (12 / ε)
  refine ⟨max M 9, fun n hn ↦ ?_⟩
  have hn9 : 9 ≤ n := le_trans (le_max_right _ _) hn
  have hnM : M ≤ n := le_trans (le_max_left _ _) hn
  have hdim : twoConnComplex.dim = 2 :=
    SimplicialComplex.hasDim_iff_dim_eq.mp ⟨⟨{0, 1, 2}, by decide⟩, by decide⟩
  have hobs := observation_lowerBound (F := twoConnComplex) (k := 3) hdim n
  have hlayer_le : UniformHypergraph.extremalNumber 3 n diamond3Graph ≤
      UniformHypergraph.extremalNumber 3 n (twoConnComplex.layer 3) :=
    extremalNumber_three_mono_left (UniformHypergraph.embeds_iff.mpr ⟨Fin.castSucc,
      UniformHypergraph.isEmbed_iff.mpr ⟨Fin.castSucc_injective _,
        UniformHypergraph.isHom_iff.mpr fun e he ↦ (by revert e he; decide :
          ∀ e ∈ diamond3Graph.edges,
            e.image Fin.castSucc ∈ (twoConnComplex.layer 3).edges) e he⟩⟩) n
  have hsts := extremalNumber_diamond3Graph_ge_of_sts hn9
  have hsum_range : ∑ i ∈ Finset.range 3, n.choose i = 1 + n + n.choose 2 := by
    simp [Finset.sum_range_succ, add_assoc]
  have hsts_real : ((n : ℝ) - 5) * ((n : ℝ) - 6) / 6 - 1 ≤
      (((n - 5) * (n - 6) / 6 : ℕ) : ℝ) := by
    have hcast : (((n - 5) * (n - 6) : ℕ) : ℝ) ≤
        6 * (((n - 5) * (n - 6) / 6 : ℕ) : ℝ) + 5 := by exact_mod_cast (by omega :
          (n - 5) * (n - 6) ≤ 6 * ((n - 5) * (n - 6) / 6) + 5)
    push_cast [show 6 ≤ n by omega, show 5 ≤ n by omega] at hcast; linarith
  have hreal_lb : ((n : ℝ) - 5) * ((n : ℝ) - 6) / 6 + (n : ℝ) + (n.choose 2 : ℝ) ≤
      (SimplicialComplex.extremalNumber n twoConnComplex : ℝ) := by
    have h1 : ((((n - 5) * (n - 6)) / 6 + 1 + n + n.choose 2 : ℕ) : ℝ) ≤
        (SimplicialComplex.extremalNumber n twoConnComplex : ℝ) := by exact_mod_cast (by omega :
          ((n - 5) * (n - 6)) / 6 + 1 + n + n.choose 2 ≤
            SimplicialComplex.extremalNumber n twoConnComplex)
    push_cast at h1; linarith
  have hch2 := choose_two_real_eq (n := n) (by omega)
  have hn9R : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn9
  have hlt : 4 * (3 : ℝ) + 4 * (0 : ℝ) < ε * (n : ℝ) := by
    have := ((div_lt_iff₀ hε).mp (lt_of_lt_of_le hM (Nat.cast_le.mpr hnM))).trans_eq (mul_comm _ _)
    linarith
  have hlt2 := const_mul_add_lt_eps_choose_two (by omega : 4 ≤ n) (by norm_num) le_rfl hε hlt
  linarith [show (4 / 3 : ℝ) * (n.choose 2 : ℝ) -
      (((n : ℝ) - 5) * ((n : ℝ) - 6) / 6 + (n : ℝ) + (n.choose 2 : ℝ)) ≤ 3 * (n : ℝ) by
    rw [hch2]; linarith]

/-- Asymptotic upper bound for `SimplicialComplex.extremalNumber n twoConnComplex`. -/
theorem twoConnComplex_upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (SimplicialComplex.extremalNumber n twoConnComplex : ℝ) ≤
        ((4 / 3 : ℝ) + ε) * (n.choose 2 : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (40 / ε)
  refine ⟨max M 4, fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hnM : M ≤ n := le_trans (le_max_left _ _) hn
  rw [SimplicialComplex.extremalNumber_def]
  have hneS : {m : ℕ | ∃ H : SimplicialComplex (Fin n),
      ¬ twoConnComplex.Embeds H ∧ H.edgeCount = m}.Nonempty :=
    ⟨0, SimplicialComplex.emptySimplicialComplex (Fin n),
      SimplicialComplex.not_embeds_emptySimplicialComplex_of_nonempty
        ⟨{0, 1, 2}, SimplicialComplex.mem_ofGenerators_of_mem (by simp)⟩, rfl⟩
  obtain ⟨H, hHfree, hHcnt⟩ := Nat.sSup_mem hneS (SimplicialComplex.bddAbove_extremalNumber_set n _)
  rw [← hHcnt]
  have hfree : ¬ (augment3Graph diamond3Graph {1, 2}).Embeds H := fun h ↦
    hHfree ((embeds_twoConnComplex_iff_augment3Graph H).mpr h)
  have hno5 : ∀ e ∈ H.faces, #e ≤ 4 := fun e he ↦ by
    by_contra! hge5
    obtain ⟨s, hsSub, hsCard⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ #e)
    let eqv : Fin 5 ≃ s := (Fintype.equivFinOfCardEq (by simp [hsCard])).symm
    have hmem : ∀ g : Finset (Fin 5), g.image (Subtype.val ∘ eqv) ∈ H.faces := fun g ↦
      H.subset_mem (fun _ hx ↦ let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; hi ▸ hsSub (eqv i).2) he
    exact hHfree ((embeds_twoConnComplex_iff H).mpr ⟨Subtype.val ∘ eqv,
      Subtype.val_injective.comp eqv.injective,
      by simpa [Finset.image_insert] using hmem {0, 1, 2},
      by simpa [Finset.image_insert] using hmem {1, 2, 3},
      by simpa using hmem {1, 4}, by simpa using hmem {2, 4}⟩)
  have hdeg3 : H.maxPairDegree 3 ≤ 2 := by
    obtain ⟨x, y, hxy, hEq⟩ :=
      H.exists_pair_uniformDegree_eq_maxPairDegree 3 (by simpa using by omega)
    rw [← hEq]; by_contra! hge3
    let Z : Finset (Fin n) := ((Finset.univ.erase x).erase y).filter fun z ↦
      ({z, x, y} : Finset (Fin n)) ∈ H.faces
    have hsub : H.faces.filter (fun e ↦ {x, y} ⊆ e ∧ #e = 3) ⊆
        Z.image (fun z ↦ ({z, x, y} : Finset (Fin n))) := fun e he ↦ by
      rcases Finset.mem_filter.mp he with ⟨heH, hsub_xy, hcard3⟩
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by
        rw [Finset.card_sdiff_of_subset hsub_xy, hcard3, Finset.card_pair hxy])
      have hne_xy := (Finset.mem_sdiff.mp (hz ▸ Finset.mem_singleton_self z)).2
      have he_eq : e = {z, x, y} := by
        have := Finset.sdiff_union_of_subset hsub_xy; rw [hz] at this
        rw [← this]; ext w; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨by simp_all, Finset.mem_erase.mpr ⟨by simp_all, Finset.mem_univ z⟩⟩,
        he_eq ▸ heH⟩, he_eq.symm⟩
    have hZ_ge3 : 2 < #Z := by
      rw [SimplicialComplex.uniformDegree_def] at hge3
      exact hge3.trans_le ((Finset.card_le_card hsub).trans Finset.card_image_le)
    obtain ⟨z₁, hz₁, z₂, hz₂, z₃, hz₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hZ_ge3
    have hz_info : ∀ z ∈ Z, z ≠ x ∧ z ≠ y ∧ ({z, x, y} : Finset (Fin n)) ∈ H.faces := fun z hz ↦ by
      rcases Finset.mem_filter.mp hz with ⟨hz_er, hzH⟩
      exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hz_er).2).1,
        (Finset.mem_erase.mp hz_er).1, hzH⟩
    obtain ⟨h1x, h1y, h1H⟩ := hz_info z₁ hz₁
    obtain ⟨h2x, h2y, h2H⟩ := hz_info z₂ hz₂
    obtain ⟨h3x, h3y, h3H⟩ := hz_info z₃ hz₃
    exact hHfree ((embeds_twoConnComplex_iff H).mpr ⟨![z₁, x, y, z₂, z₃],
      vec5_inj h1x h1y h12 h13 hxy h2x.symm h3x.symm h2y.symm h3y.symm h23, h1H,
      by convert h2H using 1; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto,
      H.subset_mem (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto) h3H,
      H.subset_mem (fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto) h3H⟩)
  have hdeg4 : H.maxPairDegree 4 ≤ 1 := by
    obtain ⟨x, y, hxy, hEq⟩ :=
      H.exists_pair_uniformDegree_eq_maxPairDegree 4 (by simpa using by omega)
    rw [← hEq]; by_contra! hge2; rw [SimplicialComplex.uniformDegree_def] at hge2
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hge2
    rcases Finset.mem_filter.mp he₁ with ⟨he₁H, hsub₁, hc₁⟩
    rcases Finset.mem_filter.mp he₂ with ⟨he₂H, hsub₂, hc₂⟩
    let d₁ := e₁ \ {x, y}; let d₂ := e₂ \ {x, y}
    have hd₁ : #d₁ = 2 := by rw [Finset.card_sdiff_of_subset hsub₁, hc₁, Finset.card_pair hxy]
    have hd₂ : #d₂ = 2 := by rw [Finset.card_sdiff_of_subset hsub₂, hc₂, Finset.card_pair hxy]
    have hU_ge3 : 3 ≤ #(d₁ ∪ d₂) := by
      by_contra! hle2
      have h1 := Finset.eq_of_subset_of_card_le Finset.subset_union_left
        (by omega : #(d₁ ∪ d₂) ≤ #d₁)
      have h2 := Finset.eq_of_subset_of_card_le Finset.subset_union_right
        (by omega : #(d₁ ∪ d₂) ≤ #d₂)
      exact hne (by
        dsimp only [d₁, d₂] at h1 h2
        rw [← Finset.sdiff_union_of_subset hsub₁, ← Finset.sdiff_union_of_subset hsub₂, h1, ← h2])
    let U := d₁ ∪ d₂
    have hsub3 : U.image (fun z ↦ ({z, x, y} : Finset (Fin n))) ⊆
        H.faces.filter (fun e ↦ {x, y} ⊆ e ∧ #e = 3) := fun s hs ↦ by
      rcases Finset.mem_image.mp hs with ⟨z, hzU, rfl⟩
      have hz_nxy : z ∉ ({x, y} : Finset (Fin n)) := by
        rcases Finset.mem_union.mp hzU with h | h <;> exact (Finset.mem_sdiff.mp h).2
      have hz_face : ({z, x, y} : Finset (Fin n)) ∈ H.faces := by
        rcases Finset.mem_union.mp hzU with hz1 | hz2
        · exact H.subset_mem
            (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hz1).1, hsub₁⟩) he₁H
        · exact H.subset_mem
            (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hz2).1, hsub₂⟩) he₂H
      exact Finset.mem_filter.mpr ⟨hz_face, fun w hw ↦ Finset.mem_insert_of_mem hw,
        by rw [Finset.card_insert_of_notMem hz_nxy, Finset.card_pair hxy]⟩
    have hinjU : Set.InjOn (fun z ↦ ({z, x, y} : Finset (Fin n))) (U : Set (Fin n)) :=
      fun z₁ hz₁ z₂ hz₂ hEq ↦ by
        have hn1 : z₁ ∉ ({x, y} : Finset (Fin n)) := by
          rcases Finset.mem_union.mp hz₁ with h | h <;> exact (Finset.mem_sdiff.mp h).2
        have hmem : z₁ ∈ ({z₂, x, y} : Finset (Fin n)) := by
          change ({z₁, x, y} : Finset (Fin n)) = {z₂, x, y} at hEq
          rw [← hEq]; exact Finset.mem_insert_self z₁ _
        exact (Finset.mem_insert.mp hmem).resolve_right hn1
    have hdeg3_ge : 3 ≤ H.uniformDegree 3 {x, y} := by
      rw [SimplicialComplex.uniformDegree_def]
      refine hU_ge3.trans ((Finset.card_image_of_injOn hinjU).symm.trans_le ?_)
      exact Finset.card_le_card hsub3
    have hcontra := hdeg3_ge.trans (H.uniformDegree_pair_le_maxPairDegree 3 hxy)
    omega
  have hS : 1 + ∑ i ∈ Finset.Icc 2 n, (H.maxPairDegree (i + 1) : ℝ) / (i : ℝ) ≤ 7 / 3 := by
    rw [show Finset.Icc 2 n = insert 2 (insert 3 (Finset.Icc 4 n)) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hzero : ∑ i ∈ Finset.Icc 4 n, (H.maxPairDegree (i + 1) : ℝ) / (i : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hi4 : 4 ≤ i := (Finset.mem_Icc.mp hi).1
        rw [maxPairDegree_eq_zero_of_forall_card_lt (by omega)
          fun e he ↦ by have := hno5 e he; omega]; simp
    have h3 : (H.maxPairDegree 3 : ℝ) ≤ 2 := by exact_mod_cast hdeg3
    have h4 : (H.maxPairDegree 4 : ℝ) ≤ 1 := by exact_mod_cast hdeg4
    rw [hzero, add_zero]; norm_num; linarith
  have hK4_emb : diamond3Graph.Embeds (UniformHypergraph.complete 3 (Fin 4)) :=
    UniformHypergraph.embeds_iff.mpr ⟨id, UniformHypergraph.isEmbed_iff.mpr
      ⟨Function.injective_id, UniformHypergraph.isHom_iff.mpr fun e he ↦
        UniformHypergraph.mem_edges_complete.mpr
          (by simpa using diamond3Graph.edge_card e he)⟩⟩
  obtain ⟨m₀, hm₀4, hm₀n, hpeel⟩ :=
    peeling_bound (⟨1, by simp⟩ : ({1, 2} : Finset (Fin 4)).Nonempty)
      hfree (Or.inr hK4_emb) hS 4 le_rfl n hn4 Finset.univ (by simp)
  rw [edgeCount_univ_induce_eq, show (#({1, 2} : Finset (Fin 4)) : ℝ) = 2 by simp,
    show (Fintype.card (Fin 4) : ℝ) = 4 by simp] at hpeel
  have hsum_ioc :
      ∑ k ∈ Finset.Ioc m₀ n, (((((2 : ℝ) - 1) / 2) * (k : ℝ) + (4 - 2) / 2) * (7 / 3) + 1) ≤
        (7 / 6 : ℝ) * (((n : ℝ) ^ 2 - (m₀ : ℝ) ^ 2) / 2) + 4 * (n : ℝ) := by
    have hrew : ∀ k ∈ Finset.Ioc m₀ n,
        ((((2 : ℝ) - 1) / 2) * (k : ℝ) + (4 - 2) / 2) * (7 / 3) + 1 =
          (7 / 6 : ℝ) * (k : ℝ) + (10 / 3 : ℝ) := fun k _ ↦ by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_Ioc_cast m₀ n hm₀n, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
      show ((n - m₀ : ℕ) : ℝ) = (n : ℝ) - (m₀ : ℝ) by push_cast [hm₀n]; rfl]
    nlinarith [show 0 ≤ (m₀ : ℝ) from Nat.cast_nonneg m₀]
  have hbase : (if m₀ = 4 then (2 : ℝ) ^ 4
        else (UniformHypergraph.extremalNumber 3 m₀ diamond3Graph : ℝ) +
          (m₀.choose 2 : ℝ) + (m₀ : ℝ) + 1) ≤
      (4 / 3 : ℝ) * ((m₀ : ℝ) ^ 2 / 2) + (n : ℝ) + 16 := by
    by_cases hm_eq : m₀ = 4
    · simp only [hm_eq, ↓reduceIte]
      have : (0 : ℝ) ≤ (4 / 3 : ℝ) * ((m₀ : ℝ) ^ 2 / 2) + (n : ℝ) := by positivity
      norm_num; linarith
    · simp only [hm_eq, ↓reduceIte]
      have hdiamR : (UniformHypergraph.extremalNumber 3 m₀ diamond3Graph : ℝ) ≤
          (m₀.choose 2 : ℝ) / 3 := by
        have h1 : (UniformHypergraph.extremalNumber 3 m₀ diamond3Graph * 3 : ℝ) ≤
            (m₀.choose 2 : ℝ) := by
          exact_mod_cast Nat.mul_le_of_le_div 3 _ _ (extremalNumber_diamond3Graph_le m₀)
        linarith
      have hch_m0 : (m₀.choose 2 : ℝ) ≤ (m₀ : ℝ) ^ 2 / 2 := by
        have := choose_two_real_eq (n := m₀) (by omega)
        nlinarith [show (0 : ℝ) ≤ (m₀ : ℝ) by positivity]
      have hm0_le : (m₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm₀n
      linarith
  have hm0_le_n : (m₀ : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have : (m₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm₀n
    nlinarith [show (0 : ℝ) ≤ (m₀ : ℝ) by positivity]
  have hch2 := choose_two_real_eq (n := n) (by omega)
  have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hquad :
      (4 / 3 : ℝ) * ((m₀ : ℝ) ^ 2 / 2) + (7 / 6 : ℝ) * (((n : ℝ) ^ 2 - (m₀ : ℝ) ^ 2) / 2) ≤
        (4 / 3 : ℝ) * (n.choose 2 : ℝ) + (2 / 3 : ℝ) * (n : ℝ) := by nlinarith
  have hlt : 4 * (10 : ℝ) + 4 * (0 : ℝ) < ε * (n : ℝ) := by
    have := ((div_lt_iff₀ hε).mp (lt_of_lt_of_le hM (Nat.cast_le.mpr hnM))).trans_eq (mul_comm _ _)
    linarith
  have hlt2 := const_mul_add_lt_eps_choose_two hn4 (by norm_num) le_rfl hε hlt
  linarith

/-- Asymptotic Turán formula `\mathrm{ex}(n, \mathrm{twoConnComplex}) = (4 / 3 \pm \varepsilon)
\binom{n}{2}` for the `5`-vertex `2`-connected simplicial complex `twoConnComplex`. -/
theorem corollary_twoConnComplex : ∀ ε : ℝ, 0 < ε →
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ((4 / 3 : ℝ) - ε) * (n.choose 2 : ℝ) ≤
          (SimplicialComplex.extremalNumber n twoConnComplex : ℝ) ∧
        (SimplicialComplex.extremalNumber n twoConnComplex : ℝ) ≤
          ((4 / 3 : ℝ) + ε) * (n.choose 2 : ℝ) := fun ε hε ↦
  let ⟨n₁, hn₁⟩ := twoConnComplex_lower_bound ε hε
  let ⟨n₂, hn₂⟩ := twoConnComplex_upper_bound ε hε
  ⟨max n₁ n₂, fun n hn ↦ ⟨hn₁ n (le_trans (le_max_left _ _) hn),
    hn₂ n (le_trans (le_max_right _ _) hn)⟩⟩

/-! ### 3. Steiner Triple System Joint Non-Vacuity Witness -/

/-- The `2`-dimensional simplicial complex generated by the blocks of a `3`-uniform family `blocks`
together with all `2`-element subsets of `Fin n`. -/
def stsTwoDimComplex {n : ℕ} (blocks : Finset (Finset (Fin n))) : SimplicialComplex (Fin n) :=
  SimplicialComplex.ofGenerators (blocks ∪ (Finset.univ : Finset (Fin n)).powersetCard 2)

@[simp, grind =]
lemma mem_stsTwoDimComplex_faces_iff {n : ℕ} {blocks : Finset (Finset (Fin n))}
    {e : Finset (Fin n)} :
    e ∈ (stsTwoDimComplex blocks).faces ↔
      ∃ g ∈ blocks ∪ (Finset.univ : Finset (Fin n)).powersetCard 2, e ⊆ g :=
  SimplicialComplex.mem_ofGenerators_iff

/-- Joint non-vacuity witness for `theorem_augmentedThreeGraph` on `F = K_3^{(3)}` and
`A = \{0, 1\}` (`#A = 2`): for every threshold `N`, there exist `n ≥ N` (`n ≡ 3 (mod 6)`) and a
Steiner triple system complex `H` on `Fin n` jointly satisfying properness of `F`, `A.Nonempty`,
`H.HasDim 2`, the `maxPairDegree 3` bound, and the `(1 + ε)`-excess face-count bound. -/
theorem augmentedThreeGraph_nonvacuity_sts (N : ℕ) :
    let F := UniformHypergraph.complete 3 (Fin 3)
    let A : Finset (Fin 3) := {0, 1}
    IsProper3Graph F ∧ A.Nonempty ∧
      ∃ n ≥ max N 9, ∃ H : SimplicialComplex (Fin n),
        H.HasDim 2 ∧
        (UniformHypergraph.extremalNumber 3 n F : ℝ) / (n : ℝ) ^ 2 + 1 ≥
          (((#A : ℝ) - 1) / (#A : ℝ) + (1 / 12 : ℝ)) * (1 + (H.maxPairDegree 3 : ℝ) / 2) ∧
        (1 + (1 / 12 : ℝ)) * ((UniformHypergraph.extremalNumber 3 n F : ℝ) + (n.choose 2 : ℝ)) ≤
          (H.edgeCount : ℝ) := by
  dsimp only
  have hF_prop : IsProper3Graph (UniformHypergraph.complete 3 (Fin 3)) :=
    isProper3Graph_of_hasCompleteShadow _ ((hasCompleteShadow_iff _).mpr fun x y _ ↦
      ⟨Finset.univ, UniformHypergraph.mem_edges_complete.mpr (by simp),
        Finset.mem_univ x, Finset.mem_univ y⟩)
  refine ⟨hF_prop, ⟨0, by simp⟩, ?_⟩
  let n : ℕ := 6 * (max N 9) + 3
  have hn_ge : max N 9 ≤ n := by dsimp [n]; omega
  have hn9 : 9 ≤ n := le_trans (le_max_right _ _) hn_ge
  have hn_mod : n % 6 = 3 := by dsimp [n]; omega
  obtain ⟨blocks, hSTS⟩ := SteinerTriple.exists_isSteinerTriple_fin_of_mod_six_eq_three hn_mod
  let H := stsTwoDimComplex blocks
  have h3_iff : ∀ e : Finset (Fin n), #e = 3 → (e ∈ H.faces ↔ e ∈ blocks) := fun e he3 ↦ by
    rw [mem_stsTwoDimComplex_faces_iff]
    refine ⟨fun ⟨g, hg, hsub⟩ ↦ ?_, fun heB ↦ ⟨e, Finset.mem_union_left _ heB, Subset.rfl⟩⟩
    rcases Finset.mem_union.mp hg with hgB | hg2
    · rwa [Finset.eq_of_subset_of_card_le hsub (by rw [hSTS.card_eq_three g hgB, he3])]
    · have := (Finset.card_le_card hsub).trans_eq (Finset.mem_powersetCard.mp hg2).2; omega
  have hle3 : ∀ e ∈ H.faces, #e ≤ 3 := fun e he ↦ by
    rcases mem_stsTwoDimComplex_faces_iff.mp he with ⟨g, hg, hsub⟩
    rcases Finset.mem_union.mp hg with hgB | hg2
    · exact (Finset.card_le_card hsub).trans_eq (hSTS.card_eq_three g hgB)
    · exact (Finset.card_le_card hsub).trans (by rw [(Finset.mem_powersetCard.mp hg2).2]; decide)
  obtain ⟨B₀, hB₀⟩ : blocks.Nonempty := by
    have hcb : #blocks = n.choose 2 / 3 := by simpa using SteinerTriple.card_blocks blocks
    rw [← Finset.card_pos, hcb, Nat.choose_two_right]
    have : 9 * 8 ≤ n * (n - 1) := Nat.mul_le_mul hn9 (by omega)
    omega
  have hdim : H.HasDim 2 := ⟨⟨B₀, Finset.mem_filter.mpr
    ⟨(h3_iff B₀ (hSTS.card_eq_three B₀ hB₀)).mpr hB₀, hSTS.card_eq_three B₀ hB₀⟩⟩, hle3⟩
  have hdeg3 : H.maxPairDegree 3 ≤ 1 := by
    obtain ⟨x, y, hxy, hEq⟩ :=
      H.exists_pair_uniformDegree_eq_maxPairDegree 3 (by simpa using by omega)
    rw [← hEq, SimplicialComplex.uniformDegree_def, Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    rcases Finset.mem_filter.mp he₁ with ⟨he₁H, hsub₁, hc₁⟩
    rcases Finset.mem_filter.mp he₂ with ⟨he₂H, hsub₂, hc₂⟩
    exact SteinerTriple.eq_of_mem_of_mem ((h3_iff e₁ hc₁).mp he₁H) ((h3_iff e₂ hc₂).mp he₂H) hxy
      (hsub₁ (by simp)) (hsub₁ (by simp)) (hsub₂ (by simp)) (hsub₂ (by simp))
  have hex0 : UniformHypergraph.extremalNumber 3 n (UniformHypergraph.complete 3 (Fin 3)) = 0 := by
    apply Nat.le_zero.mp
    rw [UniformHypergraph.extremalNumber_def]
    refine csSup_le ⟨0, UniformHypergraph.empty 3 (Fin n),
      UniformHypergraph.not_embeds_empty_of_edges_nonempty
        ⟨Finset.univ, UniformHypergraph.mem_edges_complete.mpr (by simp)⟩, by simp⟩ ?_
    rintro _ ⟨G, hfree, rfl⟩
    rw [Nat.le_zero, Finset.card_eq_zero]
    by_contra hne
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    let eqv : Fin 3 ≃ e := (Fintype.equivFinOfCardEq (by simp [G.edge_card e he])).symm
    refine hfree (UniformHypergraph.embeds_iff.mpr ⟨Subtype.val ∘ eqv,
      UniformHypergraph.isEmbed_iff.mpr ⟨Subtype.val_injective.comp eqv.injective,
        UniformHypergraph.isHom_iff.mpr fun s hs ↦ ?_⟩⟩)
    have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s
      (by rw [UniformHypergraph.mem_edges_complete.mp hs, Fintype.card_fin])
    suffices hEq : Finset.univ.image (Subtype.val ∘ eqv) = e by rwa [hs_univ, hEq]
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eqv i).2, fun hz ↦ ⟨eqv.symm ⟨z, hz⟩, by simp⟩⟩
  have hdisj : Disjoint blocks ((Finset.univ : Finset (Fin n)).powersetCard 2) :=
    Finset.disjoint_left.mpr fun e heB he2 ↦ by
      have := hSTS.card_eq_three e heB; have := (Finset.mem_powersetCard.mp he2).2; omega
  have hcnt_ge : #blocks + n.choose 2 ≤ H.edgeCount := by
    have hcard2 : #((Finset.univ : Finset (Fin n)).powersetCard 2) = n.choose 2 := by simp
    rw [SimplicialComplex.edgeCount_def, ← hcard2, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card fun e he ↦ mem_stsTwoDimComplex_faces_iff.mpr ⟨e, he, Subset.rfl⟩
  have hdiv3 : 3 * #blocks = n.choose 2 := by
    have hcb : #blocks = n.choose 2 / 3 := by simpa using SteinerTriple.card_blocks blocks
    have hdvd : 3 ∣ n.choose 2 := by
      rw [Nat.choose_two_right]
      have : n * (n - 1) = 6 * ((max N 9) * (6 * (max N 9) + 5) + 1) := by dsimp [n]; ring
      omega
    rw [hcb, Nat.mul_div_cancel' hdvd]
  refine ⟨n, hn_ge, H, hdim, ?_, ?_⟩
  · have hA2 : (#({0, 1} : Finset (Fin 3)) : ℝ) = 2 := by
      exact_mod_cast (by decide : #({0, 1} : Finset (Fin 3)) = 2)
    rw [hex0, Nat.cast_zero, zero_div, zero_add, hA2]
    have hdegR : (H.maxPairDegree 3 : ℝ) ≤ 1 := by exact_mod_cast hdeg3
    linarith
  · rw [hex0, Nat.cast_zero, zero_add]
    have hcntR : (#blocks : ℝ) + (n.choose 2 : ℝ) ≤ (H.edgeCount : ℝ) := by exact_mod_cast hcnt_ge
    have hdivR : 3 * (#blocks : ℝ) = (n.choose 2 : ℝ) := by exact_mod_cast hdiv3
    linarith

end Papers.arxiv_2310_01822
