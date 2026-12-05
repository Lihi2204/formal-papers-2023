module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Krivelevich,
"Crowns in pseudo-random graphs and Hamilton cycles in their squares",
arXiv:2305.08442 (v1), https://arxiv.org/abs/2305.08442.
Original paper copyright (c) 2023 Michael Krivelevich, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2305_08442/README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Probability.Combinatorics.LovaszLocalLemma
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.UniformOn

/-!
# Splitting Vertex Degrees into Three Disjoint Matchmakers in Regular Graphs

This module formalizes the probabilistic vertex-degree splitting lemma (creating three pairwise
disjoint matchmaker vertex subsets of small linear size with linear neighbor counts for every
vertex) on arbitrary finite `d`-regular simple graphs via multiplicative Chernoff bounds and the
symmetric Lovász Local Lemma:

1. **Universe-independent degree threshold and classical neighbor-filter simplification**:
   `matchmakerDegreeThreshold` (`18432 * (⌈1 / δ₁⌉₊ + 2) ^ 4`), its evaluation at
   `δ₁ = 0.048` (`matchmakerDegreeThreshold_deltaOne`), and `@[simp]` identification
   `filter_adj_classical_eq_neighborFinset_inter` (together with
   `card_filter_adj_classical_eq_card_neighborFinset_inter`) equating classical
   adjacency filtering on `S : Finset V` with `G.neighborFinset v ∩ S`.
2. **General degree-splitting theorem for finite `d`-regular graphs (`0 < δ₁ ≤ 1 / 3`)**:
   `exists_three_matchmakers_of_isRegularOfDegree`, its decidability- and
   `LocallyFinite`-free wrapper
   `exists_three_matchmakers_of_classical_isRegularOfDegree`,
   its `[DecidableEq V] [DecidableRel G.Adj]` neighborhood-intersection form
   `exists_three_matchmakers_neighborFinset_of_isRegularOfDegree`, and the
   universe-polymorphic existential threshold form
   `exists_degree_threshold_three_matchmakers_of_isRegularOfDegree`.
3. **Specialization at `δ₁ = 0.048` and concrete finite regular witness**:
   `exists_three_matchmakers_zero_point_zero_four_eight`,
   `exists_degree_threshold_three_matchmakers_zero_point_zero_four_eight`, and the
   concrete `5`-regular witness `exists_three_matchmakers_top_fin_six` on `K₆`.

## Main declarations

- `filter_adj_classical_eq_neighborFinset_inter`,
  `card_filter_adj_classical_eq_card_neighborFinset_inter`: classical adjacency-filter
  identities with `G.neighborFinset v ∩ S`.
- `matchmakerDegreeThreshold`, `matchmakerDegreeThreshold_def`,
  `matchmakerDegreeThreshold_pos`, `matchmakerDegreeThreshold_deltaOne`:
  explicit universe-independent `ℕ` threshold for matchmaker degree splitting.
- `exists_three_matchmakers_of_isRegularOfDegree`,
  `exists_three_matchmakers_of_classical_isRegularOfDegree`,
  `exists_three_matchmakers_neighborFinset_of_isRegularOfDegree`,
  `exists_degree_threshold_three_matchmakers_of_isRegularOfDegree`: existence of three
  pairwise disjoint matchmakers `S₁, S₂, S₃` of size at most `δ₁ * |V|` with at least `δ₁ * d / 4`
  neighbors of every vertex in each `Sᵢ` for any `0 < δ₁ ≤ 1 / 3` and `d`-regular graph `G`.
- `exists_three_matchmakers_zero_point_zero_four_eight`,
  `exists_degree_threshold_three_matchmakers_zero_point_zero_four_eight`:
  specialization to `δ₁ = 0.048`.
- `exists_three_matchmakers_top_fin_six`: concrete `5`-regular non-vacuity witness on
  `⊤ : SimpleGraph (Fin 6)` (`K₆`).

## Source correspondence

- `main.tex` (`arXiv:2305.08442v1`), Section 3.3:
  - Lemma 3.4 and its concluding Remark (extension from `(n, d, λ)`-graphs to
    arbitrary `d`-regular graphs):
    `matchmakerDegreeThreshold`,
    `exists_three_matchmakers_of_isRegularOfDegree`,
    `exists_three_matchmakers_of_classical_isRegularOfDegree`,
    `exists_three_matchmakers_neighborFinset_of_isRegularOfDegree`,
    `exists_degree_threshold_three_matchmakers_of_isRegularOfDegree`,
    `exists_three_matchmakers_zero_point_zero_four_eight`,
    `exists_degree_threshold_three_matchmakers_zero_point_zero_four_eight`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

namespace Papers.arxiv_2305_08442

/-! ### 1. Classical Neighbor-Filter Simplification and Explicit Degree Threshold -/

section ThresholdAndHelpers

/-- On a finite vertex type with decidable equality and decidable adjacency, filtering a vertex
subset `S` by `G.Adj v` with classical decidability coincides with `G.neighborFinset v ∩ S`. -/
@[simp]
theorem filter_adj_classical_eq_neighborFinset_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (S : Finset V) :
    @Finset.filter V (G.Adj v) (Classical.decPred _) S = G.neighborFinset v ∩ S := by
  ext w
  simp [and_comm]

/-- On a finite vertex type with decidable equality and decidable adjacency, the classical
adjacency-filtered neighbor count of `v` in `S` equals `#(G.neighborFinset v ∩ S)`. -/
theorem card_filter_adj_classical_eq_card_neighborFinset_inter {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (S : Finset V) :
    #(@Finset.filter V (G.Adj v) (Classical.decPred _) S) = #(G.neighborFinset v ∩ S) := by
  rw [filter_adj_classical_eq_neighborFinset_inter]

/-- Explicit universe-independent degree threshold `18432 * (⌈1 / δ₁⌉₊ + 2) ^ 4` above which every
finite `d`-regular simple graph admits three pairwise disjoint matchmaker subsets of density at
most `δ₁` and minimum relative degree at least `δ₁ * d / 4`. -/
noncomputable def matchmakerDegreeThreshold (δ₁ : ℝ) : ℕ :=
  18432 * (Nat.ceil (1 / δ₁) + 2) ^ 4

/-- Definitional formula for `matchmakerDegreeThreshold`. -/
theorem matchmakerDegreeThreshold_def (δ₁ : ℝ) :
    matchmakerDegreeThreshold δ₁ = 18432 * (Nat.ceil (1 / δ₁) + 2) ^ 4 := by
  rfl

/-- The matchmaker degree threshold `matchmakerDegreeThreshold δ₁` is strictly positive
for every real parameter `δ₁`. -/
theorem matchmakerDegreeThreshold_pos (δ₁ : ℝ) : 0 < matchmakerDegreeThreshold δ₁ := by
  rw [matchmakerDegreeThreshold_def]
  positivity

/-- Exact value of `matchmakerDegreeThreshold` at `δ₁ = 0.048` (`48 / 1000`), where
`⌈1 / 0.048⌉₊ = 21` and `18432 * 23 ^ 4 = 5158029312`. -/
@[simp, grind =]
theorem matchmakerDegreeThreshold_deltaOne :
    matchmakerDegreeThreshold (48 / 1000 : ℝ) = 5158029312 := by
  rw [matchmakerDegreeThreshold_def]
  have hceil : Nat.ceil (1 / (48 / 1000 : ℝ)) = 21 := by
    rw [Nat.ceil_eq_iff (by omega)]
    norm_num
  rw [hceil]
  norm_num

end ThresholdAndHelpers

/-! ### 2. Probabilistic Construction via Uniform Vertex Coloring and the Local Lemma -/

section PrivateEngine

private lemma isRegularOfDegree_congr {V : Type*} {G : SimpleGraph V}
    (l₁ l₂ : G.LocallyFinite) (d : ℕ) :
    @IsRegularOfDegree V G l₁ d ↔ @IsRegularOfDegree V G l₂ d := by
  have hl : l₁ = l₂ := funext fun _ ↦ Subsingleton.elim _ _
  subst hl
  rfl

private lemma five_le_colorCount {δ₁ : ℝ} (hδ_pos : 0 < δ₁) (hδ_le : δ₁ ≤ 1 / 3) :
    5 ≤ Nat.ceil (1 / δ₁) + 2 := by
  have h3_real : (3 : ℝ) ≤ 1 / δ₁ := by
    rw [le_div_iff₀ hδ_pos]
    linarith
  have h3_nat : 3 ≤ Nat.ceil (1 / δ₁) := by
    exact_mod_cast h3_real.trans (Nat.le_ceil (1 / δ₁))
  omega

private lemma one_le_mul_ceil_inv {δ₁ : ℝ} (hδ_pos : 0 < δ₁) :
    1 ≤ δ₁ * (Nat.ceil (1 / δ₁) : ℝ) := by
  calc
    (1 : ℝ) = δ₁ * (1 / δ₁) := by field_simp
    _ ≤ δ₁ * (Nat.ceil (1 / δ₁) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.le_ceil (1 / δ₁)) hδ_pos.le

private lemma colorCount_le_two_div {δ₁ : ℝ} (hδ_pos : 0 < δ₁) (hδ_le : δ₁ ≤ 1 / 3) :
    ((Nat.ceil (1 / δ₁) + 2 : ℕ) : ℝ) ≤ 2 / δ₁ := by
  set x : ℝ := 1 / δ₁
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_ge : 3 ≤ x := by
    dsimp [x]
    rw [le_div_iff₀ hδ_pos]
    linarith
  have hlt : (Nat.ceil x : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_nonneg
  have htwo : 2 / δ₁ = 2 * x := by
    dsimp [x]
    ring
  push_cast
  linarith

private lemma quarter_mul_le_div_two_mul_colorCount {δ₁ : ℝ} (hδ_pos : 0 < δ₁)
    (hδ_le : δ₁ ≤ 1 / 3) (d : ℕ) :
    δ₁ * (d : ℝ) / 4 ≤ (d : ℝ) / (2 * ((Nat.ceil (1 / δ₁) + 2 : ℕ) : ℝ)) := by
  set K : ℕ := Nat.ceil (1 / δ₁) + 2
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have h5 : 5 ≤ K := five_le_colorCount hδ_pos hδ_le
    exact_mod_cast (by omega : 0 < K)
  have hK_le : (K : ℝ) ≤ 2 / δ₁ := colorCount_le_two_div hδ_pos hδ_le
  have hmul_le : δ₁ * (K : ℝ) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left hK_le hδ_pos.le
    rwa [mul_div_cancel₀ 2 hδ_pos.ne'] at h
  have hfrac : δ₁ / 4 ≤ 1 / (2 * (K : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  calc
    δ₁ * (d : ℝ) / 4 = (δ₁ / 4) * (d : ℝ) := by ring
    _ ≤ (1 / (2 * (K : ℝ))) * (d : ℝ) := mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg d)
    _ = (d : ℝ) / (2 * (K : ℝ)) := by ring

private lemma lll_criterion_of_threshold {K d : ℕ} (hK : 1 ≤ K) (hd : 18432 * K ^ 4 ≤ d) :
    Real.exp 1 * Real.exp (-(d : ℝ) / (8 * (K : ℝ))) * (((K * d ^ 2 : ℕ) : ℝ) + 1) ≤ 1 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hd_one : 1 ≤ d := by
    have hK4 : 1 ≤ K ^ 4 := Nat.one_le_pow 4 K hK
    omega
  have hKd_one : (1 : ℝ) ≤ (K : ℝ) * (d : ℝ) ^ 2 := by
    have hnat : 1 ≤ K * d ^ 2 := Nat.mul_le_mul hK (Nat.one_le_pow 2 d hd_one)
    exact_mod_cast hnat
  have hlhs : Real.exp 1 * (((K * d ^ 2 : ℕ) : ℝ) + 1) ≤ 6 * (K : ℝ) * (d : ℝ) ^ 2 := by
    push_cast
    have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    nlinarith
  have hd_real : (18432 : ℝ) * (K : ℝ) ^ 4 ≤ (d : ℝ) := by exact_mod_cast hd
  have hpow :
      6 * (K : ℝ) * (d : ℝ) ^ 2 ≤
        ((d : ℝ) / (8 * (K : ℝ))) ^ 3 / (Nat.factorial 3 : ℝ) := by
    have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac, div_pow, div_div, le_div_iff₀ (by positivity)]
    calc
      6 * (K : ℝ) * (d : ℝ) ^ 2 * ((8 * (K : ℝ)) ^ 3 * 6)
        = (18432 * (K : ℝ) ^ 4) * (d : ℝ) ^ 2 := by ring
      _ ≤ (d : ℝ) * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hd_real (sq_nonneg _)
      _ = (d : ℝ) ^ 3 := by ring
  have hexp :
      ((d : ℝ) / (8 * (K : ℝ))) ^ 3 / (Nat.factorial 3 : ℝ) ≤
        Real.exp ((d : ℝ) / (8 * (K : ℝ))) :=
    Real.pow_div_factorial_le_exp ((d : ℝ) / (8 * (K : ℝ))) (by positivity) 3
  have hmain : Real.exp 1 * (((K * d ^ 2 : ℕ) : ℝ) + 1) ≤ Real.exp ((d : ℝ) / (8 * (K : ℝ))) :=
    hlhs.trans (hpow.trans hexp)
  calc
    Real.exp 1 * Real.exp (-(d : ℝ) / (8 * (K : ℝ))) * (((K * d ^ 2 : ℕ) : ℝ) + 1)
      = Real.exp 1 * (((K * d ^ 2 : ℕ) : ℝ) + 1) * Real.exp (-(d : ℝ) / (8 * (K : ℝ))) := by ring
    _ ≤ Real.exp ((d : ℝ) / (8 * (K : ℝ))) * Real.exp (-(d : ℝ) / (8 * (K : ℝ))) :=
      mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le
    _ = Real.exp ((d : ℝ) / (8 * (K : ℝ)) + (-(d : ℝ) / (8 * (K : ℝ)))) :=
      (Real.exp_add _ _).symm
    _ = 1 := by
      have hzero : (d : ℝ) / (8 * (K : ℝ)) + (-(d : ℝ) / (8 * (K : ℝ))) = 0 := by ring
      rw [hzero, Real.exp_zero]

private noncomputable def uniformColorMeasure (V : Type*) [Fintype V] (K : ℕ) :
    Measure (V → Fin K) :=
  Measure.pi fun _ : V ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin K))

private def colorInd {V : Type*} {K : ℕ} (c : Fin K) (u : V) (ω : V → Fin K) : ℝ :=
  if ω u = c then 1 else 0

private lemma integral_colorInd {V : Type*} [Fintype V] {K : ℕ} (hK : 0 < K)
    (c : Fin K) (u : V) :
    ∫ ω, colorInd c u ω ∂(uniformColorMeasure V K) = 1 / (K : ℝ) := by
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  let E : Set (V → Fin K) := (fun ω : V → Fin K ↦ ω u) ⁻¹' ({c} : Set (Fin K))
  have hE_meas : MeasurableSet E := (measurableSet_singleton c).preimage (measurable_pi_apply u)
  have hind_eq : colorInd c u = E.indicator (1 : (V → Fin K) → ℝ) := by
    ext ω
    by_cases h : ω u = c <;> simp [colorInd, E, h]
  rw [hind_eq, MeasureTheory.integral_indicator_one hE_meas, MeasureTheory.measureReal_def]
  have hmp := MeasureTheory.measurePreserving_eval
    (fun _ : V ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin K))) u
  have hmeas_E :
      uniformColorMeasure V K E =
        ProbabilityTheory.uniformOn (Set.univ : Set (Fin K)) ({c} : Set (Fin K)) := by
    change (Measure.pi fun _ : V ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin K)))
        (Function.eval u ⁻¹' ({c} : Set (Fin K))) =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin K)) ({c} : Set (Fin K))
    rw [← Measure.map_apply (measurable_pi_apply u) (measurableSet_singleton c), hmp.map_eq]
  rw [hmeas_E, ProbabilityTheory.uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]

private lemma measureReal_color_neighbors_lt_le_exp {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d K : ℕ} {δ₁ : ℝ}
    (hδ_pos : 0 < δ₁) (hδ_le : δ₁ ≤ 1 / 3) (hK_eq : K = Nat.ceil (1 / δ₁) + 2)
    (hreg : G.IsRegularOfDegree d) (v : V) (c : Fin K) :
    (uniformColorMeasure V K).real
      {ω : V → Fin K | (#((G.neighborFinset v).filter fun u ↦ ω u = c) : ℝ) <
        δ₁ * (d : ℝ) / 4} ≤
      Real.exp (-(d : ℝ) / (8 * (K : ℝ))) := by
  have h5 : 5 ≤ K := hK_eq ▸ five_le_colorCount hδ_pos hδ_le
  have hK_pos : 0 < K := by omega
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK_pos
  have : IsProbabilityMeasure (uniformColorMeasure V K) := by
    dsimp [uniformColorMeasure]
    infer_instance
  have hindep : iIndepFun (colorInd (V := V) c) (uniformColorMeasure V K) :=
    iIndepFun_pi (X := fun _ (x : Fin K) ↦ if x = c then (1 : ℝ) else 0)
      (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hmeas : ∀ u ∈ G.neighborFinset v,
      AEMeasurable (colorInd c u) (uniformColorMeasure V K) :=
    fun u _ ↦ ((Measurable.of_discrete (f := fun x : Fin K ↦ if x = c then (1 : ℝ) else 0)).comp
      (measurable_pi_apply u)).aemeasurable
  have h01 : ∀ u ∈ G.neighborFinset v,
      ∀ᵐ ω ∂(uniformColorMeasure V K), colorInd c u ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun u _ ↦ Filter.Eventually.of_forall fun ω ↦ by
      dsimp [colorInd]
      split_ifs <;> simp
  have hchern := hindep.measureReal_sum_le_one_sub_mul_le_exp (s := G.neighborFinset v)
    (δ := (1 / 2 : ℝ)) hmeas h01 (by norm_num)
  have hsum_exp :
      (∑ u ∈ G.neighborFinset v, ∫ ω, colorInd c u ω ∂(uniformColorMeasure V K)) =
        (d : ℝ) / (K : ℝ) := by
    simp_rw [integral_colorInd hK_pos c]
    rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hreg v, nsmul_eq_mul, mul_one_div]
  have hsum_pt : ∀ ω : V → Fin K,
      (∑ u ∈ G.neighborFinset v, colorInd c u ω) =
        (#((G.neighborFinset v).filter fun u ↦ ω u = c) : ℝ) := by
    intro ω
    simp [colorInd, Finset.sum_boole]
  have hthresh : δ₁ * (d : ℝ) / 4 ≤ (1 - 1 / 2 : ℝ) * ((d : ℝ) / (K : ℝ)) := by
    have hq := quarter_mul_le_div_two_mul_colorCount hδ_pos hδ_le d
    rw [← hK_eq] at hq
    calc
      δ₁ * (d : ℝ) / 4 ≤ (d : ℝ) / (2 * (K : ℝ)) := hq
      _ = (1 - 1 / 2 : ℝ) * ((d : ℝ) / (K : ℝ)) := by ring
  have hsub :
      {ω : V → Fin K | (#((G.neighborFinset v).filter fun u ↦ ω u = c) : ℝ) < δ₁ * (d : ℝ) / 4} ⊆
        {ω : V → Fin K |
          ∑ u ∈ G.neighborFinset v, colorInd c u ω ≤
            (1 - 1 / 2 : ℝ) *
              ∑ u ∈ G.neighborFinset v, ∫ ω', colorInd c u ω' ∂(uniformColorMeasure V K)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hsum_pt ω, hsum_exp]
    exact hω.le.trans hthresh
  refine (MeasureTheory.measureReal_mono hsub).trans (hchern.trans_eq ?_)
  rw [hsum_exp]
  congr 1
  ring

private lemma measurableSet_blockSigma_badEvent {V : Type*} {K : ℕ}
    (S : Finset V) (c : Fin K) (bound : ℝ) :
    MeasurableSet[TauCeti.Probability.blockSigma (fun v (ω : V → Fin K) ↦ ω v) (S : Set V)]
      {ω : V → Fin K | (#(S.filter fun u ↦ ω u = c) : ℝ) < bound} := by
  rw [TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict]
  let f : (S → Fin K) → ℝ := fun g ↦ ∑ u : S, if g u = c then (1 : ℝ) else 0
  have hf_meas : Measurable f :=
    Finset.measurable_sum Finset.univ fun u _ ↦
      (Measurable.of_discrete (f := fun x : Fin K ↦ if x = c then (1 : ℝ) else 0)).comp
        (measurable_pi_apply u)
  refine ⟨f ⁻¹' Set.Iio bound, measurableSet_Iio.preimage hf_meas, ?_⟩
  ext ω
  simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq, f, Finset.restrict_def]
  have hsum :
      (∑ u : S, if ω u.1 = c then (1 : ℝ) else 0) = (#(S.filter fun u ↦ ω u = c) : ℝ) := by
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun u ↦ if ω u = c then (1 : ℝ) else 0)]
    simp [Finset.sum_boole]
  rw [hsum]

private lemma exists_good_coloring {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {δ₁ : ℝ}
    (hδ_pos : 0 < δ₁) (hδ_le : δ₁ ≤ 1 / 3) (hd : matchmakerDegreeThreshold δ₁ ≤ d)
    (hreg : G.IsRegularOfDegree d) :
    ∃ ω : V → Fin (Nat.ceil (1 / δ₁) + 2),
      ∀ (v : V) (c : Fin (Nat.ceil (1 / δ₁) + 2)),
        δ₁ * (d : ℝ) / 4 ≤ (#((G.neighborFinset v).filter fun u ↦ ω u = c) : ℝ) := by
  classical
  set K : ℕ := Nat.ceil (1 / δ₁) + 2 with hK_def
  have h5 : 5 ≤ K := five_le_colorCount hδ_pos hδ_le
  have hK_pos : 0 < K := by omega
  have : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK_pos
  have : IsProbabilityMeasure (uniformColorMeasure V K) := by
    dsimp [uniformColorMeasure]
    infer_instance
  let A : V × Fin K → Set (V → Fin K) := fun p ↦
    {ω | (#((G.neighborFinset p.1).filter fun u ↦ ω u = p.2) : ℝ) < δ₁ * (d : ℝ) / 4}
  let D : Digraph (V × Fin K) :=
    ⟨fun p q ↦ ¬ Disjoint (G.neighborFinset p.1) (G.neighborFinset q.1)⟩
  have hD_dep : IsEventDependencyDigraph D A (uniformColorMeasure V K) :=
    isEventDependencyDigraph_of_blockSigma
      (Ξ := fun v (ω : V → Fin K) ↦ ω v) (fun v ↦ measurable_pi_apply v)
      (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id))
      (fun p : V × Fin K ↦ (G.neighborFinset p.1 : Set V))
      (fun p ↦ measurableSet_blockSigma_badEvent (G.neighborFinset p.1) p.2 (δ₁ * (d : ℝ) / 4))
      (fun p q _ hnd ↦ Finset.disjoint_coe.not.mp hnd)
  have hdeg : ∀ p ∈ (Finset.univ : Finset (V × Fin K)),
      (D.outNeighborFinsetIn Finset.univ p).card ≤ K * d ^ 2 := by
    intro p _
    let B : Finset V := (G.neighborFinset p.1).biUnion fun w ↦ G.neighborFinset w
    have hsub : D.outNeighborFinsetIn Finset.univ p ⊆ B ×ˢ (Finset.univ : Finset (Fin K)) := by
      intro q hq
      have hnd : ¬ Disjoint (G.neighborFinset p.1) (G.neighborFinset q.1) :=
        (Digraph.mem_outNeighborFinsetIn.mp hq).2.2
      obtain ⟨w, hwp, hwq⟩ := Finset.not_disjoint_iff.mp hnd
      have hqw : q.1 ∈ G.neighborFinset w :=
        (G.mem_neighborFinset w q.1).mpr ((G.mem_neighborFinset q.1 w).mp hwq).symm
      exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨w, hwp, hqw⟩, Finset.mem_univ q.2⟩
    have hB_card : B.card ≤ d ^ 2 := by
      calc
        B.card ≤ ∑ w ∈ G.neighborFinset p.1, (G.neighborFinset w).card := Finset.card_biUnion_le
        _ = ∑ _w ∈ G.neighborFinset p.1, d := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [G.card_neighborFinset_eq_degree, hreg w]
        _ = d ^ 2 := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hreg p.1, smul_eq_mul, sq]
    calc
      (D.outNeighborFinsetIn Finset.univ p).card
        ≤ (B ×ˢ (Finset.univ : Finset (Fin K))).card := Finset.card_le_card hsub
      _ = B.card * K := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      _ ≤ d ^ 2 * K := Nat.mul_le_mul_right K hB_card
      _ = K * d ^ 2 := Nat.mul_comm _ _
  have hp : ∀ p ∈ (Finset.univ : Finset (V × Fin K)),
      (uniformColorMeasure V K).real (A p) ≤ Real.exp (-(d : ℝ) / (8 * (K : ℝ))) :=
    fun p _ ↦ measureReal_color_neighbors_lt_le_exp hδ_pos hδ_le hK_def hreg p.1 p.2
  have hcrit :
      Real.exp 1 * Real.exp (-(d : ℝ) / (8 * (K : ℝ))) * (((K * d ^ 2 : ℕ) : ℝ) + 1) ≤ 1 :=
    lll_criterion_of_threshold (by omega : 1 ≤ K) (by rwa [matchmakerDegreeThreshold_def] at hd)
  obtain ⟨ω, hω⟩ := exists_forall_notMem_of_symmetric_lovasz_local_lemma hD_dep hp hdeg hcrit
  refine ⟨ω, fun v c ↦ ?_⟩
  have hnot : ω ∉ A (v, c) := hω (v, c) (Finset.mem_univ _)
  simp only [A, Set.mem_ofPred_eq, not_lt] at hnot
  exact hnot

private lemma exists_three_small_color_classes {V : Type*} [Fintype V]
    {K : ℕ} (h5 : 5 ≤ K) (ω : V → Fin K) :
    ∃ c₁ c₂ c₃ : Fin K,
      c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧
      (K - 2) * #(Finset.univ.filter fun v : V ↦ ω v = c₁) ≤ Fintype.card V ∧
      (K - 2) * #(Finset.univ.filter fun v : V ↦ ω v = c₂) ≤ Fintype.card V ∧
      (K - 2) * #(Finset.univ.filter fun v : V ↦ ω v = c₃) ≤ Fintype.card V := by
  let C : Fin K → Finset V := fun c ↦ Finset.univ.filter fun v : V ↦ ω v = c
  let U₀ : Finset (Fin K) := Finset.univ
  have hU₀_card : U₀.card = K := by simp [U₀]
  have hU₀_ne : U₀.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c₁, hc₁_mem, hc₁_min⟩ := U₀.exists_min_image (fun c ↦ (C c).card) hU₀_ne
  let U₁ : Finset (Fin K) := U₀.erase c₁
  have hU₁_card : U₁.card = K - 1 := by rw [Finset.card_erase_of_mem hc₁_mem, hU₀_card]
  have hU₁_ne : U₁.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c₂, hc₂_mem, hc₂_min⟩ := U₁.exists_min_image (fun c ↦ (C c).card) hU₁_ne
  let U₂ : Finset (Fin K) := U₁.erase c₂
  have hU₂_card : U₂.card = K - 2 := by
    rw [Finset.card_erase_of_mem hc₂_mem, hU₁_card]
    omega
  have hU₂_ne : U₂.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c₃, hc₃_mem, hc₃_min⟩ := U₂.exists_min_image (fun c ↦ (C c).card) hU₂_ne
  have hc₂_ne_c₁ : c₂ ≠ c₁ := (Finset.mem_erase.mp hc₂_mem).1
  have hc₃_ne_c₂ : c₃ ≠ c₂ := (Finset.mem_erase.mp hc₃_mem).1
  have hc₃_in_U₁ : c₃ ∈ U₁ := (Finset.mem_erase.mp hc₃_mem).2
  have hc₃_ne_c₁ : c₃ ≠ c₁ := (Finset.mem_erase.mp hc₃_in_U₁).1
  have hc₁_le_c₂ : (C c₁).card ≤ (C c₂).card := hc₁_min c₂ (Finset.mem_univ c₂)
  have hc₂_le_c₃ : (C c₂).card ≤ (C c₃).card := hc₂_min c₃ hc₃_in_U₁
  have hsum_U₀ : ∑ c ∈ U₀, (C c).card = Fintype.card V := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := ω) (s := (Finset.univ : Finset V)) (t := U₀) (fun v _ ↦ Finset.mem_univ (ω v))
    simpa [C] using hfib.symm
  have hc₃_bound : (K - 2) * (C c₃).card ≤ Fintype.card V := by
    calc
      (K - 2) * (C c₃).card = U₂.card * (C c₃).card := by rw [hU₂_card]
      _ = ∑ _c ∈ U₂, (C c₃).card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ U₂, (C c).card := Finset.sum_le_sum hc₃_min
      _ ≤ ∑ c ∈ U₀, (C c).card :=
        Finset.sum_le_sum_of_subset ((Finset.erase_subset c₂ U₁).trans (Finset.erase_subset c₁ U₀))
      _ = Fintype.card V := hsum_U₀
  have hc₂_bound : (K - 2) * (C c₂).card ≤ Fintype.card V :=
    (Nat.mul_le_mul_left (K - 2) hc₂_le_c₃).trans hc₃_bound
  have hc₁_bound : (K - 2) * (C c₁).card ≤ Fintype.card V :=
    (Nat.mul_le_mul_left (K - 2) hc₁_le_c₂).trans hc₂_bound
  exact ⟨c₁, c₂, c₃, hc₂_ne_c₁.symm, hc₃_ne_c₁.symm, hc₃_ne_c₂.symm,
    hc₁_bound, hc₂_bound, hc₃_bound⟩

end PrivateEngine

/-! ### 3. General Degree-Splitting Theorems and Specializations -/

section DegreeSplitting

/-- **Degree splitting into three disjoint matchmakers for finite `d`-regular graphs**: for every
real `δ₁` with `0 < δ₁ ≤ 1 / 3`, every finite vertex type `V`, every degree `d ≥
matchmakerDegreeThreshold δ₁`, and every `d`-regular simple graph `G` on `V`, there exist three
pairwise disjoint subsets `S₁, S₂, S₃ : Finset V` each of cardinality at most `δ₁ * |V|` such that
every vertex `v : V` has at least `δ₁ * d / 4` neighbors in each `Sᵢ`. -/
theorem exists_three_matchmakers_of_isRegularOfDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [LocallyFinite G] {d : ℕ} {δ₁ : ℝ}
    (hδ_pos : 0 < δ₁) (hδ_le : δ₁ ≤ 1 / 3) (hd : matchmakerDegreeThreshold δ₁ ≤ d)
    (hreg : G.IsRegularOfDegree d) :
    ∃ S₁ S₂ S₃ : Finset V,
      Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₂ S₃ ∧
      (#S₁ : ℝ) ≤ δ₁ * Fintype.card V ∧
      (#S₂ : ℝ) ≤ δ₁ * Fintype.card V ∧
      (#S₃ : ℝ) ≤ δ₁ * Fintype.card V ∧
      (∀ v : V, δ₁ * (d : ℝ) / 4 ≤ (#(@Finset.filter V (G.Adj v) (Classical.decPred _) S₁) : ℝ)) ∧
      (∀ v : V, δ₁ * (d : ℝ) / 4 ≤ (#(@Finset.filter V (G.Adj v) (Classical.decPred _) S₂) : ℝ)) ∧
      (∀ v : V, δ₁ * (d : ℝ) / 4 ≤
        (#(@Finset.filter V (G.Adj v) (Classical.decPred _) S₃) : ℝ)) := by
  classical
  let K : ℕ := Nat.ceil (1 / δ₁) + 2
  obtain ⟨ω, hω⟩ := exists_good_coloring hδ_pos hδ_le hd
    ((isRegularOfDegree_congr _ _ d).mp hreg)
  have h5 : 5 ≤ K := five_le_colorCount hδ_pos hδ_le
  obtain ⟨c₁, c₂, c₃, hc₁₂, hc₁₃, hc₂₃, hcard₁, hcard₂, hcard₃⟩ :=
    exists_three_small_color_classes h5 ω
  let C : Fin K → Finset V := fun c ↦ Finset.univ.filter fun v : V ↦ ω v = c
  have hdisj : ∀ {a b : Fin K}, a ≠ b → Disjoint (C a) (C b) := fun hab ↦
    Finset.disjoint_filter.mpr fun _ _ ha hb ↦ hab (ha.symm.trans hb)
  have hK_sub : K - 2 = Nat.ceil (1 / δ₁) := by omega
  have hceil_mul : 1 ≤ δ₁ * (Nat.ceil (1 / δ₁) : ℝ) := one_le_mul_ceil_inv hδ_pos
  have hupper : ∀ {S : Finset V}, (K - 2) * #S ≤ Fintype.card V →
      (#S : ℝ) ≤ δ₁ * Fintype.card V := by
    intro S hS
    rw [hK_sub] at hS
    have hS_real : (Nat.ceil (1 / δ₁) : ℝ) * (#S : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast hS
    calc
      (#S : ℝ) = 1 * (#S : ℝ) := (one_mul _).symm
      _ ≤ (δ₁ * (Nat.ceil (1 / δ₁) : ℝ)) * (#S : ℝ) :=
        mul_le_mul_of_nonneg_right hceil_mul (Nat.cast_nonneg _)
      _ = δ₁ * ((Nat.ceil (1 / δ₁) : ℝ) * (#S : ℝ)) := by ring
      _ ≤ δ₁ * Fintype.card V := mul_le_mul_of_nonneg_left hS_real hδ_pos.le
  have hdeg_color : ∀ (c : Fin K) (v : V),
      δ₁ * (d : ℝ) / 4 ≤ (#(@Finset.filter V (G.Adj v) (Classical.decPred _) (C c)) : ℝ) := by
    intro c v
    refine (hω v c).trans_eq ?_
    congr 2
    ext u
    simp [C, and_comm]
  exact ⟨C c₁, C c₂, C c₃, hdisj hc₁₂, hdisj hc₁₃, hdisj hc₂₃,
    hupper hcard₁, hupper hcard₂, hupper hcard₃,
    hdeg_color c₁, hdeg_color c₂, hdeg_color c₃⟩

/-- Decidability- and `LocallyFinite`-free wrapper for
`exists_three_matchmakers_of_isRegularOfDegree`, requiring only `[Fintype V]` and
classical `d`-regularity `(by classical exact G.IsRegularOfDegree d)`. -/
theorem exists_three_matchmakers_of_classical_isRegularOfDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) {d : ℕ} {δ₁ : ℝ}
    (hδ_pos : 0 < δ₁) (hδ_le : δ₁ ≤ 1 / 3) (hd : matchmakerDegreeThreshold δ₁ ≤ d)
    (hreg : by classical exact G.IsRegularOfDegree d) :
    ∃ S₁ S₂ S₃ : Finset V,
      Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₂ S₃ ∧
      (#S₁ : ℝ) ≤ δ₁ * Fintype.card V ∧
      (#S₂ : ℝ) ≤ δ₁ * Fintype.card V ∧
      (#S₃ : ℝ) ≤ δ₁ * Fintype.card V ∧
      (∀ v : V, δ₁ * (d : ℝ) / 4 ≤ (#(@Finset.filter V (G.Adj v) (Classical.decPred _) S₁) : ℝ)) ∧
      (∀ v : V, δ₁ * (d : ℝ) / 4 ≤ (#(@Finset.filter V (G.Adj v) (Classical.decPred _) S₂) : ℝ)) ∧
      (∀ v : V, δ₁ * (d : ℝ) / 4 ≤
        (#(@Finset.filter V (G.Adj v) (Classical.decPred _) S₃) : ℝ)) := by
  classical
  have hreg' : G.IsRegularOfDegree d := (isRegularOfDegree_congr _ inferInstance d).mp hreg
  exact exists_three_matchmakers_of_isRegularOfDegree G hδ_pos hδ_le hd hreg'

/-- Neighborhood-intersection form of `exists_three_matchmakers_of_isRegularOfDegree`
under `[DecidableEq V] [DecidableRel G.Adj]`, expressing relative neighbor counts directly as
`#(G.neighborFinset v ∩ Sᵢ)`. -/
theorem exists_three_matchmakers_neighborFinset_of_isRegularOfDegree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {δ₁ : ℝ}
    (hδ_pos : 0 < δ₁) (hδ_le : δ₁ ≤ 1 / 3) (hd : matchmakerDegreeThreshold δ₁ ≤ d)
    (hreg : G.IsRegularOfDegree d) :
    ∃ S₁ S₂ S₃ : Finset V,
      Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₂ S₃ ∧
      (#S₁ : ℝ) ≤ δ₁ * Fintype.card V ∧
      (#S₂ : ℝ) ≤ δ₁ * Fintype.card V ∧
      (#S₃ : ℝ) ≤ δ₁ * Fintype.card V ∧
      (∀ v : V, δ₁ * (d : ℝ) / 4 ≤ (#(G.neighborFinset v ∩ S₁) : ℝ)) ∧
      (∀ v : V, δ₁ * (d : ℝ) / 4 ≤ (#(G.neighborFinset v ∩ S₂) : ℝ)) ∧
      (∀ v : V, δ₁ * (d : ℝ) / 4 ≤ (#(G.neighborFinset v ∩ S₃) : ℝ)) := by
  simpa only [filter_adj_classical_eq_neighborFinset_inter] using
    exists_three_matchmakers_of_isRegularOfDegree G hδ_pos hδ_le hd hreg

/-- Universe-polymorphic existential-threshold formulation of degree splitting: for every
`0 < δ₁ ≤ 1 / 3`, there exists a single natural-number threshold `d₀ : ℕ` depending only on `δ₁`
such that every finite `d`-regular graph of degree `d ≥ d₀` in any universe `Type u` contains three
pairwise disjoint matchmaker subsets `S₁, S₂, S₃`. -/
theorem exists_degree_threshold_three_matchmakers_of_isRegularOfDegree.{u} {δ₁ : ℝ}
    (hδ_pos : 0 < δ₁) (hδ_le : δ₁ ≤ 1 / 3) :
    ∃ d₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [LocallyFinite G] {d : ℕ},
      d₀ ≤ d → G.IsRegularOfDegree d →
      ∃ S₁ S₂ S₃ : Finset V,
        Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₂ S₃ ∧
        (#S₁ : ℝ) ≤ δ₁ * Fintype.card V ∧
        (#S₂ : ℝ) ≤ δ₁ * Fintype.card V ∧
        (#S₃ : ℝ) ≤ δ₁ * Fintype.card V ∧
        (∀ v : V, δ₁ * (d : ℝ) / 4 ≤
          (#(@Finset.filter V (G.Adj v) (Classical.decPred _) S₁) : ℝ)) ∧
        (∀ v : V, δ₁ * (d : ℝ) / 4 ≤
          (#(@Finset.filter V (G.Adj v) (Classical.decPred _) S₂) : ℝ)) ∧
        (∀ v : V, δ₁ * (d : ℝ) / 4 ≤
          (#(@Finset.filter V (G.Adj v) (Classical.decPred _) S₃) : ℝ)) :=
  ⟨matchmakerDegreeThreshold δ₁, fun {_} [_] G [_] {_} hd hreg ↦
    exists_three_matchmakers_of_isRegularOfDegree G hδ_pos hδ_le hd hreg⟩

/-- Every finite `d`-regular simple graph of degree `d ≥ matchmakerDegreeThreshold (48 / 1000)`
(`d ≥ 5158029312`) contains three pairwise disjoint subsets `S₁, S₂, S₃` of size at most
`0.048 * |V|` such that every vertex has at least `0.048 * d / 4` (`0.012 * d`) neighbors in each
`Sᵢ`. -/
theorem exists_three_matchmakers_zero_point_zero_four_eight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [LocallyFinite G] {d : ℕ}
    (hd : matchmakerDegreeThreshold (48 / 1000 : ℝ) ≤ d) (hreg : G.IsRegularOfDegree d) :
    ∃ S₁ S₂ S₃ : Finset V,
      Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₂ S₃ ∧
      (#S₁ : ℝ) ≤ (48 / 1000 : ℝ) * Fintype.card V ∧
      (#S₂ : ℝ) ≤ (48 / 1000 : ℝ) * Fintype.card V ∧
      (#S₃ : ℝ) ≤ (48 / 1000 : ℝ) * Fintype.card V ∧
      (∀ v : V, (48 / 1000 : ℝ) * (d : ℝ) / 4 ≤
        (#(@Finset.filter V (G.Adj v) (Classical.decPred _) S₁) : ℝ)) ∧
      (∀ v : V, (48 / 1000 : ℝ) * (d : ℝ) / 4 ≤
        (#(@Finset.filter V (G.Adj v) (Classical.decPred _) S₂) : ℝ)) ∧
      (∀ v : V, (48 / 1000 : ℝ) * (d : ℝ) / 4 ≤
        (#(@Finset.filter V (G.Adj v) (Classical.decPred _) S₃) : ℝ)) :=
  exists_three_matchmakers_of_isRegularOfDegree G (by norm_num) (by norm_num) hd hreg

/-- There exists a natural-number threshold `d₀` such that every finite `d`-regular simple graph in
universe `Type u` with `d₀ ≤ d` contains three pairwise disjoint subsets `S₁, S₂, S₃` of size at
most `0.048 * |V|` with at least `0.048 * d / 4` neighbors of every vertex in each `Sᵢ`. -/
theorem exists_degree_threshold_three_matchmakers_zero_point_zero_four_eight.{u} :
    ∃ d₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [LocallyFinite G] {d : ℕ},
      d₀ ≤ d → G.IsRegularOfDegree d →
      ∃ S₁ S₂ S₃ : Finset V,
        Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₂ S₃ ∧
        (#S₁ : ℝ) ≤ (48 / 1000 : ℝ) * Fintype.card V ∧
        (#S₂ : ℝ) ≤ (48 / 1000 : ℝ) * Fintype.card V ∧
        (#S₃ : ℝ) ≤ (48 / 1000 : ℝ) * Fintype.card V ∧
        (∀ v : V, (48 / 1000 : ℝ) * (d : ℝ) / 4 ≤
          (#(@Finset.filter V (G.Adj v) (Classical.decPred _) S₁) : ℝ)) ∧
        (∀ v : V, (48 / 1000 : ℝ) * (d : ℝ) / 4 ≤
          (#(@Finset.filter V (G.Adj v) (Classical.decPred _) S₂) : ℝ)) ∧
        (∀ v : V, (48 / 1000 : ℝ) * (d : ℝ) / 4 ≤
          (#(@Finset.filter V (G.Adj v) (Classical.decPred _) S₃) : ℝ)) :=
  exists_degree_threshold_three_matchmakers_of_isRegularOfDegree (by norm_num) (by norm_num)

end DegreeSplitting

/-! ### 4. Concrete Finite Regular Graph Witness -/

section ConcreteWitness

/-- **Concrete `5`-regular non-vacuity witness on `K₆`**: the complete graph `⊤ : SimpleGraph (Fin
6)` is `5`-regular and admits three nonempty pairwise disjoint matchmaker subsets `S₁ = {0, 1}`,
`S₂ = {2, 3}`, `S₃ = {4, 5}` at `δ₁ = 1 / 3`, each of size `2 ≤ (1 / 3) * 6` and containing at
least `1 ≥ (1 / 3) * 5 / 4` neighbor of every vertex `v : Fin 6`. -/
theorem exists_three_matchmakers_top_fin_six :
    (⊤ : SimpleGraph (Fin 6)).IsRegularOfDegree 5 ∧
    ∃ S₁ S₂ S₃ : Finset (Fin 6),
      S₁.Nonempty ∧ S₂.Nonempty ∧ S₃.Nonempty ∧
      Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₂ S₃ ∧
      (#S₁ : ℝ) ≤ (1 / 3 : ℝ) * Fintype.card (Fin 6) ∧
      (#S₂ : ℝ) ≤ (1 / 3 : ℝ) * Fintype.card (Fin 6) ∧
      (#S₃ : ℝ) ≤ (1 / 3 : ℝ) * Fintype.card (Fin 6) ∧
      (∀ v : Fin 6, (1 / 3 : ℝ) * (5 : ℝ) / 4 ≤
        (#(@Finset.filter (Fin 6) ((⊤ : SimpleGraph (Fin 6)).Adj v) (Classical.decPred _) S₁) :
          ℝ)) ∧
      (∀ v : Fin 6, (1 / 3 : ℝ) * (5 : ℝ) / 4 ≤
        (#(@Finset.filter (Fin 6) ((⊤ : SimpleGraph (Fin 6)).Adj v) (Classical.decPred _) S₂) :
          ℝ)) ∧
      (∀ v : Fin 6, (1 / 3 : ℝ) * (5 : ℝ) / 4 ≤
        (#(@Finset.filter (Fin 6) ((⊤ : SimpleGraph (Fin 6)).Adj v) (Classical.decPred _) S₃) :
          ℝ)) := by
  refine ⟨by simpa using IsRegularOfDegree.top (V := Fin 6), {0, 1}, {2, 3}, {4, 5},
    by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [Fintype.card_fin]
  · norm_num [Fintype.card_fin]
  · norm_num [Fintype.card_fin]
  · intro v
    rw [filter_adj_classical_eq_neighborFinset_inter]
    have h1 : 1 ≤ #((⊤ : SimpleGraph (Fin 6)).neighborFinset v ∩ {0, 1}) := by
      revert v; decide
    have h1_real : (1 : ℝ) ≤ (#((⊤ : SimpleGraph (Fin 6)).neighborFinset v ∩ {0, 1}) : ℝ) := by
      exact_mod_cast h1
    linarith
  · intro v
    rw [filter_adj_classical_eq_neighborFinset_inter]
    have h1 : 1 ≤ #((⊤ : SimpleGraph (Fin 6)).neighborFinset v ∩ {2, 3}) := by
      revert v; decide
    have h1_real : (1 : ℝ) ≤ (#((⊤ : SimpleGraph (Fin 6)).neighborFinset v ∩ {2, 3}) : ℝ) := by
      exact_mod_cast h1
    linarith
  · intro v
    rw [filter_adj_classical_eq_neighborFinset_inter]
    have h1 : 1 ≤ #((⊤ : SimpleGraph (Fin 6)).neighborFinset v ∩ {4, 5}) := by
      revert v; decide
    have h1_real : (1 : ℝ) ≤ (#((⊤ : SimpleGraph (Fin 6)).neighborFinset v ∩ {4, 5}) : ℝ) := by
      exact_mod_cast h1
    linarith

end ConcreteWitness

end Papers.arxiv_2305_08442
