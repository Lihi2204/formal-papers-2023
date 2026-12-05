module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryota Eguchi, Fukuhito Ooshita, Michiko
   Inoue, Sébastien Tixeuil, "Meeting Times of Non-atomic Random Walks", arXiv:2305.11590 (v1),
   https://arxiv.org/abs/2305.11590. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11590.Defs

import PaperLib.Probability.CoveringHittingTimes.CyclicTriangle
import PaperLib.Probability.CoveringHittingTimes.TailBounds
import PaperLib.Probability.RandomWalk.ElectricalNetwork.CommuteTime
import TauCeti.Probability.Kernel.Invariance

/-!
# Extended Hitting Times, Triangle Property, and Hidden States

This module formalizes Section 4.1 (`Hitting time of states and triangle property`),
Section 4.2 (`Hidden states`), and Proposition `proposition:averagehit` of Ryota Eguchi,
Fukuhito Ooshita, Michiko Inoue, and Sébastien Tixeuil, *Meeting Times of Non-atomic Random
Walks* (`arXiv:2305.11590v1`), under standard Lean axioms:

* `proposition_averagehit`: one-step first-step decomposition
  `H̃(s₁, s₂) = 1 + (1 / d_{s₁}) ∑_{z ∈ N_as(s₁)} H̃(z, s₂)` for `s₁ ≠ s₂`.
* `extendedHittingTime_inr_of_ne`: `H̃(s_{xy}, s') = 1 + H̃(y, s')` for `s_{xy} ≠ s'`.
* `extendedHittingTime_inl_inl`: `H̃(x, y) = 2 H(x, y)` for `x, y ∈ V`.
* `lemma_neighborhit` and `lemma_neighborhit_neighborFinset`: exact formula for `H̃(x, s_{xy})`.
* `extendedHittingTime_to_inr`: `H̃(s, s_{xy}) = H̃(s, x) + H̃(x, s_{xy})` for `s ≠ s_{xy}`.
* `lemma_originaltriangle` and `lemma_extendedtriangle`: cyclic triangle identities for `H`
  (Coppersmith--Tetali--Winkler) and `H̃`:
  `H̃(x, ȳ) + H̃(y, z̄) + H̃(z, x̄) = H̃(x, z̄) + H̃(z, ȳ) + H̃(y, x̄)`.
* `ehtLe`, `IsHiddenState`, `ehtLe_trans`, `exists_hidden_state`, `ehtLe_inr_inl`, and
  `proposition_hidden_intermediate`: the extended hitting-time preorder `≤_EHT`, its transitivity,
  existence of a minimum (hidden) state, and existence of an intermediate hidden state.

## Source correspondence

* `arxiv.tex`, Section 4.1 (lines 173--240), Section 4.2
  (lines 242--270), and Proposition `proposition:averagehit` (lines 340--346).
-/

public section

namespace Papers.arxiv_2305_11590

open ProbabilityTheory MeasureTheory Finset ENNReal

section HittingIdentities

/-- Discrete measurable space on graph darts. -/
local instance instMeasurableSpaceDartExt {V : Type*} {G : SimpleGraph V} :
    MeasurableSpace G.Dart := ⊤

local instance instMeasurableSingletonClassDartExt {V : Type*} {G : SimpleGraph V} :
    MeasurableSingletonClass G.Dart := ⟨fun _ ↦ trivial⟩

local instance instMeasurableSingletonClassWalkStateExt {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} :
    MeasurableSingletonClass (WalkState G) := by
  refine ⟨fun s ↦ ?_⟩
  cases s with
  | inl v =>
    have h : ({Sum.inl v} : Set (WalkState G)) = Sum.inl '' ({v} : Set V) := by simp
    rw [h]
    exact MeasurableSet.inl_image (measurableSet_singleton v)
  | inr d =>
    have h : ({Sum.inr d} : Set (WalkState G)) = Sum.inr '' ({d} : Set G.Dart) := by simp
    rw [h]
    exact MeasurableSet.inr_image (measurableSet_singleton d)

private lemma lintegral_nonAtomicWalkKernel {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) [Fintype (WalkState G)]
    (s : WalkState G) (f : WalkState G → ℝ≥0∞) :
    ∫⁻ z, f z ∂(nonAtomicWalkKernel G s) =
      ∑ z : WalkState G, nonAtomicWalkKernel G s {z} * f z := by
  rw [lintegral_fintype]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [mul_comm]

private lemma adjacentStates_inr_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (d : G.Dart) :
    adjacentStates G (Sum.inr d) = {Sum.inl d.toProd.2} := by
  ext s
  simp

private lemma mem_adjacentStates_inl_self_dart {V : Type*} [Fintype V] (G : SimpleGraph V)
    (d : G.Dart) :
    (Sum.inr d : WalkState G) ∈ adjacentStates G (Sum.inl d.toProd.1) :=
  (mem_adjacentStates_inl_iff G d.toProd.1 (Sum.inr d)).mpr ⟨d, rfl, rfl⟩

/-- **First-step average identity for extended hitting times** (`proposition:averagehit`):
for any distinct states `s₁ ≠ s₂` on a connected finite nontrivial graph `G`,
`H̃(s₁, s₂) = 1 + (1 / d_{s₁}) * ∑ z ∈ N_as(s₁), H̃(z, s₂)`. -/
theorem proposition_averagehit {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    {s₁ s₂ : WalkState G} (hne : s₁ ≠ s₂) :
    extendedHittingTime G s₁ s₂ =
      1 + (1 / (stateDegree G s₁ : ℝ)) *
        ∑ z ∈ adjacentStates G s₁, extendedHittingTime G z s₂ := by
  classical
  have h1 := (nonAtomicWalkKernel G).meanSetHittingTime_eq_one_add_lintegral
    (measurableSet_singleton s₂) (Set.mem_singleton_iff.not.mpr hne)
  simp only [← (nonAtomicWalkKernel G).meanHittingTime_def] at h1
  rw [lintegral_nonAtomicWalkKernel] at h1
  have hdeg_pos : 0 < stateDegree G s₁ :=
    lt_of_lt_of_le Nat.zero_lt_one (one_le_stateDegree_of_connected hG s₁)
  have hfin_z : ∀ z : WalkState G,
      nonAtomicWalkKernel G s₁ {z} * (nonAtomicWalkKernel G).meanHittingTime z s₂ ≠ ⊤ :=
    fun z ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (extendedHittingTime_ne_top hG z s₂)
  have hfin_sum :
      (∑ z : WalkState G,
        nonAtomicWalkKernel G s₁ {z} * (nonAtomicWalkKernel G).meanHittingTime z s₂) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun z _ ↦ hfin_z z
  have hreal := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add ENNReal.one_ne_top hfin_sum, ENNReal.toReal_one,
    ENNReal.toReal_sum (fun z _ ↦ hfin_z z)] at hreal
  rw [extendedHittingTime_def, hreal]
  congr 1
  have hterm :
      ∑ z : WalkState G,
        (nonAtomicWalkKernel G s₁ {z} * (nonAtomicWalkKernel G).meanHittingTime z s₂).toReal =
      ∑ z : WalkState G,
        if z ∈ adjacentStates G s₁ then
          (stateDegree G s₁ : ℝ)⁻¹ * extendedHittingTime G z s₂
        else 0 := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [nonAtomicWalkKernel_apply_singleton_of_pos G hdeg_pos z]
    by_cases hz : z ∈ adjacentStates G s₁
    · simp [hz, ENNReal.toReal_mul, extendedHittingTime_def]
    · simp [hz]
  rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, one_div]

/-- From an intermediate state `s_{xy} = Sum.inr d`, any distinct target `s'` is reached by first
stepping deterministically to `y = Sum.inl d.toProd.2`: `H̃(s_{xy}, s') = 1 + H̃(y, s')`. -/
theorem extendedHittingTime_inr_of_ne {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    (d : G.Dart) {s' : WalkState G} (hne : (Sum.inr d : WalkState G) ≠ s') :
    extendedHittingTime G (Sum.inr d) s' =
      1 + extendedHittingTime G (Sum.inl d.toProd.2) s' := by
  rw [proposition_averagehit hG hne, adjacentStates_inr_eq]
  simp

private lemma origHittingTime_ne_top {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    (x y : V) :
    G.randomWalkKernel.meanHittingTime x y ≠ ⊤ := by
  have : Kernel.IsIrreducible Measure.count G.randomWalkKernel :=
    G.isIrreducible_randomWalkKernel hG
  exact G.randomWalkKernel.meanHittingTime_ne_top_of_isIrreducible x y

private lemma degree_pos_of_connected {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) [DecidableRel G.Adj] (u : V) :
    0 < G.degree u := by
  have h1 := one_le_stateDegree_of_connected hG (Sum.inl u)
  rw [stateDegree_inl_eq_degree] at h1
  exact lt_of_lt_of_le Nat.zero_lt_one h1

private lemma vertexConductance_unitConductance_eq_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    vertexConductance G.unitConductance u = (G.degree u : ℝ) := by
  have hcard : (G.neighborSet u).ncard = G.degree u := by
    have h1 : (G.neighborFinset u : Set V).ncard = (G.neighborFinset u).card :=
      Set.ncard_coe_finset _
    rw [SimpleGraph.coe_neighborFinset, SimpleGraph.card_neighborFinset_eq_degree] at h1
    exact h1
  rw [SimpleGraph.vertexConductance_unitConductance, hcard]

private lemma origHittingTime_eq_one_add_avg {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    [DecidableRel G.Adj] {u y : V} (huy : u ≠ y) :
    origHittingTime G u y =
      1 + (G.degree u : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset u, origHittingTime G w y := by
  classical
  have h1 := G.randomWalkKernel.meanSetHittingTime_eq_one_add_lintegral
    (measurableSet_singleton y) (Set.mem_singleton_iff.not.mpr huy)
  simp only [← G.randomWalkKernel.meanHittingTime_def] at h1
  rw [lintegral_fintype] at h1
  have hfin_w : ∀ w : V,
      G.randomWalkKernel.meanHittingTime w y * G.randomWalkKernel u {w} ≠ ⊤ :=
    fun w ↦ ENNReal.mul_ne_top (origHittingTime_ne_top hG w y) (measure_ne_top _ _)
  have hfin_sum :
      (∑ w : V, G.randomWalkKernel.meanHittingTime w y * G.randomWalkKernel u {w}) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun w _ ↦ hfin_w w
  have hreal := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add ENNReal.one_ne_top hfin_sum, ENNReal.toReal_one,
    ENNReal.toReal_sum (fun w _ ↦ hfin_w w)] at hreal
  rw [origHittingTime_def, hreal]
  congr 1
  have hvc := vertexConductance_unitConductance_eq_degree G u
  have hvc_pos : 0 < vertexConductance G.unitConductance u := by
    rw [hvc]
    exact Nat.cast_pos.mpr (degree_pos_of_connected hG u)
  have hterm :
      ∑ w : V, (G.randomWalkKernel.meanHittingTime w y * G.randomWalkKernel u {w}).toReal =
      ∑ w : V,
        if w ∈ G.neighborFinset u then (G.degree u : ℝ)⁻¹ * origHittingTime G w y else 0 := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [mul_comm, ENNReal.toReal_mul]
    have hprob : (G.randomWalkKernel u {w}).toReal =
        if w ∈ G.neighborFinset u then (G.degree u : ℝ)⁻¹ else 0 := by
      change (G.randomWalkKernel u).real {w} = _
      rw [G.randomWalkKernel_def, conductanceKernel_real_singleton_of_pos hvc_pos w, hvc]
      by_cases hw : w ∈ G.neighborFinset u
      · have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
        simp [hw, SimpleGraph.unitConductance_of_adj hadj, div_eq_inv_mul]
      · have hnad : ¬ G.Adj u w := fun h ↦ hw ((G.mem_neighborFinset u w).mpr h)
        simp [hw, SimpleGraph.unitConductance_of_not_adj hnad]
    rw [hprob, ← origHittingTime_def]
    split_ifs <;> ring
  rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]

/-- **Original-vertex hitting time doubling**: for any two vertices `x, y ∈ V`, the extended
expected hitting time in `V ∪ S_intm` equals twice the original expected hitting time in `G`:
`H̃(x, y) = 2 H(x, y)`. -/
theorem extendedHittingTime_inl_inl {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    (x y : V) :
    extendedHittingTime G (Sum.inl x) (Sum.inl y) = 2 * origHittingTime G x y := by
  classical
  let g : WalkState G → ℝ≥0∞
    | Sum.inl u => ENNReal.ofReal (2 * origHittingTime G u y)
    | Sum.inr d => ENNReal.ofReal (1 + 2 * origHittingTime G d.toProd.2 y)
  have : Kernel.IsIrreducible Measure.count (nonAtomicWalkKernel G) :=
    isIrreducible_nonAtomicWalkKernel hG
  have hg_eq : g (Sum.inl x) =
      (nonAtomicWalkKernel G).meanSetHittingTime {Sum.inl y} (Sum.inl x) := by
    refine (nonAtomicWalkKernel G).eq_meanSetHittingTime_of_finite
      (measurableSet_singleton (Sum.inl y)) Measurable.of_discrete ?_ ?_ ?_
      (fun s ↦ (nonAtomicWalkKernel G).exists_pos_pow_apply_singleton s (Sum.inl y)) (Sum.inl x)
    · intro s
      cases s <;> exact ENNReal.ofReal_ne_top
    · intro s hs
      rw [Set.mem_singleton_iff] at hs
      subst hs
      simp [g]
    · intro s hs
      rw [Set.mem_singleton_iff] at hs
      rw [lintegral_nonAtomicWalkKernel]
      cases s with
      | inr d =>
        have hsum :
            (∑ z : WalkState G, nonAtomicWalkKernel G (Sum.inr d) {z} * g z) =
              g (Sum.inl d.toProd.2) := by
          rw [Finset.sum_eq_single (Sum.inl d.toProd.2)]
          · simp [nonAtomicWalkKernel_inr_apply_singleton]
          · intro z _ hz
            simp [nonAtomicWalkKernel_inr_apply_singleton, hz]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [hsum]
        have hnonneg : 0 ≤ 2 * origHittingTime G d.toProd.2 y :=
          mul_nonneg zero_le_two (origHittingTime_nonneg G d.toProd.2 y)
        simp only [g]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hnonneg]
      | inl u =>
        have huy : u ≠ y := fun h ↦ hs (congrArg Sum.inl h)
        have hdeg_pos : 0 < stateDegree G (Sum.inl u) :=
          lt_of_lt_of_le Nat.zero_lt_one (one_le_stateDegree_of_connected hG (Sum.inl u))
        have hsum_adj :
            (∑ z : WalkState G, nonAtomicWalkKernel G (Sum.inl u) {z} * g z) =
              (stateDegree G (Sum.inl u) : ℝ≥0∞)⁻¹ *
                ∑ z ∈ adjacentStates G (Sum.inl u), g z := by
          have hite :
              ∑ z : WalkState G, nonAtomicWalkKernel G (Sum.inl u) {z} * g z =
              ∑ z : WalkState G,
                if z ∈ adjacentStates G (Sum.inl u) then
                  (stateDegree G (Sum.inl u) : ℝ≥0∞)⁻¹ * g z
                else 0 := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [nonAtomicWalkKernel_apply_singleton_of_pos G hdeg_pos z]
            split_ifs <;> simp
          rw [hite, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
        rw [hsum_adj]
        have hbij :
            ∑ z ∈ adjacentStates G (Sum.inl u), g z =
              ∑ w ∈ G.neighborFinset u, ENNReal.ofReal (1 + 2 * origHittingTime G w y) := by
          refine Finset.sum_bij (fun z _ ↦ destVertex G z) ?_ ?_ ?_ ?_
          · intro z hz
            obtain ⟨d, hfst, rfl⟩ := (mem_adjacentStates_inl_iff G u z).mp hz
            rw [destVertex_inr, SimpleGraph.mem_neighborFinset, ← hfst]
            exact d.adj
          · intro z₁ hz₁ z₂ hz₂ heq
            obtain ⟨d₁, hfst₁, rfl⟩ := (mem_adjacentStates_inl_iff G u z₁).mp hz₁
            obtain ⟨d₂, hfst₂, rfl⟩ := (mem_adjacentStates_inl_iff G u z₂).mp hz₂
            simp only [destVertex_inr] at heq
            have hd : d₁ = d₂ :=
              SimpleGraph.Dart.ext _ _ (Prod.ext (hfst₁.trans hfst₂.symm) heq)
            rw [hd]
          · intro w hw
            rw [SimpleGraph.mem_neighborFinset] at hw
            let d : G.Dart := ⟨(u, w), hw⟩
            exact ⟨Sum.inr d, (mem_adjacentStates_inl_iff G u (Sum.inr d)).mpr ⟨d, rfl, rfl⟩, rfl⟩
          · intro z hz
            obtain ⟨d, _, rfl⟩ := (mem_adjacentStates_inl_iff G u z).mp hz
            rfl
        rw [hbij, stateDegree_inl_eq_degree]
        have hsum_ofReal :
            ∑ w ∈ G.neighborFinset u, ENNReal.ofReal (1 + 2 * origHittingTime G w y) =
              ENNReal.ofReal (∑ w ∈ G.neighborFinset u, (1 + 2 * origHittingTime G w y)) := by
          symm
          refine ENNReal.ofReal_sum_of_nonneg fun w _ ↦ ?_
          linarith [origHittingTime_nonneg G w y]
        rw [hsum_ofReal]
        have hdeg_ne : (G.degree u : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (degree_pos_of_connected hG u).ne'
        have hinv : (G.degree u : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((G.degree u : ℝ)⁻¹) := by
          rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (degree_pos_of_connected hG u)),
            ENNReal.ofReal_natCast]
        have hsum_nonneg :
            0 ≤ ∑ w ∈ G.neighborFinset u, (1 + 2 * origHittingTime G w y) :=
          Finset.sum_nonneg fun w _ ↦ by linarith [origHittingTime_nonneg G w y]
        rw [hinv, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
          ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one
            (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hsum_nonneg)]
        simp only [g]
        congr 1
        have hrec := origHittingTime_eq_one_add_avg hG huy
        have hsplit_sum :
            ∑ w ∈ G.neighborFinset u, (1 + 2 * origHittingTime G w y) =
              (G.degree u : ℝ) + 2 * ∑ w ∈ G.neighborFinset u, origHittingTime G w y := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
            SimpleGraph.card_neighborFinset_eq_degree, ← Finset.mul_sum]
        rw [hsplit_sum, mul_add, inv_mul_cancel₀ hdeg_ne]
        linarith
  have hreal := congrArg ENNReal.toReal hg_eq
  have hnonneg : 0 ≤ 2 * origHittingTime G x y :=
    mul_nonneg zero_le_two (origHittingTime_nonneg G x y)
  rw [extendedHittingTime_def]
  simp only [g, ENNReal.toReal_ofReal hnonneg,
    ← (nonAtomicWalkKernel G).meanHittingTime_def] at hreal
  exact hreal.symm

private noncomputable def dartReturnTarget {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (instDec : DecidableEq (WalkState G))
    (d : G.Dart) : ℝ :=
  2 * (stateDegree G (Sum.inl d.toProd.1) : ℝ) - 1 +
    ∑ z ∈ @Finset.erase _ instDec (adjacentStates G (Sum.inl d.toProd.1)) (Sum.inr d),
      extendedHittingTime G (Sum.inl (destVertex G z)) (Sum.inl d.toProd.1)

private lemma one_le_dartReturnTarget {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    (instDec : DecidableEq (WalkState G)) (d : G.Dart) :
    1 ≤ dartReturnTarget G instDec d := by
  have hdeg : (1 : ℝ) ≤ (stateDegree G (Sum.inl d.toProd.1) : ℝ) :=
    Nat.one_le_cast.mpr (one_le_stateDegree_of_connected hG (Sum.inl d.toProd.1))
  have hsum :
      0 ≤ ∑ z ∈ @Finset.erase _ instDec (adjacentStates G (Sum.inl d.toProd.1)) (Sum.inr d),
        extendedHittingTime G (Sum.inl (destVertex G z)) (Sum.inl d.toProd.1) :=
    Finset.sum_nonneg fun z _ ↦ extendedHittingTime_nonneg G _ _
  unfold dartReturnTarget
  linarith

private lemma extendedHittingTime_to_inr_eq_add_dartReturnTarget {V : Type*} [Fintype V]
    [Nontrivial V] [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V}
    (hG : G.Connected) [DecidableEq (WalkState G)] {s : WalkState G} {d : G.Dart}
    (hne : s ≠ Sum.inr d) :
    extendedHittingTime G s (Sum.inr d) =
      extendedHittingTime G s (Sum.inl d.toProd.1) + dartReturnTarget G ‹_› d := by
  classical
  let x := d.toProd.1
  let T := dartReturnTarget G ‹_› d
  have hT_pos : 0 ≤ T := le_trans zero_le_one (one_le_dartReturnTarget hG ‹_› d)
  let g : WalkState G → ℝ≥0∞ := fun s' ↦
    if s' = Sum.inr d then 0
    else ENNReal.ofReal (extendedHittingTime G s' (Sum.inl x) + T)
  have : Kernel.IsIrreducible Measure.count (nonAtomicWalkKernel G) :=
    isIrreducible_nonAtomicWalkKernel hG
  have hg_eq : g s = (nonAtomicWalkKernel G).meanSetHittingTime {Sum.inr d} s := by
    refine (nonAtomicWalkKernel G).eq_meanSetHittingTime_of_finite
      (measurableSet_singleton (Sum.inr d)) Measurable.of_discrete ?_ ?_ ?_
      (fun s' ↦ (nonAtomicWalkKernel G).exists_pos_pow_apply_singleton s' (Sum.inr d)) s
    · intro s'
      dsimp [g]
      split_ifs
      · exact ENNReal.zero_ne_top
      · exact ENNReal.ofReal_ne_top
    · intro s' hs'
      rw [Set.mem_singleton_iff] at hs'
      simp [g, hs']
    · intro s' hs'
      rw [Set.mem_singleton_iff] at hs'
      have hdeg_pos : 0 < stateDegree G s' :=
        lt_of_lt_of_le Nat.zero_lt_one (one_le_stateDegree_of_connected hG s')
      have hdeg_ne : (stateDegree G s' : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr hdeg_pos.ne'
      rw [lintegral_nonAtomicWalkKernel]
      have hsum_adj :
          (∑ z : WalkState G, nonAtomicWalkKernel G s' {z} * g z) =
            (stateDegree G s' : ℝ≥0∞)⁻¹ * ∑ z ∈ adjacentStates G s', g z := by
        have hite :
            ∑ z : WalkState G, nonAtomicWalkKernel G s' {z} * g z =
            ∑ z : WalkState G,
              if z ∈ adjacentStates G s' then
                (stateDegree G s' : ℝ≥0∞)⁻¹ * g z
              else 0 := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [nonAtomicWalkKernel_apply_singleton_of_pos G hdeg_pos z]
          split_ifs <;> simp
        rw [hite, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
      rw [hsum_adj]
      have hinv : (stateDegree G s' : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((stateDegree G s' : ℝ)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hdeg_pos), ENNReal.ofReal_natCast]
      by_cases hs'x : s' = Sum.inl x
      · subst hs'x
        have hmem_d : (Sum.inr d : WalkState G) ∈ adjacentStates G (Sum.inl x) :=
          mem_adjacentStates_inl_self_dart G d
        have herase :
            ∑ z ∈ adjacentStates G (Sum.inl x), g z =
              ∑ z ∈ (adjacentStates G (Sum.inl x)).erase (Sum.inr d),
                ENNReal.ofReal (extendedHittingTime G z (Sum.inl x) + T) := by
          rw [← Finset.add_sum_erase _ _ hmem_d]
          have hd_zero : g (Sum.inr d) = 0 := by simp [g]
          rw [hd_zero, zero_add]
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hzd : z ≠ Sum.inr d := (Finset.mem_erase.mp hz).1
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hzd
        rw [herase]
        have hsum_ofReal :
            ∑ z ∈ (adjacentStates G (Sum.inl x)).erase (Sum.inr d),
              ENNReal.ofReal (extendedHittingTime G z (Sum.inl x) + T) =
            ENNReal.ofReal
              (∑ z ∈ (adjacentStates G (Sum.inl x)).erase (Sum.inr d),
                (extendedHittingTime G z (Sum.inl x) + T)) := by
          symm
          refine ENNReal.ofReal_sum_of_nonneg fun z _ ↦ ?_
          linarith [extendedHittingTime_nonneg G z (Sum.inl x)]
        rw [hsum_ofReal]
        have hsum_nonneg :
            0 ≤ ∑ z ∈ (adjacentStates G (Sum.inl x)).erase (Sum.inr d),
              (extendedHittingTime G z (Sum.inl x) + T) :=
          Finset.sum_nonneg fun z _ ↦ by linarith [extendedHittingTime_nonneg G z (Sum.inl x)]
        rw [hinv, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
          ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one
            (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hsum_nonneg)]
        simp only [g, hs', ↓reduceIte, extendedHittingTime_self, zero_add]
        congr 1
        have hterm_expand :
            ∑ z ∈ (adjacentStates G (Sum.inl x)).erase (Sum.inr d),
              (extendedHittingTime G z (Sum.inl x) + T) =
            ∑ z ∈ (adjacentStates G (Sum.inl x)).erase (Sum.inr d),
              (1 + extendedHittingTime G (Sum.inl (destVertex G z)) (Sum.inl x) + T) := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          obtain ⟨dz, _, rfl⟩ :=
            (mem_adjacentStates_inl_iff G x z).mp (Finset.mem_of_mem_erase hz)
          rw [extendedHittingTime_inr_of_ne hG dz (by simp), destVertex_inr]
        rw [hterm_expand]
        have hcard :
            (((adjacentStates G (Sum.inl x)).erase (Sum.inr d)).card : ℝ) =
              (stateDegree G (Sum.inl x) : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem hmem_d, ← stateDegree_def,
            Nat.cast_sub (one_le_stateDegree_of_connected hG (Sum.inl x)), Nat.cast_one]
        have hsum_split :
            ∑ z ∈ (adjacentStates G (Sum.inl x)).erase (Sum.inr d),
              (1 + extendedHittingTime G (Sum.inl (destVertex G z)) (Sum.inl x) + T) =
            ((stateDegree G (Sum.inl x) : ℝ) - 1) * (1 + T) +
              ∑ z ∈ (adjacentStates G (Sum.inl x)).erase (Sum.inr d),
                extendedHittingTime G (Sum.inl (destVertex G z)) (Sum.inl x) := by
          have h1 :
              ∑ z ∈ (adjacentStates G (Sum.inl x)).erase (Sum.inr d),
                (1 + extendedHittingTime G (Sum.inl (destVertex G z)) (Sum.inl x) + T) =
              ∑ z ∈ (adjacentStates G (Sum.inl x)).erase (Sum.inr d),
                ((1 + T) + extendedHittingTime G (Sum.inl (destVertex G z)) (Sum.inl x)) :=
            Finset.sum_congr rfl fun z _ ↦ by ring
          rw [h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
        rw [hsum_split]
        have hT_eq :
            T = 2 * (stateDegree G (Sum.inl x) : ℝ) - 1 +
              ∑ z ∈ (adjacentStates G (Sum.inl x)).erase (Sum.inr d),
                extendedHittingTime G (Sum.inl (destVertex G z)) (Sum.inl x) := rfl
        have hcancel :
            (stateDegree G (Sum.inl x) : ℝ)⁻¹ * (stateDegree G (Sum.inl x) : ℝ) = 1 :=
          inv_mul_cancel₀ hdeg_ne
        calc T = (stateDegree G (Sum.inl x) : ℝ)⁻¹ *
                ((stateDegree G (Sum.inl x) : ℝ) * T) := by
              rw [← mul_assoc, hcancel, one_mul]
          _ = 1 + (stateDegree G (Sum.inl x) : ℝ)⁻¹ *
                (((stateDegree G (Sum.inl x) : ℝ) - 1) * (1 + T) +
                  ∑ z ∈ (adjacentStates G (Sum.inl x)).erase (Sum.inr d),
                    extendedHittingTime G (Sum.inl (destVertex G z)) (Sum.inl x)) := by
              have hlin :
                  (stateDegree G (Sum.inl x) : ℝ) * T =
                    (stateDegree G (Sum.inl x) : ℝ) +
                      (((stateDegree G (Sum.inl x) : ℝ) - 1) * (1 + T) +
                        ∑ z ∈ (adjacentStates G (Sum.inl x)).erase (Sum.inr d),
                          extendedHittingTime G (Sum.inl (destVertex G z)) (Sum.inl x)) := by
                linarith [hT_eq]
              rw [hlin, mul_add, hcancel]
      · have hnot_mem : (Sum.inr d : WalkState G) ∉ adjacentStates G s' := by
          intro hmem
          cases s' with
          | inr d₀ =>
            rw [adjacentStates_inr_eq, Finset.mem_singleton] at hmem
            cases hmem
          | inl u =>
            obtain ⟨d', hfst, heq⟩ := (mem_adjacentStates_inl_iff G u (Sum.inr d)).mp hmem
            cases heq
            exact hs'x (congrArg Sum.inl hfst.symm)
        have hall :
            ∑ z ∈ adjacentStates G s', g z =
              ∑ z ∈ adjacentStates G s',
                ENNReal.ofReal (extendedHittingTime G z (Sum.inl x) + T) := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          have hzd : z ≠ Sum.inr d := fun h ↦ hnot_mem (h ▸ hz)
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hzd
        rw [hall]
        have hsum_ofReal :
            ∑ z ∈ adjacentStates G s',
              ENNReal.ofReal (extendedHittingTime G z (Sum.inl x) + T) =
            ENNReal.ofReal
              (∑ z ∈ adjacentStates G s', (extendedHittingTime G z (Sum.inl x) + T)) := by
          symm
          refine ENNReal.ofReal_sum_of_nonneg fun z _ ↦ ?_
          linarith [extendedHittingTime_nonneg G z (Sum.inl x)]
        rw [hsum_ofReal]
        have hsum_nonneg :
            0 ≤ ∑ z ∈ adjacentStates G s', (extendedHittingTime G z (Sum.inl x) + T) :=
          Finset.sum_nonneg fun z _ ↦ by linarith [extendedHittingTime_nonneg G z (Sum.inl x)]
        rw [hinv, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
          ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one
            (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hsum_nonneg)]
        simp only [g, hs', ↓reduceIte]
        congr 1
        have havg := proposition_averagehit hG hs'x
        have hsum_split :
            ∑ z ∈ adjacentStates G s', (extendedHittingTime G z (Sum.inl x) + T) =
              (∑ z ∈ adjacentStates G s', extendedHittingTime G z (Sum.inl x)) +
                (stateDegree G s' : ℝ) * T := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← stateDegree_def]
        rw [hsum_split, mul_add, ← mul_assoc, inv_mul_cancel₀ hdeg_ne, one_mul, one_div] at *
        linarith
  have hreal := congrArg ENNReal.toReal hg_eq
  have hnonneg : 0 ≤ extendedHittingTime G s (Sum.inl x) + T :=
    add_nonneg (extendedHittingTime_nonneg G s (Sum.inl x)) hT_pos
  rw [extendedHittingTime_def]
  simp only [g, hne, ↓reduceIte, ENNReal.toReal_ofReal hnonneg,
    ← (nonAtomicWalkKernel G).meanHittingTime_def] at hreal
  exact hreal.symm

/-- **Expected hitting time to an adjacent intermediate state** (`lma:neighborhit`, state-degree
form): for any dart `d : G.Dart` representing `s_{xy}` (`x = d.toProd.1`, `y = d.toProd.2`),
`H̃(x, s_{xy}) = 2 d_x - 1 + ∑ z ∈ N_as(x) \ {s_{xy}}, H̃(g(z), x)`. -/
theorem lemma_neighborhit {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    (d : G.Dart) :
    extendedHittingTime G (Sum.inl d.toProd.1) (Sum.inr d) =
      2 * (stateDegree G (Sum.inl d.toProd.1) : ℝ) - 1 +
        ∑ z ∈ @Finset.erase _ (Classical.decEq _)
            (adjacentStates G (Sum.inl d.toProd.1)) (Sum.inr d),
          extendedHittingTime G (Sum.inl (destVertex G z)) (Sum.inl d.toProd.1) := by
  classical
  have h := @extendedHittingTime_to_inr_eq_add_dartReturnTarget _ _ _ _ _ _ hG (Classical.decEq _)
    (Sum.inl d.toProd.1) d (by simp)
  rw [extendedHittingTime_self, zero_add] at h
  exact h

/-- **Expected hitting time to an adjacent intermediate state** (`lma:neighborhit`, graph
neighborhood form): for any dart `d : G.Dart` (`x = d.toProd.1`, `y = d.toProd.2`),
`H̃(x, s_{xy}) = 2 deg_G(x) - 1 + ∑ z ∈ N_G(x) \ {y}, H̃(z, x)`. -/
theorem lemma_neighborhit_neighborFinset {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    [DecidableEq V] [DecidableRel G.Adj] (d : G.Dart) :
    extendedHittingTime G (Sum.inl d.toProd.1) (Sum.inr d) =
      2 * (G.degree d.toProd.1 : ℝ) - 1 +
        ∑ z ∈ (G.neighborFinset d.toProd.1).erase d.toProd.2,
          extendedHittingTime G (Sum.inl z) (Sum.inl d.toProd.1) := by
  have hnb := lemma_neighborhit hG d
  rw [stateDegree_inl_eq_degree] at hnb
  rw [hnb]
  congr 1
  refine Finset.sum_bij (fun z _ ↦ destVertex G z) ?_ ?_ ?_ ?_
  · intro z hz
    rw [@Finset.mem_erase _ (Classical.decEq _)] at hz
    rw [Finset.mem_erase]
    obtain ⟨dz, hfst, rfl⟩ := (mem_adjacentStates_inl_iff G d.toProd.1 z).mp hz.2
    refine ⟨?_, ?_⟩
    · intro h2
      apply hz.1
      congr 1
      exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst h2)
    · rw [destVertex_inr, SimpleGraph.mem_neighborFinset, ← hfst]
      exact dz.adj
  · intro z₁ hz₁ z₂ hz₂ heq
    obtain ⟨d₁, hfst₁, rfl⟩ :=
      (mem_adjacentStates_inl_iff G d.toProd.1 z₁).mp
        (@Finset.mem_of_mem_erase _ (Classical.decEq _) _ _ _ hz₁)
    obtain ⟨d₂, hfst₂, rfl⟩ :=
      (mem_adjacentStates_inl_iff G d.toProd.1 z₂).mp
        (@Finset.mem_of_mem_erase _ (Classical.decEq _) _ _ _ hz₂)
    simp only [destVertex_inr] at heq
    have hd : d₁ = d₂ := SimpleGraph.Dart.ext _ _ (Prod.ext (hfst₁.trans hfst₂.symm) heq)
    rw [hd]
  · intro w hw
    rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hw
    let dw : G.Dart := ⟨(d.toProd.1, w), hw.2⟩
    refine ⟨Sum.inr dw,
      (@Finset.mem_erase _ (Classical.decEq _) _ _ _).mpr
        ⟨?_, mem_adjacentStates_inl_self_dart G dw⟩, rfl⟩
    intro hdw
    have hd : dw = d := Sum.inr.inj hdw
    exact hw.1 (congrArg (fun q : G.Dart ↦ q.toProd.2) hd)
  · intro z _
    rfl

/-- **Decomposition of hitting time to an intermediate state**: for any dart `d : G.Dart`
(`s_{xy} = Sum.inr d` with `x = d.toProd.1`) and any state `s ≠ s_{xy}`, reaching `s_{xy}` from
`s` passes through `x`: `H̃(s, s_{xy}) = H̃(s, x) + H̃(x, s_{xy})`. -/
theorem extendedHittingTime_to_inr {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    {s : WalkState G} {d : G.Dart} (hne : s ≠ Sum.inr d) :
    extendedHittingTime G s (Sum.inr d) =
      extendedHittingTime G s (Sum.inl d.toProd.1) +
        extendedHittingTime G (Sum.inl d.toProd.1) (Sum.inr d) := by
  classical
  rw [@extendedHittingTime_to_inr_eq_add_dartReturnTarget
      _ _ _ _ _ _ hG (Classical.decEq _) s d hne,
    lemma_neighborhit hG d]
  rfl

end HittingIdentities

section TriangleProperty

/-- **Original cyclic triangle property** (`lma:originaltriangle`, Coppersmith--Tetali--Winkler):
for any three vertices `x, y, z ∈ V` in a connected finite nontrivial graph `G`,
`H(x, y) + H(y, z) + H(z, x) = H(x, z) + H(z, y) + H(y, x)`. -/
theorem lemma_originaltriangle {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    (x y z : V) :
    origHittingTime G x y + origHittingTime G y z + origHittingTime G z x =
      origHittingTime G x z + origHittingTime G z y + origHittingTime G y x := by
  simpa only [origHittingTime_def] using G.meanHittingTime_randomWalkKernel_cyclic_add hG x y z

private lemma sum_neighborFinset_origHittingTime_to_self {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    [DecidableRel G.Adj] (u : V) :
    ∑ w ∈ G.neighborFinset u, origHittingTime G w u =
      totalConductance G.unitConductance - (G.degree u : ℝ) := by
  classical
  have htot_pos : 0 < totalConductance G.unitConductance := by
    obtain ⟨p, q, hpq⟩ := exists_pair_ne V
    have hfin := origHittingTime_ne_top hG p q
    simp only [G.randomWalkKernel_def] at hfin
    exact totalConductance_pos_of_meanHittingTime_ne_top hpq hfin
  let π : Measure V :=
    (ENNReal.ofReal (totalConductance G.unitConductance))⁻¹ •
      conductanceMeasure G.unitConductance
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_inv_totalConductance_smul_conductanceMeasure htot_pos
  have hrev : G.randomWalkKernel.IsReversible π := by
    rw [G.randomWalkKernel_def, Kernel.isReversible_iff_singleton]
    intro p q
    have hbase := (Kernel.isReversible_iff_singleton.mp
      (isReversible_conductanceKernel G.isConductanceNetwork_unitConductance)) p q
    simp only [π, smul_apply, smul_eq_mul]
    calc (ENNReal.ofReal (totalConductance G.unitConductance))⁻¹ *
            conductanceMeasure G.unitConductance {p} *
            conductanceKernel G.unitConductance p {q}
        = (ENNReal.ofReal (totalConductance G.unitConductance))⁻¹ *
            (conductanceMeasure G.unitConductance {p} *
              conductanceKernel G.unitConductance p {q}) := by ring
      _ = (ENNReal.ofReal (totalConductance G.unitConductance))⁻¹ *
            (conductanceMeasure G.unitConductance {q} *
              conductanceKernel G.unitConductance q {p}) := by rw [hbase]
      _ = (ENNReal.ofReal (totalConductance G.unitConductance))⁻¹ *
            conductanceMeasure G.unitConductance {q} *
            conductanceKernel G.unitConductance q {p} := by ring
  have hbal : ∀ p q : V,
      (π {p}).toReal * (G.randomWalkKernel p).real {q} =
        (π {q}).toReal * (G.randomWalkKernel q).real {p} := by
    intro p q
    have h := (Kernel.isReversible_iff_singleton.mp hrev) p q
    have hr := congrArg ENNReal.toReal h
    simpa [Measure.real, ENNReal.toReal_mul] using hr
  have hprob_sum : ∀ q : V, ∑ p : V, (G.randomWalkKernel q).real {p} = 1 := by
    intro q
    have h := sum_measure_singleton (μ := G.randomWalkKernel q) (s := Finset.univ)
    have hr := congrArg ENNReal.toReal h
    rw [Finset.coe_univ, measure_univ, ENNReal.toReal_one,
      ENNReal.toReal_sum (fun p _ ↦ measure_ne_top _ _)] at hr
    simpa [Measure.real] using hr
  have hpi_sum : ∑ p : V, (π {p}).toReal = 1 := by
    have h := sum_measure_singleton (μ := π) (s := Finset.univ)
    have hr := congrArg ENNReal.toReal h
    have huniv : π Set.univ = 1 := by
      simp [π, conductanceMeasure_univ, ENNReal.inv_mul_cancel
        (ENNReal.ofReal_pos.mpr htot_pos).ne' ENNReal.ofReal_ne_top]
    rw [Finset.coe_univ, huniv, ENNReal.toReal_one,
      ENNReal.toReal_sum (fun p _ ↦ measure_ne_top _ _)] at hr
    exact hr
  let lap : V → ℝ := fun p ↦
    origHittingTime G p u - ∑ q : V, (G.randomWalkKernel p).real {q} * origHittingTime G q u
  have hlap_zero : ∑ p : V, (π {p}).toReal * lap p = 0 := by
    have h1 :
        ∑ p : V, (π {p}).toReal *
            ∑ q : V, (G.randomWalkKernel p).real {q} * origHittingTime G q u =
          ∑ q : V, (π {q}).toReal * origHittingTime G q u := by
      calc ∑ p : V, (π {p}).toReal *
              ∑ q : V, (G.randomWalkKernel p).real {q} * origHittingTime G q u
          = ∑ p : V, ∑ q : V,
              ((π {p}).toReal * (G.randomWalkKernel p).real {q}) * origHittingTime G q u := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ ↦ by ring
        _ = ∑ q : V, ∑ p : V,
              ((π {q}).toReal * (G.randomWalkKernel q).real {p}) * origHittingTime G q u := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
              rw [hbal p q]
        _ = ∑ q : V, (π {q}).toReal * origHittingTime G q u *
              ∑ p : V, (G.randomWalkKernel q).real {p} := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ by ring
        _ = ∑ q : V, (π {q}).toReal * origHittingTime G q u := by
              refine Finset.sum_congr rfl fun q _ ↦ by rw [hprob_sum q, mul_one]
    simp only [lap, mul_sub, Finset.sum_sub_distrib, h1, sub_self]
  have hvc := vertexConductance_unitConductance_eq_degree G u
  have hvc_pos : 0 < vertexConductance G.unitConductance u := by
    rw [hvc]
    exact Nat.cast_pos.mpr (degree_pos_of_connected hG u)
  have hlap_u :
      lap u = -((G.degree u : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset u, origHittingTime G w u) := by
    simp only [lap, origHittingTime_self, zero_sub, neg_inj]
    have hterm :
        ∑ q : V, (G.randomWalkKernel u).real {q} * origHittingTime G q u =
        ∑ q : V,
          if q ∈ G.neighborFinset u then (G.degree u : ℝ)⁻¹ * origHittingTime G q u else 0 := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [G.randomWalkKernel_def, conductanceKernel_real_singleton_of_pos hvc_pos q, hvc]
      by_cases hq : q ∈ G.neighborFinset u
      · have hadj : G.Adj u q := (G.mem_neighborFinset u q).mp hq
        simp [hq, SimpleGraph.unitConductance_of_adj hadj, div_eq_inv_mul]
      · have hnad : ¬ G.Adj u q := fun h ↦ hq ((G.mem_neighborFinset u q).mpr h)
        simp [hq, SimpleGraph.unitConductance_of_not_adj hnad]
    rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
  have hlap_ne : ∀ p : V, p ≠ u → lap p = 1 := by
    intro p hpu
    simp only [lap]
    have hrec := origHittingTime_eq_one_add_avg hG hpu
    have hvcp := vertexConductance_unitConductance_eq_degree G p
    have hvcp_pos : 0 < vertexConductance G.unitConductance p := by
      rw [hvcp]
      exact Nat.cast_pos.mpr (degree_pos_of_connected hG p)
    have hterm :
        ∑ q : V, (G.randomWalkKernel p).real {q} * origHittingTime G q u =
          (G.degree p : ℝ)⁻¹ * ∑ q ∈ G.neighborFinset p, origHittingTime G q u := by
      have h1 :
          ∑ q : V, (G.randomWalkKernel p).real {q} * origHittingTime G q u =
          ∑ q : V,
            if q ∈ G.neighborFinset p then (G.degree p : ℝ)⁻¹ * origHittingTime G q u else 0 := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [G.randomWalkKernel_def, conductanceKernel_real_singleton_of_pos hvcp_pos q, hvcp]
        by_cases hq : q ∈ G.neighborFinset p
        · have hadj : G.Adj p q := (G.mem_neighborFinset p q).mp hq
          simp [hq, SimpleGraph.unitConductance_of_adj hadj, div_eq_inv_mul]
        · have hnad : ¬ G.Adj p q := fun h ↦ hq ((G.mem_neighborFinset p q).mpr h)
          simp [hq, SimpleGraph.unitConductance_of_not_adj hnad]
      rw [h1, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    rw [hterm]
    linarith
  rw [← Finset.add_sum_erase Finset.univ (fun p : V ↦ (π {p}).toReal * lap p) (Finset.mem_univ u)]
    at hlap_zero
  have herase_lap :
      ∑ p ∈ Finset.univ.erase u, (π {p}).toReal * lap p =
        ∑ p ∈ Finset.univ.erase u, (π {p}).toReal := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hlap_ne p (Finset.mem_erase.mp hp).1, mul_one]
  rw [← Finset.add_sum_erase Finset.univ (fun p : V ↦ (π {p}).toReal) (Finset.mem_univ u)]
    at hpi_sum
  have hpi_u : (π {u}).toReal = (totalConductance G.unitConductance)⁻¹ * (G.degree u : ℝ) := by
    simp only [π, smul_apply, smul_eq_mul, conductanceMeasure_singleton, hvc,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal htot_pos.le,
      ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
  rw [herase_lap, hlap_u, hpi_u] at hlap_zero
  have htot_ne : totalConductance G.unitConductance ≠ 0 := htot_pos.ne'
  have hdeg_ne : (G.degree u : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (degree_pos_of_connected hG u).ne'
  have hprod :
      (totalConductance G.unitConductance)⁻¹ * (G.degree u : ℝ) *
        (1 + (G.degree u : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset u, origHittingTime G w u) = 1 := by
    linarith
  have hmul := congrArg (fun t : ℝ ↦ totalConductance G.unitConductance * t) hprod
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ htot_ne, one_mul, mul_one, mul_add,
    ← mul_assoc, mul_inv_cancel₀ hdeg_ne, one_mul] at hmul
  linarith

private lemma extendedHittingTime_inl_inr_add_comm {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    (d : G.Dart) :
    extendedHittingTime G (Sum.inl d.toProd.1) (Sum.inr d) +
        extendedHittingTime G (Sum.inl d.toProd.2) (Sum.inl d.toProd.1) =
      extendedHittingTime G (Sum.inl d.toProd.2) (Sum.inr d.symm) +
        extendedHittingTime G (Sum.inl d.toProd.1) (Sum.inl d.toProd.2) := by
  classical
  have hkey : ∀ (u v : V) (duv : G.Dart), duv.toProd = (u, v) →
      extendedHittingTime G (Sum.inl u) (Sum.inr duv) +
        extendedHittingTime G (Sum.inl v) (Sum.inl u) =
      2 * totalConductance G.unitConductance - 1 := by
    intro u v duv hduv
    have hu_eq : duv.toProd.1 = u := congrArg Prod.fst hduv
    have hv_eq : duv.toProd.2 = v := congrArg Prod.snd hduv
    have huv : G.Adj u v := by
      have := duv.adj
      rwa [hu_eq, hv_eq] at this
    have hneigh :
        extendedHittingTime G (Sum.inl u) (Sum.inr duv) =
          2 * (G.degree u : ℝ) - 1 +
            ∑ w ∈ (G.neighborFinset u).erase v,
              extendedHittingTime G (Sum.inl w) (Sum.inl u) := by
      have h := lemma_neighborhit_neighborFinset hG duv
      rwa [hu_eq, hv_eq] at h
    have huv_ne : u ≠ v := huv.ne
    have hrec_uv := origHittingTime_eq_one_add_avg hG huv_ne
    have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
    have hdeg_ne : (G.degree u : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (degree_pos_of_connected hG u).ne'
    have hsplit_uv :
        ∑ w ∈ G.neighborFinset u, origHittingTime G w v =
          ∑ w ∈ (G.neighborFinset u).erase v, origHittingTime G w v := by
      rw [← Finset.add_sum_erase _ _ hv_mem, origHittingTime_self, zero_add]
    have hstep_uv :
        (G.degree u : ℝ) * extendedHittingTime G (Sum.inl u) (Sum.inl v) =
          2 * (G.degree u : ℝ) +
            ∑ w ∈ (G.neighborFinset u).erase v,
              extendedHittingTime G (Sum.inl w) (Sum.inl v) := by
      rw [extendedHittingTime_inl_inl hG u v, hrec_uv, hsplit_uv]
      have hsum_dbl :
          ∑ w ∈ (G.neighborFinset u).erase v,
            extendedHittingTime G (Sum.inl w) (Sum.inl v) =
          2 * ∑ w ∈ (G.neighborFinset u).erase v, origHittingTime G w v := by
        simp_rw [extendedHittingTime_inl_inl hG, ← Finset.mul_sum]
      rw [hsum_dbl]
      calc (G.degree u : ℝ) *
            (2 * (1 + (G.degree u : ℝ)⁻¹ *
              ∑ w ∈ (G.neighborFinset u).erase v, origHittingTime G w v))
          = 2 * (G.degree u : ℝ) +
              ((G.degree u : ℝ) * (G.degree u : ℝ)⁻¹) *
                (2 * ∑ w ∈ (G.neighborFinset u).erase v, origHittingTime G w v) := by ring
        _ = 2 * (G.degree u : ℝ) +
              2 * ∑ w ∈ (G.neighborFinset u).erase v, origHittingTime G w v := by
            rw [mul_inv_cancel₀ hdeg_ne, one_mul]
    have hret_u := sum_neighborFinset_origHittingTime_to_self hG u
    have hsplit_u :
        ∑ w ∈ G.neighborFinset u, origHittingTime G w u =
          origHittingTime G v u +
            ∑ w ∈ (G.neighborFinset u).erase v, origHittingTime G w u := by
      rw [← Finset.add_sum_erase _ _ hv_mem]
    have hsum_erase_u :
        ∑ w ∈ (G.neighborFinset u).erase v,
          extendedHittingTime G (Sum.inl w) (Sum.inl u) =
        2 * ∑ w ∈ (G.neighborFinset u).erase v, origHittingTime G w u := by
      simp_rw [extendedHittingTime_inl_inl hG, ← Finset.mul_sum]
    have hvu : extendedHittingTime G (Sum.inl v) (Sum.inl u) = 2 * origHittingTime G v u :=
      extendedHittingTime_inl_inl hG v u
    linarith
  have h1 := hkey d.toProd.1 d.toProd.2 d rfl
  have h2 := hkey d.toProd.2 d.toProd.1 d.symm rfl
  linarith

private noncomputable def decompHit {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (s s' : WalkState G) : ℝ :=
  extendedHittingTime G s (Sum.inl (originVertex G s')) +
    extendedHittingTime G (Sum.inl (originVertex G s')) s'

private lemma extendedHittingTime_eq_decompHit_of_ne {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    {s s' : WalkState G} (hne : s ≠ s') :
    extendedHittingTime G s s' = decompHit G s s' := by
  cases s' with
  | inl v =>
    simp [decompHit, originVertex_inl]
  | inr d =>
    simpa [decompHit, originVertex_inr] using extendedHittingTime_to_inr hG hne

private lemma extendedHittingTime_sub_conj_eq_decompHit {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    (u v : WalkState G) :
    extendedHittingTime G u (bar G v) - extendedHittingTime G v (bar G u) =
      decompHit G u (bar G v) - decompHit G v (bar G u) := by
  by_cases huv : u = bar G v
  · subst huv
    rw [bar_bar, extendedHittingTime_self, extendedHittingTime_self, sub_self]
    cases v with
    | inl w => simp [decompHit]
    | inr d =>
      have hsymm1 : d.symm.toProd.1 = d.toProd.2 := rfl
      have hsymm2 : d.symm.toProd.2 = d.toProd.1 := rfl
      simp only [bar_inr, originVertex_inr, decompHit]
      rw [extendedHittingTime_inr_of_ne hG d.symm (by simp),
        extendedHittingTime_inr_of_ne hG d (by simp), hsymm1, hsymm2]
      have hcomm := extendedHittingTime_inl_inr_add_comm hG d
      linarith
  · have hvu : v ≠ bar G u := fun h ↦ huv (by rw [h, bar_bar])
    rw [extendedHittingTime_eq_decompHit_of_ne hG huv,
      extendedHittingTime_eq_decompHit_of_ne hG hvu]

private lemma extendedHittingTime_to_inl_eq_step_add {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    (u : WalkState G) (w : V) :
    extendedHittingTime G u (Sum.inl w) =
      extendedHittingTime G u (Sum.inl (destVertex G u)) +
        extendedHittingTime G (Sum.inl (destVertex G u)) (Sum.inl w) := by
  cases u with
  | inl v => simp
  | inr d =>
    rw [destVertex_inr, extendedHittingTime_inr_of_ne hG d (by simp),
      extendedHittingTime_inr_of_ne hG d (by simp), extendedHittingTime_self]
    ring

/-- **Extended cyclic triangle property** (`lma:extendedtriangle`): for any three states
`x, y, z ∈ V ∪ S_intm` in a connected finite nontrivial graph `G`,
`H̃(x, ȳ) + H̃(y, z̄) + H̃(z, x̄) = H̃(x, z̄) + H̃(z, ȳ) + H̃(y, x̄)`. -/
theorem lemma_extendedtriangle {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    (x y z : WalkState G) :
    extendedHittingTime G x (bar G y) + extendedHittingTime G y (bar G z) +
        extendedHittingTime G z (bar G x) =
      extendedHittingTime G x (bar G z) + extendedHittingTime G z (bar G y) +
        extendedHittingTime G y (bar G x) := by
  have hxy := extendedHittingTime_sub_conj_eq_decompHit hG x y
  have hyz := extendedHittingTime_sub_conj_eq_decompHit hG y z
  have hzx := extendedHittingTime_sub_conj_eq_decompHit hG z x
  have hdecomp : ∀ u v : WalkState G,
      decompHit G u (bar G v) =
        extendedHittingTime G u (Sum.inl (destVertex G u)) +
          2 * origHittingTime G (destVertex G u) (destVertex G v) +
          extendedHittingTime G (Sum.inl (originVertex G (bar G v))) (bar G v) := by
    intro u v
    unfold decompHit
    rw [originVertex_bar_eq_destVertex,
      extendedHittingTime_to_inl_eq_step_add hG u (destVertex G v),
      extendedHittingTime_inl_inl hG (destVertex G u) (destVertex G v)]
  rw [hdecomp x y, hdecomp y x] at hxy
  rw [hdecomp y z, hdecomp z y] at hyz
  rw [hdecomp z x, hdecomp x z] at hzx
  have horig := lemma_originaltriangle hG (destVertex G x) (destVertex G y) (destVertex G z)
  linarith

end TriangleProperty

section HiddenStates

/-- Extended hitting-time preorder `s₁ ≤_EHT s₂`, defined by `H̃(s₁, s̄₂) ≤ H̃(s₂, s̄₁)`. -/
@[expose] def ehtLe {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (s₁ s₂ : WalkState G) : Prop :=
  extendedHittingTime G s₁ (bar G s₂) ≤ extendedHittingTime G s₂ (bar G s₁)

theorem ehtLe_def {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (s₁ s₂ : WalkState G) :
    ehtLe G s₁ s₂ ↔ extendedHittingTime G s₁ (bar G s₂) ≤ extendedHittingTime G s₂ (bar G s₁) :=
  Iff.rfl

/-- A state `s ∈ V ∪ S_intm` is *hidden* if `s ≤_EHT s'` for every `s' ∈ V ∪ S_intm`. -/
@[expose] def IsHiddenState {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (s : WalkState G) : Prop :=
  ∀ s' : WalkState G, ehtLe G s s'

theorem isHiddenState_def {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (s : WalkState G) :
    IsHiddenState G s ↔ ∀ s' : WalkState G, ehtLe G s s' :=
  Iff.rfl

theorem ehtLe_refl {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (s : WalkState G) :
    ehtLe G s s :=
  le_rfl

theorem ehtLe_total {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) (s₁ s₂ : WalkState G) :
    ehtLe G s₁ s₂ ∨ ehtLe G s₂ s₁ :=
  le_total _ _

/-- **Transitivity of `≤_EHT`** (`lma:transitive`, part 1): if `x ≤_EHT y` and `y ≤_EHT z`, then
`x ≤_EHT z`. -/
theorem ehtLe_trans {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    {x y z : WalkState G} (hxy : ehtLe G x y) (hyz : ehtLe G y z) :
    ehtLe G x z := by
  have htri := lemma_extendedtriangle hG x y z
  dsimp only [ehtLe] at hxy hyz ⊢
  linarith

/-- **Existence of a hidden state** (`lma:transitive`, part 2): there exists `s ∈ V ∪ S_intm`
such that `s ≤_EHT s'` for every `s' ∈ V ∪ S_intm`. -/
theorem exists_hidden_state {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ s : WalkState G, IsHiddenState G s := by
  classical
  have hlist : ∀ l : List (WalkState G), l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, ehtLe G m x := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a tl ih =>
      intro _
      cases tl with
      | nil =>
        exact ⟨a, List.mem_cons_self, fun x hx ↦ by
          rw [List.mem_singleton] at hx
          subst hx
          exact ehtLe_refl G x⟩
      | cons b rest =>
        obtain ⟨m, hm_mem, hm_le⟩ := ih (List.cons_ne_nil b rest)
        rcases ehtLe_total G a m with ham | hma
        · refine ⟨a, List.mem_cons_self, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx_tl
          · exact ehtLe_refl G x
          · exact ehtLe_trans hG ham (hm_le x hx_tl)
        · refine ⟨m, List.mem_cons_of_mem a hm_mem, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx_tl
          · exact hma
          · exact hm_le x hx_tl
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  have huniv_ne : (Finset.univ : Finset (WalkState G)).toList ≠ [] := by
    intro h
    have hmem : (Sum.inl v₀ : WalkState G) ∈ (Finset.univ : Finset (WalkState G)).toList :=
      Finset.mem_toList.mpr (Finset.mem_univ _)
    rw [h] at hmem
    cases hmem
  obtain ⟨m, _, hm⟩ := hlist (Finset.univ : Finset (WalkState G)).toList huniv_ne
  exact ⟨m, fun s' ↦ hm s' (Finset.mem_toList.mpr (Finset.mem_univ s'))⟩

/-- Every intermediate state `s_{wv} = Sum.inr d` (`v = d.toProd.2`) precedes its target vertex
`v = Sum.inl d.toProd.2` in the extended hitting-time preorder: `s_{wv} ≤_EHT v`. -/
theorem ehtLe_inr_inl {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    (d : G.Dart) :
    ehtLe G (Sum.inr d) (Sum.inl d.toProd.2) := by
  dsimp only [ehtLe]
  have hsymm1 : d.symm.toProd.1 = d.toProd.2 := rfl
  rw [bar_inl, bar_inr, extendedHittingTime_inr_of_ne hG d (by simp), extendedHittingTime_self,
    add_zero, ← hsymm1, lemma_neighborhit hG d.symm]
  exact one_le_dartReturnTarget hG (Classical.decEq _) d.symm

/-- **Existence of an intermediate hidden state**: on any connected finite nontrivial graph `G`,
there exists an intermediate state `s_{tu} = Sum.inr d ∈ S_intm` that is hidden
(`IsHiddenState`). -/
theorem proposition_hidden_intermediate {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ d : G.Dart, IsHiddenState G (Sum.inr d) := by
  obtain ⟨s, hs⟩ := exists_hidden_state hG
  cases s with
  | inr d => exact ⟨d, hs⟩
  | inl v =>
    obtain ⟨u, hu⟩ := exists_ne v
    obtain ⟨p⟩ := hG.preconnected v u
    cases p with
    | nil => exact absurd rfl hu
    | @cons _ w _ hvw _ =>
      let d : G.Dart := ⟨(w, v), hvw.symm⟩
      refine ⟨d, fun s' ↦ ?_⟩
      exact ehtLe_trans hG (ehtLe_inr_inl hG d) (hs s')

end HiddenStates

end Papers.arxiv_2305_11590
