/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Pradovera, "Toward a certified
   greedy Loewner framework with minimal sampling", arXiv:2303.01015v2,
   https://arxiv.org/abs/2303.01015v2, DOI: https://doi.org/10.1007/s10444-023-10091-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2303_01015.ResidualEquivalence

import Mathlib.Analysis.Normed.Field.ProperSpace
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Greedy Sample Enrichment, Termination Criteria, and Rescaled Error Estimators

This module formalizes incremental greedy sample enrichment, stopping criteria, sample-complexity
bounds, probabilistic missed-detection bounds, and rescaled non-intrusive error estimators for
frequency-domain rational model order reduction of descriptor LTI systems:
1. `Fin.snoc` interpolation (`barycentricOutputSurrogate_snoc_interp`), minimum-spacing
   stopping `HasCloseSamplePair`, and bounded-domain finite termination.
2. Single-point look-ahead `lookAheadRelError`, a `2 × 2` MIMO underestimation witness, and
   exact 1-sample overhead (`lookAheadQueriedSamples`).
3. Memory counter `greedyMemoryCount`, consecutive-window characterization, `N_mem = 1`
   reduction, monotonicity in `N_mem`, and strict stopping delay past isolated spikes (`2 ≤ N_mem`).
4. Batch look-ahead `batchLookAheadRelError`, fixed-batch overhead, Borel measurability, and
   `MeasureTheory.Measure.pi` false-termination decay `(1 - p) ^ (N + 1) → 0`.
5. Rescaled error estimators `lookAheadErrorEstimator` and `batchErrorEstimator`,
   calibration, argmax coincidence, and exact `outputConditionFactor` characterizations.

## Main declarations

All local declarations live in `namespace Papers.arxiv_2303_01015`:

* `barycentricOutputSurrogate_snoc_interp`, `HasCloseSamplePair`,
  `exists_hasCloseSamplePair_of_isBounded`, `lookAheadRelError`,
  `exists_fin2_lookAheadRelError_underestimates_gridMax`, `lookAheadQueriedSamples`,
  `card_lookAheadQueriedSamples`.
* `greedyMemoryCount`, `le_greedyMemoryCount_iff`,
  `nat_find_one_le_greedyMemoryCount_eq_succ`, `nat_find_greedyMemoryCount_mono`,
  `nat_find_greedyMemoryCount_gt_of_reset`.
* `batchLookAheadRelError`, `fixedBatchQueriedSamples`,
  `measurable_adjustedRelError_barycentricOutputSurrogate`,
  `pi_forall_notMem_toReal`, `pi_batchLookAheadRelError_lt_toReal_le`,
  `tendsto_pi_batchLookAheadRelError_lt_toReal_zero`.
* `lookAheadErrorEstimator`, `batchErrorEstimator`,
  `batchErrorEstimator_eq_lookAheadErrorEstimator`,
  `lookAheadErrorEstimator_barycentricOutputSurrogate`,
  `adjustedRelError_sub_lookAheadErrorEstimator`,
  `lookAheadErrorEstimator_lt_adjustedRelError_iff`,
  `batchErrorEstimator_barycentricOutputSurrogate`,
  `adjustedRelError_le_batchErrorEstimator_iff`.

## Source correspondence

Corresponds to `arXiv:2303.01015v2` (`paper.tex`), Algorithm 1, Section 4, and Section 5:

* `\label{algo}`, `\label{sec:term}` (4.1): `barycentricOutputSurrogate_snoc_interp`,
  `barycentricOutputSurrogate_snoc_of_isMinOn_barycentricDen`, `HasCloseSamplePair`,
  `hasCloseSamplePair_snoc_iff`, `HasCloseSamplePair.snoc`,
  `exists_hasCloseSamplePair_of_isBounded`.
* `\label{eq:termsingle}` (4.2): `lookAheadRelError`,
  `lookAheadRelError_barycentricOutputSurrogate`,
  `lookAheadRelError_le_maxAdjustedRelErrorOn`,
  `lookAheadRelError_lt_of_maxAdjustedRelErrorOn_lt`,
  `lookAheadRelError_le_gridMaxAdjustedRelError`,
  `lookAheadRelError_lt_of_gridMaxAdjustedRelError_lt`,
  `exists_fin2_lookAheadRelError_underestimates_gridMax`, `lookAheadQueriedSamples`,
  `card_lookAheadQueriedSamples`.
* `\label{algomemory}` (4.3): `greedyMemoryCount`, `greedyMemoryCount_le`,
  `le_greedyMemoryCount_iff`, `one_le_greedyMemoryCount_succ_iff`,
  `exists_le_one_le_greedyMemoryCount_succ_iff`,
  `exists_one_le_greedyMemoryCount_iff`, `nat_find_one_le_greedyMemoryCount_eq_succ`,
  `greedyMemoryCount_stop_of_le`, `nat_find_greedyMemoryCount_mono`,
  `nat_find_greedyMemoryCount_gt_of_reset`.
* `\label{eq:termbatch}` (4.4–4.5): `batchLookAheadRelError`,
  `batchLookAheadRelError_fin_one`,
  `exists_adjustedRelError_eq_batchLookAheadRelError`,
  `lookAheadRelError_le_batchLookAheadRelError`,
  `lookAheadRelError_lt_of_batchLookAheadRelError_lt`,
  `batchLookAheadRelError_le_maxAdjustedRelErrorOn`, `fixedBatchQueriedSamples`,
  `card_fixedBatchQueriedSamples_le`, `card_fixedBatchQueriedSamples_eq`,
  `measurable_adjustedRelError_barycentricOutputSurrogate`,
  `pi_forall_notMem_toReal`, `pi_batchLookAheadRelError_lt_toReal_eq`,
  `pi_batchLookAheadRelError_lt_toReal_le`,
  `tendsto_pi_batchLookAheadRelError_lt_toReal_zero`.
* `\label{eq:etaR}` (Section 5): `lookAheadErrorEstimator`, `batchErrorEstimator`,
  `lookAheadErrorEstimator_self`, `batchErrorEstimator_self`,
  `batchErrorEstimator_eq_lookAheadErrorEstimator`,
  `lookAheadErrorEstimator_barycentricOutputSurrogate`,
  `adjustedRelError_sub_lookAheadErrorEstimator`,
  `lookAheadErrorEstimator_lt_adjustedRelError_iff`,
  `batchErrorEstimator_barycentricOutputSurrogate`,
  `adjustedRelError_sub_batchErrorEstimator`,
  `adjustedRelError_le_batchErrorEstimator_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_01015

open Filter Matrix MeasureTheory Set Topology

/-! ### 1. Incremental Greedy Node Enrichment and Sample-Density Stopping -/

private lemma injective_snoc_of_notMem_range {α : Type*} {S : ℕ} {z_nodes : Fin S → α}
    (hz : Function.Injective z_nodes) {z_next : α} (hz_next : z_next ∉ Set.range z_nodes) :
    Function.Injective (Fin.snoc z_nodes z_next) := by
  intro i j
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;> intro hij
  · rfl
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact (hz_next ⟨j₀, hij.symm⟩).elim
  · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij; exact (hz_next ⟨i₀, hij⟩).elim
  · simp only [Fin.snoc_castSucc] at hij; exact congrArg Fin.castSucc (hz hij)

section GreedyEnrichment

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]

/-- Appending `z_next ∉ Set.range z_nodes` via `Fin.snoc` preserves injectivity and yields exact
output interpolation with zero `δ`-adjusted relative error at all `r + 2` nodes. -/
theorem barycentricOutputSurrogate_snoc_interp {r : ℕ} (E A : Matrix n n ℂ) (B : Matrix n m ℂ)
    (C : Matrix p n ℂ) (δ : ℝ) {z_nodes : Fin (r + 1) → ℂ} (hz : Function.Injective z_nodes)
    {z_next : ℂ} (hz_next : z_next ∉ Set.range z_nodes) {q' : Fin (r + 2) → ℂ}
    (hq' : ∀ k, q' k ≠ 0) :
    Function.Injective (Fin.snoc z_nodes z_next : Fin (r + 2) → ℂ) ∧
      (∀ j : Fin (r + 1), barycentricOutputSurrogate E A B C (Fin.snoc z_nodes z_next) q'
        (z_nodes j) = pencilTransfer E A B C (z_nodes j)) ∧
      barycentricOutputSurrogate E A B C (Fin.snoc z_nodes z_next) q' z_next =
        pencilTransfer E A B C z_next ∧
      (∀ k : Fin (r + 2), adjustedRelError
        (barycentricOutputSurrogate E A B C (Fin.snoc z_nodes z_next) q') (pencilTransfer E A B C)
        δ ((Fin.snoc z_nodes z_next : Fin (r + 2) → ℂ) k) = 0) := by
  have hinj : Function.Injective (Fin.snoc z_nodes z_next : Fin (r + 2) → ℂ) :=
    injective_snoc_of_notMem_range hz hz_next
  refine ⟨hinj, fun j ↦ ?_, ?_,
    fun k ↦ adjustedRelError_barycentricOutputSurrogate_support (r := r + 1) δ hinj (hq' k)⟩
  · simpa only [Fin.snoc_castSucc] using
      barycentricOutputSurrogate_support (r := r + 1) hinj (j := j.castSucc) (hq' j.castSucc)
  · simpa only [Fin.snoc_last] using barycentricOutputSurrogate_support (r := r + 1) hinj
      (j := Fin.last (r + 1)) (hq' (Fin.last (r + 1)))

/-- Selecting `z_next ∈ Ω` as a minimizer of `‖Complex.barycentricDen‖` on an unexplored domain `Ω`
maximizes `stateRelResidual` on `Ω` and yields zero `δ`-adjusted relative error at all `r + 2`
enriched nodes `Fin.snoc z_nodes z_next`. -/
theorem barycentricOutputSurrogate_snoc_of_isMinOn_barycentricDen {r : ℕ} {E A : Matrix n n ℂ}
    {B : Matrix n m ℂ} (C : Matrix p n ℂ) (δ : ℝ) {z_nodes q : Fin (r + 1) → ℂ}
    (hz : Function.Injective z_nodes) (hreg : ∀ j, IsUnit (z_nodes j • E - A)) {Ω : Set ℂ}
    (hΩ : ∀ w ∈ Ω, w ∉ Set.range z_nodes ∧ Complex.barycentricDen z_nodes q w ≠ 0)
    {z_next : ℂ} (hz_mem : z_next ∈ Ω)
    (hmin : IsMinOn (fun z ↦ ‖Complex.barycentricDen z_nodes q z‖) Ω z_next)
    {q' : Fin (r + 2) → ℂ} (hq' : ∀ k, q' k ≠ 0) :
    IsMaxOn (stateRelResidual E A B (barycentricStateSurrogate E A B z_nodes q)) Ω z_next ∧
      Function.Injective (Fin.snoc z_nodes z_next : Fin (r + 2) → ℂ) ∧
      (∀ j : Fin (r + 1), barycentricOutputSurrogate E A B C (Fin.snoc z_nodes z_next) q'
          (z_nodes j) = pencilTransfer E A B C (z_nodes j) ∧
        adjustedRelError (barycentricOutputSurrogate E A B C (Fin.snoc z_nodes z_next) q')
          (pencilTransfer E A B C) δ (z_nodes j) = 0) ∧
      barycentricOutputSurrogate E A B C (Fin.snoc z_nodes z_next) q' z_next =
        pencilTransfer E A B C z_next ∧
      adjustedRelError (barycentricOutputSurrogate E A B C (Fin.snoc z_nodes z_next) q')
        (pencilTransfer E A B C) δ z_next = 0 := by
  obtain ⟨hinj, hprev, hlast, herr⟩ :=
    barycentricOutputSurrogate_snoc_interp E A B C δ hz (hΩ z_next hz_mem).1 hq'
  refine ⟨isMaxOn_stateRelResidual_of_isMinOn_norm_barycentricDen hreg hΩ hz_mem hmin,
    hinj, fun j ↦ ⟨hprev j, ?_⟩, hlast, ?_⟩
  · simpa only [Fin.snoc_castSucc] using herr j.castSucc
  · simpa only [Fin.snoc_last] using herr (Fin.last (r + 1))

end GreedyEnrichment

section SampleDensityAndComplexity

/-- Sample-density stopping predicate: two distinct sample indices lie within `< d_min`. -/
def HasCloseSamplePair {S : ℕ} (z_nodes : Fin S → ℂ) (d_min : ℝ) : Prop :=
  ∃ i j : Fin S, i ≠ j ∧ ‖z_nodes i - z_nodes j‖ < d_min
theorem hasCloseSamplePair_def {S : ℕ} (z_nodes : Fin S → ℂ) (d_min : ℝ) :
    HasCloseSamplePair z_nodes d_min = (∃ i j : Fin S, i ≠ j ∧ ‖z_nodes i - z_nodes j‖ < d_min) :=
  by rfl
@[simp, grind =] theorem hasCloseSamplePair_iff {S : ℕ} (z_nodes : Fin S → ℂ) (d_min : ℝ) :
    HasCloseSamplePair z_nodes d_min ↔ ∃ i j : Fin S, i ≠ j ∧ ‖z_nodes i - z_nodes j‖ < d_min :=
  by exact Iff.rfl

/-- Monotonicity of `HasCloseSamplePair` in `d_min`. -/
theorem HasCloseSamplePair.mono {S : ℕ} {z_nodes : Fin S → ℂ} {d₁ d₂ : ℝ} (hd : d₁ ≤ d₂)
    (h : HasCloseSamplePair z_nodes d₁) : HasCloseSamplePair z_nodes d₂ := by
  obtain ⟨i, j, hij, hlt⟩ := h; exact ⟨i, j, hij, hlt.trans_le hd⟩

/-- Incremental characterization of `HasCloseSamplePair` under `Fin.snoc`. -/
theorem hasCloseSamplePair_snoc_iff {S : ℕ} (z_nodes : Fin S → ℂ) (z_next : ℂ) (d_min : ℝ) :
    HasCloseSamplePair (Fin.snoc z_nodes z_next) d_min ↔
      HasCloseSamplePair z_nodes d_min ∨ ∃ i : Fin S, ‖z_nodes i - z_next‖ < d_min := by
  constructor
  · rintro ⟨i, j, hij, hlt⟩; revert hij hlt
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;>
      intro hij hlt
    · exact (hij rfl).elim
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hlt; exact Or.inr ⟨j₀, by rwa [norm_sub_rev]⟩
    · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hlt; exact Or.inr ⟨i₀, hlt⟩
    · simp only [Fin.snoc_castSucc] at hlt
      exact Or.inl ⟨i₀, j₀, fun h ↦ hij (congrArg Fin.castSucc h), hlt⟩
  · rintro (⟨i, j, hij, hlt⟩ | ⟨i, hlt⟩)
    · exact ⟨i.castSucc, j.castSucc, fun h ↦ hij (Fin.castSucc_inj.mp h),
        by simpa only [Fin.snoc_castSucc] using hlt⟩
    · exact ⟨i.castSucc, Fin.last S, Fin.castSucc_ne_last i,
        by simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hlt⟩

/-- Monotonicity of `HasCloseSamplePair` along `Fin.snoc`. -/
theorem HasCloseSamplePair.snoc {S : ℕ} {z_nodes : Fin S → ℂ} {d_min : ℝ}
    (h : HasCloseSamplePair z_nodes d_min) (z_next : ℂ) :
    HasCloseSamplePair (Fin.snoc z_nodes z_next) d_min :=
  (hasCloseSamplePair_snoc_iff z_nodes z_next d_min).mpr (Or.inl h)

/-- Bounded-domain finite termination of sample-density stopping on any bounded `Ω ⊆ ℂ`. -/
theorem exists_hasCloseSamplePair_of_isBounded {Ω : Set ℂ} (hΩ : Bornology.IsBounded Ω)
    {d_min : ℝ} (hd : 0 < d_min) :
    ∃ S_bound : ℕ, ∀ ⦃S : ℕ⦄, S_bound ≤ S → ∀ z_nodes : Fin S → ℂ,
      (∀ i, z_nodes i ∈ Ω) → HasCloseSamplePair z_nodes d_min := by
  classical
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : ℂ)
  obtain ⟨centers, _, hcover⟩ :=
    (isCompact_closedBall (0 : ℂ) R).elim_nhds_subcover (fun c ↦ Metric.ball c (d_min / 2))
      fun c _ ↦ Metric.ball_mem_nhds c (half_pos hd)
  refine ⟨centers.card + 1, fun S hS z_nodes hz_mem ↦ ?_⟩
  have hex : ∀ i : Fin S, ∃ c ∈ centers, z_nodes i ∈ Metric.ball c (d_min / 2) := fun i ↦ by
    simpa only [mem_iUnion₂, exists_prop] using hcover (hR (hz_mem i))
  let assign : Fin S → centers := fun i ↦ ⟨(hex i).choose, (hex i).choose_spec.1⟩
  have hcard : Fintype.card centers < Fintype.card (Fin S) := by
    rw [Fintype.card_coe, Fintype.card_fin]; omega
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt assign hcard
  have hi : dist (z_nodes i) (assign i : ℂ) < d_min / 2 := Metric.mem_ball.mp (hex i).choose_spec.2
  have hj : dist (z_nodes j) (assign i : ℂ) < d_min / 2 := by
    rw [← congrArg Subtype.val heq.symm]; exact Metric.mem_ball.mp (hex j).choose_spec.2
  refine ⟨i, j, hij, ?_⟩; rw [← dist_eq_norm]
  calc
    dist (z_nodes i) (z_nodes j)
        ≤ dist (z_nodes i) (assign i : ℂ) + dist (assign i : ℂ) (z_nodes j) := dist_triangle _ _ _
    _ = dist (z_nodes i) (assign i : ℂ) + dist (z_nodes j) (assign i : ℂ) := by
        rw [dist_comm (assign i : ℂ)]
    _ < d_min / 2 + d_min / 2 := add_lt_add hi hj
    _ = d_min := add_halves d_min

/-- Frequencies queried across a `(T + 1)`-iteration sample-reusing 1-point look-ahead run. -/
noncomputable def lookAheadQueriedSamples {T : ℕ} (z_seq : Fin (T + 2) → ℂ) : Finset ℂ :=
  Finset.univ.biUnion fun t : Fin (T + 1) ↦
    (Finset.univ.image fun i : Fin (t.1 + 1) ↦ z_seq ⟨i.1, by omega⟩) ∪ {z_seq ⟨t.1 + 1, by omega⟩}
theorem lookAheadQueriedSamples_def {T : ℕ} (z_seq : Fin (T + 2) → ℂ) :
    lookAheadQueriedSamples z_seq = Finset.univ.biUnion fun t : Fin (T + 1) ↦
      (Finset.univ.image fun i : Fin (t.1 + 1) ↦ z_seq ⟨i.1, by omega⟩) ∪
        {z_seq ⟨t.1 + 1, by omega⟩} := by rfl
@[simp] theorem lookAheadQueriedSamples_eq_image {T : ℕ} (z_seq : Fin (T + 2) → ℂ) :
    lookAheadQueriedSamples z_seq = Finset.univ.image z_seq := by
  ext w; rw [lookAheadQueriedSamples_def, Finset.mem_biUnion, Finset.mem_image]; constructor
  · rintro ⟨t, _, hw⟩; rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hw
    rcases hw with ⟨i, _, rfl⟩ | rfl
    · exact ⟨⟨i.1, by omega⟩, Finset.mem_univ _, rfl⟩
    · exact ⟨⟨t.1 + 1, by omega⟩, Finset.mem_univ _, rfl⟩
  · rintro ⟨k, _, rfl⟩; refine ⟨Fin.last T, Finset.mem_univ _, ?_⟩
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
    by_cases hk : k.1 < T + 1
    · exact Or.inl ⟨⟨k.1, by simpa [Fin.val_last] using hk⟩, Finset.mem_univ _, rfl⟩
    · exact Or.inr (congrArg z_seq (Fin.ext (by simp only [Fin.val_last]; have := k.isLt; omega)))

/-- Exact 1-sample error-estimation overhead across `T + 1` sample-reusing look-ahead iterations. -/
theorem card_lookAheadQueriedSamples {T : ℕ} {z_seq : Fin (T + 2) → ℂ}
    (hz : Function.Injective z_seq) :
    (lookAheadQueriedSamples z_seq).card =
      (Finset.univ.image fun i : Fin (T + 1) ↦ z_seq i.castSucc).card + 1 ∧
      (lookAheadQueriedSamples z_seq).card = (T + 1) + 1 := by
  have hinj : Function.Injective (fun i : Fin (T + 1) ↦ z_seq i.castSucc) :=
    hz.comp (Fin.castSucc_injective (T + 1))
  rw [lookAheadQueriedSamples_eq_image, Finset.card_image_of_injective _ hz,
    Finset.card_image_of_injective _ hinj, Finset.card_fin, Finset.card_fin]; exact ⟨rfl, rfl⟩

/-- Frequencies queried across `T + 1` iterations reusing a fixed `(N + 1)`-point batch `z_rand`. -/
noncomputable def fixedBatchQueriedSamples {T N : ℕ} (z_train : Fin (T + 1) → ℂ)
    (z_rand : Fin (N + 1) → ℂ) : Finset ℂ :=
  Finset.univ.biUnion fun t : Fin (T + 1) ↦
    (Finset.univ.image fun i : Fin (t.1 + 1) ↦ z_train ⟨i.1, by omega⟩) ∪ Finset.univ.image z_rand
theorem fixedBatchQueriedSamples_def {T N : ℕ} (z_train : Fin (T + 1) → ℂ)
    (z_rand : Fin (N + 1) → ℂ) :
    fixedBatchQueriedSamples z_train z_rand = Finset.univ.biUnion fun t : Fin (T + 1) ↦
      (Finset.univ.image fun i : Fin (t.1 + 1) ↦ z_train ⟨i.1, by omega⟩) ∪
        Finset.univ.image z_rand := by rfl
@[simp] theorem fixedBatchQueriedSamples_eq_union {T N : ℕ} (z_train : Fin (T + 1) → ℂ)
    (z_rand : Fin (N + 1) → ℂ) :
    fixedBatchQueriedSamples z_train z_rand =
      Finset.univ.image z_train ∪ Finset.univ.image z_rand := by
  ext w; rw [fixedBatchQueriedSamples_def, Finset.mem_biUnion, Finset.mem_union]; constructor
  · rintro ⟨t, _, hw⟩; rw [Finset.mem_union, Finset.mem_image] at hw
    rcases hw with ⟨i, _, rfl⟩ | hrand
    · exact Or.inl (Finset.mem_image.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, rfl⟩)
    · exact Or.inr hrand
  · rintro (htrain | hrand)
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp htrain
      refine ⟨Fin.last T, Finset.mem_univ _, Finset.mem_union.mpr (Or.inl ?_)⟩
      exact Finset.mem_image.mpr
        ⟨⟨k.1, by simp only [Fin.val_last]; exact k.isLt⟩, Finset.mem_univ _, rfl⟩
    · exact ⟨Fin.last T, Finset.mem_univ _, Finset.mem_union.mpr (Or.inr hrand)⟩

/-- Fixed additive overhead bound `(T + 1) + (N + 1)` when reusing a fixed test batch `z_rand`. -/
theorem card_fixedBatchQueriedSamples_le {T N : ℕ} (z_train : Fin (T + 1) → ℂ)
    (z_rand : Fin (N + 1) → ℂ) :
    (fixedBatchQueriedSamples z_train z_rand).card ≤ (T + 1) + (N + 1) := by
  rw [fixedBatchQueriedSamples_eq_union]
  exact (Finset.card_union_le _ _).trans
    (add_le_add Finset.card_image_le Finset.card_image_le |>.trans (by simp))

/-- Exact query count `(T + 1) + (N + 1)` when `z_train` and `z_rand` are injective and disjoint. -/
theorem card_fixedBatchQueriedSamples_eq {T N : ℕ} {z_train : Fin (T + 1) → ℂ}
    {z_rand : Fin (N + 1) → ℂ} (htrain : Function.Injective z_train)
    (hrand : Function.Injective z_rand) (hdisj : Disjoint (Set.range z_train) (Set.range z_rand)) :
    (fixedBatchQueriedSamples z_train z_rand).card = (T + 1) + (N + 1) := by
  have hfdisj : Disjoint (Finset.univ.image z_train) (Finset.univ.image z_rand) := by
    rw [Finset.disjoint_iff_ne]; rintro _ hx _ hy rfl
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨j, _, hjeq⟩ := Finset.mem_image.mp hy
    exact Set.disjoint_left.mp hdisj ⟨i, rfl⟩ ⟨j, hjeq⟩
  rw [fixedBatchQueriedSamples_eq_union, Finset.card_union_of_disjoint hfdisj,
    Finset.card_image_of_injective _ htrain, Finset.card_image_of_injective _ hrand,
    Finset.card_fin, Finset.card_fin]

end SampleDensityAndComplexity

/-! ### 2. Single-Point Look-Ahead Error Estimation and Underestimation Witness -/

section LookAheadError
variable {p m : Type*} [Fintype p] [Fintype m]

/-- Single-point look-ahead `δ`-adjusted relative error `ε₁ = ε(H̃, z_next)` at `z_next`. -/
noncomputable def lookAheadRelError (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ) (z_next : ℂ) : ℝ :=
  adjustedRelError H_surr H δ z_next
theorem lookAheadRelError_def (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ) (z_next : ℂ) :
    lookAheadRelError H_surr H δ z_next = adjustedRelError H_surr H δ z_next := by rfl
/-- Nonnegativity of `lookAheadRelError` for `0 ≤ δ`. -/
theorem lookAheadRelError_nonneg (H_surr H : ℂ → Matrix p m ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (z_next : ℂ) :
    0 ≤ lookAheadRelError H_surr H δ z_next := adjustedRelError_nonneg H_surr H hδ z_next
@[simp] theorem lookAheadRelError_self (H : ℂ → Matrix p m ℂ) (δ : ℝ) (z_next : ℂ) :
    lookAheadRelError H H δ z_next = 0 := by rw [lookAheadRelError_def, adjustedRelError_self]

/-- Exact `Δ(z_next) * ‖Q(z_next)‖⁻¹` formula for `lookAheadRelError`. -/
theorem lookAheadRelError_barycentricOutputSurrogate {n : Type*} [Fintype n] [DecidableEq n]
    {r : ℕ} {E A : Matrix n n ℂ} {B : Matrix n m ℂ} (C : Matrix p n ℂ)
    {z_nodes q : Fin (r + 1) → ℂ} (δ : ℝ) {z_next : ℂ} (hreg : ∀ j, IsUnit (z_nodes j • E - A))
    (hz_unit : IsUnit (z_next • E - A)) (hz_next : z_next ∉ Set.range z_nodes)
    (hden : Complex.barycentricDen z_nodes q z_next ≠ 0) :
    lookAheadRelError (barycentricOutputSurrogate E A B C z_nodes q) (pencilTransfer E A B C) δ
      z_next = outputConditionFactor E A B C δ (barycentricStateDefect E A B z_nodes q) z_next *
        ‖Complex.barycentricDen z_nodes q z_next‖⁻¹ := by
  rw [lookAheadRelError_def,
    adjustedRelError_barycentricOutputSurrogate C δ hreg hz_unit hz_next hden]

/-- Comparison with the continuous domain supremum when `z_next ∈ Ω`. -/
theorem lookAheadRelError_le_maxAdjustedRelErrorOn (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    {Ω : Set ℂ} (hbdd : BddAbove (adjustedRelError H_surr H δ '' Ω)) {z_next : ℂ}
    (hz_next : z_next ∈ Ω) :
    lookAheadRelError H_surr H δ z_next ≤ maxAdjustedRelErrorOn H_surr H δ Ω :=
  adjustedRelError_le_maxAdjustedRelErrorOn H_surr H δ hbdd hz_next
/-- Continuous termination `maxAdjustedRelErrorOn ... < tol` implies 1-point look-ahead `< tol`. -/
theorem lookAheadRelError_lt_of_maxAdjustedRelErrorOn_lt (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    {Ω : Set ℂ} (hbdd : BddAbove (adjustedRelError H_surr H δ '' Ω)) {tol : ℝ}
    (hmax : maxAdjustedRelErrorOn H_surr H δ Ω < tol) {z_next : ℂ} (hz_next : z_next ∈ Ω) :
    lookAheadRelError H_surr H δ z_next < tol :=
  (lookAheadRelError_le_maxAdjustedRelErrorOn H_surr H δ hbdd hz_next).trans_lt hmax
/-- Comparison with the discrete grid maximum when `z_next = z_test l`. -/
theorem lookAheadRelError_le_gridMaxAdjustedRelError {s' : ℕ} (H_surr H : ℂ → Matrix p m ℂ)
    (δ : ℝ) (z_test : Fin (s' + 1) → ℂ) {z_next : ℂ} {l : Fin (s' + 1)}
    (hz_next : z_next = z_test l) :
    lookAheadRelError H_surr H δ z_next ≤ gridMaxAdjustedRelError H_surr H δ z_test := by
  rw [hz_next, lookAheadRelError_def]; exact adjustedRelError_le_gridMaxAdjustedRelError _ _ _ _ l
/-- Discrete grid termination `gridMaxAdjustedRelError ... < tol` implies look-ahead `< tol`. -/
theorem lookAheadRelError_lt_of_gridMaxAdjustedRelError_lt {s' : ℕ} (H_surr H : ℂ → Matrix p m ℂ)
    (δ : ℝ) (z_test : Fin (s' + 1) → ℂ) {tol : ℝ}
    (hgrid : gridMaxAdjustedRelError H_surr H δ z_test < tol) {z_next : ℂ} {l : Fin (s' + 1)}
    (hz_next : z_next = z_test l) : lookAheadRelError H_surr H δ z_next < tol :=
  (lookAheadRelError_le_gridMaxAdjustedRelError H_surr H δ z_test hz_next).trans_lt hgrid
end LookAheadError

section LookAheadUnderestimationWitness
open scoped Matrix.Norms.Frobenius
private lemma frobenius_norm_sq_fin2 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖M‖ ^ 2 = ‖M 0 0‖ ^ 2 + ‖M 0 1‖ ^ 2 + ‖M 1 0‖ ^ 2 + ‖M 1 1‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Complex.normSq_eq_norm_sq]; ring

private lemma diag2_sub_inv {w a₀ a₁ : ℂ} (h0 : w - a₀ ≠ 0) (h1 : w - a₁ ≠ 0) :
    IsUnit (w • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Matrix.diagonal ![a₀, a₁]) ∧
      (w • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Matrix.diagonal ![a₀, a₁])⁻¹ =
        Matrix.diagonal ![(w - a₀)⁻¹, (w - a₁)⁻¹] := by
  have hsub : w • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Matrix.diagonal ![a₀, a₁] =
      Matrix.diagonal ![w - a₀, w - a₁] := by ext i j; fin_cases i <;> fin_cases j <;> simp
  have hmul :
      Matrix.diagonal ![w - a₀, w - a₁] * Matrix.diagonal ![(w - a₀)⁻¹, (w - a₁)⁻¹] = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ h0, mul_inv_cancel₀ h1]
  have hdet : IsUnit (Matrix.diagonal ![w - a₀, w - a₁]).det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact IsUnit.mul (Ne.isUnit h0) (Ne.isUnit h1)
  rw [hsub]; exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hdet, Matrix.inv_eq_right_inv hmul⟩

private lemma norm_diag2_defect_mul (c d : ℂ) :
    ‖Matrix.diagonal ![10, 1] * Matrix.diagonal ![c, d] *
      Matrix.diagonal ![0, (-4 / 9 : ℂ)]‖ = (4 / 9 : ℝ) * ‖d‖ := by
  have hsq : ‖Matrix.diagonal ![10, 1] * Matrix.diagonal ![c, d] *
      Matrix.diagonal ![0, (-4 / 9 : ℂ)]‖ ^ 2 = ((4 / 9 : ℝ) * ‖d‖) ^ 2 := by
    rw [frobenius_norm_sq_fin2]; simp; ring_nf
  nlinarith [norm_nonneg (Matrix.diagonal ![10, 1] * Matrix.diagonal ![c, d] *
    Matrix.diagonal ![0, (-4 / 9 : ℂ)]), norm_nonneg d]

/-- Concrete `2 × 2` MIMO descriptor system witness where 1-point look-ahead at the greedy
`‖Complex.barycentricDen‖`-minimizer `z_next` strictly underestimates `gridMaxAdjustedRelError`. -/
theorem exists_fin2_lookAheadRelError_underestimates_gridMax :
    ∃ (E A B C : Matrix (Fin 2) (Fin 2) ℂ) (z_nodes q z_test : Fin 2 → ℂ)
      (δ tol : ℝ) (z_next : ℂ),
      Function.Injective z_nodes ∧ (∀ j, IsUnit (z_nodes j • E - A)) ∧ (∀ j, q j ≠ 0) ∧
      0 < δ ∧ 0 < tol ∧ z_next ∈ Set.range z_test ∧
      (∀ l, z_test l ∉ Set.range z_nodes ∧ Complex.barycentricDen z_nodes q (z_test l) ≠ 0) ∧
      IsMinOn (fun z ↦ ‖Complex.barycentricDen z_nodes q z‖) (Set.range z_test) z_next ∧
      lookAheadRelError (barycentricOutputSurrogate E A B C z_nodes q)
        (pencilTransfer E A B C) δ z_next < tol ∧
      tol < gridMaxAdjustedRelError (barycentricOutputSurrogate E A B C z_nodes q)
        (pencilTransfer E A B C) δ z_test := by
  let E : Matrix (Fin 2) (Fin 2) ℂ := 1; let B : Matrix (Fin 2) (Fin 2) ℂ := 1
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![-3, 3]
  let C : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![10, 1]
  let z_nodes : Fin 2 → ℂ := ![-6, 0]; let q : Fin 2 → ℂ := ![1, 1]
  let z_test : Fin 2 → ℂ := ![-2, 2]
  have hz_inj : Function.Injective z_nodes := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [z_nodes] at hij ⊢
  have hq_ne : ∀ j, q j ≠ 0 := fun j ↦ by fin_cases j <;> norm_num [q]
  have hunit_inv : ∀ w : ℂ, w - (-3) ≠ 0 → w - 3 ≠ 0 →
      IsUnit (w • E - A) ∧ (w • E - A)⁻¹ = Matrix.diagonal ![(w + 3)⁻¹, (w - 3)⁻¹] :=
    fun w h0 h1 ↦ by simpa only [E, A, sub_neg_eq_add] using diag2_sub_inv h0 h1
  have hreg : ∀ j, IsUnit (z_nodes j • E - A) := fun j ↦ by
    fin_cases j <;> exact (hunit_inv _ (by norm_num [z_nodes]) (by norm_num [z_nodes])).1
  have hQ_neg2 : Complex.barycentricDen z_nodes q (-2) = -1 / 4 := by
    rw [Complex.barycentricDen_def, Fin.sum_univ_two]; norm_num [z_nodes, q]
  have hQ_pos2 : Complex.barycentricDen z_nodes q 2 = 5 / 8 := by
    rw [Complex.barycentricDen_def, Fin.sum_univ_two]; norm_num [z_nodes, q]
  have htest_valid :
      ∀ l, z_test l ∉ Set.range z_nodes ∧ Complex.barycentricDen z_nodes q (z_test l) ≠ 0 := by
    intro l; fin_cases l
    · refine ⟨by rintro ⟨j, hj⟩; fin_cases j <;> norm_num [z_nodes, z_test] at hj, ?_⟩
      simp only [Fin.zero_eta, Matrix.cons_val_zero, z_test, hQ_neg2]; norm_num
    · refine ⟨by rintro ⟨j, hj⟩; fin_cases j <;> norm_num [z_nodes, z_test] at hj, ?_⟩
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, z_test, hQ_pos2]
      norm_num
  have hmin : IsMinOn (fun z ↦ ‖Complex.barycentricDen z_nodes q z‖) (Set.range z_test) (-2) := by
    rw [isMinOn_iff]; rintro _ ⟨l, rfl⟩; fin_cases l
    · simp [z_test, hQ_neg2]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, z_test, hQ_neg2, hQ_pos2]
      norm_num
  have hdefect : barycentricStateDefect E A B z_nodes q = Matrix.diagonal ![0, -4 / 9] := by
    rw [barycentricStateDefect_def, Fin.sum_univ_two]
    simp only [z_nodes, q, E, B, stateTransfer_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_smul, Matrix.one_mul, Matrix.mul_one,
      (hunit_inv (-6) (by norm_num) (by norm_num)).2, (hunit_inv 0 (by norm_num) (by norm_num)).2]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> norm_num
  have herr_neg2 : lookAheadRelError (barycentricOutputSurrogate E A B C z_nodes q)
      (pencilTransfer E A B C) 1 (-2) < 1 / 10 := by
    have hu := hunit_inv (-2) (by norm_num) (by norm_num)
    rw [lookAheadRelError_barycentricOutputSurrogate C 1 hreg hu.1 (htest_valid 0).1
      (by rw [hQ_neg2]; norm_num), outputConditionFactor_def, hdefect, hu.2, hQ_neg2,
      norm_diag2_defect_mul]
    have hH_ge : (10 : ℝ) ≤ ‖pencilTransfer E A B C (-2)‖ := by
      have hH_sq : (10 : ℝ) ^ 2 ≤ ‖pencilTransfer E A B C (-2)‖ ^ 2 := by
        rw [pencilTransfer_def, hu.2, frobenius_norm_sq_fin2]; simp [B, C]; norm_num
      nlinarith [norm_nonneg (pencilTransfer E A B C (-2))]
    rw [show ‖((-2 : ℂ) - 3)⁻¹‖ = (1 / 5 : ℝ) by norm_num,
      show (‖(-1 / 4 : ℂ)‖)⁻¹ = (4 : ℝ) by norm_num, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    linarith
  have herr_pos2 : 1 / 10 < adjustedRelError (barycentricOutputSurrogate E A B C z_nodes q)
      (pencilTransfer E A B C) 1 2 := by
    have hu := hunit_inv 2 (by norm_num) (by norm_num)
    rw [adjustedRelError_barycentricOutputSurrogate C 1 hreg hu.1 (htest_valid 1).1
      (by rw [hQ_pos2]; norm_num), outputConditionFactor_def, hdefect, hu.2, hQ_pos2,
      norm_diag2_defect_mul]
    have hH_lt : ‖pencilTransfer E A B C 2‖ < 3 := by
      have hH_sq : ‖pencilTransfer E A B C 2‖ ^ 2 < (3 : ℝ) ^ 2 := by
        rw [pencilTransfer_def, hu.2, frobenius_norm_sq_fin2]; simp [B, C]; norm_num
      nlinarith [norm_nonneg (pencilTransfer E A B C 2)]
    rw [show ‖(2 - 3 : ℂ)⁻¹‖ = (1 : ℝ) by norm_num,
      show (‖(5 / 8 : ℂ)‖)⁻¹ = (8 / 5 : ℝ) by norm_num, div_mul_eq_mul_div,
      lt_div_iff₀ (by linarith [norm_nonneg (pencilTransfer E A B C 2)])]
    linarith
  exact ⟨E, A, B, C, z_nodes, q, z_test, 1, 1 / 10, -2, hz_inj, hreg, hq_ne, zero_lt_one,
    by norm_num, ⟨0, rfl⟩, htest_valid, hmin, herr_neg2,
    herr_pos2.trans_le (adjustedRelError_le_gridMaxAdjustedRelError _ _ 1 z_test 1)⟩
end LookAheadUnderestimationWitness

/-! ### 3. Look-Ahead Error Estimation with Memory -/

section GreedyMemory
/-- Consecutive-accuracy memory counter `n_memory` of greedy sampling with memory. -/
def greedyMemoryCount (acc : ℕ → Prop) [DecidablePred acc] : ℕ → ℕ
  | 0 => 0
  | s + 1 => if acc s then greedyMemoryCount acc s + 1 else 0
@[simp, grind =] theorem greedyMemoryCount_zero (acc : ℕ → Prop) [DecidablePred acc] :
    greedyMemoryCount acc 0 = 0 := by rfl
theorem greedyMemoryCount_succ (acc : ℕ → Prop) [DecidablePred acc] (s : ℕ) :
    greedyMemoryCount acc (s + 1) = if acc s then greedyMemoryCount acc s + 1 else 0 := by rfl
@[simp] theorem greedyMemoryCount_succ_of_pos {acc : ℕ → Prop} [DecidablePred acc] {s : ℕ}
    (h : acc s) : greedyMemoryCount acc (s + 1) = greedyMemoryCount acc s + 1 := by
  simp [greedyMemoryCount_succ, h]
@[simp] theorem greedyMemoryCount_succ_of_neg {acc : ℕ → Prop} [DecidablePred acc] {s : ℕ}
    (h : ¬ acc s) : greedyMemoryCount acc (s + 1) = 0 := by simp [greedyMemoryCount_succ, h]

/-- After `s` accuracy checks, `greedyMemoryCount acc s` never exceeds `s`. -/
theorem greedyMemoryCount_le (acc : ℕ → Prop) [DecidablePred acc] (s : ℕ) :
    greedyMemoryCount acc s ≤ s := by
  induction s with
  | zero => simp
  | succ s ih => rw [greedyMemoryCount_succ]; split_ifs <;> omega

/-- Exact consecutive-window characterization of `N_mem ≤ greedyMemoryCount acc s`. -/
theorem le_greedyMemoryCount_iff (acc : ℕ → Prop) [DecidablePred acc] (N_mem s : ℕ) :
    N_mem ≤ greedyMemoryCount acc s ↔ N_mem ≤ s ∧ ∀ k, s - N_mem ≤ k → k < s → acc k := by
  induction s generalizing N_mem with
  | zero => simp only [greedyMemoryCount_zero, Nat.le_zero, not_lt_zero, IsEmpty.forall_iff,
      implies_true, and_true]
  | succ s ih =>
    cases N_mem with
    | zero => simp only [zero_le, Nat.sub_zero, true_and, true_iff]; intro k hk₁ hk₂; omega
    | succ m =>
      rw [greedyMemoryCount_succ]; split_ifs with hs
      · rw [Nat.succ_le_succ_iff, ih m, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
        refine and_congr_right fun _ ↦
          ⟨fun h k hk₁ hk₂ ↦ ?_, fun h k hk₁ hk₂ ↦ h k hk₁ (by omega)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk₂ with hlt | rfl
        · exact h k hk₁ hlt
        · exact hs
      · exact ⟨fun h ↦ by omega, fun ⟨_, hwin⟩ ↦ (hs (hwin s (by omega) (by omega))).elim⟩

/-- At memory depth `N_mem = 1`, termination after step `s + 1` is equivalent to `acc s`. -/
theorem one_le_greedyMemoryCount_succ_iff (acc : ℕ → Prop) [DecidablePred acc] (s : ℕ) :
    1 ≤ greedyMemoryCount acc (s + 1) ↔ acc s := by
  rw [greedyMemoryCount_succ]; split_ifs with hs <;> simp [hs]
/-- Prefix termination equivalence at `N_mem = 1`. -/
theorem exists_le_one_le_greedyMemoryCount_succ_iff (acc : ℕ → Prop) [DecidablePred acc] (s : ℕ) :
    (∃ t ≤ s, 1 ≤ greedyMemoryCount acc (t + 1)) ↔ ∃ t ≤ s, acc t := by
  simp_rw [one_le_greedyMemoryCount_succ_iff]
/-- Eventual termination at `N_mem = 1` is equivalent to `∃ t, acc t`. -/
theorem exists_one_le_greedyMemoryCount_iff (acc : ℕ → Prop) [DecidablePred acc] :
    (∃ s, 1 ≤ greedyMemoryCount acc s) ↔ ∃ t, acc t := by
  refine ⟨?_, fun ⟨t, ht⟩ ↦ ⟨t + 1, (one_le_greedyMemoryCount_succ_iff acc t).mpr ht⟩⟩
  rintro ⟨_ | t, ht⟩
  · simp at ht
  · exact ⟨t, (one_le_greedyMemoryCount_succ_iff acc t).mp ht⟩

/-- Exact equality of first stopping times at `N_mem = 1`: `Nat.find h₁ = Nat.find h₀ + 1`. -/
theorem nat_find_one_le_greedyMemoryCount_eq_succ {acc : ℕ → Prop} [DecidablePred acc]
    (h₁ : ∃ s, 1 ≤ greedyMemoryCount acc s) (h₀ : ∃ t, acc t) :
    Nat.find h₁ = Nat.find h₀ + 1 := by
  rw [Nat.find_eq_iff]
  refine ⟨(one_le_greedyMemoryCount_succ_iff acc (Nat.find h₀)).mpr (Nat.find_spec h₀), ?_⟩
  rintro (_ | t) ht
  · simp
  · rw [one_le_greedyMemoryCount_succ_iff]; exact Nat.find_min h₀ (Nat.lt_of_succ_lt_succ ht)

/-- Pointwise monotonicity of the memory stopping condition with respect to `N_mem`. -/
theorem greedyMemoryCount_stop_of_le {acc : ℕ → Prop} [DecidablePred acc] {N₁ N₂ s : ℕ}
    (hN : N₁ ≤ N₂) (h₂ : N₂ ≤ greedyMemoryCount acc s) : N₁ ≤ greedyMemoryCount acc s :=
  hN.trans h₂
/-- Monotonicity of first stopping step in `N_mem`: `1 ≤ Nat.find h₁ ≤ Nat.find h₂`. -/
theorem nat_find_greedyMemoryCount_mono {acc : ℕ → Prop} [DecidablePred acc] {N₁ N₂ : ℕ}
    (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂) (h₂ : ∃ s, N₂ ≤ greedyMemoryCount acc s) :
    ∃ h₁ : (∃ s, N₁ ≤ greedyMemoryCount acc s),
      1 ≤ Nat.find h₁ ∧ Nat.find h₁ ≤ Nat.find h₂ := by
  have h₁ : ∃ s, N₁ ≤ greedyMemoryCount acc s := ⟨Nat.find h₂, hN.trans (Nat.find_spec h₂)⟩
  refine ⟨h₁, ?_, Nat.find_mono fun _ hs ↦ hN.trans hs⟩
  by_contra hlt; have hzero : Nat.find h₁ = 0 := by omega
  have hspec := Nat.find_spec h₁; rw [hzero, greedyMemoryCount_zero] at hspec; omega

/-- Strict delay past an isolated false-positive accuracy spike for `2 ≤ N_mem`. -/
theorem nat_find_greedyMemoryCount_gt_of_reset {acc : ℕ → Prop} [DecidablePred acc]
    {s₀ N_mem : ℕ} (hs₀_first : ∀ k < s₀, ¬ acc k) (hs₀ : acc s₀) (hs₁ : ¬ acc (s₀ + 1))
    (hN : 2 ≤ N_mem) (hstop : ∃ s, N_mem ≤ greedyMemoryCount acc s) :
    1 ≤ greedyMemoryCount acc (s₀ + 1) ∧ s₀ + 2 + N_mem ≤ Nat.find hstop ∧
      s₀ + 1 < Nat.find hstop := by
  have h1 : 1 ≤ greedyMemoryCount acc (s₀ + 1) :=
    (one_le_greedyMemoryCount_succ_iff acc s₀).mpr hs₀
  obtain ⟨hN_le, hwin⟩ := (le_greedyMemoryCount_iff acc N_mem (Nat.find hstop)).mp
    (Nat.find_spec hstop)
  have hge : s₀ + 2 + N_mem ≤ Nat.find hstop := by
    by_contra hlt; by_cases hcase : s₀ + 1 < Nat.find hstop
    · exact hs₁ (hwin (s₀ + 1) (by omega) hcase)
    · exact hs₀_first (Nat.find hstop - N_mem) (by omega)
        (hwin (Nat.find hstop - N_mem) le_rfl (by omega))
  exact ⟨h1, hge, by omega⟩
end GreedyMemory

/-! ### 4. Batch Look-Ahead and Randomized Error Estimation -/

section BatchLookAhead
variable {p m : Type*} [Fintype p] [Fintype m]
/-- Multi-point batch look-ahead `δ`-adjusted relative error `max_i ε(H̃, z_batch i)`. -/
noncomputable def batchLookAheadRelError {N : ℕ} (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    (z_batch : Fin (N + 1) → ℂ) : ℝ :=
  gridMaxAdjustedRelError H_surr H δ z_batch
theorem batchLookAheadRelError_def {N : ℕ} (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    (z_batch : Fin (N + 1) → ℂ) :
    batchLookAheadRelError H_surr H δ z_batch = gridMaxAdjustedRelError H_surr H δ z_batch := by rfl
/-- Nonnegativity of `batchLookAheadRelError` for `0 ≤ δ`. -/
theorem batchLookAheadRelError_nonneg {N : ℕ} (H_surr H : ℂ → Matrix p m ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (z_batch : Fin (N + 1) → ℂ) : 0 ≤ batchLookAheadRelError H_surr H δ z_batch :=
  gridMaxAdjustedRelError_nonneg H_surr H hδ z_batch
@[simp] theorem batchLookAheadRelError_fin_one (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    (z_batch : Fin 1 → ℂ) :
    batchLookAheadRelError H_surr H δ z_batch = lookAheadRelError H_surr H δ (z_batch 0) := by
  rw [batchLookAheadRelError_def, gridMaxAdjustedRelError_def, lookAheadRelError_def]
  simp [Finset.univ_unique, Fin.default_eq_zero]
theorem batchLookAheadRelError_lt_iff {N : ℕ} (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    (z_batch : Fin (N + 1) → ℂ) (tol : ℝ) :
    batchLookAheadRelError H_surr H δ z_batch < tol ↔
      ∀ i, adjustedRelError H_surr H δ (z_batch i) < tol :=
  gridMaxAdjustedRelError_lt_iff H_surr H δ z_batch tol
theorem batchLookAheadRelError_le_iff {N : ℕ} (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    (z_batch : Fin (N + 1) → ℂ) (tol : ℝ) :
    batchLookAheadRelError H_surr H δ z_batch ≤ tol ↔
      ∀ i, adjustedRelError H_surr H δ (z_batch i) ≤ tol :=
  gridMaxAdjustedRelError_le_iff H_surr H δ z_batch tol

/-- Attainment of `batchLookAheadRelError` at an argmax batch index `j_star`. -/
theorem exists_adjustedRelError_eq_batchLookAheadRelError {N : ℕ} (H_surr H : ℂ → Matrix p m ℂ)
    (δ : ℝ) (z_batch : Fin (N + 1) → ℂ) :
    ∃ j_star : Fin (N + 1),
      adjustedRelError H_surr H δ (z_batch j_star) = batchLookAheadRelError H_surr H δ z_batch ∧
      ∀ i, adjustedRelError H_surr H δ (z_batch i) ≤
        adjustedRelError H_surr H δ (z_batch j_star) := by
  obtain ⟨j_star, _, hj_eq⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ adjustedRelError H_surr H δ (z_batch i)
  rw [← gridMaxAdjustedRelError_def, ← batchLookAheadRelError_def] at hj_eq
  refine ⟨j_star, hj_eq.symm, fun i ↦ ?_⟩
  rw [← hj_eq, batchLookAheadRelError_def]
  exact adjustedRelError_le_gridMaxAdjustedRelError H_surr H δ z_batch i

/-- Strictness of batch look-ahead over 1-point look-ahead whenever `z_next ∈ Set.range z_batch`. -/
theorem lookAheadRelError_le_batchLookAheadRelError {N : ℕ} (H_surr H : ℂ → Matrix p m ℂ)
    (δ : ℝ) (z_batch : Fin (N + 1) → ℂ) {z_next : ℂ} (hz_next : z_next ∈ Set.range z_batch) :
    lookAheadRelError H_surr H δ z_next ≤ batchLookAheadRelError H_surr H δ z_batch := by
  obtain ⟨i, rfl⟩ := hz_next; rw [batchLookAheadRelError_def]
  exact lookAheadRelError_le_gridMaxAdjustedRelError H_surr H δ z_batch rfl
/-- Passing batch termination implies passing 1-point look-ahead at any `z_next ∈ Set.range`. -/
theorem lookAheadRelError_lt_of_batchLookAheadRelError_lt {N : ℕ} (H_surr H : ℂ → Matrix p m ℂ)
    (δ : ℝ) (z_batch : Fin (N + 1) → ℂ) {tol : ℝ}
    (hbatch : batchLookAheadRelError H_surr H δ z_batch < tol) {z_next : ℂ}
    (hz_next : z_next ∈ Set.range z_batch) : lookAheadRelError H_surr H δ z_next < tol :=
  (lookAheadRelError_le_batchLookAheadRelError H_surr H δ z_batch hz_next).trans_lt hbatch
/-- Comparison of `batchLookAheadRelError` with `maxAdjustedRelErrorOn`. -/
theorem batchLookAheadRelError_le_maxAdjustedRelErrorOn {N : ℕ} (H_surr H : ℂ → Matrix p m ℂ)
    (δ : ℝ) {Ω : Set ℂ} (hbdd : BddAbove (adjustedRelError H_surr H δ '' Ω))
    (z_batch : Fin (N + 1) → ℂ) (hΩ : Set.range z_batch ⊆ Ω) :
    batchLookAheadRelError H_surr H δ z_batch ≤ maxAdjustedRelErrorOn H_surr H δ Ω :=
  (batchLookAheadRelError_le_iff _ _ _ _ _).mpr fun i ↦
    adjustedRelError_le_maxAdjustedRelErrorOn H_surr H δ hbdd (hΩ ⟨i, rfl⟩)
end BatchLookAhead

section SurrogateMeasurability
open scoped Matrix.Norms.Frobenius

private lemma measurable_of_eq_off_finset {h : ℂ → ℂ} (s : Finset ℂ) :
    ∀ {g : ℂ → ℂ}, Measurable g → (∀ z, z ∉ s → h z = g z) → Measurable h := by
  classical
  induction s using Finset.induction_on with
  | empty => intro g hg hfg; simpa only [funext fun z ↦ hfg z (Finset.notMem_empty z)] using hg
  | insert a s _ ih =>
    intro g hg hfg
    have hg' : Measurable fun z ↦ if z = a then h a else g z :=
      Measurable.ite (measurableSet_singleton a) measurable_const hg
    refine ih hg' fun z hz ↦ ?_
    by_cases hza : z = a
    · simp [hza]
    · simp [hza, hfg z fun hm ↦ (Finset.mem_insert.mp hm).elim hza hz]

private lemma measurable_frobenius_norm {p m : Type*} [Fintype p] [Fintype m]
    {F : ℂ → Matrix p m ℂ} (hF : ∀ a b, Measurable fun z ↦ F z a b) :
    Measurable fun z ↦ ‖F z‖ := by
  have hsq : ∀ z, ‖F z‖ = Real.sqrt (∑ a : p, ∑ b : m, ‖F z a b‖ ^ 2) := fun z ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (F z)), frobenius_norm_sq_eq_sum_normSq]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Complex.normSq_eq_norm_sq _
  simp_rw [hsq]
  exact Real.continuous_sqrt.measurable.comp <| Finset.measurable_sum _ fun a _ ↦
    Finset.measurable_sum _ fun b _ ↦ ((hF a b).norm).pow_const 2

private lemma measurable_barycentricEval_entry {r : ℕ} (z_nodes f q : Fin (r + 1) → ℂ) :
    Measurable (Complex.barycentricEval z_nodes f q) := by
  classical
  have hsum : ∀ u : Fin (r + 1) → ℂ, Measurable fun z ↦ ∑ k, u k / (z - z_nodes k) := fun _ ↦
    Finset.measurable_sum _ fun _ _ ↦ measurable_const.div (measurable_id.sub measurable_const)
  have hnum : Measurable (Complex.barycentricNum z_nodes f q) := by
    rw [funext (Complex.barycentricNum_def z_nodes f q)]; exact hsum _
  have hden : Measurable (Complex.barycentricDen z_nodes q) := by
    rw [funext (Complex.barycentricDen_def z_nodes q)]; exact hsum _
  refine measurable_of_eq_off_finset (Finset.univ.image z_nodes)
    (g := fun z ↦ Complex.barycentricNum z_nodes f q z / Complex.barycentricDen z_nodes q z)
    (hnum.div hden) fun z hz ↦ ?_
  have hnot : ¬ ∃ k, z = z_nodes k ∧ q k ≠ 0 := by
    rintro ⟨k, rfl, _⟩; exact hz (Finset.mem_image_of_mem z_nodes (Finset.mem_univ k))
  simp only [Complex.barycentricEval_def, hnot, ↓reduceDIte]

private lemma measurable_pencilTransfer_entry {n m p : Type*} [Fintype n] [DecidableEq n]
    (E A : Matrix n n ℂ) (B : Matrix n m ℂ) (C : Matrix p n ℂ) (a : p) (b : m) :
    Measurable fun z ↦ pencilTransfer E A B C z a b := by
  classical
  let P : ℂ → Matrix n n ℂ := fun z ↦ z • E - A
  have hP : Continuous P := (continuous_id.smul continuous_const).sub continuous_const
  have hset : MeasurableSet {z : ℂ | IsUnit (P z).det} := by
    rw [show {z : ℂ | IsUnit (P z).det} = {z : ℂ | (P z).det ≠ 0} from
      Set.ext fun _ ↦ isUnit_iff_ne_zero]
    exact (isOpen_ne.preimage hP.matrix_det).measurableSet
  have hinv : ∀ i j : n, Measurable fun z ↦ (P z)⁻¹ i j := fun i j ↦ by
    have hform : (fun z ↦ (P z)⁻¹ i j) =
        fun z ↦ if IsUnit (P z).det then ((P z).det)⁻¹ * (P z).adjugate i j else 0 := by
      ext z; by_cases hu : IsUnit (P z).det
      · simp only [hu, ↓reduceIte, Matrix.nonsing_inv_apply _ hu, Matrix.smul_apply, smul_eq_mul,
          Units.val_inv_eq_inv_val, IsUnit.unit_spec]
      · simp only [hu, ↓reduceIte, Matrix.nonsing_inv_apply_not_isUnit _ hu, Matrix.zero_apply]
    rw [hform]
    exact Measurable.ite hset (hP.matrix_det.measurable.inv.mul
      ((continuous_apply j).comp ((continuous_apply i).comp hP.matrix_adjugate)).measurable)
      measurable_const
  rw [show (fun z ↦ pencilTransfer E A B C z a b) =
      fun z ↦ ∑ k : n, (∑ i : n, C a i * (P z)⁻¹ i k) * B k b by
    ext z; rw [pencilTransfer_def]; simp [P, Matrix.mul_apply]]
  exact Finset.measurable_sum _ fun k _ ↦
    (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hinv i k)).mul measurable_const

/-- Unconditional Borel measurability of `adjustedRelError` for
`barycentricOutputSurrogate` and `Matrix.pencilTransfer`. -/
theorem measurable_adjustedRelError_barycentricOutputSurrogate {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [Fintype p] {r : ℕ} (E A : Matrix n n ℂ)
    (B : Matrix n m ℂ) (C : Matrix p n ℂ) (z_nodes q : Fin (r + 1) → ℂ) (δ : ℝ) :
    Measurable (adjustedRelError (barycentricOutputSurrogate E A B C z_nodes q)
      (pencilTransfer E A B C) δ) := by
  rw [funext (adjustedRelError_def _ _ δ)]
  have hsurr : ∀ a b, Measurable fun z ↦ barycentricOutputSurrogate E A B C z_nodes q z a b := by
    intro a b; simp_rw [barycentricOutputSurrogate_apply]
    exact measurable_barycentricEval_entry _ _ _
  have hH := measurable_pencilTransfer_entry E A B C
  exact (measurable_frobenius_norm fun a b ↦ (hsurr a b).sub (hH a b)).div
    ((measurable_frobenius_norm hH).add measurable_const)
end SurrogateMeasurability

section RandomizedErrorBounds

/-- Exact i.i.d. missed-detection probability identity under `MeasureTheory.Measure.pi`. -/
theorem pi_forall_notMem_toReal {N : ℕ} (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {E_exceed : Set ℂ} (hE : MeasurableSet E_exceed) :
    (Measure.pi (fun _ : Fin (N + 1) ↦ μ)
      {z_batch : Fin (N + 1) → ℂ | ∀ i, z_batch i ∉ E_exceed}).toReal =
      (1 - (μ E_exceed).toReal) ^ (N + 1) := by
  have hset : {z_batch : Fin (N + 1) → ℂ | ∀ i, z_batch i ∉ E_exceed} =
      Set.univ.pi (fun _ : Fin (N + 1) ↦ E_exceedᶜ) := by ext z_batch; simp
  rw [hset, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, prob_compl_eq_one_sub hE,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]

/-- Exact false-termination probability formula for randomized batch error estimation. -/
theorem pi_batchLookAheadRelError_lt_toReal_eq {p_dim m_dim : Type*} [Fintype p_dim]
    [Fintype m_dim] {N : ℕ} (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {H_surr H : ℂ → Matrix p_dim m_dim ℂ} {δ : ℝ}
    (hmeas : Measurable (adjustedRelError H_surr H δ)) (tol : ℝ) :
    (Measure.pi (fun _ : Fin (N + 1) ↦ μ)
      {z_batch : Fin (N + 1) → ℂ | batchLookAheadRelError H_surr H δ z_batch < tol}).toReal =
      (1 - (μ {z : ℂ | tol ≤ adjustedRelError H_surr H δ z}).toReal) ^ (N + 1) := by
  have hE : MeasurableSet {z : ℂ | tol ≤ adjustedRelError H_surr H δ z} := hmeas measurableSet_Ici
  have hev : {z_batch : Fin (N + 1) → ℂ | batchLookAheadRelError H_surr H δ z_batch < tol} =
      {z_batch : Fin (N + 1) → ℂ |
        ∀ i, z_batch i ∉ {z : ℂ | tol ≤ adjustedRelError H_surr H δ z}} := by
    ext z_batch; simp only [Set.mem_ofPred_eq, batchLookAheadRelError_lt_iff, not_le]
  rw [hev, pi_forall_notMem_toReal μ hE]

/-- Probabilistic false-termination tail bound `(1 - p) ^ (N + 1)`. -/
theorem pi_batchLookAheadRelError_lt_toReal_le {p_dim m_dim : Type*} [Fintype p_dim]
    [Fintype m_dim] {N : ℕ} (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {H_surr H : ℂ → Matrix p_dim m_dim ℂ} {δ : ℝ}
    (hmeas : Measurable (adjustedRelError H_surr H δ)) {tol p : ℝ}
    (hp : p ≤ (μ {z : ℂ | tol ≤ adjustedRelError H_surr H δ z}).toReal) :
    (Measure.pi (fun _ : Fin (N + 1) ↦ μ)
      {z_batch : Fin (N + 1) → ℂ | batchLookAheadRelError H_surr H δ z_batch < tol}).toReal ≤
      (1 - p) ^ (N + 1) := by
  rw [pi_batchLookAheadRelError_lt_toReal_eq μ hmeas tol]
  have hle_one : (μ {z : ℂ | tol ≤ adjustedRelError H_surr H δ z}).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  exact pow_le_pow_left₀ (by linarith) (by linarith) (N + 1)

/-- Asymptotic decay of false-termination probability to `0` as `N → ∞` when `0 < p`. -/
theorem tendsto_pi_batchLookAheadRelError_lt_toReal_zero {p_dim m_dim : Type*} [Fintype p_dim]
    [Fintype m_dim] (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {H_surr H : ℂ → Matrix p_dim m_dim ℂ} {δ : ℝ}
    (hmeas : Measurable (adjustedRelError H_surr H δ)) {tol p : ℝ} (hp_pos : 0 < p)
    (hp : p ≤ (μ {z : ℂ | tol ≤ adjustedRelError H_surr H δ z}).toReal) :
    Tendsto (fun N : ℕ ↦ (1 - p) ^ (N + 1)) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ (Measure.pi (fun _ : Fin (N + 1) ↦ μ)
        {z_batch : Fin (N + 1) → ℂ | batchLookAheadRelError H_surr H δ z_batch < tol}).toReal)
        atTop (𝓝 0) := by
  have hle_one : (μ {z : ℂ | tol ≤ adjustedRelError H_surr H δ z}).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have hpow : Tendsto (fun N : ℕ ↦ (1 - p) ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp
      (tendsto_add_atTop_nat 1)
  exact ⟨hpow, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ pi_batchLookAheadRelError_lt_toReal_le μ hmeas hp)⟩
end RandomizedErrorBounds

/-! ### 5. Rescaled Non-Intrusive Error Estimators `η_LA`, `η_R`, and `η_BLA` -/

section RescaledErrorEstimators
variable {p m : Type*} [Fintype p] [Fintype m]

/-- Single-point rescaled look-ahead error estimator `η_LA(z) = ε₁ * (‖Q(z_next)‖ / ‖Q(z)‖)`. -/
noncomputable def lookAheadErrorEstimator {r : ℕ} (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    (z_nodes q : Fin (r + 1) → ℂ) (z_next z : ℂ) : ℝ :=
  lookAheadRelError H_surr H δ z_next *
    (‖Complex.barycentricDen z_nodes q z_next‖ / ‖Complex.barycentricDen z_nodes q z‖)
theorem lookAheadErrorEstimator_def {r : ℕ} (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    (z_nodes q : Fin (r + 1) → ℂ) (z_next z : ℂ) :
    lookAheadErrorEstimator H_surr H δ z_nodes q z_next z = lookAheadRelError H_surr H δ z_next *
      (‖Complex.barycentricDen z_nodes q z_next‖ / ‖Complex.barycentricDen z_nodes q z‖) := by rfl
/-- Nonnegativity of `lookAheadErrorEstimator` for `0 ≤ δ`. -/
theorem lookAheadErrorEstimator_nonneg {r : ℕ} (H_surr H : ℂ → Matrix p m ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (z_nodes q : Fin (r + 1) → ℂ) (z_next z : ℂ) :
    0 ≤ lookAheadErrorEstimator H_surr H δ z_nodes q z_next z :=
  mul_nonneg (lookAheadRelError_nonneg H_surr H hδ z_next)
    (div_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Multi-point batch / randomized rescaled error estimator `η_R(z)`. -/
noncomputable def batchErrorEstimator {r N : ℕ} (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    (z_nodes q : Fin (r + 1) → ℂ) (z_batch : Fin (N + 1) → ℂ) (j_star : Fin (N + 1)) (z : ℂ) : ℝ :=
  batchLookAheadRelError H_surr H δ z_batch *
    (‖Complex.barycentricDen z_nodes q (z_batch j_star)‖ / ‖Complex.barycentricDen z_nodes q z‖)
theorem batchErrorEstimator_def {r N : ℕ} (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    (z_nodes q : Fin (r + 1) → ℂ) (z_batch : Fin (N + 1) → ℂ) (j_star : Fin (N + 1)) (z : ℂ) :
    batchErrorEstimator H_surr H δ z_nodes q z_batch j_star z =
      batchLookAheadRelError H_surr H δ z_batch *
        (‖Complex.barycentricDen z_nodes q (z_batch j_star)‖ /
          ‖Complex.barycentricDen z_nodes q z‖) := by rfl
/-- Nonnegativity of `batchErrorEstimator` for `0 ≤ δ`. -/
theorem batchErrorEstimator_nonneg {r N : ℕ} (H_surr H : ℂ → Matrix p m ℂ) {δ : ℝ} (hδ : 0 ≤ δ)
    (z_nodes q : Fin (r + 1) → ℂ) (z_batch : Fin (N + 1) → ℂ) (j_star : Fin (N + 1)) (z : ℂ) :
    0 ≤ batchErrorEstimator H_surr H δ z_nodes q z_batch j_star z :=
  mul_nonneg (batchLookAheadRelError_nonneg H_surr H hδ z_batch)
    (div_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Exact calibration `η_LA(z_next) = ε₁` when `Complex.barycentricDen z_nodes q z_next ≠ 0`. -/
@[simp] theorem lookAheadErrorEstimator_self {r : ℕ} (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    {z_nodes q : Fin (r + 1) → ℂ} {z_next : ℂ}
    (hden : Complex.barycentricDen z_nodes q z_next ≠ 0) :
    lookAheadErrorEstimator H_surr H δ z_nodes q z_next z_next =
      lookAheadRelError H_surr H δ z_next := by
  rw [lookAheadErrorEstimator_def, div_self (norm_ne_zero_iff.mpr hden), mul_one]
/-- Exact calibration `η_R(z_batch j_star) = ε_N` when `Q(z_batch j_star) ≠ 0`. -/
@[simp] theorem batchErrorEstimator_self {r N : ℕ} (H_surr H : ℂ → Matrix p m ℂ) (δ : ℝ)
    {z_nodes q : Fin (r + 1) → ℂ} (z_batch : Fin (N + 1) → ℂ) (j_star : Fin (N + 1))
    (hden : Complex.barycentricDen z_nodes q (z_batch j_star) ≠ 0) :
    batchErrorEstimator H_surr H δ z_nodes q z_batch j_star (z_batch j_star) =
      batchLookAheadRelError H_surr H δ z_batch := by
  rw [batchErrorEstimator_def, div_self (norm_ne_zero_iff.mpr hden), mul_one]

/-- Coincidence of `batchErrorEstimator` and `lookAheadErrorEstimator` when `j_star`
maximizes `adjustedRelError` over `z_batch` and `z_batch j_star = z_next`. -/
theorem batchErrorEstimator_eq_lookAheadErrorEstimator {r N : ℕ} (H_surr H : ℂ → Matrix p m ℂ)
    (δ : ℝ) (z_nodes q : Fin (r + 1) → ℂ) {z_batch : Fin (N + 1) → ℂ} {j_star : Fin (N + 1)}
    {z_next : ℂ} (hmax : ∀ i, adjustedRelError H_surr H δ (z_batch i) ≤
      adjustedRelError H_surr H δ (z_batch j_star)) (hnext : z_batch j_star = z_next) (z : ℂ) :
    batchErrorEstimator H_surr H δ z_nodes q z_batch j_star z =
      lookAheadErrorEstimator H_surr H δ z_nodes q z_next z := by
  have hbatch_eq :
      batchLookAheadRelError H_surr H δ z_batch = lookAheadRelError H_surr H δ z_next := by
    rw [lookAheadRelError_def, ← hnext]
    refine le_antisymm ((batchLookAheadRelError_le_iff H_surr H δ z_batch _).mpr hmax) ?_
    rw [batchLookAheadRelError_def]
    exact adjustedRelError_le_gridMaxAdjustedRelError _ _ _ _ j_star
  rw [batchErrorEstimator_def, lookAheadErrorEstimator_def, hbatch_eq, hnext]
end RescaledErrorEstimators

section EstimatorDeltaCharacterization
variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
  {r : ℕ} {E A : Matrix n n ℂ} {B : Matrix n m ℂ} (C : Matrix p n ℂ)
  {z_nodes q : Fin (r + 1) → ℂ} (δ : ℝ)

/-- Exact `Δ`-factor representation `η_LA(z) = Δ(z_next) * ‖Q(z)‖⁻¹` for
`barycentricOutputSurrogate`. -/
theorem lookAheadErrorEstimator_barycentricOutputSurrogate {z_next : ℂ}
    (hreg : ∀ j, IsUnit (z_nodes j • E - A)) (hz_next_unit : IsUnit (z_next • E - A))
    (hz_next : z_next ∉ Set.range z_nodes) (hden_next : Complex.barycentricDen z_nodes q z_next ≠ 0)
    (z : ℂ) :
    lookAheadErrorEstimator (barycentricOutputSurrogate E A B C z_nodes q) (pencilTransfer E A B C)
      δ z_nodes q z_next z = outputConditionFactor E A B C δ
        (barycentricStateDefect E A B z_nodes q) z_next *
        ‖Complex.barycentricDen z_nodes q z‖⁻¹ := by
  rw [lookAheadErrorEstimator_def,
    lookAheadRelError_barycentricOutputSurrogate C δ hreg hz_next_unit hz_next hden_next,
    div_eq_mul_inv, ← mul_assoc,
    mul_assoc (outputConditionFactor E A B C δ (barycentricStateDefect E A B z_nodes q) z_next),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hden_next), mul_one]

/-- Exact discrepancy `ε(H̃, z) - η_LA(z) = (Δ(z) - Δ(z_next)) * ‖Q(z)‖⁻¹`. -/
theorem adjustedRelError_sub_lookAheadErrorEstimator {z_next z : ℂ}
    (hreg : ∀ j, IsUnit (z_nodes j • E - A)) (hz_next_unit : IsUnit (z_next • E - A))
    (hz_next : z_next ∉ Set.range z_nodes) (hden_next : Complex.barycentricDen z_nodes q z_next ≠ 0)
    (hz_unit : IsUnit (z • E - A)) (hz : z ∉ Set.range z_nodes)
    (hden_z : Complex.barycentricDen z_nodes q z ≠ 0) :
    adjustedRelError (barycentricOutputSurrogate E A B C z_nodes q) (pencilTransfer E A B C) δ z -
        lookAheadErrorEstimator (barycentricOutputSurrogate E A B C z_nodes q)
          (pencilTransfer E A B C) δ z_nodes q z_next z =
      (outputConditionFactor E A B C δ (barycentricStateDefect E A B z_nodes q) z -
        outputConditionFactor E A B C δ (barycentricStateDefect E A B z_nodes q) z_next) *
        ‖Complex.barycentricDen z_nodes q z‖⁻¹ := by
  rw [adjustedRelError_barycentricOutputSurrogate C δ hreg hz_unit hz hden_z,
    lookAheadErrorEstimator_barycentricOutputSurrogate C δ hreg hz_next_unit hz_next hden_next z,
    sub_mul]

/-- Exact underestimation equivalence `η_LA(z) < ε(H̃, z) ↔ Δ(z_next) < Δ(z)`. -/
theorem lookAheadErrorEstimator_lt_adjustedRelError_iff {z_next z : ℂ}
    (hreg : ∀ j, IsUnit (z_nodes j • E - A)) (hz_next_unit : IsUnit (z_next • E - A))
    (hz_next : z_next ∉ Set.range z_nodes) (hden_next : Complex.barycentricDen z_nodes q z_next ≠ 0)
    (hz_unit : IsUnit (z • E - A)) (hz : z ∉ Set.range z_nodes)
    (hden_z : Complex.barycentricDen z_nodes q z ≠ 0) :
    lookAheadErrorEstimator (barycentricOutputSurrogate E A B C z_nodes q) (pencilTransfer E A B C)
      δ z_nodes q z_next z < adjustedRelError (barycentricOutputSurrogate E A B C z_nodes q)
        (pencilTransfer E A B C) δ z ↔
      outputConditionFactor E A B C δ (barycentricStateDefect E A B z_nodes q) z_next <
        outputConditionFactor E A B C δ (barycentricStateDefect E A B z_nodes q) z := by
  rw [lookAheadErrorEstimator_barycentricOutputSurrogate C δ hreg hz_next_unit hz_next hden_next z,
    adjustedRelError_barycentricOutputSurrogate C δ hreg hz_unit hz hden_z]
  exact mul_lt_mul_iff_left₀ (inv_pos.mpr (norm_pos_iff.mpr hden_z))

/-- Exact `Δ`-factor representation `η_R(z) = Δ(z_batch j_star) * ‖Q(z)‖⁻¹` when `j_star` attains
`batchLookAheadRelError`. -/
theorem batchErrorEstimator_barycentricOutputSurrogate {N : ℕ}
    {z_batch : Fin (N + 1) → ℂ} {j_star : Fin (N + 1)} (hreg : ∀ j, IsUnit (z_nodes j • E - A))
    (hmax : ∀ i, adjustedRelError (barycentricOutputSurrogate E A B C z_nodes q)
      (pencilTransfer E A B C) δ (z_batch i) ≤ adjustedRelError
      (barycentricOutputSurrogate E A B C z_nodes q) (pencilTransfer E A B C) δ (z_batch j_star))
    (hj_unit : IsUnit (z_batch j_star • E - A)) (hj_notMem : z_batch j_star ∉ Set.range z_nodes)
    (hden_j : Complex.barycentricDen z_nodes q (z_batch j_star) ≠ 0) (z : ℂ) :
    batchErrorEstimator (barycentricOutputSurrogate E A B C z_nodes q) (pencilTransfer E A B C) δ
      z_nodes q z_batch j_star z = outputConditionFactor E A B C δ
        (barycentricStateDefect E A B z_nodes q) (z_batch j_star) *
        ‖Complex.barycentricDen z_nodes q z‖⁻¹ := by
  rw [batchErrorEstimator_eq_lookAheadErrorEstimator _ _ δ z_nodes q hmax rfl z,
    lookAheadErrorEstimator_barycentricOutputSurrogate C δ hreg hj_unit hj_notMem hden_j z]

/-- Exact discrepancy formula for `batchErrorEstimator` when `j_star` attains
`batchLookAheadRelError`. -/
theorem adjustedRelError_sub_batchErrorEstimator {N : ℕ}
    {z_batch : Fin (N + 1) → ℂ} {j_star : Fin (N + 1)} {z : ℂ}
    (hreg : ∀ j, IsUnit (z_nodes j • E - A))
    (hmax : ∀ i, adjustedRelError (barycentricOutputSurrogate E A B C z_nodes q)
      (pencilTransfer E A B C) δ (z_batch i) ≤ adjustedRelError
      (barycentricOutputSurrogate E A B C z_nodes q) (pencilTransfer E A B C) δ (z_batch j_star))
    (hj_unit : IsUnit (z_batch j_star • E - A)) (hj_notMem : z_batch j_star ∉ Set.range z_nodes)
    (hden_j : Complex.barycentricDen z_nodes q (z_batch j_star) ≠ 0)
    (hz_unit : IsUnit (z • E - A)) (hz : z ∉ Set.range z_nodes)
    (hden_z : Complex.barycentricDen z_nodes q z ≠ 0) :
    adjustedRelError (barycentricOutputSurrogate E A B C z_nodes q) (pencilTransfer E A B C) δ z -
        batchErrorEstimator (barycentricOutputSurrogate E A B C z_nodes q) (pencilTransfer E A B C)
          δ z_nodes q z_batch j_star z =
      (outputConditionFactor E A B C δ (barycentricStateDefect E A B z_nodes q) z -
        outputConditionFactor E A B C δ (barycentricStateDefect E A B z_nodes q) (z_batch j_star)) *
        ‖Complex.barycentricDen z_nodes q z‖⁻¹ := by
  rw [adjustedRelError_barycentricOutputSurrogate C δ hreg hz_unit hz hden_z,
    batchErrorEstimator_barycentricOutputSurrogate C δ hreg hmax hj_unit hj_notMem hden_j z,
    sub_mul]

/-- Pointwise non-underestimation characterization `ε(H̃, z) ≤ η_R(z) ↔ Δ(z) ≤ Δ(z_batch j_star)`
when `j_star` attains `batchLookAheadRelError`. -/
theorem adjustedRelError_le_batchErrorEstimator_iff {N : ℕ}
    {z_batch : Fin (N + 1) → ℂ} {j_star : Fin (N + 1)} {z : ℂ}
    (hreg : ∀ j, IsUnit (z_nodes j • E - A))
    (hmax : ∀ i, adjustedRelError (barycentricOutputSurrogate E A B C z_nodes q)
      (pencilTransfer E A B C) δ (z_batch i) ≤ adjustedRelError
      (barycentricOutputSurrogate E A B C z_nodes q) (pencilTransfer E A B C) δ (z_batch j_star))
    (hj_unit : IsUnit (z_batch j_star • E - A)) (hj_notMem : z_batch j_star ∉ Set.range z_nodes)
    (hden_j : Complex.barycentricDen z_nodes q (z_batch j_star) ≠ 0)
    (hz_unit : IsUnit (z • E - A)) (hz : z ∉ Set.range z_nodes)
    (hden_z : Complex.barycentricDen z_nodes q z ≠ 0) :
    adjustedRelError (barycentricOutputSurrogate E A B C z_nodes q) (pencilTransfer E A B C) δ z ≤
      batchErrorEstimator (barycentricOutputSurrogate E A B C z_nodes q) (pencilTransfer E A B C) δ
        z_nodes q z_batch j_star z ↔
      outputConditionFactor E A B C δ (barycentricStateDefect E A B z_nodes q) z ≤
        outputConditionFactor E A B C δ (barycentricStateDefect E A B z_nodes q)
          (z_batch j_star) := by
  rw [adjustedRelError_barycentricOutputSurrogate C δ hreg hz_unit hz hden_z,
    batchErrorEstimator_barycentricOutputSurrogate C δ hreg hmax hj_unit hj_notMem hden_j z]
  exact mul_le_mul_iff_left₀ (inv_pos.mpr (norm_pos_iff.mpr hden_z))

end EstimatorDeltaCharacterization

end Papers.arxiv_2303_01015
