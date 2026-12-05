module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antesh Upadhyay, Abolfazl Hashemi,
   "Improved Convergence Analysis and SNR Control Strategies for Federated Learning in the
   Presence of Noise", arXiv:2307.07406 (v1), https://arxiv.org/abs/2307.07406, DOI:
   https://doi.org/10.1109/ACCESS.2023.3288613. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2307_07406.Basic
public import Papers.arxiv_2307_07406.SamplingMoments
public import Papers.arxiv_2307_07406.FedAvgSystem
public import Papers.arxiv_2307_07406.FedAvgMartingale
public import Papers.arxiv_2307_07406.FedAvgDrift

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `Noisy-FedAvg` Per-Round Descent Bounds

This module formalizes the per-round expected objective descent bounds for `Noisy-FedAvg`
(`arXiv:2307.07406v1`, Appendix) in a real Hilbert space `H` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2307_07406.noisyFedAvg_oneStep_bound_of_scale`: unified per-round progress bound
  for `NoisyFedAvgSystem.globalIterateOfScale η c` with general uplink noise scale `c : ℝ`,
  retaining the full `- (η * E / 2)` gradient-norm descent term for all `0 ≤ η` and
  `η * L * E ≤ 1 / 2`.
* `Papers.arxiv_2307_07406.noisyFedAvg_oneStep_bound`: per-round progress bound for
  step-size-scaled uplink noise (`c = η`) matching the exact right-hand side of
  `\label{sep26-lem3}` in `arXiv:2307.07406v1` for all `0 ≤ η` and `η * L * E ≤ 1 / 2`.
* `Papers.arxiv_2307_07406.noisyFedAvg_oneStep_bound_alg1`: per-round progress bound for the
  unscaled uplink channel aggregation (`NoisyFedAvgSystem.globalIterate η`, `c = 1`) with full
  `- (η * E / 2)` descent and uplink variance prefactor `L / (2 * r)` for all `0 ≤ η` and
  `η * L * E ≤ 1 / 2`.

## Source correspondence

* Appendix, `\label{sep26-lem3}` (`root_one_column.tex`,
  lines 859–1102): `noisyFedAvg_oneStep_bound_of_scale`, `noisyFedAvg_oneStep_bound`,
  `noisyFedAvg_oneStep_bound_alg1`.

## Formalization Notes

* In `arXiv:2307.07406v1`, `\label{alg:noisy-fed-avg}` adds
  unscaled uplink noise `e_k^{(i)}` (`c = 1`), whereas Appendix equation `\label{eq:feb28-1}`
  multiplies `e_k^{(i)}` by `η_k` (`c = η`); we formalize both models (`noisyFedAvg_oneStep_bound`
  for `c = η` and `noisyFedAvg_oneStep_bound_alg1` for `c = 1`), and retain the full `- η_k E / 2`
  gradient term from `\label{eq:sep26-7}` in `noisyFedAvg_oneStep_bound_of_scale` so single-step
  local updates `E = 1` are covered without loss.
-/

open Finset MeasureTheory ProbabilityTheory Filter

open scoped RealInnerProductSpace ENNReal

namespace Papers.arxiv_2307_07406

public section

variable {Ω Ξ H : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ### Finite-sum and subset-average `L²(μ)` / independence helpers -/

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [IsProbabilityMeasure μ] in
private lemma memLp_two_univ_sum {n : ℕ} (v : Fin n → Ω → H)
    (hv : ∀ i, MemLp (v i) 2 μ) :
    MemLp (fun ω ↦ ∑ i : Fin n, v i ω) 2 μ := by
  have hs : ∀ s : Finset (Fin n), MemLp (fun ω ↦ ∑ i ∈ s, v i ω) 2 μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hv a).add ih
  exact hs Finset.univ

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [IsProbabilityMeasure μ] in
private lemma memLp_two_range_sum (m : ℕ) (v : ℕ → Ω → H)
    (hv : ∀ t, MemLp (v t) 2 μ) :
    MemLp (fun ω ↦ ∑ t ∈ Finset.range m, v t ω) 2 μ := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hv m)

private lemma measurable_subset_avg (sys : NoisyFedAvgSystem Ω Ξ H μ) (k : ℕ)
    {v : Fin sys.n → Ω → H} (hv_meas : ∀ i, Measurable (v i)) :
    Measurable (fun ω ↦ (sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω, v i ω) := by
  classical
  have hsplit : (fun ω ↦ ∑ i ∈ sys.S k ω, v i ω) =
      fun ω ↦ ∑ i : Fin sys.n, if i ∈ sys.S k ω then v i ω else 0 := by
    ext ω
    simp [Finset.sum_ite_mem]
  refine (?_ : Measurable (fun ω ↦ ∑ i ∈ sys.S k ω, v i ω)).const_smul (sys.r : ℝ)⁻¹
  rw [hsplit]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hmem : MeasurableSet (sys.S k ⁻¹' {s : Finset (Fin sys.n) | i ∈ s}) :=
    MeasurableSet.of_discrete.preimage (sys.hS_meas k)
  exact (hv_meas i).ite hmem measurable_const

private lemma memLp_two_subset_avg (sys : NoisyFedAvgSystem Ω Ξ H μ) (k : ℕ)
    {v : Fin sys.n → Ω → H} (hv_meas : ∀ i, Measurable (v i))
    (hv_L2 : ∀ i, MemLp (v i) 2 μ) :
    MemLp (fun ω ↦ (sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω, v i ω) 2 μ := by
  have hmeas_sum : Measurable (fun ω ↦ ∑ i ∈ sys.S k ω, v i ω) := by
    classical
    have hsplit : (fun ω ↦ ∑ i ∈ sys.S k ω, v i ω) =
        fun ω ↦ ∑ i : Fin sys.n, if i ∈ sys.S k ω then v i ω else 0 := by
      ext ω
      simp [Finset.sum_ite_mem]
    rw [hsplit]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    have hmem : MeasurableSet (sys.S k ⁻¹' {s : Finset (Fin sys.n) | i ∈ s}) :=
      MeasurableSet.of_discrete.preimage (sys.hS_meas k)
    exact (hv_meas i).ite hmem measurable_const
  have hdom : MemLp (fun ω ↦ ∑ i : Fin sys.n, ‖v i ω‖) 2 μ := by
    have hs : ∀ s : Finset (Fin sys.n), MemLp (fun ω ↦ ∑ i ∈ s, ‖v i ω‖) 2 μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hv_L2 a).norm.add ih
    exact hs Finset.univ
  have hsum_L2 : MemLp (fun ω ↦ ∑ i ∈ sys.S k ω, v i ω) 2 μ :=
    hdom.mono' hmeas_sum.aestronglyMeasurable (Eventually.of_forall fun ω ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ ↦ norm_nonneg _))
  exact hsum_L2.const_smul (sys.r : ℝ)⁻¹

private lemma exists_measurable_iterate_and_gSum (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k : ℕ) :
    ∃ Φ : ((Fin k → RoundData sys.n Ξ H) × (Fin sys.n → H) × (ℕ → Fin sys.n → Ξ)) →
        H × (Fin sys.n → H),
      Measurable Φ ∧
      ∀ ω, Φ (sys.hist k ω, (fun i ↦ sys.ν k i ω), (fun τ i ↦ sys.batch k τ i ω)) =
        (sys.globalIterateOfScale η c k ω,
          fun i ↦ ∑ τ ∈ Finset.range sys.E, sys.gHatOfScale η c k τ i ω) := by
  let T := (Fin k → RoundData sys.n Ξ H) × (Fin sys.n → H) × (ℕ → Fin sys.n → Ξ)
  let Φ : T → H × (Fin sys.n → H) := fun p ↦
    let w := sys.globalIterateMap η c k p.1
    (w, fun i ↦ ∑ τ ∈ Finset.range sys.E,
      sys.gStoch i (sys.localTrajPrefix η τ w p.2.1 (fun t : Fin τ ↦ p.2.2 t.1) i)
        (p.2.2 τ i))
  refine ⟨Φ, ?_, fun ω ↦ ?_⟩
  · have hw : Measurable (fun p : T ↦ sys.globalIterateMap η c k p.1) :=
      (sys.measurable_globalIterateMap η c k).comp measurable_fst
    have hν : Measurable (fun p : T ↦ p.2.1) := measurable_fst.comp measurable_snd
    have hb : Measurable (fun p : T ↦ p.2.2) := measurable_snd.comp measurable_snd
    refine hw.prodMk (Measurable.of_eval fun i ↦ ?_)
    refine Finset.measurable_sum (Finset.range sys.E) fun τ _ ↦ ?_
    have hb_pre : Measurable (fun p : T ↦ fun t : Fin τ ↦ p.2.2 t.1) :=
      Measurable.of_eval fun t ↦ (measurable_pi_apply t.1).comp hb
    have hloc : Measurable (fun p : T ↦
        sys.localTrajPrefix η τ (sys.globalIterateMap η c k p.1) p.2.1
          (fun t : Fin τ ↦ p.2.2 t.1) i) :=
      (measurable_pi_apply i).comp
        ((sys.measurable_localTrajPrefix η τ).comp (hw.prodMk (hν.prodMk hb_pre)))
    have hb_τi : Measurable (fun p : T ↦ p.2.2 τ i) :=
      (measurable_pi_apply i).comp ((measurable_pi_apply τ).comp hb)
    exact (sys.hgStoch_meas i).measurable.comp (hloc.prodMk hb_τi)
  · refine Prod.ext (congr_fun (sys.globalIterateOfScale_eq_map η c k) ω).symm
      (funext fun i ↦ ?_)
    dsimp only [Φ]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [NoisyFedAvgSystem.gHatOfScale_def, NoisyFedAvgSystem.localIterateOfScale_def,
      sys.globalIterateOfScale_eq_map, sys.localTraj_eq_prefix]

private lemma integral_inner_uplink_eq_zero (sys : NoisyFedAvgSystem Ω Ξ H μ) (k : ℕ)
    {z : Ω → H} (hz_meas : Measurable z) (hz_L2 : MemLp z 2 μ)
    (hz_indep : IndepFun (fun ω j ↦ sys.e k j ω) (fun ω ↦ (z ω, sys.S k ω)) μ) :
    ∫ ω, ⟪z ω, (sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω, sys.e k i ω⟫ ∂μ = 0 := by
  classical
  let Z : Fin sys.n → Ω → H := fun i ω ↦
    if i ∈ sys.S k ω then (sys.r : ℝ)⁻¹ • z ω else 0
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦ by
    have hmem : MeasurableSet (sys.S k ⁻¹' {s : Finset (Fin sys.n) | i ∈ s}) :=
      MeasurableSet.of_discrete.preimage (sys.hS_meas k)
    exact (hz_meas.const_smul (sys.r : ℝ)⁻¹).ite hmem measurable_const
  have hZ_L2 : ∀ i, MemLp (Z i) 2 μ := fun i ↦ by
    refine ((hz_L2.const_smul (sys.r : ℝ)⁻¹).norm).mono' (hZ_meas i).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Z]
    split_ifs
    · exact le_rfl
    · simp
  have hpt : (fun ω ↦ ⟪z ω, (sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω, sys.e k i ω⟫) =
      fun ω ↦ ∑ i : Fin sys.n, ⟪Z i ω, sys.e k i ω⟫ := by
    ext ω
    have hsplit : (sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω, sys.e k i ω =
        ∑ i : Fin sys.n, if i ∈ sys.S k ω then (sys.r : ℝ)⁻¹ • sys.e k i ω else 0 := by
      rw [Finset.smul_sum]
      simp [Finset.sum_ite_mem]
    rw [hsplit, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Z]
    split_ifs
    · rw [real_inner_smul_left, inner_smul_right]
    · simp
  have hint_i : ∀ i : Fin sys.n, Integrable (fun ω ↦ ⟪Z i ω, sys.e k i ω⟫) μ := fun i ↦
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (hZ_L2 i) (sys.he_L2 k i))
  rw [hpt, integral_finsetSum Finset.univ (f := fun i ω ↦ ⟪Z i ω, sys.e k i ω⟫)
    (fun i _ ↦ hint_i i)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hind_i : IndepFun (Z i) (sys.e k i) μ := by
    let ψ : H × Finset (Fin sys.n) → H := fun p ↦
      if i ∈ p.2 then (sys.r : ℝ)⁻¹ • p.1 else 0
    have hψ : Measurable ψ := by
      have hmem : MeasurableSet
          ((fun p : H × Finset (Fin sys.n) ↦ p.2) ⁻¹' {s : Finset (Fin sys.n) | i ∈ s}) :=
        MeasurableSet.of_discrete.preimage measurable_snd
      exact (measurable_fst.const_smul (sys.r : ℝ)⁻¹).ite hmem measurable_const
    exact (hz_indep.symm).comp hψ (measurable_pi_apply i)
  exact integral_inner_eq_zero_of_indepFun hind_i (hZ_meas i) (sys.he_meas k i)
    (hZ_L2 i) (sys.he_L2 k i) (sys.he_mean k i)

private lemma integral_uplink_subset_avg_norm_sq_le (sys : NoisyFedAvgSystem Ω Ξ H μ) (k : ℕ) :
    ∫ ω, ‖(sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω, sys.e k i ω‖ ^ 2 ∂μ ≤
      (sys.r : ℝ)⁻¹ * ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.U_sq k i) := by
  have hind_Se : IndepFun (sys.S k) (fun ω i ↦ sys.e k i ω) μ :=
    (sys.hS_indep k).comp measurable_id
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  rw [integral_uniformSubset_norm_sq_eq sys.hn sys.hr1 sys.hrn (sys.hS_meas k)
    (sys.hS_card k) (sys.hS_unif k) hind_Se (sys.he_L2 k),
    integral_avg_norm_sq_eq_of_pairwise_indepFun (sys.he_meas k) (sys.he_L2 k)
      (sys.he_mean k) (sys.he_pairwise k)]
  have hr_pos : (0 : ℝ) < sys.r := Nat.cast_pos.mpr sys.hr1
  have hn_pos : (0 : ℝ) < sys.n := Nat.cast_pos.mpr sys.hn_pos_nat
  have hn1_ne : (sys.n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ sys.n := by exact_mod_cast sys.hn
    linarith
  have hsum_le : ∑ i : Fin sys.n, ∫ ω, ‖sys.e k i ω‖ ^ 2 ∂μ ≤
      ∑ i : Fin sys.n, sys.U_sq k i :=
    Finset.sum_le_sum fun i _ ↦ sys.he_var k i
  have hcoeff :
      ((sys.n : ℝ) * ((sys.r : ℝ) - 1)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)) * (sys.n : ℝ)⁻¹ ^ 2 +
        ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)) * (sys.n : ℝ)⁻¹ =
      (sys.r : ℝ)⁻¹ * (sys.n : ℝ)⁻¹ := by
    field_simp [hr_pos.ne', hn_pos.ne', hn1_ne]
    ring
  calc ((sys.n : ℝ) * ((sys.r : ℝ) - 1)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)) *
          ((sys.n : ℝ)⁻¹ ^ 2 * ∑ i : Fin sys.n, ∫ ω, ‖sys.e k i ω‖ ^ 2 ∂μ) +
        ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)) *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, ∫ ω, ‖sys.e k i ω‖ ^ 2 ∂μ)
      = (((sys.n : ℝ) * ((sys.r : ℝ) - 1)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)) *
            (sys.n : ℝ)⁻¹ ^ 2 +
          ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)) * (sys.n : ℝ)⁻¹) *
        ∑ i : Fin sys.n, ∫ ω, ‖sys.e k i ω‖ ^ 2 ∂μ := by ring
    _ = ((sys.r : ℝ)⁻¹ * (sys.n : ℝ)⁻¹) * ∑ i : Fin sys.n, ∫ ω, ‖sys.e k i ω‖ ^ 2 ∂μ := by
        rw [hcoeff]
    _ ≤ ((sys.r : ℝ)⁻¹ * (sys.n : ℝ)⁻¹) * ∑ i : Fin sys.n, sys.U_sq k i :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (sys.r : ℝ)⁻¹ * ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.U_sq k i) := by ring

/-! ### Smoothness, polarization, and client-sampling second-moment substeps -/

private lemma oneStep_smoothness_pythagorean (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k : ℕ) :
    ∫ ω, sys.obj (sys.globalIterateOfScale η c (k + 1) ω) ∂μ ≤
      ∫ ω, sys.obj (sys.globalIterateOfScale η c k ω) ∂μ +
        (-η) * ∫ ω, ⟪sys.grad (sys.globalIterateOfScale η c k ω),
          (sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω,
            ∑ τ ∈ Finset.range sys.E, sys.gHatOfScale η c k τ i ω⟫ ∂μ +
        (sys.L / 2) * η ^ 2 * ∫ ω, ‖(sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω,
            ∑ τ ∈ Finset.range sys.E, sys.gHatOfScale η c k τ i ω‖ ^ 2 ∂μ +
        (sys.L / 2) * c ^ 2 *
          ∫ ω, ‖(sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω, sys.e k i ω‖ ^ 2 ∂μ := by
  let w : Ω → H := sys.globalIterateOfScale η c k
  let gSum : Fin sys.n → Ω → H := fun i ω ↦
    ∑ τ ∈ Finset.range sys.E, sys.gHatOfScale η c k τ i ω
  let gBarS : Ω → H := fun ω ↦ (sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω, gSum i ω
  let eBarS : Ω → H := fun ω ↦ (sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω, sys.e k i ω
  have hgw_meas : Measurable (fun ω ↦ sys.grad (w ω)) :=
    sys.obj_hasLipschitzGrad.continuous_grad.measurable.comp (sys.globalIterateOfScale_meas η c k)
  have hgw_L2 : MemLp (fun ω ↦ sys.grad (w ω)) 2 μ :=
    sys.grad_globalIterateOfScale_memLp_two η c k
  have hgSum_meas : ∀ i, Measurable (gSum i) := fun i ↦
    Finset.measurable_sum (Finset.range sys.E) fun τ _ ↦ by
      have h : sys.gHatOfScale η c k τ i = fun ω ↦
          sys.gStoch i (sys.localIterateOfScale η c k τ i ω) (sys.batch k τ i ω) :=
        funext (sys.gHatOfScale_def η c k τ i)
      rw [h]
      exact (sys.hgStoch_meas i).measurable.comp
        ((sys.localIterateOfScale_client_meas η c k τ i).prodMk (sys.hBatch_meas k τ i))
  have hgSum_L2 : ∀ i, MemLp (gSum i) 2 μ := fun i ↦
    memLp_two_range_sum sys.E (fun τ ω ↦ sys.gHatOfScale η c k τ i ω)
      (fun τ ↦ sys.gHatOfScale_memLp_two η c k τ i)
  have hgBarS_meas : Measurable gBarS := measurable_subset_avg sys k hgSum_meas
  have hgBarS_L2 : MemLp gBarS 2 μ := memLp_two_subset_avg sys k hgSum_meas hgSum_L2
  have heBarS_L2 : MemLp eBarS 2 μ :=
    memLp_two_subset_avg sys k (sys.he_meas k) (sys.he_L2 k)
  obtain ⟨Φ, hΦ_meas, hΦ_eq⟩ := exists_measurable_iterate_and_gSum sys η c k
  have hpt : ∀ ω, sys.obj (sys.globalIterateOfScale η c (k + 1) ω) ≤
      sys.obj (w ω) + (-η) * ⟪sys.grad (w ω), gBarS ω⟫ +
        (-c) * ⟪sys.grad (w ω), eBarS ω⟫ +
        (sys.L / 2) * ‖η • gBarS ω + c • eBarS ω‖ ^ 2 := by
    intro ω
    have hsm := sys.obj_hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq
      (w ω) (sys.globalIterateOfScale η c (k + 1) ω)
    have hdiff : sys.globalIterateOfScale η c (k + 1) ω - w ω = -(η • gBarS ω + c • eBarS ω) := by
      dsimp only [w, gBarS, eBarS, gSum]
      rw [sys.globalIterateOfScale_succ_eq η c k ω]
      abel
    rw [hdiff, norm_neg] at hsm
    have hin : ⟪sys.grad (w ω), -(η • gBarS ω + c • eBarS ω)⟫ =
        (-η) * ⟪sys.grad (w ω), gBarS ω⟫ + (-c) * ⟪sys.grad (w ω), eBarS ω⟫ := by
      generalize gBarS ω = gB, eBarS ω = eB
      rw [inner_neg_right, inner_add_right, inner_smul_right, inner_smul_right]
      ring
    linarith
  have hint_f : Integrable (fun ω ↦ sys.obj (w ω)) μ :=
    sys.obj_globalIterateOfScale_integrable η c k
  have hint_ag : Integrable (fun ω ↦ (-η) * ⟪sys.grad (w ω), gBarS ω⟫) μ :=
    (memLp_one_iff_integrable.mp
      ((innerSL ℝ).memLp_of_bilin 1 hgw_L2 hgBarS_L2)).const_mul (-η)
  have hint_ae : Integrable (fun ω ↦ (-c) * ⟪sys.grad (w ω), eBarS ω⟫) μ :=
    (memLp_one_iff_integrable.mp
      ((innerSL ℝ).memLp_of_bilin 1 hgw_L2 heBarS_L2)).const_mul (-c)
  have hcomb_L2 : MemLp (fun ω ↦ η • gBarS ω + c • eBarS ω) 2 μ :=
    (hgBarS_L2.const_smul η).add (heBarS_L2.const_smul c)
  have hint_b : Integrable (fun ω ↦ (sys.L / 2) * ‖η • gBarS ω + c • eBarS ω‖ ^ 2) μ :=
    (hcomb_L2.integrable_norm_pow (by norm_num)).const_mul (sys.L / 2)
  have hint12 : Integrable
      (fun ω ↦ sys.obj (w ω) + (-η) * ⟪sys.grad (w ω), gBarS ω⟫) μ :=
    hint_f.add hint_ag
  have hint123 : Integrable
      (fun ω ↦ sys.obj (w ω) + (-η) * ⟪sys.grad (w ω), gBarS ω⟫ +
        (-c) * ⟪sys.grad (w ω), eBarS ω⟫) μ :=
    hint12.add hint_ae
  have hint1234 : Integrable
      (fun ω ↦ sys.obj (w ω) + (-η) * ⟪sys.grad (w ω), gBarS ω⟫ +
        (-c) * ⟪sys.grad (w ω), eBarS ω⟫ +
        (sys.L / 2) * ‖η • gBarS ω + c • eBarS ω‖ ^ 2) μ :=
    hint123.add hint_b
  have hint_mono := integral_mono (sys.obj_globalIterateOfScale_integrable η c (k + 1))
    hint1234 hpt
  rw [integral_add hint123 hint_b, integral_add hint12 hint_ae, integral_add hint_f hint_ag,
    integral_const_mul, integral_const_mul, integral_const_mul] at hint_mono
  have hae_zero : ∫ ω, ⟪sys.grad (w ω), eBarS ω⟫ ∂μ = 0 := by
    have hind_gw : IndepFun (fun ω j ↦ sys.e k j ω) (fun ω ↦ (sys.grad (w ω), sys.S k ω)) μ := by
      let R := (Fin k → RoundData sys.n Ξ H) × Finset (Fin sys.n) ×
        (Fin sys.n → H) × (ℕ → Fin sys.n → Ξ)
      have hmap : Measurable (fun q : R ↦
          (sys.grad (Φ (q.1, q.2.2.1, q.2.2.2)).1, q.2.1)) :=
        (sys.obj_hasLipschitzGrad.continuous_grad.measurable.comp
          (measurable_fst.comp (hΦ_meas.comp
            (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))).prodMk
          (measurable_fst.comp measurable_snd)
      have heq : (fun ω ↦ (sys.grad (w ω), sys.S k ω)) = fun ω ↦
          (sys.grad (Φ (sys.hist k ω, (fun i ↦ sys.ν k i ω),
            (fun τ i ↦ sys.batch k τ i ω))).1, sys.S k ω) := by
        ext ω <;> simp [hΦ_eq ω, w]
      rw [heq]
      exact (sys.he_indep k).comp measurable_id hmap
    exact integral_inner_uplink_eq_zero sys k hgw_meas hgw_L2 hind_gw
  have hpyth_b : ∫ ω, ‖η • gBarS ω + c • eBarS ω‖ ^ 2 ∂μ =
      η ^ 2 * ∫ ω, ‖gBarS ω‖ ^ 2 ∂μ + c ^ 2 * ∫ ω, ‖eBarS ω‖ ^ 2 ∂μ := by
    have horth_ge : ∫ ω, ⟪gBarS ω, eBarS ω⟫ ∂μ = 0 := by
      have hind_gb : IndepFun (fun ω j ↦ sys.e k j ω) (fun ω ↦ (gBarS ω, sys.S k ω)) μ := by
        classical
        let R := (Fin k → RoundData sys.n Ξ H) × Finset (Fin sys.n) ×
          (Fin sys.n → H) × (ℕ → Fin sys.n → Ξ)
        have hΦ_r : Measurable (fun q : R ↦ Φ (q.1, q.2.2.1, q.2.2.2)) :=
          hΦ_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
        have hgb_m : Measurable (fun q : R ↦
            (sys.r : ℝ)⁻¹ • ∑ i : Fin sys.n,
              if i ∈ q.2.1 then (Φ (q.1, q.2.2.1, q.2.2.2)).2 i else 0) := by
          refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_smul (sys.r : ℝ)⁻¹
          have hmem : MeasurableSet
              ((fun q : R ↦ q.2.1) ⁻¹' {s : Finset (Fin sys.n) | i ∈ s}) :=
            MeasurableSet.of_discrete.preimage (measurable_fst.comp measurable_snd)
          exact ((measurable_pi_apply i).comp (measurable_snd.comp hΦ_r)).ite hmem measurable_const
        have heq : (fun ω ↦ (gBarS ω, sys.S k ω)) = fun ω ↦
            ((sys.r : ℝ)⁻¹ • ∑ i : Fin sys.n,
              if i ∈ sys.S k ω then (Φ (sys.hist k ω, (fun j ↦ sys.ν k j ω),
                (fun τ j ↦ sys.batch k τ j ω))).2 i else 0, sys.S k ω) := by
          ext ω
          · dsimp only [gBarS]
            congr 1
            simp [Finset.sum_ite_mem, hΦ_eq ω, gSum]
          · rfl
        rw [heq]
        exact (sys.he_indep k).comp measurable_id
          (hgb_m.prodMk (measurable_fst.comp measurable_snd))
      exact integral_inner_uplink_eq_zero sys k hgBarS_meas hgBarS_L2 hind_gb
    have hg_sq : Integrable (fun ω ↦ η ^ 2 * ‖gBarS ω‖ ^ 2) μ :=
      (hgBarS_L2.integrable_norm_pow (by norm_num)).const_mul (η ^ 2)
    have he_sq : Integrable (fun ω ↦ c ^ 2 * ‖eBarS ω‖ ^ 2) μ :=
      (heBarS_L2.integrable_norm_pow (by norm_num)).const_mul (c ^ 2)
    have hge_int : Integrable (fun ω ↦ (2 * η * c) * ⟪gBarS ω, eBarS ω⟫) μ :=
      (memLp_one_iff_integrable.mp
        ((innerSL ℝ).memLp_of_bilin 1 hgBarS_L2 heBarS_L2)).const_mul (2 * η * c)
    have hg_ge : Integrable
        (fun ω ↦ η ^ 2 * ‖gBarS ω‖ ^ 2 + (2 * η * c) * ⟪gBarS ω, eBarS ω⟫) μ :=
      hg_sq.add hge_int
    have hpt_py : (fun ω ↦ ‖η • gBarS ω + c • eBarS ω‖ ^ 2) = fun ω ↦
        (η ^ 2 * ‖gBarS ω‖ ^ 2 + (2 * η * c) * ⟪gBarS ω, eBarS ω⟫) +
          c ^ 2 * ‖eBarS ω‖ ^ 2 := by
      ext ω
      generalize gBarS ω = gB, eBarS ω = eB
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, inner_smul_right]
      ring
    rw [hpt_py, integral_add hg_ge he_sq, integral_add hg_sq hge_int,
      integral_const_mul, integral_const_mul, integral_const_mul, horth_ge]
    ring
  rw [hae_zero, mul_zero, add_zero, hpyth_b] at hint_mono
  dsimp only [w, gBarS, eBarS, gSum] at hint_mono
  linarith

private lemma oneStep_inner_polarization (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k : ℕ) :
    (-η) * ∫ ω, ⟪sys.grad (sys.globalIterateOfScale η c k ω),
        (sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω,
          ∑ τ ∈ Finset.range sys.E, sys.gHatOfScale η c k τ i ω⟫ ∂μ =
      (η / 2) * ∑ τ ∈ Finset.range sys.E,
          ∫ ω, ‖sys.grad (sys.globalIterateOfScale η c k ω) -
            sys.uTrueOfScale η c k τ ω‖ ^ 2 ∂μ -
        (η * (sys.E : ℝ) / 2) * ∫ ω, ‖sys.grad (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ -
        (η / 2) * ∑ τ ∈ Finset.range sys.E, ∫ ω, ‖sys.uTrueOfScale η c k τ ω‖ ^ 2 ∂μ := by
  let w : Ω → H := sys.globalIterateOfScale η c k
  let gSum : Fin sys.n → Ω → H := fun i ω ↦
    ∑ τ ∈ Finset.range sys.E, sys.gHatOfScale η c k τ i ω
  have hgw_meas : Measurable (fun ω ↦ sys.grad (w ω)) :=
    sys.obj_hasLipschitzGrad.continuous_grad.measurable.comp (sys.globalIterateOfScale_meas η c k)
  have hgw_L2 : MemLp (fun ω ↦ sys.grad (w ω)) 2 μ :=
    sys.grad_globalIterateOfScale_memLp_two η c k
  have hgSum_L2 : ∀ i, MemLp (gSum i) 2 μ := fun i ↦
    memLp_two_range_sum sys.E (fun τ ω ↦ sys.gHatOfScale η c k τ i ω)
      (fun τ ↦ sys.gHatOfScale_memLp_two η c k τ i)
  obtain ⟨Φ, hΦ_meas, hΦ_eq⟩ := exists_measurable_iterate_and_gSum sys η c k
  have hind_Sg : IndepFun (sys.S k) (fun ω ↦ (sys.grad (w ω), fun i ↦ gSum i ω)) μ := by
    let R := (Fin k → RoundData sys.n Ξ H) × (Fin sys.n → H) ×
      (ℕ → Fin sys.n → Ξ) × (Fin sys.n → H)
    have hΦ_r : Measurable (fun q : R ↦ Φ (q.1, q.2.1, q.2.2.1)) :=
      hΦ_meas.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))
    have hmap : Measurable (fun q : R ↦
        (sys.grad (Φ (q.1, q.2.1, q.2.2.1)).1, (Φ (q.1, q.2.1, q.2.2.1)).2)) :=
      (sys.obj_hasLipschitzGrad.continuous_grad.measurable.comp
        (measurable_fst.comp hΦ_r)).prodMk (measurable_snd.comp hΦ_r)
    have heq : (fun ω ↦ (sys.grad (w ω), fun i ↦ gSum i ω)) = fun ω ↦
        (sys.grad (Φ (sys.hist k ω, (fun i ↦ sys.ν k i ω),
          (fun τ i ↦ sys.batch k τ i ω))).1,
        (Φ (sys.hist k ω, (fun i ↦ sys.ν k i ω),
          (fun τ i ↦ sys.batch k τ i ω))).2) := by
      ext ω <;> simp [hΦ_eq ω, w, gSum]
    rw [heq]
    exact (sys.hS_indep k).comp measurable_id hmap
  have hinner_B : ∀ B ∈ (Finset.univ : Finset (Fin sys.n)).powersetCard sys.r,
      Integrable (fun ω ↦ ⟪sys.grad (w ω), (sys.r : ℝ)⁻¹ • ∑ i ∈ B, gSum i ω⟫) μ := by
    intro B _
    have hB_L2 : MemLp (fun ω ↦ (sys.r : ℝ)⁻¹ • ∑ i ∈ B, gSum i ω) 2 μ := by
      have hs : ∀ s : Finset (Fin sys.n), MemLp (fun ω ↦ ∑ i ∈ s, gSum i ω) 2 μ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hgSum_L2 a).add ih
      exact (hs B).const_smul (sys.r : ℝ)⁻¹
    exact memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgw_L2 hB_L2)
  have hS_avg := integral_uniformSubset_inner_eq sys.hr1 sys.hrn (sys.hS_meas k)
    (sys.hS_card k) (sys.hS_unif k) hind_Sg hinner_B
  have hrew_uHat : (fun ω ↦ ⟪sys.grad (w ω), (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n, gSum i ω⟫) =
      fun ω ↦ ∑ τ ∈ Finset.range sys.E, ⟪sys.grad (w ω), sys.uHatOfScale η c k τ ω⟫ := by
    ext ω
    dsimp only [gSum]
    rw [Finset.sum_comm, Finset.smul_sum]
    simp_rw [← NoisyFedAvgSystem.uHatOfScale_def]
    exact inner_sum _ _ _
  have huHat_L2 : ∀ τ, MemLp (sys.uHatOfScale η c k τ) 2 μ := fun τ ↦
    (memLp_two_univ_sum (fun i ω ↦ sys.gHatOfScale η c k τ i ω)
      fun i ↦ sys.gHatOfScale_memLp_two η c k τ i).const_smul (sys.n : ℝ)⁻¹
  have huTrue_L2 : ∀ τ, MemLp (sys.uTrueOfScale η c k τ) 2 μ := fun τ ↦
    (memLp_two_univ_sum (fun i ω ↦ sys.gradF i (sys.localIterateOfScale η c k τ i ω))
      fun i ↦ sys.gradF_localIterateOfScale_memLp_two η c k τ i).const_smul (sys.n : ℝ)⁻¹
  have hint_uHat : ∀ τ, Integrable (fun ω ↦ ⟪sys.grad (w ω), sys.uHatOfScale η c k τ ω⟫) μ :=
    fun τ ↦ memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgw_L2 (huHat_L2 τ))
  have hstep_uTrue : ∀ τ,
      ∫ ω, ⟪sys.grad (w ω), sys.uHatOfScale η c k τ ω⟫ ∂μ =
        ∫ ω, ⟪sys.grad (w ω), sys.uTrueOfScale η c k τ ω⟫ ∂μ := fun τ ↦ by
    have hind_τ : IndepFun (fun ω j ↦ sys.batch k τ j ω)
        (fun ω ↦ (sys.grad (w ω), fun i ↦ sys.localIterateOfScale η c k τ i ω)) μ :=
      (sys.indepFun_batch_step_localIterate η c k τ).comp measurable_id
        ((sys.obj_hasLipschitzGrad.continuous_grad.measurable.comp measurable_fst).prodMk
          measurable_snd)
    exact integral_inner_uHat_eq_uTrue sys η c k τ hgw_meas hgw_L2 hind_τ
  have hpol_τ : ∀ τ,
      -∫ ω, ⟪sys.grad (w ω), sys.uTrueOfScale η c k τ ω⟫ ∂μ =
        (1 / 2 : ℝ) * (∫ ω, ‖sys.grad (w ω) - sys.uTrueOfScale η c k τ ω‖ ^ 2 ∂μ -
          ∫ ω, ‖sys.grad (w ω)‖ ^ 2 ∂μ -
          ∫ ω, ‖sys.uTrueOfScale η c k τ ω‖ ^ 2 ∂μ) := fun τ ↦ by
    have hdiff_int : Integrable (fun ω ↦ ‖sys.grad (w ω) - sys.uTrueOfScale η c k τ ω‖ ^ 2) μ :=
      (hgw_L2.sub (huTrue_L2 τ)).integrable_norm_pow (by norm_num)
    have hgw_int : Integrable (fun ω ↦ ‖sys.grad (w ω)‖ ^ 2) μ :=
      hgw_L2.integrable_norm_pow (by norm_num)
    have hu_int : Integrable (fun ω ↦ ‖sys.uTrueOfScale η c k τ ω‖ ^ 2) μ :=
      (huTrue_L2 τ).integrable_norm_pow (by norm_num)
    have hdiff_gw : Integrable
        (fun ω ↦ ‖sys.grad (w ω) - sys.uTrueOfScale η c k τ ω‖ ^ 2 - ‖sys.grad (w ω)‖ ^ 2) μ :=
      hdiff_int.sub hgw_int
    rw [← integral_neg]
    simp_rw [neg_inner_eq_half_norm_sub_sq]
    rw [integral_const_mul, integral_sub hdiff_gw hu_int, integral_sub hdiff_int hgw_int]
  change (-η) * ∫ ω, ⟪sys.grad (w ω), (sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω, gSum i ω⟫ ∂μ = _
  rw [hS_avg, hrew_uHat, integral_finsetSum (Finset.range sys.E)
    (f := fun τ ω ↦ ⟪sys.grad (w ω), sys.uHatOfScale η c k τ ω⟫) (fun τ _ ↦ hint_uHat τ)]
  simp_rw [hstep_uTrue]
  have hneg_sum : (-η) * ∑ τ ∈ Finset.range sys.E,
        ∫ ω, ⟪sys.grad (w ω), sys.uTrueOfScale η c k τ ω⟫ ∂μ =
      η * ∑ τ ∈ Finset.range sys.E,
        (-∫ ω, ⟪sys.grad (w ω), sys.uTrueOfScale η c k τ ω⟫ ∂μ) := by
    rw [Finset.sum_neg_distrib]
    ring
  rw [hneg_sum]
  simp_rw [hpol_τ, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  dsimp only [w]
  ring

private lemma oneStep_subset_gSum_norm_sq_le (sys : NoisyFedAvgSystem Ω Ξ H μ)
    (η c : ℝ) (k : ℕ) :
    (sys.L / 2) * η ^ 2 * ∫ ω, ‖(sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω,
        ∑ τ ∈ Finset.range sys.E, sys.gHatOfScale η c k τ i ω‖ ^ 2 ∂μ ≤
      (η / 2) * (2 * η * sys.L * (sys.E : ℝ) *
          (((sys.n : ℝ) * ((sys.r : ℝ) - 1)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)))) *
          ∑ τ ∈ Finset.range sys.E, ∫ ω, ‖sys.uTrueOfScale η c k τ ω‖ ^ 2 ∂μ +
        η ^ 2 * sys.L * (sys.E : ℝ) *
          (((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, ∑ τ ∈ Finset.range sys.E,
            ∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k τ i ω)‖ ^ 2 ∂μ) +
        η ^ 2 * sys.L * (sys.E : ℝ) * (sys.r : ℝ)⁻¹ * sys.σ ^ 2 := by
  have hL_pos : 0 < sys.L := sys.hL
  have hn_pos : (0 : ℝ) < sys.n := Nat.cast_pos.mpr sys.hn_pos_nat
  have hr_pos : (0 : ℝ) < sys.r := Nat.cast_pos.mpr sys.hr1
  have hn1_pos : (0 : ℝ) < (sys.n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ sys.n := by exact_mod_cast sys.hn
    linarith
  let gSum : Fin sys.n → Ω → H := fun i ω ↦
    ∑ τ ∈ Finset.range sys.E, sys.gHatOfScale η c k τ i ω
  have hgSum_L2 : ∀ i, MemLp (gSum i) 2 μ := fun i ↦
    memLp_two_range_sum sys.E (fun τ ω ↦ sys.gHatOfScale η c k τ i ω)
      (fun τ ↦ sys.gHatOfScale_memLp_two η c k τ i)
  obtain ⟨Φ, hΦ_meas, hΦ_eq⟩ := exists_measurable_iterate_and_gSum sys η c k
  let q_nr : ℝ := ((sys.n : ℝ) * ((sys.r : ℝ) - 1)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))
  let p_nr : ℝ := ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))
  have hq_nn : 0 ≤ q_nr := by
    dsimp only [q_nr]
    have hr1 : (1 : ℝ) ≤ sys.r := by exact_mod_cast sys.hr1
    exact div_nonneg (mul_nonneg hn_pos.le (by linarith)) (mul_pos hr_pos hn1_pos).le
  have hp_nn : 0 ≤ p_nr := by
    dsimp only [p_nr]
    have hrn : (sys.r : ℝ) ≤ sys.n := by exact_mod_cast sys.hrn
    exact div_nonneg (by linarith) (mul_pos hr_pos hn1_pos).le
  have hind_Sg2 : IndepFun (sys.S k) (fun ω i ↦ gSum i ω) μ := by
    let R := (Fin k → RoundData sys.n Ξ H) × (Fin sys.n → H) ×
      (ℕ → Fin sys.n → Ξ) × (Fin sys.n → H)
    have hΦ_r : Measurable (fun q : R ↦ (Φ (q.1, q.2.1, q.2.2.1)).2) :=
      measurable_snd.comp (hΦ_meas.comp (measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_snd)))))
    have heq : (fun ω i ↦ gSum i ω) = fun ω ↦
        (Φ (sys.hist k ω, (fun j ↦ sys.ν k j ω), (fun τ j ↦ sys.batch k τ j ω))).2 := by
      ext ω i
      simpa [gSum] using (congr_fun (congr_arg Prod.snd (hΦ_eq ω)) i).symm
    rw [heq]
    exact (sys.hS_indep k).comp measurable_id hΦ_r
  have hsub_eq := integral_uniformSubset_norm_sq_eq sys.hn sys.hr1 sys.hrn (sys.hS_meas k)
    (sys.hS_card k) (sys.hS_unif k) hind_Sg2 hgSum_L2
  have huHat_avg : ∀ ω, (sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n, gSum i ω =
      ∑ τ ∈ Finset.range sys.E, sys.uHatOfScale η c k τ ω := by
    intro ω
    dsimp only [gSum]
    rw [Finset.sum_comm, Finset.smul_sum]
    simp_rw [← NoisyFedAvgSystem.uHatOfScale_def]
  have huHat_bd : ∫ ω, ‖(sys.n : ℝ)⁻¹ • ∑ i : Fin sys.n, gSum i ω‖ ^ 2 ∂μ ≤
      2 * (sys.E : ℝ) * ∑ τ ∈ Finset.range sys.E, ∫ ω, ‖sys.uTrueOfScale η c k τ ω‖ ^ 2 ∂μ +
        2 * (sys.E : ℝ) * (sys.σ ^ 2 / (sys.n : ℝ)) := by
    simp_rw [huHat_avg]
    exact integral_uHat_sum_norm_sq_le sys η c k sys.E
  have hgHat_bd : (sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, ∫ ω, ‖gSum i ω‖ ^ 2 ∂μ ≤
      2 * (sys.E : ℝ) * ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, ∑ τ ∈ Finset.range sys.E,
          ∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k τ i ω)‖ ^ 2 ∂μ) +
        2 * (sys.E : ℝ) * sys.σ ^ 2 := by
    have hi := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      integral_gHat_sum_norm_sq_le sys η c k sys.E i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hi
    have hmul := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hn_pos.le)
    have hrhs : (sys.n : ℝ)⁻¹ *
          (2 * (sys.E : ℝ) * ∑ i : Fin sys.n, ∑ τ ∈ Finset.range sys.E,
              ∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k τ i ω)‖ ^ 2 ∂μ +
            (sys.n : ℝ) * (2 * (sys.E : ℝ) * sys.σ ^ 2)) =
        2 * (sys.E : ℝ) * ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, ∑ τ ∈ Finset.range sys.E,
            ∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k τ i ω)‖ ^ 2 ∂μ) +
          2 * (sys.E : ℝ) * sys.σ ^ 2 := by
      field_simp [hn_pos.ne']
    linarith
  have hcomb : ∫ ω, ‖(sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω, gSum i ω‖ ^ 2 ∂μ ≤
      q_nr * (2 * (sys.E : ℝ) *
          ∑ τ ∈ Finset.range sys.E, ∫ ω, ‖sys.uTrueOfScale η c k τ ω‖ ^ 2 ∂μ +
        2 * (sys.E : ℝ) * (sys.σ ^ 2 / (sys.n : ℝ))) +
        p_nr * (2 * (sys.E : ℝ) * ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, ∑ τ ∈ Finset.range sys.E,
            ∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k τ i ω)‖ ^ 2 ∂μ) +
          2 * (sys.E : ℝ) * sys.σ ^ 2) := by
    rw [hsub_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left huHat_bd hq_nn)
      (mul_le_mul_of_nonneg_left hgHat_bd hp_nn)
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ (sys.L / 2) * η ^ 2)
  have hsig_id : (sys.L / 2) * η ^ 2 *
        (q_nr * (2 * (sys.E : ℝ) * (sys.σ ^ 2 / (sys.n : ℝ))) +
          p_nr * (2 * (sys.E : ℝ) * sys.σ ^ 2)) =
      η ^ 2 * sys.L * (sys.E : ℝ) * (sys.r : ℝ)⁻¹ * sys.σ ^ 2 := by
    dsimp only [q_nr, p_nr]
    field_simp [hn_pos.ne', hr_pos.ne', hn1_pos.ne']
    ring
  dsimp only [gSum, q_nr, p_nr] at hmul hsig_id ⊢
  linarith

/-! ### Per-round expected objective descent bounds -/

/-- Unified per-round progress bound for `Noisy-FedAvg` with general uplink noise scale `c : ℝ`:
for all `0 ≤ η` and `η * L * E ≤ 1 / 2`, the expected global objective decreases with full
`- (η * E / 2)` gradient-norm rate and uplink noise coefficient `c ^ 2 * L / (2 * r)`. -/
theorem noisyFedAvg_oneStep_bound_of_scale (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {η c : ℝ} (hη_nn : 0 ≤ η) (hηLE : η * sys.L * (sys.E : ℝ) ≤ 1 / 2) (k : ℕ) :
    ∫ ω, sys.obj (sys.globalIterateOfScale η c (k + 1) ω) ∂μ ≤
      ∫ ω, sys.obj (sys.globalIterateOfScale η c k ω) ∂μ -
        (η * (sys.E : ℝ) / 2) * ∫ ω, ‖sys.grad (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ +
        4 * η ^ 2 * sys.L * (sys.E : ℝ) ^ 2 *
          (((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)) +
            (2 / 3 : ℝ) * η * sys.L * (sys.E : ℝ)) *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n,
            ∫ ω, ‖sys.gradF i (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ) +
        η ^ 2 * sys.L * (sys.E : ℝ) *
          ((η * sys.L * (sys.E : ℝ) / (sys.n : ℝ)) *
              (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
            (sys.r : ℝ)⁻¹ +
            ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2 +
        (c ^ 2 * sys.L / (2 * (sys.r : ℝ))) *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.U_sq k i) +
        (η * sys.L ^ 2 / 2) *
          (1 + 2 * η * sys.L + 4 * (sys.E : ℝ) * (1 + 3 * η ^ 2 * sys.L ^ 2 +
            2 * η * sys.L * (sys.E : ℝ) * (2 + 3 * η ^ 2 * sys.L ^ 2) *
              ((2 / 3 : ℝ) * η * sys.L * (sys.E : ℝ) +
                ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))))) *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.N_sq k i) := by
  have hL_pos : 0 < sys.L := sys.hL
  have hn_pos : (0 : ℝ) < sys.n := Nat.cast_pos.mpr sys.hn_pos_nat
  have hr_pos : (0 : ℝ) < sys.r := Nat.cast_pos.mpr sys.hr1
  have hn_ge2 : (2 : ℝ) ≤ sys.n := by exact_mod_cast sys.hn
  have hr_ge1 : (1 : ℝ) ≤ sys.r := by exact_mod_cast sys.hr1
  have hr_len : (sys.r : ℝ) ≤ sys.n := by exact_mod_cast sys.hrn
  have hE_ge1 : (1 : ℝ) ≤ sys.E := by exact_mod_cast sys.hE
  have hn1_pos : (0 : ℝ) < (sys.n : ℝ) - 1 := by linarith
  let p_nr : ℝ := ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))
  let q_nr : ℝ := ((sys.n : ℝ) * ((sys.r : ℝ) - 1)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))
  have hp_nn : 0 ≤ p_nr := div_nonneg (by linarith) (mul_pos hr_pos hn1_pos).le
  have hq_le1 : q_nr ≤ 1 := by
    dsimp only [q_nr]
    rw [div_le_one (mul_pos hr_pos hn1_pos)]
    nlinarith
  have hobj := oneStep_smoothness_pythagorean sys η c k
  rw [oneStep_inner_polarization sys η c k] at hobj
  have hB2 := oneStep_subset_gSum_norm_sq_le sys η c k
  have hB1 : (sys.L / 2) * c ^ 2 *
        ∫ ω, ‖(sys.r : ℝ)⁻¹ • ∑ i ∈ sys.S k ω, sys.e k i ω‖ ^ 2 ∂μ ≤
      (c ^ 2 * sys.L / (2 * (sys.r : ℝ))) * ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.U_sq k i) := by
    have h := mul_le_mul_of_nonneg_left (integral_uplink_subset_avg_norm_sq_le sys k)
      (by positivity : 0 ≤ (sys.L / 2) * c ^ 2)
    have hrw : (sys.L / 2) * c ^ 2 *
          ((sys.r : ℝ)⁻¹ * ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.U_sq k i)) =
        (c ^ 2 * sys.L / (2 * (sys.r : ℝ))) *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.U_sq k i) := by
      field_simp [hr_pos.ne']
    linarith
  have hM := mul_le_mul_of_nonneg_left (noisyFedAvg_clientDrift_bound sys hη_nn hηLE c k)
    (by positivity : 0 ≤ η / 2)
  have hN_traj : η ^ 2 * sys.L * (sys.E : ℝ) * p_nr *
        ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, ∑ τ ∈ Finset.range sys.E,
          ∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k τ i ω)‖ ^ 2 ∂μ) ≤
      4 * η ^ 2 * sys.L * (sys.E : ℝ) ^ 2 * p_nr *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n,
            ∫ ω, ‖sys.gradF i (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ) +
        (η * sys.L ^ 2 / 2) * (16 * η * sys.L * (sys.E : ℝ) ^ 2 * p_nr) *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.N_sq k i) +
        η ^ 2 * sys.L * (sys.E : ℝ) * p_nr * sys.σ ^ 2 := by
    have hsum_c1 : ∑ i : Fin sys.n, ∑ τ ∈ Finset.range sys.E,
          ∫ ω, ‖sys.gradF i (sys.localIterateOfScale η c k τ i ω)‖ ^ 2 ∂μ ≤
        ∑ i : Fin sys.n,
          (4 * (sys.E : ℝ) * ∫ ω, ‖sys.gradF i (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ +
            8 * sys.L ^ 2 * (sys.E : ℝ) * sys.N_sq k i + sys.σ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ noisyFedAvg_localGrad_sum_bound sys hη_nn hηLE c k i le_rfl
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum_c1
    have hmul_N := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum_c1 (inv_nonneg.mpr hn_pos.le))
      (by positivity : 0 ≤ η ^ 2 * sys.L * (sys.E : ℝ) * p_nr)
    have hrw_N : η ^ 2 * sys.L * (sys.E : ℝ) * p_nr *
          ((sys.n : ℝ)⁻¹ *
            (4 * (sys.E : ℝ) * ∑ i : Fin sys.n,
                ∫ ω, ‖sys.gradF i (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ +
              8 * sys.L ^ 2 * (sys.E : ℝ) * ∑ i : Fin sys.n, sys.N_sq k i +
              (sys.n : ℝ) * sys.σ ^ 2)) =
        4 * η ^ 2 * sys.L * (sys.E : ℝ) ^ 2 * p_nr *
            ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n,
              ∫ ω, ‖sys.gradF i (sys.globalIterateOfScale η c k ω)‖ ^ 2 ∂μ) +
          (η * sys.L ^ 2 / 2) * (16 * η * sys.L * (sys.E : ℝ) ^ 2 * p_nr) *
            ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.N_sq k i) +
          η ^ 2 * sys.L * (sys.E : ℝ) * p_nr * sys.σ ^ 2 := by
      field_simp [hn_pos.ne']
      ring
    linarith
  have hdrop_U : 0 ≤ (η / 2) * (1 - 2 * η * sys.L * (sys.E : ℝ) * q_nr) *
      ∑ τ ∈ Finset.range sys.E, ∫ ω, ‖sys.uTrueOfScale η c k τ ω‖ ^ 2 ∂μ := by
    refine mul_nonneg (mul_nonneg (by positivity : 0 ≤ η / 2) ?_)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    have hx_nn : 0 ≤ η * sys.L * (sys.E : ℝ) := by positivity
    nlinarith
  have hsig_slack :
      (η / 2) * ((75 / 32 : ℝ) * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) * ((sys.E : ℝ) - 1) * sys.σ ^ 2) ≤
        η ^ 2 * sys.L * (sys.E : ℝ) *
          ((η * sys.L * (sys.E : ℝ) / (sys.n : ℝ)) *
            (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ))) * sys.σ ^ 2 := by
    have h1 : (75 / 64 : ℝ) * ((sys.E : ℝ) - 1) ≤
        ((sys.E : ℝ) / (sys.n : ℝ)) * (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) := by
      have heq : ((sys.E : ℝ) / (sys.n : ℝ)) *
            (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) =
          (sys.E : ℝ) / (sys.n : ℝ) + (2 / 3 : ℝ) * (sys.E : ℝ) ^ 2 + (sys.E : ℝ) := by
        field_simp [hn_pos.ne']
      rw [heq]
      have hdiv_nn : 0 ≤ (sys.E : ℝ) / (sys.n : ℝ) := by positivity
      nlinarith
    calc (η / 2) *
          ((75 / 32 : ℝ) * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) * ((sys.E : ℝ) - 1) * sys.σ ^ 2)
        = η ^ 3 * sys.L ^ 2 * (sys.E : ℝ) * sys.σ ^ 2 *
            ((75 / 64 : ℝ) * ((sys.E : ℝ) - 1)) := by ring
      _ ≤ η ^ 3 * sys.L ^ 2 * (sys.E : ℝ) * sys.σ ^ 2 *
            (((sys.E : ℝ) / (sys.n : ℝ)) *
              (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = η ^ 2 * sys.L * (sys.E : ℝ) *
            ((η * sys.L * (sys.E : ℝ) / (sys.n : ℝ)) *
              (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ))) * sys.σ ^ 2 := by ring
  have hN_slack :
      (η * sys.L ^ 2 / 2) * (4 * (sys.E : ℝ) + 16 * η * sys.L * (sys.E : ℝ) ^ 2 * p_nr) *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.N_sq k i) ≤
        (η * sys.L ^ 2 / 2) *
          (1 + 2 * η * sys.L + 4 * (sys.E : ℝ) * (1 + 3 * η ^ 2 * sys.L ^ 2 +
            2 * η * sys.L * (sys.E : ℝ) * (2 + 3 * η ^ 2 * sys.L ^ 2) *
              ((2 / 3 : ℝ) * η * sys.L * (sys.E : ℝ) + p_nr))) *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.N_sq k i) := by
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ η * sys.L ^ 2 / 2))
      (mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ ↦ sys.hN_sq k i))
    have hextra : 0 ≤ 1 + 2 * η * sys.L + 12 * (sys.E : ℝ) * η ^ 2 * sys.L ^ 2 +
        (32 / 3 : ℝ) * η ^ 2 * sys.L ^ 2 * (sys.E : ℝ) ^ 3 +
        24 * η ^ 3 * sys.L ^ 3 * (sys.E : ℝ) ^ 2 *
          ((2 / 3 : ℝ) * η * sys.L * (sys.E : ℝ) + p_nr) := by positivity
    linarith
  dsimp only [p_nr, q_nr] at hB2 hN_traj hdrop_U hN_slack ⊢
  linarith

/-- Per-round progress bound for step-size-scaled uplink noise (`sys.globalIterateOfScale η η`,
`c = η`) matching the exact statement in `arXiv:2307.07406v1` for all `0 ≤ η` and
`η * L * E ≤ 1 / 2`. -/
theorem noisyFedAvg_oneStep_bound (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {η : ℝ} (hη_nn : 0 ≤ η) (hηLE : η * sys.L * (sys.E : ℝ) ≤ 1 / 2) (k : ℕ) :
    ∫ ω, sys.obj (sys.globalIterateOfScale η η (k + 1) ω) ∂μ ≤
      ∫ ω, sys.obj (sys.globalIterateOfScale η η k ω) ∂μ -
        (η * ((sys.E : ℝ) - 1) / 2) *
          ∫ ω, ‖sys.grad (sys.globalIterateOfScale η η k ω)‖ ^ 2 ∂μ +
        4 * η ^ 2 * sys.L * (sys.E : ℝ) ^ 2 *
          (((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)) +
            (2 / 3 : ℝ) * η * sys.L * (sys.E : ℝ)) *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n,
            ∫ ω, ‖sys.gradF i (sys.globalIterateOfScale η η k ω)‖ ^ 2 ∂μ) +
        η ^ 2 * sys.L * (sys.E : ℝ) *
          ((η * sys.L * (sys.E : ℝ) / (sys.n : ℝ)) *
              (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
            (sys.r : ℝ)⁻¹ +
            ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2 +
        (η ^ 2 * sys.L / (2 * (sys.r : ℝ))) *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.U_sq k i) +
        (η * sys.L ^ 2 / 2) *
          (1 + 2 * η * sys.L + 4 * (sys.E : ℝ) * (1 + 3 * η ^ 2 * sys.L ^ 2 +
            2 * η * sys.L * (sys.E : ℝ) * (2 + 3 * η ^ 2 * sys.L ^ 2) *
              ((2 / 3 : ℝ) * η * sys.L * (sys.E : ℝ) +
                ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))))) *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.N_sq k i) := by
  have h := noisyFedAvg_oneStep_bound_of_scale (c := η) sys hη_nn hηLE k
  have hgrad_nn : 0 ≤ ∫ ω, ‖sys.grad (sys.globalIterateOfScale η η k ω)‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hdesc : (η * ((sys.E : ℝ) - 1) / 2) *
        ∫ ω, ‖sys.grad (sys.globalIterateOfScale η η k ω)‖ ^ 2 ∂μ ≤
      (η * (sys.E : ℝ) / 2) * ∫ ω, ‖sys.grad (sys.globalIterateOfScale η η k ω)‖ ^ 2 ∂μ :=
    mul_le_mul_of_nonneg_right (by linarith) hgrad_nn
  linarith

/-- Per-round progress bound for unscaled uplink channel aggregation (`sys.globalIterate η`,
`c = 1`) for all `0 ≤ η` and `η * L * E ≤ 1 / 2`, with full `- (η * E / 2)` gradient-norm rate
and uplink variance prefactor `L / (2 * r)`. -/
theorem noisyFedAvg_oneStep_bound_alg1 (sys : NoisyFedAvgSystem Ω Ξ H μ)
    {η : ℝ} (hη_nn : 0 ≤ η) (hηLE : η * sys.L * (sys.E : ℝ) ≤ 1 / 2) (k : ℕ) :
    ∫ ω, sys.obj (sys.globalIterate η (k + 1) ω) ∂μ ≤
      ∫ ω, sys.obj (sys.globalIterate η k ω) ∂μ -
        (η * (sys.E : ℝ) / 2) * ∫ ω, ‖sys.grad (sys.globalIterate η k ω)‖ ^ 2 ∂μ +
        4 * η ^ 2 * sys.L * (sys.E : ℝ) ^ 2 *
          (((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1)) +
            (2 / 3 : ℝ) * η * sys.L * (sys.E : ℝ)) *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n,
            ∫ ω, ‖sys.gradF i (sys.globalIterate η k ω)‖ ^ 2 ∂μ) +
        η ^ 2 * sys.L * (sys.E : ℝ) *
          ((η * sys.L * (sys.E : ℝ) / (sys.n : ℝ)) *
              (1 + 2 * (sys.n : ℝ) * (sys.E : ℝ) / 3 + (sys.n : ℝ)) +
            (sys.r : ℝ)⁻¹ +
            ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))) * sys.σ ^ 2 +
        (sys.L / (2 * (sys.r : ℝ))) *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.U_sq k i) +
        (η * sys.L ^ 2 / 2) *
          (1 + 2 * η * sys.L + 4 * (sys.E : ℝ) * (1 + 3 * η ^ 2 * sys.L ^ 2 +
            2 * η * sys.L * (sys.E : ℝ) * (2 + 3 * η ^ 2 * sys.L ^ 2) *
              ((2 / 3 : ℝ) * η * sys.L * (sys.E : ℝ) +
                ((sys.n : ℝ) - (sys.r : ℝ)) / ((sys.r : ℝ) * ((sys.n : ℝ) - 1))))) *
          ((sys.n : ℝ)⁻¹ * ∑ i : Fin sys.n, sys.N_sq k i) := by
  have h := noisyFedAvg_oneStep_bound_of_scale (c := 1) sys hη_nn hηLE k
  simp only [NoisyFedAvgSystem.globalIterate_apply]
  simpa only [one_pow, one_mul] using h

end

end Papers.arxiv_2307_07406
