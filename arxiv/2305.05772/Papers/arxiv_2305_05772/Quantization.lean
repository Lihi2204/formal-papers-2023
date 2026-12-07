module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard A. Moser, Michael Lunglmayr,
   "Spiking Neural Networks in the Alexiewicz Topology: A New Perspective on Analysis and Error
   Bounds", arXiv:2305.05772 (v2), https://arxiv.org/abs/2305.05772v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.AlexiewiczNorm.Basic
public import PaperLib.Analysis.LocallyConvex.AlexiewiczNorm.Decomposition
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2305_05772.LIF

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Alexiewicz Topology, Spike Train Quantization, Quasi-Isometry, and Decomposition

Formalizes Sections 3.1 and 3.2 and Appendices A, B, C, D, and E of Moser & Lunglmayr
(`arXiv:2305.05772v2`). The continuous-time first-hitting-time LIF quantization theory is formalized
in `Papers/arxiv_2305_05772/ContinuousLIF.lean` (`continuousLif`, `continuousLif_quantization`,
`continuousLif_strict_quantization_counterexample`, `continuousLif_nonvacuity_two_spikes`,
`exists_mean_value_impulse_on_Icc`, and `exists_mean_value_grid_discretization`), superseding
earlier grid-discretization placeholders.

## Main declarations

* `Papers.arxiv_2305_05772.lif_preimage_zero_eq`,
  `Papers.arxiv_2305_05772.closure_lif_preimage_zero_mem_iff`: topological closure
  characterization of the sub-threshold preimage in `MeasureTheory.AlexiewiczSpace α`.
* `Papers.arxiv_2305_05772.alexiewicz_discrepancy_equiv`: two-sided equivalence between the
  Alexiewicz norm `‖·‖_{A, α}` and the interval discrepancy norm `‖·‖_{D, α}`
  (`AlexSNN.tex:442`).
* `Papers.arxiv_2305_05772.alexiewiczNorm_eq_sInf_lif_eq_zero`,
  `Papers.arxiv_2305_05772.alexiewiczNorm_lif_time_scale`: threshold-infimum and time-dilation
  identities.
* `Papers.arxiv_2305_05772.lif_resetToMod_quantization`,
  `Papers.arxiv_2305_05772.lif_resetToMod_amplitudes_int_mul`,
  `Papers.arxiv_2305_05772.lif_resetToMod_sub_self_eq_zero`,
  `Papers.arxiv_2305_05772.lif_resetToMod_idempotent`: Dirac spike-train quantization,
  sub-threshold residual, and idempotence.
* `Papers.arxiv_2305_05772.lif_quasi_isometry`,
  `Papers.arxiv_2305_05772.lif_asymptotic_isometry`: quasi-isometry and `ϑ → 0⁺` asymptotic
  isometry.
* `Papers.arxiv_2305_05772.lif_lag_bound`,
  `Papers.arxiv_2305_05772.lif_lag_bound_asymp`: non-asymptotic and `O(Δt^2)` time-lag error
  bounds.
* `Papers.arxiv_2305_05772.lif_threshold_perturbation_bound`,
  `Papers.arxiv_2305_05772.iSup_lif_threshold_perturbation_bound`: threshold perturbation error
  bound.
* `Papers.arxiv_2305_05772.spike_train_decomposition_nonunit_counterexample`,
  `Papers.arxiv_2305_05772.lif_unit_decomposition_one`,
  `Papers.arxiv_2305_05772.lif_scaled_unit_decomposition`,
  `Papers.arxiv_2305_05772.decomposition_four_spike_witness`,
  `Papers.arxiv_2305_05772.decomposition_twelve_spike_witness`: unit-norm and `ϑ`-scaled
  spike-train decomposition (Theorem 2, Appendix D).
* `Papers.arxiv_2305_05772.unitBall_alexiewicz_zero_eq_bidiagonal_image`: bidiagonal hypercube
  characterization of the `‖·‖_{A, 0}` unit ball (Appendix B, Eq. (40)).

## Source correspondence

* `AlexSNN.tex` (Sections 3.1–3.2, Appendices A, B, C, D, E):
  - Lemma 1, Appendix A: `lif_preimage_zero_eq`, `closure_lif_preimage_zero_mem_iff`.
  - `AlexSNN.tex:442`: `alexiewicz_discrepancy_equiv`.
  - Eq. (11)–(12): `alexiewiczNorm_eq_sInf_lif_eq_zero`, `alexiewiczNorm_lif_time_scale`.
  - Theorem 5, Eq. (13): `lif_resetToMod_quantization`, `lif_resetToMod_amplitudes_int_mul`,
    `lif_resetToMod_sub_self_eq_zero`, `lif_resetToMod_idempotent`.
  - Corollary 1, Eq. (16)–(17): `lif_quasi_isometry`, `lif_asymptotic_isometry`.
  - Corollary 2, Appendix E: `lif_lag_bound`, `lif_lag_bound_asymp`.
  - Corollary 3, Eq. (18): `lif_threshold_perturbation_bound`,
    `iSup_lif_threshold_perturbation_bound`.
  - Theorem 2, Algorithm 2, Appendix D: `spike_train_decomposition_nonunit_counterexample`,
    `lif_unit_decomposition_one`, `lif_scaled_unit_decomposition`,
    `decomposition_four_spike_witness`, `decomposition_twelve_spike_witness`.
  - Appendix B, Eq. (40): `unitBall_alexiewicz_zero_eq_bidiagonal_image`.

## Formalization notes

* In Theorem 2 (`AlexSNN.tex:590-602`), decomposing `ψ = LIF_{ϑ, α}(η)` into
  `a = ‖ψ‖_{A, 0}` trains `Δη_r` with amplitudes in `ϑ ℤ` and `‖Δη_r‖_{A, 0} = 1` requires `ϑ = 1`
  (`spike_train_decomposition_nonunit_counterexample`, exhibiting both `ϑ = 2` where no `2 ℤ`-valued
  train has unit norm and `ϑ = 1 / 2` where `‖ψ‖_{A, 0} = 1 / 2 ∉ ℕ`); for general `ϑ > 0`, `ψ`
  decomposes as `∑ r : Fin m, ϑ • Δ r` with `(m : ℝ) = ‖ψ‖_{A, 0} / ϑ` and `‖Δ r‖_{A, 0} = 1`
  (`lif_scaled_unit_decomposition`).
-/

public section

namespace Papers.arxiv_2305_05772

open Finset Function Set Filter Topology MeasureTheory PaperLib PaperLib.MeasureTheory Asymptotics
open scoped ENNReal NNReal

/-! ### Alexiewicz Topology and Sub-Threshold Closure -/

/-- Exact preimage characterization: `(lif mode ϑ α) ⁻¹' {0} = {η | alexiewiczNorm α η < ϑ}`. -/
theorem lif_preimage_zero_eq (mode : ResetMode) {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) :
    (lif mode ϑ α) ⁻¹' ({0} : Set (ℝ →₀ ℝ)) = {η : ℝ →₀ ℝ | alexiewiczNorm α η < ϑ} := by
  ext η
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  exact lif_eq_zero_iff mode hϑ α η

/-- Topological closure of the sub-threshold preimage in `MeasureTheory.AlexiewiczSpace α`:
`η` lies in the closure of `LIF_{ϑ, α}⁻¹({0})` if and only if `‖η‖_{A, α} ≤ ϑ`. -/
theorem closure_lif_preimage_zero_mem_iff (mode : ResetMode) {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞)
    (η : ℝ →₀ ℝ) :
    (AlexiewiczSpace.toFinsuppLinearEquiv α).symm η ∈
        closure (((lif mode ϑ α) ∘ (AlexiewiczSpace.toFinsuppLinearEquiv α)) ⁻¹'
          ({0} : Set (ℝ →₀ ℝ))) ↔
      alexiewiczNorm α η ≤ ϑ := by
  let e := AlexiewiczSpace.toFinsuppLinearEquiv α
  have hpre : ((lif mode ϑ α) ∘ e) ⁻¹' ({0} : Set (ℝ →₀ ℝ)) =
      Metric.ball (0 : AlexiewiczSpace α) ϑ := by
    ext x
    simp only [Function.comp_apply, Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_ball,
      dist_zero_right]
    rw [AlexiewiczSpace.norm_def, ← AlexiewiczSpace.toFinsuppLinearEquiv_apply]
    exact lif_eq_zero_iff mode hϑ α (e x)
  rw [hpre]
  constructor
  · intro hcl
    have hcb : e.symm η ∈ Metric.closedBall (0 : AlexiewiczSpace α) ϑ :=
      Metric.closure_ball_subset_closedBall hcl
    rw [Metric.mem_closedBall, dist_zero_right, AlexiewiczSpace.norm_def,
      AlexiewiczSpace.toFinsuppLinearEquiv_symm_apply] at hcb
    exact hcb
  · intro hle
    let x := e.symm η
    have hx_norm : ‖x‖ ≤ ϑ := by
      rw [AlexiewiczSpace.norm_def]
      dsimp only [x, e]
      rw [AlexiewiczSpace.toFinsuppLinearEquiv_symm_apply]
      exact hle
    let u : ℕ → AlexiewiczSpace α := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) • x
    have hu_mem : ∀ n : ℕ, u n ∈ Metric.ball (0 : AlexiewiczSpace α) ϑ := by
      intro n
      rw [Metric.mem_ball, dist_zero_right]
      have hpos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        have h1 : 1 / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        linarith
      have hlt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        have hpos' : 0 < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg hpos.le]
      calc
        (1 - 1 / ((n : ℝ) + 2)) * ‖x‖ ≤ (1 - 1 / ((n : ℝ) + 2)) * ϑ :=
          mul_le_mul_of_nonneg_left hx_norm hpos.le
        _ < 1 * ϑ := mul_lt_mul_of_pos_right hlt1 hϑ
        _ = ϑ := one_mul ϑ
    have hu_lim : Tendsto u atTop (nhds x) := by
      have hcoeff : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (nhds 1) := by
        have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds 0) := by
          have h1 :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine h1.congr fun n ↦ ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring
        simpa using tendsto_const_nhds.sub hinv
      simpa [u, one_smul] using hcoeff.smul_const x
    exact mem_closure_of_tendsto hu_lim (Eventually.of_forall hu_mem)

/-- Norm equivalence between the Alexiewicz norm `‖·‖_{A, α}` and the interval discrepancy norm
`‖·‖_{D, α}` (`AlexSNN.tex:442`): `‖η‖_{A, α} ≤ ‖η‖_{D, α} ≤ 2 ‖η‖_{A, α}`. -/
theorem alexiewicz_discrepancy_equiv (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    alexiewiczNorm α η ≤ discrepancyNorm α η ∧
      discrepancyNorm α η ≤ 2 * alexiewiczNorm α η :=
  ⟨alexiewiczNorm_le_discrepancyNorm α η, discrepancyNorm_le_two_mul_alexiewiczNorm α η⟩

/-- Unit ball of `‖·‖_{A, 0}` as the bidiagonal image of the hypercube `[-1, 1]^N`
(Appendix B, Eq. (40)). -/
theorem unitBall_alexiewicz_zero_eq_bidiagonal_image {N : ℕ} {t : Fin N → ℝ} (ht : StrictMono t) :
    {x : Fin N → ℝ | alexiewiczNorm 0 (finVecToSpikeTrain t x) ≤ 1} =
      {x : Fin N → ℝ | ∃ y : Fin N → ℝ, (∀ i, y i ∈ Set.Icc (-1) 1) ∧
        (bidiagonalMatrix N).mulVec y = x} := by
  ext x
  exact alexiewiczNorm_zero_finVecToSpikeTrain_le_one_iff ht x

/-- Infimum-threshold characterization:
`‖η‖_{A, α} = inf {ϑ > 0 : LIF_{ϑ, α}(η) = 0}`. -/
theorem alexiewiczNorm_eq_sInf_lif_eq_zero (mode : ResetMode) (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    alexiewiczNorm α η = sInf {ϑ : ℝ | 0 < ϑ ∧ lif mode ϑ α η = 0} := by
  have hset : {ϑ : ℝ | 0 < ϑ ∧ lif mode ϑ α η = 0} = Set.Ioi (alexiewiczNorm α η) := by
    ext ϑ
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    constructor
    · rintro ⟨hϑ, hlif⟩
      exact (lif_eq_zero_iff mode hϑ α η).mp hlif
    · intro hlt
      have hϑ : 0 < ϑ := (alexiewiczNorm_nonneg α η).trans_lt hlt
      exact ⟨hϑ, (lif_eq_zero_iff mode hϑ α η).mpr hlt⟩
  rw [hset, csInf_Ioi]

/-- Time-dilation norm identity: for `α, β ∈ (0, ∞)` and `ϑ > 0`,
`‖LIF_{ϑ, α}(η)‖_{A, α} = ‖LIF_{ϑ, β}(η((α/β) ·))‖_{A, β}`, where
`η.mapDomain ((α.toReal / β.toReal) * ·)` rescales spike timestamps by `α / β` (matching the
distribution pullback `t ↦ (β / α) t` written `η((α/β) ·)` in Eq. (12)). -/
theorem alexiewiczNorm_lif_time_scale (mode : ResetMode) (ϑ : ℝ) {α β : ℝ≥0∞}
    (hα0 : α ≠ 0) (hα_top : α ≠ ⊤) (hβ0 : β ≠ 0) (hβ_top : β ≠ ⊤) (η : ℝ →₀ ℝ) :
    alexiewiczNorm α (lif mode ϑ α η) =
      alexiewiczNorm β (lif mode ϑ β (η.mapDomain ((α.toReal / β.toReal) * ·))) := by
  have ha : 0 < α.toReal := ENNReal.toReal_pos hα0 hα_top
  have hb : 0 < β.toReal := ENNReal.toReal_pos hβ0 hβ_top
  let c : ℝ := α.toReal / β.toReal
  have hc : 0 < c := div_pos ha hb
  have hαβ : β.toReal * c = α.toReal := mul_div_cancel₀ _ hb.ne'
  rw [lif_mapDomain_mul mode ϑ hc (iff_of_false hα_top hβ_top) hαβ η,
    alexiewiczNorm_mapDomain_mul hα_top hβ_top hc hαβ]

/-! ### Spike Train Quantization -/

/-- Exact step-by-step identity connecting the `resetToMod` residual potential `(lifTrace ... k).2`
to `dampedPartialSum α (η - lif .resetToMod ϑ α η)` at the sorted support timestamps of `η`. -/
theorem dampedPartialSum_sub_lif_resetToMod_orderEmbOfFin {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞)
    (η : ℝ →₀ ℝ) (k : Fin η.support.card) :
    dampedPartialSum α (η - lif .resetToMod ϑ α η) (η.support.orderEmbOfFin rfl k) =
      (lifTrace .resetToMod ϑ α η k).2 := by
  let t := η.support.orderEmbOfFin rfl
  let ψ := lif .resetToMod ϑ α η
  have hsupp_sub : (η - ψ).support ⊆ η.support :=
    Finsupp.support_sub.trans (Finset.union_subset subset_rfl (lif_support_subset _ _ _ _))
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    rw [dampedPartialSum_eq_sum_finset α hsupp_sub]
    have hfilt : η.support.filter (· ≤ t ⟨0, hk⟩) = {t ⟨0, hk⟩} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, hle⟩
        have huS : u ∈ (η.support : Set ℝ) := Finset.mem_coe.mpr hu
        rw [← Finset.range_orderEmbOfFin η.support rfl] at huS
        obtain ⟨j, rfl⟩ := huS
        have hj0 : j.1 = 0 := by
          by_contra hne
          have hlt : t ⟨0, hk⟩ < t j :=
            (η.support.orderEmbOfFin rfl).strictMono (Nat.pos_of_ne_zero hne)
          linarith
        exact congrArg t (Fin.ext hj0)
      · rintro rfl; exact ⟨Finset.orderEmbOfFin_mem η.support rfl ⟨0, hk⟩, le_rfl⟩
    rw [hfilt, Finset.sum_singleton, sub_self, dampedKernel_zero, mul_one, Finsupp.sub_apply,
      lif_apply_orderEmbOfFin, lifTrace_zero, fireSpike_resetToMod_eq hϑ]
  | succ k ih =>
    have hstep := dampedPartialSum_orderEmbOfFin_succ α hsupp_sub rfl hk
    rw [hstep, ih (by omega), Finsupp.sub_apply, lif_apply_orderEmbOfFin, lifTrace_succ,
      fireSpike_resetToMod_eq hϑ]
    ring

/-- Theorem: a `resetToMod` LIF neuron
with `ϑ > 0` and `α ∈ [0, ∞]` acts as a `‖·‖_{A, α}`-quantization operator satisfying
`‖LIF_{ϑ, α}(η) - η‖_{A, α} < ϑ` for every finite Dirac spike train `η`. -/
theorem lif_resetToMod_quantization {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    alexiewiczNorm α (lif .resetToMod ϑ α η - η) < ϑ := by
  rw [← alexiewiczNorm_neg, neg_sub]
  let ψ := lif .resetToMod ϑ α η
  have hsupp_sub : (η - ψ).support ⊆ η.support :=
    Finsupp.support_sub.trans (Finset.union_subset subset_rfl (lif_support_subset _ _ _ _))
  by_cases hne : η.support.Nonempty
  · rw [alexiewiczNorm_eq_sup_finset α hsupp_sub hne, Finset.max'_lt_iff]
    rintro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    have huS : u ∈ (η.support : Set ℝ) := Finset.mem_coe.mpr hu
    rw [← Finset.range_orderEmbOfFin η.support rfl] at huS
    obtain ⟨k, rfl⟩ := huS
    rw [dampedPartialSum_sub_lif_resetToMod_orderEmbOfFin hϑ α η k]
    rcases k with ⟨_ | m, hm⟩
    · rw [lifTrace_zero]; exact abs_fireSpike_resetToMod_snd_lt hϑ _
    · rw [lifTrace_succ]; exact abs_fireSpike_resetToMod_snd_lt hϑ _
  · have hη0 : η = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
    rw [hη0, lif_zero, sub_zero, alexiewiczNorm_zero]; exact hϑ

/-- Every spike emitted by `lif .resetToMod ϑ α η` (`ϑ > 0`) has amplitude `k * ϑ` for some
`k : ℤ`. -/
theorem lif_resetToMod_amplitudes_int_mul {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) (η : ℝ →₀ ℝ) (t : ℝ) :
    ∃ k : ℤ, lif .resetToMod ϑ α η t = (k : ℝ) * ϑ := by
  by_cases ht : t ∈ η.support
  · have htS : t ∈ (η.support : Set ℝ) := Finset.mem_coe.mpr ht
    rw [← Finset.range_orderEmbOfFin η.support rfl] at htS
    obtain ⟨idx, rfl⟩ := htS
    rw [lif_apply_orderEmbOfFin]
    rcases idx with ⟨_ | k, hk⟩
    · rw [lifTrace_zero, fireSpike_resetToMod_eq hϑ]
      exact ⟨_, rfl⟩
    · rw [lifTrace_succ, fireSpike_resetToMod_eq hϑ]
      exact ⟨_, rfl⟩
  · rw [lif_apply_of_notMem_support _ _ _ _ ht]
    exact ⟨0, by simp⟩

/-- Residual sub-threshold annihilation:
`LIF_{ϑ, α}(LIF_{ϑ, α}(η) - η) = 0`. -/
theorem lif_resetToMod_sub_self_eq_zero {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    lif .resetToMod ϑ α (lif .resetToMod ϑ α η - η) = 0 :=
  (lif_eq_zero_iff .resetToMod hϑ α _).mpr (lif_resetToMod_quantization hϑ α η)

/-- Idempotence of `resetToMod` LIF:
`LIF_{ϑ, α}(LIF_{ϑ, α}(η)) = LIF_{ϑ, α}(η)`. -/
theorem lif_resetToMod_idempotent {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    lif .resetToMod ϑ α (lif .resetToMod ϑ α η) = lif .resetToMod ϑ α η := by
  let ψ := lif .resetToMod ϑ α η
  have hsupp_sub : ψ.support ⊆ η.support := lif_support_subset .resetToMod ϑ α η
  ext u
  by_cases hu : u ∈ ψ.support
  · -- On `ψ.support`, every spike of `ψ` is already an integer multiple of `ϑ`, and the residual
    -- between spikes is `0`, so `fireSpike .resetToMod ϑ (k * ϑ) = (k * ϑ, 0)` at every step.
    have hzero_res : ∀ (m : ℕ) (hm : m < ψ.support.card),
        (lifTrace .resetToMod ϑ α ψ ⟨m, hm⟩).1 = ψ (ψ.support.orderEmbOfFin rfl ⟨m, hm⟩) ∧
          (lifTrace .resetToMod ϑ α ψ ⟨m, hm⟩).2 = 0 := by
      intro m
      induction m with
      | zero =>
        intro hm
        obtain ⟨k, hk⟩ := lif_resetToMod_amplitudes_int_mul hϑ α η
          (ψ.support.orderEmbOfFin rfl ⟨0, hm⟩)
        rw [lifTrace_zero, fireSpike_resetToMod_eq hϑ, hk, mul_div_cancel_right₀ _ hϑ.ne',
          Real.truncZero_intCast]
        exact ⟨rfl, sub_self _⟩
      | succ m ih =>
        intro hm
        obtain ⟨_, hres⟩ := ih (by omega)
        obtain ⟨k, hk⟩ := lif_resetToMod_amplitudes_int_mul hϑ α η
          (ψ.support.orderEmbOfFin rfl ⟨m + 1, hm⟩)
        rw [lifTrace_succ]
        dsimp only
        rw [hres, zero_mul, zero_add, fireSpike_resetToMod_eq hϑ, hk,
          mul_div_cancel_right₀ _ hϑ.ne', Real.truncZero_intCast]
        exact ⟨rfl, sub_self _⟩
    have huS : u ∈ (ψ.support : Set ℝ) := Finset.mem_coe.mpr hu
    rw [← Finset.range_orderEmbOfFin ψ.support rfl] at huS
    obtain ⟨idx, rfl⟩ := huS
    rw [lif_apply_orderEmbOfFin]
    exact (hzero_res idx.1 idx.2).1
  · rw [lif_apply_of_notMem_support .resetToMod ϑ α ψ hu, Finsupp.notMem_support_iff.mp hu]

/-! ### Quasi-Isometry, Time-Lag, Threshold Perturbation & Decomposition -/

/-- Corollary: `resetToMod` LIF is a
`2ϑ`-quasi-isometry in `‖·‖_{A, α}` for all `ϑ > 0` and `α ∈ [0, ∞]`. -/
theorem lif_quasi_isometry {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) (η₁ η₂ : ℝ →₀ ℝ) :
    alexiewiczNorm α (η₁ - η₂) - 2 * ϑ ≤
        alexiewiczNorm α (lif .resetToMod ϑ α η₁ - lif .resetToMod ϑ α η₂) ∧
      alexiewiczNorm α (lif .resetToMod ϑ α η₁ - lif .resetToMod ϑ α η₂) ≤
        alexiewiczNorm α (η₁ - η₂) + 2 * ϑ := by
  let ψ₁ := lif .resetToMod ϑ α η₁
  let ψ₂ := lif .resetToMod ϑ α η₂
  have hq₁ : alexiewiczNorm α (ψ₁ - η₁) ≤ ϑ := (lif_resetToMod_quantization hϑ α η₁).le
  have hq₂ : alexiewiczNorm α (ψ₂ - η₂) ≤ ϑ := (lif_resetToMod_quantization hϑ α η₂).le
  have hq₂' : alexiewiczNorm α (η₂ - ψ₂) ≤ ϑ := by rwa [alexiewiczNorm_sub_comm]
  constructor
  · have htri : alexiewiczNorm α (η₁ - η₂) ≤
        alexiewiczNorm α (ψ₁ - ψ₂) + alexiewiczNorm α (ψ₁ - η₁) + alexiewiczNorm α (ψ₂ - η₂) := by
      have hid : η₁ - η₂ = ((ψ₁ - ψ₂) + -(ψ₁ - η₁)) + (ψ₂ - η₂) := by abel
      have h1 : alexiewiczNorm α (((ψ₁ - ψ₂) + -(ψ₁ - η₁)) + (ψ₂ - η₂)) ≤
          alexiewiczNorm α ((ψ₁ - ψ₂) + -(ψ₁ - η₁)) + alexiewiczNorm α (ψ₂ - η₂) :=
        alexiewiczNorm_add_le α _ _
      have h2 : alexiewiczNorm α ((ψ₁ - ψ₂) + -(ψ₁ - η₁)) ≤
          alexiewiczNorm α (ψ₁ - ψ₂) + alexiewiczNorm α (ψ₁ - η₁) :=
        (alexiewiczNorm_add_le α (ψ₁ - ψ₂) (-(ψ₁ - η₁))).trans_eq (by rw [alexiewiczNorm_neg])
      rw [hid]
      linarith
    linarith
  · have hid : ψ₁ - ψ₂ = ((ψ₁ - η₁) + (η₁ - η₂)) + (η₂ - ψ₂) := by abel
    have h1 : alexiewiczNorm α (((ψ₁ - η₁) + (η₁ - η₂)) + (η₂ - ψ₂)) ≤
        alexiewiczNorm α ((ψ₁ - η₁) + (η₁ - η₂)) + alexiewiczNorm α (η₂ - ψ₂) :=
      alexiewiczNorm_add_le α _ _
    have h2 : alexiewiczNorm α ((ψ₁ - η₁) + (η₁ - η₂)) ≤
        alexiewiczNorm α (ψ₁ - η₁) + alexiewiczNorm α (η₁ - η₂) :=
      alexiewiczNorm_add_le α _ _
    rw [hid]
    linarith

/-- Corollary: asymptotic isometry as
`ϑ → 0⁺`. -/
theorem lif_asymptotic_isometry (α : ℝ≥0∞) (η₁ η₂ : ℝ →₀ ℝ) :
    Tendsto (fun ϑ : ℝ ↦ alexiewiczNorm α (lif .resetToMod ϑ α η₁ - lif .resetToMod ϑ α η₂))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (alexiewiczNorm α (η₁ - η₂))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun ϑ : ℝ ↦ alexiewiczNorm α (η₁ - η₂) - 2 * ϑ)
    (h := fun ϑ : ℝ ↦ alexiewiczNorm α (η₁ - η₂) + 2 * ϑ) ?_ ?_ ?_ ?_
  · have h0 : Tendsto (fun ϑ : ℝ ↦ alexiewiczNorm α (η₁ - η₂) - 2 * ϑ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (alexiewiczNorm α (η₁ - η₂) - 2 * 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
    simpa using h0
  · have h0 : Tendsto (fun ϑ : ℝ ↦ alexiewiczNorm α (η₁ - η₂) + 2 * ϑ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (alexiewiczNorm α (η₁ - η₂) + 2 * 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
    simpa using h0
  · filter_upwards [self_mem_nhdsWithin] with ϑ hϑ
    exact (lif_quasi_isometry hϑ α η₁ η₂).1
  · filter_upwards [self_mem_nhdsWithin] with ϑ hϑ
    exact (lif_quasi_isometry hϑ α η₁ η₂).2

/-- Corollary: non-asymptotic time-lag error bound for `resetToMod` LIF
when `0 ≤ Δt` is strictly smaller than the minimum inter-spike spacing of `η`. -/
theorem lif_lag_bound {ϑ : ℝ} (hϑ : 0 < ϑ) {α : ℝ≥0∞} (hα : α ≠ ⊤) {η : ℝ →₀ ℝ} {Δt : ℝ}
    (hΔt : 0 ≤ Δt) (hgap : ∀ s ∈ η.support, ∀ t ∈ η.support, s < t → Δt < t - s) :
    alexiewiczNorm α (lif .resetToMod ϑ α (η.mapDomain (· + Δt)) - lif .resetToMod ϑ α η) ≤
      maxAmp η + 2 * ϑ + (Real.exp (α.toReal * Δt) - 1) * (alexiewiczNorm α η + maxAmp η) := by
  have h1 := (lif_quasi_isometry hϑ α (η.mapDomain (· + Δt)) η).2
  have h2 := alexiewiczNorm_mapDomain_add_sub_le hα hΔt hgap
  linarith

/-- Asymptotic `O(Δt^2)` time-lag bound. -/
theorem lif_lag_bound_asymp {ϑ : ℝ} (hϑ : 0 < ϑ) {α : ℝ≥0∞} (hα : α ≠ ⊤) (η : ℝ →₀ ℝ) :
    ∃ r : ℝ → ℝ, r =O[nhdsWithin 0 (Set.Ici 0)] (fun Δt : ℝ ↦ Δt ^ 2) ∧
      ∀ᶠ Δt in nhdsWithin 0 (Set.Ici 0),
        alexiewiczNorm α (lif .resetToMod ϑ α (η.mapDomain (· + Δt)) - lif .resetToMod ϑ α η) ≤
          maxAmp η + 2 * ϑ + Δt * α.toReal * (alexiewiczNorm α η + maxAmp η) + r Δt := by
  let C : ℝ := alexiewiczNorm α η + maxAmp η
  let r : ℝ → ℝ := fun Δt ↦ (Real.exp (α.toReal * Δt) - 1 - α.toReal * Δt) * C
  refine ⟨r, ?_, ?_⟩
  · -- Taylor bound `|exp (α * Δt) - 1 - α * Δt| ≤ (3/4 * α^2) * Δt^2` for `0 ≤ Δt ≤ 1 / (α + 1)`.
    rw [Asymptotics.isBigO_iff]
    refine ⟨((3 : ℝ) / 4 * α.toReal ^ 2) * |C|, ?_⟩
    have hδ₀_pos : (0 : ℝ) < 1 / (α.toReal + 1) := by positivity
    filter_upwards [Ico_mem_nhdsGE hδ₀_pos] with Δt hΔt
    have h0 : 0 ≤ Δt := hΔt.1
    have h1 : Δt ≤ 1 / (α.toReal + 1) := hΔt.2.le
    have ha_nn : 0 ≤ α.toReal := ENNReal.toReal_nonneg
    have hx_nn : 0 ≤ α.toReal * Δt := mul_nonneg ha_nn h0
    have hx_le : |α.toReal * Δt| ≤ 1 := by
      rw [abs_of_nonneg hx_nn]
      calc
        α.toReal * Δt ≤ α.toReal * (1 / (α.toReal + 1)) := mul_le_mul_of_nonneg_left h1 ha_nn
        _ = α.toReal / (α.toReal + 1) := mul_one_div _ _
        _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hrem : |Real.exp (α.toReal * Δt) - 1 - α.toReal * Δt| ≤
        (3 : ℝ) / 4 * α.toReal ^ 2 * Δt ^ 2 := by
      have hb := Real.exp_bound hx_le (n := 2) (by decide)
      have hrange2 : (∑ m ∈ Finset.range 2, (α.toReal * Δt) ^ m / m.factorial) =
          1 + α.toReal * Δt := by
        simp [Finset.sum_range_succ]
      rw [hrange2, ← sub_sub, abs_of_nonneg hx_nn] at hb
      calc
        |Real.exp (α.toReal * Δt) - 1 - α.toReal * Δt|
          ≤ (α.toReal * Δt) ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * (2 : ℕ))) := hb
        _ = (3 : ℝ) / 4 * α.toReal ^ 2 * Δt ^ 2 := by norm_num; ring
    dsimp only [r]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      |Real.exp (α.toReal * Δt) - 1 - α.toReal * Δt| * |C|
        ≤ ((3 : ℝ) / 4 * α.toReal ^ 2 * Δt ^ 2) * |C| :=
          mul_le_mul_of_nonneg_right hrem (abs_nonneg C)
      _ = (3 : ℝ) / 4 * α.toReal ^ 2 * |C| * |Δt| ^ 2 := by
          rw [sq_abs]; ring
  · -- Find a positive lower bound `δ > 0` on distinct support spacings of `η`.
    let pairs := (η.support ×ˢ η.support).filter (fun p ↦ p.1 < p.2)
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ η.support, ∀ t ∈ η.support, s < t → δ < t - s := by
      by_cases hp : pairs.Nonempty
      · let m := (pairs.image fun p ↦ p.2 - p.1).min' (hp.image _)
        have hm_pos : 0 < m := by
          rw [Finset.lt_min'_iff]
          rintro y hy
          rcases Finset.mem_image.mp hy with ⟨p, hp_mem, rfl⟩
          exact sub_pos.mpr (Finset.mem_filter.mp hp_mem).2
        refine ⟨m / 2, half_pos hm_pos, fun s hs t ht hst ↦ ?_⟩
        have hmem : (s, t) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, ht⟩, hst⟩
        have hle : m ≤ t - s := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
        linarith
      · refine ⟨1, zero_lt_one, fun s hs t ht hst ↦ ?_⟩
        exfalso; exact hp ⟨(s, t), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, ht⟩, hst⟩⟩
    obtain ⟨δ, hδ_pos, hgap⟩ := hδ_ex
    filter_upwards [Ico_mem_nhdsGE hδ_pos] with Δt hΔt
    have hbound := lif_lag_bound hϑ hα hΔt.1
      (fun s hs t ht hst ↦ hΔt.2.trans (hgap s hs t ht hst))
    have hr_eq : maxAmp η + 2 * ϑ + (Real.exp (α.toReal * Δt) - 1) * C =
        maxAmp η + 2 * ϑ + Δt * α.toReal * C + r Δt := by
      dsimp only [r, C]; ring
    linarith [hbound]

/-- Corollary:
pointwise threshold perturbation bound for `resetToMod` LIF (`ϑ > 0`, `ε > 0`). -/
theorem lif_threshold_perturbation_bound {ϑ ε : ℝ} (hϑ : 0 < ϑ) (hε : 0 < ε) (α : ℝ≥0∞)
    (η : ℝ →₀ ℝ) :
    alexiewiczNorm α (lif .resetToMod (ϑ + ε) α η - lif .resetToMod ϑ α η) ≤ 2 * ϑ + ε := by
  have h1 : alexiewiczNorm α (lif .resetToMod (ϑ + ε) α η - η) ≤ ϑ + ε :=
    (lif_resetToMod_quantization (by linarith) α η).le
  have h2 : alexiewiczNorm α (η - lif .resetToMod ϑ α η) ≤ ϑ := by
    rw [alexiewiczNorm_sub_comm]
    exact (lif_resetToMod_quantization hϑ α η).le
  calc
    alexiewiczNorm α (lif .resetToMod (ϑ + ε) α η - lif .resetToMod ϑ α η)
      = alexiewiczNorm α ((lif .resetToMod (ϑ + ε) α η - η) + (η - lif .resetToMod ϑ α η)) := by
          congr 1; abel
    _ ≤ alexiewiczNorm α (lif .resetToMod (ϑ + ε) α η - η) +
          alexiewiczNorm α (η - lif .resetToMod ϑ α η) := alexiewiczNorm_add_le α _ _
    _ ≤ (ϑ + ε) + ϑ := add_le_add h1 h2
    _ = 2 * ϑ + ε := by ring

/-- Supremum form of . -/
theorem iSup_lif_threshold_perturbation_bound {ϑ ε : ℝ} (hϑ : 0 < ϑ) (hε : 0 < ε) (α : ℝ≥0∞) :
    (⨆ η : ℝ →₀ ℝ, alexiewiczNorm α (lif .resetToMod (ϑ + ε) α η - lif .resetToMod ϑ α η)) ≤
      2 * ϑ + ε :=
  ciSup_le fun η ↦ lif_threshold_perturbation_bound hϑ hε α η

/-- Counterexample showing that Theorem 2 (`AlexSNN.tex:590-602`) cannot
simultaneously require `‖Δη_r‖_{A, 0} = 1`, spike amplitudes in `ϑ ℤ`, and `a := ‖ψ‖_{A, 0} ∈ ℕ`
when `ϑ ≠ 1`:
1. For `ϑ = 2` and `η = 2 δ_0`, `ψ = LIF_{2, 0}(η) = 2 δ_0` satisfies `‖ψ‖_{A, 0} = 2`, yet any
   spike train `Δ` with amplitudes in `2 ℤ` has `‖Δ‖_{A, 0} ∈ 2 ℤ`, hence `‖Δ‖_{A, 0} ≠ 1`.
2. For `ϑ = 1 / 2` and `η' = (1 / 2) δ_0`, `ψ' = LIF_{1/2, 0}(η') = (1 / 2) δ_0` satisfies
   `‖ψ'‖_{A, 0} = 1 / 2 ∉ ℕ`. -/
theorem spike_train_decomposition_nonunit_counterexample :
    (let η : ℝ →₀ ℝ := Finsupp.single 0 2
     let ψ : ℝ →₀ ℝ := lif .resetToMod 2 0 η
     alexiewiczNorm 0 ψ = 2 ∧
       ∀ Δ : ℝ →₀ ℝ, (∀ t : ℝ, ∃ k : ℤ, Δ t = (k : ℝ) * 2) → alexiewiczNorm 0 Δ ≠ 1) ∧
    (let η' : ℝ →₀ ℝ := Finsupp.single 0 (1 / 2 : ℝ)
     let ψ' : ℝ →₀ ℝ := lif .resetToMod (1 / 2) 0 η'
     alexiewiczNorm 0 ψ' = 1 / 2 ∧ ∀ n : ℕ, alexiewiczNorm 0 ψ' ≠ (n : ℝ)) := by
  constructor
  · intro η ψ
    have hψ : ψ = Finsupp.single 0 2 := by
      dsimp only [ψ, η]
      rw [lif_single .resetToMod (by norm_num) 0 0 2, fireSpike_resetToMod_eq (by norm_num)]
      have htr : Real.truncZero ((2 : ℝ) / 2) = 1 := by
        rw [div_self (by norm_num), show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num,
          Real.truncZero_intCast]
      rw [htr]; norm_num
    have hnorm : alexiewiczNorm 0 ψ = 2 := by
      rw [hψ, alexiewiczNorm_single]; norm_num
    refine ⟨hnorm, fun Δ hΔ h1 ↦ ?_⟩
    have hint : IsIntValued ((2⁻¹ : ℝ) • Δ) := (isIntValued_iff _).mpr fun t ↦ by
      obtain ⟨k, hk⟩ := hΔ t
      refine ⟨k, ?_⟩
      rw [Finsupp.smul_apply, smul_eq_mul, hk]; ring
    obtain ⟨m, hm⟩ := alexiewiczNorm_zero_eq_natCast_of_isIntValued hint
    rw [alexiewiczNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), h1, mul_one] at hm
    have hm2 : (2 : ℝ) * (m : ℝ) = 1 := by linarith
    have hm_int : (2 : ℤ) * (m : ℤ) = 1 := by exact_mod_cast hm2
    omega
  · intro η' ψ'
    have hψ' : ψ' = Finsupp.single 0 (1 / 2 : ℝ) := by
      dsimp only [ψ', η']
      rw [lif_single .resetToMod (by norm_num) 0 0 (1 / 2 : ℝ),
        fireSpike_resetToMod_eq (by norm_num)]
      have htr : Real.truncZero ((1 / 2 : ℝ) / (1 / 2 : ℝ)) = 1 := by
        rw [div_self (by norm_num), show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num,
          Real.truncZero_intCast]
      rw [htr]; norm_num
    have hnorm' : alexiewiczNorm 0 ψ' = 1 / 2 := by
      rw [hψ', alexiewiczNorm_single]; norm_num
    refine ⟨hnorm', fun n hn ↦ ?_⟩
    rw [hnorm'] at hn
    have h2 : (1 : ℝ) = 2 * (n : ℝ) := by linarith
    have h2_int : (1 : ℤ) = 2 * (n : ℤ) := by exact_mod_cast h2
    omega

/-- Theorem 2 (`AlexSNN.tex:590-602`, unit-threshold case `ϑ = 1`): every `η : ℝ →₀ ℝ`
decomposes as `η = ψ + ρ` with `ψ = lif .resetToMod 1 α η` integer-valued, `‖ρ‖_{A, α} < 1`,
and `ψ = ∑ r : Fin m, Δ r` where `(m : ℝ) = ‖ψ‖_{A, 0}` and `‖Δ r‖_{A, 0} = 1`. -/
theorem lif_unit_decomposition_one (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    let ψ := lif .resetToMod 1 α η
    let ρ := η - ψ
    η = ψ + ρ ∧
      (∀ t : ℝ, ∃ k : ℤ, ψ t = (k : ℝ)) ∧
      alexiewiczNorm α ρ < 1 ∧
      ∃ (m : ℕ) (Δ : Fin m → (ℝ →₀ ℝ)),
        (m : ℝ) = alexiewiczNorm 0 ψ ∧
        (∀ r, IsIntValued (Δ r) ∧ (Δ r).support ⊆ ψ.support ∧ alexiewiczNorm 0 (Δ r) = 1) ∧
        ψ = ∑ r, Δ r := by
  intro ψ ρ
  have heq : η = ψ + ρ := by dsimp only [ρ]; abel
  have hint_mul : ∀ t : ℝ, ∃ k : ℤ, ψ t = (k : ℝ) := fun t ↦ by
    obtain ⟨k, hk⟩ := lif_resetToMod_amplitudes_int_mul zero_lt_one α η t
    exact ⟨k, by simpa [ψ] using hk⟩
  have hq : alexiewiczNorm α ρ < 1 := by
    dsimp only [ρ, ψ]
    rw [← alexiewiczNorm_neg, neg_sub]
    exact lif_resetToMod_quantization zero_lt_one α η
  have hint : IsIntValued ψ := (isIntValued_iff ψ).mpr hint_mul
  exact ⟨heq, hint_mul, hq, exists_unitNorm_decomposition_of_isIntValued hint⟩

/-- Theorem 2 (`AlexSNN.tex:590-602`, general threshold `ϑ > 0`): every `η : ℝ →₀ ℝ`
decomposes as `η = ψ + ρ` with `ψ = lif .resetToMod ϑ α η` having amplitudes in `ϑ ℤ`,
`‖ρ‖_{A, α} < ϑ`, and `ψ = ∑ r : Fin m, ϑ • Δ r` where `(m : ℝ) = ‖ψ‖_{A, 0} / ϑ` and
`‖Δ r‖_{A, 0} = 1`. -/
theorem lif_scaled_unit_decomposition {ϑ : ℝ} (hϑ : 0 < ϑ) (α : ℝ≥0∞) (η : ℝ →₀ ℝ) :
    let ψ := lif .resetToMod ϑ α η
    let ρ := η - ψ
    η = ψ + ρ ∧
      (∀ t : ℝ, ∃ k : ℤ, ψ t = (k : ℝ) * ϑ) ∧
      alexiewiczNorm α ρ < ϑ ∧
      ∃ (m : ℕ) (Δ : Fin m → (ℝ →₀ ℝ)),
        (m : ℝ) = alexiewiczNorm 0 ψ / ϑ ∧
        (∀ r, IsIntValued (Δ r) ∧ (Δ r).support ⊆ ψ.support ∧ alexiewiczNorm 0 (Δ r) = 1) ∧
        ψ = ∑ r, ϑ • Δ r := by
  intro ψ ρ
  have heq : η = ψ + ρ := by dsimp only [ρ]; abel
  have hint_mul : ∀ t : ℝ, ∃ k : ℤ, ψ t = (k : ℝ) * ϑ :=
    lif_resetToMod_amplitudes_int_mul hϑ α η
  have hq : alexiewiczNorm α ρ < ϑ := by
    dsimp only [ρ, ψ]
    rw [← alexiewiczNorm_neg, neg_sub]
    exact lif_resetToMod_quantization hϑ α η
  let η₁ := ϑ⁻¹ • η
  have hψ_scale : ψ = ϑ • lif .resetToMod 1 α η₁ := by
    have h1 := lif_scale .resetToMod hϑ zero_lt_one α η₁
    rw [mul_one, smul_smul, mul_inv_cancel₀ hϑ.ne', one_smul] at h1
    exact h1
  obtain ⟨_, _, _, m, Δ, hm, hΔ, hsum⟩ := lif_unit_decomposition_one α η₁
  have hsupp_eq : (lif .resetToMod 1 α η₁).support = ψ.support := by
    rw [hψ_scale, Finsupp.support_smul_eq hϑ.ne']
  refine ⟨heq, hint_mul, hq, m, Δ, ?_, fun r ↦ ⟨(hΔ r).1, hsupp_eq ▸ (hΔ r).2.1, (hΔ r).2.2⟩, ?_⟩
  · rw [hψ_scale, alexiewiczNorm_smul, abs_of_pos hϑ, mul_div_cancel_left₀ _ hϑ.ne', hm]
  · rw [hψ_scale, hsum, Finset.smul_sum]

/-- Explicit four-spike unit-norm decomposition witness for `unitNormLayer`. -/
theorem decomposition_four_spike_witness :
    let ψ : ℝ →₀ ℝ :=
      Finsupp.single 0 2 - Finsupp.single 1 4 + Finsupp.single 2 3 - Finsupp.single 3 1
    let Δ₁ : ℝ →₀ ℝ :=
      Finsupp.single 0 1 - Finsupp.single 1 2 + Finsupp.single 2 2 - Finsupp.single 3 1
    let Δ₂ : ℝ →₀ ℝ := Finsupp.single 0 1 - Finsupp.single 1 2 + Finsupp.single 2 1
    IsIntValued ψ ∧ IsIntValued Δ₁ ∧ IsIntValued Δ₂ ∧
      alexiewiczNorm 0 ψ = 2 ∧ unitNormLayer ψ = Δ₁ ∧ ψ - unitNormLayer ψ = Δ₂ ∧
      alexiewiczNorm 0 Δ₁ = 1 ∧ alexiewiczNorm 0 Δ₂ = 1 ∧ ψ = Δ₁ + Δ₂ := by
  intro ψ Δ₁ Δ₂
  have hψ_int : IsIntValued ψ := by
    simpa [ψ] using (((IsIntValued.single 0 2).sub (IsIntValued.single 1 4)).add
      (IsIntValued.single 2 3)).sub (IsIntValued.single 3 1)
  have hΔ₁_int : IsIntValued Δ₁ := by
    simpa [Δ₁] using (((IsIntValued.single 0 1).sub (IsIntValued.single 1 2)).add
      (IsIntValued.single 2 2)).sub (IsIntValued.single 3 1)
  have hΔ₂_int : IsIntValued Δ₂ := by
    simpa [Δ₂] using ((IsIntValued.single 0 1).sub (IsIntValued.single 1 2)).add
      (IsIntValued.single 2 1)
  let t : Fin 4 → ℝ := fun i ↦ ((i : ℕ) : ℝ)
  have ht : StrictMono t := fun _ _ h ↦ Nat.cast_lt.mpr h
  have hψ_eq : ψ = finVecToSpikeTrain t ![2, -4, 3, -1] := by
    rw [finVecToSpikeTrain_def, Fin.sum_univ_four]
    simp [ψ, t, Finsupp.single_neg, sub_eq_add_neg, add_assoc]
  have hΔ₁_eq : Δ₁ = finVecToSpikeTrain t ![1, -2, 2, -1] := by
    rw [finVecToSpikeTrain_def, Fin.sum_univ_four]
    simp [Δ₁, t, Finsupp.single_neg, sub_eq_add_neg, add_assoc]
  have hΔ₂_eq : Δ₂ = finVecToSpikeTrain t ![1, -2, 1, 0] := by
    rw [finVecToSpikeTrain_def, Fin.sum_univ_four]
    simp [Δ₂, t, Finsupp.single_neg, sub_eq_add_neg, add_assoc]
  have hsum : ψ = Δ₁ + Δ₂ := by
    rw [hψ_eq, hΔ₁_eq, hΔ₂_eq, ← finVecToSpikeTrain_add]
    congr 1; ext i; fin_cases i <;> norm_num
  have hsupp : ψ.support = Finset.univ.image t := by
    rw [hψ_eq]
    exact finVecToSpikeTrain_support_eq_of_injective ht.injective
      (fun i ↦ by fin_cases i <;> norm_num)
  have hcard : ψ.support.card = 4 := by
    rw [hsupp, Finset.card_image_of_injective _ ht.injective, Finset.card_fin]
  have hne : ψ ≠ 0 := fun h0 ↦ by simp [h0] at hcard
  have he : ∀ i : Fin ψ.support.card,
      ψ.support.orderEmbOfFin rfl i = t (Fin.cast hcard i) := by
    let g : Fin 4 ↪o ℝ := OrderEmbedding.ofStrictMono t ht
    let g' : Fin ψ.support.card ↪o ℝ := (Fin.castOrderIso hcard).toOrderEmbedding.trans g
    have hrange : Set.range g' = (ψ.support : Set ℝ) := by
      ext u; simp only [Set.mem_range, Finset.mem_coe, hsupp, Finset.mem_image, Finset.mem_univ,
        true_and, g', g, RelEmbedding.trans_apply, OrderIso.coe_toOrderEmbedding,
        Fin.castOrderIso_apply, OrderEmbedding.coe_ofStrictMono]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨Fin.cast hcard y, hy⟩,
        fun ⟨y, hy⟩ ↦ ⟨Fin.cast hcard.symm y, by simpa using hy⟩⟩
    have huniq : ψ.support.orderEmbOfFin rfl = g' :=
      OrderEmbedding.eq_of_range_eq (by rw [Finset.range_orderEmbOfFin, hrange])
    intro i
    exact congrFun (congrArg DFunLike.coe huniq) i
  have hps : ∀ i : Fin 4, dampedPartialSum 0 ψ (t i) = (![2, -2, 1, 0] : Fin 4 → ℝ) i := by
    intro i
    rw [hψ_eq, dampedPartialSum_zero_finVecToSpikeTrain ht]
    fin_cases i <;> simp [Finset.sum_filter, Fin.sum_univ_four] <;> norm_num
  have hsign2 : Int.sign (2 : ℤ) = 1 := Int.sign_eq_one_of_pos (by decide)
  have hlayer : unitNormLayer ψ = Δ₁ := by
    rw [unitNormLayer_def, hΔ₁_eq]
    ext u
    by_cases hu : u ∈ Set.range t
    · obtain ⟨j, rfl⟩ := hu
      let i : Fin ψ.support.card := Fin.cast hcard.symm j
      have hij : ψ.support.orderEmbOfFin rfl i = t j := by simpa [i] using he i
      rw [finVecToSpikeTrain_apply_of_injective ht.injective, ← hij,
        finVecToSpikeTrain_apply_of_injective (ψ.support.orderEmbOfFin rfl).injective,
        bidiagonalMatrix_mulVec]
      split_ifs with hi0
      · have hj0 : j = 0 := by ext; simpa [i] using hi0
        subst hj0
        rw [hij, hps 0]
        simp [Real.truncZero_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hsign2]
      · let i' : Fin ψ.support.card := ⟨(i : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) i.isLt⟩
        have hi' : ψ.support.orderEmbOfFin rfl i' = t (Fin.cast hcard i') := he i'
        rw [hij, hi', hps j, hps (Fin.cast hcard i')]
        have hval : (Fin.cast hcard i' : Fin 4) = ⟨(j : ℕ) - 1, by omega⟩ := by
          ext; simp [i', i]
        rw [hval]
        fin_cases j
        · exact (hi0 (by simp [i])).elim
        · simp [Real.truncZero_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            Real.truncZero_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0), hsign2]
          norm_num
        · simp [Real.truncZero_of_nonneg (by norm_num : (0 : ℝ) ≤ 1),
            Real.truncZero_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0), hsign2]
          norm_num
        · simp [Real.truncZero_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), Real.truncZero_zero]
    · have hu' : u ∉ Set.range (ψ.support.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin, hsupp, Finset.coe_image, Finset.coe_univ, Set.image_univ]
        exact hu
      rw [finVecToSpikeTrain_apply_of_notMem_range _ _ hu',
        finVecToSpikeTrain_apply_of_notMem_range _ _ hu]
  have hsub : ψ - unitNormLayer ψ = Δ₂ := by rw [hlayer, hsum, add_sub_cancel_left]
  have hnorm_ψ : alexiewiczNorm 0 ψ = 2 := by
    refine le_antisymm ?_ ?_
    · rw [alexiewiczNorm_eq_sup_finset 0 Finset.Subset.rfl (Finsupp.support_nonempty_iff.mpr hne),
        Finset.max'_le_iff]
      rintro y hy
      rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
      rw [hsupp] at hu
      rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
      rw [hps i]; fin_cases i <;> norm_num
    · have h0 := abs_dampedPartialSum_le_alexiewiczNorm 0 ψ (t 0)
      rw [hps 0] at h0; norm_num at h0; exact h0
  have hnorm_Δ₁ : alexiewiczNorm 0 Δ₁ = 1 := by
    rw [← hlayer]; exact alexiewiczNorm_zero_unitNormLayer hψ_int hne
  have hnorm_Δ₂ : alexiewiczNorm 0 Δ₂ = 1 := by
    rw [← hsub, alexiewiczNorm_zero_sub_unitNormLayer hψ_int hne, hnorm_ψ]; norm_num
  exact ⟨hψ_int, hΔ₁_int, hΔ₂_int, hnorm_ψ, hlayer, hsub, hnorm_Δ₁, hnorm_Δ₂, hsum⟩

/-- Exact twelve-spike unit-norm decomposition witness from Fig. 17
(Appendix D, Algorithm 2): `η₀ = (1, 1, -1, -2, 1, 1, -1, 1, 1, -1, -1, -2)` at
timestamps `0, 1, ..., 11` decomposes as `η₀ = Δη₁ + η₁` with `‖η₀‖_{A, 0} = 2` and
`‖Δη₁‖_{A, 0} = ‖η₁‖_{A, 0} = 1`. -/
theorem decomposition_twelve_spike_witness :
    let t : Fin 12 → ℝ := fun i ↦ ((i : ℕ) : ℝ)
    let η₀ : ℝ →₀ ℝ := finVecToSpikeTrain t ![1, 1, -1, -2, 1, 1, -1, 1, 1, -1, -1, -2]
    let Δη₁ : ℝ →₀ ℝ := finVecToSpikeTrain t ![0, 1, 0, -2, 1, 1, 0, 0, 0, 0, 0, -2]
    let η₁ : ℝ →₀ ℝ := finVecToSpikeTrain t ![1, 0, -1, 0, 0, 0, -1, 1, 1, -1, -1, 0]
    IsIntValued η₀ ∧ IsIntValued Δη₁ ∧ IsIntValued η₁ ∧
      alexiewiczNorm 0 η₀ = 2 ∧ alexiewiczNorm 0 Δη₁ = 1 ∧ alexiewiczNorm 0 η₁ = 1 ∧
      η₀ = Δη₁ + η₁ := by
  intro t η₀ Δη₁ η₁
  have ht : StrictMono t := fun _ _ h ↦ Nat.cast_lt.mpr h
  let x₀ : Fin 12 → ℝ := ![1, 1, -1, -2, 1, 1, -1, 1, 1, -1, -1, -2]
  let d₁ : Fin 12 → ℝ := ![0, 1, 0, -2, 1, 1, 0, 0, 0, 0, 0, -2]
  let x₁ : Fin 12 → ℝ := ![1, 0, -1, 0, 0, 0, -1, 1, 1, -1, -1, 0]
  have hisInt : ∀ (x : Fin 12 → ℝ) (z : Fin 12 → ℤ),
      (∀ i, x i = (z i : ℝ)) → IsIntValued (finVecToSpikeTrain t x) := fun x z hxz ↦
    (isIntValued_iff _).mpr fun u ↦ by
      by_cases hu : u ∈ Set.range t
      · rcases hu with ⟨i, rfl⟩
        rw [finVecToSpikeTrain_apply_of_injective ht.injective]; exact ⟨z i, hxz i⟩
      · rw [finVecToSpikeTrain_apply_of_notMem_range t x hu]; exact ⟨0, by simp⟩
  have hsum : η₀ = Δη₁ + η₁ := by
    change finVecToSpikeTrain t x₀ = finVecToSpikeTrain t d₁ + finVecToSpikeTrain t x₁
    rw [← finVecToSpikeTrain_add]
    congr 1; ext i; fin_cases i <;> norm_num [x₀, d₁, x₁]
  have hd₁_le : alexiewiczNorm 0 Δη₁ ≤ 1 := by
    refine (alexiewiczNorm_zero_finVecToSpikeTrain_le_one_iff ht d₁).mpr
      ⟨![0, 1, 1, -1, 0, 1, 1, 1, 1, 1, 1, -1], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    ext i; fin_cases i <;> simp [bidiagonalMatrix_mulVec, d₁] <;> norm_num
  have hx₁_le : alexiewiczNorm 0 η₁ ≤ 1 := by
    refine (alexiewiczNorm_zero_finVecToSpikeTrain_le_one_iff ht x₁).mpr
      ⟨![1, 1, 0, 0, 0, 0, -1, 0, 1, 0, -1, -1], fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    ext i; fin_cases i <;> simp [bidiagonalMatrix_mulVec, x₁]
  have hfilt0 : Finset.univ.filter (· ≤ (0 : Fin 12)) = {0} := by decide
  have hfilt1 : Finset.univ.filter (· ≤ (1 : Fin 12)) = {0, 1} := by decide
  have hd₁_ge : 1 ≤ alexiewiczNorm 0 Δη₁ := by
    have h1 := abs_dampedPartialSum_le_alexiewiczNorm 0 Δη₁ (t 1)
    rw [show Δη₁ = finVecToSpikeTrain t d₁ from rfl,
      dampedPartialSum_zero_finVecToSpikeTrain ht d₁ 1, hfilt1,
      Finset.sum_pair (by decide : (0 : Fin 12) ≠ 1)] at h1
    norm_num [d₁] at h1; exact h1
  have hx₁_ge : 1 ≤ alexiewiczNorm 0 η₁ := by
    have h1 := abs_dampedPartialSum_le_alexiewiczNorm 0 η₁ (t 0)
    rw [show η₁ = finVecToSpikeTrain t x₁ from rfl,
      dampedPartialSum_zero_finVecToSpikeTrain ht x₁ 0, hfilt0, Finset.sum_singleton] at h1
    norm_num [x₁] at h1; exact h1
  have hη₀_ge : 2 ≤ alexiewiczNorm 0 η₀ := by
    have h1 := abs_dampedPartialSum_le_alexiewiczNorm 0 η₀ (t 1)
    rw [show η₀ = finVecToSpikeTrain t x₀ from rfl,
      dampedPartialSum_zero_finVecToSpikeTrain ht x₀ 1, hfilt1,
      Finset.sum_pair (by decide : (0 : Fin 12) ≠ 1)] at h1
    norm_num [x₀] at h1; exact h1
  have hd₁_eq : alexiewiczNorm 0 Δη₁ = 1 := le_antisymm hd₁_le hd₁_ge
  have hx₁_eq : alexiewiczNorm 0 η₁ = 1 := le_antisymm hx₁_le hx₁_ge
  have hη₀_eq : alexiewiczNorm 0 η₀ = 2 := le_antisymm
    (by rw [hsum]; linarith [alexiewiczNorm_add_le 0 Δη₁ η₁]) hη₀_ge
  exact ⟨hisInt x₀ ![1, 1, -1, -2, 1, 1, -1, 1, 1, -1, -1,
    -2] (fun i ↦ by fin_cases i <;> norm_num [x₀]),
    hisInt d₁ ![0, 1, 0, -2, 1, 1, 0, 0, 0, 0, 0, -2] (fun i ↦ by fin_cases i <;> norm_num [d₁]),
    hisInt x₁ ![1, 0, -1, 0, 0, 0, -1, 1, 1, -1, -1, 0] (fun i ↦ by fin_cases i <;> norm_num [x₁]),
    hη₀_eq, hd₁_eq, hx₁_eq, hsum⟩

end Papers.arxiv_2305_05772
