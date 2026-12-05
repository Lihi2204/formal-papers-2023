module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longguang Li, "On the Low-SNR Asymptotic
   Capacity of Two Types of Optical Wireless Channels under Average-Intensity Constraints",
   arXiv:2310.15756 (v1), https://arxiv.org/abs/2310.15756v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_15756/README.md.
-/

public import Papers.arxiv_2310_15756.ChannelModel
public import Papers.arxiv_2310_15756.PoissonAsymptotics
public import Papers.arxiv_2310_15756.PoissonUpper

import Papers.arxiv_2310_15756.ErrataAndWitnesses
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Binary-Input Fano Lower Bound and Low-SNR Capacity for the Poisson Optical Channel

Formalizes the binary-input data-processing and Fano capacity lower bound for the discrete-time
Poisson optical intensity channel with dark current $\lambda > 0$ under an average-intensity
constraint $\mathcal{E} > 0$, together with the low-SNR asymptotic capacity theorem, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2310_15756.poissonLowerThresholdReal`,
  `Papers.arxiv_2310_15756.poissonLowerThreshold`,
  `Papers.arxiv_2310_15756.poissonLowerErrorProb`: real and integer MAP likelihood-ratio decision
  thresholds $\eta'(\mathcal{E})$ and $\eta(\mathcal{E}) = \lfloor \eta'(\mathcal{E}) \rfloor_+$
  and the resulting binary MAP error probability $P_e(\mathcal{E})$.
- `Papers.arxiv_2310_15756.tendsto_poissonLowerThresholdReal_div`,
  `Papers.arxiv_2310_15756.eventually_poissonLower_params`: threshold ratio asymptotics
  $\eta'(\mathcal{E}) / \eta_0(\mathcal{E}) \to 1 / a_{\mathrm{P}}$ and eventual admissibility and
  ordering of the binary-input and threshold parameters as $\mathcal{E} \to 0^+$.
- `Papers.arxiv_2310_15756.poissonChernoffExp`,
  `Papers.arxiv_2310_15756.antitoneOn_poissonChernoffExp`,
  `Papers.arxiv_2310_15756.eventually_poissonLowerErrorProb_le`: Poisson Chernoff tail exponent,
  antitone monotonicity above the rate, and exponential error-probability upper bound proved via
  `repaired_poisson_lower_tail_bound`.
- `Papers.arxiv_2310_15756.tendsto_binEntropy_poissonLowerErrorProb_div`,
  `Papers.arxiv_2310_15756.le_liminf_binEntropy_poissonLowerPrior_div`: vanishing scaled binary
  error entropy and `liminf` lower bound on the scaled binary input entropy.
- `Papers.arxiv_2310_15756.le_liminf_poissonChannelCapacity_div_of_gt`,
  `Papers.arxiv_2310_15756.le_liminf_poissonChannelCapacity_div`,
  `Papers.arxiv_2310_15756.poissonChannelCapacity_tendsto`: low-SNR `liminf` capacity lower
  bounds and convergence $\mathsf{C}_{\mathrm{P}}(\lambda, \mathcal{E}) /
  (\mathcal{E} \log\log(1/\mathcal{E})) \to 1$ as $\mathcal{E} \to 0^+$.

## Source correspondence

- `TwoOpticalChannels.tex` (`arXiv:2310.15756v1`):
  - Section 3.2.2, eqs. `eq:eta0value`–`eq:mmm235`, using the repaired
    lower-tail Chernoff substitution (`repaired_poisson_lower_tail_bound` in
    `ErrataAndWitnesses.lean`) in place of eq. `eq:mm444`:
    `poissonLowerThresholdReal`, `poissonLowerThreshold`, `poissonLowerErrorProb`,
    `tendsto_poissonLowerThresholdReal_div`, `eventually_poissonLower_params`,
    `eventually_poissonLowerErrorProb_le`, `tendsto_binEntropy_poissonLowerErrorProb_div`,
    `le_liminf_binEntropy_poissonLowerPrior_div`, `le_liminf_poissonChannelCapacity_div_of_gt`.
  - Section 3.2, eq. `eq:122`: `le_liminf_poissonChannelCapacity_div`.
  - Section 3.2, Theorem 2: `poissonChannelCapacity_tendsto`.

## Formalization Notes

See `README.md#formalization-notes` for details on the repaired lower-tail Chernoff
substitution in Section 3.2.2 of `arXiv:2310.15756v1`.
-/

@[expose] public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2310_15756

/-! ### Binary input, MAP decision threshold, and admissibility -/

section ThresholdAndAdmissibility

/-- Real MAP likelihood-ratio decision threshold `η'` for the binary-input Poisson channel. -/
def poissonLowerThresholdReal (lam aP E : ℝ) : ℝ :=
  (poissonLowerEta0 lam aP E + Real.log ((poissonLowerEta0 lam aP E - E) / E)) /
    Real.log (1 + poissonLowerEta0 lam aP E / lam)

/-- Definitional unfolding of `poissonLowerThresholdReal`. -/
theorem poissonLowerThresholdReal_def (lam aP E : ℝ) :
    poissonLowerThresholdReal lam aP E =
      (poissonLowerEta0 lam aP E + Real.log ((poissonLowerEta0 lam aP E - E) / E)) /
        Real.log (1 + poissonLowerEta0 lam aP E / lam) :=
  rfl

/-- Integer MAP decision threshold `η = ⌊poissonLowerThresholdReal lam aP E⌋₊`. -/
def poissonLowerThreshold (lam aP E : ℝ) : ℕ :=
  Nat.floor (poissonLowerThresholdReal lam aP E)

/-- Definitional unfolding of `poissonLowerThreshold`. -/
theorem poissonLowerThreshold_def (lam aP E : ℝ) :
    poissonLowerThreshold lam aP E = Nat.floor (poissonLowerThresholdReal lam aP E) :=
  rfl

/-- Binary MAP error probability `P_e` for the binary-input Poisson optical intensity channel. -/
def poissonLowerErrorProb (lam aP E : ℝ) : ℝ :=
  (1 - E / poissonLowerEta0 lam aP E) *
      (poissonOpticalKernel lam 0).real {y : ℕ | poissonLowerThreshold lam aP E ≤ y} +
    (E / poissonLowerEta0 lam aP E) *
      (poissonOpticalKernel lam (poissonLowerEta0 lam aP E)).real
        {y : ℕ | poissonLowerThreshold lam aP E ≤ y}ᶜ

/-- Definitional unfolding of `poissonLowerErrorProb`. -/
theorem poissonLowerErrorProb_def (lam aP E : ℝ) :
    poissonLowerErrorProb lam aP E =
      (1 - E / poissonLowerEta0 lam aP E) *
          (poissonOpticalKernel lam 0).real {y : ℕ | poissonLowerThreshold lam aP E ≤ y} +
        (E / poissonLowerEta0 lam aP E) *
          (poissonOpticalKernel lam (poissonLowerEta0 lam aP E)).real
            {y : ℕ | poissonLowerThreshold lam aP E ≤ y}ᶜ :=
  rfl

/-- For `1 ≤ η`, the complement `{y : ℕ | η ≤ y}ᶜ` equals `{y : ℕ | (y : ℝ) ≤ (η : ℝ) - 1}`. -/
theorem compl_setOf_le_eq_setOf_real_le {η : ℕ} (hη : 1 ≤ η) :
    ({y : ℕ | η ≤ y} : Set ℕ)ᶜ = {y : ℕ | (y : ℝ) ≤ (η : ℝ) - 1} := by
  ext y
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  constructor
  · intro hy
    have hy1 : (y : ℝ) ≤ ((η - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_sub_one_of_lt hy
    rwa [Nat.cast_sub hη, Nat.cast_one] at hy1
  · intro hy
    have hy1 : (y : ℝ) < η := by linarith
    exact_mod_cast hy1

private lemma tendsto_log_inv_nhdsGT_zero :
    Tendsto (fun E : ℝ ↦ Real.log (1 / E)) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun E : ℝ ↦ (1 : ℝ) / E) (𝓝[>] 0) atTop := by
    simpa only [one_div] using
      (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop)
  exact Real.tendsto_log_atTop.comp hinv

private lemma tendsto_log_log_inv_nhdsGT_zero :
    Tendsto (fun E : ℝ ↦ Real.log (Real.log (1 / E))) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_inv_nhdsGT_zero

private lemma tendsto_log_div_log_one_add {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun u : ℝ ↦ Real.log (u / lam) / Real.log (1 + u / lam)) atTop (𝓝 1) := by
  have hlog_top : Tendsto (fun u : ℝ ↦ Real.log (u / lam)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hlam)
  have h_ev : ∀ᶠ u : ℝ in atTop,
      1 / (1 + Real.log 2 / Real.log (u / lam)) ≤ Real.log (u / lam) / Real.log (1 + u / lam) ∧
      Real.log (u / lam) / Real.log (1 + u / lam) ≤ 1 := by
    filter_upwards [eventually_gt_atTop lam, hlog_top.eventually_gt_atTop 0] with u hu hlog_pos
    have hu_pos : 0 < u := hlam.trans hu
    have hdiv_pos : 0 < u / lam := div_pos hu_pos hlam
    have h1_lt : 1 < u / lam := (one_lt_div hlam).mpr hu
    have hle1 : Real.log (u / lam) ≤ Real.log (1 + u / lam) :=
      Real.log_le_log hdiv_pos (by linarith)
    have hle2 : Real.log (1 + u / lam) ≤ Real.log (u / lam) + Real.log 2 := by
      rw [← Real.log_mul hdiv_pos.ne' (by norm_num)]
      exact Real.log_le_log (by positivity) (by linarith)
    have hlog1_pos : 0 < Real.log (1 + u / lam) := lt_of_lt_of_le hlog_pos hle1
    have hden_pos : 0 < Real.log (u / lam) + Real.log 2 :=
      add_pos hlog_pos (Real.log_pos (by norm_num))
    constructor
    · have hid : 1 / (1 + Real.log 2 / Real.log (u / lam)) =
          Real.log (u / lam) / (Real.log (u / lam) + Real.log 2) := by
        field_simp [hlog_pos.ne', hden_pos.ne']
      rw [hid]
      exact div_le_div_of_nonneg_left hlog_pos.le hlog1_pos hle2
    · exact (div_le_one hlog1_pos).mpr hle1
  have hlow : Tendsto (fun u : ℝ ↦ 1 / (1 + Real.log 2 / Real.log (u / lam))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun u : ℝ ↦ (1 : ℝ) + Real.log 2 / Real.log (u / lam)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_top)
    rw [add_zero] at h1
    have hinv := h1.inv₀ one_ne_zero
    rw [inv_one] at hinv
    exact hinv.congr fun u ↦ (one_div _).symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)

private lemma tendsto_log_sub_div_mul_log {lam aP : ℝ} (hlam : 0 < lam) (haP : 1 < aP) :
    Tendsto (fun E : ℝ ↦ Real.log (poissonLowerEta0 lam aP E - E) /
      (poissonLowerEta0 lam aP E * Real.log (1 + poissonLowerEta0 lam aP E / lam)))
      (𝓝[>] 0) (𝓝 0) := by
  have h_eta_top : Tendsto (poissonLowerEta0 lam aP) (𝓝[>] 0) atTop :=
    tendsto_poissonLowerEta0_atTop hlam haP
  have h_ev : ∀ᶠ E : ℝ in 𝓝[>] 0,
      0 ≤ Real.log (poissonLowerEta0 lam aP E - E) /
        (poissonLowerEta0 lam aP E * Real.log (1 + poissonLowerEta0 lam aP E / lam)) ∧
      Real.log (poissonLowerEta0 lam aP E - E) /
        (poissonLowerEta0 lam aP E * Real.log (1 + poissonLowerEta0 lam aP E / lam)) ≤
        Real.log (poissonLowerEta0 lam aP E) / poissonLowerEta0 lam aP E := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
      h_eta_top.eventually_gt_atTop (max 2 (lam * (Real.exp 1 - 1)))] with E hE0 hE1 hη
    have hE_pos : 0 < E := hE0
    have hE_lt : E < 1 := hE1
    set η₀ : ℝ := poissonLowerEta0 lam aP E
    have hη2 : 2 < η₀ := lt_of_le_of_lt (le_max_left _ _) hη
    have hη_exp : lam * (Real.exp 1 - 1) < η₀ := lt_of_le_of_lt (le_max_right _ _) hη
    have hη_pos : 0 < η₀ := by linarith
    have hsub_ge1 : 1 ≤ η₀ - E := by linarith
    have hlog_sub_nn : 0 ≤ Real.log (η₀ - E) := Real.log_nonneg hsub_ge1
    have hlog_sub_le : Real.log (η₀ - E) ≤ Real.log η₀ :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog_one_add_ge1 : 1 ≤ Real.log (1 + η₀ / lam) := by
      have h1 : Real.exp 1 - 1 ≤ η₀ / lam := (le_div_iff₀' hlam).mpr hη_exp.le
      have hexp1 : Real.exp 1 ≤ 1 + η₀ / lam := by linarith
      have h2 := Real.log_le_log (Real.exp_pos 1) hexp1
      rwa [Real.log_exp] at h2
    have hden_pos : 0 < η₀ * Real.log (1 + η₀ / lam) := by positivity
    refine ⟨div_nonneg hlog_sub_nn hden_pos.le, ?_⟩
    exact div_le_div₀ (hlog_sub_nn.trans hlog_sub_le) hlog_sub_le hη_pos
      (le_mul_of_one_le_right hη_pos.le hlog_one_add_ge1)
  have htend_rhs : Tendsto (fun E : ℝ ↦ Real.log (poissonLowerEta0 lam aP E) /
      poissonLowerEta0 lam aP E) (𝓝[>] 0) (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h_eta_top
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)

/-- First-order ratio asymptotics `η'(E) / η₀(E) → 1 / aP` as `E → 0⁺`. -/
theorem tendsto_poissonLowerThresholdReal_div {lam aP : ℝ} (hlam : 0 < lam) (haP : 1 < aP) :
    Tendsto (fun E ↦ poissonLowerThresholdReal lam aP E / poissonLowerEta0 lam aP E)
      (𝓝[>] 0) (𝓝 (1 / aP)) := by
  have haP_pos : 0 < aP := zero_lt_one.trans haP
  have h_eta_top : Tendsto (poissonLowerEta0 lam aP) (𝓝[>] 0) atTop :=
    tendsto_poissonLowerEta0_atTop hlam haP
  have hlog_one_add_top :
      Tendsto (fun E : ℝ ↦ Real.log (1 + poissonLowerEta0 lam aP E / lam)) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun E : ℝ ↦ 1 + poissonLowerEta0 lam aP E / lam) (𝓝[>] 0) atTop := by
      simpa only [add_comm] using
        (h_eta_top.atTop_div_const hlam).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    exact Real.tendsto_log_atTop.comp h1
  have ht1 : Tendsto (fun E : ℝ ↦ 1 / Real.log (1 + poissonLowerEta0 lam aP E / lam))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_one_add_top
  have ht2 : Tendsto (fun E : ℝ ↦
      (1 / aP) * (Real.log (poissonLowerEta0 lam aP E / lam) /
        Real.log (1 + poissonLowerEta0 lam aP E / lam))) (𝓝[>] 0) (𝓝 (1 / aP)) := by
    simpa using ((tendsto_log_div_log_one_add hlam).comp h_eta_top).const_mul (1 / aP)
  have ht3 := tendsto_log_sub_div_mul_log hlam haP
  have hsum := (ht1.add ht2).add ht3
  rw [zero_add, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    h_eta_top.eventually_gt_atTop (max lam 1)] with E hE0 hE1 hη
  have hE_pos : 0 < E := hE0
  have hE_lt : E < 1 := hE1
  set η₀ : ℝ := poissonLowerEta0 lam aP E
  have hη_lam : lam < η₀ := lt_of_le_of_lt (le_max_left _ _) hη
  have hη_1 : 1 < η₀ := lt_of_le_of_lt (le_max_right _ _) hη
  have hη_pos : 0 < η₀ := zero_lt_one.trans hη_1
  have hsub_pos : 0 < η₀ - E := by linarith
  have hlog_pos : 0 < Real.log (1 + η₀ / lam) :=
    Real.log_pos (by linarith [div_pos hη_pos hlam])
  have hspec : η₀ * Real.log (η₀ / lam) = aP * Real.log (1 / E) :=
    (poissonLowerEta0_spec hlam haP_pos hE_pos hE_lt).2
  have hlog_E : Real.log (1 / E) = (1 / aP) * (η₀ * Real.log (η₀ / lam)) := by
    field_simp [haP_pos.ne']
    linarith
  have hlog_split : Real.log ((η₀ - E) / E) = Real.log (1 / E) + Real.log (η₀ - E) := by
    rw [show (η₀ - E) / E = (1 / E) * (η₀ - E) from by ring]
    exact Real.log_mul (one_div_pos.mpr hE_pos).ne' hsub_pos.ne'
  rw [poissonLowerThresholdReal_def]
  change 1 / Real.log (1 + η₀ / lam) +
      1 / aP * (Real.log (η₀ / lam) / Real.log (1 + η₀ / lam)) +
      Real.log (η₀ - E) / (η₀ * Real.log (1 + η₀ / lam)) =
    (η₀ + Real.log ((η₀ - E) / E)) / Real.log (1 + η₀ / lam) / η₀
  rw [hlog_split, hlog_E]
  field_simp [hη_pos.ne', hlog_pos.ne', haP_pos.ne']
  ring

/-- As `E → 0⁺`, `poissonLowerThresholdReal lam aP E → +∞`. -/
theorem tendsto_poissonLowerThresholdReal_atTop {lam aP : ℝ} (hlam : 0 < lam) (haP : 1 < aP) :
    Tendsto (poissonLowerThresholdReal lam aP) (𝓝[>] 0) atTop := by
  have h_eta_top : Tendsto (poissonLowerEta0 lam aP) (𝓝[>] 0) atTop :=
    tendsto_poissonLowerEta0_atTop hlam haP
  have hprod : Tendsto (fun E : ℝ ↦
      (poissonLowerThresholdReal lam aP E / poissonLowerEta0 lam aP E) *
        poissonLowerEta0 lam aP E) (𝓝[>] 0) atTop :=
    Filter.Tendsto.pos_mul_atTop (one_div_pos.mpr (zero_lt_one.trans haP))
      (tendsto_poissonLowerThresholdReal_div hlam haP) h_eta_top
  refine hprod.congr' ?_
  filter_upwards [h_eta_top.eventually_gt_atTop 0] with E hη
  exact div_mul_cancel₀ _ hη.ne'

/-- Eventually as `E → 0⁺`, the binary-input parameters `p = E / η₀(E)`, `x₀ = η₀(E)`, and MAP
thresholds `η'(E)` and `η(E)` satisfy `0 < E / η₀(E) < 1`, `0 < η₀(E)`, admissibility of
`binaryInputMeasure (E / η₀(E)) (η₀(E))` under budget `E`, and
`lam + 1 < η'(E) - 1 < (η(E) : ℝ) ≤ η'(E) < lam + η₀(E)`. -/
theorem eventually_poissonLower_params {lam aP : ℝ} (hlam : 0 < lam) (haP : 1 < aP) :
    ∀ᶠ E in 𝓝[>] 0,
      0 < E / poissonLowerEta0 lam aP E ∧
      E / poissonLowerEta0 lam aP E < 1 ∧
      0 < poissonLowerEta0 lam aP E ∧
      IsAdmissibleInput E
        (binaryInputMeasure (E / poissonLowerEta0 lam aP E) (poissonLowerEta0 lam aP E)) ∧
      lam + 1 < poissonLowerThresholdReal lam aP E - 1 ∧
      poissonLowerThresholdReal lam aP E - 1 < (poissonLowerThreshold lam aP E : ℝ) ∧
      (poissonLowerThreshold lam aP E : ℝ) ≤ poissonLowerThresholdReal lam aP E ∧
      poissonLowerThresholdReal lam aP E < lam + poissonLowerEta0 lam aP E := by
  have haP_pos : 0 < aP := zero_lt_one.trans haP
  have h1aP_lt : 1 / aP < 1 := (div_lt_one haP_pos).mpr haP
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    (tendsto_poissonLowerEta0_atTop hlam haP).eventually_gt_atTop 1,
    (tendsto_poissonLowerThresholdReal_atTop hlam haP).eventually_gt_atTop (lam + 2),
    (tendsto_poissonLowerThresholdReal_div hlam haP).eventually_lt_const h1aP_lt]
    with E hE0 hE1 hη₀ hη' hratio
  have hE_pos : 0 < E := hE0
  have hE_lt : E < 1 := hE1
  set η₀ : ℝ := poissonLowerEta0 lam aP E
  set η' : ℝ := poissonLowerThresholdReal lam aP E
  set η : ℕ := poissonLowerThreshold lam aP E
  have hη₀_pos : 0 < η₀ := zero_lt_one.trans hη₀
  have hp0 : 0 < E / η₀ := div_pos hE_pos hη₀_pos
  have hp1 : E / η₀ < 1 := (div_lt_one hη₀_pos).mpr (hE_lt.trans hη₀)
  have hmean : (E / η₀) * η₀ ≤ E := (div_mul_cancel₀ E hη₀_pos.ne').le
  have hadm : IsAdmissibleInput E (binaryInputMeasure (E / η₀) η₀) :=
    isAdmissibleInput_binaryInputMeasure hp0.le hp1.le hη₀_pos.le hmean
  have hη'_nonneg : 0 ≤ η' := by linarith
  have hfloor_lt : η' - 1 < (η : ℝ) := by
    dsimp only [η]
    rw [poissonLowerThreshold_def]
    exact Nat.sub_one_lt_floor η'
  have hfloor_le : (η : ℝ) ≤ η' := by
    dsimp only [η]
    rw [poissonLowerThreshold_def]
    exact Nat.floor_le hη'_nonneg
  have hη'_lt_η₀ : η' < η₀ := (div_lt_one hη₀_pos).mp hratio
  exact ⟨hp0, hp1, hη₀_pos, hadm, by linarith, hfloor_lt, hfloor_le, by linarith⟩

end ThresholdAndAdmissibility

/-! ### Repaired Chernoff error-probability and binary entropy asymptotics -/

section ErrorProbAndEntropy

/-- Poisson Chernoff tail exponent `g(rho, ξ) = -ξ * Real.log (ξ / rho) + ξ - rho`. -/
def poissonChernoffExp (rho ξ : ℝ) : ℝ :=
  -ξ * Real.log (ξ / rho) + ξ - rho

/-- Definitional unfolding of `poissonChernoffExp`. -/
theorem poissonChernoffExp_def (rho ξ : ℝ) :
    poissonChernoffExp rho ξ = -ξ * Real.log (ξ / rho) + ξ - rho :=
  rfl

/-- For `0 < rho`, `poissonChernoffExp rho` is monotone decreasing on `[rho, ∞)`. -/
theorem antitoneOn_poissonChernoffExp {rho : ℝ} (hrho : 0 < rho) :
    AntitoneOn (poissonChernoffExp rho) (Set.Ici rho) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · rw [Set.mem_Ici] at hξ₁ hξ₂
    set g' : ℝ → ℝ := fun ξ ↦ -Real.log (ξ / rho)
    have hg_deriv : ∀ ξ : ℝ, 0 < ξ → HasDerivAt (poissonChernoffExp rho) (g' ξ) ξ := by
      intro ξ hξ
      have hdiv : HasDerivAt (fun t : ℝ ↦ t / rho) (1 / rho) ξ :=
        (hasDerivAt_id ξ).div_const rho
      have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t / rho)) (1 / ξ) ξ := by
        convert hdiv.log (div_pos hξ hrho).ne' using 1
        field_simp [hξ.ne', hrho.ne']
      have hmul : HasDerivAt (fun t : ℝ ↦ -t * Real.log (t / rho))
          ((-1) * Real.log (ξ / rho) + (-ξ) * (1 / ξ)) ξ :=
        (hasDerivAt_id ξ).neg.mul hlog
      have hadd := hmul.add ((hasDerivAt_id ξ).sub_const rho)
      have hder : (-1 * Real.log (ξ / rho) + -ξ * (1 / ξ)) + 1 = g' ξ := by
        dsimp only [g']
        field_simp [hξ.ne']
        ring
      rw [← hder]
      refine hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only [Pi.add_apply, id_eq, poissonChernoffExp]
      ring
    have hcont : ContinuousOn (poissonChernoffExp rho) (Set.Icc ξ₁ ξ₂) :=
      fun ξ hξ ↦ (hg_deriv ξ (hrho.trans_le (hξ₁.trans hξ.1))).continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (poissonChernoffExp rho) g' hlt hcont
      (fun ξ hξ ↦ hg_deriv ξ (hrho.trans_le (hξ₁.trans hξ.1.le)))
    have hc_gt : rho < c := hξ₁.trans_lt hc_mem.1
    have hlog_pos : 0 < Real.log (c / rho) := Real.log_pos ((one_lt_div hrho).mpr hc_gt)
    have hg'c : g' c < 0 := by dsimp only [g']; linarith
    have hsub_neg : poissonChernoffExp rho ξ₂ - poissonChernoffExp rho ξ₁ < 0 := by
      have h1 : (poissonChernoffExp rho ξ₂ - poissonChernoffExp rho ξ₁) / (ξ₂ - ξ₁) < 0 :=
        hc_eq.symm ▸ hg'c
      exact (div_neg_iff.mp h1).elim
        (fun h ↦ absurd h.2 (not_lt_of_gt (sub_pos.mpr hlt))) (fun h ↦ h.1)
    linarith

private lemma poissonLowerErrorProb_eq_poissonMeasure (lam aP E : ℝ) :
    poissonLowerErrorProb lam aP E =
      (1 - E / poissonLowerEta0 lam aP E) *
          (poissonMeasure lam.toNNReal).real {y : ℕ | poissonLowerThreshold lam aP E ≤ y} +
        (E / poissonLowerEta0 lam aP E) *
          (poissonMeasure (lam + poissonLowerEta0 lam aP E).toNNReal).real
            {y : ℕ | y < poissonLowerThreshold lam aP E} := by
  rw [poissonLowerErrorProb_def, poissonOpticalKernel_apply, poissonOpticalKernel_apply, add_zero]
  have hcompl :
      ({y : ℕ | poissonLowerThreshold lam aP E ≤ y} : Set ℕ)ᶜ =
        {y : ℕ | y < poissonLowerThreshold lam aP E} := by
    ext y
    simp
  rw [hcompl]

private lemma upper_tail_term_le {lam p η' : ℝ} {η : ℕ} (hlam : 0 < lam)
    (hp0 : 0 < p) (hlam_lt : lam < η' - 1) (hη'_lt : η' - 1 < (η : ℝ)) :
    (1 - p) * (poissonMeasure lam.toNNReal).real {y : ℕ | η ≤ y} ≤
      Real.exp (poissonChernoffExp lam (η' - 1)) := by
  have hset : ({y : ℕ | η ≤ y} : Set ℕ) = {y : ℕ | (η : ℝ) ≤ (y : ℝ)} := by
    ext y
    simp
  have hchernoff : (poissonMeasure lam.toNNReal).real {y : ℕ | η ≤ y} ≤
      Real.exp (poissonChernoffExp lam (η : ℝ)) := by
    rw [hset, poissonChernoffExp_def]
    exact poissonMeasure_real_ge_le hlam (hlam_lt.trans hη'_lt)
  have hmono : Real.exp (poissonChernoffExp lam (η : ℝ)) ≤
      Real.exp (poissonChernoffExp lam (η' - 1)) := by
    rw [Real.exp_le_exp]
    exact antitoneOn_poissonChernoffExp hlam hlam_lt.le (hlam_lt.trans hη'_lt).le hη'_lt.le
  have h1p : 1 - p ≤ 1 := by linarith
  calc
    (1 - p) * (poissonMeasure lam.toNNReal).real {y : ℕ | η ≤ y}
      ≤ 1 * (poissonMeasure lam.toNNReal).real {y : ℕ | η ≤ y} :=
          mul_le_mul_of_nonneg_right h1p measureReal_nonneg
    _ = (poissonMeasure lam.toNNReal).real {y : ℕ | η ≤ y} := one_mul _
    _ ≤ Real.exp (poissonChernoffExp lam (η' - 1)) := hchernoff.trans hmono

private lemma exp_poissonChernoffExp_lam_eq {lam aP E : ℝ} (hlam : 0 < lam)
    (hE : 0 < E) (hη₀_gt : E < poissonLowerEta0 lam aP E)
    (hη'_gt : 1 < poissonLowerThresholdReal lam aP E) :
    Real.exp (poissonChernoffExp lam (poissonLowerThresholdReal lam aP E - 1)) =
      E * ((lam + poissonLowerEta0 lam aP E) / (lam * (poissonLowerEta0 lam aP E - E))) *
        Real.exp (poissonChernoffExp (lam + poissonLowerEta0 lam aP E)
          (poissonLowerThresholdReal lam aP E - 1)) := by
  set η₀ : ℝ := poissonLowerEta0 lam aP E
  set η' : ℝ := poissonLowerThresholdReal lam aP E
  have hη₀_pos : 0 < η₀ := hE.trans hη₀_gt
  have hsub_pos : 0 < η₀ - E := sub_pos.mpr hη₀_gt
  have hη'_pos : 0 < η' - 1 := sub_pos.mpr hη'_gt
  have hlam_η₀_pos : 0 < lam + η₀ := add_pos hlam hη₀_pos
  have h1_div_eq : 1 + η₀ / lam = (lam + η₀) / lam := by field_simp [hlam.ne']
  have hlog_1_pos : 0 < Real.log (1 + η₀ / lam) :=
    Real.log_pos (by linarith [div_pos hη₀_pos hlam])
  have hη'_eq : (η' - 1) * Real.log (1 + η₀ / lam) =
      η₀ + Real.log ((η₀ - E) / E) - Real.log (1 + η₀ / lam) := by
    have h1 : η' * Real.log (1 + η₀ / lam) = η₀ + Real.log ((η₀ - E) / E) := by
      dsimp only [η', η₀]
      rw [poissonLowerThresholdReal_def]
      exact div_mul_cancel₀ _ hlog_1_pos.ne'
    linarith
  have hdiv_prod : (η' - 1) / lam = (1 + η₀ / lam) * ((η' - 1) / (lam + η₀)) := by
    rw [h1_div_eq]
    field_simp [hlam.ne', hlam_η₀_pos.ne']
  have hlog_lam : Real.log ((η' - 1) / lam) =
      Real.log (1 + η₀ / lam) + Real.log ((η' - 1) / (lam + η₀)) := by
    rw [hdiv_prod]
    exact Real.log_mul (by positivity) (div_pos hη'_pos hlam_η₀_pos).ne'
  have hlog_ratio1 : Real.log ((η₀ - E) / E) = Real.log (η₀ - E) - Real.log E :=
    Real.log_div hsub_pos.ne' hE.ne'
  have hlog_ratio2 : Real.log (1 + η₀ / lam) = Real.log (lam + η₀) - Real.log lam := by
    rw [h1_div_eq]
    exact Real.log_div hlam_η₀_pos.ne' hlam.ne'
  have hlog_pref : -Real.log ((η₀ - E) / E) + Real.log (1 + η₀ / lam) =
      Real.log E + Real.log ((lam + η₀) / (lam * (η₀ - E))) := by
    rw [hlog_ratio1, hlog_ratio2, Real.log_div hlam_η₀_pos.ne' (mul_pos hlam hsub_pos).ne',
      Real.log_mul hlam.ne' hsub_pos.ne']
    ring
  have hexp_eq : poissonChernoffExp lam (η' - 1) =
      Real.log E + Real.log ((lam + η₀) / (lam * (η₀ - E))) +
        poissonChernoffExp (lam + η₀) (η' - 1) := by
    rw [poissonChernoffExp_def, poissonChernoffExp_def, hlog_lam]
    have hsplit : -(η' - 1) * (Real.log (1 + η₀ / lam) + Real.log ((η' - 1) / (lam + η₀))) +
        (η' - 1) - lam =
        (-(η' - 1) * Real.log ((η' - 1) / (lam + η₀)) + (η' - 1) - (lam + η₀)) +
          (η₀ - (η' - 1) * Real.log (1 + η₀ / lam)) := by
      ring
    rw [hsplit, hη'_eq]
    linarith
  rw [hexp_eq, Real.exp_add, Real.exp_add, Real.exp_log hE,
    Real.exp_log (div_pos hlam_η₀_pos (mul_pos hlam hsub_pos))]

private lemma deltaP_pos {aP : ℝ} (haP : 1 < aP) :
    0 < 1 - (1 + Real.log aP) / aP := by
  have haP_pos : 0 < aP := zero_lt_one.trans haP
  have hlog : Real.log aP < aP - 1 := Real.log_lt_sub_one_of_pos haP_pos haP.ne'
  rw [sub_pos, div_lt_one haP_pos]
  linarith

private lemma tendsto_poissonChernoffExp_div_eta0 {lam aP : ℝ} (hlam : 0 < lam) (haP : 1 < aP) :
    Tendsto (fun E ↦ poissonChernoffExp (lam + poissonLowerEta0 lam aP E)
        (poissonLowerThresholdReal lam aP E - 1) / poissonLowerEta0 lam aP E)
      (𝓝[>] 0) (𝓝 (-(1 - (1 + Real.log aP) / aP))) := by
  have haP_pos : 0 < aP := zero_lt_one.trans haP
  have h_eta_top : Tendsto (poissonLowerEta0 lam aP) (𝓝[>] 0) atTop :=
    tendsto_poissonLowerEta0_atTop hlam haP
  have h_inv_eta : Tendsto (fun E : ℝ ↦ 1 / poissonLowerEta0 lam aP E) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop h_eta_top
  have h_lam_eta : Tendsto (fun E : ℝ ↦ lam / poissonLowerEta0 lam aP E) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop h_eta_top
  have h_num : Tendsto (fun E : ℝ ↦
      (poissonLowerThresholdReal lam aP E - 1) / poissonLowerEta0 lam aP E)
      (𝓝[>] 0) (𝓝 (1 / aP)) := by
    have hsub := (tendsto_poissonLowerThresholdReal_div hlam haP).sub h_inv_eta
    rw [sub_zero] at hsub
    exact hsub.congr fun E ↦ (sub_div _ _ _).symm
  have h_den : Tendsto (fun E : ℝ ↦ lam / poissonLowerEta0 lam aP E + 1) (𝓝[>] 0) (𝓝 1) := by
    simpa using h_lam_eta.add (tendsto_const_nhds (x := (1 : ℝ)))
  have h_arg : Tendsto (fun E : ℝ ↦
      ((poissonLowerThresholdReal lam aP E - 1) / poissonLowerEta0 lam aP E) /
        (lam / poissonLowerEta0 lam aP E + 1)) (𝓝[>] 0) (𝓝 (1 / aP)) := by
    have hdiv := h_num.div h_den one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  have h_log : Tendsto (fun E : ℝ ↦
      Real.log (((poissonLowerThresholdReal lam aP E - 1) / poissonLowerEta0 lam aP E) /
        (lam / poissonLowerEta0 lam aP E + 1))) (𝓝[>] 0) (𝓝 (Real.log (1 / aP))) :=
    (Real.continuousAt_log (one_div_pos.mpr haP_pos).ne').tendsto.comp h_arg
  have h_full : Tendsto (fun E : ℝ ↦
      ((poissonLowerThresholdReal lam aP E - 1) / poissonLowerEta0 lam aP E) *
        (1 - Real.log (((poissonLowerThresholdReal lam aP E - 1) / poissonLowerEta0 lam aP E) /
          (lam / poissonLowerEta0 lam aP E + 1))) -
        1 - lam / poissonLowerEta0 lam aP E)
      (𝓝[>] 0) (𝓝 ((1 / aP) * (1 - Real.log (1 / aP)) - 1 - 0)) :=
    ((h_num.mul (tendsto_const_nhds.sub h_log)).sub tendsto_const_nhds).sub h_lam_eta
  have hlim_eq : (1 / aP) * (1 - Real.log (1 / aP)) - 1 - 0 = -(1 - (1 + Real.log aP) / aP) := by
    rw [one_div, Real.log_inv]
    ring
  rw [hlim_eq] at h_full
  refine h_full.congr' ?_
  filter_upwards [h_eta_top.eventually_gt_atTop 0] with E hη₀
  set η₀ : ℝ := poissonLowerEta0 lam aP E
  set η' : ℝ := poissonLowerThresholdReal lam aP E
  have harg_eq : ((η' - 1) / η₀) / (lam / η₀ + 1) = (η' - 1) / (lam + η₀) := by
    field_simp [hη₀.ne', (add_pos hlam hη₀).ne']
  rw [poissonChernoffExp_def, harg_eq]
  field_simp [hη₀.ne']
  ring

/-- Eventually as `E → 0⁺`, the binary MAP error probability `poissonLowerErrorProb lam aP E` is
bounded above by
`C * E * Real.exp (-((1 - (1 + Real.log aP) / aP) / 2) * poissonLowerEta0 lam aP E)`
for some `C > 0`. -/
theorem eventually_poissonLowerErrorProb_le {lam aP : ℝ} (hlam : 0 < lam) (haP : 1 < aP) :
    ∃ C > 0, ∀ᶠ E in 𝓝[>] 0,
      poissonLowerErrorProb lam aP E ≤
        C * E * Real.exp (-((1 - (1 + Real.log aP) / aP) / 2) * poissonLowerEta0 lam aP E) := by
  set δP : ℝ := 1 - (1 + Real.log aP) / aP
  have hδP_pos : 0 < δP := deltaP_pos haP
  refine ⟨2 / lam, div_pos two_pos hlam, ?_⟩
  have h_eta_top : Tendsto (poissonLowerEta0 lam aP) (𝓝[>] 0) atTop :=
    tendsto_poissonLowerEta0_atTop hlam haP
  have h_pref_tend : Tendsto (fun E : ℝ ↦
      (lam + poissonLowerEta0 lam aP E) / (lam * (poissonLowerEta0 lam aP E - E)) +
        1 / poissonLowerEta0 lam aP E) (𝓝[>] 0) (𝓝 (1 / lam)) := by
    have h_lam_eta : Tendsto (fun E : ℝ ↦ lam / poissonLowerEta0 lam aP E) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop h_eta_top
    have h_E_eta : Tendsto (fun E : ℝ ↦ E / poissonLowerEta0 lam aP E) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun E : ℝ ↦ (1 : ℝ) / poissonLowerEta0 lam aP E) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.div_atTop h_eta_top
      have h_ev : ∀ᶠ E : ℝ in 𝓝[>] 0,
          0 ≤ E / poissonLowerEta0 lam aP E ∧
          E / poissonLowerEta0 lam aP E ≤ 1 / poissonLowerEta0 lam aP E := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
          h_eta_top.eventually_gt_atTop 0] with E hE0 hE1 hη₀
        have hE_pos : 0 < E := hE0
        have hE_lt : E < 1 := hE1
        exact ⟨div_nonneg hE_pos.le hη₀.le, div_le_div_of_nonneg_right hE_lt.le hη₀.le⟩
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
        (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)
    have h_num : Tendsto (fun E : ℝ ↦ lam / poissonLowerEta0 lam aP E + 1) (𝓝[>] 0) (𝓝 1) := by
      simpa using h_lam_eta.add (tendsto_const_nhds (x := (1 : ℝ)))
    have h_den : Tendsto (fun E : ℝ ↦ lam * (1 - E / poissonLowerEta0 lam aP E))
        (𝓝[>] 0) (𝓝 lam) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h_E_eta).const_mul lam
    have h_inv : Tendsto (fun E : ℝ ↦ 1 / poissonLowerEta0 lam aP E) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop h_eta_top
    have h_sum := (h_num.div h_den hlam.ne').add h_inv
    rw [add_zero] at h_sum
    refine h_sum.congr' ?_
    filter_upwards [h_eta_top.eventually_gt_atTop 0] with E hη₀
    set η₀ : ℝ := poissonLowerEta0 lam aP E
    have h1 : lam + η₀ = η₀ * (lam / η₀ + 1) := by field_simp [hη₀.ne']
    have h2 : lam * (η₀ - E) = η₀ * (lam * (1 - E / η₀)) := by field_simp [hη₀.ne']
    change (lam / η₀ + 1) / (lam * (1 - E / η₀)) + 1 / η₀ = (lam + η₀) / (lam * (η₀ - E)) + 1 / η₀
    rw [h1, h2, mul_div_mul_left _ _ hη₀.ne']
  have h1lam_lt : 1 / lam < 2 / lam := div_lt_div_of_pos_right one_lt_two hlam
  have hneg_lt : -δP < -(δP / 2) := by linarith
  filter_upwards [self_mem_nhdsWithin, eventually_poissonLower_params hlam haP,
    h_pref_tend.eventually_le_const h1lam_lt,
    (tendsto_poissonChernoffExp_div_eta0 hlam haP).eventually_le_const hneg_lt]
    with E hE0 hparams hpref hexp_div
  have hE_pos : 0 < E := hE0
  rcases hparams with ⟨hp0, hp1, hη₀_pos, _, hlam1_lt, hη'_lt, hη_le, hη'_lt_sum⟩
  set η₀ : ℝ := poissonLowerEta0 lam aP E
  set η' : ℝ := poissonLowerThresholdReal lam aP E
  set η : ℕ := poissonLowerThreshold lam aP E
  have hη₀_gt_E : E < η₀ := (div_lt_one hη₀_pos).mp hp1
  have hη'_gt1 : 1 < η' := by linarith
  have hη1 : 1 ≤ η := by
    have : (1 : ℝ) < η := by linarith
    exact Nat.one_le_cast.mp this.le
  have hup : (1 - E / η₀) * (poissonMeasure lam.toNNReal).real {y : ℕ | η ≤ y} ≤
      Real.exp (poissonChernoffExp lam (η' - 1)) :=
    upper_tail_term_le hlam hp0 (by linarith) hη'_lt
  have hlow : (E / η₀) * (poissonMeasure (lam + η₀).toNNReal).real {y : ℕ | y < η} ≤
      (E / η₀) * Real.exp (poissonChernoffExp (lam + η₀) (η' - 1)) := by
    refine mul_le_mul_of_nonneg_left ?_ hp0.le
    rw [poissonChernoffExp_def]
    exact repaired_poisson_lower_tail_bound hη1 hη_le (by linarith)
  have hexp_lam := exp_poissonChernoffExp_lam_eq (aP := aP) hlam hE_pos hη₀_gt_E hη'_gt1
  change Real.exp (poissonChernoffExp lam (η' - 1)) =
    E * ((lam + η₀) / (lam * (η₀ - E))) * Real.exp (poissonChernoffExp (lam + η₀) (η' - 1))
    at hexp_lam
  have hcomb : poissonLowerErrorProb lam aP E ≤
      E * ((lam + η₀) / (lam * (η₀ - E)) + 1 / η₀) *
        Real.exp (poissonChernoffExp (lam + η₀) (η' - 1)) := by
    rw [poissonLowerErrorProb_eq_poissonMeasure]
    have halg :
        E * ((lam + η₀) / (lam * (η₀ - E))) * Real.exp (poissonChernoffExp (lam + η₀) (η' - 1)) +
          (E / η₀) * Real.exp (poissonChernoffExp (lam + η₀) (η' - 1)) =
        E * ((lam + η₀) / (lam * (η₀ - E)) + 1 / η₀) *
          Real.exp (poissonChernoffExp (lam + η₀) (η' - 1)) := by
      ring
    linarith
  have h_g_le : poissonChernoffExp (lam + η₀) (η' - 1) ≤ -(δP / 2) * η₀ :=
    (div_le_iff₀ hη₀_pos).mp hexp_div
  have hexp_g_le : Real.exp (poissonChernoffExp (lam + η₀) (η' - 1)) ≤
      Real.exp (-(δP / 2) * η₀) :=
    Real.exp_le_exp.mpr h_g_le
  have hexp_rew : Real.exp (-(δP / 2) * η₀) =
      Real.exp (-((1 - (1 + Real.log aP) / aP) / 2) * η₀) := rfl
  calc
    poissonLowerErrorProb lam aP E
      ≤ E * ((lam + η₀) / (lam * (η₀ - E)) + 1 / η₀) *
          Real.exp (poissonChernoffExp (lam + η₀) (η' - 1)) := hcomb
    _ ≤ E * (2 / lam) * Real.exp (-(δP / 2) * η₀) := by
        have h1 := mul_le_mul_of_nonneg_left hpref hE_pos.le
        exact mul_le_mul h1 hexp_g_le (Real.exp_pos _).le (mul_nonneg hE_pos.le (by positivity))
    _ = (2 / lam) * E * Real.exp (-((1 - (1 + Real.log aP) / aP) / 2) * η₀) := by
        rw [hexp_rew, mul_comm E (2 / lam)]

private lemma binEntropy_le_of_le {u M : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ M) (hM1 : M ≤ 1) :
    Real.binEntropy u ≤ M * Real.log (1 / M) + M := by
  have hu1 : u ≤ 1 := huM.trans hM1
  have h1 : Real.binEntropy u ≤ Real.negMulLog u + u := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have h2 := Real.negMulLog_le_one_sub_self (sub_nonneg.mpr hu1)
    linarith
  have hmono : Real.negMulLog u + u ≤ Real.negMulLog M + M := by
    rcases huM.eq_or_lt with rfl | hlt
    · exact le_rfl
    · set f : ℝ → ℝ := fun x ↦ Real.negMulLog x + x
      set f' : ℝ → ℝ := fun x ↦ -Real.log x
      have hf_deriv : ∀ x : ℝ, x ∈ Set.Ioo 0 1 → HasDerivAt f (f' x) x := by
        intro x hx
        have hd := (Real.hasDerivAt_negMulLog hx.1.ne').add (hasDerivAt_id x)
        have hder : (-Real.log x - 1) + 1 = f' x := by dsimp only [f']; ring
        rwa [hder] at hd
      have hf_cont : ContinuousOn f (Set.Icc u M) :=
        (Real.continuous_negMulLog.add continuous_id).continuousOn
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt hf_cont
        (fun x hx ↦ hf_deriv x ⟨hu0.trans_lt hx.1, hx.2.trans_le hM1⟩)
      have hc_pos : 0 < c := hu0.trans_lt hc_mem.1
      have hc_lt : c < 1 := hc_mem.2.trans_le hM1
      have hf'c : 0 ≤ f' c := by
        dsimp only [f']
        linarith [Real.log_neg hc_pos hc_lt]
      have hsub : 0 ≤ f M - f u := by
        have h2 : (f M - f u) / (M - u) = f' c := hc_eq.symm
        exact (div_nonneg_iff.mp (h2 ▸ hf'c)).elim (fun h ↦ h.1)
          (fun h ↦ absurd h.2 (not_le_of_gt (sub_pos.mpr hlt)))
      linarith
  have heq : Real.negMulLog M + M = M * Real.log (1 / M) + M := by
    rw [Real.negMulLog_def, one_div, Real.log_inv]
    ring
  linarith

private lemma log_sq_le_sixteen_sqrt {u : ℝ} (hu : 1 ≤ u) :
    (Real.log u) ^ 2 ≤ 16 * Real.sqrt u := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  set s : ℝ := Real.sqrt u
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
  have hlog_u : Real.log u = 4 * Real.log (Real.sqrt s) := by
    have h1 : Real.log u = 2 * Real.log s := by
      rw [show u = s ^ (2 : ℕ) from (Real.sq_sqrt hu_pos.le).symm, Real.log_pow]
      norm_num
    have h2 : Real.log s = 2 * Real.log (Real.sqrt s) := by
      rw [show s = (Real.sqrt s) ^ (2 : ℕ) from (Real.sq_sqrt hs_pos.le).symm, Real.log_pow]
      norm_num
    linarith
  have h1 : Real.log (Real.sqrt s) ≤ Real.sqrt s := by
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hs_pos)]
  have h2 : Real.log u ≤ 4 * Real.sqrt s := by linarith
  have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg hu
  calc
    (Real.log u) ^ 2 ≤ (4 * Real.sqrt s) ^ 2 := pow_le_pow_left₀ hlog_nn h2 2
    _ = 16 * (Real.sqrt s) ^ 2 := by ring
    _ = 16 * s := by rw [Real.sq_sqrt hs_pos.le]

private lemma tendsto_self_mul_exp_neg_atTop :
    Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) atTop (𝓝 0) := by
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  rw [Real.rpow_one, neg_one_mul]

/-- As `E → 0⁺`,
`Real.binEntropy (poissonLowerErrorProb lam aP E) / (E * Real.log (Real.log (1 / E))) → 0`. -/
theorem tendsto_binEntropy_poissonLowerErrorProb_div {lam aP : ℝ} (hlam : 0 < lam)
    (haP : 1 < aP) :
    Tendsto (fun E ↦ Real.binEntropy (poissonLowerErrorProb lam aP E) /
      (E * Real.log (Real.log (1 / E)))) (𝓝[>] 0) (𝓝 0) := by
  have haP_pos : 0 < aP := zero_lt_one.trans haP
  set c : ℝ := (1 - (1 + Real.log aP) / aP) / 2
  have hc_pos : 0 < c := half_pos (deltaP_pos haP)
  obtain ⟨C, hC_pos, hPe_le⟩ := eventually_poissonLowerErrorProb_le hlam haP
  let M : ℝ → ℝ := fun E ↦ C * E * Real.exp (-c * poissonLowerEta0 lam aP E)
  have hM_tend : Tendsto M (𝓝[>] 0) (𝓝 0) := by
    have h_ev : ∀ᶠ E : ℝ in 𝓝[>] 0, 0 ≤ M E ∧ M E ≤ C * E := by
      filter_upwards [self_mem_nhdsWithin,
        (tendsto_poissonLowerEta0_atTop hlam haP).eventually_gt_atTop 0] with E hE0 hη₀
      have hE_pos : 0 < E := hE0
      have hexp_le : Real.exp (-c * poissonLowerEta0 lam aP E) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      refine ⟨by dsimp only [M]; positivity, ?_⟩
      dsimp only [M]
      exact (mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hC_pos.le hE_pos.le)).trans_eq
        (mul_one _)
    have hCE : Tendsto (fun E : ℝ ↦ C * E) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul
        (continuousWithinAt_id (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCE
      (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)
  have h_eta_top : Tendsto (poissonLowerEta0 lam aP) (𝓝[>] 0) atTop :=
    tendsto_poissonLowerEta0_atTop hlam haP
  have h_u_exp : Tendsto (fun E : ℝ ↦
      Real.log (1 / E) * Real.exp (-c * poissonLowerEta0 lam aP E)) (𝓝[>] 0) (𝓝 0) := by
    have h_ev : ∀ᶠ E : ℝ in 𝓝[>] 0,
        0 ≤ Real.log (1 / E) * Real.exp (-c * poissonLowerEta0 lam aP E) ∧
        Real.log (1 / E) * Real.exp (-c * poissonLowerEta0 lam aP E) ≤ (Real.log (1 / E))⁻¹ := by
      filter_upwards [tendsto_log_inv_nhdsGT_zero.eventually_ge_atTop (max 2 ((64 / (c * aP)) ^ 2)),
        (tendsto_poissonLowerEta0_div hlam haP).eventually
          (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
        with E hu hdiv
      set u : ℝ := Real.log (1 / E)
      have hu2 : 2 ≤ u := le_trans (le_max_left _ _) hu
      have hu1 : 1 ≤ u := by linarith
      have hu_bound : (64 / (c * aP)) ^ 2 ≤ u := le_trans (le_max_right _ _) hu
      have hu_pos : 0 < u := zero_lt_one.trans_le hu1
      have hlog_u_pos : 0 < Real.log u := Real.log_pos (by linarith)
      have hsqrt_ge : 64 / (c * aP) ≤ Real.sqrt u :=
        Real.le_sqrt_of_sq_le hu_bound
      have hlog_sq : (Real.log u) ^ 2 ≤ 16 * Real.sqrt u := log_sq_le_sixteen_sqrt hu1
      have hlog_sq_le : (Real.log u) ^ 2 ≤ (c * aP / 4) * u := by
        have hmul : 16 * Real.sqrt u ≤ (c * aP / 4) * (Real.sqrt u * Real.sqrt u) := by
          have hdiv_eq : (16 : ℝ) / (c * aP / 4) = 64 / (c * aP) := by
            rw [div_div_eq_mul_div]
            ring
          have h1 : (16 : ℝ) ≤ (c * aP / 4) * Real.sqrt u := by
            rw [← div_le_iff₀' (by positivity : 0 < c * aP / 4), hdiv_eq]
            exact hsqrt_ge
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg u)
        rw [Real.mul_self_sqrt hu_pos.le] at hmul
        exact hlog_sq.trans hmul
      have h2log_le : 2 * Real.log u ≤ (c * aP / 2) * (u / Real.log u) := by
        rw [← mul_div_assoc, le_div_iff₀ hlog_u_pos]
        linarith
      have happrox_pos : 0 < aP * u / Real.log u := by positivity
      have hdiv' : (1 / 2 : ℝ) ≤ poissonLowerEta0 lam aP E / (aP * u / Real.log u) := hdiv
      have hη₀_ge : (aP / 2) * (u / Real.log u) ≤ poissonLowerEta0 lam aP E := by
        rw [le_div_iff₀ happrox_pos] at hdiv'
        linarith [show (1 / 2 : ℝ) * (aP * u / Real.log u) = (aP / 2) * (u / Real.log u) from by
          ring]
      have hcη₀_ge : 2 * Real.log u ≤ c * poissonLowerEta0 lam aP E := by
        have h1 : (c * aP / 2) * (u / Real.log u) ≤ c * poissonLowerEta0 lam aP E := by
          have h2 := mul_le_mul_of_nonneg_left hη₀_ge hc_pos.le
          linarith [show c * ((aP / 2) * (u / Real.log u)) = (c * aP / 2) * (u / Real.log u) from by
            ring]
        exact h2log_le.trans h1
      have hexp_le : Real.exp (-c * poissonLowerEta0 lam aP E) ≤ u⁻¹ ^ 2 := by
        have hexp_eq : u⁻¹ ^ 2 = Real.exp (-2 * Real.log u) := by
          rw [show (-2 : ℝ) * Real.log u = Real.log (u⁻¹ ^ 2) from by
            rw [Real.log_pow, Real.log_inv]; ring, Real.exp_log (by positivity)]
        rw [hexp_eq, Real.exp_le_exp]
        linarith
      refine ⟨by positivity, ?_⟩
      calc
        u * Real.exp (-c * poissonLowerEta0 lam aP E)
          ≤ u * (u⁻¹ ^ 2) := mul_le_mul_of_nonneg_left hexp_le hu_pos.le
        _ = u⁻¹ := by field_simp [hu_pos.ne']
    have htend_inv : Tendsto (fun E : ℝ ↦ (Real.log (1 / E))⁻¹) (𝓝[>] 0) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_log_inv_nhdsGT_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_inv
      (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)
  have ht1 : Tendsto (fun E : ℝ ↦
      (Real.log (1 / C) + 1) * Real.exp (-c * poissonLowerEta0 lam aP E)) (𝓝[>] 0) (𝓝 0) := by
    have hexp_neg : Tendsto (fun E : ℝ ↦ Real.exp (-c * poissonLowerEta0 lam aP E))
        (𝓝[>] 0) (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (h_eta_top.const_mul_atTop hc_pos))).congr fun _ ↦ by
        simp [neg_mul]
    simpa using hexp_neg.const_mul (Real.log (1 / C) + 1)
  have ht3 : Tendsto (fun E : ℝ ↦
      (c * poissonLowerEta0 lam aP E) * Real.exp (-c * poissonLowerEta0 lam aP E))
      (𝓝[>] 0) (𝓝 0) :=
    (tendsto_self_mul_exp_neg_atTop.comp (h_eta_top.const_mul_atTop hc_pos)).congr fun _ ↦ by
      simp [neg_mul]
  have hinv_log2 : Tendsto (fun E : ℝ ↦ 1 / Real.log (Real.log (1 / E))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_log_inv_nhdsGT_zero
  have ht_rhs : Tendsto (fun E : ℝ ↦
      C * ((Real.log (1 / C) + 1) * Real.exp (-c * poissonLowerEta0 lam aP E) +
        Real.log (1 / E) * Real.exp (-c * poissonLowerEta0 lam aP E) +
        (c * poissonLowerEta0 lam aP E) * Real.exp (-c * poissonLowerEta0 lam aP E)) *
        (1 / Real.log (Real.log (1 / E)))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((ht1.add h_u_exp).add ht3).const_mul C).mul hinv_log2
  have h_ev : ∀ᶠ E : ℝ in 𝓝[>] 0,
      0 ≤ Real.binEntropy (poissonLowerErrorProb lam aP E) / (E * Real.log (Real.log (1 / E))) ∧
      Real.binEntropy (poissonLowerErrorProb lam aP E) / (E * Real.log (Real.log (1 / E))) ≤
        C * ((Real.log (1 / C) + 1) * Real.exp (-c * poissonLowerEta0 lam aP E) +
          Real.log (1 / E) * Real.exp (-c * poissonLowerEta0 lam aP E) +
          (c * poissonLowerEta0 lam aP E) * Real.exp (-c * poissonLowerEta0 lam aP E)) *
          (1 / Real.log (Real.log (1 / E))) := by
    filter_upwards [self_mem_nhdsWithin, eventually_poissonLower_params hlam haP,
      hPe_le, hM_tend.eventually_le_const zero_lt_one,
      tendsto_log_log_inv_nhdsGT_zero.eventually_gt_atTop 0]
      with E hE0 hparams hPe hM1 hlog2
    have hE_pos : 0 < E := hE0
    rcases hparams with ⟨hp0, hp1, _, _, _, _, _, _⟩
    have hPe_nn : 0 ≤ poissonLowerErrorProb lam aP E := by
      rw [poissonLowerErrorProb_def]
      have h1p : 0 ≤ 1 - E / poissonLowerEta0 lam aP E := sub_nonneg.mpr hp1.le
      exact add_nonneg (mul_nonneg h1p measureReal_nonneg) (mul_nonneg hp0.le measureReal_nonneg)
    have hPe_M : poissonLowerErrorProb lam aP E ≤ M E := hPe
    have hPe_1 : poissonLowerErrorProb lam aP E ≤ 1 := hPe_M.trans hM1
    have hent_nn : 0 ≤ Real.binEntropy (poissonLowerErrorProb lam aP E) :=
      Real.binEntropy_nonneg hPe_nn hPe_1
    have hden_pos : 0 < E * Real.log (Real.log (1 / E)) := mul_pos hE_pos hlog2
    refine ⟨div_nonneg hent_nn hden_pos.le, ?_⟩
    have hent_le : Real.binEntropy (poissonLowerErrorProb lam aP E) ≤
        M E * Real.log (1 / M E) + M E :=
      binEntropy_le_of_le hPe_nn hPe_M hM1
    have hlog_M : Real.log (1 / M E) =
        Real.log (1 / C) + Real.log (1 / E) + c * poissonLowerEta0 lam aP E := by
      dsimp only [M]
      have hinv_eq : 1 / (C * E * Real.exp (-c * poissonLowerEta0 lam aP E)) =
          (1 / C) * (1 / E) * Real.exp (c * poissonLowerEta0 lam aP E) := by
        rw [show -c * poissonLowerEta0 lam aP E = -(c * poissonLowerEta0 lam aP E) from by ring,
          Real.exp_neg]
        field_simp [hC_pos.ne', hE_pos.ne']
      rw [hinv_eq, Real.log_mul (mul_pos (one_div_pos.mpr hC_pos) (one_div_pos.mpr hE_pos)).ne'
        (Real.exp_pos _).ne', Real.log_mul (one_div_pos.mpr hC_pos).ne'
        (one_div_pos.mpr hE_pos).ne', Real.log_exp]
    have hrew : (M E * Real.log (1 / M E) + M E) / (E * Real.log (Real.log (1 / E))) =
        C * ((Real.log (1 / C) + 1) * Real.exp (-c * poissonLowerEta0 lam aP E) +
          Real.log (1 / E) * Real.exp (-c * poissonLowerEta0 lam aP E) +
          (c * poissonLowerEta0 lam aP E) * Real.exp (-c * poissonLowerEta0 lam aP E)) *
          (1 / Real.log (Real.log (1 / E))) := by
      rw [hlog_M]
      dsimp only [M]
      field_simp [hE_pos.ne', hlog2.ne']
      ring
    exact (div_le_div_of_nonneg_right hent_le hden_pos.le).trans_eq hrew
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_rhs
    (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)

/-- Low-SNR limit of the scaled binary input entropy:
`Real.binEntropy (E / poissonLowerEta0 lam aP E) / (E * Real.log (Real.log (1 / E))) → 1 / aP`. -/
theorem tendsto_binEntropy_poissonLowerPrior_div {lam aP : ℝ} (hlam : 0 < lam)
    (haP : 1 < aP) :
    Tendsto (fun E ↦ Real.binEntropy (E / poissonLowerEta0 lam aP E) /
      (E * Real.log (Real.log (1 / E)))) (𝓝[>] 0) (𝓝 (1 / aP)) := by
  have haP_pos : 0 < aP := zero_lt_one.trans haP
  have h_eta_top : Tendsto (poissonLowerEta0 lam aP) (𝓝[>] 0) atTop :=
    tendsto_poissonLowerEta0_atTop hlam haP
  have h_main : Tendsto (fun E : ℝ ↦
      Real.log (1 / E) / (poissonLowerEta0 lam aP E * Real.log (Real.log (1 / E))))
      (𝓝[>] 0) (𝓝 (1 / aP)) := by
    have hinv := (tendsto_poissonLowerEta0_div hlam haP).inv₀ one_ne_zero
    rw [inv_one] at hinv
    have hmul := hinv.const_mul (1 / aP)
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [tendsto_log_inv_nhdsGT_zero.eventually_gt_atTop 0,
      tendsto_log_log_inv_nhdsGT_zero.eventually_gt_atTop 0,
      h_eta_top.eventually_gt_atTop 0] with E hlog1 hlog2 hη₀
    field_simp [haP_pos.ne', hlog1.ne', hlog2.ne', hη₀.ne']
  have h_err : Tendsto (fun E : ℝ ↦
      (Real.log (poissonLowerEta0 lam aP E) + 1) /
        (poissonLowerEta0 lam aP E * Real.log (Real.log (1 / E))))
      (𝓝[>] 0) (𝓝 0) := by
    have hlog_div : Tendsto (fun E : ℝ ↦
        Real.log (poissonLowerEta0 lam aP E) / poissonLowerEta0 lam aP E) (𝓝[>] 0) (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h_eta_top
    have hinv_eta : Tendsto (fun E : ℝ ↦ 1 / poissonLowerEta0 lam aP E) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop h_eta_top
    have hinv_log2 : Tendsto (fun E : ℝ ↦ 1 / Real.log (Real.log (1 / E))) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_log_inv_nhdsGT_zero
    have hprod := (hlog_div.add hinv_eta).mul hinv_log2
    rw [add_zero, zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [h_eta_top.eventually_gt_atTop 0,
      tendsto_log_log_inv_nhdsGT_zero.eventually_gt_atTop 0] with E hη₀ hlog2
    field_simp [hη₀.ne', hlog2.ne']
  have h_upper : Tendsto (fun E : ℝ ↦
      Real.log (1 / E) / (poissonLowerEta0 lam aP E * Real.log (Real.log (1 / E))) +
      (Real.log (poissonLowerEta0 lam aP E) + 1) /
        (poissonLowerEta0 lam aP E * Real.log (Real.log (1 / E))))
      (𝓝[>] 0) (𝓝 (1 / aP)) := by
    simpa using h_main.add h_err
  have h_ev : ∀ᶠ E : ℝ in 𝓝[>] 0,
      Real.log (1 / E) / (poissonLowerEta0 lam aP E * Real.log (Real.log (1 / E))) ≤
        Real.binEntropy (E / poissonLowerEta0 lam aP E) / (E * Real.log (Real.log (1 / E))) ∧
      Real.binEntropy (E / poissonLowerEta0 lam aP E) / (E * Real.log (Real.log (1 / E))) ≤
        Real.log (1 / E) / (poissonLowerEta0 lam aP E * Real.log (Real.log (1 / E))) +
        (Real.log (poissonLowerEta0 lam aP E) + 1) /
          (poissonLowerEta0 lam aP E * Real.log (Real.log (1 / E))) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
      h_eta_top.eventually_gt_atTop 1, tendsto_log_log_inv_nhdsGT_zero.eventually_gt_atTop 0]
      with E hE0 hE1 hη₀ hlog2
    have hE_pos : 0 < E := hE0
    have hE_lt : E < 1 := hE1
    set η₀ : ℝ := poissonLowerEta0 lam aP E
    have hη₀_pos : 0 < η₀ := zero_lt_one.trans hη₀
    set p : ℝ := E / η₀
    have hp0 : 0 < p := div_pos hE_pos hη₀_pos
    have hp1 : p < 1 := (div_lt_one hη₀_pos).mpr (hE_lt.trans hη₀)
    have hden_pos : 0 < E * Real.log (Real.log (1 / E)) := mul_pos hE_pos hlog2
    have hlog_inv_p : Real.log (1 / p) = Real.log η₀ + Real.log (1 / E) := by
      have h1p : 1 / p = η₀ * (1 / E) := by dsimp only [p]; field_simp [hE_pos.ne', hη₀_pos.ne']
      rw [h1p, Real.log_mul hη₀_pos.ne' (one_div_pos.mpr hE_pos).ne']
    have hlow_ent : p * Real.log (1 / E) ≤ Real.binEntropy p := by
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
      dsimp only
      have hlog_η₀_pos : 0 < Real.log η₀ := Real.log_pos hη₀
      have h1_sub_pos : 0 < 1 - p := sub_pos.mpr hp1
      have hterm2_nn : 0 ≤ -(1 - p) * Real.log (1 - p) := by
        rw [neg_mul, ← mul_neg]
        exact mul_nonneg h1_sub_pos.le
          (neg_nonneg.mpr (Real.log_nonpos h1_sub_pos.le (by linarith)))
      have hterm1 : p * Real.log (1 / E) ≤ -p * Real.log p := by
        rw [neg_mul, ← mul_neg, ← Real.log_inv, ← one_div, hlog_inv_p]
        nlinarith
      linarith
    have hhigh_ent : Real.binEntropy p ≤ p * Real.log (1 / E) + p * (Real.log η₀ + 1) := by
      have h1 := binEntropy_le_of_le hp0.le le_rfl hp1.le
      rw [hlog_inv_p] at h1
      linarith
    have hrew1 : p * Real.log (1 / E) / (E * Real.log (Real.log (1 / E))) =
        Real.log (1 / E) / (η₀ * Real.log (Real.log (1 / E))) := by
      dsimp only [p]
      field_simp [hE_pos.ne', hη₀_pos.ne', hlog2.ne']
    have hrew2 : (p * Real.log (1 / E) + p * (Real.log η₀ + 1)) /
        (E * Real.log (Real.log (1 / E))) =
        Real.log (1 / E) / (η₀ * Real.log (Real.log (1 / E))) +
          (Real.log η₀ + 1) / (η₀ * Real.log (Real.log (1 / E))) := by
      dsimp only [p]
      field_simp [hE_pos.ne', hη₀_pos.ne', hlog2.ne']
    exact ⟨(div_le_div_of_nonneg_right hlow_ent hden_pos.le).trans_eq' hrew1,
      (div_le_div_of_nonneg_right hhigh_ent hden_pos.le).trans_eq hrew2⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_main h_upper
    (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)

/-- Low-SNR `liminf` lower bound for the binary prior entropy:
`1 / aP ≤ liminf_{E → 0⁺} Real.binEntropy (E / poissonLowerEta0 lam aP E) /
(E * Real.log (Real.log (1 / E)))`. -/
theorem le_liminf_binEntropy_poissonLowerPrior_div {lam aP : ℝ} (hlam : 0 < lam)
    (haP : 1 < aP) :
    1 / aP ≤ Filter.liminf
      (fun E ↦ Real.binEntropy (E / poissonLowerEta0 lam aP E) /
        (E * Real.log (Real.log (1 / E)))) (𝓝[>] 0) :=
  (tendsto_binEntropy_poissonLowerPrior_div hlam haP).liminf_eq ▸ le_rfl

end ErrorProbAndEntropy

/-! ### Low-SNR `liminf` capacity lower bound and asymptotic capacity theorem -/

section CapacityLowerBoundAndThm2

private lemma eventually_stirling_factor_le_lower :
    ∀ᶠ η : ℕ in atTop,
      (3 * Real.exp (1 / 4) / 4) ^ (η - 1) * (η : ℝ) ^ (3 / 2 : ℝ) ≤
        2 * Real.exp 1 * Real.sqrt (2 * Real.pi) := by
  set r : ℝ := 3 * Real.exp (1 / 4) / 4
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    have hpow4 : Real.exp (1 / 4) ^ (4 : ℕ) < (4 / 3 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul]
      norm_num
      linarith [Real.exp_one_lt_d9]
    have h1 := lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow4
    dsimp only [r]
    linarith
  have hb_pos : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr_pos hr_lt)
  have htend : Tendsto
      (fun η : ℕ ↦ r⁻¹ * ((η : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(-Real.log r) * (η : ℝ))))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2) (-Real.log r) hb_pos).comp
      tendsto_natCast_atTop_atTop).const_mul r⁻¹
  filter_upwards [eventually_ge_atTop 1,
    htend.eventually_le_const (by positivity : 0 < 2 * Real.exp 1 * Real.sqrt (2 * Real.pi))]
    with η hη hbound
  have hr_pow : r ^ (η - 1) = r⁻¹ * Real.exp (-(-Real.log r) * (η : ℝ)) := by
    have h1 : r ^ (η - 1) = r⁻¹ * r ^ η := by
      conv_rhs => rw [← Nat.sub_add_cancel hη, pow_succ']
      field_simp [hr_pos.ne']
    rw [h1, show r ^ η = Real.exp (-(-Real.log r) * (η : ℝ)) from by
      rw [neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hr_pos]]
  exact (show r ^ (η - 1) * (η : ℝ) ^ (3 / 2 : ℝ) =
    r⁻¹ * ((η : ℝ) ^ (3 / 2 : ℝ) * Real.exp (-(-Real.log r) * (η : ℝ))) from by
      rw [hr_pow]; ring) ▸ hbound

private lemma eventually_poisson_thresh_le_half (lam : ℝ) :
    ∀ᶠ η : ℕ in atTop,
      -Real.log (1 - (1 / 2 : ℝ)) - lam - (η : ℝ) * Real.log (1 / (1 / 2 : ℝ)) -
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * (η : ℝ)) +
        lam * (1 + Real.log (1 / (1 / 2 : ℝ))) ≤ 0 := by
  have hlog2 : 0 < Real.log (1 / (1 / 2 : ℝ)) := by
    rw [one_div_one_div]
    exact Real.log_pos one_lt_two
  set C : ℝ := -Real.log (1 - (1 / 2 : ℝ)) - lam + lam * (1 + Real.log (1 / (1 / 2 : ℝ)))
  refine eventually_atTop.mpr ⟨max 1 (Nat.ceil (C / Real.log (1 / (1 / 2 : ℝ)))), fun η hη ↦ ?_⟩
  have hη1 : (1 : ℝ) ≤ η := Nat.one_le_cast.mpr ((le_max_left _ _).trans hη)
  have h1 := (div_le_iff₀ hlog2).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hη)))
  have hlog_pi : 0 ≤ Real.log (2 * Real.pi * (η : ℝ)) :=
    Real.log_nonneg (by have := Real.two_le_pi; nlinarith)
  dsimp only [C] at h1
  linarith

private lemma poissonUpperSlopeTerm_half_le {lam : ℝ} {n : ℕ} (hlam : 0 < lam)
    (hn4 : 4 ≤ n) (h2lam : 2 * lam ≤ n) :
    poissonUpperSlopeTerm lam (1 / 2) n ≤
      Real.log (n : ℝ) + (1 + (1 + Real.log 2) * (1 + lam) + |Real.log lam| +
        (2 + |Real.log lam|) + 2 * (1 + 4 + |Real.log lam|)) := by
  rw [poissonUpperSlopeTerm_def, one_div_one_div]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn4_real : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hsqrt_n_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt_n_ge1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by linarith)
  have hsqrt_pred : 1 ≤ Real.sqrt (2 * Real.pi * ((n : ℝ) - 2)) :=
    Real.one_le_sqrt.mpr (by have := Real.two_le_pi; nlinarith)
  have hlog2_pos' : 0 ≤ 1 + Real.log 2 := by positivity
  have h1 : 1 + (1 + Real.log 2) * (1 + lam / Real.sqrt (2 * Real.pi * ((n : ℝ) - 2))) ≤
      1 + (1 + Real.log 2) * (1 + lam) := by
    have := div_le_self hlam.le hsqrt_pred
    gcongr
  have h2 : Real.log ((n : ℝ) / lam) ≤ Real.log (n : ℝ) + |Real.log lam| := by
    rw [Real.log_div hn_pos.ne' hlam.ne']
    linarith [neg_le_abs (Real.log lam)]
  have h3 : Real.log ((n : ℝ) / lam) / Real.sqrt n ≤ 2 + |Real.log lam| := by
    rw [Real.log_div hn_pos.ne' hlam.ne']
    have hlog_n : Real.log (n : ℝ) ≤ 2 * Real.sqrt n := by
      have h1' : Real.log (Real.sqrt n) ≤ Real.sqrt n := by
        linarith [Real.log_le_sub_one_of_pos hsqrt_n_pos]
      have h2' : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt n) := by
        rw [show (n : ℝ) = (Real.sqrt n) ^ (2 : ℕ) from (Real.sq_sqrt hn_pos.le).symm,
          Real.log_pow]
        norm_num
      linarith
    have hmul_abs := le_mul_of_one_le_right (abs_nonneg (Real.log lam)) hsqrt_n_ge1
    exact (div_le_iff₀ hsqrt_n_pos).mpr (by linarith [neg_le_abs (Real.log lam)])
  have htail : poissonUpperTailConst lam n / ((n : ℝ) - lam) ≤
      2 * (1 + 4 + |Real.log lam|) := by
    have hsub1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hlog_num : 1 + Real.log (((n : ℝ) + 1) / lam) ≤
        1 + 4 * Real.sqrt n + |Real.log lam| := by
      rw [Real.log_div (by linarith) hlam.ne']
      have hsqrt_n1 : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt n := by
        rw [show 2 * Real.sqrt n = Real.sqrt (4 * (n : ℝ)) from by
          rw [Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 from by
              rw [show (4 : ℝ) = 2 ^ 2 from by norm_num, Real.sqrt_sq (by norm_num)]]]
        exact Real.sqrt_le_sqrt (by linarith)
      have hlog_n1 : Real.log ((n : ℝ) + 1) ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by
        have hs_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
        have h1' : Real.log (Real.sqrt ((n : ℝ) + 1)) ≤ Real.sqrt ((n : ℝ) + 1) := by
          linarith [Real.log_le_sub_one_of_pos hs_pos]
        have h2' : Real.log ((n : ℝ) + 1) = 2 * Real.log (Real.sqrt ((n : ℝ) + 1)) := by
          rw [show (n : ℝ) + 1 = (Real.sqrt ((n : ℝ) + 1)) ^ (2 : ℕ) from
            (Real.sq_sqrt (by linarith)).symm, Real.log_pow]
          norm_num
        linarith
      linarith [neg_le_abs (Real.log lam)]
    have hexp_pow : ((n : ℝ) / ((n : ℝ) - 1)) ^ (n - 1) ≤ Real.exp 1 := by
      rw [show (n : ℝ) / ((n : ℝ) - 1) = 1 / ((n : ℝ) - 1) + 1 from by
        field_simp [hsub1_pos.ne']; ring]
      refine (pow_le_pow_left₀ (by positivity)
        (Real.add_one_le_exp (1 / ((n : ℝ) - 1))) (n - 1)).trans_eq ?_
      rw [← Real.exp_nat_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      congr 1
      field_simp [hsub1_pos.ne']
    have hsqrt_le : Real.sqrt n ≤ Real.sqrt (2 * Real.pi * ((n : ℝ) - 1)) :=
      Real.sqrt_le_sqrt (by have := Real.two_le_pi; nlinarith)
    have h1' : (n : ℝ) / (Real.sqrt (2 * Real.pi * ((n : ℝ) - 1)) * Real.exp 1) ≤
        (n : ℝ) / (Real.sqrt n * Real.exp 1) :=
      div_le_div_of_nonneg_left hn_pos.le (mul_pos hsqrt_n_pos (Real.exp_pos 1))
        (mul_le_mul_of_nonneg_right hsqrt_le (Real.exp_pos 1).le)
    have h2' : (n : ℝ) / (Real.sqrt n * Real.exp 1) * Real.exp 1 = Real.sqrt n := by
      field_simp [hsqrt_n_pos.ne', Real.exp_ne_zero 1]
      exact (Real.sq_sqrt hn_pos.le).symm
    have htail_c : poissonUpperTailConst lam n ≤
        (1 + 4 * Real.sqrt n + |Real.log lam|) * Real.sqrt n := by
      rw [poissonUpperTailConst_def]
      exact mul_le_mul hlog_num
        ((mul_le_mul h1' hexp_pow (by positivity) (div_nonneg hn_pos.le (by positivity))).trans_eq
          h2')
        (by positivity) (by positivity)
    have hsub_ge : (n : ℝ) / 2 ≤ (n : ℝ) - lam := by linarith
    have hdiv1 := div_le_div₀ (by positivity) htail_c (by positivity : 0 < (n : ℝ) / 2) hsub_ge
    have hdiv2 : ((1 + 4 * Real.sqrt n + |Real.log lam|) * Real.sqrt n) / ((n : ℝ) / 2) =
        2 * ((1 + |Real.log lam|) / Real.sqrt n + 4) := by
      field_simp [hsqrt_n_pos.ne', hn_pos.ne']
      rw [Real.sq_sqrt hn_pos.le]
      ring
    have hdiv3 := div_le_self (by positivity : 0 ≤ 1 + |Real.log lam|) hsqrt_n_ge1
    rw [hdiv2] at hdiv1
    linarith
  linarith

private lemma poissonUpperConstTerm_half_le {lam E : ℝ} (hlam : 0 < lam)
    (hE_pos : 0 < E) (hEhalf : E < 1 / 2)
    (hn16 : 16 ≤ poissonEta lam 2 E)
    (hu : max (max (4 * lam + 4) (16 * lam))
        (max (8 * lam + 16) (lam * (8 * Real.exp 1 / 7) ^ 8)) ≤ poissonEtaReal lam 2 E)
    (hlog_rp : (Real.log (1 / E) + lam) * E ^ (1 / 2 : ℝ) ≤ 1) :
    poissonUpperConstTerm lam (1 / 2) (poissonEta lam 2 E) ≤
      (2 + lam * (1 + Real.log 2) * Real.exp (-lam) + Real.exp (-lam)) * E := by
  have haP_pos : (0 : ℝ) < 2 := by norm_num
  have hE1 : E < 1 := lt_trans hEhalf (by norm_num)
  set n : ℕ := poissonEta lam 2 E
  set u : ℝ := poissonEtaReal lam 2 E
  have hn_pos : (0 : ℝ) < n := by positivity
  have hu_eq : (u - lam) * Real.log (u / lam) = 2 * Real.log (1 / E) :=
    (poissonEtaReal_spec hlam haP_pos hE_pos hE1).2
  have hn_le_u : (n : ℝ) ≤ u := poissonEta_le_poissonEtaReal hlam haP_pos hE_pos hE1
  have hu_lt_n1 : u < (n : ℝ) + 1 := poissonEtaReal_lt_poissonEta_add_one lam 2 E
  have hu_part1 : max (4 * lam + 4) (16 * lam) ≤ u := le_trans (le_max_left _ _) hu
  have hu_part2 : max (8 * lam + 16) (lam * (8 * Real.exp 1 / 7) ^ 8) ≤ u :=
    le_trans (le_max_right _ _) hu
  have hu4 : 4 * lam + 4 ≤ u := le_trans (le_max_left _ _) hu_part1
  have hu16 : 16 * lam ≤ u := le_trans (le_max_right _ _) hu_part1
  have hu8 : 8 * lam + 16 ≤ u := le_trans (le_max_left _ _) hu_part2
  have hu_exp8 : lam * (8 * Real.exp 1 / 7) ^ 8 ≤ u := le_trans (le_max_right _ _) hu_part2
  have hu_pos : 0 < u := by linarith
  have hlog_u_pos : 0 < Real.log (u / lam) :=
    Real.log_pos ((one_lt_div hlam).mpr (by linarith))
  have hβ_le : poissonAuxBeta lam n ≤ E := by
    have hsub_ge : (3 / 4 : ℝ) * (u - lam) ≤ (n : ℝ) - lam := by linarith
    have hdiv2 : (u / lam) / 2 ≤ (n : ℝ) / lam := by
      rw [div_div, mul_comm lam 2, ← div_div]
      exact div_le_div_of_nonneg_right (by linarith) hlam.le
    have hlog_u : 4 * Real.log 2 ≤ Real.log (u / lam) := by
      have h16 := Real.log_le_log (by positivity)
        ((le_div_iff₀ hlam).mpr (by linarith : (2 : ℝ) ^ (4 : ℕ) * lam ≤ u))
      rwa [Real.log_pow] at h16
    have hlog_ge : (3 / 4 : ℝ) * Real.log (u / lam) ≤ Real.log ((n : ℝ) / lam) := by
      have hlog_half := Real.log_le_log (div_pos (div_pos hu_pos hlam) (by norm_num)) hdiv2
      rw [Real.log_div (div_pos hu_pos hlam).ne' (by norm_num)] at hlog_half
      linarith
    have hmul_ge : Real.log (1 / E) ≤ ((n : ℝ) - lam) * Real.log ((n : ℝ) / lam) := by
      have hprod :=
        mul_le_mul hsub_ge hlog_ge (mul_nonneg (by norm_num) hlog_u_pos.le) (by linarith)
      have hprod' : (9 / 16 : ℝ) * ((u - lam) * Real.log (u / lam)) ≤
          ((n : ℝ) - lam) * Real.log ((n : ℝ) / lam) := by
        linarith [show 3 / 4 * (u - lam) * (3 / 4 * Real.log (u / lam)) =
          (9 / 16 : ℝ) * ((u - lam) * Real.log (u / lam)) from by ring]
      rw [hu_eq] at hprod'
      linarith [Real.log_pos ((one_lt_div hE_pos).mpr hE1)]
    have hexp_arg : -((n : ℝ) - lam) * Real.log ((n : ℝ) / lam) ≤ Real.log E := by
      rw [one_div E, Real.log_inv] at hmul_ge
      linarith
    rw [poissonAuxBeta_def]
    exact (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_log hE_pos)
  have hneg_log_β : -Real.log (1 - poissonAuxBeta lam n) ≤ 2 * E := by
    set β : ℝ := poissonAuxBeta lam n
    have hβ_pos : 0 < β := Real.exp_pos _
    have hβ_half : β < 1 / 2 := hβ_le.trans_lt hEhalf
    have h1β_pos : 0 < 1 - β := by linarith
    have hinv : -Real.log (1 - β) = Real.log (1 / (1 - β)) := by rw [one_div, Real.log_inv]
    have hlog_sub := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1β_pos)
    have hfrac : 1 / (1 - β) - 1 = β / (1 - β) := by field_simp [h1β_pos.ne']; ring
    have h2β : β / (1 - β) ≤ 2 * β := (div_le_iff₀ h1β_pos).mpr (by nlinarith)
    linarith
  set m : ℕ := n - 1
  have hm1 : 1 ≤ m := by omega
  have hm_cast : (m : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hfac_pow : lam ^ m / (m ! : ℝ) ≤ E ^ (3 / 2 : ℝ) := by
    have hsqrt_ge : 1 ≤ Real.sqrt (2 * Real.pi * (m : ℝ)) :=
      Real.one_le_sqrt.mpr (by have := Real.two_le_pi; nlinarith)
    have hst := Stirling.le_factorial_stirling m
    have hpow_fac : ((m : ℝ) / Real.exp 1) ^ m ≤ (m ! : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hsqrt_ge
        (by positivity : 0 ≤ ((m : ℝ) / Real.exp 1) ^ m)
      rw [one_mul] at h1
      exact h1.trans hst
    have hratio_pow : lam ^ m / (m ! : ℝ) ≤ (lam * Real.exp 1 / (m : ℝ)) ^ m := by
      rw [div_pow, div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))
        (pow_pos hm_pos m)]
      have h1 : lam ^ m * (m : ℝ) ^ m = (lam * Real.exp 1) ^ m * ((m : ℝ) / Real.exp 1) ^ m := by
        rw [mul_pow, div_pow]
        field_simp [Real.exp_ne_zero 1]
      rw [h1]
      exact mul_le_mul_of_nonneg_left hpow_fac (by positivity)
    have hm_sub : (7 / 8 : ℝ) * (u - lam) ≤ (m : ℝ) := by linarith
    have hlog_m : (7 / 8 : ℝ) * Real.log (u / lam) ≤
        Real.log ((m : ℝ) / (lam * Real.exp 1)) := by
      have hdiv_ge : (u / lam) / (8 * Real.exp 1 / 7) ≤ (m : ℝ) / (lam * Real.exp 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul_u : (u / lam) * (lam * Real.exp 1) = u * Real.exp 1 := by
          field_simp [hlam.ne']
        rw [hmul_u]
        have h16_u : (16 : ℝ) ≤ u := by linarith
        nlinarith [Real.exp_pos 1]
      have hlog_8 : 8 * Real.log (8 * Real.exp 1 / 7) ≤ Real.log (u / lam) := by
        have h1 := Real.log_le_log (by positivity)
          ((le_div_iff₀ hlam).mpr (by linarith : (8 * Real.exp 1 / 7) ^ (8 : ℕ) * lam ≤ u))
        rwa [Real.log_pow] at h1
      have hlog_div := Real.log_le_log
        (div_pos (div_pos hu_pos hlam) (by positivity)) hdiv_ge
      rw [Real.log_div (div_pos hu_pos hlam).ne' (by positivity)] at hlog_div
      linarith
    have hprod_ge : (3 / 2 : ℝ) * Real.log (1 / E) ≤
        (m : ℝ) * Real.log ((m : ℝ) / (lam * Real.exp 1)) := by
      have h1 := mul_le_mul hm_sub hlog_m (mul_nonneg (by norm_num) hlog_u_pos.le) (by linarith)
      have h1' : (49 / 64 : ℝ) * ((u - lam) * Real.log (u / lam)) ≤
          (m : ℝ) * Real.log ((m : ℝ) / (lam * Real.exp 1)) := by
        linarith [show 7 / 8 * (u - lam) * (7 / 8 * Real.log (u / lam)) =
          (49 / 64 : ℝ) * ((u - lam) * Real.log (u / lam)) from by ring]
      rw [hu_eq] at h1'
      linarith [Real.log_pos ((one_lt_div hE_pos).mpr hE1)]
    have hexp_m : (lam * Real.exp 1 / (m : ℝ)) ^ m ≤ E ^ (3 / 2 : ℝ) := by
      have hbase_pos : 0 < lam * Real.exp 1 / (m : ℝ) := by positivity
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos,
        Real.rpow_def_of_pos hE_pos, Real.exp_le_exp]
      have hlog_inv_m : Real.log (lam * Real.exp 1 / (m : ℝ)) =
          -Real.log ((m : ℝ) / (lam * Real.exp 1)) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog_inv_m]
      rw [one_div E, Real.log_inv] at hprod_ge
      linarith
    exact hratio_pow.trans hexp_m
  have hn_le_log : (n : ℝ) ≤ Real.log (1 / E) + lam := by
    have hlog_ge2 : 2 ≤ Real.log (u / lam) := by
      have h8 : (8 * Real.exp 1 / 7 : ℝ) ≥ 2 := by
        have := Real.add_one_le_exp 1
        linarith
      have hpow2 : (2 : ℝ) ^ (8 : ℕ) * lam ≤ u := by
        have h1 : (2 : ℝ) ^ (8 : ℕ) ≤ (8 * Real.exp 1 / 7) ^ (8 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) h8 8
        nlinarith
      have h1 := Real.log_le_log (by positivity) ((le_div_iff₀ hlam).mpr hpow2)
      rw [Real.log_pow] at h1
      have hlog2_ge : 1 / 2 ≤ Real.log 2 := by
        have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
        rw [show (1 / 2 : ℝ) = 2⁻¹ from by norm_num, Real.log_inv] at h2
        linarith
      linarith
    have hu_sub : u - lam = 2 * Real.log (1 / E) / Real.log (u / lam) :=
      eq_div_of_mul_eq hlog_u_pos.ne' hu_eq
    have hdiv_le : 2 * Real.log (1 / E) / Real.log (u / lam) ≤ Real.log (1 / E) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [Real.log_pos ((one_lt_div hE_pos).mpr hE1)]
    linarith
  have hterm1 : lam * (1 + Real.log 2) * (Real.exp (-lam) * lam ^ (n - 1) / ((n - 1)! : ℝ)) ≤
      lam * (1 + Real.log 2) * Real.exp (-lam) * E := by
    have hErp : E ^ (3 / 2 : ℝ) ≤ E := by
      have h1 : E ^ (3 / 2 : ℝ) = E * E ^ (1 / 2 : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 from by norm_num, Real.rpow_add hE_pos, Real.rpow_one]
      have h2 : E ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hE_pos.le hE1.le (by norm_num)
      nlinarith
    have hfac1 : Real.exp (-lam) * lam ^ (n - 1) / ((n - 1)! : ℝ) ≤ Real.exp (-lam) * E := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hfac_pow.trans hErp) (Real.exp_pos _).le
    have hcoef_nn : 0 ≤ lam * (1 + Real.log 2) := by positivity
    linarith [mul_le_mul_of_nonneg_left hfac1 hcoef_nn]
  have hterm2 : Real.log ((n : ℝ) / lam) * (Real.exp (-lam) * lam ^ n / ((n - 1)! : ℝ)) ≤
      Real.exp (-lam) * E := by
    have hlog_n : Real.log ((n : ℝ) / lam) ≤ (n : ℝ) / lam := by
      linarith [Real.log_le_sub_one_of_pos (div_pos hn_pos hlam)]
    have hpow_n : lam ^ n = lam * lam ^ m := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
    have hprod1 : Real.log ((n : ℝ) / lam) * (Real.exp (-lam) * lam ^ n / ((n - 1)! : ℝ)) ≤
        Real.exp (-lam) * ((n : ℝ) * (lam ^ m / (m ! : ℝ))) := by
      have hle := mul_le_mul_of_nonneg_right hlog_n
        (by positivity : 0 ≤ Real.exp (-lam) * lam ^ n / ((n - 1)! : ℝ))
      refine hle.trans_eq ?_
      change ((n : ℝ) / lam) * (Real.exp (-lam) * lam ^ n / (m ! : ℝ)) = _
      rw [hpow_n]
      field_simp [hlam.ne']
    have hfac_nn : 0 ≤ lam ^ m / (m ! : ℝ) := by positivity
    have hlog_inv_nn : 0 ≤ Real.log (1 / E) + lam :=
      add_nonneg (Real.log_pos ((one_lt_div hE_pos).mpr hE1)).le hlam.le
    have hErp : E ^ (3 / 2 : ℝ) = E * E ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 from by norm_num, Real.rpow_add hE_pos, Real.rpow_one]
    have hprod2 : (n : ℝ) * (lam ^ m / (m ! : ℝ)) ≤ E := by
      calc
        (n : ℝ) * (lam ^ m / (m ! : ℝ))
          ≤ (Real.log (1 / E) + lam) * E ^ (3 / 2 : ℝ) :=
              mul_le_mul hn_le_log hfac_pow hfac_nn hlog_inv_nn
        _ = E * ((Real.log (1 / E) + lam) * E ^ (1 / 2 : ℝ)) := by
              rw [hErp]; ring
        _ ≤ E * 1 := mul_le_mul_of_nonneg_left hlog_rp hE_pos.le
        _ = E := mul_one E
    exact hprod1.trans (mul_le_mul_of_nonneg_left hprod2 (Real.exp_pos _).le)
  rw [poissonUpperConstTerm_def, one_div_one_div]
  linarith

private lemma isBoundedUnder_le_poissonChannelCapacity_div {lam : ℝ} (hlam : 0 < lam) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0)
      (fun E : ℝ ↦ poissonChannelCapacity lam E / (E * Real.log (Real.log (1 / E)))) := by
  have haP : (1 : ℝ) < 2 := by norm_num
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have h_eta_top := tendsto_poissonEta_atTop hlam haP
  have h_etaReal_top := tendsto_poissonEtaReal_atTop hlam haP
  set C_s : ℝ :=
    1 + (1 + Real.log 2) * (1 + lam) + |Real.log lam| + (2 + |Real.log lam|) +
      2 * (1 + 4 + |Real.log lam|)
  set C_c : ℝ := 2 + lam * (1 + Real.log 2) * Real.exp (-lam) + Real.exp (-lam)
  have h_log_rpow : Tendsto (fun E : ℝ ↦ (Real.log (1 / E) + lam) * E ^ (1 / 2 : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun E : ℝ ↦ Real.log E * E ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
    have h2 : Tendsto (fun E : ℝ ↦ lam * E ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun E : ℝ ↦ lam * E ^ (1 / 2 : ℝ)) 0 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num)))
      exact ((show lam * (0 : ℝ) ^ (1 / 2 : ℝ) = 0 from by
        rw [Real.zero_rpow (by norm_num), mul_zero]) ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds
    have hsub := h2.sub h1
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with E hE0
    have hE_pos : 0 < E := hE0
    rw [one_div E, Real.log_inv]
    ring
  let u_thresh : ℝ :=
    max (max (4 * lam + 4) (16 * lam))
      (max (8 * lam + 16) (lam * (8 * Real.exp 1 / 7) ^ 8))
  have h_ev : ∀ᶠ E : ℝ in 𝓝[>] 0,
      poissonChannelCapacity lam E / (E * Real.log (Real.log (1 / E))) ≤
        C_c / Real.log (Real.log (1 / E)) +
          Real.log (poissonEta lam 2 E) / Real.log (Real.log (1 / E)) +
          C_s / Real.log (Real.log (1 / E)) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      tendsto_log_log_inv_nhdsGT_zero.eventually_ge_atTop 1,
      h_eta_top.eventually_ge_atTop (max 16 (Nat.ceil (4 * lam) + 1)),
      h_eta_top.eventually eventually_stirling_factor_le_lower,
      h_eta_top.eventually (eventually_poisson_thresh_le_half lam),
      h_etaReal_top.eventually_ge_atTop u_thresh,
      h_log_rpow.eventually_le_const zero_lt_one]
      with E hE0 hEhalf hlog2 h_n hstirl hthresh hu hlog_rp
    have hE_pos : 0 < E := hE0
    have hlog2_pos : 0 < Real.log (Real.log (1 / E)) := by linarith
    set n : ℕ := poissonEta lam 2 E
    have hn16 : 16 ≤ n := le_trans (le_max_left _ _) h_n
    have hn4 : 4 ≤ n := by omega
    have hn_lam4 : 4 * lam ≤ n :=
      (Nat.le_ceil (4 * lam)).trans (Nat.cast_le.mpr (by omega))
    have h2lam_n : 2 * lam ≤ n := by linarith
    have hcap := poissonChannelCapacity_le_of_aux (p := 1 / 2) hlam hE_pos.le hp0 hp1
      hn_lam4 hn16 hstirl hthresh
    have hslope_le := poissonUpperSlopeTerm_half_le hlam hn4 h2lam_n
    have hconst_le := poissonUpperConstTerm_half_le hlam hE_pos hEhalf hn16 hu hlog_rp
    have hnum_le : poissonChannelCapacity lam E ≤
        C_c * E + (Real.log (n : ℝ) + C_s) * E := by
      have h1 := mul_le_mul_of_nonneg_right hslope_le hE_pos.le
      linarith
    have hden_pos : 0 < E * Real.log (Real.log (1 / E)) := mul_pos hE_pos hlog2_pos
    refine (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans_eq ?_
    field_simp [hE_pos.ne', hlog2_pos.ne']
    ring
  have htend_rhs : Tendsto (fun E : ℝ ↦
      C_c / Real.log (Real.log (1 / E)) +
        Real.log (poissonEta lam 2 E) / Real.log (Real.log (1 / E)) +
        C_s / Real.log (Real.log (1 / E))) (𝓝[>] 0) (𝓝 1) := by
    have ht1 : Tendsto (fun E : ℝ ↦ C_c / Real.log (Real.log (1 / E))) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_log_inv_nhdsGT_zero
    have ht2 := tendsto_log_poissonEta_div_log_log hlam haP
    have ht3 : Tendsto (fun E : ℝ ↦ C_s / Real.log (Real.log (1 / E))) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_log_log_inv_nhdsGT_zero
    simpa only [zero_add, add_zero] using (ht1.add ht2).add ht3
  have h2 := htend_rhs.eventually_le_const one_lt_two
  refine ⟨2, eventually_map.mpr ?_⟩
  filter_upwards [h_ev, h2] with E h1 h2'
  exact h1.trans h2'

private lemma isBoundedUnder_ge_poissonChannelCapacity_div (lam : ℝ) :
    Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] 0)
      (fun E : ℝ ↦ poissonChannelCapacity lam E / (E * Real.log (Real.log (1 / E)))) := by
  have hlog2 := tendsto_log_log_inv_nhdsGT_zero.eventually_gt_atTop 0
  refine ⟨0, eventually_map.mpr ?_⟩
  filter_upwards [self_mem_nhdsWithin, hlog2] with E hE0 hlog2_pos
  have hE_pos : 0 < E := hE0
  exact div_nonneg (poissonChannelCapacity_nonneg lam E) (mul_pos hE_pos hlog2_pos).le

/-- Parameterized low-SNR capacity `liminf` lower bound: for any `lam > 0` and `aP > 1`,
`1 / aP ≤ liminf_{E → 0⁺} poissonChannelCapacity lam E / (E * Real.log (Real.log (1 / E)))`. -/
theorem le_liminf_poissonChannelCapacity_div_of_gt {lam aP : ℝ} (hlam : 0 < lam)
    (haP : 1 < aP) :
    1 / aP ≤ Filter.liminf
      (fun E : ℝ ↦ poissonChannelCapacity lam E / (E * Real.log (Real.log (1 / E))))
      (𝓝[>] 0) := by
  let pFun : ℝ → ℝ := fun E ↦
    Real.binEntropy (E / poissonLowerEta0 lam aP E) / (E * Real.log (Real.log (1 / E)))
  let eFun : ℝ → ℝ := fun E ↦
    Real.binEntropy (poissonLowerErrorProb lam aP E) / (E * Real.log (Real.log (1 / E)))
  let cFun : ℝ → ℝ := fun E ↦
    poissonChannelCapacity lam E / (E * Real.log (Real.log (1 / E)))
  have h_ev : ∀ᶠ E : ℝ in 𝓝[>] 0, pFun E - eFun E ≤ cFun E := by
    filter_upwards [self_mem_nhdsWithin, eventually_poissonLower_params hlam haP,
      tendsto_log_log_inv_nhdsGT_zero.eventually_gt_atTop 0]
      with E hE0 hparams hlog2
    have hE_pos : 0 < E := hE0
    rcases hparams with ⟨hp0, hp1, hη₀_pos, hadm, _, _, _, _⟩
    set η₀ : ℝ := poissonLowerEta0 lam aP E
    set η : ℕ := poissonLowerThreshold lam aP E
    have hfano := binary_fano_lower_bound (poissonOpticalKernel lam) hp0 hp1 hη₀_pos
      (A := {y : ℕ | η ≤ y}) MeasurableSet.of_discrete
    have hcap := le_poissonChannelCapacity (bddAbove_poissonChannelCapacity hlam hE_pos.le) hadm
    have hmi_le : Real.binEntropy (E / η₀) - Real.binEntropy (poissonLowerErrorProb lam aP E) ≤
        poissonChannelCapacity lam E := by
      rw [poissonLowerErrorProb_def]
      exact hfano.2.trans hcap
    have hden_pos : 0 < E * Real.log (Real.log (1 / E)) := mul_pos hE_pos hlog2
    have hdiv := div_le_div_of_nonneg_right hmi_le hden_pos.le
    simpa only [pFun, eFun, cFun, sub_div] using hdiv
  have htend_diff : Tendsto (fun E ↦ pFun E - eFun E) (𝓝[>] 0) (𝓝 (1 / aP)) := by
    simpa only [sub_zero] using
      (tendsto_binEntropy_poissonLowerPrior_div hlam haP).sub
        (tendsto_binEntropy_poissonLowerErrorProb_div hlam haP)
  have hliminf := Filter.liminf_le_liminf h_ev htend_diff.isBoundedUnder_ge
    (isBoundedUnder_le_poissonChannelCapacity_div hlam).isCoboundedUnder_ge
  rwa [htend_diff.liminf_eq] at hliminf

/-- Low-SNR capacity `liminf` lower bound for the discrete-time Poisson optical channel:
for every `lam > 0`,
`1 ≤ liminf_{E → 0⁺} poissonChannelCapacity lam E / (E * Real.log (Real.log (1 / E)))`. -/
theorem le_liminf_poissonChannelCapacity_div {lam : ℝ} (hlam : 0 < lam) :
    1 ≤ Filter.liminf
      (fun E : ℝ ↦ poissonChannelCapacity lam E / (E * Real.log (Real.log (1 / E))))
      (𝓝[>] 0) := by
  by_contra hlt
  push Not at hlt
  set L : ℝ := Filter.liminf
    (fun E : ℝ ↦ poissonChannelCapacity lam E / (E * Real.log (Real.log (1 / E))))
    (𝓝[>] 0)
  set m : ℝ := max L 0
  have hm_nn : 0 ≤ m := le_max_right L 0
  have hm_lt1 : m < 1 := max_lt hlt zero_lt_one
  set aP : ℝ := 2 / (1 + m)
  have haP_gt1 : 1 < aP := (one_lt_div (by linarith)).mpr (by linarith)
  have hle := le_liminf_poissonChannelCapacity_div_of_gt hlam haP_gt1
  have h1aP : 1 / aP = (1 + m) / 2 := by
    dsimp only [aP]
    rw [one_div_div]
  have hL_le_m : L ≤ m := le_max_left L 0
  linarith

/-- Low-SNR asymptotic capacity of the discrete-time Poisson optical intensity channel under an
average-intensity constraint: for every dark current `lam > 0`,
`poissonChannelCapacity lam E / (E * Real.log (Real.log (1 / E))) → 1` as `E → 0⁺`. -/
theorem poissonChannelCapacity_tendsto {lam : ℝ} (hlam : 0 < lam) :
    Tendsto
      (fun E : ℝ ↦ poissonChannelCapacity lam E / (E * Real.log (Real.log (1 / E))))
      (𝓝[>] 0) (𝓝 1) :=
  tendsto_of_le_liminf_of_limsup_le
    (le_liminf_poissonChannelCapacity_div hlam)
    (limsup_poissonChannelCapacity_div_le hlam)
    (isBoundedUnder_le_poissonChannelCapacity_div hlam)
    (isBoundedUnder_ge_poissonChannelCapacity_div lam)

end CapacityLowerBoundAndThm2

end Papers.arxiv_2310_15756

end
