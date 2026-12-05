module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young Myoung Ko, Jamol Pender, Jin Xu, "The
   Number of Overlapping Customers in Erlang-A Queues: An Asymptotic Approach",
   arXiv:2308.04684 (v1), https://arxiv.org/abs/2308.04684v1, DOI:
   https://doi.org/10.1017/S0269964824000251. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2308_04684.ScaledQueueLimit

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Fluid Virtual Waiting Time Limit and $L^2$ Convergence (Theorem 3.1)

Proves Theorem 3.1 (`\label{v_wait_time}`, `\eqref{fluid_wait}`, `\eqref{fluid_wait_2}`,
`mainArxiv0809.tex` lines 474–490) of `arXiv:2308.04684v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): almost-sure convergence $W^\eta(t) \to w(t)$, steady-state
limit $\lim_{t \to \infty} w(t)$, uniform exponential Chernoff tail bounds, $L^2$ integrability,
and expectation convergence $\mathbb{E}[W^\eta(t)] \to w(t)$.

## Main declarations

- `Papers.arxiv_2308_04684.fluidWaitTime`
- `Papers.arxiv_2308_04684.ae_tendsto_scaledVirtualWait`
- `Papers.arxiv_2308_04684.tendsto_fluidWaitTime_atTop`
- `Papers.arxiv_2308_04684.memLp_scaledVirtualWait_two`
- `Papers.arxiv_2308_04684.tendsto_integral_scaledVirtualWait`

## Source correspondence

- Theorem `\label{v_wait_time}`, Equation `\eqref{fluid_wait}`, and steady-state limit
  `\eqref{fluid_wait_2}` (`arXiv:2308.04684v1`, `mainArxiv0809.tex:474-490`, citing Theorem 6 of
  Massey–Pender 2018)

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2308_04684

/-! ### 4. Fluid virtual waiting time limit and $L^2$ convergence -/

/-- Limiting fluid virtual waiting time $w(t) = \frac{1}{\theta} \log(1 + \frac{\theta (q(t)-c)^+}
{\mu c})$ for a customer who arrives at time $t$ and does not abandon. -/
def fluidWaitTime (q₀ lam mu theta c t : ℝ) : ℝ :=
  Real.log (1 + theta * max (fluidQueueLength q₀ lam mu theta c t - c) 0 / (mu * c)) / theta
/-- Defining equation for `fluidWaitTime`. -/
theorem fluidWaitTime_def (q₀ lam mu theta c : ℝ) : fluidWaitTime q₀ lam mu theta c = fun t ↦
    Real.log (1 + theta * max (fluidQueueLength q₀ lam mu theta c t - c) 0 / (mu * c)) /
      theta := by rfl
/-- Evaluation formula for `fluidWaitTime`. -/
@[simp] theorem fluidWaitTime_apply (q₀ lam mu theta c t : ℝ) : fluidWaitTime q₀ lam mu theta c t =
    Real.log (1 + theta * max (fluidQueueLength q₀ lam mu theta c t - c) 0 / (mu * c)) /
      theta := by rfl

/-- Nonnegativity of `fluidWaitTime` for $\mu, \theta, c > 0$. -/
theorem fluidWaitTime_nonneg {q₀ lam mu theta c : ℝ} (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c)
    (t : ℝ) : 0 ≤ fluidWaitTime q₀ lam mu theta c t := by
  rw [fluidWaitTime_apply]
  refine div_nonneg (Real.log_nonneg ?_) hθ.le
  have : 0 ≤ theta * max (fluidQueueLength q₀ lam mu theta c t - c) 0 / (mu * c) := by positivity
  linarith

/-- Whenever $q(t) \le c$, the fluid virtual waiting time vanishes. -/
theorem fluidWaitTime_eq_zero_of_le {q₀ lam mu theta c t : ℝ}
    (hq : fluidQueueLength q₀ lam mu theta c t ≤ c) : fluidWaitTime q₀ lam mu theta c t = 0 := by
  rw [fluidWaitTime_apply, max_eq_right (sub_nonpos.mpr hq)]; simp

/-- Whenever $q(t) > c$, `fluidWaitTime` equals the pure-death downward hitting time
`fluidDownSwitchTime (q(t)) 0 mu theta c`. -/
theorem fluidWaitTime_eq_fluidDownSwitchTime {q₀ lam mu theta c t : ℝ} (hmu : 0 < mu) (hc : 0 < c)
    (hq : c < fluidQueueLength q₀ lam mu theta c t) :
    fluidWaitTime q₀ lam mu theta c t =
      fluidDownSwitchTime (fluidQueueLength q₀ lam mu theta c t) 0 mu theta c := by
  rw [fluidWaitTime_apply, fluidDownSwitchTime_apply, max_eq_left (sub_nonneg.mpr hq.le)]
  have hmc : mu * c ≠ 0 := (mul_pos hmu hc).ne'
  congr 2; field_simp; ring

/-- Almost-sure convergence $W^\eta(t) \to w(t)$ as $\eta \to \infty$ for $0 < \mu, \theta, c$ to
the fluid virtual waiting time `fluidWaitTime`. -/
theorem ae_tendsto_scaledVirtualWait {q₀ lam mu theta c : ℝ≥0}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (t : ℝ≥0) :
    ∀ᵐ ω ∂erlangAMeasure mu,
      Tendsto (fun η : ℝ ↦ (scaledVirtualWait q₀ lam mu theta c η.toNNReal t ω : ℝ))
        atTop (𝓝 (fluidWaitTime q₀ lam mu theta c t)) := by
  have hmu' : (0 : ℝ) < (mu : ℝ) := by exact_mod_cast hmu
  have hθ' : (0 : ℝ) < (theta : ℝ) := by exact_mod_cast hθ
  have hc' : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have := isProbabilityMeasure_erlangAMeasure hmu'
  filter_upwards [ae_isSimpleCountingMeasure_and_tendsto_of_isPoissonRandomMeasure
      (isPoissonRandomMeasure_arrivalPRM hmu'),
    ae_isSimpleCountingMeasure_and_tendsto_of_isPoissonRandomMeasure
      (isPoissonRandomMeasure_servicePRM hmu'),
    ae_isSimpleCountingMeasure_and_tendsto_of_isPoissonRandomMeasure
      (isPoissonRandomMeasure_abandonPRM hmu')] with ω ⟨hπ₁, hs₁⟩ ⟨hπ₂, hs₂⟩ ⟨hπ₃, hs₃⟩
  have hQ_unif := fun (ε : ℝ) (hε : 0 < ε) ↦ tendsto_erlangAPathCount_div_uniform_of_fslln hπ₁ hπ₂
    hπ₃ hs₁ hs₂ hs₃ (tendsto_natFloor_mul_div q₀) lam hmu hθ hc (a₁₀ := fun _ ↦ 0)
    (a₂₀ := fun _ ↦ 0) (a₃₀ := fun _ ↦ 0) le_rfl (Eventually.of_forall fun _ ↦ by simp) t hε
  let q_t : ℝ := fluidQueueLength q₀ lam mu theta c t
  have hQ_lim : Tendsto (fun η : ℝ ↦
      (scaledQueueLength q₀ lam mu theta c η.toNNReal t ω : ℝ) / η) atTop (𝓝 q_t) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ (hQ_unif (ε / 2) (half_pos hε)).mono fun η hη ↦ ?_
    rw [Real.dist_eq, scaledQueueLength_apply, scaledQueueLengthWithInit_apply,
      hπ₁.cleanLocallyFinite_eq, hπ₂.cleanLocallyFinite_eq, hπ₃.cleanLocallyFinite_eq]
    exact (hη t le_rfl).trans_lt (half_lt_self hε)
  have hq_cont := continuous_fluidQueueLength (q₀ := (q₀ : ℝ)) (lam := lam) (c := c) hmu' hθ'
  obtain ⟨Bq, hBq⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (t : ℝ))).exists_bound_of_continuousOn
    hq_cont.continuousOn
  let A_max : ℝ := max ((mu : ℝ) * (c : ℝ) * (t : ℝ)) ((theta : ℝ) * (max Bq 0 + 1) * (t : ℝ))
  have ha_clocks : ∀ᶠ η : ℝ in atTop,
      ((0 : ℝ≥0) : ℝ) ≤ η * A_max ∧
      (scaledDepClock q₀ lam mu theta c η.toNNReal t ω : ℝ) ≤ η * A_max ∧
      (scaledAbClock q₀ lam mu theta c η.toNNReal t ω : ℝ) ≤ η * A_max := by
    filter_upwards [eventually_ge_atTop (max 1 (1 / (c : ℝ))), hQ_unif 1 zero_lt_one] with η hη hQ1
    obtain ⟨hη_pos, hC⟩ := one_le_toNNReal_mul_of_ge hc hη
    have hη_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη_pos.le
    refine ⟨by positivity, ?_, ?_⟩
    · rw [scaledDepClock_apply, scaledDepClockWithInit_apply, hπ₁.cleanLocallyFinite_eq,
        hπ₂.cleanLocallyFinite_eq, hπ₃.cleanLocallyFinite_eq]
      have h1 := erlangAPathClock₂_le_add_mul hπ₁ hπ₂ hπ₃ ⌊(η.toNNReal * q₀ : ℝ≥0)⌋₊
        (η.toNNReal * lam) mu theta (η.toNNReal * c) 0 0 0 hC t
      rw [NNReal.coe_zero, zero_add, NNReal.coe_mul, hη_coe] at h1
      have hA1 : (mu : ℝ) * (c : ℝ) * (t : ℝ) ≤ A_max := le_max_left _ _
      nlinarith
    · rw [scaledAbClock_apply, scaledAbClockWithInit_apply, hπ₁.cleanLocallyFinite_eq,
        hπ₂.cleanLocallyFinite_eq, hπ₃.cleanLocallyFinite_eq]
      have h1 := erlangAPathClock₃_le_add_mul hπ₁ hπ₂ hπ₃ ⌊(η.toNNReal * q₀ : ℝ≥0)⌋₊
        (η.toNNReal * lam) mu theta (η.toNNReal * c) 0 0 0 hC (B := η * (max Bq 0 + 1)) t
        fun s hs ↦ by
          have hQs := (abs_le.mp (hQ1 s hs)).2
          have hq_s : fluidQueueLength q₀ lam mu theta c s ≤ max Bq 0 := by
            have := Real.norm_eq_abs (fluidQueueLength q₀ lam mu theta c s) ▸
              hBq s ⟨s.coe_nonneg, by exact_mod_cast hs⟩
            linarith [le_abs_self (fluidQueueLength q₀ lam mu theta c s), le_max_left Bq 0]
          have hdiv : (erlangAPathCount (arrivalPRM ω) (servicePRM ω) (abandonPRM ω)
              ⌊(η.toNNReal * q₀ : ℝ≥0)⌋₊ (η.toNNReal * lam) mu theta (η.toNNReal * c) 0 0 0 s : ℝ) /
              η ≤ max Bq 0 + 1 := by linarith
          have := (div_le_iff₀ hη_pos).mp hdiv; linarith
      rw [NNReal.coe_zero, zero_add] at h1
      have hA2 : (theta : ℝ) * (max Bq 0 + 1) * (t : ℝ) ≤ A_max := le_max_right _ _
      nlinarith
  have hcoh_unif : ∀ (U : ℝ≥0) (δ : ℝ), 0 < δ → ∀ᶠ η : ℝ in atTop, ∀ u : ℝ≥0, u ≤ U →
      |(cohortProcess (cleanLocallyFinite (servicePRM ω)) (cleanLocallyFinite (abandonPRM ω))
          (scaledQueueLength q₀ lam mu theta c η.toNNReal t ω) mu theta (η.toNNReal * c)
          (scaledDepClock q₀ lam mu theta c η.toNNReal t ω)
          (scaledAbClock q₀ lam mu theta c η.toNNReal t ω) u : ℝ) / η -
        fluidQueueLength q_t 0 mu theta c u| ≤ δ := fun U δ hδ ↦ by
    refine (tendsto_erlangAPathCount_div_uniform_of_fslln hπ₁ hπ₂ hπ₃ hs₁ hs₂ hs₃ hQ_lim 0
      hmu hθ hc (a₁₀ := fun _ ↦ 0)
      (a₂₀ := fun η ↦ scaledDepClock q₀ lam mu theta c η.toNNReal t ω)
      (a₃₀ := fun η ↦ scaledAbClock q₀ lam mu theta c η.toNNReal t ω)
      (by positivity : 0 ≤ A_max) ha_clocks U hδ).mono fun η hη u hu ↦ ?_
    rw [hπ₂.cleanLocallyFinite_eq, hπ₃.cleanLocallyFinite_eq,
      cohortProcess_eq_erlangAPathCount (π₁ := arrivalPRM ω) (a₁ := 0)]
    simpa only [mul_zero, NNReal.coe_zero] using hη u hu
  let w_t : ℝ := fluidWaitTime q₀ lam mu theta c t
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hw_nn : 0 ≤ w_t := fluidWaitTime_nonneg hmu' hθ' hc' t
  let u_hi : ℝ≥0 := (w_t + ε / 2).toNNReal
  have hu_hi_coe : (u_hi : ℝ) = w_t + ε / 2 := Real.coe_toNNReal _ (by linarith)
  have hq_hi_lt : fluidQueueLength q_t 0 mu theta c u_hi < (c : ℝ) := by
    rcases le_or_gt q_t (c : ℝ) with hle | hgt
    · have hw0 : w_t = 0 := fluidWaitTime_eq_zero_of_le hle
      rw [fluidQueueLength_of_le_of_not_overloaded hle (by positivity), affineRelaxationFrom_apply,
        zero_div, sub_zero, zero_add, sub_zero, hu_hi_coe, hw0, zero_add]
      have hexp : Real.exp (-(mu : ℝ) * (ε / 2)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have hq_nn : 0 ≤ q_t := fluidQueueLength_nonneg q₀.coe_nonneg lam.coe_nonneg hmu' hθ' hc'
        t.coe_nonneg
      calc q_t * Real.exp (-(mu : ℝ) * (ε / 2))
          ≤ (c : ℝ) * Real.exp (-(mu : ℝ) * (ε / 2)) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ < (c : ℝ) * 1 := mul_lt_mul_of_pos_left hexp hc'
        _ = (c : ℝ) := mul_one _
    · exact fluidQueueLength_lt_of_downSwitchTime_lt hgt (by positivity) hmu'
        (by rw [hu_hi_coe, ← fluidWaitTime_eq_fluidDownSwitchTime hmu' hc' hgt]; linarith)
  have hπ₂' : IsSimpleCountingMeasure (cleanLocallyFinite (servicePRM ω)) := by
    rwa [hπ₂.cleanLocallyFinite_eq]
  have hupper : ∀ᶠ η : ℝ in atTop,
      (scaledVirtualWait q₀ lam mu theta c η.toNNReal t ω : ℝ) ≤ w_t + ε / 2 := by
    let δ : ℝ := ((c : ℝ) - fluidQueueLength q_t 0 mu theta c u_hi) / 2
    filter_upwards [eventually_ge_atTop (max 1 (1 / (c : ℝ))),
      hcoh_unif u_hi δ (by dsimp only [δ]; linarith)] with η hη hcoh
    obtain ⟨hη_pos, hC⟩ := one_le_toNNReal_mul_of_ge hc hη
    have hη_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη_pos.le
    have h1_ceil : 1 ≤ ⌈(η.toNNReal * c : ℝ≥0)⌉₊ := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (zero_lt_one.trans_le hC)).ne'
    have hcoh_lt : cohortProcess (cleanLocallyFinite (servicePRM ω))
        (cleanLocallyFinite (abandonPRM ω))
        (scaledQueueLength q₀ lam mu theta c η.toNNReal t ω) mu theta (η.toNNReal * c)
        (scaledDepClock q₀ lam mu theta c η.toNNReal t ω)
        (scaledAbClock q₀ lam mu theta c η.toNNReal t ω) u_hi < ⌈(η.toNNReal * c : ℝ≥0)⌉₊ := by
      rw [Nat.lt_ceil, ← NNReal.coe_lt_coe, NNReal.coe_natCast, NNReal.coe_mul, hη_coe]
      have hbd := (abs_le.mp (hcoh u_hi le_rfl)).2
      have hlt_c : (cohortProcess (cleanLocallyFinite (servicePRM ω))
          (cleanLocallyFinite (abandonPRM ω))
          (scaledQueueLength q₀ lam mu theta c η.toNNReal t ω) mu theta (η.toNNReal * c)
          (scaledDepClock q₀ lam mu theta c η.toNNReal t ω)
          (scaledAbClock q₀ lam mu theta c η.toNNReal t ω) u_hi : ℝ) / η < (c : ℝ) := by
        dsimp only [δ] at hbd; linarith
      exact ((div_lt_iff₀ hη_pos).mp hlt_c).trans_eq (mul_comm _ _)
    have hW_le : scaledVirtualWait q₀ lam mu theta c η.toNNReal t ω ≤ u_hi := by
      rw [scaledVirtualWait_apply, scaledVirtualWaitWithInit_apply,
        ← scaledQueueLength_apply, ← scaledDepClock_apply, ← scaledAbClock_apply]
      exact (cohortProcess_lt_iff_virtualWaitPath_le _ hπ₂' h1_ceil hmu hC _ _ u_hi).mp hcoh_lt
    rw [← hu_hi_coe]; exact_mod_cast hW_le
  have hlower : ∀ᶠ η : ℝ in atTop,
      w_t - ε / 2 ≤ (scaledVirtualWait q₀ lam mu theta c η.toNNReal t ω : ℝ) := by
    rcases le_or_gt (w_t - ε / 2) 0 with hle0 | hpos_lo
    · exact Eventually.of_forall fun _ ↦ hle0.trans (NNReal.coe_nonneg _)
    have hgt_c : (c : ℝ) < q_t := by
      by_contra hle; linarith [fluidWaitTime_eq_zero_of_le (not_lt.mp hle)]
    let u_lo : ℝ≥0 := (w_t - ε / 2).toNNReal
    have hu_lo_coe : (u_lo : ℝ) = w_t - ε / 2 := Real.coe_toNNReal _ hpos_lo.le
    have hq_lo_gt : (c : ℝ) < fluidQueueLength q_t 0 mu theta c u_lo :=
      c_lt_fluidQueueLength_of_lt_downSwitchTime hgt_c (by positivity) hθ'
        (by rw [hu_lo_coe, ← fluidWaitTime_eq_fluidDownSwitchTime hmu' hc' hgt_c]; linarith)
    let δ : ℝ := (fluidQueueLength q_t 0 mu theta c u_lo - (c : ℝ)) / 3
    filter_upwards [eventually_ge_atTop (max 1 (1 / (c : ℝ))), eventually_ge_atTop (1 / δ),
      hcoh_unif u_lo δ (by dsimp only [δ]; linarith)] with η hη hηδ hcoh
    obtain ⟨hη_pos, hC⟩ := one_le_toNNReal_mul_of_ge hc hη
    have hη_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη_pos.le
    have h1_ceil : 1 ≤ ⌈(η.toNNReal * c : ℝ≥0)⌉₊ := Nat.one_le_iff_ne_zero.mpr
      (Nat.ceil_pos.mpr (zero_lt_one.trans_le hC)).ne'
    have h1δ : 1 / η ≤ δ := (div_le_iff₀ hη_pos).mpr
      (((div_le_iff₀ (by dsimp only [δ]; linarith)).mp hηδ).trans_eq (mul_comm _ _))
    set Z := cohortProcess (cleanLocallyFinite (servicePRM ω)) (cleanLocallyFinite (abandonPRM ω))
      (scaledQueueLength q₀ lam mu theta c η.toNNReal t ω) mu theta (η.toNNReal * c)
      (scaledDepClock q₀ lam mu theta c η.toNNReal t ω)
      (scaledAbClock q₀ lam mu theta c η.toNNReal t ω) u_lo
    have hcoh_ge : ⌈(η.toNNReal * c : ℝ≥0)⌉₊ ≤ Z := by
      rw [Nat.ceil_le, ← NNReal.coe_le_coe, NNReal.coe_natCast, NNReal.coe_mul, hη_coe]
      have hbd : -δ ≤ (Z : ℝ) / η - fluidQueueLength q_t 0 mu theta c u_lo :=
        (abs_le.mp (hcoh u_lo le_rfl)).1
      have hZ_div : (c : ℝ) + δ ≤ (Z : ℝ) / η := by dsimp only [δ] at hbd ⊢; linarith
      have h1 := (le_div_iff₀ hη_pos).mp ((add_le_add_right h1δ (c : ℝ)).trans hZ_div)
      rw [add_mul, div_mul_cancel₀ _ hη_pos.ne'] at h1; linarith
    have hW_gt : u_lo < scaledVirtualWait q₀ lam mu theta c η.toNNReal t ω := by
      rw [scaledVirtualWait_apply, scaledVirtualWaitWithInit_apply,
        ← scaledQueueLength_apply, ← scaledDepClock_apply, ← scaledAbClock_apply]
      exact not_le.mp fun hle ↦ (not_lt_of_ge hcoh_ge)
        ((cohortProcess_lt_iff_virtualWaitPath_le _ hπ₂' h1_ceil hmu hC _ _ u_lo).mpr hle)
    rw [← hu_lo_coe]; exact_mod_cast hW_gt.le
  filter_upwards [hupper, hlower] with η hup hlo
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Steady-state limit of `fluidWaitTime` as $t \to \infty$ across all regimes (`Real.log (lam /
(mu * c)) / theta` when `mu * c < lam`, and `0` when `lam ≤ mu * c`). -/
theorem tendsto_fluidWaitTime_atTop {q₀ lam mu theta c : ℝ}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) :
    Tendsto (fluidWaitTime q₀ lam mu theta c) atTop
      (𝓝 (if mu * c < lam then Real.log (lam / (mu * c)) / theta else 0)) := by
  have hq := tendsto_fluidQueueLength_atTop (q₀ := q₀) (lam := lam) (c := c) hmu hθ
  have harg : Tendsto (fun t ↦ 1 + theta * max (fluidQueueLength q₀ lam mu theta c t - c) 0 /
        (mu * c)) atTop
      (𝓝 (1 + theta * max (fluidQueueSteadyState lam mu theta c - c) 0 / (mu * c))) :=
    tendsto_const_nhds.add
      ((tendsto_const_nhds.mul ((hq.sub tendsto_const_nhds).max tendsto_const_nhds)).div_const _)
  have hpos : 0 < 1 + theta * max (fluidQueueSteadyState lam mu theta c - c) 0 / (mu * c) := by
    have : 0 ≤ theta * max (fluidQueueSteadyState lam mu theta c - c) 0 / (mu * c) := by positivity
    linarith
  have hlim : Tendsto (fluidWaitTime q₀ lam mu theta c) atTop
      (𝓝 (Real.log (1 + theta * max (fluidQueueSteadyState lam mu theta c - c) 0 / (mu * c)) /
        theta)) :=
    ((Real.continuousAt_log hpos.ne').tendsto.comp harg).div_const theta
  convert hlim using 2
  by_cases hover : mu * c < lam
  · simp only [hover, ↓reduceIte, fluidQueueSteadyState_apply]
    have hge : c ≤ (lam - mu * c + theta * c) / theta := (le_div_iff₀ hθ).mpr (by linarith)
    rw [max_eq_left (sub_nonneg.mpr hge)]
    congr 2; field_simp [hθ.ne', (mul_pos hmu hc).ne']; ring
  · simp only [hover, ↓reduceIte, fluidQueueSteadyState_apply]
    have hle : lam / mu ≤ c := (div_le_iff₀ hmu).mpr (by linarith [not_lt.mp hover])
    rw [max_eq_right (sub_nonpos.mpr hle)]; simp

/-- Overloaded steady-state limit of `fluidWaitTime`: when $\lambda > \mu c$, $\lim_{t \to \infty}
w(t) = \frac{1}{\theta} \log(\lambda / (\mu c))$. -/
theorem tendsto_fluidWaitTime_atTop_of_overloaded {q₀ lam mu theta c : ℝ}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (hover : mu * c < lam) :
    Tendsto (fluidWaitTime q₀ lam mu theta c) atTop (𝓝 (Real.log (lam / (mu * c)) / theta)) := by
  simpa [hover] using tendsto_fluidWaitTime_atTop (q₀ := q₀) (lam := lam) hmu hθ hc

private theorem chernoff_poisson_lower_exp {r : ℝ≥0} {a : ℝ} (ha : a ≤ (r : ℝ) / 2) :
    (Po(ℝ, r)).real (Iic a) ≤ Real.exp (-(r : ℝ) / 12) := by
  have h1 := measure_le_le_exp_mul_mgf (X := id) (μ := Po(ℝ, r)) (t := -(1 / 2 : ℝ)) a
    (by norm_num) (integrable_exp_mul_id_map_cast_poissonMeasure r (-(1 / 2 : ℝ)))
  rw [show id = fun x : ℝ ↦ x from rfl, mgf_id_map_cast_poissonMeasure] at h1
  refine h1.trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hexp_half : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 2)
      (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)] : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ))
    rw [one_div, ← Real.exp_neg] at this; norm_num at this; linarith
  nlinarith [r.coe_nonneg]

private theorem chernoff_poisson_upper_exp {r : ℝ≥0} {b : ℝ} (hb : 2 * (r : ℝ) ≤ b) :
    (Po(ℝ, r)).real (Ici b) ≤ Real.exp (-b / 8) := by
  have h1 := measure_ge_le_exp_mul_mgf (X := id) (μ := Po(ℝ, r)) (t := (1 : ℝ)) b
    (by norm_num) (integrable_exp_mul_id_map_cast_poissonMeasure r 1)
  rw [show id = fun x : ℝ ↦ x from rfl, mgf_id_map_cast_poissonMeasure] at h1
  refine h1.trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  nlinarith [r.coe_nonneg]

private theorem virtualWait_tail_bound {mu : ℝ} (hmu : 0 < mu) (q₀Nat : ℕ)
    (lam mu_nn theta c η t : ℝ≥0) (hmu_nn : 0 < mu_nn) (hC : 1 ≤ η * c)
    {u : ℝ≥0}
    (hu_large : 4 * (q₀Nat : ℝ) + 8 * ((η * lam * t : ℝ≥0) : ℝ) ≤
      (mu_nn : ℝ) * ((η * c : ℝ≥0) : ℝ) * ((u - t : ℝ≥0) : ℝ)) :
    (erlangAMeasure mu).real
        {ω | u < scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω} ≤
      2 * Real.exp (-((mu_nn : ℝ) * ((η * c : ℝ≥0) : ℝ) * ((u - t : ℝ≥0) : ℝ)) / 32) := by
  have := isProbabilityMeasure_erlangAMeasure hmu
  let R : ℝ≥0 := mu_nn * (η * c) * (u - t)
  have hR_coe : (R : ℝ) = (mu_nn : ℝ) * ((η * c : ℝ≥0) : ℝ) * ((u - t : ℝ≥0) : ℝ) := by
    dsimp only [R]; push_cast; ring
  let r₁ : ℝ≥0 := η * lam * t
  let A : Set ErlangASpace := {ω | (⌊(servicePRM ω (Ioc (mu_nn * (η * c) * t)
    (mu_nn * (η * c) * u))).toNNReal⌋₊ : ℝ) ≤ (R : ℝ) / 2}
  let B : Set ErlangASpace := {ω | (R : ℝ) / 2 - (q₀Nat : ℝ) ≤
    (⌊(arrivalPRM ω (Ioc 0 r₁)).toNNReal⌋₊ : ℝ)}
  have h1_ceil : 1 ≤ ⌈(η * c : ℝ≥0)⌉₊ := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (zero_lt_one.trans_le hC)).ne'
  have hsub_ae : ∀ᵐ ω ∂erlangAMeasure mu,
      u < scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω → ω ∈ A ∪ B := by
    filter_upwards [ae_isSimpleCountingMeasure_of_isPoissonRandomMeasure
        (isPoissonRandomMeasure_arrivalPRM hmu),
      ae_isSimpleCountingMeasure_of_isPoissonRandomMeasure (isPoissonRandomMeasure_servicePRM hmu),
      ae_isSimpleCountingMeasure_of_isPoissonRandomMeasure (isPoissonRandomMeasure_abandonPRM hmu)]
      with ω hπ₁ hπ₂ hπ₃ hW_gt
    set q := scaledQueueLengthWithInit q₀Nat lam mu_nn theta c η t ω
    set a₂ := scaledDepClockWithInit q₀Nat lam mu_nn theta c η t ω
    set a₃ := scaledAbClockWithInit q₀Nat lam mu_nn theta c η t ω
    have hcoh_ge : ∀ s : ℝ≥0, s ≤ u → ⌈(η * c : ℝ≥0)⌉₊ ≤
        cohortProcess (servicePRM ω) (abandonPRM ω) q mu_nn theta (η * c) a₂ a₃ s := fun s hs ↦ by
      have hW_gt_s : s < virtualWaitPath (servicePRM ω) (abandonPRM ω) q ⌈(η * c : ℝ≥0)⌉₊
          mu_nn theta (η * c) a₂ a₃ := by
        have := hW_gt
        rw [scaledVirtualWaitWithInit_apply, hπ₂.cleanLocallyFinite_eq,
          hπ₃.cleanLocallyFinite_eq] at this
        exact hs.trans_lt this
      exact not_lt.mp fun hlt ↦ not_le_of_gt hW_gt_s
        ((cohortProcess_lt_iff_virtualWaitPath_le _ hπ₂ h1_ceil hmu_nn hC a₂ a₃ s).mp hlt)
    have ha₂_le : a₂ ≤ mu_nn * (η * c) * t := by
      rw [← NNReal.coe_le_coe]; dsimp only [a₂]
      rw [scaledDepClockWithInit_apply, hπ₁.cleanLocallyFinite_eq, hπ₂.cleanLocallyFinite_eq,
        hπ₃.cleanLocallyFinite_eq]
      have h1 := erlangAPathClock₂_le_add_mul hπ₁ hπ₂ hπ₃ q₀Nat (η * lam) mu_nn theta (η * c)
        0 0 0 hC t
      push_cast at h1 ⊢; linarith
    have hc₂_coh : erlangAPathClock₂ (arrivalPRM ω) (servicePRM ω) (abandonPRM ω) q 0 mu_nn theta
        (η * c) 0 a₂ a₃ u = a₂ + mu_nn * (η * c) * u := by
      rw [← NNReal.coe_inj, erlangAPathClock₂_eq_add_integral hπ₁ hπ₂ hπ₃ q 0 mu_nn theta (η * c)
        0 a₂ a₃ hC u]
      have hcongr : ∫ s in (0 : ℝ)..(u : ℝ), (depRate mu_nn (η * c)
            (erlangAPathCount (arrivalPRM ω) (servicePRM ω) (abandonPRM ω) q 0 mu_nn theta (η * c)
              0 a₂ a₃ s.toNNReal) : ℝ) =
          ∫ _ in (0 : ℝ)..(u : ℝ), ((mu_nn * (η * c) : ℝ≥0) : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le u.coe_nonneg] at hs
        have hge := hcoh_ge s.toNNReal (by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]; exact hs.2)
        rw [cohortProcess_eq_erlangAPathCount (π₁ := arrivalPRM ω) (a₁ := 0)] at hge
        rw [depRate_apply, min_eq_right ((Nat.ceil_le).mp hge)]
      rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; push_cast; ring
    have hcons_coh := erlangAPath_poisson_eq_nat_offset hπ₁ hπ₂ hπ₃ q 0 mu_nn theta (η * c) 0 a₂ a₃
      hC u
    rw [hc₂_coh] at hcons_coh
    have hdep_le_q : ⌊(servicePRM ω (Iic (a₂ + mu_nn * (η * c) * u))).toNNReal⌋₊ -
        ⌊(servicePRM ω (Iic a₂)).toNNReal⌋₊ ≤ q := by
      have := hcons_coh.2; simp only [zero_mul, add_zero, Nat.sub_self, add_zero] at this; omega
    have hIoc_le_diff : ⌊(servicePRM ω (Ioc (mu_nn * (η * c) * t)
        (mu_nn * (η * c) * u))).toNNReal⌋₊ ≤
        ⌊(servicePRM ω (Iic (a₂ + mu_nn * (η * c) * u))).toNNReal⌋₊ -
          ⌊(servicePRM ω (Iic a₂)).toNNReal⌋₊ := by
      have hsub_set : Ioc (mu_nn * (η * c) * t) (mu_nn * (η * c) * u) ⊆
          Ioc a₂ (a₂ + mu_nn * (η * c) * u) := fun _ hx ↦
        ⟨ha₂_le.trans_lt hx.1, hx.2.trans le_add_self⟩
      have hdiff_eq : servicePRM ω (Ioc a₂ (a₂ + mu_nn * (η * c) * u)) =
          ((⌊(servicePRM ω (Iic (a₂ + mu_nn * (η * c) * u))).toNNReal⌋₊ -
            ⌊(servicePRM ω (Iic a₂)).toNNReal⌋₊ : ℕ) : ℝ≥0∞) := by
        have hdisj : Disjoint (Iic a₂) (Ioc a₂ (a₂ + mu_nn * (η * c) * u)) :=
          Set.disjoint_left.mpr fun _ hx hy ↦ not_lt_of_ge hx hy.1
        have hadd := measure_union hdisj measurableSet_Ioc (μ := servicePRM ω)
        rw [Iic_union_Ioc_eq_Iic le_self_add, ← hπ₂.natCast_floor_toNNReal_Iic a₂,
          ← hπ₂.natCast_floor_toNNReal_Iic (a₂ + mu_nn * (η * c) * u)] at hadd
        rw [show (⌊(servicePRM ω (Iic (a₂ + mu_nn * (η * c) * u))).toNNReal⌋₊ : ℝ≥0∞) =
            (⌊(servicePRM ω (Iic a₂)).toNNReal⌋₊ : ℝ≥0∞) +
            ((⌊(servicePRM ω (Iic (a₂ + mu_nn * (η * c) * u))).toNNReal⌋₊ -
              ⌊(servicePRM ω (Iic a₂)).toNNReal⌋₊ : ℕ) : ℝ≥0∞) from by
            exact_mod_cast (Nat.add_sub_of_le hcons_coh.1.2.1).symm] at hadd
        exact (ENNReal.add_right_inj (ENNReal.natCast_ne_top _)).mp hadd.symm
      have hnn := ENNReal.toNNReal_mono (ENNReal.natCast_ne_top _)
        ((measure_mono hsub_set).trans hdiff_eq.le)
      rw [ENNReal.toNNReal_natCast] at hnn
      exact_mod_cast (Nat.floor_le (bot_le : (0 : ℝ≥0) ≤ _)).trans hnn
    have hq_le_arr : q ≤ q₀Nat + ⌊(arrivalPRM ω (Ioc 0 r₁)).toNNReal⌋₊ := by
      dsimp only [q]; rw [scaledQueueLengthWithInit_apply, hπ₁.cleanLocallyFinite_eq,
        hπ₂.cleanLocallyFinite_eq, hπ₃.cleanLocallyFinite_eq]
      exact erlangAPathCount_le hπ₁ hπ₂ hπ₃ q₀Nat (η * lam) mu_nn theta (η * c) hC t
    have hchain : (⌊(servicePRM ω (Ioc (mu_nn * (η * c) * t)
        (mu_nn * (η * c) * u))).toNNReal⌋₊ : ℝ) ≤
        (q₀Nat : ℝ) + (⌊(arrivalPRM ω (Ioc 0 r₁)).toNNReal⌋₊ : ℝ) := by
      exact_mod_cast (hIoc_le_diff.trans hdep_le_q).trans hq_le_arr
    by_cases hA : ω ∈ A
    · exact Or.inl hA
    · right
      have hA' : (R : ℝ) / 2 < (⌊(servicePRM ω (Ioc (mu_nn * (η * c) * t)
          (mu_nn * (η * c) * u))).toNNReal⌋₊ : ℝ) := not_le.mp hA
      change (R : ℝ) / 2 - (q₀Nat : ℝ) ≤ (⌊(arrivalPRM ω (Ioc 0 r₁)).toNNReal⌋₊ : ℝ); linarith
  have hmeas_union : (erlangAMeasure mu).real
      {ω | u < scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω} ≤
      (erlangAMeasure mu).real A + (erlangAMeasure mu).real B := by
    have h1 : erlangAMeasure mu {ω | u < scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω} ≤
        erlangAMeasure mu A + erlangAMeasure mu B :=
      (measure_mono_ae (hsub_ae.mono fun _ hω hlt ↦ hω hlt)).trans (measure_union_le A B)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      h1
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h2
  have hlawA := hasLaw_prm_Ioc_real (isPoissonRandomMeasure_servicePRM hmu)
    (mu_nn * (η * c) * t) (mu_nn * (η * c) * u)
  rw [show mu_nn * (η * c) * u - mu_nn * (η * c) * t = R from by dsimp only [R]; rw [mul_tsub]]
    at hlawA
  have hPA : (erlangAMeasure mu).real A ≤ Real.exp (-(R : ℝ) / 12) := by
    have hA_eq : (erlangAMeasure mu).real A = (Po(ℝ, R)).real (Iic ((R : ℝ) / 2)) := by
      rw [← hlawA.map_eq, Measure.real_def, Measure.real_def,
        Measure.map_apply_of_aemeasurable hlawA.aemeasurable measurableSet_Iic]; rfl
    rw [hA_eq]; exact chernoff_poisson_lower_exp le_rfl
  have hlawB := hasLaw_prm_Ioc_real (isPoissonRandomMeasure_arrivalPRM hmu) 0 r₁
  rw [tsub_zero] at hlawB
  have hPB : (erlangAMeasure mu).real B ≤ Real.exp (-(R : ℝ) / 32) := by
    have hB_eq : (erlangAMeasure mu).real B =
        (Po(ℝ, r₁)).real (Ici ((R : ℝ) / 2 - (q₀Nat : ℝ))) := by
      rw [← hlawB.map_eq, Measure.real_def, Measure.real_def,
        Measure.map_apply_of_aemeasurable hlawB.aemeasurable measurableSet_Ici]; rfl
    rw [hB_eq]
    have h2r : 2 * (r₁ : ℝ) ≤ (R : ℝ) / 2 - (q₀Nat : ℝ) := by
      have hq_nn : (0 : ℝ) ≤ (q₀Nat : ℝ) := Nat.cast_nonneg q₀Nat
      have hr1_nn : (0 : ℝ) ≤ ((η * lam * t : ℝ≥0) : ℝ) := (η * lam * t).coe_nonneg
      rw [hR_coe]; dsimp only [r₁]; linarith
    refine (chernoff_poisson_upper_exp h2r).trans (Real.exp_le_exp.mpr ?_)
    have hR4 : (R : ℝ) / 4 ≤ (R : ℝ) / 2 - (q₀Nat : ℝ) := by
      rw [hR_coe]; linarith [(η * lam * t).coe_nonneg]
    linarith
  have h12_le : Real.exp (-(R : ℝ) / 12) ≤ Real.exp (-(R : ℝ) / 32) :=
    Real.exp_le_exp.mpr (by linarith [R.coe_nonneg])
  rw [← hR_coe]; linarith

private theorem lintegral_sq_le_of_exp_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ≥0} (hW : Measurable W) {U₀ α : ℝ}
    (hU₀ : 0 ≤ U₀) (hα : 0 < α)
    (htail : ∀ k : ℕ, P.real {ω | (U₀ + (k : ℝ)) < (W ω : ℝ)} ≤ 2 * Real.exp (-α * (k : ℝ))) :
    ∫⁻ ω, ENNReal.ofReal ((W ω : ℝ) ^ 2) ∂P ≤
      ENNReal.ofReal (U₀ ^ 2 +
        2 * (2 * U₀ + 1 + 4 / α) / (1 - Real.exp (-(α / 2)))) := by
  let r : ℝ := Real.exp (-(α / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  let C : ℝ := 2 * (2 * U₀ + 1 + 4 / α)
  have hC_nn : 0 ≤ C := by positivity
  let c : ℕ → ℝ := fun k ↦ (U₀ + (k : ℝ) + 1) ^ 2 - (U₀ + (k : ℝ)) ^ 2
  have hc_nn : ∀ k, 0 ≤ c k := fun k ↦ by dsimp only [c]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  let S : ℕ → Set Ω := fun k ↦ {ω | U₀ + (k : ℝ) < (W ω : ℝ)}
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    measurableSet_lt measurable_const (measurable_coe_nnreal_real.comp hW)
  have hterm_le : ∀ k : ℕ, c k * (2 * Real.exp (-α * (k : ℝ))) ≤ C * r ^ k := fun k ↦ by
    have hexp_split : Real.exp (-α * (k : ℝ)) = Real.exp (-(α / 2) * (k : ℝ)) * r ^ k := by
      rw [show r ^ k = Real.exp (-(α / 2) * (k : ℝ)) from by
        dsimp only [r]; rw [← Real.exp_nat_mul]; ring_nf]
      rw [← Real.exp_add]; ring_nf
    have hk_exp : (k : ℝ) * Real.exp (-(α / 2) * (k : ℝ)) ≤ 2 / α := by
      have h2 : (α / 2) * (k : ℝ) * Real.exp (-(α / 2) * (k : ℝ)) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_right
          (by linarith [Real.add_one_le_exp ((α / 2) * (k : ℝ))] :
            (α / 2) * (k : ℝ) ≤ Real.exp ((α / 2) * (k : ℝ)))
          (Real.exp_pos (-(α / 2) * (k : ℝ))).le
        rwa [← Real.exp_add, show (α / 2) * (k : ℝ) + -(α / 2) * (k : ℝ) = 0 by ring,
          Real.exp_zero] at hmul
      rw [le_div_iff₀ hα]; linarith
    have hexp_le1 : Real.exp (-(α / 2) * (k : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    have hfront : (2 * U₀ + 1 + 2 * (k : ℝ)) * (2 * Real.exp (-(α / 2) * (k : ℝ))) ≤ C := by
      have h1 : (2 * U₀ + 1) * Real.exp (-(α / 2) * (k : ℝ)) ≤ 2 * U₀ + 1 :=
        mul_le_of_le_one_right (by linarith) hexp_le1
      have h2 : (2 * U₀ + 1 + 2 * (k : ℝ)) * (2 * Real.exp (-(α / 2) * (k : ℝ))) =
          2 * ((2 * U₀ + 1) * Real.exp (-(α / 2) * (k : ℝ))) +
          4 * ((k : ℝ) * Real.exp (-(α / 2) * (k : ℝ))) := by ring
      have h4 : 4 * ((k : ℝ) * Real.exp (-(α / 2) * (k : ℝ))) ≤ 2 * (4 / α) := by
        have := mul_le_mul_of_nonneg_left hk_exp (by norm_num : (0 : ℝ) ≤ 4)
        linarith [show 4 * (2 / α) = 2 * (4 / α) by ring]
      dsimp only [C]; linarith
    have hc_eq : c k = 2 * U₀ + 1 + 2 * (k : ℝ) := by dsimp only [c]; ring
    rw [hc_eq, hexp_split]
    calc (2 * U₀ + 1 + 2 * (k : ℝ)) * (2 * (Real.exp (-(α / 2) * (k : ℝ)) * r ^ k))
        = ((2 * U₀ + 1 + 2 * (k : ℝ)) * (2 * Real.exp (-(α / 2) * (k : ℝ)))) * r ^ k := by ring
      _ ≤ C * r ^ k := mul_le_mul_of_nonneg_right hfront (pow_nonneg hr0 k)
  have hpwise : ∀ ω : Ω, ENNReal.ofReal ((W ω : ℝ) ^ 2) ≤
      ENNReal.ofReal (U₀ ^ 2) +
        ∑' k : ℕ, (S k).indicator (fun _ ↦ ENNReal.ofReal (c k)) ω := fun ω ↦ by
    rcases le_or_gt (W ω : ℝ) U₀ with hle | hgt
    · exact (ENNReal.ofReal_le_ofReal (by nlinarith [(W ω).coe_nonneg])).trans le_self_add
    let n : ℕ := ⌈(W ω : ℝ) - U₀⌉₊
    have hn_le : (W ω : ℝ) ≤ U₀ + (n : ℝ) := by linarith [Nat.le_ceil ((W ω : ℝ) - U₀)]
    have hn_mem : ∀ k ∈ Finset.range n, ω ∈ S k := fun k hk ↦ by
      have hlt : (k : ℝ) < (W ω : ℝ) - U₀ := (Nat.lt_ceil).mp (Finset.mem_range.mp hk)
      change U₀ + (k : ℝ) < (W ω : ℝ); linarith
    have hteles : U₀ ^ 2 + ∑ k ∈ Finset.range n, c k = (U₀ + (n : ℝ)) ^ 2 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ih]; dsimp only [c]; push_cast; ring
    have hfin_le : ENNReal.ofReal ((W ω : ℝ) ^ 2) ≤
        ENNReal.ofReal (U₀ ^ 2) + ∑ k ∈ Finset.range n, ENNReal.ofReal (c k) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hc_nn k),
        ← ENNReal.ofReal_add (sq_nonneg U₀) (Finset.sum_nonneg fun k _ ↦ hc_nn k), hteles]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [(W ω).coe_nonneg])
    refine hfin_le.trans ?_
    gcongr
    calc ∑ k ∈ Finset.range n, ENNReal.ofReal (c k)
        = ∑ k ∈ Finset.range n, (S k).indicator (fun _ ↦ ENNReal.ofReal (c k)) ω :=
          Finset.sum_congr rfl fun k hk ↦ by rw [indicator_of_mem (hn_mem k hk)]
      _ ≤ ∑' k : ℕ, (S k).indicator (fun _ ↦ ENNReal.ofReal (c k)) ω := sum_le_tsum _
  have h1 := lintegral_mono (μ := P) hpwise
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun k ↦ (measurable_const.indicator (hS_meas k)).aemeasurable] at h1
  have hgeom : ∑' k : ℕ, ENNReal.ofReal (c k) * P (S k) ≤
      ENNReal.ofReal (C / (1 - r)) := by
    calc ∑' k : ℕ, ENNReal.ofReal (c k) * P (S k)
        ≤ ∑' k : ℕ, ENNReal.ofReal C * ENNReal.ofReal r ^ k := tsum_le_tsum fun k ↦ by
          rw [← ENNReal.ofReal_toReal (measure_ne_top P (S k)), ← Measure.real_def,
            ← ENNReal.ofReal_mul (hc_nn k), ← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_mul hC_nn]
          exact ENNReal.ofReal_le_ofReal
            ((mul_le_mul_of_nonneg_left (htail k) (hc_nn k)).trans (hterm_le k))
      _ = ENNReal.ofReal C * (1 - ENNReal.ofReal r)⁻¹ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      _ = ENNReal.ofReal (C / (1 - r)) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hr0,
            ← ENNReal.ofReal_inv_of_pos h1r_pos, ← ENNReal.ofReal_mul hC_nn, div_eq_mul_inv]
  have h2 : ∫⁻ ω, ENNReal.ofReal ((W ω : ℝ) ^ 2) ∂P ≤
      ENNReal.ofReal (U₀ ^ 2) + ∑' k : ℕ, ENNReal.ofReal (c k) * P (S k) := by
    refine h1.trans_eq (congrArg (ENNReal.ofReal (U₀ ^ 2) + ·) (tsum_congr fun k ↦ ?_))
    rw [lintegral_indicator (hS_meas k), setLIntegral_const]
  refine h2.trans ((add_le_add_right hgeom _).trans_eq ?_)
  rw [← ENNReal.ofReal_add (sq_nonneg U₀) (div_nonneg hC_nn h1r_pos.le)]

/-- Uniform $L^2$ bound for `scaledVirtualWaitWithInit`: whenever `0 < mu`, `0 < mu_nn`, and
`1 ≤ η * c`, `scaledVirtualWaitWithInit` lies in $L^2$ with an explicit bound depending only on
`q₀Nat / (η * c)`, `lam * t / c`, `mu_nn`, and `t`. -/
theorem memLp_and_integral_sq_scaledVirtualWaitWithInit_le {mu : ℝ} (hmu : 0 < mu)
    (q₀Nat : ℕ) (lam mu_nn theta c η t : ℝ≥0) (hmu_nn : 0 < mu_nn) (hC : 1 ≤ η * c)
    {B₀ : ℝ} (hB₀_nn : 0 ≤ B₀)
    (hB₀ : 4 * (q₀Nat : ℝ) + 8 * ((η * lam * t : ℝ≥0) : ℝ) ≤
      (mu_nn : ℝ) * ((η * c : ℝ≥0) : ℝ) * B₀) :
    MemLp (fun ω ↦ (scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω : ℝ)) 2
        (erlangAMeasure mu) ∧
      ∫ ω, (scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω : ℝ) ^ 2 ∂erlangAMeasure mu ≤
        ((t : ℝ) + B₀ + 1) ^ 2 +
          2 * (2 * ((t : ℝ) + B₀ + 1) + 1 + 4 / ((mu_nn : ℝ) / 32)) /
            (1 - Real.exp (-((mu_nn : ℝ) / 32 / 2))) := by
  have := isProbabilityMeasure_erlangAMeasure hmu
  let U₀ : ℝ := (t : ℝ) + B₀ + 1
  have hU₀ : 0 ≤ U₀ := by positivity
  have hα : 0 < (mu_nn : ℝ) / 32 := by exact_mod_cast div_pos hmu_nn (by norm_num)
  have htail : ∀ k : ℕ, (erlangAMeasure mu).real
      {ω | U₀ + (k : ℝ) < (scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω : ℝ)} ≤
      2 * Real.exp (-((mu_nn : ℝ) / 32) * (k : ℝ)) := fun k ↦ by
    let u : ℝ≥0 := (U₀ + (k : ℝ)).toNNReal
    have hu_coe : (u : ℝ) = U₀ + (k : ℝ) := Real.coe_toNNReal _ (by positivity)
    have htu : t < u := by rw [← NNReal.coe_lt_coe, hu_coe]; dsimp only [U₀]; linarith
    have hut_coe : ((u - t : ℝ≥0) : ℝ) = B₀ + 1 + (k : ℝ) := by
      rw [NNReal.coe_sub htu.le, hu_coe]; dsimp only [U₀]; ring
    have hset : {ω | U₀ + (k : ℝ) < (scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω : ℝ)} =
        {ω | u < scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, ← NNReal.coe_lt_coe, hu_coe]
    rw [hset]
    have hlarge : 4 * (q₀Nat : ℝ) + 8 * ((η * lam * t : ℝ≥0) : ℝ) ≤
        (mu_nn : ℝ) * ((η * c : ℝ≥0) : ℝ) * ((u - t : ℝ≥0) : ℝ) := by
      rw [hut_coe]
      nlinarith [mul_nonneg mu_nn.coe_nonneg (η * c).coe_nonneg, Nat.cast_nonneg (α := ℝ) k]
    refine (virtualWait_tail_bound hmu q₀Nat lam mu_nn theta c η t hmu_nn hC hlarge).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hC' : (1 : ℝ) ≤ ((η * c : ℝ≥0) : ℝ) := by exact_mod_cast hC
    rw [hut_coe]
    have h1 : (mu_nn : ℝ) * (k : ℝ) ≤ (mu_nn : ℝ) * ((η * c : ℝ≥0) : ℝ) * (B₀ + 1 + (k : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (by linarith : (k : ℝ) ≤ B₀ + 1 + (k : ℝ)) mu_nn.coe_nonneg
      nlinarith [mul_nonneg mu_nn.coe_nonneg (by linarith : 0 ≤ B₀ + 1 + (k : ℝ))]
    linarith
  have hlint := lintegral_sq_le_of_exp_tail
    (measurable_scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t) hU₀ hα htail
  have hmeas_real : Measurable fun ω ↦
      (scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω : ℝ) :=
    measurable_coe_nnreal_real.comp
      (measurable_scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t)
  have hint_sq : Integrable (fun ω ↦
      (scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω : ℝ) ^ 2) (erlangAMeasure mu) := by
    refine ⟨(hmeas_real.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : (fun ω ↦ ‖(scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω : ℝ) ^ 2‖ₑ) =
        fun ω ↦ ENNReal.ofReal
          ((scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω : ℝ) ^ 2) :=
      funext fun ω ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
    rw [hrew]; exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq hmeas_real.aestronglyMeasurable).mpr hint_sq, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hmeas_real.pow_const 2).aestronglyMeasurable]
  have h1r : 0 < 1 - Real.exp (-((mu_nn : ℝ) / 32 / 2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hrhs_nn : 0 ≤ U₀ ^ 2 +
      2 * (2 * U₀ + 1 + 4 / ((mu_nn : ℝ) / 32)) /
        (1 - Real.exp (-((mu_nn : ℝ) / 32 / 2))) := by
    positivity
  exact ((ENNReal.toReal_le_toReal (hlint.trans_lt ENNReal.ofReal_lt_top).ne
    ENNReal.ofReal_ne_top).mpr hlint).trans_eq (ENNReal.toReal_ofReal hrhs_nn)

/-- $L^2$ integrability of `scaledVirtualWait` whenever `0 < mu`, `0 < mu_nn`, and `1 ≤ η * c`. -/
theorem memLp_scaledVirtualWait_two {mu : ℝ} (hmu : 0 < mu)
    (q₀ lam mu_nn theta c η t : ℝ≥0) (hmu_nn : 0 < mu_nn) (hC : 1 ≤ η * c) :
    MemLp (fun ω ↦ (scaledVirtualWait q₀ lam mu_nn theta c η t ω : ℝ)) 2 (erlangAMeasure mu) := by
  have hmc_pos : (0 : ℝ) < (mu_nn : ℝ) * ((η * c : ℝ≥0) : ℝ) :=
    mul_pos (by exact_mod_cast hmu_nn) (by exact_mod_cast zero_lt_one.trans_le hC)
  let B₀ : ℝ := (4 * (⌊(η * q₀ : ℝ≥0)⌋₊ : ℝ) + 8 * ((η * lam * t : ℝ≥0) : ℝ)) /
    ((mu_nn : ℝ) * ((η * c : ℝ≥0) : ℝ))
  simp_rw [scaledVirtualWait_apply]
  exact (memLp_and_integral_sq_scaledVirtualWaitWithInit_le hmu ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu_nn theta
    c η t hmu_nn hC (by positivity : 0 ≤ B₀)
    (by dsimp only [B₀]; rw [mul_div_cancel₀ _ hmc_pos.ne'])).1

/-- Expectation convergence $\mathbb{E}[W^\eta(t)] \to w(t)$ as $\eta \to \infty$ (together with
$L^1$ convergence). -/
theorem tendsto_integral_abs_scaledVirtualWait_sub {q₀ lam mu theta c : ℝ≥0}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (t : ℝ≥0) :
    Tendsto (fun η : ℝ ↦ ∫ ω,
        |(scaledVirtualWait q₀ lam mu theta c η.toNNReal t ω : ℝ) -
          fluidWaitTime q₀ lam mu theta c t| ∂erlangAMeasure mu) atTop (𝓝 0) ∧
      Tendsto (fun η : ℝ ↦
          ∫ ω, (scaledVirtualWait q₀ lam mu theta c η.toNNReal t ω : ℝ) ∂erlangAMeasure mu)
        atTop (𝓝 (fluidWaitTime q₀ lam mu theta c t)) := by
  have hmu' : (0 : ℝ) < (mu : ℝ) := by exact_mod_cast hmu
  have hθ' : (0 : ℝ) < (theta : ℝ) := by exact_mod_cast hθ
  have hc' : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have := isProbabilityMeasure_erlangAMeasure hmu'
  let B₀ : ℝ := (4 * (q₀ : ℝ) + 8 * (lam : ℝ) * (t : ℝ)) / ((mu : ℝ) * (c : ℝ))
  refine tendsto_integral_abs_sub_of_ae_tendsto_of_memLp_sq_bdd
    (M := ((t : ℝ) + B₀ + 1) ^ 2 +
      2 * (2 * ((t : ℝ) + B₀ + 1) + 1 + 4 / ((mu : ℝ) / 32)) /
        (1 - Real.exp (-((mu : ℝ) / 32 / 2))))
    (fluidWaitTime_nonneg hmu' hθ' hc' t)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)
    (ae_tendsto_scaledVirtualWait hmu hθ hc t) ?_
  filter_upwards [eventually_ge_atTop (max 1 (1 / (c : ℝ)))] with η hη
  obtain ⟨hη_pos, hC⟩ := one_le_toNNReal_mul_of_ge hc hη
  have hη_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη_pos.le
  have hB₀_le : 4 * (⌊(η.toNNReal * q₀ : ℝ≥0)⌋₊ : ℝ) + 8 * ((η.toNNReal * lam * t : ℝ≥0) : ℝ) ≤
      (mu : ℝ) * ((η.toNNReal * c : ℝ≥0) : ℝ) * B₀ := by
    have hfl : (⌊(η.toNNReal * q₀ : ℝ≥0)⌋₊ : ℝ) ≤ η * (q₀ : ℝ) := by
      have h1 : (⌊(η.toNNReal * q₀ : ℝ≥0)⌋₊ : ℝ) ≤ ((η.toNNReal * q₀ : ℝ≥0) : ℝ) := by
        exact_mod_cast (Nat.floor_le bot_le : (⌊(η.toNNReal * q₀ : ℝ≥0)⌋₊ : ℝ≥0) ≤ _)
      rwa [NNReal.coe_mul, hη_coe] at h1
    have hrhs : (mu : ℝ) * ((η.toNNReal * c : ℝ≥0) : ℝ) * B₀ =
        η * (4 * (q₀ : ℝ) + 8 * (lam : ℝ) * (t : ℝ)) := by
      dsimp only [B₀]; push_cast; rw [hη_coe]
      have hmc : (mu : ℝ) * (c : ℝ) ≠ 0 := (mul_pos hmu' hc').ne'
      field_simp
    rw [hrhs]; push_cast; rw [hη_coe]; linarith
  simp_rw [scaledVirtualWait_apply]
  exact memLp_and_integral_sq_scaledVirtualWaitWithInit_le hmu' ⌊(η.toNNReal * q₀ : ℝ≥0)⌋₊
    lam mu theta c η.toNNReal t hmu hC (by positivity) hB₀_le

/-- Expectation limit for the virtual waiting time: $\mathbb{E}[W^\eta(t)] \to w(t)$ as
$\eta \to \infty$. -/
theorem tendsto_integral_scaledVirtualWait {q₀ lam mu theta c : ℝ≥0}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (t : ℝ≥0) :
    Tendsto (fun η : ℝ ↦
        ∫ ω, (scaledVirtualWait q₀ lam mu theta c η.toNNReal t ω : ℝ) ∂erlangAMeasure mu)
      atTop (𝓝 (fluidWaitTime q₀ lam mu theta c t)) :=
  (tendsto_integral_abs_scaledVirtualWait_sub hmu hθ hc t).2

end Papers.arxiv_2308_04684
