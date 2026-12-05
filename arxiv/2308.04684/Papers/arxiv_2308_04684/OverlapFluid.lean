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

public import Papers.arxiv_2308_04684.FluidWaitLimit
public import Papers.arxiv_2308_04684.OverlapMomentDecomp

/-!
# Fluid Mean Number of Overlapping Customers and Special-System Limits (Section 3.1)

Formalizes the exact finite-$\eta$ and unscaled overlap expectation formulas
(`\eqref{overlap_process}`, `mainArxiv0809.tex:456-465, 515-516`), the Halfin–Whitt fluid overlap
mean limit and steady-state regime classification (`\label{overlap_fluid}`,
`\eqref{eq:number-steady-state}`, `mainArxiv0809.tex:500-535`), the non-deterministic almost-sure
limit of $O^\eta(t) / \eta$ (`mainArxiv0809.tex:535`), and the infinite-server ($M/M/\infty$ vs.
$\theta = \mu$), Erlang-B ($\theta \to \infty$), and Erlang-C ($\theta \to 0^+$) asymptotic
specializations (`mainArxiv0809.tex:540-558`) of Ko, Pender, and Xu (2023), `arXiv:2308.04684v1`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2308_04684.memLp_scaledOverlapProcessWithInit_two`,
  `memLp_scaledOverlapProcess_two`, `memLp_overlapProcess_two`
- `Papers.arxiv_2308_04684.integral_scaledOverlapProcessWithInit`,
  `integral_scaledOverlapProcess`, `integral_overlapProcess`
- `Papers.arxiv_2308_04684.fluidOverlapMean`, `fluidOverlapMean_eq_log`,
  `fluidOverlapSteadyState`
- `Papers.arxiv_2308_04684.tendsto_integral_scaledOverlapProcess_div`,
  `tendsto_fluidOverlapMean_atTop`, `ae_tendsto_scaledOverlapProcess_div`,
  `integral_and_variance_scaledOverlapFluidLimit`
- `Papers.arxiv_2308_04684.tendsto_fluidOverlapSteadyState_c_atTop`,
  `fluidQueueLength_theta_eq_mu`, `fluidOverlap_theta_eq_mu_contrast`
- `Papers.arxiv_2308_04684.tendsto_fluidQueueSteadyState_theta_atTop`,
  `tendsto_fluidOverlapSteadyState_theta_atTop`
- `Papers.arxiv_2308_04684.tendsto_fluidOverlapSteadyState_theta_nhdsWithin_zero`,
  `tendsto_fluidOverlapSteadyState_theta_nhdsWithin_zero_of_gt`

## Source correspondence

- Equation `\eqref{overlap_process}` and exact unscaled mean (`mainArxiv0809.tex:456-465`)
- Equation `\eqref{eq:3-3}` (`mainArxiv0809.tex:494-496`)
- Fluid overlap limit `\label{overlap_fluid}` and `\eqref{eq:number-steady-state}`
  (`mainArxiv0809.tex:500-533`)
- Randomness of $O^\eta(t) / \eta$ without expectation (`mainArxiv0809.tex:535`)
- Special-case queueing limits: $M/M/\infty$ ($c \to \infty$ vs. $\theta = \mu$), Erlang-B
  ($\theta \to \infty$), and Erlang-C ($\theta \to 0^+$) (`mainArxiv0809.tex:540-558`)

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2308_04684

/-! ### 1. Exact finite-$\eta$ and unscaled overlap integrability and expectation -/

/-- $L^2$ integrability of `scaledVirtualWaitWithInit` under `erlangAMeasure mu` whenever
`0 < mu`, `0 < mu_nn`, and `1 ≤ η * c`. -/
theorem memLp_scaledVirtualWaitWithInit_two {mu : ℝ} (hmu : 0 < mu) (q₀Nat : ℕ)
    (lam mu_nn theta c η t : ℝ≥0) (hmu_nn : 0 < mu_nn) (hC : 1 ≤ η * c) :
    MemLp (fun ω ↦ (scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω : ℝ)) 2
      (erlangAMeasure mu) := by
  have hmc_pos : (0 : ℝ) < (mu_nn : ℝ) * ((η * c : ℝ≥0) : ℝ) :=
    mul_pos (by exact_mod_cast hmu_nn) (by exact_mod_cast zero_lt_one.trans_le hC)
  let B₀ : ℝ := (4 * (q₀Nat : ℝ) + 8 * ((η * lam * t : ℝ≥0) : ℝ)) /
    ((mu_nn : ℝ) * ((η * c : ℝ≥0) : ℝ))
  exact (memLp_and_integral_sq_scaledVirtualWaitWithInit_le hmu q₀Nat lam mu_nn theta c η t
    hmu_nn hC (by positivity : 0 ≤ B₀) (by dsimp only [B₀]; rw [mul_div_cancel₀ _ hmc_pos.ne'])).1

private theorem indepFun_virtualServiceTime_wait_queue_withInit {mu : ℝ} (hmu : 0 < mu)
    (q₀Nat : ℕ) (lam mu_nn theta c η t : ℝ≥0) :
    IndepFun virtualServiceTime
      (fun ω ↦ (scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω,
        (scaledQueueLengthWithInit q₀Nat lam mu_nn theta c η t ω : ℝ)))
      (erlangAMeasure mu) := by
  have hswap : Measurable fun p : ℕ × ℝ≥0 ↦ (p.2, (p.1 : ℝ)) := measurable_snd.prodMk
    ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp measurable_fst)
  exact (indepFun_virtualServiceTime_queue_wait_withInit hmu q₀Nat lam mu_nn theta c η t).comp
    measurable_id hswap

/-- $L^2$ integrability of `scaledOverlapProcessWithInit` under `erlangAMeasure mu` whenever
`0 < mu`, `0 < mu_nn`, and `1 ≤ η * c`. -/
theorem memLp_scaledOverlapProcessWithInit_two {mu : ℝ} (hmu : 0 < mu) (q₀Nat : ℕ)
    (lam mu_nn theta c η t : ℝ≥0) (hmu_nn : 0 < mu_nn) (hC : 1 ≤ η * c) :
    MemLp (scaledOverlapProcessWithInit q₀Nat lam mu_nn theta c η t) 2 (erlangAMeasure mu) := by
  have := isProbabilityMeasure_erlangAMeasure hmu
  have hmem := (variance_overlap_eq (η * lam) hmu
    (isPoissonRandomMeasure_postArrivalPRM hmu (η * lam * t)) (hasLaw_virtualServiceTime hmu)
    (memLp_scaledVirtualWaitWithInit_two hmu q₀Nat lam mu_nn theta c η t hmu_nn hC)
    (memLp_scaledQueueLengthWithInit_two hmu q₀Nat lam mu_nn theta c η t hC)
    (indepFun_postArrivalPRM_service_wait_queue_withInit hmu q₀Nat lam mu_nn theta c η t hC)
    (indepFun_virtualServiceTime_wait_queue_withInit hmu q₀Nat lam mu_nn theta c η t)).1
  exact hmem.ae_eq (Eventually.of_forall fun ω ↦
    (scaledOverlapProcessWithInit_eq_postArrivalPRM q₀Nat lam mu_nn theta c η t ω).symm)

/-- $L^2$ integrability of `scaledOverlapProcess` under `erlangAMeasure mu` whenever `0 < mu`,
`0 < mu_nn`, and `1 ≤ η * c`. -/
theorem memLp_scaledOverlapProcess_two {mu : ℝ} (hmu : 0 < mu)
    (q₀ lam mu_nn theta c η t : ℝ≥0) (hmu_nn : 0 < mu_nn) (hC : 1 ≤ η * c) :
    MemLp (scaledOverlapProcess q₀ lam mu_nn theta c η t) 2 (erlangAMeasure mu) := by
  rw [scaledOverlapProcess_def]
  exact memLp_scaledOverlapProcessWithInit_two hmu ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu_nn theta c η t
    hmu_nn hC

/-- $L^2$ integrability of the unscaled `overlapProcess` under `erlangAMeasure mu` whenever
`0 < mu`, `0 < mu_nn`, and `1 ≤ c`. -/
theorem memLp_overlapProcess_two {mu : ℝ} (hmu : 0 < mu) (q₀Nat : ℕ)
    (lam mu_nn theta c t : ℝ≥0) (hmu_nn : 0 < mu_nn) (hc : 1 ≤ c) :
    MemLp (overlapProcess q₀Nat lam mu_nn theta c t) 2 (erlangAMeasure mu) := by
  rw [overlapProcess_def]
  exact memLp_scaledOverlapProcessWithInit_two hmu q₀Nat lam mu_nn theta c 1 t hmu_nn
    (by simpa using hc)

/-- Exact finite-$\eta$ expectation of `scaledOverlapProcessWithInit`:
$\mathbb{E}[O^\eta(t)] = \frac{\eta \lambda}{\mu} + \eta \lambda \mathbb{E}[W^\eta(t)] +
\mathbb{E}[Q^\eta(t)]$ whenever `0 < mu`, `0 < mu_nn`, and `1 ≤ η * c`. -/
theorem integral_scaledOverlapProcessWithInit {mu : ℝ} (hmu : 0 < mu) (q₀Nat : ℕ)
    (lam mu_nn theta c η t : ℝ≥0) (hmu_nn : 0 < mu_nn) (hC : 1 ≤ η * c) :
    ∫ ω, scaledOverlapProcessWithInit q₀Nat lam mu_nn theta c η t ω ∂erlangAMeasure mu =
      ((η * lam : ℝ≥0) : ℝ) / mu +
        ((η * lam : ℝ≥0) : ℝ) *
          (∫ ω, (scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω : ℝ)
            ∂erlangAMeasure mu) +
        ∫ ω, (scaledQueueLengthWithInit q₀Nat lam mu_nn theta c η t ω : ℝ) ∂erlangAMeasure mu := by
  have := isProbabilityMeasure_erlangAMeasure hmu
  simp_rw [scaledOverlapProcessWithInit_eq_postArrivalPRM]
  exact integral_overlap_eq (η * lam) hmu
    (isPoissonRandomMeasure_postArrivalPRM hmu (η * lam * t)) (hasLaw_virtualServiceTime hmu)
    (memLp_scaledVirtualWaitWithInit_two hmu q₀Nat lam mu_nn theta c η t hmu_nn hC)
    (memLp_scaledQueueLengthWithInit_two hmu q₀Nat lam mu_nn theta c η t hC)
    (indepFun_postArrivalPRM_service_wait_queue_withInit hmu q₀Nat lam mu_nn theta c η t hC)
    (indepFun_virtualServiceTime_wait_queue_withInit hmu q₀Nat lam mu_nn theta c η t)

/-- Exact finite-$\eta$ expectation of `scaledOverlapProcess`:
$\mathbb{E}[O^\eta(t)] = \frac{\eta \lambda}{\mu} + \eta \lambda \mathbb{E}[W^\eta(t)] +
\mathbb{E}[Q^\eta(t)]$ whenever `0 < mu`, `0 < mu_nn`, and `1 ≤ η * c`. -/
theorem integral_scaledOverlapProcess {mu : ℝ} (hmu : 0 < mu)
    (q₀ lam mu_nn theta c η t : ℝ≥0) (hmu_nn : 0 < mu_nn) (hC : 1 ≤ η * c) :
    ∫ ω, scaledOverlapProcess q₀ lam mu_nn theta c η t ω ∂erlangAMeasure mu =
      ((η * lam : ℝ≥0) : ℝ) / mu +
        ((η * lam : ℝ≥0) : ℝ) *
          (∫ ω, (scaledVirtualWait q₀ lam mu_nn theta c η t ω : ℝ) ∂erlangAMeasure mu) +
        ∫ ω, (scaledQueueLength q₀ lam mu_nn theta c η t ω : ℝ) ∂erlangAMeasure mu := by
  simp_rw [scaledOverlapProcess_apply, scaledVirtualWait_apply, scaledQueueLength_apply]
  exact integral_scaledOverlapProcessWithInit hmu ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu_nn theta c η t
    hmu_nn hC

/-- Exact expectation of the unscaled `overlapProcess`:
$\mathbb{E}[O(t)] = \frac{\lambda}{\mu} + \lambda \mathbb{E}[W(t)] + \mathbb{E}[Q(t)]$ whenever
`0 < mu`, `0 < mu_nn`, and `1 ≤ c`. -/
theorem integral_overlapProcess {mu : ℝ} (hmu : 0 < mu) (q₀Nat : ℕ)
    (lam mu_nn theta c t : ℝ≥0) (hmu_nn : 0 < mu_nn) (hc : 1 ≤ c) :
    ∫ ω, overlapProcess q₀Nat lam mu_nn theta c t ω ∂erlangAMeasure mu =
      (lam : ℝ) / mu +
        (lam : ℝ) *
          (∫ ω, (scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c 1 t ω : ℝ)
            ∂erlangAMeasure mu) +
        ∫ ω, (scaledQueueLengthWithInit q₀Nat lam mu_nn theta c 1 t ω : ℝ) ∂erlangAMeasure mu := by
  simp_rw [overlapProcess_apply]
  simpa using integral_scaledOverlapProcessWithInit hmu q₀Nat lam mu_nn theta c 1 t hmu_nn
    (by simpa using hc)

/-! ### 2. Fluid overlap mean, steady state, and Halfin–Whitt asymptotic limits -/

/-- Limiting fluid mean number of overlapping customers
$\frac{\lambda}{\mu} + \lambda w(t) + q(t)$ at time `t`. -/
def fluidOverlapMean (q₀ lam mu theta c t : ℝ) : ℝ :=
  lam / mu + lam * fluidWaitTime q₀ lam mu theta c t + fluidQueueLength q₀ lam mu theta c t
/-- Defining equation for `fluidOverlapMean`. -/
theorem fluidOverlapMean_def (q₀ lam mu theta c : ℝ) : fluidOverlapMean q₀ lam mu theta c =
    fun t ↦ lam / mu + lam * fluidWaitTime q₀ lam mu theta c t +
      fluidQueueLength q₀ lam mu theta c t := by rfl
/-- Evaluation formula for `fluidOverlapMean`. -/
@[simp] theorem fluidOverlapMean_apply (q₀ lam mu theta c t : ℝ) :
    fluidOverlapMean q₀ lam mu theta c t =
      lam / mu + lam * fluidWaitTime q₀ lam mu theta c t +
        fluidQueueLength q₀ lam mu theta c t := by rfl

/-- Logarithmic expansion of `fluidOverlapMean` in terms of `fluidQueueLength`:
$\frac{\lambda}{\mu} + \frac{\lambda}{\theta} \log(1 + \frac{\theta (q(t) - c)^+}{\mu c}) +
q(t)$. -/
theorem fluidOverlapMean_eq_log (q₀ lam mu theta c t : ℝ) :
    fluidOverlapMean q₀ lam mu theta c t =
      lam / mu + (lam / theta) *
        Real.log (1 + theta * max (fluidQueueLength q₀ lam mu theta c t - c) 0 / (mu * c)) +
        fluidQueueLength q₀ lam mu theta c t := by
  rw [fluidOverlapMean_apply, fluidWaitTime_apply]; ring

/-- Nonnegativity of `fluidOverlapMean` on `[0, ∞)` under nonnegative initial queue and arrival
rate and positive service, abandonment, and staffing parameters. -/
theorem fluidOverlapMean_nonneg {q₀ lam mu theta c t : ℝ} (hq₀ : 0 ≤ q₀) (hlam : 0 ≤ lam)
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (ht : 0 ≤ t) :
    0 ≤ fluidOverlapMean q₀ lam mu theta c t := by
  rw [fluidOverlapMean_apply]
  have hw := fluidWaitTime_nonneg (q₀ := q₀) (lam := lam) hmu hθ hc t
  have hq := fluidQueueLength_nonneg hq₀ hlam hmu hθ hc ht
  positivity

/-- Global continuity of `fluidOverlapMean` in `t` when `0 < mu`, `0 < theta`, and `0 < c`. -/
theorem continuous_fluidOverlapMean {q₀ lam mu theta c : ℝ} (hmu : 0 < mu) (hθ : 0 < theta)
    (hc : 0 < c) : Continuous (fluidOverlapMean q₀ lam mu theta c) := by
  have hq := continuous_fluidQueueLength (q₀ := q₀) (lam := lam) (c := c) hmu hθ
  have hw : Continuous (fluidWaitTime q₀ lam mu theta c) := by
    rw [fluidWaitTime_def]
    refine (Continuous.log ?_ fun t ↦ ?_).div_const theta
    · exact continuous_const.add
        ((continuous_const.mul ((hq.sub continuous_const).max continuous_const)).div_const _)
    · have : 0 ≤ theta * max (fluidQueueLength q₀ lam mu theta c t - c) 0 / (mu * c) := by
        positivity
      linarith
  rw [fluidOverlapMean_def]
  exact (continuous_const.add (continuous_const.mul hw)).add hq

/-- Steady-state fluid mean number of overlapping customers:
$\frac{\lambda}{\mu} + \frac{\lambda}{\theta} \log(\frac{\lambda}{\mu c}) + c +
\frac{\lambda - \mu c}{\theta}$ when $\mu c < \lambda$, and $\frac{2 \lambda}{\mu}$ when
$\lambda \le \mu c$. -/
def fluidOverlapSteadyState (lam mu theta c : ℝ) : ℝ :=
  if mu * c < lam then
    lam / mu + (lam / theta) * Real.log (lam / (mu * c)) + c + (lam - mu * c) / theta
  else 2 * lam / mu
/-- Defining equation for `fluidOverlapSteadyState`. -/
theorem fluidOverlapSteadyState_def (lam mu theta c : ℝ) :
    fluidOverlapSteadyState lam mu theta c =
      if mu * c < lam then
        lam / mu + (lam / theta) * Real.log (lam / (mu * c)) + c + (lam - mu * c) / theta
      else 2 * lam / mu := by rfl
/-- Evaluation formula for `fluidOverlapSteadyState`. -/
@[simp] theorem fluidOverlapSteadyState_apply (lam mu theta c : ℝ) :
    fluidOverlapSteadyState lam mu theta c =
      if mu * c < lam then
        lam / mu + (lam / theta) * Real.log (lam / (mu * c)) + c + (lam - mu * c) / theta
      else 2 * lam / mu := by rfl

/-- Underloaded and critically loaded evaluation (`lam ≤ mu * c`) of `fluidOverlapSteadyState`,
matching the infinite-server steady-state overlap mean `2 * lam / mu` independently of `c` and
`theta`. -/
theorem fluidOverlapSteadyState_of_le {lam mu theta c : ℝ} (h : lam ≤ mu * c) :
    fluidOverlapSteadyState lam mu theta c = 2 * lam / mu := by
  simp [not_lt.mpr h]

/-- Overloaded evaluation (`mu * c < lam`) of `fluidOverlapSteadyState`. -/
theorem fluidOverlapSteadyState_of_gt {lam mu theta c : ℝ} (h : mu * c < lam) :
    fluidOverlapSteadyState lam mu theta c =
      lam / mu + (lam / theta) * Real.log (lam / (mu * c)) + c + (lam - mu * c) / theta := by
  simp [h]

/-- Nonnegativity of `fluidOverlapSteadyState` for `0 ≤ lam`, `0 < mu`, `0 < theta`, `0 < c`. -/
theorem fluidOverlapSteadyState_nonneg {lam mu theta c : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (hθ : 0 < theta) (hc : 0 < c) : 0 ≤ fluidOverlapSteadyState lam mu theta c := by
  by_cases hover : mu * c < lam
  · rw [fluidOverlapSteadyState_of_gt hover]
    have hlog : 0 ≤ Real.log (lam / (mu * c)) :=
      Real.log_nonneg ((one_le_div (mul_pos hmu hc)).mpr hover.le)
    have hsub : 0 ≤ lam - mu * c := sub_nonneg.mpr hover.le
    positivity
  · rw [fluidOverlapSteadyState_of_le (not_lt.mp hover)]
    positivity

/-- Halfin–Whitt fluid limit for the transient expected overlap count: as $\eta \to \infty$,
$\frac{1}{\eta} \mathbb{E}[O^\eta(t)] \to \lambda / \mu + \lambda w(t) + q(t)$ for
$0 < \mu, \theta, c$. -/
theorem tendsto_integral_scaledOverlapProcess_div {q₀ lam mu theta c : ℝ≥0}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (t : ℝ≥0) :
    Tendsto (fun η : ℝ ↦
        (∫ ω, scaledOverlapProcess q₀ lam mu theta c η.toNNReal t ω ∂erlangAMeasure mu) / η)
      atTop (𝓝 (fluidOverlapMean q₀ lam mu theta c t)) := by
  have hmu' : (0 : ℝ) < (mu : ℝ) := by exact_mod_cast hmu
  have hW := tendsto_integral_scaledVirtualWait (q₀ := q₀) (lam := lam) hmu hθ hc t
  have hQ := tendsto_integral_scaledQueueLength_div (q₀ := q₀) (lam := lam) hmu hθ hc t
  have hsum : Tendsto (fun η : ℝ ↦ (lam : ℝ) / (mu : ℝ) +
      (lam : ℝ) * (∫ ω, (scaledVirtualWait q₀ lam mu theta c η.toNNReal t ω : ℝ)
        ∂erlangAMeasure mu) +
      (∫ ω, (scaledQueueLength q₀ lam mu theta c η.toNNReal t ω : ℝ) ∂erlangAMeasure mu) / η)
      atTop (𝓝 (fluidOverlapMean q₀ lam mu theta c t)) := by
    rw [fluidOverlapMean_apply]
    exact (tendsto_const_nhds.add (hW.const_mul (lam : ℝ))).add hQ
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (max 1 (1 / (c : ℝ)))] with η hη
  obtain ⟨hη_pos, hC⟩ := one_le_toNNReal_mul_of_ge hc hη
  have hη_coe : (η.toNNReal : ℝ) = η := Real.coe_toNNReal η hη_pos.le
  rw [integral_scaledOverlapProcess hmu' q₀ lam mu theta c η.toNNReal t hmu hC,
    NNReal.coe_mul, hη_coe]
  field_simp [hη_pos.ne', hmu'.ne']

/-- Steady-state convergence of `fluidOverlapMean` as $t \to \infty$ to
`fluidOverlapSteadyState` across both underloaded/critical ($\lambda \le \mu c$) and overloaded
($\mu c < \lambda$) regimes. -/
theorem tendsto_fluidOverlapMean_atTop {q₀ lam mu theta c : ℝ}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) :
    Tendsto (fluidOverlapMean q₀ lam mu theta c) atTop
      (𝓝 (fluidOverlapSteadyState lam mu theta c)) := by
  have hw := tendsto_fluidWaitTime_atTop (q₀ := q₀) (lam := lam) hmu hθ hc
  have hq := tendsto_fluidQueueLength_atTop (q₀ := q₀) (lam := lam) (c := c) hmu hθ
  have hlim : Tendsto (fluidOverlapMean q₀ lam mu theta c) atTop
      (𝓝 (lam / mu + lam * (if mu * c < lam then Real.log (lam / (mu * c)) / theta else 0) +
        fluidQueueSteadyState lam mu theta c)) := by
    rw [fluidOverlapMean_def]
    exact (tendsto_const_nhds.add (hw.const_mul lam)).add hq
  convert hlim using 2
  by_cases hover : mu * c < lam
  · simp only [fluidOverlapSteadyState_apply, fluidQueueSteadyState_apply, hover, ↓reduceIte]
    field_simp [hθ.ne']; ring
  · simp only [fluidOverlapSteadyState_apply, fluidQueueSteadyState_apply, hover, ↓reduceIte]
    ring

private theorem tendsto_measureReal_Ioc_zero_div_of_fslln {π : Measure ℝ≥0}
    (hπ : IsSimpleCountingMeasure π)
    (hslln : Tendsto (fun u : ℝ≥0 ↦ ((π (Ioc 0 u)).toNNReal : ℝ) / (u : ℝ)) atTop (𝓝 1))
    {u : ℝ → ℝ≥0} {L : ℝ} (hu : Tendsto (fun η : ℝ ↦ (u η : ℝ) / η) atTop (𝓝 L)) :
    Tendsto (fun η : ℝ ↦ π.real (Ioc 0 (u η)) / η) atTop (𝓝 L) := by
  have hfin : ∀ x : ℝ≥0, π (Ioc 0 x) ≠ ⊤ := fun x ↦
    ((measure_mono Ioc_subset_Iic_self).trans_lt (hπ.measure_Iic_lt_top x)).ne
  have hreal_eq : ∀ x : ℝ≥0, π.real (Ioc 0 x) = ((π (Ioc 0 x)).toNNReal : ℝ) := fun _ ↦ rfl
  have hL_nn : 0 ≤ L := ge_of_tendsto hu (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη using div_nonneg (u η).coe_nonneg hη.le)
  suffices hdiff : Tendsto (fun η : ℝ ↦ π.real (Ioc 0 (u η)) / η - (u η : ℝ) / η) atTop (𝓝 0) by
    simpa using hdiff.add hu
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let δ : ℝ := ε / (4 * (L + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hslln δ hδ)
  let C_U : ℝ := π.real (Ioc 0 U) + (U : ℝ)
  have hC_nn : 0 ≤ C_U := by dsimp only [C_U]; positivity
  have hpwise : ∀ x : ℝ≥0, |π.real (Ioc 0 x) - (x : ℝ)| ≤ C_U + δ * (x : ℝ) := fun x ↦ by
    rcases le_or_gt x U with hxU | hxU
    · have h1 : π.real (Ioc 0 x) ≤ π.real (Ioc 0 U) :=
        measureReal_mono (Ioc_subset_Ioc_right hxU) (hfin U)
      have h2 : (x : ℝ) ≤ (U : ℝ) := by exact_mod_cast hxU
      have h3 : |π.real (Ioc 0 x) - (x : ℝ)| ≤ C_U := by
        dsimp only [C_U]; rw [abs_le]
        constructor <;> linarith [measureReal_nonneg (μ := π) (s := Ioc 0 x), x.coe_nonneg]
      linarith [mul_nonneg hδ.le x.coe_nonneg]
    · have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast lt_of_le_of_lt bot_le hxU
      have hUx := hU x hxU.le
      rw [Real.dist_eq, ← hreal_eq x] at hUx
      have hmul : |π.real (Ioc 0 x) - (x : ℝ)| < δ * (x : ℝ) := by
        have hsub : |π.real (Ioc 0 x) - (x : ℝ)| = |π.real (Ioc 0 x) / (x : ℝ) - 1| * (x : ℝ) := by
          calc |π.real (Ioc 0 x) - (x : ℝ)|
              = |(π.real (Ioc 0 x) / (x : ℝ) - 1) * (x : ℝ)| := by
                rw [sub_mul, div_mul_cancel₀ _ hx_pos.ne', one_mul]
            _ = |π.real (Ioc 0 x) / (x : ℝ) - 1| * (x : ℝ) := by rw [abs_mul, abs_of_pos hx_pos]
        rw [hsub]
        exact mul_lt_mul_of_pos_right hUx hx_pos
      linarith
  have hCu_ev : ∀ᶠ η : ℝ in atTop, C_U / η < ε / 2 := by
    have h0 : C_U * 0 < ε / 2 := by simpa using half_pos hε
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul C_U).eventually (gt_mem_nhds h0)
  have hu_ev : ∀ᶠ η : ℝ in atTop, (u η : ℝ) / η < L + 1 := by
    filter_upwards [Metric.tendsto_nhds.mp hu 1 zero_lt_one] with η hη
    rw [Real.dist_eq] at hη; linarith [(abs_lt.mp hη).2]
  filter_upwards [eventually_gt_atTop (0 : ℝ), hCu_ev, hu_ev] with η hη hCu hub
  rw [Real.dist_eq, sub_zero, ← sub_div, abs_div, abs_of_pos hη]
  have h1 : |π.real (Ioc 0 (u η)) - (u η : ℝ)| / η ≤ C_U / η + δ * ((u η : ℝ) / η) := by
    have := div_le_div_of_nonneg_right (hpwise (u η)) hη.le
    rwa [add_div, mul_div_assoc] at this
  have h2 : δ * ((u η : ℝ) / η) < ε / 4 := by
    have hL1 : 0 < L + 1 := by linarith
    calc δ * ((u η : ℝ) / η) < δ * (L + 1) := mul_lt_mul_of_pos_left hub hδ
      _ = ε / 4 := by dsimp only [δ]; field_simp [hL1.ne']
  linarith

/-- Almost-sure convergence of the rescaled overlap process $O^\eta(t) / \eta$ as $\eta \to \infty$
to the random limit $\lambda \mathcal{S} + \lambda w(t) + q(t)$ explicitly depending on
`virtualServiceTime`. -/
theorem ae_tendsto_scaledOverlapProcess_div {q₀ lam mu theta c : ℝ≥0}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (t : ℝ≥0) :
    ∀ᵐ ω ∂erlangAMeasure mu,
      Tendsto (fun η : ℝ ↦ scaledOverlapProcess q₀ lam mu theta c η.toNNReal t ω / η) atTop
        (𝓝 ((lam : ℝ) * virtualServiceTime ω + (lam : ℝ) * fluidWaitTime q₀ lam mu theta c t +
          fluidQueueLength q₀ lam mu theta c t)) := by
  have hmu' : (0 : ℝ) < (mu : ℝ) := by exact_mod_cast hmu
  have := isProbabilityMeasure_erlangAMeasure hmu'
  filter_upwards [ae_pos_virtualServiceTime hmu',
    ae_isSimpleCountingMeasure_and_tendsto_of_isPoissonRandomMeasure
      (isPoissonRandomMeasure_arrivalPRM hmu'),
    ae_tendsto_scaledVirtualWait (q₀ := q₀) (lam := lam) hmu hθ hc t,
    ae_tendsto_scaledQueueLength_div (q₀ := q₀) (lam := lam) hmu hθ hc t]
    with ω hS_pos ⟨hπ₁, hs₁⟩ hW hQ
  let u₁ : ℝ → ℝ≥0 := fun η ↦ η.toNNReal * lam * t
  let u₂ : ℝ → ℝ≥0 := fun η ↦ η.toNNReal * lam *
    (t + (virtualServiceTime ω).toNNReal + scaledVirtualWait q₀ lam mu theta c η.toNNReal t ω)
  have hu₁ : Tendsto (fun η : ℝ ↦ (u₁ η : ℝ) / η) atTop (𝓝 ((lam : ℝ) * (t : ℝ))) := by
    refine (tendsto_const_nhds (x := (lam : ℝ) * (t : ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    dsimp only [u₁]; push_cast; rw [Real.coe_toNNReal η hη.le]; field_simp [hη.ne']
  have hu₂ : Tendsto (fun η : ℝ ↦ (u₂ η : ℝ) / η) atTop
      (𝓝 ((lam : ℝ) * ((t : ℝ) + virtualServiceTime ω + fluidWaitTime q₀ lam mu theta c t))) := by
    refine (((tendsto_const_nhds.add tendsto_const_nhds).add hW).const_mul (lam : ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    dsimp only [u₂]; push_cast
    rw [Real.coe_toNNReal η hη.le, Real.coe_toNNReal _ hS_pos.le]
    field_simp [hη.ne']
  have hN₁ := tendsto_measureReal_Ioc_zero_div_of_fslln hπ₁ hs₁ hu₁
  have hN₂ := tendsto_measureReal_Ioc_zero_div_of_fslln hπ₁ hs₁ hu₂
  have hlim := (hN₂.sub hN₁).add hQ
  rw [show (lam : ℝ) * ((t : ℝ) + virtualServiceTime ω + fluidWaitTime q₀ lam mu theta c t) -
        (lam : ℝ) * (t : ℝ) + fluidQueueLength q₀ lam mu theta c t =
      (lam : ℝ) * virtualServiceTime ω + (lam : ℝ) * fluidWaitTime q₀ lam mu theta c t +
        fluidQueueLength q₀ lam mu theta c t by ring] at hlim
  refine hlim.congr fun η ↦ ?_
  rw [scaledOverlapProcess_apply, scaledOverlapProcessWithInit_apply, ← scaledVirtualWait_apply,
    ← scaledQueueLength_apply, add_div]
  congr 1
  have hle : u₁ η ≤ u₂ η := mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le)) bot_le
  have hunion : Ioc (0 : ℝ≥0) (u₁ η) ∪ Ioc (u₁ η) (u₂ η) = Ioc 0 (u₂ η) :=
    Ioc_union_Ioc_eq_Ioc bot_le hle
  have hfin₁ : arrivalPRM ω (Ioc 0 (u₁ η)) ≠ ⊤ :=
    ((measure_mono Ioc_subset_Iic_self).trans_lt (hπ₁.measure_Iic_lt_top _)).ne
  have hfin₂ : arrivalPRM ω (Ioc (u₁ η) (u₂ η)) ≠ ⊤ :=
    ((measure_mono Ioc_subset_Iic_self).trans_lt (hπ₁.measure_Iic_lt_top _)).ne
  have hadd : (arrivalPRM ω).real (Ioc 0 (u₂ η)) =
      (arrivalPRM ω).real (Ioc 0 (u₁ η)) + (arrivalPRM ω).real (Ioc (u₁ η) (u₂ η)) := by
    rw [← hunion, measureReal_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hfin₁ hfin₂]
  dsimp only [u₁, u₂] at hadd
  rw [hadd]; ring

/-- Expectation and variance of the almost-sure fluid overlap limit
$\omega \mapsto \lambda \mathcal{S}(\omega) + \lambda w(t) + q(t)$ under `erlangAMeasure mu`: its
mean equals `fluidOverlapMean` while its variance equals $\lambda^2 / \mu^2$ (strictly positive
whenever $\lambda > 0$, confirming that `scaledOverlapProcess / η` remains genuinely random
without taking the expectation). -/
theorem integral_and_variance_scaledOverlapFluidLimit {mu : ℝ} (hmu : 0 < mu)
    (q₀ lam theta c t : ℝ) :
    let L : ErlangASpace → ℝ := fun ω ↦
      lam * virtualServiceTime ω + lam * fluidWaitTime q₀ lam mu theta c t +
        fluidQueueLength q₀ lam mu theta c t
    MemLp L 2 (erlangAMeasure mu) ∧
      ∫ ω, L ω ∂erlangAMeasure mu = fluidOverlapMean q₀ lam mu theta c t ∧
      Var[L; erlangAMeasure mu] = lam ^ 2 / mu ^ 2 ∧
      (0 < lam → 0 < Var[L; erlangAMeasure mu]) := by
  intro L
  have := isProbabilityMeasure_erlangAMeasure hmu
  have hlaw := hasLaw_virtualServiceTime hmu
  have hS_mem : MemLp virtualServiceTime 2 (erlangAMeasure mu) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hlaw.aemeasurable).mp
      (by rw [hlaw.map_eq]; exact memLp_id_expMeasure hmu)
  let C : ℝ := lam * fluidWaitTime q₀ lam mu theta c t + fluidQueueLength q₀ lam mu theta c t
  have hL_eq : L = fun ω ↦ lam * virtualServiceTime ω + C := by ext ω; dsimp only [L, C]; ring
  have hL_mem : MemLp L 2 (erlangAMeasure mu) := by
    rw [hL_eq]; exact (hS_mem.const_mul lam).add (memLp_const C)
  have hS_int : ∫ ω, virtualServiceTime ω ∂erlangAMeasure mu = mu⁻¹ :=
    (hlaw.integral_comp (f := id) measurable_id.aestronglyMeasurable).trans
      (integral_id_expMeasure hmu)
  have hL_int : ∫ ω, L ω ∂erlangAMeasure mu = fluidOverlapMean q₀ lam mu theta c t := by
    rw [hL_eq, integral_add ((hS_mem.integrable one_le_two).const_mul lam) (integrable_const C),
      integral_const_mul, hS_int, integral_const, probReal_univ, one_smul, fluidOverlapMean_apply]
    dsimp only [C]; ring
  have hS_var : Var[virtualServiceTime; erlangAMeasure mu] = (mu ^ 2)⁻¹ := by
    rw [← variance_id_map hlaw.aemeasurable, hlaw.map_eq, variance_id_expMeasure hmu]
  have hL_var : Var[L; erlangAMeasure mu] = lam ^ 2 / mu ^ 2 := by
    rw [hL_eq, variance_add_const (hS_mem.const_mul lam).aestronglyMeasurable C,
      variance_const_mul, hS_var, div_eq_mul_inv]
  exact ⟨hL_mem, hL_int, hL_var, fun hlam ↦ by rw [hL_var]; positivity⟩

/-! ### 3. Special-system asymptotic regimes ($M/M/\infty$ vs. $\theta = \mu$, Erlang-B/C) -/

/-- Exact transient infinite-server behavior whenever the staffing level `c` dominates both the
initial queue `q₀` and the offered load `lam / mu`: waiting time vanishes identically and the
fluid queue and overlap mean match the $M/M/\infty$ trajectory. -/
theorem fluidWaitTime_and_fluidOverlapMean_of_max_le {q₀ lam mu theta c t : ℝ}
    (hmu : 0 < mu) (ht : 0 ≤ t) (hc : max q₀ (lam / mu) ≤ c) :
    fluidQueueLength q₀ lam mu theta c t =
        q₀ * Real.exp (-mu * t) + (1 - Real.exp (-mu * t)) * (lam / mu) ∧
      fluidWaitTime q₀ lam mu theta c t = 0 ∧
      fluidOverlapMean q₀ lam mu theta c t =
        lam / mu + q₀ * Real.exp (-mu * t) + (1 - Real.exp (-mu * t)) * (lam / mu) := by
  have hq₀ : q₀ ≤ c := (le_max_left _ _).trans hc
  have hlam : lam ≤ mu * c := ((div_le_iff₀ hmu).mp ((le_max_right _ _).trans hc)).trans_eq
    (mul_comm c mu)
  have hq_le : fluidQueueLength q₀ lam mu theta c t ≤ c :=
    fluidQueueLength_le_of_le_of_le hq₀ hlam hmu ht
  have hq_eq : fluidQueueLength q₀ lam mu theta c t =
      q₀ * Real.exp (-mu * t) + (1 - Real.exp (-mu * t)) * (lam / mu) := by
    rw [fluidQueueLength_of_le_of_not_overloaded hq₀ hlam t, affineRelaxationFrom_apply, sub_zero]
    ring
  have hw_eq : fluidWaitTime q₀ lam mu theta c t = 0 := fluidWaitTime_eq_zero_of_le hq_le
  refine ⟨hq_eq, hw_eq, ?_⟩
  rw [fluidOverlapMean_apply, hw_eq, hq_eq]; ring

/-- Transient infinite-server limit $c \to \infty$ for `fluidWaitTime` and `fluidOverlapMean` at
any fixed time $t \ge 0$ when $\mu > 0$. -/
theorem tendsto_fluidWaitTime_and_fluidOverlapMean_c_atTop {q₀ lam mu theta t : ℝ}
    (hmu : 0 < mu) (ht : 0 ≤ t) :
    Tendsto (fun c : ℝ ↦ fluidWaitTime q₀ lam mu theta c t) atTop (𝓝 0) ∧
      Tendsto (fun c : ℝ ↦ fluidOverlapMean q₀ lam mu theta c t) atTop
        (𝓝 (lam / mu + q₀ * Real.exp (-mu * t) + (1 - Real.exp (-mu * t)) * (lam / mu))) := by
  refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop (max q₀ (lam / mu))] with c hc
    exact (fluidWaitTime_and_fluidOverlapMean_of_max_le hmu ht hc).2.1.symm
  · filter_upwards [eventually_ge_atTop (max q₀ (lam / mu))] with c hc
    exact (fluidWaitTime_and_fluidOverlapMean_of_max_le hmu ht hc).2.2.symm

/-- Steady-state infinite-server ($M/M/\infty$) limit as $c \to \infty$: for $\mu > 0$,
`fluidOverlapSteadyState lam mu theta c` converges to $2 \lambda / \mu$. -/
theorem tendsto_fluidOverlapSteadyState_c_atTop (lam theta : ℝ) {mu : ℝ} (hmu : 0 < mu) :
    Tendsto (fun c : ℝ ↦ fluidOverlapSteadyState lam mu theta c) atTop (𝓝 (2 * lam / mu)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (lam / mu)] with c hc
  exact (fluidOverlapSteadyState_of_le (((div_le_iff₀ hmu).mp hc).trans_eq (mul_comm c mu))).symm

/-- Equal-rate ($\theta = \mu$) transient fluid queue identity: when abandonment and service rates
coincide ($\mu > 0$), `fluidQueueLength q₀ lam mu mu c t` agrees with the $M/M/\infty$ queue
trajectory for every $t \ge 0$ regardless of the staffing level `c`. -/
theorem fluidQueueLength_theta_eq_mu (q₀ lam c : ℝ) {mu t : ℝ} (hmu : 0 < mu) (ht : 0 ≤ t) :
    fluidQueueLength q₀ lam mu mu c t =
      q₀ * Real.exp (-mu * t) + (1 - Real.exp (-mu * t)) * (lam / mu) := by
  let qInf : ℝ → ℝ := fun s ↦ q₀ * Real.exp (-mu * s) + (1 - Real.exp (-mu * s)) * (lam / mu)
  have hdrift : ∀ x : ℝ, erlangAFluidDrift lam mu mu c x = lam - mu * x := fun x ↦ by
    have hsum : min x c + max (x - c) 0 = x := by
      rw [← sub_self c, max_sub_sub_right]; linarith [min_add_max x c]
    rw [erlangAFluidDrift_apply]; linear_combination -mu * hsum
  have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt qInf (erlangAFluidDrift lam mu mu c (qInf s))
      (Ici 0) s := fun s _ ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-mu * u)) (-mu * Real.exp (-mu * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-mu)).exp
    have hq_d : HasDerivAt qInf
        (q₀ * (-mu * Real.exp (-mu * s)) + (0 - (-mu * Real.exp (-mu * s))) * (lam / mu)) s :=
      (hexp.const_mul q₀).add (((hasDerivAt_const s (1 : ℝ)).sub hexp).mul_const (lam / mu))
    refine hq_d.hasDerivWithinAt.congr_deriv ?_
    rw [hdrift]; dsimp only [qInf]; field_simp [hmu.ne']; ring
  exact (eq_fluidQueueLength_of_hasDerivWithinAt hmu hmu (by simp [qInf]) hd ht).symm

/-- Equal-rate ($\theta = \mu$) steady-state fluid queue identity: `fluidQueueSteadyState` equals
$\lambda / \mu$ for all $c$. -/
theorem fluidQueueSteadyState_theta_eq_mu (lam mu c : ℝ) :
    fluidQueueSteadyState lam mu mu c = lam / mu := by
  by_cases hover : mu * c < lam
  · simp only [fluidQueueSteadyState_apply, hover, ↓reduceIte]; ring_nf
  · simp [fluidQueueSteadyState_apply, hover]

/-- Contrast between the $M/M/\infty$ limit ($c \to \infty$) and the equal-rate Erlang-A queue
($\theta = \mu$) in the overloaded regime $\mu c < \lambda$: although `fluidQueueLength` and
`fluidQueueSteadyState` match the $M/M/\infty$ system identically, the steady-state virtual
waiting time $\frac{1}{\mu} \log(\frac{\lambda}{\mu c})$ is strictly positive and
`fluidOverlapSteadyState lam mu mu c` strictly exceeds $2 \lambda / \mu$. -/
theorem fluidOverlap_theta_eq_mu_contrast (q₀ : ℝ) {lam mu c t : ℝ}
    (hmu : 0 < mu) (hc : 0 < c) (hover : mu * c < lam) (ht : 0 ≤ t) :
    fluidQueueLength q₀ lam mu mu c t =
        q₀ * Real.exp (-mu * t) + (1 - Real.exp (-mu * t)) * (lam / mu) ∧
      fluidQueueSteadyState lam mu mu c = lam / mu ∧
      0 < Real.log (lam / (mu * c)) / mu ∧
      fluidOverlapSteadyState lam mu mu c =
        2 * lam / mu + (lam / mu) * Real.log (lam / (mu * c)) ∧
      2 * lam / mu < fluidOverlapSteadyState lam mu mu c := by
  have hmc_pos : 0 < mu * c := mul_pos hmu hc
  have hlam_pos : 0 < lam := hmc_pos.trans hover
  have hlog_pos : 0 < Real.log (lam / (mu * c)) := Real.log_pos ((one_lt_div hmc_pos).mpr hover)
  have hov_eq : fluidOverlapSteadyState lam mu mu c =
      2 * lam / mu + (lam / mu) * Real.log (lam / (mu * c)) := by
    rw [fluidOverlapSteadyState_of_gt hover]; field_simp [hmu.ne']; ring
  refine ⟨fluidQueueLength_theta_eq_mu q₀ lam c hmu ht,
    fluidQueueSteadyState_theta_eq_mu lam mu c, div_pos hlog_pos hmu, hov_eq, ?_⟩
  rw [hov_eq]
  linarith [mul_pos (div_pos hlam_pos hmu) hlog_pos]

/-- Erlang-B ($\theta \to \infty$) limit of `fluidQueueSteadyState`: converges to $c$ when
$\mu c < \lambda$ and to $\lambda / \mu$ when $\lambda \le \mu c$. -/
theorem tendsto_fluidQueueSteadyState_theta_atTop (lam mu c : ℝ) :
    Tendsto (fun theta : ℝ ↦ fluidQueueSteadyState lam mu theta c) atTop
      (𝓝 (if mu * c < lam then c else lam / mu)) := by
  by_cases hover : mu * c < lam
  · simp only [fluidQueueSteadyState_apply, hover, ↓reduceIte]
    have hlim : Tendsto (fun theta : ℝ ↦ (lam - mu * c) * theta⁻¹ + c) atTop (𝓝 (0 + c)) := by
      simpa using (tendsto_inv_atTop_zero.const_mul (lam - mu * c)).add
        (tendsto_const_nhds (x := c))
    rw [zero_add] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with theta hθ
    field_simp [hθ.ne']
  · simp [fluidQueueSteadyState_apply, hover]

/-- Erlang-B ($\theta \to \infty$) limit of `fluidOverlapSteadyState`: converges to
$\lambda / \mu + c$ when $\mu c < \lambda$ and to $2 \lambda / \mu$ when $\lambda \le \mu c$. -/
theorem tendsto_fluidOverlapSteadyState_theta_atTop (lam mu c : ℝ) :
    Tendsto (fun theta : ℝ ↦ fluidOverlapSteadyState lam mu theta c) atTop
      (𝓝 (if mu * c < lam then lam / mu + c else 2 * lam / mu)) := by
  by_cases hover : mu * c < lam
  · simp only [fluidOverlapSteadyState_apply, hover, ↓reduceIte]
    have h1 : Tendsto (fun theta : ℝ ↦ (lam * Real.log (lam / (mu * c))) * theta⁻¹) atTop (𝓝 0) :=
      by simpa using tendsto_inv_atTop_zero.const_mul (lam * Real.log (lam / (mu * c)))
    have h2 : Tendsto (fun theta : ℝ ↦ (lam - mu * c) * theta⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (lam - mu * c)
    have hlim := ((tendsto_const_nhds (x := lam / mu)).add h1).add
      ((tendsto_const_nhds (x := c)).add h2)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, add_assoc] using hlim
  · simp [fluidOverlapSteadyState_apply, hover]

/-- Erlang-C ($\theta \to 0^+$) limit of `fluidOverlapSteadyState` in the stable/critical regime
$\lambda \le \mu c$: equals $2 \lambda / \mu$ identically and hence converges to $2 \lambda / \mu$
as $\theta \to 0^+$. -/
theorem tendsto_fluidOverlapSteadyState_theta_nhdsWithin_zero {lam mu c : ℝ}
    (hle : lam ≤ mu * c) :
    Tendsto (fun theta : ℝ ↦ fluidOverlapSteadyState lam mu theta c)
      (𝓝[>] 0) (𝓝 (2 * lam / mu)) := by
  simpa only [fluidOverlapSteadyState_of_le hle] using tendsto_const_nhds

/-- Divergence of `fluidOverlapSteadyState` to $+\infty$ in the Erlang-C ($\theta \to 0^+$) limit
when $\mu > 0$, $c > 0$, and $\mu c < \lambda$, reflecting instability without customer
abandonment. -/
theorem tendsto_fluidOverlapSteadyState_theta_nhdsWithin_zero_of_gt {lam mu c : ℝ}
    (hmu : 0 < mu) (hc : 0 < c) (hover : mu * c < lam) :
    Tendsto (fun theta : ℝ ↦ fluidOverlapSteadyState lam mu theta c) (𝓝[>] 0) atTop := by
  have hmc_pos : 0 < mu * c := mul_pos hmu hc
  have hlam_pos : 0 < lam := hmc_pos.trans hover
  have hlog_pos : 0 < Real.log (lam / (mu * c)) := Real.log_pos ((one_lt_div hmc_pos).mpr hover)
  let K : ℝ := lam * Real.log (lam / (mu * c)) + (lam - mu * c)
  have hK_pos : 0 < K := by
    dsimp only [K]; linarith [mul_pos hlam_pos hlog_pos]
  have hmul : Tendsto (fun theta : ℝ ↦ K * theta⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hK_pos tendsto_inv_nhdsGT_zero
  refine (tendsto_atTop.mpr fun b ↦ ?_)
  filter_upwards [tendsto_atTop.mp hmul (b - (lam / mu + c))] with theta hθ
  rw [fluidOverlapSteadyState_of_gt hover]
  have hrew : lam / mu + lam / theta * Real.log (lam / (mu * c)) + c + (lam - mu * c) / theta =
      (lam / mu + c) + K * theta⁻¹ := by
    dsimp only [K]; simp only [div_eq_mul_inv]; ring
  linarith

end Papers.arxiv_2308_04684
