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

public import Papers.arxiv_2308_04684.CondWaitMoments
public import Papers.arxiv_2308_04684.DiffusionVariance
public import Papers.arxiv_2308_04684.FluidWaitLimit
public import Papers.arxiv_2308_04684.OverlapMomentDecomp

/-!
# Transient and Steady-State Overlap Variance Approximations and Table 1 Regimes (Section 3.2)

Formalizes Section 3.2 ("The Transient Variance of the Number of Overlaps") and Table 1 of Ko,
Pender, and Xu (2023), `arXiv:2308.04684v1`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. Exact finite-$\eta$ and unscaled ($\eta = 1$) overlap variance decomposition and uncorrelated
   splitting on `(ErlangASpace, erlangAMeasure mu)` (`mainArxiv0809.tex:690-706`);
2. Transient overlap variance approximations: both the literal compiled formula (`\eqref{var_wait}`,
   `mainArxiv0809.tex:768-773`) and the `1 / theta`-consistent formula using `digammaWaitCovFn`,
   together with coincidence, exact discrepancy, and nonnegativity results;
3. Steady-state overlap variance limits (`mainArxiv0809.tex:774-785`) in both the overloaded
   (`mu * c < lam`) and underloaded (`lam < mu * c`) regimes, plus the $M/M/\infty$ reduction and
   steady-state Poisson variance identity;
4. Joint non-vacuity and regime verification across all eight benchmark parameter sets from
   Table 1 (`\label{Table_1}`, `mainArxiv0809.tex:863-890`).

## Main declarations

- `Papers.arxiv_2308_04684.scaledServArrivalsWithInit`, `scaledWaitArrivalsWithInit`,
  `covariance_scaledServArrivals_waitArrivals_add_queue_eq_zero`,
  `memLp_and_variance_scaledOverlapProcess`, `memLp_and_variance_overlapProcess`
- `Papers.arxiv_2308_04684.overlapVarianceApproxLiteral`, `overlapVarianceApprox`,
  `overlapVarianceSteadyApproxLiteral`, `overlapVarianceSteadyApprox`
- `Papers.arxiv_2308_04684.tendsto_overlapVarianceApproxLiteral_atTop_of_overloaded`,
  `tendsto_overlapVarianceApprox_atTop_of_overloaded`,
  `tendsto_overlapVarianceApprox_atTop_of_underloaded`, `variance_infiniteServerSteadyOverlap_eq`
- `Papers.arxiv_2308_04684.table1Params`, `table1_regimes_joint_witness`

## Source correspondence

- Exact overlap variance splitting and six-term formula (`mainArxiv0809.tex:690-706`)
- Transient overlap variance approximation `\eqref{var_wait}` (`mainArxiv0809.tex:768-773`)
- Steady-state overlap variance limits and infinite-server regime (`mainArxiv0809.tex:774-785`)
- Benchmark parameter configurations `\label{Table_1}` (`mainArxiv0809.tex:863-890`)

## Formalization Notes

In `mainArxiv0809.tex:718-719`, `\eqref{var_wait}` (`772`), and the overloaded steady-state limit
(`777`), the linear-noise covariance approximation for $\mathrm{Cov}[W(t), Q(t)]$ omits the factor
$1 / \theta$ from $\frac{d}{dq} \mathbb{E}[W \mid Q = q] \approx \frac{1}{\theta}
\psi^{(1)}(\frac{\mu c}{\theta} + (q - c)^+)$, leaving $2\lambda v(t)\psi^{(1)}(\dots)\{q(t)>c\}$
in place of $\frac{2\lambda}{\theta} v(t)\psi^{(1)}(\dots)\{q(t)>c\}$. Both the literal compiled
formula (`overlapVarianceApproxLiteral`, `overlapVarianceSteadyApproxLiteral`) and the
$1/\theta$-consistent formula (`overlapVarianceApprox`, `overlapVarianceSteadyApprox`) are
formalized alongside their exact difference and coincidence conditions (`theta = 1` or `q(t) ≤ c`).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2308_04684

/-! ### 1. Exact finite-$\eta$ and unscaled overlap variance decomposition on `ErlangASpace` -/

section ExactOverlapVariance

private theorem memLp_scaledVirtualWaitWithInit_two_aux {mu : ℝ} (hmu : 0 < mu) (q₀Nat : ℕ)
    (lam mu_nn theta c η t : ℝ≥0) (hmu_nn : 0 < mu_nn) (hC : 1 ≤ η * c) :
    MemLp (fun ω ↦ (scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω : ℝ)) 2
      (erlangAMeasure mu) := by
  have hmc_pos : (0 : ℝ) < (mu_nn : ℝ) * ((η * c : ℝ≥0) : ℝ) :=
    mul_pos (by exact_mod_cast hmu_nn) (by exact_mod_cast zero_lt_one.trans_le hC)
  let B₀ : ℝ := (4 * (q₀Nat : ℝ) + 8 * ((η * lam * t : ℝ≥0) : ℝ)) /
    ((mu_nn : ℝ) * ((η * c : ℝ≥0) : ℝ))
  exact (memLp_and_integral_sq_scaledVirtualWaitWithInit_le hmu q₀Nat lam mu_nn theta c η t
    hmu_nn hC (by positivity : 0 ≤ B₀) (by dsimp only [B₀]; rw [mul_div_cancel₀ _ hmc_pos.ne'])).1

private theorem indepFun_virtualServiceTime_wait_queue_withInit_aux {mu : ℝ} (hmu : 0 < mu)
    (q₀Nat : ℕ) (lam mu_nn theta c η t : ℝ≥0) :
    IndepFun virtualServiceTime
      (fun ω ↦ (scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω,
        (scaledQueueLengthWithInit q₀Nat lam mu_nn theta c η t ω : ℝ)))
      (erlangAMeasure mu) :=
  (indepFun_virtualServiceTime_queue_wait_withInit hmu q₀Nat lam mu_nn theta c η t).comp
    measurable_id (measurable_snd.prodMk
      ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp measurable_fst))

/-- Arrivals during the virtual customer's service time `(t, t + S]` for scaled rate `η * lam`. -/
def scaledServArrivalsWithInit (lam η t : ℝ≥0) (ω : ErlangASpace) : ℝ :=
  (arrivalPRM ω).real (Ioc (η * lam * t) (η * lam * (t + (virtualServiceTime ω).toNNReal)))
/-- Unapplied definitional equality for `scaledServArrivalsWithInit`. -/
theorem scaledServArrivalsWithInit_def (lam η t : ℝ≥0) :
    scaledServArrivalsWithInit lam η t = fun ω : ErlangASpace ↦
      (arrivalPRM ω).real (Ioc (η * lam * t) (η * lam * (t + (virtualServiceTime ω).toNNReal))) :=
  by rfl
/-- Evaluation formula for `scaledServArrivalsWithInit`. -/
@[simp] theorem scaledServArrivalsWithInit_apply (lam η t : ℝ≥0) (ω : ErlangASpace) :
    scaledServArrivalsWithInit lam η t ω =
      (arrivalPRM ω).real (Ioc (η * lam * t) (η * lam * (t + (virtualServiceTime ω).toNNReal))) :=
  by rfl

/-- Arrivals during the virtual customer's waiting time `(t + S, t + S + W^η(t)]` with initial
queue count `q₀Nat`. -/
def scaledWaitArrivalsWithInit (q₀Nat : ℕ) (lam mu_nn theta c η t : ℝ≥0) (ω : ErlangASpace) :
    ℝ :=
  (arrivalPRM ω).real
    (Ioc (η * lam * (t + (virtualServiceTime ω).toNNReal))
      (η * lam * (t + (virtualServiceTime ω).toNNReal +
        scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω)))
/-- Unapplied definitional equality for `scaledWaitArrivalsWithInit`. -/
theorem scaledWaitArrivalsWithInit_def (q₀Nat : ℕ) (lam mu_nn theta c η t : ℝ≥0) :
    scaledWaitArrivalsWithInit q₀Nat lam mu_nn theta c η t = fun ω : ErlangASpace ↦
      (arrivalPRM ω).real
        (Ioc (η * lam * (t + (virtualServiceTime ω).toNNReal))
          (η * lam * (t + (virtualServiceTime ω).toNNReal +
            scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω))) := by rfl
/-- Evaluation formula for `scaledWaitArrivalsWithInit`. -/
@[simp] theorem scaledWaitArrivalsWithInit_apply (q₀Nat : ℕ) (lam mu_nn theta c η t : ℝ≥0)
    (ω : ErlangASpace) :
    scaledWaitArrivalsWithInit q₀Nat lam mu_nn theta c η t ω =
      (arrivalPRM ω).real
        (Ioc (η * lam * (t + (virtualServiceTime ω).toNNReal))
          (η * lam * (t + (virtualServiceTime ω).toNNReal +
            scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω))) := by rfl

/-- Canonical scaled arrivals during the virtual customer's service time `(t, t + S]`. -/
def scaledServArrivals (lam η t : ℝ≥0) (ω : ErlangASpace) : ℝ :=
  scaledServArrivalsWithInit lam η t ω
/-- Unapplied definitional equality for `scaledServArrivals`. -/
theorem scaledServArrivals_def (lam η t : ℝ≥0) :
    scaledServArrivals lam η t = scaledServArrivalsWithInit lam η t := by rfl
/-- Evaluation formula for `scaledServArrivals`. -/
@[simp] theorem scaledServArrivals_apply (lam η t : ℝ≥0) (ω : ErlangASpace) :
    scaledServArrivals lam η t ω = scaledServArrivalsWithInit lam η t ω := by rfl

/-- Canonical scaled arrivals during `(t + S, t + S + W^η(t)]` starting from `Q^η(0) = ⌊η * q₀⌋₊`.
-/
def scaledWaitArrivals (q₀ lam mu_nn theta c η t : ℝ≥0) (ω : ErlangASpace) : ℝ :=
  scaledWaitArrivalsWithInit ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu_nn theta c η t ω
/-- Unapplied definitional equality for `scaledWaitArrivals`. -/
theorem scaledWaitArrivals_def (q₀ lam mu_nn theta c η t : ℝ≥0) :
    scaledWaitArrivals q₀ lam mu_nn theta c η t =
      scaledWaitArrivalsWithInit ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu_nn theta c η t := by rfl
/-- Evaluation formula for `scaledWaitArrivals`. -/
@[simp] theorem scaledWaitArrivals_apply (q₀ lam mu_nn theta c η t : ℝ≥0) (ω : ErlangASpace) :
    scaledWaitArrivals q₀ lam mu_nn theta c η t ω =
      scaledWaitArrivalsWithInit ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu_nn theta c η t ω := by rfl

private theorem scaledServArrivalsWithInit_eq_postArrivalPRM (lam η t : ℝ≥0) (ω : ErlangASpace) :
    scaledServArrivalsWithInit lam η t ω =
      (postArrivalPRM (η * lam * t) ω).real (Ioc 0 ((η * lam) * (virtualServiceTime ω).toNNReal)) :=
  by rw [scaledServArrivalsWithInit_apply, postArrivalPRM_real_Ioc, add_zero]; congr 3; ring

private theorem scaledWaitArrivalsWithInit_eq_postArrivalPRM (q₀Nat : ℕ)
    (lam mu_nn theta c η t : ℝ≥0) (ω : ErlangASpace) :
    scaledWaitArrivalsWithInit q₀Nat lam mu_nn theta c η t ω =
      (postArrivalPRM (η * lam * t) ω).real
        (Ioc ((η * lam) * (virtualServiceTime ω).toNNReal)
          ((η * lam) * ((virtualServiceTime ω).toNNReal +
            scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω))) := by
  rw [scaledWaitArrivalsWithInit_apply, postArrivalPRM_real_Ioc]
  congr 1; congr 1 <;> ring

/-- Uncorrelatedness of service-interval arrivals `A_serv` and `A_wait + Q^η(t)` under
`erlangAMeasure mu`, yielding `Var[O^η(t)] = Var[A_serv] + Var[A_wait + Q^η(t)]`. -/
theorem covariance_scaledServArrivals_waitArrivals_add_queue_eq_zero {mu : ℝ} (hmu : 0 < mu)
    (q₀Nat : ℕ) (lam mu_nn theta c η t : ℝ≥0) (hmu_nn : 0 < mu_nn) (hC : 1 ≤ η * c) :
    cov[scaledServArrivalsWithInit lam η t,
        fun ω ↦ scaledWaitArrivalsWithInit q₀Nat lam mu_nn theta c η t ω +
          (scaledQueueLengthWithInit q₀Nat lam mu_nn theta c η t ω : ℝ);
        erlangAMeasure mu] = 0 ∧
      Var[scaledOverlapProcessWithInit q₀Nat lam mu_nn theta c η t; erlangAMeasure mu] =
        Var[scaledServArrivalsWithInit lam η t; erlangAMeasure mu] +
          Var[fun ω ↦ scaledWaitArrivalsWithInit q₀Nat lam mu_nn theta c η t ω +
            (scaledQueueLengthWithInit q₀Nat lam mu_nn theta c η t ω : ℝ);
            erlangAMeasure mu] := by
  have := isProbabilityMeasure_erlangAMeasure hmu
  have hc := covariance_servArrivals_waitArrivals_add_queue_eq_zero (η * lam) hmu
    (isPoissonRandomMeasure_postArrivalPRM hmu (η * lam * t)) (hasLaw_virtualServiceTime hmu)
    (memLp_scaledVirtualWaitWithInit_two_aux hmu q₀Nat lam mu_nn theta c η t hmu_nn hC)
    (memLp_scaledQueueLengthWithInit_two hmu q₀Nat lam mu_nn theta c η t hC)
    (indepFun_postArrivalPRM_service_wait_queue_withInit hmu q₀Nat lam mu_nn theta c η t hC)
    (indepFun_virtualServiceTime_wait_queue_withInit_aux hmu q₀Nat lam mu_nn theta c η t)
  simpa only [← scaledServArrivalsWithInit_eq_postArrivalPRM,
    ← scaledWaitArrivalsWithInit_eq_postArrivalPRM,
    ← scaledOverlapProcessWithInit_eq_postArrivalPRM] using hc

/-- Exact finite-$\eta$ six-term overlap variance decomposition with deterministic initial queue
`q₀Nat`, together with $L^2$ integrability of `scaledOverlapProcessWithInit`. -/
theorem memLp_and_variance_scaledOverlapProcessWithInit {mu : ℝ} (hmu : 0 < mu) (q₀Nat : ℕ)
    (lam mu_nn theta c η t : ℝ≥0) (hmu_nn : 0 < mu_nn) (hC : 1 ≤ η * c) :
    MemLp (scaledOverlapProcessWithInit q₀Nat lam mu_nn theta c η t) 2 (erlangAMeasure mu) ∧
      Var[scaledOverlapProcessWithInit q₀Nat lam mu_nn theta c η t; erlangAMeasure mu] =
        ((η * lam : ℝ≥0) : ℝ) / mu + ((η * lam : ℝ≥0) : ℝ) ^ 2 / mu ^ 2 +
          ((η * lam : ℝ≥0) : ℝ) * (∫ ω,
            (scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω : ℝ) ∂erlangAMeasure mu) +
          ((η * lam : ℝ≥0) : ℝ) ^ 2 * Var[fun ω ↦
            (scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω : ℝ); erlangAMeasure mu] +
          Var[fun ω ↦
            (scaledQueueLengthWithInit q₀Nat lam mu_nn theta c η t ω : ℝ); erlangAMeasure mu] +
          2 * ((η * lam : ℝ≥0) : ℝ) *
            cov[fun ω ↦ (scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c η t ω : ℝ),
              fun ω ↦ (scaledQueueLengthWithInit q₀Nat lam mu_nn theta c η t ω : ℝ);
              erlangAMeasure mu] := by
  have := isProbabilityMeasure_erlangAMeasure hmu
  have h := variance_overlap_eq (η * lam) hmu
    (isPoissonRandomMeasure_postArrivalPRM hmu (η * lam * t)) (hasLaw_virtualServiceTime hmu)
    (memLp_scaledVirtualWaitWithInit_two_aux hmu q₀Nat lam mu_nn theta c η t hmu_nn hC)
    (memLp_scaledQueueLengthWithInit_two hmu q₀Nat lam mu_nn theta c η t hC)
    (indepFun_postArrivalPRM_service_wait_queue_withInit hmu q₀Nat lam mu_nn theta c η t hC)
    (indepFun_virtualServiceTime_wait_queue_withInit_aux hmu q₀Nat lam mu_nn theta c η t)
  simpa only [← scaledOverlapProcessWithInit_eq_postArrivalPRM] using h

/-- Exact finite-$\eta$ six-term overlap variance decomposition for `scaledOverlapProcess`
(`Q^η(0) = ⌊η * q₀⌋₊`). -/
theorem memLp_and_variance_scaledOverlapProcess {mu : ℝ} (hmu : 0 < mu)
    (q₀ lam mu_nn theta c η t : ℝ≥0) (hmu_nn : 0 < mu_nn) (hC : 1 ≤ η * c) :
    MemLp (scaledOverlapProcess q₀ lam mu_nn theta c η t) 2 (erlangAMeasure mu) ∧
      Var[scaledOverlapProcess q₀ lam mu_nn theta c η t; erlangAMeasure mu] =
        ((η * lam : ℝ≥0) : ℝ) / mu + ((η * lam : ℝ≥0) : ℝ) ^ 2 / mu ^ 2 +
          ((η * lam : ℝ≥0) : ℝ) *
            (∫ ω, (scaledVirtualWait q₀ lam mu_nn theta c η t ω : ℝ) ∂erlangAMeasure mu) +
          ((η * lam : ℝ≥0) : ℝ) ^ 2 * Var[fun ω ↦
            (scaledVirtualWait q₀ lam mu_nn theta c η t ω : ℝ); erlangAMeasure mu] +
          Var[fun ω ↦ (scaledQueueLength q₀ lam mu_nn theta c η t ω : ℝ); erlangAMeasure mu] +
          2 * ((η * lam : ℝ≥0) : ℝ) *
            cov[fun ω ↦ (scaledVirtualWait q₀ lam mu_nn theta c η t ω : ℝ),
              fun ω ↦ (scaledQueueLength q₀ lam mu_nn theta c η t ω : ℝ); erlangAMeasure mu] := by
  have h := memLp_and_variance_scaledOverlapProcessWithInit hmu ⌊(η * q₀ : ℝ≥0)⌋₊ lam mu_nn theta
    c η t hmu_nn hC
  simpa only [← scaledOverlapProcess_def, ← scaledVirtualWait_def, ← scaledQueueLength_def]
    using h

/-- Exact unscaled ($\eta = 1$) six-term overlap variance formula for `overlapProcess` whenever
`0 < mu`, `0 < mu_nn`, and `1 ≤ c`. -/
theorem memLp_and_variance_overlapProcess {mu : ℝ} (hmu : 0 < mu) (q₀Nat : ℕ)
    (lam mu_nn theta c t : ℝ≥0) (hmu_nn : 0 < mu_nn) (hc : 1 ≤ c) :
    MemLp (overlapProcess q₀Nat lam mu_nn theta c t) 2 (erlangAMeasure mu) ∧
      Var[overlapProcess q₀Nat lam mu_nn theta c t; erlangAMeasure mu] =
        (lam : ℝ) / mu + (lam : ℝ) ^ 2 / mu ^ 2 +
          (lam : ℝ) * (∫ ω,
            (scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c 1 t ω : ℝ) ∂erlangAMeasure mu) +
          (lam : ℝ) ^ 2 * Var[fun ω ↦
            (scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c 1 t ω : ℝ); erlangAMeasure mu] +
          Var[fun ω ↦
            (scaledQueueLengthWithInit q₀Nat lam mu_nn theta c 1 t ω : ℝ); erlangAMeasure mu] +
          2 * (lam : ℝ) *
            cov[fun ω ↦ (scaledVirtualWaitWithInit q₀Nat lam mu_nn theta c 1 t ω : ℝ),
              fun ω ↦ (scaledQueueLengthWithInit q₀Nat lam mu_nn theta c 1 t ω : ℝ);
              erlangAMeasure mu] := by
  have h := memLp_and_variance_scaledOverlapProcessWithInit hmu q₀Nat lam mu_nn theta c 1 t
    hmu_nn (by simpa only [one_mul] using hc)
  rw [← overlapProcess_def] at h
  simpa only [one_mul] using h

end ExactOverlapVariance

/-! ### 2. Transient overlap variance approximations (`\eqref{var_wait}`) -/

section TransientVarianceApproximations

/-- Transient overlap variance approximation using the unscaled linear-noise covariance term
`2 * lam * v(t) * polygamma 1 (mu * c / theta + max (q(t) - c) 0) * {q(t) > c}`. -/
def overlapVarianceApproxLiteral (q₀ v₀ lam mu theta c t : ℝ) : ℝ :=
  let q := fluidQueueLength q₀ lam mu theta c t
  let v := diffusionVariance q₀ v₀ lam mu theta c t
  lam / mu + lam ^ 2 / mu ^ 2 + lam * digammaWaitApprox q₀ lam mu theta c t + v +
    lam ^ 2 * trigammaWaitVarApprox q₀ lam mu theta c v t +
    if c < q then 2 * lam * v * Real.polygamma 1 (mu * c / theta + max (q - c) 0) else 0
/-- Unapplied definitional equality for `overlapVarianceApproxLiteral`. -/
theorem overlapVarianceApproxLiteral_def (q₀ v₀ lam mu theta c : ℝ) :
    overlapVarianceApproxLiteral q₀ v₀ lam mu theta c = fun t ↦
      let q := fluidQueueLength q₀ lam mu theta c t
      let v := diffusionVariance q₀ v₀ lam mu theta c t
      lam / mu + lam ^ 2 / mu ^ 2 + lam * digammaWaitApprox q₀ lam mu theta c t + v +
        lam ^ 2 * trigammaWaitVarApprox q₀ lam mu theta c v t +
        if c < q then 2 * lam * v * Real.polygamma 1 (mu * c / theta + max (q - c) 0) else 0 :=
  by rfl
/-- Evaluation formula for `overlapVarianceApproxLiteral`. -/
@[simp] theorem overlapVarianceApproxLiteral_apply (q₀ v₀ lam mu theta c t : ℝ) :
    overlapVarianceApproxLiteral q₀ v₀ lam mu theta c t =
      let q := fluidQueueLength q₀ lam mu theta c t
      let v := diffusionVariance q₀ v₀ lam mu theta c t
      lam / mu + lam ^ 2 / mu ^ 2 + lam * digammaWaitApprox q₀ lam mu theta c t + v +
        lam ^ 2 * trigammaWaitVarApprox q₀ lam mu theta c v t +
        if c < q then 2 * lam * v * Real.polygamma 1 (mu * c / theta + max (q - c) 0) else 0 :=
  by rfl

/-- `1 / theta`-consistent transient overlap variance approximation with the linear-noise
covariance term `2 * lam * digammaWaitCovFn mu theta c q(t) v(t)`. -/
def overlapVarianceApprox (q₀ v₀ lam mu theta c t : ℝ) : ℝ :=
  let q := fluidQueueLength q₀ lam mu theta c t
  let v := diffusionVariance q₀ v₀ lam mu theta c t
  lam / mu + lam ^ 2 / mu ^ 2 + lam * digammaWaitApprox q₀ lam mu theta c t + v +
    lam ^ 2 * trigammaWaitVarApprox q₀ lam mu theta c v t +
    2 * lam * digammaWaitCovFn mu theta c q v
/-- Unapplied definitional equality for `overlapVarianceApprox`. -/
theorem overlapVarianceApprox_def (q₀ v₀ lam mu theta c : ℝ) :
    overlapVarianceApprox q₀ v₀ lam mu theta c = fun t ↦
      let q := fluidQueueLength q₀ lam mu theta c t
      let v := diffusionVariance q₀ v₀ lam mu theta c t
      lam / mu + lam ^ 2 / mu ^ 2 + lam * digammaWaitApprox q₀ lam mu theta c t + v +
        lam ^ 2 * trigammaWaitVarApprox q₀ lam mu theta c v t +
        2 * lam * digammaWaitCovFn mu theta c q v := by rfl
/-- Evaluation formula for `overlapVarianceApprox`. -/
@[simp] theorem overlapVarianceApprox_apply (q₀ v₀ lam mu theta c t : ℝ) :
    overlapVarianceApprox q₀ v₀ lam mu theta c t =
      let q := fluidQueueLength q₀ lam mu theta c t
      let v := diffusionVariance q₀ v₀ lam mu theta c t
      lam / mu + lam ^ 2 / mu ^ 2 + lam * digammaWaitApprox q₀ lam mu theta c t + v +
        lam ^ 2 * trigammaWaitVarApprox q₀ lam mu theta c v t +
        2 * lam * digammaWaitCovFn mu theta c q v := by rfl

/-- Explicit expanded algebraic form of `overlapVarianceApproxLiteral` written out in terms of
`digamma` and `polygamma 1`. -/
theorem overlapVarianceApproxLiteral_eq_expanded (q₀ v₀ lam mu theta c t : ℝ) :
    let q := fluidQueueLength q₀ lam mu theta c t
    let v := diffusionVariance q₀ v₀ lam mu theta c t
    overlapVarianceApproxLiteral q₀ v₀ lam mu theta c t =
      lam / mu + lam ^ 2 / mu ^ 2 +
        (lam / theta) *
          (Real.digamma (mu * c / theta + max (q - c) 0) - Real.digamma (mu * c / theta)) +
        v +
        (lam ^ 2 / theta ^ 2) *
          (Real.polygamma 1 (mu * c / theta) -
            Real.polygamma 1 (mu * c / theta + max (q - c) 0)) +
        (lam ^ 2 / theta ^ 2) * Real.polygamma 1 (mu * c / theta + max (q - c) 0) ^ 2 *
          (if c < q then 1 else 0) * v +
        2 * lam * v * Real.polygamma 1 (mu * c / theta + max (q - c) 0) *
          (if c < q then 1 else 0) := by
  dsimp only
  simp only [overlapVarianceApproxLiteral_apply, digammaWaitApprox_apply,
    trigammaWaitVarApprox_apply]
  split_ifs <;> ring

/-- Exact coincidence of `overlapVarianceApproxLiteral` and `overlapVarianceApprox` whenever
`q(t) ≤ c`. -/
theorem overlapVarianceApproxLiteral_eq_of_le {q₀ v₀ lam mu theta c t : ℝ}
    (hq : fluidQueueLength q₀ lam mu theta c t ≤ c) :
    overlapVarianceApproxLiteral q₀ v₀ lam mu theta c t =
      overlapVarianceApprox q₀ v₀ lam mu theta c t := by
  simp only [overlapVarianceApproxLiteral_apply, overlapVarianceApprox_apply,
    digammaWaitCovFn_apply, not_lt.mpr hq, ↓reduceIte, mul_zero]

/-- Exact coincidence of `overlapVarianceApproxLiteral` and `overlapVarianceApprox` whenever
`theta = 1`. -/
theorem overlapVarianceApproxLiteral_eq_of_theta_eq_one (q₀ v₀ lam mu c t : ℝ) :
    overlapVarianceApproxLiteral q₀ v₀ lam mu 1 c t =
      overlapVarianceApprox q₀ v₀ lam mu 1 c t := by
  simp only [overlapVarianceApproxLiteral_apply, overlapVarianceApprox_apply,
    digammaWaitCovFn_apply]
  split_ifs <;> ring

/-- Exact difference between `overlapVarianceApproxLiteral` and `overlapVarianceApprox` in the
overloaded region `c < q(t)`. -/
theorem overlapVarianceApproxLiteral_sub_overlapVarianceApprox_of_gt {q₀ v₀ lam mu theta c t : ℝ}
    (hq : c < fluidQueueLength q₀ lam mu theta c t) :
    let q := fluidQueueLength q₀ lam mu theta c t
    let v := diffusionVariance q₀ v₀ lam mu theta c t
    overlapVarianceApproxLiteral q₀ v₀ lam mu theta c t -
        overlapVarianceApprox q₀ v₀ lam mu theta c t =
      2 * lam * v * Real.polygamma 1 (mu * c / theta + max (q - c) 0) * (1 - 1 / theta) := by
  dsimp only
  simp only [overlapVarianceApproxLiteral_apply, overlapVarianceApprox_apply,
    digammaWaitCovFn_apply, hq, ↓reduceIte]
  ring

private lemma polygamma_one_pos_and_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    0 < Real.polygamma 1 y ∧ Real.polygamma 1 y ≤ Real.polygamma 1 x := by
  have hy : 0 < y := hx.trans_le hxy
  have hp_pos : 0 < Real.polygamma 1 y := by
    simpa using Real.neg_one_pow_mul_polygamma_pos (m := 1) le_rfl hy
  have hcm : TauCeti.IsCompletelyMonotoneOnIoi (fun z : ℝ ↦ Real.polygamma 1 z) := by
    simpa using Real.isCompletelyMonotoneOnIoi_neg_one_pow_mul_polygamma (m := 1) le_rfl
  have hanti : AntitoneOn (Real.polygamma 1) (Ioi (0 : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ)) (Real.contDiffOn_polygamma_Ioi 1).continuousOn
      (fun z hz ↦ (Real.differentiableAt_polygamma 1 fun k ↦ by
        rw [interior_Ioi] at hz
        linarith [mem_Ioi.mp hz, Nat.cast_nonneg (α := ℝ) k]).differentiableWithinAt)
      fun z hz ↦ by rw [interior_Ioi] at hz; exact hcm.deriv_nonpos hz
  exact ⟨hp_pos, hanti hx hy hxy⟩

/-- Nonnegativity of `digammaWaitApprox` for positive `mu`, `theta`, `c`. -/
theorem digammaWaitApprox_nonneg {q₀ lam mu theta c t : ℝ} (hmu : 0 < mu) (hθ : 0 < theta)
    (hc : 0 < c) : 0 ≤ digammaWaitApprox q₀ lam mu theta c t := by
  have hx : 0 < mu * c / theta := div_pos (mul_pos hmu hc) hθ
  have hle : mu * c / theta ≤
      mu * c / theta + max (fluidQueueLength q₀ lam mu theta c t - c) 0 :=
    le_add_of_nonneg_right (le_max_right _ _)
  rw [digammaWaitApprox_apply]
  exact div_nonneg (sub_nonneg.mpr
    (Real.strictMonoOn_digamma_Ioi.monotoneOn hx (hx.trans_le hle) hle)) hθ.le

/-- Nonnegativity of `trigammaWaitVarApprox` when `0 < mu`, `0 < theta`, `0 < c`, and
`0 ≤ vVal`. -/
theorem trigammaWaitVarApprox_nonneg {q₀ lam mu theta c vVal t : ℝ} (hmu : 0 < mu) (hθ : 0 < theta)
    (hc : 0 < c) (hv : 0 ≤ vVal) : 0 ≤ trigammaWaitVarApprox q₀ lam mu theta c vVal t := by
  have hx : 0 < mu * c / theta := div_pos (mul_pos hmu hc) hθ
  have hle : mu * c / theta ≤
      mu * c / theta + max (fluidQueueLength q₀ lam mu theta c t - c) 0 :=
    le_add_of_nonneg_right (le_max_right _ _)
  have ⟨_, hanti⟩ := polygamma_one_pos_and_anti hx hle
  rw [trigammaWaitVarApprox_apply]
  have h1 : 0 ≤ (Real.polygamma 1 (mu * c / theta) -
      Real.polygamma 1 (mu * c / theta + max (fluidQueueLength q₀ lam mu theta c t - c) 0)) /
      theta ^ 2 := div_nonneg (sub_nonneg.mpr hanti) (sq_nonneg theta)
  have h2 : 0 ≤ if c < fluidQueueLength q₀ lam mu theta c t then
      Real.polygamma 1 (mu * c / theta + max (fluidQueueLength q₀ lam mu theta c t - c) 0) ^ 2 *
        vVal / theta ^ 2 else 0 := by split_ifs <;> positivity
  exact add_nonneg h1 h2

/-- Nonnegativity of `overlapVarianceApproxLiteral` on `[0, ∞)` under standard parameter
assumptions (`0 ≤ q₀`, `0 ≤ v₀`, `0 ≤ lam`, `0 < mu`, `0 < theta`, `0 < c`, `0 ≤ t`). -/
theorem overlapVarianceApproxLiteral_nonneg {q₀ v₀ lam mu theta c t : ℝ} (hq₀ : 0 ≤ q₀)
    (hv₀ : 0 ≤ v₀) (hlam : 0 ≤ lam) (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c)
    (ht : 0 ≤ t) : 0 ≤ overlapVarianceApproxLiteral q₀ v₀ lam mu theta c t := by
  have hx : 0 < mu * c / theta := div_pos (mul_pos hmu hc) hθ
  have hle : mu * c / theta ≤
      mu * c / theta + max (fluidQueueLength q₀ lam mu theta c t - c) 0 :=
    le_add_of_nonneg_right (le_max_right _ _)
  have ⟨hp_pos, _⟩ := polygamma_one_pos_and_anti hx hle
  have hv_nn := diffusionVariance_nonneg hq₀ hv₀ hlam hmu hθ hc ht
  have hd_nn := digammaWaitApprox_nonneg (q₀ := q₀) (lam := lam) (t := t) hmu hθ hc
  have htr_nn := trigammaWaitVarApprox_nonneg (q₀ := q₀) (lam := lam) (t := t) hmu hθ hc hv_nn
  have hcov_nn : 0 ≤ if c < fluidQueueLength q₀ lam mu theta c t then
      2 * lam * diffusionVariance q₀ v₀ lam mu theta c t *
        Real.polygamma 1 (mu * c / theta + max (fluidQueueLength q₀ lam mu theta c t - c) 0)
      else 0 := by
    split_ifs <;> [exact mul_nonneg (by positivity) hp_pos.le; exact le_rfl]
  simp only [overlapVarianceApproxLiteral_apply]
  positivity

/-- Nonnegativity of `overlapVarianceApprox` on `[0, ∞)` under standard parameter assumptions
(`0 ≤ q₀`, `0 ≤ v₀`, `0 ≤ lam`, `0 < mu`, `0 < theta`, `0 < c`, `0 ≤ t`). -/
theorem overlapVarianceApprox_nonneg {q₀ v₀ lam mu theta c t : ℝ} (hq₀ : 0 ≤ q₀) (hv₀ : 0 ≤ v₀)
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (ht : 0 ≤ t) :
    0 ≤ overlapVarianceApprox q₀ v₀ lam mu theta c t := by
  have hx : 0 < mu * c / theta := div_pos (mul_pos hmu hc) hθ
  have hle : mu * c / theta ≤
      mu * c / theta + max (fluidQueueLength q₀ lam mu theta c t - c) 0 :=
    le_add_of_nonneg_right (le_max_right _ _)
  have ⟨hp_pos, _⟩ := polygamma_one_pos_and_anti hx hle
  have hv_nn := diffusionVariance_nonneg hq₀ hv₀ hlam hmu hθ hc ht
  have hd_nn := digammaWaitApprox_nonneg (q₀ := q₀) (lam := lam) (t := t) hmu hθ hc
  have htr_nn := trigammaWaitVarApprox_nonneg (q₀ := q₀) (lam := lam) (t := t) hmu hθ hc hv_nn
  have hcov_nn : 0 ≤ digammaWaitCovFn mu theta c (fluidQueueLength q₀ lam mu theta c t)
      (diffusionVariance q₀ v₀ lam mu theta c t) := by
    simp only [digammaWaitCovFn_apply]
    split_ifs <;> [exact div_nonneg (mul_nonneg hp_pos.le hv_nn) hθ.le; exact le_rfl]
  simp only [overlapVarianceApprox_apply]
  positivity

end TransientVarianceApproximations

/-! ### 3. Steady-state overlap variance limits and infinite-server regime -/

section SteadyStateVarianceLimits

/-- Steady-state overlap variance approximation without the `1 / theta` covariance factor,
using `2 * (lam ^ 2 / theta) * Real.polygamma 1 (lam / theta)` when `mu * c < lam` and
`2 * lam / mu + lam ^ 2 / mu ^ 2` when `lam ≤ mu * c`. -/
def overlapVarianceSteadyApproxLiteral (lam mu theta c : ℝ) : ℝ :=
  if mu * c < lam then
    lam / mu + lam ^ 2 / mu ^ 2 +
      (lam / theta) * (Real.digamma (lam / theta) - Real.digamma (mu * c / theta)) +
      lam / theta + (lam ^ 3 / theta ^ 3) * (Real.polygamma 1 (lam / theta)) ^ 2 +
      (lam ^ 2 / theta ^ 2) *
        (Real.polygamma 1 (mu * c / theta) - Real.polygamma 1 (lam / theta)) +
      2 * (lam ^ 2 / theta) * Real.polygamma 1 (lam / theta)
  else 2 * lam / mu + lam ^ 2 / mu ^ 2
/-- Unapplied definitional equality for `overlapVarianceSteadyApproxLiteral`. -/
theorem overlapVarianceSteadyApproxLiteral_def (lam mu theta c : ℝ) :
    overlapVarianceSteadyApproxLiteral lam mu theta c =
      if mu * c < lam then
        lam / mu + lam ^ 2 / mu ^ 2 +
          (lam / theta) * (Real.digamma (lam / theta) - Real.digamma (mu * c / theta)) +
          lam / theta + (lam ^ 3 / theta ^ 3) * (Real.polygamma 1 (lam / theta)) ^ 2 +
          (lam ^ 2 / theta ^ 2) *
            (Real.polygamma 1 (mu * c / theta) - Real.polygamma 1 (lam / theta)) +
          2 * (lam ^ 2 / theta) * Real.polygamma 1 (lam / theta)
      else 2 * lam / mu + lam ^ 2 / mu ^ 2 := by rfl
/-- Evaluation formula for `overlapVarianceSteadyApproxLiteral`. -/
@[simp] theorem overlapVarianceSteadyApproxLiteral_apply (lam mu theta c : ℝ) :
    overlapVarianceSteadyApproxLiteral lam mu theta c =
      if mu * c < lam then
        lam / mu + lam ^ 2 / mu ^ 2 +
          (lam / theta) * (Real.digamma (lam / theta) - Real.digamma (mu * c / theta)) +
          lam / theta + (lam ^ 3 / theta ^ 3) * (Real.polygamma 1 (lam / theta)) ^ 2 +
          (lam ^ 2 / theta ^ 2) *
            (Real.polygamma 1 (mu * c / theta) - Real.polygamma 1 (lam / theta)) +
          2 * (lam ^ 2 / theta) * Real.polygamma 1 (lam / theta)
      else 2 * lam / mu + lam ^ 2 / mu ^ 2 := by rfl

/-- `1 / theta`-consistent steady-state overlap variance approximation, using
`2 * (lam ^ 2 / theta ^ 2) * Real.polygamma 1 (lam / theta)` when `mu * c < lam` and
`2 * lam / mu + lam ^ 2 / mu ^ 2` when `lam ≤ mu * c`. -/
def overlapVarianceSteadyApprox (lam mu theta c : ℝ) : ℝ :=
  if mu * c < lam then
    lam / mu + lam ^ 2 / mu ^ 2 +
      (lam / theta) * (Real.digamma (lam / theta) - Real.digamma (mu * c / theta)) +
      lam / theta + (lam ^ 3 / theta ^ 3) * (Real.polygamma 1 (lam / theta)) ^ 2 +
      (lam ^ 2 / theta ^ 2) *
        (Real.polygamma 1 (mu * c / theta) - Real.polygamma 1 (lam / theta)) +
      2 * (lam ^ 2 / theta ^ 2) * Real.polygamma 1 (lam / theta)
  else 2 * lam / mu + lam ^ 2 / mu ^ 2
/-- Unapplied definitional equality for `overlapVarianceSteadyApprox`. -/
theorem overlapVarianceSteadyApprox_def (lam mu theta c : ℝ) :
    overlapVarianceSteadyApprox lam mu theta c =
      if mu * c < lam then
        lam / mu + lam ^ 2 / mu ^ 2 +
          (lam / theta) * (Real.digamma (lam / theta) - Real.digamma (mu * c / theta)) +
          lam / theta + (lam ^ 3 / theta ^ 3) * (Real.polygamma 1 (lam / theta)) ^ 2 +
          (lam ^ 2 / theta ^ 2) *
            (Real.polygamma 1 (mu * c / theta) - Real.polygamma 1 (lam / theta)) +
          2 * (lam ^ 2 / theta ^ 2) * Real.polygamma 1 (lam / theta)
      else 2 * lam / mu + lam ^ 2 / mu ^ 2 := by rfl
/-- Evaluation formula for `overlapVarianceSteadyApprox`. -/
@[simp] theorem overlapVarianceSteadyApprox_apply (lam mu theta c : ℝ) :
    overlapVarianceSteadyApprox lam mu theta c =
      if mu * c < lam then
        lam / mu + lam ^ 2 / mu ^ 2 +
          (lam / theta) * (Real.digamma (lam / theta) - Real.digamma (mu * c / theta)) +
          lam / theta + (lam ^ 3 / theta ^ 3) * (Real.polygamma 1 (lam / theta)) ^ 2 +
          (lam ^ 2 / theta ^ 2) *
            (Real.polygamma 1 (mu * c / theta) - Real.polygamma 1 (lam / theta)) +
          2 * (lam ^ 2 / theta ^ 2) * Real.polygamma 1 (lam / theta)
      else 2 * lam / mu + lam ^ 2 / mu ^ 2 := by rfl

private lemma tendsto_overloaded_common {q₀ v₀ lam mu theta c : ℝ} (hmu : 0 < mu) (hθ : 0 < theta)
    (hc : 0 < c) (hover : mu * c < lam) (α : ℝ) :
    (∀ᶠ t in atTop, c < fluidQueueLength q₀ lam mu theta c t) ∧
      Tendsto (fun t ↦
        let arg := mu * c / theta + max (fluidQueueLength q₀ lam mu theta c t - c) 0
        let v := diffusionVariance q₀ v₀ lam mu theta c t
        lam / mu + lam ^ 2 / mu ^ 2 +
          (lam / theta) * (Real.digamma arg - Real.digamma (mu * c / theta)) + v +
          (lam ^ 2 / theta ^ 2) * (Real.polygamma 1 (mu * c / theta) - Real.polygamma 1 arg) +
          (lam ^ 2 / theta ^ 2) * Real.polygamma 1 arg ^ 2 * v +
          α * v * Real.polygamma 1 arg) atTop
      (𝓝 (lam / mu + lam ^ 2 / mu ^ 2 +
        (lam / theta) * (Real.digamma (lam / theta) - Real.digamma (mu * c / theta)) +
        lam / theta + (lam ^ 3 / theta ^ 3) * (Real.polygamma 1 (lam / theta)) ^ 2 +
        (lam ^ 2 / theta ^ 2) *
          (Real.polygamma 1 (mu * c / theta) - Real.polygamma 1 (lam / theta)) +
        α * (lam / theta) * Real.polygamma 1 (lam / theta))) := by
  have hq := tendsto_fluidQueueLength_atTop (q₀ := q₀) (lam := lam) (c := c) hmu hθ
  have hq_lim : fluidQueueSteadyState lam mu theta c = (lam - mu * c + theta * c) / theta := by
    simp [fluidQueueSteadyState_apply, hover]
  rw [hq_lim] at hq
  have hc_lt : c < (lam - mu * c + theta * c) / theta := (lt_div_iff₀ hθ).mpr (by linarith)
  have hev : ∀ᶠ t in atTop, c < fluidQueueLength q₀ lam mu theta c t :=
    hq.eventually (Ioi_mem_nhds hc_lt)
  have harg : Tendsto (fun t ↦ mu * c / theta + max (fluidQueueLength q₀ lam mu theta c t - c) 0)
      atTop (𝓝 (lam / theta)) := by
    have hlim : Tendsto (fun t ↦ mu * c / theta + (fluidQueueLength q₀ lam mu theta c t - c))
        atTop (𝓝 (mu * c / theta + ((lam - mu * c + theta * c) / theta - c))) :=
      tendsto_const_nhds.add (hq.sub tendsto_const_nhds)
    have hlim_eq : mu * c / theta + ((lam - mu * c + theta * c) / theta - c) = lam / theta := by
      field_simp [hθ.ne']; ring
    rw [hlim_eq] at hlim
    exact hlim.congr' (hev.mono fun t ht ↦ by simp only [max_eq_left (sub_nonneg.mpr ht.le)])
  have hv := tendsto_diffusionVariance_atTop (q₀ := q₀) (v₀ := v₀) (lam := lam) (c := c) hmu hθ
  have hv_lim : diffusionVarianceSteadyState q₀ lam mu theta c = lam / theta := by
    simp [diffusionVarianceSteadyState_apply, hover]
  rw [hv_lim] at hv
  have hL : 0 < lam / theta := div_pos ((mul_pos hmu hc).trans hover) hθ
  have htri : Tendsto (fun t ↦ Real.polygamma 1
      (mu * c / theta + max (fluidQueueLength q₀ lam mu theta c t - c) 0))
      atTop (𝓝 (Real.polygamma 1 (lam / theta))) :=
    ((Real.contDiffOn_polygamma_Ioi 1).continuousOn.continuousAt
      (Ioi_mem_nhds hL)).tendsto.comp harg
  have hdig : Tendsto (fun t ↦ Real.digamma
      (mu * c / theta + max (fluidQueueLength q₀ lam mu theta c t - c) 0))
      atTop (𝓝 (Real.digamma (lam / theta))) := by
    have hc0 := (Real.contDiffOn_polygamma_Ioi 0).continuousOn.continuousAt (Ioi_mem_nhds hL)
    have hfun : Real.polygamma 0 = Real.digamma := funext Real.polygamma_zero
    rw [hfun] at hc0
    exact hc0.tendsto.comp harg
  let g (d p v : ℝ) : ℝ :=
    lam / mu + lam ^ 2 / mu ^ 2 + (lam / theta) * (d - Real.digamma (mu * c / theta)) + v +
      (lam ^ 2 / theta ^ 2) * (Real.polygamma 1 (mu * c / theta) - p) +
      (lam ^ 2 / theta ^ 2) * p ^ 2 * v + α * v * p
  have hg_cont : Continuous (fun z : ℝ × ℝ × ℝ ↦ g z.1 z.2.1 z.2.2) := by
    dsimp only [g]; fun_prop
  have hg_lim := hg_cont.continuousAt.tendsto.comp (hdig.prodMk_nhds (htri.prodMk_nhds hv))
  have hlim_eq :
      g (Real.digamma (lam / theta)) (Real.polygamma 1 (lam / theta)) (lam / theta) =
        lam / mu + lam ^ 2 / mu ^ 2 +
          (lam / theta) * (Real.digamma (lam / theta) - Real.digamma (mu * c / theta)) +
          lam / theta + (lam ^ 3 / theta ^ 3) * (Real.polygamma 1 (lam / theta)) ^ 2 +
          (lam ^ 2 / theta ^ 2) *
            (Real.polygamma 1 (mu * c / theta) - Real.polygamma 1 (lam / theta)) +
          α * (lam / theta) * Real.polygamma 1 (lam / theta) := by
    dsimp only [g]; ring
  rw [hlim_eq] at hg_lim
  exact ⟨hev, hg_lim⟩

/-- **Overloaded steady-state limit of `overlapVarianceApproxLiteral`**: when `mu * c < lam`,
`0 < mu`, `0 < theta`, and `0 < c`, `overlapVarianceApproxLiteral` converges as `t → ∞` to
`overlapVarianceSteadyApproxLiteral lam mu theta c`. -/
theorem tendsto_overlapVarianceApproxLiteral_atTop_of_overloaded {q₀ v₀ lam mu theta c : ℝ}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (hover : mu * c < lam) :
    Tendsto (overlapVarianceApproxLiteral q₀ v₀ lam mu theta c) atTop
      (𝓝 (lam / mu + lam ^ 2 / mu ^ 2 +
        (lam / theta) * (Real.digamma (lam / theta) - Real.digamma (mu * c / theta)) +
        lam / theta + (lam ^ 3 / theta ^ 3) * (Real.polygamma 1 (lam / theta)) ^ 2 +
        (lam ^ 2 / theta ^ 2) *
          (Real.polygamma 1 (mu * c / theta) - Real.polygamma 1 (lam / theta)) +
        2 * (lam ^ 2 / theta) * Real.polygamma 1 (lam / theta))) := by
  obtain ⟨hev, hlim⟩ := tendsto_overloaded_common (q₀ := q₀) (v₀ := v₀) hmu hθ hc hover (2 * lam)
  rw [show (2 * lam) * (lam / theta) * Real.polygamma 1 (lam / theta) =
    2 * (lam ^ 2 / theta) * Real.polygamma 1 (lam / theta) by ring] at hlim
  refine hlim.congr' (hev.mono fun t ht ↦ ?_)
  rw [overlapVarianceApproxLiteral_eq_expanded]
  simp only [ht, ↓reduceIte, mul_one]

/-- **Overloaded steady-state limit of the `1 / theta`-consistent `overlapVarianceApprox`**:
when `mu * c < lam`, `0 < mu`, `0 < theta`, and `0 < c`, `overlapVarianceApprox` converges as
`t → ∞` to `overlapVarianceSteadyApprox lam mu theta c`. -/
theorem tendsto_overlapVarianceApprox_atTop_of_overloaded {q₀ v₀ lam mu theta c : ℝ}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (hover : mu * c < lam) :
    Tendsto (overlapVarianceApprox q₀ v₀ lam mu theta c) atTop
      (𝓝 (lam / mu + lam ^ 2 / mu ^ 2 +
        (lam / theta) * (Real.digamma (lam / theta) - Real.digamma (mu * c / theta)) +
        lam / theta + (lam ^ 3 / theta ^ 3) * (Real.polygamma 1 (lam / theta)) ^ 2 +
        (lam ^ 2 / theta ^ 2) *
          (Real.polygamma 1 (mu * c / theta) - Real.polygamma 1 (lam / theta)) +
        2 * (lam ^ 2 / theta ^ 2) * Real.polygamma 1 (lam / theta))) := by
  obtain ⟨hev, hlim⟩ :=
    tendsto_overloaded_common (q₀ := q₀) (v₀ := v₀) hmu hθ hc hover (2 * lam / theta)
  rw [show (2 * lam / theta) * (lam / theta) * Real.polygamma 1 (lam / theta) =
    2 * (lam ^ 2 / theta ^ 2) * Real.polygamma 1 (lam / theta) by ring] at hlim
  refine hlim.congr' (hev.mono fun t ht ↦ ?_)
  simp only [overlapVarianceApprox_apply, digammaWaitApprox_apply, trigammaWaitVarApprox_apply,
    digammaWaitCovFn_apply, ht, ↓reduceIte]
  ring

/-- Infinite-server overlap variance reduction: whenever `q(t) ≤ c`, both
`overlapVarianceApproxLiteral` and `overlapVarianceApprox` reduce to
`lam / mu + lam ^ 2 / mu ^ 2 + diffusionVariance q₀ v₀ lam mu theta c t`. -/
theorem overlapVarianceApprox_of_fluidQueueLength_le (q₀ v₀ lam mu theta c t : ℝ)
    (hq : fluidQueueLength q₀ lam mu theta c t ≤ c) :
    overlapVarianceApprox q₀ v₀ lam mu theta c t =
        lam / mu + lam ^ 2 / mu ^ 2 + diffusionVariance q₀ v₀ lam mu theta c t ∧
      overlapVarianceApproxLiteral q₀ v₀ lam mu theta c t =
        lam / mu + lam ^ 2 / mu ^ 2 + diffusionVariance q₀ v₀ lam mu theta c t := by
  have hqsub : max (fluidQueueLength q₀ lam mu theta c t - c) 0 = 0 :=
    max_eq_right (sub_nonpos.mpr hq)
  have heq : overlapVarianceApprox q₀ v₀ lam mu theta c t =
      lam / mu + lam ^ 2 / mu ^ 2 + diffusionVariance q₀ v₀ lam mu theta c t := by
    simp only [overlapVarianceApprox_apply, digammaWaitApprox_apply, trigammaWaitVarApprox_apply,
      digammaWaitCovFn_apply, hqsub, not_lt.mpr hq, ↓reduceIte, add_zero, sub_self, zero_div,
      mul_zero]
  exact ⟨heq, (overlapVarianceApproxLiteral_eq_of_le hq).trans heq⟩

/-- Infinite-server (`c ≥ max q₀ (lam / mu)`) exact transient identity: `q(t) ≤ c` for all
`t ≥ 0`, so `overlapVarianceApprox` equals `lam / mu + lam ^ 2 / mu ^ 2 + v(t)`. -/
theorem overlapVarianceApprox_of_max_le {q₀ v₀ lam mu theta c t : ℝ} (hmu : 0 < mu) (ht : 0 ≤ t)
    (hc : max q₀ (lam / mu) ≤ c) :
    overlapVarianceApprox q₀ v₀ lam mu theta c t =
      lam / mu + lam ^ 2 / mu ^ 2 + diffusionVariance q₀ v₀ lam mu theta c t :=
  (overlapVarianceApprox_of_fluidQueueLength_le q₀ v₀ lam mu theta c t
    (fluidQueueLength_le_of_le_of_le ((le_max_left _ _).trans hc)
      (((div_le_iff₀ hmu).mp ((le_max_right _ _).trans hc)).trans_eq (mul_comm c mu))
      hmu ht)).1

private lemma tendsto_underloaded_common {q₀ v₀ lam mu theta c : ℝ}
    (hmu : 0 < mu) (hθ : 0 < theta) (hlam : lam < mu * c) :
    (∀ᶠ t in atTop, fluidQueueLength q₀ lam mu theta c t ≤ c) ∧
      Tendsto (fun t ↦ lam / mu + lam ^ 2 / mu ^ 2 + diffusionVariance q₀ v₀ lam mu theta c t)
        atTop (𝓝 (2 * lam / mu + lam ^ 2 / mu ^ 2)) := by
  have hq := tendsto_fluidQueueLength_atTop (q₀ := q₀) (lam := lam) (c := c) hmu hθ
  have hq_lim : fluidQueueSteadyState lam mu theta c = lam / mu := by
    simp [fluidQueueSteadyState_apply, not_lt.mpr hlam.le]
  rw [hq_lim] at hq
  have hev : ∀ᶠ t in atTop, fluidQueueLength q₀ lam mu theta c t ≤ c :=
    (hq.eventually (Iio_mem_nhds ((div_lt_iff₀ hmu).mpr (by linarith)))).mono fun _ h ↦ h.le
  have hv := tendsto_diffusionVariance_atTop (q₀ := q₀) (v₀ := v₀) (lam := lam) (c := c) hmu hθ
  have hv_lim : diffusionVarianceSteadyState q₀ lam mu theta c = lam / mu := by
    simp [diffusionVarianceSteadyState_apply, not_lt.mpr hlam.le, hlam.ne]
  rw [hv_lim] at hv
  have h1 : Tendsto (fun t ↦ (lam / mu + lam ^ 2 / mu ^ 2) +
      diffusionVariance q₀ v₀ lam mu theta c t) atTop
      (𝓝 ((lam / mu + lam ^ 2 / mu ^ 2) + lam / mu)) :=
    tendsto_const_nhds.add hv
  rw [show lam / mu + lam ^ 2 / mu ^ 2 + lam / mu = 2 * lam / mu + lam ^ 2 / mu ^ 2 by ring] at h1
  exact ⟨hev, h1⟩

/-- **Underloaded steady-state limit of `overlapVarianceApproxLiteral`**: when `lam < mu * c`,
`0 < mu`, and `0 < theta`, `overlapVarianceApproxLiteral` converges as `t → ∞` to the
infinite-server overlap variance `2 * lam / mu + lam ^ 2 / mu ^ 2`. -/
theorem tendsto_overlapVarianceApproxLiteral_atTop_of_underloaded {q₀ v₀ lam mu theta c : ℝ}
    (hmu : 0 < mu) (hθ : 0 < theta) (hlam : lam < mu * c) :
    Tendsto (overlapVarianceApproxLiteral q₀ v₀ lam mu theta c) atTop
      (𝓝 (2 * lam / mu + lam ^ 2 / mu ^ 2)) := by
  obtain ⟨hev, hsum⟩ := tendsto_underloaded_common (q₀ := q₀) (v₀ := v₀) hmu hθ hlam
  exact hsum.congr' (hev.mono fun t ht ↦
    (overlapVarianceApprox_of_fluidQueueLength_le q₀ v₀ lam mu theta c t ht).2.symm)

/-- **Underloaded steady-state limit of `overlapVarianceApprox`**: when `lam < mu * c`,
`0 < mu`, and `0 < theta`, `overlapVarianceApprox` converges as `t → ∞` to the infinite-server
overlap variance `2 * lam / mu + lam ^ 2 / mu ^ 2`. -/
theorem tendsto_overlapVarianceApprox_atTop_of_underloaded {q₀ v₀ lam mu theta c : ℝ}
    (hmu : 0 < mu) (hθ : 0 < theta) (hlam : lam < mu * c) :
    Tendsto (overlapVarianceApprox q₀ v₀ lam mu theta c) atTop
      (𝓝 (2 * lam / mu + lam ^ 2 / mu ^ 2)) := by
  obtain ⟨hev, hsum⟩ := tendsto_underloaded_common (q₀ := q₀) (v₀ := v₀) hmu hθ hlam
  exact hsum.congr' (hev.mono fun t ht ↦
    (overlapVarianceApprox_of_fluidQueueLength_le q₀ v₀ lam mu theta c t ht).1.symm)

/-- Infinite-server steady-state Poisson variance identity: if `S ~ Exp(mu)`,
`Q ~ Poisson(lam / mu)`, `N` is a unit-rate Poisson random measure independent of `(S, 0, Q)`, and
`S` is independent of `Q`, then the overlap count `N(lam * S) + Q` has variance
`2 * lam / mu + lam ^ 2 / mu ^ 2`. -/
theorem variance_infiniteServerSteadyOverlap_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Measure ℝ≥0} {S : Ω → ℝ} {QNat : Ω → ℕ}
    {mu : ℝ} (lam : ℝ≥0) (hmu : 0 < mu)
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N ((1 : ℝ≥0∞) • TauCeti.nnvolume))
    (hS : HasLaw S (expMeasure mu) P)
    (hQ : HasLaw QNat (poissonMeasure (lam / ⟨mu, hmu.le⟩)) P)
    (hN_indep : IndepFun N (fun ω ↦ (S ω, (QNat ω : ℝ))) P)
    (hS_indep : IndepFun S QNat P) :
    Var[fun ω ↦ (N ω).real (Ioc 0 (lam * (S ω).toNNReal)) + (QNat ω : ℝ); P] =
      2 * (lam : ℝ) / mu + (lam : ℝ) ^ 2 / mu ^ 2 := by
  let mu_nn : ℝ≥0 := ⟨mu, hmu.le⟩
  have hQ_cast : HasLaw (fun ω ↦ (QNat ω : ℝ)) Po(ℝ, lam / mu_nn) P :=
    (hasLaw_map (P := poissonMeasure (lam / mu_nn)) (X := (Nat.cast : ℕ → ℝ))
      (measurable_of_countable _).aemeasurable).fun_comp hQ
  have hQ_mem : MemLp (fun ω ↦ (QNat ω : ℝ)) 2 P :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hQ_cast.aemeasurable).mp
      (hQ_cast.map_eq ▸ TauCeti.Probability.memLp_id_map_cast_poissonMeasure (lam / mu_nn) 2)
  have hQ_var : Var[fun ω ↦ (QNat ω : ℝ); P] = (lam : ℝ) / mu := by
    rw [TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure hQ_cast]
    exact NNReal.coe_div lam mu_nn
  have hN_indep' : IndepFun N (fun ω ↦ (S ω, (0 : ℝ≥0), (QNat ω : ℝ))) P :=
    hN_indep.comp measurable_id (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hS_indep' : IndepFun S (fun ω ↦ ((0 : ℝ≥0), (QNat ω : ℝ))) P :=
    hS_indep.comp measurable_id
      (measurable_const.prodMk (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)))
  have hdec := variance_overlap_eq lam hmu hN hS (memLp_const (0 : ℝ)) hQ_mem hN_indep' hS_indep'
  have hcov0 : cov[fun _ : Ω ↦ ((0 : ℝ≥0) : ℝ), fun ω ↦ (QNat ω : ℝ); P] = 0 := by
    change cov[fun _ : Ω ↦ (0 : ℝ), fun ω ↦ (QNat ω : ℝ); P] = 0
    rw [covariance_const_left]
  have hvar0 : Var[fun _ : Ω ↦ ((0 : ℝ≥0) : ℝ); P] = 0 := by
    change Var[0; P] = 0
    exact variance_zero P
  have hint0 : ∫ _ : Ω, ((0 : ℝ≥0) : ℝ) ∂P = 0 := by simp
  have hv := hdec.2
  simp only [add_zero, hint0, hvar0, hcov0, mul_zero, hQ_var] at hv
  rw [hv]; ring

end SteadyStateVarianceLimits

/-! ### 4. Joint non-vacuity and benchmark regime verification on Table 1 -/

section Table1Benchmarks

/-- Eight benchmark parameter configurations `(q₀, lam, mu, theta, c)` with `lam ∈ {10, 40}`,
`mu = 1`, `theta ∈ {1/2, 2}`, `c = 30`, and `q₀ ∈ {10, 50}`. -/
def table1Params : Fin 8 → ℝ≥0 × ℝ≥0 × ℝ≥0 × ℝ≥0 × ℝ≥0
  | ⟨0, _⟩ => (10, 10, 1, 1 / 2, 30)
  | ⟨1, _⟩ => (50, 10, 1, 1 / 2, 30)
  | ⟨2, _⟩ => (10, 10, 1, 2, 30)
  | ⟨3, _⟩ => (50, 10, 1, 2, 30)
  | ⟨4, _⟩ => (10, 40, 1, 1 / 2, 30)
  | ⟨5, _⟩ => (50, 40, 1, 1 / 2, 30)
  | ⟨6, _⟩ => (10, 40, 1, 2, 30)
  | ⟨7, _⟩ => (50, 40, 1, 2, 30)
/-- Unapplied definitional equality for `table1Params`. -/
theorem table1Params_def : table1Params = fun i : Fin 8 ↦ match i with
  | ⟨0, _⟩ => (10, 10, 1, 1 / 2, 30)
  | ⟨1, _⟩ => (50, 10, 1, 1 / 2, 30)
  | ⟨2, _⟩ => (10, 10, 1, 2, 30)
  | ⟨3, _⟩ => (50, 10, 1, 2, 30)
  | ⟨4, _⟩ => (10, 40, 1, 1 / 2, 30)
  | ⟨5, _⟩ => (50, 40, 1, 1 / 2, 30)
  | ⟨6, _⟩ => (10, 40, 1, 2, 30)
  | ⟨7, _⟩ => (50, 40, 1, 2, 30) := by rfl
/-- Evaluation lemma for benchmark configuration index `0`. -/
@[simp] theorem table1Params_0 : table1Params 0 = (10, 10, 1, 1 / 2, 30) := by rfl
/-- Evaluation lemma for benchmark configuration index `1`. -/
@[simp] theorem table1Params_1 : table1Params 1 = (50, 10, 1, 1 / 2, 30) := by rfl
/-- Evaluation lemma for benchmark configuration index `2`. -/
@[simp] theorem table1Params_2 : table1Params 2 = (10, 10, 1, 2, 30) := by rfl
/-- Evaluation lemma for benchmark configuration index `3`. -/
@[simp] theorem table1Params_3 : table1Params 3 = (50, 10, 1, 2, 30) := by rfl
/-- Evaluation lemma for benchmark configuration index `4`. -/
@[simp] theorem table1Params_4 : table1Params 4 = (10, 40, 1, 1 / 2, 30) := by rfl
/-- Evaluation lemma for benchmark configuration index `5`. -/
@[simp] theorem table1Params_5 : table1Params 5 = (50, 40, 1, 1 / 2, 30) := by rfl
/-- Evaluation lemma for benchmark configuration index `6`. -/
@[simp] theorem table1Params_6 : table1Params 6 = (10, 40, 1, 2, 30) := by rfl
/-- Evaluation lemma for benchmark configuration index `7`. -/
@[simp] theorem table1Params_7 : table1Params 7 = (50, 40, 1, 2, 30) := by rfl

private lemma table1_pointwise_ok (t : ℝ≥0) {v₀ : ℝ} (hv₀ : 0 ≤ v₀)
    {q₀ lam mu theta c : ℝ≥0} (hmu : 0 < mu) (hθ : 0 < theta) (hc1 : 1 ≤ c) :
    0 < mu ∧ 0 < theta ∧ 1 ≤ c ∧ 0 < c ∧
      0 ≤ fluidQueueLength q₀ lam mu theta c t ∧
      0 ≤ diffusionVariance q₀ v₀ lam mu theta c t ∧
      0 ≤ fluidWaitTime q₀ lam mu theta c t ∧
      0 ≤ overlapVarianceApprox q₀ v₀ lam mu theta c t ∧
      0 ≤ overlapVarianceApproxLiteral q₀ v₀ lam mu theta c t ∧
      MemLp (overlapProcess ⌊(q₀ : ℝ≥0)⌋₊ lam mu theta c t) 2 (erlangAMeasure mu) ∧
      Tendsto (fun η : ℝ ↦
          ∫ ω, (scaledVirtualWait q₀ lam mu theta c η.toNNReal t ω : ℝ) ∂erlangAMeasure mu)
        atTop (𝓝 (fluidWaitTime q₀ lam mu theta c t)) := by
  have hc : 0 < c := lt_of_lt_of_le one_pos hc1
  exact ⟨hmu, hθ, hc1, hc,
    fluidQueueLength_nonneg q₀.coe_nonneg lam.coe_nonneg hmu hθ hc t.coe_nonneg,
    diffusionVariance_nonneg q₀.coe_nonneg hv₀ lam.coe_nonneg hmu hθ hc t.coe_nonneg,
    fluidWaitTime_nonneg hmu hθ hc t,
    overlapVarianceApprox_nonneg q₀.coe_nonneg hv₀ lam.coe_nonneg hmu hθ hc t.coe_nonneg,
    overlapVarianceApproxLiteral_nonneg q₀.coe_nonneg hv₀ lam.coe_nonneg hmu hθ hc t.coe_nonneg,
    (memLp_and_variance_overlapProcess hmu _ lam mu theta c t hmu hc1).1,
    tendsto_integral_scaledVirtualWait hmu hθ hc t⟩

private lemma table1_tendsto_under (v₀ : ℝ) {q₀ lam mu theta c : ℝ}
    (hmu : 0 < mu) (hθ : 0 < theta) (hlam : lam < mu * c) :
    Tendsto (overlapVarianceApprox q₀ v₀ lam mu theta c) atTop
        (𝓝 (overlapVarianceSteadyApprox lam mu theta c)) ∧
      Tendsto (overlapVarianceApproxLiteral q₀ v₀ lam mu theta c) atTop
        (𝓝 (overlapVarianceSteadyApproxLiteral lam mu theta c)) := by
  simp only [overlapVarianceSteadyApprox_apply, overlapVarianceSteadyApproxLiteral_apply,
    not_lt.mpr hlam.le, ↓reduceIte]
  exact ⟨tendsto_overlapVarianceApprox_atTop_of_underloaded hmu hθ hlam,
    tendsto_overlapVarianceApproxLiteral_atTop_of_underloaded hmu hθ hlam⟩

private lemma table1_tendsto_over (v₀ : ℝ) {q₀ lam mu theta c : ℝ}
    (hmu : 0 < mu) (hθ : 0 < theta) (hc : 0 < c) (hover : mu * c < lam) :
    Tendsto (overlapVarianceApprox q₀ v₀ lam mu theta c) atTop
        (𝓝 (overlapVarianceSteadyApprox lam mu theta c)) ∧
      Tendsto (overlapVarianceApproxLiteral q₀ v₀ lam mu theta c) atTop
        (𝓝 (overlapVarianceSteadyApproxLiteral lam mu theta c)) := by
  simp only [overlapVarianceSteadyApprox_apply, overlapVarianceSteadyApproxLiteral_apply,
    hover, ↓reduceIte]
  exact ⟨tendsto_overlapVarianceApprox_atTop_of_overloaded hmu hθ hc hover,
    tendsto_overlapVarianceApproxLiteral_atTop_of_overloaded hmu hθ hc hover⟩

/-- Joint non-vacuity and regime verification across all eight benchmark parameter sets
(`table1Params 0` through `table1Params 7`): every configuration satisfies all positivity and
capacity hypotheses (`0 < mu`, `0 < theta`, `1 ≤ c`) for the fluid, diffusion-variance,
waiting-time, and overlap-variance theorems, exercises all four non-degenerate
`(q₀ vs. c) × (lam vs. mu * c)` branches (with `t₁* > 0` for indices `1, 3` and `t₂* > 0` for
indices `4, 6`), converges to its regime steady-state overlap variance limit, and realizes both
steady-state over-dispersion (`q(∞) < v(∞)` at indices `4, 5`) and under-dispersion
(`v(∞) < q(∞)` at indices `6, 7`). -/
theorem table1_regimes_joint_witness (t : ℝ≥0) (v₀ : ℝ) (hv₀ : 0 ≤ v₀) :
    (∀ i : Fin 8,
      let (q₀, lam, mu, theta, c) := table1Params i
      0 < mu ∧ 0 < theta ∧ 1 ≤ c ∧ 0 < c ∧
        0 ≤ fluidQueueLength q₀ lam mu theta c t ∧
        0 ≤ diffusionVariance q₀ v₀ lam mu theta c t ∧
        0 ≤ fluidWaitTime q₀ lam mu theta c t ∧
        0 ≤ overlapVarianceApprox q₀ v₀ lam mu theta c t ∧
        0 ≤ overlapVarianceApproxLiteral q₀ v₀ lam mu theta c t ∧
        MemLp (overlapProcess ⌊(q₀ : ℝ≥0)⌋₊ lam mu theta c t) 2 (erlangAMeasure mu) ∧
        Tendsto (fun η : ℝ ↦
            ∫ ω, (scaledVirtualWait q₀ lam mu theta c η.toNNReal t ω : ℝ) ∂erlangAMeasure mu)
          atTop (𝓝 (fluidWaitTime q₀ lam mu theta c t))) ∧
    (∀ i : Fin 8,
      let (q₀, lam, mu, theta, c) := table1Params i
      Tendsto (overlapVarianceApprox q₀ v₀ lam mu theta c) atTop
        (𝓝 (overlapVarianceSteadyApprox lam mu theta c)) ∧
      Tendsto (overlapVarianceApproxLiteral q₀ v₀ lam mu theta c) atTop
        (𝓝 (overlapVarianceSteadyApproxLiteral lam mu theta c))) ∧
    ((let (q₀, lam, mu, _theta, c) := table1Params 0; (q₀ : ℝ) < c ∧ (lam : ℝ) < mu * c) ∧
      (let (q₀, lam, mu, _theta, c) := table1Params 2; (q₀ : ℝ) < c ∧ (lam : ℝ) < mu * c) ∧
      (let (q₀, lam, mu, theta, c) := table1Params 1;
        (c : ℝ) < q₀ ∧ (lam : ℝ) < mu * c ∧ 0 < fluidDownSwitchTime q₀ lam mu theta c) ∧
      (let (q₀, lam, mu, theta, c) := table1Params 3;
        (c : ℝ) < q₀ ∧ (lam : ℝ) < mu * c ∧ 0 < fluidDownSwitchTime q₀ lam mu theta c) ∧
      (let (q₀, lam, mu, _theta, c) := table1Params 4;
        (q₀ : ℝ) < c ∧ (mu : ℝ) * c < lam ∧ 0 < fluidUpSwitchTime q₀ lam mu c) ∧
      (let (q₀, lam, mu, _theta, c) := table1Params 6;
        (q₀ : ℝ) < c ∧ (mu : ℝ) * c < lam ∧ 0 < fluidUpSwitchTime q₀ lam mu c) ∧
      (let (q₀, lam, mu, _theta, c) := table1Params 5; (c : ℝ) < q₀ ∧ (mu : ℝ) * c < lam) ∧
      (let (q₀, lam, mu, _theta, c) := table1Params 7; (c : ℝ) < q₀ ∧ (mu : ℝ) * c < lam)) ∧
    ((let (q₀, lam, mu, theta, c) := table1Params 4;
        fluidQueueSteadyState lam mu theta c < diffusionVarianceSteadyState q₀ lam mu theta c) ∧
      (let (q₀, lam, mu, theta, c) := table1Params 5;
        fluidQueueSteadyState lam mu theta c < diffusionVarianceSteadyState q₀ lam mu theta c) ∧
      (let (q₀, lam, mu, theta, c) := table1Params 6;
        diffusionVarianceSteadyState q₀ lam mu theta c < fluidQueueSteadyState lam mu theta c) ∧
      (let (q₀, lam, mu, theta, c) := table1Params 7;
        diffusionVarianceSteadyState q₀ lam mu theta c <
          fluidQueueSteadyState lam mu theta c)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> exact table1_pointwise_ok t hv₀ (by norm_num) (by norm_num) (by norm_num)
  · intro i
    fin_cases i
    · exact table1_tendsto_under v₀ (by norm_num) (by norm_num) (by norm_num)
    · exact table1_tendsto_under v₀ (by norm_num) (by norm_num) (by norm_num)
    · exact table1_tendsto_under v₀ (by norm_num) (by norm_num) (by norm_num)
    · exact table1_tendsto_under v₀ (by norm_num) (by norm_num) (by norm_num)
    · exact table1_tendsto_over v₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact table1_tendsto_over v₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact table1_tendsto_over v₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact table1_tendsto_over v₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine ⟨by norm_num, by norm_num,
      ⟨by norm_num, by norm_num, fluidDownSwitchTime_pos (by norm_num) (by norm_num) (by norm_num)⟩,
      ⟨by norm_num, by norm_num, fluidDownSwitchTime_pos (by norm_num) (by norm_num) (by norm_num)⟩,
      ⟨by norm_num, by norm_num, fluidUpSwitchTime_pos (by norm_num) (by norm_num) (by norm_num)⟩,
      ⟨by norm_num, by norm_num, fluidUpSwitchTime_pos (by norm_num) (by norm_num) (by norm_num)⟩,
      by norm_num, by norm_num⟩
  · refine ⟨
      fluidQueueSteadyState_lt_diffusionVarianceSteadyState_of_lt (by norm_num) (by norm_num)
        (by norm_num) (by norm_num),
      fluidQueueSteadyState_lt_diffusionVarianceSteadyState_of_lt (by norm_num) (by norm_num)
        (by norm_num) (by norm_num),
      diffusionVarianceSteadyState_lt_fluidQueueSteadyState_of_lt (by norm_num) (by norm_num)
        (by norm_num) (by norm_num),
      diffusionVarianceSteadyState_lt_fluidQueueSteadyState_of_lt (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)⟩

end Table1Benchmarks

end Papers.arxiv_2308_04684
