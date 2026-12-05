module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikki Sonenberg, Victoria Volodina, Peter
   G. Challenor, Jim Q. Smith, "Using infinite server queues with partial information for
   occupancy prediction", arXiv:2302.11395 (v1), https://arxiv.org/abs/2302.11395v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2302_11395.ConditionalQueue
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Last Departure Times and Known Elapsed Service Times

This module formalizes Section 3.2.1 and Section 4.3 of Sonenberg et al.: the order-statistic
distribution of the
maximum remaining service time, the measurable last-departure random variable
$T = (D - \gamma)^+$ constructed directly from the marked Poisson random measure $N$,
Goldberg--Whitt's Theorem 2.2 on the last departure time after arrival termination (Eqs. 12--14
and the $k$-th moment layer-cake identity), and the conditional remaining service-time
distribution, mean, and variance when elapsed service times are known.

## Main declarations

- `Papers.arxiv_2302_11395.lastDeparture_forall_le_eq_pow`,
  `lastDeparture_max_cdf_eq_pow`, and `lastDeparture_max_cdf_nonvacuity_witness`:
  CDF $\mathbb{P}[M_n \le x] = G_\tau(x)^n$ of the maximum of $n$ i.i.d. remaining service times
  and explicit non-vacuity witness (Section 3.2.1).
- `Papers.arxiv_2302_11395.lastDepartureTime`, `lastDepartureTime_le_iff_of_exists`,
  `measurable_lastDepartureTime`, `ae_exists_region3_eq_zero`: direct construction and
  measurability of the last departure time $T = (D - \gamma)^+$ from the marked Poisson random
  measure $N$.
- `Papers.arxiv_2302_11395.lastDepartureCdf` and `lastDepartureCcdf`: last departure CDF
  $e^{-\nu_\gamma G_\gamma^c(x)}$ and CCDF $1 - e^{-\nu_\gamma G_\gamma^c(x)}$ (Eq. 12).
- `Papers.arxiv_2302_11395.hasSum_poissonMeasure_mul_one_sub_pow` and
  `lastDepartureCdf_eq_tsum_poissonMeasure`: Poisson-mixture identity deriving Eq. 12.
- `Papers.arxiv_2302_11395.lastDeparture_noSurvivors_prob`,
  `lastDeparture_hasSurvivors_prob`, `cdf_lastDepartureTime_eq_nonneg`,
  `cdf_lastDepartureTime_eq_neg`, `cdf_lastDepartureTime_eq`, `prob_lastDepartureTime_gt_eq`,
  and `lastDepartureTime_nonvacuity_witness`: direct Poisson random measure survival/void
  probabilities and CDF/CCDF of `lastDepartureTime` (Eqs. 12--13).
- `Papers.arxiv_2302_11395.tendsto_lastDepartureCcdf_div_atTop` and
  `tendsto_prob_lastDepartureTime_gt_div_atTop`: asymptotic tail equivalence
  $\mathbb{P}[T > x] / (\nu_\gamma G_\gamma^c(x)) \to 1$ as $x \to \infty$ (Eq. 13).
- `Papers.arxiv_2302_11395.lastDepartureCdf_eq_iff`, `lastDepartureCdf_quantile_eq`,
  `quantile_lastDeparture_eq`, `quantile_lastDepartureTime_eq`, and
  `quantile_lastDeparture_nonvacuity_witness`: quantile inversion relation
  $q_T(u) = q_{X_\gamma}(1 - \log(1 / u) / \nu_\gamma)$ (Eq. 14) wired both
  to `lastDepartureTime` and to general probability measures with explicit witness.
- `Papers.arxiv_2302_11395.lintegral_pow_toReal_eq_integral_Ioi_meas_lt`,
  `integral_pow_eq_integral_Ioi_meas_lt`, and `integral_pow_lastDepartureTime_eq`: $k$-th moment
  layer-cake identity $\mathbb{E}[T^k] = \int_0^\infty k x^{k - 1} \mathbb{P}[T > x]\,dx$
  (Theorem 2.2, line 303).
- `Papers.arxiv_2302_11395.elapsedResidualCcdf` and `elapsedResidualCdf`: conditional remaining
  service-time CCDF $H_x^c(t) = G^c(t + x) / G^c(x)$ and CDF $H_x(t) = 1 - H_x^c(t)$
  (Section 4.3, line 420).
- `Papers.arxiv_2302_11395.sum_indicator_integral_eq`, `sum_indicator_variance_eq`,
  `elapsedResidual_sum_mean`, `elapsedResidual_sum_variance`,
  `elapsedResidual_sum_mean_of_hasLaw`, `elapsedResidual_sum_variance_of_hasLaw`, and
  `elapsedResidual_sum_nonvacuity_witness`: conditional mean $\sum_{i=1}^n H_{y_i}^c(t)$,
  variance $\sum_{i=1}^n H_{y_i}^c(t) H_{y_i}(t)$, `HasLaw` Bernoulli companions, and explicit
  independent indicator witness (Section 4.3, line 423).

## Source correspondence

- `main.tex`, Section 3.2.1 (`\label{lastdeparture}`, lines
  282--305), Theorem 2.2 (`\label{goldbergtheorem22}`, Eqs. 12--14 `\label{goldberg1}`--
  `\label{goldberg3}`), and Section 4.3 (`\label{subsec:assumptions}`, lines 419--424).

## Source notes

- Eq. 12 (`main.tex:295`) prints $\nu_t$ as a typographical subscript for
  $\nu_\gamma$ (the remaining intensity at termination time $\gamma$ introduced at line 288).
- Theorem 2.2 (`main.tex:303`) prints $E[T > x]$ inside the $k$-th
  moment layer-cake integral as a typographical slip for $P[T > x]$.
- Otherwise, none.
-/

@[expose] public section

namespace Papers.arxiv_2302_11395

open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ### Section 3.2.1: Maximum of i.i.d. remaining service times -/

/-- Order-statistic CDF for $n$ i.i.d. remaining service times (`\label{lastdeparture}`, line 287):
if $X_1, \dots, X_n$ are independent with common marginal CDF value $G_\tau(x)$ at $x$, then
$\mathbb{P}[\forall i,\, X_i \le x] = G_\tau(x)^n$. -/
theorem lastDeparture_forall_le_eq_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam : ℝ → ℝ≥0} {G : Measure ℝ≥0} {τ : ℝ} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_indep : iIndepFun X P) (x : ℝ)
    (hX_cdf : ∀ i, P.real {ω | X i ω ≤ x} = remainingServiceCdf lam G τ x) :
    P.real {ω | ∀ i : Fin n, X i ω ≤ x} = (remainingServiceCdf lam G τ x) ^ n := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  have heq : {ω | ∀ i : Fin n, X i ω ≤ x} =
      ⋂ i ∈ (Finset.univ : Finset (Fin n)), X i ⁻¹' Iic x := by
    ext ω
    simp
  rw [measureReal_def, heq,
    hX_indep.measure_inter_preimage_eq_mul Finset.univ (fun _ _ => measurableSet_Iic),
    ENNReal.toReal_prod]
  have hterm : ∀ i : Fin n, (P (X i ⁻¹' Iic x)).toReal = remainingServiceCdf lam G τ x := fun i =>
    hX_cdf i
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Explicit maximum form $M_n = \max\{X^1_\tau, \dots, X^n_\tau\}$ for $n \ge 1$
(`\label{lastdeparture}`, line 287): $\mathbb{P}[M_n \le x] = G_\tau(x)^n$. -/
theorem lastDeparture_max_cdf_eq_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam : ℝ → ℝ≥0} {G : Measure ℝ≥0} {τ : ℝ} {n : ℕ} [NeZero n] {X : Fin n → Ω → ℝ}
    (hX_indep : iIndepFun X P) (x : ℝ)
    (hX_cdf : ∀ i, P.real {ω | X i ω ≤ x} = remainingServiceCdf lam G τ x) :
    P.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω) ≤ x} =
      (remainingServiceCdf lam G τ x) ^ n := by
  have heq : {ω | Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω) ≤ x} =
      {ω | ∀ i : Fin n, X i ω ≤ x} := by
    ext ω
    simp [Finset.sup'_le_iff]
  rw [heq]
  exact lastDeparture_forall_le_eq_pow hX_indep x hX_cdf

/-- Explicit non-vacuity witness for `lastDeparture_forall_le_eq_pow` and
`lastDeparture_max_cdf_eq_pow`: on `Ω = Fin 2 → ℝ` equipped with `Measure.pi` of two
`Uniform(0, 1)` laws, unit arrival rate `lam = fun _ => 1`, deterministic service time
`G = Measure.dirac 1`, `τ = 0`, and `x = 1 / 2`, the coordinate projections satisfy
`iIndepFun X P`, `P.real {ω | X i ω ≤ 1 / 2} = remainingServiceCdf lam G 0 (1 / 2) = 1 / 2`,
and `0 < (remainingServiceCdf lam G 0 (1 / 2)) ^ 2 < 1`. -/
theorem lastDeparture_max_cdf_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (lam : ℝ → ℝ≥0) (G : Measure ℝ≥0) (τ x : ℝ) (X : Fin 2 → Ω → ℝ),
      IsProbabilityMeasure P ∧
      IsProbabilityMeasure G ∧
      iIndepFun X P ∧
      (∀ i, P.real {ω | X i ω ≤ x} = remainingServiceCdf lam G τ x) ∧
      0 < (remainingServiceCdf lam G τ x) ^ 2 ∧
      (remainingServiceCdf lam G τ x) ^ 2 < 1 ∧
      P.real {ω | Finset.univ.sup' Finset.univ_nonempty (fun i => X i ω) ≤ x} =
        (remainingServiceCdf lam G τ x) ^ 2 := by
  let lam : ℝ → ℝ≥0 := fun _ => (1 : ℝ≥0)
  let G : Measure ℝ≥0 := Measure.dirac (1 : ℝ≥0)
  let μ₀ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num⟩
  have hμ₀_half : μ₀.real (Iic (1 / 2 : ℝ)) = 1 / 2 := by
    rw [measureReal_def, Measure.restrict_apply measurableSet_Iic,
      show Iic (1 / 2 : ℝ) ∩ Ioo (0 : ℝ) 1 = Ioc (0 : ℝ) (1 / 2) by
        ext y
        simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, by linarith⟩⟩,
      Real.volume_Ioc]
    norm_num
  have hint_G : Integrable (fun u : ℝ≥0 => (u : ℝ)) G := integrable_dirac (by norm_num)
  have hmean_G : serviceMean G = 1 := by
    rw [serviceMean_def, integral_dirac]
    simp
  have hmean_pos : 0 < serviceMean G := by linarith
  have hccdf : remainingServiceCcdf lam G 0 (1 / 2) = 1 / 2 := by
    rw [remainingServiceCcdf_const 1 zero_lt_one G hint_G hmean_pos 0 (by norm_num),
      excessCcdf_def, Measure.equilibriumExcessLaw_dirac (1 : ℝ≥0)]
    simp only [ENNReal.coe_one, inv_one, one_smul, NNReal.coe_one, measureReal_def,
      Measure.restrict_apply measurableSet_Ioi]
    have hinter : Ioi (1 / 2 : ℝ) ∩ Ioo 0 1 = Ioo (1 / 2 : ℝ) 1 := by
      ext u
      simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, by linarith, h3⟩⟩
    rw [hinter, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hcdf : remainingServiceCdf lam G 0 (1 / 2) = 1 / 2 := by
    rw [remainingServiceCdf_def, hccdf]
    norm_num
  let P : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 => μ₀)
  let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω => ω i
  have hX_indep : iIndepFun X P :=
    ProbabilityTheory.iIndepFun_pi fun _ => measurable_id.aemeasurable
  have hX_cdf :
      ∀ i : Fin 2, P.real {ω | X i ω ≤ 1 / 2} = remainingServiceCdf lam G 0 (1 / 2) := by
    intro i
    have hset : ({ω : Fin 2 → ℝ | X i ω ≤ 1 / 2} : Set (Fin 2 → ℝ)) =
        Set.univ.pi (fun j => if j = i then Iic (1 / 2 : ℝ) else univ) := by
      ext ω
      simp only [mem_ofPred_eq, Set.mem_pi, mem_univ, forall_true_left, X]
      refine ⟨fun h j => ?_, fun h => by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simpa using h
      · simp [hj]
    rw [measureReal_def, hset, Measure.pi_pi, Finset.prod_eq_single i
      (fun j _ hj => by rw [ite_eq_right_iff.mpr fun h => absurd h hj, measure_univ])
      (fun hi => absurd (Finset.mem_univ i) hi),
      ite_eq_left_iff.mpr fun h => absurd rfl h, ← measureReal_def, hμ₀_half, hcdf]
  have hmax_eq := lastDeparture_max_cdf_eq_pow hX_indep (1 / 2) hX_cdf
  have hpow_pos : 0 < (remainingServiceCdf lam G 0 (1 / 2)) ^ 2 := by
    rw [hcdf]; norm_num
  have hpow_lt : (remainingServiceCdf lam G 0 (1 / 2)) ^ 2 < 1 := by
    rw [hcdf]; norm_num
  exact ⟨Fin 2 → ℝ, inferInstance, P, lam, G, 0, 1 / 2, X, inferInstance, inferInstance,
    hX_indep, hX_cdf, hpow_pos, hpow_lt, hmax_eq⟩

/-! ### Section 3.2.1: Goldberg--Whitt (2008) Theorem 2.2 -/

/-- Last departure time CDF $\mathbb{P}[T \le x] = e^{-\nu G^c(x)}$ after arrival termination
(Goldberg--Whitt Theorem 2.2, Eq. 12 `\label{goldberg1}`; note that `main.tex` line 295 writes
$\nu_t$ as a typographical subscript for $\nu_\gamma$). -/
noncomputable def lastDepartureCdf (nu : ℝ) (Gc : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-nu * Gc x)

/-- Definition lemma for `lastDepartureCdf`. -/
theorem lastDepartureCdf_def (nu : ℝ) (Gc : ℝ → ℝ) (x : ℝ) :
    lastDepartureCdf nu Gc x = Real.exp (-nu * Gc x) := rfl

/-- Last departure time CCDF $\mathbb{P}[T > x] = 1 - e^{-\nu G^c(x)}$ after arrival termination
(Goldberg--Whitt Theorem 2.2, Eq. 13 `\label{goldberg2}`). -/
noncomputable def lastDepartureCcdf (nu : ℝ) (Gc : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 - lastDepartureCdf nu Gc x

/-- Definition lemma for `lastDepartureCcdf`. -/
theorem lastDepartureCcdf_def (nu : ℝ) (Gc : ℝ → ℝ) (x : ℝ) :
    lastDepartureCcdf nu Gc x = 1 - lastDepartureCdf nu Gc x := rfl

/-- Complement identity $F_T(x) + F_T^c(x) = 1$. -/
theorem lastDepartureCdf_add_lastDepartureCcdf (nu : ℝ) (Gc : ℝ → ℝ) (x : ℝ) :
    lastDepartureCdf nu Gc x + lastDepartureCcdf nu Gc x = 1 := by
  rw [lastDepartureCcdf_def]
  ring

/-- Positivity of `lastDepartureCdf nu Gc x`. -/
theorem lastDepartureCdf_pos (nu : ℝ) (Gc : ℝ → ℝ) (x : ℝ) :
    0 < lastDepartureCdf nu Gc x :=
  Real.exp_pos _

/-- Upper bound `lastDepartureCdf nu Gc x ≤ 1` when $\nu \ge 0$ and $G^c(x) \ge 0$. -/
theorem lastDepartureCdf_le_one {nu : ℝ} {Gc : ℝ → ℝ} {x : ℝ} (hnu : 0 ≤ nu) (hGc : 0 ≤ Gc x) :
    lastDepartureCdf nu Gc x ≤ 1 := by
  rw [lastDepartureCdf_def, Real.exp_le_one_iff]
  nlinarith

/-- Nonnegativity of `lastDepartureCcdf nu Gc x` when $\nu \ge 0$ and $G^c(x) \ge 0$. -/
theorem lastDepartureCcdf_nonneg {nu : ℝ} {Gc : ℝ → ℝ} {x : ℝ} (hnu : 0 ≤ nu) (hGc : 0 ≤ Gc x) :
    0 ≤ lastDepartureCcdf nu Gc x := by
  rw [lastDepartureCcdf_def, sub_nonneg]
  exact lastDepartureCdf_le_one hnu hGc

/-- Strict upper bound `lastDepartureCcdf nu Gc x < 1`. -/
theorem lastDepartureCcdf_lt_one (nu : ℝ) (Gc : ℝ → ℝ) (x : ℝ) :
    lastDepartureCcdf nu Gc x < 1 := by
  rw [lastDepartureCcdf_def]
  linarith [lastDepartureCdf_pos nu Gc x]

/-- Poisson-mixture generating identity: for $N \sim \mathrm{Po}(r)$ and $q \in \mathbb{R}$,
$\sum_{n = 0}^\infty \mathbb{P}[N = n] (1 - q)^n = e^{-r q}$. -/
theorem hasSum_poissonMeasure_mul_one_sub_pow (r : ℝ≥0) (q : ℝ) :
    HasSum (fun n : ℕ => (poissonMeasure r).real {n} * (1 - q) ^ n)
      (Real.exp (-(r : ℝ) * q)) := by
  have h1 := TauCeti.Probability.hasSum_pow_poissonMeasure r (1 - q)
  have hexp : ((1 - q) - 1) * (r : ℝ) = -(r : ℝ) * q := by ring
  rw [hexp] at h1
  convert h1 using 1
  ext n
  rw [poissonMeasure_real_singleton]

/-- Poisson-mixture formula for the last departure CDF (Goldberg--Whitt Theorem 2.2, Eq. 12
`\label{goldberg1}`): when $N_\gamma \sim \mathrm{Po}(r)$,
$e^{-r G^c(x)} = \sum_{n = 0}^\infty \mathbb{P}[N_\gamma = n]\,(1 - G^c(x))^n$. -/
theorem lastDepartureCdf_eq_tsum_poissonMeasure (r : ℝ≥0) (Gc : ℝ → ℝ) (x : ℝ) :
    lastDepartureCdf (r : ℝ) Gc x =
      ∑' n : ℕ, (poissonMeasure r).real {n} * (1 - Gc x) ^ n :=
  ((hasSum_poissonMeasure_mul_one_sub_pow r (Gc x)).tsum_eq).symm

/-- Goldberg--Whitt Theorem 2.2, Eq. (12): for a marked Poisson random
measure $N$ modeling an $M_t/G/\infty$ queue with arrival rate $\lambda$ and service-time law $G$,
if the arrival process is terminated at time $\gamma$, the probability that no individuals present
at
time $\gamma$ remain in service at time $\gamma + x$ ($x \ge 0$) is
$e^{-\nu_\gamma G_\gamma^c(x)}$. -/
theorem lastDeparture_noSurvivors_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (γ x : ℝ) (hx : 0 ≤ x)
    (hfin : arrivalServiceIntensity lam G (busyRegion γ) < ∞)
    (hnu : 0 < remainingIntensity lam G γ) :
    P.real {ω | N ω (region3 γ x) = 0} =
      lastDepartureCdf (remainingIntensity lam G γ) (remainingServiceCcdf lam G γ) x := by
  have hsub : region3 γ x ⊆ busyRegion γ := fun p hp =>
    ⟨hp.1, lt_of_le_of_lt (le_add_of_nonneg_right hx) hp.2⟩
  have hfin3 : arrivalServiceIntensity lam G (region3 γ x) < ∞ :=
    lt_of_le_of_lt (measure_mono hsub) hfin
  have hset_ae : ({ω | N ω (region3 γ x) = 0} : Set Ω) =ᵐ[P]
      {ω | ⌊(N ω (region3 γ x)).toNNReal⌋₊ = 0} := by
    filter_upwards [hN.ae_natCast_natFloor_eq (measurableSet_region3 γ x) hfin3] with ω hω
    conv_lhs => rw [← hω]
    rw [Nat.cast_eq_zero]
  have hLaw := hN.hasLaw_natFloor (measurableSet_region3 γ x) hfin3
  have hpre : P {ω | ⌊(N ω (region3 γ x)).toNNReal⌋₊ = 0} =
      poissonMeasure (arrivalServiceIntensity lam G (region3 γ x)).toNNReal {0} := by
    rw [← hLaw.map_eq, Measure.map_apply_of_aemeasurable hLaw.aemeasurable
      (measurableSet_singleton 0)]
    rfl
  rw [measureReal_def, measure_congr hset_ae, hpre, ← measureReal_def,
    poissonMeasure_real_singleton]
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  rw [← ENNReal.coe_toReal, ENNReal.coe_toNNReal hfin3.ne,
    arrivalServiceIntensity_region3_toReal lam hlam G γ x hx hfin3,
    lastDepartureCdf_def, remainingServiceCcdf_def, neg_mul, mul_inv_cancel_left₀ hnu.ne']

/-- Goldberg--Whitt Theorem 2.2, Eq. (13): under the hypotheses of
`lastDeparture_noSurvivors_prob`, the probability that at least one individual present at time
$\gamma$ remains in service at time $\gamma + x$ ($x \ge 0$) is
$1 - e^{-\nu_\gamma G_\gamma^c(x)}$. -/
theorem lastDeparture_hasSurvivors_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (γ x : ℝ) (hx : 0 ≤ x)
    (hfin : arrivalServiceIntensity lam G (busyRegion γ) < ∞)
    (hnu : 0 < remainingIntensity lam G γ) :
    P.real {ω | 0 < N ω (region3 γ x)} =
      lastDepartureCcdf (remainingIntensity lam G γ) (remainingServiceCcdf lam G γ) x := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hmeas0 : MeasurableSet {ω | N ω (region3 γ x) = 0} :=
    (measurableSet_singleton 0).preimage
      ((Measure.measurable_coe (measurableSet_region3 γ x)).comp hN.measurable)
  have hcompl : ({ω | N ω (region3 γ x) = 0} : Set Ω)ᶜ = {ω | 0 < N ω (region3 γ x)} := by
    ext ω
    simp [pos_iff_ne_zero]
  have hsum := probReal_add_probReal_compl (μ := P) hmeas0
  rw [hcompl, lastDeparture_noSurvivors_prob hlam hN γ x hx hfin hnu] at hsum
  rw [lastDepartureCcdf_def]
  linarith

/-- Asymptotic tail equivalence (Goldberg--Whitt Theorem 2.2, Eq. 13 `\label{goldberg2}`):
if $\nu > 0$, $G^c(x) \to 0$ as $x \to \infty$, and $G^c(x) > 0$ eventually, then
$(1 - e^{-\nu G^c(x)}) / (\nu G^c(x)) \to 1$ as $x \to \infty$. -/
theorem tendsto_lastDepartureCcdf_div_atTop {nu : ℝ} {Gc : ℝ → ℝ} (hnu : 0 < nu)
    (hGc_tendsto : Tendsto Gc atTop (𝓝 0)) (hGc_pos : ∀ᶠ x in atTop, 0 < Gc x) :
    Tendsto (fun x => lastDepartureCcdf nu Gc x / (nu * Gc x)) atTop (𝓝 1) := by
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * (Real.exp t - 1)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (Real.hasDerivAt_exp 0).tendsto_slope_zero
  have harg_nhds : Tendsto (fun x => -nu * Gc x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := -nu)).mul hGc_tendsto
  have harg_ne : ∀ᶠ x in atTop, -nu * Gc x ≠ 0 := by
    filter_upwards [hGc_pos] with x hx
    exact mul_ne_zero (neg_ne_zero.mpr hnu.ne') hx.ne'
  have harg : Tendsto (fun x => -nu * Gc x) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg_nhds harg_ne
  have hcomp := hslope.comp harg
  refine hcomp.congr' ?_
  filter_upwards [hGc_pos] with x hx
  dsimp only [Function.comp_apply]
  rw [lastDepartureCcdf_def, lastDepartureCdf_def]
  have hden : nu * Gc x ≠ 0 := mul_ne_zero hnu.ne' hx.ne'
  field_simp [hden]
  ring

/-- Algebraic quantile inversion equivalence (Goldberg--Whitt Theorem 2.2, Eq. 14
`\label{goldberg3}`): for $\nu > 0$ and $e^{-\nu} < u$,
$e^{-\nu G^c(x)} = u \iff 1 - G^c(x) = 1 - \log(1 / u) / \nu$. -/
theorem lastDepartureCdf_eq_iff {nu u : ℝ} (hnu : 0 < nu) (hu_lo : Real.exp (-nu) < u)
    (Gc : ℝ → ℝ) (x : ℝ) :
    lastDepartureCdf nu Gc x = u ↔ 1 - Gc x = 1 - Real.log (1 / u) / nu := by
  have hu_pos : 0 < u := lt_trans (Real.exp_pos _) hu_lo
  rw [lastDepartureCdf_def]
  constructor
  · intro h
    have hlog : -nu * Gc x = Real.log u := by
      rw [← h, Real.log_exp]
    have hGc : Gc x = Real.log (1 / u) / nu := by
      rw [one_div, Real.log_inv]
      field_simp [hnu.ne']
      linarith
    linarith
  · intro h
    have hGc : Gc x = Real.log (1 / u) / nu := by linarith
    rw [hGc, one_div, Real.log_inv]
    have hexp_arg : -nu * (-Real.log u / nu) = Real.log u := by
      field_simp [hnu.ne']
    rw [hexp_arg, Real.exp_log hu_pos]

private lemma transformed_level_mem_Ioo {nu u : ℝ} (hnu : 0 < nu) (hu_lo : Real.exp (-nu) < u)
    (hu_hi : u < 1) :
    1 - Real.log (1 / u) / nu ∈ Ioo (0 : ℝ) 1 := by
  have hu_pos : 0 < u := lt_trans (Real.exp_pos _) hu_lo
  have hlog_pos : 0 < Real.log (1 / u) := Real.log_pos (one_lt_one_div hu_pos hu_hi)
  have hlog_lt : Real.log (1 / u) < nu := by
    have h1 : -nu < Real.log u := by
      rw [← Real.log_exp (-nu)]
      exact Real.log_lt_log (Real.exp_pos _) hu_lo
    rw [one_div, Real.log_inv]
    linarith
  refine ⟨?_, ?_⟩
  · rw [sub_pos, div_lt_one hnu]
    exact hlog_lt
  · rw [sub_lt_self_iff]
    exact div_pos hlog_pos hnu

/-- Evaluation of `lastDepartureCdf` at the quantile $q_{X_\gamma}(1 - \log(1 / u) / \nu)$ of a
probability measure $\mu$ whose continuous CDF equals $1 - G^c$ (Eq. 14 `\label{goldberg3}`). -/
theorem lastDepartureCdf_quantile_eq {nu u : ℝ} (hnu : 0 < nu) (hu_lo : Real.exp (-nu) < u)
    (hu_hi : u < 1) (μ : Measure ℝ) (hcont : Continuous (cdf μ))
    {Gc : ℝ → ℝ} (hGc : ∀ x, 1 - Gc x = cdf μ x) :
    lastDepartureCdf nu Gc (μ.quantile (1 - Real.log (1 / u) / nu)) = u := by
  have ht := transformed_level_mem_Ioo hnu hu_lo hu_hi
  rw [lastDepartureCdf_eq_iff hnu hu_lo, hGc]
  exact μ.cdf_quantile hcont ht.1 ht.2

/-- Quantile identity $q_T(u) = q_{X_\gamma}(1 - \log(1 / u) / \nu)$ for nonnegative random
variables $T, X_\gamma \ge 0$ satisfying $\mathbb{P}[T \le x] = e^{-\nu G^c(x)}$ and
$1 - G^c(x) = \mathbb{P}[X_\gamma \le x]$ for $x \ge 0$, and $e^{-\nu} < u < 1$
(Goldberg--Whitt Theorem 2.2, Eq. 14 `\label{goldberg3}`). -/
theorem quantile_lastDeparture_eq {nu u : ℝ} (hnu : 0 < nu) (hu_lo : Real.exp (-nu) < u)
    (hu_hi : u < 1) (μT μ : Measure ℝ) {Gc : ℝ → ℝ}
    (hμT_nonneg : ∀ x, 0 ≤ x → cdf μT x = lastDepartureCdf nu Gc x)
    (hμT_neg : ∀ x, x < 0 → cdf μT x = 0)
    (hμ_nonneg : ∀ x, 0 ≤ x → 1 - Gc x = cdf μ x)
    (hμ_neg : ∀ x, x < 0 → cdf μ x = 0) :
    μT.quantile u = μ.quantile (1 - Real.log (1 / u) / nu) := by
  have hu_pos : 0 < u := lt_trans (Real.exp_pos _) hu_lo
  have ht_pos : 0 < 1 - Real.log (1 / u) / nu := (transformed_level_mem_Ioo hnu hu_lo hu_hi).1
  refine Measure.quantile_eq_of_le_cdf_iff μT μ fun x => ?_
  by_cases hx : 0 ≤ x
  · rw [hμT_nonneg x hx, lastDepartureCdf_def, ← hμ_nonneg x hx]
    constructor
    · intro h
      have hlog : Real.log u ≤ -nu * Gc x := by
        rw [← Real.log_exp (-nu * Gc x)]
        exact Real.log_le_log hu_pos h
      rw [one_div, Real.log_inv]
      have hdiv : Gc x ≤ -Real.log u / nu := by
        rw [le_div_iff₀ hnu]
        linarith
      linarith
    · intro h
      have hdiv : Gc x ≤ -Real.log u / nu := by
        rw [one_div, Real.log_inv] at h
        linarith
      have hmul : Real.log u ≤ -nu * Gc x := by
        rw [le_div_iff₀ hnu] at hdiv
        linarith
      calc
        u = Real.exp (Real.log u) := (Real.exp_log hu_pos).symm
        _ ≤ Real.exp (-nu * Gc x) := Real.exp_le_exp.mpr hmul
  · push Not at hx
    rw [hμT_neg x hx, hμ_neg x hx]
    simp only [not_le.mpr hu_pos, not_le.mpr ht_pos]

private lemma withDensity_Ioi_Iic {h h' : ℝ → ℝ} (hderiv : ∀ x, HasDerivAt h (h' x) x)
    (hcont : Continuous h') (hnonneg : ∀ x, 0 ≤ h' x) (b : ℝ) :
    (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => ENNReal.ofReal (h' x)) (Iic b) =
      if 0 ≤ b then ENNReal.ofReal (h b - h 0) else 0 := by
  rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioi_inter_Iic]
  split_ifs with hb
  · have hint : IntegrableOn h' (Ioc 0 b) volume := hcont.integrableOn_Ioc
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 b)] h' := ae_of_all _ hnonneg
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hb]
    have hderiv_eq : h' = deriv h := funext fun x => (hderiv x).deriv.symm
    rw [hderiv_eq, intervalIntegral.integral_deriv_eq_sub
      (fun x _ => (hderiv x).differentiableAt) (hderiv_eq ▸ hcont.intervalIntegrable 0 b)]
  · rw [Ioc_eq_empty (not_lt.mpr (lt_of_not_ge hb).le),
      Measure.restrict_empty, lintegral_zero_measure]

private lemma withDensity_Ioi_univ {h h' : ℝ → ℝ} (hderiv : ∀ x, HasDerivAt h (h' x) x)
    (hcont : Continuous h') (hnonneg : ∀ x, 0 ≤ h' x) {l : ℝ}
    (htend : Tendsto h atTop (𝓝 l)) :
    (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => ENNReal.ofReal (h' x)) univ =
      ENNReal.ofReal (l - h 0) := by
  let ν := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => ENNReal.ofReal (h' x))
  have hUnion : (⋃ n : ℕ, Iic (n : ℝ)) = univ := iUnion_eq_univ_iff.mpr fun x => exists_nat_ge x
  have hmono : Monotone (fun n : ℕ => Iic (n : ℝ)) := fun _ _ hab =>
    Iic_subset_Iic.mpr (Nat.cast_le.mpr hab)
  have hseq : (fun n : ℕ => ν (Iic (n : ℝ))) = fun n : ℕ => ENNReal.ofReal (h (n : ℝ) - h 0) :=
    funext fun n => by
      rw [withDensity_Ioi_Iic hderiv hcont hnonneg (n : ℝ),
        ite_eq_left_iff.mpr fun h => absurd (Nat.cast_nonneg n) h]
  rw [← hUnion, hmono.measure_iUnion]
  have htend1 : Tendsto (fun n : ℕ => ν (Iic (n : ℝ))) atTop (𝓝 (⨆ n : ℕ, ν (Iic (n : ℝ)))) :=
    tendsto_atTop_iSup fun _ _ hab => measure_mono (hmono hab)
  rw [hseq] at htend1 ⊢
  exact tendsto_nhds_unique htend1
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((htend.comp tendsto_natCast_atTop_atTop).sub_const (h 0)))

/-- Explicit non-vacuity witness for `quantile_lastDeparture_eq` and
`lastDepartureCdf_quantile_eq`: unit-rate exponential service times (`Gc x = exp (-x)` for
`x ≥ 0`, `1` for `x < 0`) with intensity `nu = 1`, where `μ` is the standard exponential law on
`(0, ∞)` and `μT` is the mixture of an atom `exp (-1)` at `0` and density
`exp (-x) * exp (-exp (-x))` on `(0, ∞)`. -/
theorem quantile_lastDeparture_nonvacuity_witness :
    ∃ (μT μ : Measure ℝ) (Gc : ℝ → ℝ),
      IsProbabilityMeasure μT ∧
      IsProbabilityMeasure μ ∧
      (∀ x, 0 ≤ x → cdf μT x = lastDepartureCdf 1 Gc x) ∧
      (∀ x, x < 0 → cdf μT x = 0) ∧
      (∀ x, 0 ≤ x → 1 - Gc x = cdf μ x) ∧
      (∀ x, x < 0 → cdf μ x = 0) ∧
      (∀ x, 1 - Gc x = cdf μ x) ∧
      Continuous (cdf μ) := by
  let h₁ : ℝ → ℝ := fun x => -Real.exp (-x)
  let h₁' : ℝ → ℝ := fun x => Real.exp (-x)
  have h₁_deriv : ∀ x, HasDerivAt h₁ (h₁' x) x := fun x => by
    convert ((hasDerivAt_neg x).exp).neg using 1; simp [h₁']
  have h₁_tend : Tendsto h₁ atTop (𝓝 0) := by
    convert Real.tendsto_exp_neg_atTop_nhds_zero.neg using 1; simp
  let μ := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => ENNReal.ofReal (h₁' x))
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    rw [withDensity_Ioi_univ h₁_deriv (by fun_prop) (fun _ => (Real.exp_pos _).le) h₁_tend]
    simp [h₁]⟩
  have hμ_cdf : ∀ x : ℝ, cdf μ x = if 0 ≤ x then 1 - Real.exp (-x) else 0 := fun x => by
    rw [cdf_eq_real, measureReal_def,
      withDensity_Ioi_Iic h₁_deriv (by fun_prop) (fun _ => (Real.exp_pos _).le) x]
    split_ifs with hx
    · have hexp_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [show h₁ x - h₁ 0 = 1 - Real.exp (-x) by simp only [h₁, neg_zero, Real.exp_zero]; ring,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hexp_le)]
    · simp
  let Gc : ℝ → ℝ := fun x => if 0 ≤ x then Real.exp (-x) else 1
  have hGc_all : ∀ x, 1 - Gc x = cdf μ x := fun x => by
    rw [hμ_cdf x]; by_cases hx : 0 ≤ x <;> simp [Gc, hx]
  have hμ_cont : Continuous (cdf μ) := by
    rw [show cdf μ = fun x : ℝ => 1 - Real.exp (-max x 0) from funext fun x => by
      rw [hμ_cdf x]; by_cases hx : 0 ≤ x
      · simp [hx]
      · simp [hx, max_eq_right (lt_of_not_ge hx).le]]
    fun_prop
  let h₂ : ℝ → ℝ := fun x => Real.exp (-Real.exp (-x))
  let h₂' : ℝ → ℝ := fun x => Real.exp (-x) * Real.exp (-Real.exp (-x))
  have h₂_deriv : ∀ x, HasDerivAt h₂ (h₂' x) x := fun x => by
    convert ((hasDerivAt_neg x).exp).neg.exp using 1; simp [h₂']; ring
  have h₂_nn : ∀ x, 0 ≤ h₂' x := fun x => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have h₂_tend : Tendsto h₂ atTop (𝓝 1) := by
    convert Real.continuous_exp.continuousAt.tendsto.comp
      Real.tendsto_exp_neg_atTop_nhds_zero.neg using 1
    · rfl
    · rw [neg_zero, Real.exp_zero]
  let μT := ENNReal.ofReal (Real.exp (-1)) • Measure.dirac (0 : ℝ) +
    (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => ENNReal.ofReal (h₂' x))
  have hμT_prob : IsProbabilityMeasure μT := ⟨by
    simp only [μT, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      withDensity_Ioi_univ h₂_deriv (by fun_prop) h₂_nn h₂_tend]
    rw [show h₂ 0 = Real.exp (-1) by simp [h₂], ← ENNReal.ofReal_add (Real.exp_pos _).le
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))), add_sub_cancel, ENNReal.ofReal_one]⟩
  have hμT_nonneg : ∀ x, 0 ≤ x → cdf μT x = lastDepartureCdf 1 Gc x := fun x hx => by
    rw [cdf_eq_real, measureReal_def]
    simp only [μT, add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Iic,
      indicator_of_mem (mem_Iic.mpr hx), Pi.one_apply, smul_eq_mul, mul_one,
      withDensity_Ioi_Iic h₂_deriv (by fun_prop) h₂_nn x, ite_eq_left_iff.mpr fun h => absurd hx h]
    have hsub_nn : 0 ≤ h₂ x - Real.exp (-1) := sub_nonneg.mpr (Real.exp_le_exp.mpr (by
      have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith); linarith))
    rw [show h₂ 0 = Real.exp (-1) by simp [h₂], ← ENNReal.ofReal_add (Real.exp_pos _).le hsub_nn,
      add_sub_cancel, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    simp [lastDepartureCdf_def, Gc, hx]
  have hμT_neg : ∀ x, x < 0 → cdf μT x = 0 := fun x hx => by
    rw [cdf_eq_real, measureReal_def]
    simp [μT, show (0 : ℝ) ∉ Iic x by simp [hx],
      withDensity_Ioi_Iic h₂_deriv (by fun_prop) h₂_nn x, not_le.mpr hx]
  exact ⟨μT, μ, Gc, hμT_prob, hμ_prob, hμT_nonneg, hμT_neg,
    fun x _ => hGc_all x, fun x hx => by simp [hμ_cdf x, not_le.mpr hx], hGc_all, hμ_cont⟩

/-- $k$-th moment layer-cake identity (Goldberg--Whitt Theorem 2.2, line 303): for a nonnegative
measurable random variable $T$ with finite $k$-th moment ($k \ge 1$),
$(\int^-_\omega T(\omega)^k\,dP).\mathrm{toReal} = \int_0^\infty k x^{k - 1} \mathbb{P}[T > x]\,dx$.
-/
theorem lintegral_pow_toReal_eq_integral_Ioi_meas_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SigmaFinite P] {T : Ω → ℝ} (hT_nonneg : ∀ ω, 0 ≤ T ω)
    (hT_meas : Measurable T) {k : ℕ} (hk : 1 ≤ k)
    (hfin : (∫⁻ ω, ENNReal.ofReal ((T ω) ^ k) ∂P) ≠ ∞) :
    (∫⁻ ω, ENNReal.ofReal ((T ω) ^ k) ∂P).toReal =
      ∫ x in Ioi (0 : ℝ), (k : ℝ) * x ^ (k - 1) * P.real {ω | x < T ω} := by
  let E : Set (Ω × ℝ) := {p | p.2 < T p.1}
  have hE : MeasurableSet E := measurableSet_lt measurable_snd (hT_meas.comp measurable_fst)
  let f : Ω × ℝ → ℝ≥0∞ := E.indicator fun p => ENNReal.ofReal ((k : ℝ) * p.2 ^ (k - 1))
  have hf_meas : Measurable f :=
    (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (measurable_snd.pow_const (k - 1)))).indicator hE
  have hinner_ω : ∀ ω : Ω, (∫⁻ x in Ioi (0 : ℝ), f (ω, x)) = ENNReal.ofReal ((T ω) ^ k) := by
    intro ω
    have hind : (∫⁻ x in Ioi (0 : ℝ), f (ω, x)) =
        ∫⁻ x in Ioo (0 : ℝ) (T ω), ENNReal.ofReal ((k : ℝ) * x ^ (k - 1)) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ Ioo (0 : ℝ) (T ω)
      · rw [indicator_of_mem hx, indicator_of_mem hx.1]
        dsimp only [f]
        rw [indicator_of_mem (show (ω, x) ∈ E from hx.2)]
      · rw [indicator_of_notMem hx]
        by_cases hx1 : x ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem hx1]
          dsimp only [f]
          rw [indicator_of_notMem (fun hx2 : (ω, x) ∈ E => hx ⟨hx1, hx2⟩)]
        · rw [indicator_of_notMem hx1]
    rw [hind]
    have hnonneg_on : 0 ≤ᶠ[ae (volume.restrict (Ioo (0 : ℝ) (T ω)))]
        fun x : ℝ => (k : ℝ) * x ^ (k - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (le_of_lt hx.1) _)
    have hint_Ioo : IntegrableOn (fun x : ℝ => (k : ℝ) * x ^ (k - 1)) (Ioo (0 : ℝ) (T ω)) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (Continuous.intervalIntegrable (by fun_prop) 0 (T ω)).1
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioo hnonneg_on,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hT_nonneg ω)]
    have hderiv_eq : (fun x : ℝ => (k : ℝ) * x ^ (k - 1)) = deriv (fun x : ℝ => x ^ k) := by
      ext x
      exact (hasDerivAt_pow k x).deriv.symm
    have hftc : ∫ x in (0 : ℝ)..(T ω), (k : ℝ) * x ^ (k - 1) = (T ω) ^ k := by
      rw [hderiv_eq]
      have h1 := intervalIntegral.integral_deriv_eq_sub
        (fun x _ => (hasDerivAt_pow k x).differentiableAt)
        (Continuous.intervalIntegrable (by fun_prop) 0 (T ω))
      rw [zero_pow (by omega), sub_zero] at h1
      exact h1
    rw [hftc]
  have htonelli1 : ∫⁻ p, f p ∂(P.prod (volume.restrict (Ioi (0 : ℝ)))) =
      ∫⁻ ω, ENNReal.ofReal ((T ω) ^ k) ∂P := by
    rw [lintegral_prod f hf_meas.aemeasurable]
    exact lintegral_congr hinner_ω
  have hinner_x : ∀ x : ℝ, (∫⁻ ω, f (ω, x) ∂P) =
      ENNReal.ofReal ((k : ℝ) * x ^ (k - 1)) * P {ω | x < T ω} := by
    intro x
    have hfun : (fun ω => f (ω, x)) =
        {ω | x < T ω}.indicator (fun _ => ENNReal.ofReal ((k : ℝ) * x ^ (k - 1))) := by
      ext ω
      by_cases hx : x < T ω <;> simp [f, E, hx]
    rw [hfun, lintegral_indicator_const (measurableSet_lt measurable_const hT_meas)]
  have htonelli2 : ∫⁻ p, f p ∂(P.prod (volume.restrict (Ioi (0 : ℝ)))) =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((k : ℝ) * x ^ (k - 1)) * P {ω | x < T ω} := by
    rw [lintegral_prod_symm f hf_meas.aemeasurable]
    exact lintegral_congr hinner_x
  have hmeas_ne_top : ∀ {x : ℝ}, 0 < x → P {ω | x < T ω} ≠ ∞ := by
    intro x hx_pos htop
    have hmarkov : ENNReal.ofReal (x ^ k) * P {ω | x < T ω} ≤
        ∫⁻ ω, ENNReal.ofReal ((T ω) ^ k) ∂P := by
      calc
        ENNReal.ofReal (x ^ k) * P {ω | x < T ω}
          = ∫⁻ ω, {ω | x < T ω}.indicator (fun _ => ENNReal.ofReal (x ^ k)) ω ∂P := by
            rw [lintegral_indicator_const (measurableSet_lt measurable_const hT_meas)]
        _ ≤ ∫⁻ ω, ENNReal.ofReal ((T ω) ^ k) ∂P := by
            refine lintegral_mono fun ω => ?_
            by_cases hω : x < T ω
            · rw [indicator_of_mem (show ω ∈ {ω | x < T ω} from hω)]
              exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_of_lt hx_pos) (le_of_lt hω) k)
            · rw [indicator_of_notMem (show ω ∉ {ω | x < T ω} from hω)]
              simp
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos hx_pos k)).ne'] at hmarkov
    exact hfin (top_unique hmarkov)
  have hae_eq : (fun x : ℝ => ENNReal.ofReal ((k : ℝ) * x ^ (k - 1)) * P {ω | x < T ω}) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))]
      fun x : ℝ => ENNReal.ofReal ((k : ℝ) * x ^ (k - 1) * P.real {ω | x < T ω}) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := hx
    have hcoeff_nonneg : 0 ≤ (k : ℝ) * x ^ (k - 1) :=
      mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (le_of_lt hx_pos) _)
    rw [ENNReal.ofReal_mul hcoeff_nonneg, measureReal_def,
      ENNReal.ofReal_toReal (hmeas_ne_top hx_pos)]
  have hnonneg_rhs : 0 ≤ᶠ[ae (volume.restrict (Ioi (0 : ℝ)))]
      fun x : ℝ => (k : ℝ) * x ^ (k - 1) * P.real {ω | x < T ω} := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (le_of_lt hx) _))
      measureReal_nonneg
  have htail_meas : Measurable (fun x : ℝ => if 0 < x then P.real {ω | x < T ω} else 0) := by
    refine measurable_of_Ioi fun y => ?_
    let g : ℝ → ℝ := fun x => if 0 < x then P.real {ω | x < T ω} else 0
    have hant : AntitoneOn g (Ioi (0 : ℝ)) := by
      intro a ha b hb hab
      have ha0 : 0 < a := ha
      have hb0 : 0 < b := hb
      have hga : g a = P.real {ω | a < T ω} := ite_eq_left_iff.mpr fun h => absurd ha0 h
      have hgb : g b = P.real {ω | b < T ω} := ite_eq_left_iff.mpr fun h => absurd hb0 h
      rw [hga, hgb]
      exact measureReal_mono (fun ω (hω : b < T ω) => lt_of_le_of_lt hab hω) (hmeas_ne_top ha0)
    by_cases hy : y < 0
    · have huniv : g ⁻¹' Ioi y = univ := by
        ext x
        simp only [mem_preimage, mem_Ioi, mem_univ, iff_true, g]
        split_ifs with hx
        · exact lt_of_lt_of_le hy measureReal_nonneg
        · exact hy
      rw [huniv]
      exact MeasurableSet.univ
    · push Not at hy
      have hsub : g ⁻¹' Ioi y ⊆ Ioi (0 : ℝ) := by
        intro x hx
        simp only [mem_preimage, mem_Ioi, g] at hx
        by_contra hx0
        have hgx : (if 0 < x then P.real {ω | x < T ω} else 0) = 0 :=
          ite_eq_right_iff.mpr fun h => absurd h hx0
        rw [hgx] at hx
        linarith
      have hord : OrdConnected (g ⁻¹' Ioi y) := by
        refine ⟨fun a ha b hb x hx => ?_⟩
        have ha0 : 0 < a := hsub ha
        have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
        have hb0 : 0 < b := lt_of_lt_of_le hx0 hx.2
        simp only [mem_preimage, mem_Ioi] at hb ⊢
        exact lt_of_lt_of_le hb (hant hx0 hb0 hx.2)
      exact hord.measurableSet
  have haemeas_rhs : AEStronglyMeasurable
      (fun x : ℝ => (k : ℝ) * x ^ (k - 1) * P.real {ω | x < T ω})
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hm : Measurable
        (fun x : ℝ => (k : ℝ) * x ^ (k - 1) * (if 0 < x then P.real {ω | x < T ω} else 0)) :=
      (measurable_const.mul (measurable_id.pow_const (k - 1))).mul htail_meas
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have hite : (if 0 < x then P.real {ω | x < T ω} else 0) = P.real {ω | x < T ω} :=
      ite_eq_left_iff.mpr fun h => absurd hx0 h
    rw [hite]
  rw [← htonelli1, htonelli2, integral_eq_lintegral_of_nonneg_ae hnonneg_rhs haemeas_rhs,
    lintegral_congr_ae hae_eq]

/-- Bochner-integral form of the $k$-th moment layer-cake identity (Goldberg--Whitt Theorem 2.2,
line 303): if $T \ge 0$ is measurable and $T^k$ is integrable ($k \ge 1$), then
$\mathbb{E}[T^k] = \int_0^\infty k x^{k - 1} \mathbb{P}[T > x]\,dx$. -/
theorem integral_pow_eq_integral_Ioi_meas_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SigmaFinite P] {T : Ω → ℝ} (hT_nonneg : ∀ ω, 0 ≤ T ω)
    (hT_meas : Measurable T) {k : ℕ} (hk : 1 ≤ k)
    (hint : Integrable (fun ω => (T ω) ^ k) P) :
    ∫ ω, (T ω) ^ k ∂P =
      ∫ x in Ioi (0 : ℝ), (k : ℝ) * x ^ (k - 1) * P.real {ω | x < T ω} := by
  have hnonneg : 0 ≤ᶠ[ae P] fun ω => (T ω) ^ k :=
    ae_of_all _ fun ω => pow_nonneg (hT_nonneg ω) k
  have hfin : (∫⁻ ω, ENNReal.ofReal ((T ω) ^ k) ∂P) ≠ ∞ := by
    have h1 := hint.2
    rw [hasFiniteIntegral_iff_ofReal hnonneg] at h1
    exact h1.ne
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hint.aestronglyMeasurable,
    lintegral_pow_toReal_eq_integral_Ioi_meas_lt hT_nonneg hT_meas hk hfin]

/-- Remaining time until the last departure $T = (D - \gamma)^+$ after arrival termination at
time $\gamma$, constructed directly from the arrival-service point process $N$:
$T(\omega) = \inf \{x \ge 0 : N(\omega)(\mathrm{region}_3(\gamma, x)) = 0\}$
(Section 3.2.1). -/
noncomputable def lastDepartureTime {Ω : Type*} (N : Ω → Measure (ℝ × ℝ≥0)) (γ : ℝ)
    (ω : Ω) : ℝ :=
  sInf {x : ℝ | 0 ≤ x ∧ N ω (region3 γ x) = 0}

/-- Definition lemma for `lastDepartureTime`. -/
theorem lastDepartureTime_def {Ω : Type*} (N : Ω → Measure (ℝ × ℝ≥0)) (γ : ℝ) (ω : Ω) :
    lastDepartureTime N γ ω = sInf {x : ℝ | 0 ≤ x ∧ N ω (region3 γ x) = 0} := rfl

/-- Nonnegativity of `lastDepartureTime`. -/
theorem lastDepartureTime_nonneg {Ω : Type*} (N : Ω → Measure (ℝ × ℝ≥0)) (γ : ℝ) (ω : Ω) :
    0 ≤ lastDepartureTime N γ ω :=
  Real.sInf_nonneg fun _ hx => hx.1

/-- Characterization of `{lastDepartureTime N γ ω ≤ x}` for `x ≥ 0` whenever some integer
horizon `n` has zero remaining individuals in `region3 γ n`. -/
theorem lastDepartureTime_le_iff_of_exists {Ω : Type*} {N : Ω → Measure (ℝ × ℝ≥0)} {γ : ℝ}
    {ω : Ω} (h_ex : ∃ n : ℕ, N ω (region3 γ (n : ℝ)) = 0) {x : ℝ} (hx : 0 ≤ x) :
    lastDepartureTime N γ ω ≤ x ↔ N ω (region3 γ x) = 0 := by
  let S : Set ℝ := {y : ℝ | 0 ≤ y ∧ N ω (region3 γ y) = 0}
  have hS_bdd : BddBelow S := ⟨0, fun _ hy => hy.1⟩
  constructor
  · intro hle
    obtain ⟨n, hn⟩ := h_ex
    have hS_ne : S.Nonempty := ⟨(n : ℝ), Nat.cast_nonneg n, hn⟩
    have hstep : ∀ k : ℕ, N ω (region3 γ (x + 1 / (k + 1 : ℝ))) = 0 := by
      intro k
      have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      have hlt : sInf S < x + 1 / (k + 1 : ℝ) := lt_of_le_of_lt hle (lt_add_of_pos_right x hpos)
      obtain ⟨y, hyS, hy_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hlt
      have hsub : region3 γ (x + 1 / (k + 1 : ℝ)) ⊆ region3 γ y := fun p hp =>
        ⟨hp.1, by linarith [hp.2]⟩
      exact le_antisymm (le_trans (measure_mono hsub) hyS.2.le) bot_le
    have hunion : region3 γ x = ⋃ k : ℕ, region3 γ (x + 1 / (k + 1 : ℝ)) := by
      ext p
      simp only [mem_region3, mem_iUnion]
      constructor
      · rintro ⟨hp1, hp2⟩
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < p.1 + (p.2 : ℝ) - (γ + x) by linarith)
        exact ⟨k, hp1, by linarith⟩
      · rintro ⟨k, hp1, hp2⟩
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        exact ⟨hp1, by linarith⟩
    rw [hunion]
    exact measure_iUnion_null hstep
  · intro h0
    exact csInf_le hS_bdd ⟨hx, h0⟩

/-- Measurability of `lastDepartureTime N γ` when `N` is measurable. -/
theorem measurable_lastDepartureTime {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → Measure (ℝ × ℝ≥0)} (hN : Measurable N) (γ : ℝ) :
    Measurable (lastDepartureTime N γ) := by
  refine measurable_of_Iic fun x => ?_
  by_cases hx : 0 ≤ x
  · have heq : (lastDepartureTime N γ) ⁻¹' Iic x =
        (⋂ n : ℕ, {ω | N ω (region3 γ (n : ℝ)) ≠ 0}) ∪ {ω | N ω (region3 γ x) = 0} := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_union, mem_iInter, mem_ofPred_eq]
      constructor
      · intro hle
        by_cases hex : ∃ n : ℕ, N ω (region3 γ (n : ℝ)) = 0
        · exact Or.inr ((lastDepartureTime_le_iff_of_exists hex hx).mp hle)
        · push Not at hex
          exact Or.inl hex
      · rintro (hnone | hzero)
        · have hS_empty : {y : ℝ | 0 ≤ y ∧ N ω (region3 γ y) = 0} = ∅ := by
            ext y
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
            intro hy hy0
            obtain ⟨n, hn⟩ := exists_nat_ge y
            have hsub : region3 γ (n : ℝ) ⊆ region3 γ y := fun p hp =>
              ⟨hp.1, by linarith [hp.2]⟩
            exact hnone n (le_antisymm (le_trans (measure_mono hsub) hy0.le) bot_le)
          rw [lastDepartureTime_def, hS_empty, Real.sInf_empty]
          exact hx
        · exact csInf_le ⟨0, fun _ hy => hy.1⟩ ⟨hx, hzero⟩
    rw [heq]
    refine MeasurableSet.union (MeasurableSet.iInter fun n => ?_) ?_
    · exact ((measurableSet_singleton 0).preimage
        ((Measure.measurable_coe (measurableSet_region3 γ (n : ℝ))).comp hN)).compl
    · exact (measurableSet_singleton 0).preimage
        ((Measure.measurable_coe (measurableSet_region3 γ x)).comp hN)
  · have heq : (lastDepartureTime N γ) ⁻¹' Iic x = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (lt_of_not_ge hx) (lastDepartureTime_nonneg N γ ω)
    rw [heq]
    exact MeasurableSet.empty

/-- Almost surely under a Poisson random measure with finite intensity on `busyRegion γ`, there
exists `n : ℕ` such that no initial-cohort individuals remain in service at time `γ + n`. -/
theorem ae_exists_region3_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} {G : Measure ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (γ : ℝ) (hfin : arrivalServiceIntensity lam G (busyRegion γ) < ∞) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, N ω (region3 γ (n : ℝ)) = 0 := by
  have hfin_n : ∀ n : ℕ, arrivalServiceIntensity lam G (region3 γ (n : ℝ)) < ∞ := fun n =>
    lt_of_le_of_lt (measure_mono (fun p hp => by
      simp only [mem_region3, mem_busyRegion] at hp ⊢
      exact ⟨hp.1, lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg n)) hp.2⟩)) hfin
  have hae_nat : ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ k : ℕ, N ω (region3 γ (n : ℝ)) = (k : ℝ≥0∞) :=
    ae_all_iff.mpr fun n => hN.ae_exists_eq_natCast (measurableSet_region3 γ (n : ℝ)) (hfin_n n)
  filter_upwards [hN.ae_lt_top (measurableSet_busyRegion γ) hfin, hae_nat] with ω hω_fin hω_nat
  have hregion0 : region3 γ (0 : ℝ) = busyRegion γ := by
    ext p
    simp [mem_region3, mem_busyRegion]
  have hmono : Antitone (fun n : ℕ => region3 γ (n : ℝ)) := fun m n hmn p hp =>
    ⟨hp.1, lt_of_le_of_lt (add_le_add_right (Nat.cast_le.mpr hmn) γ) hp.2⟩
  have hinter : (⋂ n : ℕ, region3 γ (n : ℝ)) = ∅ := by
    ext p
    simp only [mem_iInter, mem_region3, mem_empty_iff_false, iff_false, not_forall, not_and,
      not_lt]
    obtain ⟨n, hn⟩ := exists_nat_gt (p.1 + (p.2 : ℝ) - γ)
    exact ⟨n, fun _ => by linarith⟩
  have htend : Tendsto (fun n : ℕ => N ω (region3 γ (n : ℝ))) atTop (𝓝 0) := by
    have ht := MeasureTheory.tendsto_measure_iInter_atTop
      (s := fun n : ℕ => region3 γ (n : ℝ))
      (fun n => (measurableSet_region3 γ (n : ℝ)).nullMeasurableSet)
      hmono ⟨0, by rw [Nat.cast_zero, hregion0]; exact hω_fin.ne⟩
    rwa [hinter, measure_empty] at ht
  have hev : ∀ᶠ n : ℕ in atTop, N ω (region3 γ (n : ℝ)) < 1 :=
    htend.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨k, hk⟩ := hω_nat n
  rw [hk] at hn
  have hk0 : k = 0 := Nat.cast_lt_one.mp hn
  exact ⟨n, by rw [hk, hk0, Nat.cast_zero]⟩

/-- For `x ≥ 0`, the CDF of `lastDepartureTime N γ` equals `lastDepartureCdf`
(Goldberg--Whitt Theorem 2.2, Eq. 12 `\label{goldberg1}`). -/
theorem cdf_lastDepartureTime_eq_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (γ : ℝ) (hfin : arrivalServiceIntensity lam G (busyRegion γ) < ∞)
    (hnu : 0 < remainingIntensity lam G γ) {x : ℝ} (hx : 0 ≤ x) :
    cdf (P.map (lastDepartureTime N γ)) x =
      lastDepartureCdf (remainingIntensity lam G γ) (remainingServiceCcdf lam G γ) x := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hmeas : Measurable (lastDepartureTime N γ) := measurable_lastDepartureTime hN.measurable γ
  have : IsProbabilityMeasure (P.map (lastDepartureTime N γ)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hae : ({ω | lastDepartureTime N γ ω ≤ x} : Set Ω) =ᵐ[P]
      {ω | N ω (region3 γ x) = 0} := by
    filter_upwards [ae_exists_region3_eq_zero hN γ hfin] with ω hω
    exact lastDepartureTime_le_iff_of_exists hω hx
  rw [cdf_eq_real, measureReal_def, Measure.map_apply hmeas measurableSet_Iic,
    show lastDepartureTime N γ ⁻¹' Iic x = {ω | lastDepartureTime N γ ω ≤ x} from rfl,
    measure_congr hae, ← measureReal_def,
    lastDeparture_noSurvivors_prob hlam hN γ x hx hfin hnu]

/-- For `x < 0`, the CDF of `lastDepartureTime N γ` is `0`. -/
theorem cdf_lastDepartureTime_eq_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} {G : Measure ℝ≥0}
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (γ : ℝ) {x : ℝ} (hx : x < 0) :
    cdf (P.map (lastDepartureTime N γ)) x = 0 := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hmeas : Measurable (lastDepartureTime N γ) := measurable_lastDepartureTime hN.measurable γ
  have : IsProbabilityMeasure (P.map (lastDepartureTime N γ)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hempty : lastDepartureTime N γ ⁻¹' Iic x = ∅ := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le hx (lastDepartureTime_nonneg N γ ω)
  rw [cdf_eq_real, measureReal_def, Measure.map_apply hmeas measurableSet_Iic, hempty,
    measure_empty, ENNReal.toReal_zero]

/-- Full CDF formula for `lastDepartureTime N γ` on `ℝ`
(Goldberg--Whitt Theorem 2.2, Eq. 12 `\label{goldberg1}`). -/
theorem cdf_lastDepartureTime_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (γ : ℝ) (hfin : arrivalServiceIntensity lam G (busyRegion γ) < ∞)
    (hnu : 0 < remainingIntensity lam G γ) (x : ℝ) :
    cdf (P.map (lastDepartureTime N γ)) x =
      if 0 ≤ x then
        lastDepartureCdf (remainingIntensity lam G γ) (remainingServiceCcdf lam G γ) x
      else 0 := by
  split_ifs with hx
  · exact cdf_lastDepartureTime_eq_nonneg hlam hN γ hfin hnu hx
  · exact cdf_lastDepartureTime_eq_neg hN γ (lt_of_not_ge hx)

/-- Direct survival-tail probability for `lastDepartureTime N γ` (Goldberg--Whitt Theorem 2.2,
Eq. 13 `\label{goldberg2}`): under the hypotheses of `lastDeparture_hasSurvivors_prob`, for
$x \ge 0$, $\mathbb{P}[T > x] = 1 - e^{-\nu_\gamma G_\gamma^c(x)}$. -/
theorem prob_lastDepartureTime_gt_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (γ x : ℝ) (hx : 0 ≤ x)
    (hfin : arrivalServiceIntensity lam G (busyRegion γ) < ∞)
    (hnu : 0 < remainingIntensity lam G γ) :
    P.real {ω | x < lastDepartureTime N γ ω} =
      lastDepartureCcdf (remainingIntensity lam G γ) (remainingServiceCcdf lam G γ) x := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hmeas : Measurable (lastDepartureTime N γ) := measurable_lastDepartureTime hN.measurable γ
  have hcompl : ({ω | x < lastDepartureTime N γ ω} : Set Ω) =
      ({ω | lastDepartureTime N γ ω ≤ x})ᶜ := by
    ext ω
    simp [not_le]
  have hmeas_le : MeasurableSet {ω | lastDepartureTime N γ ω ≤ x} :=
    measurableSet_Iic.preimage hmeas
  have hsum := probReal_add_probReal_compl (μ := P) hmeas_le
  rw [← hcompl] at hsum
  have hae : ({ω | lastDepartureTime N γ ω ≤ x} : Set Ω) =ᵐ[P]
      {ω | N ω (region3 γ x) = 0} := by
    filter_upwards [ae_exists_region3_eq_zero hN γ hfin] with ω hω
    exact lastDepartureTime_le_iff_of_exists hω hx
  have hle_eq : P.real {ω | lastDepartureTime N γ ω ≤ x} =
      lastDepartureCdf (remainingIntensity lam G γ) (remainingServiceCcdf lam G γ) x := by
    rw [measureReal_def, measure_congr hae, ← measureReal_def,
      lastDeparture_noSurvivors_prob hlam hN γ x hx hfin hnu]
  rw [hle_eq] at hsum
  rw [lastDepartureCcdf_def]
  linarith

/-- Direct asymptotic tail equivalence for `lastDepartureTime N γ` (Goldberg--Whitt Theorem 2.2,
Eq. 13 `\label{goldberg2}`):
$\mathbb{P}[T > x] / (\nu_\gamma G_\gamma^c(x)) \to 1$ as $x \to \infty$. -/
theorem tendsto_prob_lastDepartureTime_gt_div_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (γ : ℝ) (hfin : arrivalServiceIntensity lam G (busyRegion γ) < ∞)
    (hnu : 0 < remainingIntensity lam G γ)
    (hGc_tendsto : Tendsto (remainingServiceCcdf lam G γ) atTop (𝓝 0))
    (hGc_pos : ∀ᶠ x in atTop, 0 < remainingServiceCcdf lam G γ x) :
    Tendsto (fun x => P.real {ω | x < lastDepartureTime N γ ω} /
      (remainingIntensity lam G γ * remainingServiceCcdf lam G γ x)) atTop (𝓝 1) := by
  refine (tendsto_lastDepartureCcdf_div_atTop hnu hGc_tendsto hGc_pos).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [prob_lastDepartureTime_gt_eq hlam hN γ x hx hfin hnu]

/-- Quantile inversion identity (Goldberg--Whitt Theorem 2.2, Eq. 14 `\label{goldberg3}`)
applied directly to `lastDepartureTime N γ`:
$q_T(u) = q_{X_\gamma}(1 - \log(1 / u) / \nu_\gamma)$ for $e^{-\nu_\gamma} < u < 1$. -/
theorem quantile_lastDepartureTime_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (γ u : ℝ) (hfin : arrivalServiceIntensity lam G (busyRegion γ) < ∞)
    (hnu : 0 < remainingIntensity lam G γ)
    (hu_lo : Real.exp (-remainingIntensity lam G γ) < u) (hu_hi : u < 1)
    (μ : Measure ℝ)
    (hμ_nonneg : ∀ x, 0 ≤ x → 1 - remainingServiceCcdf lam G γ x = cdf μ x)
    (hμ_neg : ∀ x, x < 0 → cdf μ x = 0) :
    (P.map (lastDepartureTime N γ)).quantile u =
      μ.quantile (1 - Real.log (1 / u) / remainingIntensity lam G γ) :=
  quantile_lastDeparture_eq hnu hu_lo hu_hi (P.map (lastDepartureTime N γ)) μ
    (fun _ hx => cdf_lastDepartureTime_eq_nonneg hlam hN γ hfin hnu hx)
    (fun _ hx => cdf_lastDepartureTime_eq_neg hN γ hx)
    hμ_nonneg hμ_neg

/-- $k$-th moment identity (Goldberg--Whitt Theorem 2.2, line 303; `main.tex` line 303 prints
$E[T > x]$ as a typographical slip for $P[T > x]$): for $k \ge 1$ and integrable $T^k$,
$\mathbb{E}[T^k] = \int_0^\infty k x^{k - 1} (1 - e^{-\nu_\gamma G_\gamma^c(x)})\,dx$
for $T = \mathrm{lastDepartureTime}\,N\,\gamma$. -/
theorem integral_pow_lastDepartureTime_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (ℝ × ℝ≥0)} {lam : ℝ → ℝ≥0} (hlam : Measurable lam)
    {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    (hN : TauCeti.Probability.IsPoissonRandomMeasure P N (arrivalServiceIntensity lam G))
    (γ : ℝ) (hfin : arrivalServiceIntensity lam G (busyRegion γ) < ∞)
    (hnu : 0 < remainingIntensity lam G γ) {k : ℕ} (hk : 1 ≤ k)
    (hint : Integrable (fun ω => (lastDepartureTime N γ ω) ^ k) P) :
    ∫ ω, (lastDepartureTime N γ ω) ^ k ∂P =
      ∫ x in Ioi (0 : ℝ), (k : ℝ) * x ^ (k - 1) *
        lastDepartureCcdf (remainingIntensity lam G γ) (remainingServiceCcdf lam G γ) x := by
  have : IsProbabilityMeasure P := hN.isProbabilityMeasure
  have hmeas : Measurable (lastDepartureTime N γ) := measurable_lastDepartureTime hN.measurable γ
  rw [integral_pow_eq_integral_Ioi_meas_lt (lastDepartureTime_nonneg N γ) hmeas hk hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [prob_lastDepartureTime_gt_eq hlam hN γ x (le_of_lt hx) hfin hnu]

/-- Explicit non-vacuity witness for `lastDepartureTime` and `cdf_lastDepartureTime_eq`:
unit constant arrival rate $\lambda \equiv 1$ and deterministic unit service time
$G = \delta_1$ at $\gamma = 0$. -/
theorem lastDepartureTime_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Ω → Measure (ℝ × ℝ≥0)),
      TauCeti.Probability.IsPoissonRandomMeasure P N
        (arrivalServiceIntensity (fun _ => (1 : ℝ≥0)) (Measure.dirac (1 : ℝ≥0))) ∧
      arrivalServiceIntensity (fun _ => (1 : ℝ≥0)) (Measure.dirac (1 : ℝ≥0))
        (busyRegion 0) < ∞ ∧
      0 < remainingIntensity (fun _ => (1 : ℝ≥0)) (Measure.dirac (1 : ℝ≥0)) 0 ∧
      ∀ x, 0 ≤ x →
        cdf (P.map (lastDepartureTime N 0)) x =
          lastDepartureCdf
            (remainingIntensity (fun _ => (1 : ℝ≥0)) (Measure.dirac (1 : ℝ≥0)) 0)
            (remainingServiceCcdf (fun _ => (1 : ℝ≥0)) (Measure.dirac (1 : ℝ≥0)) 0) x := by
  obtain ⟨Ω, _, P, N, hN, _, hfin, hmean⟩ := queueModel_nonvacuity_witness
  have hnu : 0 < remainingIntensity (fun _ => (1 : ℝ≥0)) (Measure.dirac (1 : ℝ≥0)) 0 := by
    rw [remainingIntensity_eq_meanOccupancy, hmean]
    exact zero_lt_one
  exact ⟨Ω, inferInstance, P, N, hN, hfin, hnu,
    fun _ hx => cdf_lastDepartureTime_eq_nonneg measurable_const hN 0 hfin hnu hx⟩

/-! ### Section 4.3: Known elapsed service times -/

/-- Conditional remaining service-time CCDF $H_x^c(t) = G^c(t + x) / G^c(x)$ given elapsed service
time $x$ (Section 4.3, line 420). -/
noncomputable def elapsedResidualCcdf (G : Measure ℝ≥0) (x t : ℝ) : ℝ :=
  serviceCcdf G (t + x) / serviceCcdf G x

/-- Definition lemma for `elapsedResidualCcdf`. -/
theorem elapsedResidualCcdf_def (G : Measure ℝ≥0) (x t : ℝ) :
    elapsedResidualCcdf G x t = serviceCcdf G (t + x) / serviceCcdf G x := rfl

/-- Conditional remaining service-time CDF $H_x(t) = 1 - H_x^c(t)$ given elapsed service time $x$
(Section 4.3, line 423). -/
noncomputable def elapsedResidualCdf (G : Measure ℝ≥0) (x t : ℝ) : ℝ :=
  1 - elapsedResidualCcdf G x t

/-- Definition lemma for `elapsedResidualCdf`. -/
theorem elapsedResidualCdf_def (G : Measure ℝ≥0) (x t : ℝ) :
    elapsedResidualCdf G x t = 1 - elapsedResidualCcdf G x t := rfl

/-- Nonnegativity of `elapsedResidualCcdf G x t`. -/
theorem elapsedResidualCcdf_nonneg (G : Measure ℝ≥0) (x t : ℝ) :
    0 ≤ elapsedResidualCcdf G x t :=
  div_nonneg (serviceCcdf_nonneg G _) (serviceCcdf_nonneg G _)

/-- Upper bound `elapsedResidualCcdf G x t ≤ 1` for $t \ge 0$ and $G^c(x) > 0$
(Section 4.3, line 420). -/
theorem elapsedResidualCcdf_le_one (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    {x t : ℝ} (ht : 0 ≤ t) (hx : 0 < serviceCcdf G x) :
    elapsedResidualCcdf G x t ≤ 1 := by
  rw [elapsedResidualCcdf_def, div_le_one hx]
  exact antitone_serviceCcdf G (le_add_of_nonneg_left ht)

/-- Nonnegativity of `elapsedResidualCdf G x t` for $t \ge 0$ and $G^c(x) > 0$. -/
theorem elapsedResidualCdf_nonneg (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    {x t : ℝ} (ht : 0 ≤ t) (hx : 0 < serviceCcdf G x) :
    0 ≤ elapsedResidualCdf G x t := by
  rw [elapsedResidualCdf_def, sub_nonneg]
  exact elapsedResidualCcdf_le_one G ht hx

/-- Upper bound `elapsedResidualCdf G x t ≤ 1`. -/
theorem elapsedResidualCdf_le_one (G : Measure ℝ≥0) (x t : ℝ) :
    elapsedResidualCdf G x t ≤ 1 := by
  rw [elapsedResidualCdf_def]
  linarith [elapsedResidualCcdf_nonneg G x t]

/-- Expectation of a single $\{0, 1\}$-valued measurable indicator random variable. -/
theorem indicator_integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {I : Ω → ℝ} {p : ℝ} (hI_meas : Measurable I)
    (hI_val : ∀ ω, I ω = 0 ∨ I ω = 1) (hI_prob : P.real {ω | I ω = 1} = p) :
    ∫ ω, I ω ∂P = p := by
  have hset : {ω | I ω = 1} = I ⁻¹' {1} := rfl
  have heq : I = (I ⁻¹' {1}).indicator (fun _ => (1 : ℝ)) := by
    ext ω
    rcases hI_val ω with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [heq, integral_indicator_const (1 : ℝ) (hI_meas (measurableSet_singleton 1)),
    smul_eq_mul, mul_one, ← hset, hI_prob]

/-- Variance of a single $\{0, 1\}$-valued measurable indicator random variable:
$\mathrm{Var}(I) = p(1 - p)$. -/
theorem indicator_variance_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I : Ω → ℝ} {p : ℝ} (hI_meas : Measurable I)
    (hI_val : ∀ ω, I ω = 0 ∨ I ω = 1) (hI_prob : P.real {ω | I ω = 1} = p) :
    variance I P = p * (1 - p) := by
  have hmem : MemLp I 2 P :=
    (memLp_top_of_bound hI_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rcases hI_val ω with h0 | h1
      · simp [h0]
      · simp [h1])).mono_exponent (by norm_num)
  have hsq : I ^ 2 = I := by
    ext ω
    simp only [Pi.pow_apply]
    rcases hI_val ω with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [variance_eq_sub hmem, hsq, indicator_integral_eq hI_meas hI_val hI_prob]
  ring

/-- Conditional mean of a sum of $\{0, 1\}$-valued indicators (Section 4.3, line 423):
$\mathbb{E}[\sum_{i=1}^n I_i] = \sum_{i=1}^n p_i$. -/
theorem sum_indicator_integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {I : Fin n → Ω → ℝ} {p : Fin n → ℝ}
    (hI_meas : ∀ i, Measurable (I i)) (hI_val : ∀ i ω, I i ω = 0 ∨ I i ω = 1)
    (hI_prob : ∀ i, P.real {ω | I i ω = 1} = p i) :
    ∫ ω, (∑ i, I i ω) ∂P = ∑ i, p i := by
  have hint : ∀ i : Fin n, Integrable (I i) P := fun i =>
    (memLp_top_of_bound (hI_meas i).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rcases hI_val i ω with h0 | h1
      · simp [h0]
      · simp [h1])).integrable (by norm_num)
  have hsum : ∀ s : Finset (Fin n),
      Integrable (fun ω => ∑ i ∈ s, I i ω) P ∧
        ∫ ω, (∑ i ∈ s, I i ω) ∂P = ∑ i ∈ s, ∫ ω, I i ω ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨integrable_zero _ _ _, by simp⟩
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hint a).add ih.1, by rw [integral_add (hint a) ih.1, ih.2]⟩
  rw [(hsum Finset.univ).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact indicator_integral_eq (hI_meas i) (hI_val i) (hI_prob i)

/-- Conditional variance of a sum of independent $\{0, 1\}$-valued indicators (Section 4.3,
line 423): $\mathrm{Var}(\sum_{i=1}^n I_i) = \sum_{i=1}^n p_i (1 - p_i)$. -/
theorem sum_indicator_variance_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {I : Fin n → Ω → ℝ} {p : Fin n → ℝ} (hI_meas : ∀ i, Measurable (I i))
    (hI_indep : iIndepFun I P) (hI_val : ∀ i ω, I i ω = 0 ∨ I i ω = 1)
    (hI_prob : ∀ i, P.real {ω | I i ω = 1} = p i) :
    variance (fun ω => ∑ i, I i ω) P = ∑ i, p i * (1 - p i) := by
  have : IsProbabilityMeasure P := hI_indep.isProbabilityMeasure
  have hmem : ∀ i, MemLp (I i) 2 P := fun i =>
    (memLp_top_of_bound (hI_meas i).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rcases hI_val i ω with h0 | h1
      · simp [h0]
      · simp [h1])).mono_exponent (by norm_num)
  rw [variance_fun_sum hmem]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [covariance_self (hI_meas i).aemeasurable,
      indicator_variance_eq (hI_meas i) (hI_val i) (hI_prob i)]
  · intro j _ hji
    exact (hI_indep.indepFun hji.symm).covariance_eq_zero (hmem i) (hmem j)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Conditional mean occupancy with known elapsed service times $\{y_i\}_{i=1}^n$
(Section 4.3, line 423): $\mathbb{E}[\hat{Q}(t)] = \sum_{i=1}^n H_{y_i}^c(t)$. -/
theorem elapsedResidual_sum_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (G : Measure ℝ≥0) {n : ℕ} (y : Fin n → ℝ) (t : ℝ)
    {I : Fin n → Ω → ℝ} (hI_meas : ∀ i, Measurable (I i))
    (hI_val : ∀ i ω, I i ω = 0 ∨ I i ω = 1)
    (hI_prob : ∀ i, P.real {ω | I i ω = 1} = elapsedResidualCcdf G (y i) t) :
    ∫ ω, (∑ i, I i ω) ∂P = ∑ i, elapsedResidualCcdf G (y i) t :=
  sum_indicator_integral_eq hI_meas hI_val hI_prob

/-- Conditional occupancy variance with known elapsed service times $\{y_i\}_{i=1}^n$
(Section 4.3, line 423): $\mathrm{Var}(\hat{Q}(t)) = \sum_{i=1}^n H_{y_i}^c(t) H_{y_i}(t)$. -/
theorem elapsedResidual_sum_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (G : Measure ℝ≥0) {n : ℕ} (y : Fin n → ℝ) (t : ℝ) {I : Fin n → Ω → ℝ}
    (hI_meas : ∀ i, Measurable (I i)) (hI_indep : iIndepFun I P)
    (hI_val : ∀ i ω, I i ω = 0 ∨ I i ω = 1)
    (hI_prob : ∀ i, P.real {ω | I i ω = 1} = elapsedResidualCcdf G (y i) t) :
    variance (fun ω => ∑ i, I i ω) P =
      ∑ i, elapsedResidualCcdf G (y i) t * elapsedResidualCdf G (y i) t := by
  rw [sum_indicator_variance_eq hI_meas hI_indep hI_val hI_prob]
  rfl

/-- `HasLaw`-based conditional mean occupancy with known elapsed service times
$\{y_i\}_{i=1}^n$ (Section 4.3, line 423): if $X_i \sim \mathrm{Bernoulli}(H_{y_i}^c(t))$, then
$\mathbb{E}[\sum_{i=1}^n X_i] = \sum_{i=1}^n H_{y_i}^c(t)$. -/
theorem elapsedResidual_sum_mean_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (G : Measure ℝ≥0) {n : ℕ} (y : Fin n → ℝ) (t : ℝ)
    {X : Fin n → Ω → ℝ} {p : Fin n → unitInterval}
    (hp : ∀ i, (p i : ℝ) = elapsedResidualCcdf G (y i) t)
    (hX_law : ∀ i, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 (p i)) P) :
    ∫ ω, (∑ i, X i ω) ∂P = ∑ i, elapsedResidualCcdf G (y i) t := by
  have hint : ∀ i, Integrable (X i) P := fun i =>
    (hX_law i).integrable (integrable_bernoulliMeasure 1 0 (p i) id)
  have hsum : ∀ s : Finset (Fin n),
      Integrable (fun ω => ∑ i ∈ s, X i ω) P ∧
        ∫ ω, (∑ i ∈ s, X i ω) ∂P = ∑ i ∈ s, ∫ ω, X i ω ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨integrable_zero _ _ _, by simp⟩
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hint a).add ih.1, by rw [integral_add (hint a) ih.1, ih.2]⟩
  rw [(hsum Finset.univ).2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun ω => X i ω) = id ∘ X i from rfl,
    (hX_law i).integral_comp aestronglyMeasurable_id,
    integral_bernoulliMeasure 1 0 (p i) id]
  simp [hp i]

/-- `HasLaw`-based conditional occupancy variance with known elapsed service times
$\{y_i\}_{i=1}^n$ (Section 4.3, line 423): if $X_i \sim \mathrm{Bernoulli}(H_{y_i}^c(t))$ are
independent, then $\mathrm{Var}(\sum_{i=1}^n X_i) = \sum_{i=1}^n H_{y_i}^c(t) H_{y_i}(t)$. -/
theorem elapsedResidual_sum_variance_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (G : Measure ℝ≥0) {n : ℕ} (y : Fin n → ℝ) (t : ℝ) {X : Fin n → Ω → ℝ}
    {p : Fin n → unitInterval} (hp : ∀ i, (p i : ℝ) = elapsedResidualCcdf G (y i) t)
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 (p i)) P) :
    variance (fun ω => ∑ i, X i ω) P =
      ∑ i, elapsedResidualCcdf G (y i) t * elapsedResidualCdf G (y i) t := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  have hmem_id : ∀ i, MemLp (id : ℝ → ℝ) 2 (bernoulliMeasure (1 : ℝ) 0 (p i)) := fun i =>
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (integrable_bernoulliMeasure 1 0 (p i) (fun z : ℝ => z ^ 2))
  have hmem : ∀ i, MemLp (X i) 2 P := fun i => (hX_law i).memLp (hmem_id i)
  rw [variance_fun_sum hmem]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [covariance_self (hX_law i).aemeasurable, (hX_law i).variance_eq,
      variance_eq_sub (hmem_id i),
      show (id ^ 2 : ℝ → ℝ) = fun z : ℝ => z ^ 2 from rfl,
      integral_bernoulliMeasure 1 0 (p i) (fun z : ℝ => z ^ 2),
      integral_bernoulliMeasure 1 0 (p i) id]
    simp only [smul_eq_mul, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, id_eq]
    rw [hp i, elapsedResidualCdf_def]
    ring
  · intro j _ hji
    exact (hX_indep.indepFun hji.symm).covariance_eq_zero (hmem i) (hmem j)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private noncomputable def bernBoolMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private lemma isProbabilityMeasure_bernBoolMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernBoolMeasure p) := ⟨by
  simp only [bernBoolMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]⟩

private lemma bernBoolMeasure_real_true {p : ℝ} (hp0 : 0 ≤ p) :
    (bernBoolMeasure p).real {true} = p := by
  rw [measureReal_def]
  simp only [bernBoolMeasure, add_apply, smul_apply,
    Measure.dirac_apply' _ (measurableSet_singleton true), indicator_of_mem (mem_singleton true),
    indicator_of_notMem (by simp : (false : Bool) ∉ ({true} : Set Bool)),
    Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero, ENNReal.toReal_ofReal hp0]

private lemma twoDirac_serviceCcdf {r : ℝ} (hr : 0 ≤ r) :
    serviceCcdf
      (ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ≥0) +
        ENNReal.ofReal (1 / 2) • Measure.dirac (2 : ℝ≥0)) r =
      (if r < 1 then 1 / 2 else 0) + (if r < 2 then 1 / 2 else 0) := by
  rw [serviceCcdf_of_nonneg _ hr, measureReal_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Ioi,
    indicator_apply, Pi.one_apply, smul_eq_mul, mem_Ioi,
    ← NNReal.coe_lt_coe, Real.coe_toNNReal r hr, NNReal.coe_one, NNReal.coe_ofNat]
  split_ifs <;> simp [ENNReal.toReal_add]

/-- Explicit non-vacuity witness for `elapsedResidual_sum_mean` and
`elapsedResidual_sum_variance`: on `Ω = Fin 2 → Bool` equipped with the product `Measure.pi`
of two Bernoulli measures and `G = (1 / 2) δ₁ + (1 / 2) δ₂`, the coordinate indicators at
elapsed times `y = ![0, 1]` and horizon `t = 5 / 4` are independent `{0, 1}`-valued random
variables matching `elapsedResidualCcdf G (y i) t` with strictly positive variance. -/
theorem elapsedResidual_sum_nonvacuity_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (G : Measure ℝ≥0) (y : Fin 2 → ℝ) (t : ℝ) (I : Fin 2 → Ω → ℝ),
      IsProbabilityMeasure P ∧
      IsProbabilityMeasure G ∧
      0 ≤ t ∧
      (∀ i, 0 < serviceCcdf G (y i)) ∧
      (∀ i, Measurable (I i)) ∧
      iIndepFun I P ∧
      (∀ i ω, I i ω = 0 ∨ I i ω = 1) ∧
      (∀ i, P.real {ω | I i ω = 1} = elapsedResidualCcdf G (y i) t) ∧
      0 < variance (fun ω => ∑ i, I i ω) P := by
  let G := ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ≥0) +
    ENNReal.ofReal (1 / 2) • Measure.dirac (2 : ℝ≥0)
  have hG_prob : IsProbabilityMeasure G := ⟨by
    simp only [G, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  let y : Fin 2 → ℝ := ![0, 1]
  have hy_pos : ∀ i : Fin 2, 0 < serviceCcdf G (y i) := fun i => by
    fin_cases i
    · change 0 < serviceCcdf (_ + _) 0; rw [twoDirac_serviceCcdf le_rfl]; norm_num
    · change 0 < serviceCcdf (_ + _) 1; rw [twoDirac_serviceCcdf zero_le_one]; norm_num
  let μ := fun i : Fin 2 => bernBoolMeasure (elapsedResidualCcdf G (y i) (5 / 4))
  have hμ_prob : ∀ i, IsProbabilityMeasure (μ i) := fun i => isProbabilityMeasure_bernBoolMeasure
    (elapsedResidualCcdf_nonneg G (y i) (5 / 4))
      (elapsedResidualCcdf_le_one G (by norm_num) (hy_pos i))
  let P := Measure.pi μ
  let ind : Bool → ℝ := fun b => if b then 1 else 0
  let I : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω => ind (ω i)
  have hI_meas : ∀ i, Measurable (I i) := fun i =>
    (measurable_of_countable ind).comp (measurable_pi_apply i)
  have hI_indep : iIndepFun I P :=
    ProbabilityTheory.iIndepFun_pi fun i => (measurable_of_countable ind).aemeasurable
  have hI_val : ∀ i ω, I i ω = 0 ∨ I i ω = 1 := fun i ω => by cases ω i <;> simp [I, ind]
  have hI_prob : ∀ i, P.real {ω | I i ω = 1} = elapsedResidualCcdf G (y i) (5 / 4) := fun i => by
    have hset : ({ω : Fin 2 → Bool | I i ω = 1} : Set (Fin 2 → Bool)) =
        Set.univ.pi (fun j => if j = i then {true} else univ) := by
      ext ω; simp only [mem_ofPred_eq, Set.mem_pi, mem_univ, forall_true_left, I, ind]
      refine ⟨fun h j => ?_, fun h => by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; cases hω : ω j <;> simp_all
      · simp [hj]
    rw [measureReal_def, hset, Measure.pi_pi, Finset.prod_eq_single i
      (fun j _ hj => by rw [ite_eq_right_iff.mpr fun h => absurd h hj, measure_univ])
      (fun hi => absurd (Finset.mem_univ i) hi),
      ite_eq_left_iff.mpr fun h => absurd rfl h, ← measureReal_def,
      bernBoolMeasure_real_true (elapsedResidualCcdf_nonneg G (y i) (5 / 4))]
  have hvar : 0 < variance (fun ω => ∑ i, I i ω) P := by
    rw [elapsedResidual_sum_variance G y (5 / 4) hI_meas hI_indep hI_val hI_prob, Fin.sum_univ_two]
    have hp_zero : elapsedResidualCcdf G (y 0) (5 / 4) = 1 / 2 := by
      change serviceCcdf (_ + _) (5 / 4 + 0) / serviceCcdf (_ + _) 0 = 1 / 2
      rw [add_zero, twoDirac_serviceCcdf (by norm_num), twoDirac_serviceCcdf le_rfl]; norm_num
    rw [hp_zero, elapsedResidualCdf_def, hp_zero]
    linarith [mul_nonneg (elapsedResidualCcdf_nonneg G (y 1) (5 / 4))
      (elapsedResidualCdf_nonneg G (by norm_num : 0 ≤ (5 / 4 : ℝ)) (hy_pos 1))]
  exact ⟨Fin 2 → Bool, inferInstance, P, G, y, 5 / 4, I, inferInstance, hG_prob, by norm_num,
    hy_pos, hI_meas, hI_indep, hI_val, hI_prob, hvar⟩

end Papers.arxiv_2302_11395

end
