module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori,
"Self-exciting negative binomial distribution process and critical properties of intensity
distribution", arXiv:2301.06726v2 (20230501.v2.2.tex), https://arxiv.org/abs/2301.06726.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2301_06726.DiscreteModel
public import TauCeti.Probability.Distributions.LogarithmicSeries.CompoundPoisson

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Self-Exciting Negative Binomial Process and Marked Hawkes Limit: Continuous-Time Model

This module re-exports the discrete-time SE-NBD model (`Papers.«arxiv-2301.06726».DiscreteModel`)
and formalizes the continuous-time multi-exponential memory kernel (linking it to `Mathlib`'s
canonical `ProbabilityTheory.exponentialPDFReal`), the continuous-time excess intensity and
state-dependent intensity, the NBD Lévy noise increments, their compound Poisson representation
with logarithmic-series mark distribution, infinitesimal transition rates, and the `ω → 0⁺`
marked-to-unmarked Hawkes limit.

## Main declarations

- **Continuous-time memory kernel and exponential PDF identification**:
  `HawkesNBD.contExpKernel`, `HawkesNBD.contExpKernel_eq_exponentialPDFReal`,
  `HawkesNBD.tendsto_exp_neg_div_sub_one_div_dt`,
  `HawkesNBD.tendsto_discreteExpKernel_zero_div_dt`,
  `HawkesNBD.tendsto_discreteExpKernel_div_dt`,
  `HawkesNBD.integral_Ioi_contExpKernel_eq_one`,
  `HawkesNBD.contMemoryKernel`, `HawkesNBD.sum_mul_contMemoryKernel_eq`,
  `HawkesNBD.integral_Ioi_contMemoryKernel_eq_one`.
- **Continuous-time intensity and NBD Lévy noise**:
  `HawkesNBD.contExcessComponent`, `HawkesNBD.contIntensity`,
  `HawkesNBD.contIntensity_eq_add_sum_sum`, `HawkesNBD.contIntensity_eq_add_sum_memoryKernel`,
  `HawkesNBD.nbdMarkPMF`, `HawkesNBD.isProbabilityMeasure_nbdMarkPMF`,
  `HawkesNBD.nbdMarkPMF_real_singleton`, `HawkesNBD.nbdArrivalRate`,
  `HawkesNBD.negativeBinomialMeasure_eq_compoundPoisson_nbdMarkPMF`,
  `HawkesNBD.negativeBinomialMeasure_dt_conv`,
  `HawkesNBD.convolutionPower_negativeBinomialMeasure_unit`,
  `HawkesNBD.integral_id_map_cast_nbdIncrement`, `HawkesNBD.integral_natCast_nbdIncrement`,
  `HawkesNBD.variance_id_map_cast_nbdIncrement`, `HawkesNBD.variance_natCast_nbdIncrement`,
  `HawkesNBD.hasDerivWithinAt_nbdIncrement_zero`,
  `HawkesNBD.hasDerivWithinAt_nbdIncrement_succ`,
  `HawkesNBD.tendsto_nbdIncrement_deriv_zero`, `HawkesNBD.tendsto_nbdIncrement_deriv_one`,
  `HawkesNBD.tendsto_nbdIncrement_deriv_ge_two`,
  `HawkesNBD.nbdMarkPMF_real_singleton_tendsto_dirac_one`,
  `HawkesNBD.tendsto_tvDist_nbdMarkPMF_dirac_one`,
  `HawkesNBD.tendsto_nbdArrivalRate_nhdsGT_zero`.

## Source correspondence

- `20230501.v2.2.tex` (`\label{sec:model}`):
  - `\eqref{memory}` (lines 342--353): `contExpKernel`, `contExpKernel_eq_exponentialPDFReal`,
    `tendsto_exp_neg_div_sub_one_div_dt`, `tendsto_discreteExpKernel_zero_div_dt`,
    `tendsto_discreteExpKernel_div_dt`, `integral_Ioi_contExpKernel_eq_one`,
    `contMemoryKernel`, `sum_mul_contMemoryKernel_eq`, `integral_Ioi_contMemoryKernel_eq_one`.
  - NBD Lévy noise moments, infinitesimal rates, `\eqref{PMF}`, and `\eqref{eq:intensity}`:
    `contExcessComponent`, `contIntensity`, `contIntensity_eq_add_sum_sum`,
    `contIntensity_eq_add_sum_memoryKernel`, `nbdMarkPMF`, `nbdMarkPMF_real_singleton`,
    `nbdArrivalRate`, `negativeBinomialMeasure_eq_compoundPoisson_nbdMarkPMF`,
    `negativeBinomialMeasure_dt_conv`, `convolutionPower_negativeBinomialMeasure_unit`,
    `integral_id_map_cast_nbdIncrement`, `integral_natCast_nbdIncrement`,
    `variance_id_map_cast_nbdIncrement`, `variance_natCast_nbdIncrement`,
    `hasDerivWithinAt_nbdIncrement_zero`, `hasDerivWithinAt_nbdIncrement_succ`,
    `tendsto_nbdIncrement_deriv_zero`, `tendsto_nbdIncrement_deriv_one`,
    `tendsto_nbdIncrement_deriv_ge_two`, `nbdMarkPMF_real_singleton_tendsto_dirac_one`,
    `tendsto_tvDist_nbdMarkPMF_dirac_one`, `tendsto_nbdArrivalRate_nhdsGT_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_06726
namespace HawkesNBD

noncomputable section

open Filter MeasureTheory Preorder ProbabilityTheory Real Set
open scoped BigOperators ENNReal MeasureTheory NNReal Topology

/-! ### Continuous-time memory kernel, NBD Lévy noise, and mark PMF -/

/-- Continuous-time normalized exponential kernel `h_k(t) = (1 / τ) * exp (-t / τ)`. -/
def contExpKernel (τ t : ℝ) : ℝ := (1 / τ) * Real.exp (-t / τ)

/-- Definitional unfolding of `HawkesNBD.contExpKernel`. -/
theorem contExpKernel_def (τ t : ℝ) :
    contExpKernel τ t = (1 / τ) * Real.exp (-t / τ) := rfl

/-- Positivity of `contExpKernel τ t` for `τ > 0`. -/
theorem contExpKernel_pos {τ : ℝ} (hτ : 0 < τ) (t : ℝ) : 0 < contExpKernel τ t :=
  mul_pos (one_div_pos.mpr hτ) (Real.exp_pos _)

/-- Nonnegativity of `contExpKernel τ t` for `τ ≥ 0`. -/
theorem contExpKernel_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) : 0 ≤ contExpKernel τ t := by
  rw [contExpKernel_def]
  exact mul_nonneg (one_div_nonneg.mpr hτ) (Real.exp_pos _).le

/-- Identification of the continuous exponential memory kernel `contExpKernel τ t` on `t ≥ 0`
with `Mathlib`'s canonical exponential probability density `exponentialPDFReal (1 / τ) t`. -/
theorem contExpKernel_eq_exponentialPDFReal {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    contExpKernel τ t = ProbabilityTheory.exponentialPDFReal (1 / τ) t := by
  have h1 : ProbabilityTheory.exponentialPDF (1 / τ) t = ENNReal.ofReal (contExpKernel τ t) := by
    rw [ProbabilityTheory.exponentialPDF_of_nonneg ht, contExpKernel_def,
      show -(1 / τ * t) = -t / τ by ring]
  have h2 : ProbabilityTheory.exponentialPDF (1 / τ) t =
      ENNReal.ofReal (ProbabilityTheory.exponentialPDFReal (1 / τ) t) := rfl
  exact (ENNReal.ofReal_eq_ofReal_iff (contExpKernel_nonneg hτ.le t)
    (ProbabilityTheory.exponentialPDFReal_nonneg (one_div_pos.mpr hτ) t)).mp
    (h1.symm.trans h2)

/-- Integrability of `contExpKernel τ` on `(0, ∞)` for `τ > 0`. -/
theorem integrableOn_contExpKernel_Ioi {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (contExpKernel τ) (Set.Ioi 0) := by
  have ha : -1 / τ < 0 := div_neg_of_neg_of_pos neg_one_lt_zero hτ
  have h0 : IntegrableOn (fun t : ℝ ↦ (1 / τ) * Real.exp ((-1 / τ) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi ha 0).const_mul (1 / τ)
  refine h0.congr (ae_of_all _ fun t ↦ ?_)
  rw [contExpKernel_def, show -t / τ = -1 / τ * t by ring]

/-- Normalization `∫ t in Ioi 0, contExpKernel τ t = 1` for `τ > 0`. -/
theorem integral_Ioi_contExpKernel_eq_one {τ : ℝ} (hτ : 0 < τ) :
    ∫ t in Set.Ioi 0, contExpKernel τ t = 1 := by
  have ha : -1 / τ < 0 := div_neg_of_neg_of_pos neg_one_lt_zero hτ
  have hfun : (fun t : ℝ ↦ contExpKernel τ t) = fun t : ℝ ↦ (1 / τ) * Real.exp ((-1 / τ) * t) := by
    funext t
    rw [contExpKernel_def, show -t / τ = -1 / τ * t by ring]
  rw [hfun, integral_const_mul, integral_exp_mul_Ioi ha 0, mul_zero, Real.exp_zero]
  field_simp [hτ.ne']

/-- Infinitesimal decay-factor expansion limit `(exp (-dt / τ) - 1) / dt → -1 / τ` as `dt → 0`
(`dt ≠ 0`) for `τ ≠ 0`. -/
theorem tendsto_exp_neg_div_sub_one_div_dt {τ : ℝ} (hτ : τ ≠ 0) :
    Tendsto (fun dt : ℝ ↦ (Real.exp (-dt / τ) - 1) / dt) (𝓝[≠] 0) (𝓝 (-1 / τ)) := by
  have hlin : HasDerivAt (fun dt : ℝ ↦ -dt / τ) (-1 / τ) 0 := by
    have hid : HasDerivAt (fun dt : ℝ ↦ dt * (-1 / τ)) (1 * (-1 / τ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const (-1 / τ)
    refine (hid.congr_of_eventuallyEq (Eventually.of_forall fun dt ↦ ?_)).congr_deriv
      (one_mul _)
    field_simp [hτ]
  have hexp : HasDerivAt (fun dt : ℝ ↦ Real.exp (-dt / τ)) (-1 / τ) 0 := by
    simpa using hlin.exp
  have hslope := hasDerivAt_iff_tendsto_slope.mp hexp
  refine hslope.congr fun dt ↦ ?_
  simp [slope_def_field]

/-- Discrete-to-continuous normalization limit:
`discreteExpKernel (τ / dt) 0 / dt = (1 - exp (-dt / τ)) / dt → 1 / τ = contExpKernel τ 0`
as `dt → 0⁺`. -/
theorem tendsto_discreteExpKernel_zero_div_dt (τ : ℝ) :
    Tendsto (fun dt : ℝ ↦ discreteExpKernel (τ / dt) 0 / dt) (𝓝[>] 0)
      (𝓝 (contExpKernel τ 0)) := by
  have hd : HasDerivAt (fun dt : ℝ ↦ -Real.exp (-dt / τ)) (1 / τ) 0 := by
    have hlin : HasDerivAt (fun dt : ℝ ↦ -dt / τ) (-1 / τ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.div_const τ)
    exact ((hlin.exp.neg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by simp; ring)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))
  rw [contExpKernel_def, neg_zero, zero_div, Real.exp_zero, mul_one]
  refine hslope.congr fun dt ↦ ?_
  simp [slope_def_field, discreteExpKernel_zero, neg_div, div_div_eq_mul_div, mul_comm]
  ring

/-- Discrete-to-continuous exponential memory kernel limit: for `τ > 0` and `t ≥ 0`,
`discreteExpKernel (τ / dt) ⌊t / dt⌋₊ / dt → contExpKernel τ t` as `dt → 0⁺`. -/
theorem tendsto_discreteExpKernel_div_dt {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    Tendsto (fun dt : ℝ ↦ discreteExpKernel (τ / dt) ⌊t / dt⌋₊ / dt) (𝓝[>] 0)
      (𝓝 (contExpKernel τ t)) := by
  have h1 : Tendsto (fun dt : ℝ ↦ discreteExpKernel (τ / dt) 0 / dt) (𝓝[>] 0) (𝓝 (1 / τ)) := by
    have h0 := tendsto_discreteExpKernel_zero_div_dt τ
    rwa [contExpKernel_def, neg_zero, zero_div, Real.exp_zero, mul_one] at h0
  have hfloor : Tendsto (fun dt : ℝ ↦ (⌊t / dt⌋₊ : ℝ) * dt) (𝓝[>] 0) (𝓝 t) := by
    have hid : Tendsto (fun dt : ℝ ↦ dt) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlo : Tendsto (fun dt : ℝ ↦ t - dt) (𝓝[>] 0) (𝓝 t) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hid
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · refine eventually_mem_nhdsWithin.mono fun dt (hdt : 0 < dt) ↦ ?_
      have hlt : t < ((⌊t / dt⌋₊ : ℝ) + 1) * dt :=
        (div_lt_iff₀ hdt).mp (Nat.lt_floor_add_one (t / dt))
      linarith
    · refine eventually_mem_nhdsWithin.mono fun dt (hdt : 0 < dt) ↦ ?_
      exact (le_div_iff₀ hdt).mp (Nat.floor_le (div_nonneg ht hdt.le))
  have hexp :
      Tendsto (fun dt : ℝ ↦ Real.exp (-((⌊t / dt⌋₊ : ℝ) * dt) / τ)) (𝓝[>] 0)
        (𝓝 (Real.exp (-t / τ))) :=
    (Real.continuous_exp.tendsto (-t / τ)).comp (hfloor.neg.div_const τ)
  have hprod :
      Tendsto
        (fun dt : ℝ ↦
          (discreteExpKernel (τ / dt) 0 / dt) * Real.exp (-((⌊t / dt⌋₊ : ℝ) * dt) / τ))
        (𝓝[>] 0) (𝓝 (contExpKernel τ t)) := by
    rw [contExpKernel_def]
    exact h1.mul hexp
  refine hprod.congr' (eventually_mem_nhdsWithin.mono fun dt (hdt : 0 < dt) ↦ ?_)
  dsimp only
  rw [discreteExpKernel_zero, discreteExpKernel_def]
  have hexp_eq : -((⌊t / dt⌋₊ : ℝ)) / (τ / dt) = -((⌊t / dt⌋₊ : ℝ) * dt) / τ := by
    field_simp [hτ.ne', hdt.ne']
  rw [hexp_eq]
  ring

/-- Continuous-time multi-exponential memory kernel
`h(t) = (∑ k, n_k * h_k(t)) / (∑ k, n_k)`. -/
def contMemoryKernel {K : ℕ} (nVec τVec : Fin K → ℝ) (t : ℝ) : ℝ :=
  (∑ k, nVec k * contExpKernel (τVec k) t) / (∑ k, nVec k)

/-- Definitional unfolding of `HawkesNBD.contMemoryKernel`. -/
theorem contMemoryKernel_def {K : ℕ} (nVec τVec : Fin K → ℝ) (t : ℝ) :
    contMemoryKernel nVec τVec t =
      (∑ k, nVec k * contExpKernel (τVec k) t) / (∑ k, nVec k) := rfl

/-- Nonnegativity of `contMemoryKernel` for nonnegative weights and memory lengths. -/
theorem contMemoryKernel_nonneg {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k) (t : ℝ) :
    0 ≤ contMemoryKernel nVec τVec t := by
  rw [contMemoryKernel_def]
  exact div_nonneg
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hn k) (contExpKernel_nonneg (hτ k) t))
    (Finset.sum_nonneg fun k _ ↦ hn k)

/-- Branching-ratio-weighted continuous memory identity
`(∑ k, n_k) * h(t) = ∑ k, n_k * h_k(t)` whenever `∑ k, n_k ≠ 0`. -/
theorem sum_mul_contMemoryKernel_eq {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hsum : ∑ k, nVec k ≠ 0) (t : ℝ) :
    (∑ k, nVec k) * contMemoryKernel nVec τVec t =
      ∑ k, nVec k * contExpKernel (τVec k) t := by
  rw [contMemoryKernel_def, mul_div_cancel₀ _ hsum]

/-- Integrability of `contMemoryKernel nVec τVec` on `(0, ∞)` when all memory lengths are
positive. -/
theorem integrableOn_contMemoryKernel_Ioi {K : ℕ} (nVec : Fin K → ℝ) {τVec : Fin K → ℝ}
    (hτ : ∀ k, 0 < τVec k) :
    IntegrableOn (contMemoryKernel nVec τVec) (Set.Ioi 0) := by
  have hfun : contMemoryKernel nVec τVec =
      fun t : ℝ ↦ (∑ k, nVec k * contExpKernel (τVec k) t) / (∑ k, nVec k) := rfl
  rw [hfun]
  exact (integrable_finsetSum Finset.univ fun k _ ↦
    (integrableOn_contExpKernel_Ioi (hτ k)).const_mul (nVec k)).div_const _

/-- Normalization `∫ t in Ioi 0, contMemoryKernel nVec τVec t = 1` for positive total weight and
positive memory lengths. -/
theorem integral_Ioi_contMemoryKernel_eq_one {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hsum : 0 < ∑ k, nVec k) (hτ : ∀ k, 0 < τVec k) :
    ∫ t in Set.Ioi 0, contMemoryKernel nVec τVec t = 1 := by
  simp_rw [contMemoryKernel_def]
  rw [integral_div, integral_finsetSum Finset.univ fun k _ ↦
    (integrableOn_contExpKernel_Ioi (hτ k)).const_mul (nVec k)]
  simp_rw [integral_const_mul, integral_Ioi_contExpKernel_eq_one (hτ _), mul_one]
  exact div_self hsum.ne'

/-- Continuous-time `k`-th excess intensity component
`ẑ_k(t) = n_k ∑_{i} h_k(t - t_i) * m_i` from jump times `tJump` and integer marks `mJump`. -/
def contExcessComponent {K N : ℕ} (nVec τVec : Fin K → ℝ) (tJump : Fin N → ℝ)
    (mJump : Fin N → ℕ) (t : ℝ) (k : Fin K) : ℝ :=
  nVec k * ∑ i : Fin N, contExpKernel (τVec k) (t - tJump i) * (mJump i : ℝ)

/-- Definitional unfolding of `HawkesNBD.contExcessComponent`. -/
theorem contExcessComponent_def {K N : ℕ} (nVec τVec : Fin K → ℝ) (tJump : Fin N → ℝ)
    (mJump : Fin N → ℕ) (t : ℝ) (k : Fin K) :
    contExcessComponent nVec τVec tJump mJump t k =
      nVec k * ∑ i : Fin N, contExpKernel (τVec k) (t - tJump i) * (mJump i : ℝ) := rfl

/-- Continuous-time state-dependent intensity `λ̂(t) = ν₀ + ∑ k, ẑ_k(t)` from baseline `ν₀`
and finite jump history `(tJump, mJump)`. -/
def contIntensity {K N : ℕ} (ν₀ : ℝ) (nVec τVec : Fin K → ℝ) (tJump : Fin N → ℝ)
    (mJump : Fin N → ℕ) (t : ℝ) : ℝ :=
  ν₀ + ∑ k : Fin K, contExcessComponent nVec τVec tJump mJump t k

/-- Definitional unfolding of `HawkesNBD.contIntensity`. -/
theorem contIntensity_def {K N : ℕ} (ν₀ : ℝ) (nVec τVec : Fin K → ℝ) (tJump : Fin N → ℝ)
    (mJump : Fin N → ℕ) (t : ℝ) :
    contIntensity ν₀ nVec τVec tJump mJump t =
      ν₀ + ∑ k : Fin K, contExcessComponent nVec τVec tJump mJump t k := rfl

/-- Nonnegativity of `contIntensity` under nonnegative baseline, weights, and memory lengths. -/
theorem contIntensity_nonneg {K N : ℕ} {ν₀ : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 ≤ ν₀) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k)
    (tJump : Fin N → ℝ) (mJump : Fin N → ℕ) (t : ℝ) :
    0 ≤ contIntensity ν₀ nVec τVec tJump mJump t := by
  rw [contIntensity_def]
  exact add_nonneg hν₀ (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hn k)
    (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (contExpKernel_nonneg (hτ k) _) (Nat.cast_nonneg _)))

/-- Double-sum expansion `λ̂(t) = ν₀ + ∑ i, ∑ k, n_k * h_k(t - t_i) * m_i`. -/
theorem contIntensity_eq_add_sum_sum {K N : ℕ} (ν₀ : ℝ) (nVec τVec : Fin K → ℝ)
    (tJump : Fin N → ℝ) (mJump : Fin N → ℕ) (t : ℝ) :
    contIntensity ν₀ nVec τVec tJump mJump t =
      ν₀ + ∑ i : Fin N, ∑ k : Fin K, nVec k * contExpKernel (τVec k) (t - tJump i) *
        (mJump i : ℝ) := by
  rw [contIntensity_def]
  congr 1
  simp_rw [contExcessComponent_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Continuous memory-kernel form `λ̂(t) = ν₀ + (∑ k, n_k) * ∑ i, h(t - t_i) * m_i`
whenever `∑ k, n_k ≠ 0`. -/
theorem contIntensity_eq_add_sum_memoryKernel {K N : ℕ} (ν₀ : ℝ) {nVec τVec : Fin K → ℝ}
    (hsum : ∑ k, nVec k ≠ 0) (tJump : Fin N → ℝ) (mJump : Fin N → ℕ) (t : ℝ) :
    contIntensity ν₀ nVec τVec tJump mJump t =
      ν₀ + (∑ k, nVec k) *
        ∑ i : Fin N, contMemoryKernel nVec τVec (t - tJump i) * (mJump i : ℝ) := by
  rw [contIntensity_eq_add_sum_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc, sum_mul_contMemoryKernel_eq hsum, Finset.sum_mul]

/-- Mark size probability mass function `ρ(m) = (m * log (ω + 1))⁻¹ * (ω / (ω + 1)) ^ m`
supported on `m ≥ 1`, represented as `logarithmicSeriesMeasure (ω / (ω + 1))`. -/
def nbdMarkPMF (ω : ℝ) : Measure ℕ :=
  TauCeti.Probability.logarithmicSeriesMeasure (ω / (ω + 1))

/-- Definitional unfolding of `HawkesNBD.nbdMarkPMF`. -/
theorem nbdMarkPMF_def (ω : ℝ) :
    nbdMarkPMF ω = TauCeti.Probability.logarithmicSeriesMeasure (ω / (ω + 1)) := rfl

/-- For `ω > 0`, `nbdMarkPMF ω` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_nbdMarkPMF {ω : ℝ} (hω : 0 < ω) :
    IsProbabilityMeasure (nbdMarkPMF ω) := by
  rw [nbdMarkPMF_def]
  exact TauCeti.Probability.isProbabilityMeasure_logarithmicSeriesMeasure
    (div_pos hω (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))

/-- `nbdMarkPMF ω` assigns zero mass to `m = 0`. -/
@[simp, grind =]
theorem nbdMarkPMF_singleton_zero (ω : ℝ) : nbdMarkPMF ω {0} = 0 := by
  rw [nbdMarkPMF_def]
  exact TauCeti.Probability.logarithmicSeriesMeasure_singleton_zero _

/-- Real singleton mass of `nbdMarkPMF ω` at `m = 0`. -/
@[simp, grind =]
theorem nbdMarkPMF_real_singleton_zero (ω : ℝ) : (nbdMarkPMF ω).real {0} = 0 := by
  simp [Measure.real]

/-- Exact formula for the mark PMF `ρ(m) = (1 / (m * log (ω + 1))) * (ω / (ω + 1)) ^ m`
for `ω > 0` and `m ≥ 1` (and `0` at `m = 0`). -/
theorem nbdMarkPMF_real_singleton {ω : ℝ} (hω : 0 < ω) (m : ℕ) :
    (nbdMarkPMF ω).real {m} =
      1 / ((m : ℝ) * Real.log (ω + 1)) * (ω / (ω + 1)) ^ m := by
  have hq0 : 0 < ω / (ω + 1) := div_pos hω (by linarith)
  have hq1 : ω / (ω + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  rw [nbdMarkPMF_def, TauCeti.Probability.logarithmicSeriesMeasure_real_singleton hq0 hq1 m,
    TauCeti.Probability.logarithmicSeriesWeightReal_eq_div]
  have h1q : 1 - ω / (ω + 1) = (ω + 1)⁻¹ := by
    field_simp
    ring
  rw [h1q, Real.log_inv, neg_neg]
  ring

/-- Arrival intensity `ν̂ = (log (ω + 1) / ω) * λ` of the underlying Poisson jump process. -/
def nbdArrivalRate (ω lam : ℝ) : ℝ := (Real.log (ω + 1) / ω) * lam

/-- Definitional unfolding of `HawkesNBD.nbdArrivalRate`. -/
theorem nbdArrivalRate_def (ω lam : ℝ) :
    nbdArrivalRate ω lam = (Real.log (ω + 1) / ω) * lam := rfl

/-- Nonnegativity of `nbdArrivalRate ω lam` for `ω > 0` and `lam ≥ 0`. -/
theorem nbdArrivalRate_nonneg {ω lam : ℝ} (hω : 0 < ω) (hlam : 0 ≤ lam) :
    0 ≤ nbdArrivalRate ω lam := by
  rw [nbdArrivalRate_def]
  exact mul_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hω.le) hlam

/-- Positivity of `nbdArrivalRate ω lam` for `ω > 0` and `lam > 0`. -/
theorem nbdArrivalRate_pos {ω lam : ℝ} (hω : 0 < ω) (hlam : 0 < lam) :
    0 < nbdArrivalRate ω lam := by
  rw [nbdArrivalRate_def]
  exact mul_pos (div_pos (Real.log_pos (by linarith)) hω) hlam

/-- **Compound Poisson identity for NBD Lévy noise**: for `0 ≤ λ`, `0 ≤ dt`, and `0 < ω`,
`NBD(λ * dt / ω, 1 / (ω + 1))` equals the compound Poisson law with arrival rate
`nbdArrivalRate ω λ * dt` and jump mark distribution `nbdMarkPMF ω`. -/
theorem negativeBinomialMeasure_eq_compoundPoisson_nbdMarkPMF
    {lam dt ω : ℝ} (hlam : 0 ≤ lam) (hdt : 0 ≤ dt) (hω : 0 < ω) :
    TauCeti.Probability.negativeBinomialMeasure (lam * dt / ω) (1 / (ω + 1)) =
      TauCeti.Probability.compoundPoissonMeasure
        (Real.toNNReal (nbdArrivalRate ω lam * dt)) (nbdMarkPMF ω) := by
  have hq0 : 0 < ω / (ω + 1) := div_pos hω (by linarith)
  have hq1 : ω / (ω + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hr : 0 ≤ lam * dt / ω := div_nonneg (mul_nonneg hlam hdt) hω.le
  have h1q : 1 - ω / (ω + 1) = 1 / (ω + 1) := by
    field_simp
    ring
  have hrate : -(lam * dt / ω * Real.log (1 / (ω + 1))) = nbdArrivalRate ω lam * dt := by
    rw [one_div, Real.log_inv, nbdArrivalRate_def]
    ring
  have hcp := TauCeti.Probability.compoundPoissonMeasure_logarithmicSeriesMeasure hr hq0 hq1
  rw [h1q] at hcp
  rw [hrate] at hcp
  exact hcp.symm

/-- Reproduction (infinite-divisibility) property of NBD increments: independent increments over
disjoint widths `dt₁, dt₂ ≥ 0` convolve to the increment of width `dt₁ + dt₂`. -/
theorem negativeBinomialMeasure_dt_conv {lam dt₁ dt₂ ω : ℝ}
    (hlam : 0 ≤ lam) (hdt₁ : 0 ≤ dt₁) (hdt₂ : 0 ≤ dt₂) (hω : 0 < ω) :
    TauCeti.Probability.negativeBinomialMeasure (lam * dt₁ / ω) (1 / (ω + 1)) ∗
        TauCeti.Probability.negativeBinomialMeasure (lam * dt₂ / ω) (1 / (ω + 1)) =
      TauCeti.Probability.negativeBinomialMeasure (lam * (dt₁ + dt₂) / ω) (1 / (ω + 1)) := by
  rw [TauCeti.Probability.negativeBinomialMeasure_conv_negativeBinomialMeasure
    (div_nonneg (mul_nonneg hlam hdt₁) hω.le) (div_nonneg (mul_nonneg hlam hdt₂) hω.le)]
  congr 1
  ring

/-- Subdividing a unit interval `[t, t + 1)` into `N ≥ 1` equal pieces of width `1 / N`: the
`N`-fold convolution power of `NBD(λ / (N * ω), 1 / (ω + 1))` equals `NBD(λ / ω, 1 / (ω + 1))`. -/
theorem convolutionPower_negativeBinomialMeasure_unit {lam ω : ℝ}
    (hlam : 0 ≤ lam) (hω : 0 < ω) {N : ℕ} (hN : 1 ≤ N) :
    (TauCeti.Probability.negativeBinomialMeasure (lam * (1 / (N : ℝ)) / ω)
        (1 / (ω + 1))).convolutionPower N =
      TauCeti.Probability.negativeBinomialMeasure (lam / ω) (1 / (ω + 1)) := by
  have hpow (m : ℕ) :
      (TauCeti.Probability.negativeBinomialMeasure (lam * (1 / (N : ℝ)) / ω)
          (1 / (ω + 1))).convolutionPower m =
        TauCeti.Probability.negativeBinomialMeasure
          ((m : ℝ) * (lam * (1 / (N : ℝ)) / ω)) (1 / (ω + 1)) := by
    induction m with
    | zero =>
      rw [Measure.convolutionPower_zero, Nat.cast_zero, zero_mul,
        TauCeti.Probability.negativeBinomialMeasure_zero
          (one_div_pos.mpr (by linarith)) (div_le_one_of_le₀ (by linarith) (by linarith))]
    | succ m ih =>
      rw [Measure.convolutionPower_succ, ih,
        TauCeti.Probability.negativeBinomialMeasure_conv_negativeBinomialMeasure
          (mul_nonneg (Nat.cast_nonneg m) (div_nonneg (mul_nonneg hlam (by positivity)) hω.le))
          (div_nonneg (mul_nonneg hlam (by positivity)) hω.le)]
      congr 1
      push_cast
      ring
  rw [hpow N]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1
  field_simp [hN0]

/-- Conditional expectation `E[dξ] = λ * dt` for the NBD Lévy increment on `[t, t + dt)`
(real-cast measure version). -/
theorem integral_id_map_cast_nbdIncrement {lam dt ω : ℝ}
    (hlam : 0 ≤ lam) (hdt : 0 ≤ dt) (hω : 0 < ω) :
    ∫ x : ℝ, x ∂((TauCeti.Probability.negativeBinomialMeasure (lam * dt / ω)
        (1 / (ω + 1))).map (Nat.cast : ℕ → ℝ)) = lam * dt := by
  have hp0 : 0 < (1 : ℝ) / (ω + 1) := one_div_pos.mpr (by linarith)
  have hp1 : (1 : ℝ) / (ω + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  rw [TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure
    (div_nonneg (mul_nonneg hlam hdt) hω.le) hp0 hp1]
  field_simp [hω.ne']
  ring

/-- Conditional expectation `E[dξ] = λ * dt` for the NBD Lévy increment on `ℕ`. -/
theorem integral_natCast_nbdIncrement {lam dt ω : ℝ}
    (hlam : 0 ≤ lam) (hdt : 0 ≤ dt) (hω : 0 < ω) :
    ∫ k : ℕ, (k : ℝ) ∂TauCeti.Probability.negativeBinomialMeasure (lam * dt / ω)
        (1 / (ω + 1)) = lam * dt := by
  have h := integral_id_map_cast_nbdIncrement hlam hdt hω
  rwa [integral_map (by fun_prop) (by fun_prop)] at h

/-- Conditional variance `V[dξ] = λ * (ω + 1) * dt` for the NBD Lévy increment (real-cast
measure version). -/
theorem variance_id_map_cast_nbdIncrement {lam dt ω : ℝ}
    (hlam : 0 ≤ lam) (hdt : 0 ≤ dt) (hω : 0 < ω) :
    variance id ((TauCeti.Probability.negativeBinomialMeasure (lam * dt / ω)
        (1 / (ω + 1))).map (Nat.cast : ℕ → ℝ)) = lam * (ω + 1) * dt := by
  have hp0 : 0 < (1 : ℝ) / (ω + 1) := one_div_pos.mpr (by linarith)
  have hp1 : (1 : ℝ) / (ω + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  rw [TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure
    (div_nonneg (mul_nonneg hlam hdt) hω.le) hp0 hp1]
  field_simp [hω.ne']
  ring

/-- Conditional variance `V[dξ] = λ * (ω + 1) * dt` for the NBD Lévy increment on `ℕ`. -/
theorem variance_natCast_nbdIncrement {lam dt ω : ℝ}
    (hlam : 0 ≤ lam) (hdt : 0 ≤ dt) (hω : 0 < ω) :
    variance (fun k : ℕ ↦ (k : ℝ))
        (TauCeti.Probability.negativeBinomialMeasure (lam * dt / ω) (1 / (ω + 1))) =
      lam * (ω + 1) * dt := by
  have h := variance_id_map_cast_nbdIncrement hlam hdt hω
  rwa [variance_map (by fun_prop) (by fun_prop), Function.id_comp] at h

/-- Infinitesimal `dt → 0⁺` right derivative at `0` of `P(dξ = 0)` equals
`-nbdArrivalRate ω λ = -(λ / ω) * log (ω + 1)`. -/
theorem hasDerivWithinAt_nbdIncrement_zero {lam ω : ℝ} (hlam : 0 < lam) (hω : 0 < ω) :
    HasDerivWithinAt
      (fun dt ↦ (TauCeti.Probability.negativeBinomialMeasure (lam * dt / ω)
        (1 / (ω + 1))).real {0})
      (-nbdArrivalRate ω lam) (Set.Ici 0) 0 := by
  have hd := ProbabilityTheory.hasDerivWithinAt_negativeBinomialWeightReal_zero hlam hω
  have hrate : -lam * Real.log (ω + 1) / ω = -nbdArrivalRate ω lam := by
    rw [nbdArrivalRate_def]
    ring
  rw [hrate] at hd
  have hp0 : 0 < (1 : ℝ) / (ω + 1) := one_div_pos.mpr (by linarith)
  have hp1 : (1 : ℝ) / (ω + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  refine hd.congr (fun dt hdt ↦ ?_) ?_
  · rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton
      (div_nonneg (mul_nonneg hlam.le hdt) hω.le) hp0 hp1 0]
  · rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton
      (by simp) hp0 hp1 0]

/-- Infinitesimal `dt → 0⁺` right derivative at `0` of `P(dξ = k + 1)` equals
`λ / ((k + 1) * ω) * (ω / (ω + 1)) ^ (k + 1) = nbdArrivalRate ω λ * (nbdMarkPMF ω).real {k + 1}`.
-/
theorem hasDerivWithinAt_nbdIncrement_succ {lam ω : ℝ} (hlam : 0 < lam) (hω : 0 < ω) (k : ℕ) :
    HasDerivWithinAt
      (fun dt ↦ (TauCeti.Probability.negativeBinomialMeasure (lam * dt / ω)
        (1 / (ω + 1))).real {k + 1})
      (nbdArrivalRate ω lam * (nbdMarkPMF ω).real {k + 1}) (Set.Ici 0) 0 := by
  have hd := ProbabilityTheory.hasDerivWithinAt_negativeBinomialWeightReal_succ hlam hω k
  have hlog : Real.log (ω + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hrate : lam / ((k + 1 : ℝ) * ω) * (ω / (ω + 1)) ^ (k + 1) =
      nbdArrivalRate ω lam * (nbdMarkPMF ω).real {k + 1} := by
    rw [nbdArrivalRate_def, nbdMarkPMF_real_singleton hω (k + 1)]
    push_cast
    field_simp [hω.ne', hlog, hk1]
  rw [hrate] at hd
  have hp0 : 0 < (1 : ℝ) / (ω + 1) := one_div_pos.mpr (by linarith)
  have hp1 : (1 : ℝ) / (ω + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  refine hd.congr (fun dt hdt ↦ ?_) ?_
  · rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton
      (div_nonneg (mul_nonneg hlam.le hdt) hω.le) hp0 hp1 (k + 1)]
  · rw [TauCeti.Probability.negativeBinomialMeasure_real_singleton
      (by simp) hp0 hp1 (k + 1)]

/-- As `ω → 0⁺`, the mark distribution `nbdMarkPMF ω` converges pointwise in singleton masses to
the point mass `Measure.dirac 1`. -/
theorem nbdMarkPMF_real_singleton_tendsto_dirac_one (m : ℕ) :
    Tendsto (fun ω : ℝ ↦ (nbdMarkPMF ω).real {m}) (𝓝[>] 0)
      (𝓝 ((Measure.dirac 1 : Measure ℕ).real {m})) :=
  ProbabilityTheory.logarithmicSeriesMeasure_real_singleton_tendsto_dirac_one m

/-- As `ω → 0⁺`, `nbdMarkPMF ω` converges in total variation to `Measure.dirac 1`. -/
theorem tendsto_tvDist_nbdMarkPMF_dirac_one :
    Tendsto (fun ω : ℝ ↦ tvDist (nbdMarkPMF ω) (Measure.dirac 1)) (𝓝[>] 0) (𝓝 0) :=
  ProbabilityTheory.tendsto_tvDist_logarithmicSeriesMeasure_dirac_one

/-- As `ω → 0⁺`, the compound Poisson arrival rate `nbdArrivalRate ω λ` converges to `λ`. -/
theorem tendsto_nbdArrivalRate_nhdsGT_zero (lam : ℝ) :
    Tendsto (fun ω : ℝ ↦ nbdArrivalRate ω lam) (𝓝[>] 0) (𝓝 lam) := by
  have hd : HasDerivAt (fun ω : ℝ ↦ Real.log (1 + ω)) 1 0 :=
    (((Real.hasDerivAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num)
  have hslope : Tendsto (fun ω : ℝ ↦ Real.log (ω + 1) / ω) (𝓝[>] 0) (𝓝 1) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))
    refine hs.congr fun ω ↦ ?_
    simp [slope_def_field, add_comm]
  simpa only [nbdArrivalRate_def, one_mul] using hslope.mul_const lam

/-- As `ω → 0⁺`, the infinitesimal death-rate coefficient `-nbdArrivalRate ω λ` converges to
`-λ`. -/
theorem tendsto_nbdIncrement_deriv_zero (lam : ℝ) :
    Tendsto (fun ω : ℝ ↦ -nbdArrivalRate ω lam) (𝓝[>] 0) (𝓝 (-lam)) :=
  (tendsto_nbdArrivalRate_nhdsGT_zero lam).neg

/-- As `ω → 0⁺`, the infinitesimal single-jump coefficient
`nbdArrivalRate ω λ * (nbdMarkPMF ω).real {1}` converges to `λ`. -/
theorem tendsto_nbdIncrement_deriv_one (lam : ℝ) :
    Tendsto (fun ω : ℝ ↦ nbdArrivalRate ω lam * (nbdMarkPMF ω).real {1}) (𝓝[>] 0) (𝓝 lam) := by
  have hdir : (Measure.dirac 1 : Measure ℕ).real {1} = 1 := by
    simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton 1)]
  have hm := nbdMarkPMF_real_singleton_tendsto_dirac_one 1
  rw [hdir] at hm
  simpa only [mul_one] using (tendsto_nbdArrivalRate_nhdsGT_zero lam).mul hm

/-- As `ω → 0⁺`, for every jump size `m ≥ 2`, the infinitesimal rate coefficient
`nbdArrivalRate ω λ * (nbdMarkPMF ω).real {m}` converges to `0`. -/
theorem tendsto_nbdIncrement_deriv_ge_two (lam : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun ω : ℝ ↦ nbdArrivalRate ω lam * (nbdMarkPMF ω).real {m}) (𝓝[>] 0) (𝓝 0) := by
  have hdir : (Measure.dirac 1 : Measure ℕ).real {m} = 0 := by
    have hne : m ≠ 1 := by omega
    simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton m), hne]
  have hpmf := nbdMarkPMF_real_singleton_tendsto_dirac_one m
  rw [hdir] at hpmf
  simpa only [mul_zero] using (tendsto_nbdArrivalRate_nhdsGT_zero lam).mul hpmf

end

end HawkesNBD
end Papers.arxiv_2301_06726
