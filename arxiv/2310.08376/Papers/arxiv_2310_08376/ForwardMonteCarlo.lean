module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Etl, Mauro Ballicchia, Mihail
   Nedjalkov, Josef Weinbub, "Wigner transport in linear electromagnetic fields",
   arXiv:2310.08376 (v2), https://arxiv.org/abs/2310.08376, DOI:
   https://doi.org/10.1088/1751-8121/ad29a8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08376.MonteCarlo
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponential Scattering Times and Forward Monte Carlo Algorithm

This module formalizes Section 3.2 (the exponential scattering-time survival integral and joint
density `γ^n e^{-γ T}` of Eq. `\label{eq:pjoint}`, total Poisson-simplex normalization
`∑' n, γ^n T^n / n! * e^{-γ T} = 1`, inverse-transform exponential sampling `-ln(r)/γ`, forward
joint density `P_{X_n}` and estimator `X_n`, true simplex × phase-space unbiasedness, equivalence
with the backward Monte Carlo expectation, and Algorithm 3.2 / Figure 4
`\label{algorithm:algoExpFW}`) of Clemens Etl, Mauro Ballicchia,
Mihail Nedjalkov, and Josef Weinbub, *Wigner transport in linear electromagnetic fields*
(`arXiv:2310.08376v2`).

## Main declarations

* `Papers.arxiv_2310_08376.expScatteringDensity`,
  `Papers.arxiv_2310_08376.integral_Ioi_expScatteringDensity_sub`,
  `Papers.arxiv_2310_08376.integral_Ioi_expScatteringDensity`,
  `Papers.arxiv_2310_08376.expJointScatteringDensity`,
  `Papers.arxiv_2310_08376.expJointScatteringDensity_eq`,
  `Papers.arxiv_2310_08376.poissonScatteringProb`,
  `Papers.arxiv_2310_08376.poissonScatteringProb_eq`,
  `Papers.arxiv_2310_08376.tsum_poissonScatteringProb`,
  `Papers.arxiv_2310_08376.invTransformExpSample`,
  `Papers.arxiv_2310_08376.volume_Ioo_inter_lt_invTransformExpSample`
* `Papers.arxiv_2310_08376.forwardMCDensity`,
  `Papers.arxiv_2310_08376.tsum_sum_integral_fwSimplex_forwardMCDensity`,
  `Papers.arxiv_2310_08376.forwardMCEstimator`,
  `Papers.arxiv_2310_08376.concreteForwardMCEstimator`,
  `Papers.arxiv_2310_08376.forwardMCDensity_mul_forwardMCEstimator`,
  `Papers.arxiv_2310_08376.integral_fwSimplex_forwardMCDensity_mul_concrete`,
  `Papers.arxiv_2310_08376.integral_backwardMCDensity_mul_concrete_eq_forward`
* `Papers.arxiv_2310_08376.algoFWWeight`,
  `Papers.arxiv_2310_08376.algoFWChainStep`,
  `Papers.arxiv_2310_08376.algoFWTrajectoryFinal`,
  `Papers.arxiv_2310_08376.algoFWTrajectoryFinal_eq_fwScatteredTrajectory`,
  `Papers.arxiv_2310_08376.algoFWStep7_eq_forwardMCEstimator`,
  `Papers.arxiv_2310_08376.algoFWReturn`

## Source correspondence

* Section 3.2 (`\label{eq:pjoint}`,
  lines 799–891 of `arXiv:2310.08376v2`).

## Formalization notes

None — see `Papers/arxiv_2310_08376/README.md` (`## Formalization Notes`).
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2310_08376

/-! ### Exponential scattering-time law, Poisson count normalization, and inverse sampling -/

section ExponentialScattering

/-- Exponential inter-arrival probability density `γ e^{-γ t}` for a single scattering event. -/
noncomputable def expScatteringDensity (γ t : ℝ) : ℝ :=
  γ * Real.exp (-γ * t)

/-- Unfolding equation for `expScatteringDensity`. -/
theorem expScatteringDensity_def (γ t : ℝ) :
    expScatteringDensity γ t = γ * Real.exp (-γ * t) := by rfl

/-- For `γ ≥ 0`, the exponential scattering density `γ e^{-γ t}` is everywhere nonnegative. -/
theorem expScatteringDensity_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (t : ℝ) :
    0 ≤ expScatteringDensity γ t :=
  mul_nonneg hγ (Real.exp_pos _).le

/-- First identity in `\label{eq:pjoint}`: the tail integral of `γ e^{-γ (t_{n+1} - t_n)}` over
`(T, ∞)` factors as `e^{γ t_n} ∫_{t_{n+1} ∈ (T, ∞)} γ e^{-γ t_{n+1}}`. -/
theorem integral_Ioi_expScatteringDensity_sub (γ T t_n : ℝ) :
    (∫ t_next in Set.Ioi T, γ * Real.exp (-γ * (t_next - t_n))) =
      Real.exp (γ * t_n) * ∫ t_next in Set.Ioi T, γ * Real.exp (-γ * t_next) := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t_next ↦ ?_)
  dsimp only
  have hexp : -γ * (t_next - t_n) = γ * t_n + -γ * t_next := by ring
  rw [hexp, Real.exp_add]; ring

/-- Exact evaluation of the exponential survival integral over `(T, ∞)`: for `γ > 0`,
`∫_{t_{next} ∈ (T, ∞)} γ e^{-γ t_{next}} = e^{-γ T}`. -/
theorem integral_Ioi_expScatteringDensity {γ : ℝ} (hγ : 0 < γ) (T : ℝ) :
    (∫ t_next in Set.Ioi T, γ * Real.exp (-γ * t_next)) = Real.exp (-γ * T) := by
  have hderiv : ∀ x ∈ Set.Ici T,
      HasDerivAt (fun u ↦ -Real.exp (-γ * u)) (γ * Real.exp (-γ * x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun u ↦ -γ * u) (-γ) x := by
      simpa using (hasDerivAt_id x).const_mul (-γ)
    exact h1.exp.neg.congr_deriv (by ring)
  have hpos : ∀ x ∈ Set.Ioi T, 0 ≤ γ * Real.exp (-γ * x) :=
    fun x _ ↦ mul_nonneg hγ.le (Real.exp_pos _).le
  have hlim : Filter.Tendsto (fun u ↦ -Real.exp (-γ * u)) Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun u : ℝ ↦ -γ * u) Filter.atTop Filter.atBot :=
      tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hγ) Filter.tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hmul).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]; ring

/-- Shifted exponential survival probability over `(T, ∞)`: for `γ > 0`,
`∫_{t_{next} ∈ (T, ∞)} γ e^{-γ (t_{next} - t_n)} = e^{-γ (T - t_n)}`. -/
theorem integral_Ioi_expScatteringDensity_sub_eq_exp {γ : ℝ} (hγ : 0 < γ) (T t_n : ℝ) :
    (∫ t_next in Set.Ioi T, γ * Real.exp (-γ * (t_next - t_n))) =
      Real.exp (-γ * (T - t_n)) := by
  rw [integral_Ioi_expScatteringDensity_sub, integral_Ioi_expScatteringDensity hγ,
    ← Real.exp_add]
  congr 1; ring

/-- Telescoping product of exponential inter-arrival factors:
`∏_{i=1}^n e^{-γ (t_i - t_{i-1})} = e^{-γ (t_n - t_0)}`. -/
theorem prod_exp_neg_mul_sub (n : ℕ) (γ : ℝ) (t : Fin (n + 1) → ℝ) :
    (∏ i : Fin n, Real.exp (-γ * (t i.succ - t (Fin.castSucc i)))) =
      Real.exp (-γ * (t (Fin.last n) - t 0)) := by
  induction n with
  | zero => simp [Fin.last]
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.succ_castSucc]
    rw [ih (fun i ↦ t (Fin.castSucc i)), ← Real.exp_add]
    congr 1
    simp only [Fin.castSucc_zero, Fin.succ_last]; ring

/-- When `t_0 = 0`, the telescoping product of exponential inter-arrival factors simplifies to
`e^{-γ t_n}` and the product of single-event densities equals `γ^n e^{-γ t_n}`. -/
theorem prod_exp_neg_mul_sub_of_zero {n : ℕ} (γ : ℝ) {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0) :
    (∏ i : Fin n, Real.exp (-γ * (t i.succ - t (Fin.castSucc i)))) =
        Real.exp (-γ * t (Fin.last n)) ∧
      (∏ i : Fin n, expScatteringDensity γ (t i.succ - t (Fin.castSucc i))) =
        γ ^ n * Real.exp (-γ * t (Fin.last n)) := by
  have hprod : (∏ i : Fin n, Real.exp (-γ * (t i.succ - t (Fin.castSucc i)))) =
      Real.exp (-γ * t (Fin.last n)) := by
    rw [prod_exp_neg_mul_sub, ht0, sub_zero]
  refine ⟨hprod, ?_⟩
  simp only [expScatteringDensity_def, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, hprod]

/-- Joint density `p((t_i)_{i=1}^n, n)` of `n` consecutive exponentially distributed scattering
events at times `t_1, …, t_n` and the `(n+1)`-st event occurring after horizon `T`. -/
noncomputable def expJointScatteringDensity (n : ℕ) (γ T : ℝ)
    (t : Fin (n + 1) → ℝ) : ℝ :=
  γ ^ n * (∏ i : Fin n, Real.exp (-γ * (t i.succ - t (Fin.castSucc i)))) *
    ∫ t_next in Set.Ioi T, γ * Real.exp (-γ * (t_next - t (Fin.last n)))

/-- Unfolding equation for `expJointScatteringDensity`. -/
theorem expJointScatteringDensity_def (n : ℕ) (γ T : ℝ) (t : Fin (n + 1) → ℝ) :
    expJointScatteringDensity n γ T t =
      γ ^ n * (∏ i : Fin n, Real.exp (-γ * (t i.succ - t (Fin.castSucc i)))) *
        ∫ t_next in Set.Ioi T, γ * Real.exp (-γ * (t_next - t (Fin.last n))) := by rfl

/-- Second line of `\label{eq:pjoint}`: for `t_0 = 0`,
`p((t_i), n) = γ^n e^{-γ t_n} e^{γ t_n} ∫_T^∞ γ e^{-γ t_{n+1}} dt_{n+1}`. -/
theorem expJointScatteringDensity_eq_mul_integral (n : ℕ) (γ T : ℝ)
    {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0) :
    expJointScatteringDensity n γ T t =
      γ ^ n * Real.exp (-γ * t (Fin.last n)) * Real.exp (γ * t (Fin.last n)) *
        ∫ t_next in Set.Ioi T, γ * Real.exp (-γ * t_next) := by
  rw [expJointScatteringDensity_def, (prod_exp_neg_mul_sub_of_zero γ ht0).1,
    integral_Ioi_expScatteringDensity_sub]; ring

/-- Third line of `\label{eq:pjoint}`: for `γ > 0` and `t_0 = 0`, the joint exponential
scattering-time density is independent of the intermediate times `t_1, …, t_n` and equals the
resolvent prefactor `γ^n e^{-γ T}` of Eq. `\label{Anfw}`. -/
theorem expJointScatteringDensity_eq (n : ℕ) {γ : ℝ} (hγ : 0 < γ) (T : ℝ)
    {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0) :
    expJointScatteringDensity n γ T t = γ ^ n * Real.exp (-γ * T) := by
  rw [expJointScatteringDensity_eq_mul_integral n γ T ht0,
    integral_Ioi_expScatteringDensity hγ, mul_assoc (γ ^ n), ← Real.exp_add]
  simp

/-- Marginal probability `P_n(γ, T) = ∫_{fwSimplex n 0 T} γ^n e^{-γ T}` of observing exactly `n`
exponentially distributed scattering events in `[0, T]`. -/
noncomputable def poissonScatteringProb (n : ℕ) (γ T : ℝ) : ℝ :=
  ∫ _ in fwSimplex n 0 T, γ ^ n * Real.exp (-γ * T)

/-- Unfolding equation for `poissonScatteringProb`. -/
theorem poissonScatteringProb_def (n : ℕ) (γ T : ℝ) :
    poissonScatteringProb n γ T = ∫ _ in fwSimplex n 0 T, γ ^ n * Real.exp (-γ * T) := by rfl

/-- Closed-form Poisson distribution formula: for `0 ≤ T`,
`poissonScatteringProb n γ T = (γ^n T^n / n!) e^{-γ T}`. -/
theorem poissonScatteringProb_eq (n : ℕ) (γ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    poissonScatteringProb n γ T = γ ^ n * T ^ n / (n.factorial : ℝ) * Real.exp (-γ * T) := by
  rw [poissonScatteringProb_def,
    setIntegral_fwSimplex_eq_iteratedFwTimeIntegralFrom n hT _ continuous_const,
    iteratedFwTimeIntegralFrom_const n hT, sub_zero]
  ring

/-- Summability of `poissonScatteringProb n γ T` over `n : ℕ` for `0 ≤ T`. -/
theorem summable_poissonScatteringProb (γ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    Summable (fun n : ℕ ↦ poissonScatteringProb n γ T) := by
  have heq : (fun n : ℕ ↦ poissonScatteringProb n γ T) =
      fun n ↦ (γ * T) ^ n / (n.factorial : ℝ) * Real.exp (-γ * T) := by
    ext n; rw [poissonScatteringProb_eq n γ hT, mul_pow]
  rw [heq]
  exact (Real.summable_pow_div_factorial (γ * T)).mul_right _

/-- Total probability normalization of the exponential scattering-count law: for `0 ≤ T`,
`∑' n : ℕ, poissonScatteringProb n γ T = 1`. -/
theorem tsum_poissonScatteringProb (γ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∑' n : ℕ, poissonScatteringProb n γ T = 1 := by
  have heq : (fun n : ℕ ↦ poissonScatteringProb n γ T) =
      fun n ↦ (γ * T) ^ n / (n.factorial : ℝ) * Real.exp (-γ * T) := by
    ext n; rw [poissonScatteringProb_eq n γ hT, mul_pow]
  have hsum : HasSum (fun n : ℕ ↦ (γ * T) ^ n / (n.factorial : ℝ)) (Real.exp (γ * T)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (γ * T)
  rw [heq, (hsum.mul_right (Real.exp (-γ * T))).tsum_eq, ← Real.exp_add,
    show γ * T + -γ * T = 0 by ring, Real.exp_zero]

/-- Inverse-transform exponential inter-arrival sample `t' = -ln(r) / γ` generated from a uniform
random variate `r ∈ (0, 1)` in Algorithm 3.2 Step 3. -/
noncomputable def invTransformExpSample (γ r : ℝ) : ℝ :=
  -Real.log r / γ

/-- Unfolding equation for `invTransformExpSample`. -/
theorem invTransformExpSample_def (γ r : ℝ) :
    invTransformExpSample γ r = -Real.log r / γ := by rfl

/-- For `γ > 0` and `r ∈ (0, 1)`, `invTransformExpSample γ r > 0`. -/
theorem invTransformExpSample_pos {γ r : ℝ} (hγ : 0 < γ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    0 < invTransformExpSample γ r := by
  rw [invTransformExpSample_def]
  exact div_pos (neg_pos.mpr (Real.log_neg hr.1 hr.2)) hγ

/-- Survival threshold characterization for `invTransformExpSample`: for `γ > 0` and `r ∈ (0, 1)`,
`s < -ln(r) / γ` if and only if `r < e^{-γ s}`. -/
theorem lt_invTransformExpSample_iff {γ r : ℝ} (hγ : 0 < γ)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (s : ℝ) :
    s < invTransformExpSample γ r ↔ r < Real.exp (-γ * s) := by
  rw [invTransformExpSample_def, lt_div_iff₀ hγ, ← neg_lt_neg_iff, neg_neg,
    ← Real.log_lt_iff_lt_exp hr.1]
  constructor <;> intro h <;> linarith

/-- Exact exponential law of `invTransformExpSample`: for `γ > 0` and `s ≥ 0`, the Lebesgue measure
of `{r ∈ (0, 1) | s < -ln(r) / γ}` equals `ENNReal.ofReal (e^{-γ s})`. -/
theorem volume_Ioo_inter_lt_invTransformExpSample {γ s : ℝ} (hγ : 0 < γ) (hs : 0 ≤ s) :
    volume {r ∈ Set.Ioo (0 : ℝ) 1 | s < invTransformExpSample γ r} =
      ENNReal.ofReal (Real.exp (-γ * s)) := by
  have hexp_le : Real.exp (-γ * s) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hset : {r ∈ Set.Ioo (0 : ℝ) 1 | s < invTransformExpSample γ r} =
      Set.Ioo (0 : ℝ) (Real.exp (-γ * s)) := by
    ext r
    simp only [Set.mem_ofPred, Set.mem_Ioo]
    constructor
    · rintro ⟨hr, hs_lt⟩
      exact ⟨hr.1, (lt_invTransformExpSample_iff hγ hr s).mp hs_lt⟩
    · rintro ⟨hr0, hrexp⟩
      have hr : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr0, lt_of_lt_of_le hrexp hexp_le⟩
      exact ⟨hr, (lt_invTransformExpSample_iff hγ hr s).mpr hrexp⟩
  rw [hset, Real.volume_Ioo, sub_zero]

end ExponentialScattering

/-! ### Forward Monte Carlo estimator, full normalization, and Algorithm 3.2 unbiasedness -/

section ForwardMonteCarlo

/-- Forward Monte Carlo joint density `P_{X_n}` (Section 3.2, line 813 of `arXiv:2310.08376v2`):
`(∏_{k=1}^n |α_{i_k, j_k}|) |α|^{-n} P(p, x) γ^n e^{-γ T}`. -/
noncomputable def forwardMCDensity (n : ℕ) (γ T : ℝ)
    (P : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ℝ :=
  (∏ k : Fin n, |wignerStencilAlpha (ij k).1 (ij k).2|) *
    (wignerStencilAbsSum ^ n)⁻¹ * P z * γ ^ n * Real.exp (-γ * T)

/-- Unfolding equation for `forwardMCDensity`. -/
theorem forwardMCDensity_def (n : ℕ) (γ T : ℝ)
    (P : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    forwardMCDensity n γ T P z ij =
      (∏ k : Fin n, |wignerStencilAlpha (ij k).1 (ij k).2|) *
        (wignerStencilAbsSum ^ n)⁻¹ * P z * γ ^ n * Real.exp (-γ * T) := by rfl

/-- Equivalence between `forwardMCDensity` and
`multiStencilTransitionProb n ij * P z * γ^n e^{-γ T}`. -/
theorem forwardMCDensity_eq_multiStencilTransitionProb (n : ℕ) (γ T : ℝ)
    (P : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    forwardMCDensity n γ T P z ij =
      multiStencilTransitionProb n ij * P z * γ ^ n * Real.exp (-γ * T) := by
  rw [forwardMCDensity_def, multiStencilTransitionProb_def]
  congr 3
  simp only [stencilTransitionProb_def, div_eq_mul_inv, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]

/-- The forward Monte Carlo density `P_{X_n}` is nonnegative whenever `P(z) ≥ 0` and `γ ≥ 0`. -/
theorem forwardMCDensity_nonneg {n : ℕ} {γ T : ℝ}
    {P : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} {z : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hγ : 0 ≤ γ) (hP : 0 ≤ P z)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    0 ≤ forwardMCDensity n γ T P z ij := by
  rw [forwardMCDensity_eq_multiStencilTransitionProb]
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (multiStencilTransitionProb_nonneg n ij) hP) (pow_nonneg hγ n))
    (Real.exp_pos _).le

/-- Integrability of `forwardMCDensity` over `Set.univ ×ˢ fwSimplex n 0 T` for `L¹` density `P`. -/
theorem integrableOn_forwardMCDensity (n : ℕ) (γ T : ℝ)
    {P : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} (hP_int : Integrable P volume)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    IntegrableOn (fun p : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        forwardMCDensity n γ T P p.1 ij)
      (Set.univ ×ˢ fwSimplex n 0 T) volume := by
  have heq : (fun p : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        forwardMCDensity n γ T P p.1 ij) =
      fun p ↦ (multiStencilTransitionProb n ij * P p.1) * (γ ^ n * Real.exp (-γ * T)) := by
    ext p; rw [forwardMCDensity_eq_multiStencilTransitionProb]; ring
  rw [IntegrableOn, heq, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  exact (hP_int.const_mul (multiStencilTransitionProb n ij)).mul_prod
    (integrableOn_const (hs := (volume_fwSimplex_lt_top n 0 T).ne))

/-- Integrating `forwardMCDensity` over `Set.univ ×ˢ fwSimplex n 0 T` yields
`multiStencilTransitionProb n ij * (∫ z, P z) * poissonScatteringProb n γ T`. -/
theorem integral_fwSimplex_forwardMCDensity (n : ℕ) (γ T : ℝ)
    (P : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    (∫ p in Set.univ ×ˢ fwSimplex n 0 T, forwardMCDensity n γ T P p.1 ij) =
      multiStencilTransitionProb n ij * (∫ z, P z) * poissonScatteringProb n γ T := by
  have heq : (fun p : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        forwardMCDensity n γ T P p.1 ij) =
      fun p ↦ (multiStencilTransitionProb n ij * P p.1) * (γ ^ n * Real.exp (-γ * T)) := by
    ext p; rw [forwardMCDensity_eq_multiStencilTransitionProb]; ring
  rw [heq, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun z ↦ multiStencilTransitionProb n ij * P z)
      (fun _ ↦ γ ^ n * Real.exp (-γ * T)) Set.univ (fwSimplex n 0 T),
    setIntegral_univ, integral_const_mul, poissonScatteringProb_def]

/-- Total probability normalization across all scattering counts `n : ℕ`, stencil tuples `ij`,
forward simplex times `s ∈ fwSimplex n 0 T`, and initial states `z₀` when `∫ z, P z = 1` and
`0 ≤ T`. -/
theorem tsum_sum_integral_fwSimplex_forwardMCDensity (γ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {P : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ} (hP_one : ∫ z, P z = 1) :
    (∑' n : ℕ, ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        ∫ p in Set.univ ×ˢ fwSimplex n 0 T, forwardMCDensity n γ T P p.1 ij) = 1 := by
  have hterm : ∀ n : ℕ,
      (∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          ∫ p in Set.univ ×ˢ fwSimplex n 0 T, forwardMCDensity n γ T P p.1 ij) =
        poissonScatteringProb n γ T := fun n ↦ by
    simp_rw [integral_fwSimplex_forwardMCDensity, hP_one, mul_one, ← Finset.sum_mul,
      sum_multiStencilTransitionProb, one_mul]
  simp_rw [hterm]
  exact tsum_poissonScatteringProb γ hT

/-- Forward Monte Carlo estimator random variable `X_n` (Section 3.2, line 815):
`|α|^n (f_{w_0}(p, x) / P(p, x)) (∏_{k=1}^n sign(α_{i_k, j_k})) A(z_T(p, x, t, ij), T)`. -/
noncomputable def forwardMCEstimator (n : ℕ) (T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z_T : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → (Fin n → ℝ) →
      (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ℝ :=
  wignerStencilAbsSum ^ n * (fw₀ z / P z) *
    (∏ k : Fin n, stencilSign (ij k).1 (ij k).2) * A (z_T z t ij) T

/-- Unfolding equation for `forwardMCEstimator`. -/
theorem forwardMCEstimator_def (n : ℕ) (T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z_T : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → (Fin n → ℝ) →
      (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    forwardMCEstimator n T A P fw₀ z_T z t ij =
      wignerStencilAbsSum ^ n * (fw₀ z / P z) *
        (∏ k : Fin n, stencilSign (ij k).1 (ij k).2) * A (z_T z t ij) T := by rfl

/-- Forward Monte Carlo estimator `X_n` specialized to the concrete piecewise-Newtonian
forward scattered trajectory endpoint `fwScatteredTrajectory Φ ΔP ΔX z₀ s ij T`. -/
noncomputable def concreteForwardMCEstimator {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ) (n : ℕ) (T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (s : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ℝ :=
  forwardMCEstimator n T A P fw₀ (fun z s' ij' ↦ fwScatteredTrajectory Φ ΔP ΔX z s' ij' T) z₀ s ij

/-- Unfolding equation for `concreteForwardMCEstimator`. -/
theorem concreteForwardMCEstimator_def {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ) (n : ℕ) (T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (s : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    concreteForwardMCEstimator Φ ΔP ΔX n T A P fw₀ z₀ s ij =
      forwardMCEstimator n T A P fw₀
        (fun z s' ij' ↦ fwScatteredTrajectory Φ ΔP ΔX z s' ij' T) z₀ s ij := by rfl

/-- Pointwise unbiasedness of the forward Monte Carlo estimator: whenever `P(z) ≠ 0`, `P_{X_n} X_n`
equals the exact `n`-th forward resolvent integrand
`γ^n e^{-γ T} f_{w_0}(p, x) (∏_{k=1}^n α_{i_k, j_k}) A(z_T(p, x, t, ij), T)`. -/
theorem forwardMCDensity_mul_forwardMCEstimator (n : ℕ) (γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z_T : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → (Fin n → ℝ) →
      (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    {z : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hP : P z ≠ 0) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    forwardMCDensity n γ T P z ij *
        forwardMCEstimator n T A P fw₀ z_T z t ij =
      γ ^ n * Real.exp (-γ * T) * fw₀ z *
        (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
        A (z_T z t ij) T := by
  rw [forwardMCDensity_eq_multiStencilTransitionProb, forwardMCEstimator_def]
  have h1 : P z * (fw₀ z / P z) = fw₀ z := mul_div_cancel₀ (fw₀ z) hP
  calc
    multiStencilTransitionProb n ij * P z * γ ^ n * Real.exp (-γ * T) *
        (wignerStencilAbsSum ^ n * (fw₀ z / P z) *
          (∏ k : Fin n, stencilSign (ij k).1 (ij k).2) * A (z_T z t ij) T)
      = γ ^ n * Real.exp (-γ * T) * (P z * (fw₀ z / P z)) *
          (multiStencilTransitionProb n ij *
            (wignerStencilAbsSum ^ n * ∏ k : Fin n, stencilSign (ij k).1 (ij k).2)) *
          A (z_T z t ij) T := by ring
    _ = γ ^ n * Real.exp (-γ * T) * fw₀ z *
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
          A (z_T z t ij) T := by
        rw [h1, multiStencilTransitionProb_mul_weight]

/-- Summing `P_{X_n} X_n` over all `n`-step stencil index tuples recovers the exact discrete sum in
Eq. `\label{Anfw}`. -/
theorem sum_forwardMCDensity_mul_forwardMCEstimator (n : ℕ) (γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z_T : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → (Fin n → ℝ) →
      (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    {z : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hP : P z ≠ 0) (t : Fin n → ℝ) :
    ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        forwardMCDensity n γ T P z ij *
          forwardMCEstimator n T A P fw₀ z_T z t ij =
      γ ^ n * Real.exp (-γ * T) * fw₀ z *
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            A (z_T z t ij) T := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [forwardMCDensity_mul_forwardMCEstimator n γ T A P fw₀ z_T hP t ij, mul_assoc]

/-- Integral expectation identity for the forward Monte Carlo estimator with respect to any measure
`μ` supported where `P(z) ≠ 0`. -/
theorem integral_sum_forwardMCDensity_mul_forwardMCEstimator (n : ℕ) (γ T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z_T : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → (Fin n → ℝ) →
      (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (μ : Measure (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ)))
    (hsupp : ∀ᵐ p ∂μ, P p.1 ≠ 0) :
    (∫ p, (∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        forwardMCDensity n γ T P p.1 ij *
          forwardMCEstimator n T A P fw₀ z_T p.1 p.2 ij) ∂μ) =
      ∫ p, (γ ^ n * Real.exp (-γ * T) * fw₀ p.1 *
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            A (z_T p.1 p.2 ij) T) ∂μ :=
  integral_congr_ae (hsupp.mono fun _ hp ↦
    sum_forwardMCDensity_mul_forwardMCEstimator n γ T A P fw₀ z_T hp _)

private lemma continuous_singleScatterEquiv_symm_fw {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous
      (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) (i j : Fin 2 → ℤ) :
    Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      (singleScatterEquiv Φ ΔP ΔX q.1 i j).symm q.2) := by
  have hback : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow q.1 0 q.2) :=
    hflow.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have hshift : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      (phaseShiftEquiv ΔP ΔX i j).symm (Φ.flow q.1 0 q.2)) := by
    refine Continuous.prodMk (continuous_pi fun a ↦ ?_) (continuous_pi fun a ↦ ?_)
    · have ha : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (Φ.flow q.1 0 q.2).1 a) := (continuous_apply a).comp (continuous_fst.comp hback)
      refine (continuous_add.comp (ha.prodMk
        (continuous_const (y := (i a : ℝ) * (-ΔP))))).congr fun q ↦ ?_
      simp [phaseShiftEquiv_symm_apply, phaseShift1D_apply]
    · have ha : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
          (Φ.flow q.1 0 q.2).2 a) := (continuous_apply a).comp (continuous_snd.comp hback)
      refine (continuous_add.comp (ha.prodMk
        (continuous_const (y := (j a : ℝ) * (-ΔX))))).congr fun q ↦ ?_
      simp [phaseShiftEquiv_symm_apply, phaseShift1D_apply]
  have hfin : Continuous (fun q : ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦
      Φ.flow 0 q.1 ((phaseShiftEquiv ΔP ΔX i j).symm (Φ.flow q.1 0 q.2))) :=
    hflow.comp (continuous_const.prodMk (continuous_fst.prodMk hshift))
  exact hfin.congr fun q ↦ (singleScatterEquiv_symm_apply Φ ΔP ΔX q.1 i j q.2).symm

private lemma continuous_bwScatterChainEquiv_symm_fw {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous
      (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX : ℝ) :
    ∀ (k : ℕ) (pq : Fin k → (Fin 2 → ℤ) × (Fin 2 → ℤ)),
      Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin k → ℝ) ↦
        (bwScatterChainEquiv Φ ΔP ΔX q.2 pq).symm q.1)
  | 0, _ => continuous_fst.congr fun q ↦ by simp [bwScatterChainEquiv_zero]
  | r + 1, pq => by
    have hprev := continuous_bwScatterChainEquiv_symm_fw hflow ΔP ΔX r
      (fun j ↦ pq (Fin.castSucc j))
    have ht : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (r + 1) → ℝ) ↦
        q.2 (Fin.last r)) :=
      (continuous_apply (Fin.last r)).comp continuous_snd
    have hstep : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin (r + 1) → ℝ) ↦
        (singleScatterEquiv Φ ΔP ΔX (q.2 (Fin.last r))
          (pq (Fin.last r)).1 (pq (Fin.last r)).2).symm q.1) :=
      (continuous_singleScatterEquiv_symm_fw hflow ΔP ΔX
        (pq (Fin.last r)).1 (pq (Fin.last r)).2).comp (ht.prodMk continuous_fst)
    refine (hprev.comp (hstep.prodMk (continuous_pi fun j ↦
      (continuous_apply (Fin.castSucc j)).comp continuous_snd))).congr fun q ↦ ?_
    dsimp only [Function.comp_def]
    rw [bwScatterChainEquiv_succ, Equiv.symm_trans_apply]

private lemma continuous_scatteredFlowEquiv_symm_fw {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous
      (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX T : ℝ) (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      (scatteredFlowEquiv Φ ΔP ΔX T q.2 ij).symm q.1) := by
  have hfin : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
      Φ.flow T 0 ((bwScatterChainEquiv Φ ΔP ΔX q.2 ij).symm q.1)) :=
    hflow.comp (continuous_const.prodMk
      (continuous_const.prodMk (continuous_bwScatterChainEquiv_symm_fw hflow ΔP ΔX n ij)))
  exact hfin.congr fun q ↦ by
    rw [scatteredFlowEquiv_def, Equiv.symm_trans_apply, Φ.flowEquiv_symm_apply]

/-- **True Unbiasedness of the Forward Monte Carlo Estimator** (Section 3.2):
integrating `∑ ij, P_{X_n} X_n` over `Set.univ ×ˢ fwSimplex n 0 T` for `0 ≤ T`, jointly continuous
`Φ.flow`, bounded continuous `A (·) T`, `L¹` initial Wigner function `fw₀`, and a.e. nonzero
sampling density `P` equals `fwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n`. -/
theorem integral_fwSimplex_forwardMCDensity_mul_concrete
    {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous
      (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (ΔP ΔX γ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hfw₀_int : Integrable fw₀ volume)
    {C : ℝ} (hA_bd : ∀ z, |A z T| ≤ C) (hP : ∀ᵐ z ∂volume, P z ≠ 0) (n : ℕ) :
    (∫ p in Set.univ ×ˢ fwSimplex n 0 T,
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          forwardMCDensity n γ T P p.1 ij *
            concreteForwardMCEstimator Φ ΔP ΔX n T A P fw₀ p.1 p.2 ij) =
      fwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n := by
  let μ : Measure (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ)) :=
    (volume : Measure ((Fin 2 → ℝ) × (Fin 2 → ℝ))).prod (volume.restrict (fwSimplex n 0 T))
  have hμ_eq : (volume : Measure (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ))).restrict
      (Set.univ ×ˢ fwSimplex n 0 T) = μ := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hP_ae : ∀ᵐ p ∂μ, P p.1 ≠ 0 := Measure.quasiMeasurePreserving_fst.ae hP
  have hmem_ae : ∀ᵐ p ∂μ, p.2 ∈ fwSimplex n 0 T :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_fwSimplex n 0 T))
  have hrev_cont : Continuous (fun s : Fin n → ℝ ↦ fun l : Fin n ↦ s (Fin.rev l)) :=
    continuous_pi fun l ↦ continuous_apply (Fin.rev l)
  let S_obs : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) → ℝ := fun q ↦
    γ ^ n * Real.exp (-γ * T) * fw₀ q.1 *
      ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
          A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ q.2 (Fin.rev l))
            (fun l ↦ ij (Fin.rev l))).symm q.1) T
  let S_phase : (Fin n → ℝ) → ℝ := fun s ↦
    γ ^ n * Real.exp (-γ * T) *
      ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
        (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
          ∫ z₀, fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
            (fun l ↦ ij (Fin.rev l))).symm z₀) T
  have hfw_sur_eq : ∀ (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (s : Fin n → ℝ),
      s ∈ fwSimplex n 0 T →
      ∀ ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ),
        (scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
          (fun l ↦ ij (Fin.rev l))).symm z₀ =
          fwScatteredTrajectory Φ ΔP ΔX z₀ s ij T := fun z₀ s hs ij ↦ by
    have hmem := mem_fwSimplex_iff.mp hs
    have hanti : StrictAnti (fun l : Fin n ↦ s (Fin.rev l)) :=
      fun _ _ h ↦ hmem.2 (Fin.rev_lt_rev.mpr h)
    have hT' : ∀ l : Fin n, s (Fin.rev l) < T := fun l ↦ (hmem.1 (Fin.rev l)).2
    have hinv := fwScatteredTrajectory_horizon_eq_scatteredFlowEquiv_symm Φ ΔP ΔX T z₀
      hanti hT' (fun l ↦ ij (Fin.rev l))
    simpa [Fin.rev_rev] using hinv.symm
  have hcongr_obs : (∫ p in Set.univ ×ˢ fwSimplex n 0 T,
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          forwardMCDensity n γ T P p.1 ij *
            concreteForwardMCEstimator Φ ΔP ΔX n T A P fw₀ p.1 p.2 ij) =
      ∫ p, S_obs p ∂μ := by
    rw [hμ_eq]
    refine integral_congr_ae ?_
    filter_upwards [hP_ae, hmem_ae] with p hp hmem
    simp_rw [concreteForwardMCEstimator_def]
    rw [sum_forwardMCDensity_mul_forwardMCEstimator n γ T A P fw₀
      (fun z s' ij' ↦ fwScatteredTrajectory Φ ΔP ΔX z s' ij' T) hp p.2]
    dsimp only [S_obs]
    congr 1
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [hfw_sur_eq p.1 p.2 hmem ij]
  have hS_obs_int : Integrable S_obs μ := by
    have hpoint : S_obs = fun q ↦ γ ^ n * Real.exp (-γ * T) *
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            (fw₀ q.1 * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ q.2 (Fin.rev l))
              (fun l ↦ ij (Fin.rev l))).symm q.1) T) := by
      ext q; dsimp only [S_obs]; rw [mul_assoc (γ ^ n * Real.exp (-γ * T)), Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun ij _ ↦ by ring
    rw [hpoint]
    refine Integrable.const_mul (integrable_finsetSum _ fun ij _ ↦ ?_) _
    have hmap_cont : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ q.2 (Fin.rev l))
          (fun l ↦ ij (Fin.rev l))).symm q.1) T) :=
      hA_cont.comp ((continuous_scatteredFlowEquiv_symm_fw hflow ΔP ΔX T n
        (fun l ↦ ij (Fin.rev l))).comp (continuous_fst.prodMk (hrev_cont.comp continuous_snd)))
    have haesm : AEStronglyMeasurable
        (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
          fw₀ q.1 * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ q.2 (Fin.rev l))
            (fun l ↦ ij (Fin.rev l))).symm q.1) T) μ :=
      hfw₀_int.aestronglyMeasurable.comp_fst.mul hmap_cont.aestronglyMeasurable
    have hbound : Integrable (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        (max C 0 * ‖fw₀ q.1‖) * (1 : ℝ)) μ :=
      (hfw₀_int.norm.const_mul (max C 0)).mul_prod
        (integrableOn_const (hs := (volume_fwSimplex_lt_top n 0 T).ne))
    have hint_ij : Integrable (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        fw₀ q.1 * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ q.2 (Fin.rev l))
          (fun l ↦ ij (Fin.rev l))).symm q.1) T) μ := by
      refine hbound.mono' haesm (Filter.Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, mul_one, mul_comm |fw₀ q.1|]
      exact mul_le_mul ((hA_bd _).trans (le_max_left C 0)) le_rfl (abs_nonneg _)
        (le_max_right C 0)
    exact hint_ij.const_mul _
  have hphase_eq : ∀ s : Fin n → ℝ, (∫ z₀, S_obs (z₀, s)) = S_phase s := fun s ↦ by
    dsimp only [S_obs, S_phase]
    have hpt : (fun z₀ ↦ γ ^ n * Real.exp (-γ * T) * fw₀ z₀ *
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
            A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
              (fun l ↦ ij (Fin.rev l))).symm z₀) T) =
        fun z₀ ↦ γ ^ n * Real.exp (-γ * T) *
          ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
            (∏ k : Fin n, wignerStencilAlpha (ij k).1 (ij k).2) *
              (fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
                (fun l ↦ ij (Fin.rev l))).symm z₀) T) := by
      ext z₀; rw [mul_assoc (γ ^ n * Real.exp (-γ * T)), Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun ij _ ↦ by ring
    rw [hpt, integral_const_mul, integral_finsetSum]
    · congr 1; exact Finset.sum_congr rfl fun ij _ ↦ integral_const_mul _ _
    · intro ij _
      have hmap_cont : Continuous (fun z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
            (fun l ↦ ij (Fin.rev l))).symm z₀) T) :=
        hA_cont.comp ((continuous_scatteredFlowEquiv_symm_fw hflow ΔP ΔX T n
          (fun l ↦ ij (Fin.rev l))).comp (continuous_id.prodMk continuous_const))
      have hint_z : Integrable (fun z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          fw₀ z₀ * A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ s (Fin.rev l))
            (fun l ↦ ij (Fin.rev l))).symm z₀) T) volume := by
        refine (hfw₀_int.norm.const_mul (max C 0)).mono'
          (hfw₀_int.aestronglyMeasurable.mul hmap_cont.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun z₀ ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, mul_comm |fw₀ z₀|]
        exact mul_le_mul ((hA_bd _).trans (le_max_left C 0)) le_rfl (abs_nonneg _)
          (le_max_right C 0)
      exact hint_z.const_mul _
  have hS_phase_cont : Continuous S_phase := by
    dsimp only [S_phase]
    refine continuous_const.mul (continuous_finsetSum _ fun ij _ ↦ continuous_const.mul ?_)
    have hmap_cont : Continuous (fun q : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin n → ℝ) ↦
        A ((scatteredFlowEquiv Φ ΔP ΔX T (fun l ↦ q.2 (Fin.rev l))
          (fun l ↦ ij (Fin.rev l))).symm q.1) T) :=
      hA_cont.comp ((continuous_scatteredFlowEquiv_symm_fw hflow ΔP ΔX T n
        (fun l ↦ ij (Fin.rev l))).comp (continuous_fst.prodMk (hrev_cont.comp continuous_snd)))
    refine continuous_of_dominated (bound := fun z₀ ↦ max C 0 * ‖fw₀ z₀‖)
      (fun s ↦ hfw₀_int.aestronglyMeasurable.mul
        (hmap_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (fun s ↦ Filter.Eventually.of_forall fun z₀ ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm |fw₀ z₀|]
        exact mul_le_mul ((hA_bd _).trans (le_max_left C 0)) le_rfl (abs_nonneg _)
          (le_max_right C 0))
      (hfw₀_int.norm.const_mul (max C 0))
      (Filter.Eventually.of_forall fun z₀ ↦ continuous_const.mul
        (hmap_cont.comp (continuous_const.prodMk continuous_id)))
  have hfw_eq : ∀ s ∈ fwSimplex n 0 T,
      S_phase s = fwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n s := fun s hs ↦ by
    dsimp only [S_phase]
    rw [fwObservablePhaseSpaceIntegral_def]
    congr 1
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z₀ ↦ ?_)
    dsimp only
    rw [hfw_sur_eq z₀ s hs ij]
  calc
    (∫ p in Set.univ ×ˢ fwSimplex n 0 T,
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          forwardMCDensity n γ T P p.1 ij *
            concreteForwardMCEstimator Φ ΔP ΔX n T A P fw₀ p.1 p.2 ij)
      = ∫ p, S_obs p ∂μ := hcongr_obs
    _ = ∫ s in fwSimplex n 0 T, ∫ z₀, S_obs (z₀, s) := integral_prod_symm S_obs hS_obs_int
    _ = ∫ s in fwSimplex n 0 T, S_phase s := by
          refine integral_congr_ae (Filter.Eventually.of_forall hphase_eq)
    _ = iteratedFwTimeIntegralFrom n 0 T S_phase :=
          setIntegral_fwSimplex_eq_iteratedFwTimeIntegralFrom n hT S_phase hS_phase_cont
    _ = iteratedFwTimeIntegralFrom n 0 T
          (fwObservablePhaseSpaceIntegral Φ ΔP ΔX γ T A fw₀ n) := by
          rw [iteratedFwTimeIntegralFrom_eq_of_strictMono_fw n hT hfw_eq]
    _ = fwObservableResolventTerm Φ ΔP ΔX γ T A fw₀ n := by
          rw [fwObservableResolventTerm_def, iteratedFwTimeIntegral_def]
where
  iteratedFwTimeIntegralFrom_eq_of_strictMono_fw :
      ∀ (k : ℕ) {f g : (Fin k → ℝ) → ℝ} {a b : ℝ}, a ≤ b →
        (∀ s ∈ fwSimplex k a b, f s = g s) →
        iteratedFwTimeIntegralFrom k a b f = iteratedFwTimeIntegralFrom k a b g
    | 0, _, _, _, _, _, h => by
      rw [iteratedFwTimeIntegralFrom_zero, iteratedFwTimeIntegralFrom_zero]
      exact h Fin.elim0 (mem_fwSimplex_iff.mpr ⟨fun k ↦ Fin.elim0 k, fun i ↦ Fin.elim0 i⟩)
    | m + 1, f, g, a, b, hab, h => by
      rw [iteratedFwTimeIntegralFrom_succ, iteratedFwTimeIntegralFrom_succ,
        intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s₁ hs₁ ↦ ?_
      refine iteratedFwTimeIntegralFrom_eq_of_strictMono_fw m
        (f := fun σ ↦ f (Fin.cons s₁ σ)) (g := fun σ ↦ g (Fin.cons s₁ σ)) hs₁.2.le fun σ hσ ↦ ?_
      have hmem := mem_fwSimplex_iff.mp hσ
      refine h (Fin.cons s₁ σ) (mem_fwSimplex_iff.mpr ⟨fun k ↦ ?_, fun i j hij ↦ ?_⟩)
      · cases k using Fin.cases with
        | zero => exact hs₁
        | succ l => exact ⟨hs₁.1.trans (hmem.1 l).1, (hmem.1 l).2⟩
      · refine Fin.cases (fun j' h' ↦ ?_) (fun i' j' h' ↦ ?_) i j hij
        · cases j' using Fin.cases with
          | zero => exact (lt_irrefl 0 h').elim
          | succ l => simpa using (hmem.1 l).1
        · cases j' using Fin.cases with
          | zero => exact (Fin.not_lt_zero _ h').elim
          | succ l => simpa using hmem.2 (Fin.succ_lt_succ_iff.mp h')

/-- **Backward–Forward Monte Carlo Unbiasedness Equivalence**: the backward Monte Carlo
expectation over `Set.univ ×ˢ bwSimplex n 0 T` and the forward Monte Carlo expectation over
`Set.univ ×ˢ fwSimplex n 0 T` agree identically for every `n : ℕ`. -/
theorem integral_backwardMCDensity_mul_concrete_eq_forward
    {m : ℝ} {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {Φ : NewtonianPhaseFlow m F}
    (hflow : Continuous
      (fun p : ℝ × ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) ↦ Φ.flow p.1 p.2.1 p.2.2))
    (hΦ : IsVolumePreservingFlow Φ) (ΔP ΔX γ : ℝ) {T : ℝ} (hT : 0 < T)
    {A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ}
    {P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ}
    (hA_cont : Continuous (fun z ↦ A z T)) (hfw₀_cont : Continuous fw₀)
    (hfw₀_int : Integrable fw₀ volume) {C : ℝ} (hA_bd : ∀ z, |A z T| ≤ C)
    (hP : ∀ᵐ z ∂volume, P z ≠ 0) (n : ℕ) :
    (∫ p in Set.univ ×ˢ bwSimplex n 0 T,
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          backwardMCDensity n P T p.1 p.2 ij *
            concreteBackwardMCEstimator Φ ΔP ΔX n γ T A P fw₀ p.1 p.2 ij) =
      ∫ p in Set.univ ×ˢ fwSimplex n 0 T,
        ∑ ij ∈ Fintype.piFinset (fun _ : Fin n ↦ stencilPairs),
          forwardMCDensity n γ T P p.1 ij *
            concreteForwardMCEstimator Φ ΔP ΔX n T A P fw₀ p.1 p.2 ij := by
  rw [integral_bwSimplex_backwardMCDensity_mul_concrete
      hflow hΦ ΔP ΔX γ hT hA_cont hfw₀_cont hfw₀_int hA_bd hP n,
    bwObservableResolventTerm_eq_fwObservableResolventTerm
      hflow hΦ ΔP ΔX γ hT.le hA_cont hfw₀_int hA_bd n,
    integral_fwSimplex_forwardMCDensity_mul_concrete
      hflow ΔP ΔX γ hT.le hA_cont hfw₀_int hA_bd hP n]

/-- Cumulative particle weight `s` updated in Algorithm 3.2 Step 5 (`s ← s · |α| sign(α_{i, j})`)
across `n` scattering events starting from `s = 1`. -/
noncomputable def algoFWWeight (n : ℕ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ℝ :=
  ∏ k : Fin n, (wignerStencilAbsSum * stencilSign (ij k).1 (ij k).2)

/-- Unfolding equation for `algoFWWeight`. -/
theorem algoFWWeight_def (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    algoFWWeight n ij =
      ∏ k : Fin n, (wignerStencilAbsSum * stencilSign (ij k).1 (ij k).2) := by rfl

/-- Factorization of the Algorithm 3.2 particle weight into
`|α|^n ∏_{k=1}^n sign(α_{i_k, j_k})`. -/
theorem algoFWWeight_eq (n : ℕ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    algoFWWeight n ij =
      wignerStencilAbsSum ^ n * ∏ k : Fin n, stencilSign (ij k).1 (ij k).2 := by
  rw [algoFWWeight_def]
  simp [Finset.prod_mul_distrib]

/-- Iterative state trace `(s, (p, x), t_cur)` of Steps 4–5 of Algorithm 3.2 and Figure 4:
starting from `(1, z₀, 0)`, each step
follows `fwFlow` from `t_cur` to `s_k`, updates `s ← s · |α| sign(α_{i_k, j_k})`, and shifts
`(p, x)` by `(-i_k ΔP, -j_k ΔX)`. -/
noncomputable def algoFWChainStep {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ) (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    {n : ℕ} → (Fin n → ℝ) → (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) →
      ℝ × ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ
  | 0, _, _ => (1, z₀, 0)
  | k + 1, s, ij =>
    let st := algoFWChainStep Φ ΔP ΔX z₀
      (fun j : Fin k ↦ s (Fin.castSucc j)) (fun j : Fin k ↦ ij (Fin.castSucc j))
    let z_mid := fwFlow Φ (s (Fin.last k)) st.2.1.1 st.2.1.2 st.2.2
    let s_next := st.1 *
      (wignerStencilAbsSum * stencilSign (ij (Fin.last k)).1 (ij (Fin.last k)).2)
    let z_next :=
      (phaseShift1D (-ΔP) z_mid.1 (ij (Fin.last k)).1,
       phaseShift1D (-ΔX) z_mid.2 (ij (Fin.last k)).2)
    (s_next, z_next, s (Fin.last k))

/-- Final phase-space point `(p_n'(T), x_n'(T))` produced by Algorithm 3.2 Step 6 after following
the trajectory forward from `t_n` to `T`. -/
noncomputable def algoFWTrajectoryFinal {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ) (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    {n : ℕ} (s : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  let st := algoFWChainStep Φ ΔP ΔX z₀ s ij
  fwFlow Φ T st.2.1.1 st.2.1.2 st.2.2

/-- The cumulative weight tracked by `algoFWChainStep` equals `algoFWWeight`. -/
theorem algoFWChainStep_fst_eq_algoFWWeight {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ) (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    ∀ (n : ℕ) (s : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)),
      (algoFWChainStep Φ ΔP ΔX z₀ s ij).1 = algoFWWeight n ij
  | 0, _, _ => by simp [algoFWChainStep, algoFWWeight]
  | k + 1, s, ij => by
    dsimp only [algoFWChainStep]
    rw [algoFWChainStep_fst_eq_algoFWWeight Φ ΔP ΔX z₀ k, algoFWWeight_def, algoFWWeight_def,
      Fin.prod_univ_castSucc]

private lemma algoFWChainStep_snd_invariant {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX : ℝ) (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    ∀ (n : ℕ) (s : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)),
      StrictMono s → (∀ i : Fin n, 0 < s i) →
      ∀ t' : ℝ, (∀ i : Fin n, s i < t') →
        fwFlow Φ t' (algoFWChainStep Φ ΔP ΔX z₀ s ij).2.1.1
          (algoFWChainStep Φ ΔP ΔX z₀ s ij).2.1.2
          (algoFWChainStep Φ ΔP ΔX z₀ s ij).2.2 =
          fwScatteredTrajectory Φ ΔP ΔX z₀ s ij t'
  | 0, _, _, _, _, t', _ => by simp [algoFWChainStep]
  | k + 1, s, ij, hmono, hpos, t', ht' => by
    have hmono_pre : StrictMono (fun j : Fin k ↦ s (Fin.castSucc j)) :=
      fun _ _ h ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr h)
    have hpos_pre : ∀ j : Fin k, 0 < s (Fin.castSucc j) :=
      fun j ↦ hpos (Fin.castSucc j)
    have hprev_lt : ∀ j : Fin k, s (Fin.castSucc j) < s (Fin.last k) :=
      fun j ↦ hmono (Fin.castSucc_lt_last j)
    have hih := algoFWChainStep_snd_invariant Φ ΔP ΔX z₀ k
      (fun j ↦ s (Fin.castSucc j)) (fun j ↦ ij (Fin.castSucc j)) hmono_pre hpos_pre
      (s (Fin.last k)) hprev_lt
    dsimp only [algoFWChainStep]
    rw [hih, fwScatteredTrajectory_succ_of_gt Φ ΔP ΔX z₀ s ij (ht' (Fin.last k))]

/-- For any forward time sample `s` with `0 < s i < T` and `StrictMono s` (in particular for
`s ∈ fwSimplex n 0 T`), Algorithm 3.2 Steps 4–6 end at
`fwScatteredTrajectory Φ ΔP ΔX z₀ s ij T`. -/
theorem algoFWTrajectoryFinal_eq_fwScatteredTrajectory {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ) (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    {n : ℕ} (s : Fin n → ℝ) (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ))
    (hmono : StrictMono s) (hpos : ∀ i : Fin n, 0 < s i) (hT : ∀ i : Fin n, s i < T) :
    algoFWTrajectoryFinal Φ ΔP ΔX T z₀ s ij =
      fwScatteredTrajectory Φ ΔP ΔX z₀ s ij T :=
  algoFWChainStep_snd_invariant Φ ΔP ΔX z₀ n s ij hmono hpos T hT

/-- Algorithm 3.2 Step 7 identity: the single-trajectory contribution
`s A(p_n'(T), x_n'(T), T) f_{w_0}(p_0, x_0) / P(p_0, x_0)` equals `forwardMCEstimator`. -/
theorem algoFWStep7_eq_forwardMCEstimator (n : ℕ) (T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z_T : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → (Fin n → ℝ) →
      (Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) → ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (t : Fin n → ℝ)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    algoFWWeight n ij * A (z_T z t ij) T * (fw₀ z / P z) =
      forwardMCEstimator n T A P fw₀ z_T z t ij := by
  rw [algoFWWeight_eq, forwardMCEstimator_def]; ring

/-- End-to-end Algorithm 3.2 Step 7 identity connecting `algoFWChainStep` and
`algoFWTrajectoryFinal` directly to `concreteForwardMCEstimator` on `fwSimplex n 0 T`. -/
theorem algoFWStep7_concrete_eq {m : ℝ}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (Φ : NewtonianPhaseFlow m F) (ΔP ΔX T : ℝ)
    (A : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ → ℝ)
    (P fw₀ : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) → ℝ)
    (z₀ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) {n : ℕ} {s : Fin n → ℝ} (hs : s ∈ fwSimplex n 0 T)
    (ij : Fin n → (Fin 2 → ℤ) × (Fin 2 → ℤ)) :
    (algoFWChainStep Φ ΔP ΔX z₀ s ij).1 *
        A (algoFWTrajectoryFinal Φ ΔP ΔX T z₀ s ij) T * (fw₀ z₀ / P z₀) =
      concreteForwardMCEstimator Φ ΔP ΔX n T A P fw₀ z₀ s ij := by
  have hmem := mem_fwSimplex_iff.mp hs
  rw [algoFWChainStep_fst_eq_algoFWWeight,
    algoFWTrajectoryFinal_eq_fwScatteredTrajectory Φ ΔP ΔX T z₀ s ij hmem.2
      (fun k ↦ (hmem.1 k).1) (fun k ↦ (hmem.1 k).2),
    concreteForwardMCEstimator_def]
  exact algoFWStep7_eq_forwardMCEstimator n T A P fw₀
    (fun z s' ij' ↦ fwScatteredTrajectory Φ ΔP ΔX z s' ij' T) z₀ s ij

/-- Algorithm 3.2 Step 9 return estimator `A / M`. -/
noncomputable def algoFWReturn (M : ℕ) (A_sum : ℝ) : ℝ :=
  A_sum / (M : ℝ)

theorem algoFWReturn_def (M : ℕ) (A_sum : ℝ) :
    algoFWReturn M A_sum = A_sum / (M : ℝ) := by rfl

/-- Unbiasedness of Algorithm 3.2 Step 9 across `M > 0` sample trajectories. -/
theorem algoFWReturn_eq_of_mul {M : ℕ} (hM : M ≠ 0) (A_sum An_total : ℝ)
    (hA : A_sum = (M : ℝ) * An_total) :
    algoFWReturn M A_sum = An_total := by
  rw [algoFWReturn_def, hA, mul_div_cancel_left₀ An_total (Nat.cast_ne_zero.mpr hM)]

end ForwardMonteCarlo

end Papers.arxiv_2310_08376
