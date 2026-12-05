module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lixiang Yang, "On Polymer Statistical
   Mechanics: From Gaussian Distribution to Maxwell-Boltzmann Distribution to Fermi-Dirac
   Distribution", arXiv:2308.11482 (v1), https://arxiv.org/abs/2308.11482. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Central Limit Theorem, Temperature-Dependent Gaussians, and Mixed Bayes Rule

Formalizes the Central Limit Theorem for i.i.d. monomer displacements, the transition from
temperature-dependent Gaussian chain densities to the 1D Cartesian Maxwell-Boltzmann velocity
density (with the 1D equipartition theorem), and the measure-theoretic Mixed Bayes Rule
for a discrete random variable coupled to a conditionally continuous real random variable.

## Main declarations

* `Papers.«arxiv-2308.11482».standardizedMonomerSum`: standardized sum
  `Z_n = (∑ i ∈ range n, X i - n * ν) / (√n * σ)` for monomer displacements.
* `Papers.«arxiv-2308.11482».tendstoInDistribution_standardizedMonomerSum` and
  `Papers.«arxiv-2308.11482».tendsto_cdf_standardizedMonomerSum`: convergence in distribution
  and pointwise CDF convergence of `Z_n` to `gaussianReal 0 1`, alongside the counterexample
  `cltLiteralRandomVarTypo_ne_cdf` for the literal equation `Z_n = lim_{n → ∞} P(Z_n ≤ z)`.
* `Papers.«arxiv-2308.11482».tempGaussianPDF` and `Papers.«arxiv-2308.11482».maxwellBoltzmann1DPDF`:
  temperature-dependent Gaussian density `G(x)` and 1D Maxwell-Boltzmann velocity density,
  linked via `tempGaussianPDF_zero_mean_eq_maxwellBoltzmann1DPDF`,
  `tendsto_tempGaussianPDF_zero_mean`, and `equipartition_kineticEnergy_1D`.
* `Papers.«arxiv-2308.11482».mixedBayes_smallInterval_limit` and
  `Papers.«arxiv-2308.11482».additive_cond_withDensity`: small-interval limit derivation of Mixed
  Bayes Rule `P(K = k | y ≤ Y ≤ y + δ) → P_K(k) f_{Y|K}(y|k) / f_Y(y)` as `δ → 0⁺`, including
  the additive noise model `Y = K + S`.

## Source correspondence

* `shang_dft.tex` (`arXiv:2308.11482v1`), Section 3: Eqs. (3.5)–(3.7), and the equipartition
  transition.
* `shang_dft.tex` (`arXiv:2308.11482v1`), Appendix A: Eqs. (A.1)–(A.7), and the unnumbered
  total-probability expansion following Eq. (A.7).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2308_11482

/-! ### Central Limit Theorem for i.i.d. Monomer Displacements -/

/-- Standardized sum `Z_n = (∑ i ∈ Finset.range n, X i ω - n * ν) / (√n * σ)` of `n` monomer
displacements with mean `ν` and standard deviation `σ`. -/
@[expose] def standardizedMonomerSum {Ω : Type*} (X : ℕ → Ω → ℝ) (ν σ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ((∑ i ∈ Finset.range n, X i ω) - (n : ℝ) * ν) / (Real.sqrt n * σ)

theorem standardizedMonomerSum_def {Ω : Type*} (X : ℕ → Ω → ℝ) (ν σ : ℝ) (n : ℕ) (ω : Ω) :
    standardizedMonomerSum X ν σ n ω =
      ((∑ i ∈ Finset.range n, X i ω) - (n : ℝ) * ν) / (Real.sqrt n * σ) :=
  rfl

/-- **Central Limit Theorem for monomer displacements**: for an i.i.d. sequence
`X : ℕ → Ω → ℝ` in `L²(P)` with mean `ν` and positive variance `σ ^ 2 > 0`, the standardized
chain displacement `standardizedMonomerSum X ν σ n` converges in distribution to any standard
Gaussian random variable `Z` (`HasLaw Z (gaussianReal 0 1) P'`). -/
theorem tendstoInDistribution_standardizedMonomerSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {ν σ : ℝ}
    (hσ : 0 < σ) (hX0 : MemLp (X 0) 2 P) (hmean : ∫ ω, X 0 ω ∂P = ν)
    (hvar : ∫ ω, (X 0 ω - ν) ^ 2 ∂P = σ ^ 2) (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution (standardizedMonomerSum X ν σ) atTop Z (fun _ ↦ P) P' := by
  let Y : ℕ → Ω → ℝ := fun j ω ↦ (X j ω - ν) / σ
  let c : ℕ → ℕ → ℝ := fun n _ ↦ (Real.sqrt n)⁻¹
  have hY_meas : Measurable (fun x : ℝ ↦ (x - ν) / σ) := by fun_prop
  have hY_mean : ∫ ω, Y 0 ω ∂P = 0 := by
    simp only [Y, div_eq_inv_mul, MeasureTheory.integral_const_mul]
    rw [MeasureTheory.integral_sub (hX0.integrable one_le_two) (integrable_const ν), hmean,
      MeasureTheory.integral_const]
    simp
  have hY_sq : ∫ ω, Y 0 ω ^ 2 ∂P = 1 := by
    have hrew : (fun ω ↦ Y 0 ω ^ 2) = fun ω ↦ (σ ^ 2)⁻¹ * (X 0 ω - ν) ^ 2 := by
      ext ω; simp only [Y]; field_simp
    rw [hrew, MeasureTheory.integral_const_mul, hvar, inv_mul_cancel₀ (pow_ne_zero 2 hσ.ne')]
  have hY_indep : iIndepFun Y P := hindep.comp (fun _ x ↦ (x - ν) / σ) (fun _ ↦ hY_meas)
  have hY_ident : ∀ j, IdentDistrib (Y j) (Y 0) P P := fun j ↦ (hident j).comp hY_meas
  have hc_sq :
      Tendsto (fun n : ℕ ↦ ∑ _j ∈ Finset.range n, c n _j ^ 2) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    have hev : ∀ᶠ n : ℕ in atTop, (∑ _j ∈ Finset.range n, c n _j ^ 2) = 1 := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [c, Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg n)]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ j < n, |c n j| ≤ ε := by
    intro ε hε
    have ht : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [(tendsto_order.mp ht).2 ε hε] with n hn j _
    have hnonneg : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    simpa only [c, abs_of_nonneg hnonneg] using hn.le
  have hclt := ProbabilityTheory.tendstoInDistribution_sum_mul_of_identDistrib
    hY_mean hY_sq hY_indep hY_ident hc_sq hc_max hZ
  have hfun_eq :
      (fun n ω ↦ ∑ j ∈ Finset.range n, c n j * Y j ω) = standardizedMonomerSum X ν σ := by
    ext n ω
    simp only [c, Y, standardizedMonomerSum_def, ← Finset.mul_sum, div_eq_mul_inv,
      ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rwa [hfun_eq] at hclt

/-- Pointwise cumulative distribution function convergence in the Central Limit Theorem:
for every `z : ℝ`, `P.real {ω | standardizedMonomerSum X ν σ n ω ≤ z}` converges to
`(gaussianReal 0 1).real (Set.Iic z)`. -/
theorem tendsto_cdf_standardizedMonomerSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {ν σ : ℝ}
    (hσ : 0 < σ) (hX0 : MemLp (X 0) 2 P) (hmean : ∫ ω, X 0 ω ∂P = ν)
    (hvar : ∫ ω, (X 0 ω - ν) ^ 2 ∂P = σ ^ 2) (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (z : ℝ) :
    Tendsto (fun n ↦ P.real {ω | standardizedMonomerSum X ν σ n ω ≤ z})
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic z))) := by
  have hlaw : HasLaw id (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hmeas_sum : ∀ n : ℕ, AEMeasurable (standardizedMonomerSum X ν σ n) P := fun n ↦ by
    unfold standardizedMonomerSum
    have hsum : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P :=
      Finset.aemeasurable_fun_sum (Finset.range n) fun i _ ↦ (hident i).aemeasurable_fst
    exact (hsum.sub aemeasurable_const).div aemeasurable_const
  have hconv :=
    (ProbabilityTheory.tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
      (m := 0) (hv := one_ne_zero) hmeas_sum hlaw).mp
      (tendstoInDistribution_standardizedMonomerSum hσ hX0 hmean hvar hindep hident hlaw)
  simp_rw [ProbabilityTheory.cdf_eq_real] at hconv
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hconv ε hε] with n hn
  rw [Real.dist_eq] at hn ⊢
  have habs_nonneg :
      0 ≤ sSup (Set.range fun x : ℝ ↦
        |P.real {ω | standardizedMonomerSum X ν σ n ω ≤ x} -
          (gaussianReal 0 1).real (Set.Iic x)|) :=
    Real.sSup_nonneg <| Set.forall_mem_range.mpr fun _ ↦ abs_nonneg _
  rw [sub_zero, abs_of_nonneg habs_nonneg] at hn
  have hbnd : BddAbove (Set.range fun x : ℝ ↦
      |P.real {ω | standardizedMonomerSum X ν σ n ω ≤ x} -
        (gaussianReal 0 1).real (Set.Iic x)|) := by
    refine ⟨2, Set.forall_mem_range.mpr fun x ↦ ?_⟩
    have h1 : P.real {ω | standardizedMonomerSum X ν σ n ω ≤ x} ≤ 1 := by
      rw [Measure.real, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have h2 : (gaussianReal 0 1).real (Set.Iic x) ≤ 1 := by
      rw [Measure.real, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have h1' : 0 ≤ P.real {ω | standardizedMonomerSum X ν σ n ω ≤ x} := measureReal_nonneg
    have h2' : 0 ≤ (gaussianReal 0 1).real (Set.Iic x) := measureReal_nonneg
    rw [abs_le]; constructor <;> linarith
  exact (le_csSup hbnd (Set.mem_range_self z)).trans_lt hn

/-- Counterexample for the literal equation `Z_n = lim_{n → ∞} P(Z_n ≤ z)` in `shang_dft.tex`:
the standardized sum `Z_1 = standardizedMonomerSum (fun _ ω ↦ ω) 0 1 1` on the Rademacher
probability space `(ℝ, TauCeti.Probability.rademacherMeasure)` (zero mean, unit variance)
cannot equal any deterministic scalar `c : ℝ` almost surely. -/
theorem cltLiteralRandomVarTypo_ne_cdf (c : ℝ) :
    ¬ (∀ᵐ ω ∂TauCeti.Probability.rademacherMeasure,
      standardizedMonomerSum (fun _ ω ↦ ω) 0 1 1 ω = c) := by
  intro h
  have hsum : ∀ ω : ℝ, standardizedMonomerSum (fun _ ω ↦ ω) 0 1 1 ω = ω := fun ω ↦ by
    simp only [standardizedMonomerSum_def, Finset.sum_range_one, Nat.cast_one, mul_zero,
      sub_zero, Real.sqrt_one, mul_one, div_one]
  have hae : ∀ᵐ ω ∂TauCeti.Probability.rademacherMeasure, ω = c :=
    h.mono fun ω hω ↦ (hsum ω).symm.trans hω
  have hnull : TauCeti.Probability.rademacherMeasure {ω : ℝ | ω ≠ c} = 0 := ae_iff.mp hae
  have hpos : TauCeti.Probability.rademacherMeasure.real {(1 : ℝ)} = 1 / 2 := by
    rw [Measure.real, TauCeti.Probability.rademacherMeasure_singleton]
    simp
  have hneg : TauCeti.Probability.rademacherMeasure.real {(-1 : ℝ)} = 1 / 2 := by
    rw [Measure.real, TauCeti.Probability.rademacherMeasure_singleton]
    simp
  by_cases hc : c = 1
  · have hsub : {(-1 : ℝ)} ⊆ {ω : ℝ | ω ≠ c} :=
      Set.singleton_subset_iff.mpr fun h1 ↦ by linarith
    have hzero : TauCeti.Probability.rademacherMeasure {(-1 : ℝ)} = 0 :=
      measure_mono_null hsub hnull
    rw [Measure.real, hzero, ENNReal.toReal_zero] at hneg
    norm_num at hneg
  · have hsub : {(1 : ℝ)} ⊆ {ω : ℝ | ω ≠ c} :=
      Set.singleton_subset_iff.mpr fun h1 ↦ hc h1.symm
    have hzero : TauCeti.Probability.rademacherMeasure {(1 : ℝ)} = 0 :=
      measure_mono_null hsub hnull
    rw [Measure.real, hzero, ENNReal.toReal_zero] at hpos
    norm_num at hpos

/-! ### Temperature-Dependent Gaussian and 1D Maxwell-Boltzmann Distributions -/

/-- Temperature-dependent Gaussian probability density
`G(x) = √(k₀ / (2 * π * k_B * T)) * exp (-k₀ / (2 * k_B * T) * (x - νBar) ^ 2)`
for a polymer chain with average drift `νBar`, effective spring constant `k₀`, Boltzmann
constant `k_B`, and absolute temperature `T`. -/
@[expose] def tempGaussianPDF (νBar k₀ k_B T x : ℝ) : ℝ :=
  Real.sqrt (k₀ / (2 * Real.pi * k_B * T)) *
    Real.exp (-k₀ / (2 * k_B * T) * (x - νBar) ^ 2)

theorem tempGaussianPDF_def (νBar k₀ k_B T x : ℝ) :
    tempGaussianPDF νBar k₀ k_B T x =
      Real.sqrt (k₀ / (2 * Real.pi * k_B * T)) *
        Real.exp (-k₀ / (2 * k_B * T) * (x - νBar) ^ 2) :=
  rfl

/-- Thermal variance `max (k_B * T / k₀) 0` as a nonnegative real `ℝ≥0`. -/
@[expose] def tempVarianceNNReal (k₀ k_B T : ℝ) : ℝ≥0 :=
  ⟨max (k_B * T / k₀) 0, le_max_right _ _⟩

theorem tempVarianceNNReal_coe_of_pos {k₀ k_B T : ℝ} (hk₀ : 0 < k₀) (hkB : 0 < k_B) (hT : 0 < T) :
    (tempVarianceNNReal k₀ k_B T : ℝ) = k_B * T / k₀ :=
  max_eq_left (by positivity)

lemma tempVarianceNNReal_ne_zero {k₀ k_B T : ℝ} (hk₀ : 0 < k₀) (hkB : 0 < k_B) (hT : 0 < T) :
    tempVarianceNNReal k₀ k_B T ≠ 0 := by
  intro h
  have hcoe : (tempVarianceNNReal k₀ k_B T : ℝ) = 0 := congrArg NNReal.toReal h
  rw [tempVarianceNNReal_coe_of_pos hk₀ hkB hT] at hcoe
  have hpos : 0 < k_B * T / k₀ := by positivity
  linarith

/-- Pointwise identification of `tempGaussianPDF` with Mathlib's `gaussianPDFReal`. -/
theorem tempGaussianPDF_eq_gaussianPDFReal {k₀ k_B T : ℝ} (hk₀ : 0 < k₀) (hkB : 0 < k_B)
    (hT : 0 < T) (νBar x : ℝ) :
    tempGaussianPDF νBar k₀ k_B T x =
      ProbabilityTheory.gaussianPDFReal νBar (tempVarianceNNReal k₀ k_B T) x := by
  rw [tempGaussianPDF_def, ProbabilityTheory.gaussianPDFReal_def,
    tempVarianceNNReal_coe_of_pos hk₀ hkB hT]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt :
      Real.sqrt (k₀ / (2 * Real.pi * k_B * T)) =
        (Real.sqrt (2 * Real.pi * (k_B * T / k₀)))⁻¹ := by
    rw [← Real.sqrt_inv]
    congr 1
    field_simp
  have hexp :
      -k₀ / (2 * k_B * T) * (x - νBar) ^ 2 = -(x - νBar) ^ 2 / (2 * (k_B * T / k₀)) := by
    field_simp
  rw [hsqrt, hexp]

/-- Positivity of the temperature-dependent Gaussian density for positive parameters. -/
theorem tempGaussianPDF_pos {k₀ k_B T : ℝ} (hk₀ : 0 < k₀) (hkB : 0 < k_B) (hT : 0 < T)
    (νBar x : ℝ) :
    0 < tempGaussianPDF νBar k₀ k_B T x := by
  rw [tempGaussianPDF_eq_gaussianPDFReal hk₀ hkB hT]
  exact ProbabilityTheory.gaussianPDFReal_pos νBar _ x (tempVarianceNNReal_ne_zero hk₀ hkB hT)

/-- Unit total integral of the temperature-dependent Gaussian density. -/
theorem integral_tempGaussianPDF_eq_one {k₀ k_B T : ℝ} (hk₀ : 0 < k₀) (hkB : 0 < k_B)
    (hT : 0 < T) (νBar : ℝ) :
    ∫ x : ℝ, tempGaussianPDF νBar k₀ k_B T x = 1 := by
  simp_rw [tempGaussianPDF_eq_gaussianPDFReal hk₀ hkB hT]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one νBar
    (tempVarianceNNReal_ne_zero hk₀ hkB hT)

/-- One-dimensional Cartesian Maxwell-Boltzmann velocity probability density
`G_MB(v_x) = √(m / (2 * π * k_B * T)) * exp (-m * v_x ^ 2 / (2 * k_B * T))`. -/
@[expose] def maxwellBoltzmann1DPDF (m k_B T v_x : ℝ) : ℝ :=
  Real.sqrt (m / (2 * Real.pi * k_B * T)) * Real.exp (-m * v_x ^ 2 / (2 * k_B * T))

theorem maxwellBoltzmann1DPDF_def (m k_B T v_x : ℝ) :
    maxwellBoltzmann1DPDF m k_B T v_x =
      Real.sqrt (m / (2 * Real.pi * k_B * T)) * Real.exp (-m * v_x ^ 2 / (2 * k_B * T)) :=
  rfl

/-- At zero average drift `νBar = 0` with `k₀ = m` and `x = v_x`, `tempGaussianPDF` equals the
1D Cartesian Maxwell-Boltzmann velocity density. -/
theorem tempGaussianPDF_zero_mean_eq_maxwellBoltzmann1DPDF (m k_B T v_x : ℝ) :
    tempGaussianPDF 0 m k_B T v_x = maxwellBoltzmann1DPDF m k_B T v_x := by
  rw [tempGaussianPDF_def, maxwellBoltzmann1DPDF_def, sub_zero]
  ring_nf

/-- Continuity in the zero-drift limit `νBar → 0`: `tempGaussianPDF νBar m k_B T v_x` converges
to `maxwellBoltzmann1DPDF m k_B T v_x`. -/
theorem tendsto_tempGaussianPDF_zero_mean (m k_B T v_x : ℝ) :
    Tendsto (fun νBar : ℝ ↦ tempGaussianPDF νBar m k_B T v_x) (𝓝 0)
      (𝓝 (maxwellBoltzmann1DPDF m k_B T v_x)) := by
  rw [← tempGaussianPDF_zero_mean_eq_maxwellBoltzmann1DPDF]
  have hcont : Continuous (fun νBar : ℝ ↦ tempGaussianPDF νBar m k_B T v_x) := by
    unfold tempGaussianPDF
    fun_prop
  exact hcont.tendsto 0

/-- One-dimensional equipartition theorem: under the Maxwell-Boltzmann velocity law
`gaussianReal 0 (tempVarianceNNReal m k_B T)`, the mean translational kinetic energy
`∫ v_x, (1 / 2) * m * v_x ^ 2` equals `(1 / 2) * k_B * T`. -/
theorem equipartition_kineticEnergy_1D {m k_B T : ℝ} (hm : 0 < m) (hkB : 0 < k_B) (hT : 0 < T) :
    ∫ v_x : ℝ, (1 / 2 : ℝ) * m * v_x ^ 2 ∂(gaussianReal 0 (tempVarianceNNReal m k_B T)) =
      (1 / 2 : ℝ) * k_B * T := by
  rw [MeasureTheory.integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal,
    tempVarianceNNReal_coe_of_pos hm hkB hT]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  field_simp [hm.ne']

/-! ### Measure-Theoretic Mixed Bayes Rule -/

/-- Small-interval density limit: if `ν = volume.withDensity (fun t ↦ ENNReal.ofReal (g t))`
for a measurable nonnegative function `g : ℝ → ℝ` that is continuous at `y` and integrable on
`Set.Icc y (y + 1)`, then `ν.real (Set.Icc y (y + δ)) / δ → g y` as `δ → 0⁺`. -/
theorem tendsto_measureReal_Icc_div_of_withDensity {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_nonneg : ∀ t, 0 ≤ g t) {y : ℝ} (hg_cont : ContinuousAt g y)
    (hg_int : IntegrableOn g (Set.Icc y (y + 1)) volume) :
    Tendsto (fun δ : ℝ ↦
        (volume.withDensity (fun t ↦ ENNReal.ofReal (g t))).real (Set.Icc y (y + δ)) / δ)
      (𝓝[>] 0) (𝓝 (g y)) := by
  have hderiv : HasDerivAt (fun u : ℝ ↦ ∫ t in y..u, g t) (g y) y := by
    refine intervalIntegral.integral_hasDerivAt_right ?_
      hg_meas.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le le_rfl]
    exact hg_int.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by linarith)))
  have hslope :
      Tendsto (fun δ : ℝ ↦ (∫ t in y..(y + δ), g t) / δ) (𝓝[>] 0) (𝓝 (g y)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hderiv
    have hcomp : Tendsto (fun δ : ℝ ↦ y + δ) (𝓝[>] 0) (𝓝[≠] y) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun δ : ℝ ↦ y + δ) (𝓝 (0 : ℝ)) (𝓝 y) := by
          simpa using (continuous_const_add y).tendsto 0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        simp [hδ.ne']
    refine (h1.comp hcomp).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left,
      intervalIntegral.integral_same, sub_zero]
  refine hslope.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ ⟨hδ0, _⟩
  have h_nn : 0 ≤ᵐ[volume.restrict (Set.Icc y (y + δ))] g := .of_forall hg_nonneg
  have h_asm : AEStronglyMeasurable g (volume.restrict (Set.Icc y (y + δ))) :=
    hg_meas.aestronglyMeasurable
  have h_int_eq :
      ∫ t in Set.Icc y (y + δ), g t =
        (∫⁻ t in Set.Icc y (y + δ), ENNReal.ofReal (g t)).toReal := by
    apply integral_eq_lintegral_of_nonneg_ae <;> assumption
  rw [Measure.real, withDensity_apply _ measurableSet_Icc, ← h_int_eq,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by linarith)]

/-- **Mixed Bayes Theorem (small-interval posterior limit)**: let `K : Ω → ι` be a discrete
random variable supported on a finite set `s : Finset ι` and `Y : Ω → ℝ` be a measurable
random variable whose conditional sub-laws `(P.restrict {ω | K ω = k}).map Y` have densities
`P.real {ω | K ω = k} * fCond k ·` with respect to `volume`. Then for every `k ∈ s` and
every `y : ℝ` where each `fCond k'` is continuous and the marginal density
`f_Y(y) = ∑ k' ∈ s, P.real {ω | K ω = k'} * fCond k' y` is strictly positive,
`P.real ({ω | K ω = k} ∩ {ω | y ≤ Y ω ∧ Y ω ≤ y + δ}) / P.real {ω | y ≤ Y ω ∧ Y ω ≤ y + δ}`
converges as `δ → 0⁺` to `P.real {ω | K ω = k} * fCond k y / f_Y(y)`. -/
theorem mixedBayes_smallInterval_limit {Ω ι : Type*} [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {s : Finset ι} {K : Ω → ι} {Y : Ω → ℝ}
    (hK_meas : Measurable K) (hY_meas : Measurable Y)
    (hK_supp : ∀ᵐ ω ∂P, K ω ∈ s) {fCond : ι → ℝ → ℝ}
    (hfCond_meas : ∀ k ∈ s, Measurable (fCond k))
    (hfCond_nonneg : ∀ k ∈ s, ∀ t, 0 ≤ fCond k t)
    (hcond : ∀ k ∈ s,
      (P.restrict {ω | K ω = k}).map Y =
        volume.withDensity (fun t ↦ ENNReal.ofReal (P.real {ω | K ω = k} * fCond k t)))
    {y : ℝ} (hfCond_cont : ∀ k ∈ s, ContinuousAt (fCond k) y)
    (hfCond_int : ∀ k ∈ s, IntegrableOn (fCond k) (Set.Icc y (y + 1)) volume)
    (hmarg_pos : 0 < ∑ k' ∈ s, P.real {ω | K ω = k'} * fCond k' y) (k : ι) (hk : k ∈ s) :
    Tendsto (fun δ : ℝ ↦
        P.real ({ω | K ω = k} ∩ {ω | y ≤ Y ω ∧ Y ω ≤ y + δ}) /
          P.real {ω | y ≤ Y ω ∧ Y ω ≤ y + δ})
      (𝓝[>] 0)
      (𝓝 (P.real {ω | K ω = k} * fCond k y /
        (∑ k' ∈ s, P.real {ω | K ω = k'} * fCond k' y))) := by
  classical
  let pK : ι → ℝ := fun j ↦ P.real {ω | K ω = j}
  let fMarg : ℝ → ℝ := fun t ↦ ∑ j ∈ s, pK j * fCond j t
  have hpK_nonneg : ∀ j, 0 ≤ pK j := fun _ ↦ measureReal_nonneg
  have hfMarg_meas : Measurable fMarg :=
    Finset.measurable_sum s fun j hj ↦ measurable_const.mul (hfCond_meas j hj)
  have hfMarg_nonneg : ∀ t, 0 ≤ fMarg t := fun t ↦
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (hpK_nonneg j) (hfCond_nonneg j hj t)
  have hfMarg_cont : ContinuousAt fMarg y := by
    have haux : ∀ t : Finset ι, (∀ j ∈ t, ContinuousAt (fCond j) y) →
        ContinuousAt (fun x ↦ ∑ j ∈ t, pK j * fCond j x) y := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp [continuousAt_const]
      | @insert a t ha ih =>
        intro ht
        simp_rw [Finset.sum_insert ha]
        exact (tendsto_const_nhds.mul (ht a (Finset.mem_insert_self a t))).add
          (ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
    exact haux s hfCond_cont
  have hfMarg_int : IntegrableOn fMarg (Set.Icc y (y + 1)) volume := by
    have haux : ∀ t : Finset ι,
        (∀ j ∈ t, IntegrableOn (fCond j) (Set.Icc y (y + 1)) volume) →
        IntegrableOn (fun x ↦ ∑ j ∈ t, pK j * fCond j x) (Set.Icc y (y + 1)) volume := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | @insert a t ha ih =>
        intro ht
        simp_rw [Finset.sum_insert ha]
        exact ((ht a (Finset.mem_insert_self a t)).const_mul (pK a)).add
          (ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
    exact haux s hfCond_int
  have hP_decomp : P = Measure.sum (fun j : s ↦ P.restrict {ω | K ω = j.1}) := by
    ext A hA
    have hpart : ∀ᵐ ω ∂P, ω ∈ ⋃ j : s, {ω | K ω = j.1} := by
      filter_upwards [hK_supp] with ω hω
      exact Set.mem_iUnion.mpr ⟨⟨K ω, hω⟩, rfl⟩
    have hmeas_fib : ∀ j : s, MeasurableSet {ω | K ω = j.1} := fun j ↦
      hK_meas (measurableSet_singleton j.1)
    have hdisj : Pairwise fun i j : s ↦ Disjoint {ω | K ω = i.1} {ω | K ω = j.1} := by
      intro i j hij
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact hij (Subtype.ext (h1.symm.trans h2))
    rw [Measure.sum_apply _ hA]
    have hAE : P A = P (A ∩ ⋃ j : s, {ω | K ω = j.1}) := by
      refine measure_congr ?_
      filter_upwards [hpart] with ω hω
      simp [hω]
    rw [hAE, Set.inter_iUnion,
      measure_iUnion (fun i j hij ↦ (hdisj hij).mono inter_subset_right inter_subset_right)
        (fun j ↦ hA.inter (hmeas_fib j))]
    refine tsum_congr fun j ↦ ?_
    rw [Measure.restrict_apply hA]
  have hmap_marg : P.map Y = volume.withDensity (fun t ↦ ENNReal.ofReal (fMarg t)) := by
    have h1 : P.map Y = Measure.sum (fun j : s ↦ (P.restrict {ω | K ω = j.1}).map Y) := by
      conv_lhs => rw [hP_decomp]
      exact Measure.map_sum hY_meas.aemeasurable
    rw [h1]
    have h2 :
        Measure.sum (fun j : s ↦ (P.restrict {ω | K ω = j.1}).map Y) =
          volume.withDensity
            (∑ j : s, fun t ↦ ENNReal.ofReal (pK j.1 * fCond j.1 t)) := by
      ext B hB
      rw [Measure.sum_apply _ hB, withDensity_apply _ hB, tsum_fintype]
      simp only [Finset.sum_apply]
      have hsum_lint : ∀ t : Finset s,
          (∫⁻ a in B, ∑ j ∈ t, ENNReal.ofReal (pK j.1 * fCond j.1 a)) =
            ∑ j ∈ t, ∫⁻ a in B, ENNReal.ofReal (pK j.1 * fCond j.1 a) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          simp_rw [Finset.sum_insert ha]
          rw [lintegral_add_left (f := fun z ↦ ENNReal.ofReal (pK a.1 * fCond a.1 z))
            ((measurable_const.mul (hfCond_meas a.1 a.2)).ennreal_ofReal), ih]
      rw [hsum_lint]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcond j.1 j.2, withDensity_apply _ hB]
    rw [h2]
    congr 1
    ext t
    simp only [Finset.sum_apply, fMarg]
    rw [Finset.sum_coe_sort s (fun j ↦ ENNReal.ofReal (pK j * fCond j t)),
      ← ENNReal.ofReal_sum_of_nonneg (fun j hj ↦ mul_nonneg (hpK_nonneg j) (hfCond_nonneg j hj t))]
  have hnum_lim :
      Tendsto (fun δ : ℝ ↦ P.real ({ω | K ω = k} ∩ {ω | y ≤ Y ω ∧ Y ω ≤ y + δ}) / δ)
        (𝓝[>] 0) (𝓝 (pK k * fCond k y)) := by
    have hlim := tendsto_measureReal_Icc_div_of_withDensity
      (measurable_const.mul (hfCond_meas k hk))
      (fun t ↦ mul_nonneg (hpK_nonneg k) (hfCond_nonneg k hk t))
      (tendsto_const_nhds.mul (hfCond_cont k hk))
      ((hfCond_int k hk).const_mul (pK k))
    refine hlim.congr fun δ ↦ ?_
    congr 1
    have hwith :
        (volume.withDensity fun t ↦ ENNReal.ofReal (((fun _ : ℝ ↦ pK k) * fCond k) t)) =
          (P.restrict {ω | K ω = k}).map Y :=
      (hcond k hk).symm
    rw [hwith, Measure.real, Measure.real, Measure.map_apply hY_meas measurableSet_Icc,
      Measure.restrict_apply (hY_meas measurableSet_Icc), Set.inter_comm]
    rfl
  have hden_lim :
      Tendsto (fun δ : ℝ ↦ P.real {ω | y ≤ Y ω ∧ Y ω ≤ y + δ} / δ)
        (𝓝[>] 0) (𝓝 (fMarg y)) := by
    have hlim := tendsto_measureReal_Icc_div_of_withDensity
      hfMarg_meas hfMarg_nonneg hfMarg_cont hfMarg_int
    refine hlim.congr fun δ ↦ ?_
    congr 1
    rw [← hmap_marg, Measure.real, Measure.real, Measure.map_apply hY_meas measurableSet_Icc]
    rfl
  have hdiv := hnum_lim.div hden_lim hmarg_pos.ne'
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_order.mp hden_lim).1 0 hmarg_pos] with δ hδ0 hden_pos
  have hne : P.real {ω | y ≤ Y ω ∧ Y ω ≤ y + δ} ≠ 0 := by
    intro hzero
    rw [hzero, zero_div] at hden_pos
    exact lt_irrefl 0 hden_pos
  simp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ hδ0.ne' _ _

/-- **Additive Mixed Bayes Law (`Y = K + S`)**: if `K : Ω → ℝ` is discrete and supported on
`s : Finset ℝ`, `S : Ω → ℝ` is independent of `K` (`IndepFun K S P`) and has density `g` with
respect to `volume`, then the conditional law `(P.restrict {ω | K ω = k}).map (fun ω ↦ K ω + S ω)`
has shifted density `P.real {ω | K ω = k} * g (t - k)`. -/
theorem additive_cond_withDensity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {K S : Ω → ℝ}
    (hK_meas : Measurable K) (hS_meas : Measurable S) (hindep : IndepFun K S P)
    {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hS_law : P.map S = volume.withDensity (fun t ↦ ENNReal.ofReal (g t))) (k : ℝ) :
    (P.restrict {ω | K ω = k}).map (fun ω ↦ K ω + S ω) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (P.real {ω | K ω = k} * g (t - k))) := by
  have hfib_meas : MeasurableSet {ω | K ω = k} := hK_meas (measurableSet_singleton k)
  have hrestrict_eq :
      (P.restrict {ω | K ω = k}).map (fun ω ↦ K ω + S ω) =
        ((P.restrict {ω | K ω = k}).map S).map (fun x : ℝ ↦ k + x) := by
    rw [Measure.map_map (by fun_prop) hS_meas]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem hfib_meas] with ω (hω : K ω = k)
    simp [hω]
  have hrestrict_S : (P.restrict {ω | K ω = k}).map S = P {ω | K ω = k} • P.map S := by
    ext A hA
    have hA_pre : MeasurableSet (S ⁻¹' A) := hS_meas hA
    have hK_pre : {ω | K ω = k} = K ⁻¹' {k} := rfl
    rw [Measure.map_apply hS_meas hA, Measure.restrict_apply hA_pre, smul_apply,
      Measure.map_apply hS_meas hA, smul_eq_mul, mul_comm, Set.inter_comm, hK_pre]
    rw [mul_comm]
    exact hindep.measure_inter_preimage_eq_mul {k} A (measurableSet_singleton k) hA
  rw [hrestrict_eq, hrestrict_S, hS_law]
  have hadd_meas : Measurable (fun x : ℝ ↦ k + x) := by fun_prop
  ext A hA
  rw [Measure.map_apply hadd_meas hA, smul_apply,
    withDensity_apply _ (hadd_meas hA), withDensity_apply _ hA]
  have htrans :
      (∫⁻ x in (fun x : ℝ ↦ k + x) ⁻¹' A, ENNReal.ofReal (g x)) =
        ∫⁻ t in A, ENNReal.ofReal (g (t - k)) := by
    have hshift :
        (∫⁻ t : ℝ, A.indicator (fun u ↦ ENNReal.ofReal (g (u - k))) t) =
          ∫⁻ x : ℝ, A.indicator (fun u ↦ ENNReal.ofReal (g (u - k))) (x + k) :=
      (MeasureTheory.lintegral_add_right_eq_self
        (fun t : ℝ ↦ A.indicator (fun u ↦ ENNReal.ofReal (g (u - k))) t) k).symm
    rw [← MeasureTheory.lintegral_indicator (hadd_meas hA),
      ← MeasureTheory.lintegral_indicator hA, hshift]
    congr 1 with x
    by_cases hx : x + k ∈ A
    · simp [Set.indicator, hx, add_comm k x]
    · simp [Set.indicator, hx, add_comm k x]
  have hmeas_shift : Measurable (fun t : ℝ ↦ ENNReal.ofReal (g (t - k))) :=
    (hg_meas.comp (measurable_sub_const k)).ennreal_ofReal
  rw [htrans, smul_eq_mul, ← lintegral_const_mul _ hmeas_shift,
    ← MeasureTheory.lintegral_indicator hA, ← MeasureTheory.lintegral_indicator hA]
  congr 1 with t
  by_cases ht : t ∈ A
  · simp only [Set.indicator, ht, ↓reduceIte, Measure.real]
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top P _)]
  · simp [Set.indicator, ht]

end Papers.arxiv_2308_11482
