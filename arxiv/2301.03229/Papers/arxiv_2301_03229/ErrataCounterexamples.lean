module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Roy, Amit Mitra, and N K Archak,
   "On Strong Consistency and Asymptotic Normality of Least Absolute Deviation Estimators for
   2-dimensional Sinusoidal Model", arXiv:2301.03229 (v2), https://arxiv.org/abs/2301.03229.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2301_03229.Model

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Counterexamples Documenting Unstated Side Conditions in arXiv:2301.03229v2

Formal counterexamples demonstrating four standing-assumption-compliant edge cases across three
categories in `arXiv:2301.03229v2`, clarifying the exact regularity conditions required for
strong consistency and asymptotic normality of the 2-dimensional sinusoidal LAD estimator:

1. **Zero-amplitude unidentifiability and singular information matrix**: when $(A^0, B^0) = (0, 0)$,
   distinct interior frequency pairs produce identical observations and expected LAD objectives,
   and `infoBlock 0 0` is singular.
2. **Vanishing noise density at the median ($g(0) = 0$)**: the smooth symmetric density
   $g(x) = \frac{2}{\sqrt{\pi}} x^2 e^{-x^2}$ satisfies `IsLADNoise`, yet $g(0) = 0$ collapses
   the asymptotic covariance scaling $(4 g(0)^2)^{-1} \Sigma^{-1}$.
3. **Multi-component ($p > 1$) permutation symmetry and colliding frequencies**: without component
   ordering / alignment, swapping identical-objective components shifts a measurable LAD minimizer
   away from $\theta_0$; and when component frequencies coincide, distinct interior
   nonzero-amplitude parameters yield identical observations and expected LAD objectives across
   different $S_2$ orbits.

## Main declarations

* `vanishMedianPDF`, `vanishMedianPDFDeriv`, `vanishMedianMeasure`, `integral_vanishMedianPDF`,
  `isProbabilityMeasure_vanishMedianMeasure`, `cdf_vanishMedianMeasure_zero`,
  `strictMono_cdf_vanishMedianMeasure`
* `erratum_zero_amplitude_unidentifiable`
* `erratum_vanishing_density_at_median`
* `erratum_multi_permutation_symmetry`
* `erratum_colliding_frequencies`

## Source correspondence

* `Assumptions.tex` (`\label{as1}`, `\label{as2}`), `SC_AN.tex` (`\label{theorem:1}`,
  `\label{theorem:2}`): `erratum_zero_amplitude_unidentifiable`,
  `erratum_vanishing_density_at_median`.
* `SC_ANmultiple.tex` (`\label{theorem:3}`, `\label{theorem:4}`), `Simulation.tex`
  (`\eqref{2comp}`), `appendix.tex` (`\label{Appendix:3}`): `erratum_multi_permutation_symmetry`,
  `erratum_colliding_frequencies`.

## Regularity notes

* `SC_AN.tex` (`\label{theorem:1}`, `\label{theorem:2}`) and `SC_ANmultiple.tex`
  (`\label{theorem:3}`, `\label{theorem:4}`) omit $(A_k^0, B_k^0) \neq (0, 0)$, pairwise
  distinctness of $(\lambda_k^0, \mu_k^0)$, $g(0) > 0$, and $S_p$-alignment of estimators.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2301_03229

/-! ### 1. Local bridge lemmas and shared noise / expected-LAD helpers -/

private lemma sinusoidSignal_eq_sum {p : ℕ} (θ : Param p) (t s : ℕ) :
    sinusoidSignal θ t s =
      ∑ k : Fin p,
        (ampA θ k * Real.cos (freqL θ k * t + freqM θ k * s) +
          ampB θ k * Real.sin (freqL θ k * t + freqM θ k * s)) := rfl

private lemma sinusoidSignalOne_eq (θ : ParamOne) (t s : ℕ) :
    sinusoidSignalOne θ t s =
      ampA₁ θ * Real.cos (freqL₁ θ * t + freqM₁ θ * s) +
        ampB₁ θ * Real.sin (freqL₁ θ * t + freqM₁ θ * s) := rfl

private lemma observedSignal_eq {p : ℕ} {Ω : Type*} (θ₀ : Param p)
    (ε : ℕ × ℕ → Ω → ℝ) (t s : ℕ) (ω : Ω) :
    observedSignal θ₀ ε t s ω = sinusoidSignal θ₀ t s + ε (t, s) ω := rfl

private lemma ladObjective_eq {p : ℕ} {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ)
    (T S : ℕ) (ω : Ω) (θ : Param p) :
    ladObjective y T S ω θ =
      ((T * S : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        |y t s ω - sinusoidSignal θ t s| := rfl

private lemma ladObjectiveOne_eq {Ω : Type*} (y : ℕ → ℕ → Ω → ℝ)
    (T S : ℕ) (ω : Ω) (θ : ParamOne) :
    ladObjectiveOne y T S ω θ =
      ((T * S : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
        |y t s ω - sinusoidSignalOne θ t s| := rfl

private lemma isLADNoise_infinitePi_stdGaussian :
    let Ω := ℕ × ℕ → ℝ
    let P : Measure Ω := Measure.infinitePi (fun _ : ℕ × ℕ ↦ gaussianReal 0 1)
    let ε : ℕ × ℕ → Ω → ℝ := fun ts ω ↦ ω ts
    IsLADNoise P ε (gaussianPDFReal 0 1) := by
  intro Ω P ε
  have hindep : iIndepFun ε P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ × ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hmeas : ∀ t s, Measurable (ε (t, s)) := fun t s ↦ measurable_pi_apply (t, s)
  have hmap : ∀ t s, P.map (ε (t, s)) = gaussianReal 0 1 := fun t s ↦
    Measure.infinitePi_map_eval (fun _ : ℕ × ℕ ↦ gaussianReal 0 1) (t, s)
  have hid : ∀ t s, IdentDistrib (ε (t, s)) (ε (1, 1)) P P := fun t s ↦
    ⟨(hmeas t s).aemeasurable, (hmeas 1 1).aemeasurable, by rw [hmap t s, hmap 1 1]⟩
  have hcont : Continuous (gaussianPDFReal 0 1) := by
    have heq : gaussianPDFReal 0 1 =
        fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) :=
      funext TauCeti.Probability.gaussianPDFReal_zero_one
    rw [heq]; fun_prop
  have hnonneg : ∀ x, 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1
  have hdens : P.map (ε (1, 1)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
    rw [hmap 1 1, gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl
  have hcdf0 : cdf (P.map (ε (1, 1))) 0 = 1 / 2 := by
    rw [hmap 1 1]; exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hcdflt : ∀ x < 0, cdf (P.map (ε (1, 1))) x < 1 / 2 := fun x hx ↦ by
    rw [hmap 1 1, ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hx
  have hcdfgt : ∀ x > 0, 1 / 2 < cdf (P.map (ε (1, 1))) x := fun x hx ↦ by
    rw [hmap 1 1, ← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hx
  have hderiv : ∃ g' : ℝ → ℝ, (∀ x, HasDerivAt (gaussianPDFReal 0 1) (g' x) x) ∧
      BddAbove (Set.range (fun x ↦ |g' x|)) := by
    refine ⟨fun x ↦ -(x - 0) / ((1 : ℝ≥0) : ℝ) * gaussianPDFReal 0 1 x,
      fun x ↦ TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x,
      (Real.sqrt (2 * Real.pi))⁻¹, Set.forall_mem_range.mpr fun x ↦ ?_⟩
    dsimp only
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, sub_zero, NNReal.coe_one, div_one]
    have hexp_ge : 1 + x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by
      simpa [add_comm] using Real.add_one_le_exp (x ^ 2 / 2)
    have hlin : |x| ≤ 1 + x ^ 2 / 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
    have hprod : |x| * Real.exp (-(x ^ 2 / 2)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos _)).mpr (hlin.trans hexp_ge)
    have hconst_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hconst_nn, abs_of_pos (Real.exp_pos _)]
    calc |x| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-(x ^ 2 / 2))) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := mul_le_mul_of_nonneg_left hprod hconst_nn
      _ = (Real.sqrt (2 * Real.pi))⁻¹ := mul_one _
  have hmemLp : MemLp (ε (1, 1)) 2 P := by
    refine (memLp_map_measure_iff aestronglyMeasurable_id (hmeas 1 1).aemeasurable).mp ?_
    rw [hmap 1 1]
    exact memLp_id_gaussianReal 2
  exact ⟨hindep, hmeas, hid, hcont, hnonneg, hdens, hcdf0, hcdflt, hcdfgt, hderiv, hmemLp⟩

private lemma integrable_of_isLADNoise_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (h : IsLADNoise P ε g)
    (t s : ℕ) : Integrable (ε (t, s)) P := by
  have hint11 : Integrable (ε (1, 1)) P :=
    memLp_one_iff_integrable.mp (h.memLp.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  exact (h.identDistrib t s).symm.integrable_iff.mp hint11

private lemma cdf_zero_of_isLADNoise_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ} (h : IsLADNoise P ε g) (t s : ℕ) :
    cdf (P.map (ε (t, s))) 0 = 1 / 2 := by
  rw [(h.identDistrib t s).map_eq]; exact h.cdf_zero

private lemma integral_abs_sub_ge_integral_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : Measurable X) (hXi : Integrable X P)
    (hmed : cdf (P.map X) 0 = 1 / 2) (a : ℝ) :
    ∫ ω, |X ω| ∂P ≤ ∫ ω, |X ω - a| ∂P := by
  let s : Set Ω := {ω | X ω ≤ 0}
  have hs : MeasurableSet s := measurableSet_Iic.preimage hXm
  have hPs : P.real s = 1 / 2 := by
    have hpre : s = X ⁻¹' Set.Iic 0 := rfl
    rw [hpre, ← map_measureReal_apply hXm measurableSet_Iic, ← cdf_eq_real]
    exact hmed
  have hPsc : P.real sᶜ = 1 / 2 := by
    rw [measureReal_compl hs, measureReal_def, measure_univ, ENNReal.toReal_one, hPs]; norm_num
  let g : Ω → ℝ := s.piecewise (fun _ ↦ a) (fun _ ↦ -a)
  have hg_int : Integrable g P :=
    Integrable.piecewise hs.nullMeasurableSet (integrable_const a) (integrable_const (-a))
  have hg_integral : ∫ ω, g ω ∂P = 0 := by
    rw [integral_piecewise hs (integrable_const a) (integrable_const (-a)),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hPs, hPsc]
    ring
  have hpt : ∀ ω, |X ω| + g ω ≤ |X ω - a| := fun ω ↦ by
    by_cases hω : X ω ≤ 0
    · have hmem : ω ∈ s := hω
      simp only [g, Set.piecewise_eq_of_mem _ _ _ hmem]
      rw [abs_of_nonpos hω]
      linarith [neg_le_abs (X ω - a)]
    · have hnmem : ω ∉ s := hω
      have hpos : 0 < X ω := lt_of_not_ge hω
      simp only [g, Set.piecewise_eq_of_notMem _ _ _ hnmem]
      rw [abs_of_pos hpos]
      linarith [le_abs_self (X ω - a)]
  have hsub_int : Integrable (fun ω ↦ |X ω - a|) P := (hXi.sub (integrable_const a)).abs
  have hle := integral_mono (hXi.abs.add hg_int) hsub_int hpt
  have hadd : ∫ ω, ((fun ω ↦ |X ω|) + g) ω ∂P = (∫ ω, |X ω| ∂P) + ∫ ω, g ω ∂P :=
    integral_add hXi.abs hg_int
  rw [hadd, hg_integral, add_zero] at hle
  exact hle

private lemma isMin_expected_ladObjective {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) {θ₀ θ₁ : Param p}
    (hsig : ∀ t s, sinusoidSignal θ₁ t s = sinusoidSignal θ₀ t s) (T S : ℕ) (θ : Param p) :
    ∫ ω, ladObjective (observedSignal θ₀ ε) T S ω θ₁ ∂P ≤
      ∫ ω, ladObjective (observedSignal θ₀ ε) T S ω θ ∂P := by
  have hint : ∀ (θ' : Param p) (t s : ℕ),
      Integrable (fun ω ↦ |observedSignal θ₀ ε t s ω - sinusoidSignal θ' t s|) P := fun θ' t s ↦
    ((integrable_const _).add (integrable_of_isLADNoise_coord hnoise t s) |>.sub
      (integrable_const _)).abs
  have heval : ∀ (θ' : Param p),
      ∫ ω, ladObjective (observedSignal θ₀ ε) T S ω θ' ∂P =
        ((T * S : ℝ)⁻¹) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 1 S,
          ∫ ω, |observedSignal θ₀ ε t s ω - sinusoidSignal θ' t s| ∂P := by
    intro θ'
    simp_rw [ladObjective_eq, integral_const_mul]
    congr 1
    rw [integral_finsetSum _ fun t _ ↦
      integrable_finsetSum _ fun s _ ↦ hint θ' t s]
    exact Finset.sum_congr rfl fun t _ ↦
      integral_finsetSum _ fun s _ ↦ hint θ' t s
  rw [heval θ₁, heval θ]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun s _ ↦ ?_)
    (inv_nonneg.mpr (by positivity))
  have h1 : (fun ω ↦ |observedSignal θ₀ ε t s ω - sinusoidSignal θ₁ t s|) =
      fun ω ↦ |ε (t, s) ω| := by
    ext ω; rw [observedSignal_eq, hsig t s, add_sub_cancel_left]
  have h2 : (fun ω ↦ |observedSignal θ₀ ε t s ω - sinusoidSignal θ t s|) =
      fun ω ↦ |ε (t, s) ω - (sinusoidSignal θ t s - sinusoidSignal θ₀ t s)| := by
    ext ω; rw [observedSignal_eq]; congr 1; ring
  rw [h1, h2]
  exact integral_abs_sub_ge_integral_abs (hnoise.measurable t s)
    (integrable_of_isLADNoise_coord hnoise t s) (cdf_zero_of_isLADNoise_coord hnoise t s) _

private lemma isMin_expected_ladObjectiveOne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℕ × ℕ → Ω → ℝ} {g : ℝ → ℝ}
    (hnoise : IsLADNoise P ε g) {θ₀ θ₁ : ParamOne}
    (hsig : ∀ t s, sinusoidSignalOne θ₁ t s = sinusoidSignalOne θ₀ t s) (T S : ℕ)
    (θ : ParamOne) :
    ∫ ω, ladObjectiveOne (observedSignal (oneBlockEquiv.symm θ₀) ε) T S ω θ₁ ∂P ≤
      ∫ ω, ladObjectiveOne (observedSignal (oneBlockEquiv.symm θ₀) ε) T S ω θ ∂P := by
  have heq : ∀ θ' : ParamOne,
      (fun ω ↦ ladObjectiveOne (observedSignal (oneBlockEquiv.symm θ₀) ε) T S ω θ') =
        fun ω ↦ ladObjective (observedSignal (oneBlockEquiv.symm θ₀) ε) T S ω
          (oneBlockEquiv.symm θ') := fun θ' ↦ by
    ext ω; exact (ladObjective_oneBlockEquiv_symm _ T S ω θ').symm
  rw [heq θ₁, heq θ]
  refine isMin_expected_ladObjective hnoise (fun t s ↦ ?_) T S (oneBlockEquiv.symm θ)
  rw [sinusoidSignal_oneBlockEquiv_symm, sinusoidSignal_oneBlockEquiv_symm, hsig t s]

/-! ### 2. Vanishing density at the median (`g(0) = 0`) -/

/-- Symmetric nonnegative probability density $g(x) = \frac{2}{\sqrt{\pi}} x^2 e^{-x^2}$
satisfying the regularity hypotheses of Assumption 2 while vanishing at $x = 0$. -/
def vanishMedianPDF (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * x ^ 2 * Real.exp (-(x ^ 2))

/-- Pointwise derivative $g'(x) = \frac{2}{\sqrt{\pi}} (2x - 2x^3) e^{-x^2}$ of
`vanishMedianPDF`. -/
def vanishMedianPDFDeriv (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * (2 * x - 2 * x ^ 3) * Real.exp (-(x ^ 2))

/-- Probability measure on $\mathbb{R}$ with Lebesgue density `vanishMedianPDF`. -/
def vanishMedianMeasure : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (vanishMedianPDF x))

/-- `vanishMedianPDF` is nonnegative everywhere. -/
lemma vanishMedianPDF_nonneg (x : ℝ) : 0 ≤ vanishMedianPDF x := by
  rw [vanishMedianPDF]; positivity

/-- `vanishMedianPDF` vanishes at $0$. -/
@[simp] lemma vanishMedianPDF_zero : vanishMedianPDF 0 = 0 := by
  simp [vanishMedianPDF]

/-- `vanishMedianPDF` is strictly positive away from $0$. -/
lemma vanishMedianPDF_pos {x : ℝ} (hx : x ≠ 0) : 0 < vanishMedianPDF x := by
  rw [vanishMedianPDF]
  have hsq : 0 < x ^ 2 := sq_pos_iff.mpr hx
  positivity

/-- `vanishMedianPDF` is an even function. -/
@[simp] lemma vanishMedianPDF_neg (x : ℝ) : vanishMedianPDF (-x) = vanishMedianPDF x := by
  simp [vanishMedianPDF]

/-- `vanishMedianPDF` is continuous on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_vanishMedianPDF : Continuous vanishMedianPDF := by
  change Continuous (fun x : ℝ ↦ (2 / Real.sqrt Real.pi) * x ^ 2 * Real.exp (-(x ^ 2)))
  fun_prop

/-- `vanishMedianPDF` is differentiable everywhere with derivative `vanishMedianPDFDeriv`. -/
theorem hasDerivAt_vanishMedianPDF (x : ℝ) :
    HasDerivAt vanishMedianPDF (vanishMedianPDFDeriv x) x := by
  have hmul : vanishMedianPDF =
      fun t : ℝ ↦ (2 / Real.sqrt Real.pi) * (t ^ 2 * Real.exp (-(t ^ 2))) := by
    ext t; simp [vanishMedianPDF, mul_assoc]
  rw [hmul]
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2))) (Real.exp (-(x ^ 2)) * (-(2 * x))) x :=
    (hsq.neg).exp
  convert ((hsq.mul hexp).const_mul (2 / Real.sqrt Real.pi)) using 1
  rw [vanishMedianPDFDeriv]; ring

/-- `vanishMedianPDFDeriv` is uniformly bounded in absolute value on $\mathbb{R}$. -/
theorem bddAbove_abs_vanishMedianPDFDeriv :
    BddAbove (Set.range (fun x ↦ |vanishMedianPDFDeriv x|)) := by
  refine ⟨8 / Real.sqrt Real.pi, Set.forall_mem_range.mpr fun x ↦ ?_⟩
  have hexp_bound : 1 + x ^ 2 + x ^ 4 / 2 ≤ Real.exp (x ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (sq_nonneg x) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith [show (x ^ 2) ^ 2 = x ^ 4 by ring]
  have h1 : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  have h3 : |x| ^ 3 ≤ 1 + x ^ 4 := by
    rcases le_total |x| 1 with hx | hx
    · exact (pow_le_one₀ (abs_nonneg x) hx).trans (by linarith [pow_nonneg (sq_nonneg x) 2])
    · have h4 : |x| ^ 3 ≤ |x| ^ 4 := by
        calc |x| ^ 3 = |x| ^ 3 * 1 := (mul_one _).symm
          _ ≤ |x| ^ 3 * |x| := mul_le_mul_of_nonneg_left hx (pow_nonneg (abs_nonneg x) 3)
          _ = |x| ^ 4 := by ring
      have hx4 : |x| ^ 4 = x ^ 4 := by
        calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
          _ = (x ^ 2) ^ 2 := by rw [sq_abs]
          _ = x ^ 4 := by ring
      linarith
  have hpoly : |2 * x - 2 * x ^ 3| ≤ 4 * Real.exp (x ^ 2) := by
    calc |2 * x - 2 * x ^ 3| ≤ |2 * x| + |2 * x ^ 3| := abs_sub _ _
      _ = 2 * |x| + 2 * |x| ^ 3 := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_pow]
      _ ≤ 2 * (1 + x ^ 2) + 2 * (1 + x ^ 4) := by linarith
      _ ≤ 4 * (1 + x ^ 2 + x ^ 4 / 2) := by linarith [sq_nonneg x]
      _ ≤ 4 * Real.exp (x ^ 2) := by linarith
  have hprod : |2 * x - 2 * x ^ 3| * Real.exp (-(x ^ 2)) ≤ 4 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos (x ^ 2))).mpr hpoly
  have hc_nn : 0 ≤ 2 / Real.sqrt Real.pi := by positivity
  rw [vanishMedianPDFDeriv, abs_mul, abs_mul, abs_of_nonneg hc_nn,
    abs_of_pos (Real.exp_pos (-(x ^ 2)))]
  calc 2 / Real.sqrt Real.pi * |2 * x - 2 * x ^ 3| * Real.exp (-(x ^ 2))
      = 2 / Real.sqrt Real.pi * (|2 * x - 2 * x ^ 3| * Real.exp (-(x ^ 2))) := by ring
    _ ≤ 2 / Real.sqrt Real.pi * 4 := mul_le_mul_of_nonneg_left hprod hc_nn
    _ = 8 / Real.sqrt Real.pi := by ring

private lemma integrable_sq_mul_exp_neg_sq :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-(x ^ 2))) volume := by
  have hbase : Integrable (fun x : ℝ ↦ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
  refine hbase.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  have hexp : x ^ 2 / 2 ≤ Real.exp ((1 / 2 : ℝ) * x ^ 2) := by
    linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * x ^ 2)]
  have hle : x ^ 2 * Real.exp (-((1 / 2 : ℝ) * x ^ 2)) ≤ 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
  rw [Real.norm_of_nonneg (by positivity)]
  calc x ^ 2 * Real.exp (-(x ^ 2))
      = (x ^ 2 * Real.exp (-((1 / 2 : ℝ) * x ^ 2))) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- `vanishMedianPDF` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_vanishMedianPDF : Integrable vanishMedianPDF volume := by
  have hmul : vanishMedianPDF =
      fun x : ℝ ↦ (2 / Real.sqrt Real.pi) * (x ^ 2 * Real.exp (-(x ^ 2))) := by
    ext x; simp [vanishMedianPDF, mul_assoc]
  rw [hmul]
  exact integrable_sq_mul_exp_neg_sq.const_mul (2 / Real.sqrt Real.pi)

/-- `x ↦ x^2 * vanishMedianPDF x` is Lebesgue integrable on $\mathbb{R}$ (finite second moment). -/
theorem integrable_sq_mul_vanishMedianPDF :
    Integrable (fun x : ℝ ↦ x ^ 2 * vanishMedianPDF x) volume := by
  have hbase : Integrable (fun x : ℝ ↦
      (32 / Real.sqrt Real.pi) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  refine hbase.mono' ((continuous_pow 2 |>.mul continuous_vanishMedianPDF).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  have hexp : x ^ 2 / 4 ≤ Real.exp ((1 / 4 : ℝ) * x ^ 2) := by
    linarith [Real.add_one_le_exp ((1 / 4 : ℝ) * x ^ 2)]
  have hle : x ^ 2 * Real.exp (-((1 / 4 : ℝ) * x ^ 2)) ≤ 4 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
  have hsq : x ^ 4 * Real.exp (-((1 / 2 : ℝ) * x ^ 2)) ≤ 16 := by
    have hnn : 0 ≤ x ^ 2 * Real.exp (-((1 / 4 : ℝ) * x ^ 2)) := by positivity
    calc x ^ 4 * Real.exp (-((1 / 2 : ℝ) * x ^ 2))
        = (x ^ 2 * Real.exp (-((1 / 4 : ℝ) * x ^ 2))) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 1
          · ring
          · congr 2; ring
      _ ≤ 4 ^ 2 := pow_le_pow_left₀ hnn hle 2
      _ = 16 := by norm_num
  have hc_nn : 0 ≤ 2 / Real.sqrt Real.pi := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (vanishMedianPDF_nonneg x)), vanishMedianPDF]
  calc x ^ 2 * (2 / Real.sqrt Real.pi * x ^ 2 * Real.exp (-(x ^ 2)))
      = 2 / Real.sqrt Real.pi * (x ^ 4 * Real.exp (-((1 / 2 : ℝ) * x ^ 2)) *
          Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
        rw [mul_assoc (x ^ 4), ← Real.exp_add,
          show -((1 / 2 : ℝ) * x ^ 2) + -(1 / 2 : ℝ) * x ^ 2 = -(x ^ 2) by ring]
        ring
    _ ≤ 2 / Real.sqrt Real.pi * (16 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le) hc_nn
    _ = 32 / Real.sqrt Real.pi * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by ring

/-- `vanishMedianPDF` integrates to $1$ on $\mathbb{R}$. -/
theorem integral_vanishMedianPDF : ∫ x : ℝ, vanishMedianPDF x = 1 := by
  let F : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * x * Real.exp (-(x ^ 2))
  have hF_deriv : ∀ t : ℝ,
      HasDerivAt F (t ^ 2 * Real.exp (-(t ^ 2)) - (1 / 2 : ℝ) * Real.exp (-(t ^ 2))) t :=
    fun t ↦ by
      have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2)))
          (Real.exp (-(t ^ 2)) * (-(2 * t))) t := (hsq.neg).exp
      have hlin : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * x) (-(1 / 2 : ℝ) * 1) t :=
        (hasDerivAt_id t).const_mul (-(1 / 2 : ℝ))
      convert hlin.mul hexp using 1
      ring
  have hF_lim : Tendsto F atTop (𝓝 0) ∧ Tendsto (fun R : ℝ ↦ F (-R)) atTop (𝓝 0) := by
    have hbound : ∀ x : ℝ, 0 < |x| → |F x| ≤ (1 / 2 : ℝ) / |x| := fun x hx ↦ by
      have hexp : 1 + x ^ 2 ≤ Real.exp (x ^ 2) := by
        linarith [Real.add_one_le_exp (x ^ 2)]
      have hdiv : |x| / Real.exp (x ^ 2) ≤ 1 / |x| := by
        rw [div_le_div_iff₀ (Real.exp_pos _) hx, one_mul]
        have hx2 : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
        linarith
      have hFeq : |F x| = (1 / 2 : ℝ) * (|x| / Real.exp (x ^ 2)) := by
        simp only [F, abs_mul, abs_neg]
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (Real.exp_pos _),
          Real.exp_neg, div_eq_mul_inv]
        ring
      rw [hFeq]
      calc (1 / 2 : ℝ) * (|x| / Real.exp (x ^ 2)) ≤ (1 / 2 : ℝ) * (1 / |x|) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (1 / 2 : ℝ) / |x| := by ring
    have hlim_pos : Tendsto (fun R : ℝ ↦ (1 / 2 : ℝ) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hpos_ev : ∀ᶠ R : ℝ in atTop, 0 < R := eventually_gt_atTop 0
    refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hlim_pos (Eventually.of_forall fun R ↦ norm_nonneg _)
        (hpos_ev.mono fun R hR ↦ by
          rw [Real.norm_eq_abs]
          have hb := hbound R (by simpa [abs_of_pos hR] using hR)
          rwa [abs_of_pos hR] at hb)),
      tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hlim_pos (Eventually.of_forall fun R ↦ norm_nonneg _)
        (hpos_ev.mono fun R hR ↦ by
          rw [Real.norm_eq_abs]
          have hb := hbound (-R) (by simpa [abs_neg, abs_of_pos hR] using hR)
          rwa [abs_neg, abs_of_pos hR] at hb))⟩
  have hint_sq :
      Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, t ^ 2 * Real.exp (-(t ^ 2))) atTop
        (𝓝 (∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2)))) :=
    intervalIntegral_tendsto_integral integrable_sq_mul_exp_neg_sq
      tendsto_neg_atTop_atBot tendsto_id
  have hgauss_int : Integrable (fun t : ℝ ↦ Real.exp (-(t ^ 2))) volume := by
    simpa [neg_mul, one_mul] using integrable_exp_neg_mul_sq one_pos
  have hint_gauss :
      Tendsto (fun R : ℝ ↦ ∫ t in (-R)..R, Real.exp (-(t ^ 2))) atTop
        (𝓝 (∫ t : ℝ, Real.exp (-(t ^ 2)))) :=
    intervalIntegral_tendsto_integral hgauss_int tendsto_neg_atTop_atBot tendsto_id
  have hgauss_val : ∫ t : ℝ, Real.exp (-(t ^ 2)) = Real.sqrt Real.pi := by
    simpa [neg_mul, one_mul, div_one] using integral_gaussian (1 : ℝ)
  have hrel : ∀ R : ℝ,
      (∫ t in (-R)..R, t ^ 2 * Real.exp (-(t ^ 2))) -
        (1 / 2 : ℝ) * (∫ t in (-R)..R, Real.exp (-(t ^ 2))) = F R - F (-R) := fun R ↦ by
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-(t ^ 2))) volume (-R) R :=
      (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 * Real.exp (-(t ^ 2))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-(t ^ 2))) volume (-R) R :=
      (by fun_prop : Continuous fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-(t ^ 2))).intervalIntegrable
        _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t)
      (hi1.sub hi2)
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at hftc
    exact hftc
  have hlim_sub : Tendsto (fun R : ℝ ↦ F R - F (-R)) atTop (𝓝 0) := by
    simpa using hF_lim.1.sub hF_lim.2
  have hlim_lhs :
      Tendsto (fun R : ℝ ↦ (∫ t in (-R)..R, t ^ 2 * Real.exp (-(t ^ 2))) -
        (1 / 2 : ℝ) * (∫ t in (-R)..R, Real.exp (-(t ^ 2)))) atTop
        (𝓝 ((∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2))) - (1 / 2 : ℝ) * Real.sqrt Real.pi)) := by
    rw [← hgauss_val]
    exact hint_sq.sub (hint_gauss.const_mul (1 / 2 : ℝ))
  have heq_lim : (∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2))) - (1 / 2 : ℝ) * Real.sqrt Real.pi = 0 :=
    tendsto_nhds_unique (hlim_lhs.congr (fun R ↦ hrel R)) hlim_sub
  have hsq_val : ∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2)) = Real.sqrt Real.pi / 2 := by linarith
  have hmul : vanishMedianPDF =
      fun x : ℝ ↦ (2 / Real.sqrt Real.pi) * (x ^ 2 * Real.exp (-(x ^ 2))) := by
    ext x; simp [vanishMedianPDF, mul_assoc]
  rw [hmul, integral_const_mul, hsq_val]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

/-- `vanishMedianMeasure` is a probability measure on $\mathbb{R}$. -/
instance isProbabilityMeasure_vanishMedianMeasure :
    IsProbabilityMeasure vanishMedianMeasure where
  measure_univ := by
    rw [vanishMedianMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrable_vanishMedianPDF
        (ae_of_all _ vanishMedianPDF_nonneg), integral_vanishMedianPDF, ENNReal.ofReal_one]

/-- `vanishMedianMeasure` has median at $0$: $\mathrm{cdf}(\mu_{\mathrm{vanish}}, 0) = 1/2$. -/
theorem cdf_vanishMedianMeasure_zero : cdf vanishMedianMeasure 0 = 1 / 2 := by
  have hreal : cdf vanishMedianMeasure 0 = ∫ x in Set.Iic 0, vanishMedianPDF x := by
    rw [cdf_eq_real, vanishMedianMeasure,
      TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ vanishMedianPDF_nonneg) measurableSet_Iic
        continuous_vanishMedianPDF.aemeasurable]
  have hsymm : ∫ x in Set.Ioi 0, vanishMedianPDF x = ∫ x in Set.Iic 0, vanishMedianPDF x := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding vanishMedianPDF (Set.Ioi (0 : ℝ))
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
      ext x; simp
    have heven : (fun x : ℝ ↦ vanishMedianPDF (-x)) = vanishMedianPDF :=
      funext vanishMedianPDF_neg
    rw [hpre, heven, setIntegral_congr_set Iio_ae_eq_Iic] at hmp
    exact hmp.symm
  have hsum :
      (∫ x in Set.Iic 0, vanishMedianPDF x) + (∫ x in Set.Ioi 0, vanishMedianPDF x) =
        ∫ x : ℝ, vanishMedianPDF x := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi (le_refl 0)) measurableSet_Ioi
      integrable_vanishMedianPDF.integrableOn integrable_vanishMedianPDF.integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ]
  rw [hreal]; linarith [integral_vanishMedianPDF]

/-- The cumulative distribution function of `vanishMedianMeasure` is strictly increasing on
$\mathbb{R}$, so $0$ is its unique median. -/
theorem strictMono_cdf_vanishMedianMeasure : StrictMono (cdf vanishMedianMeasure) := by
  intro a b hab
  rw [← sub_pos]
  have hdens : vanishMedianMeasure =
      volume.withDensity (fun t ↦ ENNReal.ofReal (vanishMedianPDF t)) := rfl
  rw [TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity hdens
    continuous_vanishMedianPDF.aemeasurable (ae_of_all _ vanishMedianPDF_nonneg)]
  refine intervalIntegral.integral_pos hab continuous_vanishMedianPDF.continuousOn
    (fun x _ ↦ vanishMedianPDF_nonneg x) ?_
  by_cases hsum : a + b = 0
  · have hb : 0 < b := by linarith
    refine ⟨b / 2, ⟨by linarith, by linarith⟩, vanishMedianPDF_pos (by linarith)⟩
  · refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩,
      vanishMedianPDF_pos (fun h ↦ hsum (by linarith))⟩

private lemma isLADNoise_vanishMedianMeasure :
    let Ω := ℕ × ℕ → ℝ
    let P : Measure Ω := Measure.infinitePi (fun _ : ℕ × ℕ ↦ vanishMedianMeasure)
    let ε : ℕ × ℕ → Ω → ℝ := fun ts ω ↦ ω ts
    IsLADNoise P ε vanishMedianPDF := by
  intro Ω P ε
  have hindep : iIndepFun ε P :=
    iIndepFun_infinitePi (X := fun (_ : ℕ × ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hmeas : ∀ t s, Measurable (ε (t, s)) := fun t s ↦ measurable_pi_apply (t, s)
  have hmap : ∀ t s, P.map (ε (t, s)) = vanishMedianMeasure := fun t s ↦
    Measure.infinitePi_map_eval (fun _ : ℕ × ℕ ↦ vanishMedianMeasure) (t, s)
  have hid : ∀ t s, IdentDistrib (ε (t, s)) (ε (1, 1)) P P := fun t s ↦
    ⟨(hmeas t s).aemeasurable, (hmeas 1 1).aemeasurable, by rw [hmap t s, hmap 1 1]⟩
  have hdens : P.map (ε (1, 1)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (vanishMedianPDF x)) := by
    rw [hmap 1 1]; rfl
  have hcdf0 : cdf (P.map (ε (1, 1))) 0 = 1 / 2 := by
    rw [hmap 1 1]; exact cdf_vanishMedianMeasure_zero
  have hcdflt : ∀ x < 0, cdf (P.map (ε (1, 1))) x < 1 / 2 := fun x hx ↦ by
    rw [hmap 1 1, ← cdf_vanishMedianMeasure_zero]
    exact strictMono_cdf_vanishMedianMeasure hx
  have hcdfgt : ∀ x > 0, 1 / 2 < cdf (P.map (ε (1, 1))) x := fun x hx ↦ by
    rw [hmap 1 1, ← cdf_vanishMedianMeasure_zero]
    exact strictMono_cdf_vanishMedianMeasure hx
  have hderiv : ∃ g' : ℝ → ℝ, (∀ x, HasDerivAt vanishMedianPDF (g' x) x) ∧
      BddAbove (Set.range (fun x ↦ |g' x|)) :=
    ⟨vanishMedianPDFDeriv, hasDerivAt_vanishMedianPDF, bddAbove_abs_vanishMedianPDFDeriv⟩
  have hmemLp : MemLp (ε (1, 1)) 2 P := by
    refine (memLp_map_measure_iff aestronglyMeasurable_id (hmeas 1 1).aemeasurable).mp ?_
    rw [hmap 1 1]
    refine (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr ?_
    rw [vanishMedianMeasure, TauCeti.Probability.integrable_withDensity_ofReal_iff
      continuous_vanishMedianPDF.aemeasurable (ae_of_all _ vanishMedianPDF_nonneg)]
    simpa [smul_eq_mul, mul_comm] using integrable_sq_mul_vanishMedianPDF
  exact ⟨hindep, hmeas, hid, continuous_vanishMedianPDF, vanishMedianPDF_nonneg, hdens,
    hcdf0, hcdflt, hcdfgt, hderiv, hmemLp⟩

/-! ### 3. Standing-assumption counterexamples -/

/-- **Counterexample 1 (zero-amplitude unidentifiability and singular information matrix)**:
under `Assumptions.tex` `\label{as1}` and `\label{as2}` with i.i.d. standard Gaussian noise,
the zero-amplitude interior parameters $\theta_0 = (0, 0, \pi/2, \pi/2)$ and
$\theta_1 = (0, 0, \pi/4, \pi/4)$ generate the identical observation process and sample LAD
objectives, $\theta_1$ minimizes the expected LAD objective on `paramBoxOne K`,
$\pi/4 \le \mathrm{dist}(\theta_1, \theta_0)$, no estimator of the observed signal can be
strongly consistent for both $\theta_0$ and $\theta_1$, and `infoBlock 0 0` is singular. -/
theorem erratum_zero_amplitude_unidentifiable :
    let Ω := ℕ × ℕ → ℝ
    let P : Measure Ω := Measure.infinitePi (fun _ : ℕ × ℕ ↦ gaussianReal 0 1)
    let ε : ℕ × ℕ → Ω → ℝ := fun ts ω ↦ ω ts
    let K : Set ℝ := Set.Icc (-1 : ℝ) 1
    let θ₀ : ParamOne := WithLp.toLp 2 ![0, 0, Real.pi / 2, Real.pi / 2]
    let θ₁ : ParamOne := WithLp.toLp 2 ![0, 0, Real.pi / 4, Real.pi / 4]
    let y : ℕ → ℕ → Ω → ℝ := observedSignal (oneBlockEquiv.symm θ₀) ε
    IsInteriorParamOne K θ₀ ∧
      IsInteriorParamOne K θ₁ ∧
      IsLADNoise P ε (gaussianPDFReal 0 1) ∧
      0 < gaussianPDFReal 0 1 0 ∧
      observedSignal (oneBlockEquiv.symm θ₁) ε = y ∧
      (∀ T S ω, ladObjectiveOne y T S ω θ₁ = ladObjectiveOne y T S ω θ₀) ∧
      (∀ T S, IsMinOn (fun θ ↦ ∫ ω, ladObjectiveOne y T S ω θ ∂P) (paramBoxOne K) θ₁) ∧
      Real.pi / 4 ≤ dist θ₁ θ₀ ∧
      (∀ est : (ℕ → ℕ → Ω → ℝ) → ℕ → ℕ → Ω → ParamOne,
        ¬ ((∀ᵐ ω ∂P, Tendsto (fun p ↦ est (observedSignal (oneBlockEquiv.symm θ₀) ε) p.1 p.2 ω)
            (atTop ×ˢ atTop) (𝓝 θ₀)) ∧
          (∀ᵐ ω ∂P, Tendsto (fun p ↦ est (observedSignal (oneBlockEquiv.symm θ₁) ε) p.1 p.2 ω)
            (atTop ×ˢ atTop) (𝓝 θ₁)))) ∧
      ¬ (infoBlock (ampA₁ θ₀) (ampB₁ θ₀)).PosDef ∧
      (infoBlock (ampA₁ θ₀) (ampB₁ θ₀)).det = 0 := by
  intro Ω P ε K θ₀ θ₁ y
  have hpi_lt : Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]
  have hpi2_lt : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hint0 : IsInteriorParamOne K θ₀ := by
    refine ⟨isCompact_Icc, mem_interior_paramBoxOne_iff.mpr ?_⟩
    simp only [θ₀, K, ampA₁_eq, ampB₁_eq, freqL₁_eq, freqM₁_eq, interior_Icc, Set.mem_Ioo,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by positivity, hpi2_lt⟩, ⟨by positivity, hpi2_lt⟩⟩
  have hint1 : IsInteriorParamOne K θ₁ := by
    refine ⟨isCompact_Icc, mem_interior_paramBoxOne_iff.mpr ?_⟩
    simp only [θ₁, K, ampA₁_eq, ampB₁_eq, freqL₁_eq, freqM₁_eq, interior_Icc, Set.mem_Ioo,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by positivity, hpi_lt⟩, ⟨by positivity, hpi_lt⟩⟩
  have hnoise : IsLADNoise P ε (gaussianPDFReal 0 1) := isLADNoise_infinitePi_stdGaussian
  have hg0 : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have hsig_zero : ∀ t s, sinusoidSignalOne θ₁ t s = 0 ∧ sinusoidSignalOne θ₀ t s = 0 := by
    intro t s
    simp only [sinusoidSignalOne_eq, θ₀, θ₁, ampA₁_eq, ampB₁_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, add_zero, and_self]
  have hy_eq : observedSignal (oneBlockEquiv.symm θ₁) ε = y := by
    ext t s ω
    simp only [y, observedSignal_eq, sinusoidSignal_oneBlockEquiv_symm,
      (hsig_zero t s).1, (hsig_zero t s).2]
  have hlad_eq : ∀ T S ω, ladObjectiveOne y T S ω θ₁ = ladObjectiveOne y T S ω θ₀ := by
    intro T S ω
    simp only [ladObjectiveOne_eq, (hsig_zero _ _).1, (hsig_zero _ _).2]
  have hexp_min : ∀ T S,
      IsMinOn (fun θ ↦ ∫ ω, ladObjectiveOne y T S ω θ ∂P) (paramBoxOne K) θ₁ := fun T S θ _ ↦
    isMin_expected_ladObjectiveOne hnoise (fun t s ↦ by rw [(hsig_zero t s).1, (hsig_zero t s).2])
      T S θ
  have hdist : Real.pi / 4 ≤ dist θ₁ θ₀ := by
    have hcoord : ‖(θ₁ - θ₀) 2‖ ≤ ‖θ₁ - θ₀‖ := PiLp.norm_apply_le (θ₁ - θ₀) 2
    have hval : (θ₁ - θ₀) 2 = Real.pi / 4 - Real.pi / 2 := rfl
    rw [dist_eq_norm]
    calc Real.pi / 4 = |Real.pi / 4 - Real.pi / 2| := by
          rw [abs_of_neg (by linarith [Real.pi_pos])]; ring
      _ = ‖(θ₁ - θ₀) 2‖ := by rw [hval, Real.norm_eq_abs]
      _ ≤ ‖θ₁ - θ₀‖ := hcoord
  have hno_est : ∀ est : (ℕ → ℕ → Ω → ℝ) → ℕ → ℕ → Ω → ParamOne,
      ¬ ((∀ᵐ ω ∂P, Tendsto (fun p ↦ est (observedSignal (oneBlockEquiv.symm θ₀) ε) p.1 p.2 ω)
          (atTop ×ˢ atTop) (𝓝 θ₀)) ∧
        (∀ᵐ ω ∂P, Tendsto (fun p ↦ est (observedSignal (oneBlockEquiv.symm θ₁) ε) p.1 p.2 ω)
          (atTop ×ˢ atTop) (𝓝 θ₁))) := by
    intro est ⟨ht0, ht1⟩
    rw [hy_eq] at ht1
    obtain ⟨ω, hω0, hω1⟩ := (ht0.and ht1).exists
    have heq := tendsto_nhds_unique hω0 hω1
    have hne : θ₁ ≠ θ₀ := fun h ↦ by
      rw [h, dist_self] at hdist
      linarith [Real.pi_pos]
    exact hne heq.symm
  have hA0 : ampA₁ θ₀ = 0 := rfl
  have hB0 : ampB₁ θ₀ = 0 := rfl
  let v : Fin 4 → ℝ := ![0, 0, 1, 0]
  have hv_ne : v ≠ 0 := fun hv ↦ by
    have := congr_fun hv 2
    simp [v] at this
  have hquad : v ⬝ᵥ infoBlock (ampA₁ θ₀) (ampB₁ θ₀) *ᵥ v = 0 := by
    rw [hA0, hB0, dotProduct_mulVec_infoBlock_eq]
    norm_num [v]
  have hnot_pd : ¬ (infoBlock (ampA₁ θ₀) (ampB₁ θ₀)).PosDef := by
    intro hpd
    have hpos := hpd.dotProduct_mulVec_pos hv_ne
    simp only [star_trivial] at hpos
    linarith
  have hdet0 : (infoBlock (ampA₁ θ₀) (ampB₁ θ₀)).det = 0 := by
    have hmul : infoBlock (ampA₁ θ₀) (ampB₁ θ₀) *ᵥ v = 0 := by
      let M := infoBlock (ampA₁ θ₀) (ampB₁ θ₀)
      have hsymm : Mᵀ = M := (isHermitian_infoBlock _ _).eq
      have hpsd : M.PosSemidef := posSemidef_infoBlock _ _
      have horth : ∀ z : Fin 4 → ℝ, z ⬝ᵥ (M *ᵥ v) = 0 := fun z ↦ by
        let a : ℝ := z ⬝ᵥ (M *ᵥ v)
        let b : ℝ := z ⬝ᵥ (M *ᵥ z)
        have hb_nn : 0 ≤ b := by simpa [star_trivial, b] using hpsd.dotProduct_mulVec_nonneg z
        let t : ℝ := -a / (b + 1)
        have hq : 0 ≤ (v + t • z) ⬝ᵥ M *ᵥ (v + t • z) := by
          simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg (v + t • z)
        have hcross : v ⬝ᵥ (M *ᵥ z) = a := by
          calc v ⬝ᵥ (M *ᵥ z) = (v ᵥ* M) ⬝ᵥ z := Matrix.dotProduct_mulVec v M z
            _ = z ⬝ᵥ (v ᵥ* M) := dotProduct_comm _ _
            _ = z ⬝ᵥ (Mᵀ *ᵥ v) := by rw [← Matrix.mulVec_transpose]
            _ = a := by rw [hsymm]
        have hMv : v ⬝ᵥ (M *ᵥ v) = 0 := hquad
        have ha_def : z ⬝ᵥ M *ᵥ v = a := rfl
        have hb_def : z ⬝ᵥ M *ᵥ z = b := rfl
        have hexpand : (v + t • z) ⬝ᵥ M *ᵥ (v + t • z) = 2 * t * a + t ^ 2 * b := by
          simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, Matrix.mulVec_smul,
            smul_dotProduct, dotProduct_smul, smul_eq_mul, hMv, hcross, ha_def, hb_def]
          ring
        rw [hexpand] at hq
        have hneg : 2 * t * a + t ^ 2 * b = -(a ^ 2 * (b + 2) / (b + 1) ^ 2) := by
          simp only [t]; field_simp [show b + 1 ≠ 0 by linarith]; ring
        rw [hneg] at hq
        have hsq_le : a ^ 2 * (b + 2) / (b + 1) ^ 2 ≤ 0 := by linarith
        have ha2 : a ^ 2 ≤ 0 := by
          have hpos_fac : 0 < (b + 2) / (b + 1) ^ 2 := by positivity
          nlinarith [show a ^ 2 * ((b + 2) / (b + 1) ^ 2) = a ^ 2 * (b + 2) / (b + 1) ^ 2 by ring]
        exact sq_eq_zero_iff.mp (le_antisymm ha2 (sq_nonneg a))
      ext i
      simpa using horth (Pi.single i 1)
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hmul⟩
  exact ⟨hint0, hint1, hnoise, hg0, hy_eq, hlad_eq, hexp_min, hdist, hno_est, hnot_pd, hdet0⟩

/-- **Counterexample 2 (vanishing error density at the median, $g(0) = 0$)**:
for the smooth symmetric density `vanishMedianPDF` ($g(x) = \frac{2}{\sqrt{\pi}} x^2 e^{-x^2}$),
`IsInteriorParamOne K θ₀`, `(ampA₁ θ₀, ampB₁ θ₀) ≠ (0, 0)`, `(infoBlock ...).PosDef`, and
`IsLADNoise P ε vanishMedianPDF` all hold, yet $g(0) = 0$ makes $4 g(0)^2 = 0$ non-invertible so
the asymptotic covariance matrix $(4 g(0)^2)^{-1} \Sigma^{-1}$ collapses to $0$ (in both $p = 1$
and $p = 2$). -/
theorem erratum_vanishing_density_at_median :
    let Ω := ℕ × ℕ → ℝ
    let P : Measure Ω := Measure.infinitePi (fun _ : ℕ × ℕ ↦ vanishMedianMeasure)
    let ε : ℕ × ℕ → Ω → ℝ := fun ts ω ↦ ω ts
    let K : Set ℝ := Set.Icc (-2 : ℝ) 2
    let θ₀ : ParamOne := WithLp.toLp 2 ![1, 1, Real.pi / 2, Real.pi / 2]
    let θ₂ : Param 2 := WithLp.toLp 2 (fun x : Fin 2 × Fin 4 ↦ match x.1, x.2 with
      | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => Real.pi / 2 | 0, 3 => Real.pi / 2
      | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => Real.pi / 4 | 1, 3 => Real.pi / 4)
    IsInteriorParamOne K θ₀ ∧
      (ampA₁ θ₀, ampB₁ θ₀) ≠ (0, 0) ∧
      (infoBlock (ampA₁ θ₀) (ampB₁ θ₀)).PosDef ∧
      IsLADNoise P ε vanishMedianPDF ∧
      vanishMedianPDF 0 = 0 ∧
      4 * vanishMedianPDF 0 ^ 2 = 0 ∧
      (¬ ∃ c : ℝ, (4 * vanishMedianPDF 0 ^ 2) * c = 1) ∧
      (4 * vanishMedianPDF 0 ^ 2)⁻¹ • (infoBlock (ampA₁ θ₀) (ampB₁ θ₀))⁻¹ = 0 ∧
      multivariateGaussian (0 : ParamOne)
          ((4 * vanishMedianPDF 0 ^ 2)⁻¹ • (infoBlock (ampA₁ θ₀) (ampB₁ θ₀))⁻¹) =
        Measure.dirac 0 ∧
      IsInteriorParam K θ₂ ∧
      IsIdentifiableMultiParam θ₂ ∧
      (infoMatrix θ₂).PosDef ∧
      (4 * vanishMedianPDF 0 ^ 2)⁻¹ • (infoMatrix θ₂)⁻¹ = 0 ∧
      multivariateGaussian (0 : Param 2)
          ((4 * vanishMedianPDF 0 ^ 2)⁻¹ • (infoMatrix θ₂)⁻¹) =
        Measure.dirac 0 := by
  intro Ω P ε K θ₀ θ₂
  have hpi2_lt : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hpi4_lt : Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]
  have hint0 : IsInteriorParamOne K θ₀ := by
    refine ⟨isCompact_Icc, mem_interior_paramBoxOne_iff.mpr ?_⟩
    simp only [θ₀, K, ampA₁_eq, ampB₁_eq, freqL₁_eq, freqM₁_eq, interior_Icc, Set.mem_Ioo,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      ⟨by positivity, hpi2_lt⟩, ⟨by positivity, hpi2_lt⟩⟩
  have hAB0 : (ampA₁ θ₀, ampB₁ θ₀) ≠ (0, 0) := by
    intro h
    have h0 := congrArg Prod.fst h
    simp [θ₀, ampA₁_eq] at h0
  have hpd1 : (infoBlock (ampA₁ θ₀) (ampB₁ θ₀)).PosDef := posDef_infoBlock hAB0
  have hnoise : IsLADNoise P ε vanishMedianPDF := isLADNoise_vanishMedianMeasure
  have hg0 : vanishMedianPDF 0 = 0 := vanishMedianPDF_zero
  have h4g0 : 4 * vanishMedianPDF 0 ^ 2 = 0 := by simp [hg0]
  have hno_inv : ¬ ∃ c : ℝ, (4 * vanishMedianPDF 0 ^ 2) * c = 1 := by
    rintro ⟨c, hc⟩; rw [h4g0, zero_mul] at hc; norm_num at hc
  have hcov1 : (4 * vanishMedianPDF 0 ^ 2)⁻¹ • (infoBlock (ampA₁ θ₀) (ampB₁ θ₀))⁻¹ = 0 := by
    rw [h4g0, inv_zero, zero_smul]
  have hgauss1 :
      multivariateGaussian (0 : ParamOne)
          ((4 * vanishMedianPDF 0 ^ 2)⁻¹ • (infoBlock (ampA₁ θ₀) (ampB₁ θ₀))⁻¹) =
        Measure.dirac 0 := by
    rw [hcov1, TauCeti.Probability.multivariateGaussian_zero_right]
  have hint2 : IsInteriorParam K θ₂ := by
    refine isInteriorParam_iff_coords.mpr ⟨isCompact_Icc, fun k ↦ ?_⟩
    fin_cases k <;>
      simp only [θ₂, K, ampA_eq, ampB_eq, freqL_eq, freqM_eq, interior_Icc, Set.mem_Ioo]
    · exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
        ⟨by positivity, hpi2_lt⟩, ⟨by positivity, hpi2_lt⟩⟩
    · exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
        ⟨by positivity, hpi4_lt⟩, ⟨by positivity, hpi4_lt⟩⟩
  have hid2 : IsIdentifiableMultiParam θ₂ := by
    refine isIdentifiableMultiParam_iff.mpr ⟨fun k ↦ ?_, fun m n hmn h ↦ ?_⟩
    · fin_cases k <;> intro h <;> exact one_ne_zero (congrArg Prod.fst h)
    · fin_cases m <;> fin_cases n
      · exact hmn rfl
      · have := congrArg Prod.fst h
        simp only [θ₂, freqL_eq] at this
        linarith [Real.pi_pos]
      · have := congrArg Prod.fst h
        simp only [θ₂, freqL_eq] at this
        linarith [Real.pi_pos]
      · exact hmn rfl
  have hpd2 : (infoMatrix θ₂).PosDef := posDef_infoMatrix hid2.1
  have hcov2 : (4 * vanishMedianPDF 0 ^ 2)⁻¹ • (infoMatrix θ₂)⁻¹ = 0 := by
    rw [h4g0, inv_zero, zero_smul]
  have hgauss2 :
      multivariateGaussian (0 : Param 2)
          ((4 * vanishMedianPDF 0 ^ 2)⁻¹ • (infoMatrix θ₂)⁻¹) =
        Measure.dirac 0 := by
    rw [hcov2, TauCeti.Probability.multivariateGaussian_zero_right]
  exact ⟨hint0, hAB0, hpd1, hnoise, hg0, h4g0, hno_inv, hcov1, hgauss1,
    hint2, hid2, hpd2, hcov2, hgauss2⟩

/-- **Counterexample 3a (multi-component permutation symmetry)**:
on the `Simulation.tex` (`\eqref{2comp}`) parameters ($p = 2$, $K = [-10, 10]$, standard Gaussian
noise), `IsInteriorParam K θ₀`, `IsIdentifiableMultiParam θ₀`, and `IsLADNoise` hold, swapping
components fixes `ladObjective` while moving $\theta_0$ strictly away from itself, and
conditionally swapping a measurable global LAD minimizer `θ_hat₀` yields a measurable global LAD
minimizer `θ_hat_swap` satisfying $1/2 < \mathrm{dist}(\hat{\theta}_{\mathrm{swap}}, \theta_0)$
everywhere. -/
theorem erratum_multi_permutation_symmetry :
    let Ω := ℕ × ℕ → ℝ
    let P : Measure Ω := Measure.infinitePi (fun _ : ℕ × ℕ ↦ gaussianReal 0 1)
    let ε : ℕ × ℕ → Ω → ℝ := fun ts ω ↦ ω ts
    let K : Set ℝ := Set.Icc (-10 : ℝ) 10
    let θ₀ : Param 2 := WithLp.toLp 2 (fun x : Fin 2 × Fin 4 ↦ match x.1, x.2 with
      | 0, 0 => 4.2 | 0, 1 => 3.6 | 0, 2 => 1.1 | 0, 3 => 1.9
      | 1, 0 => 3.3 | 1, 1 => 2.7 | 1, 2 => 0.24 | 1, 3 => 0.36)
    let y : ℕ → ℕ → Ω → ℝ := observedSignal θ₀ ε
    IsInteriorParam K θ₀ ∧
      IsIdentifiableMultiParam θ₀ ∧
      IsLADNoise P ε (gaussianPDFReal 0 1) ∧
      0 < gaussianPDFReal 0 1 0 ∧
      permuteParam (Equiv.swap 0 1) θ₀ ≠ θ₀ ∧
      (∀ T S ω, ladObjective y T S ω (permuteParam (Equiv.swap 0 1) θ₀) =
        ladObjective y T S ω θ₀) ∧
      ∃ θ_hat : ℕ → ℕ → Ω → Param 2,
        (∀ T S, Measurable (θ_hat T S)) ∧
        (∀ T S ω, θ_hat T S ω ∈ paramBox K 2 ∧
          IsMinOn (ladObjective y T S ω) (paramBox K 2) (θ_hat T S ω)) ∧
        ∀ T S ω, 1 / 2 < dist (θ_hat T S ω) θ₀ := by
  intro Ω P ε K θ₀ y
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hint : IsInteriorParam K θ₀ := by
    refine isInteriorParam_iff_coords.mpr ⟨isCompact_Icc, fun k ↦ ?_⟩
    fin_cases k <;>
      simp only [θ₀, K, ampA_eq, ampB_eq, freqL_eq, freqM_eq, interior_Icc, Set.mem_Ioo] <;>
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
        ⟨by norm_num, by linarith⟩, ⟨by norm_num, by linarith⟩⟩
  have hid : IsIdentifiableMultiParam θ₀ := by
    refine isIdentifiableMultiParam_iff.mpr ⟨fun k ↦ ?_, fun m n hmn h ↦ ?_⟩
    · fin_cases k <;> intro h <;> have hf := congrArg Prod.fst h <;>
        simp [θ₀, ampA_eq] at hf <;> norm_num at hf
    · fin_cases m <;> fin_cases n
      · exact hmn rfl
      · have hf := congrArg Prod.fst h; simp [θ₀, freqL_eq] at hf; norm_num at hf
      · have hf := congrArg Prod.fst h; simp [θ₀, freqL_eq] at hf; norm_num at hf
      · exact hmn rfl
  have hnoise : IsLADNoise P ε (gaussianPDFReal 0 1) := isLADNoise_infinitePi_stdGaussian
  have hg0 : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hdist_swap : (1.54 : ℝ) ≤ dist (permuteParam σ θ₀) θ₀ := by
    have hcoord : ‖(permuteParam σ θ₀ - θ₀) (0, 3)‖ ≤ ‖permuteParam σ θ₀ - θ₀‖ :=
      PiLp.norm_apply_le (permuteParam σ θ₀ - θ₀) (0, 3)
    have hval : (permuteParam σ θ₀ - θ₀) (0, 3) = 0.36 - 1.9 := by
      simp [σ, θ₀, permuteParam_apply]
    rw [dist_eq_norm]
    calc (1.54 : ℝ) = |0.36 - 1.9| := by norm_num
      _ = ‖(permuteParam σ θ₀ - θ₀) (0, 3)‖ := by rw [hval, Real.norm_eq_abs]
      _ ≤ ‖permuteParam σ θ₀ - θ₀‖ := hcoord
  have hswap_ne : permuteParam σ θ₀ ≠ θ₀ := fun h ↦ by
    rw [h, dist_self] at hdist_swap; norm_num at hdist_swap
  have hswap_lad : ∀ T S ω, ladObjective y T S ω (permuteParam σ θ₀) = ladObjective y T S ω θ₀ :=
    fun T S ω ↦ ladObjective_permuteParam y T S ω σ θ₀
  have hy_meas : ∀ t s, Measurable (y t s) := fun t s ↦
    measurable_const.add (hnoise.measurable t s)
  obtain ⟨θ_hat₀, hmeas₀, hmin₀⟩ := exists_measurable_ladMinimizer_paramBox (K := K) hy_meas
    ⟨0, by norm_num [K]⟩ isCompact_Icc
  let θ_hat_swap : ℕ → ℕ → Ω → Param 2 := fun T S ω ↦
    if dist (θ_hat₀ T S ω) θ₀ ≤ 1 / 2 then permuteParam σ (θ_hat₀ T S ω) else θ_hat₀ T S ω
  refine ⟨hint, hid, hnoise, hg0, hswap_ne, hswap_lad, θ_hat_swap, ?_, ?_, ?_⟩
  · intro T S
    have hpred : MeasurableSet {ω : Ω | dist (θ_hat₀ T S ω) θ₀ ≤ 1 / 2} := by
      have hm : Measurable (fun ω ↦ dist (θ_hat₀ T S ω) θ₀) :=
        (continuous_id.dist continuous_const).measurable.comp (hmeas₀ T S)
      exact measurableSet_le hm measurable_const
    exact Measurable.ite hpred
      ((permuteParam σ).continuous.measurable.comp (hmeas₀ T S)) (hmeas₀ T S)
  · intro T S ω
    obtain ⟨hmem, hmin⟩ := hmin₀ T S ω
    by_cases hclose : dist (θ_hat₀ T S ω) θ₀ ≤ 1 / 2
    · simp only [θ_hat_swap, hclose, ↓reduceIte]
      refine ⟨permuteParam_mem_paramBox_iff.mpr hmem, fun θ hθ ↦ ?_⟩
      rw [ladObjective_permuteParam]; exact hmin hθ
    · simp only [θ_hat_swap, hclose, ↓reduceIte]; exact ⟨hmem, hmin⟩
  · intro T S ω
    by_cases hclose : dist (θ_hat₀ T S ω) θ₀ ≤ 1 / 2
    · simp only [θ_hat_swap, hclose, ↓reduceIte]
      have htri := dist_triangle (permuteParam σ θ₀) (permuteParam σ (θ_hat₀ T S ω)) θ₀
      rw [dist_permuteParam_permuteParam, dist_comm θ₀ (θ_hat₀ T S ω)] at htri
      linarith
    · simp only [θ_hat_swap, hclose, ↓reduceIte]
      exact lt_of_not_ge hclose

/-- **Counterexample 3b (colliding frequencies in a multi-component model)**:
when $p = 2$ and two components share the same frequency pair $(\pi/2, \pi/2)$, distinct interior
nonzero-amplitude parameters $\theta_0 = ((1, 0, \pi/2, \pi/2), (1, 0, \pi/2, \pi/2))$ and
$\theta_1 = ((1.8, 0, \pi/2, \pi/2), (0.2, 0, \pi/2, \pi/2))$ produce identical observation arrays
and sample LAD objectives, $\theta_1$ minimizes the expected LAD objective over `paramBox K 2`,
yet $\theta_1$ stays at distance $\ge 1$ from the entire $S_2$-orbit of $\theta_0$, so no
estimator of the observations can be strongly consistent for both $\theta_0$ and $\theta_1$ even
modulo $S_2$-alignment. -/
theorem erratum_colliding_frequencies :
    let Ω := ℕ × ℕ → ℝ
    let P : Measure Ω := Measure.infinitePi (fun _ : ℕ × ℕ ↦ gaussianReal 0 1)
    let ε : ℕ × ℕ → Ω → ℝ := fun ts ω ↦ ω ts
    let K : Set ℝ := Set.Icc (-4 : ℝ) 4
    let θ₀ : Param 2 := WithLp.toLp 2 (fun x : Fin 2 × Fin 4 ↦ match x.1, x.2 with
      | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => Real.pi / 2 | 0, 3 => Real.pi / 2
      | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => Real.pi / 2 | 1, 3 => Real.pi / 2)
    let θ₁ : Param 2 := WithLp.toLp 2 (fun x : Fin 2 × Fin 4 ↦ match x.1, x.2 with
      | 0, 0 => 1.8 | 0, 1 => 0 | 0, 2 => Real.pi / 2 | 0, 3 => Real.pi / 2
      | 1, 0 => 0.2 | 1, 1 => 0 | 1, 2 => Real.pi / 2 | 1, 3 => Real.pi / 2)
    let y : ℕ → ℕ → Ω → ℝ := observedSignal θ₀ ε
    IsInteriorParam K θ₀ ∧
      IsInteriorParam K θ₁ ∧
      (∀ k, (ampA θ₀ k, ampB θ₀ k) ≠ (0, 0)) ∧
      (∀ k, (ampA θ₁ k, ampB θ₁ k) ≠ (0, 0)) ∧
      IsLADNoise P ε (gaussianPDFReal 0 1) ∧
      0 < gaussianPDFReal 0 1 0 ∧
      observedSignal θ₁ ε = y ∧
      (∀ T S ω, ladObjective y T S ω θ₁ = ladObjective y T S ω θ₀) ∧
      (∀ T S, IsMinOn (fun θ ↦ ∫ ω, ladObjective y T S ω θ ∂P) (paramBox K 2) θ₁) ∧
      (∀ σ : Equiv.Perm (Fin 2), 1 ≤ dist (permuteParam σ θ₁) θ₀) ∧
      ∀ est : (ℕ → ℕ → Ω → ℝ) → ℕ → ℕ → Ω → Param 2, ∀ T S ω,
        1 / 2 ≤ dist (permuteParam (alignPerm θ₀ (est (observedSignal θ₀ ε) T S ω))
          (est (observedSignal θ₀ ε) T S ω)) θ₀ ∨
        1 / 2 ≤ dist (permuteParam (alignPerm θ₁ (est (observedSignal θ₁ ε) T S ω))
          (est (observedSignal θ₁ ε) T S ω)) θ₁ := by
  intro Ω P ε K θ₀ θ₁ y
  have hpi2_lt : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  have hint0 : IsInteriorParam K θ₀ := by
    refine isInteriorParam_iff_coords.mpr ⟨isCompact_Icc, fun k ↦ ?_⟩
    fin_cases k <;>
      simp only [θ₀, K, ampA_eq, ampB_eq, freqL_eq, freqM_eq, interior_Icc, Set.mem_Ioo] <;>
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
        ⟨by positivity, hpi2_lt⟩, ⟨by positivity, hpi2_lt⟩⟩
  have hint1 : IsInteriorParam K θ₁ := by
    refine isInteriorParam_iff_coords.mpr ⟨isCompact_Icc, fun k ↦ ?_⟩
    fin_cases k <;>
      simp only [θ₁, K, ampA_eq, ampB_eq, freqL_eq, freqM_eq, interior_Icc, Set.mem_Ioo] <;>
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
        ⟨by positivity, hpi2_lt⟩, ⟨by positivity, hpi2_lt⟩⟩
  have hAB0 : ∀ k, (ampA θ₀ k, ampB θ₀ k) ≠ (0, 0) := fun k ↦ by
    fin_cases k <;> intro h <;> have hf := congrArg Prod.fst h <;> simp [θ₀, ampA_eq] at hf
  have hAB1 : ∀ k, (ampA θ₁ k, ampB θ₁ k) ≠ (0, 0) := fun k ↦ by
    fin_cases k <;> intro h <;> have hf := congrArg Prod.fst h <;>
      simp [θ₁, ampA_eq] at hf <;> norm_num at hf
  have hnoise : IsLADNoise P ε (gaussianPDFReal 0 1) := isLADNoise_infinitePi_stdGaussian
  have hg0 : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have hsig : ∀ t s, sinusoidSignal θ₁ t s = sinusoidSignal θ₀ t s := fun t s ↦ by
    simp only [sinusoidSignal_eq_sum, Fin.sum_univ_two, θ₀, θ₁, ampA_eq, ampB_eq,
      freqL_eq, freqM_eq]
    ring
  have hy_eq : observedSignal θ₁ ε = y := by
    ext t s ω; simp only [y, observedSignal_eq, hsig t s]
  have hlad_eq : ∀ T S ω, ladObjective y T S ω θ₁ = ladObjective y T S ω θ₀ := fun T S ω ↦ by
    simp only [ladObjective_eq, hsig]
  have hexp_min : ∀ T S,
      IsMinOn (fun θ ↦ ∫ ω, ladObjective y T S ω θ ∂P) (paramBox K 2) θ₁ := fun T S θ _ ↦
    isMin_expected_ladObjective hnoise hsig T S θ
  have hsep : ∀ σ : Equiv.Perm (Fin 2), 1 ≤ dist (permuteParam σ θ₁) θ₀ := fun σ ↦ by
    let z : Param 2 := permuteParam σ θ₁ - θ₀
    have hnorm_sq : ‖z‖ ^ 2 = ∑ x : Fin 2 × Fin 4, (z x) ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _ ↦ ℝ) z
    let S2 : Finset (Fin 2 × Fin 4) := {(0, 0), (1, 0)}
    have hsub : S2 ⊆ Finset.univ := Finset.subset_univ _
    have hsum_le : ∑ x ∈ S2, (z x) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [hnorm_sq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have hS2_eq : ∑ x ∈ S2, (z x) ^ 2 = (z (0, 0)) ^ 2 + (z (1, 0)) ^ 2 := by
      rw [Finset.sum_pair (by decide)]
    have hval_sq : (z (0, 0)) ^ 2 + (z (1, 0)) ^ 2 = 1.28 := by
      have h01 : σ⁻¹ 0 ≠ σ⁻¹ 1 := σ⁻¹.injective.ne (by decide)
      have hz0 : z (0, 0) = θ₁ (σ⁻¹ 0, 0) - 1 := by simp [z, θ₀, permuteParam_apply]
      have hz1 : z (1, 0) = θ₁ (σ⁻¹ 1, 0) - 1 := by simp [z, θ₀, permuteParam_apply]
      rw [hz0, hz1]
      have h0_cases : σ⁻¹ 0 = 0 ∨ σ⁻¹ 0 = 1 := by omega
      have h1_cases : σ⁻¹ 1 = 0 ∨ σ⁻¹ 1 = 1 := by omega
      rcases h0_cases with h0 | h0 <;> rcases h1_cases with h1 | h1
      · exact absurd (h0.trans h1.symm) h01
      · simp [θ₁, h0, h1]; norm_num
      · simp [θ₁, h0, h1]; norm_num
      · exact absurd (h0.trans h1.symm) h01
    have h1_le_sq : 1 ≤ ‖z‖ ^ 2 := by linarith
    rw [dist_eq_norm, ← sq_le_sq₀ (by norm_num) (norm_nonneg z)]
    simpa using h1_le_sq
  refine ⟨hint0, hint1, hAB0, hAB1, hnoise, hg0, hy_eq, hlad_eq, hexp_min, hsep, ?_⟩
  intro est T S ω
  let θ_hat := est y T S ω
  let σ₀ := alignPerm θ₀ θ_hat
  let σ₁ := alignPerm θ₁ θ_hat
  have h1 : dist (permuteParam σ₁ θ_hat) θ₁ =
      dist (permuteParam σ₀ θ_hat) (permuteParam (σ₀ * σ₁⁻¹) θ₁) := by
    calc dist (permuteParam σ₁ θ_hat) θ₁
        = dist (permuteParam (σ₀ * σ₁⁻¹) (permuteParam σ₁ θ_hat))
            (permuteParam (σ₀ * σ₁⁻¹) θ₁) :=
          (dist_permuteParam_permuteParam (σ₀ * σ₁⁻¹) _ _).symm
      _ = dist (permuteParam σ₀ θ_hat) (permuteParam (σ₀ * σ₁⁻¹) θ₁) := by
          rw [← permuteParam_mul_apply, mul_assoc, inv_mul_cancel, mul_one]
  have htri : dist (permuteParam (σ₀ * σ₁⁻¹) θ₁) θ₀ ≤
      dist (permuteParam (σ₀ * σ₁⁻¹) θ₁) (permuteParam σ₀ θ_hat) +
        dist (permuteParam σ₀ θ_hat) θ₀ :=
    dist_triangle _ _ _
  rw [dist_comm (permuteParam (σ₀ * σ₁⁻¹) θ₁) (permuteParam σ₀ θ_hat), ← h1] at htri
  have hsum_ge : 1 ≤ dist (permuteParam σ₀ θ_hat) θ₀ + dist (permuteParam σ₁ θ_hat) θ₁ :=
    (hsep (σ₀ * σ₁⁻¹)).trans (by linarith)
  simp only [hy_eq]
  change 1 / 2 ≤ dist (permuteParam σ₀ θ_hat) θ₀ ∨
    1 / 2 ≤ dist (permuteParam σ₁ θ_hat) θ₁
  by_contra hnot
  push Not at hnot
  linarith

end Papers.arxiv_2301_03229
