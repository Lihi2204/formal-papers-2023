module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lachlan C. Astfalck, Adam M. Sykulski,
   Edward J. Cripps, "Debiasing Welch's Method for Spectral Density Estimation",
   arXiv:2312.13643 (v1), https://arxiv.org/abs/2312.13643. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Parametric Spectral Models, Matérn Fourier Inversion, and Wave Attenuation Applications

Formalization of Sections 4 through 6 parametric models and physical applications from Lachlan C.
Astfalck, Adam M. Sykulski, and Edward J. Cripps, *Debiasing Welch's Method for Spectral Density
Estimation* (`arXiv:2312.13643v1`), proved under standard Lean axioms:

- Causal $\mathrm{AR}(p)$ and Percival–Walden (1993) $\mathrm{AR}(4)$ power spectral densities
  (Section 4.1).
- Unnormalized Matérn spectral density $f(\omega) = \sigma^2 / (\omega^2 + \lambda^2)^{\nu + 1/2}$,
  strict decrease on $[0, \infty)$, log-linear high-frequency decay $-(2\nu + 1)$ (Sections 4.2
  and 6), Euclidean Fourier-inversion bridge to `PaperLib.Analysis.Fourier.MaternKernel`, and a
  concrete Section 4.2 autocovariance discrepancy witness
  (`matern_fourierInversion_ne_printedMaternAutocov`; see `README.md#formalization-notes`).
- Shallow-water wave pressure attenuation $\Lambda_p(z; k) = \cosh(k(d+z))/\cosh(kd)$ and
  surface wave spectrum inversion (Section 5, Equation (17)).
-/

public section

open ComplexConjugate Filter Finset MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2312_13643

/-! ### Autoregressive, Matérn, and coastal wave pressure attenuation models -/
section ParametricModelsAndApplications

/-- Autoregressive transfer denominator $1 - \sum_{j=1}^p \phi_j e^{-i \omega j \Delta}$. -/
noncomputable def arTransferDenom (Δ : ℝ) (p : ℕ) (ϕ : Fin p → ℝ) (ω : ℝ) : ℂ :=
  1 - ∑ j : Fin p, (ϕ j : ℂ) *
    Complex.exp (-Complex.I * (ω : ℂ) * (((j : ℕ) + 1 : ℕ) : ℂ) * (Δ : ℂ))
/-- Function-level definitional equality for `arTransferDenom`. -/
lemma arTransferDenom_def (Δ : ℝ) (p : ℕ) (ϕ : Fin p → ℝ) :
    arTransferDenom Δ p ϕ = fun ω : ℝ ↦
      1 - ∑ j : Fin p, (ϕ j : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (((j : ℕ) + 1 : ℕ) : ℂ) * (Δ : ℂ)) := by rfl
/-- Pointwise evaluation of `arTransferDenom` at frequency $\omega$. -/
@[simp, grind =] lemma arTransferDenom_apply (Δ : ℝ) (p : ℕ) (ϕ : Fin p → ℝ) (ω : ℝ) :
    arTransferDenom Δ p ϕ ω =
      1 - ∑ j : Fin p, (ϕ j : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (((j : ℕ) + 1 : ℕ) : ℂ) * (Δ : ℂ)) := by rfl
/-- Conjugate symmetry of `arTransferDenom`: $A(-\omega) = \overline{A(\omega)}$. -/
@[grind =] theorem arTransferDenom_neg (Δ : ℝ) (p : ℕ) (ϕ : Fin p → ℝ) (ω : ℝ) :
    arTransferDenom Δ p ϕ (-ω) = conj (arTransferDenom Δ p ϕ ω) := by
  simp only [arTransferDenom_apply, Complex.ofReal_neg, map_sub, map_one, map_sum, map_mul,
    Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by congr 2; simp

/-- Theoretical power spectral density of a causal $\mathrm{AR}(p)$ process. -/
noncomputable def arSpectralDensity (Δ σ : ℝ) (p : ℕ) (ϕ : Fin p → ℝ) (ω : ℝ) : ℝ :=
  Δ * σ ^ 2 / ‖arTransferDenom Δ p ϕ ω‖ ^ 2
/-- Function-level definitional equality for `arSpectralDensity`. -/
lemma arSpectralDensity_def (Δ σ : ℝ) (p : ℕ) (ϕ : Fin p → ℝ) :
    arSpectralDensity Δ σ p ϕ = fun ω : ℝ ↦ Δ * σ ^ 2 / ‖arTransferDenom Δ p ϕ ω‖ ^ 2 := by rfl
/-- Pointwise evaluation of `arSpectralDensity` at frequency $\omega$. -/
@[simp, grind =] lemma arSpectralDensity_apply (Δ σ : ℝ) (p : ℕ) (ϕ : Fin p → ℝ) (ω : ℝ) :
    arSpectralDensity Δ σ p ϕ ω = Δ * σ ^ 2 / ‖arTransferDenom Δ p ϕ ω‖ ^ 2 := by rfl
/-- Nonnegativity of `arSpectralDensity` for $\Delta \ge 0$. -/
theorem arSpectralDensity_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) (σ : ℝ) (p : ℕ) (ϕ : Fin p → ℝ) (ω : ℝ) :
    0 ≤ arSpectralDensity Δ σ p ϕ ω := by rw [arSpectralDensity_apply]; positivity
/-- Evenness of `arSpectralDensity`:
$f_{\mathrm{AR}(p)}(-\omega) = f_{\mathrm{AR}(p)}(\omega)$. -/
@[grind =] theorem arSpectralDensity_neg (Δ σ : ℝ) (p : ℕ) (ϕ : Fin p → ℝ) (ω : ℝ) :
    arSpectralDensity Δ σ p ϕ (-ω) = arSpectralDensity Δ σ p ϕ ω := by
  simp only [arSpectralDensity_apply, arTransferDenom_neg, Complex.norm_conj]
/-- Strict positivity of `arSpectralDensity` when $\Delta > 0$, $\sigma \ne 0$, and the transfer
denominator is nonzero at $\omega$. -/
theorem arSpectralDensity_pos {Δ σ : ℝ} (hΔ : 0 < Δ) (hσ : σ ≠ 0) {p : ℕ} {ϕ : Fin p → ℝ}
    {ω : ℝ} (hdenom : arTransferDenom Δ p ϕ ω ≠ 0) :
    0 < arSpectralDensity Δ σ p ϕ ω := by
  rw [arSpectralDensity_apply]
  exact div_pos (mul_pos hΔ (sq_pos_of_ne_zero hσ))
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hdenom))

/-- Percival and Walden's canonical $\mathrm{AR}(4)$ coefficient vector. -/
def percivalWaldenAR4Coeffs : Fin 4 → ℝ := ![2.7607, -3.8106, 2.6535, -0.9238]
/-- Definitional equality for `percivalWaldenAR4Coeffs`. -/
lemma percivalWaldenAR4Coeffs_def :
    percivalWaldenAR4Coeffs = ![2.7607, -3.8106, 2.6535, -0.9238] := by rfl
/-- Evaluation of `arTransferDenom` at $\omega = 0$ for `percivalWaldenAR4Coeffs`. -/
theorem percivalWalden_arTransferDenom_zero (Δ : ℝ) :
    arTransferDenom Δ 4 percivalWaldenAR4Coeffs 0 = (0.3202 : ℂ) := by
  rw [arTransferDenom_apply, percivalWaldenAR4Coeffs_def, Fin.sum_univ_four]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num
/-- Strict positivity of Percival and Walden's $\mathrm{AR}(4)$ spectral density at $\omega = 0$
for $\Delta = 1$ and $\sigma = 1$. -/
theorem percivalWalden_arSpectralDensity_zero_pos :
    0 < arSpectralDensity 1 1 4 percivalWaldenAR4Coeffs 0 := by
  refine arSpectralDensity_pos zero_lt_one one_ne_zero ?_
  rw [percivalWalden_arTransferDenom_zero]; norm_num

/-- Unnormalized Matérn power spectral density $\sigma^2 / (\omega^2 + \lambda^2)^{\nu + 1/2}$. -/
noncomputable def maternSpectralDensity (σ lam ν ω : ℝ) : ℝ :=
  σ ^ 2 / (ω ^ 2 + lam ^ 2) ^ (ν + 1 / 2)
/-- Function-level definitional equality for `maternSpectralDensity`. -/
lemma maternSpectralDensity_def (σ lam ν : ℝ) :
    maternSpectralDensity σ lam ν = fun ω : ℝ ↦ σ ^ 2 / (ω ^ 2 + lam ^ 2) ^ (ν + 1 / 2) := by rfl
/-- Pointwise evaluation of `maternSpectralDensity` at frequency $\omega$. -/
@[simp, grind =] lemma maternSpectralDensity_apply (σ lam ν ω : ℝ) :
    maternSpectralDensity σ lam ν ω = σ ^ 2 / (ω ^ 2 + lam ^ 2) ^ (ν + 1 / 2) := by rfl
/-- Evenness of `maternSpectralDensity`: $f(-\omega) = f(\omega)$. -/
@[grind =] theorem maternSpectralDensity_neg (σ lam ν ω : ℝ) :
    maternSpectralDensity σ lam ν (-ω) = maternSpectralDensity σ lam ν ω := by
  simp only [maternSpectralDensity_apply, neg_sq]
/-- Strict positivity of `maternSpectralDensity` for $\sigma \ne 0$ and $\lambda > 0$. -/
theorem maternSpectralDensity_pos {σ lam : ℝ} (hσ : σ ≠ 0) (hlam : 0 < lam) (ν ω : ℝ) :
    0 < maternSpectralDensity σ lam ν ω := by
  rw [maternSpectralDensity_apply]
  have hbase : 0 < ω ^ 2 + lam ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg ω) (sq_pos_of_pos hlam)
  exact div_pos (sq_pos_of_ne_zero hσ) (Real.rpow_pos_of_pos hbase _)
/-- Strict decrease of `maternSpectralDensity` on $[0, \infty)$ when $\sigma \ne 0$,
$\lambda > 0$, and $\nu + 1/2 > 0$. -/
theorem maternSpectralDensity_strictAntiOn {σ lam ν : ℝ} (hσ : σ ≠ 0) (hlam : 0 < lam)
    (hν : 0 < ν + 1 / 2) :
    StrictAntiOn (maternSpectralDensity σ lam ν) (Set.Ici 0) := by
  intro ω₁ hω₁ ω₂ hω₂ hlt; rw [maternSpectralDensity_apply, maternSpectralDensity_apply]
  have hbase₁ : 0 < ω₁ ^ 2 + lam ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg ω₁) (sq_pos_of_pos hlam)
  have hsq_lt : ω₁ ^ 2 < ω₂ ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg hω₁, abs_of_nonneg hω₂]; exact hlt)
  have hpow_lt : (ω₁ ^ 2 + lam ^ 2) ^ (ν + 1 / 2) < (ω₂ ^ 2 + lam ^ 2) ^ (ν + 1 / 2) :=
    Real.rpow_lt_rpow hbase₁.le (by linarith) hν
  exact div_lt_div_of_pos_left (sq_pos_of_ne_zero hσ) (Real.rpow_pos_of_pos hbase₁ _) hpow_lt
/-- **Asymptotic log-linear spectral decay of the Matérn process.** For $\sigma > 0$ and
$\lambda > 0$, $\lim_{\omega \to \infty} \frac{\log f(\omega)}{\log \omega} = -(2\nu + 1)$. -/
theorem tendsto_log_maternSpectralDensity_div_log {σ lam : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (ν : ℝ) :
    Filter.Tendsto (fun ω : ℝ ↦ Real.log (maternSpectralDensity σ lam ν ω) / Real.log ω)
      Filter.atTop (nhds (-(2 * ν + 1))) := by
  have h_ev :
      (fun ω : ℝ ↦ Real.log (maternSpectralDensity σ lam ν ω) / Real.log ω) =ᶠ[Filter.atTop]
        fun ω : ℝ ↦ (Real.log (σ ^ 2) - (ν + 1 / 2) * Real.log (1 + (lam / ω) ^ 2)) *
          (Real.log ω)⁻¹ - (2 * ν + 1) := by
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with ω hω1
    have hω0 : 0 < ω := zero_lt_one.trans hω1
    have hlog_ne : Real.log ω ≠ 0 := (Real.log_pos hω1).ne'
    have h1_pos : 0 < 1 + (lam / ω) ^ 2 := by positivity
    have hbase : ω ^ 2 + lam ^ 2 = ω ^ 2 * (1 + (lam / ω) ^ 2) := by field_simp [hω0.ne']
    have hbase_pos : 0 < ω ^ 2 + lam ^ 2 := by positivity
    have hrpow_pos : 0 < (ω ^ 2 + lam ^ 2) ^ (ν + 1 / 2) := Real.rpow_pos_of_pos hbase_pos _
    have hlog_ω2 : Real.log (ω ^ 2) = 2 * Real.log ω := by
      rw [sq, Real.log_mul hω0.ne' hω0.ne']; ring
    rw [maternSpectralDensity_apply, Real.log_div (sq_pos_of_pos hσ).ne' hrpow_pos.ne',
      Real.log_rpow hbase_pos, hbase, Real.log_mul (sq_pos_of_pos hω0).ne' h1_pos.ne', hlog_ω2]
    field_simp [hlog_ne]; ring
  refine Filter.Tendsto.congr' h_ev.symm ?_
  have h_one_add : Filter.Tendsto (fun ω : ℝ ↦ 1 + (lam / ω) ^ 2) Filter.atTop (nhds 1) := by
    have h_div : Filter.Tendsto (fun ω : ℝ ↦ lam / ω) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    simpa using tendsto_const_nhds.add (h_div.pow 2)
  have h_log_term :
      Filter.Tendsto (fun ω : ℝ ↦ Real.log (1 + (lam / ω) ^ 2)) Filter.atTop (nhds 0) := by
    simpa only [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp h_one_add
  have h_num := tendsto_const_nhds (x := Real.log (σ ^ 2)) |>.sub
    (tendsto_const_nhds (x := ν + 1 / 2) |>.mul h_log_term)
  simpa only [mul_zero, zero_sub, Function.comp_def] using
    (h_num.mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)).sub
      (tendsto_const_nhds (x := 2 * ν + 1))

private lemma norm_sq_toLp_fin1 (ω : ℝ) :
    ‖(WithLp.toLp 2 ![ω] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = ω ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

/-- **Bridge between `maternSpectralDensity` and `Real.maternSpectralDensity`.** For `0 < ν` and
`0 < lam`, the unnormalized Matérn spectral density is a constant multiple of the normalized
Euclidean Matérn spectral density `Real.maternSpectralDensity 1 ν lam`. -/
theorem maternSpectralDensity_eq_const_mul_paperLib (σ : ℝ) {lam ν : ℝ}
    (hν : 0 < ν) (hlam : 0 < lam) (ω : ℝ) :
    maternSpectralDensity σ lam ν ω =
      (σ ^ 2 * Real.sqrt Real.pi * Real.Gamma ν /
        (Real.Gamma (ν + 1 / 2) * lam ^ (2 * ν))) *
        Real.maternSpectralDensity 1 ν lam (WithLp.toLp 2 ![ω]) := by
  rw [maternSpectralDensity_apply, Real.maternSpectralDensity_def, norm_sq_toLp_fin1]
  simp only [Nat.cast_one]
  have hpi : Real.pi ^ ((1 : ℝ) / 2) = Real.sqrt Real.pi := by rw [Real.sqrt_eq_rpow, one_div]
  have hγ1 : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν).ne'
  have hγ2 : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hlam_pow : lam ^ (2 * ν) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
  have hsqrt_pi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hadd : lam ^ 2 + ω ^ 2 = ω ^ 2 + lam ^ 2 := add_comm _ _
  rw [hpi, hadd]; field_simp [hγ1, hγ2, hlam_pow, hsqrt_pi]

/-- **Fourier inversion bridge for `maternSpectralDensity`.** For `0 < ν` and `0 < lam`, the
univariate Fourier integral of `maternSpectralDensity σ lam ν` against $e^{i \omega t}$ equals the
corresponding normalized multiple of `Real.maternCorrelation ν lam`. -/
theorem maternSpectralDensity_fourierInversion (σ : ℝ) {lam ν : ℝ}
    (hν : 0 < ν) (hlam : 0 < lam) (t : ℝ) :
    (∫ ω : ℝ, Complex.exp ((ω * t : ℂ) * Complex.I) * (maternSpectralDensity σ lam ν ω : ℂ)) =
      ((σ ^ 2 * Real.sqrt Real.pi * Real.Gamma ν /
        (Real.Gamma (ν + 1 / 2) * lam ^ (2 * ν)) : ℝ) : ℂ) *
        (Real.maternCorrelation ν lam (WithLp.toLp 2 ![t]) : ℂ) := by
  let C : ℝ := σ ^ 2 * Real.sqrt Real.pi * Real.Gamma ν /
    (Real.Gamma (ν + 1 / 2) * lam ^ (2 * ν))
  have hrew : (fun ω : ℝ ↦ Complex.exp ((ω * t : ℂ) * Complex.I) *
        (maternSpectralDensity σ lam ν ω : ℂ)) =
      fun ω : ℝ ↦ (C : ℂ) * (Complex.exp ((ω * t : ℂ) * Complex.I) *
        (Real.maternSpectralDensity 1 ν lam (WithLp.toLp 2 ![ω]) : ℂ)) := by
    ext ω; rw [maternSpectralDensity_eq_const_mul_paperLib σ hν hlam ω, Complex.ofReal_mul]
    dsimp only [C]; ring
  rw [hrew, integral_const_mul]; congr 1
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hinv := he_mp.integral_comp' (fun ω : ℝ ↦ Complex.exp ((ω * t : ℂ) * Complex.I) *
    (Real.maternSpectralDensity 1 ν lam (WithLp.toLp 2 ![ω]) : ℂ))
  have he_eq : (fun v : EuclideanSpace ℝ (Fin 1) ↦
      Complex.exp (((e v : ℝ) * t : ℂ) * Complex.I) *
        (Real.maternSpectralDensity 1 ν lam (WithLp.toLp 2 ![e v]) : ℂ)) =
      fun v : EuclideanSpace ℝ (Fin 1) ↦
        Complex.exp ((⟪v, WithLp.toLp 2 ![t]⟫_ℝ : ℂ) * Complex.I) *
          (Real.maternSpectralDensity 1 ν lam v : ℂ) := by
    ext v
    have hvec : WithLp.toLp 2 ![e v] = v := by ext i; fin_cases i; rfl
    have hinner : ⟪v, WithLp.toLp 2 ![t]⟫_ℝ = e v * t := by
      rw [PiLp.inner_apply]; simp [show e v = v 0 from rfl, mul_comm]
    rw [hvec, hinner]; push_cast; rfl
  rw [← hinv, he_eq]
  exact Real.integral_cexp_inner_mul_maternSpectralDensity_euclideanSpace 1 hν hlam
    (WithLp.toLp 2 ![t])

/-- Printed Section 4.2 Matérn autocovariance expression
$\frac{2\sigma^2}{\Gamma(\nu) 2^\nu} |\tau|^\nu K_\nu(|\tau|)$ omitting $\lambda$ inside $K_\nu$
and using the mismatched prefactor. -/
noncomputable def printedMaternAutocov (σ ν τ : ℝ) : ℝ :=
  (2 * σ ^ 2 / (Real.Gamma ν * 2 ^ ν)) * |τ| ^ ν * Real.besselK ν |τ|
/-- Function-level definitional equality for `printedMaternAutocov`. -/
lemma printedMaternAutocov_def (σ ν : ℝ) :
    printedMaternAutocov σ ν =
      fun τ : ℝ ↦ (2 * σ ^ 2 / (Real.Gamma ν * 2 ^ ν)) * |τ| ^ ν * Real.besselK ν |τ| := by rfl
/-- Pointwise evaluation of `printedMaternAutocov`. -/
@[simp, grind =] lemma printedMaternAutocov_apply (σ ν τ : ℝ) :
    printedMaternAutocov σ ν τ =
      (2 * σ ^ 2 / (Real.Gamma ν * 2 ^ ν)) * |τ| ^ ν * Real.besselK ν |τ| := by rfl

/-- **Concrete discrepancy witness for the Section 4.2 Matérn autocovariance formula**: at the
paper's parameters $\sigma = 1, \lambda = 1/10, \nu = 4/3$ and lag $\tau = 1$,
`printedMaternAutocov` is strictly smaller than (and hence unequal to) both $(2\pi)^{-1} \int
e^{i\omega\tau} f(\omega)\,\mathrm{d}\omega$ and $\int e^{i\omega\tau} f(\omega)\,\mathrm{d}\omega$.
-/
theorem matern_fourierInversion_ne_printedMaternAutocov :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 4 / 3 ∧ (0 : ℝ) < 1 / 10 ∧
      printedMaternAutocov 1 (4 / 3) 1 < ((2 * Real.pi : ℂ)⁻¹ *
        ∫ ω : ℝ, Complex.exp ((ω * 1 : ℂ) * Complex.I) *
          (maternSpectralDensity 1 (1 / 10) (4 / 3) ω : ℂ)).re ∧
      printedMaternAutocov 1 (4 / 3) 1 <
        (∫ ω : ℝ, Complex.exp ((ω * 1 : ℂ) * Complex.I) *
          (maternSpectralDensity 1 (1 / 10) (4 / 3) ω : ℂ)).re ∧
      printedMaternAutocov 1 (4 / 3) 1 ≠ ((2 * Real.pi : ℂ)⁻¹ *
        ∫ ω : ℝ, Complex.exp ((ω * 1 : ℂ) * Complex.I) *
          (maternSpectralDensity 1 (1 / 10) (4 / 3) ω : ℂ)).re ∧
      printedMaternAutocov 1 (4 / 3) 1 ≠
        (∫ ω : ℝ, Complex.exp ((ω * 1 : ℂ) * Complex.I) *
          (maternSpectralDensity 1 (1 / 10) (4 / 3) ω : ℂ)).re := by
  have hx_le (x : ℝ) (hx : 0 < x) : x ^ ((5 : ℝ) / 6) ≤ (5 / 6) * x + 1 / 6 := by
    let t : ℝ := x ^ ((1 : ℝ) / 6)
    have ht : 0 ≤ t := Real.rpow_nonneg hx.le _
    have ht6 : t ^ 6 = x := by
      dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
    have ht5 : t ^ 5 = x ^ ((5 : ℝ) / 6) := by
      dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
    have hpoly : 0 ≤ (t - 1) ^ 2 * (5 * t ^ 4 + 4 * t ^ 3 + 3 * t ^ 2 + 2 * t + 1) := by
      positivity
    nlinarith [ht5, ht6]
  have h11 : Real.Gamma (11 / 6 : ℝ) ≤ 1 := by
    rw [Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 11 / 6)]
    have hG1 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) = 1 := by
      simpa [Real.Gamma_nat_eq_factorial 0] using (Real.Gamma_eq_integral zero_lt_one).symm
    have hG2 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x = 1 := by
      have h := Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 2)
      norm_num at h
      simpa [Real.Gamma_nat_eq_factorial 1] using h.symm
    have hint1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Set.Ioi 0) :=
      integrableOn_exp_neg_Ioi 0
    have hint2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x) (Set.Ioi 0) := by
      have h := Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2)
      norm_num at h; exact h
    have hint11 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ ((11 : ℝ) / 6 - 1)) (Set.Ioi 0) :=
      Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 11 / 6)
    calc ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((11 : ℝ) / 6 - 1)
        ≤ ∫ x in Set.Ioi (0 : ℝ), ((5 / 6 : ℝ) * (Real.exp (-x) * x) +
            (1 / 6 : ℝ) * Real.exp (-x)) := by
          refine MeasureTheory.setIntegral_mono_on hint11 ((hint2.const_mul _).add
            (hint1.const_mul _)) measurableSet_Ioi fun x hx ↦ ?_
          rw [show (11 : ℝ) / 6 - 1 = 5 / 6 by norm_num]
          nlinarith [Real.exp_pos (-x), hx_le x hx]
      _ = (5 / 6 : ℝ) * 1 + (1 / 6 : ℝ) * 1 := by
          rw [MeasureTheory.integral_add (hint2.const_mul _) (hint1.const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hG2, hG1]
      _ = 1 := by norm_num
  have h43 : (1 / 4 : ℝ) < Real.Gamma (4 / 3 : ℝ) := by
    have h_int : ∫ x in Set.Ioi (1 : ℝ), Real.exp (-x) = Real.exp (-1) := by
      have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
        (f := fun x : ℝ ↦ -Real.exp (-x)) (f' := fun x : ℝ ↦ Real.exp (-x))
        (a := (1 : ℝ)) (m := (0 : ℝ))
        (continuous_neg.comp (Real.continuous_exp.comp continuous_neg)).continuousWithinAt
        (fun x _ ↦ by convert (hasDerivAt_neg x).exp.neg using 1; ring)
        (integrableOn_exp_neg_Ioi 1) (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg)
      simpa using h
    have hexp_gt : (1 / 4 : ℝ) < Real.exp (-1) := by
      have h12 : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
        linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
      have hsq : (1 / 4 : ℝ) < (Real.exp (-1 / 2)) ^ 2 := by nlinarith
      rwa [sq, ← Real.exp_add, show (-1 / 2 : ℝ) + (-1 / 2) = -1 by norm_num] at hsq
    rw [Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 4 / 3)]
    have hint43 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ ((4 : ℝ) / 3 - 1)) (Set.Ioi 0) :=
      Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 4 / 3)
    have hmono1 : ∫ x in Set.Ioi (1 : ℝ), Real.exp (-x) ≤
        ∫ x in Set.Ioi (1 : ℝ), Real.exp (-x) * x ^ ((4 : ℝ) / 3 - 1) := by
      refine MeasureTheory.setIntegral_mono_on (integrableOn_exp_neg_Ioi 1)
        (hint43.mono_set (Set.Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi fun x hx ↦ ?_
      have hrp : (1 : ℝ) ≤ x ^ ((4 : ℝ) / 3 - 1) := Real.one_le_rpow (le_of_lt hx) (by norm_num)
      nlinarith [Real.exp_pos (-x)]
    have hmono2 : ∫ x in Set.Ioi (1 : ℝ), Real.exp (-x) * x ^ ((4 : ℝ) / 3 - 1) ≤
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ ((4 : ℝ) / 3 - 1) :=
      MeasureTheory.setIntegral_mono_set hint43 (ae_restrict_of_forall_mem measurableSet_Ioi
        fun x hx ↦ mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt hx) _))
        (Eventually.of_forall (Set.Ioi_subset_Ioi zero_le_one))
    linarith
  let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 ^ 2 := by simpa [v] using norm_sq_toLp_fin1 1
    nlinarith [norm_nonneg v]
  have hv0 : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
  have hfour := maternSpectralDensity_fourierInversion 1 (by norm_num : (0 : ℝ) < 4 / 3)
    (by norm_num : (0 : ℝ) < 1 / 10) 1
  have hmatern : Real.maternCorrelation (4 / 3) (1 / 10) v =
      (2 ^ (1 - (4 / 3 : ℝ)) / Real.Gamma (4 / 3)) * ((1 / 10 : ℝ) ^ (4 / 3 : ℝ)) *
        Real.besselK (4 / 3) (1 / 10) := by
    rw [Real.maternCorrelation_of_ne_zero _ _ hv0, hv_norm, mul_one]
  have hF_re : (∫ ω : ℝ, Complex.exp ((ω * 1 : ℂ) * Complex.I) *
        (maternSpectralDensity 1 (1 / 10) (4 / 3) ω : ℂ)).re =
      (1 ^ 2 * Real.sqrt Real.pi * Real.Gamma (4 / 3) /
        (Real.Gamma (4 / 3 + 1 / 2) * (1 / 10 : ℝ) ^ (2 * (4 / 3 : ℝ)))) *
        Real.maternCorrelation (4 / 3) (1 / 10) v := by
    rw [show (∫ ω : ℝ, Complex.exp ((ω * 1 : ℂ) * Complex.I) *
        (maternSpectralDensity 1 (1 / 10) (4 / 3) ω : ℂ)) =
        ∫ ω : ℝ, Complex.exp (((ω : ℂ) * ((1 : ℝ) : ℂ)) * Complex.I) *
          (maternSpectralDensity 1 (1 / 10) (4 / 3) ω : ℂ) by simp, hfour,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hlam_ratio : (1 / 10 : ℝ) ^ (4 / 3 : ℝ) / (1 / 10 : ℝ) ^ (2 * (4 / 3 : ℝ)) =
      (10 : ℝ) ^ (4 / 3 : ℝ) := by
    have hsq : (1 / 10 : ℝ) ^ (2 * (4 / 3 : ℝ)) =
        (1 / 10 : ℝ) ^ (4 / 3 : ℝ) * (1 / 10 : ℝ) ^ (4 / 3 : ℝ) := by
      rw [two_mul, Real.rpow_add (by norm_num)]
    rw [hsq, div_mul_cancel_left₀ (Real.rpow_pos_of_pos (by norm_num) _).ne', one_div,
      Real.inv_rpow (by norm_num), inv_inv]
  have h10_gt : (20 : ℝ) < (10 : ℝ) ^ (4 / 3 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    rw [← Real.rpow_natCast ((10 : ℝ) ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hsqrt_pi : Real.sqrt Real.pi < 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  have hγ43_pos : 0 < Real.Gamma (4 / 3 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hγ11_pos : 0 < Real.Gamma (11 / 6 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hb_pos : 0 < Real.besselK (4 / 3) 1 := Real.besselK_pos _ zero_lt_one
  have hb_mono : Real.besselK (4 / 3) 1 ≤ Real.besselK (4 / 3) (1 / 10) :=
    Real.besselK_anti_right _ (by norm_num) (by norm_num)
  have hb10_pos : 0 < Real.besselK (4 / 3) (1 / 10) := lt_of_lt_of_le hb_pos hb_mono
  let c₀ : ℝ := 2 ^ (1 - (4 / 3 : ℝ))
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos two_pos _
  have hprint_eq : printedMaternAutocov 1 (4 / 3) 1 =
      c₀ * (Real.Gamma (4 / 3 : ℝ))⁻¹ * Real.besselK (4 / 3) 1 := by
    rw [printedMaternAutocov_apply, abs_one, Real.one_rpow, one_pow, mul_one, mul_one,
      show (2 : ℝ) / (Real.Gamma (4 / 3) * (2 : ℝ) ^ (4 / 3 : ℝ)) =
        c₀ * (Real.Gamma (4 / 3))⁻¹ from by
        dsimp only [c₀]; rw [Real.rpow_sub two_pos, Real.rpow_one]; ring]
  have htrue_eq : ((2 * Real.pi : ℂ)⁻¹ * ∫ ω : ℝ, Complex.exp ((ω * 1 : ℂ) * Complex.I) *
        (maternSpectralDensity 1 (1 / 10) (4 / 3) ω : ℂ)).re =
      c₀ * ((10 : ℝ) ^ (4 / 3 : ℝ) / (2 * Real.sqrt Real.pi * Real.Gamma (11 / 6))) *
        Real.besselK (4 / 3) (1 / 10) := by
    have hre : ((2 * Real.pi : ℂ)⁻¹ * ∫ ω : ℝ, Complex.exp ((ω * 1 : ℂ) * Complex.I) *
        (maternSpectralDensity 1 (1 / 10) (4 / 3) ω : ℂ)).re = (2 * Real.pi)⁻¹ *
        (∫ ω : ℝ, Complex.exp ((ω * 1 : ℂ) * Complex.I) *
          (maternSpectralDensity 1 (1 / 10) (4 / 3) ω : ℂ)).re := by
      rw [show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
    rw [hre, hF_re, hmatern, show (4 : ℝ) / 3 + 1 / 2 = 11 / 6 by norm_num]
    dsimp only [c₀]
    rw [← hlam_ratio]
    nth_rw 1 [← Real.mul_self_sqrt Real.pi_pos.le]
    have h10_pos : (0 : ℝ) < (1 / 10 : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h20_pos : (0 : ℝ) < (1 / 10 : ℝ) ^ (2 * (4 / 3 : ℝ)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hsp_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    field_simp [hγ43_pos.ne', hγ11_pos.ne', h10_pos.ne', h20_pos.ne', hsp_pos.ne']
  have hden_lt : 2 * Real.sqrt Real.pi * Real.Gamma (11 / 6) < 4 := by
    have h1 : 2 * Real.sqrt Real.pi * Real.Gamma (11 / 6) ≤ 2 * Real.sqrt Real.pi * 1 :=
      mul_le_mul_of_nonneg_left h11 (by positivity)
    linarith
  have hcoef1 : (Real.Gamma (4 / 3 : ℝ))⁻¹ < 4 := by
    rw [inv_eq_one_div, div_lt_iff₀ hγ43_pos]; linarith
  have hcoef2 : (5 : ℝ) <
      (10 : ℝ) ^ (4 / 3 : ℝ) / (2 * Real.sqrt Real.pi * Real.Gamma (11 / 6)) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  have hlt1 : printedMaternAutocov 1 (4 / 3) 1 < ((2 * Real.pi : ℂ)⁻¹ *
      ∫ ω : ℝ, Complex.exp ((ω * 1 : ℂ) * Complex.I) *
        (maternSpectralDensity 1 (1 / 10) (4 / 3) ω : ℂ)).re := by
    rw [hprint_eq, htrue_eq]
    have ha : c₀ * (Real.Gamma (4 / 3 : ℝ))⁻¹ * Real.besselK (4 / 3) 1 <
        c₀ * 4 * Real.besselK (4 / 3) 1 :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hcoef1 hc₀_pos) hb_pos
    have hb : c₀ * 4 * Real.besselK (4 / 3) 1 ≤ c₀ * 5 * Real.besselK (4 / 3) (1 / 10) :=
      mul_le_mul (by linarith) hb_mono hb_pos.le (by positivity)
    have hc : c₀ * 5 * Real.besselK (4 / 3) (1 / 10) < c₀ * ((10 : ℝ) ^ (4 / 3 : ℝ) /
        (2 * Real.sqrt Real.pi * Real.Gamma (11 / 6))) * Real.besselK (4 / 3) (1 / 10) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hcoef2 hc₀_pos) hb10_pos
    linarith
  have hpos_re : 0 < ((2 * Real.pi : ℂ)⁻¹ * ∫ ω : ℝ, Complex.exp ((ω * 1 : ℂ) * Complex.I) *
      (maternSpectralDensity 1 (1 / 10) (4 / 3) ω : ℂ)).re := by
    rw [htrue_eq]
    exact mul_pos (mul_pos hc₀_pos (div_pos (by positivity) (by positivity))) hb10_pos
  have hre_div : ((2 * Real.pi : ℂ)⁻¹ * ∫ ω : ℝ, Complex.exp ((ω * 1 : ℂ) * Complex.I) *
        (maternSpectralDensity 1 (1 / 10) (4 / 3) ω : ℂ)).re =
      (2 * Real.pi)⁻¹ * (∫ ω : ℝ, Complex.exp ((ω * 1 : ℂ) * Complex.I) *
        (maternSpectralDensity 1 (1 / 10) (4 / 3) ω : ℂ)).re := by
    rw [show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  have hlt2 : ((2 * Real.pi : ℂ)⁻¹ * ∫ ω : ℝ, Complex.exp ((ω * 1 : ℂ) * Complex.I) *
        (maternSpectralDensity 1 (1 / 10) (4 / 3) ω : ℂ)).re <
      (∫ ω : ℝ, Complex.exp ((ω * 1 : ℂ) * Complex.I) *
        (maternSpectralDensity 1 (1 / 10) (4 / 3) ω : ℂ)).re := by
    have h2pi_gt : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hF_pos : 0 < (∫ ω : ℝ, Complex.exp ((ω * 1 : ℂ) * Complex.I) *
        (maternSpectralDensity 1 (1 / 10) (4 / 3) ω : ℂ)).re := by
      rw [hre_div] at hpos_re; exact pos_of_mul_pos_right hpos_re (by positivity)
    rw [hre_div]
    nlinarith [mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  exact ⟨zero_lt_one, by norm_num, by norm_num, hlt1, hlt1.trans hlt2, hlt1.ne,
    (hlt1.trans hlt2).ne⟩

/-- Shallow-water wave pressure attenuation $\Lambda_p(z; k) = \cosh(k(d + z)) / \cosh(k d)$. -/
noncomputable def pressureAttenuation (d z k : ℝ) : ℝ :=
  Real.cosh (k * (d + z)) / Real.cosh (k * d)
/-- Function-level definitional equality for `pressureAttenuation`. -/
lemma pressureAttenuation_def :
    pressureAttenuation = fun d z k : ℝ ↦ Real.cosh (k * (d + z)) / Real.cosh (k * d) := by rfl
/-- Pointwise evaluation of `pressureAttenuation`. -/
@[simp, grind =] lemma pressureAttenuation_apply (d z k : ℝ) :
    pressureAttenuation d z k = Real.cosh (k * (d + z)) / Real.cosh (k * d) := by rfl
/-- Strict positivity of `pressureAttenuation`. -/
theorem pressureAttenuation_pos (d z k : ℝ) : 0 < pressureAttenuation d z k := by
  rw [pressureAttenuation_apply]; exact div_pos (Real.cosh_pos _) (Real.cosh_pos _)
/-- At the sea surface $z = 0$, `pressureAttenuation` equals $1$. -/
@[grind =] theorem pressureAttenuation_surface (d k : ℝ) : pressureAttenuation d 0 k = 1 := by
  rw [pressureAttenuation_apply, add_zero, div_self (Real.cosh_pos _).ne']
/-- On the seabed $z = -d$, `pressureAttenuation` equals $\cosh(k d)^{-1}$. -/
@[grind =] theorem pressureAttenuation_seabed (d k : ℝ) :
    pressureAttenuation d (-d) k = (Real.cosh (k * d))⁻¹ := by
  rw [pressureAttenuation_apply, add_neg_cancel, mul_zero, Real.cosh_zero, one_div]

private lemma cosh_strictMonoOn_Ici : StrictMonoOn Real.cosh (Set.Ici 0) := by
  intro x hx y _ hxy
  have hdiff : Real.cosh y - Real.cosh x = (Real.exp y - Real.exp x) *
      (Real.exp x * Real.exp y - 1) / (2 * Real.exp x * Real.exp y) := by
    rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
    field_simp [(Real.exp_pos x).ne', (Real.exp_pos y).ne']; ring
  have hexp_ge : 1 ≤ Real.exp x := Real.one_le_exp (Set.mem_Ici.mp hx)
  have hpos : 0 < Real.cosh y - Real.cosh x := by
    rw [hdiff]
    exact div_pos (mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hxy))
      (sub_pos.mpr (by nlinarith [Real.exp_pos y, Real.exp_lt_exp.mpr hxy])))
      (mul_pos (mul_pos two_pos (Real.exp_pos x)) (Real.exp_pos y))
  linarith

/-- Upper bound `pressureAttenuation d z k ≤ 1` for $-d \le z \le 0$ and $0 \le k$. -/
theorem pressureAttenuation_le_one {d z k : ℝ} (hd : 0 ≤ d) (hz1 : -d ≤ z) (hz2 : z ≤ 0)
    (hk : 0 ≤ k) : pressureAttenuation d z k ≤ 1 := by
  rw [pressureAttenuation_apply, div_le_one (Real.cosh_pos _)]
  exact cosh_strictMonoOn_Ici.monotoneOn (mul_nonneg hk (by linarith)) (mul_nonneg hk hd)
    (mul_le_mul_of_nonneg_left (by linarith) hk)
/-- Strict attenuation `pressureAttenuation d z k < 1` for $-d \le z < 0$ and $0 < k$. -/
theorem pressureAttenuation_lt_one {d z k : ℝ} (hz1 : -d ≤ z) (hz2 : z < 0) (hk : 0 < k) :
    pressureAttenuation d z k < 1 := by
  rw [pressureAttenuation_apply, div_lt_one (Real.cosh_pos _)]
  exact cosh_strictMonoOn_Ici (mul_nonneg hk.le (by linarith)) (mul_nonneg hk.le (by linarith))
    (mul_lt_mul_of_pos_left (by linarith) hk)
/-- Stronger seabed pressure attenuation in deeper water for $0 \le d_1 < d_2$ and $k > 0$. -/
theorem pressureAttenuation_seabed_strictAnti_depth {d₁ d₂ k : ℝ} (hd₁ : 0 ≤ d₁)
    (hdd : d₁ < d₂) (hk : 0 < k) :
    pressureAttenuation d₂ (-d₂) k < pressureAttenuation d₁ (-d₁) k := by
  rw [pressureAttenuation_seabed, pressureAttenuation_seabed]
  exact inv_strictAnti₀ (Real.cosh_pos _) (cosh_strictMonoOn_Ici (mul_nonneg hk.le hd₁)
    (mul_nonneg hk.le (hd₁.trans hdd.le)) (mul_lt_mul_of_pos_left hdd hk))

/-- Surface wave power spectral estimate inverted from a submerged pressure spectrum via
$\Lambda_p(z; k)^{-2} I_{\mathrm{pressure}}$. -/
noncomputable def invertedSurfaceSpectrum (d z k : ℝ) (I_pressure : ℝ) : ℝ :=
  (pressureAttenuation d z k) ^ (-2 : ℤ) * I_pressure
/-- Function-level definitional equality for `invertedSurfaceSpectrum`. -/
lemma invertedSurfaceSpectrum_def (d z k : ℝ) :
    invertedSurfaceSpectrum d z k = fun I_pressure : ℝ ↦
      (pressureAttenuation d z k) ^ (-2 : ℤ) * I_pressure := by rfl
/-- Pointwise evaluation of `invertedSurfaceSpectrum`. -/
@[simp, grind =] lemma invertedSurfaceSpectrum_apply (d z k I_pressure : ℝ) :
    invertedSurfaceSpectrum d z k I_pressure =
      (pressureAttenuation d z k) ^ (-2 : ℤ) * I_pressure := by rfl
/-- Exact recovery of `I_true` from `(pressureAttenuation d z k) ^ 2 * I_true`. -/
@[grind =] theorem invertedSurfaceSpectrum_recover (d z k I_true : ℝ) :
    invertedSurfaceSpectrum d z k ((pressureAttenuation d z k) ^ 2 * I_true) = I_true := by
  rw [invertedSurfaceSpectrum_apply, zpow_neg, zpow_two, ← sq,
    inv_mul_cancel_left₀ (pow_ne_zero 2 (pressureAttenuation_pos d z k).ne')]

end ParametricModelsAndApplications
end Papers.arxiv_2312_13643
