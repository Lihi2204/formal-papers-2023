module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Taariq Mowzer, "Convergence in
   distribution of the Bernstein-Durrmeyer kernel and pointwise convergence of a generalised
   operator for functions of bounded variation", arXiv:2303.11061,
   https://arxiv.org/abs/2303.11061, DOI: https://doi.org/10.1016/j.jat.2024.106086. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.MeasureTheory.Measure.FiniteMeasure.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Normal Approximations for Binomial and Beta Distributions

This module formalizes the normal-approximation prerequisites for Mowzer's probabilistic
analysis of the Bernstein–Durrmeyer kernel and generalised operator under standard Lean axioms:
the standardized binomial central limit theorem, the standardized Beta density and its pointwise
convergence to the centered Gaussian density via Stirling's approximation and cubic log-Taylor
bounds, Scheffé convergence in distribution for Beta laws with diverging parameters, and the
shifted-center Beta normal approximation needed for the Lupaş Beta operator.

## Main declarations

* `Papers.arxiv_2303_11061.binomial_tendstoInDistribution_normal`: standardized binomial variables
  `√n * (C n / n - p)` converge in distribution to `N(0, p(1 - p))`.
* `Papers.arxiv_2303_11061.betaStdPDF` and
  `Papers.arxiv_2303_11061.hasLaw_std_betaMeasure`: density of the standardized Beta variable
  `√(r₁ + r₂) * (β - r₁ / (r₁ + r₂))` with respect to Lebesgue measure.
* `Papers.arxiv_2303_11061.tendsto_log_betaStdPDF` and
  `Papers.arxiv_2303_11061.tendsto_betaStdPDF`: pointwise convergence of the standardized Beta
  log-density and density to those of `N(0, γ(1 - γ))`.
* `Papers.arxiv_2303_11061.beta_tendstoInDistribution_normal`: convergence in distribution of
  standardized Beta variables along any countably generated filter with `r₁, r₂ → ∞` and
  `r₁ / (r₁ + r₂) → γ ∈ (0, 1)`.
* `Papers.arxiv_2303_11061.beta_nat_tendstoInDistribution_normal` and
  `Papers.arxiv_2303_11061.beta_nat_eventually_tendstoInDistribution_normal`: convergence of
  `√n * (B n - x)` to `N(α, x(1 - x))` when `B n ~ Beta(k n + 1, n - k n + 1)` and
  `√n * (k n / n - x) → α`.

## Source correspondence

Corresponds to `Manuscript.tex`:
* `\label{thrm:bin_normal_approx}`: `binomial_tendstoInDistribution_normal`.
* Appendix A and `\label{thrm:beta_normal_approx}`:
  `betaStdPDF`, `hasLaw_std_betaMeasure`, `tendsto_log_betaStdPDF`, `tendsto_betaStdPDF`, and
  `beta_tendstoInDistribution_normal`.
* `\label{cor:beta_normal_approx}`:
  `beta_nat_tendstoInDistribution_normal` and `beta_nat_eventually_tendstoInDistribution_normal`.
-/

public section

namespace Papers.arxiv_2303_11061

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### Binomial Normal Approximation -/

/-- Standardized binomial random variables `√n * (C n / n - p)` converge in distribution to a
centered Gaussian variable with variance `p * (1 - p)` for `p ∈ (0, 1)`. -/
theorem binomial_tendstoInDistribution_normal {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {C : (n : ℕ) → Ω n → ℕ}
    (hC : ∀ n, HasLaw (C n) (binomial n ⟨p, hp.1.le, hp.2.le⟩) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨p * (1 - p), by nlinarith [hp.1, hp.2]⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * ((C n ω : ℝ) / n - p))
      Filter.atTop Z P P' := by
  let pI : unitInterval := ⟨p, hp.1.le, hp.2.le⟩
  let Q : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ Ber((1 : ℕ), 0, pI))
  let X : ℕ → (ℕ → ℕ) → ℕ := fun k ω ↦ ω k
  let Y : ℕ → (ℕ → ℕ) → ℝ := fun k ω ↦ (ω k : ℝ)
  have hX_ind : iIndepFun X Q :=
    iIndepFun_infinitePi (X := fun _ (x : ℕ) ↦ x) (fun _ ↦ measurable_id)
  have hX_law (k : ℕ) : HasLaw (X k) Ber((1 : ℕ), 0, pI) Q :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber((1 : ℕ), 0, pI)) k).hasLaw
  have hY_law (k : ℕ) : HasLaw (Y k) Ber((1 : ℝ), 0, pI) Q :=
    (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure pI).comp (hX_law k)
  have hY_ind : iIndepFun Y Q :=
    hX_ind.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hY_ident (k : ℕ) : IdentDistrib (Y k) (Y 0) Q Q :=
    ⟨(hY_law k).aemeasurable, (hY_law 0).aemeasurable,
      (hY_law k).map_eq.trans (hY_law 0).map_eq.symm⟩
  have hY_memLp : MemLp (Y 0) 2 Q := (hY_law 0).memLp
    ((memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_bernoulliMeasure _ _ _ _))
  have hY_mean : Q[Y 0] = p := TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hY_law 0)
  have hZ_clt : HasLaw Z (gaussianReal 0 Var[Y 0; Q].toNNReal) P' := by
    rwa [show Var[Y 0; Q].toNNReal = ⟨p * (1 - p), by nlinarith [hp.1, hp.2]⟩ from NNReal.eq <|
      by rw [TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hY_law 0),
        Real.coe_toNNReal _ (by dsimp only [pI]; nlinarith [hp.1, hp.2])]; rfl]
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub
    hZ_clt hY_memLp hY_ind hY_ident
  have hS_law (n : ℕ) : HasLaw (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) (binomial n pI) Q := by
    have h := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
      (hX_ind.precomp Fin.val_injective) (fun i : Fin n ↦ hX_law i.1)
    have heq : (fun ω ↦ ∑ i : Fin n, X i.1 ω) = fun ω ↦ ∑ k ∈ Finset.range n, X k ω :=
      funext fun ω ↦ Fin.sum_univ_eq_sum_range (fun k ↦ X k ω) n
    rwa [Fintype.card_fin, heq] at h
  have hscale (n k : ℕ) : √(n : ℝ) * ((k : ℝ) / n - p) = (√(n : ℝ))⁻¹ * ((k : ℝ) - n * p) := by
    rcases eq_or_ne n 0 with rfl | hn; · simp
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    field_simp [hn0.ne', (Real.sqrt_pos.mpr hn0).ne']; rw [Real.sq_sqrt hn0.le]
  have hmap_eq (n : ℕ) : (P n).map (fun ω ↦ √(n : ℝ) * ((C n ω : ℝ) / n - p)) =
      Q.map (fun ω ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - n * Q[Y 0])) := by
    let g : ℕ → ℝ := fun k ↦ √(n : ℝ) * ((k : ℝ) / n - p)
    have h2 : (fun ω ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - n * Q[Y 0])) =
        g ∘ (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) := by
      ext ω; simp only [g, Function.comp_apply, X, Y, hY_mean, Nat.cast_sum, hscale]
    change (P n).map (g ∘ C n) = _
    rw [h2, ← AEMeasurable.map_map_of_aemeasurable Measurable.of_discrete.aemeasurable
      (hC n).aemeasurable, ← AEMeasurable.map_map_of_aemeasurable
      Measurable.of_discrete.aemeasurable (hS_law n).aemeasurable,
      (hC n).map_eq, (hS_law n).map_eq]
  exact ⟨fun n ↦ (Measurable.of_discrete (f := fun k : ℕ ↦
      √(n : ℝ) * ((k : ℝ) / n - p))).comp_aemeasurable (hC n).aemeasurable,
    hZ.aemeasurable, by simpa only [hmap_eq] using hclt.tendsto⟩

/-! ### Standardized Beta Density and Pointwise Convergence -/

/-- Lebesgue density of the standardized `Beta(r₁, r₂)` distribution,
`(1 / √(r₁ + r₂)) * betaPDFReal r₁ r₂ (r₁ / (r₁ + r₂) + y / √(r₁ + r₂))`. -/
noncomputable def betaStdPDF (r₁ r₂ y : ℝ) : ℝ :=
  (1 / √(r₁ + r₂)) * betaPDFReal r₁ r₂ (r₁ / (r₁ + r₂) + y / √(r₁ + r₂))

/-- Definition lemma for `betaStdPDF`. -/
theorem betaStdPDF_def (r₁ r₂ : ℝ) :
    betaStdPDF r₁ r₂ = fun y ↦
      (1 / √(r₁ + r₂)) * betaPDFReal r₁ r₂ (r₁ / (r₁ + r₂) + y / √(r₁ + r₂)) := by
  rfl

/-- Application lemma for `betaStdPDF`. -/
@[simp, grind =] theorem betaStdPDF_apply (r₁ r₂ y : ℝ) :
    betaStdPDF r₁ r₂ y =
      (1 / √(r₁ + r₂)) * betaPDFReal r₁ r₂ (r₁ / (r₁ + r₂) + y / √(r₁ + r₂)) := by
  rfl

/-- For positive shape parameters, `betaStdPDF r₁ r₂` is everywhere nonnegative. -/
theorem betaStdPDF_nonneg {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (y : ℝ) :
    0 ≤ betaStdPDF r₁ r₂ y :=
  mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))
    (TauCeti.Probability.betaPDFReal_nonneg hr₁ hr₂ _)

/-- `betaStdPDF r₁ r₂` is Borel measurable. -/
@[fun_prop] theorem measurable_betaStdPDF (r₁ r₂ : ℝ) : Measurable (betaStdPDF r₁ r₂) := by
  rw [betaStdPDF_def]
  exact measurable_const.mul ((measurable_betaPDFReal r₁ r₂).comp (by fun_prop))

/-- Pushing a `Beta(r₁, r₂)` random variable forward by `x ↦ √(r₁ + r₂) * (x - r₁ / (r₁ + r₂))`
yields the measure with Lebesgue density `betaStdPDF r₁ r₂`. -/
theorem hasLaw_std_betaMeasure {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : Ω → ℝ}
    (hβ : HasLaw β (betaMeasure r₁ r₂) P) :
    HasLaw (fun ω ↦ √(r₁ + r₂) * (β ω - r₁ / (r₁ + r₂)))
      (volume.withDensity fun y ↦ ENNReal.ofReal (betaStdPDF r₁ r₂ y)) P := by
  let s : ℝ := √(r₁ + r₂)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (add_pos hr₁ hr₂)
  let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 s hs_pos.ne')
  let c : ℝ := -(s * (r₁ / (r₁ + r₂)))
  have hcA (x : ℝ) : c + A x = s * (x - r₁ / (r₁ + r₂)) := by
    simp only [c, A, ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0]; ring
  have hsymm (y : ℝ) : A.symm (y - c) = r₁ / (r₁ + r₂) + y / s := by
    simp only [c, A, ContinuousLinearEquiv.unitsEquivAut_apply_symm, Units.val_inv_eq_inv_val,
      Units.val_mk0]
    field_simp [hs_pos.ne']; ring
  have hdet : LinearMap.det (A : ℝ →ₗ[ℝ] ℝ) = s := by
    rw [show (A : ℝ →ₗ[ℝ] ℝ) = s • LinearMap.id from LinearMap.ext fun x ↦ by
      simp [A, ContinuousLinearEquiv.unitsEquivAut_apply, mul_comm],
      LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
  have hmap : (betaMeasure r₁ r₂).map (fun x ↦ c + A x) =
      volume.withDensity fun y ↦ ENNReal.ofReal (betaStdPDF r₁ r₂ y) := by
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
      Measure.map_affine_withDensity volume A c]
    congr 1; ext y
    rw [hdet, abs_of_pos (inv_pos.mpr hs_pos), hsymm, ← one_div,
      ← ENNReal.ofReal_mul (one_div_nonneg.mpr hs_pos.le)]; rfl
  have hcA_meas : Measurable (fun x ↦ c + A x) := by fun_prop
  refine ⟨(continuous_const.mul (continuous_id.sub continuous_const)).measurable.comp_aemeasurable
    hβ.aemeasurable, ?_⟩
  rw [show (fun ω ↦ √(r₁ + r₂) * (β ω - r₁ / (r₁ + r₂))) = (fun x ↦ c + A x) ∘ β from
    funext fun ω ↦ (hcA (β ω)).symm, ← AEMeasurable.map_map_of_aemeasurable
    hcA_meas.aemeasurable hβ.aemeasurable, hβ.map_eq, hmap]

private lemma abs_log_Gamma_sub_stirling_le {r : ℝ} (hr : 0 < r) :
    |Real.log (Real.Gamma r) -
      ((r - 1 / 2) * Real.log r - r + Real.log (2 * Real.pi) / 2)| ≤ 2 / r := by
  have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (by positivity : 0 < Real.pi / 2)
    (by linarith [Real.pi_pos])
    (by rw [Complex.arg_ofReal_of_nonneg hr.le, abs_zero]; linarith [Real.pi_pos])
    (Complex.ofReal_ne_zero.mpr hr.ne')
  simpa only [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg
    (Real.Gamma_pos_of_pos hr).le, Real.norm_of_nonneg hr.le, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Real.cos_pi_div_two, one_pow, one_mul] using hst

private lemma tendsto_stirlingError {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr_pos : ∀ i, 0 < r i) (hr : Tendsto r l atTop) :
    Tendsto (fun i ↦ Real.log (Real.Gamma (r i)) -
      ((r i - 1 / 2) * Real.log (r i) - r i + Real.log (2 * Real.pi) / 2)) l (𝓝 0) :=
  squeeze_zero_norm (fun i ↦ by
    rw [Real.norm_eq_abs]; exact abs_log_Gamma_sub_stirling_le (hr_pos i))
    (tendsto_const_nhds.div_atTop hr)

private lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ |u| ^ 3 := by
  have hnorm : ‖(u : ℂ)‖ = |u| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hcb := Complex.norm_log_sub_logTaylor_le 2 (by rw [hnorm]; linarith : ‖(u : ℂ)‖ < 1)
  norm_num at hcb
  have hu1 : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have hsub : Complex.log (1 + (u : ℂ)) - Complex.logTaylor 3 (u : ℂ) =
      ((Real.log (1 + u) - (u - u ^ 2 / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log hu1.le]
    simp only [Complex.logTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    push_cast; norm_num; ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs] at hcb
  have hinv : (1 - |u|)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by positivity) (by linarith)
  nlinarith [hcb, pow_nonneg (abs_nonneg u) 3, hinv]

private lemma tendsto_mul_log_error {ι : Type*} {l : Filter ι} {r p u : ι → ℝ} {y c : ℝ}
    (hr_pos : ∀ i, 0 < r i) (hc : c ≠ 0) (hp : Tendsto p l (𝓝 c)) (hu : Tendsto u l (𝓝 0))
    (hev : ∀ᶠ i in l, |u i| ≤ 1 / 2) (hsq : ∀ i, r i * (u i) ^ 2 = y ^ 2 / p i) :
    Tendsto (fun i ↦ r i * (Real.log (1 + u i) - (u i - (u i) ^ 2 / 2))) l (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by
    simpa only [abs_zero, mul_zero] using ((tendsto_const_nhds (x := y ^ 2)).div hp hc).mul hu.abs)
  filter_upwards [hev] with i hi
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hr_pos i)]
  refine (mul_le_mul_of_nonneg_left (abs_log_one_add_sub_le hi) (hr_pos i).le).trans_eq ?_
  rw [pow_succ, ← mul_assoc, sq_abs, hsq i]; rfl

/-- Pointwise convergence of the log-density of standardized `Beta(r₁, r₂)` distributions to the
log-density of `N(0, γ(1 - γ))` as `r₁, r₂ → ∞` and `r₁ / (r₁ + r₂) → γ ∈ (0, 1)`. -/
theorem tendsto_log_betaStdPDF {ι : Type*} {l : Filter ι} {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {r₁ r₂ : ι → ℝ} (hr₁_pos : ∀ i, 0 < r₁ i) (hr₂_pos : ∀ i, 0 < r₂ i)
    (hr₁ : Tendsto r₁ l atTop) (hr₂ : Tendsto r₂ l atTop)
    (hr_ratio : Tendsto (fun i ↦ r₁ i / (r₁ i + r₂ i)) l (𝓝 γ)) (y : ℝ) :
    Tendsto (fun i ↦ Real.log (betaStdPDF (r₁ i) (r₂ i) y)) l
      (𝓝 (Real.log (gaussianPDFReal 0 ⟨γ * (1 - γ), by nlinarith [hγ.1, hγ.2]⟩ y))) := by
  let R : ι → ℝ := fun i ↦ r₁ i + r₂ i
  let p₁ : ι → ℝ := fun i ↦ r₁ i / R i
  let p₂ : ι → ℝ := fun i ↦ r₂ i / R i
  let u₁ : ι → ℝ := fun i ↦ y * √(R i) / r₁ i
  let u₂ : ι → ℝ := fun i ↦ -y * √(R i) / r₂ i
  let E : ℝ → ℝ := fun r ↦
    Real.log (Real.Gamma r) - ((r - 1 / 2) * Real.log r - r + Real.log (2 * Real.pi) / 2)
  let T : ℝ → ℝ := fun u ↦ Real.log (1 + u) - (u - u ^ 2 / 2)
  have hR_pos (i : ι) : 0 < R i := add_pos (hr₁_pos i) (hr₂_pos i)
  have hR_top : Tendsto R l atTop :=
    tendsto_atTop_mono (fun i ↦ le_add_of_nonneg_right (hr₂_pos i).le) hr₁
  have hy_div : Tendsto (fun i ↦ y / √(R i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hR_top)
  have hp₁ : Tendsto p₁ l (𝓝 γ) := hr_ratio
  have hp₂_eq (i : ι) : p₂ i = 1 - p₁ i := by
    dsimp [p₁, p₂, R]; rw [eq_sub_iff_add_eq, ← add_div, add_comm (r₂ i), div_self (hR_pos i).ne']
  have hp₂ : Tendsto p₂ l (𝓝 (1 - γ)) := by
    simpa only [← hp₂_eq] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp₁
  have hγ_pos : 0 < γ := hγ.1
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hu₁_eq (i : ι) : u₁ i = (y / √(R i)) / p₁ i := by
    dsimp [u₁, p₁]; field_simp [(hr₁_pos i).ne', (hR_pos i).ne',
      (Real.sqrt_pos.mpr (hR_pos i)).ne']; rw [Real.sq_sqrt (hR_pos i).le]
  have hu₂_eq (i : ι) : u₂ i = -(y / √(R i)) / p₂ i := by
    dsimp [u₂, p₂]; field_simp [(hr₂_pos i).ne', (hR_pos i).ne',
      (Real.sqrt_pos.mpr (hR_pos i)).ne']; rw [Real.sq_sqrt (hR_pos i).le]
  have hu₁ : Tendsto u₁ l (𝓝 0) := by
    simpa only [zero_div] using (hy_div.div hp₁ hγ_pos.ne').congr fun i ↦ (hu₁_eq i).symm
  have hu₂ : Tendsto u₂ l (𝓝 0) := by
    simpa only [neg_zero, zero_div] using
      (hy_div.neg.div hp₂ h1γ_pos.ne').congr fun i ↦ (hu₂_eq i).symm
  have hev_mem : ∀ᶠ i in l, p₁ i + y / √(R i) ∈ Set.Ioo (0 : ℝ) 1 :=
    (hp₁.add hy_div).eventually (by rw [add_zero]; exact isOpen_Ioo.mem_nhds hγ)
  have hev_u₁ : ∀ᶠ i in l, |u₁ i| ≤ 1 / 2 :=
    hu₁.abs.eventually (ge_mem_nhds (by rw [abs_zero]; norm_num))
  have hev_u₂ : ∀ᶠ i in l, |u₂ i| ≤ 1 / 2 :=
    hu₂.abs.eventually (ge_mem_nhds (by rw [abs_zero]; norm_num))
  have hev_eq : ∀ᶠ i in l, Real.log (betaStdPDF (r₁ i) (r₂ i) y) =
      -(1 / 2) * Real.log (p₁ i) - (1 / 2) * Real.log (p₂ i) - Real.log (2 * Real.pi) / 2 -
        y ^ 2 / 2 * (1 / p₁ i + 1 / p₂ i) + (E (R i) - E (r₁ i) - E (r₂ i)) +
        (r₁ i * T (u₁ i) + r₂ i * T (u₂ i)) - Real.log (1 + u₁ i) - Real.log (1 + u₂ i) := by
    filter_upwards [hev_mem, hev_u₁, hev_u₂] with i hx h1u h2u
    have hr1 := hr₁_pos i; have hr2 := hr₂_pos i; have hR := hR_pos i
    have hsqrt : 0 < √(R i) := Real.sqrt_pos.mpr hR
    have hp1 : 0 < p₁ i := div_pos hr1 hR; have hp2 : 0 < p₂ i := div_pos hr2 hR
    have h1u_pos : 0 < 1 + u₁ i := by linarith [(abs_le.mp h1u).1]
    have h2u_pos : 0 < 1 + u₂ i := by linarith [(abs_le.mp h2u).1]
    have hx₁ : p₁ i + y / √(R i) = p₁ i * (1 + u₁ i) := by
      dsimp [p₁, u₁, R]; field_simp [hR.ne', hr1.ne', hsqrt.ne']
      linear_combination -y * Real.mul_self_sqrt hR.le
    have hx₂ : 1 - (p₁ i + y / √(R i)) = p₂ i * (1 + u₂ i) := by
      dsimp [p₁, p₂, u₂, R]; field_simp [hR.ne', hr2.ne', hsqrt.ne']
      linear_combination y * Real.mul_self_sqrt hR.le
    have hpdf : betaStdPDF (r₁ i) (r₂ i) y = (√(R i))⁻¹ * (Real.Gamma (R i) /
        (Real.Gamma (r₁ i) * Real.Gamma (r₂ i))) *
        ((p₁ i * (1 + u₁ i)) ^ (r₁ i - 1) * (p₂ i * (1 + u₂ i)) ^ (r₂ i - 1)) := by
      have hx' : 0 < r₁ i / (r₁ i + r₂ i) + y / √(r₁ i + r₂ i) ∧
          r₁ i / (r₁ i + r₂ i) + y / √(r₁ i + r₂ i) < 1 := hx
      rw [betaStdPDF, betaPDFReal, ite_eq_left hx', ProbabilityTheory.beta, one_div]
      change (√(R i))⁻¹ * _ = _; rw [hx₂, hx₁, one_div_div]; dsimp only [R]; ring
    have hGR := Real.Gamma_pos_of_pos hR; have hG1 := Real.Gamma_pos_of_pos hr1
    have hG2 := Real.Gamma_pos_of_pos hr2
    rw [hpdf, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_sqrt hR.le,
      Real.log_div hGR.ne' (mul_pos hG1 hG2).ne', Real.log_mul hG1.ne' hG2.ne',
      Real.log_rpow (mul_pos hp1 h1u_pos), Real.log_rpow (mul_pos hp2 h2u_pos),
      Real.log_mul hp1.ne' h1u_pos.ne', Real.log_mul hp2.ne' h2u_pos.ne']
    dsimp only [E, T, p₁, p₂, u₁, u₂, R]
    rw [Real.log_div hr1.ne' hR.ne', Real.log_div hr2.ne' hR.ne']
    have hquad : r₁ i * ((y * √(r₁ i + r₂ i) / r₁ i) ^ 2 / 2) +
        r₂ i * ((-y * √(r₁ i + r₂ i) / r₂ i) ^ 2 / 2) =
        y ^ 2 / 2 * (1 / (r₁ i / (r₁ i + r₂ i)) + 1 / (r₂ i / (r₁ i + r₂ i))) := by
      field_simp [hr1.ne', hr2.ne', hR.ne', hsqrt.ne']; rw [Real.sq_sqrt hR.le]
    have hlin : r₁ i * (y * √(r₁ i + r₂ i) / r₁ i) + r₂ i * (-y * √(r₁ i + r₂ i) / r₂ i) = 0 := by
      field_simp [hr1.ne', hr2.ne']; ring
    linear_combination -hquad + hlin
  have hsq₁ (i : ι) : r₁ i * (u₁ i) ^ 2 = y ^ 2 / p₁ i := by
    dsimp [p₁, u₁]; field_simp [(hr₁_pos i).ne', (hR_pos i).ne', Real.sqrt_pos.mpr (hR_pos i)]
    rw [Real.sq_sqrt (hR_pos i).le]
  have hsq₂ (i : ι) : r₂ i * (u₂ i) ^ 2 = y ^ 2 / p₂ i := by
    dsimp [p₂, u₂]; field_simp [(hr₂_pos i).ne', (hR_pos i).ne', Real.sqrt_pos.mpr (hR_pos i)]
    rw [Real.sq_sqrt (hR_pos i).le]
  have hT₁ := tendsto_mul_log_error hr₁_pos hγ_pos.ne' hp₁ hu₁ hev_u₁ hsq₁
  have hT₂ := tendsto_mul_log_error hr₂_pos h1γ_pos.ne' hp₂ hu₂ hev_u₂ hsq₂
  have hE : Tendsto (fun i ↦ E (R i) - E (r₁ i) - E (r₂ i)) l (𝓝 0) := by
    simpa only [sub_zero] using ((tendsto_stirlingError hR_pos hR_top).sub
      (tendsto_stirlingError hr₁_pos hr₁)).sub (tendsto_stirlingError hr₂_pos hr₂)
  have hL {u : ι → ℝ} (hu : Tendsto u l (𝓝 0)) :
      Tendsto (fun i ↦ Real.log (1 + u i)) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp
        (by simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hu)
  have hmain : Tendsto (fun i ↦ -(1 / 2) * Real.log (p₁ i) - (1 / 2) * Real.log (p₂ i) -
      Real.log (2 * Real.pi) / 2 - y ^ 2 / 2 * (1 / p₁ i + 1 / p₂ i) +
      (E (R i) - E (r₁ i) - E (r₂ i)) + (r₁ i * T (u₁ i) + r₂ i * T (u₂ i)) -
      Real.log (1 + u₁ i) - Real.log (1 + u₂ i)) l
      (𝓝 (-(1 / 2) * Real.log γ - (1 / 2) * Real.log (1 - γ) - Real.log (2 * Real.pi) / 2 -
        y ^ 2 / 2 * (1 / γ + 1 / (1 - γ)) + 0 + (0 + 0) - 0 - 0)) :=
    ((((((((tendsto_const_nhds (x := -(1 / 2))).mul
      ((Real.continuousAt_log hγ_pos.ne').tendsto.comp hp₁)).sub
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ((Real.continuousAt_log h1γ_pos.ne').tendsto.comp
        hp₂))).sub tendsto_const_nhds).sub (tendsto_const_nhds.mul
      ((tendsto_const_nhds.div hp₁ hγ_pos.ne').add (tendsto_const_nhds.div hp₂ h1γ_pos.ne')))).add
      hE).add (hT₁.add hT₂)).sub (hL hu₁)).sub (hL hu₂)
  refine (hmain.congr' (hev_eq.mono fun _ hi ↦ hi.symm)).trans_eq ?_
  congr 1; let v : ℝ≥0 := ⟨γ * (1 - γ), by nlinarith [hγ.1, hγ.2]⟩
  have hv : 0 < (v : ℝ) := mul_pos hγ_pos h1γ_pos
  change _ = Real.log (gaussianPDFReal 0 v y)
  rw [gaussianPDFReal_def, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp,
    Real.log_mul (by positivity) hv.ne', show Real.log (v : ℝ) = Real.log γ + Real.log (1 - γ)
      from by dsimp only [v]; exact Real.log_mul hγ_pos.ne' h1γ_pos.ne',
    show 1 / γ + 1 / (1 - γ) = (v : ℝ)⁻¹ from by
      change _ = (γ * (1 - γ))⁻¹; field_simp [hγ_pos.ne', h1γ_pos.ne']; ring]; ring

/-- Pointwise convergence of the standardized `Beta(r₁, r₂)` density to the `N(0, γ(1 - γ))`
density as `r₁, r₂ → ∞` and `r₁ / (r₁ + r₂) → γ ∈ (0, 1)`. -/
theorem tendsto_betaStdPDF {ι : Type*} {l : Filter ι} {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {r₁ r₂ : ι → ℝ} (hr₁_pos : ∀ i, 0 < r₁ i) (hr₂_pos : ∀ i, 0 < r₂ i)
    (hr₁ : Tendsto r₁ l atTop) (hr₂ : Tendsto r₂ l atTop)
    (hr_ratio : Tendsto (fun i ↦ r₁ i / (r₁ i + r₂ i)) l (𝓝 γ)) (y : ℝ) :
    Tendsto (fun i ↦ betaStdPDF (r₁ i) (r₂ i) y) l
      (𝓝 (gaussianPDFReal 0 ⟨γ * (1 - γ), by nlinarith [hγ.1, hγ.2]⟩ y)) := by
  let v : ℝ≥0 := ⟨γ * (1 - γ), by nlinarith [hγ.1, hγ.2]⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (mul_pos hγ.1 (sub_pos.mpr hγ.2)).ne'
  have hexp := (Real.continuous_exp.tendsto _).comp
    (tendsto_log_betaStdPDF hγ hr₁_pos hr₂_pos hr₁ hr₂ hr_ratio y)
  rw [Real.exp_log (gaussianPDFReal_pos 0 v y hv)] at hexp
  have hy_div : Tendsto (fun i ↦ y / √(r₁ i + r₂ i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_mono (fun i ↦ le_add_of_nonneg_right (hr₂_pos i).le) hr₁))
  have hev_mem : ∀ᶠ i in l, r₁ i / (r₁ i + r₂ i) + y / √(r₁ i + r₂ i) ∈ Set.Ioo (0 : ℝ) 1 :=
    (hr_ratio.add hy_div).eventually (by rw [add_zero]; exact isOpen_Ioo.mem_nhds hγ)
  exact hexp.congr' (hev_mem.mono fun i hi ↦ Real.exp_log <|
    mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (add_pos (hr₁_pos i) (hr₂_pos i))))
      (betaPDFReal_pos hi.1 hi.2 (hr₁_pos i) (hr₂_pos i)))

/-- Standardized `Beta(r₁, r₂)` random variables converge in distribution to `N(0, γ(1 - γ))` along
any countably generated filter with `r₁, r₂ → ∞` and `r₁ / (r₁ + r₂) → γ ∈ (0, 1)`. -/
theorem beta_tendstoInDistribution_normal {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated] {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {r₁ r₂ : ι → ℝ} (hr₁_pos : ∀ i, 0 < r₁ i) (hr₂_pos : ∀ i, 0 < r₂ i)
    (hr₁ : Tendsto r₁ l atTop) (hr₂ : Tendsto r₂ l atTop)
    (hr_ratio : Tendsto (fun i ↦ r₁ i / (r₁ i + r₂ i)) l (𝓝 γ))
    {β : (i : ι) → Ω i → ℝ} (hβ : ∀ i, HasLaw (β i) (betaMeasure (r₁ i) (r₂ i)) (P i))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 ⟨γ * (1 - γ), by nlinarith [hγ.1, hγ.2]⟩) P') :
    TendstoInDistribution (fun i ω ↦ √(r₁ i + r₂ i) * (β i ω - r₁ i / (r₁ i + r₂ i)))
      l Z P P' := by
  let v : ℝ≥0 := ⟨γ * (1 - γ), by nlinarith [hγ.1, hγ.2]⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (mul_pos hγ.1 (sub_pos.mpr hγ.2)).ne'
  have hstd (i : ι) := hasLaw_std_betaMeasure (hr₁_pos i) (hr₂_pos i) (hβ i)
  let μs : ι → ProbabilityMeasure ℝ :=
    fun i ↦ ⟨(P i).map (fun ω ↦ √(r₁ i + r₂ i) * (β i ω - r₁ i / (r₁ i + r₂ i))), inferInstance⟩
  let ν : ProbabilityMeasure ℝ := ⟨P'.map Z, inferInstance⟩
  have hμs (i : ι) : ((μs i).toFiniteMeasure : Measure ℝ) =
      volume.withDensity fun y ↦ ENNReal.ofReal (betaStdPDF (r₁ i) (r₂ i) y) := (hstd i).map_eq
  have hν : (ν.toFiniteMeasure : Measure ℝ) =
      volume.withDensity fun y ↦ ENNReal.ofReal (gaussianPDFReal 0 v y) := by
    change P'.map Z = _; rw [hZ.map_eq, gaussianReal_of_var_ne_zero 0 hv, gaussianPDF_def]
  have hf_int (i : ι) : Integrable (betaStdPDF (r₁ i) (r₂ i)) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity (hμs i)
      (measurable_betaStdPDF _ _).aemeasurable
      (ae_of_all _ (betaStdPDF_nonneg (hr₁_pos i) (hr₂_pos i)))
  have hint : Tendsto (fun i ↦ ∫ y, betaStdPDF (r₁ i) (r₂ i) y ∂volume) l
      (𝓝 (∫ y, gaussianPDFReal 0 v y ∂volume)) := by
    have hmass (i : ι) : ∫ y, betaStdPDF (r₁ i) (r₂ i) y ∂volume = 1 := by
      have h := TauCeti.Probability.integral_withDensity_ofReal (μ := volume)
        (measurable_betaStdPDF (r₁ i) (r₂ i)).aemeasurable
        (ae_of_all _ (betaStdPDF_nonneg (hr₁_pos i) (hr₂_pos i))) (fun _ ↦ (1 : ℝ))
      simp only [smul_eq_mul, mul_one] at h; rw [← h, ← hμs i]; simp
    simp_rw [hmass, integral_gaussianPDFReal_eq_one 0 hv]; exact tendsto_const_nhds
  exact ⟨fun i ↦ (hstd i).aemeasurable, hZ.aemeasurable,
    (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds l).mpr <|
      FiniteMeasure.tendsto_of_ae_tendsto_of_tendsto_integral hf_int
        (integrable_gaussianPDFReal 0 v)
        (fun i ↦ ae_of_all _ (betaStdPDF_nonneg (hr₁_pos i) (hr₂_pos i))) hμs hν
        (ae_of_all _ fun y ↦ tendsto_betaStdPDF hγ hr₁_pos hr₂_pos hr₁ hr₂ hr_ratio y) hint⟩

/-! ### Shifted-Center Beta Normal Approximation -/

private lemma tendsto_measureReal_dist_ge_of_tendsto {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} {f : ℕ → ℝ} {c : ℝ}
    (hf : Tendsto f atTop (𝓝 c)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {_ω : Ω n | ε ≤ dist (f n) c}) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hf.eventually (Metric.ball_mem_nhds c hε)] with n hfn
  rw [Set.eq_empty_of_forall_notMem (s := {_ω : Ω n | ε ≤ dist (f n) c}) fun _ hge ↦
    not_lt_of_ge hge (Metric.mem_ball.mp hfn), measureReal_empty]

private lemma tendsto_div_nat_of_sqrt_mul_sub {x α : ℝ} {k : ℕ → ℝ}
    (hk : Tendsto (fun n : ℕ ↦ √(n : ℝ) * (k n / n - x)) atTop (𝓝 α)) :
    Tendsto (fun n : ℕ ↦ k n / n) atTop (𝓝 x) := by
  have hinv := tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hdiff : Tendsto (fun n : ℕ ↦ k n / n - x) atTop (𝓝 0) := by
    refine Tendsto.congr' ?_ (by simpa only [zero_mul] using hinv.mul hk)
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [(Real.sqrt_pos.mpr (by exact_mod_cast hn : (0 : ℝ) < n)).ne']
  simpa only [sub_add_cancel, zero_add] using hdiff.add_const x

private lemma beta_nat_tendstoInDistribution_normal_from (N : ℕ) {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {x α : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ → ℝ}
    (hk_lo : ∀ n ≥ N, -1 < k n) (hk_hi : ∀ n ≥ N, k n < (n : ℝ) + 1)
    (hk : Tendsto (fun n : ℕ ↦ √(n : ℝ) * (k n / n - x)) atTop (𝓝 α))
    {B : (n : ℕ) → Ω n → ℝ} (hBm : ∀ n, AEMeasurable (B n) (P n))
    (hB : ∀ n ≥ N, HasLaw (B n) (betaMeasure (k n + 1) ((n : ℝ) - k n + 1)) (P n))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal α ⟨x * (1 - x), by nlinarith [hx.1, hx.2]⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (B n ω - x)) atTop Z P P' := by
  let v : ℝ≥0 := ⟨x * (1 - x), by nlinarith [hx.1, hx.2]⟩
  let P₀ : Measure ℝ := gaussianReal 0 v
  let k' : ℕ → ℝ := fun m ↦ k (m + N)
  let r₁ : ℕ → ℝ := fun m ↦ k' m + 1
  let r₂ : ℕ → ℝ := fun m ↦ ((m + N : ℕ) : ℝ) - k' m + 1
  have hr₁_pos (m : ℕ) : 0 < r₁ m := by linarith [hk_lo (m + N) (Nat.le_add_left N m)]
  have hr₂_pos (m : ℕ) : 0 < r₂ m := by linarith [hk_hi (m + N) (Nat.le_add_left N m)]
  have hsum (m : ℕ) : r₁ m + r₂ m = ((m + N : ℕ) : ℝ) + 2 := by change (k' m + 1) + _ = _; ring
  have hk'_div : Tendsto (fun m : ℕ ↦ k' m / ((m + N : ℕ) : ℝ)) atTop (𝓝 x) :=
    (tendsto_add_atTop_iff_nat N).mpr (tendsto_div_nat_of_sqrt_mul_sub hk)
  have hcast_top : Tendsto (fun m : ℕ ↦ ((m + N : ℕ) : ℝ)) atTop atTop :=
    (tendsto_add_atTop_iff_nat N).mpr tendsto_natCast_atTop_atTop
  have hinv_nat : Tendsto (fun m : ℕ ↦ ((m + N : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hcast_top
  have hrad : Tendsto (fun m : ℕ ↦ 1 + 2 * (((m + N : ℕ) : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa only [add_zero, mul_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (2 : ℝ))).mul hinv_nat)
  have hr₁_top : Tendsto r₁ atTop atTop := by
    refine Tendsto.congr' ?_
      ((hk'_div.pos_mul_atTop hx.1 hcast_top).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    filter_upwards [eventually_ge_atTop 1] with m hm
    dsimp [r₁]; rw [div_mul_cancel₀ _ (by positivity)]
  have hr₂_top : Tendsto r₂ atTop atTop := by
    refine Tendsto.congr' ?_ (((tendsto_const_nhds.sub hk'_div).pos_mul_atTop
      (sub_pos.mpr hx.2) hcast_top).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    filter_upwards [eventually_ge_atTop 1] with m hm
    dsimp [r₂]; rw [sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
  have hr_ratio : Tendsto (fun m ↦ r₁ m / (r₁ m + r₂ m)) atTop (𝓝 x) := by
    refine Tendsto.congr' ?_
      (by simpa only [add_zero, div_one] using (hk'_div.add hinv_nat).div hrad one_ne_zero)
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [hsum m]; dsimp [r₁]; field_simp [(by positivity : ((m + N : ℕ) : ℝ) ≠ 0)]
  have hbeta := beta_tendstoInDistribution_normal hx hr₁_pos hr₂_pos hr₁_top hr₂_top hr_ratio
    (β := fun m ↦ B (m + N)) (P := fun m ↦ P (m + N))
    (fun m ↦ hB (m + N) (Nat.le_add_left N m)) (HasLaw.id (μ := P₀))
  let M : ℕ → ℝ := fun m ↦ √(((m + N : ℕ) : ℝ) + 2) / √((m + N : ℕ) : ℝ)
  let c₀ : ℕ → ℝ := fun m ↦ √((m + N : ℕ) : ℝ) * ((k' m + 1) / (((m + N : ℕ) : ℝ) + 2) - x)
  have hM_lim : Tendsto M atTop (𝓝 1) := by
    refine Tendsto.congr' ?_ (by simpa only [Real.sqrt_one] using hrad.sqrt)
    filter_upwards [eventually_ge_atTop 1] with m hm
    dsimp [M]; rw [← Real.sqrt_div (by positivity)]; congr 1
    field_simp [(by positivity : ((m + N : ℕ) : ℝ) ≠ 0)]
  have hslutsky₁ := hbeta.inv_smul_of_tendsto_measure_abs_sub_ge (s := fun m _ ↦ M m)
    (c := (1 : ℝ)) one_ne_zero (fun _ ↦ aemeasurable_const) fun ε hε ↦ by
      simpa only [← Real.dist_eq] using
        tendsto_measureReal_dist_ge_of_tendsto (P := fun m ↦ P (m + N)) hM_lim ε hε
  have hc₀_lim : Tendsto c₀ atTop (𝓝 α) := by
    have hdiv : Tendsto (fun m : ℕ ↦ ((m + N : ℕ) : ℝ) / (((m + N : ℕ) : ℝ) + 2))
        atTop (𝓝 1) := by
      refine Tendsto.congr' ?_ (by simpa only [inv_one] using hrad.inv₀ one_ne_zero)
      filter_upwards [eventually_ge_atTop 1] with m hm
      field_simp [(by positivity : ((m + N : ℕ) : ℝ) ≠ 0)]
    have hfac : Tendsto (fun m : ℕ ↦ √((m + N : ℕ) : ℝ) / (((m + N : ℕ) : ℝ) + 2))
        atTop (𝓝 0) := squeeze_zero (fun _ ↦ by positivity) (fun m ↦ by
      dsimp only [Function.comp_def]
      rcases eq_or_ne (m + N) 0 with h0 | hne; · simp [h0]
      have hm0 : 0 < ((m + N : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
      rw [← one_div, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hm0), one_mul,
        Real.mul_self_sqrt hm0.le]; linarith)
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hcast_top))
    have hsum_lim := (hdiv.mul ((tendsto_add_atTop_iff_nat N).mpr hk)).add
      ((tendsto_const_nhds (x := 1 - 2 * x)).mul hfac)
    refine Tendsto.congr' ?_ (by simpa only [one_mul, mul_zero, add_zero] using hsum_lim)
    filter_upwards [eventually_ge_atTop 1] with m hm
    dsimp [c₀]; field_simp [(by positivity : ((m + N : ℕ) : ℝ) ≠ 0)]; ring
  have hslutsky₂ := hslutsky₁.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (g := fun p : ℝ × ℝ ↦ p.1 + p.2) (by fun_prop) (W := fun m _ ↦ c₀ m)
    (fun _ ↦ aemeasurable_const) fun ε hε ↦
      tendsto_measureReal_dist_ge_of_tendsto (P := fun m ↦ P (m + N)) hc₀_lim ε hε
  refine ⟨fun n ↦ (continuous_const.mul
      (continuous_id.sub continuous_const)).measurable.comp_aemeasurable (hBm n),
    hZ.aemeasurable, (tendsto_add_atTop_iff_nat N).mp ?_⟩
  have hadd := gaussianReal_add_const (HasLaw.id (μ := P₀)) α
  rw [zero_add] at hadd
  rw [show (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨P₀.map (fun ω' : ℝ ↦ (1 : ℝ)⁻¹ • ω' + α), inferInstance⟩ from
    ProbabilityMeasure.toMeasure_injective <| by
      simpa only [ProbabilityMeasure.coe_mk, inv_one, one_smul, id_eq] using
        hZ.map_eq.trans hadd.map_eq.symm]
  refine hslutsky₂.tendsto.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  refine ProbabilityMeasure.toMeasure_injective (congr_arg (fun f ↦ (P (m + N)).map f)
    (funext fun _ ↦ ?_))
  have hm0 : 0 < ((m + N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  dsimp [M, c₀]; rw [hsum m]; dsimp [r₁]
  field_simp [(Real.sqrt_pos.mpr hm0).ne', (by positivity : ((m + N : ℕ) : ℝ) + 2 ≠ 0),
    (Real.sqrt_pos.mpr (by positivity : 0 < ((m + N : ℕ) : ℝ) + 2)).ne']; ring

/-- Shifted-center normal approximation for Beta distributions: if `B n` follows
`Beta(k n + 1, n - k n + 1)` with `-1 < k n < n + 1` and `√n * (k n / n - x) → α` for fixed
`x ∈ (0, 1)`, then `√n * (B n - x)` converges in distribution to `N(α, x(1 - x))`. -/
theorem beta_nat_tendstoInDistribution_normal {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {x α : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ → ℝ}
    (hk_lo : ∀ n, -1 < k n) (hk_hi : ∀ n, k n < (n : ℝ) + 1)
    (hk : Tendsto (fun n : ℕ ↦ √(n : ℝ) * (k n / n - x)) atTop (𝓝 α))
    {B : (n : ℕ) → Ω n → ℝ}
    (hB : ∀ n, HasLaw (B n) (betaMeasure (k n + 1) ((n : ℝ) - k n + 1)) (P n))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal α ⟨x * (1 - x), by nlinarith [hx.1, hx.2]⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (B n ω - x)) atTop Z P P' :=
  beta_nat_tendstoInDistribution_normal_from 0 hx (fun n _ ↦ hk_lo n) (fun n _ ↦ hk_hi n) hk
    (fun n ↦ (hB n).aemeasurable) (fun n _ ↦ hB n) hZ

/-- Asymptotic shifted-center normal approximation for Beta distributions when the Beta law and
parameter bounds hold eventually. -/
theorem beta_nat_eventually_tendstoInDistribution_normal {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {x α : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ → ℝ}
    (hk : Tendsto (fun n : ℕ ↦ √(n : ℝ) * (k n / n - x)) atTop (𝓝 α))
    {B : (n : ℕ) → Ω n → ℝ} (hBm : ∀ n, AEMeasurable (B n) (P n))
    (hB : ∀ᶠ n in atTop, HasLaw (B n) (betaMeasure (k n + 1) ((n : ℝ) - k n + 1)) (P n))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal α ⟨x * (1 - x), by nlinarith [hx.1, hx.2]⟩) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (B n ω - x)) atTop Z P P' := by
  have hev_mem : ∀ᶠ n in atTop, k n / n ∈ Set.Ioo (0 : ℝ) 1 :=
    (tendsto_div_nat_of_sqrt_mul_sub hk).eventually (isOpen_Ioo.mem_nhds hx)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hev_mem.and (eventually_ge_atTop 1)).and hB)
  exact beta_nat_tendstoInDistribution_normal_from N hx
    (fun n hn ↦ by linarith [(div_pos_iff_of_pos_right (by exact_mod_cast (hN n hn).1.2 :
      (0 : ℝ) < n)).mp (hN n hn).1.1.1])
    (fun n hn ↦ by linarith [(div_lt_one (by exact_mod_cast (hN n hn).1.2 :
      (0 : ℝ) < n)).mp (hN n hn).1.1.2])
    hk hBm (fun n hn ↦ (hN n hn).2) hZ

end Papers.arxiv_2303_11061
