module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masha Naslidnyk, Motonobu Kanagawa, Toni
   Karvonen, Maren Mahsereci, "Comparing Scale Parameter Estimators for Gaussian Process
   Interpolation with the Brownian Motion Prior: Leave-One-Out Cross Validation and Maximum
   Likelihood", arXiv:2307.07466 (v1), https://arxiv.org/abs/2307.07466, DOI:
   https://doi.org/10.1137/23M1586884. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GaussianProcess.Calibration
public import Papers.arxiv_2307_07466.ExplicitPosterior
public import Papers.arxiv_2307_07466.FunctionSpaces

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Gaussian Process Second-Moment Identities and Power-Gap Estimates

This module develops reusable Gaussian-process second-moment identities and power-difference
inequalities shared across the random-setting scale-estimator rate proofs (`Random.lean`) and the
credible-interval calibration analysis (`CredibleIntervals.lean`) of `arXiv:2307.07466v1`:

1. **Bilinear second moments and estimator integrability**: exact
   $\mathbb{E}[(\sum_i c_i f(x_i))^2]$ evaluation, almost-sure boundary vanishing
   $f(0) =^{\mathrm{a.e.}} 0$ when $K(0, 0) = 0$, and
   integrability of $\hat{\sigma}_{\mathrm{ML}}^2$, $\hat{\sigma}_{\mathrm{CV}}^2$, and
   $\hat{\sigma}_{\mathrm{ICV}}^2$ under any zero-mean `ProbabilityTheory.IsMeanCovGaussianProcess`.
2. **Closed-form second moments for $k_{0, H}$ and $k_{1, H}$**: exact increment, left-boundary,
   and weighted second-difference expectations (`main.tex:1318-1365`).
3. **Power-difference gap inequalities**: uniform upper and lower bounds for
   $(u + v)^p - u^p - v^p$ ($p > 1$) and $u^q + v^q - (u + v)^q$ ($q < 1$).

## Main declarations

* `Papers.arxiv_2307_07466.integral_linear_comb_sq`,
  `Papers.arxiv_2307_07466.eval_zero_ae_eq_zero_of_isMeanCovGP`,
  `Papers.arxiv_2307_07466.integral_sigmaSqML_eq`,
  `Papers.arxiv_2307_07466.integrable_cv_components`.
* `Papers.arxiv_2307_07466.integral_increment_sq_fbm`,
  `Papers.arxiv_2307_07466.integral_left_boundary_sq_fbm`,
  `Papers.arxiv_2307_07466.integral_weighted_diff_sq_fbm`,
  `Papers.arxiv_2307_07466.integral_increment_sq_ifbm`,
  `Papers.arxiv_2307_07466.integral_left_boundary_sq_ifbm`,
  `Papers.arxiv_2307_07466.integral_weighted_diff_sq_ifbm`.
* `Papers.arxiv_2307_07466.rpow_add_sub_ge_of_gt_one`,
  `Papers.arxiv_2307_07466.rpow_subadd_gap_bounds`,
  `Papers.arxiv_2307_07466.isTheta_of_eventually_bounds`,
  `Papers.arxiv_2307_07466.stepSize_rpow_bounds_of_isQuasiUniformWith`.

## Source correspondence

* `main.tex`:
  * `main.tex:1318-1324`: `integral_left_boundary_sq_fbm`, `integral_weighted_diff_sq_fbm`,
    `integral_increment_sq_fbm`.
  * `\label{eq:l=1-exp-2}` (`main.tex:1350-1365`): `integral_left_boundary_sq_ifbm`,
    `integral_weighted_diff_sq_ifbm`, `integral_increment_sq_ifbm`.
-/

@[expose] public section

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2307_07466

/-! ### 2. Bilinear second-moment identities for zero-mean Gaussian processes -/

section GPSecondMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Pairwise product integrability for a zero-mean `IsMeanCovGaussianProcess`. -/
lemma integrable_mul_of_isMeanCovGP {f : ℝ → Ω → ℝ} {K : ℝ → ℝ → ℝ}
    (hf : IsMeanCovGaussianProcess f 0 K P) (x y : ℝ) :
    Integrable (fun ω ↦ f x ω * f y ω) P :=
  ((hf.isGaussianProcess.hasGaussianLaw_eval x).memLp_two).integrable_mul
    ((hf.isGaussianProcess.hasGaussianLaw_eval y).memLp_two)

/-- Raw second-moment identity $\mathbb{E}[f(x) f(y)] = K(x, y)$ for a zero-mean Gaussian process
with covariance kernel `K`. -/
lemma integral_mul_of_isMeanCovGP {f : ℝ → Ω → ℝ} {K : ℝ → ℝ → ℝ}
    (hf : IsMeanCovGaussianProcess f 0 K P) (x y : ℝ) :
    ∫ ω, f x ω * f y ω ∂P = K x y := by
  have _ : IsProbabilityMeasure P := hf.isGaussianProcess.isProbabilityMeasure
  have hcov := hf.covariance_eq x y
  rw [covariance_eq_sub (hf.isGaussianProcess.hasGaussianLaw_eval x).memLp_two
    (hf.isGaussianProcess.hasGaussianLaw_eval y).memLp_two] at hcov
  have hx := hf.integral_eq x
  have hy := hf.integral_eq y
  simp only [Pi.zero_apply] at hx hy
  change ∫ ω, f x ω * f y ω ∂P - (∫ ω, f x ω ∂P) * (∫ ω, f y ω ∂P) = K x y at hcov
  rw [hx, hy, zero_mul, sub_zero] at hcov
  exact hcov

/-- Integrability of the squared finite linear combination $(\sum_i c_i f(x_i))^2$ for a zero-mean
Gaussian process. -/
lemma integrable_linear_comb_sq {m : ℕ} {f : ℝ → Ω → ℝ} {K : ℝ → ℝ → ℝ}
    (hf : IsMeanCovGaussianProcess f 0 K P) (c : Fin m → ℝ) (pts : Fin m → ℝ) :
    Integrable (fun ω ↦ (∑ i : Fin m, c i * f (pts i) ω) ^ 2) P := by
  have heq : (fun ω ↦ (∑ i : Fin m, c i * f (pts i) ω) ^ 2) =
      fun ω ↦ ∑ i : Fin m, ∑ j : Fin m, (c i * c j) * (f (pts i) ω * f (pts j) ω) := by
    ext ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_mul_of_isMeanCovGP hf (pts i) (pts j)).const_mul (c i * c j)

/-- Exact second moment $\mathbb{E}[(\sum_i c_i f(x_i))^2] = \sum_{i, j} c_i c_j K(x_i, x_j)$ for
a zero-mean Gaussian process with covariance kernel `K`. -/
lemma integral_linear_comb_sq {m : ℕ} {f : ℝ → Ω → ℝ} {K : ℝ → ℝ → ℝ}
    (hf : IsMeanCovGaussianProcess f 0 K P) (c : Fin m → ℝ) (pts : Fin m → ℝ) :
    ∫ ω, (∑ i : Fin m, c i * f (pts i) ω) ^ 2 ∂P =
      ∑ i : Fin m, ∑ j : Fin m, c i * c j * K (pts i) (pts j) := by
  have heq : (fun ω ↦ (∑ i : Fin m, c i * f (pts i) ω) ^ 2) =
      fun ω ↦ ∑ i : Fin m, ∑ j : Fin m, (c i * c j) * (f (pts i) ω * f (pts j) ω) := by
    ext ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_mul_of_isMeanCovGP hf (pts i) (pts j)).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦
    (integrable_mul_of_isMeanCovGP hf (pts i) (pts j)).const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_mul_of_isMeanCovGP hf]

/-- Almost-sure vanishing at $0$ for any zero-mean Gaussian process whose kernel satisfies
$K(0, 0) = 0$. -/
lemma eval_zero_ae_eq_zero_of_isMeanCovGP {f : ℝ → Ω → ℝ} {K : ℝ → ℝ → ℝ}
    (hf : IsMeanCovGaussianProcess f 0 K P) (hK0 : K 0 0 = 0) :
    f 0 =ᵐ[P] 0 := by
  have _ : IsProbabilityMeasure P := hf.isGaussianProcess.isProbabilityMeasure
  have hlaw := hf.hasLaw_eval 0
  simp only [Pi.zero_apply, hK0, Real.toNNReal_zero, gaussianReal_zero_var] at hlaw
  rw [Filter.EventuallyEq, ae_iff]
  simp only [Pi.zero_apply]
  have hpre : {ω | ¬f 0 ω = 0} = (f 0) ⁻¹' ({0}ᶜ : Set ℝ) := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
    (measurableSet_singleton (0 : ℝ)).compl, hlaw.map_eq]
  simp

/-- Pathwise modification invariance of `sigmaSqML` at $0$: for strictly positive observation sites
`xs`, `sigmaSqML xs g` coincides with the explicit sum using $0$ at `extPt xs 0`. -/
lemma sigmaSqML_eq_explicit_of_pos {N : ℕ} {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) (g : ℝ → ℝ) :
    sigmaSqML xs g =
      (∑ n : Fin N,
        ((if n.1 = 0 then g (xs n) else g (xs n) - g (xs ⟨n.1 - 1, by omega⟩)) ^ 2) /
          extStep xs n) / (N : ℝ) := by
  let g0 : ℝ → ℝ := fun x ↦ if x = 0 then 0 else g x
  have hg0_zero : g0 0 = 0 := by simp [g0]
  have hcomp : g ∘ xs = g0 ∘ xs := funext fun i ↦ by simp [g0, (hpos i).ne']
  have heq_ml : sigmaSqML xs g = sigmaSqML xs g0 := by
    rw [sigmaSqML_def, sigmaSqMLGeneral_def, sigmaSqML_def, sigmaSqMLGeneral_def, hcomp]
  rw [heq_ml, sigmaSqML_eq_explicit hpos hmono hg0_zero]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn0 : n.1 = 0
  · have hc0 : extPt xs n.castSucc = 0 := by
      have h0 : n.castSucc = 0 := Fin.ext hn0
      rw [h0, extPt_zero]
    simp [hn0, hc0, g0, (hpos n).ne']
  · have hc : extPt xs n.castSucc = xs ⟨n.1 - 1, by omega⟩ := by
      have hs : n.castSucc = (⟨n.1 - 1, by omega⟩ : Fin N).succ := Fin.ext (by dsimp; omega)
      rw [hs, extPt_succ]
    simp [hn0, hc, g0, (hpos n).ne', (hpos ⟨n.1 - 1, by omega⟩).ne']

/-- Integrability and linearity of expectation for `sigmaSqML` under any zero-mean Gaussian
process with $K(0, 0) = 0$. -/
lemma integral_sigmaSqML_eq {N : ℕ} {xs : Fin N → ℝ} (hpos : ∀ i, 0 < xs i)
    (hmono : StrictMono xs) {f : ℝ → Ω → ℝ} {K : ℝ → ℝ → ℝ}
    (hf : IsMeanCovGaussianProcess f 0 K P) (hK0 : K 0 0 = 0) :
    Integrable (fun ω ↦ sigmaSqML xs (f · ω)) P ∧
      ∫ ω, sigmaSqML xs (f · ω) ∂P =
        (∑ n : Fin N,
          (∫ ω, (f (extPt xs n.succ) ω - f (extPt xs n.castSucc) ω) ^ 2 ∂P) / extStep xs n) /
          (N : ℝ) := by
  have hf0_ae := eval_zero_ae_eq_zero_of_isMeanCovGP hf hK0
  have hae : (fun ω ↦ sigmaSqML xs (f · ω)) =ᵐ[P]
      fun ω ↦ (∑ n : Fin N,
        (f (extPt xs n.succ) ω - f (extPt xs n.castSucc) ω) ^ 2 / extStep xs n) / (N : ℝ) := by
    filter_upwards [hf0_ae] with ω hω0
    exact sigmaSqML_eq_explicit hpos hmono hω0
  have hterm_int (n : Fin N) :
      Integrable (fun ω ↦ (f (extPt xs n.succ) ω - f (extPt xs n.castSucc) ω) ^ 2 /
        extStep xs n) P := by
    have hsq : (fun ω ↦ (f (extPt xs n.succ) ω - f (extPt xs n.castSucc) ω) ^ 2 /
          extStep xs n) =
        fun ω ↦ (∑ i : Fin 2, (![(-1 : ℝ), 1] i) *
          f (![extPt xs n.castSucc, extPt xs n.succ] i) ω) ^ 2 / extStep xs n := by
      ext ω; rw [Fin.sum_univ_two]; simp; ring
    rw [hsq]
    exact (integrable_linear_comb_sq hf ![-1, 1]
      ![extPt xs n.castSucc, extPt xs n.succ]).div_const _
  have hrhs_int : Integrable (fun ω ↦ (∑ n : Fin N,
      (f (extPt xs n.succ) ω - f (extPt xs n.castSucc) ω) ^ 2 / extStep xs n) / (N : ℝ)) P :=
    (integrable_finsetSum _ fun n _ ↦ hterm_int n).div_const _
  refine ⟨hrhs_int.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_div, integral_finsetSum _ fun n _ ↦ hterm_int n]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ integral_div _ _

/-- Integrability of `cvBoundaryLeft`, `cvInteriorSum`, `cvBoundaryRight`, `sigmaSqCV`, and
`sigmaSqICV` under any zero-mean Gaussian process. -/
lemma integrable_cv_components {N : ℕ} (hN : 2 ≤ N) {xs : Fin N → ℝ}
    (hpos : ∀ i, 0 < xs i) (hmono : StrictMono xs) {f : ℝ → Ω → ℝ} {K : ℝ → ℝ → ℝ}
    (hf : IsMeanCovGaussianProcess f 0 K P) :
    Integrable (fun ω ↦ cvBoundaryLeft xs (f · ω)) P ∧
      Integrable (fun ω ↦ cvInteriorSum xs (f · ω)) P ∧
      Integrable (fun ω ↦ cvBoundaryRight xs (f · ω)) P ∧
      Integrable (fun ω ↦ sigmaSqCV xs (f · ω)) P ∧
      Integrable (fun ω ↦ sigmaSqICV xs (f · ω)) P := by
  have hB1 : Integrable (fun ω ↦ cvBoundaryLeft xs (f · ω)) P := by
    have heq : (fun ω ↦ cvBoundaryLeft xs (f · ω)) =
        fun ω ↦ (∑ i : Fin 2, (![xs ⟨1, by omega⟩, -xs ⟨0, by omega⟩] i) *
          f (![xs ⟨0, by omega⟩, xs ⟨1, by omega⟩] i) ω) ^ 2 /
          ((N : ℝ) * (xs ⟨0, by omega⟩ * xs ⟨1, by omega⟩ *
            (xs ⟨1, by omega⟩ - xs ⟨0, by omega⟩))) := by
      ext ω; rw [cvBoundaryLeft_of_ge hN, Fin.sum_univ_two]; simp; ring
    rw [heq]
    exact (integrable_linear_comb_sq hf _ _).div_const _
  have hIntTerm (n : Fin N) (hn0 : 0 < n.1) (hn1 : n.1 + 1 < N) :
      Integrable (fun ω ↦ cvInteriorTerm xs (f · ω) n hn0 hn1) P := by
    let u := xs n - xs ⟨n.1 - 1, by omega⟩
    let v := xs ⟨n.1 + 1, hn1⟩ - xs n
    have heq : (fun ω ↦ cvInteriorTerm xs (f · ω) n hn0 hn1) =
        fun ω ↦ (∑ i : Fin 3, (![v, -(u + v), u] i) *
          f (![xs ⟨n.1 - 1, by omega⟩, xs n, xs ⟨n.1 + 1, hn1⟩] i) ω) ^ 2 /
          ((v + u) * v * u) := by
      ext ω; rw [cvInteriorTerm_def, Fin.sum_univ_three]; dsimp [u, v]; ring
    rw [heq]
    exact (integrable_linear_comb_sq hf _ _).div_const _
  have hISum : Integrable (fun ω ↦ cvInteriorSum xs (f · ω)) P := by
    have heq : (fun ω ↦ cvInteriorSum xs (f · ω)) =
        fun ω ↦ (∑ n : Fin N, if hn : 0 < n.1 ∧ n.1 + 1 < N then
          cvInteriorTerm xs (f · ω) n hn.1 hn.2 else 0) / (N : ℝ) := funext fun _ ↦ rfl
    rw [heq]
    refine (integrable_finsetSum _ fun n _ ↦ ?_).div_const _
    split_ifs with hn
    · exact hIntTerm n hn.1 hn.2
    · exact integrable_zero _ _ _
  have hB2 : Integrable (fun ω ↦ cvBoundaryRight xs (f · ω)) P := by
    have heq : (fun ω ↦ cvBoundaryRight xs (f · ω)) =
        fun ω ↦ (∑ i : Fin 2, (![(-1 : ℝ), 1] i) *
          f (![xs ⟨N - 2, by omega⟩, xs ⟨N - 1, by omega⟩] i) ω) ^ 2 /
          ((N : ℝ) * (xs ⟨N - 1, by omega⟩ - xs ⟨N - 2, by omega⟩)) := by
      ext ω; rw [cvBoundaryRight_of_ge hN, Fin.sum_univ_two]; simp; ring
    rw [heq]
    exact (integrable_linear_comb_sq hf _ _).div_const _
  have hCV : Integrable (fun ω ↦ sigmaSqCV xs (f · ω)) P := by
    have heq : (fun ω ↦ sigmaSqCV xs (f · ω)) =
        fun ω ↦ cvBoundaryLeft xs (f · ω) + cvInteriorSum xs (f · ω) +
          cvBoundaryRight xs (f · ω) :=
      funext fun ω ↦ sigmaSqCV_eq_explicit hN hpos hmono (f · ω)
    rw [heq]
    exact (hB1.add hISum).add hB2
  have hICV : Integrable (fun ω ↦ sigmaSqICV xs (f · ω)) P := by
    have heq : (fun ω ↦ sigmaSqICV xs (f · ω)) = fun ω ↦ cvInteriorSum xs (f · ω) :=
      funext fun ω ↦ sigmaSqICV_eq_cvInteriorSum hpos hmono (f · ω)
    rwa [heq]
  exact ⟨hB1, hISum, hB2, hCV, hICV⟩

/-! ### 3. Exact expectations for $k_{0, H}$ and $k_{1, H}$ (`l = 0` and `l = 1`) -/

/-- Exact increment second moment $\mathbb{E}[(f(b) - f(a))^2] = (b - a)^{2H}$ for
`gpPriorKernel 0 H`. -/
theorem integral_increment_sq_fbm {H : ℝ} (hH0 : 0 < H) {f : ℝ → Ω → ℝ}
    (hf : IsMeanCovGaussianProcess f 0 (gpPriorKernel 0 H) P) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ ω, (f b ω - f a ω) ^ 2 ∂P = (b - a) ^ (2 * H) := by
  have hb : 0 ≤ b := ha.trans hab
  have heq : (fun ω ↦ (f b ω - f a ω) ^ 2) =
      fun ω ↦ (∑ i : Fin 2, (![(-1 : ℝ), 1] i) * f (![a, b] i) ω) ^ 2 := by
    ext ω; rw [Fin.sum_univ_two]; simp; ring
  rw [heq, integral_linear_comb_sq hf]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, gpPriorKernel_zero ha ha,
    gpPriorKernel_zero ha hb, gpPriorKernel_zero hb ha, gpPriorKernel_zero hb hb,
    fbmKernel_def, abs_of_nonneg ha, abs_of_nonneg hb, sub_self, abs_zero,
    Real.zero_rpow (by positivity : 2 * H ≠ 0), abs_sub_comm a b,
    abs_of_nonneg (sub_nonneg.mpr hab)]
  ring

/-- Exact left-boundary second moment
$\mathbb{E}[(x_2 f(x_1) - x_1 f(x_2))^2] = x_1 x_2 (x_2 - x_1)
(x_1^{2H-1} + (x_2 - x_1)^{2H-1} - x_2^{2H-1})$ for `gpPriorKernel 0 H`. -/
theorem integral_left_boundary_sq_fbm {H : ℝ} (hH0 : 0 < H) {f : ℝ → Ω → ℝ}
    (hf : IsMeanCovGaussianProcess f 0 (gpPriorKernel 0 H) P) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) :
    ∫ ω, (x₂ * f x₁ ω - x₁ * f x₂ ω) ^ 2 ∂P =
      x₁ * x₂ * (x₂ - x₁) *
        (x₁ ^ (2 * H - 1) + (x₂ - x₁) ^ (2 * H - 1) - x₂ ^ (2 * H - 1)) := by
  have hx₂ : 0 < x₂ := hx₁.trans hx₁₂
  have hd : 0 < x₂ - x₁ := sub_pos.mpr hx₁₂
  have heq : (fun ω ↦ (x₂ * f x₁ ω - x₁ * f x₂ ω) ^ 2) =
      fun ω ↦ (∑ i : Fin 2, (![x₂, -x₁] i) * f (![x₁, x₂] i) ω) ^ 2 := by
    ext ω; rw [Fin.sum_univ_two]; simp; ring
  rw [heq, integral_linear_comb_sq hf]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, gpPriorKernel_zero hx₁.le hx₁.le,
    gpPriorKernel_zero hx₁.le hx₂.le, gpPriorKernel_zero hx₂.le hx₁.le,
    gpPriorKernel_zero hx₂.le hx₂.le, fbmKernel_def, abs_of_nonneg hx₁.le,
    abs_of_nonneg hx₂.le, sub_self, abs_zero, Real.zero_rpow (by positivity : 2 * H ≠ 0),
    abs_sub_comm x₁ x₂, abs_of_nonneg hd.le]
  have hp1 : x₁ ^ (2 * H) = x₁ * x₁ ^ (2 * H - 1) := by
    rw [← Real.rpow_one_add' hx₁.le (by linarith)]; congr 1; ring
  have hp2 : x₂ ^ (2 * H) = x₂ * x₂ ^ (2 * H - 1) := by
    rw [← Real.rpow_one_add' hx₂.le (by linarith)]; congr 1; ring
  have hpd : (x₂ - x₁) ^ (2 * H) = (x₂ - x₁) * (x₂ - x₁) ^ (2 * H - 1) := by
    rw [← Real.rpow_one_add' hd.le (by linarith)]; congr 1; ring
  rw [hp1, hp2, hpd]
  ring

/-- Exact weighted second-difference second moment for `gpPriorKernel 0 H`:
for $a \ge 0$ and $u, v > 0$,
$\mathbb{E}[(u [f(a+u+v) - f(a+u)] - v [f(a+u) - f(a)])^2] =
u v (u + v) (u^{2H-1} + v^{2H-1} - (u + v)^{2H-1})$. -/
theorem integral_weighted_diff_sq_fbm {H : ℝ} (hH0 : 0 < H) {f : ℝ → Ω → ℝ}
    (hf : IsMeanCovGaussianProcess f 0 (gpPriorKernel 0 H) P) {a u v : ℝ}
    (ha : 0 ≤ a) (hu : 0 < u) (hv : 0 < v) :
    ∫ ω, (u * (f (a + u + v) ω - f (a + u) ω) - v * (f (a + u) ω - f a ω)) ^ 2 ∂P =
      u * v * (u + v) * (u ^ (2 * H - 1) + v ^ (2 * H - 1) - (u + v) ^ (2 * H - 1)) := by
  have hb : 0 ≤ a + u := by linarith
  have hc : 0 ≤ a + u + v := by linarith
  have huv : 0 < u + v := add_pos hu hv
  have heq : (fun ω ↦ (u * (f (a + u + v) ω - f (a + u) ω) -
        v * (f (a + u) ω - f a ω)) ^ 2) =
      fun ω ↦ (∑ i : Fin 3, (![v, -(u + v), u] i) * f (![a, a + u, a + u + v] i) ω) ^ 2 := by
    ext ω; rw [Fin.sum_univ_three]; simp; ring
  rw [heq, integral_linear_comb_sq hf, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three]
  dsimp
  simp only [
    gpPriorKernel_zero ha ha, gpPriorKernel_zero ha hb, gpPriorKernel_zero ha hc,
    gpPriorKernel_zero hb ha, gpPriorKernel_zero hb hb, gpPriorKernel_zero hb hc,
    gpPriorKernel_zero hc ha, gpPriorKernel_zero hc hb, gpPriorKernel_zero hc hc,
    fbmKernel_def, abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc, sub_self, abs_zero,
    Real.zero_rpow (by positivity : 2 * H ≠ 0)]
  have hab1 : |a - (a + u)| = u := by rw [show a - (a + u) = -u by ring, abs_neg, abs_of_pos hu]
  have hab2 : |a + u - a| = u := by rw [show a + u - a = u by ring, abs_of_pos hu]
  have hac1 : |a - (a + u + v)| = u + v := by
    rw [show a - (a + u + v) = -(u + v) by ring, abs_neg, abs_of_pos huv]
  have hac2 : |a + u + v - a| = u + v := by
    rw [show a + u + v - a = u + v by ring, abs_of_pos huv]
  have hbc1 : |a + u - (a + u + v)| = v := by
    rw [show a + u - (a + u + v) = -v by ring, abs_neg, abs_of_pos hv]
  have hbc2 : |a + u + v - (a + u)| = v := by
    rw [show a + u + v - (a + u) = v by ring, abs_of_pos hv]
  rw [hab1, hab2, hac1, hac2, hbc1, hbc2]
  have hpu : u ^ (2 * H) = u * u ^ (2 * H - 1) := by
    rw [← Real.rpow_one_add' hu.le (by linarith)]; congr 1; ring
  have hpv : v ^ (2 * H) = v * v ^ (2 * H - 1) := by
    rw [← Real.rpow_one_add' hv.le (by linarith)]; congr 1; ring
  have hpuv : (u + v) ^ (2 * H) = (u + v) * (u + v) ^ (2 * H - 1) := by
    rw [← Real.rpow_one_add' huv.le (by linarith)]; congr 1; ring
  rw [hpu, hpv, hpuv]
  ring

private lemma gpPriorKernel_one_eq_explicit {H x x' : ℝ} (hH0 : 0 < H)
    (hx : 0 ≤ x) (hx' : 0 ≤ x') :
    gpPriorKernel 1 H x x' = ifbmKernelExplicit H x x' := by
  rw [gpPriorKernel_one hx hx', ifbmKernel_eq_ifbmKernelExplicit hH0 hx hx']

/-- Exact increment second moment for `gpPriorKernel 1 H`: for $0 \le a \le b$,
$\mathbb{E}[(f(b) - f(a))^2] = \frac{b - a}{2H + 1}
\left(b^{2H + 1} - a^{2H + 1} - \frac{(b - a)^{2H + 1}}{2(H + 1)}\right)$. -/
theorem integral_increment_sq_ifbm {H : ℝ} (hH0 : 0 < H) {f : ℝ → Ω → ℝ}
    (hf : IsMeanCovGaussianProcess f 0 (gpPriorKernel 1 H) P) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ ω, (f b ω - f a ω) ^ 2 ∂P =
      ((b - a) / (2 * H + 1)) *
        (b ^ (2 * H + 1) - a ^ (2 * H + 1) - (b - a) ^ (2 * H + 1) / (2 * (H + 1))) := by
  have hb : 0 ≤ b := ha.trans hab
  have hd : 0 ≤ b - a := sub_nonneg.mpr hab
  have heq : (fun ω ↦ (f b ω - f a ω) ^ 2) =
      fun ω ↦ (∑ i : Fin 2, (![(-1 : ℝ), 1] i) * f (![a, b] i) ω) ^ 2 := by
    ext ω; rw [Fin.sum_univ_two]; simp; ring
  rw [heq, integral_linear_comb_sq hf, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, gpPriorKernel_one_eq_explicit hH0 ha ha,
    gpPriorKernel_one_eq_explicit hH0 ha hb, gpPriorKernel_one_eq_explicit hH0 hb ha,
    gpPriorKernel_one_eq_explicit hH0 hb hb, ifbmKernelExplicit_def, sub_self, abs_zero,
    Real.zero_rpow (by positivity : 2 * H + 2 ≠ 0), abs_sub_comm a b, abs_of_nonneg hd]
  have hpa : a ^ (2 * H + 2) = a * a ^ (2 * H + 1) := by
    rw [show (2 * H + 2 : ℝ) = 1 + (2 * H + 1) by ring, Real.rpow_one_add' ha (by positivity)]
  have hpb : b ^ (2 * H + 2) = b * b ^ (2 * H + 1) := by
    rw [show (2 * H + 2 : ℝ) = 1 + (2 * H + 1) by ring, Real.rpow_one_add' hb (by positivity)]
  have hpd : (b - a) ^ (2 * H + 2) = (b - a) * (b - a) ^ (2 * H + 1) := by
    rw [show (2 * H + 2 : ℝ) = 1 + (2 * H + 1) by ring, Real.rpow_one_add' hd (by positivity)]
  rw [hpa, hpb, hpd]
  have h1 : (2 * H + 1 : ℝ) ≠ 0 := by positivity
  have h2 : (H + 1 : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

/-- Exact left-boundary second moment for `gpPriorKernel 1 H`: for $0 < x_1 < x_2$,
$\mathbb{E}[(x_2 f(x_1) - x_1 f(x_2))^2] =
\frac{x_1 x_2 (x_2 - x_1)}{2(H + 1)(2H + 1)}
\left(x_2^{2H + 1} - x_1^{2H + 1} - (x_2 - x_1)^{2H + 1}\right)$. -/
theorem integral_left_boundary_sq_ifbm {H : ℝ} (hH0 : 0 < H) {f : ℝ → Ω → ℝ}
    (hf : IsMeanCovGaussianProcess f 0 (gpPriorKernel 1 H) P) {x₁ x₂ : ℝ}
    (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂) :
    ∫ ω, (x₂ * f x₁ ω - x₁ * f x₂ ω) ^ 2 ∂P =
      (x₁ * x₂ * (x₂ - x₁) / (2 * (H + 1) * (2 * H + 1))) *
        (x₂ ^ (2 * H + 1) - x₁ ^ (2 * H + 1) - (x₂ - x₁) ^ (2 * H + 1)) := by
  have hx₂ : 0 < x₂ := hx₁.trans hx₁₂
  have hd : 0 < x₂ - x₁ := sub_pos.mpr hx₁₂
  have heq : (fun ω ↦ (x₂ * f x₁ ω - x₁ * f x₂ ω) ^ 2) =
      fun ω ↦ (∑ i : Fin 2, (![x₂, -x₁] i) * f (![x₁, x₂] i) ω) ^ 2 := by
    ext ω; rw [Fin.sum_univ_two]; simp; ring
  rw [heq, integral_linear_comb_sq hf, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    gpPriorKernel_one_eq_explicit hH0 hx₁.le hx₁.le,
    gpPriorKernel_one_eq_explicit hH0 hx₁.le hx₂.le,
    gpPriorKernel_one_eq_explicit hH0 hx₂.le hx₁.le,
    gpPriorKernel_one_eq_explicit hH0 hx₂.le hx₂.le,
    ifbmKernelExplicit_def, sub_self, abs_zero, Real.zero_rpow (by positivity : 2 * H + 2 ≠ 0),
    abs_sub_comm x₁ x₂, abs_of_nonneg hd.le]
  have hp1 : x₁ ^ (2 * H + 2) = x₁ * x₁ ^ (2 * H + 1) := by
    rw [show (2 * H + 2 : ℝ) = 1 + (2 * H + 1) by ring, Real.rpow_one_add' hx₁.le (by positivity)]
  have hp2 : x₂ ^ (2 * H + 2) = x₂ * x₂ ^ (2 * H + 1) := by
    rw [show (2 * H + 2 : ℝ) = 1 + (2 * H + 1) by ring, Real.rpow_one_add' hx₂.le (by positivity)]
  have hpd : (x₂ - x₁) ^ (2 * H + 2) = (x₂ - x₁) * (x₂ - x₁) ^ (2 * H + 1) := by
    rw [show (2 * H + 2 : ℝ) = 1 + (2 * H + 1) by ring, Real.rpow_one_add' hd.le (by positivity)]
  rw [hp1, hp2, hpd]
  have h1 : (2 * H + 1 : ℝ) ≠ 0 := by positivity
  have h2 : (H + 1 : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

/-- Exact weighted second-difference second moment for `gpPriorKernel 1 H`: for $a \ge 0$ and
$u, v > 0$,
$\mathbb{E}[(u [f(a+u+v) - f(a+u)] - v [f(a+u) - f(a)])^2] =
\frac{u v (u + v)}{2(H + 1)(2H + 1)} ((u + v)^{2H + 1} - u^{2H + 1} - v^{2H + 1})$. -/
theorem integral_weighted_diff_sq_ifbm {H : ℝ} (hH0 : 0 < H) {f : ℝ → Ω → ℝ}
    (hf : IsMeanCovGaussianProcess f 0 (gpPriorKernel 1 H) P) {a u v : ℝ}
    (ha : 0 ≤ a) (hu : 0 < u) (hv : 0 < v) :
    ∫ ω, (u * (f (a + u + v) ω - f (a + u) ω) - v * (f (a + u) ω - f a ω)) ^ 2 ∂P =
      (u * v * (u + v) / (2 * (H + 1) * (2 * H + 1))) *
        ((u + v) ^ (2 * H + 1) - u ^ (2 * H + 1) - v ^ (2 * H + 1)) := by
  have hb : 0 ≤ a + u := by linarith
  have hc : 0 ≤ a + u + v := by linarith
  have huv : 0 < u + v := add_pos hu hv
  have heq : (fun ω ↦ (u * (f (a + u + v) ω - f (a + u) ω) -
        v * (f (a + u) ω - f a ω)) ^ 2) =
      fun ω ↦ (∑ i : Fin 3, (![v, -(u + v), u] i) * f (![a, a + u, a + u + v] i) ω) ^ 2 := by
    ext ω; rw [Fin.sum_univ_three]; simp; ring
  rw [heq, integral_linear_comb_sq hf, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three]
  dsimp
  simp only [
    gpPriorKernel_one_eq_explicit hH0 ha ha, gpPriorKernel_one_eq_explicit hH0 ha hb,
    gpPriorKernel_one_eq_explicit hH0 ha hc, gpPriorKernel_one_eq_explicit hH0 hb ha,
    gpPriorKernel_one_eq_explicit hH0 hb hb, gpPriorKernel_one_eq_explicit hH0 hb hc,
    gpPriorKernel_one_eq_explicit hH0 hc ha, gpPriorKernel_one_eq_explicit hH0 hc hb,
    gpPriorKernel_one_eq_explicit hH0 hc hc, ifbmKernelExplicit_def, sub_self, abs_zero,
    Real.zero_rpow (by positivity : 2 * H + 2 ≠ 0)]
  have hab1 : |a - (a + u)| = u := by rw [show a - (a + u) = -u by ring, abs_neg, abs_of_pos hu]
  have hab2 : |a + u - a| = u := by rw [show a + u - a = u by ring, abs_of_pos hu]
  have hac1 : |a - (a + u + v)| = u + v := by
    rw [show a - (a + u + v) = -(u + v) by ring, abs_neg, abs_of_pos huv]
  have hac2 : |a + u + v - a| = u + v := by
    rw [show a + u + v - a = u + v by ring, abs_of_pos huv]
  have hbc1 : |a + u - (a + u + v)| = v := by
    rw [show a + u - (a + u + v) = -v by ring, abs_neg, abs_of_pos hv]
  have hbc2 : |a + u + v - (a + u)| = v := by
    rw [show a + u + v - (a + u) = v by ring, abs_of_pos hv]
  rw [hab1, hab2, hac1, hac2, hbc1, hbc2]
  have hpa : a ^ (2 * H + 2) = a * a ^ (2 * H + 1) := by
    rw [show (2 * H + 2 : ℝ) = 1 + (2 * H + 1) by ring, Real.rpow_one_add' ha (by positivity)]
  have hpb : (a + u) ^ (2 * H + 2) = (a + u) * (a + u) ^ (2 * H + 1) := by
    rw [show (2 * H + 2 : ℝ) = 1 + (2 * H + 1) by ring, Real.rpow_one_add' hb (by positivity)]
  have hpc : (a + u + v) ^ (2 * H + 2) = (a + u + v) * (a + u + v) ^ (2 * H + 1) := by
    rw [show (2 * H + 2 : ℝ) = 1 + (2 * H + 1) by ring, Real.rpow_one_add' hc (by positivity)]
  have hpu : u ^ (2 * H + 2) = u * u ^ (2 * H + 1) := by
    rw [show (2 * H + 2 : ℝ) = 1 + (2 * H + 1) by ring, Real.rpow_one_add' hu.le (by positivity)]
  have hpv : v ^ (2 * H + 2) = v * v ^ (2 * H + 1) := by
    rw [show (2 * H + 2 : ℝ) = 1 + (2 * H + 1) by ring, Real.rpow_one_add' hv.le (by positivity)]
  have hpuv : (u + v) ^ (2 * H + 2) = (u + v) * (u + v) ^ (2 * H + 1) := by
    rw [show (2 * H + 2 : ℝ) = 1 + (2 * H + 1) by ring, Real.rpow_one_add' huv.le (by positivity)]
  rw [hpa, hpb, hpc, hpu, hpv, hpuv]
  have h1 : (2 * H + 1 : ℝ) ≠ 0 := by positivity
  have h2 : (H + 1 : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

end GPSecondMoments

/-! ### 4. Power-difference bounds and tight $\Theta(\cdot)$ expected rates -/

section ExpectedRates

/-- Superadditivity gap $(u + v)^p - u^p - v^p \ge 2 (2^{p - 1} - 1) s^p$ for $p > 1$ and
$u, v \ge s > 0$. -/
lemma rpow_add_sub_ge_of_gt_one {p s u v : ℝ} (hp : 1 < p) (hs : 0 < s)
    (hu : s ≤ u) (hv : s ≤ v) :
    2 * (2 ^ (p - 1) - 1) * s ^ p ≤ (u + v) ^ p - u ^ p - v ^ p := by
  have hmono_right {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hab : a ≤ b) :
      (x + a) ^ p - a ^ p ≤ (x + b) ^ p - b ^ p := by
    rcases hab.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hhd (t : ℝ) (ht : 0 < t) :=
        (((hasDerivAt_id t).const_add x).rpow_const (p := p)
          (Or.inl (by dsimp; linarith))).sub
          ((hasDerivAt_id t).rpow_const (p := p) (Or.inl ht.ne'))
      let g : ℝ → ℝ := (fun y ↦ (x + id y) ^ p) - (fun y ↦ (id y) ^ p)
      have hcont : ContinuousOn g (Icc a b) := fun t ht ↦
        (hhd t (ha.trans_le ht.1)).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ g (Ioo a b) := fun t ht ↦
        (hhd t (ha.trans ht.1)).differentiableAt.differentiableWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt hcont hdiff
      have hξ_pos : 0 < ξ := ha.trans hξ.1
      rw [(hhd ξ hξ_pos).deriv] at hslope
      dsimp only [id] at hslope
      have hd_pos : 0 ≤ 1 * p * (x + ξ) ^ (p - 1) - 1 * p * ξ ^ (p - 1) := by
        have hle : ξ ^ (p - 1) ≤ (x + ξ) ^ (p - 1) :=
          Real.rpow_le_rpow hξ_pos.le (by linarith) (by linarith)
        nlinarith
      have hprod := mul_nonneg hd_pos (sub_pos.mpr hlt).le
      rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hprod
      dsimp [g] at hprod
      linarith
  have hu_pos : 0 < u := hs.trans_le hu
  have step1 : (u + s) ^ p - u ^ p - s ^ p ≤ (u + v) ^ p - u ^ p - v ^ p := by
    have h := hmono_right hu_pos hs hv
    linarith
  have step2 : (s + s) ^ p - s ^ p - s ^ p ≤ (u + s) ^ p - u ^ p - s ^ p := by
    have h := hmono_right hs hs hu
    rw [add_comm s u] at h
    linarith
  have hval : (s + s) ^ p - s ^ p - s ^ p = 2 * (2 ^ (p - 1) - 1) * s ^ p := by
    rw [show s + s = 2 * s by ring, Real.mul_rpow zero_le_two hs.le]
    have h2p : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
      rw [← Real.rpow_one_add' zero_le_two (by linarith)]; congr 1; ring
    rw [h2p]; ring
  linarith

/-- Nonnegativity $(u + v)^p - u^p - v^p \ge 0$ for $p \ge 1$ and $u, v \ge 0$. -/
lemma rpow_add_sub_nonneg {p u v : ℝ} (hp : 1 ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ (u + v) ^ p - u ^ p - v ^ p := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [Real.zero_rpow (by linarith : p ≠ 0)]
  · rcases eq_or_lt_of_le hv with rfl | hv_pos
    · simp [Real.zero_rpow (by linarith : p ≠ 0)]
    · rcases eq_or_lt_of_le hp with rfl | hp_gt
      · simp
      · have hs : 0 < min u v := lt_min hu_pos hv_pos
        have h := rpow_add_sub_ge_of_gt_one hp_gt hs (min_le_left u v) (min_le_right u v)
        have h2 : 1 ≤ (2 : ℝ) ^ (p - 1) := Real.one_le_rpow one_le_two (by linarith)
        exact le_trans (by positivity) h

/-- Subadditivity gap bounds for $u^q + v^q - (u + v)^q$ when $-1 < q < 1$ and
$0 < s \le u, v \le M$: positive lower and upper multiples in terms of $s$ and $M$. -/
lemma rpow_subadd_gap_bounds {q s M u v : ℝ} (hq_lt : q < 1) (hs : 0 < s)
    (hsu : s ≤ u) (hsv : s ≤ v) (huM : u ≤ M) (hvM : v ≤ M) :
    (if q ≤ 0 then M ^ q else (2 - 2 ^ q) * s ^ q) ≤ u ^ q + v ^ q - (u + v) ^ q ∧
      u ^ q + v ^ q - (u + v) ^ q ≤ 2 * (if q ≤ 0 then s ^ q else M ^ q) := by
  have hu_pos : 0 < u := hs.trans_le hsu
  have hv_pos : 0 < v := hs.trans_le hsv
  have hM_pos : 0 < M := hu_pos.trans_le huM
  have huv_pos : 0 < u + v := add_pos hu_pos hv_pos
  split_ifs with hq0
  · refine ⟨?_, ?_⟩
    · have h1 : (u + v) ^ q ≤ u ^ q :=
        Real.rpow_le_rpow_of_nonpos hu_pos (by linarith) hq0
      have h2 : M ^ q ≤ v ^ q :=
        Real.rpow_le_rpow_of_nonpos hv_pos hvM hq0
      linarith
    · have h1 : u ^ q ≤ s ^ q := Real.rpow_le_rpow_of_nonpos hs hsu hq0
      have h2 : v ^ q ≤ s ^ q := Real.rpow_le_rpow_of_nonpos hs hsv hq0
      have h3 : 0 ≤ (u + v) ^ q := Real.rpow_nonneg huv_pos.le q
      linarith
  · push Not at hq0
    refine ⟨?_, ?_⟩
    · have hmono_right {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hab : a ≤ b) :
          (x + b) ^ q - b ^ q ≤ (x + a) ^ q - a ^ q := by
        rcases hab.eq_or_lt with rfl | hlt
        · exact le_rfl
        · have hhd (t : ℝ) (ht : 0 < t) :=
            (((hasDerivAt_id t).const_add x).rpow_const (p := q)
              (Or.inl (by dsimp; linarith))).sub
              ((hasDerivAt_id t).rpow_const (p := q) (Or.inl ht.ne'))
          let g : ℝ → ℝ := (fun y ↦ (x + id y) ^ q) - (fun y ↦ (id y) ^ q)
          have hcont : ContinuousOn g (Icc a b) := fun t ht ↦
            (hhd t (ha.trans_le ht.1)).continuousAt.continuousWithinAt
          have hdiff : DifferentiableOn ℝ g (Ioo a b) := fun t ht ↦
            (hhd t (ha.trans ht.1)).differentiableAt.differentiableWithinAt
          obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt hcont hdiff
          have hξ_pos : 0 < ξ := ha.trans hξ.1
          rw [(hhd ξ hξ_pos).deriv] at hslope
          dsimp only [id] at hslope
          have hd_np : 1 * q * (x + ξ) ^ (q - 1) - 1 * q * ξ ^ (q - 1) ≤ 0 := by
            have hle : (x + ξ) ^ (q - 1) ≤ ξ ^ (q - 1) :=
              Real.rpow_le_rpow_of_nonpos hξ_pos (by linarith) (by linarith)
            nlinarith
          have hprod := mul_nonpos_of_nonpos_of_nonneg hd_np (sub_pos.mpr hlt).le
          rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hprod
          dsimp [g] at hprod
          linarith
      have step1 := hmono_right hu_pos hs hsv
      have step2 := hmono_right hs hs hsu
      rw [add_comm s u] at step2
      have hval : s ^ q + s ^ q - (s + s) ^ q = (2 - 2 ^ q) * s ^ q := by
        rw [show s + s = 2 * s by ring, Real.mul_rpow zero_le_two hs.le]; ring
      linarith
    · have h1 : u ^ q ≤ M ^ q := Real.rpow_le_rpow hu_pos.le huM hq0.le
      have h2 : v ^ q ≤ M ^ q := Real.rpow_le_rpow hv_pos.le hvM hq0.le
      have h3 : 0 ≤ (u + v) ^ q := Real.rpow_nonneg huv_pos.le q
      linarith

/-- Nonnegativity $u^q + v^q - (u + v)^q \ge 0$ for $q \le 1$ and $u, v > 0$. -/
lemma rpow_subadd_nonneg {q u v : ℝ} (hq : q ≤ 1) (hu : 0 < u) (hv : 0 < v) :
    0 ≤ u ^ q + v ^ q - (u + v) ^ q := by
  rcases eq_or_lt_of_le hq with rfl | hq_lt
  · simp
  · have hs : 0 < min u v := lt_min hu hv
    have hM : 0 < max u v := hu.trans_le (le_max_left u v)
    have h := (rpow_subadd_gap_bounds hq_lt hs (min_le_left u v) (min_le_right u v)
      (le_max_left u v) (le_max_right u v)).1
    split_ifs at h with hq0
    · exact le_trans (Real.rpow_nonneg hM.le q) h
    · have h2 : (2 : ℝ) ^ q < 2 := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hq_lt
      exact le_trans (mul_nonneg (by linarith) (Real.rpow_nonneg hs.le q)) h

/-- Criterion for `u =Θ[atTop] v` from eventual positive constant sandwiches. -/
lemma isTheta_of_eventually_bounds {u : ℕ → ℝ} {p c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (_hc₂ : 0 < c₂) (N₀ : ℕ) (hN₀ : 1 ≤ N₀)
    (hlo : ∀ (N : ℕ), N₀ ≤ N → c₁ * (N : ℝ) ^ p ≤ u N)
    (hhi : ∀ (N : ℕ), N₀ ≤ N → u N ≤ c₂ * (N : ℝ) ^ p) :
    u =Θ[atTop] (fun N : ℕ ↦ (N : ℝ) ^ p) := by
  refine ⟨isBigO_iff.mpr ⟨c₂, ?_⟩, isBigO_iff.mpr ⟨1 / c₁, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop N₀] with N hN
    have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr (hN₀.trans hN)
    have hpos : 0 ≤ u N := le_trans (by positivity) (hlo N hN)
    rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (Real.rpow_nonneg hNR.le p)]
    exact hhi N hN
  · filter_upwards [eventually_ge_atTop N₀] with N hN
    have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr (hN₀.trans hN)
    have hpos : 0 ≤ u N := le_trans (by positivity) (hlo N hN)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hNR.le p), Real.norm_of_nonneg hpos]
    exact (le_div_iff₀' hc₁).mpr (hlo N hN) |> fun h ↦ by simpa [one_div, inv_mul_eq_div] using h

/-- Two-sided step-size sandwich under `(C, P)` quasi-uniformity. -/
lemma stepSize_sandwich_of_isQuasiUniformWith {T C : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {P : (M : ℕ) → Fin (M + 1) → ℝ} (hgrid : ∀ M ≥ 1, IsIntervalPartition T M (P M))
    (hqu : IsQuasiUniformWith C P) (n : Fin N) :
    T / (C * (N : ℝ)) ≤ stepSize (P N) n ∧ stepSize (P N) n ≤ C * T / (N : ℝ) := by
  rcases stepSize_bounds_of_isQuasiUniformWith hgrid hqu hN n with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_⟩
  · calc T / (C * (N : ℝ)) = T * (N : ℝ)⁻¹ / C := by ring
      _ ≤ stepSize (P N) n := h1.trans h2
  · calc stepSize (P N) n ≤ T * C * (N : ℝ)⁻¹ := h3.trans h4
      _ = C * T / (N : ℝ) := by ring

/-- Step-power bounds under `(C, P)` quasi-uniformity: for every exponent $q \in \mathbb{R}$,
each step $\Delta x_n^q$ is sandwiched between positive multiples of $(N : \mathbb{R})^{-q}$. -/
lemma stepSize_rpow_bounds_of_isQuasiUniformWith {T C : ℝ} (hT : 0 < T) {N : ℕ}
    (hN : 1 ≤ N) {P : (M : ℕ) → Fin (M + 1) → ℝ}
    (hgrid : ∀ M ≥ 1, IsIntervalPartition T M (P M))
    (hqu : IsQuasiUniformWith C P) (q : ℝ) (n : Fin N) :
    (if q ≤ 0 then (C * T) ^ q else (T / C) ^ q) * (N : ℝ) ^ (-q) ≤ (stepSize (P N) n) ^ q ∧
      (stepSize (P N) n) ^ q ≤
        (if q ≤ 0 then (T / C) ^ q else (C * T) ^ q) * (N : ℝ) ^ (-q) := by
  have hP := hgrid N hN
  have hC1 : 1 ≤ C := hqu.1
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  have hNR_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rcases stepSize_sandwich_of_isQuasiUniformWith hN hgrid hqu n with ⟨hlo, hhi⟩
  have hlo_pos : 0 < T / (C * (N : ℝ)) := by positivity
  have hs_pos : 0 < stepSize (P N) n := stepSize_pos hP n
  have hpow_lo : (T / (C * (N : ℝ))) ^ q = (T / C) ^ q * (N : ℝ) ^ (-q) := by
    rw [show T / (C * (N : ℝ)) = (T / C) * (N : ℝ)⁻¹ by field_simp,
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hNR_pos.le,
      Real.rpow_neg hNR_pos.le]
  have hpow_hi : (C * T / (N : ℝ)) ^ q = (C * T) ^ q * (N : ℝ) ^ (-q) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow hNR_pos.le, Real.rpow_neg hNR_pos.le]
  split_ifs with hq0
  · refine ⟨?_, ?_⟩
    · rw [← hpow_hi]; exact Real.rpow_le_rpow_of_nonpos hs_pos hhi hq0
    · rw [← hpow_lo]; exact Real.rpow_le_rpow_of_nonpos hlo_pos hlo hq0
  · push Not at hq0
    refine ⟨?_, ?_⟩
    · rw [← hpow_lo]; exact Real.rpow_le_rpow hlo_pos.le hlo hq0.le
    · rw [← hpow_hi]; exact Real.rpow_le_rpow hs_pos.le hhi hq0.le

end ExpectedRates

end Papers.arxiv_2307_07466
