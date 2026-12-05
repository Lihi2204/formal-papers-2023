module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatas Surgailis, "Scaling transition for
   singular linear random fields on $\mathbb{Z}^2$: spectral approach", arXiv:2301.02015,
   https://arxiv.org/abs/2301.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.02015/README.md.
-/

public import Papers.arxiv_2301_02015.Defs
public import Papers.arxiv_2301_02015.Realization

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2301_02015.Covariance
import Papers.arxiv_2301_02015.DirichletKernel
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Shared Counterexample Infrastructure for Discrepancy Notes

Provides characteristic-function refutation lemmas, Dirichlet sum lower bounds, and
spectral-covariance box lower bounds used across all four discrepancy counterexamples in
`Papers/arxiv_2301_02015/Errata12.lean` and `Papers/arxiv_2301_02015/Errata34.lean` for Donatas
Surgailis, *Scaling transition for singular linear random fields on $\mathbb{Z}^2$: spectral
approach* (`arXiv:2301.02015`).

## Main declarations
- `not_tendstoFDD_of_scaledCov_tendsto_atTop`: divergence of scaled variance on
  `canonicalGaussMeasure` refutes `TendstoFDD` to any limit random field.
- `not_nontrivial_of_scaledCov_tendsto_zero`: vanishing scaled variance forces every FDD limit to be
  degenerate (`¬ IsNontrivialRF`).
- `not_tendstoFDD_of_gaussian_var_ne`: refutation of `TendstoFDD` when two centered Gaussian
  marginals disagree in variance.
- `normSq_dirichletSum_ge_of_mul_le_one`, `integral_normSq_dirichletSum_Icc_ge`,
  `setIntegral_inv_Icc`, `scaledCov_self_eq`, `le_scaledCov_self_of_subset`, `le_integral_prod_Icc`:
  quantitative Dirichlet and product-box lower bounds for `scaledCov`.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: supporting analytical estimates for
  refuting `\eqref{kappa1}`, `\eqref{V0neg}`, `\eqref{VgammaD}`, Theorem 3 (`\label{thmGaussLRND}`),
  and Theorem 4 (`\label{farimaLM}`).
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

local instance instIsProbabilityMeasureCanonicalGaussErrBase :
    IsProbabilityMeasure canonicalGaussMeasure :=
  isProbabilityMeasure_canonicalGaussMeasure

section CharFunAndVarianceHelpers

private noncomputable def symBox2DErr (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ), -(N : ℤ)) ((N : ℤ), (N : ℤ))

private lemma eLpNorm_finsetSum_le_err {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ι : Type*} (s : Finset ι) (g : ι → Ω → ℝ) :
    eLpNorm (fun ω ↦ ∑ i ∈ s, g i ω) 2 P ≤ ∑ i ∈ s, eLpNorm (g i) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, g i ω) = g a + fun ω ↦ ∑ i ∈ s, g i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl ih)

private lemma eLpNorm_two_toReal_eq_err {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {h : Ω → ℝ} (hh : MemLp h 2 P) :
    (eLpNorm h 2 P).toReal = (∫ ω, ‖h ω‖ ^ 2 ∂P) ^ (2 : ℝ)⁻¹ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hh.aestronglyMeasurable,
    ← ENNReal.toReal_rpow]
  have hlin : ∫⁻ ω, ‖h ω‖ₑ ^ (2 : ℝ≥0∞).toReal ∂P = ENNReal.ofReal (∫ ω, ‖h ω‖ ^ 2 ∂P) := by
    simp only [Real.norm_eq_abs, sq_abs]
    rw [ofReal_integral_eq_lintegral_ofReal hh.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofNat, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hlin, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    one_div, ENNReal.toReal_ofNat]

private lemma norm_charFun_sub_le_eLpNorm_err {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {g₁ g₂ : Ω → ℝ}
    (hg₁ : MemLp g₁ 2 P) (hg₂ : MemLp g₂ 2 P) (t : ℝ) :
    ‖charFun (P.map g₁) t - charFun (P.map g₂) t‖ ≤ |t| * (eLpNorm (g₁ - g₂) 2 P).toReal := by
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hg₁.aemeasurable (by fun_prop), integral_map hg₂.aemeasurable (by fun_prop)]
  have hint_exp : ∀ {h : Ω → ℝ}, MemLp h 2 P →
      Integrable (fun ω ↦ Complex.exp ((t : ℂ) * (h ω : ℂ) * Complex.I)) P := fun hh ↦
    Integrable.of_bound
      ((Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul
          continuous_const)).comp_aestronglyMeasurable hh.aestronglyMeasurable)
      1 (.of_forall fun ω ↦ by rw [Complex.norm_exp]; simp)
  rw [← integral_sub (hint_exp hg₁) (hint_exp hg₂)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ ω, ‖Complex.exp ((t : ℂ) * (g₁ ω : ℂ) * Complex.I) -
      Complex.exp ((t : ℂ) * (g₂ ω : ℂ) * Complex.I)‖ ≤ |t| * ‖g₁ ω - g₂ ω‖ := fun ω ↦ by
    have hfac : Complex.exp ((t : ℂ) * (g₁ ω : ℂ) * Complex.I) -
        Complex.exp ((t : ℂ) * (g₂ ω : ℂ) * Complex.I) =
        Complex.exp ((t : ℂ) * (g₂ ω : ℂ) * Complex.I) *
          (Complex.exp (Complex.I * ((t * (g₁ ω - g₂ ω) : ℝ) : ℂ)) - 1) := by
      rw [mul_sub_one, ← Complex.exp_add]; congr 2; push_cast; ring
    have hnorm1 : ‖Complex.exp ((t : ℂ) * (g₂ ω : ℂ) * Complex.I)‖ = 1 := by
      rw [show (t : ℂ) * (g₂ ω : ℂ) * Complex.I = ((t * g₂ ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hfac, norm_mul, hnorm1, one_mul]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq (by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul])
  refine (integral_mono ((hint_exp hg₁).sub (hint_exp hg₂)).norm
    (((hg₁.sub hg₂).integrable one_le_two).norm.const_mul |t|) hpt).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
  have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
  have hmul := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) Real.HolderConjugate.two_two
    (h2 ▸ (hg₁.sub hg₂)) (h2 ▸ (memLp_const (1 : ℝ) : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P))
  simp only [Real.rpow_two, one_div, norm_one, one_pow, integral_const, smul_eq_mul, mul_one,
    probReal_univ, Real.one_rpow] at hmul
  rw [eLpNorm_two_toReal_eq_err (hg₁.sub hg₂)]
  exact le_trans (le_of_eq (integral_congr_ae (.of_forall fun _ ↦ rfl))) hmul

private lemma tendsto_integral_sq_of_tendsto_eLpNorm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g : Ω → ℝ} {gSeq : ℕ → Ω → ℝ}
    (hg : MemLp g 2 P) (hgSeq : ∀ n, MemLp (gSeq n) 2 P)
    (ht : Tendsto (fun n ↦ eLpNorm (g - gSeq n) 2 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, gSeq n ω ^ 2 ∂P) atTop (𝓝 (∫ ω, g ω ^ 2 ∂P)) := by
  have ht_real : Tendsto (fun n ↦ (eLpNorm (gSeq n - g) 2 P).toReal) atTop (𝓝 0) := by
    have hcomm : ∀ n, eLpNorm (gSeq n - g) 2 P = eLpNorm (g - gSeq n) 2 P :=
      fun n ↦ eLpNorm_sub_comm (gSeq n) g 2 P
    simp_rw [hcomm]
    simpa [Function.comp_def] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht
  have htri : ∀ (u v : Ω → ℝ), MemLp u 2 P → MemLp v 2 P →
      (eLpNorm u 2 P).toReal - (eLpNorm v 2 P).toReal ≤ (eLpNorm (u - v) 2 P).toReal :=
    fun u v hu hv ↦ by
      have h1 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨(hu.sub hv).eLpNorm_ne_top, hv.eLpNorm_ne_top⟩)
        (show eLpNorm u 2 P ≤ eLpNorm (u - v) 2 P + eLpNorm v 2 P by
          simpa using eLpNorm_add_le (f := u - v) (g := v) one_le_two)
      rw [ENNReal.toReal_add (hu.sub hv).eLpNorm_ne_top hv.eLpNorm_ne_top] at h1
      linarith
  have hdiff0 : Tendsto (fun n ↦ (eLpNorm (gSeq n) 2 P).toReal - (eLpNorm g 2 P).toReal)
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ht_real (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    refine ⟨htri (gSeq n) g (hgSeq n) hg, ?_⟩
    simpa [eLpNorm_sub_comm] using htri g (gSeq n) hg (hgSeq n)
  have hnorm_lim := (hdiff0.add_const (eLpNorm g 2 P).toReal).pow 2
  have hev_sq : ∀ {h : Ω → ℝ}, MemLp h 2 P → (eLpNorm h 2 P).toReal ^ 2 = ∫ ω, h ω ^ 2 ∂P :=
    fun {h} hh ↦ by
      rw [eLpNorm_two_toReal_eq_err hh, ← Real.rpow_natCast,
        ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
      simp only [Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
      exact integral_congr_ae (.of_forall fun ω ↦ by simp [Real.norm_eq_abs])
  simpa only [zero_add, sub_add_cancel, hev_sq (hgSeq _), hev_sq hg] using hnorm_lim

private lemma canonical_partialSum_charFun_norm (f : ℝ × ℝ → ℝ) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u)
    {d : ℝ → ℝ} {lam gamma : ℝ} (hlam : 0 < lam) (hgamma : 0 < gamma) (hd : d lam ≠ 0)
    (x : PosQuad) (t : ℝ) :
    let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
    ‖charFun (canonicalGaussMeasure.map
        (fun ω ↦ (d lam)⁻¹ * partialSum X.X lam gamma x ω)) t‖ =
      Real.exp (-scaledCov X.f (fun l _ ↦ d l) lam gamma x x * t ^ 2 / 2) := by
  intro X
  let K := rectIndexSet (lam * x.1.1) (lam ^ gamma * x.1.2)
  let Y : ((ℤ × ℤ) → ℝ) → ℝ := fun ω ↦ (d lam)⁻¹ * partialSum X.X lam gamma x ω
  let B : ℕ → ((ℤ × ℤ) → ℝ) → ℝ := fun N ω ↦
    (d lam)⁻¹ * ∑ r ∈ K, ∑ s ∈ symBox2DErr N, X.a (r - s) * X.eps s ω
  have hY_mem : MemLp Y 2 canonicalGaussMeasure :=
    (memLp_finsetSum _ fun r _ ↦ X.memLp_X r).const_mul _
  have hB_mem : ∀ N, MemLp (B N) 2 canonicalGaussMeasure := fun N ↦
    (memLp_finsetSum _ fun r _ ↦
      memLp_finsetSum _ fun s _ ↦ (X.memLp_eps s).const_mul _).const_mul _
  have hL2 : Tendsto (fun N ↦ eLpNorm (Y - B N) 2 canonicalGaussMeasure) atTop (𝓝 0) := by
    have hsum : Tendsto (fun N ↦ ‖(d lam)⁻¹‖ₑ * ∑ r ∈ K, eLpNorm (fun ω ↦ X.X r ω -
        ∑ s ∈ symBox2DErr N, X.a (r - s) * X.eps s ω) 2 canonicalGaussMeasure) atTop (𝓝 0) := by
      have hK0 : Tendsto (fun N ↦ ∑ r ∈ K, eLpNorm (fun ω ↦ X.X r ω -
          ∑ s ∈ symBox2DErr N, X.a (r - s) * X.eps s ω) 2 canonicalGaussMeasure) atTop (𝓝 0) := by
        simpa only [Finset.sum_const_zero, symBox2DErr] using
          tendsto_finsetSum K fun r _ ↦ X.hasL2Expansion r
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hK0
        (Or.inr (by rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_ne_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ by positivity) fun N ↦ ?_
    have hdiff_eq : Y - B N = (d lam)⁻¹ • fun ω ↦ ∑ r ∈ K,
        (X.X r ω - ∑ s ∈ symBox2DErr N, X.a (r - s) * X.eps s ω) := by
      ext ω
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Y, B, partialSum_def, K,
        Finset.sum_sub_distrib, mul_sub]
    rw [hdiff_eq, eLpNorm_const_smul]
    exact mul_le_mul_of_nonneg_left (eLpNorm_finsetSum_le_err _ _) (by positivity)
  have hcf_lim : Tendsto (fun N ↦ charFun (canonicalGaussMeasure.map (B N)) t) atTop
      (𝓝 (charFun (canonicalGaussMeasure.map Y) t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hL2_real : Tendsto (fun N ↦ |t| * (eLpNorm (B N - Y) 2 canonicalGaussMeasure).toReal)
        atTop (𝓝 0) := by
      have hcomm : ∀ N, eLpNorm (B N - Y) 2 canonicalGaussMeasure =
          eLpNorm (Y - B N) 2 canonicalGaussMeasure :=
        fun N ↦ eLpNorm_sub_comm (B N) Y 2 canonicalGaussMeasure
      simp_rw [hcomm]
      simpa [Function.comp_def] using ((ENNReal.continuousAt_toReal
        ENNReal.zero_ne_top).tendsto.comp hL2).const_mul |t|
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL2_real
      (fun _ ↦ norm_nonneg _) fun N ↦ norm_charFun_sub_le_eLpNorm_err (hB_mem N) hY_mem t
  have hvar_lim : Tendsto (fun N ↦ ∫ ω, B N ω ^ 2 ∂canonicalGaussMeasure) atTop
      (𝓝 (scaledCov X.f (fun l _ ↦ d l) lam gamma x x)) := by
    have heq_cov : ∫ ω, Y ω ^ 2 ∂canonicalGaussMeasure =
        scaledCov X.f (fun l _ ↦ d l) lam gamma x x := by
      have hmul : (fun ω ↦ Y ω ^ 2) = fun ω ↦ (d lam) ^ (-2 : ℤ) *
          (partialSum X.X lam gamma x ω * partialSum X.X lam gamma x ω) := by
        ext ω; simp only [Y, zpow_neg, zpow_two, mul_inv]; ring
      rw [hmul, integral_const_mul]
      exact scaledCov_eq_expectation X (fun l _ ↦ d l) hlam hgamma hd x x
    rw [← heq_cov]
    exact tendsto_integral_sq_of_tendsto_eLpNorm hY_mem hB_mem hL2
  have hcf_B : ∀ N, charFun (canonicalGaussMeasure.map (B N)) t =
      Complex.exp (-(((∫ ω, B N ω ^ 2 ∂canonicalGaussMeasure : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) := by
    intro N
    let c : ℤ × ℤ → ℝ := fun s ↦ (d lam)⁻¹ * ∑ r ∈ K, X.a (r - s)
    have hB_eq : B N = fun ω ↦ ∑ s : ↥(symBox2DErr N), c s.1 * X.eps s.1 ω := by
      ext ω
      dsimp only [B, c]
      rw [Finset.sum_coe_sort (symBox2DErr N)
        (fun s ↦ ((d lam)⁻¹ * ∑ r ∈ K, X.a (r - s)) * X.eps s ω), Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hGauss_term : ∀ s : ↥(symBox2DErr N),
        HasGaussianLaw (fun ω ↦ c s.1 * X.eps s.1 ω) canonicalGaussMeasure := fun s ↦ by
      have hBase : HasGaussianLaw (X.eps s.1) canonicalGaussMeasure :=
        ⟨(X.memLp_eps s.1).aemeasurable, by
          rw [map_canonicalLinearRandomField2D_eps f hf_nn hf_int hf_even s.1]
          infer_instance⟩
      change HasGaussianLaw (c s.1 • X.eps s.1) canonicalGaussMeasure
      exact hBase.smul (c s.1)
    have hIndep_term : iIndepFun (fun (s : ↥(symBox2DErr N)) ω ↦ c s.1 * X.eps s.1 ω)
        canonicalGaussMeasure :=
      (X.indep_eps.precomp Subtype.coe_injective).comp (fun s r ↦ c s.1 * r)
        fun s ↦ measurable_const.mul measurable_id
    have hGauss_B : HasGaussianLaw (B N) canonicalGaussMeasure := by
      rw [hB_eq]; exact hIndep_term.hasGaussianLaw_fun_sum hGauss_term
    have hmean_B : ∫ ω, B N ω ∂canonicalGaussMeasure = 0 := by
      dsimp only [B]
      rw [integral_const_mul, integral_finsetSum _ fun r _ ↦
        (memLp_finsetSum _ fun s _ ↦ (X.memLp_eps s).const_mul _).integrable one_le_two]
      simp_rw [integral_finsetSum _ fun s _ ↦ ((X.memLp_eps s).integrable one_le_two).const_mul _,
        integral_const_mul, X.integral_eps, mul_zero, Finset.sum_const_zero, mul_zero]
    have hvar_B : Var[B N; canonicalGaussMeasure] = ∫ ω, B N ω ^ 2 ∂canonicalGaussMeasure := by
      rw [← covariance_self (hB_mem N).aemeasurable,
        covariance_eq_sub (hB_mem N) (hB_mem N), hmean_B, mul_zero, sub_zero]
      exact integral_congr_ae (.of_forall fun ω ↦ (sq (B N ω)).symm)
    rw [hGauss_B.map_eq_gaussianReal, hmean_B, hvar_B, charFun_gaussianReal,
      Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _)]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  have hnorm_lim1 : Tendsto (fun N ↦ ‖charFun (canonicalGaussMeasure.map (B N)) t‖) atTop
      (𝓝 ‖charFun (canonicalGaussMeasure.map Y) t‖) :=
    (continuous_norm.tendsto _).comp hcf_lim
  have hnorm_lim2 : Tendsto (fun N ↦ ‖charFun (canonicalGaussMeasure.map (B N)) t‖) atTop
      (𝓝 (Real.exp (-scaledCov X.f (fun l _ ↦ d l) lam gamma x x * t ^ 2 / 2))) := by
    have hnorm_eq : (fun N ↦ ‖charFun (canonicalGaussMeasure.map (B N)) t‖) =
        fun N ↦ Real.exp (-(∫ ω, B N ω ^ 2 ∂canonicalGaussMeasure) * t ^ 2 / 2) := by
      ext N
      rw [hcf_B N,
        show -(((∫ ω, B N ω ^ 2 ∂canonicalGaussMeasure : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) =
          ((-(∫ ω, B N ω ^ 2 ∂canonicalGaussMeasure) * t ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal]
    rw [hnorm_eq]
    exact (Real.continuous_exp.tendsto _).comp
      (((hvar_lim.neg).mul_const (t ^ 2)).div_const 2)
  exact tendsto_nhds_unique hnorm_lim1 hnorm_lim2

/-- Divergence of scaled variance on `canonicalGaussMeasure` refutes `TendstoFDD` to any limit
random field. -/
theorem not_tendstoFDD_of_scaledCov_tendsto_atTop (f : ℝ × ℝ → ℝ) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u)
    {d : ℝ → ℝ} {gamma : ℝ} (hgamma : 0 < gamma) (hd : ∀ᶠ lam in atTop, d lam ≠ 0)
    (x₀ : PosQuad)
    (hdiv : Tendsto (fun lam ↦ scaledCov f (fun l _ ↦ d l) lam gamma x₀ x₀) atTop atTop) :
    let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
    ∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (V : PosQuad → Ω' → ℝ),
      ¬ TendstoFDD (fun lam x ω ↦ (d lam)⁻¹ * partialSum X.X lam gamma x ω)
        canonicalGaussMeasure V P' := by
  intro X Ω' mΩ' P' hP' V hT
  have htd := (hT {x₀}).continuous_comp (continuous_apply ⟨x₀, Finset.mem_singleton_self x₀⟩)
  have hY_meas : ∀ lam, AEMeasurable (fun ω ↦ (d lam)⁻¹ * partialSum X.X lam gamma x₀ ω)
      canonicalGaussMeasure := fun lam ↦
    (memLp_finsetSum _ fun r _ ↦ X.memLp_X r).aemeasurable.const_mul _
  have hV_meas : AEMeasurable (V x₀) P' := htd.aemeasurable_limit
  have htd' : TendstoInDistribution (fun lam ω ↦ (d lam)⁻¹ * partialSum X.X lam gamma x₀ ω)
      atTop (V x₀) (fun _ ↦ canonicalGaussMeasure) P' :=
    htd.congr' hY_meas (.of_forall fun lam ↦ .of_forall fun ω ↦ by simp [Finset.restrict_def])
      (.of_forall fun ω' ↦ by simp [Finset.restrict_def])
  let lamSeq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hlamSeq : Tendsto lamSeq atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have htd_nat : TendstoInDistribution
      (fun n ω ↦ (d (lamSeq n))⁻¹ * partialSum X.X (lamSeq n) gamma x₀ ω)
      atTop (V x₀) (fun _ ↦ canonicalGaussMeasure) P' :=
    htd'.comp_tendsto hlamSeq
  have hchar := (tendstoInDistribution_iff_tendsto_charFun
    (fun n ↦ hY_meas (lamSeq n)) hV_meas).mp htd_nat
  have hcf_zero : ∀ t : ℝ, t ≠ 0 → charFun (P'.map (V x₀)) t = 0 := fun t ht ↦ by
    have hnorm1 : Tendsto (fun n : ℕ ↦ ‖charFun (canonicalGaussMeasure.map
        (fun ω ↦ (d (lamSeq n))⁻¹ * partialSum X.X (lamSeq n) gamma x₀ ω)) t‖) atTop
        (𝓝 ‖charFun (P'.map (V x₀)) t‖) :=
      (continuous_norm.tendsto _).comp (hchar t)
    have hnorm2 : Tendsto (fun n : ℕ ↦ ‖charFun (canonicalGaussMeasure.map
        (fun ω ↦ (d (lamSeq n))⁻¹ * partialSum X.X (lamSeq n) gamma x₀ ω)) t‖) atTop (𝓝 0) := by
      have hexp_lim : Tendsto (fun n : ℕ ↦
          Real.exp (-scaledCov X.f (fun l _ ↦ d l) (lamSeq n) gamma x₀ x₀ * t ^ 2 / 2))
          atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have hdiv' : Tendsto (fun n ↦
            scaledCov X.f (fun l _ ↦ d l) (lamSeq n) gamma x₀ x₀) atTop atTop := by
          simpa only [X, canonicalLinearRandomField2D_f, Function.comp_def] using
            hdiv.comp hlamSeq
        have hmul : Tendsto (fun n : ℕ ↦
            scaledCov X.f (fun l _ ↦ d l) (lamSeq n) gamma x₀ x₀ * (t ^ 2 / 2)) atTop atTop :=
          hdiv'.atTop_mul_const (by positivity)
        have hneg := tendsto_neg_atTop_atBot.comp hmul
        refine hneg.congr fun n ↦ ?_
        dsimp only [Function.comp_apply]
        ring
      refine hexp_lim.congr' ?_
      filter_upwards [hlamSeq.eventually (eventually_gt_atTop (0 : ℝ)),
        hlamSeq.eventually hd] with n hn_pos hdn
      exact (canonical_partialSum_charFun_norm f hf_nn hf_int hf_even hn_pos hgamma hdn x₀ t).symm
    exact norm_eq_zero.mp (tendsto_nhds_unique hnorm1 hnorm2)
  have hcont0 : Tendsto (fun n : ℕ ↦ charFun (P'.map (V x₀)) ((n : ℝ) + 1)⁻¹) atTop
      (𝓝 (charFun (P'.map (V x₀)) 0)) :=
    (continuous_charFun.tendsto 0).comp
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hzero0 : Tendsto (fun n : ℕ ↦ charFun (P'.map (V x₀)) ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦ (hcf_zero _ (inv_ne_zero (by positivity))).symm
  have h10 : charFun (P'.map (V x₀)) 0 = 0 := tendsto_nhds_unique hcont0 hzero0
  have : IsProbabilityMeasure (P'.map (V x₀)) :=
    (Measure.isProbabilityMeasure_map_iff hV_meas).mpr inferInstance
  rw [charFun_zero, probReal_univ] at h10
  norm_num at h10

/-- Vanishing scaled variance on `canonicalGaussMeasure` forces every FDD limit to be degenerate
(`¬ IsNontrivialRF`). -/
theorem not_nontrivial_of_scaledCov_tendsto_zero (f : ℝ × ℝ → ℝ) (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (hf_even : ∀ u ∈ piBox, f (-u.1, -u.2) = f u)
    {d : ℝ → ℝ} {gamma : ℝ} (hgamma : 0 < gamma) (hd : ∀ᶠ lam in atTop, d lam ≠ 0)
    (hzero : ∀ x : PosQuad, Tendsto (fun lam ↦ scaledCov f (fun l _ ↦ d l) lam gamma x x)
      atTop (𝓝 0)) :
    let X := canonicalLinearRandomField2D f hf_nn hf_int hf_even
    ∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (V : PosQuad → Ω' → ℝ),
      TendstoFDD (fun lam x ω ↦ (d lam)⁻¹ * partialSum X.X lam gamma x ω)
        canonicalGaussMeasure V P' → ¬ IsNontrivialRF V P' := by
  intro X Ω' mΩ' P' hP' V hT ⟨x, hx⟩
  have htd := (hT {x}).continuous_comp (continuous_apply ⟨x, Finset.mem_singleton_self x⟩)
  let g : ℝ → ((ℤ × ℤ) → ℝ) → ℝ := fun lam ω ↦ (d lam)⁻¹ * partialSum X.X lam gamma x ω
  have hY_meas : ∀ lam, AEMeasurable (g lam) canonicalGaussMeasure := fun lam ↦
    (memLp_finsetSum _ fun r _ ↦ X.memLp_X r).aemeasurable.const_mul _
  have hV_meas : AEMeasurable (V x) P' := htd.aemeasurable_limit
  have htd' : TendstoInDistribution g atTop (V x) (fun _ ↦ canonicalGaussMeasure) P' :=
    htd.congr' hY_meas (.of_forall fun lam ↦ .of_forall fun ω ↦ by simp [Finset.restrict_def, g])
      (.of_forall fun ω' ↦ by simp [Finset.restrict_def])
  let lamSeq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hlamSeq : Tendsto lamSeq atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have htd_nat : TendstoInDistribution (fun n ↦ g (lamSeq n)) atTop (V x)
      (fun _ ↦ canonicalGaussMeasure) P' :=
    htd'.comp_tendsto hlamSeq
  have hchar := (tendstoInDistribution_iff_tendsto_charFun
    (fun n ↦ hY_meas (lamSeq n)) hV_meas).mp htd_nat
  have hdirac_cf : ∀ t : ℝ, charFun (Measure.dirac (0 : ℝ)) t = 1 := fun t ↦ by
    rw [charFun_apply_real, integral_dirac _ 0]; simp
  have hg_to_one : ∀ t : ℝ, Tendsto (fun n : ℕ ↦ charFun (canonicalGaussMeasure.map
      (g (lamSeq n))) t) atTop (𝓝 1) := fun t ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt0 : Tendsto (fun n : ℕ ↦ |t| *
        (scaledCov X.f (fun l _ ↦ d l) (lamSeq n) gamma x x) ^ (2 : ℝ)⁻¹) atTop (𝓝 0) := by
      have hr : Tendsto (fun n : ℕ ↦
          (scaledCov X.f (fun l _ ↦ d l) (lamSeq n) gamma x x) ^ (2 : ℝ)⁻¹) atTop (𝓝 0) := by
        have h0' : Tendsto (fun n ↦
            scaledCov X.f (fun l _ ↦ d l) (lamSeq n) gamma x x) atTop (𝓝 0) := by
          simpa only [X, canonicalLinearRandomField2D_f, Function.comp_def] using
            (hzero x).comp hlamSeq
        simpa [Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0), Function.comp_def] using
          ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)).tendsto 0).comp h0'
      simpa only [mul_zero] using hr.const_mul |t|
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt0
      (.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hlamSeq.eventually (eventually_gt_atTop (0 : ℝ)),
      hlamSeq.eventually hd] with n hn_pos hdn
    have hg_mem : MemLp (g (lamSeq n)) 2 canonicalGaussMeasure :=
      (memLp_finsetSum _ fun r _ ↦ X.memLp_X r).const_mul _
    have h0_mem : MemLp (fun _ : ((ℤ × ℤ) → ℝ) ↦ (0 : ℝ)) 2 canonicalGaussMeasure :=
      memLp_const (0 : ℝ)
    have hbd := norm_charFun_sub_le_eLpNorm_err hg_mem h0_mem t
    have hmap0 : canonicalGaussMeasure.map (fun _ : ((ℤ × ℤ) → ℝ) ↦ (0 : ℝ)) =
        Measure.dirac 0 := by
      rw [Measure.map_const, measure_univ, one_smul]
    rw [hmap0, hdirac_cf t, show g (lamSeq n) - (fun _ ↦ (0 : ℝ)) = g (lamSeq n) by ext; simp,
      eLpNorm_two_toReal_eq_err hg_mem] at hbd
    have hcov_sq : ∫ ω, ‖g (lamSeq n) ω‖ ^ 2 ∂canonicalGaussMeasure =
        scaledCov X.f (fun l _ ↦ d l) (lamSeq n) gamma x x := by
      have hmul : (fun ω ↦ ‖g (lamSeq n) ω‖ ^ 2) = fun ω ↦ (d (lamSeq n)) ^ (-2 : ℤ) *
          (partialSum X.X (lamSeq n) gamma x ω * partialSum X.X (lamSeq n) gamma x ω) := by
        ext ω; simp only [g, Real.norm_eq_abs, sq_abs, zpow_neg, zpow_two, mul_inv]; ring
      rw [hmul, integral_const_mul]
      exact scaledCov_eq_expectation X (fun l _ ↦ d l) hn_pos hgamma hdn x x
    rwa [hcov_sq] at hbd
  have hcf_eq : charFun (P'.map (V x)) = charFun (Measure.dirac (0 : ℝ)) := by
    ext t
    rw [hdirac_cf t]
    exact tendsto_nhds_unique (hchar t) (hg_to_one t)
  have : IsProbabilityMeasure (P'.map (V x)) :=
    (Measure.isProbabilityMeasure_map_iff hV_meas).mpr inferInstance
  exact hx (Measure.ext_of_charFun hcf_eq)

/-- Two distinct Gaussian marginal variances cannot both be FDD limits of the same sequence. -/
theorem not_tendstoFDD_of_gaussian_var_ne {Ω Ω₁ Ω₂ : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {Y : ℝ → PosQuad → Ω → ℝ} {d : ℝ → ℝ}
    {V₁ : PosQuad → Ω₁ → ℝ} {V₂ : PosQuad → Ω₂ → ℝ} (x₀ : PosQuad) {v₁ v₂ : ℝ}
    (hT₁ : TendstoFDD (fun lam x ω ↦ (d lam)⁻¹ * Y lam x ω) P V₁ P₁)
    (hLaw₁ : P₁.map (V₁ x₀) = gaussianReal 0 v₁.toNNReal)
    (hLaw₂ : P₂.map (V₂ x₀) = gaussianReal 0 v₂.toNNReal)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hne : v₁ ≠ v₂) :
    ¬ TendstoFDD (fun lam x ω ↦ (d lam)⁻¹ * Y lam x ω) P V₂ P₂ := by
  intro hT₂
  have h1 := ((hT₁ {x₀}).continuous_comp (continuous_apply ⟨x₀, Finset.mem_singleton_self x₀⟩))
  have h2 := ((hT₂ {x₀}).continuous_comp (continuous_apply ⟨x₀, Finset.mem_singleton_self x₀⟩))
  have htd1 : TendstoInDistribution (fun lam ω ↦ (d lam)⁻¹ * Y lam x₀ ω) atTop (V₁ x₀)
      (fun _ ↦ P) P₁ :=
    h1.congr' h1.forall_aemeasurable
      (.of_forall fun lam ↦ .of_forall fun ω ↦ by simp [Finset.restrict_def])
      (.of_forall fun ω' ↦ by simp [Finset.restrict_def])
  have htd2 : TendstoInDistribution (fun lam ω ↦ (d lam)⁻¹ * Y lam x₀ ω) atTop (V₂ x₀)
      (fun _ ↦ P) P₂ :=
    h2.congr' h2.forall_aemeasurable
      (.of_forall fun lam ↦ .of_forall fun ω ↦ by simp [Finset.restrict_def])
      (.of_forall fun ω' ↦ by simp [Finset.restrict_def])
  let lamSeq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hlamSeq : Tendsto lamSeq atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have htd1_nat := htd1.comp_tendsto hlamSeq
  have htd2_nat := htd2.comp_tendsto hlamSeq
  have hcf1 := (tendstoInDistribution_iff_tendsto_charFun
    (fun n ↦ htd1.forall_aemeasurable (lamSeq n)) htd1.aemeasurable_limit).mp htd1_nat 1
  have hcf2 := (tendstoInDistribution_iff_tendsto_charFun
    (fun n ↦ htd2.forall_aemeasurable (lamSeq n)) htd2.aemeasurable_limit).mp htd2_nat 1
  have hcf_eq : charFun (P₁.map (V₁ x₀)) 1 = charFun (P₂.map (V₂ x₀)) 1 :=
    tendsto_nhds_unique hcf1 hcf2
  rw [hLaw₁, hLaw₂, charFun_gaussianReal, charFun_gaussianReal,
    Real.coe_toNNReal _ hv₁, Real.coe_toNNReal _ hv₂] at hcf_eq
  simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, zero_mul, one_pow,
    mul_one, zero_sub] at hcf_eq
  have hnorm_eq := congrArg norm hcf_eq
  have hev : ∀ v : ℝ, ‖Complex.exp (-((v : ℂ) / 2))‖ = Real.exp (-v / 2) := fun v ↦ by
    rw [show -((v : ℂ) / 2) = ((-v / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
  rw [hev v₁, hev v₂] at hnorm_eq
  have hlog := congrArg Real.log hnorm_eq
  simp only [Real.log_exp] at hlog
  exact hne (by linarith)

end CharFunAndVarianceHelpers

section DirichletAndCovHelpers

/-- Lower bound $|D_n(u)|^2 \ge (n / 2)^2$ when $n \ge 1$, $u \ge 0$, and $n u \le 1$. -/
theorem normSq_dirichletSum_ge_of_mul_le_one {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu0 : 0 ≤ u)
    (hnu : (n : ℝ) * u ≤ 1) :
    ((n : ℝ) / 2) ^ 2 ≤ Complex.normSq (dirichletSum n u) := by
  have hcos : ∀ t ∈ Finset.Icc (1 : ℤ) n, (1 / 2 : ℝ) ≤ Real.cos ((t : ℝ) * u) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have ht0 : 0 ≤ (t : ℝ) := by exact_mod_cast le_trans zero_le_one ht.1
    have htn : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast ht.2
    have hle1 : (t : ℝ) * u ≤ 1 := (mul_le_mul_of_nonneg_right htn hu0).trans hnu
    have hpi3 : (1 : ℝ) ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg ht0 hu0)
      (by linarith [Real.pi_pos]) (hle1.trans hpi3)
  have hre_ge : (n : ℝ) / 2 ≤ (dirichletSum n u).re := by
    rw [dirichletSum_def, Complex.re_sum]
    have hsum : (∑ _t ∈ Finset.Icc (1 : ℤ) n, (1 / 2 : ℝ)) ≤
        ∑ t ∈ Finset.Icc (1 : ℤ) n, (Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))).re := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have harg : Complex.I * (t : ℂ) * (u : ℂ) = (((t : ℝ) * u : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
      exact hcos t ht
    simpa [Int.card_Icc, div_eq_mul_inv] using hsum
  have hn_nn : 0 ≤ (n : ℝ) / 2 := by positivity
  rw [Complex.normSq_apply]
  have hsq : ((n : ℝ) / 2) ^ 2 ≤ (dirichletSum n u).re * (dirichletSum n u).re := by
    rw [← sq]; exact pow_le_pow_left₀ hn_nn hre_ge 2
  exact hsq.trans (le_add_of_nonneg_right (mul_self_nonneg _))

/-- Lower bound $\frac{1}{8} \le \int_{7/4}^{9/4} |D_n(u_1)|^2 \, \mathrm{d}u_1$ for all
$n \ge 8$. -/
theorem integral_normSq_dirichletSum_Icc_ge {n : ℕ} (hn : 8 ≤ n) :
    (1 / 8 : ℝ) ≤ ∫ u₁ in Set.Icc (7 / 4 : ℝ) (9 / 4), Complex.normSq (dirichletSum n u₁) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn
  have hsub : Set.Icc (7 / 4 : ℝ) (9 / 4) ⊆ Set.Icc (-Real.pi) Real.pi := fun u hu ↦
    ⟨by linarith [hu.1, Real.pi_gt_three], by linarith [hu.2, Real.pi_gt_three]⟩
  have hlow_pt : ∀ u ∈ Set.Icc (7 / 4 : ℝ) (9 / 4),
      (2 - 2 * Real.cos ((n : ℝ) * u)) / 4 ≤ Complex.normSq (dirichletSum n u) := by
    intro u hu
    have hu_pi : u ∈ Set.Icc (-Real.pi) Real.pi := hsub hu
    have hu0 : u ≠ 0 := by linarith [hu.1]
    rw [dirichletSum_eq_div n hu_pi hu0, map_div₀]
    have hnum : Complex.exp (Complex.I * (u : ℂ)) -
        Complex.exp (Complex.I * ((n : ℂ) + 1) * (u : ℂ)) =
        Complex.exp (Complex.I * (u : ℂ)) * (1 - Complex.exp (Complex.I * ((n : ℝ) * u : ℝ))) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hnum_sq : Complex.normSq (Complex.exp (Complex.I * (u : ℂ)) -
        Complex.exp (Complex.I * ((n : ℂ) + 1) * (u : ℂ))) =
        2 - 2 * Real.cos ((n : ℝ) * u) := by
      rw [hnum, map_mul]
      have hexp1 : Complex.normSq (Complex.exp (Complex.I * (u : ℂ))) = 1 := by
        rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]; simp
      have hexp2 : Complex.normSq (1 - Complex.exp (Complex.I * (((n : ℝ) * u : ℝ) : ℂ))) =
          2 - 2 * Real.cos ((n : ℝ) * u) := by
        rw [mul_comm Complex.I _, Complex.exp_ofReal_mul_I, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
          Complex.mul_I_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.add_im,
          Complex.mul_I_im, zero_sub]
        nlinarith [Real.sin_sq_add_cos_sq ((n : ℝ) * u)]
      rw [hexp1, one_mul, hexp2]
    have hden_pos : 0 < Complex.normSq (1 - Complex.exp (Complex.I * (u : ℂ))) := by
      rw [Complex.normSq_eq_norm_sq]
      exact sq_pos_of_pos (lt_of_lt_of_le (mul_pos (by positivity) (abs_pos.mpr hu0))
        (norm_one_sub_exp_I_mul_ge hu_pi))
    have hden_le : Complex.normSq (1 - Complex.exp (Complex.I * (u : ℂ))) ≤ 4 := by
      rw [Complex.normSq_eq_norm_sq]
      have h1 : ‖1 - Complex.exp (Complex.I * (u : ℂ))‖ ≤ 2 := by
        calc ‖1 - Complex.exp (Complex.I * (u : ℂ))‖
            ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (Complex.I * (u : ℂ))‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_one, Complex.norm_exp]; simp; norm_num
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by norm_num)
    rw [hnum_sq]
    exact div_le_div_of_nonneg_left (by linarith [Real.cos_le_one ((n : ℝ) * u)]) hden_pos hden_le
  have hint_rhs : IntegrableOn (fun u : ℝ ↦ Complex.normSq (dirichletSum n u))
      (Set.Icc (7 / 4 : ℝ) (9 / 4)) volume := by
    have hD_cont : Continuous (dirichletSum n) := by
      rw [show dirichletSum n = fun u : ℝ ↦ ∑ t ∈ Finset.Icc (1 : ℤ) n,
          Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) from funext (dirichletSum_def n)]
      fun_prop
    exact (Complex.continuous_normSq.comp hD_cont).continuousOn.integrableOn_Icc
  have hint_lhs : IntegrableOn (fun u : ℝ ↦ (2 - 2 * Real.cos ((n : ℝ) * u)) / 4)
      (Set.Icc (7 / 4 : ℝ) (9 / 4)) volume :=
    (by fun_prop :
      Continuous fun u : ℝ ↦ (2 - 2 * Real.cos ((n : ℝ) * u)) / 4).continuousOn.integrableOn_Icc
  have hmono : ∫ u in Set.Icc (7 / 4 : ℝ) (9 / 4), (2 - 2 * Real.cos ((n : ℝ) * u)) / 4 ≤
      ∫ u in Set.Icc (7 / 4 : ℝ) (9 / 4), Complex.normSq (dirichletSum n u) :=
    setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc hlow_pt
  have hcalc : ∫ u in Set.Icc (7 / 4 : ℝ) (9 / 4), (2 - 2 * Real.cos ((n : ℝ) * u)) / 4 =
      (1 / 4 : ℝ) * (1 - 2 * ((Real.sin ((n : ℝ) * (9 / 4)) -
        Real.sin ((n : ℝ) * (7 / 4))) / (n : ℝ))) := by
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by norm_num : (7 / 4 : ℝ) ≤ 9 / 4)]
    have hsplit : (fun u : ℝ ↦ (2 - 2 * Real.cos ((n : ℝ) * u)) / 4) =
        fun u ↦ (1 / 4 : ℝ) * (2 - 2 * Real.cos ((n : ℝ) * u)) := by ext u; ring
    rw [hsplit, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous fun u : ℝ ↦ 2 * Real.cos ((n : ℝ) * u)).intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (f := Real.cos) hn_pos.ne', integral_cos,
      smul_eq_mul]
    ring
  have hsin_bd : Real.sin ((n : ℝ) * (9 / 4)) - Real.sin ((n : ℝ) * (7 / 4)) ≤ 2 := by
    linarith [Real.sin_le_one ((n : ℝ) * (9 / 4)), Real.neg_one_le_sin ((n : ℝ) * (7 / 4))]
  have hdiv_le : 2 * ((Real.sin ((n : ℝ) * (9 / 4)) -
      Real.sin ((n : ℝ) * (7 / 4))) / (n : ℝ)) ≤ 1 / 2 := by
    have hn8 : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [mul_div_assoc', div_le_iff₀ hn_pos]
    nlinarith
  linarith [hmono, hcalc]

/-- Set integral of $t^{-1}$ over $[a, b]$ with $0 < a \le b$. -/
theorem setIntegral_inv_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in Set.Icc a b, t⁻¹ = Real.log (b / a) := by
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab]
  exact integral_inv_of_pos ha (lt_of_lt_of_le ha hab)

/-- Diagonal evaluation of `scaledCov` in terms of `Complex.normSq (dirichletSum _ _)`. -/
theorem scaledCov_self_eq (f : ℝ × ℝ → ℝ) (d : ℝ → ℝ → ℝ) (lam gamma : ℝ) (x : PosQuad) :
    scaledCov f d lam gamma x x =
      (d lam gamma) ^ (-2 : ℤ) *
        ∫ u in piBox,
          Complex.normSq (dirichletSum ⌊lam * x.1.1⌋.toNat u.1) *
            Complex.normSq (dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2) * f u := by
  rw [scaledCov_def]
  congr 1
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ ?_
  have hre : dirichletSum ⌊lam * x.1.1⌋.toNat u.1 *
        starRingEnd ℂ (dirichletSum ⌊lam * x.1.1⌋.toNat u.1) *
        dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2 *
        starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2) * (f u : ℂ) =
      ((Complex.normSq (dirichletSum ⌊lam * x.1.1⌋.toNat u.1) *
        Complex.normSq (dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2) * f u : ℝ) : ℂ) := by
    rw [mul_assoc (dirichletSum _ u.1 * _), Complex.mul_conj, Complex.mul_conj]
    push_cast; ring
  rw [hre, Complex.ofReal_re]

/-- Integrability of the diagonal `scaledCov` integrand on `piBox`. -/
theorem integrableOn_scaledCov_self_integrand {f : ℝ × ℝ → ℝ} (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (lam gamma : ℝ) (x : PosQuad) :
    IntegrableOn
      (fun u : ℝ × ℝ ↦ Complex.normSq (dirichletSum ⌊lam * x.1.1⌋.toNat u.1) *
        Complex.normSq (dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2) * f u)
      piBox volume := by
  let n₁ := ⌊lam * x.1.1⌋.toNat
  let n₂ := ⌊lam ^ gamma * x.1.2⌋.toNat
  have hD_cont : ∀ n : ℕ, Continuous (dirichletSum n) := fun n ↦ by
    rw [show dirichletSum n = fun u : ℝ ↦ ∑ t ∈ Finset.Icc (1 : ℤ) n,
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) from funext (dirichletSum_def n)]
    fun_prop
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ × ℝ ↦ Complex.normSq (dirichletSum n₁ u.1) *
        Complex.normSq (dirichletSum n₂ u.2) * f u) (volume.restrict piBox) :=
    ((Complex.continuous_normSq.comp ((hD_cont n₁).comp continuous_fst)).mul
      (Complex.continuous_normSq.comp ((hD_cont n₂).comp continuous_snd))).aestronglyMeasurable.mul
      hf_int.aestronglyMeasurable
  refine (hf_int.const_mul ((n₁ : ℝ) ^ 2 * (n₂ : ℝ) ^ 2)).mono' hmeas (.of_forall fun u ↦ ?_)
  have hn1 : Complex.normSq (dirichletSum n₁ u.1) ≤ (n₁ : ℝ) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_dirichletSum_le_nat n₁ u.1) 2
  have hn2 : Complex.normSq (dirichletSum n₂ u.2) ≤ (n₂ : ℝ) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_dirichletSum_le_nat n₂ u.2) 2
  have hnn : 0 ≤ Complex.normSq (dirichletSum n₁ u.1) *
      Complex.normSq (dirichletSum n₂ u.2) * f u :=
    mul_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (hf_nn u)
  rw [Real.norm_of_nonneg hnn]
  calc Complex.normSq (dirichletSum n₁ u.1) * Complex.normSq (dirichletSum n₂ u.2) * f u
      ≤ ((n₁ : ℝ) ^ 2 * (n₂ : ℝ) ^ 2) * f u :=
        mul_le_mul_of_nonneg_right (mul_le_mul hn1 hn2 (Complex.normSq_nonneg _) (by positivity))
          (hf_nn u)

/-- Lower bound for `scaledCov f d lam gamma x x` from any measurable subset `S ⊆ piBox` via
Fubini separation into `g₁ u₁ * g₂ u₂`. -/
theorem le_scaledCov_self_of_prod_Icc {f : ℝ × ℝ → ℝ} (hf_nn : ∀ u, 0 ≤ f u)
    (hf_int : IntegrableOn f piBox volume) (d : ℝ → ℝ → ℝ) (lam gamma : ℝ) (x : PosQuad)
    {a₁ b₁ a₂ b₂ : ℝ} (h1_sub : Set.Icc a₁ b₁ ⊆ Set.Icc (-Real.pi) Real.pi)
    (h2_sub : Set.Icc a₂ b₂ ⊆ Set.Icc (-Real.pi) Real.pi)
    {g₁ g₂ : ℝ → ℝ} (hg₁_int : IntegrableOn g₁ (Set.Icc a₁ b₁) volume)
    (hg₂_int : IntegrableOn g₂ (Set.Icc a₂ b₂) volume)
    (hpt : ∀ u₁ ∈ Set.Icc a₁ b₁, ∀ u₂ ∈ Set.Icc a₂ b₂,
      g₁ u₁ * g₂ u₂ ≤
        Complex.normSq (dirichletSum ⌊lam * x.1.1⌋.toNat u₁) *
          Complex.normSq (dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u₂) * f (u₁, u₂)) :
    (d lam gamma) ^ (-2 : ℤ) *
        ((∫ u₁ in Set.Icc a₁ b₁, g₁ u₁) * (∫ u₂ in Set.Icc a₂ b₂, g₂ u₂)) ≤
      scaledCov f d lam gamma x x := by
  let S : Set (ℝ × ℝ) := Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂
  have hS_sub : S ⊆ piBox := Set.prod_mono h1_sub h2_sub
  have hint_full := integrableOn_scaledCov_self_integrand hf_nn hf_int lam gamma x
  have hint_S := hint_full.mono_set hS_sub
  have hint_g12 : IntegrableOn (fun u : ℝ × ℝ ↦ g₁ u.1 * g₂ u.2) S volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hg₁_int.mul_prod hg₂_int
  have hprod_eq : (∫ u₁ in Set.Icc a₁ b₁, g₁ u₁) * (∫ u₂ in Set.Icc a₂ b₂, g₂ u₂) =
      ∫ u in S, g₁ u.1 * g₂ u.2 := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integral_prod_mul g₁ g₂).symm
  have hmono_pt : ∫ u in S, g₁ u.1 * g₂ u.2 ≤
      ∫ u in S, Complex.normSq (dirichletSum ⌊lam * x.1.1⌋.toNat u.1) *
        Complex.normSq (dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2) * f u :=
    setIntegral_mono_on hint_g12 hint_S (measurableSet_Icc.prod measurableSet_Icc)
      fun u hu ↦ hpt u.1 hu.1 u.2 hu.2
  have hmono_set : ∫ u in S, Complex.normSq (dirichletSum ⌊lam * x.1.1⌋.toNat u.1) *
        Complex.normSq (dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2) * f u ≤
      ∫ u in piBox, Complex.normSq (dirichletSum ⌊lam * x.1.1⌋.toNat u.1) *
        Complex.normSq (dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2) * f u :=
    setIntegral_mono_set hint_full (.of_forall fun u ↦ mul_nonneg
      (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (hf_nn u))
      (Eventually.of_forall hS_sub)
  rw [scaledCov_self_eq]
  have hd_nn : 0 ≤ (d lam gamma) ^ (-2 : ℤ) := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    positivity
  exact mul_le_mul_of_nonneg_left (hprod_eq.symm ▸ hmono_pt.trans hmono_set) hd_nn

end DirichletAndCovHelpers

end Papers.arxiv_2301_02015
