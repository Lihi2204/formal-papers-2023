module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "On numerical realizations of Shannon's sampling theorem", arXiv:2306.17594,
   https://arxiv.org/abs/2306.17594, DOI: https://doi.org/10.1007/s43670-024-00087-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.RamanujanSoldner
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Papers.arxiv_2306_17594.Defs

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Classical Shannon Sampling Series and Operator Norm Characterization

Formalization of Sections 1 and 2.1 of Kircheis, Potts, and Tasche,
*On numerical realizations of Shannon's sampling theorem* (`arXiv:2306.17594`), under standard
Lean axioms:

* Smooth, continuous, and `C₀(ℝ, ℂ)` representatives of functions in `𝓑_{N/2}(ℝ)`
  (`IsBandlimitedHalfN.exists_continuous_ae_eq`, `IsBandlimitedHalfN.exists_contDiff_ae_eq`,
  `IsBandlimitedHalfN.exists_contDiff_zeroAtInfty_ae_eq`,
  `IsBandlimitedHalfN.contDiff_and_tendsto_zero_of_continuous`), pointwise, absolute, and uniform
  convergence of the Whittaker–Kotelnikov–Shannon (WKS) sampling series
  (`wks_sampling_series`, `wks_sampling_series_abs_and_uniform`), and the
  discrete Parseval identity (`hasSum_parseval_samples`, `paleyWiener_parseval_samples`).
* Orthonormal sinc basis identities (`summable_sinc_sq`, `tsum_sinc_sq_eq_one`).
* The bounded linear Shannon sampling operator `shannonSamplingOp : C₀(ℝ, ℂ) →L[ℂ] C₀(ℝ, ℂ)`
  and its exact operator norm `‖S_T‖ = max_{t ∈ ℝ} s_T(t)` (`norm_shannonSamplingOp`).

Logarithmic norm asymptotics, Banach–Steinhaus divergence, sample perturbation bounds, and
stochastic average-case analysis
follow in `ShannonPerturbation.lean`.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ZeroAtInfty

namespace Papers.arxiv_2306_17594

/-! ### 1. Paley–Wiener Representatives, WKS Series, and Parseval's Identity -/

/-- Every function in `𝓑_{N/2}(ℝ)` admits a continuous representative on `ℝ` agreeing with it
almost everywhere. -/
theorem IsBandlimitedHalfN.exists_continuous_ae_eq {N : ℝ} {f : ℝ → ℂ}
    (hf : IsBandlimitedHalfN N f) :
    ∃ g : ℝ → ℂ, Continuous g ∧ f =ᵐ[volume] g := by
  rw [isBandlimitedHalfN_iff] at hf
  rcases hf.lp_isPaleyWiener.exists_continuous_ae_eq with ⟨g, hg_cont, hae⟩
  exact ⟨g, hg_cont, hf.memLp_two.coeFn_toLp.symm.trans hae⟩

/-- Every function in `𝓑_{N/2}(ℝ)` admits a smooth (`C^∞`) representative on `ℝ` agreeing with it
almost everywhere. -/
theorem IsBandlimitedHalfN.exists_contDiff_ae_eq {N : ℝ} {f : ℝ → ℂ}
    (hf : IsBandlimitedHalfN N f) :
    ∃ g : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g ∧ f =ᵐ[volume] g := by
  rw [isBandlimitedHalfN_iff] at hf
  by_cases hN : 0 ≤ N
  · rcases hf.lp_isPaleyWiener.exists_entire_ae_eq (by linarith) with ⟨F, hF_diff, _, hae⟩
    have hF_complex : ContDiff ℂ (⊤ : ℕ∞) F := hF_diff.contDiff
    have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ F (x : ℂ)) :=
      (hF_complex.restrict_scalars ℝ).comp (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞)))
    exact ⟨fun x : ℝ ↦ F (x : ℂ), hF_smooth, hf.memLp_two.coeFn_toLp.symm.trans hae⟩
  · exact ⟨0, contDiff_const, hf.ae_eq_zero_of_lt_zero (by linarith)⟩

private lemma tendsto_paleyWienerExt_cocompact (B : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ))
    (hf : Lp.IsPaleyWiener B f) :
    Tendsto (fun x : ℝ ↦ Lp.paleyWienerExt B f (x : ℂ)) (cocompact ℝ) (𝓝 0) := by
  have h_eq : (fun x : ℝ ↦ Lp.paleyWienerExt B f (x : ℂ)) =
      fun x : ℝ ↦ (𝓕 (Lp.fourierTransformₗᵢ ℝ ℂ f : ℝ → ℂ)) (-x) := by
    ext x
    rw [hf.paleyWienerExt_real_eq_fourierInv x, Real.fourierInv_eq', Real.fourier_eq']
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    simp [neg_neg]
  rw [h_eq]
  exact (Real.zero_at_infty_fourier _).comp (Homeomorph.neg ℝ).isClosedEmbedding.tendsto_cocompact

/-- Every function in `𝓑_{N/2}(ℝ)` agrees almost everywhere on `ℝ` with a smooth function in
`C₀(ℝ, ℂ)`, witnessing `𝓑_{N/2}(ℝ) ⊆ L²(ℝ) ∩ C₀(ℝ) ∩ C^∞(ℝ)` (`Shannonsampl.tex`, line 153). -/
theorem IsBandlimitedHalfN.exists_contDiff_zeroAtInfty_ae_eq {N : ℝ} {f : ℝ → ℂ}
    (hf : IsBandlimitedHalfN N f) :
    ∃ g : C₀(ℝ, ℂ), ContDiff ℝ (⊤ : ℕ∞) (g : ℝ → ℂ) ∧ f =ᵐ[volume] (g : ℝ → ℂ) := by
  rw [isBandlimitedHalfN_iff] at hf
  set u : Lp ℂ 2 (volume : Measure ℝ) := hf.memLp_two.toLp f
  have hpu : Lp.IsPaleyWiener (N / 2) u := hf.lp_isPaleyWiener
  refine ⟨⟨⟨fun x : ℝ ↦ Lp.paleyWienerExt (N / 2) u (x : ℂ),
      (Lp.differentiable_paleyWienerExt (N / 2) u).continuous.comp Complex.continuous_ofReal⟩,
    tendsto_paleyWienerExt_cocompact (N / 2) u hpu⟩, ?_, ?_⟩
  · exact ((Lp.differentiable_paleyWienerExt (N / 2) u).contDiff.restrict_scalars ℝ).comp
      (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞)))
  · exact hf.memLp_two.coeFn_toLp.symm.trans hpu.coeFn_ae_eq_paleyWienerExt

/-- Every continuous function in `𝓑_{N/2}(ℝ)` is infinitely differentiable and vanishes at
infinity (`Shannonsampl.tex`, line 153). -/
theorem IsBandlimitedHalfN.contDiff_and_tendsto_zero_of_continuous {N : ℝ} {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandlimitedHalfN N f) :
    ContDiff ℝ (⊤ : ℕ∞) f ∧ Tendsto f (cocompact ℝ) (𝓝 0) := by
  rw [isBandlimitedHalfN_iff] at hf
  have h_eq : f = fun x : ℝ ↦ Lp.paleyWienerExt (N / 2) (hf.memLp_two.toLp f) (x : ℂ) :=
    funext (hf.eq_paleyWienerExt_of_continuous hf_cont)
  rw [h_eq]
  exact ⟨((Lp.differentiable_paleyWienerExt (N / 2)
        (hf.memLp_two.toLp f)).contDiff.restrict_scalars ℝ).comp
      (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))),
    tendsto_paleyWienerExt_cocompact (N / 2) _ hf.lp_isPaleyWiener⟩

section FourierSamplingHelpers

private lemma integral_cexp_neg_two_pi_I_mul_div_L {L : ℝ} (hL : 0 < L) (y : ℝ) :
    (1 / (L : ℂ)) *
        ∫ ξ in (-L / 2)..(L / 2), Complex.exp (-2 * Real.pi * Complex.I * (y : ℂ) * (ξ : ℂ)) =
      (Real.sinc (L * Real.pi * y) : ℂ) := by
  by_cases hy : y = 0
  · subst hy
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, Real.sinc_zero, Complex.ofReal_one]
    have hsub : ((L / 2 - -L / 2 : ℝ) : ℂ) = (L : ℂ) := by push_cast; ring
    rw [hsub, mul_one, one_div_mul_cancel (Complex.ofReal_ne_zero.mpr hL.ne')]
  · set c : ℂ := -2 * Real.pi * Complex.I * (y : ℂ)
    have hc : c ≠ 0 := by dsimp [c]; simp [Real.pi_ne_zero, Complex.I_ne_zero, hy]
    have hderiv : ∀ ξ ∈ uIcc (-L / 2) (L / 2),
        HasDerivAt (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)) / c)
          (Complex.exp (c * (ξ : ℂ))) ξ := fun ξ _ ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ c * (u : ℂ)) c ξ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using (hlin.cexp).div_const c
    have hint :
        ∫ ξ in (-L / 2)..(L / 2), Complex.exp (c * (ξ : ℂ)) =
          Complex.exp (c * ((L / 2 : ℝ) : ℂ)) / c - Complex.exp (c * ((-L / 2 : ℝ) : ℂ)) / c :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)
    have harg : L * Real.pi * y ≠ 0 := mul_ne_zero (mul_ne_zero hL.ne' Real.pi_ne_zero) hy
    rw [hint, Real.sinc_of_ne_zero harg]; push_cast
    rw [Complex.sin,
      show c * ((L : ℂ) / 2) = -(((L * Real.pi * y : ℝ) : ℂ) * Complex.I) by
        dsimp [c]; push_cast; ring,
      show c * (-(L : ℂ) / 2) = ((L * Real.pi * y : ℝ) : ℂ) * Complex.I by
        dsimp [c]; push_cast; ring]
    have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have hpi' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
    dsimp [c]; push_cast; field_simp [hL', hpi', hy', Complex.I_ne_zero]
    simp only [Complex.I_sq]; ring

private lemma fourierCoeffOn_neg_eq_eval {N L : ℝ} (hNL : N ≤ L) (hL : 0 < L)
    (hab : -L / 2 < L / 2) {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf : MeasureTheory.IsPaleyWiener (N / 2) f) (k : ℤ) :
    (L : ℂ) * fourierCoeffOn hab
        (Lp.fourierTransformₗᵢ ℝ ℂ (hf.memLp_two.toLp f) : ℝ → ℂ) (-k) =
      f ((k : ℝ) / L) := by
  have hsub : L / 2 - -L / 2 = L := by ring
  have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have : Fact (0 < L) := ⟨hL⟩
  rw [fourierCoeffOn_eq_integral, hsub, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    one_div, ← mul_assoc, mul_inv_cancel₀ hL', one_mul,
    hf.eq_paleyWienerExt_of_continuous hf_cont ((k : ℝ) / L), Lp.paleyWienerExt_apply,
    intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator (μ := volume) (E := ℂ) measurableSet_Icc,
    ← integral_indicator (μ := volume) (E := ℂ) measurableSet_Icc, ← neg_div]
  have hae : (fun ξ : ℝ ↦ (Icc (-L / 2) (L / 2)).indicator
      (fun t : ℝ ↦ fourier (- -k) (t : AddCircle L) •
        (Lp.fourierTransformₗᵢ ℝ ℂ (hf.memLp_two.toLp f) : ℝ → ℂ) t) ξ) =ᵐ[volume]
      (fun ξ : ℝ ↦ (Icc (-N / 2) (N / 2)).indicator
        (fun ξ : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ (hf.memLp_two.toLp f) : ℝ → ℂ) ξ *
          Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * (ξ : ℂ))) ξ) := by
    filter_upwards [Lp.isPaleyWiener_iff.mp hf.lp_isPaleyWiener] with ξ hξ_van
    by_cases hmem : ξ ∈ Icc (-N / 2) (N / 2)
    · have hmemL : ξ ∈ Icc (-L / 2) (L / 2) := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      rw [Set.indicator_of_mem hmemL, Set.indicator_of_mem hmem,
        fourier_coe_apply, neg_neg, smul_eq_mul, mul_comm]
      congr 2; push_cast; ring
    · have habs : N / 2 < |ξ| := lt_of_not_ge fun hle ↦
        hmem ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
      rw [Set.indicator_of_notMem hmem, Set.indicator_apply_eq_zero.mpr]
      intro _; rw [hξ_van habs, smul_zero]
  exact integral_congr_ae hae

private lemma fourierCoeffOn_cexp_neg_eq_sinc {L : ℝ} (hL : 0 < L) (hab : -L / 2 < L / 2)
    (t : ℝ) (k : ℤ) :
    fourierCoeffOn hab
        (fun ξ : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ))) (-k) =
      (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ) := by
  have hsub : L / 2 - -L / 2 = L := by ring
  have : Fact (0 < L) := ⟨hL⟩
  rw [fourierCoeffOn_eq_integral, hsub, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
  have hcongr :
      ∫ ξ in (-L / 2)..(L / 2),
          fourier (- -k) (ξ : AddCircle L) •
            Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) =
        ∫ ξ in (-L / 2)..(L / 2),
          Complex.exp (-2 * Real.pi * Complex.I * ((t - (k : ℝ) / L : ℝ) : ℂ) * (ξ : ℂ)) := by
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    rw [fourier_coe_apply, neg_neg, smul_eq_mul, ← Complex.exp_add]
    congr 1; push_cast; field_simp [hL.ne']; ring
  rw [hcongr, integral_cexp_neg_two_pi_I_mul_div_L hL (t - (k : ℝ) / L)]
  congr 2; field_simp [hL.ne']

private lemma memLp_cexp_neg_two_pi_I_Ioc (L t : ℝ) :
    MemLp (fun ξ : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ))) 2
      (volume.restrict (Ioc (-L / 2) (L / 2))) := by
  have : Fact (volume (Ioc (-L / 2) (L / 2)) < ⊤) :=
    ⟨isCompact_Icc.measure_lt_top.trans_le' (measure_mono Ioc_subset_Icc_self)⟩
  refine MemLp.of_bound ((Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable) 1
    (.of_forall fun ξ ↦ ?_)
  rw [Complex.norm_exp]
  have hre : (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_zero]

end FourierSamplingHelpers

/-- **Whittaker–Kotelnikov–Shannon sampling theorem**: for `0 < N ≤ L`,
every continuous bandlimited function `f ∈ 𝓑_{N/2}(ℝ)` is recovered pointwise on `ℝ` by its
Shannon sampling series `∑_{k ∈ ℤ} f(k / L) sinc(L π t - k π)`. -/
theorem wks_sampling_series {N L : ℝ} (hN : 0 < N) (hNL : N ≤ L) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandlimitedHalfN N f) (t : ℝ) :
    HasSum (fun k : ℤ ↦
      f ((k : ℝ) / L) * (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ)) (f t) := by
  rw [isBandlimitedHalfN_iff] at hf
  have hL : 0 < L := lt_of_lt_of_le hN hNL
  have hab : -L / 2 < L / 2 := by linarith
  have hsub : -L / 2 + L = L / 2 := by ring
  have : Fact (0 < L) := ⟨hL⟩
  set fHat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ (hf.memLp_two.toLp f) : ℝ → ℂ)
  set gExp : ℝ → ℂ := fun ξ : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ))
  have hfHat_mem : MemLp fHat 2 (volume.restrict (Ioc (-L / 2) (L / 2))) :=
    (Lp.memLp _).restrict (Ioc (-L / 2) (L / 2))
  have hgExp_mem : MemLp gExp 2 (volume.restrict (Ioc (-L / 2) (L / 2))) :=
    memLp_cexp_neg_two_pi_I_Ioc L t
  have hfHat_circ : MemLp (AddCircle.liftIoc L (-L / 2) fHat) 2 AddCircle.haarAddCircle := by
    rw [← hsub] at hfHat_mem; exact hfHat_mem.memLp_liftIoc.haarAddCircle
  have hgExp_circ : MemLp (AddCircle.liftIoc L (-L / 2) gExp) 2 AddCircle.haarAddCircle := by
    rw [← hsub] at hgExp_mem; exact hgExp_mem.memLp_liftIoc.haarAddCircle
  set F : Lp ℂ 2 AddCircle.haarAddCircle := hfHat_circ.toLp _
  set G : Lp ℂ 2 AddCircle.haarAddCircle := hgExp_circ.toLp _
  have hinner_GF : (L : ℂ) * ⟪G, F⟫_ℂ = f t := by
    rw [L2.inner_def]
    have hcongr :
        ∫ x : AddCircle L, inner ℂ (G x) (F x) ∂AddCircle.haarAddCircle =
          ∫ x : AddCircle L, starRingEnd ℂ (AddCircle.liftIoc L (-L / 2) gExp x) *
            AddCircle.liftIoc L (-L / 2) fHat x ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [hgExp_circ.coeFn_toLp, hfHat_circ.coeFn_toLp] with x hxG hxF
      rw [hxG, hxF, RCLike.inner_apply']
    rw [hcongr]
    have hlift :
        (fun x : AddCircle L ↦ starRingEnd ℂ (AddCircle.liftIoc L (-L / 2) gExp x) *
          AddCircle.liftIoc L (-L / 2) fHat x) =
          AddCircle.liftIoc L (-L / 2) (fun ξ : ℝ ↦ starRingEnd ℂ (gExp ξ) * fHat ξ) := by
      ext x; induction x using QuotientAddGroup.induction_on with | H ξ => rfl
    rw [hlift, AddCircle.integral_haarAddCircle, AddCircle.integral_liftIoc_eq_intervalIntegral,
      hsub, show (L : ℂ) * (L⁻¹ • ∫ x in (-L / 2)..(L / 2), starRingEnd ℂ (gExp x) * fHat x) =
        ((L : ℂ) * ((L⁻¹ : ℝ) : ℂ)) *
          ∫ x in (-L / 2)..(L / 2), starRingEnd ℂ (gExp x) * fHat x by
        rw [Complex.real_smul, mul_assoc],
      Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne'), one_mul,
      hf.eq_paleyWienerExt_of_continuous hf_cont t, Lp.paleyWienerExt_apply,
      intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator (μ := volume) (E := ℂ) measurableSet_Icc,
      ← integral_indicator (μ := volume) (E := ℂ) measurableSet_Icc, ← neg_div]
    have hae : (fun ξ : ℝ ↦ (Icc (-L / 2) (L / 2)).indicator
        (fun ξ : ℝ ↦ starRingEnd ℂ (gExp ξ) * fHat ξ) ξ) =ᵐ[volume]
        (fun ξ : ℝ ↦ (Icc (-N / 2) (N / 2)).indicator
          (fun ξ : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ (hf.memLp_two.toLp f) : ℝ → ℂ) ξ *
            Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ))) ξ) := by
      filter_upwards [Lp.isPaleyWiener_iff.mp hf.lp_isPaleyWiener] with ξ hξ_van
      by_cases hmem : ξ ∈ Icc (-N / 2) (N / 2)
      · have hmemL : ξ ∈ Icc (-L / 2) (L / 2) := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        rw [Set.indicator_of_mem hmemL, Set.indicator_of_mem hmem]
        have hstar :
            starRingEnd ℂ (gExp ξ) = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ)) := by
          dsimp [gExp]; rw [← Complex.exp_conj]; congr 1
          simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
        rw [hstar, mul_comm]
      · have habs : N / 2 < |ξ| := lt_of_not_ge fun hle ↦
          hmem ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
        rw [Set.indicator_of_notMem hmem, Set.indicator_apply_eq_zero.mpr]
        intro _; dsimp only [fHat]; rw [hξ_van habs, mul_zero]
    exact integral_congr_ae hae
  have hmul := (HilbertBasis.hasSum_inner_mul_inner (fourierBasis (T := L)) G F).mul_left (L : ℂ)
  rw [hinner_GF] at hmul
  refine ((Equiv.neg ℤ).hasSum_iff.mpr hmul).congr_fun fun k ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  have hinner_fourier : ∀ (H : Lp ℂ 2 AddCircle.haarAddCircle) (n : ℤ),
      ⟪fourierBasis (T := L) n, H⟫_ℂ = fourierCoeff H n := fun H n ↦ by
    rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr]
  rw [← inner_conj_symm G (fourierBasis (T := L) (-k)), hinner_fourier, hinner_fourier,
    fourierCoeff_congr_ae hfHat_circ.coeFn_toLp, fourierCoeff_liftIoc_eq,
    fourierCoeff_congr_ae hgExp_circ.coeFn_toLp, fourierCoeff_liftIoc_eq]
  dsimp only [gExp]
  simp_rw [hsub]
  rw [fourierCoeffOn_cexp_neg_eq_sinc hL hab t k, Complex.conj_ofReal,
    ← mul_assoc, mul_comm (L : ℂ)]
  dsimp only [fHat]
  have hfc := (fourierCoeffOn_neg_eq_eval hNL hL hab hf_cont hf k).symm
  linear_combination (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ) * hfc

/-- **Discrete Parseval identity in `HasSum` form**: for `0 < N ≤ L`
and a continuous bandlimited function `f ∈ 𝓑_{N/2}(ℝ)`, the family `k ↦ ‖f(k / L)‖ ^ 2` has sum
`L * ∫_{ℝ} ‖f(t)‖ ^ 2 dt`. -/
theorem hasSum_parseval_samples {N L : ℝ} (hN : 0 < N) (hNL : N ≤ L) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandlimitedHalfN N f) :
    HasSum (fun k : ℤ ↦ ‖f ((k : ℝ) / L)‖ ^ 2) (L * ∫ t : ℝ, ‖f t‖ ^ 2) := by
  rw [isBandlimitedHalfN_iff] at hf
  have hL : 0 < L := lt_of_lt_of_le hN hNL
  have hab : -L / 2 < L / 2 := by linarith
  have hsub : L / 2 - -L / 2 = L := by ring
  set u : Lp ℂ 2 volume := hf.memLp_two.toLp f
  set fHat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ u : ℝ → ℂ)
  have hparseval :=
    hasSum_sq_fourierCoeffOn (f := fHat) hab ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ u)).restrict
      (Ioc (-L / 2) (L / 2)))
  rw [hsub, smul_eq_mul] at hparseval
  have hint_eq : ∫ ξ in (-L / 2)..(L / 2), ‖fHat ξ‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator (μ := volume) (E := ℝ) measurableSet_Icc]
    have h1 :
        ∫ ξ : ℝ, (Icc (-L / 2) (L / 2)).indicator (fun ξ : ℝ ↦ ‖fHat ξ‖ ^ 2) ξ =
          ∫ ξ : ℝ, ‖fHat ξ‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.isPaleyWiener_iff.mp hf.lp_isPaleyWiener] with ξ hξ_van
      by_cases hmem : ξ ∈ Icc (-L / 2) (L / 2)
      · exact Set.indicator_of_mem hmem _
      · rw [Set.indicator_of_notMem hmem]
        have habs : N / 2 < |ξ| := lt_of_not_ge fun hle ↦
          hmem ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
        dsimp only [fHat, u]; rw [hξ_van habs, norm_zero, sq, zero_mul]
    rw [h1]
    have hnorm_u : ‖u‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) u, L2.inner_def, ← integral_re (L2.integrable_inner u u)]
      refine integral_congr_ae ?_
      filter_upwards [hf.memLp_two.coeFn_toLp] with t ht
      rw [ht, inner_self_eq_norm_sq (𝕜 := ℂ) (f t)]
    have hnorm_fHat : ‖Lp.fourierTransformₗᵢ ℝ ℂ u‖ ^ 2 = ∫ ξ : ℝ, ‖fHat ξ‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) _, L2.inner_def,
        ← integral_re (L2.integrable_inner _ _)]
      exact integral_congr_ae (.of_forall fun ξ ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (fHat ξ))
    rw [← hnorm_fHat, (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map, hnorm_u]
  rw [hint_eq] at hparseval
  have hmul := (Equiv.neg ℤ).hasSum_iff.mpr (hparseval.mul_left (L ^ 2))
  rw [← mul_assoc, show L ^ 2 * L⁻¹ = L by field_simp [hL.ne']] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  have heval := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2)
    (fourierCoeffOn_neg_eq_eval hNL hL hab hf_cont hf k)
  change ‖f ((k : ℝ) / L)‖ ^ 2 =
    L ^ 2 * ‖fourierCoeffOn hab
      (Lp.fourierTransformₗᵢ ℝ ℂ (hf.memLp_two.toLp f) : ℝ → ℂ) (-k)‖ ^ 2
  rw [← heval, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hL.le]

/-- **Discrete Parseval identity**: for `0 < N ≤ L` and a continuous
bandlimited function `f ∈ 𝓑_{N/2}(ℝ)`, `∑_{k ∈ ℤ} |f(k / L)|^2 = L ∫_{ℝ} |f(t)|^2 dt`. -/
theorem paleyWiener_parseval_samples {N L : ℝ} (hN : 0 < N) (hNL : N ≤ L) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandlimitedHalfN N f) :
    ∑' k : ℤ, ‖f ((k : ℝ) / L)‖ ^ 2 = L * ∫ t : ℝ, ‖f t‖ ^ 2 :=
  (hasSum_parseval_samples hN hNL hf_cont hf).tsum_eq

private lemma hasSum_sinc_sq {L : ℝ} (hL : 0 < L) (t : ℝ) :
    HasSum (fun k : ℤ ↦ Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) ^ 2) 1 := by
  have hab : -L / 2 < L / 2 := by linarith
  have hsub : L / 2 - -L / 2 = L := by ring
  set gExp : ℝ → ℂ := fun ξ : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ξ : ℂ))
  have hparseval := hasSum_sq_fourierCoeffOn hab (memLp_cexp_neg_two_pi_I_Ioc L t)
  rw [hsub, smul_eq_mul] at hparseval
  have hint_one : ∫ ξ in (-L / 2)..(L / 2), ‖gExp ξ‖ ^ 2 = L := by
    have hcongr :
        ∫ ξ in (-L / 2)..(L / 2), ‖gExp ξ‖ ^ 2 = ∫ _ in (-L / 2)..(L / 2), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
      dsimp [gExp]; rw [Complex.norm_exp]
      have hre : (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ)).re = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre, Real.exp_zero, one_pow]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, hsub]
  rw [hint_one, inv_mul_cancel₀ hL.ne'] at hparseval
  refine ((Equiv.neg ℤ).hasSum_iff.mpr hparseval).congr_fun fun k ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  rw [fourierCoeffOn_cexp_neg_eq_sinc hL hab t k, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Summability of squared `sinc` samples**: for all `L > 0` and `t ∈ ℝ`, the family
`k ↦ sinc(L π t - k π)^2` is summable over `ℤ`. -/
theorem summable_sinc_sq {L : ℝ} (hL : 0 < L) (t : ℝ) :
    Summable (fun k : ℤ ↦ Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) ^ 2) :=
  (hasSum_sinc_sq hL t).summable

/-- **Sinc frame identity**: for all `L > 0` and `t ∈ ℝ`,
`∑_{k ∈ ℤ} sinc(L π t - k π)^2 = 1`. -/
theorem tsum_sinc_sq_eq_one {L : ℝ} (hL : 0 < L) (t : ℝ) :
    ∑' k : ℤ, Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) ^ 2 = 1 :=
  (hasSum_sinc_sq hL t).tsum_eq

/-- **Absolute and uniform convergence of the WKS sampling series (`\label{eq:WKSseries}`,
`Shannonsampl.tex`, lines 171 and 527)**: for `0 < N ≤ L` and a continuous bandlimited function
`f ∈ 𝓑_{N/2}(ℝ)`, the Shannon sampling series converges absolutely at every `t ∈ ℝ` and the
partial sums `shannonSamplingSum L T f` converge uniformly to `f` on `ℝ`. -/
theorem wks_sampling_series_abs_and_uniform {N L : ℝ} (hN : 0 < N) (hNL : N ≤ L) {f : ℝ → ℂ}
    (hf_cont : Continuous f) (hf : IsBandlimitedHalfN N f) :
    (∀ t : ℝ, Summable (fun k : ℤ ↦
      ‖f ((k : ℝ) / L) * (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ)‖)) ∧
      TendstoUniformly (fun T : ℕ ↦ shannonSamplingSum L T f) f atTop := by
  have hL : 0 < L := lt_of_lt_of_le hN hNL
  have hf2_sum : Summable (fun k : ℤ ↦ ‖f ((k : ℝ) / L)‖ ^ 2) :=
    (hasSum_parseval_samples hN hNL hf_cont hf).summable
  have habs_sum : ∀ t : ℝ, Summable (fun k : ℤ ↦
      ‖f ((k : ℝ) / L) * (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ)‖) := by
    intro t
    refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
      (c := Real.sqrt (∑' k : ℤ, ‖f ((k : ℝ) / L)‖ ^ 2)) fun s ↦ ?_
    refine Real.le_sqrt_of_sq_le ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun k : ℤ ↦ ‖f ((k : ℝ) / L)‖)
      (fun k : ℤ ↦ |Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi)|)
    have hterm : ∑ k ∈ s,
        ‖f ((k : ℝ) / L) * (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ)‖ =
        ∑ k ∈ s, ‖f ((k : ℝ) / L)‖ * |Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi)| :=
      Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ∑ k ∈ s, ‖f ((k : ℝ) / L)‖ ^ 2 ≤ ∑' k : ℤ, ‖f ((k : ℝ) / L)‖ ^ 2 :=
      hf2_sum.sum_le_tsum s fun _ _ ↦ sq_nonneg _
    have h2 : ∑ k ∈ s, |Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi)| ^ 2 ≤ 1 := by
      simp_rw [sq_abs, ← tsum_sinc_sq_eq_one hL t]
      exact (summable_sinc_sq hL t).sum_le_tsum s fun _ _ ↦ sq_nonneg _
    rw [hterm]
    exact hcs.trans <| (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (tsum_nonneg fun _ ↦ sq_nonneg _)).trans_eq (mul_one _)
  refine ⟨habs_sum, ?_⟩
  let tailSq : ℕ → ℝ := fun T ↦
    (∑' k : ℤ, ‖f ((k : ℝ) / L)‖ ^ 2) -
      ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ‖f ((k : ℝ) / L)‖ ^ 2
  have h_exhaust : Tendsto (fun T : ℕ ↦ Finset.Icc (-(T : ℤ)) (T : ℤ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    refine fun s ↦ ⟨s.sup Int.natAbs, fun T hT k hk ↦ Finset.mem_Icc.mpr (abs_le.mp ?_)⟩
    have hle : ((k.natAbs : ℤ)) ≤ (T : ℤ) := Int.ofNat_le.mpr (le_trans (Finset.le_sup hk) hT)
    rwa [Int.natCast_natAbs] at hle
  have htail_zero : Tendsto tailSq atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∑' k : ℤ, ‖f ((k : ℝ) / L)‖ ^ 2)).sub
      (hf2_sum.hasSum.comp h_exhaust)
    rw [sub_self] at h
    exact h
  have hsqrt_zero : Tendsto (fun T : ℕ ↦ Real.sqrt (tailSq T)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp htail_zero
    rw [Real.sqrt_zero] at h
    exact h
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hsqrt_zero.eventually (gt_mem_nhds hε)] with T hT t
  let S := Finset.Icc (-(T : ℤ)) (T : ℤ)
  let a : ℤ → ℂ := fun k ↦
    f ((k : ℝ) / L) * (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ)
  have ha_sum : Summable a := Summable.of_norm (habs_sum t)
  have htail_eq : ∑' x : ↑((S : Set ℤ)ᶜ), ‖f ((x.1 : ℝ) / L)‖ ^ 2 = tailSq T := by
    dsimp only [tailSq, S]
    rw [← hf2_sum.sum_add_tsum_compl (s := Finset.Icc (-(T : ℤ)) (T : ℤ))]; ring
  have hdist : dist (f t) (shannonSamplingSum L T f t) ≤ ∑' x : ↑((S : Set ℤ)ᶜ), ‖a x.1‖ := by
    rw [dist_comm, dist_eq_norm, ← (wks_sampling_series hN hNL hf_cont hf t).tsum_eq,
      shannonSamplingSum_apply]
    change ‖(∑ k ∈ S, a k) - ∑' k : ℤ, a k‖ ≤ _
    rw [show (∑ k ∈ S, a k) - ∑' k : ℤ, a k = -(∑' x : ↑((S : Set ℤ)ᶜ), a x.1) by
      rw [← ha_sum.sum_add_tsum_compl (s := S)]; ring, norm_neg]
    exact norm_tsum_le_tsum_norm ((habs_sum t).subtype _)
  have htail_cs : ∑' x : ↑((S : Set ℤ)ᶜ), ‖a x.1‖ ≤ Real.sqrt (tailSq T) := by
    refine Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun u ↦ Real.le_sqrt_of_sq_le ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq u (fun x : ↑((S : Set ℤ)ᶜ) ↦ ‖f ((x.1 : ℝ) / L)‖)
      (fun x : ↑((S : Set ℤ)ᶜ) ↦ |Real.sinc (L * Real.pi * t - (x.1 : ℝ) * Real.pi)|)
    have hterm : ∑ x ∈ u, ‖a x.1‖ =
        ∑ x ∈ u, ‖f ((x.1 : ℝ) / L)‖ * |Real.sinc (L * Real.pi * t - (x.1 : ℝ) * Real.pi)| :=
      Finset.sum_congr rfl fun x _ ↦ by
        dsimp only [a]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ∑ x ∈ u, ‖f ((x.1 : ℝ) / L)‖ ^ 2 ≤ tailSq T := by
      rw [← htail_eq]
      exact (hf2_sum.subtype _).sum_le_tsum u fun _ _ ↦ sq_nonneg _
    have h2 : ∑ x ∈ u, |Real.sinc (L * Real.pi * t - (x.1 : ℝ) * Real.pi)| ^ 2 ≤ 1 := by
      simp_rw [sq_abs]
      calc ∑ x ∈ u, Real.sinc (L * Real.pi * t - (x.1 : ℝ) * Real.pi) ^ 2
          ≤ ∑' x : ↑((S : Set ℤ)ᶜ), Real.sinc (L * Real.pi * t - (x.1 : ℝ) * Real.pi) ^ 2 :=
            ((summable_sinc_sq hL t).subtype _).sum_le_tsum u fun _ _ ↦ sq_nonneg _
        _ ≤ ∑' k : ℤ, Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) ^ 2 :=
            ((summable_sinc_sq hL t).subtype _).tsum_le_tsum_of_inj Subtype.val
              Subtype.val_injective (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl)
              (summable_sinc_sq hL t)
        _ = 1 := tsum_sinc_sq_eq_one hL t
    rw [hterm]
    exact hcs.trans <| (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (htail_eq ▸ tsum_nonneg fun _ ↦ sq_nonneg _)).trans_eq (mul_one _)
  exact (hdist.trans htail_cs).trans_lt hT

/-! ### 2. The Shannon Sampling Operator `S_T` -/

section SamplingOperatorHelpers

private lemma sign_mul_self (x : ℝ) : Real.sign x * x = |x| := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

private lemma shannonKernelAbsSum_nonneg (L : ℝ) (T : ℕ) (t : ℝ) :
    0 ≤ shannonKernelAbsSum L T t := by
  rw [shannonKernelAbsSum_apply]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma tendsto_finset_sum_zero {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter ι} (s : Finset ℤ) (f : ℤ → ι → M)
    (hf : ∀ k ∈ s, Tendsto (f k) l (𝓝 0)) :
    Tendsto (fun x : ι ↦ ∑ k ∈ s, f k x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma tendsto_sinc_linear_cocompact {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.sinc (a * t - b)) (cocompact ℝ) (𝓝 0) := by
  have hnorm : Tendsto (fun t : ℝ ↦ ‖a * t - b‖) (cocompact ℝ) atTop :=
    tendsto_norm_cocompact_atTop.comp
      ((Homeomorph.subRight b).isClosedEmbedding.tendsto_cocompact.comp
        ((Homeomorph.mulLeft₀ a ha).isClosedEmbedding.tendsto_cocompact))
  refine squeeze_zero_norm' ?_
    (tendsto_inv_atTop_zero.comp (hnorm.congr fun t ↦ Real.norm_eq_abs _))
  filter_upwards [hnorm.eventually_ge_atTop 1] with t ht
  dsimp only [Function.comp_apply]; rw [Real.norm_eq_abs] at ht ⊢
  have hne : a * t - b ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at ht; linarith
  rw [abs_le]; refine ⟨?_, Real.sinc_le_inv_abs hne⟩
  have hle : |Real.sinc (a * t - b)| ≤ |a * t - b|⁻¹ := by
    rw [Real.sinc_of_ne_zero hne, abs_div, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg _)) (Real.abs_sin_le_one _)
  linarith [neg_abs_le (Real.sinc (a * t - b))]

private lemma continuous_shannonSamplingSum (L : ℝ) (T : ℕ) (f : C₀(ℝ, ℂ)) :
    Continuous (shannonSamplingSum L T f) := by rw [shannonSamplingSum_def]; fun_prop

private lemma tendsto_shannonSamplingSum_cocompact {L : ℝ} (hL : 0 < L) (T : ℕ) (f : C₀(ℝ, ℂ)) :
    Tendsto (shannonSamplingSum L T f) (cocompact ℝ) (𝓝 0) := by
  rw [shannonSamplingSum_def]; refine tendsto_finset_sum_zero _ _ fun k _ ↦ ?_
  have hterm : Tendsto (fun t : ℝ ↦ (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ))
      (cocompact ℝ) (𝓝 0) :=
    (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_sinc_linear_cocompact (mul_ne_zero hL.ne' Real.pi_ne_zero) ((k : ℝ) * Real.pi))
  simpa using hterm.const_mul (f ((k : ℝ) / L))

private lemma continuous_shannonKernelAbsSum (L : ℝ) (T : ℕ) :
    Continuous (shannonKernelAbsSum L T) := by rw [shannonKernelAbsSum_def]; fun_prop

private lemma tendsto_shannonKernelAbsSum_cocompact {L : ℝ} (hL : 0 < L) (T : ℕ) :
    Tendsto (shannonKernelAbsSum L T) (cocompact ℝ) (𝓝 0) := by
  rw [shannonKernelAbsSum_def]
  refine tendsto_finset_sum_zero _ _ fun k _ ↦ ?_
  have habs0 : Tendsto (fun x : ℝ ↦ |x|) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using continuous_abs.tendsto (0 : ℝ)
  exact habs0.comp
    (tendsto_sinc_linear_cocompact (mul_ne_zero hL.ne' Real.pi_ne_zero) ((k : ℝ) * Real.pi))

private lemma exists_isMax_shannonKernelAbsSum {L : ℝ} (hL : 0 < L) (T : ℕ) :
    ∃ t₀ : ℝ, ∀ t : ℝ, shannonKernelAbsSum L T t ≤ shannonKernelAbsSum L T t₀ := by
  have h0_ge : 1 ≤ shannonKernelAbsSum L T 0 := by
    rw [shannonKernelAbsSum_apply]
    calc (1 : ℝ) = |Real.sinc (L * Real.pi * 0 - ((0 : ℤ) : ℝ) * Real.pi)| := by simp
      _ ≤ ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
            |Real.sinc (L * Real.pi * 0 - (k : ℝ) * Real.pi)| :=
          Finset.single_le_sum (f := fun k : ℤ ↦ |Real.sinc (L * Real.pi * 0 - (k : ℝ) * Real.pi)|)
            (fun _ _ ↦ abs_nonneg _) (by simp)
  have hev := (tendsto_shannonKernelAbsSum_cocompact hL T).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 2))
  rw [Filter.Eventually, mem_cocompact] at hev
  rcases hev with ⟨K, hK_comp, hK_sub⟩
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall 0
  set M : ℝ := max R 0
  have hM_nonneg : 0 ≤ M := le_max_right R 0
  obtain ⟨t₀, _, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (⟨0, ⟨by linarith, hM_nonneg⟩⟩ : (Icc (-M) M).Nonempty)
      (continuous_shannonKernelAbsSum L T).continuousOn
  refine ⟨t₀, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (-M) M
  · exact ht₀_max ht
  · have htK : t ∈ Kᶜ := fun ht_in ↦ by
      have hdist := hR ht_in
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hdist
      exact ht ⟨by linarith [le_max_left R 0], by linarith [le_max_left R 0]⟩
    have hlt : shannonKernelAbsSum L T t < 1 / 2 := hK_sub htK
    have h0_le : shannonKernelAbsSum L T 0 ≤ shannonKernelAbsSum L T t₀ :=
      ht₀_max ⟨by linarith, hM_nonneg⟩
    linarith

private def piecewiseLinearSplineFun (L : ℝ) (v : ℤ → ℝ) (t : ℝ) : ℂ :=
  let k : ℤ := ⌊L * t⌋
  let θ : ℝ := L * t - (k : ℝ)
  (((1 - θ) * v k + θ * v (k + 1) : ℝ) : ℂ)

private lemma piecewiseLinearSplineFun_apply_div {L : ℝ} (hL : 0 < L) (v : ℤ → ℝ) (n : ℤ) :
    piecewiseLinearSplineFun L v ((n : ℝ) / L) = (v n : ℂ) := by
  dsimp [piecewiseLinearSplineFun]; rw [mul_div_cancel₀ _ hL.ne', Int.fract_intCast]; simp

private lemma norm_piecewiseLinearSplineFun_le {v : ℤ → ℝ} (hv : ∀ k : ℤ, |v k| ≤ 1)
    (L t : ℝ) :
    ‖piecewiseLinearSplineFun L v t‖ ≤ 1 := by
  dsimp [piecewiseLinearSplineFun]
  rw [Complex.norm_real, Real.norm_eq_abs, Int.fract]
  set k : ℤ := ⌊L * t⌋
  set θ : ℝ := L * t - (k : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le (L * t))
  have hθ1 : θ ≤ 1 := by have := Int.lt_floor_add_one (L * t); dsimp [θ]; linarith
  calc |(1 - θ) * v k + θ * v (k + 1)|
      ≤ |(1 - θ) * v k| + |θ * v (k + 1)| := abs_add_le _ _
    _ = (1 - θ) * |v k| + θ * |v (k + 1)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * 1 + θ * 1 := by gcongr <;> exact hv _
    _ = 1 := by ring

private lemma continuous_piecewiseLinearSplineFun {L : ℝ} (hL : 0 < L) (v : ℤ → ℝ) :
    Continuous (piecewiseLinearSplineFun L v) := by
  rw [continuous_iff_continuousAt]
  intro x
  set n : ℤ := ⌊L * x⌋
  let aff : ℤ → ℝ → ℂ := fun k t ↦
    (((1 - (L * t - (k : ℝ))) * v k + (L * t - (k : ℝ)) * v (k + 1) : ℝ) : ℂ)
  have haff_cont : ∀ k : ℤ, Continuous (aff k) := fun k ↦ by dsimp [aff]; fun_prop
  have h_right : ContinuousWithinAt (piecewiseLinearSplineFun L v) (Ici x) x := by
    refine ((haff_cont n).continuousWithinAt (s := Ici x)).congr_of_eventuallyEq ?_ ?_
    · have hlt : x < ((n : ℝ) + 1) / L := by
        rw [lt_div_iff₀ hL, mul_comm]; exact Int.lt_floor_add_one (L * x)
      filter_upwards [Ico_mem_nhdsGE hlt] with t ht
      have hfloor : ⌊L * t⌋ = n := Int.floor_eq_iff.mpr
        ⟨by linarith [mul_le_mul_of_nonneg_left ht.1 hL.le, Int.floor_le (L * x)],
         by rw [mul_comm, ← lt_div_iff₀ hL]; exact ht.2⟩
      dsimp [piecewiseLinearSplineFun, aff]; rw [Int.fract, hfloor]
    · dsimp [piecewiseLinearSplineFun, aff]; rw [Int.fract]
  by_cases hLx : L * x = (n : ℝ)
  · have h_left : ContinuousWithinAt (piecewiseLinearSplineFun L v) (Iic x) x := by
      refine ((haff_cont (n - 1)).continuousWithinAt (s := Iic x)).congr_of_eventuallyEq ?_ ?_
      · have hgt : ((n : ℝ) - 1) / L < x := by rw [div_lt_iff₀ hL, mul_comm]; linarith
        filter_upwards [Ioc_mem_nhdsLE hgt] with t ht
        rcases eq_or_lt_of_le ht.2 with rfl | htx
        · dsimp [piecewiseLinearSplineFun, aff]
          rw [hLx, Int.fract_intCast, Int.floor_intCast]
          simp [sub_self, one_mul, zero_mul, sub_add_cancel]
        · have hfloor : ⌊L * t⌋ = n - 1 := Int.floor_eq_iff.mpr
            ⟨by rw [Int.cast_sub, Int.cast_one, mul_comm, ← div_le_iff₀ hL]; exact ht.1.le,
             by rw [Int.cast_sub, Int.cast_one, sub_add_cancel, ← hLx]
                exact mul_lt_mul_of_pos_left htx hL⟩
          dsimp [piecewiseLinearSplineFun, aff]; rw [Int.fract, hfloor]
      · dsimp [piecewiseLinearSplineFun, aff]
        rw [hLx, Int.fract_intCast, Int.floor_intCast]
        simp [sub_self, one_mul, zero_mul, sub_add_cancel]
    exact continuousAt_iff_continuous_left'_right'.mpr
      ⟨h_left.mono Iio_subset_Iic_self, h_right.mono Ioi_subset_Ici_self⟩
  · have hgt : (n : ℝ) < L * x := lt_of_le_of_ne (Int.floor_le (L * x)) (Ne.symm hLx)
    have hlt : L * x < (n : ℝ) + 1 := Int.lt_floor_add_one (L * x)
    have hopen : ∀ᶠ t in 𝓝 x, piecewiseLinearSplineFun L v t = aff n t := by
      have hmul_cont : Continuous (fun t : ℝ ↦ L * t) := continuous_const.mul continuous_id
      filter_upwards [hmul_cont.continuousAt.eventually (lt_mem_nhds hgt),
        hmul_cont.continuousAt.eventually (gt_mem_nhds hlt)] with t ht1 ht2
      dsimp [piecewiseLinearSplineFun, aff]; rw [Int.fract, Int.floor_eq_iff.mpr ⟨ht1.le, ht2⟩]
    exact ((haff_cont n).continuousAt).congr_of_eventuallyEq hopen

private lemma tendsto_piecewiseLinearSplineFun_cocompact {L : ℝ} (hL : 0 < L) (T : ℕ)
    {v : ℤ → ℝ} (hv_supp : ∀ k : ℤ, (T : ℤ) < |k| → v k = 0) :
    Tendsto (piecewiseLinearSplineFun L v) (cocompact ℝ) (𝓝 0) := by
  have hev : ∀ᶠ t : ℝ in cocompact ℝ, piecewiseLinearSplineFun L v t = 0 := by
    filter_upwards [(isCompact_Icc (a := -((T : ℝ) + 2) / L)
      (b := ((T : ℝ) + 2) / L)).compl_mem_cocompact] with t ht
    rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at ht
    dsimp [piecewiseLinearSplineFun]
    set k : ℤ := ⌊L * t⌋
    have hT0 : (0 : ℤ) ≤ (T : ℤ) := Nat.cast_nonneg T
    have hk_gt : (T : ℤ) < |k| ∧ (T : ℤ) < |k + 1| := by
      rcases ht with hlt | hgt
      · have hLt : L * t < -((T : ℝ) + 2) := by
          have := mul_lt_mul_of_pos_left hlt hL; rwa [mul_div_cancel₀ _ hL.ne'] at this
        have hk_le : k ≤ -((T : ℤ) + 2) := by
          have h1 : (k : ℝ) < -((T : ℝ) + 2) := lt_of_le_of_lt (Int.floor_le (L * t)) hLt
          exact_mod_cast h1.le
        exact ⟨by rw [abs_of_nonpos (by omega)]; omega, by rw [abs_of_nonpos (by omega)]; omega⟩
      · have hLt : (T : ℝ) + 2 < L * t := by
          have := mul_lt_mul_of_pos_left hgt hL; rwa [mul_div_cancel₀ _ hL.ne'] at this
        have hk_ge : (T : ℤ) + 1 ≤ k := by
          have h1 : ((T : ℤ) + 1 : ℝ) < (k : ℝ) := by
            have := Int.lt_floor_add_one (L * t); push_cast at *; linarith
          exact_mod_cast h1.le
        exact ⟨by rw [abs_of_nonneg (by omega)]; omega, by rw [abs_of_nonneg (by omega)]; omega⟩
    rw [hv_supp k hk_gt.1, hv_supp (k + 1) hk_gt.2]; simp
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private def splineWitness {L : ℝ} (hL : 0 < L) (T : ℕ) (t₀ : ℝ) : C₀(ℝ, ℂ) :=
  let v : ℤ → ℝ := fun k ↦
    if |k| ≤ (T : ℤ) then Real.sign (Real.sinc (L * Real.pi * t₀ - (k : ℝ) * Real.pi)) else 0
  { toFun := piecewiseLinearSplineFun L v
    continuous_toFun := continuous_piecewiseLinearSplineFun hL v
    zero_at_infty' := tendsto_piecewiseLinearSplineFun_cocompact hL T fun k hk ↦ by
      dsimp [v]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hk) }

end SamplingOperatorHelpers

/-- The `T`-th truncated Shannon sampling operator `S_T : C₀(ℝ, ℂ) →L[ℂ] C₀(ℝ, ℂ)` defined by
`(S_T f)(t) = ∑_{k = -T}^{T} f(k / L) sinc(L π t - k π)`. -/
def shannonSamplingOp (L : ℝ) (hL : 0 < L) (T : ℕ) : C₀(ℝ, ℂ) →L[ℂ] C₀(ℝ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        { toFun := shannonSamplingSum L T f
          continuous_toFun := continuous_shannonSamplingSum L T f
          zero_at_infty' := tendsto_shannonSamplingSum_cocompact hL T f }
      map_add' := fun f g ↦ by
        ext t; simp [shannonSamplingSum_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        ext t; simp [shannonSamplingSum_apply, smul_eq_mul, mul_assoc, Finset.mul_sum] }
    (2 * (T : ℝ) + 1) fun f ↦ by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le (by positivity)]
      intro t; change ‖shannonSamplingSum L T f t‖ ≤ (2 * (T : ℝ) + 1) * ‖f‖
      rw [shannonSamplingSum_apply]
      calc ‖∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
              f ((k : ℝ) / L) * (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ)‖
          ≤ ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
              ‖f ((k : ℝ) / L) * (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ‖f‖ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hf_le : ‖f ((k : ℝ) / L)‖ ≤ ‖f‖ := by
              rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]; exact f.toBCF.norm_coe_le_norm _
            simpa using mul_le_mul hf_le (Real.abs_sinc_le_one _) (abs_nonneg _) (norm_nonneg f)
        _ = (2 * (T : ℝ) + 1) * ‖f‖ := by
            rw [Finset.sum_const, Int.card_Icc, sub_neg_eq_add, nsmul_eq_mul]; congr 1
            have hcard : (T : ℤ) + 1 + (T : ℤ) = ((2 * T + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [hcard, Int.toNat_natCast]; push_cast; ring

@[simp, grind =]
theorem shannonSamplingOp_apply (L : ℝ) (hL : 0 < L) (T : ℕ) (f : C₀(ℝ, ℂ)) (t : ℝ) :
    shannonSamplingOp L hL T f t = shannonSamplingSum L T f t := by simp [shannonSamplingOp]

/-- **Exact operator norm of `S_T`**:
`‖S_T‖ = max_{t ∈ ℝ} s_T(t)` where `s_T(t) = ∑_{k = -T}^{T} |sinc(L π t - k π)|`. -/
theorem norm_shannonSamplingOp {L : ℝ} (hL : 0 < L) (T : ℕ) :
    ‖shannonSamplingOp L hL T‖ = sSup (range (shannonKernelAbsSum L T)) ∧
      ∃ t₀ : ℝ, ‖shannonSamplingOp L hL T‖ = shannonKernelAbsSum L T t₀ := by
  obtain ⟨t₀, ht₀_max⟩ := exists_isMax_shannonKernelAbsSum hL T
  have hsup_eq : sSup (range (shannonKernelAbsSum L T)) = shannonKernelAbsSum L T t₀ :=
    le_antisymm (csSup_le ⟨shannonKernelAbsSum L T t₀, ⟨t₀, rfl⟩⟩ (forall_mem_range.mpr ht₀_max))
      (le_csSup ⟨shannonKernelAbsSum L T t₀, forall_mem_range.mpr ht₀_max⟩ ⟨t₀, rfl⟩)
  have hop_le : ‖shannonSamplingOp L hL T‖ ≤ shannonKernelAbsSum L T t₀ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (shannonKernelAbsSum_nonneg L T t₀) fun f ↦ ?_
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le
      (mul_nonneg (shannonKernelAbsSum_nonneg L T t₀) (norm_nonneg f))]
    intro t; change ‖shannonSamplingOp L hL T f t‖ ≤ shannonKernelAbsSum L T t₀ * ‖f‖
    rw [shannonSamplingOp_apply, shannonSamplingSum_apply]
    calc ‖∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
            f ((k : ℝ) / L) * (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ)‖
        ≤ ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
            ‖f ((k : ℝ) / L) * (Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
            ‖f‖ * |Real.sinc (L * Real.pi * t - (k : ℝ) * Real.pi)| := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
          rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]; exact f.toBCF.norm_coe_le_norm _
      _ = shannonKernelAbsSum L T t * ‖f‖ := by
          rw [← Finset.mul_sum, mul_comm, shannonKernelAbsSum_apply]
      _ ≤ shannonKernelAbsSum L T t₀ * ‖f‖ := by gcongr; exact ht₀_max t
  set g : C₀(ℝ, ℂ) := splineWitness hL T t₀
  have hg_norm : ‖g‖ ≤ 1 := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le zero_le_one]
    intro t; rw [ZeroAtInftyContinuousMap.toBCF_apply]; dsimp [g, splineWitness]
    refine norm_piecewiseLinearSplineFun_le (fun k ↦ ?_) L t
    split_ifs
    · rcases Real.sign_apply_eq (Real.sinc (L * Real.pi * t₀ - (k : ℝ) * Real.pi)) with
        h | h | h <;> simp [h]
    · simp
  have hop_ge : shannonKernelAbsSum L T t₀ ≤ ‖shannonSamplingOp L hL T‖ := by
    have hval : shannonSamplingOp L hL T g t₀ = (shannonKernelAbsSum L T t₀ : ℂ) := by
      rw [shannonSamplingOp_apply, shannonSamplingSum_apply, shannonKernelAbsSum_apply,
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have habs_k : |k| ≤ (T : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
      have hg_k : g ((k : ℝ) / L) =
          (Real.sign (Real.sinc (L * Real.pi * t₀ - (k : ℝ) * Real.pi)) : ℂ) := by
        dsimp [g, splineWitness]; rw [piecewiseLinearSplineFun_apply_div hL]; simp [habs_k]
      rw [hg_k, ← Complex.ofReal_mul, sign_mul_self]
    have hpt_le : ‖shannonSamplingOp L hL T g t₀‖ ≤ ‖shannonSamplingOp L hL T g‖ := by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      exact (shannonSamplingOp L hL T g).toBCF.norm_coe_le_norm t₀
    calc shannonKernelAbsSum L T t₀
        = ‖(shannonKernelAbsSum L T t₀ : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (shannonKernelAbsSum_nonneg L T t₀)]
      _ = ‖shannonSamplingOp L hL T g t₀‖ := by rw [hval]
      _ ≤ ‖shannonSamplingOp L hL T‖ * ‖g‖ := hpt_le.trans (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ ‖shannonSamplingOp L hL T‖ * 1 := by gcongr
      _ = ‖shannonSamplingOp L hL T‖ := mul_one _
  have hnorm_eq : ‖shannonSamplingOp L hL T‖ = shannonKernelAbsSum L T t₀ :=
    le_antisymm hop_le hop_ge
  exact ⟨hnorm_eq.trans hsup_eq.symm, t₀, hnorm_eq⟩

private lemma shannonKernelAbsSum_le_opNorm {L : ℝ} (hL : 0 < L) (T : ℕ) (t : ℝ) :
    shannonKernelAbsSum L T t ≤ ‖shannonSamplingOp L hL T‖ := by
  obtain ⟨hnorm, _⟩ := norm_shannonSamplingOp hL T
  obtain ⟨t₀, ht₀⟩ := exists_isMax_shannonKernelAbsSum hL T; rw [hnorm]
  exact le_csSup ⟨shannonKernelAbsSum L T t₀, forall_mem_range.mpr ht₀⟩
    (mem_range_self (f := shannonKernelAbsSum L T) t)

end Papers.arxiv_2306_17594

