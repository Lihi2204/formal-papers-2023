module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, Ilya Karlin, "Spectral
   Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model", arXiv:2305.06612 (v1),
   https://arxiv.org/abs/2305.06612. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SectorialCalculus.UnboundedFredholm
public import Papers.arxiv_2305_06612.Operators
public import Papers.arxiv_2305_06612.SpectralFunction

import PaperLib.Analysis.Fredholm.EssentialSpectrum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded

/-!
# Essential Spectrum, Green's Matrices, and Weinstein–Aronszajn Reduction

This module develops the inhomogeneous ($\mathbf{k} \neq 0$) essential spectrum of the linearized
Shakhov Fourier-mode operator via unbounded Weyl invariance, the second resolvent identity and
eight-by-eight Green's matrices $G_S(z)$ and $G_T(z)$, and the exact Weinstein–Aronszajn discrete
spectrum characterization $\Sigma_{\mathbf{k},\tau}(\lambda) = 0$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_06612.essentialSpectrum_I_mul_tau_smul_streamOp`,
  `Papers.arxiv_2305_06612.auxStreamCollOp_essentialSpectrum`,
  `Papers.arxiv_2305_06612.shakhovModeOp_essentialSpectrum`: unbounded Weyl invariance and exact
  essential spectra for $\mathbf{k} \neq 0, \tau \neq 0$.
- `Papers.arxiv_2305_06612.second_resolvent_auxStreamCollOp`,
  `Papers.arxiv_2305_06612.greenS`, `Papers.arxiv_2305_06612.greenT`,
  `Papers.arxiv_2305_06612.greenS_eq_greenIntegralMatrix`,
  `Papers.arxiv_2305_06612.greenT_eq_greenS_add_greenT_mul`,
  `Papers.arxiv_2305_06612.greenT_mul_one_sub_eq_greenS`,
  `Papers.arxiv_2305_06612.spectralFunction`: Green's matrices, second resolvent identity,
  finite-rank matrix reduction, and spectral function $\Sigma_{\mathbf{k},\tau}(\lambda)$.
- `Papers.arxiv_2305_06612.mem_spectrum_auxStreamCollOp_iff_det`,
  `Papers.arxiv_2305_06612.mem_pointSpectrum_auxStreamCollOp_iff_det`,
  `Papers.arxiv_2305_06612.mem_spectrum_shakhovModeOp_iff_spectralFunction`,
  `Papers.arxiv_2305_06612.mem_pointSpectrum_shakhovModeOp_iff_spectralFunction`: exact
  Weinstein–Aronszajn characterization of the spectrum off the essential line.

## Source correspondence

Formalizes the inhomogeneous ($\mathbf{k} \neq 0$) essential-spectrum and finite-rank resolvent
reduction parts of Subsection 4.1 of Florian Kogelbauer
and Ilya Karlin, *Spectral Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model*,
`arXiv:2305.06612v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06612

open ComplexConjugate Filter InnerProductSpace MeasureTheory Real Set WithLp
open scoped ENNReal InnerProductSpace LinearPMap Matrix Nat NNReal Topology

private lemma norm_sq_eq_integral_velMeasure (f : VelHilbert) :
    ‖f‖ ^ 2 = ∫ v : VelSpace, ‖f v‖ ^ 2 ∂velMeasure := by
  have h1 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hre := congr_arg Complex.re h1
  rw [Complex.ofReal_re, L2.inner_def] at hre
  rw [hre, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm _ (L2.integrable_inner f f)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  have h2 : ((‖f v‖ ^ 2 : ℝ) : ℂ) = ⟪f v, f v⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  exact (congr_arg Complex.re h2).symm

/-! ### 1. Rescaled Streaming Resolvent and Unbounded Weyl Essential Spectrum -/

private lemma isResolventAt_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {A : X →ₗ.[ℂ] X} {c z : ℂ} (hc : c ≠ 0) {R : X →L[ℂ] X}
    (hR : LinearPMap.IsResolventAt A (c⁻¹ * z) R) :
    LinearPMap.IsResolventAt (c • A) z (c⁻¹ • R) := by
  refine ⟨fun y ↦ Submodule.smul_mem A.domain c⁻¹ (hR.mem_domain y), fun y ↦ ?_, fun x ↦ ?_⟩
  · have hsub : (⟨(c⁻¹ • R) y, Submodule.smul_mem A.domain c⁻¹ (hR.mem_domain y)⟩ : A.domain) =
        c⁻¹ • ⟨R y, hR.mem_domain y⟩ := Subtype.ext rfl
    change z • (c⁻¹ • R y) - c • A ⟨(c⁻¹ • R) y, _⟩ = y
    rw [hsub, A.map_smul, smul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, mul_comm z c⁻¹]
    exact hR.smul_sub_apply y
  · change c⁻¹ • R (z • (x : X) - c • A x) = (x : X)
    have hmul : z • (x : X) - c • A x = c • ((c⁻¹ * z) • (x : X) - A x) := by
      rw [smul_sub, smul_smul, mul_inv_cancel_left₀ hc]
    rw [hmul, map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact hR.apply_smul_sub x

private lemma inv_I_mul_tau_mul_im (τ : ℝ) (z : ℂ) :
    ((Complex.I * (τ : ℂ))⁻¹ * z).im = -z.re / τ := by
  have hinv : (Complex.I * (τ : ℂ))⁻¹ = -(Complex.I * ((τ⁻¹ : ℝ) : ℂ)) := by
    rw [mul_inv, Complex.inv_I, Complex.ofReal_inv]
    ring
  rw [hinv, neg_mul, Complex.neg_im, mul_assoc, Complex.I_mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private lemma abs_re_le_norm_sub_I_mul (z : ℂ) (ω : ℝ) :
    |z.re| ≤ ‖z - Complex.I * (ω : ℂ)‖ := by
  have h := Complex.abs_re_le_norm (z - Complex.I * (ω : ℂ))
  simpa only [Complex.sub_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_self, sub_zero] using h

/-- For $\tau \neq 0$ and $\mathrm{Re}\,z \neq 0$, $z$ lies in the resolvent set of
$\mathrm{i}\tau \mathcal{S}_{\mathbf{k}}$. -/
theorem mem_resolventSet_I_mul_tau_smul_streamOp {τ : ℝ} (hτ : τ ≠ 0) (k : WaveVec) {z : ℂ}
    (hz : z.re ≠ 0) :
    z ∈ ((Complex.I * (τ : ℂ)) • streamOp k).resolventSet := by
  set c : ℂ := Complex.I * (τ : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hτ)
  have him : (c⁻¹ * z).im ≠ 0 := by
    rw [inv_I_mul_tau_mul_im τ z]
    exact div_ne_zero (neg_ne_zero.mpr hz) hτ
  have hres0 : c⁻¹ * z ∈ (streamOp k).resolventSet := by
    rw [streamOp_eq_mulRealLp]
    refine MeasureTheory.mem_resolventSet_mulRealLp_of_ae_lower_bound velMeasure
      (streamRealSymbol k) (continuous_streamRealSymbol k).measurable.aemeasurable
      ⟨|(c⁻¹ * z).im|, abs_pos.mpr him, Filter.Eventually.of_forall fun v ↦ ?_⟩
    have h := Complex.abs_im_le_norm (c⁻¹ * z - (streamRealSymbol k v : ℂ))
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using h
  exact (isResolventAt_smul hc (LinearPMap.isResolventAt_resolvent hres0)).mem_resolventSet

/-- Almost-everywhere evaluation of `(I * τ • streamOp k).resolvent z`. -/
theorem resolvent_I_mul_tau_smul_streamOp_apply_ae {τ : ℝ} (hτ : τ ≠ 0) (k : WaveVec) {z : ℂ}
    (hz : z.re ≠ 0) (f : VelHilbert) :
    ⇑(((Complex.I * (τ : ℂ)) • streamOp k).resolvent z f) =ᵐ[velMeasure]
      fun v ↦ (z - Complex.I * (τ : ℂ) * streamSymbol k v)⁻¹ * f v := by
  set c : ℂ := Complex.I * (τ : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hτ)
  have him : (c⁻¹ * z).im ≠ 0 := by
    rw [inv_I_mul_tau_mul_im τ z]
    exact div_ne_zero (neg_ne_zero.mpr hz) hτ
  have hres0 : c⁻¹ * z ∈ (streamOp k).resolventSet := by
    rw [streamOp_eq_mulRealLp]
    refine MeasureTheory.mem_resolventSet_mulRealLp_of_ae_lower_bound velMeasure
      (streamRealSymbol k) (continuous_streamRealSymbol k).measurable.aemeasurable
      ⟨|(c⁻¹ * z).im|, abs_pos.mpr him, Filter.Eventually.of_forall fun v ↦ ?_⟩
    have h := Complex.abs_im_le_norm (c⁻¹ * z - (streamRealSymbol k v : ℂ))
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using h
  have hreq : (c • streamOp k).resolvent z = c⁻¹ • (streamOp k).resolvent (c⁻¹ * z) :=
    LinearPMap.resolvent_eq_of_isResolventAt
      (isResolventAt_smul hc (LinearPMap.isResolventAt_resolvent hres0))
  rw [hreq, smul_apply, streamOp_eq_mulRealLp]
  filter_upwards [Lp.coeFn_smul c⁻¹
      ((MeasureTheory.mulRealLp velMeasure (streamRealSymbol k)).resolvent (c⁻¹ * z) f),
    MeasureTheory.resolvent_mulRealLp_apply_ae_of_im_ne_zero velMeasure (streamRealSymbol k)
      (continuous_streamRealSymbol k).measurable.aemeasurable him f] with v hsmul hres
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hres, streamSymbol_eq_ofReal]
  have hfac : c * (c⁻¹ * z - (streamRealSymbol k v : ℂ)) =
      z - c * (streamRealSymbol k v : ℂ) := by
    rw [mul_sub, mul_inv_cancel_left₀ hc]
  rw [← mul_assoc, ← mul_inv_rev, mul_comm (c⁻¹ * z - (streamRealSymbol k v : ℂ)) c, hfac]

/-- Almost-everywhere evaluation of `-((I * τ • streamOp k).resolvent z) = (iτ S_k - z)⁻¹`. -/
theorem neg_resolvent_I_mul_tau_smul_streamOp_apply_ae {τ : ℝ} (hτ : τ ≠ 0) (k : WaveVec) {z : ℂ}
    (hz : z.re ≠ 0) (f : VelHilbert) :
    ⇑(-(((Complex.I * (τ : ℂ)) • streamOp k).resolvent z) f) =ᵐ[velMeasure]
      fun v ↦ f v / (Complex.I * (τ : ℂ) * streamSymbol k v - z) := by
  filter_upwards [Lp.coeFn_neg (((Complex.I * (τ : ℂ)) • streamOp k).resolvent z f),
    resolvent_I_mul_tau_smul_streamOp_apply_ae hτ k hz f] with v hneg hres
  rw [hneg, Pi.neg_apply, hres, div_eq_inv_mul,
    show Complex.I * (τ : ℂ) * streamSymbol k v - z =
      -(z - Complex.I * (τ : ℂ) * streamSymbol k v) from by ring, inv_neg, neg_mul]

/-- Operator norm bound `‖(iτ S_k).resolvent z‖ ≤ |Re z|⁻¹` for $\tau \neq 0$ and
$\mathrm{Re}\,z \neq 0$. -/
theorem norm_resolvent_I_mul_tau_smul_streamOp_le {τ : ℝ} (hτ : τ ≠ 0) (k : WaveVec) {z : ℂ}
    (hz : z.re ≠ 0) :
    ‖((Complex.I * (τ : ℂ)) • streamOp k).resolvent z‖ ≤ |z.re|⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (abs_nonneg _)) fun f ↦ ?_
  have hre_pos : 0 < |z.re| := abs_pos.mpr hz
  have h1 : ‖((Complex.I * (τ : ℂ)) • streamOp k).resolvent z f‖ ^ 2 ≤ (|z.re|⁻¹ * ‖f‖) ^ 2 := by
    rw [mul_pow, norm_sq_eq_integral_velMeasure, norm_sq_eq_integral_velMeasure,
      ← integral_const_mul]
    have hae_le :
        (fun v ↦ ‖((Complex.I * (τ : ℂ)) • streamOp k).resolvent z f v‖ ^ 2) ≤ᵐ[velMeasure]
        fun v ↦ |z.re|⁻¹ ^ 2 * ‖f v‖ ^ 2 := by
      filter_upwards [resolvent_I_mul_tau_smul_streamOp_apply_ae hτ k hz f] with v hv
      rw [hv, norm_mul, mul_pow, norm_inv]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hden : |z.re| ≤ ‖z - Complex.I * (τ : ℂ) * streamSymbol k v‖ := by
        rw [streamSymbol_eq_ofReal, mul_assoc, ← Complex.ofReal_mul]
        exact abs_re_le_norm_sub_I_mul z (τ * streamRealSymbol k v)
      exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
        (inv_anti₀ hre_pos hden) 2
    exact integral_mono_ae
      ((Lp.memLp (((Complex.I * (τ : ℂ)) • streamOp k).resolvent z f)).norm.integrable_sq)
      ((Lp.memLp f).norm.integrable_sq.const_mul _) hae_le
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using h1)

/-- Second resolvent identity relating `(iτ S_k - B_{8,r} - z)⁻¹` and `(iτ S_k - z)⁻¹`. -/
theorem second_resolvent_auxStreamCollOp {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (k : WaveVec) {z : ℂ}
    (hz : z.re ≠ 0) (hres : z ∈ (auxStreamCollOp τ r k).resolventSet) :
    -((auxStreamCollOp τ r k).resolvent z) =
      -((Complex.I * (τ : ℂ)) • streamOp k).resolvent z +
        (-((Complex.I * (τ : ℂ)) • streamOp k).resolvent z) ∘L (shakhovB r) ∘L
          (-((auxStreamCollOp τ r k).resolvent z)) := by
  set A := (Complex.I * (τ : ℂ)) • streamOp k
  set B := auxStreamCollOp τ r k
  have hA : z ∈ A.resolventSet := mem_resolventSet_I_mul_tau_smul_streamOp hτ k hz
  have hRA := LinearPMap.isResolventAt_resolvent hA
  have hRB := LinearPMap.isResolventAt_resolvent hres
  refine ContinuousLinearMap.ext fun y ↦ ?_
  simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply, map_neg]
  set u := B.resolvent z y
  have huB : u ∈ B.domain := hRB.mem_domain y
  have huA : u ∈ A.domain := by
    change u ∈ (streamOp k).domain
    exact le_of_eq (auxStreamCollOp_domain τ r k) huB
  have hshift : z • u - A ⟨u, huA⟩ = y - shakhovB r u := by
    have hBu : z • u - B ⟨u, huB⟩ = y := hRB.smul_sub_apply y
    have hBeq : B ⟨u, huB⟩ = A ⟨u, huA⟩ - shakhovB r u := by
      simpa only [B, A, LinearPMap.smul_apply] using auxStreamCollOp_apply τ r k ⟨u, huB⟩
    rw [hBeq] at hBu
    rw [← hBu]
    abel
  have hu_eq : u = A.resolvent z y - A.resolvent z (shakhovB r u) := by
    calc u = A.resolvent z (z • u - A ⟨u, huA⟩) := (hRA.apply_smul_sub ⟨u, huA⟩).symm
      _ = A.resolvent z (y - shakhovB r u) := by rw [hshift]
      _ = A.resolvent z y - A.resolvent z (shakhovB r u) := map_sub _ _ _
  rw [neg_neg]
  conv_lhs => rw [hu_eq]
  abel

/-- For $\mathbf{k} \neq 0$ and $\tau \neq 0$, the essential spectrum of
$\mathrm{i}\tau \mathcal{S}_{\mathbf{k}}$ is the imaginary axis $\mathrm{i}\mathbb{R}$. -/
theorem essentialSpectrum_I_mul_tau_smul_streamOp {k : WaveVec} (hk : k ≠ 0) {τ : ℝ}
    (hτ : τ ≠ 0) :
    ((Complex.I * (τ : ℂ)) • streamOp k).essentialSpectrum = {z : ℂ | z.re = 0} := by
  set c : ℂ := Complex.I * (τ : ℂ)
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hτ)
  ext z
  have hlin : (c • streamOp k).shiftLinearMap z =
      c • (streamOp k).shiftLinearMap (c⁻¹ * z) := by
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearPMap.shiftLinearMap_apply, LinearMap.smul_apply, LinearPMap.shiftLinearMap_apply,
      LinearPMap.smul_apply, smul_sub, smul_smul, mul_inv_cancel_left₀ hc]
  have hker : LinearMap.ker ((c • streamOp k).shiftLinearMap z) =
      LinearMap.ker ((streamOp k).shiftLinearMap (c⁻¹ * z)) := by
    ext x
    simp only [LinearMap.mem_ker, hlin, LinearMap.smul_apply, smul_eq_zero, hc, false_or]
  have hrange : LinearMap.range ((c • streamOp k).shiftLinearMap z) =
      LinearMap.range ((streamOp k).shiftLinearMap (c⁻¹ * z)) := by
    rw [hlin, LinearMap.range_smul _ _ hc]
  have hfred : (c • streamOp k).IsFredholmShift z ↔ (streamOp k).IsFredholmShift (c⁻¹ * z) := by
    rw [LinearPMap.isFredholmShift_iff, LinearPMap.isFredholmShift_iff, hker, hrange]
    rfl
  rw [LinearPMap.mem_essentialSpectrum_iff, hfred, ← LinearPMap.mem_essentialSpectrum_iff,
    streamOp_essentialSpectrum hk, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx⟩
    have him := congr_arg Complex.im hx
    rw [Complex.ofReal_im, inv_I_mul_tau_mul_im τ z] at him
    have : -z.re = 0 := (div_eq_zero_iff.mp him.symm).resolve_right hτ
    linarith
  · intro hzre
    refine ⟨(c⁻¹ * z).re, Complex.ext rfl ?_⟩
    rw [Complex.ofReal_im, inv_I_mul_tau_mul_im τ z, hzre, neg_zero, zero_div]

/-- For $\mathbf{k} \neq 0$ and $\tau \neq 0$, the essential spectrum of the rescaled auxiliary
operator $\mathrm{i}\tau \mathcal{S}_{\mathbf{k}} - \mathbb{B}_{8,r}$ is the imaginary axis
$\mathrm{i}\mathbb{R}$ by unbounded Weyl invariance under the finite-rank perturbation
$\mathbb{B}_{8,r}$. -/
theorem auxStreamCollOp_essentialSpectrum {k : WaveVec} (hk : k ≠ 0) {τ : ℝ} (hτ : τ ≠ 0)
    (r : ℝ) :
    (auxStreamCollOp τ r k).essentialSpectrum = {z : ℂ | z.re = 0} := by
  set A := (Complex.I * (τ : ℂ)) • streamOp k
  set B := auxStreamCollOp τ r k
  set z₀ : ℂ := ((‖shakhovB r‖ + 1 : ℝ) : ℂ)
  have hz₀_re : z₀.re ≠ 0 := by
    have hpos : 0 < ‖shakhovB r‖ + 1 := by positivity
    simpa [z₀] using hpos.ne'
  have hz₀A : z₀ ∈ A.resolventSet := mem_resolventSet_I_mul_tau_smul_streamOp hτ k hz₀_re
  have hnorm_lt : ‖(-shakhovB r) * A.resolvent z₀‖ < 1 := by
    have hres_le := norm_resolvent_I_mul_tau_smul_streamOp_le hτ k hz₀_re
    have hre_abs : |z₀.re| = ‖shakhovB r‖ + 1 := by
      rw [show z₀.re = ‖shakhovB r‖ + 1 by simp [z₀], abs_of_pos (by positivity)]
    rw [hre_abs] at hres_le
    calc ‖(-shakhovB r) * A.resolvent z₀‖
        ≤ ‖-shakhovB r‖ * ‖A.resolvent z₀‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖shakhovB r‖ * (‖shakhovB r‖ + 1)⁻¹ := by
          rw [norm_neg]
          exact mul_le_mul_of_nonneg_left hres_le (norm_nonneg _)
      _ < 1 := by
          rw [← div_eq_mul_inv, div_lt_one (by positivity)]
          linarith
  have hz₀B : z₀ ∈ B.resolventSet := by
    have hresAt : B.IsResolventAt z₀
        (A.resolvent z₀ * Ring.inverse (1 - (-shakhovB r) * A.resolvent z₀)) := by
      rw [show B = auxStreamCollOp τ r k from rfl, auxStreamCollOp_def]
      exact ContinuousLinearMap.isResolventAt_vadd_of_norm_mul_resolvent_lt_one
        (-shakhovB r) hz₀A hnorm_lt
    exact hresAt.mem_resolventSet
  have hres_diff : B.resolvent z₀ =
      A.resolvent z₀ + (-(A.resolvent z₀ ∘L shakhovB r ∘L B.resolvent z₀)) := by
    have h2 := second_resolvent_auxStreamCollOp hτ r k hz₀_re hz₀B
    have hneg := congr_arg Neg.neg h2
    simp only [neg_neg, neg_add, ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp] at hneg
    simpa only [B, A, sub_eq_add_neg] using hneg
  have hcomp : IsCompactOperator (-(A.resolvent z₀ ∘L shakhovB r ∘L B.resolvent z₀)) := by
    have hfin : LinearMap.HasFiniteRange
        (-(A.resolvent z₀ ∘L shakhovB r ∘L B.resolvent z₀)).toLinearMap := by
      have h1 : LinearMap.HasFiniteRange
          ((A.resolvent z₀ ∘L shakhovB r ∘L B.resolvent z₀).toLinearMap) :=
        ((hasFiniteRange_shakhovB r).comp_right (B.resolvent z₀).toLinearMap).comp_left
          (A.resolvent z₀).toLinearMap
      simpa only [ContinuousLinearMap.toLinearMap_neg] using h1.neg
    exact hfin.isCompactOperator
  have hess_res : ContinuousLinearMap.essentialSpectrum ℂ (B.resolvent z₀) =
      ContinuousLinearMap.essentialSpectrum ℂ (A.resolvent z₀) := by
    rw [hres_diff]
    exact ContinuousLinearMap.essentialSpectrum_add_of_isCompactOperator _ hcomp
  have hess_eq : B.essentialSpectrum = A.essentialSpectrum := by
    ext z
    by_cases hzz₀ : z = z₀
    · subst hzz₀
      have hnotB : z₀ ∉ B.essentialSpectrum := fun h ↦
        (B.mem_spectrum_iff z₀).mp (LinearPMap.essentialSpectrum_subset_spectrum B h) hz₀B
      have hnotA : z₀ ∉ A.essentialSpectrum := fun h ↦
        (A.mem_spectrum_iff z₀).mp (LinearPMap.essentialSpectrum_subset_spectrum A h) hz₀A
      exact iff_of_false hnotB hnotA
    · set μ : ℂ := (z₀ - z)⁻¹
      have hμ : μ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (Ne.symm hzz₀))
      have hz_eq : z₀ - μ⁻¹ = z := by simp [μ]
      rw [← hz_eq, ← LinearPMap.mem_essentialSpectrum_resolvent_iff hz₀B hμ, hess_res,
        LinearPMap.mem_essentialSpectrum_resolvent_iff hz₀A hμ]
  rw [hess_eq]
  exact essentialSpectrum_I_mul_tau_smul_streamOp hk hτ

/-- For $\mathbf{k} \neq 0$ and $\tau \neq 0$, the essential spectrum of the Fourier-mode
linearized Shakhov operator $\hat{\mathcal{L}}_{\mathbf{k}}$ is the vertical line
$\mathrm{Re}\,\lambda = -1/\tau$. -/
theorem shakhovModeOp_essentialSpectrum {k : WaveVec} (hk : k ≠ 0) {τ : ℝ} (hτ : τ ≠ 0)
    (r : ℝ) :
    (shakhovModeOp τ r k).essentialSpectrum = {lam : ℂ | lam.re = -(1 / τ)} := by
  ext lam
  rw [mem_essentialSpectrum_shakhovModeOp_iff_auxStreamCollOp hτ r k lam,
    auxStreamCollOp_essentialSpectrum hk hτ r, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.one_re]
  constructor
  · intro h
    have hmul : τ * lam.re = -1 := by linarith
    field_simp [hτ]
    linarith
  · intro h
    rw [h]
    field_simp [hτ]
    ring

/-! ### 2. Green's Matrices, Finite-Rank Resolvent Reduction, and Spectral Function -/

/-- Eight-by-eight unperturbed Green's matrix
$G_S(z)_{n,m} = \langle e_m, (\mathrm{i}\tau\mathcal{S}_{\mathbf{k}} - z)^{-1} e_n\rangle$. -/
def greenS (k : WaveVec) (τ : ℝ) (z : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun n m ↦
    ⟪shakhovBasis m, -(((Complex.I * (τ : ℂ)) • streamOp k).resolvent z) (shakhovBasis n)⟫_ℂ

/-- Defining formula for `greenS`. -/
theorem greenS_def (k : WaveVec) (τ : ℝ) (z : ℂ) :
    greenS k τ z =
      Matrix.of fun n m ↦
        ⟪shakhovBasis m,
          -(((Complex.I * (τ : ℂ)) • streamOp k).resolvent z) (shakhovBasis n)⟫_ℂ := by
  unfold greenS; rfl

/-- Entrywise evaluation of `greenS`. -/
@[simp]
theorem greenS_apply (k : WaveVec) (τ : ℝ) (z : ℂ) (n m : Fin 8) :
    greenS k τ z n m =
      ⟪shakhovBasis m,
        -(((Complex.I * (τ : ℂ)) • streamOp k).resolvent z) (shakhovBasis n)⟫_ℂ := by
  unfold greenS; rfl

/-- Eight-by-eight perturbed Green's matrix
$G_T(z)_{n,m} = \langle e_m,
(\mathrm{i}\tau\mathcal{S}_{\mathbf{k}} - \mathbb{B}_{8,r} - z)^{-1} e_n\rangle$. -/
def greenT (τ r : ℝ) (k : WaveVec) (z : ℂ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun n m ↦
    ⟪shakhovBasis m, -((auxStreamCollOp τ r k).resolvent z) (shakhovBasis n)⟫_ℂ

/-- Defining formula for `greenT`. -/
theorem greenT_def (τ r : ℝ) (k : WaveVec) (z : ℂ) :
    greenT τ r k z =
      Matrix.of fun n m ↦
        ⟪shakhovBasis m, -((auxStreamCollOp τ r k).resolvent z) (shakhovBasis n)⟫_ℂ := by
  unfold greenT; rfl

/-- Entrywise evaluation of `greenT`. -/
@[simp]
theorem greenT_apply (τ r : ℝ) (k : WaveVec) (z : ℂ) (n m : Fin 8) :
    greenT τ r k z n m =
      ⟪shakhovBasis m, -((auxStreamCollOp τ r k).resolvent z) (shakhovBasis n)⟫_ℂ := by
  unfold greenT; rfl

/-- For $\tau \neq 0$ and $\mathrm{Re}\,z \neq 0$, the operator-theoretic Green's matrix `greenS`
coincides entrywise with the explicit velocity integral matrix `greenIntegralMatrix`. -/
theorem greenS_eq_greenIntegralMatrix {τ : ℝ} (hτ : τ ≠ 0) (k : WaveVec) {z : ℂ}
    (hz : z.re ≠ 0) :
    greenS k τ z = greenIntegralMatrix k τ z := by
  ext n m
  rw [greenS_apply, greenIntegralMatrix_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_shakhovBasis m, coeFn_shakhovBasis n,
    neg_resolvent_I_mul_tau_smul_streamOp_apply_ae hτ k hz (shakhovBasis n)] with v hm hn hres
  rw [hm, hres, hn, RCLike.inner_apply, Complex.conj_ofReal, streamSymbol_apply]
  ring

/-- Matrix second resolvent identity $G_T = G_S + G_T \mathbf{D}_r G_S$. -/
theorem greenT_eq_greenS_add_greenT_mul {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (k : WaveVec) {z : ℂ}
    (hz : z.re ≠ 0) (hres : z ∈ (auxStreamCollOp τ r k).resolventSet) :
    greenT τ r k z = greenS k τ z + greenT τ r k z * (diagDr r * greenS k τ z) := by
  set R_S := -((Complex.I * (τ : ℂ)) • streamOp k).resolvent z
  set R_T := -(auxStreamCollOp τ r k).resolvent z
  have h2 : R_T = R_S + R_S ∘L shakhovB r ∘L R_T :=
    second_resolvent_auxStreamCollOp hτ r k hz hres
  ext n m
  simp only [greenT_apply, Matrix.add_apply, greenS_apply, Matrix.mul_apply]
  change ⟪shakhovBasis m, R_T (shakhovBasis n)⟫_ℂ =
    ⟪shakhovBasis m, R_S (shakhovBasis n)⟫_ℂ +
      ∑ j : Fin 8, ⟪shakhovBasis j, R_T (shakhovBasis n)⟫_ℂ *
        ∑ l : Fin 8, diagDr r j l * ⟪shakhovBasis m, R_S (shakhovBasis l)⟫_ℂ
  conv_lhs => rw [h2]
  simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_right,
    shakhovB_apply_eq_sum_diagDr, map_sum, map_smul, inner_sum, inner_smul_right,
    shakhovCoeff_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j (fun l _ hlj ↦ by rw [diagDr_apply_of_ne r hlj.symm, zero_mul])
    (by simp)]
  ring

/-- Rearranged finite-rank Green's matrix equation $G_T (\mathrm{Id} - \mathbf{D}_r G_S) = G_S$. -/
theorem greenT_mul_one_sub_eq_greenS {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (k : WaveVec) {z : ℂ}
    (hz : z.re ≠ 0) (hres : z ∈ (auxStreamCollOp τ r k).resolventSet) :
    greenT τ r k z * (1 - diagDr r * greenS k τ z) = greenS k τ z := by
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_iff_eq_add]
  exact greenT_eq_greenS_add_greenT_mul hτ r k hz hres

/-- Spectral function
$\Sigma_{\mathbf{k},\tau}(\lambda) = \det(\mathbf{D}_r G_S(-\tau\lambda - 1) - \mathrm{Id})$
whose zeros off $\mathrm{Re}\,\lambda = -1/\tau$ characterize the discrete spectrum of
$\hat{\mathcal{L}}_{\mathbf{k}}$. -/
def spectralFunction (k : WaveVec) (τ r : ℝ) (lam : ℂ) : ℂ :=
  (diagDr r * greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) - 1).det

/-- Defining formula for `spectralFunction`. -/
theorem spectralFunction_def (k : WaveVec) (τ r : ℝ) (lam : ℂ) :
    spectralFunction k τ r lam =
      (diagDr r * greenIntegralMatrix k τ (-(τ : ℂ) * lam - 1) - 1).det := by
  unfold spectralFunction; rfl

private lemma det_diagDr_mul_green_sub_one_eq_transpose (k : WaveVec) (τ r : ℝ) (z : ℂ) :
    (diagDr r * greenIntegralMatrix k τ z - 1).det =
      (greenIntegralMatrix k τ z * diagDr r - 1).det := by
  have htr : (diagDr r * greenIntegralMatrix k τ z - 1).transpose =
      greenIntegralMatrix k τ z * diagDr r - 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one,
      greenIntegralMatrix_transpose, diagDr_def, Matrix.diagonal_transpose]
  rw [← Matrix.det_transpose, htr]

private lemma det_one_sub_green_mul_diagDr (k : WaveVec) (τ r : ℝ) (z : ℂ) :
    (1 - greenIntegralMatrix k τ z * diagDr r).det =
      (diagDr r * greenIntegralMatrix k τ z - 1).det := by
  rw [show (1 - greenIntegralMatrix k τ z * diagDr r : Matrix (Fin 8) (Fin 8) ℂ) =
      -(greenIntegralMatrix k τ z * diagDr r - 1) from by abel,
    Matrix.det_neg, Fintype.card_fin]
  norm_num
  exact (det_diagDr_mul_green_sub_one_eq_transpose k τ r z).symm

private lemma mem_pointSpectrum_auxStreamCollOp_of_det_eq_zero {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ)
    (k : WaveVec) {z : ℂ} (hz : z.re ≠ 0)
    (hdet : (diagDr r * greenIntegralMatrix k τ z - 1).det = 0) :
    z ∈ (auxStreamCollOp τ r k).pointSpectrum := by
  set A := (Complex.I * (τ : ℂ)) • streamOp k
  set R_S := -(A.resolvent z)
  set G := greenIntegralMatrix k τ z
  set D := diagDr r
  have hA : z ∈ A.resolventSet := mem_resolventSet_I_mul_tau_smul_streamOp hτ k hz
  have hRA := LinearPMap.isResolventAt_resolvent hA
  have hGS : greenS k τ z = G := greenS_eq_greenIntegralMatrix hτ k hz
  have hdet' : (G * D - 1).det = 0 := by
    rwa [← det_diagDr_mul_green_sub_one_eq_transpose]
  obtain ⟨c, hc0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet'
  have hGDc : ∀ m : Fin 8, ((G * D) *ᵥ c) m = c m := fun m ↦ by
    have hm := congr_fun hker m
    simpa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] using hm
  set y : VelHilbert := ∑ j : Fin 8, (D j j * c j) • shakhovBasis j
  set f : VelHilbert := R_S y
  have hfA : f ∈ A.domain := by
    change -(A.resolvent z y) ∈ A.domain
    exact Submodule.neg_mem A.domain (hRA.mem_domain y)
  have hfB : f ∈ (auxStreamCollOp τ r k).domain := by
    rw [auxStreamCollOp_domain]
    exact hfA
  have hcoeff : ∀ m : Fin 8, shakhovCoeff f m = c m := fun m ↦ by
    rw [shakhovCoeff_def]
    change ⟪shakhovBasis m, R_S (∑ j : Fin 8, (D j j * c j) • shakhovBasis j)⟫_ℂ = c m
    rw [map_sum, inner_sum]
    calc ∑ j : Fin 8, ⟪shakhovBasis m, R_S ((D j j * c j) • shakhovBasis j)⟫_ℂ
        = ∑ j : Fin 8, (D j j * c j) * greenS k τ z j m := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_smul, inner_smul_right]
            dsimp only [R_S, A]
            rw [neg_apply, ← greenS_apply]
      _ = ∑ j : Fin 8, (G * D) m j * c j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hGS, Matrix.mul_apply,
              Finset.sum_eq_single j
                (fun l _ hlj ↦ by dsimp only [D]; rw [diagDr_apply_of_ne r hlj, mul_zero])
                (by simp)]
            have hsym : G j m = G m j := by
              dsimp only [G]
              conv_lhs => rw [← greenIntegralMatrix_transpose k τ z, Matrix.transpose_apply]
            rw [hsym]
            ring
      _ = ((G * D) *ᵥ c) m := rfl
      _ = c m := hGDc m
  have hf_ne : f ≠ 0 := by
    intro hf0
    apply hc0
    ext m
    rw [← hcoeff m, hf0, shakhovCoeff_def, inner_zero_right, Pi.zero_apply]
  refine (LinearPMap.mem_pointSpectrum_iff _).mpr ⟨⟨f, hfB⟩, hf_ne, ?_⟩
  have hBf : shakhovB r f = y := by
    rw [shakhovB_apply_eq_sum_diagDr]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff j]
  have hAf : A ⟨f, hfA⟩ - z • f = y := by
    have h1 := hRA.smul_sub_apply y
    have hsub : (⟨f, hfA⟩ : A.domain) = -⟨A.resolvent z y, hRA.mem_domain y⟩ := Subtype.ext rfl
    rw [hsub, A.map_neg]
    change -(A ⟨A.resolvent z y, hRA.mem_domain y⟩) - z • (-(A.resolvent z y)) = y
    rw [smul_neg, sub_neg_eq_add, add_comm]
    simpa only [sub_eq_add_neg] using h1
  have haux : auxStreamCollOp τ r k ⟨f, hfB⟩ = A ⟨f, hfA⟩ - shakhovB r f := by
    simpa only [A, LinearPMap.smul_apply] using auxStreamCollOp_apply τ r k ⟨f, hfB⟩
  rw [haux, hBf, ← hAf]
  abel

private lemma mem_resolventSet_auxStreamCollOp_of_det_ne_zero {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ)
    (k : WaveVec) {z : ℂ} (hz : z.re ≠ 0)
    (hdet : (diagDr r * greenIntegralMatrix k τ z - 1).det ≠ 0) :
    z ∈ (auxStreamCollOp τ r k).resolventSet := by
  set A := (Complex.I * (τ : ℂ)) • streamOp k
  set R_S := -(A.resolvent z)
  set G := greenIntegralMatrix k τ z
  set D := diagDr r
  have hA : z ∈ A.resolventSet := mem_resolventSet_I_mul_tau_smul_streamOp hτ k hz
  have hRA := LinearPMap.isResolventAt_resolvent hA
  have hGS : greenS k τ z = G := greenS_eq_greenIntegralMatrix hτ k hz
  have hdet1 : IsUnit (1 - G * D).det := isUnit_iff_ne_zero.mpr <| by
    rw [det_one_sub_green_mul_diagDr]; exact hdet
  set M : Matrix (Fin 8) (Fin 8) ℂ := (1 - G * D)⁻¹
  have hleftM : (1 - G * D) * M = 1 := Matrix.mul_nonsing_inv _ hdet1
  have hrightM : M * (1 - G * D) = 1 := Matrix.nonsing_inv_mul _ hdet1
  have hGDM : 1 + (G * D) * M = M := by
    have h := hleftM
    rw [Matrix.sub_mul, Matrix.one_mul] at h
    calc 1 + G * D * M = (M - G * D * M) + G * D * M := by rw [h]
      _ = M := sub_add_cancel _ _
  have hGD_entry : ∀ m j : Fin 8, (G * D) m j = G j m * D j j := fun m j ↦ by
    rw [Matrix.mul_apply,
      Finset.sum_eq_single j
        (fun l _ hlj ↦ by dsimp only [D]; rw [diagDr_apply_of_ne r hlj, mul_zero])
        (by simp)]
    have hsym : G m j = G j m := by
      dsimp only [G]
      conv_lhs => rw [← greenIntegralMatrix_transpose k τ z, Matrix.transpose_apply]
    rw [hsym]
  let R_B : VelHilbert →L[ℂ] VelHilbert :=
    A.resolvent z +
      ∑ j : Fin 8, ∑ l : Fin 8,
        (D j j * M j l) •
          ((innerSL ℂ (shakhovBasis l)).comp (A.resolvent z)).smulRight (R_S (shakhovBasis j))
  have hRB_apply : ∀ y : VelHilbert,
      R_B y = A.resolvent z y +
        ∑ j : Fin 8, (D j j * (M *ᵥ fun l ↦ ⟪shakhovBasis l, A.resolvent z y⟫_ℂ) j) •
          R_S (shakhovBasis j) := fun y ↦ by
    simp only [R_B, add_apply, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ ↦ by rw [smul_smul]; ring_nf
  have hRB_dom : ∀ y : VelHilbert, R_B y ∈ (auxStreamCollOp τ r k).domain := fun y ↦ by
    rw [auxStreamCollOp_domain, hRB_apply y]
    refine Submodule.add_mem _ (hRA.mem_domain y) (Submodule.sum_mem _ fun j _ ↦ ?_)
    exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (hRA.mem_domain (shakhovBasis j)))
  refine LinearPMap.IsResolventAt.mem_resolventSet (R := R_B) ⟨hRB_dom, fun y ↦ ?_, fun x ↦ ?_⟩
  · set b : Fin 8 → ℂ := fun l ↦ ⟪shakhovBasis l, A.resolvent z y⟫_ℂ
    have hcoeff : ∀ m : Fin 8, shakhovCoeff (R_B y) m = (M *ᵥ b) m := fun m ↦ by
      rw [shakhovCoeff_def, hRB_apply y, inner_add_right, inner_sum]
      calc b m + ∑ j : Fin 8, ⟪shakhovBasis m, (D j j * (M *ᵥ b) j) • R_S (shakhovBasis j)⟫_ℂ
          = b m + ∑ j : Fin 8, (G * D) m j * (M *ᵥ b) j := by
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [inner_smul_right]
              have hGS_jm : ⟪shakhovBasis m, R_S (shakhovBasis j)⟫_ℂ = G j m := by
                dsimp only [R_S, A]
                rw [neg_apply, ← hGS, greenS_apply]
              rw [hGS_jm, hGD_entry m j]
              ring
        _ = ((1 + G * D * M) *ᵥ b) m := by
              rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]; rfl
        _ = (M *ᵥ b) m := by rw [hGDM]
    have hBRB : shakhovB r (R_B y) = ∑ j : Fin 8, (D j j * (M *ᵥ b) j) • shakhovBasis j := by
      rw [shakhovB_apply_eq_sum_diagDr]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff j]
    have hA_RBy : A ⟨R_B y, le_of_eq (auxStreamCollOp_domain τ r k) (hRB_dom y)⟩ =
        A ⟨A.resolvent z y, hRA.mem_domain y⟩ +
          ∑ j : Fin 8, (D j j * (M *ᵥ b) j) •
            A ⟨R_S (shakhovBasis j), Submodule.neg_mem _ (hRA.mem_domain _)⟩ := by
      let u_dom : A.domain :=
        ⟨A.resolvent z y, hRA.mem_domain y⟩ +
          ∑ j : Fin 8, (D j j * (M *ᵥ b) j) •
            (⟨R_S (shakhovBasis j), Submodule.neg_mem _ (hRA.mem_domain _)⟩ : A.domain)
      have heq : (⟨R_B y, le_of_eq (auxStreamCollOp_domain τ r k) (hRB_dom y)⟩ : A.domain) =
          u_dom := by
        apply Subtype.ext
        dsimp only [u_dom, b]
        simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul, hRB_apply y]
      rw [heq]
      dsimp only [u_dom]
      change A.toFun (_ + _) = A.toFun _ + _
      rw [map_add]
      congr 1
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact map_smul A.toFun _ _
    have hRS_shift : ∀ j : Fin 8,
        z • R_S (shakhovBasis j) -
            A ⟨R_S (shakhovBasis j), Submodule.neg_mem _ (hRA.mem_domain _)⟩ =
          -shakhovBasis j := fun j ↦ by
      have hsub : (⟨R_S (shakhovBasis j), Submodule.neg_mem _ (hRA.mem_domain _)⟩ : A.domain) =
          -⟨A.resolvent z (shakhovBasis j), hRA.mem_domain _⟩ := Subtype.ext rfl
      rw [hsub, A.map_neg]
      change z • (-(A.resolvent z (shakhovBasis j))) -
        (-(A ⟨A.resolvent z (shakhovBasis j), hRA.mem_domain _⟩)) = -shakhovBasis j
      rw [smul_neg, sub_neg_eq_add,
        show -(z • A.resolvent z (shakhovBasis j)) +
            A ⟨A.resolvent z (shakhovBasis j), hRA.mem_domain _⟩ =
          -(z • A.resolvent z (shakhovBasis j) -
            A ⟨A.resolvent z (shakhovBasis j), hRA.mem_domain _⟩) from by abel,
        hRA.smul_sub_apply]
    have haux : auxStreamCollOp τ r k ⟨R_B y, hRB_dom y⟩ =
        A ⟨R_B y, le_of_eq (auxStreamCollOp_domain τ r k) (hRB_dom y)⟩ - shakhovB r (R_B y) := by
      simpa only [A, LinearPMap.smul_apply] using auxStreamCollOp_apply τ r k ⟨R_B y, hRB_dom y⟩
    rw [haux, hA_RBy, hBRB, hRB_apply y, smul_add, Finset.smul_sum]
    have hsum_cancel :
        (∑ j : Fin 8, z • ((D j j * (M *ᵥ b) j) • R_S (shakhovBasis j))) -
          (∑ j : Fin 8, (D j j * (M *ᵥ b) j) •
            A ⟨R_S (shakhovBasis j), Submodule.neg_mem _ (hRA.mem_domain _)⟩) +
          (∑ j : Fin 8, (D j j * (M *ᵥ b) j) • shakhovBasis j) = 0 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [smul_comm z, ← smul_sub, hRS_shift j, smul_neg, neg_add_cancel]
    calc (z • A.resolvent z y + ∑ j : Fin 8, z • ((D j j * (M *ᵥ b) j) • R_S (shakhovBasis j))) -
          (A ⟨A.resolvent z y, hRA.mem_domain y⟩ +
            ∑ j : Fin 8, (D j j * (M *ᵥ b) j) •
              A ⟨R_S (shakhovBasis j), Submodule.neg_mem _ (hRA.mem_domain _)⟩ -
            ∑ j : Fin 8, (D j j * (M *ᵥ b) j) • shakhovBasis j)
        = (z • A.resolvent z y - A ⟨A.resolvent z y, hRA.mem_domain y⟩) +
            ((∑ j : Fin 8, z • ((D j j * (M *ᵥ b) j) • R_S (shakhovBasis j))) -
              (∑ j : Fin 8, (D j j * (M *ᵥ b) j) •
                A ⟨R_S (shakhovBasis j), Submodule.neg_mem _ (hRA.mem_domain _)⟩) +
              (∑ j : Fin 8, (D j j * (M *ᵥ b) j) • shakhovBasis j)) := by abel
      _ = y + 0 := by rw [hRA.smul_sub_apply y, hsum_cancel]
      _ = y := add_zero y
  · set hxA : (x : VelHilbert) ∈ A.domain := le_of_eq (auxStreamCollOp_domain τ r k) x.2
    have haux : auxStreamCollOp τ r k x = A ⟨x.1, hxA⟩ - shakhovB r x.1 := by
      simpa only [A, LinearPMap.smul_apply] using auxStreamCollOp_apply τ r k x
    set y : VelHilbert := z • (x : VelHilbert) - auxStreamCollOp τ r k x
    have hy_eq : y = (z • (x : VelHilbert) - A ⟨x.1, hxA⟩) + shakhovB r x.1 := by
      rw [show y = z • (x : VelHilbert) - auxStreamCollOp τ r k x from rfl, haux]
      abel
    have hARy : A.resolvent z y =
        (x : VelHilbert) - ∑ j : Fin 8, (D j j * shakhovCoeff x.1 j) • R_S (shakhovBasis j) := by
      rw [hy_eq, map_add, hRA.apply_smul_sub ⟨x.1, hxA⟩, shakhovB_apply_eq_sum_diagDr, map_sum,
        sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, ← smul_neg]
      dsimp only [D, R_S]
      rw [neg_apply, neg_neg]
    have hMb : (M *ᵥ fun l ↦ ⟪shakhovBasis l, A.resolvent z y⟫_ℂ) = shakhovCoeff x.1 := by
      have hb_eq : (fun l ↦ ⟪shakhovBasis l, A.resolvent z y⟫_ℂ) =
          (1 - G * D) *ᵥ shakhovCoeff x.1 := by
        ext l
        rw [hARy, inner_sub_right, inner_sum, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          shakhovCoeff_def]
        congr 1
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_right]
        have hGS_jl : ⟪shakhovBasis l, R_S (shakhovBasis j)⟫_ℂ = G j l := by
          dsimp only [R_S, A]
          rw [neg_apply, ← hGS, greenS_apply]
        rw [hGS_jl, hGD_entry l j]
        ring
      rw [hb_eq, Matrix.mulVec_mulVec, hrightM, Matrix.one_mulVec]
    rw [hRB_apply y, hMb, hARy, sub_add_cancel]

/-- Exact Weinstein–Aronszajn characterization of the spectrum of `auxStreamCollOp τ r k` off the
imaginary axis. -/
theorem mem_spectrum_auxStreamCollOp_iff_det {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (k : WaveVec) {z : ℂ}
    (hz : z.re ≠ 0) :
    z ∈ (auxStreamCollOp τ r k).spectrum ↔
      (diagDr r * greenIntegralMatrix k τ z - 1).det = 0 := by
  constructor
  · intro hspec
    by_contra hne
    exact ((auxStreamCollOp τ r k).mem_spectrum_iff z).mp hspec
      (mem_resolventSet_auxStreamCollOp_of_det_ne_zero hτ r k hz hne)
  · intro hdet
    exact LinearPMap.pointSpectrum_subset_spectrum _
      (mem_pointSpectrum_auxStreamCollOp_of_det_eq_zero hτ r k hz hdet)

/-- Exact Weinstein–Aronszajn characterization of the point spectrum of `auxStreamCollOp τ r k`
off the imaginary axis. -/
theorem mem_pointSpectrum_auxStreamCollOp_iff_det {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (k : WaveVec)
    {z : ℂ} (hz : z.re ≠ 0) :
    z ∈ (auxStreamCollOp τ r k).pointSpectrum ↔
      (diagDr r * greenIntegralMatrix k τ z - 1).det = 0 := by
  constructor
  · intro hpt
    exact (mem_spectrum_auxStreamCollOp_iff_det hτ r k hz).mp
      (LinearPMap.pointSpectrum_subset_spectrum _ hpt)
  · exact mem_pointSpectrum_auxStreamCollOp_of_det_eq_zero hτ r k hz

/-- Off the imaginary axis, the spectrum and point spectrum of `auxStreamCollOp τ r k` coincide. -/
theorem mem_spectrum_auxStreamCollOp_iff_pointSpectrum {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (k : WaveVec)
    {z : ℂ} (hz : z.re ≠ 0) :
    z ∈ (auxStreamCollOp τ r k).spectrum ↔ z ∈ (auxStreamCollOp τ r k).pointSpectrum := by
  rw [mem_spectrum_auxStreamCollOp_iff_det hτ r k hz,
    mem_pointSpectrum_auxStreamCollOp_iff_det hτ r k hz]

private lemma neg_tau_mul_sub_one_re_ne_zero {τ : ℝ} (hτ : τ ≠ 0) {lam : ℂ}
    (hre : lam.re ≠ -(1 / τ)) :
    (-(τ : ℂ) * lam - 1).re ≠ 0 := by
  simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, neg_zero, zero_mul, sub_zero, Complex.one_re]
  intro h
  apply hre
  field_simp [hτ]
  linarith

/-- Off the essential line $\mathrm{Re}\,\lambda = -1/\tau$, the spectrum of `shakhovModeOp τ r k`
is precisely the zero locus of `spectralFunction k τ r`. -/
theorem mem_spectrum_shakhovModeOp_iff_spectralFunction {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (k : WaveVec)
    {lam : ℂ} (hre : lam.re ≠ -(1 / τ)) :
    lam ∈ (shakhovModeOp τ r k).spectrum ↔ spectralFunction k τ r lam = 0 := by
  rw [mem_spectrum_shakhovModeOp_iff_auxStreamCollOp hτ r k lam,
    mem_spectrum_auxStreamCollOp_iff_det hτ r k (neg_tau_mul_sub_one_re_ne_zero hτ hre),
    spectralFunction_def]

/-- Off the essential line $\mathrm{Re}\,\lambda = -1/\tau$, the point spectrum of
`shakhovModeOp τ r k` is precisely the zero locus of `spectralFunction k τ r`. -/
theorem mem_pointSpectrum_shakhovModeOp_iff_spectralFunction {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ)
    (k : WaveVec) {lam : ℂ} (hre : lam.re ≠ -(1 / τ)) :
    lam ∈ (shakhovModeOp τ r k).pointSpectrum ↔ spectralFunction k τ r lam = 0 := by
  rw [mem_pointSpectrum_shakhovModeOp_iff_auxStreamCollOp hτ r k lam,
    mem_pointSpectrum_auxStreamCollOp_iff_det hτ r k (neg_tau_mul_sub_one_re_ne_zero hτ hre),
    spectralFunction_def]

/-- Off the essential line $\mathrm{Re}\,\lambda = -1/\tau$, the spectrum and point spectrum of
`shakhovModeOp τ r k` coincide. -/
theorem mem_spectrum_shakhovModeOp_iff_pointSpectrum {τ : ℝ} (hτ : τ ≠ 0) (r : ℝ) (k : WaveVec)
    {lam : ℂ} (hre : lam.re ≠ -(1 / τ)) :
    lam ∈ (shakhovModeOp τ r k).spectrum ↔ lam ∈ (shakhovModeOp τ r k).pointSpectrum := by
  rw [mem_spectrum_shakhovModeOp_iff_spectralFunction hτ r k hre,
    mem_pointSpectrum_shakhovModeOp_iff_spectralFunction hτ r k hre]

end Papers.arxiv_2305_06612

end
