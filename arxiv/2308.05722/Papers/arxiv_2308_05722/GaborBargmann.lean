module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, "Arithmetic progressions and
   holomorphic phase retrieval", arXiv:2308.05722 (v2), https://arxiv.org/abs/2308.05722 (DOI:
   https://doi.org/10.1112/blms.13134). Original paper copyright (c) 2023-2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.ShortTimeFourier
public import Papers.arxiv_2308_05722.HolomorphicPhaseRetrieval

/-!
# Gabor Transform, Bargmann Transform, and Line Uniqueness (`arxiv-2308.05722`)

Formalizes Liehr's Gaussian window, Gabor transform, Bargmann transform, full-$L^2(\mathbb{R})$
Bargmann--Gabor correspondence, and rotated parallel-line Gabor phase retrieval from Section 1.2
and Section 3 of Lukas Liehr, *Arithmetic progressions and holomorphic phase retrieval*
(`main.tex`):

1. **Gaussian window, Gabor transform, and Bargmann transform**: Liehr's unnormalized Gaussian
   window `liehrGaussian` ($\varphi(t) = e^{-\pi t^2}$), $L^2$ window `liehrGaussianLp`, Gabor
   transform `gaborTransform`, symplectic Fourier covariance
   $|\mathcal{G}(\mathfrak{F}f)(\omega, -x)| = |\mathcal{G}f(x, \omega)|$, and Bargmann transform
   `bargmannTransform` ($\mathcal{B}$ as a `ContinuousLinearEquiv` onto
   `Complex.BargmannFockSpace Real.pi`), together with exponential containment
   $\mathcal{E}(\mathbb{C}) \subseteq \mathcal{B}(L^2(\mathbb{R}))$ and positive/negative
   membership witnesses on `bargmannSpace`.
2. **Bargmann--Gabor correspondence**: exact pointwise and modulus identities relating
   `gaborTransform` and `bargmannTransform` across $\mathbb{R}^2 \simeq \mathbb{C}$, injectivity
   of `gaborTransform`, and an entire quadratic-exponential non-membership witness for
   `bargmannSpace`.
3. **Rotated parallel-line Gabor phase retrieval**: characterization of
   `IsGaborPhaseRetrievalSet Set.univ (rot2D θ '' (Set.univ ×ˢ Λ))` via `¬ IsInArithProg Λ`,
   horizontal/vertical specializations, partial-line accumulation-point sufficiency, and active
   positive/negative witnesses.

## Main declarations

- Gaussian, Gabor & Bargmann (`Papers.arxiv_2308_05722`): `liehrGaussian`, `liehrGaussian_def`,
  `liehrGaussian_apply`, `liehrGaussianLp`, `liehrGaussianLp_def`, `fourier_liehrGaussian`,
  `fourierTransform_liehrGaussianLp`, `gaborTransform`, `gaborTransform_def`,
  `gaborTransform_apply`, `gaborTransform_eq_integral`, `continuous_gaborTransform`,
  `gaborTransform_fourierTransform`, `norm_gaborTransform_fourierTransform`, `bargmannTransform`,
  `bargmannTransform_def`, `bargmannTransform_apply`, `differentiable_bargmannTransform`,
  `bargmannSpace`, `bargmannSpace_def`, `mem_bargmannSpace_iff`,
  `expSystem_subset_bargmannSpace`, `instNontrivialBargmannSpace`,
  `not_mem_bargmannSpace_indicator`, `IsGaborPhaseRetrievalSet`, `isGaborPhaseRetrievalSet_def`,
  `isGaborPhaseRetrievalSet_iff`, `IsGaborPhaseRetrievalSet.anti`, `IsGaborPhaseRetrievalSet.mono`.
- Bargmann--Gabor Identities (`Papers.arxiv_2308_05722`):
  `gaborTransform_eq_exp_mul_bargmannTransform`,
  `norm_gaborTransform_eq_exp_mul_norm_bargmannTransform`, `norm_gaborTransform_eq_iff`,
  `gaborTransform_injective`, `isGaborPhaseRetrievalSet_iff_isPhaseRetrievalSet`,
  `not_mem_bargmannSpace_exp_pi_sq`.
- Rotated Parallel Lines (`Papers.arxiv_2308_05722`): `rot2D`, `rot2D_def`, `rot2D_apply`,
  `isGaborPhaseRetrievalSet_univ_rotatedLineSet_iff`, `isGaborPhaseRetrievalSet_rot2D_iff`,
  `isGaborPhaseRetrievalSet_univ_prod_iff`, `isGaborPhaseRetrievalSet_univ_prod_univ_iff`,
  `isGaborPhaseRetrievalSet_univ_univ`, `isGaborPhaseRetrievalSet_univ_rot2D_of_accPt`,
  `isGaborPhaseRetrievalSet_univ_prod_of_accPt`, `isGaborPhaseRetrievalSet_rot2D_zero_one_sqrt_two`,
  `not_isGaborPhaseRetrievalSet_rot2D_zero_one_two`.

## Source correspondence

From `main.tex`:
- Section 1.2 (`main.tex:121-131`): `liehrGaussian`, `gaborTransform`,
  `IsGaborPhaseRetrievalSet`, `rot2D`.
- Theorem `\ref{thm:gabor_impl}` (`main.tex:133-135`, proof `main.tex:459`):
  `isGaborPhaseRetrievalSet_rot2D_iff`, `isGaborPhaseRetrievalSet_univ_prod_iff`,
  `isGaborPhaseRetrievalSet_univ_prod_univ_iff`.
- Remark `\ref{rem:acc_point}` applied to Gabor transforms (`main.tex:377-391`, `main.tex:486`):
  `isGaborPhaseRetrievalSet_univ_rot2D_of_accPt`, `isGaborPhaseRetrievalSet_univ_prod_of_accPt`.
- Hardy-space symplectic remark (`main.tex:166`): `gaborTransform_fourierTransform`,
  `norm_gaborTransform_fourierTransform`.
- Section 3 (`main.tex:439-443`): `bargmannTransform`, `bargmannSpace`,
  `expSystem_subset_bargmannSpace`.
- Lemma `\ref{lma:GBLrelation}` first identity (`main.tex:445-450`):
  `gaborTransform_eq_exp_mul_bargmannTransform`,
  `norm_gaborTransform_eq_exp_mul_norm_bargmannTransform`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2308_05722

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate FourierTransform InnerProductSpace Pointwise

/-! ### 1. Liehr's Gaussian Window, Gabor Transform, and Bargmann Transform -/

section GaussianAndTransforms

/-- Liehr's unnormalized Gaussian window $\varphi(t) = e^{-\pi t^2}$ on $\mathbb{R}$. -/
def liehrGaussian (t : ℝ) : ℂ := Complex.exp (-((Real.pi * t ^ 2 : ℝ) : ℂ))

/-- Definitional equation for `liehrGaussian`. -/
lemma liehrGaussian_def (t : ℝ) :
    liehrGaussian t = Complex.exp (-((Real.pi * t ^ 2 : ℝ) : ℂ)) := rfl

/-- Pointwise evaluation formula for `liehrGaussian`. -/
@[simp, grind =]
lemma liehrGaussian_apply (t : ℝ) :
    liehrGaussian t = Complex.exp (-((Real.pi * t ^ 2 : ℝ) : ℂ)) := rfl

/-- Real-valued representation `liehrGaussian t = (Real.exp (-(Real.pi * t ^ 2)) : ℂ)`. -/
lemma liehrGaussian_eq_ofReal (t : ℝ) :
    liehrGaussian t = (Real.exp (-(Real.pi * t ^ 2)) : ℂ) := by
  rw [liehrGaussian_apply, ← Complex.ofReal_neg, Complex.ofReal_exp]

/-- Exact scaling relation between `liehrGaussian` and `Gabor.gaussianWindow`. -/
lemma liehrGaussian_eq_smul_gaussianWindow (t : ℝ) :
    liehrGaussian t = (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Gabor.gaussianWindow t := by
  rw [liehrGaussian_apply, Gabor.gaussianWindow_apply, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add zero_lt_two]; norm_num

/-- `liehrGaussian` is even: `liehrGaussian (-t) = liehrGaussian t`. -/
lemma liehrGaussian_neg (t : ℝ) : liehrGaussian (-t) = liehrGaussian t := by
  simp [liehrGaussian_apply]

/-- `liehrGaussian` is real-valued: `star (liehrGaussian t) = liehrGaussian t`. -/
lemma star_liehrGaussian (t : ℝ) : star (liehrGaussian t) = liehrGaussian t := by
  rw [liehrGaussian_eq_ofReal, Complex.star_def, Complex.conj_ofReal]

/-- Norm of `liehrGaussian t`. -/
lemma norm_liehrGaussian (t : ℝ) : ‖liehrGaussian t‖ = Real.exp (-(Real.pi * t ^ 2)) := by
  rw [liehrGaussian_eq_ofReal, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]

/-- `liehrGaussian` is everywhere nonzero. -/
lemma liehrGaussian_ne_zero (t : ℝ) : liehrGaussian t ≠ 0 := by
  rw [liehrGaussian_apply]; exact Complex.exp_ne_zero _

/-- Continuity of `liehrGaussian`. -/
@[fun_prop]
lemma continuous_liehrGaussian : Continuous liehrGaussian := by
  rw [show liehrGaussian = fun t : ℝ ↦ (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
      Gabor.gaussianWindow t from funext liehrGaussian_eq_smul_gaussianWindow]
  exact continuous_const.mul Gabor.continuous_gaussianWindow

/-- `liehrGaussian` is Lebesgue integrable on `ℝ`. -/
lemma integrable_liehrGaussian : Integrable liehrGaussian (volume : Measure ℝ) := by
  rw [show liehrGaussian = fun t : ℝ ↦ (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
      Gabor.gaussianWindow t from funext liehrGaussian_eq_smul_gaussianWindow]
  exact Gabor.integrable_gaussianWindow.const_mul _

/-- `liehrGaussian` belongs to `L²(ℝ, ℂ)`. -/
lemma memLp_two_liehrGaussian : MemLp liehrGaussian 2 (volume : Measure ℝ) := by
  rw [show liehrGaussian = fun t : ℝ ↦ (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
      Gabor.gaussianWindow t from funext liehrGaussian_eq_smul_gaussianWindow]
  exact Gabor.memLp_two_gaussianWindow.const_mul _

/-- `liehrGaussian` as an element of `L²(ℝ, ℂ)`. -/
def liehrGaussianLp : Lp ℂ 2 (volume : Measure ℝ) :=
  (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • Gabor.gaussianWindowLp

/-- Definitional equation for `liehrGaussianLp`. -/
lemma liehrGaussianLp_def :
    liehrGaussianLp = (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • Gabor.gaussianWindowLp := rfl

/-- Almost-everywhere agreement of `liehrGaussianLp` with `liehrGaussian`. -/
lemma coeFn_liehrGaussianLp : (⇑liehrGaussianLp : ℝ → ℂ) =ᵐ[volume] liehrGaussian := by
  filter_upwards [Lp.coeFn_smul (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) Gabor.gaussianWindowLp,
    Gabor.coeFn_gaussianWindowLp] with t hsmul hcoe
  rw [liehrGaussianLp_def, hsmul, Pi.smul_apply, smul_eq_mul, hcoe,
    liehrGaussian_eq_smul_gaussianWindow]

/-- Identification of `liehrGaussianLp` with `memLp_two_liehrGaussian.toLp liehrGaussian`. -/
lemma liehrGaussianLp_eq_toLp :
    liehrGaussianLp = memLp_two_liehrGaussian.toLp liehrGaussian :=
  Lp.ext (coeFn_liehrGaussianLp.trans memLp_two_liehrGaussian.coeFn_toLp.symm)

/-- Exact `L²` norm of `liehrGaussianLp`: `‖liehrGaussianLp‖ = 2 ^ (-(1 / 4 : ℝ))`. -/
@[simp]
lemma norm_liehrGaussianLp : ‖liehrGaussianLp‖ = (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  rw [liehrGaussianLp_def, norm_smul, Gabor.norm_gaussianWindowLp, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]

/-- Nonvanishing witness: `liehrGaussianLp ≠ 0`. -/
lemma liehrGaussianLp_ne_zero : liehrGaussianLp ≠ 0 := by
  intro h; have hnorm := norm_liehrGaussianLp; rw [h, norm_zero] at hnorm
  exact (Real.rpow_pos_of_pos zero_lt_two _).ne hnorm

/-- Pointwise Fourier invariance of `liehrGaussian`: `𝓕 liehrGaussian ξ = liehrGaussian ξ`. -/
theorem fourier_liehrGaussian (ξ : ℝ) : 𝓕 liehrGaussian ξ = liehrGaussian ξ := by
  have hfun : liehrGaussian =
      fun t : ℝ ↦ (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Gabor.gaussianWindow t :=
    funext liehrGaussian_eq_smul_gaussianWindow
  rw [hfun, show 𝓕 (fun t : ℝ ↦ (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
      Gabor.gaussianWindow t) ξ =
      (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * 𝓕 Gabor.gaussianWindow ξ from by
        simp only [Real.fourier_eq', ← integral_const_mul]
        exact integral_congr_ae (.of_forall fun t ↦ by ring),
    Gabor.fourier_gaussianWindow]

private lemma fourierTransform_gaussianWindowLp :
    MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ Gabor.gaussianWindowLp = Gabor.gaussianWindowLp := by
  apply Lp.ext; rw [Gabor.gaussianWindowLp_def]
  have h1 : (⇑(MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ
      (Gabor.memLp_two_gaussianWindow.toLp Gabor.gaussianWindow)) : ℝ → ℂ) =ᵐ[volume]
      𝓕 Gabor.gaussianWindow :=
    Gabor.integrable_gaussianWindow.coeFn_fourier_toLp Gabor.memLp_two_gaussianWindow
  filter_upwards [h1, Gabor.memLp_two_gaussianWindow.coeFn_toLp] with ξ hξ1 hξ2
  rw [hξ1, hξ2, Gabor.fourier_gaussianWindow]

/-- `L²` Fourier invariance of `liehrGaussianLp`. -/
@[simp]
theorem fourierTransform_liehrGaussianLp :
    MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ liehrGaussianLp = liehrGaussianLp := by
  rw [liehrGaussianLp_def, map_smul, fourierTransform_gaussianWindowLp]

/-- The Gabor transform $\mathcal{G}f(x, \omega) = V_\varphi f(x, \omega)$ with respect to
Liehr's Gaussian window $\varphi(t) = e^{-\pi t^2}$. -/
def gaborTransform (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) : ℂ :=
  Gabor.stft liehrGaussianLp f x ω

/-- Definitional equation for `gaborTransform`. -/
lemma gaborTransform_def (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    gaborTransform f x ω = Gabor.stft liehrGaussianLp f x ω := rfl

/-- Evaluation formula for `gaborTransform`. -/
@[simp, grind =]
lemma gaborTransform_apply (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    gaborTransform f x ω = Gabor.stft liehrGaussianLp f x ω := rfl

/-- Exact scaling relation between `gaborTransform` and the normalized Gaussian STFT. -/
lemma gaborTransform_eq_smul_stft (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    gaborTransform f x ω =
      (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Gabor.stft Gabor.gaussianWindowLp f x ω := by
  rw [gaborTransform_apply, liehrGaussianLp_def, Gabor.stft_smul_left,
    Complex.star_def, Complex.conj_ofReal]

/-- Integral representation of `gaborTransform`. -/
theorem gaborTransform_eq_integral (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    gaborTransform f x ω = ∫ t : ℝ, (f : ℝ → ℂ) t * liehrGaussian (t - x) *
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (ω : ℂ)) := by
  rw [gaborTransform_apply, Gabor.stft_eq_integral]
  have hsub : (fun t : ℝ ↦ (liehrGaussianLp : ℝ → ℂ) (t - x)) =ᵐ[volume]
      fun t : ℝ ↦ liehrGaussian (t - x) :=
    (measurePreserving_sub_right (volume : Measure ℝ) x).quasiMeasurePreserving.ae_eq_comp
      coeFn_liehrGaussianLp
  refine integral_congr_ae ?_; filter_upwards [hsub] with t ht; rw [ht, star_liehrGaussian]

/-- `gaborTransform` vanishes at the zero signal. -/
lemma gaborTransform_zero (x ω : ℝ) :
    gaborTransform (0 : Lp ℂ 2 (volume : Measure ℝ)) x ω = 0 := by
  rw [gaborTransform_apply, Gabor.stft_zero_right]

/-- Additivity of `gaborTransform`. -/
lemma gaborTransform_add (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    gaborTransform (f₁ + f₂) x ω = gaborTransform f₁ x ω + gaborTransform f₂ x ω := by
  rw [gaborTransform_apply, gaborTransform_apply, gaborTransform_apply, Gabor.stft_add_right]

/-- Complex homogeneity of `gaborTransform`. -/
lemma gaborTransform_smul (c : ℂ) (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    gaborTransform (c • f) x ω = c * gaborTransform f x ω := by
  rw [gaborTransform_apply, gaborTransform_apply, Gabor.stft_smul_right]

/-- Subtractivity of `gaborTransform`. -/
lemma gaborTransform_sub (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    gaborTransform (f₁ - f₂) x ω = gaborTransform f₁ x ω - gaborTransform f₂ x ω := by
  rw [gaborTransform_apply, gaborTransform_apply, gaborTransform_apply, Gabor.stft_sub_right]

/-- Joint continuity of `(x, ω) ↦ gaborTransform f x ω` on `ℝ × ℝ`. -/
@[fun_prop]
lemma continuous_gaborTransform (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Continuous (fun p : ℝ × ℝ ↦ gaborTransform f p.1 p.2) := by
  simpa only [gaborTransform_def] using Gabor.continuous_stft liehrGaussianLp f

/-- Phase-equivalent `L²` signals have equal Gabor-transform moduli everywhere. -/
lemma norm_gaborTransform_of_lpPhaseEquiv {f h : Lp ℂ 2 (volume : Measure ℝ)}
    (hfh : Gabor.LpPhaseEquiv f h) (x ω : ℝ) :
    ‖gaborTransform f x ω‖ = ‖gaborTransform h x ω‖ :=
  Gabor.norm_stft_of_lpPhaseEquiv liehrGaussianLp hfh x ω

/-- Symplectic Fourier identity for the Gabor transform:
`gaborTransform (𝓕 f) ω (-x) = exp (2π i x ω) * gaborTransform f x ω`. -/
theorem gaborTransform_fourierTransform (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    gaborTransform (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ f) ω (-x) =
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) * gaborTransform f x ω := by
  rw [gaborTransform_apply, gaborTransform_apply, Gabor.stft_apply, Gabor.stft_apply]
  have htf := Gabor.fourierTransform_timeFreqShiftLp x ω liehrGaussianLp
  rw [fourierTransform_liehrGaussianLp] at htf
  have htf' : Gabor.timeFreqShiftLp ω (-x) liehrGaussianLp =
      Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) •
        MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ (Gabor.timeFreqShiftLp x ω liehrGaussianLp) := by
    rw [htf, smul_smul, ← Complex.exp_add]
    have h0 : -2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ) +
        2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul]
  have hstar : star (Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [htf', inner_smul_left, starRingEnd_apply, hstar,
    (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map]

/-- Symplectic Fourier modulus invariance for the Gabor transform:
`‖gaborTransform (𝓕 f) ω (-x)‖ = ‖gaborTransform f x ω‖`. -/
theorem norm_gaborTransform_fourierTransform (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    ‖gaborTransform (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ f) ω (-x)‖ =
      ‖gaborTransform f x ω‖ := by
  rw [gaborTransform_fourierTransform, norm_mul]
  have hnorm1 : ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ))‖ = 1 := by
    rw [show 2 * Real.pi * Complex.I * (x : ℂ) * (ω : ℂ) =
        ((2 * Real.pi * x * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hnorm1, one_mul]

private lemma two_neg_quarter_mul_quarter :
    (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add zero_lt_two]; norm_num

private lemma two_quarter_mul_neg_quarter :
    (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add zero_lt_two]; norm_num

/-- Liehr's Bargmann transform $\mathcal{B} : L^2(\mathbb{R}) \simeqL[\mathbb{C}]
\mathcal{B}_{\pi}$ onto `Complex.BargmannFockSpace Real.pi`, defined by
$\mathcal{B}f = 2^{-1/4} \mathcal{B}_\pi f$. -/
def bargmannTransform :
    Lp ℂ 2 (volume : Measure ℝ) ≃L[ℂ] Complex.BargmannFockSpace Real.pi where
  toFun f := (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • Gabor.bargmannTransformPi f
  invFun g := Gabor.bargmannTransformPi.symm ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) • g)
  map_add' f₁ f₂ := by rw [map_add, smul_add]
  map_smul' c f := by rw [map_smul, smul_comm]; rfl
  left_inv f := by
    dsimp only; rw [smul_smul, two_quarter_mul_neg_quarter, one_smul,
      LinearIsometryEquiv.symm_apply_apply]
  right_inv g := by
    dsimp only; rw [LinearIsometryEquiv.apply_symm_apply, smul_smul,
      two_neg_quarter_mul_quarter, one_smul]
  continuous_toFun :=
    (continuous_const_smul (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ)).comp
      Gabor.bargmannTransformPi.continuous
  continuous_invFun := Gabor.bargmannTransformPi.symm.continuous.comp
    (continuous_const_smul (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ))

/-- Definitional equation for `bargmannTransform`. -/
lemma bargmannTransform_def (f : Lp ℂ 2 (volume : Measure ℝ)) :
    bargmannTransform f = (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • Gabor.bargmannTransformPi f :=
  rfl

/-- Pointwise evaluation relation between `bargmannTransform` and `Gabor.bargmannTransformPi`. -/
lemma bargmannTransform_eq_smul_bargmannTransformPi (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    (bargmannTransform f : ℂ → ℂ) z =
      (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Gabor.bargmannTransformPi f z := by
  rw [bargmannTransform_def, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Pointwise integral formula for Liehr's Bargmann transform:
`bargmannTransform f z = ∫ t, f t * exp (2π t z - π t² - (π / 2) z²) dt`. -/
theorem bargmannTransform_apply (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    (bargmannTransform f : ℂ → ℂ) z =
      ∫ t : ℝ, (f : ℝ → ℂ) t * Complex.exp (2 * Real.pi * (t : ℂ) * z -
        Real.pi * (t : ℂ) ^ 2 - (Real.pi / 2 : ℂ) * z ^ 2) := by
  rw [bargmannTransform_eq_smul_bargmannTransformPi, Gabor.bargmannTransformPi_apply, ← mul_assoc,
    two_neg_quarter_mul_quarter, one_mul]

/-- Every `bargmannTransform f` is an entire function on `ℂ`. -/
@[fun_prop]
theorem differentiable_bargmannTransform (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Differentiable ℂ (bargmannTransform f : ℂ → ℂ) :=
  (bargmannTransform f).differentiable

/-- Injectivity of `f ↦ (bargmannTransform f : ℂ → ℂ)` into `ℂ → ℂ`. -/
theorem bargmannTransform_coe_injective :
    Function.Injective (fun f : Lp ℂ 2 (volume : Measure ℝ) ↦ (bargmannTransform f : ℂ → ℂ)) :=
  fun _ _ h ↦ bargmannTransform.injective
    (RKHS.coeCLM_injective (𝕜 := ℂ) (H := Complex.BargmannFockSpace Real.pi) (X := ℂ) h)

/-- The Bargmann--Fock range subspace
$\mathcal{B}(L^2(\mathbb{R})) \subseteq (\mathbb{C} \to \mathbb{C})$. -/
def bargmannSpace : Submodule ℂ (ℂ → ℂ) where
  carrier := Set.range (fun f : Lp ℂ 2 (volume : Measure ℝ) ↦ (bargmannTransform f : ℂ → ℂ))
  zero_mem' := ⟨0, by ext z; simp [map_zero, RKHS.coe_zero]⟩
  add_mem' := by rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f + g, by ext z; simp [map_add, RKHS.coe_add]⟩
  smul_mem' := by rintro c _ ⟨f, rfl⟩; exact ⟨c • f, by ext z; simp [map_smul, RKHS.coe_smul]⟩

/-- Definitional equation for `bargmannSpace`. -/
lemma bargmannSpace_def :
    (bargmannSpace : Set (ℂ → ℂ)) =
      Set.range (fun f : Lp ℂ 2 (volume : Measure ℝ) ↦ (bargmannTransform f : ℂ → ℂ)) := rfl

/-- Membership characterization for `bargmannSpace`. -/
@[simp, grind =]
lemma mem_bargmannSpace_iff {F : ℂ → ℂ} :
    F ∈ bargmannSpace ↔ ∃ f : Lp ℂ 2 (volume : Measure ℝ), (bargmannTransform f : ℂ → ℂ) = F :=
  Iff.rfl

/-- Every element of `bargmannSpace` is an entire function on `ℂ`. -/
lemma differentiable_of_mem_bargmannSpace {F : ℂ → ℂ} (hF : F ∈ bargmannSpace) :
    Differentiable ℂ F := by
  obtain ⟨f, rfl⟩ := mem_bargmannSpace_iff.mp hF; exact differentiable_bargmannTransform f

/-- Every complex exponential $z \mapsto e^{\xi z}$ ($\xi \in \mathbb{C}$) belongs to
`bargmannSpace` ($\mathcal{E}(\mathbb{C}) \subseteq \mathcal{B}(L^2(\mathbb{R}))$). -/
theorem expSystem_subset_bargmannSpace :
    expSystem Set.univ ⊆ (bargmannSpace : Set (ℂ → ℂ)) := by
  intro F hF
  obtain ⟨ξ, -, rfl⟩ := mem_expSystem_iff.mp hF
  let g : Complex.BargmannFockSpace Real.pi := Complex.fockKernel Real.pi (star (ξ / (Real.pi : ℂ)))
  refine mem_bargmannSpace_iff.mpr ⟨bargmannTransform.symm g, funext fun z ↦ ?_⟩
  rw [bargmannTransform.apply_symm_apply]
  simp only [g, Complex.fockKernel_apply, starRingEnd_apply, star_star]
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]

/-- `bargmannSpace` is nontrivial (witness: the constant entire function `1`). -/
instance instNontrivialBargmannSpace : Nontrivial bargmannSpace := by
  have hmem : (fun _ : ℂ ↦ (1 : ℂ)) ∈ bargmannSpace :=
    expSystem_subset_bargmannSpace (mem_expSystem_iff.mpr ⟨0, trivial, funext fun z ↦ by simp⟩)
  refine ⟨⟨⟨fun _ ↦ 1, hmem⟩, 0, fun hzero ↦ ?_⟩⟩
  exact one_ne_zero (congrFun (congrArg Subtype.val hzero) 0)

/-- Negative witness for `bargmannSpace`: the point indicator at `0` is not in `bargmannSpace`. -/
theorem not_mem_bargmannSpace_indicator :
    (fun z : ℂ ↦ if z = 0 then (1 : ℂ) else 0) ∉ bargmannSpace := by
  intro hmem
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (differentiable_of_mem_bargmannSpace hmem).continuous.continuousAt 1 zero_lt_one
  have hd : dist ((δ / 2 : ℝ) : ℂ) 0 < δ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (half_pos hδ).le]
    exact half_lt_self hδ
  have hlt := hball hd
  have hne : ((δ / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hδ).ne'
  simp only [hne, ↓reduceIte, dist_zero_left, norm_one, lt_self_iff_false] at hlt

/-- Phase equivalence of `f, h : L²(ℝ, ℂ)` is equivalent to phase equivalence of their Bargmann
transforms `bargmannTransform f` and `bargmannTransform h`. -/
theorem lpPhaseEquiv_iff_phaseEquiv_bargmannTransform (f h : Lp ℂ 2 (volume : Measure ℝ)) :
    Gabor.LpPhaseEquiv f h ↔
      Gabor.PhaseEquiv (bargmannTransform f : ℂ → ℂ) (bargmannTransform h : ℂ → ℂ) := by
  let Q : Lp ℂ 2 (volume : Measure ℝ) →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := fun g ↦ (bargmannTransform g : ℂ → ℂ)
      map_add' := fun g₁ g₂ ↦ by ext z; simp [map_add, RKHS.coe_add]
      map_smul' := fun c g ↦ by ext z; simp [map_smul, RKHS.coe_smul] }
  exact lpPhaseEquiv_iff_phaseEquiv_linearMap (Q := Q) bargmannTransform_coe_injective

/-- A subset `U ⊆ ℝ × ℝ` is a *uniqueness set for the Gabor phase retrieval problem* in
`X ⊆ L²(ℝ, ℂ)` if any `f, h ∈ X` satisfying `‖gaborTransform f x ω‖ = ‖gaborTransform h x ω‖`
for all `(x, ω) ∈ U` are globally phase-equivalent (`Gabor.LpPhaseEquiv f h`). -/
def IsGaborPhaseRetrievalSet (X : Set (Lp ℂ 2 (volume : Measure ℝ))) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ f ∈ X, ∀ h ∈ X, (∀ p ∈ U, ‖gaborTransform f p.1 p.2‖ = ‖gaborTransform h p.1 p.2‖) →
    Gabor.LpPhaseEquiv f h

/-- Definitional unfolding of `IsGaborPhaseRetrievalSet`. -/
lemma isGaborPhaseRetrievalSet_def (X : Set (Lp ℂ 2 (volume : Measure ℝ))) (U : Set (ℝ × ℝ)) :
    IsGaborPhaseRetrievalSet X U =
      (∀ f ∈ X, ∀ h ∈ X,
        (∀ p ∈ U, ‖gaborTransform f p.1 p.2‖ = ‖gaborTransform h p.1 p.2‖) →
        Gabor.LpPhaseEquiv f h) := rfl

/-- Characterization of `IsGaborPhaseRetrievalSet`. -/
@[simp, grind =]
lemma isGaborPhaseRetrievalSet_iff {X : Set (Lp ℂ 2 (volume : Measure ℝ))} {U : Set (ℝ × ℝ)} :
    IsGaborPhaseRetrievalSet X U ↔
      ∀ f ∈ X, ∀ h ∈ X,
        (∀ p ∈ U, ‖gaborTransform f p.1 p.2‖ = ‖gaborTransform h p.1 p.2‖) →
        Gabor.LpPhaseEquiv f h := Iff.rfl

/-- Antitonicity of `IsGaborPhaseRetrievalSet` in the signal family `X`. -/
lemma IsGaborPhaseRetrievalSet.anti {X₁ X₂ : Set (Lp ℂ 2 (volume : Measure ℝ))} {U : Set (ℝ × ℝ)}
    (h : IsGaborPhaseRetrievalSet X₂ U) (hsub : X₁ ⊆ X₂) : IsGaborPhaseRetrievalSet X₁ U :=
  fun _ hf _ hh hnorm ↦ h _ (hsub hf) _ (hsub hh) hnorm

/-- Monotonicity of `IsGaborPhaseRetrievalSet` in the sampling set `U`. -/
lemma IsGaborPhaseRetrievalSet.mono {X : Set (Lp ℂ 2 (volume : Measure ℝ))} {U₁ U₂ : Set (ℝ × ℝ)}
    (h : IsGaborPhaseRetrievalSet X U₁) (hsub : U₁ ⊆ U₂) : IsGaborPhaseRetrievalSet X U₂ :=
  fun f hf h' hh' hnorm ↦ h f hf h' hh' fun p hp ↦ hnorm p (hsub hp)

end GaussianAndTransforms

/-! ### 2. Bargmann--Gabor Correspondence -/

section GBLRelation

/-- Full-$L^2(\mathbb{R})$ Bargmann--Gabor identity: for every `f ∈ L²(ℝ, ℂ)` and `z : ℂ`,
`gaborTransform f z.re (-z.im) = exp (π i Re(z) Im(z) - (π / 2) ‖z‖²) * bargmannTransform f z`. -/
theorem gaborTransform_eq_exp_mul_bargmannTransform (f : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    gaborTransform f z.re (-z.im) =
      Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
        (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)) * (bargmannTransform f : ℂ → ℂ) z := by
  have hstft := Gabor.stft_gaussianWindowLp_mul_bargmannEta f z
  have heta : Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
      (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)) * Gabor.bargmannEta z = 1 := by
    rw [Gabor.bargmannEta_apply, ← Complex.exp_add]
    have h0 : Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
        (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ) +
        (-Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) +
          (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)) = 0 := by ring
    rw [h0, Complex.exp_zero]
  rw [gaborTransform_eq_smul_stft, bargmannTransform_eq_smul_bargmannTransformPi, ← hstft]
  calc (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * Gabor.stft Gabor.gaussianWindowLp f z.re (-z.im)
      = (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
          (Gabor.stft Gabor.gaussianWindowLp f z.re (-z.im) *
            (Complex.exp (Real.pi * Complex.I * (z.re : ℂ) * (z.im : ℂ) -
              (Real.pi / 2 : ℂ) * (‖z‖ ^ 2 : ℂ)) * Gabor.bargmannEta z)) := by rw [heta, mul_one]
    _ = _ := by ring

/-- Exact modulus relation between `gaborTransform` and `bargmannTransform`:
`‖gaborTransform f x ω‖ = exp (-(π / 2) * (x² + ω²)) * ‖bargmannTransform f (x - i ω)‖`. -/
theorem norm_gaborTransform_eq_exp_mul_norm_bargmannTransform
    (f : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    ‖gaborTransform f x ω‖ =
      Real.exp (-(Real.pi / 2) * (x ^ 2 + ω ^ 2)) *
        ‖(bargmannTransform f : ℂ → ℂ) ((x : ℂ) - Complex.I * (ω : ℂ))‖ := by
  let z : ℂ := (x : ℂ) - Complex.I * (ω : ℂ)
  have hz_re : z.re = x := by simp [z]
  have hz_im : z.im = -ω := by simp [z]
  have hz_norm_sq : ‖z‖ ^ 2 = x ^ 2 + ω ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im]; ring
  have hid := gaborTransform_eq_exp_mul_bargmannTransform f z
  rw [hz_re, hz_im, neg_neg] at hid; rw [hid, norm_mul, Complex.norm_exp]; congr 1
  rw [← hz_norm_sq, ← Complex.ofReal_pow]; congr 1
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im]; ring

/-- Equality of Gabor-transform moduli at `(x, ω)` is equivalent to equality of Bargmann-transform
moduli at `x - i ω`. -/
theorem norm_gaborTransform_eq_iff (f h : Lp ℂ 2 (volume : Measure ℝ)) (x ω : ℝ) :
    ‖gaborTransform f x ω‖ = ‖gaborTransform h x ω‖ ↔
      ‖(bargmannTransform f : ℂ → ℂ) ((x : ℂ) - Complex.I * (ω : ℂ))‖ =
        ‖(bargmannTransform h : ℂ → ℂ) ((x : ℂ) - Complex.I * (ω : ℂ))‖ := by
  rw [norm_gaborTransform_eq_exp_mul_norm_bargmannTransform f x ω,
    norm_gaborTransform_eq_exp_mul_norm_bargmannTransform h x ω,
    mul_right_inj' (Real.exp_ne_zero _)]

/-- Injectivity of `gaborTransform`. -/
theorem gaborTransform_injective : Function.Injective gaborTransform := by
  intro f h hfh; refine bargmannTransform_coe_injective (funext fun z ↦ ?_)
  have hpt := congrFun (congrFun hfh z.re) (-z.im)
  rw [gaborTransform_eq_exp_mul_bargmannTransform f z,
    gaborTransform_eq_exp_mul_bargmannTransform h z] at hpt
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) hpt

/-- Equivalence between `IsGaborPhaseRetrievalSet X U` and `IsPhaseRetrievalSet` on the image of
`X` under the Gabor transform `(x, ω) ↦ gaborTransform f x ω`. -/
theorem isGaborPhaseRetrievalSet_iff_isPhaseRetrievalSet
    (X : Set (Lp ℂ 2 (volume : Measure ℝ))) (U : Set (ℝ × ℝ)) :
    IsGaborPhaseRetrievalSet X U ↔
      IsPhaseRetrievalSet
        ((fun f : Lp ℂ 2 (volume : Measure ℝ) ↦ fun p : ℝ × ℝ ↦ gaborTransform f p.1 p.2) '' X)
        U := by
  rw [isGaborPhaseRetrievalSet_iff, isPhaseRetrievalSet_iff]
  constructor
  · rintro hG _ ⟨f, hf, rfl⟩ _ ⟨h, hh, rfl⟩ hnorm
    obtain ⟨c, hc, hcfh⟩ := lpPhaseEquiv_iff_exists_unit.mp (hG f hf h hh hnorm)
    refine phaseEquiv_iff_exists_unit.mpr ⟨c, hc, fun p ↦ ?_⟩
    have h1 := congrFun (congrFun (congrArg gaborTransform hcfh) p.1) p.2
    simpa only [gaborTransform_smul] using h1
  · rintro hP f hf h hh hnorm
    obtain ⟨c, hc, hcfh⟩ := phaseEquiv_iff_exists_unit.mp
      (hP _ ⟨f, hf, rfl⟩ _ ⟨h, hh, rfl⟩ hnorm)
    refine lpPhaseEquiv_iff_exists_unit.mpr ⟨c, hc, gaborTransform_injective ?_⟩
    ext x ω
    simpa only [gaborTransform_smul] using hcfh (x, ω)

/-- Entire growth witness outside `bargmannSpace`: `z ↦ exp (π z²)` is entire but does not belong
to `bargmannSpace`. -/
theorem not_mem_bargmannSpace_exp_pi_sq :
    (fun z : ℂ ↦ Complex.exp ((Real.pi : ℂ) * z ^ 2)) ∉ bargmannSpace := by
  intro hmem
  obtain ⟨f, hf⟩ := mem_bargmannSpace_iff.mp hmem
  let M : ℝ := ‖liehrGaussianLp‖ * ‖f‖
  have hM_nn : 0 ≤ M := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let x : ℝ := Real.sqrt (2 * M / Real.pi)
  have hx_sq : (Real.pi / 2) * x ^ 2 = M := by
    dsimp only [x]
    rw [Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hM_nn) Real.pi_pos.le)]
    field_simp [Real.pi_pos.ne']
  have hle : ‖gaborTransform f x 0‖ ≤ M := Gabor.norm_stft_le liehrGaussianLp f x 0
  have heval : (bargmannTransform f : ℂ → ℂ) ((x : ℂ) - Complex.I * ((0 : ℝ) : ℂ)) =
      Complex.exp (((Real.pi * x ^ 2 : ℝ) : ℂ)) := by
    have hx_val := congrFun hf x
    simpa only [Complex.ofReal_zero, mul_zero, sub_zero, Complex.ofReal_mul,
      Complex.ofReal_pow] using hx_val
  rw [norm_gaborTransform_eq_exp_mul_norm_bargmannTransform f x 0, heval, Complex.norm_exp,
    Complex.ofReal_re, ← Real.exp_add] at hle
  have hexp_eq : -(Real.pi / 2) * (x ^ 2 + 0 ^ 2) + Real.pi * x ^ 2 = M := by linarith [hx_sq]
  rw [hexp_eq] at hle
  linarith [Real.add_one_le_exp M]

end GBLRelation

/-! ### 3. Gabor Phase Retrieval from Rotated Parallel Lines -/

section RotatedLinesGabor

/-- Planar rotation $R_\theta(x, y) = (x \cos\theta - y \sin\theta,\, x \sin\theta + y \cos\theta)$
on $\mathbb{R}^2$. -/
def rot2D (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos θ - p.2 * Real.sin θ, p.1 * Real.sin θ + p.2 * Real.cos θ)

/-- Definitional unfolding of `rot2D`. -/
lemma rot2D_def (θ : ℝ) (p : ℝ × ℝ) :
    rot2D θ p = (p.1 * Real.cos θ - p.2 * Real.sin θ, p.1 * Real.sin θ + p.2 * Real.cos θ) :=
  rfl

/-- Pointwise evaluation formula for `rot2D`. -/
@[grind =]
lemma rot2D_apply (θ x y : ℝ) :
    rot2D θ (x, y) = (x * Real.cos θ - y * Real.sin θ, x * Real.sin θ + y * Real.cos θ) := rfl

/-- Rotation by `0` is the identity on `ℝ × ℝ`. -/
@[simp]
lemma rot2D_zero (p : ℝ × ℝ) : rot2D 0 p = p := by ext <;> simp [rot2D]

/-- Composition of planar rotations adds angles. -/
lemma rot2D_add (θ₁ θ₂ : ℝ) (p : ℝ × ℝ) : rot2D (θ₁ + θ₂) p = rot2D θ₁ (rot2D θ₂ p) := by
  ext <;> simp [rot2D, Real.cos_add, Real.sin_add] <;> ring

/-- Inverse planar rotation: `rot2D (-θ) (rot2D θ p) = p`. -/
@[simp]
lemma rot2D_neg_rot2D (θ : ℝ) (p : ℝ × ℝ) : rot2D (-θ) (rot2D θ p) = p := by
  rw [← rot2D_add, neg_add_cancel, rot2D_zero]

/-- Right inverse planar rotation: `rot2D θ (rot2D (-θ) p) = p`. -/
@[simp]
lemma rot2D_rot2D_neg (θ : ℝ) (p : ℝ × ℝ) : rot2D θ (rot2D (-θ) p) = p := by
  rw [← rot2D_add, add_neg_cancel, rot2D_zero]

private lemma rot2D_conj_complex_eq (θ x y : ℝ) :
    ((rot2D θ (x, y)).1 : ℂ) - Complex.I * ((rot2D θ (x, y)).2 : ℂ) =
      Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) * ((x : ℂ) + Complex.I * ((-y : ℝ) : ℂ)) := by
  rw [rot2D_apply, mul_comm Complex.I ((-θ : ℝ) : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Equivalence between Gabor phase retrieval on `rot2D θ '' (Γ ×ˢ Λ)` in `L²(ℝ, ℂ)` and
holomorphic phase retrieval on `rotatedLineSet (-θ) Γ (-Λ)` in `bargmannSpace`. -/
theorem isGaborPhaseRetrievalSet_univ_rotatedLineSet_iff (θ : ℝ) (Γ Λ : Set ℝ) :
    IsGaborPhaseRetrievalSet Set.univ (rot2D θ '' (Γ ×ˢ Λ)) ↔
      IsPhaseRetrievalSet (bargmannSpace : Set (ℂ → ℂ)) (rotatedLineSet (-θ) Γ (-Λ)) := by
  rw [isGaborPhaseRetrievalSet_iff, isPhaseRetrievalSet_iff]
  constructor
  · intro hG F hF H hH hnorm
    obtain ⟨f, rfl⟩ := mem_bargmannSpace_iff.mp hF
    obtain ⟨h, rfl⟩ := mem_bargmannSpace_iff.mp hH
    refine (lpPhaseEquiv_iff_phaseEquiv_bargmannTransform f h).mp (hG f trivial h trivial ?_)
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [norm_gaborTransform_eq_iff, rot2D_conj_complex_eq]
    exact hnorm _ (mem_rotatedLineSet_iff.mpr
      ⟨x, hx, -y, Set.mem_neg.mpr (by simpa using hy), rfl⟩)
  · intro hB f _ h _ hnorm
    refine (lpPhaseEquiv_iff_phaseEquiv_bargmannTransform f h).mpr ?_
    refine hB (bargmannTransform f : ℂ → ℂ) (mem_bargmannSpace_iff.mpr ⟨f, rfl⟩)
      (bargmannTransform h : ℂ → ℂ) (mem_bargmannSpace_iff.mpr ⟨h, rfl⟩) ?_
    intro z hz; rw [mem_rotatedLineSet_iff] at hz; obtain ⟨x, hx, u, hu, rfl⟩ := hz
    have hgn := hnorm _ ⟨(x, -u), ⟨hx, Set.mem_neg.mp hu⟩, rfl⟩
    rw [norm_gaborTransform_eq_iff, rot2D_conj_complex_eq, neg_neg] at hgn; exact hgn

/-- **Gabor phase retrieval on rotated parallel lines**: for any `θ : ℝ` and `Λ : Set ℝ`,
`rot2D θ '' (Set.univ ×ˢ Λ)` is a uniqueness set for the Gabor phase retrieval problem in
`L²(ℝ, ℂ)` if and only if `Λ` is not contained in an arithmetic progression. -/
theorem isGaborPhaseRetrievalSet_rot2D_iff (θ : ℝ) (Λ : Set ℝ) :
    IsGaborPhaseRetrievalSet Set.univ (rot2D θ '' (Set.univ ×ˢ Λ)) ↔ ¬ IsInArithProg Λ := by
  rw [isGaborPhaseRetrievalSet_univ_rotatedLineSet_iff, rotatedLineSet_univ_eq_rotatedLines,
    isPhaseRetrievalSet_submodule_rotatedLines_iff (ℱ := bargmannSpace)
      (fun _ ↦ differentiable_of_mem_bargmannSpace)
      ((expSystem_mono (subset_univ _)).trans expSystem_subset_bargmannSpace) (-θ) (-Λ),
    isInArithProg_neg_iff]

/-- Horizontal parallel lines `Set.univ ×ˢ Λ` form a Gabor uniqueness set in `L²(ℝ, ℂ)` if and
only if `Λ` is not contained in an arithmetic progression. -/
theorem isGaborPhaseRetrievalSet_univ_prod_iff (Λ : Set ℝ) :
    IsGaborPhaseRetrievalSet Set.univ (Set.univ ×ˢ Λ) ↔ ¬ IsInArithProg Λ := by
  have hid : rot2D 0 '' (Set.univ ×ˢ Λ) = Set.univ ×ˢ Λ := by ext p; simp [rot2D]
  rw [← hid, isGaborPhaseRetrievalSet_rot2D_iff 0 Λ]

/-- Vertical parallel lines `Λ ×ˢ Set.univ` form a Gabor uniqueness set in `L²(ℝ, ℂ)` if and
only if `Λ` is not contained in an arithmetic progression. -/
theorem isGaborPhaseRetrievalSet_univ_prod_univ_iff (Λ : Set ℝ) :
    IsGaborPhaseRetrievalSet Set.univ (Λ ×ˢ Set.univ) ↔ ¬ IsInArithProg Λ := by
  have hid : rot2D (-Real.pi / 2) '' (Set.univ ×ˢ Λ) = Λ ×ˢ Set.univ := by
    ext ⟨u, v⟩
    simp only [mem_image, mem_prod, mem_univ, true_and, Prod.exists, rot2D_apply, neg_div]
    constructor
    · rintro ⟨x, y, hy, hxy⟩
      have h1 := congrArg Prod.fst hxy
      simp only [Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two, mul_zero,
        mul_neg, mul_one, zero_sub, neg_neg] at h1
      exact ⟨h1 ▸ hy, trivial⟩
    · rintro ⟨hu, -⟩
      exact ⟨-v, u, hu, by simp [Real.cos_pi_div_two, Real.sin_pi_div_two]⟩
  rw [← hid, isGaborPhaseRetrievalSet_rot2D_iff (-Real.pi / 2) Λ]

/-- Full-plane uniqueness witness: `Set.univ : Set (ℝ × ℝ)` is a Gabor phase retrieval uniqueness
set in `L²(ℝ, ℂ)`. -/
theorem isGaborPhaseRetrievalSet_univ_univ :
    IsGaborPhaseRetrievalSet Set.univ (Set.univ : Set (ℝ × ℝ)) := by
  rw [← Set.univ_prod_univ, isGaborPhaseRetrievalSet_univ_prod_iff]
  exact fun h ↦ not_isInArithProg_zero_one_sqrt_two (h.mono (subset_univ _))

/-- Partial-line Gabor phase retrieval: if `Γ : Set ℝ` has an accumulation point in `ℝ` and
`Λ : Set ℝ` is not contained in an arithmetic progression, then `rot2D θ '' (Γ ×ˢ Λ)` is a Gabor
uniqueness set in `L²(ℝ, ℂ)`. -/
theorem isGaborPhaseRetrievalSet_univ_rot2D_of_accPt (θ : ℝ) {Γ Λ : Set ℝ}
    (hΓ : ∃ a : ℝ, AccPt a (𝓟 Γ)) (hΛ : ¬ IsInArithProg Λ) :
    IsGaborPhaseRetrievalSet Set.univ (rot2D θ '' (Γ ×ˢ Λ)) := by
  rw [isGaborPhaseRetrievalSet_univ_rotatedLineSet_iff]
  exact isPhaseRetrievalSet_rotatedLineSet_of_accPt
    (fun _ ↦ differentiable_of_mem_bargmannSpace) (-θ) hΓ
    (fun h ↦ hΛ ((isInArithProg_neg_iff Λ).mp h))

/-- Unrotated partial-line Gabor uniqueness in `L²(ℝ, ℂ)` when `Γ` has an accumulation point and
`¬ IsInArithProg Λ`. -/
theorem isGaborPhaseRetrievalSet_univ_prod_of_accPt {Γ Λ : Set ℝ}
    (hΓ : ∃ a : ℝ, AccPt a (𝓟 Γ)) (hΛ : ¬ IsInArithProg Λ) :
    IsGaborPhaseRetrievalSet Set.univ (Γ ×ˢ Λ) := by
  have hid : rot2D 0 '' (Γ ×ˢ Λ) = Γ ×ˢ Λ := by ext p; simp [rot2D]
  rw [← hid]; exact isGaborPhaseRetrievalSet_univ_rot2D_of_accPt 0 hΓ hΛ

/-- Active positive witness for `isGaborPhaseRetrievalSet_rot2D_iff`. -/
theorem isGaborPhaseRetrievalSet_rot2D_zero_one_sqrt_two (θ : ℝ) :
    IsGaborPhaseRetrievalSet Set.univ (rot2D θ '' (Set.univ ×ˢ ({0, 1, Real.sqrt 2} : Set ℝ))) :=
  (isGaborPhaseRetrievalSet_rot2D_iff θ _).mpr not_isInArithProg_zero_one_sqrt_two

/-- Negative witness for `isGaborPhaseRetrievalSet_rot2D_iff`. -/
theorem not_isGaborPhaseRetrievalSet_rot2D_zero_one_two (θ : ℝ) :
    ¬ IsGaborPhaseRetrievalSet Set.univ (rot2D θ '' (Set.univ ×ˢ ({0, 1, 2} : Set ℝ))) :=
  (isGaborPhaseRetrievalSet_rot2D_iff θ _).not.mpr (not_not.mpr isInArithProg_zero_one_two)

end RotatedLinesGabor

end Papers.arxiv_2308_05722
