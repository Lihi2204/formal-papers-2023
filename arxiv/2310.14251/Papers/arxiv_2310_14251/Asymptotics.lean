module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianchao Zheng, Tuo Wu, Xiazhi Lai, Cunhua
   Pan, Maged Elkashlan, Kai-Kit Wong, "FAS-assisted NOMA Short-Packet Communication Systems",
   arXiv:2310.14251 (v1), https://arxiv.org/abs/2310.14251. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14251.JakesModel
public import Papers.arxiv_2310_14251.LinearBLERApprox
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# High-SNR Asymptotic BLER Analysis and Diversity Order

Formalization under standard Lean axioms of Section 4 (eqs. (42)–(44) and Remark 1) of
Zheng et al., "FAS-assisted NOMA Short-Packet Communication Systems" (`arXiv:2310.14251v1`).

## Source correspondence

`CL2023-FAS-URLLC-v2.tex` (Section 4):
- Eq. `\eqref{q42}`: `fasGainCDF`, `fasGainCDF_le_pow_div_det`, `tendsto_fasGainCDF_div_pow`,
  `fasGainCDF_sub_isLittleO`, `tendsto_cdfSnrCC_mul_rpow_atTop`, `tendsto_cdfSinrCE_mul_rpow_atTop`.
- Eq. `\eqref{q43}`: `midpointIntegralApprox`, `midpointIntegralApprox_affine`,
  `abs_integral_sub_midpointIntegralApprox_le`.
- Eqs. `\eqref{q44}`: `asympBLERCC`, `asympBLERCE`, `asympBLERE`,
  `midpoint_leading_snrCC_eq_asympBLERCC`, `midpoint_leading_sinrCE_eq_asympBLERCE`,
  `tendsto_avgBLERLinearCC_mul_rpow_atTop`, `tendsto_avgBLERLinearCC_mul_rpow_atTop_of_dim_one`,
  `tendsto_avgBLERLinearCE_mul_rpow_atTop`, `avgBLERLinearCE_eq_one_of_ge`,
  `tendsto_avgBLERLinearCE_atTop_of_ge`.
- Remark 1: `diversityOrder`, `diversityOrder_of_tendsto_rpow_mul`, `diversityOrder_asympBLERCC`,
  `diversityOrder_asympBLERCE`, `diversityOrder_avgBLERLinearCC`, `diversityOrder_avgBLERLinearCE`,
  `diversityOrder_avgBLERLinearCE_of_ge`.

## Formalization notes

None in the formalized asymptotic results. (Note: Eq. `\eqref{q43}` in the source prints an extra
factor of $1/2$ as $\frac{b-a}{2}f(\frac{b+a}{2})$, whereas the standard midpoint rule
$(b - a)f(\frac{a+b}{2})$ produces Eq. `\eqref{q44}` after multiplying by
$\delta_{N,L}\sqrt{L} = (u_{N,L} - v_{N,L})^{-1}$.)
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators ComplexOrder Matrix Real Topology Asymptotics

namespace Papers.arxiv_2310_14251

/-! ### High-SNR FAS Channel Gain CDF Asymptotic (Eq. (42)) -/

/-- CDF $F_{|g_{\mathrm{FAS}}|}(x) = \mathbb{P}(|g_{\mathrm{FAS}}| < x)$ under
$\mathcal{CN}(0, \mathbf{J})$. -/
def fasGainCDF {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ) (x : ℝ) : ℝ :=
  (TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
    {g : Fin N → ℂ | fasChannelGain g < x}

/-- Defining formula for `fasGainCDF`. -/
theorem fasGainCDF_def {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ) (x : ℝ) :
    fasGainCDF J x =
      (TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
        {g : Fin N → ℂ | fasChannelGain g < x} := by
  unfold fasGainCDF
  rfl

/-- Nonnegativity of `fasGainCDF`. -/
theorem fasGainCDF_nonneg {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ) (x : ℝ) :
    0 ≤ fasGainCDF J x := measureReal_nonneg

/-- Upper bound `fasGainCDF J x ≤ 1`. -/
theorem fasGainCDF_le_one {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ) (x : ℝ) :
    fasGainCDF J x ≤ 1 := measureReal_le_one

/-- `fasGainCDF J x = 0` for all $x \le 0$. -/
theorem fasGainCDF_eq_zero_of_nonpos {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ) {x : ℝ}
    (hx : x ≤ 0) : fasGainCDF J x = 0 := by
  rw [fasGainCDF_def]
  have hemp : {g : Fin N → ℂ | fasChannelGain g < x} = ∅ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact hx.trans (fasChannelGain_nonneg g)
  rw [hemp]
  simp [Measure.real]

/-- Monotonicity of `fasGainCDF` in the threshold argument. -/
theorem monotone_fasGainCDF {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ) :
    Monotone (fasGainCDF J) := fun _ _ hab ↦
  measureReal_mono fun _ (hg : fasChannelGain _ < _) ↦ hg.trans_le hab

/-- Borel measurability of `fasGainCDF J`. -/
@[fun_prop]
theorem measurable_fasGainCDF {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ) :
    Measurable (fasGainCDF J) := (monotone_fasGainCDF J).measurable

private lemma isHermitian_map_ofReal {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ} (hJsym : J.IsSymm) :
    (J.map Complex.ofReal).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, hJsym.apply i j]

private lemma re_star_dotProduct_mulVec_ofReal {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin N → ℂ) :
    (star v ⬝ᵥ (J.map Complex.ofReal) *ᵥ v).re =
      ((fun i ↦ (v i).re) ⬝ᵥ J *ᵥ (fun i ↦ (v i).re)) +
        ((fun i ↦ (v i).im) ⬝ᵥ J *ᵥ (fun i ↦ (v i).im)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Matrix.map_apply,
    Finset.mul_sum, Complex.re_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma im_star_dotProduct_mulVec_ofReal {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ}
    (hJsym : J.IsSymm) (v : Fin N → ℂ) :
    (star v ⬝ᵥ (J.map Complex.ofReal) *ᵥ v).im = 0 := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Matrix.map_apply,
    Finset.mul_sum, Complex.im_sum]
  have hterm : ∀ i j : Fin N,
      ((starRingEnd ℂ) (v i) * ((J i j : ℂ) * v j)).im =
        J i j * (v i).re * (v j).im - J i j * (v i).im * (v j).re := fun i j ↦ by
    simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j,
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_sub_distrib _ _,
    Finset.sum_sub_distrib, sub_eq_zero]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hJsym.apply i j]
  ring

private lemma posDef_map_ofReal {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ} (hJsym : J.IsSymm)
    (hJpd : J.PosDef) : (J.map Complex.ofReal).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_map_ofReal hJsym, fun v hv ↦ ?_⟩
  have hre : 0 < (star v ⬝ᵥ (J.map Complex.ofReal) *ᵥ v).re := by
    rw [re_star_dotProduct_mulVec_ofReal]
    have hnn_re := hJpd.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (v i).re)
    have hnn_im := hJpd.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (v i).im)
    simp only [star_trivial] at hnn_re hnn_im
    by_cases hvr : (fun i ↦ (v i).re) = 0
    · have hvi : (fun i ↦ (v i).im) ≠ 0 := fun hvi ↦ hv <| by
        ext i
        exact Complex.ext (congrFun hvr i) (congrFun hvi i)
      have hpos := hJpd.dotProduct_mulVec_pos hvi
      simp only [star_trivial] at hpos
      linarith
    · have hpos := hJpd.dotProduct_mulVec_pos hvr
      simp only [star_trivial] at hpos
      linarith
  exact Complex.pos_iff.mpr ⟨hre, (im_star_dotProduct_mulVec_ofReal hJsym v).symm⟩

private lemma det_map_ofReal_re {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) :
    (J.map Complex.ofReal).det.re = J.det := by
  have h : (J.map Complex.ofReal).det = (J.det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom J).symm
  rw [h, Complex.ofReal_re]

private lemma volume_unitPolydisk_eq (N : ℕ) [NeZero N] :
    (volume : Measure (Fin N → ℂ)) {w : Fin N → ℂ | fasChannelGain w < 1} =
      ENNReal.ofReal (Real.pi ^ N) := by
  have hset : {w : Fin N → ℂ | fasChannelGain w < 1} =
      Set.univ.pi (fun _ : Fin N ↦ Metric.ball (0 : ℂ) 1) := by
    ext w
    simp [fasChannelGain_lt_iff, Metric.mem_ball, dist_zero_right]
  rw [hset, MeasureTheory.volume_pi_pi, ENNReal.ofReal_pow Real.pi_nonneg]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.volume_ball,
    ENNReal.ofReal_one, one_pow, one_mul]
  congr 1
  exact ENNReal.coe_nnreal_eq NNReal.pi

private lemma exp_neg_sq_quadForm_le_one {N : ℕ} {K : Matrix (Fin N) (Fin N) ℂ} (hK : K.PosDef)
    (x : ℝ) (w : Fin N → ℂ) : Real.exp (-(x ^ 2 * (star w ⬝ᵥ K *ᵥ w).re)) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  have hqf : 0 ≤ (star w ⬝ᵥ K *ᵥ w).re := by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · exact (Complex.pos_iff.mp (hK.dotProduct_mulVec_pos hw)).1.le
  nlinarith [sq_nonneg x]

private lemma integrableOn_exp_neg_sq_quadForm {N : ℕ} [NeZero N] {K : Matrix (Fin N) (Fin N) ℂ}
    (hK : K.PosDef) (x : ℝ) :
    IntegrableOn (fun w : Fin N → ℂ ↦ Real.exp (-(x ^ 2 * (star w ⬝ᵥ K *ᵥ w).re)))
      {w : Fin N → ℂ | fasChannelGain w < 1} := by
  have hvol : (volume : Measure (Fin N → ℂ)) {w : Fin N → ℂ | fasChannelGain w < 1} < ⊤ := by
    rw [volume_unitPolydisk_eq]
    exact ENNReal.ofReal_lt_top
  refine IntegrableOn.of_bound hvol (by fun_prop) 1 (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact exp_neg_sq_quadForm_le_one hK x w

private lemma fasGainCDF_eq_scaled_integral {N : ℕ} [NeZero N] {J : Matrix (Fin N) (Fin N) ℝ}
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {x : ℝ} (hx : 0 < x) :
    fasGainCDF J x =
      (x ^ (2 * N) / (Real.pi ^ N * J.det)) *
        ∫ w in {w : Fin N → ℂ | fasChannelGain w < 1},
          Real.exp (-(x ^ 2 * (star w ⬝ᵥ (J.map Complex.ofReal)⁻¹ *ᵥ w).re)) := by
  let Jℂ : Matrix (Fin N) (Fin N) ℂ := J.map Complex.ofReal
  have hJℂpd : Jℂ.PosDef := posDef_map_ofReal hJsym hJpd
  have hnorm_pos : 0 < Real.pi ^ N * J.det := mul_pos (pow_pos Real.pi_pos N) hJpd.det_pos
  let A : Set (Fin N → ℂ) := {g : Fin N → ℂ | fasChannelGain g < x}
  let B : Set (Fin N → ℂ) := {w : Fin N → ℂ | fasChannelGain w < 1}
  have hA_meas : MeasurableSet A := measurableSet_Iio.preimage measurable_fasChannelGain
  have hpre : (fun w : Fin N → ℂ ↦ x • w) ⁻¹' A = B := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, B, fasChannelGain_lt_iff, Pi.smul_apply,
      Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
    exact forall_congr' fun n ↦ by rw [mul_comm, ← lt_div_iff₀ hx, div_self hx.ne']
  have hfinrank : Module.finrank ℝ (Fin N → ℂ) = 2 * N := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, Nat.mul_comm]
  have hscale : (volume : Measure (Fin N → ℂ)) =
      ENNReal.ofReal (x ^ (2 * N)) • Measure.map (fun w : Fin N → ℂ ↦ x • w) volume := by
    have hm := MeasureTheory.Measure.map_addHaar_smul (μ := (volume : Measure (Fin N → ℂ))) hx.ne'
    rw [hfinrank, abs_of_pos (inv_pos.mpr (pow_pos hx (2 * N)))] at hm
    rw [hm, smul_smul, ← ENNReal.ofReal_mul (pow_nonneg hx.le (2 * N)),
      mul_inv_cancel₀ (pow_ne_zero (2 * N) hx.ne'), ENNReal.ofReal_one, one_smul]
  have hpdf_eq : ∀ g : Fin N → ℂ,
      TauCeti.Probability.properComplexGaussianPDF 0 Jℂ g =
        ENNReal.ofReal (Real.exp (-(star g ⬝ᵥ Jℂ⁻¹ *ᵥ g).re) / (Real.pi ^ N * J.det)) := fun g ↦ by
    rw [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal]
    dsimp only
    rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef 0 g hJℂpd, det_map_ofReal_re]
    simp only [sub_zero, Fintype.card_fin]
  have hquad : ∀ w : Fin N → ℂ,
      (star (x • w) ⬝ᵥ Jℂ⁻¹ *ᵥ (x • w)).re = x ^ 2 * (star w ⬝ᵥ Jℂ⁻¹ *ᵥ w).re := fun w ↦ by
    have hsmul : star (x • w) ⬝ᵥ Jℂ⁻¹ *ᵥ (x • w) =
        ((x ^ 2 : ℝ) : ℂ) * (star w ⬝ᵥ Jℂ⁻¹ *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.smul_apply, Complex.real_smul,
        RCLike.star_def, map_mul, Complex.conj_ofReal, Finset.mul_sum, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsmul, Complex.re_ofReal_mul]
  have hvol_scale : (volume.restrict A) =
      ENNReal.ofReal (x ^ (2 * N)) •
        (Measure.map (fun w : Fin N → ℂ ↦ x • w) volume).restrict A := by
    nth_rw 1 [hscale]
    exact Measure.restrict_smul _ _ _
  have hlint_B :
      (∫⁻ w in B, ENNReal.ofReal (Real.exp (-(x ^ 2 * (star w ⬝ᵥ Jℂ⁻¹ *ᵥ w).re)))).toReal =
        ∫ w in B, Real.exp (-(x ^ 2 * (star w ⬝ᵥ Jℂ⁻¹ *ᵥ w).re)) := by
    rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.exp_nonneg _),
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (integrableOn_exp_neg_sq_quadForm hJℂpd.inv x)
        (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  rw [fasGainCDF_def, Measure.real,
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity 0 hJℂpd,
    MeasureTheory.withDensity_apply _ hA_meas]
  simp_rw [hpdf_eq]
  rw [hvol_scale, MeasureTheory.lintegral_smul_measure,
    MeasureTheory.setLIntegral_map hA_meas (by fun_prop) (by fun_prop), hpre]
  simp_rw [hquad, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hnorm_pos.le)]
  rw [MeasureTheory.lintegral_const_mul _ (by fun_prop), smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hx.le (2 * N)),
    ENNReal.toReal_ofReal (inv_nonneg.mpr hnorm_pos.le), hlint_B]
  dsimp only [Jℂ, B]
  ring

/-- Uniform upper bound $F_{|g_{\mathrm{FAS}}|}(x) \le x^{2N} / \det(\mathbf{J})$ for $x \ge 0$. -/
theorem fasGainCDF_le_pow_div_det {N : ℕ} [NeZero N] {J : Matrix (Fin N) (Fin N) ℝ}
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {x : ℝ} (hx : 0 ≤ x) :
    fasGainCDF J x ≤ x ^ (2 * N) / J.det := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [fasGainCDF_eq_zero_of_nonpos J le_rfl]
    exact div_nonneg (pow_nonneg le_rfl (2 * N)) hJpd.det_pos.le
  · let Jℂ : Matrix (Fin N) (Fin N) ℂ := J.map Complex.ofReal
    have hJℂpd : Jℂ.PosDef := posDef_map_ofReal hJsym hJpd
    have hdet_pos : 0 < J.det := hJpd.det_pos
    have hnorm_pos : 0 < Real.pi ^ N * J.det := mul_pos (pow_pos Real.pi_pos N) hdet_pos
    let B : Set (Fin N → ℂ) := {w : Fin N → ℂ | fasChannelGain w < 1}
    have hvolB : (volume : Measure (Fin N → ℂ)) B < ⊤ := by
      rw [volume_unitPolydisk_eq]
      exact ENNReal.ofReal_lt_top
    have hle_int :
        (∫ w in B, Real.exp (-(x ^ 2 * (star w ⬝ᵥ Jℂ⁻¹ *ᵥ w).re))) ≤ Real.pi ^ N := by
      have h1 := setIntegral_mono_on (integrableOn_exp_neg_sq_quadForm hJℂpd.inv x)
        (integrableOn_const (hs := hvolB.ne))
        (measurableSet_Iio.preimage measurable_fasChannelGain)
        fun w _ ↦ exp_neg_sq_quadForm_le_one hJℂpd.inv x w
      rwa [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_unitPolydisk_eq,
        ENNReal.toReal_ofReal (pow_nonneg Real.pi_nonneg N)] at h1
    rw [fasGainCDF_eq_scaled_integral hJsym hJpd hx_pos]
    calc
      (x ^ (2 * N) / (Real.pi ^ N * J.det)) *
          ∫ w in B, Real.exp (-(x ^ 2 * (star w ⬝ᵥ Jℂ⁻¹ *ᵥ w).re)) ≤
        (x ^ (2 * N) / (Real.pi ^ N * J.det)) * Real.pi ^ N :=
          mul_le_mul_of_nonneg_left hle_int
            (div_nonneg (pow_nonneg hx_pos.le (2 * N)) hnorm_pos.le)
      _ = x ^ (2 * N) / J.det := by field_simp [Real.pi_ne_zero, hdet_pos.ne']

/-- Small-threshold asymptotic of the FAS channel gain CDF (Eq. (42)):
$\lim_{x \to 0^+} \frac{F_{|g_{\mathrm{FAS}}|}(x)}{x^{2N}} = \frac{1}{\det(\mathbf{J})}$. -/
theorem tendsto_fasGainCDF_div_pow {N : ℕ} [NeZero N] {J : Matrix (Fin N) (Fin N) ℝ}
    (hJsym : J.IsSymm) (hJpd : J.PosDef) :
    Tendsto (fun x : ℝ ↦ fasGainCDF J x / x ^ (2 * N)) (𝓝[>] 0) (𝓝 (1 / J.det)) := by
  let Jℂ : Matrix (Fin N) (Fin N) ℂ := J.map Complex.ofReal
  have hJℂpd : Jℂ.PosDef := posDef_map_ofReal hJsym hJpd
  have hdet_pos : 0 < J.det := hJpd.det_pos
  let B : Set (Fin N → ℂ) := {w : Fin N → ℂ | fasChannelGain w < 1}
  have hvolB : (volume : Measure (Fin N → ℂ)) B < ⊤ := by
    rw [volume_unitPolydisk_eq]
    exact ENNReal.ofReal_lt_top
  have hdom :
      Tendsto (fun x : ℝ ↦ ∫ w in B, Real.exp (-(x ^ 2 * (star w ⬝ᵥ Jℂ⁻¹ *ᵥ w).re)))
        (𝓝[>] 0) (𝓝 (∫ _ in B, (1 : ℝ))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ : Fin N → ℂ ↦ (1 : ℝ)) (Eventually.of_forall fun _ ↦ (by fun_prop))
      (Eventually.of_forall fun r ↦ ae_of_all _ fun w ↦ ?_)
      (integrableOn_const (hs := hvolB.ne)) (ae_of_all _ fun w ↦ ?_)
    · rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact exp_neg_sq_quadForm_le_one hJℂpd.inv r w
    · have hc : Continuous fun r : ℝ ↦ -(r ^ 2 * (star w ⬝ᵥ Jℂ⁻¹ *ᵥ w).re) := by fun_prop
      have ht0 : Tendsto (fun r : ℝ ↦ -(r ^ 2 * (star w ⬝ᵥ Jℂ⁻¹ *ᵥ w).re)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hexp := (Real.continuous_exp.tendsto 0).comp ht0
      rwa [Real.exp_zero] at hexp
  have hB_int : (∫ _ in B, (1 : ℝ)) = Real.pi ^ N := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_unitPolydisk_eq,
      ENNReal.toReal_ofReal (pow_nonneg Real.pi_nonneg N)]
  rw [hB_int] at hdom
  have hlim : (1 / (Real.pi ^ N * J.det)) * Real.pi ^ N = 1 / J.det := by
    field_simp [Real.pi_ne_zero, hdet_pos.ne']
  rw [← hlim]
  refine (hdom.const_mul (1 / (Real.pi ^ N * J.det))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Set.mem_Ioi] at hx
  rw [fasGainCDF_eq_scaled_integral hJsym hJpd hx]
  dsimp only [Jℂ, B]
  field_simp [pow_ne_zero (2 * N) hx.ne', Real.pi_ne_zero, hdet_pos.ne']

/-- Little-$o$ asymptotic expansion of `fasGainCDF` near $0^+$ (Eq. (42)):
$F_{|g_{\mathrm{FAS}}|}(x) - \frac{x^{2N}}{\det(\mathbf{J})} = o(x^{2N})$ as $x \to 0^+$. -/
theorem fasGainCDF_sub_isLittleO {N : ℕ} [NeZero N] {J : Matrix (Fin N) (Fin N) ℝ}
    (hJsym : J.IsSymm) (hJpd : J.PosDef) :
    (fun x : ℝ ↦ fasGainCDF J x - x ^ (2 * N) / J.det) =o[𝓝[>] 0] fun x : ℝ ↦ x ^ (2 * N) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have ht := (tendsto_fasGainCDF_div_pow hJsym hJpd).sub_const (1 / J.det)
    rw [sub_self] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Set.mem_Ioi] at hx
    field_simp [pow_ne_zero (2 * N) hx.ne']
  · filter_upwards [self_mem_nhdsWithin] with x hx hzero
    rw [Set.mem_Ioi] at hx
    exact absurd hzero (pow_ne_zero (2 * N) hx.ne')

private lemma sqrt_div_mul_rpow_sq {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 < ρ) (N : ℕ) :
    (Real.sqrt (c / ρ)) ^ (2 * N) = c ^ N * (ρ ^ (N : ℝ))⁻¹ := by
  rw [pow_mul, Real.sq_sqrt (div_nonneg hc hρ.le), div_pow, Real.rpow_natCast, div_eq_mul_inv]

private lemma tendsto_rpow_mul_fasGainCDF_sqrt_div {N : ℕ} [NeZero N] {J : Matrix (Fin N) (Fin N) ℝ}
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ρ : ℝ ↦ ρ ^ (N : ℝ) * fasGainCDF J (Real.sqrt (c / ρ)))
      atTop (𝓝 ((1 / J.det) * c ^ N)) := by
  have hx_tend : Tendsto (fun ρ : ℝ ↦ Real.sqrt (c / ρ)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hsqrt : Tendsto (fun ρ : ℝ ↦ Real.sqrt (c / ρ)) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id)
      rwa [Real.sqrt_zero] at hsqrt
    · filter_upwards [eventually_gt_atTop 0] with ρ hρ
      rw [Set.mem_Ioi]
      exact Real.sqrt_pos.mpr (div_pos hc hρ)
  refine (((tendsto_fasGainCDF_div_pow hJsym hJpd).comp hx_tend).mul_const (c ^ N)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  dsimp only [Function.comp_apply]
  rw [sqrt_div_mul_rpow_sq hc.le hρ N]
  have hrho_ne : ρ ^ (N : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hρ (N : ℝ)).ne'
  have hxpow_ne : (Real.sqrt (c / ρ)) ^ (2 * N) ≠ 0 :=
    pow_ne_zero (2 * N) (Real.sqrt_pos.mpr (div_pos hc hρ)).ne'
  field_simp [hrho_ne, hxpow_ne]

private lemma rpow_mul_fasGainCDF_sqrt_div_le {N : ℕ} [NeZero N] {J : Matrix (Fin N) (Fin N) ℝ}
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 < ρ) :
    ρ ^ (N : ℝ) * fasGainCDF J (Real.sqrt (c / ρ)) ≤ (1 / J.det) * c ^ N := by
  have hdet_pos : 0 < J.det := hJpd.det_pos
  have hrho_ne : ρ ^ (N : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hρ (N : ℝ)).ne'
  calc
    ρ ^ (N : ℝ) * fasGainCDF J (Real.sqrt (c / ρ)) ≤
      ρ ^ (N : ℝ) * ((Real.sqrt (c / ρ)) ^ (2 * N) / J.det) :=
        mul_le_mul_of_nonneg_left
          (fasGainCDF_le_pow_div_det hJsym hJpd (Real.sqrt_nonneg _))
          (Real.rpow_nonneg hρ.le _)
    _ = (1 / J.det) * c ^ N := by
        rw [sqrt_div_mul_rpow_sq hc hρ N]
        field_simp [hrho_ne, hdet_pos.ne']

/-- High-SNR CDF asymptotic for the central-user post-SIC SNR $\gamma_{cc}$ (Eq. (42)). -/
theorem tendsto_cdfSnrCC_mul_rpow_atTop {N : ℕ} [NeZero N] {J : Matrix (Fin N) (Fin N) ℝ}
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {αc d a τ : ℝ} (hαc : 0 < αc) (hd : 0 < d)
    (hτ : 0 < τ) :
    Tendsto (fun ρ : ℝ ↦ ρ ^ (N : ℝ) *
      (TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
        {g : Fin N → ℂ | snrCC αc ρ d a g < τ})
      atTop (𝓝 ((1 / J.det) * (d ^ a * τ / αc) ^ N)) := by
  have hda : 0 < d ^ a := Real.rpow_pos_of_pos hd a
  have hc : 0 < d ^ a * τ / αc := by positivity
  refine (tendsto_rpow_mul_fasGainCDF_sqrt_div hJsym hJpd hc).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  congr 1
  rw [fasGainCDF_def]
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, snrCC_lt_iff hαc hρ hd hτ.le (a := a)]
  refine iff_of_eq (congrArg (fasChannelGain g < ·) (congrArg Real.sqrt ?_))
  field_simp [hαc.ne', hρ.ne']

/-- High-SNR CDF asymptotic for the cell-edge SINR $\gamma_{ce}$ for
$0 < \tau < \alpha_e / \alpha_c$ (Eq. (42)). -/
theorem tendsto_cdfSinrCE_mul_rpow_atTop {N : ℕ} [NeZero N] {J : Matrix (Fin N) (Fin N) ℝ}
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {αc αe d a τ : ℝ} (hαc : 0 < αc) (_hαe : 0 < αe)
    (hd : 0 < d) (hτ0 : 0 < τ) (hτ1 : τ < αe / αc) :
    Tendsto (fun ρ : ℝ ↦ ρ ^ (N : ℝ) *
      (TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
        {g : Fin N → ℂ | sinrCE αc αe ρ d a g < τ})
      atTop (𝓝 ((1 / J.det) * (d ^ a * τ / (αe - αc * τ)) ^ N)) := by
  have hdiff : 0 < αe - αc * τ := by
    have := (lt_div_iff₀ hαc).mp hτ1
    linarith
  have hda : 0 < d ^ a := Real.rpow_pos_of_pos hd a
  have hc : 0 < d ^ a * τ / (αe - αc * τ) := by positivity
  refine (tendsto_rpow_mul_fasGainCDF_sqrt_div hJsym hJpd hc).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  congr 1
  rw [fasGainCDF_def]
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, sinrCE_lt_iff hαc _hαe hρ hd hτ0.le hτ1 (a := a)]
  refine iff_of_eq (congrArg (fasChannelGain g < ·) (congrArg Real.sqrt ?_))
  field_simp [hdiff.ne', hρ.ne']

/-! ### First-Order Midpoint Riemann Integral Approximation (Eq. (43)) -/

/-- First-order midpoint Riemann integral approximation
$\int_a^b f(\tau)\,d\tau \approx (b - a) f\!\left(\frac{a + b}{2}\right)$ (Eq. (43)). -/
def midpointIntegralApprox (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b - a) * f ((a + b) / 2)

/-- Defining formula for `midpointIntegralApprox`. -/
theorem midpointIntegralApprox_def (f : ℝ → ℝ) (a b : ℝ) :
    midpointIntegralApprox f a b = (b - a) * f ((a + b) / 2) := by
  unfold midpointIntegralApprox
  rfl

/-- Exactness of `midpointIntegralApprox` for affine functions
$\tau \mapsto c_1 \tau + c_0$. -/
theorem midpointIntegralApprox_affine (c₁ c₀ a b : ℝ) :
    ∫ τ in a..b, (c₁ * τ + c₀) = midpointIntegralApprox (fun τ ↦ c₁ * τ + c₀) a b := by
  rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun τ : ℝ ↦ c₁ * τ).intervalIntegrable a b)
      ((by fun_prop : Continuous fun _ : ℝ ↦ c₀).intervalIntegrable a b),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul,
    midpointIntegralApprox_def]
  ring

/-- Error bound
$\left|\left(\int_a^b f(\tau)\,d\tau\right) - (b - a) f\!\left(\frac{a+b}{2}\right)\right| \le
\frac{M (b - a)^3}{24}$ for twice-differentiable functions with $|f''| \le M$ on $[a, b]$. -/
theorem abs_integral_sub_midpointIntegralApprox_le {a b M : ℝ} (hab : a ≤ b)
    {f f' f'' : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a b, HasDerivAt f' (f'' x) x)
    (hf'' : ∀ x ∈ Set.Icc a b, |f'' x| ≤ M) :
    |(∫ τ in a..b, f τ) - midpointIntegralApprox f a b| ≤ M * (b - a) ^ 3 / 24 := by
  let m : ℝ := (a + b) / 2
  let h : ℝ := (b - a) / 2
  have hh_nn : 0 ≤ h := by
    dsimp [h]
    linarith
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) h, m + s ∈ Set.Icc a b ∧ m - s ∈ Set.Icc a b := by
    intro s hs
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · dsimp [m, h] at *
      linarith [hs.1]
    · dsimp [m, h] at *
      linarith [hs.2]
    · dsimp [m, h] at *
      linarith [hs.2]
    · dsimp [m, h] at *
      linarith [hs.1]
  have hf_cont : ContinuousOn f (Set.Icc a b) := fun x hx ↦
    (hf x hx).continuousAt.continuousWithinAt
  have hf'_cont : ContinuousOn f' (Set.Icc a b) := fun x hx ↦
    (hf' x hx).continuousAt.continuousWithinAt
  have h_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f' x - f' y| ≤ M * |x - y| :=
    fun x hx y hy ↦ by
      simpa [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ (hf' z hz).differentiableAt)
        (fun z hz ↦ by
          rw [(hf' z hz).deriv, Real.norm_eq_abs]
          exact hf'' z hz) hy hx
  have hint_p : IntervalIntegrable (fun s ↦ f (m + s)) volume 0 h :=
    ContinuousOn.intervalIntegrable_of_Icc hh_nn
      (hf_cont.comp (by fun_prop) fun s hs ↦ (hmem s hs).1)
  have hint_m : IntervalIntegrable (fun s ↦ f (m - s)) volume 0 h :=
    ContinuousOn.intervalIntegrable_of_Icc hh_nn
      (hf_cont.comp (by fun_prop) fun s hs ↦ (hmem s hs).2)
  have hint_2m : IntervalIntegrable (fun _ : ℝ ↦ 2 * f m) volume 0 h :=
    (by fun_prop : Continuous fun _ : ℝ ↦ 2 * f m).intervalIntegrable 0 h
  have hint_ab : ∫ τ in a..b, f τ = ∫ s in (0 : ℝ)..h, (f (m + s) + f (m - s)) := by
    have h_right := intervalIntegral.integral_comp_add_left f m (a := 0) (b := h)
    have h_left := intervalIntegral.integral_comp_sub_left f m (a := 0) (b := h)
    have hmh_add : m + h = b := by
      dsimp [m, h]
      ring
    have hmh_sub : m - h = a := by
      dsimp [m, h]
      ring
    rw [add_zero, hmh_add] at h_right
    rw [sub_zero, hmh_sub] at h_left
    have ham : a ≤ m := by
      dsimp [m]
      linarith
    have hmb : m ≤ b := by
      dsimp [m]
      linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hf_cont.mono (Set.Icc_subset_Icc_right hmb)).intervalIntegrable_of_Icc ham)
        ((hf_cont.mono (Set.Icc_subset_Icc_left ham)).intervalIntegrable_of_Icc hmb),
      ← h_left, ← h_right, add_comm, ← intervalIntegral.integral_add hint_p hint_m]
  have hmid_int : midpointIntegralApprox f a b = ∫ _ in (0 : ℝ)..h, (2 * f m) := by
    rw [midpointIntegralApprox_def, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp [m, h]
    ring
  have h_pt : ∀ s ∈ Set.Icc (0 : ℝ) h, |f (m + s) + f (m - s) - 2 * f m| ≤ M * s ^ 2 := by
    intro s hs
    let φ : ℝ → ℝ := fun u ↦ f (m + u) + f (m - u) - 2 * f m
    let φ' : ℝ → ℝ := fun u ↦ f' (m + u) - f' (m - u)
    have hsub_mem : ∀ u ∈ Set.Icc 0 s, u ∈ Set.Icc 0 h := fun u hu ↦ ⟨hu.1, hu.2.trans hs.2⟩
    have hφ_deriv : ∀ u ∈ Set.uIcc 0 s, HasDerivAt φ (φ' u) u := by
      intro u hu
      rw [Set.uIcc_of_le hs.1] at hu
      convert ((hf _ (hmem u (hsub_mem u hu)).1).comp u ((hasDerivAt_id' u).const_add m) |>.add
        ((hf _ (hmem u (hsub_mem u hu)).2).comp u
          ((hasDerivAt_const u m).sub (hasDerivAt_id' u)))).sub
        (hasDerivAt_const u (2 * f m)) using 1
      · ext x
        rfl
      · dsimp [φ']
        ring
    have hφ'_int : IntervalIntegrable φ' volume 0 s :=
      ContinuousOn.intervalIntegrable_of_Icc hs.1 <|
        (hf'_cont.comp (by fun_prop) fun u hu ↦ (hmem u (hsub_mem u hu)).1).sub
        (hf'_cont.comp (by fun_prop) fun u hu ↦ (hmem u (hsub_mem u hu)).2)
    have hftc : φ s = ∫ u in (0 : ℝ)..s, φ' u := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hφ'_int
      have h0 : φ 0 = 0 := by
        simp only [φ, add_zero, sub_zero]
        ring
      linarith
    calc
      |f (m + s) + f (m - s) - 2 * f m| = |∫ u in (0 : ℝ)..s, φ' u| := by rw [← hftc]
      _ ≤ ∫ u in (0 : ℝ)..s, |φ' u| := intervalIntegral.abs_integral_le_integral_abs hs.1
      _ ≤ ∫ u in (0 : ℝ)..s, (2 * M * u) := by
          refine intervalIntegral.integral_mono_on hs.1 hφ'_int.abs
            ((by fun_prop : Continuous fun u : ℝ ↦ 2 * M * u).intervalIntegrable 0 s) fun u hu ↦ ?_
          have hdist : |(m + u) - (m - u)| = 2 * u := by
            rw [show (m + u) - (m - u) = 2 * u by ring, abs_of_nonneg (by linarith [hu.1])]
          calc
            |f' (m + u) - f' (m - u)| ≤ M * |(m + u) - (m - u)| :=
              h_lip _ (hmem u (hsub_mem u hu)).1 _ (hmem u (hsub_mem u hu)).2
            _ = 2 * M * u := by
              rw [hdist]
              ring
      _ = M * s ^ 2 := by
        rw [intervalIntegral.integral_const_mul, integral_id]
        ring
  rw [hint_ab, hmid_int, ← intervalIntegral.integral_sub (hint_p.add hint_m) hint_2m]
  calc
    |∫ s in (0 : ℝ)..h, (f (m + s) + f (m - s) - 2 * f m)|
      ≤ ∫ s in (0 : ℝ)..h, |f (m + s) + f (m - s) - 2 * f m| :=
        intervalIntegral.abs_integral_le_integral_abs hh_nn
    _ ≤ ∫ s in (0 : ℝ)..h, (M * s ^ 2) :=
        intervalIntegral.integral_mono_on hh_nn ((hint_p.add hint_m).sub hint_2m).abs
          ((by fun_prop : Continuous fun s : ℝ ↦ M * s ^ 2).intervalIntegrable 0 h) h_pt
    _ = M * (b - a) ^ 3 / 24 := by
        rw [intervalIntegral.integral_const_mul, integral_pow]
        norm_num
        dsimp [h]
        ring

/-! ### High-SNR Asymptotic Average BLER Expressions and Interference Floor (Eq. (44)) -/

/-- High-SNR asymptotic average BLER for the central user decoding $s_c$ (Eq. (44a)). -/
def asympBLERCC {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (d a αc ρ : ℝ) (Nc L : ℕ) : ℝ :=
  (1 / J.det) * (d ^ a * blerBeta Nc L / (αc * ρ)) ^ N

/-- Defining formula for `asympBLERCC`. -/
theorem asympBLERCC_def {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (d a αc ρ : ℝ) (Nc L : ℕ) :
    asympBLERCC J d a αc ρ Nc L = (1 / J.det) * (d ^ a * blerBeta Nc L / (αc * ρ)) ^ N := by
  unfold asympBLERCC
  rfl

/-- High-SNR asymptotic average BLER for the central user decoding $s_e$ (Eq. (44b)). -/
def asympBLERCE {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (d a αc αe ρ : ℝ) (Ne L : ℕ) : ℝ :=
  if blerBeta Ne L < αe / αc then
    (1 / J.det) * (d ^ a * blerBeta Ne L / (αe * ρ - αc * ρ * blerBeta Ne L)) ^ N
  else 1

/-- Defining formula for `asympBLERCE`. -/
theorem asympBLERCE_def {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (d a αc αe ρ : ℝ) (Ne L : ℕ) :
    asympBLERCE J d a αc αe ρ Ne L =
      if blerBeta Ne L < αe / αc then
        (1 / J.det) * (d ^ a * blerBeta Ne L / (αe * ρ - αc * ρ * blerBeta Ne L)) ^ N
      else 1 := by
  unfold asympBLERCE
  rfl

/-- High-SNR asymptotic average BLER for the cell-edge user decoding $s_e$ (Eq. (44c)). -/
def asympBLERE {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (d a αc αe ρ : ℝ) (Ne L : ℕ) : ℝ :=
  asympBLERCE J d a αc αe ρ Ne L

/-- Defining formula for `asympBLERE`. -/
theorem asympBLERE_def {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (d a αc αe ρ : ℝ) (Ne L : ℕ) :
    asympBLERE J d a αc αe ρ Ne L = asympBLERCE J d a αc αe ρ Ne L := by
  unfold asympBLERE
  rfl

/-- Midpoint of the linear-ramp thresholds equals `blerBeta Nb L`. -/
theorem blerLowerThresh_add_blerUpperThresh_div_two (Nb L : ℕ) :
    (blerLowerThresh Nb L + blerUpperThresh Nb L) / 2 = blerBeta Nb L := by
  rw [blerLowerThresh_def, blerUpperThresh_def]
  ring

/-- Applying the midpoint rule to the leading $\rho^{-N}$ term of $F_{\gamma_{cc}}(\tau)$ yields
`asympBLERCC` (Eq. (44a)). -/
theorem midpoint_leading_snrCC_eq_asympBLERCC {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (d a αc ρ : ℝ) {Nc L : ℕ} (hNc : 0 < Nc) (hL : 0 < L) :
    blerDelta Nc L * Real.sqrt L *
        midpointIntegralApprox (fun τ : ℝ ↦ (1 / J.det) * (d ^ a * τ / (αc * ρ)) ^ N)
          (blerLowerThresh Nc L) (blerUpperThresh Nc L) =
      asympBLERCC J d a αc ρ Nc L := by
  have hk_ne : blerDelta Nc L * Real.sqrt L ≠ 0 :=
    mul_ne_zero (blerDelta_pos hNc hL).ne' (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL)).ne'
  rw [midpointIntegralApprox_def, blerUpperThresh_sub_blerLowerThresh,
    blerLowerThresh_add_blerUpperThresh_div_two, ← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul,
    asympBLERCC_def]

/-- Applying the midpoint rule to the leading $\rho^{-N}$ term of $F_{\gamma_{ce}}(\tau)$ yields
`asympBLERCE` (Eqs. (44b)–(44c)). -/
theorem midpoint_leading_sinrCE_eq_asympBLERCE {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (d a αc αe ρ : ℝ) {Ne L : ℕ} (hNe : 0 < Ne) (hL : 0 < L) :
    blerDelta Ne L * Real.sqrt L *
        midpointIntegralApprox
          (fun τ : ℝ ↦
            if τ < αe / αc then (1 / J.det) * (d ^ a * τ / (αe * ρ - αc * ρ * τ)) ^ N else 1)
          (blerLowerThresh Ne L) (blerUpperThresh Ne L) =
      asympBLERCE J d a αc αe ρ Ne L := by
  have hk_ne : blerDelta Ne L * Real.sqrt L ≠ 0 :=
    mul_ne_zero (blerDelta_pos hNe hL).ne' (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL)).ne'
  rw [midpointIntegralApprox_def, blerUpperThresh_sub_blerLowerThresh,
    blerLowerThresh_add_blerUpperThresh_div_two, ← mul_assoc, mul_inv_cancel₀ hk_ne, one_mul,
    asympBLERCE_def]

private lemma tendsto_rpow_mul_integral_fasGainCDF {N : ℕ} [NeZero N] {J : Matrix (Fin N) (Fin N) ℝ}
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {v₀ u M : ℝ} (hv₀_le : v₀ ≤ u)
    {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_pos : ∀ τ ∈ Set.Ioc v₀ u, 0 < g τ) (hg_le : ∀ τ ∈ Set.Ioc v₀ u, g τ ≤ M) :
    Tendsto (fun ρ : ℝ ↦ ρ ^ (N : ℝ) * ∫ τ in v₀..u, fasGainCDF J (Real.sqrt (g τ / ρ)))
      atTop (𝓝 (∫ τ in v₀..u, (1 / J.det) * (g τ) ^ N)) := by
  have hdet_pos : 0 < J.det := hJpd.det_pos
  let F : ℝ → ℝ → ℝ := fun ρ τ ↦ ρ ^ (N : ℝ) * fasGainCDF J (Real.sqrt (g τ / ρ))
  let Cbound : ℝ := (1 / J.det) * M ^ N
  have hF_meas : ∀ ρ : ℝ, AEStronglyMeasurable (F ρ) (volume.restrict (Set.Ioc v₀ u)) := fun ρ ↦
    (measurable_const.mul ((measurable_fasGainCDF J).comp
      (Real.continuous_sqrt.measurable.comp (hg_meas.div_const ρ)))).aestronglyMeasurable
  have hbound_int : IntegrableOn (fun _ : ℝ ↦ Cbound) (Set.Ioc v₀ u) :=
    integrableOn_const (hs := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top)
  have hbound :
      ∀ᶠ ρ : ℝ in atTop, ∀ᵐ τ ∂(volume.restrict (Set.Ioc v₀ u)), ‖F ρ τ‖ ≤ Cbound := by
    filter_upwards [eventually_gt_atTop 0] with ρ hρ
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun τ hτ ↦ ?_
    dsimp only [F, Cbound]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hρ.le _) (fasGainCDF_nonneg J _))]
    calc
      ρ ^ (N : ℝ) * fasGainCDF J (Real.sqrt (g τ / ρ)) ≤ (1 / J.det) * (g τ) ^ N :=
        rpow_mul_fasGainCDF_sqrt_div_le hJsym hJpd (hg_pos τ hτ).le hρ
      _ ≤ (1 / J.det) * M ^ N := by
        gcongr
        · exact (hg_pos τ hτ).le
        · exact hg_le τ hτ
  have hlim_ae : ∀ᵐ τ ∂(volume.restrict (Set.Ioc v₀ u)),
      Tendsto (fun ρ : ℝ ↦ F ρ τ) atTop (𝓝 ((1 / J.det) * (g τ) ^ N)) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun τ hτ ↦ tendsto_rpow_mul_fasGainCDF_sqrt_div hJsym hJpd (hg_pos τ hτ)
  have hint_tend := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ ↦ Cbound) (Eventually.of_forall hF_meas) hbound hbound_int hlim_ae
  simp_rw [intervalIntegral.integral_of_le hv₀_le]
  refine hint_tend.congr' (Eventually.of_forall fun ρ ↦ ?_)
  dsimp only
  rw [← integral_const_mul]

/-- Exact high-SNR limit of the scaled linear-ramp average BLER for decoding $s_c$ under
$\mathcal{CN}(0, \mathbf{J})$. -/
theorem tendsto_avgBLERLinearCC_mul_rpow_atTop {N : ℕ} [NeZero N] {J : Matrix (Fin N) (Fin N) ℝ}
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {αc dc a : ℝ} (hαc : 0 < αc) (hdc : 0 < dc)
    {Nc L : ℕ} (hNc : 0 < Nc) (hL : 0 < L) :
    Tendsto
      (fun ρ : ℝ ↦ ρ ^ (N : ℝ) *
        ∫ g : Fin N → ℂ, polyanskiyBLERLinear (snrCC αc ρ dc a g) Nc L
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal))
      atTop
      (𝓝 (blerDelta Nc L * Real.sqrt L *
        ∫ τ in (max 0 (blerLowerThresh Nc L))..(blerUpperThresh Nc L),
          (1 / J.det) * (dc ^ a * τ / αc) ^ N)) := by
  let v₀ : ℝ := max 0 (blerLowerThresh Nc L)
  let u : ℝ := blerUpperThresh Nc L
  have hv₀_le : v₀ ≤ u :=
    max_le ((blerBeta_pos hNc hL).trans (blerBeta_lt_blerUpperThresh hNc hL)).le
      (blerLowerThresh_le_blerUpperThresh Nc L)
  have hda : 0 < dc ^ a := Real.rpow_pos_of_pos hdc a
  have hlim := tendsto_rpow_mul_integral_fasGainCDF hJsym hJpd hv₀_le
    (M := dc ^ a * u / αc) (g := fun τ : ℝ ↦ dc ^ a * τ / αc) (by fun_prop)
    (fun τ hτ ↦ by
      have hτ0 := (le_max_left 0 (blerLowerThresh Nc L)).trans_lt hτ.1
      positivity)
    (fun τ hτ ↦ by
      gcongr
      exact hτ.2)
  refine (hlim.const_mul (blerDelta Nc L * Real.sqrt L)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  have hint_eq := integral_polyanskiyBLERLinear_snrCC_eq
    (μ := TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal))
    (g := id) measurable_id (a := a) hαc hρ hdc hNc hL
  simp only [id_eq] at hint_eq
  rw [hint_eq, mul_left_comm (ρ ^ (N : ℝ))]
  refine congrArg (fun z ↦ blerDelta Nc L * Real.sqrt L * z) ?_
  congr 1
  refine intervalIntegral.integral_congr (E := ℝ) fun τ _ ↦ ?_
  rw [fasGainCDF_def]
  congr 2
  ext g
  exact iff_of_eq (congrArg (fasChannelGain g < ·) (congrArg Real.sqrt (div_div _ _ _)))

/-- In the single-antenna case $N = 1$ with $0 \le v_{N_c, L}$, the midpoint rule is exact and
$\rho \cdot \overline{\epsilon}_{cc,\mathrm{lin}}(\rho)$ converges to Eq. (44a). -/
theorem tendsto_avgBLERLinearCC_mul_rpow_atTop_of_dim_one {J : Matrix (Fin 1) (Fin 1) ℝ}
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {αc dc a : ℝ} (hαc : 0 < αc) (hdc : 0 < dc)
    {Nc L : ℕ} (hNc : 0 < Nc) (hL : 0 < L) (hv : 0 ≤ blerLowerThresh Nc L) :
    Tendsto
      (fun ρ : ℝ ↦ ρ ^ (1 : ℝ) *
        ∫ g : Fin 1 → ℂ, polyanskiyBLERLinear (snrCC αc ρ dc a g) Nc L
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal))
      atTop
      (𝓝 ((1 / J.det) * (dc ^ a * blerBeta Nc L / αc) ^ (1 : ℕ))) := by
  have ht := tendsto_avgBLERLinearCC_mul_rpow_atTop (a := a) hJsym hJpd hαc hdc hNc hL
  simp only [Nat.cast_one] at ht
  have hmid : blerDelta Nc L * Real.sqrt L *
      ∫ τ in (max 0 (blerLowerThresh Nc L))..(blerUpperThresh Nc L),
        (1 / J.det) * (dc ^ a * τ / αc) ^ (1 : ℕ) =
      (1 / J.det) * (dc ^ a * blerBeta Nc L / αc) ^ (1 : ℕ) := by
    rw [max_eq_right hv]
    have haff : (fun τ : ℝ ↦ (1 / J.det) * (dc ^ a * τ / αc) ^ (1 : ℕ)) =
        fun τ : ℝ ↦ ((1 / J.det) * (dc ^ a / αc)) * τ + 0 := by
      ext τ
      simp only [pow_one, add_zero]
      ring
    rw [haff, midpointIntegralApprox_affine, ← haff]
    simpa [asympBLERCC_def] using midpoint_leading_snrCC_eq_asympBLERCC J dc a αc 1 hNc hL
  rwa [hmid] at ht

/-- Strict positivity of the high-SNR leading coefficient of `avgBLERLinearCC` when
`0 < blerUpperThresh Nc L`. -/
theorem integral_leading_snrCC_pos {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ}
    (hJpd : J.PosDef) {αc dc a : ℝ} (hαc : 0 < αc) (hdc : 0 < dc)
    {Nc L : ℕ} (hNc : 0 < Nc) (hL : 0 < L) (hu : 0 < blerUpperThresh Nc L) :
    0 < blerDelta Nc L * Real.sqrt L *
      ∫ τ in (max 0 (blerLowerThresh Nc L))..(blerUpperThresh Nc L),
        (1 / J.det) * (dc ^ a * τ / αc) ^ N := by
  have hk : 0 < blerDelta Nc L * Real.sqrt L :=
    mul_pos (blerDelta_pos hNc hL) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL))
  have hv₀_lt : max 0 (blerLowerThresh Nc L) < blerUpperThresh Nc L :=
    max_lt hu (blerLowerThresh_lt_blerUpperThresh hNc hL)
  have hdet_pos : 0 < J.det := hJpd.det_pos
  have hda : 0 < dc ^ a := Real.rpow_pos_of_pos hdc a
  refine mul_pos hk (intervalIntegral.integral_pos hv₀_lt (by fun_prop) (fun τ hτ ↦ ?_) ?_)
  · have hτ0 : 0 ≤ τ := (le_max_left 0 (blerLowerThresh Nc L)).trans hτ.1.le
    positivity
  · exact ⟨blerUpperThresh Nc L, ⟨hv₀_lt.le, le_rfl⟩,
      mul_pos (one_div_pos.mpr hdet_pos) (pow_pos (div_pos (mul_pos hda hu) hαc) N)⟩

/-- Exact high-SNR limit of the scaled linear-ramp average BLER for decoding $s_e$ under
$\mathcal{CN}(0, \mathbf{J})$ when $u_{N_e, L} < \alpha_e / \alpha_c$. -/
theorem tendsto_avgBLERLinearCE_mul_rpow_atTop {N : ℕ} [NeZero N] {J : Matrix (Fin N) (Fin N) ℝ}
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {αc αe d a : ℝ} (hαc : 0 < αc) (hαe : 0 < αe)
    (hd : 0 < d) {Ne L : ℕ} (hNe : 0 < Ne) (hL : 0 < L)
    (hu_lt : blerUpperThresh Ne L < αe / αc) :
    Tendsto
      (fun ρ : ℝ ↦ ρ ^ (N : ℝ) *
        ∫ g : Fin N → ℂ, polyanskiyBLERLinear (sinrCE αc αe ρ d a g) Ne L
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal))
      atTop
      (𝓝 (blerDelta Ne L * Real.sqrt L *
        ∫ τ in (max 0 (blerLowerThresh Ne L))..(blerUpperThresh Ne L),
          (1 / J.det) * (d ^ a * τ / (αe - αc * τ)) ^ N)) := by
  let v₀ : ℝ := max 0 (blerLowerThresh Ne L)
  let u : ℝ := blerUpperThresh Ne L
  have hv₀_le : v₀ ≤ u :=
    max_le ((blerBeta_pos hNe hL).trans (blerBeta_lt_blerUpperThresh hNe hL)).le
      (blerLowerThresh_le_blerUpperThresh Ne L)
  have hda : 0 < d ^ a := Real.rpow_pos_of_pos hd a
  have hdiff_u : 0 < αe - αc * u := by
    have := (lt_div_iff₀ hαc).mp hu_lt
    linarith
  have hlim := tendsto_rpow_mul_integral_fasGainCDF hJsym hJpd hv₀_le
    (M := d ^ a * u / (αe - αc * u)) (g := fun τ : ℝ ↦ d ^ a * τ / (αe - αc * τ)) (by fun_prop)
    (fun τ hτ ↦ by
      have hτ0 := (le_max_left 0 (blerLowerThresh Ne L)).trans_lt hτ.1
      have hdiff : 0 < αe - αc * τ := by
        have := (lt_div_iff₀ hαc).mp (hτ.2.trans_lt hu_lt)
        linarith
      positivity)
    (fun τ hτ ↦ by
      have hτ0 : 0 ≤ τ := (le_max_left 0 (blerLowerThresh Ne L)).trans hτ.1.le
      have hdiff : 0 < αe - αc * τ := by
        have := (lt_div_iff₀ hαc).mp (hτ.2.trans_lt hu_lt)
        linarith
      rw [div_le_div_iff₀ hdiff hdiff_u]
      have hsub : 0 ≤ αc * (u - τ) := mul_nonneg hαc.le (sub_nonneg.mpr hτ.2)
      exact (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hda.le hτ0)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ.2 hda.le) hdiff.le))
  refine (hlim.const_mul (blerDelta Ne L * Real.sqrt L)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  have hint_eq := integral_polyanskiyBLERLinear_sinrCE_eq
    (μ := TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal))
    (g := id) measurable_id (a := a) hαc hαe hρ hd hNe hL
  simp only [id_eq] at hint_eq
  rw [hint_eq, mul_left_comm (ρ ^ (N : ℝ))]
  refine congrArg (fun z ↦ blerDelta Ne L * Real.sqrt L * z) ?_
  congr 1
  refine intervalIntegral.integral_congr (E := ℝ) fun τ hτ ↦ ?_
  rw [Set.uIcc_of_le hv₀_le] at hτ
  have hτ1 : τ < αe / αc := hτ.2.trans_lt hu_lt
  rw [ite_eq_left hτ1, fasGainCDF_def]
  congr 2
  ext g
  exact iff_of_eq (congrArg (fasChannelGain g < ·) (congrArg Real.sqrt (div_div _ _ _)))

/-- Strict positivity of the high-SNR leading coefficient of `avgBLERLinearCE` when
`0 < blerUpperThresh Ne L` and `blerUpperThresh Ne L < αe / αc`. -/
theorem integral_leading_sinrCE_pos {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ}
    (hJpd : J.PosDef) {αc αe d a : ℝ} (hαc : 0 < αc) (hd : 0 < d)
    {Ne L : ℕ} (hNe : 0 < Ne) (hL : 0 < L)
    (hu : 0 < blerUpperThresh Ne L) (hu_lt : blerUpperThresh Ne L < αe / αc) :
    0 < blerDelta Ne L * Real.sqrt L *
      ∫ τ in (max 0 (blerLowerThresh Ne L))..(blerUpperThresh Ne L),
        (1 / J.det) * (d ^ a * τ / (αe - αc * τ)) ^ N := by
  have hk : 0 < blerDelta Ne L * Real.sqrt L :=
    mul_pos (blerDelta_pos hNe hL) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL))
  have hv₀_lt : max 0 (blerLowerThresh Ne L) < blerUpperThresh Ne L :=
    max_lt hu (blerLowerThresh_lt_blerUpperThresh hNe hL)
  have hdet_pos : 0 < J.det := hJpd.det_pos
  have hda : 0 < d ^ a := Real.rpow_pos_of_pos hd a
  have hdiff_u : 0 < αe - αc * blerUpperThresh Ne L := by
    have := (lt_div_iff₀ hαc).mp hu_lt
    linarith
  have hcont : ContinuousOn
      (fun τ : ℝ ↦ (1 / J.det) * (d ^ a * τ / (αe - αc * τ)) ^ N)
      (Set.Icc (max 0 (blerLowerThresh Ne L)) (blerUpperThresh Ne L)) :=
    ContinuousOn.mul continuousOn_const (ContinuousOn.pow
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun τ hτ ↦ by
        have := (lt_div_iff₀ hαc).mp (hτ.2.trans_lt hu_lt)
        linarith) N)
  refine mul_pos hk (intervalIntegral.integral_pos hv₀_lt hcont (fun τ hτ ↦ ?_) ?_)
  · have hτ0 : 0 ≤ τ := (le_max_left 0 (blerLowerThresh Ne L)).trans hτ.1.le
    have hdiff : 0 < αe - αc * τ := by
      have := (lt_div_iff₀ hαc).mp (hτ.2.trans_lt hu_lt)
      linarith
    positivity
  · exact ⟨blerUpperThresh Ne L, ⟨hv₀_lt.le, le_rfl⟩,
      mul_pos (one_div_pos.mpr hdet_pos) (pow_pos (div_pos (mul_pos hda hu) hdiff_u) N)⟩

/-- Interference-limited saturation: whenever $\alpha_e / \alpha_c \le v_{N_e, L}$, the linear-ramp
average BLER for decoding $s_e$ equals $1$ for all $\rho > 0$. -/
theorem avgBLERLinearCE_eq_one_of_ge {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    {αc αe ρ d a : ℝ} (hαc : 0 < αc) (hαe : 0 < αe) (hρ : 0 < ρ) (hd : 0 < d)
    {Ne L : ℕ} (hNe : 0 < Ne) (hL : 0 < L) (hv_ge : αe / αc ≤ blerLowerThresh Ne L) :
    ∫ g : Fin N → ℂ, polyanskiyBLERLinear (sinrCE αc αe ρ d a g) Ne L
        ∂TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal) = 1 := by
  have hv_pos : 0 < blerLowerThresh Ne L := lt_of_lt_of_le (div_pos hαe hαc) hv_ge
  have hv_le : blerLowerThresh Ne L ≤ blerUpperThresh Ne L :=
    blerLowerThresh_le_blerUpperThresh Ne L
  have hk_ne : blerDelta Ne L * Real.sqrt L ≠ 0 :=
    mul_ne_zero (blerDelta_pos hNe hL).ne' (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hL)).ne'
  have hint_eq := integral_polyanskiyBLERLinear_sinrCE_eq
    (μ := TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal))
    (g := id) measurable_id (a := a) hαc hαe hρ hd hNe hL
  simp only [id_eq] at hint_eq
  rw [hint_eq, max_eq_right hv_pos.le, intervalIntegral.integral_of_le hv_le]
  have hcon : Set.EqOn
      (fun τ : ℝ ↦
        if τ < αe / αc then
          (TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal)).real
            {g : Fin N → ℂ | fasChannelGain g < Real.sqrt (d ^ a * τ / ((αe - αc * τ) * ρ))}
        else 1)
      (fun _ : ℝ ↦ (1 : ℝ))
      (Set.Ioc (blerLowerThresh Ne L) (blerUpperThresh Ne L)) := fun τ hτ ↦
    ite_eq_right (not_lt.mpr (hv_ge.trans hτ.1.le))
  rw [setIntegral_congr_fun measurableSet_Ioc hcon, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hv_le),
    blerUpperThresh_sub_blerLowerThresh, mul_inv_cancel₀ hk_ne]

/-- High-SNR interference error floor: whenever $\alpha_e / \alpha_c \le v_{N_e, L}$,
$\lim_{\rho \to \infty} \overline{\epsilon}_{ce,\mathrm{lin}}(\rho) = 1$. -/
theorem tendsto_avgBLERLinearCE_atTop_of_ge {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    {αc αe d a : ℝ} (hαc : 0 < αc) (hαe : 0 < αe) (hd : 0 < d)
    {Ne L : ℕ} (hNe : 0 < Ne) (hL : 0 < L) (hv_ge : αe / αc ≤ blerLowerThresh Ne L) :
    Tendsto
      (fun ρ : ℝ ↦
        ∫ g : Fin N → ℂ, polyanskiyBLERLinear (sinrCE αc αe ρ d a g) Ne L
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal))
      atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  exact (avgBLERLinearCE_eq_one_of_ge J hαc hαe hρ hd hNe hL hv_ge).symm

/-! ### Diversity Order = $N$ (Remark 1) -/

/-- Asymptotic diversity order
$d = \lim_{\rho \to \infty} \frac{-\log \overline{\epsilon}(\rho)}{\log \rho}$ (Remark 1). -/
def diversityOrder (f : ℝ → ℝ) (d : ℝ) : Prop :=
  Tendsto (fun ρ : ℝ ↦ -Real.log (f ρ) / Real.log ρ) atTop (𝓝 d)

/-- Defining formula for `diversityOrder`. -/
theorem diversityOrder_def (f : ℝ → ℝ) (d : ℝ) :
    diversityOrder f d ↔ Tendsto (fun ρ : ℝ ↦ -Real.log (f ρ) / Real.log ρ) atTop (𝓝 d) :=
  Iff.rfl

/-- Any positive BLER curve satisfying $\lim_{\rho \to \infty} \rho^d f(\rho) = C > 0$ has
diversity order $d$. -/
theorem diversityOrder_of_tendsto_rpow_mul {f : ℝ → ℝ} {d C : ℝ} (hC : 0 < C)
    (hf : Tendsto (fun ρ : ℝ ↦ ρ ^ d * f ρ) atTop (𝓝 C)) :
    diversityOrder f d := by
  rw [diversityOrder_def]
  have hlogC : Tendsto (fun ρ : ℝ ↦ Real.log (ρ ^ d * f ρ)) atTop (𝓝 (Real.log C)) :=
    (Real.continuousAt_log hC.ne').tendsto.comp hf
  have hquot : Tendsto (fun ρ : ℝ ↦ Real.log (ρ ^ d * f ρ) / Real.log ρ) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hlogC.mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  have hsub : Tendsto (fun ρ : ℝ ↦ d - Real.log (ρ ^ d * f ρ) / Real.log ρ) atTop (𝓝 d) := by
    simpa using tendsto_const_nhds.sub hquot
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop 1, (tendsto_order.1 hf).1 0 hC] with ρ hρ1 hprod_pos
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ1
  have hpow_pos : 0 < ρ ^ d := Real.rpow_pos_of_pos hρ_pos d
  have hf_pos : 0 < f ρ := pos_of_mul_pos_right hprod_pos hpow_pos.le
  rw [Real.log_mul hpow_pos.ne' hf_pos.ne', Real.log_rpow hρ_pos]
  field_simp [(Real.log_pos hρ1).ne']
  ring

/-- Diversity order of `asympBLERCC` equals $N$ (Remark 1). -/
theorem diversityOrder_asympBLERCC {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ}
    (hJpd : J.PosDef) {d a αc : ℝ} (hd : 0 < d) (hαc : 0 < αc) {Nc L : ℕ}
    (hNc : 0 < Nc) (hL : 0 < L) :
    diversityOrder (fun ρ ↦ asympBLERCC J d a αc ρ Nc L) (N : ℝ) := by
  have hdet_pos : 0 < J.det := hJpd.det_pos
  have hda : 0 < d ^ a := Real.rpow_pos_of_pos hd a
  have hβ : 0 < blerBeta Nc L := blerBeta_pos hNc hL
  refine diversityOrder_of_tendsto_rpow_mul
    (by positivity : 0 < (1 / J.det) * (d ^ a * blerBeta Nc L / αc) ^ N) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  rw [asympBLERCC_def, Real.rpow_natCast, div_pow, div_pow, mul_pow, mul_pow]
  field_simp [hαc.ne', pow_ne_zero N hρ.ne']

/-- Diversity order of `asympBLERCE` equals $N$ when $\beta_{N_e, L} < \alpha_e / \alpha_c$
(Remark 1). -/
theorem diversityOrder_asympBLERCE {N : ℕ} {J : Matrix (Fin N) (Fin N) ℝ}
    (hJpd : J.PosDef) {d a αc αe : ℝ} (hd : 0 < d) (hαc : 0 < αc) {Ne L : ℕ}
    (hNe : 0 < Ne) (hL : 0 < L) (hβ_lt : blerBeta Ne L < αe / αc) :
    diversityOrder (fun ρ ↦ asympBLERCE J d a αc αe ρ Ne L) (N : ℝ) := by
  have hdet_pos : 0 < J.det := hJpd.det_pos
  have hda : 0 < d ^ a := Real.rpow_pos_of_pos hd a
  have hβ : 0 < blerBeta Ne L := blerBeta_pos hNe hL
  have hdiff : 0 < αe - αc * blerBeta Ne L := by
    have := (lt_div_iff₀ hαc).mp hβ_lt
    linarith
  refine diversityOrder_of_tendsto_rpow_mul
    (by positivity : 0 < (1 / J.det) * (d ^ a * blerBeta Ne L / (αe - αc * blerBeta Ne L)) ^ N) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  rw [asympBLERCE_def, ite_eq_left hβ_lt, Real.rpow_natCast,
    show αe * ρ - αc * ρ * blerBeta Ne L = (αe - αc * blerBeta Ne L) * ρ by ring,
    div_pow, div_pow, mul_pow, mul_pow]
  field_simp [hdiff.ne', pow_ne_zero N hρ.ne']

/-- Diversity order of `avgBLERLinearCC` equals $N$ when $0 < u_{N_c, L}$ (Remark 1). -/
theorem diversityOrder_avgBLERLinearCC {N : ℕ} [NeZero N] {J : Matrix (Fin N) (Fin N) ℝ}
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {αc dc a : ℝ} (hαc : 0 < αc) (hdc : 0 < dc)
    {Nc L : ℕ} (hNc : 0 < Nc) (hL : 0 < L) (hu : 0 < blerUpperThresh Nc L) :
    diversityOrder
      (fun ρ : ℝ ↦
        ∫ g : Fin N → ℂ, polyanskiyBLERLinear (snrCC αc ρ dc a g) Nc L
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal))
      (N : ℝ) :=
  diversityOrder_of_tendsto_rpow_mul
    (integral_leading_snrCC_pos hJpd hαc hdc hNc hL hu)
    (tendsto_avgBLERLinearCC_mul_rpow_atTop hJsym hJpd hαc hdc hNc hL)

/-- Diversity order of `avgBLERLinearCE` equals $N$ when $0 < u_{N_e, L} < \alpha_e / \alpha_c$
(Remark 1). -/
theorem diversityOrder_avgBLERLinearCE {N : ℕ} [NeZero N] {J : Matrix (Fin N) (Fin N) ℝ}
    (hJsym : J.IsSymm) (hJpd : J.PosDef) {αc αe d a : ℝ} (hαc : 0 < αc) (hαe : 0 < αe)
    (hd : 0 < d) {Ne L : ℕ} (hNe : 0 < Ne) (hL : 0 < L)
    (hu : 0 < blerUpperThresh Ne L) (hu_lt : blerUpperThresh Ne L < αe / αc) :
    diversityOrder
      (fun ρ : ℝ ↦
        ∫ g : Fin N → ℂ, polyanskiyBLERLinear (sinrCE αc αe ρ d a g) Ne L
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal))
      (N : ℝ) :=
  diversityOrder_of_tendsto_rpow_mul
    (integral_leading_sinrCE_pos hJpd hαc hd hNe hL hu hu_lt)
    (tendsto_avgBLERLinearCE_mul_rpow_atTop hJsym hJpd hαc hαe hd hNe hL hu_lt)

/-- Diversity order of `avgBLERLinearCE` collapses to $0$ when
$\alpha_e / \alpha_c \le v_{N_e, L}$. -/
theorem diversityOrder_avgBLERLinearCE_of_ge {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    {αc αe d a : ℝ} (hαc : 0 < αc) (hαe : 0 < αe) (hd : 0 < d)
    {Ne L : ℕ} (hNe : 0 < Ne) (hL : 0 < L) (hv_ge : αe / αc ≤ blerLowerThresh Ne L) :
    diversityOrder
      (fun ρ : ℝ ↦
        ∫ g : Fin N → ℂ, polyanskiyBLERLinear (sinrCE αc αe ρ d a g) Ne L
          ∂TauCeti.Probability.properComplexGaussianMeasure 0 (J.map Complex.ofReal))
      0 := by
  rw [diversityOrder_def]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ρ hρ
  rw [avgBLERLinearCE_eq_one_of_ge J hαc hαe hρ hd hNe hL hv_ge]
  simp

end Papers.arxiv_2310_14251

end
