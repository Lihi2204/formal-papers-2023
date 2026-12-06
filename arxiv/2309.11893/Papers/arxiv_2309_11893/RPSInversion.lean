module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Selimis, Kostas P. Peppas, George
   C. Alexandropoulos, Fotis I. Lazarakis, "On the Performance Analysis of RIS-Empowered
   Communications Over Nakagami-m Fading", arXiv:2309.11893 (v1),
   https://arxiv.org/abs/2309.11893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Fourier.HankelTransform
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Density
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2309_11893.RPSSNRStatistics
public import Papers.arxiv_2309_11893.SystemModel
public import TauCeti.Probability.Distributions.Nakagami.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Probability.Density

/-!
# Hankel Inversion PDF and CDF Laws for RPS

This module formalizes the 2D uniform-phase vector model, product Hankel characteristic function,
two-dimensional Fourier–Hankel inversion, and outage/CDF/PDF laws from Section III
(`RISCOMMLsubmitted.tex:118-135`, Eqs. (5), (7)) of Selimis, Peppas, Alexandropoulos, and Lazarakis,
*On the Performance Analysis of RIS-Empowered Communications Over Nakagami-$m$ Fading*
(`arXiv:2309.11893v1`). See `Papers.arxiv_2309_11893.RPSInversionPositivity` for the Rayleigh
witness and no-direct-link integral positivity, and `Papers.arxiv_2309_11893.RPSMoments` for the
Eq. (8) moment extraction theorems.

## Main declarations

- `rpsPDFIntegral` & `rpsCDFIntegral`: Single-integral PDF (Eq. (5)) and CDF (Eq. (7)).
- `integral_rpsPDFIntegral_eq_rpsCDFIntegral`: $\int_0^\gamma f_{\gamma_R}(u)\,\mathrm{d}u =
  F_{\gamma_R}(\gamma)$ whenever $t \mapsto t\,\|H(t)\|$ is integrable on $(0, \infty)$.
- `rpsVector` & `rpsVectorNoDirect`: 2D baseband vectors with `rpsSNR = ρ * ‖V‖²`.
- `charFun_map_polarVec2D_doubleNakagami`, `charFun_map_polarVec2D_nakagami`,
  `charFun_map_rpsVector`, `charFun_map_rpsVector_noDirect`: Exact 2D characteristic functions.
- `radialVector_map_eq_withDensity`, `radialVector_law_of_charFun_eq`,
  `rpsOutageProb_eq_rpsCDFIntegral`, `rpsCDF_eq_rpsCDFIntegral`, `rpsSNR_hasPDF_rpsPDFIntegral`
  (plus `_noDirect_` variants): 2D Fourier–Hankel inversion for outage, CDF, and Lebesgue PDF.

## Source correspondence

- Eqs. (5), (7) (`RISCOMMLsubmitted.tex:118-137`): `rpsPDFIntegral`, `rpsCDFIntegral`,
  `integral_rpsPDFIntegral_eq_rpsCDFIntegral`, `rpsOutageProb_eq_rpsCDFIntegral`,
  `rpsCDF_eq_rpsCDFIntegral`, `rpsSNR_hasPDF_rpsPDFIntegral` (and `_noDirect_` variants).
-/

namespace Papers.arxiv_2309_11893

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology NNReal ENNReal InnerProductSpace FourierTransform ComplexOrder

public section

/-! ### Single-Integral PDF and CDF of $\gamma_R$ (Eqs. (5), (7)) -/

/-- Single-integral PDF of $\gamma_R$ under isotropic phase shifts (Eq. (5)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def rpsPDFIntegral (ρ : ℝ) (H : ℝ → ℝ) (γ : ℝ) : ℝ :=
  (1 / (2 * ρ)) * ∫ t in Ioi (0 : ℝ), t * Real.besselJ 0 (t * Real.sqrt (γ / ρ)) * H t

/-- Unfolding lemma for `rpsPDFIntegral`. -/
theorem rpsPDFIntegral_def (ρ : ℝ) (H : ℝ → ℝ) (γ : ℝ) :
    rpsPDFIntegral ρ H γ =
      (1 / (2 * ρ)) * ∫ t in Ioi (0 : ℝ), t * Real.besselJ 0 (t * Real.sqrt (γ / ρ)) * H t :=
  rfl

/-- Single-integral CDF of $\gamma_R$ under isotropic phase shifts
(Eq. (7)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def rpsCDFIntegral (ρ : ℝ) (H : ℝ → ℝ) (γ : ℝ) : ℝ :=
  Real.sqrt (γ / ρ) * ∫ t in Ioi (0 : ℝ), Real.besselJ 1 (t * Real.sqrt (γ / ρ)) * H t

/-- Unfolding lemma for `rpsCDFIntegral`. -/
theorem rpsCDFIntegral_def (ρ : ℝ) (H : ℝ → ℝ) (γ : ℝ) :
    rpsCDFIntegral ρ H γ =
      Real.sqrt (γ / ρ) * ∫ t in Ioi (0 : ℝ), Real.besselJ 1 (t * Real.sqrt (γ / ρ)) * H t :=
  rfl

private lemma continuous_besselJ_zero_comp {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : Continuous f) : Continuous fun x ↦ Real.besselJ 0 (f x) := by
  simpa [Function.comp_def] using (Real.continuous_besselJ_int 0).comp hf

private lemma continuous_besselJ_one_comp {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : Continuous f) : Continuous fun x ↦ Real.besselJ 1 (f x) := by
  simpa [Function.comp_def] using (Real.continuous_besselJ_int 1).comp hf

private lemma norm_t_besselJ0_mul_le {t : ℝ} (ht : 0 < t) (r h : ℝ) :
    ‖t * Real.besselJ 0 (t * r) * h‖ ≤ t * ‖h‖ := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht, Real.norm_eq_abs]
  have hb0 : |Real.besselJ 0 (t * r)| ≤ 1 := by simpa using Real.abs_besselJ_int_le_one 0 (t * r)
  calc t * |Real.besselJ 0 (t * r)| * |h| ≤ t * 1 * |h| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb0 ht.le) (abs_nonneg _)
    _ = t * |h| := by ring

private lemma integrableOn_mul_besselJ_zero_mul {H : ℝ → ℝ}
    (hH_meas : AEStronglyMeasurable H (volume.restrict (Ioi 0)))
    (hH_int : IntegrableOn (fun t ↦ t * ‖H t‖) (Ioi 0)) (r : ℝ) :
    IntegrableOn (fun t ↦ t * Real.besselJ 0 (t * r) * H t) (Ioi 0) := by
  have hcont : Continuous fun t : ℝ ↦ t * Real.besselJ 0 (t * r) :=
    continuous_id.mul (continuous_besselJ_zero_comp (continuous_id.mul_const r))
  refine hH_int.mono' (hcont.aestronglyMeasurable.mul hH_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_t_besselJ0_mul_le ht r (H t)

private lemma integral_u_mul_besselJ_zero_sub_gamma {ρ t γ : ℝ} (hρ : 0 < ρ) (ht : 0 < t)
    (hγ : 0 < γ) :
    ∫ u in (0 : ℝ)..γ, (1 / (2 * ρ)) * (t * Real.besselJ 0 (t * Real.sqrt (u / ρ))) =
      Real.sqrt (γ / ρ) * Real.besselJ 1 (t * Real.sqrt (γ / ρ)) := by
  let g : ℝ → ℝ := fun u ↦ Real.sqrt (u / ρ) * Real.besselJ 1 (t * Real.sqrt (u / ρ))
  have hg_deriv : ∀ u ∈ Ioo (0 : ℝ) γ,
      HasDerivAt g ((1 / (2 * ρ)) * (t * Real.besselJ 0 (t * Real.sqrt (u / ρ)))) u := by
    intro u hu
    have hur_pos : 0 < u / ρ := div_pos hu.1 hρ
    have hsqrt : HasDerivAt (fun x ↦ Real.sqrt (x / ρ)) (1 / ρ / (2 * Real.sqrt (u / ρ))) u :=
      ((hasDerivAt_id' u).div_const ρ).sqrt hur_pos.ne'
    have harg : t * Real.sqrt (u / ρ) ≠ 0 := by positivity
    have hb1 : HasDerivAt (Real.besselJ 1) (Real.besselJ 0 (t * Real.sqrt (u / ρ)) -
        1 / (t * Real.sqrt (u / ρ)) * Real.besselJ 1 (t * Real.sqrt (u / ρ)))
        (t * Real.sqrt (u / ρ)) := by
      have h0 := Real.hasDerivAt_besselJ_int 1 (t * Real.sqrt (u / ρ))
      have hrec := Real.two_mul_self_mul_besselJ (1 : ℝ) (t * Real.sqrt (u / ρ))
      simp only [Int.cast_one] at h0
      rw [show (1 : ℝ) - 1 = 0 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num] at h0 hrec
      exact h0.congr_deriv (by field_simp [harg]; linarith)
    have hrad := (hasDerivAt_id' (t * Real.sqrt (u / ρ))).mul hb1
    have hcomp := (hrad.comp u (hsqrt.const_mul t)).const_mul t⁻¹
    have hrew : (fun y ↦ t⁻¹ * (((fun x ↦ x) * Real.besselJ 1) ∘
        fun y ↦ t * Real.sqrt (y / ρ)) y) = g := by
      ext x; simp only [Function.comp_apply, Pi.mul_apply, g]; field_simp [ht.ne']
    have hsq_ne : Real.sqrt (u / ρ) ≠ 0 := (Real.sqrt_pos.mpr hur_pos).ne'
    exact (hrew ▸ hcomp).congr_deriv (by field_simp [ht.ne', hρ.ne', hsq_ne]; ring)
  have hsqrt_cont : Continuous fun u : ℝ ↦ Real.sqrt (u / ρ) :=
    Real.continuous_sqrt.comp (continuous_id.div_const ρ)
  have hg_cont : Continuous g :=
    hsqrt_cont.mul (continuous_besselJ_one_comp (continuous_const.mul hsqrt_cont))
  have hint_c : Continuous fun u ↦ (1 / (2 * ρ)) * (t * Real.besselJ 0 (t * Real.sqrt (u / ρ))) :=
    continuous_const.mul (continuous_const.mul
      (continuous_besselJ_zero_comp (continuous_const.mul hsqrt_cont)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hγ.le hg_cont.continuousOn hg_deriv
    (hint_c.intervalIntegrable 0 γ), show g 0 = 0 by simp [g], sub_zero]

/-- Fundamental relation between the RPS PDF integral (Eq. (5)) and CDF integral (Eq. (7)):
$\int_0^\gamma f_{\gamma_R}(u)\,\mathrm{d}u = F_{\gamma_R}(\gamma)$. -/
theorem integral_rpsPDFIntegral_eq_rpsCDFIntegral {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    {H : ℝ → ℝ} (hH_meas : AEStronglyMeasurable H (volume.restrict (Ioi 0)))
    (hH_int : IntegrableOn (fun t ↦ t * ‖H t‖) (Ioi 0)) :
    ∫ u in (0 : ℝ)..γ, rpsPDFIntegral ρ H u = rpsCDFIntegral ρ H γ := by
  rw [intervalIntegral.integral_of_le hγ.le]; simp_rw [rpsPDFIntegral_def]; rw [rpsCDFIntegral_def]
  have hcb : Continuous fun p : ℝ × ℝ ↦ p.2 * Real.besselJ 0 (p.2 * Real.sqrt (p.1 / ρ)) :=
    continuous_snd.mul (continuous_besselJ_zero_comp
      (continuous_snd.mul (Real.continuous_sqrt.comp (continuous_fst.div_const ρ))))
  have hH_snd : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ H p.2)
      ((volume.restrict (Ioc 0 γ)).prod (volume.restrict (Ioi 0))) :=
    hH_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have h_slice := fun u ↦ integrableOn_mul_besselJ_zero_mul hH_meas hH_int (Real.sqrt (u / ρ))
  have h_prod_int : Integrable (Function.uncurry fun u t ↦
        (1 / (2 * ρ)) * (t * Real.besselJ 0 (t * Real.sqrt (u / ρ)) * H t))
      ((volume.restrict (Ioc 0 γ)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff]
    · refine ⟨ae_of_all _ fun u ↦ (h_slice u).const_mul (1 / (2 * ρ)), ?_⟩
      refine Integrable.mono' (g := fun _ ↦ (1 / (2 * ρ)) * ∫ t in Ioi (0 : ℝ), t * ‖H t‖)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ((hcb.aestronglyMeasurable.mul hH_snd).const_mul _ |>.norm.integral_prod_right')
        (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have h_simp : (∫ t in Ioi (0 : ℝ), ‖Function.uncurry
            (fun u t ↦ (1 / (2 * ρ)) * (t * Real.besselJ 0 (t * Real.sqrt (u / ρ)) * H t))
            (u, t)‖) = (1 / (2 * ρ)) *
            ∫ t in Ioi (0 : ℝ), ‖t * Real.besselJ 0 (t * Real.sqrt (u / ρ)) * H t‖ := by
        simp_rw [Function.uncurry_apply_pair, norm_mul, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < 1 / (2 * ρ))]; exact integral_const_mul _ _
      rw [h_simp]
      refine mul_le_mul_of_nonneg_left (integral_mono_ae (h_slice u).norm hH_int ?_) (by positivity)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact norm_t_besselJ0_mul_le ht _ (H t)
    · exact (hcb.aestronglyMeasurable.mul hH_snd).const_mul _
  simp_rw [← integral_const_mul]; rw [integral_integral_swap h_prod_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have hinner : ∫ u in Ioc (0 : ℝ) γ, (1 / (2 * ρ)) *
      (t * Real.besselJ 0 (t * Real.sqrt (u / ρ)) * H t) =
      (∫ u in (0 : ℝ)..γ, (1 / (2 * ρ)) * (t * Real.besselJ 0 (t * Real.sqrt (u / ρ)))) * H t := by
    rw [← intervalIntegral.integral_of_le hγ.le, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [hinner, integral_u_mul_besselJ_zero_sub_gamma hρ ht hγ]; ring

/-! ### 2D Vector Model and Characteristic Functions -/

/-- 2D Euclidean baseband channel vector with direct link in `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def rpsVector {Ω₀ ι : Type*} (s : Finset ι) (H G phi : ι → Ω₀ → ℝ)
    (Hd phiD : Ω₀ → ℝ) (ω : Ω₀) : EuclideanSpace ℝ (Fin 2) :=
  (∑ n ∈ s, MeasureTheory.polarVec2D (H n ω * G n ω) (phi n ω)) +
    MeasureTheory.polarVec2D (Hd ω) (phiD ω)

/-- Evaluation lemma for `rpsVector`. -/
@[simp] theorem rpsVector_apply {Ω₀ ι : Type*} (s : Finset ι) (H G phi : ι → Ω₀ → ℝ)
    (Hd phiD : Ω₀ → ℝ) (ω : Ω₀) :
    rpsVector s H G phi Hd phiD ω =
      (∑ n ∈ s, MeasureTheory.polarVec2D (H n ω * G n ω) (phi n ω)) +
        MeasureTheory.polarVec2D (Hd ω) (phiD ω) := by rw [rpsVector]

/-- Unfolding lemma for `rpsVector`. -/
theorem rpsVector_def {Ω₀ ι : Type*} (s : Finset ι) (H G phi : ι → Ω₀ → ℝ) (Hd phiD : Ω₀ → ℝ) :
    rpsVector s H G phi Hd phiD = fun ω ↦
      (∑ n ∈ s, MeasureTheory.polarVec2D (H n ω * G n ω) (phi n ω)) +
        MeasureTheory.polarVec2D (Hd ω) (phiD ω) :=
  funext (rpsVector_apply s H G phi Hd phiD)

/-- 2D Euclidean baseband channel vector without a direct link in `EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def rpsVectorNoDirect {Ω₀ ι : Type*} (s : Finset ι) (H G phi : ι → Ω₀ → ℝ)
    (ω : Ω₀) : EuclideanSpace ℝ (Fin 2) :=
  ∑ n ∈ s, MeasureTheory.polarVec2D (H n ω * G n ω) (phi n ω)

/-- Evaluation lemma for `rpsVectorNoDirect`. -/
@[simp] theorem rpsVector_noDirect_apply {Ω₀ ι : Type*} (s : Finset ι) (H G phi : ι → Ω₀ → ℝ)
    (ω : Ω₀) :
    rpsVectorNoDirect s H G phi ω =
      ∑ n ∈ s, MeasureTheory.polarVec2D (H n ω * G n ω) (phi n ω) := by rw [rpsVectorNoDirect]

/-- Unfolding lemma for `rpsVectorNoDirect`. -/
theorem rpsVector_noDirect_def {Ω₀ ι : Type*} (s : Finset ι) (H G phi : ι → Ω₀ → ℝ) :
    rpsVectorNoDirect s H G phi = fun ω ↦
      ∑ n ∈ s, MeasureTheory.polarVec2D (H n ω * G n ω) (phi n ω) :=
  funext (rpsVector_noDirect_apply s H G phi)

private lemma polarVec2D_re_im (r θ : ℝ) :
    ((r : ℂ) * Complex.exp (Complex.I * θ)).re = MeasureTheory.polarVec2D r θ 0 ∧
      ((r : ℂ) * Complex.exp (Complex.I * θ)).im = MeasureTheory.polarVec2D r θ 1 := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im]

/-- Identification of the scalar RPS SNR (Eq. (2)) with $\rho\,\|\mathrm{rpsVector}\|^2$. -/
theorem rpsSNR_eq_mul_sq_norm_rpsVector {Ω₀ ι : Type*} (s : Finset ι) (ρ : ℝ)
    (H G phi : ι → Ω₀ → ℝ) (Hd phiD : Ω₀ → ℝ) (ω : Ω₀) :
    rpsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) (fun n ↦ phi n ω) (Hd ω) (phiD ω) =
      ρ * ‖rpsVector s H G phi Hd phiD ω‖ ^ 2 := by
  rw [rpsSNR_def, rpsVector_apply]; congr 1
  set z : ℂ := (∑ n ∈ s, ((H n ω * G n ω : ℝ) : ℂ) * Complex.exp (Complex.I * phi n ω)) +
    (Hd ω : ℂ) * Complex.exp (Complex.I * phiD ω)
  set v : EuclideanSpace ℝ (Fin 2) :=
    (∑ n ∈ s, MeasureTheory.polarVec2D (H n ω * G n ω) (phi n ω)) +
      MeasureTheory.polarVec2D (Hd ω) (phiD ω)
  have hre : z.re = v 0 := by
    simp only [z, v, Complex.add_re, Complex.re_sum, PiLp.add_apply]
    change _ + _ = (∑ n ∈ s, MeasureTheory.polarVec2D (H n ω * G n ω) (phi n ω)).ofLp 0 + _
    rw [WithLp.ofLp_sum, Finset.sum_apply]; exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun n _ ↦ (polarVec2D_re_im (H n ω * G n ω) (phi n ω)).1)
      (polarVec2D_re_im (Hd ω) (phiD ω)).1
  have him : z.im = v 1 := by
    simp only [z, v, Complex.add_im, Complex.im_sum, PiLp.add_apply]
    change _ + _ = (∑ n ∈ s, MeasureTheory.polarVec2D (H n ω * G n ω) (phi n ω)).ofLp 1 + _
    rw [WithLp.ofLp_sum, Finset.sum_apply]; exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun n _ ↦ (polarVec2D_re_im (H n ω * G n ω) (phi n ω)).2)
      (polarVec2D_re_im (Hd ω) (phiD ω)).2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hre, him]; ring

/-- Identification of the no-direct-link RPS SNR with $\rho\,\|\mathrm{rpsVectorNoDirect}\|^2$.
-/
theorem rpsSNR_noDirect_eq_mul_sq_norm_rpsVector {Ω₀ ι : Type*} (s : Finset ι) (ρ : ℝ)
    (H G phi : ι → Ω₀ → ℝ) (phiD : Ω₀ → ℝ) (ω : Ω₀) :
    rpsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) (fun n ↦ phi n ω) 0 (phiD ω) =
      ρ * ‖rpsVectorNoDirect s H G phi ω‖ ^ 2 := by
  simpa [rpsVector_apply, rpsVector_noDirect_apply] using
    rpsSNR_eq_mul_sq_norm_rpsVector s ρ H G phi (fun _ ↦ 0) phiD ω

/-- Polar representation of any vector in `EuclideanSpace ℝ (Fin 2)` with angle in $[0, 2\pi)$. -/
theorem exists_polarVec2D_Ico (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 2 * π ∧ MeasureTheory.polarVec2D ‖x‖ θ = x := by
  let z : ℂ := (x 0 : ℂ) + Complex.I * (x 1 : ℂ)
  have hnorm : ‖z‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg x)).mp (by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; simp [z]; ring)
  have harg : MeasureTheory.polarVec2D ‖x‖ (Complex.arg z) = x := by
    ext i; fin_cases i <;> simp [MeasureTheory.polarVec2D_apply_zero,
      MeasureTheory.polarVec2D_apply_one, ← hnorm, z]
  by_cases h0 : 0 ≤ Complex.arg z
  · exact ⟨Complex.arg z, h0, (Complex.arg_le_pi z).trans_lt (by linarith [Real.pi_pos]), harg⟩
  · exact ⟨Complex.arg z + 2 * π, by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos],
      by linarith [not_le.mp h0], by rw [MeasureTheory.polarVec2D_add_two_pi, harg]⟩

private lemma aemeasurable_finset_sum {Ω₀ κ E : Type*} [MeasurableSpace Ω₀]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P : Measure Ω₀} (F : Finset κ) {V : κ → Ω₀ → E} (hV : ∀ k ∈ F, AEMeasurable (V k) P) :
    AEMeasurable (fun ω ↦ ∑ k ∈ F, V k ω) P := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [aemeasurable_const]
  | @insert a F' ha ih =>
    have hadd : AEMeasurable (fun ω ↦ V a ω + ∑ k ∈ F', V k ω) P := AEMeasurable.add
      (hV a (Finset.mem_insert_self a F')) (ih fun k hk ↦ hV k (Finset.mem_insert_of_mem hk))
    simpa only [Finset.sum_insert ha] using hadd

/-- Almost-everywhere measurability of `rpsVectorNoDirect`. -/
theorem aemeasurable_rpsVector_noDirect {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} (s : Finset ι) {H G phi : ι → Ω₀ → ℝ}
    (hH : ∀ n ∈ s, AEMeasurable (H n) P) (hG : ∀ n ∈ s, AEMeasurable (G n) P)
    (hphi : ∀ n ∈ s, AEMeasurable (phi n) P) : AEMeasurable (rpsVectorNoDirect s H G phi) P := by
  rw [rpsVector_noDirect_def]
  exact aemeasurable_finset_sum s fun n hn ↦ MeasureTheory.measurable_polarVec2D.comp_aemeasurable
    (((hH n hn).mul (hG n hn)).prodMk (hphi n hn))

/-- Almost-everywhere measurability of `rpsVector`. -/
theorem aemeasurable_rpsVector {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    (s : Finset ι) {H G phi : ι → Ω₀ → ℝ} {Hd phiD : Ω₀ → ℝ}
    (hH : ∀ n ∈ s, AEMeasurable (H n) P) (hG : ∀ n ∈ s, AEMeasurable (G n) P)
    (hphi : ∀ n ∈ s, AEMeasurable (phi n) P) (hHd : AEMeasurable Hd P)
    (hphiD : AEMeasurable phiD P) : AEMeasurable (rpsVector s H G phi Hd phiD) P := by
  rw [rpsVector_def]
  have h1 := aemeasurable_rpsVector_noDirect s hH hG hphi; rw [rpsVector_noDirect_def] at h1
  exact (h1.add (MeasureTheory.measurable_polarVec2D.comp_aemeasurable
    (hHd.prodMk hphiD))).congr (ae_of_all _ fun _ ↦ rfl)

private lemma charFun_map_polarVec2D_radial {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {X phi : Ω₀ → ℝ} (hX_ae : AEMeasurable X P)
    (hphi : HasLaw phi (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hindep : IndepFun X phi P) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, Complex.exp (Complex.I * ⟪ξ, MeasureTheory.polarVec2D (X ω) (phi ω)⟫_ℝ) ∂P =
      ((∫ ω, Real.besselJ 0 (‖ξ‖ * X ω) ∂P : ℝ) : ℂ) := by
  obtain ⟨θ₀, _, _, hθ₀_eq⟩ := exists_polarVec2D_Ico ξ
  let μX : Measure ℝ := P.map X; let μφ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 (2 * π)
  have hpair := (indepFun_iff_hasLaw_prodMk_prod ⟨hX_ae, rfl⟩ hphi).mp hindep
  let F : ℝ × ℝ → ℂ := fun p ↦ Complex.exp (Complex.I * ((‖ξ‖ * p.1) * Real.cos (p.2 - θ₀)))
  have hF_cont : Continuous F := by fun_prop
  have : IsProbabilityMeasure μφ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity)
  have : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff hX_ae).mpr ‹IsProbabilityMeasure P›
  have hF_int : Integrable F (μX.prod μφ) := (integrable_const (1 : ℝ)).mono'
    hF_cont.aestronglyMeasurable (ae_of_all _ fun p ↦ by
      dsimp only [F]
      rw [show Complex.I * ((‖ξ‖ : ℂ) * (p.1 : ℂ) * (Real.cos (p.2 - θ₀) : ℂ)) =
          ((‖ξ‖ * p.1 * Real.cos (p.2 - θ₀) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  have h_rewrite :
      (fun ω ↦ Complex.exp (Complex.I * ⟪ξ, MeasureTheory.polarVec2D (X ω) (phi ω)⟫_ℝ)) =
        fun ω ↦ F (X ω, phi ω) := by
    ext ω; dsimp only [F]
    conv_lhs => rw [← hθ₀_eq, MeasureTheory.inner_polarVec2D, ← Real.cos_neg (θ₀ - phi ω), neg_sub]
    push_cast; ring_nf
  have hcomp := hpair.integral_comp hF_cont.aestronglyMeasurable
  dsimp only [Function.comp_def] at hcomp; rw [h_rewrite, hcomp, integral_prod _ hF_int]
  have h_inner : ∀ x : ℝ, (∫ θ : ℝ, F (x, θ) ∂μφ) = ((Real.besselJ 0 (‖ξ‖ * x) : ℝ) : ℂ) :=
    fun x ↦ by
      dsimp only [F, μφ]
      rw [TauCeti.Probability.integral_uniformMeasure (by positivity : (0 : ℝ) ≤ 2 * π), sub_zero]
      have hbes := Complex.integral_exp_angular_add_besselJ_zero_two_pi 0 θ₀ ((‖ξ‖ * x : ℝ) : ℂ)
      have hmatch : (∫ θ in (0 : ℝ)..(2 * π),
            Complex.exp (Complex.I * ((‖ξ‖ : ℂ) * (x : ℂ) * (Real.cos (θ - θ₀) : ℂ)))) =
          ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (Complex.I * ((0 : ℤ) * θ +
            ((‖ξ‖ * x : ℝ) : ℂ) * Real.cos (θ - θ₀))) :=
        intervalIntegral.integral_congr fun θ _ ↦ by simp
      rw [hmatch, hbes, zpow_zero, ← Real.ofReal_besselJ_intCast 0]
      simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
      field_simp [show (2 * (π : ℂ)) ≠ 0 from
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
  simp_rw [h_inner]
  have hbes_cont : Continuous fun x : ℝ ↦ Real.besselJ 0 (‖ξ‖ * x) :=
    continuous_besselJ_zero_comp (continuous_const.mul continuous_id)
  have hint_bes : Integrable (fun x : ℝ ↦ Real.besselJ 0 (‖ξ‖ * x)) μX :=
    (integrable_const (1 : ℝ)).mono' hbes_cont.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; simpa using Real.abs_besselJ_int_le_one 0 (‖ξ‖ * x))
  have hid := Complex.ofRealCLM.integral_comp_comm hint_bes
  simp only [Complex.ofRealCLM_apply] at hid
  rw [hid, integral_map hX_ae hbes_cont.aestronglyMeasurable]

/-- Characteristic value of a single uniform-phase double-Nakagami path vector (Eqs. (5), (6b)). -/
theorem charFun_map_polarVec2D_doubleNakagami {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {H G phi : Ω₀ → ℝ} {mH mG ΩH ΩG : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG)
    (hH : HasLaw H (TauCeti.Probability.nakagamiMeasure mH ΩH) P)
    (hG : HasLaw G (TauCeti.Probability.nakagamiMeasure mG ΩG) P)
    (hphi : HasLaw phi (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hindepHG : IndepFun H G P) (hindepHGphi : IndepFun (fun ω ↦ H ω * G ω) phi P)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, Complex.exp (Complex.I * ⟪ξ, MeasureTheory.polarVec2D (H ω * G ω) (phi ω)⟫_ℝ) ∂P =
      (doubleNakagamiHankelTransform mH mG ΩH ΩG ‖ξ‖ : ℂ) := by
  have hHG_ae : AEMeasurable (fun ω ↦ H ω * G ω) P :=
    (hH.aemeasurable.mul hG.aemeasurable).congr (ae_of_all _ fun _ ↦ rfl)
  rw [charFun_map_polarVec2D_radial hHG_ae hphi hindepHGphi ξ]
  exact congrArg Complex.ofReal
    (hankelTransform_doubleNakagami_eq_ordinaryHypergeometric hmH hmG hΩH hΩG hH hG hindepHG)

/-- Characteristic value of a single uniform-phase Nakagami direct-link vector (Eqs. (5), (6a)). -/
theorem charFun_map_polarVec2D_nakagami {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {Hd phiD : Ω₀ → ℝ} {mHd ΩHd : ℝ}
    (hmHd : 0 < mHd) (hΩHd : 0 < ΩHd)
    (hHd : HasLaw Hd (TauCeti.Probability.nakagamiMeasure mHd ΩHd) P)
    (hphiD : HasLaw phiD (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hindepD : IndepFun Hd phiD P) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, Complex.exp (Complex.I * ⟪ξ, MeasureTheory.polarVec2D (Hd ω) (phiD ω)⟫_ℝ) ∂P =
      (nakagamiHankelTransform mHd ΩHd ‖ξ‖ : ℂ) := by
  rw [charFun_map_polarVec2D_radial hHd.aemeasurable hphiD hindepD ξ]; congr 1
  have hbes_cont : Continuous fun x : ℝ ↦ Real.besselJ 0 (‖ξ‖ * x) :=
    continuous_besselJ_zero_comp (continuous_const.mul continuous_id)
  have hid := hHd.integral_comp hbes_cont.aestronglyMeasurable
  dsimp only [Function.comp_def] at hid
  rw [hid, TauCeti.Probability.nakagamiMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_nakagamiPDF mHd ΩHd)
      (ae_of_all _ fun x ↦ by simp [TauCeti.Probability.nakagamiPDF_eq_ofReal])]
  have hae : (fun x : ℝ ↦ (TauCeti.Probability.nakagamiPDF mHd ΩHd x).toReal •
        Real.besselJ 0 (‖ξ‖ * x)) =ᵐ[volume]
      Set.indicator (Ioi 0) (fun x ↦ Real.besselJ 0 (‖ξ‖ * x) *
        TauCeti.Probability.nakagamiPDFReal mHd ΩHd x) := by
    filter_upwards with x; rw [TauCeti.Probability.toReal_nakagamiPDF, smul_eq_mul, mul_comm]
    by_cases hx : x ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx,
        TauCeti.Probability.nakagamiPDFReal_of_nonpos (not_lt.mp hx), mul_zero]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi, ← hankelTransform_apply,
    hankelTransform_nakagamiPDFReal_eq_kummerM hmHd hΩHd]

private lemma charFun_map_finset_sum_of_iIndepFun {Ω₀ κ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} (F : Finset κ)
    {V : κ → Ω₀ → EuclideanSpace ℝ (Fin 2)} (hV_ae : ∀ k ∈ F, AEMeasurable (V k) P)
    (hindep : iIndepFun (fun k : F ↦ V k.1) P) (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun (P.map (fun ω ↦ ∑ k ∈ F, V k ω)) ξ =
      ∏ k ∈ F, ∫ ω, Complex.exp (Complex.I * ⟪ξ, V k ω⟫_ℝ) ∂P := by
  rw [charFun_apply, integral_map (aemeasurable_finset_sum F hV_ae) (by fun_prop)]
  have hrew : (fun ω ↦ Complex.exp (⟪∑ k ∈ F, V k ω, ξ⟫_ℝ * Complex.I)) =
      fun ω ↦ ∏ k : F, Complex.exp (Complex.I * (⟪ξ, V k.1 ω⟫_ℝ : ℂ)) := by
    ext ω; rw [sum_inner, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
      ← Finset.prod_coe_sort F]
    exact Finset.prod_congr rfl fun k _ ↦ by congr 1; rw [real_inner_comm]; ring
  rw [hrew, hindep.integral_fun_prod_comp (fun k ↦ hV_ae k.1 k.2)
    (fun k ↦ (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (⟪ξ, v⟫_ℝ : ℂ))).aestronglyMeasurable), ← Finset.prod_coe_sort F]

/-- Product Hankel characteristic function of `rpsVector` (with direct link, Eq. (5)). -/
theorem charFun_map_rpsVector {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] (s : Finset ι) {H G phi : ι → Ω₀ → ℝ} {Hd phiD : Ω₀ → ℝ}
    {mH mG ΩH ΩG : ι → ℝ} {mHd ΩHd : ℝ} (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n) (hmHd : 0 < mHd) (hΩHd : 0 < ΩHd)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hphi : ∀ n ∈ s, HasLaw (phi n) (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hHd : HasLaw Hd (TauCeti.Probability.nakagamiMeasure mHd ΩHd) P)
    (hphiD : HasLaw phiD (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindepHGphi : ∀ n ∈ s, IndepFun (fun ω ↦ H n ω * G n ω) (phi n) P)
    (hindepD : IndepFun Hd phiD P)
    (hindepVec : iIndepFun (fun k : Option s ↦ k.elim
      (fun ω ↦ MeasureTheory.polarVec2D (Hd ω) (phiD ω))
      (fun n ω ↦ MeasureTheory.polarVec2D (H n.1 ω * G n.1 ω) (phi n.1 ω))) P)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun (P.map (rpsVector s H G phi Hd phiD)) ξ =
      (rpsCharacteristicHankel s mH mG ΩH ΩG mHd ΩHd ‖ξ‖ : ℂ) := by
  classical
  let V : Option s → Ω₀ → EuclideanSpace ℝ (Fin 2) := fun k ↦ k.elim
    (fun ω ↦ MeasureTheory.polarVec2D (Hd ω) (phiD ω))
    (fun n ω ↦ MeasureTheory.polarVec2D (H n.1 ω * G n.1 ω) (phi n.1 ω))
  have hsum_eq : rpsVector s H G phi Hd phiD =
      fun ω ↦ ∑ k ∈ (Finset.univ : Finset (Option s)), V k ω := by
    ext ω i; rw [rpsVector_apply, Fintype.sum_option, add_comm]
    simp only [V, Option.elim_none, Option.elim_some, PiLp.add_apply]; congr 1
    rw [WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply,
      ← Finset.sum_coe_sort s]
  have hV_ae : ∀ k ∈ (Finset.univ : Finset (Option s)), AEMeasurable (V k) P := fun k _ ↦
    match k with
    | none => MeasureTheory.measurable_polarVec2D.comp_aemeasurable
        (hHd.aemeasurable.prodMk hphiD.aemeasurable)
    | some n => MeasureTheory.measurable_polarVec2D.comp_aemeasurable
        (((hH n.1 n.2).aemeasurable.mul (hG n.1 n.2).aemeasurable).prodMk
          (hphi n.1 n.2).aemeasurable)
  rw [hsum_eq, charFun_map_finset_sum_of_iIndepFun Finset.univ hV_ae
    (hindepVec.precomp Subtype.val_injective) ξ,
    Fintype.prod_option, rpsCharacteristicHankel_def, Complex.ofReal_mul]
  refine congrArg₂ (· * ·) (charFun_map_polarVec2D_nakagami hmHd hΩHd hHd hphiD hindepD ξ) ?_
  rw [← Finset.prod_coe_sort s, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun n _ ↦ charFun_map_polarVec2D_doubleNakagami (hmH n.1 n.2)
    (hmG n.1 n.2) (hΩH n.1 n.2) (hΩG n.1 n.2) (hH n.1 n.2) (hG n.1 n.2) (hphi n.1 n.2)
    (hindepHG n.1 n.2) (hindepHGphi n.1 n.2) ξ

/-- Product Hankel characteristic function of `rpsVectorNoDirect` (Eq. (5)). -/
theorem charFun_map_rpsVector_noDirect {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] (s : Finset ι) {H G phi : ι → Ω₀ → ℝ} {mH mG ΩH ΩG : ι → ℝ}
    (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n) (hΩH : ∀ n ∈ s, 0 < ΩH n)
    (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hphi : ∀ n ∈ s, HasLaw (phi n) (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindepHGphi : ∀ n ∈ s, IndepFun (fun ω ↦ H n ω * G n ω) (phi n) P)
    (hindepVec : iIndepFun (fun (n : s) ω ↦
      MeasureTheory.polarVec2D (H n.1 ω * G n.1 ω) (phi n.1 ω)) P)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun (P.map (rpsVectorNoDirect s H G phi)) ξ =
      (rpsCharacteristicHankelNoDirect s mH mG ΩH ΩG ‖ξ‖ : ℂ) := by
  classical
  let V : s → Ω₀ → EuclideanSpace ℝ (Fin 2) := fun n ω ↦
    MeasureTheory.polarVec2D (H n.1 ω * G n.1 ω) (phi n.1 ω)
  have hsum_eq : rpsVectorNoDirect s H G phi = fun ω ↦ ∑ n ∈ (Finset.univ : Finset s), V n ω := by
    ext ω i; rw [rpsVector_noDirect_apply, WithLp.ofLp_sum, WithLp.ofLp_sum,
      Finset.sum_apply, Finset.sum_apply, ← Finset.sum_coe_sort s]
  have hV_ae : ∀ n ∈ (Finset.univ : Finset s), AEMeasurable (V n) P := fun n _ ↦
    MeasureTheory.measurable_polarVec2D.comp_aemeasurable
      (((hH n.1 n.2).aemeasurable.mul (hG n.1 n.2).aemeasurable).prodMk (hphi n.1 n.2).aemeasurable)
  rw [hsum_eq, charFun_map_finset_sum_of_iIndepFun Finset.univ hV_ae
    (hindepVec.precomp Subtype.val_injective) ξ,
    rpsCharacteristicHankel_noDirect_def, ← Finset.prod_coe_sort s, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun n _ ↦ charFun_map_polarVec2D_doubleNakagami (hmH n.1 n.2)
    (hmG n.1 n.2) (hΩH n.1 n.2) (hΩG n.1 n.2) (hH n.1 n.2) (hG n.1 n.2) (hphi n.1 n.2)
    (hindepHG n.1 n.2) (hindepHGphi n.1 n.2) ξ

private lemma iIndepFun_finsets_comp_map {Ω₀ κ ι' E : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace E] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {Z : κ → Ω₀ → ℝ} (hZ : ∀ k, AEMeasurable (Z k) P) (hindep : iIndepFun Z P)
    (S : ι' → Finset κ) (hdisj : Pairwise fun a b ↦ Disjoint (S a) (S b))
    (g : (j : ι') → ((k : S j) → ℝ) → E) (hg : ∀ j, Measurable (g j)) :
    iIndepFun (fun j ω ↦ g j (fun k : S j ↦ Z k.1 ω)) P := by
  classical
  let Z' : κ → Ω₀ → ℝ := fun k ↦ (hZ k).mk (Z k)
  let W : (j : ι') → Ω₀ → E := fun j ω ↦ g j (fun k : S j ↦ Z' k.1 ω)
  have hZW : ∀ j : ι', (fun ω ↦ g j (fun k : S j ↦ Z k.1 ω)) =ᵐ[P] W j := fun j ↦
    (Filter.eventually_all.mpr fun (k : S j) ↦ (hZ k.1).ae_eq_mk).mono fun ω hω ↦
      congrArg (g j) (funext hω)
  refine (iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun F sets hsets ↦ ?_).congr
    fun j ↦ (hZW j).symm
  induction F using Finset.induction with
  | empty => simp
  | @insert j₀ F' hj₀ ih =>
    have hdisj_u : Disjoint (S j₀) (F'.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]; exact fun j hj ↦ hdisj fun h ↦ hj₀ (h ▸ hj)
    have hind_two := (hindep.congr fun k ↦ (hZ k).ae_eq_mk).indepFun_finset (S j₀)
      (F'.biUnion S) hdisj_u fun k ↦ (hZ k).measurable_mk
    let Φ : ((k : F'.biUnion S) → ℝ) → ((j : F') → E) := fun u j ↦
      g j.1 (fun k ↦ u ⟨k.1, Finset.mem_biUnion.mpr ⟨j.1, j.2, k.2⟩⟩)
    have hΦ : Measurable Φ := measurable_pi_iff.mpr fun j ↦
      (hg j.1).comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    have hmul := (hind_two.comp (hg j₀) hΦ).measure_inter_preimage_eq_mul (sets j₀)
      (Set.univ.pi fun j : F' ↦ sets j.1) (hsets j₀ (Finset.mem_insert_self j₀ F'))
      (.univ_pi fun j ↦ hsets j.1 (Finset.mem_insert_of_mem j.2))
    have hpre1 : ((g j₀ ∘ fun a (k : S j₀) ↦ Z' k.1 a) ⁻¹' sets j₀) = W j₀ ⁻¹' sets j₀ := rfl
    have hpre2 : ((Φ ∘ fun a (k : F'.biUnion S) ↦ Z' k.1 a) ⁻¹' Set.univ.pi fun j : F' ↦ sets j.1) =
        ⋂ j ∈ F', W j ⁻¹' sets j := by ext ω; simp [Φ, W]
    rw [hpre1, hpre2] at hmul
    rw [Finset.set_biInter_insert, hmul, Finset.prod_insert hj₀,
      ih fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj)]

/-- Helper deriving `charFun_map_rpsVector` from a joint scalar `iIndepFun`. -/
theorem charFun_map_rpsVector_of_iIndepFun {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] (s : Finset ι) {H G phi : ι → Ω₀ → ℝ}
    {Hd phiD : Ω₀ → ℝ} {mH mG ΩH ΩG : ι → ℝ} {mHd ΩHd : ℝ}
    (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n) (hΩH : ∀ n ∈ s, 0 < ΩH n)
    (hΩG : ∀ n ∈ s, 0 < ΩG n) (hmHd : 0 < mHd) (hΩHd : 0 < ΩHd)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hphi : ∀ n ∈ s, HasLaw (phi n) (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hHd : HasLaw Hd (TauCeti.Probability.nakagamiMeasure mHd ΩHd) P)
    (hphiD : HasLaw phiD (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hindep : iIndepFun (fun k : (s × Fin 3) ⊕ Bool ↦ (match k with
      | Sum.inl (n, 0) => H n.1 | Sum.inl (n, 1) => G n.1 | Sum.inl (n, 2) => phi n.1
      | Sum.inr true => Hd | Sum.inr false => phiD : Ω₀ → ℝ)) P)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun (P.map (rpsVector s H G phi Hd phiD)) ξ =
      (rpsCharacteristicHankel s mH mG ΩH ΩG mHd ΩHd ‖ξ‖ : ℂ) := by
  classical
  let Z : (s × Fin 3) ⊕ Bool → Ω₀ → ℝ := fun k ↦ match k with
    | Sum.inl (n, 0) => H n.1 | Sum.inl (n, 1) => G n.1 | Sum.inl (n, 2) => phi n.1
    | Sum.inr true => Hd | Sum.inr false => phiD
  have hZ : ∀ k, AEMeasurable (Z k) P := fun k ↦ match k with
    | Sum.inl (n, 0) => (hH n.1 n.2).aemeasurable | Sum.inl (n, 1) => (hG n.1 n.2).aemeasurable
    | Sum.inl (n, 2) => (hphi n.1 n.2).aemeasurable
    | Sum.inr true => hHd.aemeasurable | Sum.inr false => hphiD.aemeasurable
  let S : Option s → Finset ((s × Fin 3) ⊕ Bool) := fun o ↦ o.elim
    {Sum.inr true, Sum.inr false} (fun n ↦ {Sum.inl (n, 0), Sum.inl (n, 1), Sum.inl (n, 2)})
  have hdisj : Pairwise fun a b ↦ Disjoint (S a) (S b) := fun a b hab ↦ by
    cases a <;> cases b
    · exact absurd rfl hab
    · simp [S, Finset.disjoint_left]
    · simp [S, Finset.disjoint_left]
    · simp only [S, Option.elim_some, Finset.disjoint_left, Finset.mem_insert,
        Finset.mem_singleton]
      intro x hx1 hx2; rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h <;>
        exact absurd (congrArg (fun u ↦ match u with | Sum.inl p => some p.1 | Sum.inr _ => none)
          h) (by simpa using hab)
  let g : (j : Option s) → ((k : S j) → ℝ) → EuclideanSpace ℝ (Fin 2) := fun j u ↦ match j with
    | none => MeasureTheory.polarVec2D
        (u ⟨Sum.inr true, by simp [S]⟩) (u ⟨Sum.inr false, by simp [S]⟩)
    | some n => MeasureTheory.polarVec2D
        (u ⟨Sum.inl (n, 0), by simp [S]⟩ * u ⟨Sum.inl (n, 1), by simp [S]⟩)
        (u ⟨Sum.inl (n, 2), by simp [S]⟩)
  have hg : ∀ j, Measurable (g j) := by
    rintro (_ | n) <;> dsimp only [g]
    · exact MeasureTheory.measurable_polarVec2D.comp
        (Measurable.prodMk (measurable_pi_apply _) (measurable_pi_apply _))
    · exact MeasureTheory.measurable_polarVec2D.comp (Measurable.prodMk
        (Measurable.mul (measurable_pi_apply _) (measurable_pi_apply _)) (measurable_pi_apply _))
  have hindepVec := iIndepFun_finsets_comp_map hZ hindep S hdisj g hg
  have hvec_eq : (fun j ω ↦ g j (fun k : S j ↦ Z k.1 ω)) = fun k : Option s ↦ k.elim
      (fun ω ↦ MeasureTheory.polarVec2D (Hd ω) (phiD ω))
      (fun n ω ↦ MeasureTheory.polarVec2D (H n.1 ω * G n.1 ω) (phi n.1 ω)) := by
    ext j ω i; cases j <;> simp [g, Z]
  rw [hvec_eq] at hindepVec
  exact charFun_map_rpsVector s hmH hmG hΩH hΩG hmHd hΩHd hH hG hphi hHd hphiD
    (fun n hn ↦ hindep.indepFun (by simp : Sum.inl (⟨n, hn⟩, (0 : Fin 3)) ≠ Sum.inl (⟨n, hn⟩, 1)))
    (fun n hn ↦ hindep.indepFun_mul_left₀ hZ
      (Sum.inl (⟨n, hn⟩, 0)) (Sum.inl (⟨n, hn⟩, 1)) (Sum.inl (⟨n, hn⟩, 2)) (by simp) (by simp))
    (hindep.indepFun (by simp : (Sum.inr true : (s × Fin 3) ⊕ Bool) ≠ Sum.inr false))
    hindepVec ξ

/-- Helper deriving `charFun_map_rpsVector_noDirect` from a joint scalar `iIndepFun`. -/
theorem charFun_map_rpsVector_noDirect_of_iIndepFun {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] (s : Finset ι) {H G phi : ι → Ω₀ → ℝ}
    {mH mG ΩH ΩG : ι → ℝ} (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hphi : ∀ n ∈ s, HasLaw (phi n) (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hindep : iIndepFun (fun k : s × Fin 3 ↦ (match k.2 with
      | 0 => H k.1.1 | 1 => G k.1.1 | 2 => phi k.1.1 : Ω₀ → ℝ)) P)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    charFun (P.map (rpsVectorNoDirect s H G phi)) ξ =
      (rpsCharacteristicHankelNoDirect s mH mG ΩH ΩG ‖ξ‖ : ℂ) := by
  classical
  let Z : s × Fin 3 → Ω₀ → ℝ := fun k ↦ match k.2 with
    | 0 => H k.1.1 | 1 => G k.1.1 | 2 => phi k.1.1
  have hZ : ∀ k, AEMeasurable (Z k) P := fun ⟨n, c⟩ ↦ by
    fin_cases c
    · exact (hH n.1 n.2).aemeasurable
    · exact (hG n.1 n.2).aemeasurable
    · exact (hphi n.1 n.2).aemeasurable
  let S : s → Finset (s × Fin 3) := fun n ↦ {(n, 0), (n, 1), (n, 2)}
  have hdisj : Pairwise fun a b ↦ Disjoint (S a) (S b) := fun a b hab ↦ by
    simp only [S, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl | rfl) (h | h | h) <;> exact absurd (congrArg Prod.fst h) hab
  let g : (n : s) → ((k : S n) → ℝ) → EuclideanSpace ℝ (Fin 2) := fun n u ↦
    MeasureTheory.polarVec2D
      (u ⟨(n, 0), by simp [S]⟩ * u ⟨(n, 1), by simp [S]⟩) (u ⟨(n, 2), by simp [S]⟩)
  have hg : ∀ n, Measurable (g n) := fun n ↦ by
    dsimp only [g]; exact MeasureTheory.measurable_polarVec2D.comp (Measurable.prodMk
      (Measurable.mul (measurable_pi_apply _) (measurable_pi_apply _)) (measurable_pi_apply _))
  have hindepVec := iIndepFun_finsets_comp_map hZ hindep S hdisj g hg
  have hvec_eq : (fun n ω ↦ g n (fun k : S n ↦ Z k.1 ω)) =
      fun (n : s) ω ↦ MeasureTheory.polarVec2D (H n.1 ω * G n.1 ω) (phi n.1 ω) := by
    ext n ω i; simp [g, Z]
  rw [hvec_eq] at hindepVec
  exact charFun_map_rpsVector_noDirect s hmH hmG hΩH hΩG hH hG hphi
    (fun n hn ↦ hindep.indepFun (by simp : (⟨n, hn⟩, (0 : Fin 3)) ≠ (⟨n, hn⟩, 1)))
    (fun n hn ↦ hindep.indepFun_mul_left₀ hZ (⟨n, hn⟩, 0) (⟨n, hn⟩, 1) (⟨n, hn⟩, 2)
      (by simp) (by simp))
    hindepVec ξ

/-! ### General 2D Fourier–Hankel Inversion and RPS Outage / CDF / PDF Laws -/

private lemma aemeasurable_of_charFun_eq_radial {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {V : Ω₀ → EuclideanSpace ℝ (Fin 2)}
    {H : ℝ → ℝ} (hcf : ∀ ξ : EuclideanSpace ℝ (Fin 2), charFun (P.map V) ξ = (H ‖ξ‖ : ℂ)) :
    AEStronglyMeasurable H (volume.restrict (Ioi 0)) := by
  have hcont : Continuous (fun t : ℝ ↦ (charFun (P.map V) (MeasureTheory.polarVec2D t 0)).re) :=
    Complex.continuous_re.comp (TauCeti.continuous_charFun_of_opensMeasurableSpace.comp
      (MeasureTheory.continuous_polarVec2D.comp (continuous_id.prodMk continuous_const)))
  refine hcont.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [hcf (MeasureTheory.polarVec2D t 0), MeasureTheory.norm_polarVec2D_of_nonneg ht.le,
    Complex.ofReal_re]

/-- 2D Bochner/Fourier inversion for a radial-characteristic-function vector in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem radialVector_map_eq_withDensity {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {V : Ω₀ → EuclideanSpace ℝ (Fin 2)} {H : ℝ → ℝ}
    (hcf : ∀ ξ : EuclideanSpace ℝ (Fin 2), charFun (P.map V) ξ = (H ‖ξ‖ : ℂ))
    (hH_int : IntegrableOn (fun t ↦ t * ‖H t‖) (Ioi 0)) :
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
      (2 * π)⁻¹ * ∫ t in Ioi (0 : ℝ), t * Real.besselJ 0 (t * ‖x‖) * H t
    P.map V = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) ∧ (∀ x, 0 ≤ g x) ∧
      Continuous g := by
  intro g; have hH_meas := aemeasurable_of_charFun_eq_radial hcf
  have hint_cf : Integrable (charFun (P.map V)) volume := by
    rw [MeasureTheory.integrable_angularMode_iff (n := 0) (g := fun t ↦ (H t : ℂ)) (fun r hr θ ↦ by
        rw [hcf, MeasureTheory.norm_polarVec2D_of_nonneg hr.le]; simp),
      MeasureTheory.integrableOn_mul_ofReal_iff]
    exact ⟨Complex.continuous_ofReal.aestronglyMeasurable.comp_aemeasurable hH_meas.aemeasurable,
      hH_int.congr_fun (fun t _ ↦ by rw [Complex.norm_real, mul_comm]) measurableSet_Ioi⟩
  let F : EuclideanSpace ℝ (Fin 2) → ℂ := fun v ↦ charFun (P.map V) ((-2 * π) • v)
  have hF_int : Integrable F volume := hint_cf.comp_smul TauCeti.neg_two_pi_ne_zero
  have hg_eq : ∀ x : EuclideanSpace ℝ (Fin 2), g x = (𝓕⁻ F x).re := fun x ↦ by
    obtain ⟨θ, _, _, hθ⟩ := exists_polarVec2D_Ico x
    have hF_mode : ∀ r > 0, ∀ psi, F (MeasureTheory.polarVec2D r psi) =
        ((H (2 * π * r) : ℝ) : ℂ) * Complex.exp (Complex.I * (0 : ℤ) * psi) := fun r hr psi ↦ by
      dsimp only [F]
      rw [hcf, norm_smul, Real.norm_eq_abs, show (-2 * π : ℝ) = -(2 * π) by ring, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * π), MeasureTheory.norm_polarVec2D_of_nonneg hr.le]
      simp
    have hinv := MeasureTheory.fourierInv_angularMode hF_mode hF_int ‖x‖ θ; rw [hθ] at hinv
    rw [hinv, Int.cast_zero, zpow_zero, mul_one, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      MeasureTheory.hankelTransform_def]
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi (fun t : ℝ ↦ ((H t : ℝ) : ℂ) *
      (Real.besselJ (0 : ℤ) (t * ‖x‖) : ℂ) * (t : ℂ)) (0 : ℝ) (by positivity : 0 < 2 * π)
    rw [mul_zero] at hsub
    have h2piC : (2 * (π : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hpull : (∫ r in Ioi (0 : ℝ), ((H (2 * π * r) : ℝ) : ℂ) *
          (Real.besselJ (0 : ℤ) (r * (2 * π * ‖x‖)) : ℂ) * (r : ℂ)) = (2 * (π : ℂ))⁻¹ *
        ∫ u in Ioi (0 : ℝ), ((H (2 * π * u) : ℝ) : ℂ) *
          (Real.besselJ (0 : ℤ) ((2 * π * u) * ‖x‖) : ℂ) * ((2 * π * u : ℝ) : ℂ) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [show u * (2 * π * ‖x‖) = (2 * π * u) * ‖x‖ by ring]; push_cast; field_simp [h2piC]
    have hreal_int : (∫ t in Ioi (0 : ℝ), ((H t : ℝ) : ℂ) *
          (Real.besselJ (0 : ℤ) (t * ‖x‖) : ℂ) * (t : ℂ)) =
        ((∫ t in Ioi (0 : ℝ), t * Real.besselJ 0 (t * ‖x‖) * H t : ℝ) : ℂ) := by
      rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm
        (integrableOn_mul_besselJ_zero_mul hH_meas hH_int ‖x‖)]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        simp [Complex.ofRealCLM_apply]; ring
    have h2pi_cancel : ∀ z : ℂ, 2 * (π : ℂ) * ((2 * (π : ℂ))⁻¹ * ((2 * (π : ℂ))⁻¹ * z)) =
        ((2 * π : ℝ)⁻¹ : ℂ) * z := fun z ↦ by push_cast; field_simp [h2piC]
    rw [hpull, hsub, hreal_int, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
      Complex.ofReal_ofNat, h2pi_cancel, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hg_fun : g = fun x ↦ (𝓕⁻ F x).re := funext hg_eq
  refine ⟨hg_fun ▸ MeasureTheory.Measure.eq_withDensity_re_fourierInv_charFun hint_cf, fun x ↦
    hg_eq x ▸ TauCeti.fourierInv_re_nonneg_of_posSemidef F
      TauCeti.posSemidef_charFun_neg_two_pi_smul_sub
      (TauCeti.continuous_charFun_of_opensMeasurableSpace.comp (continuous_const_smul _)) x,
    hg_fun ▸ Complex.continuous_re.comp hF_int.continuous_fourierInv⟩

private lemma aemeasurable_rpsPDF_ite {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {V : Ω₀ → EuclideanSpace ℝ (Fin 2)} {H : ℝ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hcf : ∀ ξ : EuclideanSpace ℝ (Fin 2), charFun (P.map V) ξ = (H ‖ξ‖ : ℂ))
    (hH_int : IntegrableOn (fun t ↦ t * ‖H t‖) (Ioi 0)) :
    AEMeasurable (fun u ↦ if 0 < u then rpsPDFIntegral ρ H u else 0) volume := by
  obtain ⟨_, _, hg_cont⟩ := radialVector_map_eq_withDensity hcf hH_int
  let q : ℝ → ℝ := fun u ↦ (π / ρ) * ((2 * π)⁻¹ * ∫ t in Ioi (0 : ℝ), t *
    Real.besselJ 0 (t * ‖MeasureTheory.polarVec2D (Real.sqrt (u / ρ)) 0‖) * H t)
  have hq_cont : Continuous q := continuous_const.mul (hg_cont.comp
    (MeasureTheory.continuous_polarVec2D.comp ((Real.continuous_sqrt.comp
      (continuous_id.div_const ρ)).prodMk continuous_const)))
  have hcoeff : (1 / (2 * ρ) : ℝ) = (π / ρ) * (2 * π)⁻¹ := by field_simp [Real.pi_ne_zero, hρ.ne']
  have hae : (fun u ↦ if 0 < u then rpsPDFIntegral ρ H u else 0) =
      fun u ↦ if 0 < u then q u else 0 := by
    ext u; split_ifs with hu
    · rw [rpsPDFIntegral_def, hcoeff, mul_assoc]; dsimp only [q]
      rw [MeasureTheory.norm_polarVec2D_of_nonneg (Real.sqrt_nonneg _)]
    · rfl
  rw [hae]
  exact (Measurable.ite measurableSet_Ioi hq_cont.measurable measurable_const).aemeasurable

/-- General 2D Hankel-Fourier inversion theorem for `S = ρ * ‖V‖²` (Eqs. (5), (7)). -/
theorem radialVector_law_of_charFun_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {V : Ω₀ → EuclideanSpace ℝ (Fin 2)} {H : ℝ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hV : AEMeasurable V P)
    (hcf : ∀ ξ : EuclideanSpace ℝ (Fin 2), charFun (P.map V) ξ = (H ‖ξ‖ : ℂ))
    (hH_int : IntegrableOn (fun t ↦ t * ‖H t‖) (Ioi 0)) :
    P.real {ω | ρ * ‖V ω‖ ^ 2 ≤ 0} = 0 ∧
      (∀ γ_th > 0, P.real {ω | ρ * ‖V ω‖ ^ 2 ≤ γ_th} = rpsCDFIntegral ρ H γ_th) ∧
      (∀ γ_th > 0, cdf (P.map (fun ω ↦ ρ * ‖V ω‖ ^ 2)) γ_th = rpsCDFIntegral ρ H γ_th) ∧
      (∀ γ_th ≤ 0, cdf (P.map (fun ω ↦ ρ * ‖V ω‖ ^ 2)) γ_th = 0) ∧
      P.map (fun ω ↦ ρ * ‖V ω‖ ^ 2) = volume.withDensity
        (fun u ↦ ENNReal.ofReal (if 0 < u then rpsPDFIntegral ρ H u else 0)) ∧
      (∀ u > 0, 0 ≤ rpsPDFIntegral ρ H u) := by
  classical
  obtain ⟨hmapV, hg_nonneg, hg_cont⟩ := radialVector_map_eq_withDensity hcf hH_int
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    (2 * π)⁻¹ * ∫ t in Ioi (0 : ℝ), t * Real.besselJ 0 (t * ‖x‖) * H t
  let g_rad : ℝ → ℝ := fun r ↦ (2 * π)⁻¹ * ∫ t in Ioi (0 : ℝ), t * Real.besselJ 0 (t * r) * H t
  have hg_rad_eq : ∀ {r : ℝ} (hr : 0 ≤ r) (θ : ℝ), g (MeasureTheory.polarVec2D r θ) = g_rad r :=
    fun {r} hr θ ↦ by dsimp only [g, g_rad]; rw [MeasureTheory.norm_polarVec2D_of_nonneg hr]
  have hcoeff : (1 / (2 * ρ) : ℝ) = (π / ρ) * (2 * π)⁻¹ := by field_simp [Real.pi_ne_zero, hρ.ne']
  have hpdf_eq_grad : ∀ {r : ℝ}, 0 < r → rpsPDFIntegral ρ H (ρ * r ^ 2) = (π / ρ) * g_rad r :=
    fun {r} hr ↦ by
      rw [rpsPDFIntegral_def, mul_div_cancel_left₀ _ hρ.ne', Real.sqrt_sq hr.le, hcoeff, mul_assoc]
  have hpdf_nonneg : ∀ u > 0, 0 ≤ rpsPDFIntegral ρ H u := fun u hu ↦ by
    have hr := Real.sqrt_pos.mpr (div_pos hu hρ)
    have hur : ρ * (Real.sqrt (u / ρ)) ^ 2 = u := by
      rw [Real.sq_sqrt (div_pos hu hρ).le]; field_simp [hρ.ne']
    rw [← hur, hpdf_eq_grad hr, ← hg_rad_eq hr.le 0]; exact mul_nonneg (by positivity) (hg_nonneg _)
  let S : Ω₀ → ℝ := fun ω ↦ ρ * ‖V ω‖ ^ 2
  let f_pdf : ℝ → ℝ := fun u ↦ if 0 < u then rpsPDFIntegral ρ H u else 0
  have hS_ae : AEMeasurable S P :=
    (measurable_const_mul ρ |>.comp (measurable_norm.pow_const 2)).comp_aemeasurable hV
  have hmapS : P.map S = volume.withDensity (fun u ↦ ENNReal.ofReal (f_pdf u)) := by
    refine Measure.ext fun A hA ↦ ?_
    let B : Set (EuclideanSpace ℝ (Fin 2)) :=
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ρ * ‖x‖ ^ 2) ⁻¹' A
    have hB : MeasurableSet B := hA.preimage (by fun_prop)
    rw [Measure.map_apply_of_aemeasurable hS_ae hA,
      show S = (fun x : EuclideanSpace ℝ (Fin 2) ↦ ρ * ‖x‖ ^ 2) ∘ V from rfl, Set.preimage_comp,
      ← Measure.map_apply_of_aemeasurable hV hB, hmapV, withDensity_apply _ hB,
      ← lintegral_indicator hB]
    change ∫⁻ x, B.indicator (fun x ↦ ENNReal.ofReal (g x)) x = _
    have hmeas_ind : Measurable (B.indicator fun x ↦ ENNReal.ofReal (g x)) :=
      (ENNReal.measurable_ofReal.comp hg_cont.measurable).indicator hB
    rw [MeasureTheory.lintegral_eq_polar_euclideanFinTwo hmeas_ind]
    have hrad : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π,
          B.indicator (fun x ↦ ENNReal.ofReal (g x)) (MeasureTheory.polarVec2D r θ)) =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * ρ * r) *
          A.indicator (fun u ↦ ENNReal.ofReal (f_pdf u)) (ρ * r ^ 2) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      have hconst : ∀ θ : ℝ, B.indicator (fun x ↦ ENNReal.ofReal (g x))
          (MeasureTheory.polarVec2D r θ) = if ρ * r ^ 2 ∈ A then ENNReal.ofReal (g_rad r) else 0 :=
        fun θ ↦ by
          by_cases hmem : ρ * r ^ 2 ∈ A
          · rw [Set.indicator_of_mem (by simpa [B, MeasureTheory.norm_polarVec2D_of_nonneg hr.le]),
              ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), hg_rad_eq hr.le θ]
          · rw [Set.indicator_of_notMem
                (by simpa [B, MeasureTheory.norm_polarVec2D_of_nonneg hr.le]),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hmem)]
      simp_rw [hconst, setLIntegral_const, Real.volume_Ioo, show π - -π = 2 * π by ring]
      by_cases hmem : ρ * r ^ 2 ∈ A
      · have hpos_u : 0 < ρ * r ^ 2 := by positivity
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h), Set.indicator_of_mem hmem]
        simp only [f_pdf, hpos_u, ↓reduceIte, hpdf_eq_grad hr]
        have hg_nn : 0 ≤ g_rad r := by rw [← hg_rad_eq hr.le 0]; exact hg_nonneg _
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr.le,
          ← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hρ.ne']
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmem), Set.indicator_of_notMem hmem]; simp
    let sqfn : ℝ → ℝ := fun r ↦ ρ * r ^ 2
    have hjac := MeasureTheory.lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn
      (s := Ioi (0 : ℝ)) (f := sqfn) (f' := fun r ↦ 2 * ρ * r) measurableSet_Ioi
      (fun r _ ↦ (((hasDerivAt_pow 2 r).const_mul ρ).congr_deriv (by ring)).hasDerivWithinAt)
      (fun r₁ hr₁ r₂ _ hle ↦ mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [le_of_lt hr₁]) hle) hρ.le)
      (fun u ↦ A.indicator (fun u ↦ ENNReal.ofReal (f_pdf u)) u)
    have himg : sqfn '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext u; simp only [Set.mem_image, Set.mem_Ioi, sqfn]
      exact ⟨fun ⟨r, hr, hu⟩ ↦ hu ▸ by positivity, fun hu ↦ ⟨Real.sqrt (u / ρ),
        Real.sqrt_pos.mpr (div_pos hu hρ),
        by rw [Real.sq_sqrt (div_pos hu hρ).le]; field_simp [hρ.ne']⟩⟩
    rw [himg] at hjac; rw [hrad, ← hjac, ← lintegral_indicator measurableSet_Ioi]
    have h_ind_eq : (Ioi (0 : ℝ)).indicator (A.indicator (fun u ↦ ENNReal.ofReal (f_pdf u))) =
        A.indicator (fun u ↦ ENNReal.ofReal (f_pdf u)) := by
      ext u; by_cases hu : 0 < u
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu]; by_cases huA : u ∈ A
        · rw [Set.indicator_of_mem huA]; simp [f_pdf, hu]
        · rw [Set.indicator_of_notMem huA]
    rw [h_ind_eq, lintegral_indicator hA, withDensity_apply _ hA]
  have : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS_ae).mpr ‹IsProbabilityMeasure P›
  have hcdf_nonpos : ∀ γ_th ≤ 0, cdf (P.map S) γ_th = 0 := fun γ_th hγ ↦ by
    rw [cdf_eq_real, measureReal_def, hmapS, withDensity_apply _ measurableSet_Iic,
      setLIntegral_eq_zero measurableSet_Iic fun u hu ↦ by simp [f_pdf, not_lt.mpr (hu.trans hγ)],
      ENNReal.toReal_zero]
  have hp0 : P.real {ω | S ω ≤ 0} = 0 := by
    have h0 := hcdf_nonpos 0 le_rfl
    rwa [cdf_eq_real, measureReal_def, Measure.map_apply_of_aemeasurable hS_ae measurableSet_Iic]
      at h0
  have hf_nn : 0 ≤ᵐ[volume] f_pdf := ae_of_all _ fun u ↦ by
    dsimp only [f_pdf]; split_ifs with hu
    · exact hpdf_nonneg u hu
    · exact le_rfl
  have hf_int := TauCeti.Probability.integrable_of_eq_withDensity hmapS
    (aemeasurable_rpsPDF_ite hρ hcf hH_int) hf_nn
  have hcdf_pos : ∀ γ_th > 0, cdf (P.map S) γ_th = rpsCDFIntegral ρ H γ_th := fun γ_th hγ ↦ by
    rw [cdf_eq_real, hmapS, TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_restrict_of_forall_mem measurableSet_Iic fun u _ ↦ by
        dsimp only [f_pdf]; split_ifs with hu
        · exact hpdf_nonneg u hu
        · exact le_rfl) measurableSet_Iic hf_int.aemeasurable.restrict]
    have hunion : Iic (0 : ℝ) ∪ Ioc (0 : ℝ) γ_th = Iic γ_th := by
      ext u; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun h ↦ h.elim (fun h0 ↦ h0.trans hγ.le) (·.2),
        fun hu ↦ if h0 : u ≤ 0 then Or.inl h0 else Or.inr ⟨not_le.mp h0, hu⟩⟩
    have hsplit : ∫ u in Iic γ_th, f_pdf u = ∫ u in Ioc 0 γ_th, rpsPDFIntegral ρ H u := by
      rw [← hunion, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hf_int.integrableOn hf_int.integrableOn,
        setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by simp [f_pdf, not_lt.mpr hu], zero_add]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by simp [f_pdf, hu.1]
    rw [hsplit, ← intervalIntegral.integral_of_le hγ.le]
    exact integral_rpsPDFIntegral_eq_rpsCDFIntegral hρ hγ (aemeasurable_of_charFun_eq_radial hcf)
      hH_int
  have hp_pos : ∀ γ_th > 0, P.real {ω | S ω ≤ γ_th} = rpsCDFIntegral ρ H γ_th := fun γ_th hγ ↦ by
    have h := hcdf_pos γ_th hγ
    rwa [cdf_eq_real, measureReal_def, Measure.map_apply_of_aemeasurable hS_ae measurableSet_Iic]
      at h
  exact ⟨hp0, hp_pos, hcdf_pos, hcdf_nonpos, hmapS, hpdf_nonneg⟩

private lemma rpsSNR_hasPDF_of_radial {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {V : Ω₀ → EuclideanSpace ℝ (Fin 2)} {H : ℝ → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hV : AEMeasurable V P)
    (hcf : ∀ ξ : EuclideanSpace ℝ (Fin 2), charFun (P.map V) ξ = (H ‖ξ‖ : ℂ))
    (hH_int : IntegrableOn (fun t ↦ t * ‖H t‖) (Ioi 0)) {γ : Ω₀ → ℝ}
    (hγ_eq : γ = fun ω ↦ ρ * ‖V ω‖ ^ 2) :
    P.map γ = volume.withDensity
        (fun u ↦ ENNReal.ofReal (if 0 < u then rpsPDFIntegral ρ H u else 0)) ∧
      HasPDF γ P volume ∧ (∀ u > 0, 0 ≤ rpsPDFIntegral ρ H u) := by
  have hlaw := radialVector_law_of_charFun_eq hρ hV hcf hH_int
  have hγ_ae : AEMeasurable γ P := hγ_eq ▸
    (measurable_const_mul ρ |>.comp (measurable_norm.pow_const 2)).comp_aemeasurable hV
  have hmap_eq : P.map γ = volume.withDensity
      (fun u ↦ ENNReal.ofReal (if 0 < u then rpsPDFIntegral ρ H u else 0)) :=
    hγ_eq ▸ hlaw.2.2.2.2.1
  exact ⟨hmap_eq, hasPDF_of_map_eq_withDensity hγ_ae _
    (ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_rpsPDF_ite hρ hcf hH_int)) hmap_eq,
    hlaw.2.2.2.2.2⟩

/-- Outage probability identity (Eq. (7)) for `rpsSNR` with direct link. -/
theorem rpsOutageProb_eq_rpsCDFIntegral {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] (s : Finset ι) {H G phi : ι → Ω₀ → ℝ} {Hd phiD : Ω₀ → ℝ}
    {mH mG ΩH ΩG : ι → ℝ} {mHd ΩHd ρ : ℝ} (hρ : 0 < ρ) (hmH : ∀ n ∈ s, 0 < mH n)
    (hmG : ∀ n ∈ s, 0 < mG n) (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hmHd : 0 < mHd) (hΩHd : 0 < ΩHd)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hphi : ∀ n ∈ s, HasLaw (phi n) (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hHd : HasLaw Hd (TauCeti.Probability.nakagamiMeasure mHd ΩHd) P)
    (hphiD : HasLaw phiD (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindepHGphi : ∀ n ∈ s, IndepFun (fun ω ↦ H n ω * G n ω) (phi n) P)
    (hindepD : IndepFun Hd phiD P) (hindepVec : iIndepFun (fun k : Option s ↦ k.elim
      (fun ω ↦ MeasureTheory.polarVec2D (Hd ω) (phiD ω))
      (fun n ω ↦ MeasureTheory.polarVec2D (H n.1 ω * G n.1 ω) (phi n.1 ω))) P)
    (hH_int : IntegrableOn
      (fun t ↦ t * ‖rpsCharacteristicHankel s mH mG ΩH ΩG mHd ΩHd t‖) (Ioi 0))
    {γ_th : ℝ} (hγ : 0 < γ_th) :
    P.real {ω | rpsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) (fun n ↦ phi n ω)
        (Hd ω) (phiD ω) ≤ γ_th} =
      rpsCDFIntegral ρ (rpsCharacteristicHankel s mH mG ΩH ΩG mHd ΩHd) γ_th := by
  simp_rw [rpsSNR_eq_mul_sq_norm_rpsVector]
  exact (radialVector_law_of_charFun_eq hρ (aemeasurable_rpsVector s
      (fun n hn ↦ (hH n hn).aemeasurable) (fun n hn ↦ (hG n hn).aemeasurable)
      (fun n hn ↦ (hphi n hn).aemeasurable) hHd.aemeasurable hphiD.aemeasurable)
    (charFun_map_rpsVector s hmH hmG hΩH hΩG hmHd hΩHd hH hG hphi hHd hphiD
      hindepHG hindepHGphi hindepD hindepVec) hH_int).2.1 γ_th hγ

/-- CDF identity (Eq. (7)) for `rpsSNR` with direct link. -/
theorem rpsCDF_eq_rpsCDFIntegral {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] (s : Finset ι) {H G phi : ι → Ω₀ → ℝ} {Hd phiD : Ω₀ → ℝ}
    {mH mG ΩH ΩG : ι → ℝ} {mHd ΩHd ρ : ℝ} (hρ : 0 < ρ) (hmH : ∀ n ∈ s, 0 < mH n)
    (hmG : ∀ n ∈ s, 0 < mG n) (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hmHd : 0 < mHd) (hΩHd : 0 < ΩHd)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hphi : ∀ n ∈ s, HasLaw (phi n) (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hHd : HasLaw Hd (TauCeti.Probability.nakagamiMeasure mHd ΩHd) P)
    (hphiD : HasLaw phiD (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindepHGphi : ∀ n ∈ s, IndepFun (fun ω ↦ H n ω * G n ω) (phi n) P)
    (hindepD : IndepFun Hd phiD P) (hindepVec : iIndepFun (fun k : Option s ↦ k.elim
      (fun ω ↦ MeasureTheory.polarVec2D (Hd ω) (phiD ω))
      (fun n ω ↦ MeasureTheory.polarVec2D (H n.1 ω * G n.1 ω) (phi n.1 ω))) P)
    (hH_int : IntegrableOn
      (fun t ↦ t * ‖rpsCharacteristicHankel s mH mG ΩH ΩG mHd ΩHd t‖) (Ioi 0)) :
    (∀ γ_th > 0, cdf (P.map (fun ω ↦ rpsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω)
        (fun n ↦ phi n ω) (Hd ω) (phiD ω))) γ_th =
      rpsCDFIntegral ρ (rpsCharacteristicHankel s mH mG ΩH ΩG mHd ΩHd) γ_th) ∧
      (∀ γ_th ≤ 0, cdf (P.map (fun ω ↦ rpsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω)
        (fun n ↦ phi n ω) (Hd ω) (phiD ω))) γ_th = 0) := by
  have hlaw := radialVector_law_of_charFun_eq hρ (aemeasurable_rpsVector s
      (fun n hn ↦ (hH n hn).aemeasurable) (fun n hn ↦ (hG n hn).aemeasurable)
      (fun n hn ↦ (hphi n hn).aemeasurable) hHd.aemeasurable hphiD.aemeasurable)
    (charFun_map_rpsVector s hmH hmG hΩH hΩG hmHd hΩHd hH hG hphi hHd hphiD
      hindepHG hindepHGphi hindepD hindepVec) hH_int
  simp_rw [rpsSNR_eq_mul_sq_norm_rpsVector]; exact ⟨hlaw.2.2.1, hlaw.2.2.2.1⟩

/-- Lebesgue density theorem (Eq. (5)) for `rpsSNR` with direct link. -/
theorem rpsSNR_hasPDF_rpsPDFIntegral {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] (s : Finset ι) {H G phi : ι → Ω₀ → ℝ} {Hd phiD : Ω₀ → ℝ}
    {mH mG ΩH ΩG : ι → ℝ} {mHd ΩHd ρ : ℝ} (hρ : 0 < ρ) (hmH : ∀ n ∈ s, 0 < mH n)
    (hmG : ∀ n ∈ s, 0 < mG n) (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hmHd : 0 < mHd) (hΩHd : 0 < ΩHd)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hphi : ∀ n ∈ s, HasLaw (phi n) (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hHd : HasLaw Hd (TauCeti.Probability.nakagamiMeasure mHd ΩHd) P)
    (hphiD : HasLaw phiD (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindepHGphi : ∀ n ∈ s, IndepFun (fun ω ↦ H n ω * G n ω) (phi n) P)
    (hindepD : IndepFun Hd phiD P) (hindepVec : iIndepFun (fun k : Option s ↦ k.elim
      (fun ω ↦ MeasureTheory.polarVec2D (Hd ω) (phiD ω))
      (fun n ω ↦ MeasureTheory.polarVec2D (H n.1 ω * G n.1 ω) (phi n.1 ω))) P)
    (hH_int : IntegrableOn
      (fun t ↦ t * ‖rpsCharacteristicHankel s mH mG ΩH ΩG mHd ΩHd t‖) (Ioi 0)) :
    let γ : Ω₀ → ℝ := fun ω ↦ rpsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω)
      (fun n ↦ phi n ω) (Hd ω) (phiD ω)
    let Hfn := rpsCharacteristicHankel s mH mG ΩH ΩG mHd ΩHd
    P.map γ = volume.withDensity
        (fun u ↦ ENNReal.ofReal (if 0 < u then rpsPDFIntegral ρ Hfn u else 0)) ∧
      HasPDF γ P volume ∧ (∀ u > 0, 0 ≤ rpsPDFIntegral ρ Hfn u) :=
  rpsSNR_hasPDF_of_radial hρ
    (aemeasurable_rpsVector s (fun n hn ↦ (hH n hn).aemeasurable)
      (fun n hn ↦ (hG n hn).aemeasurable) (fun n hn ↦ (hphi n hn).aemeasurable)
      hHd.aemeasurable hphiD.aemeasurable)
    (charFun_map_rpsVector s hmH hmG hΩH hΩG hmHd hΩHd hH hG hphi hHd hphiD
      hindepHG hindepHGphi hindepD hindepVec)
    hH_int (funext (rpsSNR_eq_mul_sq_norm_rpsVector s ρ H G phi Hd phiD))

/-- Outage probability identity (Eq. (7)) for `rpsSNR` without a direct link (`Hd = 0`). -/
theorem rpsOutageProb_noDirect_eq_rpsCDFIntegral {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] (s : Finset ι) {H G phi : ι → Ω₀ → ℝ}
    (phiD : Ω₀ → ℝ) {mH mG ΩH ΩG : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hmH : ∀ n ∈ s, 0 < mH n)
    (hmG : ∀ n ∈ s, 0 < mG n) (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hsum : 1 < ∑ n ∈ s, min (mH n) (mG n))
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hphi : ∀ n ∈ s, HasLaw (phi n) (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindepHGphi : ∀ n ∈ s, IndepFun (fun ω ↦ H n ω * G n ω) (phi n) P)
    (hindepVec : iIndepFun (fun (n : s) ω ↦
      MeasureTheory.polarVec2D (H n.1 ω * G n.1 ω) (phi n.1 ω)) P)
    {γ_th : ℝ} (hγ : 0 < γ_th) :
    P.real {ω | rpsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) (fun n ↦ phi n ω)
        0 (phiD ω) ≤ γ_th} =
      rpsCDFIntegral ρ (rpsCharacteristicHankelNoDirect s mH mG ΩH ΩG) γ_th := by
  simp_rw [rpsSNR_noDirect_eq_mul_sq_norm_rpsVector]
  exact (radialVector_law_of_charFun_eq hρ (aemeasurable_rpsVector_noDirect s
      (fun n hn ↦ (hH n hn).aemeasurable) (fun n hn ↦ (hG n hn).aemeasurable)
      (fun n hn ↦ (hphi n hn).aemeasurable))
    (charFun_map_rpsVector_noDirect s hmH hmG hΩH hΩG hH hG hphi hindepHG hindepHGphi hindepVec)
    (integrableOn_mul_rpsCharacteristicHankel_noDirect s hmH hmG hΩH hΩG hsum).2.2).2.1 γ_th hγ

/-- CDF identity (Eq. (7)) for `rpsSNR` without a direct link (`Hd = 0`). -/
theorem rpsCDF_noDirect_eq_rpsCDFIntegral {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] (s : Finset ι) {H G phi : ι → Ω₀ → ℝ} (phiD : Ω₀ → ℝ)
    {mH mG ΩH ΩG : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hmH : ∀ n ∈ s, 0 < mH n)
    (hmG : ∀ n ∈ s, 0 < mG n) (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hsum : 1 < ∑ n ∈ s, min (mH n) (mG n))
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hphi : ∀ n ∈ s, HasLaw (phi n) (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindepHGphi : ∀ n ∈ s, IndepFun (fun ω ↦ H n ω * G n ω) (phi n) P)
    (hindepVec : iIndepFun (fun (n : s) ω ↦
      MeasureTheory.polarVec2D (H n.1 ω * G n.1 ω) (phi n.1 ω)) P) :
    (∀ γ_th > 0, cdf (P.map (fun ω ↦ rpsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω)
        (fun n ↦ phi n ω) 0 (phiD ω))) γ_th =
      rpsCDFIntegral ρ (rpsCharacteristicHankelNoDirect s mH mG ΩH ΩG) γ_th) ∧
      (∀ γ_th ≤ 0, cdf (P.map (fun ω ↦ rpsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω)
        (fun n ↦ phi n ω) 0 (phiD ω))) γ_th = 0) := by
  have hlaw := radialVector_law_of_charFun_eq hρ (aemeasurable_rpsVector_noDirect s
      (fun n hn ↦ (hH n hn).aemeasurable) (fun n hn ↦ (hG n hn).aemeasurable)
      (fun n hn ↦ (hphi n hn).aemeasurable))
    (charFun_map_rpsVector_noDirect s hmH hmG hΩH hΩG hH hG hphi hindepHG hindepHGphi hindepVec)
    (integrableOn_mul_rpsCharacteristicHankel_noDirect s hmH hmG hΩH hΩG hsum).2.2
  simp_rw [rpsSNR_noDirect_eq_mul_sq_norm_rpsVector]; exact ⟨hlaw.2.2.1, hlaw.2.2.2.1⟩

/-- Lebesgue density theorem (Eq. (5)) for `rpsSNR` without a direct link (`Hd = 0`). -/
theorem rpsSNR_noDirect_hasPDF_rpsPDFIntegral {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] (s : Finset ι) {H G phi : ι → Ω₀ → ℝ}
    (phiD : Ω₀ → ℝ) {mH mG ΩH ΩG : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hmH : ∀ n ∈ s, 0 < mH n)
    (hmG : ∀ n ∈ s, 0 < mG n) (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hsum : 1 < ∑ n ∈ s, min (mH n) (mG n))
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hphi : ∀ n ∈ s, HasLaw (phi n) (TauCeti.Probability.uniformMeasure 0 (2 * π)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindepHGphi : ∀ n ∈ s, IndepFun (fun ω ↦ H n ω * G n ω) (phi n) P)
    (hindepVec : iIndepFun (fun (n : s) ω ↦
      MeasureTheory.polarVec2D (H n.1 ω * G n.1 ω) (phi n.1 ω)) P) :
    let γ : Ω₀ → ℝ := fun ω ↦ rpsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω)
      (fun n ↦ phi n ω) 0 (phiD ω)
    let Hfn := rpsCharacteristicHankelNoDirect s mH mG ΩH ΩG
    P.map γ = volume.withDensity
        (fun u ↦ ENNReal.ofReal (if 0 < u then rpsPDFIntegral ρ Hfn u else 0)) ∧
      HasPDF γ P volume ∧ (∀ u > 0, 0 ≤ rpsPDFIntegral ρ Hfn u) :=
  rpsSNR_hasPDF_of_radial hρ
    (aemeasurable_rpsVector_noDirect s (fun n hn ↦ (hH n hn).aemeasurable)
      (fun n hn ↦ (hG n hn).aemeasurable) (fun n hn ↦ (hphi n hn).aemeasurable))
    (charFun_map_rpsVector_noDirect s hmH hmG hΩH hΩG hH hG hphi
      hindepHG hindepHGphi hindepVec)
    (integrableOn_mul_rpsCharacteristicHankel_noDirect s hmH hmG hΩH hΩG hsum).2.2
    (funext (rpsSNR_noDirect_eq_mul_sq_norm_rpsVector s ρ H G phi phiD))

end

end Papers.arxiv_2309_11893
