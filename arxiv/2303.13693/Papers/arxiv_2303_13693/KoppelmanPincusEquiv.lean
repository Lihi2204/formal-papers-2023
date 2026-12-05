module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.Inversion
public import Papers.arxiv_2303_13693.LpSpectrum

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Koppelman–Pincus Generalized Fourier Unitary Equivalence (Sections 2.1–2.2)

Constructs the Koppelman–Pincus generalized Fourier transformation
`koppelmanPincusEquiv hab : L2Interval a b ≃ₗᵢ[ℂ] L2Interval (-1) 1` for $a < b$ from Sections 2.1
and 2.2 of Martin Costabel's *Convergence of a simple discretization of the finite Hilbert
transformation* (`arXiv:2303.13693v2`):

1. `logOddsPullback hab : L2Interval a b ≃ₗᵢ[ℂ] L2Real` via $x(s) = \frac{a + b e^s}{1 + e^s}$
   and $s(x) = \log \frac{x - a}{b - x}$.
2. `tanhPushforward : L2Real ≃ₗᵢ[ℂ] L2Interval (-1) 1` via
   $\xi(\eta) = \frac{e^{4\pi^2 \eta} - 1}{e^{4\pi^2 \eta} + 1}$ and
   $\eta(\xi) = \frac{1}{4\pi^2} \log \frac{1 + \xi}{1 - \xi}$.
3. `koppelmanPincusEquiv hab := (logOddsPullback hab).trans ((Lp.fourierTransformₗᵢ ℂ).trans
   tanhPushforward)`, together with its explicit forward and inverse kernel integral formulas
   (`koppelmanPincusEquiv_apply_ae` and `koppelmanPincusEquiv_symm_apply_ae`) matching lines
   210–211 of `Conv1D-v2.tex`.

## Main declarations

- `Papers.arxiv_2303_13693.logOddsPullback`,
  `Papers.arxiv_2303_13693.tanhPushforward`,
  `Papers.arxiv_2303_13693.koppelmanPincusEquiv`,
  `Papers.arxiv_2303_13693.koppelmanPincusEquiv_def`,
  `Papers.arxiv_2303_13693.integrableOn_star_genEigenfun_mul`,
  `Papers.arxiv_2303_13693.koppelmanPincusEquiv_apply_ae`,
  `Papers.arxiv_2303_13693.integrableOn_genEigenfun_mul_div_sqrt`,
  `Papers.arxiv_2303_13693.koppelmanPincusEquiv_symm_apply_ae`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 2.1 (lines
  194–197) and Section 2.2 (lines 203–213): all declarations above.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Interval FourierTransform Real
open MeasureTheory Set Filter Topology

namespace Papers.arxiv_2303_13693

/-! ### 1. Almost-Everywhere Transport via Monotone Differentiable Maps -/

private lemma l2_norm_sq_eq {μ : Measure ℝ} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2 ∂μ := by
  have h1 : (⟪f, f⟫_ℂ : ℂ) = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : (⟪f, f⟫_ℂ : ℂ) = ((∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    have hcongr : (∫ x : ℝ, ⟪(f : ℝ → ℂ) x, (f : ℝ → ℂ) x⟫_ℂ ∂μ) =
        ∫ x : ℝ, ((‖(f : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hcongr]
    exact integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ ↦ ‖(f : ℝ → ℂ) x‖ ^ 2)
  exact Complex.ofReal_injective (h1.symm.trans h2)

private lemma ae_comp_of_monotoneOn_deriv {E : Type*} {s : Set ℝ} {f f' : ℝ → ℝ}
    (hs : MeasurableSet s) (hf' : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x)
    (hf : MonotoneOn f s) (hf'_pos : ∀ x ∈ s, 0 < f' x)
    {g₁ g₂ : ℝ → E} (hg : g₁ =ᵐ[volume.restrict (f '' s)] g₂) :
    (fun x ↦ g₁ (f x)) =ᵐ[volume.restrict s] (fun x ↦ g₂ (f x)) := by
  classical
  let err : ℝ → ℝ := fun y ↦ if g₁ y = g₂ y then 0 else 1
  have herr_ae : err =ᵐ[volume.restrict (f '' s)] 0 := by
    filter_upwards [hg] with y hy
    simp [err, hy]
  have herr_int : IntegrableOn err (f '' s) volume :=
    Integrable.congr (integrable_zero _ _ _) herr_ae.symm
  have herr_zero : (∫ y in f '' s, err y) = 0 := by
    rw [integral_congr_ae herr_ae]; simp
  have hcomp_int : IntegrableOn (fun x ↦ f' x • err (f x)) s volume :=
    (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn hs hf' hf err).mp herr_int
  have hcomp_eq : (∫ x in s, f' x • err (f x)) = 0 := by
    rw [← integral_image_eq_integral_deriv_smul_of_monotoneOn hs hf' hf err, herr_zero]
  have hnonneg : 0 ≤ᵐ[volume.restrict s] fun x ↦ f' x • err (f x) := by
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [smul_eq_mul]
    exact mul_nonneg (hf'_pos x hx).le (by dsimp [err]; split_ifs <;> norm_num)
  have hzero_ae : (fun x ↦ f' x • err (f x)) =ᵐ[volume.restrict s] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hcomp_int).mp hcomp_eq
  filter_upwards [ae_restrict_mem hs, hzero_ae] with x hx hzx
  rw [Pi.zero_apply, smul_eq_mul, mul_eq_zero] at hzx
  have herr0 : err (f x) = 0 := hzx.resolve_left (hf'_pos x hx).ne'
  by_contra hne
  have herr1 : err (f x) = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hne
  rw [herr1] at herr0
  exact one_ne_zero herr0

private lemma ae_comp_univ_of_monotone_deriv {E : Type*} {f f' : ℝ → ℝ}
    (hf' : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf : MonotoneOn f univ) (hf'_pos : ∀ x : ℝ, 0 < f' x)
    {g₁ g₂ : ℝ → E} (hg : g₁ =ᵐ[volume.restrict (f '' univ)] g₂) :
    (fun x ↦ g₁ (f x)) =ᵐ[volume] (fun x ↦ g₂ (f x)) := by
  have h := ae_comp_of_monotoneOn_deriv MeasurableSet.univ
    (fun x _ ↦ (hf' x).hasDerivWithinAt) hf (fun x _ ↦ hf'_pos x) hg
  rwa [Measure.restrict_univ] at h

private lemma aestronglyMeasurable_comp_of_monotoneOn_deriv {s : Set ℝ} {f f' : ℝ → ℝ}
    (hs : MeasurableSet s) (hf' : ∀ x ∈ s, HasDerivWithinAt f (f' x) s x)
    (hf : MonotoneOn f s) (hf'_pos : ∀ x ∈ s, 0 < f' x) (hf_meas : Measurable f)
    {g : ℝ → ℂ} (hg : AEStronglyMeasurable g (volume.restrict (f '' s))) :
    AEStronglyMeasurable (fun x ↦ g (f x)) (volume.restrict s) := by
  let gsm : ℝ → ℂ := hg.mk g
  have hgsm_meas : AEStronglyMeasurable (fun x ↦ gsm (f x)) (volume.restrict s) :=
    (hg.stronglyMeasurable_mk.comp_measurable hf_meas).aestronglyMeasurable
  have hae : (fun x ↦ gsm (f x)) =ᵐ[volume.restrict s] (fun x ↦ g (f x)) :=
    ae_comp_of_monotoneOn_deriv hs hf' hf hf'_pos hg.ae_eq_mk.symm
  exact hgsm_meas.congr hae

/-! ### 2. Log-Odds Diffeomorphism `L²(a, b) ≃ₗᵢ[ℂ] L²(ℝ)` -/

private def logOddsInv (a b s : ℝ) : ℝ :=
  (a + b * Real.exp s) / (1 + Real.exp s)

private def logOddsInvDeriv (a b s : ℝ) : ℝ :=
  (b - a) * Real.exp s / (1 + Real.exp s) ^ 2

private def logOddsFwd (a b x : ℝ) : ℝ :=
  Real.log ((x - a) / (b - x))

private def logOddsFwdDeriv (a b x : ℝ) : ℝ :=
  (b - a) / ((x - a) * (b - x))

private lemma logOddsInvDeriv_pos {a b : ℝ} (hab : a < b) (s : ℝ) :
    0 < logOddsInvDeriv a b s := by
  dsimp [logOddsInvDeriv]
  exact div_pos (mul_pos (sub_pos.mpr hab) (Real.exp_pos s)) (by positivity)

private lemma logOddsInv_sub {a b : ℝ} (s : ℝ) :
    logOddsInv a b s - a = (b - a) * Real.exp s / (1 + Real.exp s) := by
  have h1 : 1 + Real.exp s ≠ 0 := by positivity
  dsimp [logOddsInv]; field_simp [h1]; ring

private lemma sub_logOddsInv {a b : ℝ} (s : ℝ) :
    b - logOddsInv a b s = (b - a) / (1 + Real.exp s) := by
  have h1 : 1 + Real.exp s ≠ 0 := by positivity
  dsimp [logOddsInv]; field_simp [h1]; ring

private lemma logOddsInv_mem_Ioo {a b : ℝ} (hab : a < b) (s : ℝ) :
    logOddsInv a b s ∈ Ioo a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have he : 0 < Real.exp s := Real.exp_pos s
  have h1 : 0 < 1 + Real.exp s := by positivity
  refine ⟨?_, ?_⟩
  · have hpos : 0 < logOddsInv a b s - a := by rw [logOddsInv_sub]; positivity
    linarith
  · have hpos : 0 < b - logOddsInv a b s := by rw [sub_logOddsInv]; positivity
    linarith

private lemma logOddsInv_sub_mul_sub_eq {a b : ℝ} (s : ℝ) :
    (logOddsInv a b s - a) * (b - logOddsInv a b s) / (b - a) = logOddsInvDeriv a b s := by
  by_cases hba : b - a = 0
  · simp [logOddsInv_sub, sub_logOddsInv, logOddsInvDeriv, hba]
  · rw [logOddsInv_sub, sub_logOddsInv]
    dsimp [logOddsInvDeriv]
    field_simp [hba]

private lemma logOddsFwd_logOddsInv {a b : ℝ} (hab : a < b) (s : ℝ) :
    logOddsFwd a b (logOddsInv a b s) = s := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 : 1 + Real.exp s ≠ 0 := by positivity
  dsimp [logOddsFwd]
  rw [logOddsInv_sub, sub_logOddsInv]
  have hq : ((b - a) * Real.exp s / (1 + Real.exp s)) / ((b - a) / (1 + Real.exp s)) =
      Real.exp s := by
    field_simp [hba.ne', h1]
  rw [hq, Real.log_exp]

private lemma logOddsInv_logOddsFwd {a b x : ℝ} (hab : a < b) (hx : x ∈ Ioo a b) :
    logOddsInv a b (logOddsFwd a b x) = x := by
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  have hba : 0 < b - a := sub_pos.mpr hab
  dsimp [logOddsInv, logOddsFwd]
  rw [Real.exp_log (div_pos hxa hbx)]
  field_simp [hbx.ne', hba.ne']
  ring

private lemma logOddsInv_image_univ {a b : ℝ} (hab : a < b) :
    logOddsInv a b '' univ = Ioo a b := by
  ext x; simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ logOddsInv_mem_Ioo hab s,
    fun hx ↦ ⟨logOddsFwd a b x, logOddsInv_logOddsFwd hab hx⟩⟩

private lemma logOddsFwd_image_Ioo {a b : ℝ} (hab : a < b) :
    logOddsFwd a b '' Ioo a b = univ := by
  ext s; simp only [mem_image, mem_univ, iff_true]
  exact ⟨logOddsInv a b s, logOddsInv_mem_Ioo hab s, logOddsFwd_logOddsInv hab s⟩

private lemma monotoneOn_logOddsInv {a b : ℝ} (hab : a < b) :
    MonotoneOn (logOddsInv a b) univ := by
  intro s₁ _ s₂ _ hle
  have hba : 0 < b - a := sub_pos.mpr hab
  have hd1 : 0 < 1 + Real.exp s₁ := by positivity
  have hd2 : 0 < 1 + Real.exp s₂ := by positivity
  have hdiff : logOddsInv a b s₂ - logOddsInv a b s₁ =
      (b - a) * (Real.exp s₂ - Real.exp s₁) / ((1 + Real.exp s₁) * (1 + Real.exp s₂)) := by
    dsimp [logOddsInv]; field_simp [hd1.ne', hd2.ne']; ring
  have hexp : 0 ≤ Real.exp s₂ - Real.exp s₁ := sub_nonneg.mpr (Real.exp_le_exp.mpr hle)
  have hnonneg : 0 ≤ logOddsInv a b s₂ - logOddsInv a b s₁ := by
    rw [hdiff]; exact div_nonneg (mul_nonneg hba.le hexp) (mul_pos hd1 hd2).le
  linarith

private lemma monotoneOn_logOddsFwd {a b : ℝ} (_hab : a < b) :
    MonotoneOn (logOddsFwd a b) (Ioo a b) := by
  intro x₁ hx₁ x₂ hx₂ hle
  have hq : (x₁ - a) / (b - x₁) ≤ (x₂ - a) / (b - x₂) :=
    div_le_div₀ (sub_pos.mpr hx₂.1).le (by linarith) (sub_pos.mpr hx₂.2) (by linarith)
  exact Real.log_le_log (div_pos (sub_pos.mpr hx₁.1) (sub_pos.mpr hx₁.2)) hq

private lemma hasDerivAt_logOddsInv (a b s : ℝ) :
    HasDerivAt (logOddsInv a b) (logOddsInvDeriv a b s) s := by
  have h1 : 1 + Real.exp s ≠ 0 := by positivity
  have hn : HasDerivAt (fun t : ℝ ↦ a + b * Real.exp t) (b * Real.exp s) s := by
    simpa using ((Real.hasDerivAt_exp s).const_mul b).const_add a
  have hd : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp s) s := by
    simpa using (Real.hasDerivAt_exp s).const_add 1
  refine (hn.div hd h1).congr_deriv ?_
  dsimp [logOddsInvDeriv]; ring

private lemma hasDerivAt_logOddsFwd {a b x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (logOddsFwd a b) (logOddsFwdDeriv a b x) x := by
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  have hn : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id' x).sub_const a
  have hd : HasDerivAt (fun t : ℝ ↦ b - t) (-1) x := (hasDerivAt_id' x).const_sub b
  have hq := (hn.div hd hbx.ne').log (div_pos hxa hbx).ne'
  refine hq.congr_deriv ?_
  dsimp [logOddsFwdDeriv]
  field_simp [hxa.ne', hbx.ne']
  ring

private lemma logOddsFwdDeriv_pos {a b x : ℝ} (hab : a < b) (hx : x ∈ Ioo a b) :
    0 < logOddsFwdDeriv a b x :=
  div_pos (sub_pos.mpr hab) (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))

private lemma logOddsFwdDeriv_mul_logOddsInvDeriv {a b x : ℝ} (hab : a < b) (hx : x ∈ Ioo a b) :
    logOddsFwdDeriv a b x * logOddsInvDeriv a b (logOddsFwd a b x) = 1 := by
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  have hba : 0 < b - a := sub_pos.mpr hab
  dsimp [logOddsFwdDeriv, logOddsInvDeriv, logOddsFwd]
  rw [Real.exp_log (div_pos hxa hbx)]
  field_simp [hxa.ne', hbx.ne', hba.ne']
  ring

private lemma measurable_logOddsInv (a b : ℝ) : Measurable (logOddsInv a b) := by
  unfold logOddsInv; fun_prop

private lemma measurable_logOddsFwd (a b : ℝ) : Measurable (logOddsFwd a b) := by
  unfold logOddsFwd; fun_prop

private lemma memLp_logOddsPullback {a b : ℝ} (hab : a < b) (f : L2Interval a b) :
    MemLp (fun s : ℝ ↦ (Real.sqrt (logOddsInvDeriv a b s) : ℂ) *
      (f : ℝ → ℂ) (logOddsInv a b s)) 2 volume := by
  have hmeas_f : AEStronglyMeasurable (fun s : ℝ ↦ (f : ℝ → ℂ) (logOddsInv a b s)) volume := by
    have hres := aestronglyMeasurable_comp_of_monotoneOn_deriv MeasurableSet.univ
      (fun s _ ↦ (hasDerivAt_logOddsInv a b s).hasDerivWithinAt) (monotoneOn_logOddsInv hab)
      (fun s _ ↦ logOddsInvDeriv_pos hab s) (measurable_logOddsInv a b)
      ((Lp.aestronglyMeasurable f).mono_measure
        (Measure.restrict_mono (logOddsInv_image_univ hab).subset le_rfl))
    rwa [Measure.restrict_univ] at hres
  have hmeas_sq : AEStronglyMeasurable
      (fun s : ℝ ↦ (Real.sqrt (logOddsInvDeriv a b s) : ℂ)) volume := by
    refine (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp ?_)).aestronglyMeasurable
    unfold logOddsInvDeriv; fun_prop
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ (Real.sqrt (logOddsInvDeriv a b s) : ℂ) *
      (f : ℝ → ℂ) (logOddsInv a b s)) volume := hmeas_sq.mul hmeas_f
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hf2 : IntegrableOn (fun x : ℝ ↦ ‖(f : ℝ → ℂ) x‖ ^ 2)
      (logOddsInv a b '' univ) volume :=
    IntegrableOn.mono_set
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
      (logOddsInv_image_univ hab).subset
  have hf2_img := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    MeasurableSet.univ (fun s _ ↦ (hasDerivAt_logOddsInv a b s).hasDerivWithinAt)
    (monotoneOn_logOddsInv hab) (fun x : ℝ ↦ ‖(f : ℝ → ℂ) x‖ ^ 2)).mp hf2
  rw [← integrableOn_univ]
  refine IntegrableOn.congr_fun hf2_img (fun s _ ↦ ?_) MeasurableSet.univ
  have hd_nn : 0 ≤ logOddsInvDeriv a b s := (logOddsInvDeriv_pos hab s).le
  rw [smul_eq_mul, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hd_nn]

private lemma memLp_logOddsPushforward {a b : ℝ} (hab : a < b) (g : L2Real) :
    MemLp (fun x : ℝ ↦ (Real.sqrt (logOddsFwdDeriv a b x) : ℂ) *
      (g : ℝ → ℂ) (logOddsFwd a b x)) 2 (volume.restrict (Ioo a b)) := by
  have hmeas_g : AEStronglyMeasurable (fun x : ℝ ↦ (g : ℝ → ℂ) (logOddsFwd a b x))
      (volume.restrict (Ioo a b)) := by
    refine aestronglyMeasurable_comp_of_monotoneOn_deriv measurableSet_Ioo
      (fun x hx ↦ (hasDerivAt_logOddsFwd hx).hasDerivWithinAt) (monotoneOn_logOddsFwd hab)
      (fun x hx ↦ logOddsFwdDeriv_pos hab hx) (measurable_logOddsFwd a b) ?_
    rw [logOddsFwd_image_Ioo hab, Measure.restrict_univ]
    exact Lp.aestronglyMeasurable g
  have hmeas_sq : AEStronglyMeasurable
      (fun x : ℝ ↦ (Real.sqrt (logOddsFwdDeriv a b x) : ℂ)) (volume.restrict (Ioo a b)) := by
    refine (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp ?_)).aestronglyMeasurable
    unfold logOddsFwdDeriv; fun_prop
  have hmeas := hmeas_sq.mul hmeas_g
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hg2 : IntegrableOn (fun s : ℝ ↦ ‖(g : ℝ → ℂ) s‖ ^ 2) univ volume :=
    integrableOn_univ.mpr ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp
      (Lp.memLp g))
  have hg2' : IntegrableOn (fun s : ℝ ↦ ‖(g : ℝ → ℂ) s‖ ^ 2)
      (logOddsFwd a b '' Ioo a b) volume := by
    rw [logOddsFwd_image_Ioo hab]; exact hg2
  have hg2_img := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioo (fun x hx ↦ (hasDerivAt_logOddsFwd hx).hasDerivWithinAt)
    (monotoneOn_logOddsFwd hab) (fun s : ℝ ↦ ‖(g : ℝ → ℂ) s‖ ^ 2)).mp hg2'
  refine IntegrableOn.congr_fun hg2_img (fun x hx ↦ ?_) measurableSet_Ioo
  have hd_nn : 0 ≤ logOddsFwdDeriv a b x := (logOddsFwdDeriv_pos hab hx).le
  rw [smul_eq_mul, Pi.mul_apply, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hd_nn]

/-- Unitary log-odds pullback $L^2((a, b); \mathbb{C}) \simeq_{\ell_i} L^2(\mathbb{R}; \mathbb{C})$
given by $(U f)(s) = \sqrt{x'(s)}\, f(x(s))$ with $x(s) = \frac{a + b e^s}{1 + e^s}$. -/
def logOddsPullback {a b : ℝ} (hab : a < b) : L2Interval a b ≃ₗᵢ[ℂ] L2Real where
  toFun f := (memLp_logOddsPullback hab f).toLp _
  invFun g := (memLp_logOddsPushforward hab g).toLp _
  map_add' f₁ f₂ := Lp.ext <| by
    have hcomp : (fun s : ℝ ↦ ((f₁ + f₂ : L2Interval a b) : ℝ → ℂ) (logOddsInv a b s)) =ᵐ[volume]
        fun s : ℝ ↦ (f₁ : ℝ → ℂ) (logOddsInv a b s) + (f₂ : ℝ → ℂ) (logOddsInv a b s) :=
      ae_comp_univ_of_monotone_deriv (hasDerivAt_logOddsInv a b) (monotoneOn_logOddsInv hab)
        (logOddsInvDeriv_pos hab) (Filter.EventuallyEq.filter_mono (Lp.coeFn_add f₁ f₂)
          (ae_mono (Measure.restrict_mono (logOddsInv_image_univ hab).subset le_rfl)))
    filter_upwards [(memLp_logOddsPullback hab (f₁ + f₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_logOddsPullback hab f₁).toLp _)
        ((memLp_logOddsPullback hab f₂).toLp _),
      (memLp_logOddsPullback hab f₁).coeFn_toLp,
      (memLp_logOddsPullback hab f₂).coeFn_toLp, hcomp] with s h1 h2 h3 h4 hc
    rw [h1, h2, Pi.add_apply, h3, h4, hc, mul_add]
  map_smul' c f := Lp.ext <| by
    have hcomp : (fun s : ℝ ↦ ((c • f : L2Interval a b) : ℝ → ℂ) (logOddsInv a b s)) =ᵐ[volume]
        fun s : ℝ ↦ c * (f : ℝ → ℂ) (logOddsInv a b s) :=
      ae_comp_univ_of_monotone_deriv (hasDerivAt_logOddsInv a b) (monotoneOn_logOddsInv hab)
        (logOddsInvDeriv_pos hab) (Filter.EventuallyEq.filter_mono (Lp.coeFn_smul c f)
          (ae_mono (Measure.restrict_mono (logOddsInv_image_univ hab).subset le_rfl)))
    filter_upwards [(memLp_logOddsPullback hab (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_logOddsPullback hab f).toLp _),
      (memLp_logOddsPullback hab f).coeFn_toLp, hcomp] with s h1 h2 h3 hc
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, hc]
    ring
  left_inv f := Lp.ext <| by
    let Tf := (memLp_logOddsPullback hab f).toLp
      (fun s : ℝ ↦ (Real.sqrt (logOddsInvDeriv a b s) : ℂ) * (f : ℝ → ℂ) (logOddsInv a b s))
    have hpull_ae : (Tf : ℝ → ℂ) =ᵐ[volume.restrict (logOddsFwd a b '' Ioo a b)]
        fun s : ℝ ↦ (Real.sqrt (logOddsInvDeriv a b s) : ℂ) * (f : ℝ → ℂ) (logOddsInv a b s) :=
      Filter.EventuallyEq.filter_mono (memLp_logOddsPullback hab f).coeFn_toLp
        (ae_mono Measure.restrict_le_self)
    have hcomp : (fun x : ℝ ↦ (Tf : ℝ → ℂ) (logOddsFwd a b x)) =ᵐ[volume.restrict (Ioo a b)]
        fun x : ℝ ↦ (Real.sqrt (logOddsInvDeriv a b (logOddsFwd a b x)) : ℂ) *
          (f : ℝ → ℂ) (logOddsInv a b (logOddsFwd a b x)) :=
      ae_comp_of_monotoneOn_deriv measurableSet_Ioo
        (fun x hx ↦ (hasDerivAt_logOddsFwd hx).hasDerivWithinAt) (monotoneOn_logOddsFwd hab)
        (fun x hx ↦ logOddsFwdDeriv_pos hab hx) hpull_ae
    filter_upwards [(memLp_logOddsPushforward hab Tf).coeFn_toLp, hcomp,
      ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
    rw [h1, h2, logOddsInv_logOddsFwd hab hx, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.sqrt_mul (logOddsFwdDeriv_pos hab hx).le,
      logOddsFwdDeriv_mul_logOddsInvDeriv hab hx, Real.sqrt_one, Complex.ofReal_one, one_mul]
  right_inv g := Lp.ext <| by
    let Tg := (memLp_logOddsPushforward hab g).toLp
      (fun x : ℝ ↦ (Real.sqrt (logOddsFwdDeriv a b x) : ℂ) * (g : ℝ → ℂ) (logOddsFwd a b x))
    have hcomp : (fun s : ℝ ↦ (Tg : ℝ → ℂ) (logOddsInv a b s)) =ᵐ[volume]
        fun s : ℝ ↦ (Real.sqrt (logOddsFwdDeriv a b (logOddsInv a b s)) : ℂ) *
          (g : ℝ → ℂ) (logOddsFwd a b (logOddsInv a b s)) :=
      ae_comp_univ_of_monotone_deriv (hasDerivAt_logOddsInv a b) (monotoneOn_logOddsInv hab)
        (logOddsInvDeriv_pos hab)
        (Filter.EventuallyEq.filter_mono (memLp_logOddsPushforward hab g).coeFn_toLp
          (ae_mono (Measure.restrict_mono (logOddsInv_image_univ hab).subset le_rfl)))
    filter_upwards [(memLp_logOddsPullback hab Tg).coeFn_toLp, hcomp] with s h1 h2
    have hinv_mem : logOddsInv a b s ∈ Ioo a b := logOddsInv_mem_Ioo hab s
    have hprod : logOddsInvDeriv a b s * logOddsFwdDeriv a b (logOddsInv a b s) = 1 := by
      have h := logOddsFwdDeriv_mul_logOddsInvDeriv hab hinv_mem
      rw [logOddsFwd_logOddsInv hab s] at h
      linarith
    rw [h1, h2, logOddsFwd_logOddsInv hab s, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.sqrt_mul (logOddsInvDeriv_pos hab s).le, hprod, Real.sqrt_one, Complex.ofReal_one,
      one_mul]
  norm_map' f := by
    change ‖(memLp_logOddsPullback hab f).toLp _‖ = ‖f‖
    have hsq : ‖(memLp_logOddsPullback hab f).toLp
        (fun s : ℝ ↦ (Real.sqrt (logOddsInvDeriv a b s) : ℂ) *
          (f : ℝ → ℂ) (logOddsInv a b s))‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [l2_norm_sq_eq, l2_norm_sq_eq]
      have hae : (fun s : ℝ ↦ ‖((memLp_logOddsPullback hab f).toLp _ : ℝ → ℂ) s‖ ^ 2) =ᵐ[volume]
          fun s : ℝ ↦ logOddsInvDeriv a b s • ‖(f : ℝ → ℂ) (logOddsInv a b s)‖ ^ 2 := by
        filter_upwards [(memLp_logOddsPullback hab f).coeFn_toLp] with s hs
        rw [hs, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (logOddsInvDeriv_pos hab s).le, smul_eq_mul]
      rw [integral_congr_ae hae, ← setIntegral_univ,
        ← integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
          (fun s _ ↦ (hasDerivAt_logOddsInv a b s).hasDerivWithinAt) (monotoneOn_logOddsInv hab)
          (fun x : ℝ ↦ ‖(f : ℝ → ℂ) x‖ ^ 2),
        logOddsInv_image_univ hab]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma ae_logOddsPullback {a b : ℝ} (hab : a < b) (f : L2Interval a b) :
    (logOddsPullback hab f : ℝ → ℂ) =ᵐ[volume]
      fun s : ℝ ↦ (Real.sqrt (logOddsInvDeriv a b s) : ℂ) *
        (f : ℝ → ℂ) (logOddsInv a b s) :=
  (memLp_logOddsPullback hab f).coeFn_toLp

private lemma ae_logOddsPullback_symm {a b : ℝ} (hab : a < b) (g : L2Real) :
    ((logOddsPullback hab).symm g : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)]
      fun x : ℝ ↦ (Real.sqrt (logOddsFwdDeriv a b x) : ℂ) *
        (g : ℝ → ℂ) (logOddsFwd a b x) :=
  (memLp_logOddsPushforward hab g).coeFn_toLp

/-! ### 3. Hyperbolic-Tangent Diffeomorphism `L²(ℝ) ≃ₗᵢ[ℂ] L²(-1, 1)` -/

private def tanhInv (y : ℝ) : ℝ :=
  (Real.exp (4 * Real.pi ^ 2 * y) - 1) / (Real.exp (4 * Real.pi ^ 2 * y) + 1)

private def tanhInvDeriv (y : ℝ) : ℝ :=
  8 * Real.pi ^ 2 * Real.exp (4 * Real.pi ^ 2 * y) /
    (Real.exp (4 * Real.pi ^ 2 * y) + 1) ^ 2

private def tanhFwd (ξ : ℝ) : ℝ :=
  Real.log ((1 + ξ) / (1 - ξ)) / (4 * Real.pi ^ 2)

private def tanhFwdDeriv (ξ : ℝ) : ℝ :=
  1 / (2 * Real.pi ^ 2 * (1 - ξ ^ 2))

private lemma tanhInvDeriv_pos (y : ℝ) : 0 < tanhInvDeriv y := by
  dsimp [tanhInvDeriv]
  exact div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)) (Real.exp_pos _))
    (by positivity)

private lemma one_add_tanhInv (y : ℝ) :
    1 + tanhInv y =
      2 * Real.exp (4 * Real.pi ^ 2 * y) / (Real.exp (4 * Real.pi ^ 2 * y) + 1) := by
  have h1 : Real.exp (4 * Real.pi ^ 2 * y) + 1 ≠ 0 := by positivity
  dsimp [tanhInv]; field_simp [h1]; ring

private lemma one_sub_tanhInv (y : ℝ) :
    1 - tanhInv y = 2 / (Real.exp (4 * Real.pi ^ 2 * y) + 1) := by
  have h1 : Real.exp (4 * Real.pi ^ 2 * y) + 1 ≠ 0 := by positivity
  dsimp [tanhInv]; field_simp [h1]; ring

private lemma tanhInv_mem_Ioo (y : ℝ) : tanhInv y ∈ Ioo (-1 : ℝ) 1 := by
  have he : 0 < Real.exp (4 * Real.pi ^ 2 * y) := Real.exp_pos _
  have h1 : 0 < Real.exp (4 * Real.pi ^ 2 * y) + 1 := by positivity
  refine ⟨?_, ?_⟩
  · have hpos : 0 < 1 + tanhInv y := by rw [one_add_tanhInv]; positivity
    linarith
  · have hpos : 0 < 1 - tanhInv y := by rw [one_sub_tanhInv]; positivity
    linarith

private lemma one_sub_tanhInv_sq (y : ℝ) :
    1 - tanhInv y ^ 2 =
      4 * Real.exp (4 * Real.pi ^ 2 * y) / (Real.exp (4 * Real.pi ^ 2 * y) + 1) ^ 2 := by
  have h1 : 1 - tanhInv y ^ 2 = (1 + tanhInv y) * (1 - tanhInv y) := by ring
  rw [h1, one_add_tanhInv, one_sub_tanhInv]
  have hne : Real.exp (4 * Real.pi ^ 2 * y) + 1 ≠ 0 := by positivity
  field_simp [hne]
  ring

private lemma tanhInvDeriv_eq_mul_one_sub_sq (y : ℝ) :
    tanhInvDeriv y = 2 * Real.pi ^ 2 * (1 - tanhInv y ^ 2) := by
  rw [one_sub_tanhInv_sq, tanhInvDeriv]; ring

private lemma tanhFwd_tanhInv (y : ℝ) : tanhFwd (tanhInv y) = y := by
  have h1 : Real.exp (4 * Real.pi ^ 2 * y) + 1 ≠ 0 := by positivity
  have hpi : 4 * Real.pi ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (sq_pos_of_pos Real.pi_pos).ne'
  dsimp [tanhFwd]
  rw [one_add_tanhInv, one_sub_tanhInv]
  have hq : (2 * Real.exp (4 * Real.pi ^ 2 * y) / (Real.exp (4 * Real.pi ^ 2 * y) + 1)) /
      (2 / (Real.exp (4 * Real.pi ^ 2 * y) + 1)) = Real.exp (4 * Real.pi ^ 2 * y) := by
    field_simp [h1]
  rw [hq, Real.log_exp]
  field_simp [hpi]

private lemma tanhInv_tanhFwd {ξ : ℝ} (hξ : ξ ∈ Ioo (-1 : ℝ) 1) : tanhInv (tanhFwd ξ) = ξ := by
  have h1 : 0 < 1 + ξ := by linarith [hξ.1]
  have h2 : 0 < 1 - ξ := by linarith [hξ.2]
  have hpi : 4 * Real.pi ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (sq_pos_of_pos Real.pi_pos).ne'
  dsimp [tanhInv, tanhFwd]
  have hmul : 4 * Real.pi ^ 2 * (Real.log ((1 + ξ) / (1 - ξ)) / (4 * Real.pi ^ 2)) =
      Real.log ((1 + ξ) / (1 - ξ)) := by
    field_simp [hpi]
  rw [hmul, Real.exp_log (div_pos h1 h2)]
  field_simp [h2.ne']
  ring

private lemma tanhInv_image_univ : tanhInv '' univ = Ioo (-1 : ℝ) 1 := by
  ext ξ; simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ tanhInv_mem_Ioo y, fun hξ ↦ ⟨tanhFwd ξ, tanhInv_tanhFwd hξ⟩⟩

private lemma tanhFwd_image_Ioo : tanhFwd '' Ioo (-1 : ℝ) 1 = univ := by
  ext y; simp only [mem_image, mem_univ, iff_true]
  exact ⟨tanhInv y, tanhInv_mem_Ioo y, tanhFwd_tanhInv y⟩

private lemma monotoneOn_tanhInv : MonotoneOn tanhInv univ := by
  intro y₁ _ y₂ _ hle
  have hd1 : 0 < Real.exp (4 * Real.pi ^ 2 * y₁) + 1 := by positivity
  have hd2 : 0 < Real.exp (4 * Real.pi ^ 2 * y₂) + 1 := by positivity
  have hdiff : tanhInv y₂ - tanhInv y₁ =
      2 * (Real.exp (4 * Real.pi ^ 2 * y₂) - Real.exp (4 * Real.pi ^ 2 * y₁)) /
        ((Real.exp (4 * Real.pi ^ 2 * y₁) + 1) * (Real.exp (4 * Real.pi ^ 2 * y₂) + 1)) := by
    dsimp [tanhInv]; field_simp [hd1.ne', hd2.ne']; ring
  have hexp : 0 ≤ Real.exp (4 * Real.pi ^ 2 * y₂) - Real.exp (4 * Real.pi ^ 2 * y₁) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle (by positivity)))
  have hnn : 0 ≤ tanhInv y₂ - tanhInv y₁ := by
    rw [hdiff]; exact div_nonneg (mul_nonneg zero_le_two hexp) (mul_pos hd1 hd2).le
  linarith

private lemma monotoneOn_tanhFwd : MonotoneOn tanhFwd (Ioo (-1 : ℝ) 1) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hle
  have hq : (1 + ξ₁) / (1 - ξ₁) ≤ (1 + ξ₂) / (1 - ξ₂) :=
    div_le_div₀ (by linarith [hξ₂.1]) (by linarith) (by linarith [hξ₂.2]) (by linarith)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Real.log_le_log (div_pos (by linarith [hξ₁.1]) (by linarith [hξ₁.2])) hq

private lemma hasDerivAt_tanhInv (y : ℝ) : HasDerivAt tanhInv (tanhInvDeriv y) y := by
  have h1 : Real.exp (4 * Real.pi ^ 2 * y) + 1 ≠ 0 := by positivity
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (4 * Real.pi ^ 2 * t))
      (4 * Real.pi ^ 2 * Real.exp (4 * Real.pi ^ 2 * y)) y := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 4 * Real.pi ^ 2 * t) (4 * Real.pi ^ 2) y := by
      simpa using (hasDerivAt_id' y).const_mul (4 * Real.pi ^ 2)
    simpa [mul_comm] using hlin.exp
  refine ((he.sub_const 1).div (he.add_const 1) h1).congr_deriv ?_
  dsimp [tanhInvDeriv]; ring

private lemma hasDerivAt_tanhFwd {ξ : ℝ} (hξ : ξ ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt tanhFwd (tanhFwdDeriv ξ) ξ := by
  have h1 : 0 < 1 + ξ := by linarith [hξ.1]
  have h2 : 0 < 1 - ξ := by linarith [hξ.2]
  have h1sq : 1 - ξ ^ 2 ≠ 0 := by nlinarith [hξ.1, hξ.2]
  have hpi : Real.pi ^ 2 ≠ 0 := (sq_pos_of_pos Real.pi_pos).ne'
  have hn : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 ξ := (hasDerivAt_id' ξ).const_add 1
  have hd : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) ξ := (hasDerivAt_id' ξ).const_sub 1
  have hq := ((hn.div hd h2.ne').log (div_pos h1 h2).ne').div_const (4 * Real.pi ^ 2)
  refine hq.congr_deriv ?_
  dsimp [tanhFwdDeriv]
  field_simp [h1.ne', h2.ne', hpi, h1sq]
  ring

private lemma tanhFwdDeriv_pos {ξ : ℝ} (hξ : ξ ∈ Ioo (-1 : ℝ) 1) : 0 < tanhFwdDeriv ξ := by
  have h1sq : 0 < 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
  dsimp [tanhFwdDeriv]
  exact one_div_pos.mpr (mul_pos (mul_pos two_pos (sq_pos_of_pos Real.pi_pos)) h1sq)

private lemma tanhFwdDeriv_mul_tanhInvDeriv {ξ : ℝ} (hξ : ξ ∈ Ioo (-1 : ℝ) 1) :
    tanhFwdDeriv ξ * tanhInvDeriv (tanhFwd ξ) = 1 := by
  have h1sq : 1 - ξ ^ 2 ≠ 0 := by nlinarith [hξ.1, hξ.2]
  have hpi : Real.pi ^ 2 ≠ 0 := (sq_pos_of_pos Real.pi_pos).ne'
  rw [tanhInvDeriv_eq_mul_one_sub_sq, tanhInv_tanhFwd hξ]
  dsimp [tanhFwdDeriv]
  field_simp [hpi, h1sq]

private lemma measurable_tanhInv : Measurable tanhInv := by
  unfold tanhInv; fun_prop

private lemma measurable_tanhFwd : Measurable tanhFwd := by
  unfold tanhFwd; fun_prop

private lemma memLp_tanhPushforward (G : L2Real) :
    MemLp (fun ξ : ℝ ↦ (Real.sqrt (tanhFwdDeriv ξ) : ℂ) * (G : ℝ → ℂ) (tanhFwd ξ))
      2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  have hmeas_G : AEStronglyMeasurable (fun ξ : ℝ ↦ (G : ℝ → ℂ) (tanhFwd ξ))
      (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    refine aestronglyMeasurable_comp_of_monotoneOn_deriv measurableSet_Ioo
      (fun ξ hξ ↦ (hasDerivAt_tanhFwd hξ).hasDerivWithinAt) monotoneOn_tanhFwd
      (fun ξ hξ ↦ tanhFwdDeriv_pos hξ) measurable_tanhFwd ?_
    rw [tanhFwd_image_Ioo, Measure.restrict_univ]
    exact Lp.aestronglyMeasurable G
  have hmeas_sq : AEStronglyMeasurable (fun ξ : ℝ ↦ (Real.sqrt (tanhFwdDeriv ξ) : ℂ))
      (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    refine (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp ?_)).aestronglyMeasurable
    unfold tanhFwdDeriv; fun_prop
  have hmeas := hmeas_sq.mul hmeas_G
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hG2 : IntegrableOn (fun y : ℝ ↦ ‖(G : ℝ → ℂ) y‖ ^ 2) univ volume :=
    integrableOn_univ.mpr ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).mp
      (Lp.memLp G))
  have hG2' : IntegrableOn (fun y : ℝ ↦ ‖(G : ℝ → ℂ) y‖ ^ 2)
      (tanhFwd '' Ioo (-1 : ℝ) 1) volume := by
    rw [tanhFwd_image_Ioo]; exact hG2
  have hG2_img := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioo (fun ξ hξ ↦ (hasDerivAt_tanhFwd hξ).hasDerivWithinAt)
    monotoneOn_tanhFwd (fun y : ℝ ↦ ‖(G : ℝ → ℂ) y‖ ^ 2)).mp hG2'
  refine IntegrableOn.congr_fun hG2_img (fun ξ hξ ↦ ?_) measurableSet_Ioo
  rw [smul_eq_mul, Pi.mul_apply, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (tanhFwdDeriv_pos hξ).le]

private lemma memLp_tanhPullback (F : L2Interval (-1) 1) :
    MemLp (fun y : ℝ ↦ (Real.sqrt (tanhInvDeriv y) : ℂ) * (F : ℝ → ℂ) (tanhInv y))
      2 volume := by
  have hmeas_F : AEStronglyMeasurable (fun y : ℝ ↦ (F : ℝ → ℂ) (tanhInv y)) volume := by
    have hres := aestronglyMeasurable_comp_of_monotoneOn_deriv MeasurableSet.univ
      (fun y _ ↦ (hasDerivAt_tanhInv y).hasDerivWithinAt) monotoneOn_tanhInv
      (fun y _ ↦ tanhInvDeriv_pos y) measurable_tanhInv
      ((Lp.aestronglyMeasurable F).mono_measure
        (Measure.restrict_mono tanhInv_image_univ.subset le_rfl))
    rwa [Measure.restrict_univ] at hres
  have hmeas_sq : AEStronglyMeasurable
      (fun y : ℝ ↦ (Real.sqrt (tanhInvDeriv y) : ℂ)) volume := by
    refine (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp ?_)).aestronglyMeasurable
    unfold tanhInvDeriv; fun_prop
  have hmeas := hmeas_sq.mul hmeas_F
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hF2 : IntegrableOn (fun ξ : ℝ ↦ ‖(F : ℝ → ℂ) ξ‖ ^ 2) (tanhInv '' univ) volume :=
    IntegrableOn.mono_set
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F))
      tanhInv_image_univ.subset
  have hF2_img := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    MeasurableSet.univ (fun y _ ↦ (hasDerivAt_tanhInv y).hasDerivWithinAt)
    monotoneOn_tanhInv (fun ξ : ℝ ↦ ‖(F : ℝ → ℂ) ξ‖ ^ 2)).mp hF2
  rw [← integrableOn_univ]
  refine IntegrableOn.congr_fun hF2_img (fun y _ ↦ ?_) MeasurableSet.univ
  rw [smul_eq_mul, Pi.mul_apply, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (tanhInvDeriv_pos y).le]

/-- Unitary pushforward $L^2(\mathbb{R}; \mathbb{C}) \simeq_{\ell_i} L^2((-1, 1); \mathbb{C})$
mapping $G$ to $\xi \mapsto (\pi \sqrt{2(1 - \xi^2)})^{-1}
G(\frac{1}{4\pi^2}\log\frac{1 + \xi}{1 - \xi})$. -/
def tanhPushforward : L2Real ≃ₗᵢ[ℂ] L2Interval (-1) 1 where
  toFun G := (memLp_tanhPushforward G).toLp _
  invFun F := (memLp_tanhPullback F).toLp _
  map_add' G₁ G₂ := Lp.ext <| by
    have hadd_img : (fun y : ℝ ↦ ((G₁ + G₂ : L2Real) : ℝ → ℂ) y)
        =ᵐ[volume.restrict (tanhFwd '' Ioo (-1 : ℝ) 1)]
        fun y : ℝ ↦ (G₁ : ℝ → ℂ) y + (G₂ : ℝ → ℂ) y :=
      Filter.EventuallyEq.filter_mono (Lp.coeFn_add G₁ G₂) (ae_mono Measure.restrict_le_self)
    have hcomp := ae_comp_of_monotoneOn_deriv measurableSet_Ioo
      (fun ξ hξ ↦ (hasDerivAt_tanhFwd hξ).hasDerivWithinAt) monotoneOn_tanhFwd
      (fun ξ hξ ↦ tanhFwdDeriv_pos hξ) hadd_img
    filter_upwards [(memLp_tanhPushforward (G₁ + G₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_tanhPushforward G₁).toLp _) ((memLp_tanhPushforward G₂).toLp _),
      (memLp_tanhPushforward G₁).coeFn_toLp,
      (memLp_tanhPushforward G₂).coeFn_toLp, hcomp] with ξ h1 h2 h3 h4 hc
    rw [h1, h2, Pi.add_apply, h3, h4, hc, mul_add]
  map_smul' c G := Lp.ext <| by
    have hsmul_img : (fun y : ℝ ↦ ((c • G : L2Real) : ℝ → ℂ) y)
        =ᵐ[volume.restrict (tanhFwd '' Ioo (-1 : ℝ) 1)]
        fun y : ℝ ↦ c * (G : ℝ → ℂ) y :=
      Filter.EventuallyEq.filter_mono (Lp.coeFn_smul c G) (ae_mono Measure.restrict_le_self)
    have hcomp := ae_comp_of_monotoneOn_deriv measurableSet_Ioo
      (fun ξ hξ ↦ (hasDerivAt_tanhFwd hξ).hasDerivWithinAt) monotoneOn_tanhFwd
      (fun ξ hξ ↦ tanhFwdDeriv_pos hξ) hsmul_img
    filter_upwards [(memLp_tanhPushforward (c • G)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_tanhPushforward G).toLp _),
      (memLp_tanhPushforward G).coeFn_toLp, hcomp] with ξ h1 h2 h3 hc
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, hc]
    ring
  left_inv G := Lp.ext <| by
    let TG := (memLp_tanhPushforward G).toLp
      (fun ξ : ℝ ↦ (Real.sqrt (tanhFwdDeriv ξ) : ℂ) * (G : ℝ → ℂ) (tanhFwd ξ))
    have hcomp : (fun y : ℝ ↦ (TG : ℝ → ℂ) (tanhInv y)) =ᵐ[volume]
        fun y : ℝ ↦ (Real.sqrt (tanhFwdDeriv (tanhInv y)) : ℂ) *
          (G : ℝ → ℂ) (tanhFwd (tanhInv y)) :=
      ae_comp_univ_of_monotone_deriv hasDerivAt_tanhInv monotoneOn_tanhInv tanhInvDeriv_pos
        (Filter.EventuallyEq.filter_mono (memLp_tanhPushforward G).coeFn_toLp
          (ae_mono (Measure.restrict_mono tanhInv_image_univ.subset le_rfl)))
    filter_upwards [(memLp_tanhPullback TG).coeFn_toLp, hcomp] with y h1 h2
    have hprod : tanhInvDeriv y * tanhFwdDeriv (tanhInv y) = 1 := by
      have h := tanhFwdDeriv_mul_tanhInvDeriv (tanhInv_mem_Ioo y)
      rw [tanhFwd_tanhInv y] at h
      linarith
    rw [h1, h2, tanhFwd_tanhInv y, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.sqrt_mul (tanhInvDeriv_pos y).le, hprod, Real.sqrt_one, Complex.ofReal_one, one_mul]
  right_inv F := Lp.ext <| by
    let TF := (memLp_tanhPullback F).toLp
      (fun y : ℝ ↦ (Real.sqrt (tanhInvDeriv y) : ℂ) * (F : ℝ → ℂ) (tanhInv y))
    have hpull_ae : (TF : ℝ → ℂ) =ᵐ[volume.restrict (tanhFwd '' Ioo (-1 : ℝ) 1)]
        fun y : ℝ ↦ (Real.sqrt (tanhInvDeriv y) : ℂ) * (F : ℝ → ℂ) (tanhInv y) :=
      Filter.EventuallyEq.filter_mono (memLp_tanhPullback F).coeFn_toLp
        (ae_mono Measure.restrict_le_self)
    have hcomp := ae_comp_of_monotoneOn_deriv measurableSet_Ioo
      (fun ξ hξ ↦ (hasDerivAt_tanhFwd hξ).hasDerivWithinAt) monotoneOn_tanhFwd
      (fun ξ hξ ↦ tanhFwdDeriv_pos hξ) hpull_ae
    filter_upwards [(memLp_tanhPushforward TF).coeFn_toLp, hcomp,
      ae_restrict_mem measurableSet_Ioo] with ξ h1 h2 hξ
    rw [h1, h2, tanhInv_tanhFwd hξ, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.sqrt_mul (tanhFwdDeriv_pos hξ).le, tanhFwdDeriv_mul_tanhInvDeriv hξ,
      Real.sqrt_one, Complex.ofReal_one, one_mul]
  norm_map' G := by
    change ‖(memLp_tanhPushforward G).toLp _‖ = ‖G‖
    have hsq : ‖(memLp_tanhPushforward G).toLp
        (fun ξ : ℝ ↦ (Real.sqrt (tanhFwdDeriv ξ) : ℂ) * (G : ℝ → ℂ) (tanhFwd ξ))‖ ^ 2 =
        ‖G‖ ^ 2 := by
      rw [l2_norm_sq_eq, l2_norm_sq_eq]
      have hae : (fun ξ : ℝ ↦ ‖((memLp_tanhPushforward G).toLp _ : ℝ → ℂ) ξ‖ ^ 2)
          =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
          fun ξ : ℝ ↦ tanhFwdDeriv ξ • ‖(G : ℝ → ℂ) (tanhFwd ξ)‖ ^ 2 := by
        filter_upwards [(memLp_tanhPushforward G).coeFn_toLp, ae_restrict_mem measurableSet_Ioo]
          with ξ hξ hmem
        rw [hξ, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (tanhFwdDeriv_pos hmem).le, smul_eq_mul]
      rw [setIntegral_congr_ae measurableSet_Ioo
        ((ae_restrict_iff' measurableSet_Ioo).mp hae),
        ← integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
          (fun ξ hξ ↦ (hasDerivAt_tanhFwd hξ).hasDerivWithinAt) monotoneOn_tanhFwd
          (fun y : ℝ ↦ ‖(G : ℝ → ℂ) y‖ ^ 2),
        tanhFwd_image_Ioo, setIntegral_univ]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma ae_tanhPushforward (G : L2Real) :
    (tanhPushforward G : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun ξ : ℝ ↦ (Real.sqrt (tanhFwdDeriv ξ) : ℂ) * (G : ℝ → ℂ) (tanhFwd ξ) :=
  (memLp_tanhPushforward G).coeFn_toLp

private lemma ae_tanhPushforward_symm (F : L2Interval (-1) 1) :
    (tanhPushforward.symm F : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ (Real.sqrt (tanhInvDeriv y) : ℂ) * (F : ℝ → ℂ) (tanhInv y) :=
  (memLp_tanhPullback F).coeFn_toLp

/-! ### 4. Koppelman–Pincus Generalized Fourier Equivalence and Transform Pair -/

/-- The Koppelman–Pincus unitary equivalence
`L2Interval a b ≃ₗᵢ[ℂ] L2Interval (-1) 1` for $a < b$, factoring as the log-odds pullback
`logOddsPullback hab`, the $L^2(\mathbb{R})$ Fourier transform `Lp.fourierTransformₗᵢ ℂ`, and the
hyperbolic-tangent pushforward `tanhPushforward`. -/
@[expose] def koppelmanPincusEquiv {a b : ℝ} (hab : a < b) :
    L2Interval a b ≃ₗᵢ[ℂ] L2Interval (-1) 1 :=
  (logOddsPullback hab).trans ((Lp.fourierTransformₗᵢ (E := ℝ) ℂ).trans tanhPushforward)

/-- Unfolding lemma for `koppelmanPincusEquiv`. -/
theorem koppelmanPincusEquiv_def {a b : ℝ} (hab : a < b) :
    koppelmanPincusEquiv hab =
      (logOddsPullback hab).trans ((Lp.fourierTransformₗᵢ (E := ℝ) ℂ).trans tanhPushforward) :=
  rfl

private lemma sqrt_tanhFwdDeriv_eq {ξ : ℝ} (hξ : ξ ∈ Ioo (-1 : ℝ) 1) :
    Real.sqrt (tanhFwdDeriv ξ) = (Real.pi * Real.sqrt 2 * Real.sqrt (1 - ξ ^ 2))⁻¹ := by
  have h1sq : 0 < 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
  rw [tanhFwdDeriv, one_div, Real.sqrt_inv]
  congr 1
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
    Real.sqrt_sq Real.pi_pos.le]
  ring

private lemma genEigenfun_kernel_algebra {a b ξ x : ℝ} (hab : a < b) (hξ : ξ ∈ Ioo (-1 : ℝ) 1)
    (hx : x ∈ Ioo a b) :
    (Real.sqrt (tanhFwdDeriv ξ) : ℂ) * (Real.sqrt (logOddsFwdDeriv a b x) : ℂ) *
      Complex.exp (Complex.I / (2 * Real.pi) * (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) *
        (Real.log ((x - a) / (b - x)) : ℂ)) =
      genEigenfun a b ξ x / (Real.sqrt (1 - ξ ^ 2) : ℂ) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  have h1sq : 0 < 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsq1 : Real.sqrt (1 - ξ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1sq).ne'
  have hpref_real : Real.sqrt (tanhFwdDeriv ξ) * Real.sqrt (logOddsFwdDeriv a b x) =
      (1 / Real.pi * Real.sqrt ((b - a) / (2 * (x - a) * (b - x)))) /
        Real.sqrt (1 - ξ ^ 2) := by
    rw [sqrt_tanhFwdDeriv_eq hξ]
    dsimp [logOddsFwdDeriv]
    have hsplit : (b - a) / (2 * (x - a) * (b - x)) =
        (b - a) / ((x - a) * (b - x)) * (1 / 2) := by
      field_simp [hxa.ne', hbx.ne']
    rw [hsplit, Real.sqrt_mul (div_nonneg hba.le (mul_pos hxa hbx).le),
      Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp [hpi, hsq2, hsq1]
  rw [genEigenfun_def, ← Complex.ofReal_mul, hpref_real, Complex.ofReal_div]
  ring

private lemma star_genEigenfun_kernel_algebra {a b ξ s : ℝ} (hab : a < b)
    (hξ : ξ ∈ Ioo (-1 : ℝ) 1) :
    (Real.sqrt (tanhFwdDeriv ξ) : ℂ) *
      Complex.exp (((-2 * Real.pi * s * tanhFwd ξ : ℝ) : ℂ) * Complex.I) *
      (Real.sqrt (logOddsInvDeriv a b s) : ℂ) =
      (Real.sqrt (1 - ξ ^ 2) : ℂ)⁻¹ *
        star (genEigenfun a b ξ (logOddsInv a b s)) * (logOddsInvDeriv a b s : ℂ) := by
  have hx : logOddsInv a b s ∈ Ioo a b := logOddsInv_mem_Ioo hab s
  have hxd_pos : 0 < logOddsInvDeriv a b s := logOddsInvDeriv_pos hab s
  have hstar_gen : star (genEigenfun a b ξ (logOddsInv a b s)) =
      ((1 / Real.pi * Real.sqrt ((b - a) / (2 * (logOddsInv a b s - a) *
        (b - logOddsInv a b s))) : ℝ) : ℂ) *
        Complex.exp (-((Complex.I / (2 * Real.pi)) * (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) *
          (Real.log ((logOddsInv a b s - a) / (b - logOddsInv a b s)) : ℂ))) := by
    rw [genEigenfun_def, star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal,
      ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
    ring
  have hexp_eq : (((-2 * Real.pi * s * tanhFwd ξ : ℝ) : ℂ) * Complex.I) =
      -((Complex.I / (2 * Real.pi)) * (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) *
        (Real.log ((logOddsInv a b s - a) / (b - logOddsInv a b s)) : ℂ)) := by
    have hlog_s : Real.log ((logOddsInv a b s - a) / (b - logOddsInv a b s)) = s :=
      logOddsFwd_logOddsInv hab s
    have hadd : ξ + 1 = 1 + ξ := add_comm ξ 1
    rw [hlog_s, hadd]
    dsimp [tanhFwd]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
    ring
  have hpref_real : Real.sqrt (tanhFwdDeriv ξ) * Real.sqrt (logOddsInvDeriv a b s) =
      (Real.sqrt (1 - ξ ^ 2))⁻¹ *
        (1 / Real.pi * Real.sqrt ((b - a) / (2 * (logOddsInv a b s - a) *
          (b - logOddsInv a b s)))) * logOddsInvDeriv a b s := by
    have h1sq : 0 < 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
    have hsq1 : Real.sqrt (1 - ξ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1sq).ne'
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hprod_pos : 0 < (logOddsInv a b s - a) * (b - logOddsInv a b s) :=
      mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    have hba_eq : (b - a) / (2 * (logOddsInv a b s - a) * (b - logOddsInv a b s)) =
        (2 * logOddsInvDeriv a b s)⁻¹ := by
      have hsub := logOddsInv_sub_mul_sub_eq (a := a) (b := b) s
      have hba_ne : b - a ≠ 0 := (sub_pos.mpr hab).ne'
      rw [← hsub]
      field_simp [hba_ne, hprod_pos.ne']
    rw [sqrt_tanhFwdDeriv_eq hξ, hba_eq, Real.sqrt_inv, Real.sqrt_mul two_pos.le]
    field_simp [hpi, hsq2, hsq1]
    exact Real.sq_sqrt hxd_pos.le
  have hpref : (Real.sqrt (tanhFwdDeriv ξ) : ℂ) * (Real.sqrt (logOddsInvDeriv a b s) : ℂ) =
      (Real.sqrt (1 - ξ ^ 2) : ℂ)⁻¹ *
        ((1 / Real.pi * Real.sqrt ((b - a) / (2 * (logOddsInv a b s - a) *
          (b - logOddsInv a b s))) : ℝ) : ℂ) * (logOddsInvDeriv a b s : ℂ) := by
    exact_mod_cast hpref_real
  rw [hexp_eq, hstar_gen]
  calc (Real.sqrt (tanhFwdDeriv ξ) : ℂ) *
        Complex.exp (-((Complex.I / (2 * Real.pi)) * (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) *
          (Real.log ((logOddsInv a b s - a) / (b - logOddsInv a b s)) : ℂ))) *
        (Real.sqrt (logOddsInvDeriv a b s) : ℂ)
      = ((Real.sqrt (tanhFwdDeriv ξ) : ℂ) * (Real.sqrt (logOddsInvDeriv a b s) : ℂ)) *
          Complex.exp (-((Complex.I / (2 * Real.pi)) * (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) *
            (Real.log ((logOddsInv a b s - a) / (b - logOddsInv a b s)) : ℂ))) := by ring
    _ = (Real.sqrt (1 - ξ ^ 2) : ℂ)⁻¹ *
          (((1 / Real.pi * Real.sqrt ((b - a) / (2 * (logOddsInv a b s - a) *
            (b - logOddsInv a b s))) : ℝ) : ℂ) *
          Complex.exp (-((Complex.I / (2 * Real.pi)) * (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) *
            (Real.log ((logOddsInv a b s - a) / (b - logOddsInv a b s)) : ℂ)))) *
          (logOddsInvDeriv a b s : ℂ) := by rw [hpref]; ring

private lemma aestronglyMeasurable_genEigenfun_x {a b ξ : ℝ} (_hξ : ξ ∈ Ioo (-1 : ℝ) 1) :
    AEStronglyMeasurable (fun x : ℝ ↦ genEigenfun a b ξ x) (volume.restrict (Ioo a b)) := by
  refine ContinuousOn.aestronglyMeasurable (fun x hx ↦ ?_) measurableSet_Ioo
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  have h1 : ContinuousAt (fun t : ℝ ↦
      ((1 / Real.pi * Real.sqrt ((b - a) / (2 * (t - a) * (b - t))) : ℝ) : ℂ)) x := by
    refine Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul ?_)
    exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.div
      ((Continuous.continuousAt (by fun_prop)).mul (Continuous.continuousAt (by fun_prop)))
      (mul_ne_zero (mul_ne_zero two_ne_zero hxa.ne') hbx.ne'))
  have h2 : ContinuousAt (fun t : ℝ ↦ Complex.exp ((Complex.I / (2 * Real.pi)) *
      (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) * (Real.log ((t - a) / (b - t)) : ℂ))) x := by
    refine Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul ?_)
    refine Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_log (div_pos hxa hbx).ne').comp
        (f := fun t : ℝ ↦ (t - a) / (b - t))
        ((Continuous.continuousAt (by fun_prop)).div
          (Continuous.continuousAt (by fun_prop)) hbx.ne'))
  have heq : (fun t : ℝ ↦ genEigenfun a b ξ t) = fun t : ℝ ↦
      ((1 / Real.pi * Real.sqrt ((b - a) / (2 * (t - a) * (b - t))) : ℝ) : ℂ) *
        Complex.exp ((Complex.I / (2 * Real.pi)) * (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) *
          (Real.log ((t - a) / (b - t)) : ℂ)) :=
    funext fun t ↦ genEigenfun_def a b ξ t
  rw [heq]
  exact (h1.mul h2).continuousWithinAt

private lemma aestronglyMeasurable_genEigenfun_xi {a b x : ℝ} (_hx : x ∈ Ioo a b) :
    AEStronglyMeasurable (fun ξ : ℝ ↦ genEigenfun a b ξ x)
      (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  refine ContinuousOn.aestronglyMeasurable (fun ξ hξ ↦ ?_) measurableSet_Ioo
  have h1p : 0 < ξ + 1 := by linarith [hξ.1]
  have h1m : 0 < 1 - ξ := by linarith [hξ.2]
  have h2 : ContinuousAt (fun t : ℝ ↦ Complex.exp ((Complex.I / (2 * Real.pi)) *
      (Real.log ((t + 1) / (1 - t)) : ℂ) * (Real.log ((x - a) / (b - x)) : ℂ))) ξ := by
    refine Complex.continuous_exp.continuousAt.comp ((continuousAt_const.mul ?_).mul
      continuousAt_const)
    refine Complex.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_log (div_pos h1p h1m).ne').comp
        (f := fun t : ℝ ↦ (t + 1) / (1 - t))
        ((Continuous.continuousAt (by fun_prop)).div
          (Continuous.continuousAt (by fun_prop)) h1m.ne'))
  have heq : (fun t : ℝ ↦ genEigenfun a b t x) = fun t : ℝ ↦
      ((1 / Real.pi * Real.sqrt ((b - a) / (2 * (x - a) * (b - x))) : ℝ) : ℂ) *
        Complex.exp ((Complex.I / (2 * Real.pi)) * (Real.log ((t + 1) / (1 - t)) : ℂ) *
          (Real.log ((x - a) / (b - x)) : ℂ)) :=
    funext fun t ↦ genEigenfun_def a b t x
  rw [heq]
  exact (continuousAt_const.mul h2).continuousWithinAt

/-- Integrability of $x \mapsto \overline{g_\xi(x)} f(x)$ on $(a, b)$ when
$((x - a)(b - x))^{-1/2} \|f(x)\| \in L^1(a, b)$ and $f$ is measurable on $(a, b)$. -/
theorem integrableOn_star_genEigenfun_mul {a b ξ : ℝ} (hab : a < b) (hξ : ξ ∈ Ioo (-1 : ℝ) 1)
    {f : ℝ → ℂ} (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo a b)))
    (hf : IntegrableOn (fun x : ℝ ↦ ((x - a) * (b - x)) ^ (-1 / 2 : ℝ) * ‖f x‖)
      (Ioo a b) volume) :
    IntegrableOn (fun x : ℝ ↦ star (genEigenfun a b ξ x) * f x) (Ioo a b) volume := by
  have hmeas_star : AEStronglyMeasurable (fun x : ℝ ↦ star (genEigenfun a b ξ x))
      (volume.restrict (Ioo a b)) :=
    continuous_star.comp_aestronglyMeasurable (aestronglyMeasurable_genEigenfun_x hξ)
  set C : ℝ := 1 / Real.pi * Real.sqrt ((b - a) / 2)
  have hC_nn : 0 ≤ C := by positivity
  refine (hf.const_mul C).mono' (hmeas_star.mul hf_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  have hba : 0 < b - a := sub_pos.mpr hab
  have hnorm_gen : ‖star (genEigenfun a b ξ x)‖ =
      C * ((x - a) * (b - x)) ^ (-1 / 2 : ℝ) := by
    rw [norm_star, genEigenfun_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hexp_norm : ‖Complex.exp ((Complex.I / (2 * Real.pi)) *
        (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) * (Real.log ((x - a) / (b - x)) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : ((Complex.I / (2 * Real.pi)) * (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) *
          (Real.log ((x - a) / (b - x)) : ℂ)).re = 0 := by
        simp [Complex.div_re, Complex.mul_re]
      rw [hre, Real.exp_zero]
    rw [hexp_norm, mul_one]
    have hsplit : (b - a) / (2 * (x - a) * (b - x)) =
        ((b - a) / 2) * ((x - a) * (b - x))⁻¹ := by
      field_simp [hxa.ne', hbx.ne']
    have hsq_rpow : (Real.sqrt ((x - a) * (b - x)))⁻¹ = ((x - a) * (b - x)) ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (mul_pos hxa hbx).le]; ring_nf
    rw [hsplit, Real.sqrt_mul (by positivity), Real.sqrt_inv, hsq_rpow]
    dsimp [C]; ring
  rw [norm_mul, hnorm_gen, mul_assoc]

/-- Forward Koppelman–Pincus transform formula (Section 2.2, line 210 of `Conv1D-v2.tex`):
when $((x - a)(b - x))^{-1/2} \|f(x)\| \in L^1(a, b)$,
$(F f)(\xi) = \frac{1}{\sqrt{1 - \xi^2}} \int_a^b \overline{g_\xi(x)} f(x)\,dx$
for almost every $\xi \in (-1, 1)$. -/
theorem koppelmanPincusEquiv_apply_ae {a b : ℝ} (hab : a < b) (f : L2Interval a b)
    (hf : IntegrableOn (fun x : ℝ ↦ ((x - a) * (b - x)) ^ (-1 / 2 : ℝ) * ‖(f : ℝ → ℂ) x‖)
      (Ioo a b) volume) :
    (koppelmanPincusEquiv hab f : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun ξ : ℝ ↦ (Real.sqrt (1 - ξ ^ 2) : ℂ)⁻¹ *
        ∫ x in Ioo a b, star (genEigenfun a b ξ x) * (f : ℝ → ℂ) x := by
  let g : ℝ → ℂ := fun s ↦ (Real.sqrt (logOddsInvDeriv a b s) : ℂ) *
    (f : ℝ → ℂ) (logOddsInv a b s)
  have hg_ae : (logOddsPullback hab f : ℝ → ℂ) =ᵐ[volume] g := ae_logOddsPullback hab f
  have hg_mem : MemLp g 2 volume := (Lp.memLp (logOddsPullback hab f)).ae_eq hg_ae
  have hg_toLp : logOddsPullback hab f = hg_mem.toLp g :=
    Lp.ext (hg_ae.trans hg_mem.coeFn_toLp.symm)
  have hg_int : Integrable g volume := by
    have hf_img : IntegrableOn
        (fun x : ℝ ↦ ((x - a) * (b - x)) ^ (-1 / 2 : ℝ) * ‖(f : ℝ → ℂ) x‖)
        (logOddsInv a b '' univ) volume :=
      IntegrableOn.mono_set hf (logOddsInv_image_univ hab).subset
    have hcomp := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn MeasurableSet.univ
      (fun s _ ↦ (hasDerivAt_logOddsInv a b s).hasDerivWithinAt)
      (monotoneOn_logOddsInv hab)
      (fun x : ℝ ↦ ((x - a) * (b - x)) ^ (-1 / 2 : ℝ) * ‖(f : ℝ → ℂ) x‖)).mp hf_img
    have hscaled : Integrable (fun s : ℝ ↦ Real.sqrt (b - a) * (logOddsInvDeriv a b s •
        (((logOddsInv a b s - a) * (b - logOddsInv a b s)) ^ (-1 / 2 : ℝ) *
          ‖(f : ℝ → ℂ) (logOddsInv a b s)‖))) volume := by
      rw [← integrableOn_univ]
      exact hcomp.const_mul (Real.sqrt (b - a))
    refine hscaled.mono hg_mem.aestronglyMeasurable (.of_forall fun s ↦ ?_)
    have hx := logOddsInv_mem_Ioo hab s
    have hprod_pos : 0 < (logOddsInv a b s - a) * (b - logOddsInv a b s) :=
      mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hsqrt_eq : Real.sqrt (logOddsInvDeriv a b s) =
        Real.sqrt (b - a) * (logOddsInvDeriv a b s *
          ((logOddsInv a b s - a) * (b - logOddsInv a b s)) ^ (-1 / 2 : ℝ)) := by
      have hinv : ((logOddsInv a b s - a) * (b - logOddsInv a b s)) ^ (-1 / 2 : ℝ) =
          (Real.sqrt ((logOddsInv a b s - a) * (b - logOddsInv a b s)))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hprod_pos.le]; ring_nf
      have hd_eq := logOddsInv_sub_mul_sub_eq (a := a) (b := b) s
      have hsq1 : Real.sqrt ((logOddsInv a b s - a) * (b - logOddsInv a b s)) ≠ 0 :=
        (Real.sqrt_pos.mpr hprod_pos).ne'
      have hsq2 : Real.sqrt (b - a) ≠ 0 := (Real.sqrt_pos.mpr hba_pos).ne'
      have hba_sq : b - a = Real.sqrt (b - a) ^ 2 := (Real.sq_sqrt hba_pos.le).symm
      have hp_sq : (logOddsInv a b s - a) * (b - logOddsInv a b s) =
          Real.sqrt ((logOddsInv a b s - a) * (b - logOddsInv a b s)) ^ 2 :=
        (Real.sq_sqrt hprod_pos.le).symm
      symm
      calc Real.sqrt (b - a) * (logOddsInvDeriv a b s *
            ((logOddsInv a b s - a) * (b - logOddsInv a b s)) ^ (-1 / 2 : ℝ))
          = Real.sqrt (b - a) *
              ((Real.sqrt ((logOddsInv a b s - a) * (b - logOddsInv a b s)) ^ 2 /
                Real.sqrt (b - a) ^ 2) *
                (Real.sqrt ((logOddsInv a b s - a) * (b - logOddsInv a b s)))⁻¹) := by
              rw [← hd_eq, hinv, ← hp_sq, ← hba_sq]
        _ = Real.sqrt ((logOddsInv a b s - a) * (b - logOddsInv a b s)) / Real.sqrt (b - a) := by
              field_simp [hsq1, hsq2]
        _ = Real.sqrt (logOddsInvDeriv a b s) := by rw [← hd_eq, Real.sqrt_div hprod_pos.le]
    have hnorm_g : ‖g s‖ = Real.sqrt (b - a) * (logOddsInvDeriv a b s •
        (((logOddsInv a b s - a) * (b - logOddsInv a b s)) ^ (-1 / 2 : ℝ) *
          ‖(f : ℝ → ℂ) (logOddsInv a b s)‖)) := by
      dsimp only [g]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hsqrt_eq,
        smul_eq_mul]
      ring
    rw [hnorm_g, Real.norm_eq_abs]
    exact le_abs_self _
  have hfour_ae : ((Lp.fourierTransformₗᵢ (E := ℝ) ℂ (logOddsPullback hab f) : L2Real) : ℝ → ℂ)
      =ᵐ[volume] 𝓕 g := by
    rw [hg_toLp]
    exact hg_int.coeFn_fourier_toLp hg_mem
  have hpush_ae := ae_tanhPushforward ((Lp.fourierTransformₗᵢ (E := ℝ) ℂ) (logOddsPullback hab f))
  have hcomp_ae : (fun ξ : ℝ ↦ ((Lp.fourierTransformₗᵢ (E := ℝ) ℂ
        (logOddsPullback hab f) : L2Real) : ℝ → ℂ) (tanhFwd ξ))
      =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] fun ξ : ℝ ↦ 𝓕 g (tanhFwd ξ) := by
    refine ae_comp_of_monotoneOn_deriv measurableSet_Ioo
      (fun ξ hξ ↦ (hasDerivAt_tanhFwd hξ).hasDerivWithinAt) monotoneOn_tanhFwd
      (fun ξ hξ ↦ tanhFwdDeriv_pos hξ) ?_
    rwa [tanhFwd_image_Ioo, Measure.restrict_univ]
  filter_upwards [hpush_ae, hcomp_ae, ae_restrict_mem measurableSet_Ioo] with ξ h1 h2 hξ
  change (tanhPushforward ((Lp.fourierTransformₗᵢ (E := ℝ) ℂ) (logOddsPullback hab f)) :
    ℝ → ℂ) ξ = _
  rw [h1, h2, Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  have hcongr : (∫ s : ℝ, (Real.sqrt (tanhFwdDeriv ξ) : ℂ) *
        (Complex.exp (((-2 * Real.pi * s * tanhFwd ξ : ℝ) : ℂ) * Complex.I) • g s)) =
      ∫ s : ℝ, logOddsInvDeriv a b s • ((Real.sqrt (1 - ξ ^ 2) : ℂ)⁻¹ *
        (star (genEigenfun a b ξ (logOddsInv a b s)) * (f : ℝ → ℂ) (logOddsInv a b s))) := by
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only [g]
    rw [smul_eq_mul, Complex.real_smul, ← mul_assoc, ← mul_assoc]
    calc (Real.sqrt (tanhFwdDeriv ξ) : ℂ) *
          Complex.exp (((-2 * Real.pi * s * tanhFwd ξ : ℝ) : ℂ) * Complex.I) *
          (Real.sqrt (logOddsInvDeriv a b s) : ℂ) * (f : ℝ → ℂ) (logOddsInv a b s)
        = ((Real.sqrt (1 - ξ ^ 2) : ℂ)⁻¹ * star (genEigenfun a b ξ (logOddsInv a b s)) *
            (logOddsInvDeriv a b s : ℂ)) * (f : ℝ → ℂ) (logOddsInv a b s) := by
          rw [star_genEigenfun_kernel_algebra hab hξ]
      _ = (logOddsInvDeriv a b s : ℂ) * ((Real.sqrt (1 - ξ ^ 2) : ℂ)⁻¹ *
            (star (genEigenfun a b ξ (logOddsInv a b s)) * (f : ℝ → ℂ) (logOddsInv a b s))) := by
          ring
  rw [hcongr, ← setIntegral_univ, ← integral_image_eq_integral_deriv_smul_of_monotoneOn
    MeasurableSet.univ (fun s _ ↦ (hasDerivAt_logOddsInv a b s).hasDerivWithinAt)
    (monotoneOn_logOddsInv hab)
    (fun x : ℝ ↦ (Real.sqrt (1 - ξ ^ 2) : ℂ)⁻¹ *
      (star (genEigenfun a b ξ x) * (f : ℝ → ℂ) x)),
    logOddsInv_image_univ hab, integral_const_mul]

/-- Integrability of $\xi \mapsto g_\xi(x) F(\xi) / \sqrt{1 - \xi^2}$ on $(-1, 1)$ when
$(1 - \xi^2)^{-1/2} \|F(\xi)\| \in L^1(-1, 1)$ and $F$ is measurable on $(-1, 1)$. -/
theorem integrableOn_genEigenfun_mul_div_sqrt {a b x : ℝ} (_hab : a < b) (hx : x ∈ Ioo a b)
    {F : ℝ → ℂ} (hF_meas : AEStronglyMeasurable F (volume.restrict (Ioo (-1 : ℝ) 1)))
    (hF : IntegrableOn (fun ξ : ℝ ↦ (1 - ξ ^ 2) ^ (-1 / 2 : ℝ) * ‖F ξ‖)
      (Ioo (-1 : ℝ) 1) volume) :
    IntegrableOn (fun ξ : ℝ ↦ genEigenfun a b ξ x * F ξ / (Real.sqrt (1 - ξ ^ 2) : ℂ))
      (Ioo (-1 : ℝ) 1) volume := by
  have hmeas_g : AEStronglyMeasurable (fun ξ : ℝ ↦ genEigenfun a b ξ x)
      (volume.restrict (Ioo (-1 : ℝ) 1)) := aestronglyMeasurable_genEigenfun_xi hx
  have hmeas_sq : AEStronglyMeasurable (fun ξ : ℝ ↦ (Real.sqrt (1 - ξ ^ 2) : ℂ)⁻¹)
      (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2)))
      |>.inv).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun ξ : ℝ ↦ genEigenfun a b ξ x * F ξ / (Real.sqrt (1 - ξ ^ 2) : ℂ))
      (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    simp_rw [div_eq_mul_inv]
    exact (hmeas_g.mul hF_meas).mul hmeas_sq
  set C : ℝ := 1 / Real.pi * Real.sqrt ((b - a) / (2 * (x - a) * (b - x)))
  refine (hF.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
  have h1sq : 0 < 1 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
  have hnorm_g : ‖genEigenfun a b ξ x‖ = C := by
    rw [genEigenfun_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hexp_norm : ‖Complex.exp ((Complex.I / (2 * Real.pi)) *
        (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) * (Real.log ((x - a) / (b - x)) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : ((Complex.I / (2 * Real.pi)) * (Real.log ((ξ + 1) / (1 - ξ)) : ℂ) *
          (Real.log ((x - a) / (b - x)) : ℂ)).re = 0 := by
        simp [Complex.div_re, Complex.mul_re]
      rw [hre, Real.exp_zero]
    rw [hexp_norm, mul_one]
  have hsq_eq : ‖(Real.sqrt (1 - ξ ^ 2) : ℂ)‖⁻¹ = (1 - ξ ^ 2) ^ (-1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_neg h1sq.le]
    ring_nf
  rw [norm_div, norm_mul, hnorm_g, div_eq_mul_inv, mul_assoc, hsq_eq, mul_comm ‖F ξ‖]

/-- Inverse Koppelman–Pincus transform formula (Section 2.2, line 211 of `Conv1D-v2.tex`):
when $(1 - \xi^2)^{-1/2} \|F(\xi)\| \in L^1(-1, 1)$,
$(F^{-1} F)(x) = \int_{-1}^1 g_\xi(x) F(\xi) \frac{d\xi}{\sqrt{1 - \xi^2}}$
for almost every $x \in (a, b)$. -/
theorem koppelmanPincusEquiv_symm_apply_ae {a b : ℝ} (hab : a < b) (F : L2Interval (-1) 1)
    (hF : IntegrableOn (fun ξ : ℝ ↦ (1 - ξ ^ 2) ^ (-1 / 2 : ℝ) * ‖(F : ℝ → ℂ) ξ‖)
      (Ioo (-1 : ℝ) 1) volume) :
    ((koppelmanPincusEquiv hab).symm F : ℝ → ℂ) =ᵐ[volume.restrict (Ioo a b)]
      fun x : ℝ ↦ ∫ ξ in Ioo (-1 : ℝ) 1,
        genEigenfun a b ξ x * (F : ℝ → ℂ) ξ / (Real.sqrt (1 - ξ ^ 2) : ℂ) := by
  let G : ℝ → ℂ := fun y ↦ (Real.sqrt (tanhInvDeriv y) : ℂ) * (F : ℝ → ℂ) (tanhInv y)
  have hG_ae : (tanhPushforward.symm F : ℝ → ℂ) =ᵐ[volume] G := ae_tanhPushforward_symm F
  have hG_mem : MemLp G 2 volume := (Lp.memLp (tanhPushforward.symm F)).ae_eq hG_ae
  have hG_int : Integrable G volume := by
    have hF_img : IntegrableOn
        (fun ξ : ℝ ↦ (1 - ξ ^ 2) ^ (-1 / 2 : ℝ) * ‖(F : ℝ → ℂ) ξ‖)
        (tanhInv '' univ) volume :=
      IntegrableOn.mono_set hF tanhInv_image_univ.subset
    have hcomp := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn MeasurableSet.univ
      (fun y _ ↦ (hasDerivAt_tanhInv y).hasDerivWithinAt) monotoneOn_tanhInv
      (fun ξ : ℝ ↦ (1 - ξ ^ 2) ^ (-1 / 2 : ℝ) * ‖(F : ℝ → ℂ) ξ‖)).mp hF_img
    have hscaled : Integrable (fun y : ℝ ↦ (Real.pi * Real.sqrt 2)⁻¹ * (tanhInvDeriv y •
        ((1 - tanhInv y ^ 2) ^ (-1 / 2 : ℝ) * ‖(F : ℝ → ℂ) (tanhInv y)‖))) volume := by
      rw [← integrableOn_univ]
      exact hcomp.const_mul (Real.pi * Real.sqrt 2)⁻¹
    refine hscaled.mono hG_mem.aestronglyMeasurable (.of_forall fun y ↦ ?_)
    have hξ := tanhInv_mem_Ioo y
    have h1sq : 0 < 1 - tanhInv y ^ 2 := by nlinarith [hξ.1, hξ.2]
    have hsq2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hsqrt_eq : Real.sqrt (tanhInvDeriv y) =
        (Real.pi * Real.sqrt 2)⁻¹ * (tanhInvDeriv y * (1 - tanhInv y ^ 2) ^ (-1 / 2 : ℝ)) := by
      have hr : (Real.pi * Real.sqrt 2)⁻¹ *
          (tanhInvDeriv y * (1 - tanhInv y ^ 2) ^ (-1 / 2 : ℝ)) =
          Real.sqrt (tanhInvDeriv y) := by
        rw [tanhInvDeriv_eq_mul_one_sub_sq, Real.sqrt_mul (by positivity),
          Real.sqrt_mul two_pos.le, Real.sqrt_sq Real.pi_pos.le]
        have h1pow : (1 - tanhInv y ^ 2) * (1 - tanhInv y ^ 2) ^ (-1 / 2 : ℝ) =
            Real.sqrt (1 - tanhInv y ^ 2) := by
          rw [Real.sqrt_eq_rpow]
          nth_rw 1 [← Real.rpow_one (1 - tanhInv y ^ 2)]
          rw [← Real.rpow_add h1sq]
          norm_num
        have hcoef : (Real.pi * Real.sqrt 2)⁻¹ * (2 * Real.pi ^ 2) = Real.pi * Real.sqrt 2 := by
          field_simp [Real.pi_ne_zero, hsq2_ne]
          rw [Real.sq_sqrt two_pos.le]
        calc (Real.pi * Real.sqrt 2)⁻¹ * (2 * Real.pi ^ 2 * (1 - tanhInv y ^ 2) *
              (1 - tanhInv y ^ 2) ^ (-1 / 2 : ℝ))
            = ((Real.pi * Real.sqrt 2)⁻¹ * (2 * Real.pi ^ 2)) *
                ((1 - tanhInv y ^ 2) * (1 - tanhInv y ^ 2) ^ (-1 / 2 : ℝ)) := by ring
          _ = Real.pi * Real.sqrt 2 * Real.sqrt (1 - tanhInv y ^ 2) := by rw [hcoef, h1pow]
          _ = Real.sqrt 2 * Real.pi * Real.sqrt (1 - tanhInv y ^ 2) := by ring
      exact hr.symm
    have hnorm_G : ‖G y‖ = (Real.pi * Real.sqrt 2)⁻¹ * (tanhInvDeriv y •
        ((1 - tanhInv y ^ 2) ^ (-1 / 2 : ℝ) * ‖(F : ℝ → ℂ) (tanhInv y)‖)) := by
      dsimp only [G]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hsqrt_eq,
        smul_eq_mul]
      ring
    rw [hnorm_G, Real.norm_eq_abs]
    exact le_abs_self _
  have hinv_ae : (((Lp.fourierTransformₗᵢ (E := ℝ) ℂ).symm
        (tanhPushforward.symm F) : L2Real) : ℝ → ℂ) =ᵐ[volume] 𝓕⁻ G := by
    have hcont_inv : Continuous (𝓕⁻ G) := by
      have heq : 𝓕⁻ G = fun s : ℝ ↦ 𝓕 G (-s) := funext fun s ↦ Real.fourierInv_eq_fourier_neg G s
      rw [heq]
      exact hG_int.continuous_fourier.comp continuous_neg
    let u : L2Real := 𝓕⁻ (tanhPushforward.symm F)
    have hu : (Lp.fourierTransformₗᵢ (E := ℝ) ℂ).symm (tanhPushforward.symm F) = u := rfl
    rw [hu]
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq u hcont_inv.locallyIntegrable fun φ ↦ ?_
    dsimp only [u]
    rw [← Lp.fourierInv_toTemperedDistribution_eq]
    exact Lp.fourierInv_toTemperedDistribution_apply (tanhPushforward.symm F) hG_int hG_ae φ
  have hpull_ae := ae_logOddsPullback_symm hab
    ((Lp.fourierTransformₗᵢ (E := ℝ) ℂ).symm (tanhPushforward.symm F))
  have hcomp_ae : (fun x : ℝ ↦ (((Lp.fourierTransformₗᵢ (E := ℝ) ℂ).symm
        (tanhPushforward.symm F) : L2Real) : ℝ → ℂ) (logOddsFwd a b x))
      =ᵐ[volume.restrict (Ioo a b)] fun x : ℝ ↦ 𝓕⁻ G (logOddsFwd a b x) := by
    refine ae_comp_of_monotoneOn_deriv measurableSet_Ioo
      (fun x hx ↦ (hasDerivAt_logOddsFwd hx).hasDerivWithinAt) (monotoneOn_logOddsFwd hab)
      (fun x hx ↦ logOddsFwdDeriv_pos hab hx) ?_
    rwa [logOddsFwd_image_Ioo hab, Measure.restrict_univ]
  filter_upwards [hpull_ae, hcomp_ae, ae_restrict_mem measurableSet_Ioo] with x h1 h2 hx
  change ((logOddsPullback hab).symm ((Lp.fourierTransformₗᵢ (E := ℝ) ℂ).symm
    (tanhPushforward.symm F)) : ℝ → ℂ) x = _
  rw [h1, h2, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul]
  have hcongr : (∫ y : ℝ, (Real.sqrt (logOddsFwdDeriv a b x) : ℂ) *
        (Complex.exp (((-2 * Real.pi * y * (-logOddsFwd a b x) : ℝ) : ℂ) * Complex.I) • G y)) =
      ∫ y : ℝ, tanhInvDeriv y • (genEigenfun a b (tanhInv y) x *
        (F : ℝ → ℂ) (tanhInv y) / (Real.sqrt (1 - tanhInv y ^ 2) : ℂ)) := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hξ : tanhInv y ∈ Ioo (-1 : ℝ) 1 := tanhInv_mem_Ioo y
    have htd_pos : 0 < tanhInvDeriv y := tanhInvDeriv_pos y
    have hsqrt_rel : Real.sqrt (tanhInvDeriv y) =
        Real.sqrt (tanhFwdDeriv (tanhInv y)) * tanhInvDeriv y := by
      have hprod : tanhFwdDeriv (tanhInv y) * tanhInvDeriv y = 1 := by
        have h := tanhFwdDeriv_mul_tanhInvDeriv hξ
        rwa [tanhFwd_tanhInv y] at h
      have hinv : tanhFwdDeriv (tanhInv y) = (tanhInvDeriv y)⁻¹ :=
        eq_inv_of_mul_eq_one_left hprod
      rw [hinv, Real.sqrt_inv, inv_mul_eq_div, eq_div_iff (Real.sqrt_pos.mpr htd_pos).ne',
        Real.mul_self_sqrt htd_pos.le]
    have hexp_eq : (((-2 * Real.pi * y * (-logOddsFwd a b x) : ℝ) : ℂ) * Complex.I) =
        Complex.I / (2 * Real.pi) * (Real.log ((tanhInv y + 1) / (1 - tanhInv y)) : ℂ) *
          (Real.log ((x - a) / (b - x)) : ℂ) := by
      have hy_eq : Real.log ((tanhInv y + 1) / (1 - tanhInv y)) / (4 * Real.pi ^ 2) = y := by
        rw [add_comm (tanhInv y) 1]; exact tanhFwd_tanhInv y
      have hy' : y = Real.log ((tanhInv y + 1) / (1 - tanhInv y)) / (4 * Real.pi ^ 2) := hy_eq.symm
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      dsimp [logOddsFwd]
      nth_rw 1 [hy']
      push_cast
      field_simp [hpi]
      ring
    dsimp only [G]
    rw [smul_eq_mul, Complex.real_smul, ← mul_assoc, ← mul_assoc, hsqrt_rel, hexp_eq,
      Complex.ofReal_mul (Real.sqrt (tanhFwdDeriv (tanhInv y))) (tanhInvDeriv y)]
    calc (Real.sqrt (logOddsFwdDeriv a b x) : ℂ) *
          Complex.exp (Complex.I / (2 * Real.pi) *
            (Real.log ((tanhInv y + 1) / (1 - tanhInv y)) : ℂ) *
            (Real.log ((x - a) / (b - x)) : ℂ)) *
          ((Real.sqrt (tanhFwdDeriv (tanhInv y)) : ℂ) * (tanhInvDeriv y : ℂ)) *
          (F : ℝ → ℂ) (tanhInv y)
        = ((Real.sqrt (tanhFwdDeriv (tanhInv y)) : ℂ) * (Real.sqrt (logOddsFwdDeriv a b x) : ℂ) *
            Complex.exp (Complex.I / (2 * Real.pi) *
              (Real.log ((tanhInv y + 1) / (1 - tanhInv y)) : ℂ) *
              (Real.log ((x - a) / (b - x)) : ℂ))) *
            (F : ℝ → ℂ) (tanhInv y) * (tanhInvDeriv y : ℂ) := by ring
      _ = (genEigenfun a b (tanhInv y) x / (Real.sqrt (1 - tanhInv y ^ 2) : ℂ)) *
            (F : ℝ → ℂ) (tanhInv y) * (tanhInvDeriv y : ℂ) := by
          rw [genEigenfun_kernel_algebra hab hξ hx]
      _ = (tanhInvDeriv y : ℂ) * (genEigenfun a b (tanhInv y) x *
            (F : ℝ → ℂ) (tanhInv y) / (Real.sqrt (1 - tanhInv y ^ 2) : ℂ)) := by ring
  rw [hcongr, ← setIntegral_univ, ← integral_image_eq_integral_deriv_smul_of_monotoneOn
    MeasurableSet.univ (fun y _ ↦ (hasDerivAt_tanhInv y).hasDerivWithinAt) monotoneOn_tanhInv
    (fun ξ : ℝ ↦ genEigenfun a b ξ x * (F : ℝ → ℂ) ξ / (Real.sqrt (1 - ξ ^ 2) : ℂ)),
    tanhInv_image_univ]

end Papers.arxiv_2303_13693
