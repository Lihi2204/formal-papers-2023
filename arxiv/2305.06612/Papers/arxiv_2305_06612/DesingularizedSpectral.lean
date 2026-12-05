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

public import Papers.arxiv_2305_06612.KappaZeroLimit
public import PaperLib.Analysis.SpecialFunctions.PlasmaDispersion

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Desingularized Smooth Spectral Factors via Parametric Laplace Integrals

This module defines the smooth parametric Laplace moments $M_n(t, w)$ for $\mathrm{Re}\,w > 0$,
proves their $C^\infty$ joint regularity in $(t, w)$ and integration-by-parts asymptotic remainder
identities, and constructs the $C^\infty$ desingularized spectral factors `smoothSigmaShearPos`,
`smoothSigmaShearNeg`, `smoothSigmaDiffAcPos`, `smoothSigmaDiffAcNeg`, and `smoothSlowDiffAcPos`
together with their $t = 0$ values and partial derivatives under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_06612.smoothLaplaceMoment`,
  `Papers.arxiv_2305_06612.contDiffOn_smoothLaplaceMoment`,
  `Papers.arxiv_2305_06612.smoothLaplaceMoment_zero_at_zero`:
  parametric Laplace moments, joint $C^\infty$ smoothness on $\mathrm{Re}\,w > 0$, and $t = 0$
  evaluation.
- `Papers.arxiv_2305_06612.smoothLaplaceRem4`,
  `Papers.arxiv_2305_06612.smoothLaplaceRem6`,
  `Papers.arxiv_2305_06612.smoothLaplaceMoment_zero_eq_asympPoly4_add`,
  `Papers.arxiv_2305_06612.smoothLaplaceMoment_zero_eq_asympPoly6_add`,
  `Papers.arxiv_2305_06612.plasmaDispersionPos_eq_mul_smoothLaplaceMoment`,
  `Papers.arxiv_2305_06612.plasmaDispersionNeg_eq_neg_mul_smoothLaplaceMoment`:
  exact finite-order remainder decompositions and identification with $Z_\pm(\mathrm{i}w/t)$ for
  $t > 0$.
- `Papers.arxiv_2305_06612.smoothSigmaShearPos`,
  `Papers.arxiv_2305_06612.smoothSigmaShearNeg`,
  `Papers.arxiv_2305_06612.smoothSigmaDiffAcPos`,
  `Papers.arxiv_2305_06612.smoothSigmaDiffAcNeg`,
  `Papers.arxiv_2305_06612.smoothSlowDiffAcPos`:
  $C^\infty$ desingularized spectral factors, their $t > 0$ coincidence with the analytic sheet
  factors, and their $t = 0$ partial derivatives.

## Source correspondence

Supports the small-wave-number hydrodynamic branch analysis in Subsections 4.4 and 4.5 of
Florian Kogelbauer and Ilya Karlin, *Spectral
Analysis and Hydrodynamic Manifolds for the Linearized Shakhov Model*, `arXiv:2305.06612v1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06612

open Complex Filter MeasureTheory Real Set
open scoped ContDiff Topology

/-! ### 1. Parametric Laplace Moments, IBP Recurrences, and Remainders -/

/-- Desingularized Laplace moment
$M_n(t, w) = \mathrm{i} \int_0^\infty u^n e^{-t^2 u^2 / 2 - w u}\,du$. -/
def smoothLaplaceMoment (n : ℕ) (t : ℝ) (w : ℂ) : ℂ :=
  Complex.I * ∫ u in Set.Ioi (0 : ℝ),
    (u : ℂ) ^ n * Complex.exp (-((t : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - w * (u : ℂ))

/-- Defining formula for `smoothLaplaceMoment`. -/
theorem smoothLaplaceMoment_def (n : ℕ) (t : ℝ) (w : ℂ) :
    smoothLaplaceMoment n t w =
      Complex.I * ∫ u in Set.Ioi (0 : ℝ),
        (u : ℂ) ^ n * Complex.exp (-((t : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - w * (u : ℂ)) := by
  unfold smoothLaplaceMoment; rfl

private lemma norm_exp_laplace (t : ℝ) (w : ℂ) {u : ℝ} (_hu : 0 ≤ u) :
    ‖Complex.exp (-((t : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - w * (u : ℂ))‖ ≤
      Real.exp (-(w.re * u)) := by
  rw [Complex.norm_exp]
  have hre : (-((t : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - w * (u : ℂ)).re =
      -(t ^ 2 * u ^ 2 / 2) - w.re * u := by
    simp [sq, Complex.mul_re]; ring
  rw [hre]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t * u)])

private lemma integrableOn_laplaceIntegrand (n : ℕ) (t : ℝ) {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun u : ℝ ↦
      (u : ℂ) ^ n * Complex.exp (-((t : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - w * (u : ℂ)))
      (Set.Ioi 0) := by
  refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hw).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.le]
  exact mul_le_mul_of_nonneg_left (norm_exp_laplace t w hu.le) (pow_nonneg hu.le n)

private lemma hasFDerivAt_powC {f : ℝ × ℂ → ℂ} {f' : (ℝ × ℂ) →L[ℝ] ℂ} {p : ℝ × ℂ}
    (hf : HasFDerivAt f f' p) (n : ℕ) :
    HasFDerivAt (fun q ↦ f q ^ n) (((n : ℂ) * f p ^ (n - 1)) • f') p := by
  refine (((hasDerivAt_pow n (f p)).hasFDerivAt.restrictScalars ℝ).comp p hf).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, smul_apply]
  exact mul_comm _ _

private lemma smoothLaplace_hasFDerivAt (n : ℕ) {p₀ : ℝ × ℂ} (hp₀ : 0 < p₀.2.re) :
    HasFDerivAt (fun p : ℝ × ℂ ↦ smoothLaplaceMoment n p.1 p.2)
      ((-(p₀.1 : ℂ) * smoothLaplaceMoment (n + 2) p₀.1 p₀.2) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) +
        (-smoothLaplaceMoment (n + 1) p₀.1 p₀.2) • (ContinuousLinearMap.snd ℝ ℝ ℂ))
      p₀ := by
  let proj₁ : (ℝ × ℂ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)
  let proj₂ : (ℝ × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℝ ℂ
  let fInt : (ℝ × ℂ) → ℝ → ℂ := fun p u ↦
    (u : ℂ) ^ n * Complex.exp (-((p.1 : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - p.2 * (u : ℂ))
  let fInt' : (ℝ × ℂ) → ℝ → (ℝ × ℂ) →L[ℝ] ℂ := fun p u ↦
    (-(p.1 : ℂ) * fInt (p.1, p.2) u * (u : ℂ) ^ 2) • proj₁ +
      (-(fInt (p.1, p.2) u * (u : ℂ))) • proj₂
  let δ : ℝ := p₀.2.re / 2
  have hδ : 0 < δ := half_pos hp₀
  let ε : ℝ := min δ 1
  have hε : 0 < ε := lt_min hδ zero_lt_one
  let M : ℝ := |p₀.1| + 1
  let bound : ℝ → ℝ := fun u ↦
    (M * ‖proj₁‖) * (u ^ (n + 2) * Real.exp (-(δ * u))) +
      ‖proj₂‖ * (u ^ (n + 1) * Real.exp (-(δ * u)))
  have hdiff_pt : ∀ u ∈ Set.Ioi (0 : ℝ), ∀ p ∈ Metric.ball p₀ ε,
      HasFDerivAt (fInt · u) (fInt' p u) p := fun u _ p _ ↦ by
    have h1 : HasFDerivAt (fun q : ℝ × ℂ ↦ -((q.1 : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - q.2 * (u : ℂ))
        ((-(p.1 : ℂ) * (u : ℂ) ^ 2) • proj₁ + (-(u : ℂ)) • proj₂) p := by
      have ha : HasFDerivAt (fun q : ℝ × ℂ ↦ (q.1 : ℂ)) proj₁ p := proj₁.hasFDerivAt
      have hb : HasFDerivAt (fun q : ℝ × ℂ ↦ q.2) proj₂ p := proj₂.hasFDerivAt
      have heq1 : (fun q : ℝ × ℂ ↦ -((q.1 : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - q.2 * (u : ℂ)) =
          fun q ↦ (-((q.1 : ℂ) ^ 2) * (u : ℂ) ^ 2) * (2⁻¹ : ℂ) - q.2 * (u : ℂ) := by
        ext q; ring
      have hsub :=
        (((hasFDerivAt_powC ha 2).fun_neg.mul_const ((u : ℂ) ^ 2)).mul_const
          (2⁻¹ : ℂ)).fun_sub (hb.mul_const (u : ℂ))
      rw [heq1]
      convert! hsub using 1
      apply ContinuousLinearMap.ext; rintro ⟨h1v, h2v⟩
      simp [proj₁, proj₂]
      ring
    dsimp only [fInt]
    convert! (h1.cexp.const_mul ((u : ℂ) ^ n)) using 1
    apply ContinuousLinearMap.ext; rintro ⟨h1v, h2v⟩
    dsimp only [fInt, fInt']
    simp [proj₁, proj₂]
    ring
  have h_bd : ∀ᵐ u ∂(volume.restrict (Set.Ioi 0)), ∀ p ∈ Metric.ball p₀ ε,
      ‖fInt' p u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) p hp
    have hnorm : ‖p - p₀‖ < ε := mem_ball_iff_norm.mp hp
    have hdist1 : |p.1 - p₀.1| < ε :=
      (le_max_left ‖p.1 - p₀.1‖ ‖p.2 - p₀.2‖).trans_lt (by simpa [Prod.norm_def] using hnorm)
    have hdist2 : ‖p.2 - p₀.2‖ < ε :=
      (le_max_right ‖p.1 - p₀.1‖ ‖p.2 - p₀.2‖).trans_lt (by simpa [Prod.norm_def] using hnorm)
    have hp1 : |p.1| ≤ M := by
      have := abs_sub_abs_le_abs_sub p.1 p₀.1
      have hε1 : ε ≤ 1 := min_le_right _ _
      linarith
    have hp2 : δ ≤ p.2.re := by
      have hre : |p.2.re - p₀.2.re| ≤ ‖p.2 - p₀.2‖ := Complex.abs_re_le_norm (p.2 - p₀.2)
      have hεδ : ε ≤ δ := min_le_left _ _
      dsimp only [δ, ε] at hεδ ⊢
      linarith [abs_le.mp (hre.trans (hdist2.le.trans hεδ))]
    have hexp_le : ‖Complex.exp (-((p.1 : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - p.2 * (u : ℂ))‖ ≤
        Real.exp (-(δ * u)) :=
      (norm_exp_laplace p.1 p.2 hu.le).trans (Real.exp_le_exp.mpr (by nlinarith))
    have hf_le : ‖fInt (p.1, p.2) u‖ ≤ u ^ n * Real.exp (-(δ * u)) := by
      dsimp only [fInt]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu.le]
      exact mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hu.le n)
    have hnorm1 : ‖(-(p.1 : ℂ) * fInt (p.1, p.2) u * (u : ℂ) ^ 2) • proj₁‖ ≤
        (M * ‖proj₁‖) * (u ^ (n + 2) * Real.exp (-(δ * u))) := by
      rw [norm_smul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hu.le]
      calc |p.1| * ‖fInt (p.1, p.2) u‖ * u ^ 2 * ‖proj₁‖
          ≤ M * (u ^ n * Real.exp (-(δ * u))) * u ^ 2 * ‖proj₁‖ := by gcongr
        _ = (M * ‖proj₁‖) * (u ^ (n + 2) * Real.exp (-(δ * u))) := by rw [pow_add]; ring
    have hnorm2 : ‖(-(fInt (p.1, p.2) u * (u : ℂ))) • proj₂‖ ≤
        ‖proj₂‖ * (u ^ (n + 1) * Real.exp (-(δ * u))) := by
      rw [norm_smul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le]
      calc ‖fInt (p.1, p.2) u‖ * u * ‖proj₂‖
          ≤ (u ^ n * Real.exp (-(δ * u))) * u * ‖proj₂‖ := by gcongr
        _ = ‖proj₂‖ * (u ^ (n + 1) * Real.exp (-(δ * u))) := by rw [pow_succ]; ring
    exact (norm_add_le _ _).trans (add_le_add hnorm1 hnorm2)
  have hbound_int : IntegrableOn bound (Set.Ioi 0) := by
    have hb : bound = fun u : ℝ ↦
        (M * ‖proj₁‖) * (u ^ (n + 2) * Real.exp (-(δ * u))) +
          ‖proj₂‖ * (u ^ (n + 1) * Real.exp (-(δ * u))) := rfl
    rw [hb]
    exact ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n + 2) hδ).const_mul _).add
      ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n + 1) hδ).const_mul _)
  have hF_meas : ∀ᶠ p in 𝓝 p₀, AEStronglyMeasurable (fInt p) (volume.restrict (Set.Ioi 0)) :=
    Filter.Eventually.of_forall fun p ↦ (by fun_prop : Continuous (fInt p)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (fInt' p₀) (volume.restrict (Set.Ioi 0)) :=
    (by dsimp only [fInt', fInt]; fun_prop : Continuous (fInt' p₀)).aestronglyMeasurable
  have hfderiv := _root_.hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds p₀ hε)
    hF_meas (integrableOn_laplaceIntegrand n p₀.1 hp₀) hF'_meas h_bd hbound_int
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu p hp ↦ hdiff_pt u hu p hp)
  have hI_int : ∫ u in Set.Ioi (0 : ℝ), fInt' p₀ u =
      (-(p₀.1 : ℂ) * ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (n + 2) *
          Complex.exp (-((p₀.1 : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - p₀.2 * (u : ℂ))) • proj₁ +
      (-∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (n + 1) *
          Complex.exp (-((p₀.1 : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - p₀.2 * (u : ℂ))) • proj₂ := by
    have hf1 : (fun u : ℝ ↦ (-(p₀.1 : ℂ) * fInt (p₀.1, p₀.2) u * (u : ℂ) ^ 2) • proj₁) =
        fun u : ℝ ↦ (-(p₀.1 : ℂ) * ((u : ℂ) ^ (n + 2) *
          Complex.exp (-((p₀.1 : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - p₀.2 * (u : ℂ)))) • proj₁ := by
      funext u; congr 1; dsimp only [fInt]; rw [pow_add]; ring
    have hf2 : (fun u : ℝ ↦ (-(fInt (p₀.1, p₀.2) u * (u : ℂ))) • proj₂) =
        fun u : ℝ ↦ (-((u : ℂ) ^ (n + 1) *
          Complex.exp (-((p₀.1 : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - p₀.2 * (u : ℂ)))) • proj₂ := by
      funext u; congr 1; dsimp only [fInt]; rw [pow_succ]; ring
    have h1 : IntegrableOn
        (fun u : ℝ ↦ (-(p₀.1 : ℂ) * fInt (p₀.1, p₀.2) u * (u : ℂ) ^ 2) • proj₁) (Set.Ioi 0) := by
      rw [hf1]
      exact ((integrableOn_laplaceIntegrand (n + 2) p₀.1 hp₀).const_mul _).smul_const proj₁
    have h2 : IntegrableOn
        (fun u : ℝ ↦ (-(fInt (p₀.1, p₀.2) u * (u : ℂ))) • proj₂) (Set.Ioi 0) := by
      rw [hf2]
      exact (integrableOn_laplaceIntegrand (n + 1) p₀.1 hp₀).neg.smul_const proj₂
    change ∫ u in Set.Ioi (0 : ℝ),
        ((-(p₀.1 : ℂ) * fInt (p₀.1, p₀.2) u * (u : ℂ) ^ 2) • proj₁ +
          (-(fInt (p₀.1, p₀.2) u * (u : ℂ))) • proj₂) = _
    rw [integral_add h1 h2, hf1, hf2, integral_smul_const, integral_smul_const,
      integral_const_mul, integral_neg]
  rw [hI_int] at hfderiv
  convert! hfderiv.const_mul Complex.I using 1
  apply ContinuousLinearMap.ext; rintro ⟨h1v, h2v⟩
  simp [smoothLaplaceMoment_def, proj₁, proj₂]
  ring

private lemma isOpen_re_pos : IsOpen {p : ℝ × ℂ | 0 < p.2.re} :=
  isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)

private lemma contDiffOn_nat_smoothLaplaceMoment (k : ℕ) :
    ∀ n : ℕ, ContDiffOn ℝ k (fun p : ℝ × ℂ ↦ smoothLaplaceMoment n p.1 p.2)
      {p : ℝ × ℂ | 0 < p.2.re} := by
  induction k with
  | zero =>
    intro n
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun p hp ↦ (smoothLaplace_hasFDerivAt n hp).continuousAt.continuousWithinAt
  | succ k ih =>
    intro n
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_re_pos]
    refine ⟨fun p hp ↦ (smoothLaplace_hasFDerivAt n hp).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    let proj₁ : (ℝ × ℂ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)
    let proj₂ : (ℝ × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℝ ℂ
    have hfderiv_eq : ∀ p ∈ {p : ℝ × ℂ | 0 < p.2.re},
        fderiv ℝ (fun q : ℝ × ℂ ↦ smoothLaplaceMoment n q.1 q.2) p =
          (-(p.1 : ℂ) * smoothLaplaceMoment (n + 2) p.1 p.2) • proj₁ +
            (-smoothLaplaceMoment (n + 1) p.1 p.2) • proj₂ :=
      fun p hp ↦ (smoothLaplace_hasFDerivAt n hp).fderiv
    refine ContDiffOn.congr ?_ hfderiv_eq
    have hp1 : ContDiffOn ℝ k (fun p : ℝ × ℂ ↦ -(p.1 : ℂ)) {p : ℝ × ℂ | 0 < p.2.re} :=
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)).contDiff.neg).contDiffOn
    exact ((hp1.mul (ih (n + 2))).smul contDiffOn_const).add
      (((ih (n + 1)).neg).smul contDiffOn_const)

/-- For every $n \in \mathbb{N}$, `smoothLaplaceMoment n` is $C^\infty$ on
$\{(t, w) \in \mathbb{R} \times \mathbb{C} \mid 0 < \mathrm{Re}\,w\}$. -/
theorem contDiffOn_smoothLaplaceMoment (n : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ smoothLaplaceMoment n p.1 p.2) {p : ℝ × ℂ | 0 < p.2.re} :=
  contDiffOn_infty.mpr fun k ↦ contDiffOn_nat_smoothLaplaceMoment k n

private lemma tendsto_pow_mul_exp_laplace_atTop (n : ℕ) (t : ℝ) {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun u : ℝ ↦ (u : ℂ) ^ (n + 1) *
        Complex.exp (-((t : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - w * (u : ℂ))) atTop (𝓝 0) := by
  have ht0 : Tendsto (fun u : ℝ ↦
      (w.re * u) ^ (n + 1) * Real.exp (-(w.re * u)) / w.re ^ (n + 1)) atTop (𝓝 0) := by
    have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (n + 1)).comp
      (tendsto_id.const_mul_atTop hw)
    simpa only [Function.comp_def, id_eq, zero_div] using hcomp.div_const (w.re ^ (n + 1))
  refine squeeze_zero_norm' ?_ ht0
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hu]
  refine (mul_le_mul_of_nonneg_left (norm_exp_laplace t w hu) (pow_nonneg hu (n + 1))).trans_eq ?_
  rw [mul_pow]; field_simp [hw.ne']

private lemma hasDerivAt_ofReal_pow (n : ℕ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ n) ((n : ℂ) * (u : ℂ) ^ (n - 1)) u := by
  simpa using ((hasDerivAt_id' u).ofReal_comp).fun_pow n

private lemma hasDerivAt_laplaceExp (t : ℝ) (w : ℂ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (-((t : ℂ) ^ 2) * (x : ℂ) ^ 2 / 2 - w * (x : ℂ)))
      ((-((t : ℂ) ^ 2) * (u : ℂ) - w) *
        Complex.exp (-((t : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - w * (u : ℂ))) u := by
  have ha : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2) (2 * (u : ℂ)) u := by
    simpa using hasDerivAt_ofReal_pow 2 u
  have hb : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 u := (hasDerivAt_id' u).ofReal_comp
  have hlin : HasDerivAt (fun x : ℝ ↦ -((t : ℂ) ^ 2) * (x : ℂ) ^ 2 / 2 - w * (x : ℂ))
      (-((t : ℂ) ^ 2) * (u : ℂ) - w) u := by
    have heq : (fun x : ℝ ↦ -((t : ℂ) ^ 2) * (x : ℂ) ^ 2 / 2 - w * (x : ℂ)) =
        fun (x : ℝ) ↦ (-((t : ℂ) ^ 2) * (x : ℂ) ^ 2) * (2⁻¹ : ℂ) - w * (x : ℂ) := by
      ext x; ring
    rw [heq]
    convert ((ha.const_mul (-((t : ℂ) ^ 2))).mul_const (2⁻¹ : ℂ)).fun_sub (hb.const_mul w)
      using 1
    ring
  exact hlin.cexp.congr_deriv (by ring)

/-- Base integration-by-parts recurrence: $w M_0(t, w) + t^2 M_1(t, w) = \mathrm{i}$. -/
theorem smoothLaplaceMoment_ibp_zero (t : ℝ) {w : ℂ} (hw : 0 < w.re) :
    w * smoothLaplaceMoment 0 t w + (t : ℂ) ^ 2 * smoothLaplaceMoment 1 t w = Complex.I := by
  let F : ℝ → ℂ := fun u ↦ Complex.exp (-((t : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - w * (u : ℂ))
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (-w * F u - (t : ℂ) ^ 2 * ((u : ℂ) * F u)) u := fun u _ ↦
    (hasDerivAt_laplaceExp t w u).congr_deriv (by dsimp only [F]; ring)
  have h0 : IntegrableOn (fun u : ℝ ↦ -w * F u) (Set.Ioi 0) :=
    ((integrableOn_laplaceIntegrand 0 t hw).congr_fun
      (fun u _ ↦ by dsimp only [F]; simp) measurableSet_Ioi).const_mul (-w)
  have h1 : IntegrableOn (fun u : ℝ ↦ (t : ℂ) ^ 2 * ((u : ℂ) * F u)) (Set.Ioi 0) :=
    ((integrableOn_laplaceIntegrand 1 t hw).congr_fun
      (fun u _ ↦ by dsimp only [F]; ring) measurableSet_Ioi).const_mul ((t : ℂ) ^ 2)
  have htop : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hw) tendsto_id))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact (norm_exp_laplace t w hu).trans_eq (by simp [neg_mul])
  have hibp := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (h0.sub h1) htop
  rw [integral_sub h0 h1, integral_const_mul, integral_const_mul] at hibp
  have hF0 : F 0 = 1 := by dsimp only [F]; simp
  rw [hF0, zero_sub] at hibp
  have hM0 : smoothLaplaceMoment 0 t w = Complex.I * ∫ u in Set.Ioi (0 : ℝ), F u := by
    rw [smoothLaplaceMoment_def]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp only [F]; simp
  have hM1 : smoothLaplaceMoment 1 t w =
      Complex.I * ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) * F u := by
    rw [smoothLaplaceMoment_def]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp only [F]; simp
  rw [hM0, hM1]
  linear_combination (-Complex.I) * hibp

/-- Inductive integration-by-parts recurrence:
$-(n + 1) M_n(t, w) + w M_{n+1}(t, w) + t^2 M_{n+2}(t, w) = 0$. -/
theorem smoothLaplaceMoment_ibp_succ (n : ℕ) (t : ℝ) {w : ℂ} (hw : 0 < w.re) :
    -((n + 1 : ℕ) : ℂ) * smoothLaplaceMoment n t w + w * smoothLaplaceMoment (n + 1) t w +
      (t : ℂ) ^ 2 * smoothLaplaceMoment (n + 2) t w = 0 := by
  let E : ℝ → ℂ := fun u ↦ Complex.exp (-((t : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - w * (u : ℂ))
  let F : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (n + 1) * E u
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F
      (((n + 1 : ℕ) : ℂ) * ((u : ℂ) ^ n * E u) - w * ((u : ℂ) ^ (n + 1) * E u) -
        (t : ℂ) ^ 2 * ((u : ℂ) ^ (n + 2) * E u)) u := fun u _ ↦ by
    have hp := hasDerivAt_ofReal_pow (n + 1) u
    simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one] at hp
    refine (hp.fun_mul (hasDerivAt_laplaceExp t w u)).congr_deriv ?_
    dsimp only [E]
    rw [show (u : ℂ) ^ (n + 2) = (u : ℂ) ^ (n + 1) * (u : ℂ) by rw [pow_succ]]
    push_cast; ring
  have h0 : IntegrableOn (fun u : ℝ ↦ ((n + 1 : ℕ) : ℂ) * ((u : ℂ) ^ n * E u)) (Set.Ioi 0) :=
    (integrableOn_laplaceIntegrand n t hw).const_mul _
  have h1 : IntegrableOn (fun u : ℝ ↦ w * ((u : ℂ) ^ (n + 1) * E u)) (Set.Ioi 0) :=
    (integrableOn_laplaceIntegrand (n + 1) t hw).const_mul w
  have h2 : IntegrableOn (fun u : ℝ ↦ (t : ℂ) ^ 2 * ((u : ℂ) ^ (n + 2) * E u)) (Set.Ioi 0) :=
    (integrableOn_laplaceIntegrand (n + 2) t hw).const_mul ((t : ℂ) ^ 2)
  have hibp := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv ((h0.sub h1).sub h2)
    (tendsto_pow_mul_exp_laplace_atTop n t hw)
  have hint_sub : ∫ u in Set.Ioi (0 : ℝ), (((n + 1 : ℕ) : ℂ) * ((u : ℂ) ^ n * E u) -
      w * ((u : ℂ) ^ (n + 1) * E u) - (t : ℂ) ^ 2 * ((u : ℂ) ^ (n + 2) * E u)) =
      (∫ u in Set.Ioi (0 : ℝ), ((n + 1 : ℕ) : ℂ) * ((u : ℂ) ^ n * E u)) -
      (∫ u in Set.Ioi (0 : ℝ), w * ((u : ℂ) ^ (n + 1) * E u)) -
      (∫ u in Set.Ioi (0 : ℝ), (t : ℂ) ^ 2 * ((u : ℂ) ^ (n + 2) * E u)) := by
    have h01 : IntegrableOn
        (fun u : ℝ ↦ ((n + 1 : ℕ) : ℂ) * ((u : ℂ) ^ n * E u) - w * ((u : ℂ) ^ (n + 1) * E u))
        (Set.Ioi 0) := h0.sub h1
    have hsub1 := MeasureTheory.integral_sub h0 h1
    have hsub2 := MeasureTheory.integral_sub h01 h2
    exact hsub2.trans (by rw [hsub1])
  rw [hint_sub, integral_const_mul, integral_const_mul, integral_const_mul] at hibp
  have hF0 : F 0 = 0 := by dsimp only [F]; simp
  rw [hF0, sub_zero] at hibp
  simp only [smoothLaplaceMoment_def]
  change -((n + 1 : ℕ) : ℂ) * (Complex.I * ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ n * E u) +
      w * (Complex.I * ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (n + 1) * E u) +
      (t : ℂ) ^ 2 * (Complex.I * ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (n + 2) * E u) = 0
  linear_combination (-Complex.I) * hibp

/-- Exact $t = 0$ evaluation of `smoothLaplaceMoment n 0 w` for `0 < w.re`:
$\mathrm{i}\,n!/w^{n+1}$. -/
theorem smoothLaplaceMoment_zero_at_zero {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    smoothLaplaceMoment n 0 w = Complex.I * (n.factorial : ℂ) / w ^ (n + 1) := by
  have hw0 : w ≠ 0 := fun h ↦ hw.ne' (by simp [h])
  induction n with
  | zero =>
    have hibp := smoothLaplaceMoment_ibp_zero 0 hw
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, add_zero] at hibp
    calc smoothLaplaceMoment 0 0 w
        = (w * smoothLaplaceMoment 0 0 w) / w := by field_simp [hw0]
      _ = Complex.I * ((0 : ℕ).factorial : ℂ) / w ^ (0 + 1) := by rw [hibp]; simp
  | succ n ih =>
    have hibp := smoothLaplaceMoment_ibp_succ n 0 hw
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, add_zero] at hibp
    have hmul : w * smoothLaplaceMoment (n + 1) 0 w =
        ((n + 1 : ℕ) : ℂ) * smoothLaplaceMoment n 0 w := by
      linear_combination hibp
    calc smoothLaplaceMoment (n + 1) 0 w
        = (w * smoothLaplaceMoment (n + 1) 0 w) / w := by field_simp [hw0]
      _ = (((n + 1 : ℕ) : ℂ) * (Complex.I * (n.factorial : ℂ) / w ^ (n + 1))) / w := by
        rw [hmul, ih]
      _ = Complex.I * ((n + 1).factorial : ℂ) / w ^ (n + 2) := by
        rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hw0]; ring

/-- Four-step IBP remainder $R_4(t, w)$ satisfying
$M_0(t, w) = \hat{P}_4(t, w) + t^8 R_4(t, w)$. -/
def smoothLaplaceRem4 (t : ℝ) (w : ℂ) : ℂ :=
  15 * smoothLaplaceMoment 1 t w / w ^ 7 + 15 * smoothLaplaceMoment 2 t w / w ^ 6 +
    6 * smoothLaplaceMoment 3 t w / w ^ 5 + smoothLaplaceMoment 4 t w / w ^ 4

/-- Defining formula for `smoothLaplaceRem4`. -/
theorem smoothLaplaceRem4_def (t : ℝ) (w : ℂ) :
    smoothLaplaceRem4 t w =
      15 * smoothLaplaceMoment 1 t w / w ^ 7 + 15 * smoothLaplaceMoment 2 t w / w ^ 6 +
        6 * smoothLaplaceMoment 3 t w / w ^ 5 + smoothLaplaceMoment 4 t w / w ^ 4 := by
  unfold smoothLaplaceRem4; rfl

/-- Six-step IBP remainder $R_6(t, w)$ satisfying
$M_0(t, w) = \hat{P}_6(t, w) + t^{12} R_6(t, w)$. -/
def smoothLaplaceRem6 (t : ℝ) (w : ℂ) : ℂ :=
  945 * smoothLaplaceMoment 1 t w / w ^ 11 + 945 * smoothLaplaceMoment 2 t w / w ^ 10 +
    420 * smoothLaplaceMoment 3 t w / w ^ 9 + 105 * smoothLaplaceMoment 4 t w / w ^ 8 +
    15 * smoothLaplaceMoment 5 t w / w ^ 7 + smoothLaplaceMoment 6 t w / w ^ 6

/-- Defining formula for `smoothLaplaceRem6`. -/
theorem smoothLaplaceRem6_def (t : ℝ) (w : ℂ) :
    smoothLaplaceRem6 t w =
      945 * smoothLaplaceMoment 1 t w / w ^ 11 + 945 * smoothLaplaceMoment 2 t w / w ^ 10 +
        420 * smoothLaplaceMoment 3 t w / w ^ 9 + 105 * smoothLaplaceMoment 4 t w / w ^ 8 +
        15 * smoothLaplaceMoment 5 t w / w ^ 7 + smoothLaplaceMoment 6 t w / w ^ 6 := by
  unfold smoothLaplaceRem6; rfl

private lemma ne_zero_of_re_pos {p : ℝ × ℂ} (hp : 0 < p.2.re) : p.2 ≠ 0 :=
  fun h ↦ hp.ne' (by simp [h])

/-- `smoothLaplaceRem4` is $C^\infty$ on $\{(t, w) \mid 0 < \mathrm{Re}\,w\}$. -/
theorem contDiffOn_smoothLaplaceRem4 :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ smoothLaplaceRem4 p.1 p.2) {p : ℝ × ℂ | 0 < p.2.re} := by
  have h1 := contDiffOn_smoothLaplaceMoment 1
  have h2 := contDiffOn_smoothLaplaceMoment 2
  have h3 := contDiffOn_smoothLaplaceMoment 3
  have h4 := contDiffOn_smoothLaplaceMoment 4
  simp only [smoothLaplaceRem4_def, div_eq_mul_inv]
  fun_prop (disch := intro p hp; simp [ne_zero_of_re_pos hp])

/-- `smoothLaplaceRem6` is $C^\infty$ on $\{(t, w) \mid 0 < \mathrm{Re}\,w\}$. -/
theorem contDiffOn_smoothLaplaceRem6 :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ smoothLaplaceRem6 p.1 p.2) {p : ℝ × ℂ | 0 < p.2.re} := by
  have h1 := contDiffOn_smoothLaplaceMoment 1
  have h2 := contDiffOn_smoothLaplaceMoment 2
  have h3 := contDiffOn_smoothLaplaceMoment 3
  have h4 := contDiffOn_smoothLaplaceMoment 4
  have h5 := contDiffOn_smoothLaplaceMoment 5
  have h6 := contDiffOn_smoothLaplaceMoment 6
  simp only [smoothLaplaceRem6_def, div_eq_mul_inv]
  fun_prop (disch := intro p hp; simp [ne_zero_of_re_pos hp])

/-- Exact 4-step remainder decomposition $M_0(t, w) = \hat{P}_4(t, w) + t^8 R_4(t, w)$. -/
theorem smoothLaplaceMoment_zero_eq_asympPoly4_add (t : ℝ) {w : ℂ} (hw : 0 < w.re) :
    smoothLaplaceMoment 0 t w = asympPoly4 t w + (t : ℂ) ^ 8 * smoothLaplaceRem4 t w := by
  have hw0 : w ≠ 0 := fun h ↦ hw.ne' (by simp [h])
  have e0 := smoothLaplaceMoment_ibp_zero t hw
  have e1 := smoothLaplaceMoment_ibp_succ 0 t hw
  have e2 := smoothLaplaceMoment_ibp_succ 1 t hw
  have e3 := smoothLaplaceMoment_ibp_succ 2 t hw
  norm_num at e1 e2 e3
  rw [asympPoly4_def, asympPoly4Real_def, smoothLaplaceRem4_def]
  have hdiff : w ^ 7 * (smoothLaplaceMoment 0 t w - (Complex.I * (1 / w - (t : ℂ) ^ 2 / w ^ 3 +
      3 * (t : ℂ) ^ 4 / w ^ 5 - 15 * (t : ℂ) ^ 6 / w ^ 7) + (t : ℂ) ^ 8 *
        (15 * smoothLaplaceMoment 1 t w / w ^ 7 + 15 * smoothLaplaceMoment 2 t w / w ^ 6 +
          6 * smoothLaplaceMoment 3 t w / w ^ 5 + smoothLaplaceMoment 4 t w / w ^ 4))) = 0 := by
    field_simp [hw0]
    linear_combination (-15 * (t : ℂ) ^ 6 + 3 * (t : ℂ) ^ 4 * w ^ 2 -
        (t : ℂ) ^ 2 * w ^ 4 + w ^ 6) * e0 +
      (-15 * (t : ℂ) ^ 6 * w + 3 * (t : ℂ) ^ 4 * w ^ 3 - (t : ℂ) ^ 2 * w ^ 5) * e1 +
      (-6 * (t : ℂ) ^ 6 * w ^ 2 + (t : ℂ) ^ 4 * w ^ 4) * e2 +
      (-(t : ℂ) ^ 6 * w ^ 3) * e3
  exact eq_of_sub_eq_zero ((mul_eq_zero.mp hdiff).resolve_left (pow_ne_zero 7 hw0))

/-- Exact 6-step remainder decomposition $M_0(t, w) = \hat{P}_6(t, w) + t^{12} R_6(t, w)$. -/
theorem smoothLaplaceMoment_zero_eq_asympPoly6_add (t : ℝ) {w : ℂ} (hw : 0 < w.re) :
    smoothLaplaceMoment 0 t w = asympPoly6 t w + (t : ℂ) ^ 12 * smoothLaplaceRem6 t w := by
  have hw0 : w ≠ 0 := fun h ↦ hw.ne' (by simp [h])
  have e0 := smoothLaplaceMoment_ibp_zero t hw
  have e1 := smoothLaplaceMoment_ibp_succ 0 t hw
  have e2 := smoothLaplaceMoment_ibp_succ 1 t hw
  have e3 := smoothLaplaceMoment_ibp_succ 2 t hw
  have e4 := smoothLaplaceMoment_ibp_succ 3 t hw
  have e5 := smoothLaplaceMoment_ibp_succ 4 t hw
  norm_num at e1 e2 e3 e4 e5
  rw [asympPoly6_def, asympPoly6Real_def, asympPoly4Real_def, smoothLaplaceRem6_def]
  have hdiff : w ^ 11 * (smoothLaplaceMoment 0 t w - (Complex.I * (1 / w - (t : ℂ) ^ 2 / w ^ 3 +
      3 * (t : ℂ) ^ 4 / w ^ 5 - 15 * (t : ℂ) ^ 6 / w ^ 7 +
      105 * (t : ℂ) ^ 8 / w ^ 9 - 945 * (t : ℂ) ^ 10 / w ^ 11) + (t : ℂ) ^ 12 *
        (945 * smoothLaplaceMoment 1 t w / w ^ 11 + 945 * smoothLaplaceMoment 2 t w / w ^ 10 +
          420 * smoothLaplaceMoment 3 t w / w ^ 9 + 105 * smoothLaplaceMoment 4 t w / w ^ 8 +
          15 * smoothLaplaceMoment 5 t w / w ^ 7 + smoothLaplaceMoment 6 t w / w ^ 6))) = 0 := by
    field_simp [hw0]
    linear_combination (-945 * (t : ℂ) ^ 10 + 105 * (t : ℂ) ^ 8 * w ^ 2 -
        15 * (t : ℂ) ^ 6 * w ^ 4 + 3 * (t : ℂ) ^ 4 * w ^ 6 - (t : ℂ) ^ 2 * w ^ 8 + w ^ 10) * e0 +
      (-945 * (t : ℂ) ^ 10 * w + 105 * (t : ℂ) ^ 8 * w ^ 3 - 15 * (t : ℂ) ^ 6 * w ^ 5 +
        3 * (t : ℂ) ^ 4 * w ^ 7 - (t : ℂ) ^ 2 * w ^ 9) * e1 +
      (-420 * (t : ℂ) ^ 10 * w ^ 2 + 45 * (t : ℂ) ^ 8 * w ^ 4 - 6 * (t : ℂ) ^ 6 * w ^ 6 +
        (t : ℂ) ^ 4 * w ^ 8) * e2 +
      (-105 * (t : ℂ) ^ 10 * w ^ 3 + 10 * (t : ℂ) ^ 8 * w ^ 5 - (t : ℂ) ^ 6 * w ^ 7) * e3 +
      (-15 * (t : ℂ) ^ 10 * w ^ 4 + (t : ℂ) ^ 8 * w ^ 6) * e4 +
      (-(t : ℂ) ^ 10 * w ^ 5) * e5
  exact eq_of_sub_eq_zero ((mul_eq_zero.mp hdiff).resolve_left (pow_ne_zero 11 hw0))

/-- For $t > 0$ and all $w \in \mathbb{C}$, $Z_+(\mathrm{i}w/t) = t M_0(t, w)$. -/
theorem plasmaDispersionPos_eq_mul_smoothLaplaceMoment {t : ℝ} (ht : 0 < t) (w : ℂ) :
    Complex.plasmaDispersionPos (Complex.I * w / (t : ℂ)) =
      (t : ℂ) * smoothLaplaceMoment 0 t w := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.plasmaDispersionPos_eq_integral_Ioi, smoothLaplaceMoment_def]
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun s : ℝ ↦
      Complex.exp (-(s : ℂ) ^ 2 / 2 + Complex.I * (Complex.I * w / (t : ℂ)) * (s : ℂ)))
    0 ht
  rw [mul_zero] at hcomp
  have heq : (fun u : ℝ ↦ Complex.exp (-((t * u : ℝ) : ℂ) ^ 2 / 2 +
        Complex.I * (Complex.I * w / (t : ℂ)) * ((t * u : ℝ) : ℂ))) =
      fun u : ℝ ↦ (u : ℂ) ^ 0 *
        Complex.exp (-((t : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - w * (u : ℂ)) := by
    ext u
    rw [pow_zero, one_mul]
    congr 1
    push_cast
    field_simp [htC]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [heq] at hcomp
  have hsmul : ∫ s in Set.Ioi (0 : ℝ),
      Complex.exp (-(s : ℂ) ^ 2 / 2 + Complex.I * (Complex.I * w / (t : ℂ)) * (s : ℂ)) =
      (t : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
        (u : ℂ) ^ 0 * Complex.exp (-((t : ℂ) ^ 2) * (u : ℂ) ^ 2 / 2 - w * (u : ℂ)) := by
    have := congrArg (t • ·) hcomp
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at this
    rw [← this]
    exact (Complex.coe_smul _ _).symm
  rw [hsmul]; ring

/-- For $t > 0$ and all $w \in \mathbb{C}$, $Z_-(\mathrm{i}w/t) = -t M_0(t, -w)$. -/
theorem plasmaDispersionNeg_eq_neg_mul_smoothLaplaceMoment {t : ℝ} (ht : 0 < t) (w : ℂ) :
    Complex.plasmaDispersionNeg (Complex.I * w / (t : ℂ)) =
      -((t : ℂ) * smoothLaplaceMoment 0 t (-w)) := by
  rw [Complex.plasmaDispersionNeg_eq_neg_pos_neg,
    show -(Complex.I * w / (t : ℂ)) = Complex.I * (-w) / (t : ℂ) by ring,
    plasmaDispersionPos_eq_mul_smoothLaplaceMoment ht]

/-! ### 2. Desingularized Smooth Spectral Factors on Both Sheets -/

/-- Desingularized shear spectral factor evaluated against a smooth remainder $R_4$. -/
def smoothSigmaShearWithRem (r t : ℝ) (w R4 : ℂ) : ℂ :=
  shearAsympPoly r t w + (t : ℂ) ^ 4 * R4 *
    (scaledSigmaPoly1 r t w + (-8 * (r : ℂ)) *
      (2 * asympPoly4 t w * (t : ℂ) ^ 4 + (t : ℂ) ^ 12 * R4)) / 10

/-- Defining formula for `smoothSigmaShearWithRem`. -/
theorem smoothSigmaShearWithRem_def (r t : ℝ) (w R4 : ℂ) :
    smoothSigmaShearWithRem r t w R4 =
      shearAsympPoly r t w + (t : ℂ) ^ 4 * R4 *
        (scaledSigmaPoly1 r t w + (-8 * (r : ℂ)) *
          (2 * asympPoly4 t w * (t : ℂ) ^ 4 + (t : ℂ) ^ 12 * R4)) / 10 := by
  unfold smoothSigmaShearWithRem; rfl

/-- Desingularized upper-sheet shear spectral factor on $\mathrm{Re}\,w > 0$. -/
def smoothSigmaShearPos (r t : ℝ) (w : ℂ) : ℂ :=
  smoothSigmaShearWithRem r t w (smoothLaplaceRem4 t w)

/-- Defining formula for `smoothSigmaShearPos`. -/
theorem smoothSigmaShearPos_def (r t : ℝ) (w : ℂ) :
    smoothSigmaShearPos r t w = smoothSigmaShearWithRem r t w (smoothLaplaceRem4 t w) := by
  unfold smoothSigmaShearPos; rfl

/-- Desingularized lower-sheet (ghost) shear spectral factor on $\mathrm{Re}\,w < 0$. -/
def smoothSigmaShearNeg (r t : ℝ) (w : ℂ) : ℂ :=
  smoothSigmaShearWithRem r t w (-smoothLaplaceRem4 t (-w))

/-- Defining formula for `smoothSigmaShearNeg`. -/
theorem smoothSigmaShearNeg_def (r t : ℝ) (w : ℂ) :
    smoothSigmaShearNeg r t w =
      smoothSigmaShearWithRem r t w (-smoothLaplaceRem4 t (-w)) := by
  unfold smoothSigmaShearNeg; rfl

/-- Desingularized diffusive-acoustic spectral factor evaluated against a smooth remainder $R_6$. -/
def smoothSigmaDiffAcWithRem (r t : ℝ) (w R6 : ℂ) : ℂ :=
  diffAcAsympPoly r t w + (t : ℂ) ^ 6 * R6 *
    (scaledSigmaPoly4 r t w + scaledSigmaPoly5 r t w *
      (2 * asympPoly6 t w * (t : ℂ) ^ 2 + (t : ℂ) ^ 14 * R6)) / 30

/-- Defining formula for `smoothSigmaDiffAcWithRem`. -/
theorem smoothSigmaDiffAcWithRem_def (r t : ℝ) (w R6 : ℂ) :
    smoothSigmaDiffAcWithRem r t w R6 =
      diffAcAsympPoly r t w + (t : ℂ) ^ 6 * R6 *
        (scaledSigmaPoly4 r t w + scaledSigmaPoly5 r t w *
          (2 * asympPoly6 t w * (t : ℂ) ^ 2 + (t : ℂ) ^ 14 * R6)) / 30 := by
  unfold smoothSigmaDiffAcWithRem; rfl

/-- Desingularized upper-sheet diffusive-acoustic spectral factor on $\mathrm{Re}\,w > 0$. -/
def smoothSigmaDiffAcPos (r t : ℝ) (w : ℂ) : ℂ :=
  smoothSigmaDiffAcWithRem r t w (smoothLaplaceRem6 t w)

/-- Defining formula for `smoothSigmaDiffAcPos`. -/
theorem smoothSigmaDiffAcPos_def (r t : ℝ) (w : ℂ) :
    smoothSigmaDiffAcPos r t w = smoothSigmaDiffAcWithRem r t w (smoothLaplaceRem6 t w) := by
  unfold smoothSigmaDiffAcPos; rfl

/-- Desingularized lower-sheet (ghost) diffusive-acoustic factor on $\mathrm{Re}\,w < 0$. -/
def smoothSigmaDiffAcNeg (r t : ℝ) (w : ℂ) : ℂ :=
  smoothSigmaDiffAcWithRem r t w (-smoothLaplaceRem6 t (-w))

/-- Defining formula for `smoothSigmaDiffAcNeg`. -/
theorem smoothSigmaDiffAcNeg_def (r t : ℝ) (w : ℂ) :
    smoothSigmaDiffAcNeg r t w =
      smoothSigmaDiffAcWithRem r t w (-smoothLaplaceRem6 t (-w)) := by
  unfold smoothSigmaDiffAcNeg; rfl

private lemma asympPoly4_neg_w (t : ℝ) (w : ℂ) : asympPoly4 t (-w) = -asympPoly4 t w := by
  simp only [asympPoly4_def, asympPoly4Real_def]; ring

private lemma asympPoly6_neg_w (t : ℝ) (w : ℂ) : asympPoly6 t (-w) = -asympPoly6 t w := by
  simp only [asympPoly6_def, asympPoly6Real_def, asympPoly4Real_def]; ring

/-- For $t > 0$ and $\mathrm{Re}\,w > 0$, `smoothSigmaShearPos` equals `sigmaShearPos`. -/
theorem smoothSigmaShearPos_eq_sigmaShearPos (r : ℝ) {t : ℝ} (ht : 0 < t) {w : ℂ}
    (hw : 0 < w.re) :
    smoothSigmaShearPos r t w = sigmaShearPos (t : ℂ) (r : ℂ) (Complex.I * w / (t : ℂ)) := by
  have hw0 : w ≠ 0 := fun h ↦ hw.ne' (by simp [h])
  rw [sigmaShearPos_def, plasmaDispersionPos_eq_mul_smoothLaplaceMoment ht,
    smoothLaplaceMoment_zero_eq_asympPoly4_add t hw,
    sigmaShearOf_eq_asympPoly_add ht.ne' hw0, smoothSigmaShearPos_def, smoothSigmaShearWithRem_def]

/-- For $t > 0$ and $\mathrm{Re}\,w < 0$, `smoothSigmaShearNeg` equals `sigmaShearNeg`. -/
theorem smoothSigmaShearNeg_eq_sigmaShearNeg (r : ℝ) {t : ℝ} (ht : 0 < t) {w : ℂ}
    (hw : w.re < 0) :
    smoothSigmaShearNeg r t w = sigmaShearNeg (t : ℂ) (r : ℂ) (Complex.I * w / (t : ℂ)) := by
  have hw0 : w ≠ 0 := fun h ↦ hw.ne (by simp [h])
  have hneg : 0 < (-w).re := neg_pos.mpr hw
  rw [sigmaShearNeg_def, plasmaDispersionNeg_eq_neg_mul_smoothLaplaceMoment ht,
    smoothLaplaceMoment_zero_eq_asympPoly4_add t hneg, asympPoly4_neg_w]
  rw [show -((t : ℂ) * (-asympPoly4 t w + (t : ℂ) ^ 8 * smoothLaplaceRem4 t (-w))) =
      (t : ℂ) * (asympPoly4 t w + (t : ℂ) ^ 8 * (-smoothLaplaceRem4 t (-w))) by ring,
    sigmaShearOf_eq_asympPoly_add ht.ne' hw0, smoothSigmaShearNeg_def, smoothSigmaShearWithRem_def]

/-- For $t > 0$ and $\mathrm{Re}\,w > 0$, `smoothSigmaDiffAcPos` equals `sigmaDiffAcPos`. -/
theorem smoothSigmaDiffAcPos_eq_sigmaDiffAcPos (r : ℝ) {t : ℝ} (ht : 0 < t) {w : ℂ}
    (hw : 0 < w.re) :
    smoothSigmaDiffAcPos r t w = sigmaDiffAcPos (t : ℂ) (r : ℂ) (Complex.I * w / (t : ℂ)) := by
  have hw0 : w ≠ 0 := fun h ↦ hw.ne' (by simp [h])
  rw [sigmaDiffAcPos_def, plasmaDispersionPos_eq_mul_smoothLaplaceMoment ht,
    smoothLaplaceMoment_zero_eq_asympPoly6_add t hw,
    sigmaDiffAcOf_eq_asympPoly_add ht.ne' hw0, smoothSigmaDiffAcPos_def,
    smoothSigmaDiffAcWithRem_def]

/-- For $t > 0$ and $\mathrm{Re}\,w < 0$, `smoothSigmaDiffAcNeg` equals `sigmaDiffAcNeg`. -/
theorem smoothSigmaDiffAcNeg_eq_sigmaDiffAcNeg (r : ℝ) {t : ℝ} (ht : 0 < t) {w : ℂ}
    (hw : w.re < 0) :
    smoothSigmaDiffAcNeg r t w = sigmaDiffAcNeg (t : ℂ) (r : ℂ) (Complex.I * w / (t : ℂ)) := by
  have hw0 : w ≠ 0 := fun h ↦ hw.ne (by simp [h])
  have hneg : 0 < (-w).re := neg_pos.mpr hw
  rw [sigmaDiffAcNeg_def, plasmaDispersionNeg_eq_neg_mul_smoothLaplaceMoment ht,
    smoothLaplaceMoment_zero_eq_asympPoly6_add t hneg, asympPoly6_neg_w]
  rw [show -((t : ℂ) * (-asympPoly6 t w + (t : ℂ) ^ 12 * smoothLaplaceRem6 t (-w))) =
      (t : ℂ) * (asympPoly6 t w + (t : ℂ) ^ 12 * (-smoothLaplaceRem6 t (-w))) by ring,
    sigmaDiffAcOf_eq_asympPoly_add ht.ne' hw0, smoothSigmaDiffAcNeg_def,
    smoothSigmaDiffAcWithRem_def]

private lemma contDiffOn_asympPoly4 {s : Set (ℝ × ℂ)} (hs : ∀ p ∈ s, p.2 ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ asympPoly4 p.1 p.2) s := by
  simp only [asympPoly4_def, asympPoly4Real_def, div_eq_mul_inv, ← Complex.ofRealCLM_apply]
  fun_prop (disch := intro p hp; simp [hs p hp])

private lemma contDiffOn_asympPoly6 {s : Set (ℝ × ℂ)} (hs : ∀ p ∈ s, p.2 ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ asympPoly6 p.1 p.2) s := by
  have h4 := contDiffOn_asympPoly4 hs
  simp only [asympPoly6_def, asympPoly6Real_def, mul_add, mul_sub]
  simp only [div_eq_mul_inv, ← Complex.ofRealCLM_apply]
  have heq : (fun p : ℝ × ℂ ↦
      Complex.I * (asympPoly4Real p.1 p.2) +
        Complex.I * (105 * (Complex.ofRealCLM p.1) ^ 8 * (p.2 ^ 9)⁻¹) -
        Complex.I * (945 * (Complex.ofRealCLM p.1) ^ 10 * (p.2 ^ 11)⁻¹)) =
      fun p : ℝ × ℂ ↦
        asympPoly4 p.1 p.2 +
          Complex.I * (105 * (Complex.ofRealCLM p.1) ^ 8 * (p.2 ^ 9)⁻¹) -
          Complex.I * (945 * (Complex.ofRealCLM p.1) ^ 10 * (p.2 ^ 11)⁻¹) := by
    ext p; rw [asympPoly4_def]
  rw [heq]
  fun_prop (disch := intro p hp; simp [hs p hp])

private lemma contDiffOn_scaledSigmaPoly1 (r : ℝ) {s : Set (ℝ × ℂ)} :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ scaledSigmaPoly1 r p.1 p.2) s := by
  simp only [scaledSigmaPoly1_def, scaledSigmaPoly1Real_def, ← Complex.ofRealCLM_apply]
  fun_prop

private lemma contDiffOn_scaledSigmaPoly4 (r : ℝ) {s : Set (ℝ × ℂ)} :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ scaledSigmaPoly4 r p.1 p.2) s := by
  simp only [scaledSigmaPoly4_def, scaledSigmaPoly4Real_def, ← Complex.ofRealCLM_apply]
  fun_prop

private lemma contDiffOn_scaledSigmaPoly5 (r : ℝ) {s : Set (ℝ × ℂ)} :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ scaledSigmaPoly5 r p.1 p.2) s := by
  simp only [scaledSigmaPoly5_def, ← Complex.ofRealCLM_apply]
  fun_prop

private lemma contDiffOn_shearAsympPoly (r : ℝ) {s : Set (ℝ × ℂ)} (hs : ∀ p ∈ s, p.2 ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ shearAsympPoly r p.1 p.2) s := by
  simp only [shearAsympPoly_def, div_eq_mul_inv, ← Complex.ofRealCLM_apply]
  fun_prop (disch := intro p hp; simp [hs p hp])

private lemma contDiffOn_diffAcAsympTailDivT3 (r : ℝ) {s : Set (ℝ × ℂ)}
    (hs : ∀ p ∈ s, p.2 ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ diffAcAsympTailDivT3 r p.1 p.2) s := by
  simp only [diffAcAsympTailDivT3_def, div_eq_mul_inv, ← Complex.ofRealCLM_apply]
  fun_prop (disch := intro p hp; simp [hs p hp])

private lemma contDiffOn_diffAcAsympPoly (r : ℝ) {s : Set (ℝ × ℂ)} (hs : ∀ p ∈ s, p.2 ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ diffAcAsympPoly r p.1 p.2) s := by
  have htail := contDiffOn_diffAcAsympTailDivT3 r hs
  simp only [diffAcAsympPoly_def, div_eq_mul_inv, ← Complex.ofRealCLM_apply]
  fun_prop (disch := intro p hp; simp [hs p hp])

private lemma contDiffOn_smoothSigmaShearWithRem (r : ℝ) {s : Set (ℝ × ℂ)}
    (hs : ∀ p ∈ s, p.2 ≠ 0) {R4 : ℝ × ℂ → ℂ} (hR4 : ContDiffOn ℝ ∞ R4 s) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ smoothSigmaShearWithRem r p.1 p.2 (R4 p)) s := by
  have hsh := contDiffOn_shearAsympPoly r hs
  have hsp1 := contDiffOn_scaledSigmaPoly1 r (s := s)
  have hap4 := contDiffOn_asympPoly4 hs
  simp only [smoothSigmaShearWithRem_def, div_eq_mul_inv, ← Complex.ofRealCLM_apply]
  fun_prop

private lemma contDiffOn_smoothSigmaDiffAcWithRem (r : ℝ) {s : Set (ℝ × ℂ)}
    (hs : ∀ p ∈ s, p.2 ≠ 0) {R6 : ℝ × ℂ → ℂ} (hR6 : ContDiffOn ℝ ∞ R6 s) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ smoothSigmaDiffAcWithRem r p.1 p.2 (R6 p)) s := by
  have hda := contDiffOn_diffAcAsympPoly r hs
  have hsp4 := contDiffOn_scaledSigmaPoly4 r (s := s)
  have hsp5 := contDiffOn_scaledSigmaPoly5 r (s := s)
  have hap6 := contDiffOn_asympPoly6 hs
  simp only [smoothSigmaDiffAcWithRem_def, div_eq_mul_inv, ← Complex.ofRealCLM_apply]
  fun_prop

/-- `smoothSigmaShearPos r` is $C^\infty$ on $\{(t, w) \mid 0 < \mathrm{Re}\,w\}$. -/
theorem contDiffOn_smoothSigmaShearPos (r : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ smoothSigmaShearPos r p.1 p.2)
      {p : ℝ × ℂ | 0 < p.2.re} := by
  simpa only [smoothSigmaShearPos_def] using
    contDiffOn_smoothSigmaShearWithRem r (fun _ hp ↦ ne_zero_of_re_pos hp)
      contDiffOn_smoothLaplaceRem4

/-- `smoothSigmaShearNeg r` is $C^\infty$ on $\{(t, w) \mid \mathrm{Re}\,w < 0\}$. -/
theorem contDiffOn_smoothSigmaShearNeg (r : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ smoothSigmaShearNeg r p.1 p.2)
      {p : ℝ × ℂ | p.2.re < 0} := by
  have hneg : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ -smoothLaplaceRem4 p.1 (-p.2))
      {p : ℝ × ℂ | p.2.re < 0} :=
    (contDiffOn_smoothLaplaceRem4.comp
      ((contDiff_fst.prodMk contDiff_snd.neg).contDiffOn (s := {p : ℝ × ℂ | p.2.re < 0}))
      (fun (p : ℝ × ℂ) (hp : p.2.re < 0) ↦ neg_pos.mpr hp)).neg
  simpa only [smoothSigmaShearNeg_def] using
    contDiffOn_smoothSigmaShearWithRem r (fun (p : ℝ × ℂ) (hp : p.2.re < 0) h ↦ hp.ne (by simp [h]))
      hneg

/-- `smoothSigmaDiffAcPos r` is $C^\infty$ on $\{(t, w) \mid 0 < \mathrm{Re}\,w\}$. -/
theorem contDiffOn_smoothSigmaDiffAcPos (r : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ smoothSigmaDiffAcPos r p.1 p.2)
      {p : ℝ × ℂ | 0 < p.2.re} := by
  simpa only [smoothSigmaDiffAcPos_def] using
    contDiffOn_smoothSigmaDiffAcWithRem r (fun _ hp ↦ ne_zero_of_re_pos hp)
      contDiffOn_smoothLaplaceRem6

/-- `smoothSigmaDiffAcNeg r` is $C^\infty$ on $\{(t, w) \mid \mathrm{Re}\,w < 0\}$. -/
theorem contDiffOn_smoothSigmaDiffAcNeg (r : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ smoothSigmaDiffAcNeg r p.1 p.2)
      {p : ℝ × ℂ | p.2.re < 0} := by
  have hneg : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ -smoothLaplaceRem6 p.1 (-p.2))
      {p : ℝ × ℂ | p.2.re < 0} :=
    (contDiffOn_smoothLaplaceRem6.comp
      ((contDiff_fst.prodMk contDiff_snd.neg).contDiffOn (s := {p : ℝ × ℂ | p.2.re < 0}))
      (fun (p : ℝ × ℂ) (hp : p.2.re < 0) ↦ neg_pos.mpr hp)).neg
  simpa only [smoothSigmaDiffAcNeg_def] using
    contDiffOn_smoothSigmaDiffAcWithRem r
      (fun (p : ℝ × ℂ) (hp : p.2.re < 0) h ↦ hp.ne (by simp [h])) hneg

/-- Evaluation of `smoothSigmaShearWithRem` at $t = 0$. -/
theorem smoothSigmaShearWithRem_at_zero (r : ℝ) (w R4 : ℂ) :
    smoothSigmaShearWithRem r 0 w R4 = -((r : ℂ) - w) * (w - 1) / w ^ 2 := by
  rw [smoothSigmaShearWithRem_def, shearAsympPoly_def]
  simp

/-- Evaluation of `smoothSigmaDiffAcWithRem` at $t = 0$. -/
theorem smoothSigmaDiffAcWithRem_at_zero (r : ℝ) (w R6 : ℂ) :
    smoothSigmaDiffAcWithRem r 0 w R6 = -((r : ℂ) - w) * (w - 1) ^ 3 / w ^ 4 := by
  rw [smoothSigmaDiffAcWithRem_def, diffAcAsympPoly_def]
  simp

private lemma hasFDerivAt_fst_pow_mul {k : ℕ} (hk : 2 ≤ k) {g : ℝ × ℂ → ℂ} {p₀ : ℝ × ℂ}
    (hp₀ : p₀.1 = 0) (hg : DifferentiableAt ℝ g p₀) :
    HasFDerivAt (fun p : ℝ × ℂ ↦ (p.1 : ℂ) ^ k * g p) (0 : (ℝ × ℂ) →L[ℝ] ℂ) p₀ := by
  let proj₁ : (ℝ × ℂ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)
  have hpow : (p₀.1 : ℂ) ^ (k - 1) = 0 := by rw [hp₀, Complex.ofReal_zero, zero_pow (by omega)]
  have h1 : HasFDerivAt (fun p : ℝ × ℂ ↦ (p.1 : ℂ) ^ k) (0 : (ℝ × ℂ) →L[ℝ] ℂ) p₀ := by
    refine (hasFDerivAt_powC (proj₁.hasFDerivAt (x := p₀)) k).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp [proj₁, hpow]
  have hval : (p₀.1 : ℂ) ^ k = 0 := by rw [hp₀, Complex.ofReal_zero, zero_pow (by omega)]
  refine (h1.fun_mul hg.hasFDerivAt).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp [hval]

private lemma hasFDerivAt_smoothSigmaShearWithRem_zero (r : ℝ) {w₀ : ℂ} (hw₀ : w₀ ≠ 0)
    {R4 : ℝ × ℂ → ℂ} (hR4 : DifferentiableAt ℝ R4 (0, w₀)) :
    HasFDerivAt (fun p : ℝ × ℂ ↦ smoothSigmaShearWithRem r p.1 p.2 (R4 p))
      ((((r : ℂ) * w₀ - 2 * (r : ℂ) + w₀) / w₀ ^ 3) • (ContinuousLinearMap.snd ℝ ℝ ℂ))
      (0, w₀) := by
  let proj₂ : (ℝ × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℝ ℂ
  have h0 : HasFDerivAt (fun p : ℝ × ℂ ↦ -((r : ℂ) - p.2) * (p.2 - 1) / p.2 ^ 2)
      ((((r : ℂ) * w₀ - 2 * (r : ℂ) + w₀) / w₀ ^ 3) • proj₂) (0, w₀) := by
    have hz : HasDerivAt (fun w : ℂ ↦ -((r : ℂ) - w) * (w - 1) / w ^ 2)
        (((r : ℂ) * w₀ - 2 * (r : ℂ) + w₀) / w₀ ^ 3) w₀ := by
      have hnum : HasDerivAt (fun w : ℂ ↦ -((r : ℂ) - w) * (w - 1))
          (1 * (w₀ - 1) + -((r : ℂ) - w₀) * 1) w₀ :=
        (((hasDerivAt_id' w₀).const_sub (r : ℂ)).fun_neg.fun_mul
          ((hasDerivAt_id' w₀).sub_const 1)).congr_deriv (by ring)
      have hden : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * w₀) w₀ := by
        simpa using (hasDerivAt_id' w₀).fun_pow 2
      refine (hnum.fun_div hden (pow_ne_zero 2 hw₀)).congr_deriv ?_
      field_simp [hw₀]; ring
    convert! (hz.hasFDerivAt.restrictScalars ℝ).comp (0, w₀) proj₂.hasFDerivAt using 1
    apply ContinuousLinearMap.ext; rintro ⟨h1v, h2v⟩
    simp [proj₂, ContinuousLinearMap.toSpanSingleton_apply]
    ring
  let tail : ℝ × ℂ → ℂ := fun p ↦
    (9 * (r : ℂ) * p.2 - 14 * (r : ℂ) + 5 * p.2) / (5 * p.2 ^ 4) +
    (p.1 : ℂ) ^ 2 * (3 * (r : ℂ) * p.2 + 41 * (r : ℂ) - 30 * p.2) / (10 * p.2 ^ 6) +
    (p.1 : ℂ) ^ 4 * 3 * (45 * (r : ℂ) * p.2 - 96 * (r : ℂ) + 50 * p.2) / (10 * p.2 ^ 8) +
    (p.1 : ℂ) ^ 6 * 156 * (r : ℂ) / (5 * p.2 ^ 10) -
    (p.1 : ℂ) ^ 8 * 72 * (r : ℂ) / p.2 ^ 12 +
    (p.1 : ℂ) ^ 10 * 180 * (r : ℂ) / p.2 ^ 14 +
    (p.1 : ℂ) ^ 2 * R4 p * (scaledSigmaPoly1 r p.1 p.2 + (-8 * (r : ℂ)) *
      (2 * asympPoly4 p.1 p.2 * (p.1 : ℂ) ^ 4 + (p.1 : ℂ) ^ 12 * R4 p)) / 10
  have htail_diff : DifferentiableAt ℝ tail (0, w₀) := by
    have hs_mem : (0, w₀) ∈ {p : ℝ × ℂ | p.2 ≠ 0} := hw₀
    have hs_nhds := (isOpen_ne.preimage continuous_snd).mem_nhds hs_mem
    have h1 := ((contDiffOn_scaledSigmaPoly1 r (s := {p : ℝ × ℂ | p.2 ≠ 0})).contDiffAt
      hs_nhds).differentiableAt (by simp)
    have h2 := ((contDiffOn_asympPoly4 (s := {p : ℝ × ℂ | p.2 ≠ 0}) fun _ h ↦ h).contDiffAt
      hs_nhds).differentiableAt (by simp)
    dsimp only [tail]
    simp only [div_eq_mul_inv, ← Complex.ofRealCLM_apply]
    fun_prop (disch := simp [hw₀])
  have heq : (fun p : ℝ × ℂ ↦ smoothSigmaShearWithRem r p.1 p.2 (R4 p)) = fun p : ℝ × ℂ ↦
      (-((r : ℂ) - p.2) * (p.2 - 1) / p.2 ^ 2) + (p.1 : ℂ) ^ 2 * tail p := by
    ext p
    rw [smoothSigmaShearWithRem_def, shearAsympPoly_def]
    dsimp only [tail]
    ring
  rw [heq]
  simpa only [add_zero] using h0.fun_add (hasFDerivAt_fst_pow_mul le_rfl rfl htail_diff)

/-- Partial derivative at $(0, w_0)$ for `smoothSigmaShearPos` ($0 < \mathrm{Re}\,w_0$). -/
theorem hasFDerivAt_smoothSigmaShearPos_zero (r : ℝ) {w₀ : ℂ} (hw₀ : 0 < w₀.re) :
    HasFDerivAt (fun p : ℝ × ℂ ↦ smoothSigmaShearPos r p.1 p.2)
      ((((r : ℂ) * w₀ - 2 * (r : ℂ) + w₀) / w₀ ^ 3) • (ContinuousLinearMap.snd ℝ ℝ ℂ))
      (0, w₀) := by
  have hwne : w₀ ≠ 0 := fun h ↦ hw₀.ne' (by simp [h])
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℂ ↦ smoothLaplaceRem4 p.1 p.2) (0, w₀) :=
    (contDiffOn_smoothLaplaceRem4.contDiffAt (isOpen_re_pos.mem_nhds hw₀)).differentiableAt
      (by simp)
  simpa only [smoothSigmaShearPos_def] using
    hasFDerivAt_smoothSigmaShearWithRem_zero r hwne hdiff

/-- Partial derivative at $(0, w_0)$ for `smoothSigmaShearNeg` ($\mathrm{Re}\,w_0 < 0$). -/
theorem hasFDerivAt_smoothSigmaShearNeg_zero (r : ℝ) {w₀ : ℂ} (hw₀ : w₀.re < 0) :
    HasFDerivAt (fun p : ℝ × ℂ ↦ smoothSigmaShearNeg r p.1 p.2)
      ((((r : ℂ) * w₀ - 2 * (r : ℂ) + w₀) / w₀ ^ 3) • (ContinuousLinearMap.snd ℝ ℝ ℂ))
      (0, w₀) := by
  have hwne : w₀ ≠ 0 := fun h ↦ hw₀.ne (by simp [h])
  have hR : DifferentiableAt ℝ (fun p : ℝ × ℂ ↦ -smoothLaplaceRem4 p.1 (-p.2)) (0, w₀) := by
    have hcomp : ContDiffAt ℝ ∞
        ((fun q : ℝ × ℂ ↦ smoothLaplaceRem4 q.1 q.2) ∘ fun p : ℝ × ℂ ↦ (p.1, -p.2)) (0, w₀) :=
      (contDiffOn_smoothLaplaceRem4.contDiffAt
        (isOpen_re_pos.mem_nhds (neg_pos.mpr hw₀))).comp (0, w₀)
        (contDiffAt_fst.prodMk contDiffAt_snd.neg)
    exact (hcomp.neg).differentiableAt (by simp)
  simpa only [smoothSigmaShearNeg_def] using
    hasFDerivAt_smoothSigmaShearWithRem_zero r hwne hR

private lemma hasFDerivAt_smoothSigmaDiffAcWithRem_zero (r : ℝ) {w₀ : ℂ} (hw₀ : w₀ ≠ 0)
    {R6 : ℝ × ℂ → ℂ} (hR6 : DifferentiableAt ℝ R6 (0, w₀)) :
    HasFDerivAt (fun p : ℝ × ℂ ↦ smoothSigmaDiffAcWithRem r p.1 p.2 (R6 p))
      (((w₀ - 1) ^ 2 * ((r : ℂ) * w₀ - 4 * (r : ℂ) + 3 * w₀) / w₀ ^ 5) •
        (ContinuousLinearMap.snd ℝ ℝ ℂ))
      (0, w₀) := by
  let proj₂ : (ℝ × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℝ ℂ
  have h0 : HasFDerivAt (fun p : ℝ × ℂ ↦ -((r : ℂ) - p.2) * (p.2 - 1) ^ 3 / p.2 ^ 4)
      (((w₀ - 1) ^ 2 * ((r : ℂ) * w₀ - 4 * (r : ℂ) + 3 * w₀) / w₀ ^ 5) • proj₂) (0, w₀) := by
    have hz : HasDerivAt (fun w : ℂ ↦ -((r : ℂ) - w) * (w - 1) ^ 3 / w ^ 4)
        ((w₀ - 1) ^ 2 * ((r : ℂ) * w₀ - 4 * (r : ℂ) + 3 * w₀) / w₀ ^ 5) w₀ := by
      have hsub3 : HasDerivAt (fun w : ℂ ↦ (w - 1) ^ 3) (3 * (w₀ - 1) ^ 2) w₀ := by
        simpa using ((hasDerivAt_id' w₀).sub_const 1).fun_pow 3
      have hnum : HasDerivAt (fun w : ℂ ↦ -((r : ℂ) - w) * (w - 1) ^ 3)
          (1 * (w₀ - 1) ^ 3 + -((r : ℂ) - w₀) * (3 * (w₀ - 1) ^ 2)) w₀ :=
        (((hasDerivAt_id' w₀).const_sub (r : ℂ)).fun_neg.fun_mul hsub3).congr_deriv (by ring)
      have hden : HasDerivAt (fun w : ℂ ↦ w ^ 4) (4 * w₀ ^ 3) w₀ := by
        simpa using (hasDerivAt_id' w₀).fun_pow 4
      refine (hnum.fun_div hden (pow_ne_zero 4 hw₀)).congr_deriv ?_
      field_simp [hw₀]; ring
    convert! (hz.hasFDerivAt.restrictScalars ℝ).comp (0, w₀) proj₂.hasFDerivAt using 1
    apply ContinuousLinearMap.ext; rintro ⟨h1v, h2v⟩
    simp [proj₂, ContinuousLinearMap.toSpanSingleton_apply]
    ring
  let tail : ℝ × ℂ → ℂ := fun p ↦
    (p.2 - 1) * (81 * (r : ℂ) * p.2 ^ 2 - 232 * (r : ℂ) * p.2 + 126 * (r : ℂ) +
      95 * p.2 ^ 2 - 70 * p.2) / (15 * p.2 ^ 6) +
    (p.1 : ℂ) * diffAcAsympTailDivT3 r p.1 p.2 +
    (p.1 : ℂ) ^ 4 * R6 p * (scaledSigmaPoly4 r p.1 p.2 + scaledSigmaPoly5 r p.1 p.2 *
      (2 * asympPoly6 p.1 p.2 * (p.1 : ℂ) ^ 2 + (p.1 : ℂ) ^ 14 * R6 p)) / 30
  have htail_diff : DifferentiableAt ℝ tail (0, w₀) := by
    have hs_mem : (0, w₀) ∈ {p : ℝ × ℂ | p.2 ≠ 0} := hw₀
    have hs_nhds := (isOpen_ne.preimage continuous_snd).mem_nhds hs_mem
    have h3 := ((contDiffOn_diffAcAsympTailDivT3 r (s := {p : ℝ × ℂ | p.2 ≠ 0})
      fun _ h ↦ h).contDiffAt hs_nhds).differentiableAt (by simp)
    have h4 := ((contDiffOn_scaledSigmaPoly4 r (s := {p : ℝ × ℂ | p.2 ≠ 0})).contDiffAt
      hs_nhds).differentiableAt (by simp)
    have h5 := ((contDiffOn_scaledSigmaPoly5 r (s := {p : ℝ × ℂ | p.2 ≠ 0})).contDiffAt
      hs_nhds).differentiableAt (by simp)
    have h6 := ((contDiffOn_asympPoly6 (s := {p : ℝ × ℂ | p.2 ≠ 0}) fun _ h ↦ h).contDiffAt
      hs_nhds).differentiableAt (by simp)
    dsimp only [tail]
    simp only [div_eq_mul_inv, ← Complex.ofRealCLM_apply]
    fun_prop (disch := simp [hw₀])
  have heq : (fun p : ℝ × ℂ ↦ smoothSigmaDiffAcWithRem r p.1 p.2 (R6 p)) = fun p : ℝ × ℂ ↦
      (-((r : ℂ) - p.2) * (p.2 - 1) ^ 3 / p.2 ^ 4) + (p.1 : ℂ) ^ 2 * tail p := by
    ext p
    rw [smoothSigmaDiffAcWithRem_def, diffAcAsympPoly_def]
    dsimp only [tail]
    ring
  rw [heq]
  simpa only [add_zero] using h0.fun_add (hasFDerivAt_fst_pow_mul le_rfl rfl htail_diff)

/-- Partial derivative at $(0, w_0)$ for `smoothSigmaDiffAcPos` ($0 < \mathrm{Re}\,w_0$). -/
theorem hasFDerivAt_smoothSigmaDiffAcPos_zero (r : ℝ) {w₀ : ℂ} (hw₀ : 0 < w₀.re) :
    HasFDerivAt (fun p : ℝ × ℂ ↦ smoothSigmaDiffAcPos r p.1 p.2)
      (((w₀ - 1) ^ 2 * ((r : ℂ) * w₀ - 4 * (r : ℂ) + 3 * w₀) / w₀ ^ 5) •
        (ContinuousLinearMap.snd ℝ ℝ ℂ))
      (0, w₀) := by
  have hwne : w₀ ≠ 0 := fun h ↦ hw₀.ne' (by simp [h])
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℂ ↦ smoothLaplaceRem6 p.1 p.2) (0, w₀) :=
    (contDiffOn_smoothLaplaceRem6.contDiffAt (isOpen_re_pos.mem_nhds hw₀)).differentiableAt
      (by simp)
  simpa only [smoothSigmaDiffAcPos_def] using
    hasFDerivAt_smoothSigmaDiffAcWithRem_zero r hwne hdiff

/-- Partial derivative at $(0, w_0)$ for `smoothSigmaDiffAcNeg` ($\mathrm{Re}\,w_0 < 0$). -/
theorem hasFDerivAt_smoothSigmaDiffAcNeg_zero (r : ℝ) {w₀ : ℂ} (hw₀ : w₀.re < 0) :
    HasFDerivAt (fun p : ℝ × ℂ ↦ smoothSigmaDiffAcNeg r p.1 p.2)
      (((w₀ - 1) ^ 2 * ((r : ℂ) * w₀ - 4 * (r : ℂ) + 3 * w₀) / w₀ ^ 5) •
        (ContinuousLinearMap.snd ℝ ℝ ℂ))
      (0, w₀) := by
  have hwne : w₀ ≠ 0 := fun h ↦ hw₀.ne (by simp [h])
  have hR : DifferentiableAt ℝ (fun p : ℝ × ℂ ↦ -smoothLaplaceRem6 p.1 (-p.2)) (0, w₀) := by
    have hcomp : ContDiffAt ℝ ∞
        ((fun q : ℝ × ℂ ↦ smoothLaplaceRem6 q.1 q.2) ∘ fun p : ℝ × ℂ ↦ (p.1, -p.2)) (0, w₀) :=
      (contDiffOn_smoothLaplaceRem6.contDiffAt
        (isOpen_re_pos.mem_nhds (neg_pos.mpr hw₀))).comp (0, w₀)
        (contDiffAt_fst.prodMk contDiffAt_snd.neg)
    exact (hcomp.neg).differentiableAt (by simp)
  simpa only [smoothSigmaDiffAcNeg_def] using
    hasFDerivAt_smoothSigmaDiffAcWithRem_zero r hwne hR

/-! ### 3. Blowup Desingularization on the Triple Root $w = 1 + t \mu$ -/

/-- Polynomial quotient `diffAcAsympPoly r t (1 + t * μ) / t^3`. -/
def slowDiffAcPoly (r t : ℝ) (μ : ℂ) : ℂ :=
  -((r : ℂ) - (1 + (t : ℂ) * μ)) * μ ^ 3 / (1 + (t : ℂ) * μ) ^ 4 +
    μ * (81 * (r : ℂ) * (1 + (t : ℂ) * μ) ^ 2 - 232 * (r : ℂ) * (1 + (t : ℂ) * μ) +
      126 * (r : ℂ) + 95 * (1 + (t : ℂ) * μ) ^ 2 - 70 * (1 + (t : ℂ) * μ)) /
      (15 * (1 + (t : ℂ) * μ) ^ 6) +
    diffAcAsympTailDivT3 r t (1 + (t : ℂ) * μ)

/-- Defining formula for `slowDiffAcPoly`. -/
theorem slowDiffAcPoly_def (r t : ℝ) (μ : ℂ) :
    slowDiffAcPoly r t μ =
      -((r : ℂ) - (1 + (t : ℂ) * μ)) * μ ^ 3 / (1 + (t : ℂ) * μ) ^ 4 +
        μ * (81 * (r : ℂ) * (1 + (t : ℂ) * μ) ^ 2 - 232 * (r : ℂ) * (1 + (t : ℂ) * μ) +
          126 * (r : ℂ) + 95 * (1 + (t : ℂ) * μ) ^ 2 - 70 * (1 + (t : ℂ) * μ)) /
          (15 * (1 + (t : ℂ) * μ) ^ 6) +
        diffAcAsympTailDivT3 r t (1 + (t : ℂ) * μ) := by
  unfold slowDiffAcPoly; rfl

/-- Desingularized slow-branch diffusive-acoustic factor
`smoothSigmaDiffAcPos r t (1 + t * μ) / t^3`. -/
def smoothSlowDiffAcPos (r t : ℝ) (μ : ℂ) : ℂ :=
  slowDiffAcPoly r t μ +
    (t : ℂ) ^ 3 * smoothLaplaceRem6 t (1 + (t : ℂ) * μ) *
      (scaledSigmaPoly4 r t (1 + (t : ℂ) * μ) + scaledSigmaPoly5 r t (1 + (t : ℂ) * μ) *
        (2 * asympPoly6 t (1 + (t : ℂ) * μ) * (t : ℂ) ^ 2 +
          (t : ℂ) ^ 14 * smoothLaplaceRem6 t (1 + (t : ℂ) * μ))) / 30

/-- Defining formula for `smoothSlowDiffAcPos`. -/
theorem smoothSlowDiffAcPos_def (r t : ℝ) (μ : ℂ) :
    smoothSlowDiffAcPos r t μ =
      slowDiffAcPoly r t μ +
        (t : ℂ) ^ 3 * smoothLaplaceRem6 t (1 + (t : ℂ) * μ) *
          (scaledSigmaPoly4 r t (1 + (t : ℂ) * μ) + scaledSigmaPoly5 r t (1 + (t : ℂ) * μ) *
            (2 * asympPoly6 t (1 + (t : ℂ) * μ) * (t : ℂ) ^ 2 +
              (t : ℂ) ^ 14 * smoothLaplaceRem6 t (1 + (t : ℂ) * μ))) / 30 := by
  unfold smoothSlowDiffAcPos; rfl

/-- Exact algebraic relation `smoothSigmaDiffAcPos r t (1 + t * μ) = t^3 * smoothSlowDiffAcPos`. -/
theorem smoothSigmaDiffAcPos_eq_pow_three_mul_smoothSlowDiffAcPos (r t : ℝ) (μ : ℂ) :
    smoothSigmaDiffAcPos r t (1 + (t : ℂ) * μ) = (t : ℂ) ^ 3 * smoothSlowDiffAcPos r t μ := by
  rw [smoothSigmaDiffAcPos_def, smoothSigmaDiffAcWithRem_def, diffAcAsympPoly_def,
    smoothSlowDiffAcPos_def, slowDiffAcPoly_def]
  ring

private lemma contDiff_ofReal_fst : ContDiff ℝ ∞ (fun p : ℝ × ℂ ↦ (p.1 : ℂ)) :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)).contDiff

private lemma contDiff_powC {f : ℝ × ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (fun p ↦ f p ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using contDiff_const
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private lemma contDiffOn_div_of_ne_zero {s : Set (ℝ × ℂ)} {f g : ℝ × ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) (hg0 : ∀ p ∈ s, g p ≠ 0) :
    ContDiffOn ℝ ∞ (fun p ↦ f p / g p) s := by
  have hinv : ContDiffOn ℝ ∞ (fun p ↦ (g p)⁻¹) s :=
    ((contDiffOn_inv ℂ).restrict_scalars ℝ).comp hg hg0
  simpa only [div_eq_mul_inv] using hf.mul hinv

private lemma contDiffOn_slowDiffAcPoly (r : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ slowDiffAcPoly r p.1 p.2)
      {p : ℝ × ℂ | 0 < (1 + (p.1 : ℂ) * p.2).re} := by
  let s : Set (ℝ × ℂ) := {p : ℝ × ℂ | 0 < (1 + (p.1 : ℂ) * p.2).re}
  let ht : ContDiff ℝ ∞ (fun p : ℝ × ℂ ↦ (p.1 : ℂ)) := contDiff_ofReal_fst
  let hw : ContDiff ℝ ∞ (fun p : ℝ × ℂ ↦ 1 + (p.1 : ℂ) * p.2) :=
    contDiff_const.add (ht.mul contDiff_snd)
  let hmu : ContDiff ℝ ∞ (fun p : ℝ × ℂ ↦ p.2) := contDiff_snd
  let fmap : ℝ × ℂ → ℝ × ℂ := fun p ↦ (p.1, 1 + (p.1 : ℂ) * p.2)
  have hfmap : ContDiff ℝ ∞ fmap := contDiff_fst.prodMk hw
  have hmaps0 : MapsTo fmap s {q : ℝ × ℂ | q.2 ≠ 0} :=
    fun p hp ↦ ne_zero_of_re_pos (p := (p.1, 1 + (p.1 : ℂ) * p.2)) hp
  have htail : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ diffAcAsympTailDivT3 r p.1 (1 + (p.1 : ℂ) * p.2))
      s :=
    (contDiffOn_diffAcAsympTailDivT3 r (s := {q : ℝ × ℂ | q.2 ≠ 0}) fun _ h ↦ h).comp
      hfmap.contDiffOn hmaps0
  have ht1 : ContDiffOn ℝ ∞
      (fun p : ℝ × ℂ ↦ -((r : ℂ) - (1 + (p.1 : ℂ) * p.2)) * p.2 ^ 3 /
        (1 + (p.1 : ℂ) * p.2) ^ 4) s :=
    contDiffOn_div_of_ne_zero (((contDiff_const.sub hw).neg).mul (contDiff_powC hmu 3)).contDiffOn
      (contDiff_powC hw 4).contDiffOn (fun p hp ↦ pow_ne_zero 4 (hmaps0 hp))
  have hnum2 : ContDiff ℝ ∞ (fun p : ℝ × ℂ ↦
      p.2 * (81 * (r : ℂ) * (1 + (p.1 : ℂ) * p.2) ^ 2 -
        232 * (r : ℂ) * (1 + (p.1 : ℂ) * p.2) + 126 * (r : ℂ) +
        95 * (1 + (p.1 : ℂ) * p.2) ^ 2 - 70 * (1 + (p.1 : ℂ) * p.2))) :=
    hmu.mul (((((contDiff_const.mul (contDiff_powC hw 2)).sub (contDiff_const.mul hw)).add
      contDiff_const).add (contDiff_const.mul (contDiff_powC hw 2))).sub (contDiff_const.mul hw))
  have ht2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦
      p.2 * (81 * (r : ℂ) * (1 + (p.1 : ℂ) * p.2) ^ 2 -
        232 * (r : ℂ) * (1 + (p.1 : ℂ) * p.2) + 126 * (r : ℂ) +
        95 * (1 + (p.1 : ℂ) * p.2) ^ 2 - 70 * (1 + (p.1 : ℂ) * p.2)) /
        (15 * (1 + (p.1 : ℂ) * p.2) ^ 6)) s :=
    contDiffOn_div_of_ne_zero hnum2.contDiffOn (contDiff_const.mul (contDiff_powC hw 6)).contDiffOn
      (fun p hp ↦ mul_ne_zero (by norm_num) (pow_ne_zero 6 (hmaps0 hp)))
  simpa only [slowDiffAcPoly_def] using (ht1.add ht2).add htail

/-- `smoothSlowDiffAcPos r` is $C^\infty$ on $\{(t, \mu) \mid 0 < \mathrm{Re}(1 + t\mu)\}$. -/
theorem contDiffOn_smoothSlowDiffAcPos (r : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ smoothSlowDiffAcPos r p.1 p.2)
      {p : ℝ × ℂ | 0 < (1 + (p.1 : ℂ) * p.2).re} := by
  let s : Set (ℝ × ℂ) := {p : ℝ × ℂ | 0 < (1 + (p.1 : ℂ) * p.2).re}
  let fmap : ℝ × ℂ → ℝ × ℂ := fun p ↦ (p.1, 1 + (p.1 : ℂ) * p.2)
  have hfmap : ContDiff ℝ ∞ fmap := by
    dsimp only [fmap]
    simp only [← Complex.ofRealCLM_apply]
    fun_prop
  have hmaps : MapsTo fmap s {q : ℝ × ℂ | 0 < q.2.re} := fun _ hp ↦ hp
  have hmaps0 : MapsTo fmap s {q : ℝ × ℂ | q.2 ≠ 0} :=
    fun p hp ↦ ne_zero_of_re_pos (p := (p.1, 1 + (p.1 : ℂ) * p.2)) hp
  have hpoly : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ slowDiffAcPoly r p.1 p.2) s :=
    contDiffOn_slowDiffAcPoly r
  have hrem6 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ smoothLaplaceRem6 p.1 (1 + (p.1 : ℂ) * p.2)) s := by
    have h := contDiffOn_smoothLaplaceRem6.comp hfmap.contDiffOn hmaps
    dsimp only [Function.comp_def, fmap] at h
    exact h
  have hP6 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ asympPoly6 p.1 (1 + (p.1 : ℂ) * p.2)) s := by
    have h := (contDiffOn_asympPoly6 (s := {q : ℝ × ℂ | q.2 ≠ 0}) fun _ h ↦ h).comp
      hfmap.contDiffOn hmaps0
    dsimp only [Function.comp_def, fmap] at h
    exact h
  have hS4 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ scaledSigmaPoly4 r p.1 (1 + (p.1 : ℂ) * p.2)) s := by
    have h := (contDiffOn_scaledSigmaPoly4 r (s := {q : ℝ × ℂ | q.2 ≠ 0})).comp
      hfmap.contDiffOn hmaps0
    dsimp only [Function.comp_def, fmap] at h
    exact h
  have hS5 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ scaledSigmaPoly5 r p.1 (1 + (p.1 : ℂ) * p.2)) s := by
    have h := (contDiffOn_scaledSigmaPoly5 r (s := {q : ℝ × ℂ | q.2 ≠ 0})).comp
      hfmap.contDiffOn hmaps0
    dsimp only [Function.comp_def, fmap] at h
    exact h
  have ht2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ (p.1 : ℂ) ^ 2) s := by
    simp only [← Complex.ofRealCLM_apply]; fun_prop
  have ht3 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ (p.1 : ℂ) ^ 3) s := by
    simp only [← Complex.ofRealCLM_apply]; fun_prop
  have ht14 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ (p.1 : ℂ) ^ 14) s := by
    simp only [← Complex.ofRealCLM_apply]; fun_prop
  change ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ smoothSlowDiffAcPos r p.1 p.2) s
  simp only [smoothSlowDiffAcPos_def, div_eq_mul_inv]
  fun_prop

/-- Evaluation of `smoothSlowDiffAcPos` at $t = 0$. -/
theorem smoothSlowDiffAcPos_at_zero (r : ℝ) (μ : ℂ) :
    smoothSlowDiffAcPos r 0 μ = -μ * (3 * μ ^ 2 + 5) * ((r : ℂ) - 1) / 3 := by
  rw [smoothSlowDiffAcPos_def, slowDiffAcPoly_def, diffAcAsympTailDivT3_def]
  simp
  ring

private lemma hasFDerivAt_divC {f g : ℝ × ℂ → ℂ} {f' g' : (ℝ × ℂ) →L[ℝ] ℂ} {p : ℝ × ℂ}
    (hf : HasFDerivAt f f' p) (hg : HasFDerivAt g g' p) (hg0 : g p ≠ 0) :
    HasFDerivAt (fun q ↦ f q / g q) ((g p)⁻¹ • f' - (f p / g p ^ 2) • g') p := by
  have hinv : HasFDerivAt (fun q ↦ (g q)⁻¹) ((-(g p ^ 2)⁻¹) • g') p := by
    refine (((hasDerivAt_inv hg0).hasFDerivAt.restrictScalars ℝ).comp p hg).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp [ContinuousLinearMap.toSpanSingleton_apply]
    ring
  have hfun : (fun q ↦ f q / g q) = fun q ↦ f q * (g q)⁻¹ := by ext q; exact div_eq_mul_inv _ _
  rw [hfun]
  refine (hf.fun_mul hinv).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp
  ring

/-- Joint partial derivatives of `smoothSlowDiffAcPos` at $(0, \mu_0)$. -/
theorem hasFDerivAt_smoothSlowDiffAcPos_zero (r : ℝ) (μ₀ : ℂ) :
    HasFDerivAt (fun p : ℝ × ℂ ↦ smoothSlowDiffAcPos r p.1 p.2)
      (((12 * μ₀ ^ 4 * (r : ℂ) - 9 * μ₀ ^ 4 + 16 * μ₀ ^ 2 * (r : ℂ) - 6 * μ₀ ^ 2 + 5) / 3) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) +
        (-(9 * μ₀ ^ 2 + 5) * ((r : ℂ) - 1) / 3) • (ContinuousLinearMap.snd ℝ ℝ ℂ))
      (0, μ₀) := by
  let proj₁ : (ℝ × ℂ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)
  let proj₂ : (ℝ × ℂ) →L[ℝ] ℂ := ContinuousLinearMap.snd ℝ ℝ ℂ
  let wfn : ℝ × ℂ → ℂ := fun p ↦ 1 + (p.1 : ℂ) * p.2
  have hw0 : wfn (0, μ₀) = 1 := by simp [wfn]
  have hw_fderiv : HasFDerivAt wfn (μ₀ • proj₁) (0, μ₀) := by
    have hmul : HasFDerivAt (fun p : ℝ × ℂ ↦ (p.1 : ℂ) * p.2) (μ₀ • proj₁) (0, μ₀) := by
      refine ((proj₁.hasFDerivAt (x := (0, μ₀))).fun_mul
        (proj₂.hasFDerivAt (x := (0, μ₀)))).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      simp [proj₁, proj₂]
    refine ((hasFDerivAt_const (1 : ℂ) (0, μ₀)).fun_add hmul).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v; simp
  have hw_pow4 : HasFDerivAt (fun p : ℝ × ℂ ↦ wfn p ^ 4) ((4 * μ₀) • proj₁) (0, μ₀) := by
    refine (hasFDerivAt_powC hw_fderiv 4).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp [hw0, proj₁]; ring
  have hterm1 : HasFDerivAt
      (fun p : ℝ × ℂ ↦ -((r : ℂ) - wfn p) * p.2 ^ 3 / wfn p ^ 4)
      ((μ₀ ^ 4 * (4 * (r : ℂ) - 3)) • proj₁ + (-3 * μ₀ ^ 2 * ((r : ℂ) - 1)) • proj₂)
      (0, μ₀) := by
    have ha : HasFDerivAt (fun p : ℝ × ℂ ↦ -((r : ℂ) - wfn p)) (μ₀ • proj₁) (0, μ₀) := by
      refine ((hasFDerivAt_const (r : ℂ) (0, μ₀)).fun_sub hw_fderiv).fun_neg.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; simp
    have hb : HasFDerivAt (fun p : ℝ × ℂ ↦ p.2 ^ 3) ((3 * μ₀ ^ 2) • proj₂) (0, μ₀) := by
      refine (hasFDerivAt_powC (proj₂.hasFDerivAt (x := (0, μ₀))) 3).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; simp [proj₂]
    have hnum : HasFDerivAt (fun p : ℝ × ℂ ↦ -((r : ℂ) - wfn p) * p.2 ^ 3)
        ((μ₀ ^ 4) • proj₁ + (-((r : ℂ) - 1) * (3 * μ₀ ^ 2)) • proj₂) (0, μ₀) := by
      refine (ha.fun_mul hb).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      simp [proj₁, proj₂, hw0]; ring
    refine (hasFDerivAt_divC hnum hw_pow4 (by rw [hw0]; norm_num)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v; simp [proj₁, proj₂, hw0]; ring
  have hterm2 : HasFDerivAt
      (fun p : ℝ × ℂ ↦ p.2 * (81 * (r : ℂ) * wfn p ^ 2 - 232 * (r : ℂ) * wfn p +
        126 * (r : ℂ) + 95 * wfn p ^ 2 - 70 * wfn p) / (15 * wfn p ^ 6))
      (((16 * μ₀ ^ 2 * (r : ℂ) - 6 * μ₀ ^ 2) / 3) • proj₁ +
        ((-5 * ((r : ℂ) - 1)) / 3) • proj₂) (0, μ₀) := by
    let numfn : ℝ × ℂ → ℂ := fun p ↦ p.2 * (81 * (r : ℂ) * wfn p ^ 2 - 232 * (r : ℂ) * wfn p +
      126 * (r : ℂ) + 95 * wfn p ^ 2 - 70 * wfn p)
    have hw2 : HasFDerivAt (fun p : ℝ × ℂ ↦ wfn p ^ 2) ((2 * μ₀) • proj₁) (0, μ₀) := by
      refine (hasFDerivAt_powC hw_fderiv 2).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; simp [hw0, proj₁]; ring
    have hpoly : HasFDerivAt
        (fun p : ℝ × ℂ ↦ 81 * (r : ℂ) * wfn p ^ 2 - 232 * (r : ℂ) * wfn p +
          126 * (r : ℂ) + 95 * wfn p ^ 2 - 70 * wfn p)
        (((162 * (r : ℂ) - 232 * (r : ℂ) + 120) * μ₀) • proj₁) (0, μ₀) := by
      have ha := (hw2.const_mul (81 * (r : ℂ))).fun_sub (hw_fderiv.const_mul (232 * (r : ℂ)))
      have hb := ((ha.fun_add (hasFDerivAt_const (126 * (r : ℂ)) (0, μ₀))).fun_add
        (hw2.const_mul 95)).fun_sub (hw_fderiv.const_mul 70)
      refine hb.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; simp [proj₁]; ring
    have hnum : HasFDerivAt numfn
        ((μ₀ * ((162 * (r : ℂ) - 232 * (r : ℂ) + 120) * μ₀)) • proj₁ +
          (-25 * ((r : ℂ) - 1)) • proj₂) (0, μ₀) := by
      refine ((proj₂.hasFDerivAt (x := (0, μ₀))).fun_mul hpoly).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; simp [proj₁, proj₂, hw0]; ring
    have hden : HasFDerivAt (fun p : ℝ × ℂ ↦ 15 * wfn p ^ 6) ((90 * μ₀) • proj₁) (0, μ₀) := by
      refine ((hasFDerivAt_powC hw_fderiv 6).const_mul 15).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v; simp [hw0, proj₁]; ring
    refine (hasFDerivAt_divC hnum hden (by rw [hw0]; norm_num)).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    dsimp only [numfn]
    simp [proj₁, proj₂, hw0]; ring
  have hwfn_contDiff : ContDiffAt ℝ ∞ wfn (0, μ₀) :=
    contDiffAt_const.add
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)).contDiff.contDiffAt.mul
        contDiffAt_snd)
  let fmap : ℝ × ℂ → ℝ × ℂ := fun p ↦ (p.1, wfn p)
  have hfmap : ContDiffAt ℝ ∞ fmap (0, μ₀) := contDiffAt_fst.prodMk hwfn_contDiff
  have hwne : (0, wfn (0, μ₀)) ∈ {q : ℝ × ℂ | q.2 ≠ 0} := by simp [hw0]
  have htail_t1 : HasFDerivAt
      (fun p : ℝ × ℂ ↦ diffAcAsympTailDivT3 r p.1 (wfn p)) ((5 / 3 : ℂ) • proj₁) (0, μ₀) := by
    let fac : ℝ × ℂ → ℂ := fun p ↦ (765 * (r : ℂ) * wfn p ^ 3 -
      2919 * (r : ℂ) * wfn p ^ 2 + 3333 * (r : ℂ) * wfn p - 1179 * (r : ℂ) +
      495 * wfn p ^ 3 - 955 * wfn p ^ 2 + 435 * wfn p) / (15 * wfn p ^ 8)
    have hfac0 : fac (0, μ₀) = -(5 / 3 : ℂ) := by dsimp only [fac]; rw [hw0]; ring
    have hw_diff : DifferentiableAt ℝ wfn (0, μ₀) := hwfn_contDiff.differentiableAt (by simp)
    have hfac_diff : DifferentiableAt ℝ fac (0, μ₀) := by
      dsimp only [fac]
      simp only [div_eq_mul_inv]
      fun_prop (disch := simp [hw0])
    have hlin : HasFDerivAt (fun p : ℝ × ℂ ↦ -(p.1 : ℂ) * fac p) ((5 / 3 : ℂ) • proj₁) (0, μ₀) := by
      have hprod := (proj₁.hasFDerivAt (x := (0, μ₀))).fun_neg.fun_mul hfac_diff.hasFDerivAt
      refine hprod.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      simp [proj₁, hfac0]
    let rem : ℝ × ℂ → ℂ := fun p ↦
      -(p.1 : ℂ) * (861 * (r : ℂ) * wfn p ^ 3 - 1787 * (r : ℂ) * wfn p ^ 2 +
        1253 * (r : ℂ) * wfn p - 327 * (r : ℂ) - 510 * wfn p ^ 3 + 1010 * wfn p ^ 2 -
        472 * wfn p) / (2 * wfn p ^ 10) -
      (p.1 : ℂ) ^ 3 * (2457 * (r : ℂ) * wfn p ^ 3 - 6565 * (r : ℂ) * wfn p ^ 2 +
        6304 * (r : ℂ) * wfn p - 2196 * (r : ℂ) + 1645 * wfn p ^ 3 - 3252 * wfn p ^ 2 +
        1345 * wfn p) / (2 * wfn p ^ 12) -
      (p.1 : ℂ) ^ 5 * (10716 * (r : ℂ) * wfn p ^ 2 - 17772 * (r : ℂ) * wfn p +
        7056 * (r : ℂ) - 3465 * wfn p ^ 3 + 6580 * wfn p ^ 2 - 3660 * wfn p) /
        (2 * wfn p ^ 14) +
      (p.1 : ℂ) ^ 7 * 30 * (721 * (r : ℂ) * wfn p ^ 2 - 1246 * (r : ℂ) * wfn p +
        525 * (r : ℂ) + 257 * wfn p ^ 2 - 196 * wfn p) / wfn p ^ 16 -
      (p.1 : ℂ) ^ 9 * 210 * (503 * (r : ℂ) * wfn p ^ 2 - 881 * (r : ℂ) * wfn p +
        378 * (r : ℂ) + 153 * wfn p ^ 2 - 125 * wfn p) / wfn p ^ 18 +
      (p.1 : ℂ) ^ 11 * 210 * (2331 * (r : ℂ) * wfn p ^ 2 - 4032 * (r : ℂ) * wfn p +
        1701 * (r : ℂ) + 755 * wfn p ^ 2 - 630 * wfn p) / wfn p ^ 20 -
      (p.1 : ℂ) ^ 13 * 66150 * (9 * (r : ℂ) * wfn p - 9 * (r : ℂ) + 11 * wfn p - 9) /
        wfn p ^ 21 +
      (p.1 : ℂ) ^ 15 * 595350 / wfn p ^ 22
    have hrem_diff : DifferentiableAt ℝ rem (0, μ₀) := by
      dsimp only [rem]
      simp only [div_eq_mul_inv, ← Complex.ofRealCLM_apply]
      fun_prop (disch := simp [hw0])
    have heq_t : (fun p : ℝ × ℂ ↦ diffAcAsympTailDivT3 r p.1 (wfn p)) = fun p : ℝ × ℂ ↦
        (-(p.1 : ℂ) * fac p) + (p.1 : ℂ) ^ 2 * rem p := by
      ext p
      rw [diffAcAsympTailDivT3_def]
      dsimp only [fac, rem]
      ring
    rw [heq_t]
    simpa only [add_zero] using hlin.fun_add (hasFDerivAt_fst_pow_mul le_rfl rfl hrem_diff)
  let remSlow : ℝ × ℂ → ℂ := fun p ↦
    smoothLaplaceRem6 p.1 (wfn p) * (scaledSigmaPoly4 r p.1 (wfn p) +
      scaledSigmaPoly5 r p.1 (wfn p) * (2 * asympPoly6 p.1 (wfn p) * (p.1 : ℂ) ^ 2 +
        (p.1 : ℂ) ^ 14 * smoothLaplaceRem6 p.1 (wfn p))) / 30
  have hslow_rem : DifferentiableAt ℝ remSlow (0, μ₀) := by
    dsimp only [remSlow]
    have hrem6 := ((contDiffOn_smoothLaplaceRem6.contDiffAt
      (isOpen_re_pos.mem_nhds (by dsimp only [fmap]; rw [hw0]; simp))).comp (0, μ₀)
        hfmap).differentiableAt (by simp)
    have hS4 := (((contDiffOn_scaledSigmaPoly4 r (s := {q : ℝ × ℂ | q.2 ≠ 0})).contDiffAt
      ((isOpen_ne.preimage continuous_snd).mem_nhds hwne)).comp (0, μ₀) hfmap).differentiableAt
      (by simp)
    have hS5 := (((contDiffOn_scaledSigmaPoly5 r (s := {q : ℝ × ℂ | q.2 ≠ 0})).contDiffAt
      ((isOpen_ne.preimage continuous_snd).mem_nhds hwne)).comp (0, μ₀) hfmap).differentiableAt
      (by simp)
    have hP6 := (((contDiffOn_asympPoly6 (s := {q : ℝ × ℂ | q.2 ≠ 0}) fun _ h ↦ h).contDiffAt
      ((isOpen_ne.preimage continuous_snd).mem_nhds hwne)).comp (0, μ₀) hfmap).differentiableAt
      (by simp)
    simp only [div_eq_mul_inv, ← Complex.ofRealCLM_apply]
    fun_prop
  have heq_slow : (fun p : ℝ × ℂ ↦ smoothSlowDiffAcPos r p.1 p.2) = fun p : ℝ × ℂ ↦
      (-((r : ℂ) - wfn p) * p.2 ^ 3 / wfn p ^ 4 +
        p.2 * (81 * (r : ℂ) * wfn p ^ 2 - 232 * (r : ℂ) * wfn p + 126 * (r : ℂ) +
          95 * wfn p ^ 2 - 70 * wfn p) / (15 * wfn p ^ 6) +
        diffAcAsympTailDivT3 r p.1 (wfn p)) + (p.1 : ℂ) ^ 3 * remSlow p := by
    ext p
    rw [smoothSlowDiffAcPos_def, slowDiffAcPoly_def]
    dsimp only [remSlow]
    ring
  rw [heq_slow]
  refine (((hterm1.fun_add hterm2).fun_add htail_t1).fun_add
    (hasFDerivAt_fst_pow_mul (by decide) rfl hslow_rem)).congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp [proj₁, proj₂]
  ring

end Papers.arxiv_2305_06612

end
