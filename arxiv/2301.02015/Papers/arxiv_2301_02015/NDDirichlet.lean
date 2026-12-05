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

public import Papers.arxiv_2301_02015.NDBase

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2301_02015.DirichletKernel
import Papers.arxiv_2301_02015.LogAndDirichletLimits
import Papers.arxiv_2301_02015.OscillatoryIntegrals
import Papers.arxiv_2301_02015.RadialIntegrability
import Papers.arxiv_2301_02015.SpectralBounds
import Papers.arxiv_2301_02015.SpectralBridge

/-!
# Negative Dependence Dirichlet Factorizations, Axis Limits, and Rescaling Tools

Formalizes 1D Dirichlet covariance factorizations, axis oscillatory limits (`\eqref{Jsub2}`,
`\eqref{Jsub6}`), uniform Dirichlet $L^2$ bounds, rescaling identities on $\Pi^2$, and
measurability/continuity lemmas for `ndWeight` under `AssumptionFND` in Donatas Surgailis,
*Scaling transition for singular linear random fields on $\mathbb{Z}^2$: spectral approach*
(`arXiv:2301.02015`).

## Main declarations
- `integral_Icc_dirichlet_mul_conj_im_eq_zero`, `scaledCov_prod_one_left`,
  `scaledCov_prod_one_right`, `scaledCov_eq_add_of_eq_on_piBox`.
- `tendsto_dirichlet_one_scaled`, `tendsto_dirichlet_rpow_axis`, `tendsto_dirichlet_gt_one_axis`.
- `integral_norm_dirichletSum_sq_le`, `integral_norm_dirichletSum_sq_mul_rpow_le`,
  `integral_norm_dirichletSum_sq_mul_abs_le`, `norm_pair_dirichlet_le`.
- `scaledCov_abs_le_integral_piBox`, `abs_scaledCov_le_half_add`,
  `integral_piBox_dirichlet_rescale`, `integral_piBox_dirichlet_rescale_fst`,
  `integral_piBox_dirichlet_rescale_snd`.
- `integrableOn_f_fst_Icc`, `integrableOn_f_snd_Icc`, `integrableOn_f_fst_piBox`,
  `integrableOn_f_snd_piBox`, `aestronglyMeasurable_ndWeight_piBox`,
  `aestronglyMeasurable_ndWeight_rescaled`, `aestronglyMeasurable_ndWeight_fst_rescaled`,
  `aestronglyMeasurable_ndWeight_snd_rescaled`, `tendsto_ndWeight_fst_fixed`.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: Section 4 (`\eqref{Jsub1}`,
  `\eqref{Jsub2}`, `\eqref{Jsub6}`, `\eqref{kappa3}`, `\eqref{kappa4}`, `\eqref{kappa44}`).
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate

/-! ### 1. Dirichlet Factorizations and 1D Axis Limits -/

/-- Odd symmetry cancels the imaginary part of $D_n(u) \overline{D_m(u)}$ on $[-\pi, \pi]$. -/
theorem integral_Icc_dirichlet_mul_conj_im_eq_zero (n m : ℕ) :
    ∫ u in Set.Icc (-Real.pi) Real.pi,
      (dirichletSum n u * starRingEnd ℂ (dirichletSum m u)).im = 0 := by
  let h : ℝ → ℝ := fun u ↦ (dirichletSum n u * starRingEnd ℂ (dirichletSum m u)).im
  have hodd : ∀ u : ℝ, h (-u) = -h u := fun u ↦ by
    dsimp only [h]
    rw [← dirichletSum_conj n u, ← dirichletSum_conj m u]
    have hconj : starRingEnd ℂ (dirichletSum n u) *
          starRingEnd ℂ (starRingEnd ℂ (dirichletSum m u)) =
        starRingEnd ℂ (dirichletSum n u * starRingEnd ℂ (dirichletSum m u)) := by
      rw [map_mul]
    rw [hconj, Complex.conj_im]
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Icc (-Real.pi) Real.pi =
      Set.Icc (-Real.pi) Real.pi := by
    ext u; simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hcomp := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding h (Set.Icc (-Real.pi) Real.pi)
  rw [hpre] at hcomp
  change ∫ u in Set.Icc (-Real.pi) Real.pi, h (-u) =
    ∫ u in Set.Icc (-Real.pi) Real.pi, h u at hcomp
  have hneg : ∫ u in Set.Icc (-Real.pi) Real.pi, h (-u) =
      -∫ u in Set.Icc (-Real.pi) Real.pi, h u := by
    simp_rw [hodd, integral_neg]
  change ∫ u in Set.Icc (-Real.pi) Real.pi, h u = 0
  linarith

/-- Factorization of `scaledCov` when the spectral weight depends only on $u_1$. -/
theorem scaledCov_prod_one_left {h₁ : ℝ → ℝ}
    (hh₁ : IntegrableOn h₁ (Set.Icc (-Real.pi) Real.pi) volume)
    (d : ℝ → ℝ → ℝ) (lam gamma : ℝ) (x y : PosQuad) :
    scaledCov (fun u ↦ h₁ u.1) d lam gamma x y =
      (d lam gamma) ^ (-2 : ℤ) *
        ((∫ u₁ in Set.Icc (-Real.pi) Real.pi,
          (dirichletSum ⌊lam * x.1.1⌋.toNat u₁ *
            starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat u₁)).re * h₁ u₁) *
         (∫ u₂ in Set.Icc (-Real.pi) Real.pi,
          (dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u₂ *
            starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u₂)).re)) := by
  rw [scaledCov_def]
  congr 1
  let n₁ := ⌊lam * x.1.1⌋.toNat
  let m₁ := ⌊lam * y.1.1⌋.toNat
  let n₂ := ⌊lam ^ gamma * x.1.2⌋.toNat
  let m₂ := ⌊lam ^ gamma * y.1.2⌋.toNat
  let A : ℝ → ℂ := fun u₁ ↦ dirichletSum n₁ u₁ * starRingEnd ℂ (dirichletSum m₁ u₁)
  let B : ℝ → ℂ := fun u₂ ↦ dirichletSum n₂ u₂ * starRingEnd ℂ (dirichletSum m₂ u₂)
  have hcontA : Continuous A := by
    have : A = fun u₁ : ℝ ↦
        (∑ t ∈ Finset.Icc (1 : ℤ) n₁, Complex.exp (Complex.I * (t : ℂ) * (u₁ : ℂ))) *
        starRingEnd ℂ
          (∑ t ∈ Finset.Icc (1 : ℤ) m₁, Complex.exp (Complex.I * (t : ℂ) * (u₁ : ℂ))) := by
      ext u₁; simp only [A, dirichletSum_def]
    rw [this]; fun_prop
  have hcontB : Continuous B := by
    have : B = fun u₂ : ℝ ↦
        (∑ t ∈ Finset.Icc (1 : ℤ) n₂, Complex.exp (Complex.I * (t : ℂ) * (u₂ : ℂ))) *
        starRingEnd ℂ
          (∑ t ∈ Finset.Icc (1 : ℤ) m₂, Complex.exp (Complex.I * (t : ℂ) * (u₂ : ℂ))) := by
      ext u₂; simp only [B, dirichletSum_def]
    rw [this]; fun_prop
  have hbdA : ∀ u₁ : ℝ, ‖A u₁‖ ≤ (n₁ : ℝ) * (m₁ : ℝ) := fun u₁ ↦ by
    refine (norm_mul_le _ _).trans ?_
    rw [RCLike.norm_conj]
    exact mul_le_mul (norm_dirichletSum_le_nat _ _) (norm_dirichletSum_le_nat _ _)
      (norm_nonneg _) (Nat.cast_nonneg _)
  have hi_re1 : IntegrableOn (fun u₁ ↦ (A u₁).re * h₁ u₁)
      (Set.Icc (-Real.pi) Real.pi) volume :=
    hh₁.bdd_mul (Complex.continuous_re.comp hcontA).aestronglyMeasurable
      (.of_forall fun u₁ ↦ by
        rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hbdA u₁))
  have hi_im1 : IntegrableOn (fun u₁ ↦ (A u₁).im * h₁ u₁)
      (Set.Icc (-Real.pi) Real.pi) volume :=
    hh₁.bdd_mul (Complex.continuous_im.comp hcontA).aestronglyMeasurable
      (.of_forall fun u₁ ↦ by
        rw [Real.norm_eq_abs]; exact (Complex.abs_im_le_norm _).trans (hbdA u₁))
  have hi_re2 : IntegrableOn (fun u₂ ↦ (B u₂).re) (Set.Icc (-Real.pi) Real.pi) volume :=
    (Complex.continuous_re.comp hcontB).continuousOn.integrableOn_Icc
  have hi_im2 : IntegrableOn (fun u₂ ↦ (B u₂).im) (Set.Icc (-Real.pi) Real.pi) volume :=
    (Complex.continuous_im.comp hcontB).continuousOn.integrableOn_Icc
  have hsplit : (fun u : ℝ × ℝ ↦
      (dirichletSum n₁ u.1 * starRingEnd ℂ (dirichletSum m₁ u.1) *
        dirichletSum n₂ u.2 * starRingEnd ℂ (dirichletSum m₂ u.2) * (h₁ u.1 : ℂ)).re) =
      fun u : ℝ × ℝ ↦
        ((A u.1).re * h₁ u.1) * (B u.2).re - ((A u.1).im * h₁ u.1) * (B u.2).im := by
    ext u
    have hmul : dirichletSum n₁ u.1 * starRingEnd ℂ (dirichletSum m₁ u.1) *
        dirichletSum n₂ u.2 * starRingEnd ℂ (dirichletSum m₂ u.2) = A u.1 * B u.2 := by
      dsimp only [A, B]; ring
    rw [hmul, mul_comm (A u.1 * B u.2), Complex.re_ofReal_mul, Complex.mul_re]
    ring
  rw [hsplit, piBox_def, Measure.volume_eq_prod,
    integral_sub (by rw [← Measure.prod_restrict]; exact hi_re1.mul_prod hi_re2)
      (by rw [← Measure.prod_restrict]; exact hi_im1.mul_prod hi_im2),
    setIntegral_prod_mul (fun u₁ ↦ (A u₁).re * h₁ u₁) (fun u₂ ↦ (B u₂).re) _ _,
    setIntegral_prod_mul (fun u₁ ↦ (A u₁).im * h₁ u₁) (fun u₂ ↦ (B u₂).im) _ _,
    integral_Icc_dirichlet_mul_conj_im_eq_zero n₂ m₂, mul_zero, sub_zero]

/-- Factorization of `scaledCov` when the spectral weight depends only on $u_2$. -/
theorem scaledCov_prod_one_right {h₂ : ℝ → ℝ}
    (hh₂ : IntegrableOn h₂ (Set.Icc (-Real.pi) Real.pi) volume)
    (d : ℝ → ℝ → ℝ) (lam gamma : ℝ) (x y : PosQuad) :
    scaledCov (fun u ↦ h₂ u.2) d lam gamma x y =
      (d lam gamma) ^ (-2 : ℤ) *
        ((∫ u₁ in Set.Icc (-Real.pi) Real.pi,
          (dirichletSum ⌊lam * x.1.1⌋.toNat u₁ *
            starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat u₁)).re) *
         (∫ u₂ in Set.Icc (-Real.pi) Real.pi,
          (dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u₂ *
            starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u₂)).re * h₂ u₂)) := by
  rw [scaledCov_def]
  congr 1
  let n₁ := ⌊lam * x.1.1⌋.toNat
  let m₁ := ⌊lam * y.1.1⌋.toNat
  let n₂ := ⌊lam ^ gamma * x.1.2⌋.toNat
  let m₂ := ⌊lam ^ gamma * y.1.2⌋.toNat
  let A : ℝ → ℂ := fun u₁ ↦ dirichletSum n₁ u₁ * starRingEnd ℂ (dirichletSum m₁ u₁)
  let B : ℝ → ℂ := fun u₂ ↦ dirichletSum n₂ u₂ * starRingEnd ℂ (dirichletSum m₂ u₂)
  have hcontA : Continuous A := by
    have : A = fun u₁ : ℝ ↦
        (∑ t ∈ Finset.Icc (1 : ℤ) n₁, Complex.exp (Complex.I * (t : ℂ) * (u₁ : ℂ))) *
        starRingEnd ℂ
          (∑ t ∈ Finset.Icc (1 : ℤ) m₁, Complex.exp (Complex.I * (t : ℂ) * (u₁ : ℂ))) := by
      ext u₁; simp only [A, dirichletSum_def]
    rw [this]; fun_prop
  have hcontB : Continuous B := by
    have : B = fun u₂ : ℝ ↦
        (∑ t ∈ Finset.Icc (1 : ℤ) n₂, Complex.exp (Complex.I * (t : ℂ) * (u₂ : ℂ))) *
        starRingEnd ℂ
          (∑ t ∈ Finset.Icc (1 : ℤ) m₂, Complex.exp (Complex.I * (t : ℂ) * (u₂ : ℂ))) := by
      ext u₂; simp only [B, dirichletSum_def]
    rw [this]; fun_prop
  have hbdB : ∀ u₂ : ℝ, ‖B u₂‖ ≤ (n₂ : ℝ) * (m₂ : ℝ) := fun u₂ ↦ by
    refine (norm_mul_le _ _).trans ?_
    rw [RCLike.norm_conj]
    exact mul_le_mul (norm_dirichletSum_le_nat _ _) (norm_dirichletSum_le_nat _ _)
      (norm_nonneg _) (Nat.cast_nonneg _)
  have hi_re1 : IntegrableOn (fun u₁ ↦ (A u₁).re) (Set.Icc (-Real.pi) Real.pi) volume :=
    (Complex.continuous_re.comp hcontA).continuousOn.integrableOn_Icc
  have hi_im1 : IntegrableOn (fun u₁ ↦ (A u₁).im) (Set.Icc (-Real.pi) Real.pi) volume :=
    (Complex.continuous_im.comp hcontA).continuousOn.integrableOn_Icc
  have hi_re2 : IntegrableOn (fun u₂ ↦ (B u₂).re * h₂ u₂)
      (Set.Icc (-Real.pi) Real.pi) volume :=
    hh₂.bdd_mul (Complex.continuous_re.comp hcontB).aestronglyMeasurable
      (.of_forall fun u₂ ↦ by
        rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hbdB u₂))
  have hi_im2 : IntegrableOn (fun u₂ ↦ (B u₂).im * h₂ u₂)
      (Set.Icc (-Real.pi) Real.pi) volume :=
    hh₂.bdd_mul (Complex.continuous_im.comp hcontB).aestronglyMeasurable
      (.of_forall fun u₂ ↦ by
        rw [Real.norm_eq_abs]; exact (Complex.abs_im_le_norm _).trans (hbdB u₂))
  have hsplit : (fun u : ℝ × ℝ ↦
      (dirichletSum n₁ u.1 * starRingEnd ℂ (dirichletSum m₁ u.1) *
        dirichletSum n₂ u.2 * starRingEnd ℂ (dirichletSum m₂ u.2) * (h₂ u.2 : ℂ)).re) =
      fun u : ℝ × ℝ ↦
        (A u.1).re * ((B u.2).re * h₂ u.2) - (A u.1).im * ((B u.2).im * h₂ u.2) := by
    ext u
    have hmul : dirichletSum n₁ u.1 * starRingEnd ℂ (dirichletSum m₁ u.1) *
        dirichletSum n₂ u.2 * starRingEnd ℂ (dirichletSum m₂ u.2) = A u.1 * B u.2 := by
      dsimp only [A, B]; ring
    rw [hmul, mul_comm (A u.1 * B u.2), Complex.re_ofReal_mul, Complex.mul_re]
    ring
  rw [hsplit, piBox_def, Measure.volume_eq_prod,
    integral_sub (by rw [← Measure.prod_restrict]; exact hi_re1.mul_prod hi_re2)
      (by rw [← Measure.prod_restrict]; exact hi_im1.mul_prod hi_im2),
    setIntegral_prod_mul (fun u₁ ↦ (A u₁).re) (fun u₂ ↦ (B u₂).re * h₂ u₂) _ _,
    setIntegral_prod_mul (fun u₁ ↦ (A u₁).im) (fun u₂ ↦ (B u₂).im * h₂ u₂) _ _,
    integral_Icc_dirichlet_mul_conj_im_eq_zero n₁ m₁, zero_mul, sub_zero]

/-- Squared Dirichlet pair bound on `[-\lambda^\beta \pi, \lambda^\beta \pi]`. -/
theorem norm_pair_dirichlet_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ C > 0, ∀ {beta lam u : ℝ}, 0 < beta → max 1 (max (2 / x) (2 / y)) ≤ lam ^ beta →
      |u| ≤ lam ^ beta * Real.pi →
      ‖((lam ^ beta : ℝ) : ℂ)⁻¹ *
          dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta)‖ *
        ‖((lam ^ beta : ℝ) : ℂ)⁻¹ *
          dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ beta)‖ ≤
        C * (1 + u ^ 2)⁻¹ := by
  obtain ⟨Cx, _, hbx⟩ := norm_dirichlet_pair_le hx
  obtain ⟨Cy, _, hby⟩ := norm_dirichlet_pair_le hy
  refine ⟨(Cx + Cy) / 2, by positivity, fun {beta lam u} hbeta hlam hu ↦ ?_⟩
  have ha := hbx hbeta (le_trans (max_le (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_max_right _ _))) hlam) hu
  have hb := hby hbeta (le_trans (max_le (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hlam) hu
  rw [Complex.normSq_eq_norm_sq] at ha hb
  have ham : ‖((lam ^ beta : ℝ) : ℂ)⁻¹ *
        dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta)‖ *
      ‖((lam ^ beta : ℝ) : ℂ)⁻¹ *
        dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ beta)‖ ≤
      (‖((lam ^ beta : ℝ) : ℂ)⁻¹ *
          dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta)‖ ^ 2 +
       ‖((lam ^ beta : ℝ) : ℂ)⁻¹ *
          dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ beta)‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖((lam ^ beta : ℝ) : ℂ)⁻¹ *
        dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta)‖ -
      ‖((lam ^ beta : ℝ) : ℂ)⁻¹ *
        dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ beta)‖)]
  exact ham.trans (by
    linarith [show (Cx / (1 + u ^ 2) + Cy / (1 + u ^ 2)) / 2 =
      (Cx + Cy) / 2 * (1 + u ^ 2)⁻¹ by ring])

/-- 1D unweighted Dirichlet scaling limit giving $(2\pi) r_{1/2}(x, y)$. -/
theorem tendsto_dirichlet_one_scaled {beta x y : ℝ} (hbeta : 0 < beta) (hx : 0 < x)
    (hy : 0 < y) :
    Tendsto (fun lam : ℝ ↦ (lam ^ beta)⁻¹ * ∫ v in Set.Icc (-Real.pi) Real.pi,
      (dirichletSum ⌊lam ^ beta * x⌋.toNat v *
        starRingEnd ℂ (dirichletSum ⌊lam ^ beta * y⌋.toNat v)).re)
      atTop (𝓝 ((2 * Real.pi) * fbsKernel1D (1 / 2) x y)) := by
  obtain ⟨C, _, hbd⟩ := norm_pair_dirichlet_le hx hy
  let F : ℝ → ℝ → ℝ := fun lam u ↦
    (Set.Icc (-lam ^ beta * Real.pi) (lam ^ beta * Real.pi)).indicator
      (fun u ↦ (((lam ^ beta : ℝ) : ℂ)⁻¹ *
          dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta) *
        starRingEnd ℂ (((lam ^ beta : ℝ) : ℂ)⁻¹ *
          dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ beta))).re) u
  have hmeas : ∀ᶠ lam in atTop, AEStronglyMeasurable (F lam) volume := by
    refine .of_forall fun lam ↦ Measurable.aestronglyMeasurable ?_
    refine (Complex.continuous_re.measurable.comp ?_).indicator measurableSet_Icc
    have h1 : Measurable fun u : ℝ ↦
        ((lam ^ beta : ℝ) : ℂ)⁻¹ *
          dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta) := by
      simp_rw [dirichletSum_def]; fun_prop
    have h2 : Measurable fun u : ℝ ↦
        starRingEnd ℂ (((lam ^ beta : ℝ) : ℂ)⁻¹ *
          dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ beta)) := by
      simp_rw [dirichletSum_def]; fun_prop
    exact h1.mul h2
  let bound : ℝ → ℝ := fun u ↦ C * (1 + u ^ 2)⁻¹
  have hbound_int : Integrable bound volume := integrable_inv_one_add_sq.const_mul _
  have hbound : ∀ᶠ lam in atTop, ∀ᵐ u ∂volume, ‖F lam u‖ ≤ bound u := by
    filter_upwards [(tendsto_rpow_atTop hbeta).eventually
      (eventually_ge_atTop (max 1 (max (2 / x) (2 / y))))] with lam hlam
    refine .of_forall fun u ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases hu : u ∈ Set.Icc (-lam ^ beta * Real.pi) (lam ^ beta * Real.pi)
    · dsimp only [F]; rw [Set.indicator_of_mem hu]
      have hubd : |u| ≤ lam ^ beta * Real.pi := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
      calc |(_ : ℂ).re| ≤ ‖_‖ := Complex.abs_re_le_norm _
        _ = ‖((lam ^ beta : ℝ) : ℂ)⁻¹ *
              dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta)‖ *
            ‖((lam ^ beta : ℝ) : ℂ)⁻¹ *
              dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ beta)‖ := by
            rw [norm_mul, RCLike.norm_conj]
        _ ≤ bound u := hbd hbeta hlam hubd
    · dsimp only [F]; rw [Set.indicator_of_notMem hu, abs_zero]
      dsimp only [bound]; positivity
  have hlim : ∀ᵐ u ∂volume,
      Tendsto (fun lam ↦ F lam u) atTop (𝓝 ((pairKernel1D x y u).re)) := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u hu0
    have hev_mem : ∀ᶠ lam in atTop,
        u ∈ Set.Icc (-lam ^ beta * Real.pi) (lam ^ beta * Real.pi) := by
      filter_upwards [(tendsto_rpow_atTop hbeta).eventually
        (eventually_ge_atTop (|u| / Real.pi))] with lam hlam
      have hle : |u| ≤ lam ^ beta * Real.pi := (div_le_iff₀ Real.pi_pos).mp hlam
      exact ⟨by linarith [(abs_le.mp hle).1], (abs_le.mp hle).2⟩
    have hc := (Complex.continuous_re.tendsto _).comp
      (tendsto_dirichlet_pair_complex hbeta hx hy hu0)
    refine hc.congr' ?_
    filter_upwards [hev_mem] with lam hmem
    simp only [F, Set.indicator_of_mem hmem, Function.comp_apply]
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hmeas hbound hbound_int hlim
  have hlim_val :
      ∫ u : ℝ, (pairKernel1D x y u).re = (2 * Real.pi) * fbsKernel1D (1 / 2) x y := by
    have heq : ∫ u : ℝ, (pairKernel1D x y u).re =
        ∫ u : ℝ, (((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) *
          (1 - Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)))) / ((u : ℂ) ^ 2)).re := by
      refine integral_congr_ae (.of_forall fun u ↦ ?_); dsimp only; rw [pairKernel1D_def]
    rw [heq, integral_one_sub_exp_pair hx hy,
      fbsKernel1D_of_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0),
      show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one, Real.rpow_one,
      abs_of_pos hx, abs_of_pos hy]
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  rw [hlim_val] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hlb : 0 < lam ^ beta := Real.rpow_pos_of_pos hlam beta
  rw [integral_indicator measurableSet_Icc,
    ← integral_Icc_pi_rescale hlb (fun v ↦
      (((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * x⌋.toNat v *
        starRingEnd ℂ (((lam ^ beta : ℝ) : ℂ)⁻¹ *
          dirichletSum ⌊lam ^ beta * y⌋.toNat v)).re)]
  have hfac : ∀ v : ℝ,
      (((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * x⌋.toNat v *
        starRingEnd ℂ (((lam ^ beta : ℝ) : ℂ)⁻¹ *
          dirichletSum ⌊lam ^ beta * y⌋.toNat v)).re =
      (lam ^ beta) ^ (-2 : ℤ) *
        (dirichletSum ⌊lam ^ beta * x⌋.toNat v *
          starRingEnd ℂ (dirichletSum ⌊lam ^ beta * y⌋.toNat v)).re := fun v ↦ by
    have hlamC : ((lam ^ beta : ℝ) : ℂ)⁻¹ * ((lam ^ beta : ℝ) : ℂ)⁻¹ =
        (((lam ^ beta) ^ (-2 : ℤ) : ℝ) : ℂ) := by
      push_cast; rw [zpow_neg, zpow_two, mul_inv]
    rw [map_mul, map_inv₀, Complex.conj_ofReal]
    calc (((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * x⌋.toNat v *
          (((lam ^ beta : ℝ) : ℂ)⁻¹ *
            starRingEnd ℂ (dirichletSum ⌊lam ^ beta * y⌋.toNat v))).re
        = ((((lam ^ beta) ^ (-2 : ℤ) : ℝ) : ℂ) *
            (dirichletSum ⌊lam ^ beta * x⌋.toNat v *
              starRingEnd ℂ (dirichletSum ⌊lam ^ beta * y⌋.toNat v))).re := by
          congr 1; rw [← hlamC]; ring
      _ = (lam ^ beta) ^ (-2 : ℤ) * _ := Complex.re_ofReal_mul _ _
  simp_rw [hfac, integral_const_mul]
  rw [zpow_neg, zpow_two, ← mul_assoc]
  field_simp [hlb.ne']

/-- 1D power-weighted Dirichlet axis limit when $\upsilon_1 < 1$. -/
theorem tendsto_dirichlet_rpow_axis {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (hv₁ : v₁ < 1) {beta x y : ℝ}
    (hbeta : 0 < beta) (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun lam : ℝ ↦ (lam ^ beta) ^ (v₁ - 1) * ∫ v in Set.Icc (-Real.pi) Real.pi,
      (dirichletSum ⌊lam ^ beta * x⌋.toNat v *
        starRingEnd ℂ (dirichletSum ⌊lam ^ beta * y⌋.toNat v)).re * f (v, 0))
      atTop (𝓝 (L (1, 0) * fbmSpectralConst ((1 - v₁) / 2) *
        fbsKernel1D ((1 - v₁) / 2) x y)) := by
  obtain ⟨M_W, _, hW_bd⟩ := ndWeight_bdd hF
  obtain ⟨C, _, hbd⟩ := norm_pair_dirichlet_le hx hy
  let F : ℝ → ℝ → ℝ := fun lam u ↦
    (Set.Icc (-lam ^ beta * Real.pi) (lam ^ beta * Real.pi)).indicator
      (fun u ↦ (((lam ^ beta : ℝ) : ℂ)⁻¹ *
          dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta) *
        starRingEnd ℂ (((lam ^ beta : ℝ) : ℂ)⁻¹ *
          dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ beta))).re *
        ((lam ^ beta) ^ v₁ * f (u / lam ^ beta, 0))) u
  have hcont_f1 : ContinuousOn (fun v : ℝ ↦ f (v, 0)) (Set.Icc (-Real.pi) Real.pi) :=
    hF.cont_f.comp (continuous_id.prodMk continuous_const).continuousOn fun v hv ↦
      mem_piBox_iff.mpr ⟨hv, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  have hmeas : ∀ᶠ lam in atTop, AEStronglyMeasurable (F lam) volume := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hlb : 0 < lam ^ beta := Real.rpow_pos_of_pos hlam beta
    have hf1_sub : ContinuousOn (fun u : ℝ ↦ (lam ^ beta) ^ v₁ * f (u / lam ^ beta, 0))
        (Set.Icc (-lam ^ beta * Real.pi) (lam ^ beta * Real.pi)) :=
      continuousOn_const.mul (hcont_f1.comp (continuous_id.div_const (lam ^ beta)).continuousOn
        fun u hu ↦ abs_le.mp (by
          rw [abs_div, abs_of_pos hlb, div_le_iff₀ hlb]
          exact (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩).trans_eq (mul_comm _ _)))
    have hD_cont : Continuous fun u : ℝ ↦
        (((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta) *
          starRingEnd ℂ (((lam ^ beta : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ beta))).re := by
      simp_rw [dirichletSum_def]; fun_prop
    exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
      ((hD_cont.continuousOn.mul hf1_sub).aestronglyMeasurable measurableSet_Icc)
  let bound : ℝ → ℝ := fun u ↦ (C * M_W) * (|u| ^ v₁ * (1 + u ^ 2)⁻¹)
  have hbound_int : Integrable bound volume :=
    (integrable_rpow_mul_one_add_sq_inv (lt_trans (by norm_num) hF.v₁_pos) hv₁).const_mul _
  have hbound : ∀ᶠ lam in atTop, ∀ᵐ u ∂volume, ‖F lam u‖ ≤ bound u := by
    filter_upwards [(tendsto_rpow_atTop hbeta).eventually
      (eventually_ge_atTop (max 1 (max (2 / x) (2 / y))))] with lam hlam
    have hlb : 0 < lam ^ beta := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) hlam)
    refine .of_forall fun u ↦ ?_
    rw [Real.norm_eq_abs]
    by_cases hu : u ∈ Set.Icc (-lam ^ beta * Real.pi) (lam ^ beta * Real.pi)
    · dsimp only [F]; rw [Set.indicator_of_mem hu, abs_mul]
      have hubd : |u| ≤ lam ^ beta * Real.pi := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
      have hu_pi : (u / lam ^ beta, 0) ∈ piBox := mem_piBox_iff.mpr
        ⟨abs_le.mp (by
          rw [abs_div, abs_of_pos hlb, div_le_iff₀ hlb]
          exact hubd.trans_eq (mul_comm _ _)),
         ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
      have hD_le : |(((lam ^ beta : ℝ) : ℂ)⁻¹ *
          dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta) *
          starRingEnd ℂ (((lam ^ beta : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ beta))).re| ≤
          C * (1 + u ^ 2)⁻¹ :=
        (Complex.abs_re_le_norm _).trans (by
          rw [norm_mul, RCLike.norm_conj]; exact hbd hbeta hlam hubd)
      have hf_le : |(lam ^ beta) ^ v₁ * f (u / lam ^ beta, 0)| ≤ M_W * |u| ^ v₁ := by
        rw [f_eq_anisoRadial_mul_ndWeight hF hu_pi, anisoRadial_apply, abs_zero,
          Real.zero_rpow hF.v₂_pos.ne', add_zero, abs_div, abs_of_pos hlb,
          Real.div_rpow (abs_nonneg u) hlb.le, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hlb v₁),
          abs_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg u) v₁)
            (Real.rpow_nonneg hlb.le v₁)),
          ← mul_assoc, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hlb v₁).ne',
          mul_comm (|u| ^ v₁)]
        exact mul_le_mul_of_nonneg_right (hW_bd _ hu_pi) (Real.rpow_nonneg (abs_nonneg _) _)
      calc |(_ : ℂ).re| * |(lam ^ beta) ^ v₁ * f (u / lam ^ beta, 0)|
          ≤ (C * (1 + u ^ 2)⁻¹) * (M_W * |u| ^ v₁) :=
            mul_le_mul hD_le hf_le (abs_nonneg _) (by positivity)
        _ = bound u := by simp only [bound]; ring
    · dsimp only [F]; rw [Set.indicator_of_notMem hu, abs_zero]; dsimp only [bound]; positivity
  have hlim : ∀ᵐ u ∂volume,
      Tendsto (fun lam ↦ F lam u) atTop (𝓝 ((pairKernel1D x y u).re * (L (1, 0) * |u| ^ v₁))) := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u hu0
    have hev_mem : ∀ᶠ lam in atTop,
        u ∈ Set.Icc (-lam ^ beta * Real.pi) (lam ^ beta * Real.pi) := by
      filter_upwards [(tendsto_rpow_atTop hbeta).eventually
        (eventually_ge_atTop (|u| / Real.pi))] with lam hlam
      have hle : |u| ≤ lam ^ beta * Real.pi := (div_le_iff₀ Real.pi_pos).mp hlam
      exact ⟨by linarith [(abs_le.mp hle).1], (abs_le.mp hle).2⟩
    have hc1 := (Complex.continuous_re.tendsto _).comp
      (tendsto_dirichlet_pair_complex hbeta hx hy hu0)
    have harg : Tendsto (fun lam : ℝ ↦ (u / lam ^ beta, (0 : ℝ))) atTop (𝓝 (0, 0)) := by
      rw [nhds_prod_eq]
      exact ((tendsto_const_nhds (x := u)).div_atTop (tendsto_rpow_atTop hbeta)).prodMk
        tendsto_const_nhds
    have h0_pi : (0, 0) ∈ piBox := mem_piBox_iff.mpr
      ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
    have hT : Tendsto (fun lam : ℝ ↦ ndQuot v₁ v₂ L f (u / lam ^ beta, 0)) atTop (𝓝 1) :=
      ndQuot_zero v₁ v₂ L f ▸ (continuousOn_ndQuot hF (0, 0) h0_pi).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg (by
          filter_upwards [hev_mem, eventually_gt_atTop (0 : ℝ)] with lam hmem hlam
          have hlb : 0 < lam ^ beta := Real.rpow_pos_of_pos hlam beta
          exact mem_piBox_iff.mpr ⟨abs_le.mp (by
            rw [abs_div, abs_of_pos hlb, div_le_iff₀ hlb]
            exact (abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩).trans_eq (mul_comm _ _)),
            ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩))
    have hc2 : Tendsto (fun lam : ℝ ↦ (lam ^ beta) ^ v₁ * f (u / lam ^ beta, 0))
        atTop (𝓝 (L (1, 0) * |u| ^ v₁)) := by
      have hT' : Tendsto (fun lam : ℝ ↦ (L (1, 0) * |u| ^ v₁) *
          ndQuot v₁ v₂ L f (u / lam ^ beta, 0)) atTop (𝓝 (L (1, 0) * |u| ^ v₁)) := by
        simpa only [mul_one] using hT.const_mul (L (1, 0) * |u| ^ v₁)
      refine hT'.congr' ?_
      filter_upwards [hev_mem, eventually_gt_atTop (0 : ℝ)] with lam hmem hlam
      have hlb : 0 < lam ^ beta := Real.rpow_pos_of_pos hlam beta
      have hu_pi : (u / lam ^ beta, 0) ∈ piBox := mem_piBox_iff.mpr
        ⟨abs_le.mp (by
          rw [abs_div, abs_of_pos hlb, div_le_iff₀ hlb]
          exact (abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩).trans_eq (mul_comm _ _)),
         ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
      have hu_ne : u / lam ^ beta ≠ 0 := div_ne_zero hu0 hlb.ne'
      have h0_ne : (u / lam ^ beta, (0 : ℝ)) ≠ (0, 0) := fun h ↦ hu_ne (congrArg Prod.fst h)
      rw [f_eq_anisoRadial_mul_ndWeight hF hu_pi, anisoRadial_apply, abs_zero,
        Real.zero_rpow hF.v₂_pos.ne', add_zero]
      simp only [ndWeight_def, h0_ne, ↓reduceIte]
      rw [hF.L_axis_fst hu_ne, abs_div, abs_of_pos hlb, Real.div_rpow (abs_nonneg u) hlb.le]
      field_simp [(Real.rpow_pos_of_pos hlb v₁).ne']
    refine (hc1.mul hc2).congr' ?_
    filter_upwards [hev_mem] with lam hmem
    simp only [F, Set.indicator_of_mem hmem, Function.comp_apply]
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hmeas hbound hbound_int hlim
  have hH0 : 0 < (1 - v₁) / 2 := by linarith
  have hH1 : (1 - v₁) / 2 < 1 := by linarith [hF.v₁_pos]
  have hlim_val : ∫ u : ℝ, (pairKernel1D x y u).re * (L (1, 0) * |u| ^ v₁) =
      L (1, 0) * fbmSpectralConst ((1 - v₁) / 2) * fbsKernel1D ((1 - v₁) / 2) x y := by
    have heq : (fun u : ℝ ↦ (pairKernel1D x y u).re * (L (1, 0) * |u| ^ v₁)) =
        fun u ↦ L (1, 0) * ((((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) *
          (1 - Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ)))) / ((u : ℂ) ^ 2)).re *
          |u| ^ (1 - 2 * ((1 - v₁) / 2))) := by
      ext u; rw [pairKernel1D_def, show 1 - 2 * ((1 - v₁) / 2) = v₁ by ring]; ring
    rw [heq, integral_const_mul, integral_one_sub_exp_pair_rpow hH0 hH1 hx hy, mul_assoc]
  rw [hlim_val] at hdct
  refine hdct.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hlb : 0 < lam ^ beta := Real.rpow_pos_of_pos hlam beta
  rw [integral_indicator measurableSet_Icc,
    ← integral_Icc_pi_rescale hlb (fun v ↦
      (((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * x⌋.toNat v *
        starRingEnd ℂ (((lam ^ beta : ℝ) : ℂ)⁻¹ *
          dirichletSum ⌊lam ^ beta * y⌋.toNat v)).re *
        ((lam ^ beta) ^ v₁ * f (v, 0)))]
  have hfac : ∀ v : ℝ, (((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * x⌋.toNat v *
      starRingEnd ℂ (((lam ^ beta : ℝ) : ℂ)⁻¹ *
        dirichletSum ⌊lam ^ beta * y⌋.toNat v)).re *
      ((lam ^ beta) ^ v₁ * f (v, 0)) =
      (lam ^ beta) ^ (v₁ - 2) *
        ((dirichletSum ⌊lam ^ beta * x⌋.toNat v *
          starRingEnd ℂ (dirichletSum ⌊lam ^ beta * y⌋.toNat v)).re * f (v, 0)) := fun v ↦ by
    have hlamC : ((lam ^ beta : ℝ) : ℂ)⁻¹ * ((lam ^ beta : ℝ) : ℂ)⁻¹ =
        (((lam ^ beta) ^ (-2 : ℤ) : ℝ) : ℂ) := by
      push_cast; rw [zpow_neg, zpow_two, mul_inv]
    rw [map_mul, map_inv₀, Complex.conj_ofReal]
    have hre : (((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * x⌋.toNat v *
        (((lam ^ beta : ℝ) : ℂ)⁻¹ *
          starRingEnd ℂ (dirichletSum ⌊lam ^ beta * y⌋.toNat v))).re =
        (lam ^ beta) ^ (-2 : ℤ) *
          (dirichletSum ⌊lam ^ beta * x⌋.toNat v *
            starRingEnd ℂ (dirichletSum ⌊lam ^ beta * y⌋.toNat v)).re := by
      rw [show ((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * x⌋.toNat v *
          (((lam ^ beta : ℝ) : ℂ)⁻¹ * starRingEnd ℂ (dirichletSum ⌊lam ^ beta * y⌋.toNat v)) =
          (((lam ^ beta) ^ (-2 : ℤ) : ℝ) : ℂ) *
            (dirichletSum ⌊lam ^ beta * x⌋.toNat v *
              starRingEnd ℂ (dirichletSum ⌊lam ^ beta * y⌋.toNat v)) by rw [← hlamC]; ring,
        Complex.re_ofReal_mul]
    rw [hre, Real.rpow_sub hlb, zpow_neg, zpow_two, Real.rpow_two]; ring
  simp_rw [hfac, integral_const_mul]
  have hpow : lam ^ beta * (lam ^ beta) ^ (v₁ - 2) = (lam ^ beta) ^ (v₁ - 1) := by
    conv_lhs => lhs; rw [← Real.rpow_one (lam ^ beta)]
    rw [← Real.rpow_add hlb]; congr 1; ring
  rw [← mul_assoc, hpow]

/-- 1D Riemann–Lebesgue axis limit when $\upsilon_1 > 1$ (`\eqref{Jsub2}`). -/
theorem tendsto_dirichlet_gt_one_axis {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (hv₁ : 1 < v₁) {beta x y : ℝ}
    (hbeta : 0 < beta) (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun lam : ℝ ↦ ∫ v in Set.Icc (-Real.pi) Real.pi,
      (dirichletSum ⌊lam ^ beta * x⌋.toNat v *
        starRingEnd ℂ (dirichletSum ⌊lam ^ beta * y⌋.toNat v)).re * f (v, 0))
      atTop (𝓝 (2 * fbsKernel1D 0 x y * ∫ v in Set.Icc (-Real.pi) Real.pi,
        f (v, 0) / Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ))))) := by
  have hint := integrableOn_f_fst_div_normSq hF hv₁
  have hlim := tendsto_dirichlet_pair_riemann_lebesgue hint hbeta hx hy
  have heq : (if x = y then 2 else 1 : ℝ) = 2 * fbsKernel1D 0 x y := by
    rw [fbsKernel1D_zero]; by_cases hxy : x = y <;> simp [hxy]
  rw [heq] at hlim
  refine hlim.congr fun lam ↦ setIntegral_congr_fun measurableSet_Icc fun v _ ↦ ?_
  ring

/-! ### 2. Uniform $L^2$ Dirichlet Bounds and Remainder Dominations -/

/-- $L^2([-\pi, \pi])$ norm-squared bound $\int_{-\pi}^\pi |D_n(u)|^2 \, \mathrm{d}u \le C n$. -/
theorem integral_norm_dirichletSum_sq_le :
    ∃ C > 0, ∀ n : ℕ,
      ∫ u in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n u‖ ^ 2 ≤ C * (n : ℝ) := by
  refine ⟨2 * (1 + Real.pi ^ 2), by positivity, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hcont : Continuous (fun u : ℝ ↦ ‖dirichletSum n u‖ ^ 2) :=
    (continuous_norm_dirichletSum n).pow 2
  have hfold : ∫ u in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n u‖ ^ 2 =
      2 * ∫ u in (0 : ℝ)..Real.pi, ‖dirichletSum n u‖ ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le Real.pi_pos.le]
    have heven : ∀ u : ℝ, ‖dirichletSum n (-u)‖ ^ 2 = ‖dirichletSum n u‖ ^ 2 := fun u ↦ by
      rw [← dirichletSum_conj, RCLike.norm_conj]
    have hsplit : Set.Ioc (-Real.pi) Real.pi = Set.Ioc (-Real.pi) 0 ∪ Set.Ioc 0 Real.pi := by
      ext x; simp only [Set.mem_Ioc, Set.mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ by
          rcases le_or_gt x 0 with hx | hx <;> [left; right] <;> exact ⟨‹_›, ‹_›⟩,
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans Real.pi_pos.le⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨by linarith [Real.pi_pos, h1], h2⟩)⟩
    have hpos_int :
        IntegrableOn (fun u : ℝ ↦ ‖dirichletSum n u‖ ^ 2) (Set.Ioc 0 Real.pi) volume :=
      hcont.continuousOn.integrableOn_Icc.mono_set (Set.Ioc_subset_Icc_self.trans
        (Set.Icc_subset_Icc (neg_nonpos.mpr Real.pi_pos.le) le_rfl))
    have hneg_int :
        IntegrableOn (fun u : ℝ ↦ ‖dirichletSum n u‖ ^ 2) (Set.Ioc (-Real.pi) 0) volume :=
      hcont.continuousOn.integrableOn_Icc.mono_set (Set.Ioc_subset_Icc_self.trans
        (Set.Icc_subset_Icc le_rfl Real.pi_pos.le))
    have hleft : ∫ u in Set.Ioc (-Real.pi) 0, ‖dirichletSum n u‖ ^ 2 =
        ∫ u in Set.Ioc 0 Real.pi, ‖dirichletSum n u‖ ^ 2 := by
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ico 0 Real.pi = Set.Ioc (-Real.pi) 0 := by
        ext u; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      have hm := (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun u : ℝ ↦ ‖dirichletSum n u‖ ^ 2)
        (Set.Ico 0 Real.pi)
      rw [hpre] at hm
      calc ∫ u in Set.Ioc (-Real.pi) 0, ‖dirichletSum n u‖ ^ 2
          = ∫ u in Set.Ioc (-Real.pi) 0, ‖dirichletSum n (-u)‖ ^ 2 :=
            setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ (heven u).symm
        _ = ∫ u in Set.Ico 0 Real.pi, ‖dirichletSum n u‖ ^ 2 := hm
        _ = ∫ u in Set.Ioc 0 Real.pi, ‖dirichletSum n u‖ ^ 2 :=
            setIntegral_congr_set Ico_ae_eq_Ioc
    rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hneg_int hpos_int, hleft, two_mul]
  let c : ℝ := (n : ℝ)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hn_pos
  have hc_le_pi : c ≤ Real.pi :=
    (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)).trans
      (by linarith [Real.two_le_pi])
  have hp1 : ∫ u in (0 : ℝ)..c, ‖dirichletSum n u‖ ^ 2 ≤ (n : ℝ) := by
    have hm := intervalIntegral.integral_mono_on hc_pos.le
      (hcont.continuousOn.intervalIntegrable (μ := volume))
      (intervalIntegrable_const (μ := volume) (c := (n : ℝ) ^ 2)) fun u _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_dirichletSum_le_nat n u) 2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    calc ∫ u in (0 : ℝ)..c, ‖dirichletSum n u‖ ^ 2 ≤ c * (n : ℝ) ^ 2 := hm
      _ = (n : ℝ) := by dsimp only [c]; field_simp [hn_pos.ne']
  have hp2 : ∫ u in c..Real.pi, ‖dirichletSum n u‖ ^ 2 ≤ Real.pi ^ 2 * (n : ℝ) := by
    have hint_inv :
        IntervalIntegrable (fun u : ℝ ↦ Real.pi ^ 2 * u ^ (-2 : ℝ)) volume c Real.pi :=
      ((ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (by
        rw [Set.uIcc_of_le hc_le_pi] at hu
        exact (lt_of_lt_of_le hc_pos hu.1).ne')).intervalIntegrable (μ := volume)).const_mul _
    have hm := intervalIntegral.integral_mono_on hc_le_pi
      (hcont.continuousOn.intervalIntegrable (μ := volume)) hint_inv fun u hu ↦ by
        have hu_pos : 0 < u := lt_of_lt_of_le hc_pos hu.1
        have hle := norm_dirichletSum_le_pi_div n ⟨by linarith [Real.pi_pos], hu.2⟩ hu_pos.ne'
        rw [abs_of_pos hu_pos] at hle
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
        rw [div_pow, div_eq_mul_inv, ← Real.rpow_two u, ← Real.rpow_neg hu_pos.le] at hsq
        exact hsq
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num, fun h ↦ by
        rw [Set.mem_uIcc] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith⟩)] at hm
    have hval : (Real.pi ^ (-2 + 1 : ℝ) - c ^ (-2 + 1 : ℝ)) / (-2 + 1 : ℝ) ≤ (n : ℝ) := by
      have heq : (-2 + 1 : ℝ) = -1 := by norm_num
      rw [heq, Real.rpow_neg_one, Real.rpow_neg_one, show c⁻¹ = (n : ℝ) by dsimp only [c]; simp]
      have : 0 < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
      linarith [show (Real.pi⁻¹ - (n : ℝ)) / -1 = (n : ℝ) - Real.pi⁻¹ by ring]
    exact hm.trans (mul_le_mul_of_nonneg_left hval (sq_nonneg _))
  rw [hfold, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.continuousOn.intervalIntegrable) (hcont.continuousOn.intervalIntegrable)]
  linarith

private lemma integrableOn_abs_rpow_Icc_pi {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun v : ℝ ↦ |v| ^ r) (Set.Icc (-Real.pi) Real.pi) volume := by
  have hpos : IntegrableOn (fun v : ℝ ↦ |v| ^ r) (Set.Ioc 0 Real.pi) volume :=
    ((intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := Real.pi)).1).congr_fun
      (fun v hv ↦ by simp [abs_of_pos hv.1]) measurableSet_Ioc
  have hneg : IntegrableOn (fun v : ℝ ↦ |v| ^ r) (Set.Ioc (-Real.pi) 0) volume := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ico 0 Real.pi = Set.Ioc (-Real.pi) 0 := by
      ext v; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hm := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun v : ℝ ↦ |v| ^ r)
      (s := Set.Ico 0 Real.pi)
    rw [hpre] at hm
    exact (hm.mpr (hpos.congr_set_ae Ico_ae_eq_Ioc)).congr_fun
      (fun v _ ↦ by simp [abs_neg]) measurableSet_Ioc
  have hsplit : Set.Ioc (-Real.pi) Real.pi = Set.Ioc (-Real.pi) 0 ∪ Set.Ioc 0 Real.pi := by
    ext x; simp only [Set.mem_Ioc, Set.mem_union]
    exact ⟨fun ⟨h1, h2⟩ ↦ by
        rcases le_or_gt x 0 with hx | hx <;> [left; right] <;> exact ⟨‹_›, ‹_›⟩,
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans Real.pi_pos.le⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨by linarith [Real.pi_pos, h1], h2⟩)⟩
  exact (hsplit ▸ hneg.union hpos).congr_set_ae Ioc_ae_eq_Icc.symm

/-- Uniform $L^2([-\pi, \pi])$ power-weighted bound when $\upsilon > 1$:
$\|D_n(v)\|^2 |v|^\upsilon \le \pi^2 |v|^{\upsilon - 2}$ has $n$-independent integral. -/
theorem integral_norm_dirichletSum_sq_mul_rpow_le {v : ℝ} (hv : 1 < v) :
    ∃ C > 0, ∀ n : ℕ,
      ∫ u in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n u‖ ^ 2 * |u| ^ v ≤ C := by
  have hint_rpow : IntegrableOn (fun u : ℝ ↦ Real.pi ^ 2 * |u| ^ (v - 2))
      (Set.Icc (-Real.pi) Real.pi) volume :=
    (integrableOn_abs_rpow_Icc_pi (by linarith)).const_mul _
  refine ⟨max (∫ u in Set.Icc (-Real.pi) Real.pi, Real.pi ^ 2 * |u| ^ (v - 2)) 1,
    by positivity, fun n ↦ ?_⟩
  refine le_trans ?_ (le_max_left _ 1)
  have hint_lhs : IntegrableOn (fun u : ℝ ↦ ‖dirichletSum n u‖ ^ 2 * |u| ^ v)
      (Set.Icc (-Real.pi) Real.pi) volume := by
    have hcont : Continuous (fun u : ℝ ↦ ‖dirichletSum n u‖ ^ 2 * |u| ^ v) :=
      ((continuous_norm_dirichletSum n).pow 2).mul
        (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
    exact hcont.continuousOn.integrableOn_Icc
  refine integral_mono_ae hint_lhs hint_rpow ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with u hu hu0
  have hpi := norm_dirichletSum_le_pi_div n hu hu0
  have hsq : ‖dirichletSum n u‖ ^ 2 ≤ Real.pi ^ 2 / |u| ^ 2 := by
    simpa [div_pow] using pow_le_pow_left₀ (norm_nonneg _) hpi 2
  have habs_pos : 0 < |u| := abs_pos.mpr hu0
  calc ‖dirichletSum n u‖ ^ 2 * |u| ^ v
      ≤ (Real.pi ^ 2 / |u| ^ 2) * |u| ^ v :=
        mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg (abs_nonneg _) _)
    _ = Real.pi ^ 2 * |u| ^ (v - 2) := by
        rw [Real.rpow_sub habs_pos, Real.rpow_two]; ring

/-- Logarithmic bound $\int_{-\pi}^\pi \|D_n(u)\|^2 |u| \, \mathrm{d}u \le C \log(n + 2)$. -/
theorem integral_norm_dirichletSum_sq_mul_abs_le :
    ∃ C > 0, ∀ n : ℕ,
      ∫ u in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n u‖ ^ 2 * |u| ≤
        C * Real.log ((n : ℝ) + 2) := by
  obtain ⟨C₀, hC₀, hbd⟩ := integral_norm_dirichletSum_Icc_pi_le
  refine ⟨Real.pi * C₀, mul_pos Real.pi_pos hC₀, fun n ↦ ?_⟩
  have hint_lhs : IntegrableOn (fun u : ℝ ↦ ‖dirichletSum n u‖ ^ 2 * |u|)
      (Set.Icc (-Real.pi) Real.pi) volume :=
    (((continuous_norm_dirichletSum n).pow 2).mul continuous_abs).continuousOn.integrableOn_Icc
  have hint_rhs : IntegrableOn (fun u : ℝ ↦ Real.pi * ‖dirichletSum n u‖)
      (Set.Icc (-Real.pi) Real.pi) volume :=
    (continuous_norm_dirichletSum n).continuousOn.integrableOn_Icc.const_mul _
  calc ∫ u in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n u‖ ^ 2 * |u|
      ≤ ∫ u in Set.Icc (-Real.pi) Real.pi, Real.pi * ‖dirichletSum n u‖ := by
        refine integral_mono_ae hint_lhs hint_rhs ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with u hu hu0
        have hpi := norm_dirichletSum_le_pi_div n hu hu0
        have h1 : ‖dirichletSum n u‖ * |u| ≤ Real.pi := by
          rwa [le_div_iff₀ (abs_pos.mpr hu0)] at hpi
        calc ‖dirichletSum n u‖ ^ 2 * |u|
            = (‖dirichletSum n u‖ * |u|) * ‖dirichletSum n u‖ := by ring
          _ ≤ Real.pi * ‖dirichletSum n u‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = Real.pi * ∫ u in Set.Icc (-Real.pi) Real.pi, ‖dirichletSum n u‖ := integral_const_mul _ _
    _ ≤ (Real.pi * C₀) * Real.log ((n : ℝ) + 2) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hbd n) Real.pi_pos.le

/-- Additivity of `scaledCov` under spectral decompositions on $\Pi^2$. -/
theorem scaledCov_eq_add_of_eq_on_piBox {f g₁ g₂ : ℝ × ℝ → ℝ}
    (hg₁ : IntegrableOn g₁ piBox volume) (hg₂ : IntegrableOn g₂ piBox volume)
    (heq : ∀ u ∈ piBox, f u = g₁ u + g₂ u) (d : ℝ → ℝ → ℝ) (lam gamma : ℝ) (x y : PosQuad) :
    scaledCov f d lam gamma x y =
      scaledCov g₁ d lam gamma x y + scaledCov g₂ d lam gamma x y := by
  let n₁ := ⌊lam * x.1.1⌋.toNat
  let m₁ := ⌊lam * y.1.1⌋.toNat
  let n₂ := ⌊lam ^ gamma * x.1.2⌋.toNat
  let m₂ := ⌊lam ^ gamma * y.1.2⌋.toNat
  let K : ℝ × ℝ → ℂ := fun u ↦
    dirichletSum n₁ u.1 * starRingEnd ℂ (dirichletSum m₁ u.1) *
      dirichletSum n₂ u.2 * starRingEnd ℂ (dirichletSum m₂ u.2)
  have hK_cont : Continuous K := by
    have : K = fun u : ℝ × ℝ ↦
        (∑ t ∈ Finset.Icc (1 : ℤ) n₁, Complex.exp (Complex.I * (t : ℂ) * (u.1 : ℂ))) *
        starRingEnd ℂ
          (∑ t ∈ Finset.Icc (1 : ℤ) m₁, Complex.exp (Complex.I * (t : ℂ) * (u.1 : ℂ))) *
        (∑ t ∈ Finset.Icc (1 : ℤ) n₂, Complex.exp (Complex.I * (t : ℂ) * (u.2 : ℂ))) *
        starRingEnd ℂ
          (∑ t ∈ Finset.Icc (1 : ℤ) m₂, Complex.exp (Complex.I * (t : ℂ) * (u.2 : ℂ))) := by
      ext u; simp only [K, dirichletSum_def]
    rw [this]; fun_prop
  have hK_bd : ∃ M : ℝ, ∀ u : ℝ × ℝ, ‖K u‖ ≤ M := by
    refine ⟨(n₁ : ℝ) * (m₁ : ℝ) * (n₂ : ℝ) * (m₂ : ℝ), fun u ↦ ?_⟩
    simp only [K, norm_mul, RCLike.norm_conj]
    exact mul_le_mul (mul_le_mul (mul_le_mul (norm_dirichletSum_le_nat _ _)
      (norm_dirichletSum_le_nat _ _) (norm_nonneg _) (Nat.cast_nonneg _))
      (norm_dirichletSum_le_nat _ _) (norm_nonneg _) (by positivity))
      (norm_dirichletSum_le_nat _ _) (norm_nonneg _) (by positivity)
  obtain ⟨MK, hMK⟩ := hK_bd
  have hi : ∀ {g : ℝ × ℝ → ℝ}, IntegrableOn g piBox volume →
      IntegrableOn (fun u : ℝ × ℝ ↦ (K u * (g u : ℂ)).re) piBox volume := fun {g} hg ↦ by
    refine (hg.norm.const_mul MK).mono'
      (Complex.continuous_re.comp_aestronglyMeasurable
        (hK_cont.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable)))
      (.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    calc |(K u * (g u : ℂ)).re| ≤ ‖K u * (g u : ℂ)‖ := Complex.abs_re_le_norm _
      _ = ‖K u‖ * |g u| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ MK * |g u| := mul_le_mul_of_nonneg_right (hMK u) (abs_nonneg _)
  rw [scaledCov_def, scaledCov_def, scaledCov_def, ← mul_add]
  congr 1
  rw [← integral_add (hi hg₁) (hi hg₂)]
  refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun u hu ↦ ?_
  dsimp only [Pi.add_apply, K]
  rw [heq u hu, Complex.ofReal_add, mul_add, Complex.add_re]

/-- Uniform domination bound for $\Pi^2$-rescaled Dirichlet pairs. -/
theorem scaledCov_abs_le_integral_piBox {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g piBox volume) (d : ℝ → ℝ → ℝ) (lam gamma : ℝ) (x y : PosQuad) :
    |scaledCov g d lam gamma x y| ≤ (d lam gamma) ^ (-2 : ℤ) * ∫ u in piBox,
      ‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ * ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ *
        ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ *
        ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖ * |g u| := by
  rw [scaledCov_def, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d lam gamma) ^ (-2 : ℤ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint_R : IntegrableOn (fun u : ℝ × ℝ ↦
      ‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ * ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ *
        ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ *
        ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖ * |g u|) piBox volume := by
    have hcont : Continuous (fun u : ℝ × ℝ ↦
        ‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ * ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ *
          ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ *
          ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖) :=
      ((((continuous_norm_dirichletSum _).comp continuous_fst).mul
        ((continuous_norm_dirichletSum _).comp continuous_fst)).mul
        ((continuous_norm_dirichletSum _).comp continuous_snd)).mul
        ((continuous_norm_dirichletSum _).comp continuous_snd)
    have hbm : IntegrableOn (fun u : ℝ × ℝ ↦
        (‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ * ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ *
          ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ *
          ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖) * ‖g u‖) piBox volume := by
      refine hg.norm.bdd_mul hcont.aestronglyMeasurable
        (c := (⌊lam * x.1.1⌋.toNat : ℝ) * (⌊lam * y.1.1⌋.toNat : ℝ) *
          (⌊lam ^ gamma * x.1.2⌋.toNat : ℝ) * (⌊lam ^ gamma * y.1.2⌋.toNat : ℝ))
        (.of_forall fun u ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (mul_le_mul (mul_le_mul (norm_dirichletSum_le_nat _ _)
        (norm_dirichletSum_le_nat _ _) (norm_nonneg _) (Nat.cast_nonneg _))
        (norm_dirichletSum_le_nat _ _) (norm_nonneg _) (by positivity))
        (norm_dirichletSum_le_nat _ _) (norm_nonneg _) (by positivity)
    exact hbm.congr_fun (fun u _ ↦ by simp only [Real.norm_eq_abs])
      (measurableSet_Icc.prod measurableSet_Icc)
  have hint_L : IntegrableOn (fun u : ℝ × ℝ ↦
      (dirichletSum ⌊lam * x.1.1⌋.toNat u.1 *
        starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat u.1) *
        dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2 *
        starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2) * (g u : ℂ)).re)
      piBox volume := by
    refine hint_R.mono' ?_ (.of_forall fun u ↦ ?_)
    · have hc : Continuous (fun u : ℝ × ℝ ↦ dirichletSum ⌊lam * x.1.1⌋.toNat u.1 *
          starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat u.1) *
          dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2 *
          starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2)) := by
        simp_rw [dirichletSum_def]; fun_prop
      exact Complex.continuous_re.comp_aestronglyMeasurable
        (hc.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
          hg.aestronglyMeasurable))
    · rw [Real.norm_eq_abs]
      calc |(dirichletSum ⌊lam * x.1.1⌋.toNat u.1 *
              starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat u.1) *
              dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2 *
              starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2) * (g u : ℂ)).re|
          ≤ ‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1 *
              starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat u.1) *
              dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2 *
              starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2) * (g u : ℂ)‖ :=
            Complex.abs_re_le_norm _
        _ = ‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ * ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ *
              ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ *
              ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖ * |g u| := by
            rw [norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj,
              Complex.norm_real, Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint_L.norm hint_R
    (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |(dirichletSum ⌊lam * x.1.1⌋.toNat u.1 *
          starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat u.1) *
          dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2 *
          starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2) * (g u : ℂ)).re|
      ≤ ‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1 *
          starRingEnd ℂ (dirichletSum ⌊lam * y.1.1⌋.toNat u.1) *
          dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2 *
          starRingEnd ℂ (dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2) * (g u : ℂ)‖ :=
        Complex.abs_re_le_norm _
    _ = ‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ * ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ *
          ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ *
          ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖ * |g u| := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj,
          Complex.norm_real, Real.norm_eq_abs]

/-- Diagonal-majorization bound reducing off-diagonal remainder decay to diagonal decay. -/
theorem abs_scaledCov_le_half_add {g : ℝ × ℝ → ℝ}
    (hg : IntegrableOn g piBox volume) (d : ℝ → ℝ → ℝ) (lam gamma : ℝ) (x y : PosQuad) :
    |scaledCov g d lam gamma x y| ≤
      ((d lam gamma) ^ (-2 : ℤ) * (∫ u in piBox,
          ‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ ^ 2 *
            ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ ^ 2 * |g u|) +
       (d lam gamma) ^ (-2 : ℤ) * (∫ u in piBox,
          ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ ^ 2 *
            ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖ ^ 2 * |g u|)) / 2 := by
  have hint_sq : ∀ z : PosQuad, IntegrableOn (fun u : ℝ × ℝ ↦
      ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
        ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2 * |g u|) piBox volume := fun z ↦ by
    have hcont : Continuous (fun u : ℝ × ℝ ↦
        ‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2) :=
      (((continuous_norm_dirichletSum _).comp continuous_fst).pow 2).mul
        (((continuous_norm_dirichletSum _).comp continuous_snd).pow 2)
    have hbm : IntegrableOn (fun u : ℝ × ℝ ↦
        (‖dirichletSum ⌊lam * z.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * z.1.2⌋.toNat u.2‖ ^ 2) * ‖g u‖) piBox volume := by
      refine hg.norm.bdd_mul hcont.aestronglyMeasurable
        (c := (⌊lam * z.1.1⌋.toNat : ℝ) ^ 2 * (⌊lam ^ gamma * z.1.2⌋.toNat : ℝ) ^ 2)
        (.of_forall fun u ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_dirichletSum_le_nat _ _) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (norm_dirichletSum_le_nat _ _) 2)
        (by positivity) (by positivity)
    exact hbm.congr_fun (fun u _ ↦ by simp only [Real.norm_eq_abs])
      (measurableSet_Icc.prod measurableSet_Icc)
  have hint_xy : IntegrableOn (fun u : ℝ × ℝ ↦
      ‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ * ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ *
        ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ *
        ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖ * |g u|) piBox volume := by
    have hcont : Continuous (fun u : ℝ × ℝ ↦
        ‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ * ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ *
          ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ *
          ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖) :=
      ((((continuous_norm_dirichletSum _).comp continuous_fst).mul
        ((continuous_norm_dirichletSum _).comp continuous_fst)).mul
        ((continuous_norm_dirichletSum _).comp continuous_snd)).mul
        ((continuous_norm_dirichletSum _).comp continuous_snd)
    have hbm : IntegrableOn (fun u : ℝ × ℝ ↦
        (‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ * ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ *
          ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ *
          ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖) * ‖g u‖) piBox volume := by
      refine hg.norm.bdd_mul hcont.aestronglyMeasurable
        (c := (⌊lam * x.1.1⌋.toNat : ℝ) * (⌊lam * y.1.1⌋.toNat : ℝ) *
          (⌊lam ^ gamma * x.1.2⌋.toNat : ℝ) * (⌊lam ^ gamma * y.1.2⌋.toNat : ℝ))
        (.of_forall fun u ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (mul_le_mul (mul_le_mul (norm_dirichletSum_le_nat _ _)
        (norm_dirichletSum_le_nat _ _) (norm_nonneg _) (Nat.cast_nonneg _))
        (norm_dirichletSum_le_nat _ _) (norm_nonneg _) (by positivity))
        (norm_dirichletSum_le_nat _ _) (norm_nonneg _) (by positivity)
    exact hbm.congr_fun (fun u _ ↦ by simp only [Real.norm_eq_abs])
      (measurableSet_Icc.prod measurableSet_Icc)
  have hmono : ∫ u in piBox,
      ‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ * ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ *
        ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ *
        ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖ * |g u| ≤
      ∫ u in piBox, ((‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ ^ 2 * |g u|) +
        (‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖ ^ 2 * |g u|)) / 2 := by
    refine setIntegral_mono_on hint_xy (((hint_sq x).add (hint_sq y)).div_const 2)
      (measurableSet_Icc.prod measurableSet_Icc) fun u _ ↦ ?_
    have ham : ‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ * ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ *
        ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ *
        ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖ ≤
        (‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ ^ 2 +
         ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ ^ 2 *
          ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖ ^ 2) / 2 := by
      have hsq := sq_nonneg (‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ *
        ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ -
        ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ *
        ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖)
      linarith
    calc ‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ * ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ *
          ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ *
          ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖ * |g u|
        ≤ ((‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ ^ 2 *
            ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ ^ 2 +
           ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ ^ 2 *
            ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖ ^ 2) / 2) * |g u| :=
          mul_le_mul_of_nonneg_right ham (abs_nonneg _)
      _ = ((‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ ^ 2 *
            ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ ^ 2 * |g u|) +
           (‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ ^ 2 *
            ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖ ^ 2 * |g u|)) / 2 := by ring
  rw [integral_div, integral_add (hint_sq x) (hint_sq y)] at hmono
  calc |scaledCov g d lam gamma x y|
      ≤ (d lam gamma) ^ (-2 : ℤ) * ∫ u in piBox,
          ‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ * ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ *
            ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ *
            ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖ * |g u| :=
        scaledCov_abs_le_integral_piBox hg d lam gamma x y
    _ ≤ (d lam gamma) ^ (-2 : ℤ) *
          (((∫ u in piBox, ‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ ^ 2 *
              ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ ^ 2 * |g u|) +
            (∫ u in piBox, ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ ^ 2 *
              ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖ ^ 2 * |g u|)) / 2) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = ((d lam gamma) ^ (-2 : ℤ) * (∫ u in piBox,
            ‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ ^ 2 *
              ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ ^ 2 * |g u|) +
         (d lam gamma) ^ (-2 : ℤ) * (∫ u in piBox,
            ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ ^ 2 *
              ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖ ^ 2 * |g u|)) / 2 := by ring

/-- 2D rescaling identity on $\Pi^2$ pulling out $\lambda \lambda^\gamma$ from the squared
Dirichlet factors. -/
theorem integral_piBox_dirichlet_rescale {g : ℝ × ℝ → ℝ}
    {lam gamma : ℝ} (hlam : 0 < lam) (x y : PosQuad) :
    ∫ v in piBox,
      ‖dirichletSum ⌊lam * x.1.1⌋.toNat v.1‖ * ‖dirichletSum ⌊lam * y.1.1⌋.toNat v.1‖ *
        ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat v.2‖ *
        ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat v.2‖ * |g v| =
      (lam * lam ^ gamma) *
        ∫ u in Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ
            Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi),
          (‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam)‖ *
            ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam)‖) *
          (‖((lam ^ gamma : ℝ) : ℂ)⁻¹ *
              dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ gamma)‖ *
            ‖((lam ^ gamma : ℝ) : ℂ)⁻¹ *
              dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ gamma)‖) *
          |g (u.1 / lam, u.2 / lam ^ gamma)| := by
  have hlb : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam gamma
  have hresc := integral_piBox_rescale hlam hlb (fun v : ℝ × ℝ ↦
    ‖dirichletSum ⌊lam * x.1.1⌋.toNat v.1‖ * ‖dirichletSum ⌊lam * y.1.1⌋.toNat v.1‖ *
      ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat v.2‖ *
      ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat v.2‖ * |g v|)
  dsimp only at hresc
  have hm : lam * lam ^ gamma ≠ 0 := (mul_pos hlam hlb).ne'
  rw [(eq_inv_mul_iff_mul_eq₀ hm).mpr hresc]
  have hfac : ∀ u : ℝ × ℝ,
      ‖dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam)‖ *
        ‖dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam)‖ *
        ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ gamma)‖ *
        ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ gamma)‖ *
        |g (u.1 / lam, u.2 / lam ^ gamma)| =
      (lam ^ 2 * (lam ^ gamma) ^ 2) *
        ((‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam)‖ *
          ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam)‖) *
         (‖((lam ^ gamma : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ gamma)‖ *
          ‖((lam ^ gamma : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ gamma)‖) *
         |g (u.1 / lam, u.2 / lam ^ gamma)|) := fun u ↦ by
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam,
      abs_of_pos hlb]
    field_simp [hlam.ne', hlb.ne']
  simp_rw [hfac, integral_const_mul]
  rw [← mul_assoc]
  congr 1
  field_simp [hlam.ne', hlb.ne']

/-- Rescaling only the first coordinate $v_1 = u_1 / \lambda$ on $\Pi^2$. -/
theorem integral_piBox_dirichlet_rescale_fst {g : ℝ × ℝ → ℝ}
    {lam gamma : ℝ} (hlam : 0 < lam) (x y : PosQuad) :
    ∫ v in piBox,
      ‖dirichletSum ⌊lam * x.1.1⌋.toNat v.1‖ * ‖dirichletSum ⌊lam * y.1.1⌋.toNat v.1‖ *
        ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat v.2‖ *
        ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat v.2‖ * |g v| =
      lam *
        ∫ u in Set.Icc (-lam * Real.pi) (lam * Real.pi) ×ˢ Set.Icc (-Real.pi) Real.pi,
          (‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam)‖ *
            ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam)‖) *
          (‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ *
            ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖) *
          |g (u.1 / lam, u.2)| := by
  have hresc := integral_piBox_rescale hlam zero_lt_one (fun v : ℝ × ℝ ↦
    ‖dirichletSum ⌊lam * x.1.1⌋.toNat v.1‖ * ‖dirichletSum ⌊lam * y.1.1⌋.toNat v.1‖ *
      ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat v.2‖ *
      ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat v.2‖ * |g v|)
  dsimp only at hresc
  simp only [mul_one, neg_one_mul, one_mul, div_one] at hresc
  rw [(eq_inv_mul_iff_mul_eq₀ hlam.ne').mpr hresc]
  have hfac : ∀ u : ℝ × ℝ,
      ‖dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam)‖ *
        ‖dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam)‖ *
        ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ *
        ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖ * |g (u.1 / lam, u.2)| =
      lam ^ 2 *
        ((‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * x.1.1⌋.toNat (u.1 / lam)‖ *
          ‖(lam : ℂ)⁻¹ * dirichletSum ⌊lam * y.1.1⌋.toNat (u.1 / lam)‖) *
         (‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat u.2‖ *
          ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat u.2‖) * |g (u.1 / lam, u.2)|) := fun u ↦ by
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam]
    field_simp [hlam.ne']
  simp_rw [hfac, integral_const_mul]
  rw [← mul_assoc]
  congr 1
  field_simp [hlam.ne']

/-- Rescaling only the second coordinate $v_2 = u_2 / \lambda^\gamma$ on $\Pi^2$. -/
theorem integral_piBox_dirichlet_rescale_snd {g : ℝ × ℝ → ℝ}
    {lam gamma : ℝ} (hlam : 0 < lam) (x y : PosQuad) :
    ∫ v in piBox,
      ‖dirichletSum ⌊lam * x.1.1⌋.toNat v.1‖ * ‖dirichletSum ⌊lam * y.1.1⌋.toNat v.1‖ *
        ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat v.2‖ *
        ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat v.2‖ * |g v| =
      lam ^ gamma *
        ∫ u in Set.Icc (-Real.pi) Real.pi ×ˢ
            Set.Icc (-lam ^ gamma * Real.pi) (lam ^ gamma * Real.pi),
          (‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ *
            ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖) *
          (‖((lam ^ gamma : ℝ) : ℂ)⁻¹ *
              dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ gamma)‖ *
            ‖((lam ^ gamma : ℝ) : ℂ)⁻¹ *
              dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ gamma)‖) *
          |g (u.1, u.2 / lam ^ gamma)| := by
  have hlb : 0 < lam ^ gamma := Real.rpow_pos_of_pos hlam gamma
  have hresc := integral_piBox_rescale zero_lt_one hlb (fun v : ℝ × ℝ ↦
    ‖dirichletSum ⌊lam * x.1.1⌋.toNat v.1‖ * ‖dirichletSum ⌊lam * y.1.1⌋.toNat v.1‖ *
      ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat v.2‖ *
      ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat v.2‖ * |g v|)
  dsimp only at hresc
  simp only [one_mul, neg_one_mul, div_one] at hresc
  rw [(eq_inv_mul_iff_mul_eq₀ hlb.ne').mpr hresc]
  have hfac : ∀ u : ℝ × ℝ,
      ‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ *
        ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖ *
        ‖dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ gamma)‖ *
        ‖dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ gamma)‖ *
        |g (u.1, u.2 / lam ^ gamma)| =
      (lam ^ gamma) ^ 2 *
        ((‖dirichletSum ⌊lam * x.1.1⌋.toNat u.1‖ *
          ‖dirichletSum ⌊lam * y.1.1⌋.toNat u.1‖) *
         (‖((lam ^ gamma : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ gamma * x.1.2⌋.toNat (u.2 / lam ^ gamma)‖ *
          ‖((lam ^ gamma : ℝ) : ℂ)⁻¹ *
            dirichletSum ⌊lam ^ gamma * y.1.2⌋.toNat (u.2 / lam ^ gamma)‖) *
         |g (u.1, u.2 / lam ^ gamma)|) := fun u ↦ by
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlb]
    field_simp [hlb.ne']
  simp_rw [hfac, integral_const_mul]
  rw [← mul_assoc]
  congr 1
  field_simp [hlb.ne']

/-! ### 3. Axis Integrability and `ndWeight` Measurability / Continuity -/

/-- Integrability of $v \mapsto f(v, 0)$ on $[-\pi, \pi]$. -/
theorem integrableOn_f_fst_Icc {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ} (hF : AssumptionFND v₁ v₂ L f) :
    IntegrableOn (fun v : ℝ ↦ f (v, 0)) (Set.Icc (-Real.pi) Real.pi) volume :=
  (hF.cont_f.comp (continuous_id.prodMk continuous_const).continuousOn fun v hv ↦
    mem_piBox_iff.mpr ⟨hv, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩).integrableOn_Icc

/-- Integrability of $v \mapsto f(0, v)$ on $[-\pi, \pi]$. -/
theorem integrableOn_f_snd_Icc {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ} (hF : AssumptionFND v₁ v₂ L f) :
    IntegrableOn (fun v : ℝ ↦ f (0, v)) (Set.Icc (-Real.pi) Real.pi) volume :=
  (hF.cont_f.comp (continuous_const.prodMk continuous_id).continuousOn fun v hv ↦
    mem_piBox_iff.mpr ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, hv⟩).integrableOn_Icc

/-- Integrability of $\mathbf{u} \mapsto f(u_1, 0)$ on $\Pi^2$. -/
theorem integrableOn_f_fst_piBox {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ} (hF : AssumptionFND v₁ v₂ L f) :
    IntegrableOn (fun u : ℝ × ℝ ↦ f (u.1, 0)) piBox volume :=
  (hF.cont_f.comp (continuous_fst.prodMk continuous_const).continuousOn fun u hu ↦
    mem_piBox_iff.mpr ⟨(mem_piBox_iff.mp hu).1,
      ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩).integrableOn_compact
    (by rw [piBox_def]; exact isCompact_Icc.prod isCompact_Icc)

/-- Integrability of $\mathbf{u} \mapsto f(0, u_2)$ on $\Pi^2$. -/
theorem integrableOn_f_snd_piBox {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ} (hF : AssumptionFND v₁ v₂ L f) :
    IntegrableOn (fun u : ℝ × ℝ ↦ f (0, u.2)) piBox volume :=
  (hF.cont_f.comp (continuous_const.prodMk continuous_snd).continuousOn fun u hu ↦
    mem_piBox_iff.mpr ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
      (mem_piBox_iff.mp hu).2⟩).integrableOn_compact
    (by rw [piBox_def]; exact isCompact_Icc.prod isCompact_Icc)

private lemma aestronglyMeasurable_of_continuousOn_sdiff_null {g : ℝ × ℝ → ℝ}
    {S N : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hN_meas : MeasurableSet N)
    (hN : volume N = 0) (hcont : ContinuousOn g (S \ N)) :
    AEStronglyMeasurable g (volume.restrict S) := by
  have hSN : (S \ N : Set (ℝ × ℝ)) =ᵐ[volume] S := by
    filter_upwards [compl_mem_ae_iff.mpr hN] with u hu
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hu⟩⟩
  rw [← Measure.restrict_congr_set hSN]
  exact hcont.aestronglyMeasurable (hS.diff hN_meas)

private lemma continuousOn_ndWeight_sdiff_zero {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) :
    ContinuousOn (ndWeight v₁ v₂ L f) (piBox \ {(0, 0)}) := by
  have hprod : ContinuousOn (fun u : ℝ × ℝ ↦ L u * ndQuot v₁ v₂ L f u) (piBox \ {(0, 0)}) :=
    (hF.cont_L.mono fun _ (hu : _ ∈ piBox \ {(0, 0)}) ↦
      Set.notMem_singleton_iff.mp hu.2).mul ((continuousOn_ndQuot hF).mono Set.sdiff_subset)
  exact hprod.congr fun u hu ↦ by
    rw [ndWeight_def, ite_eq_right_iff.mpr fun h0 ↦ absurd (Set.mem_singleton_iff.mpr h0) hu.2]

/-- Measurability of `ndWeight` on rescaled boxes
$[-s_1 \pi, s_1 \pi] \times [-s_2 \pi, s_2 \pi]$. -/
theorem aestronglyMeasurable_ndWeight_rescaled {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    AEStronglyMeasurable (fun u : ℝ × ℝ ↦ ndWeight v₁ v₂ L f (u.1 / s₁, u.2 / s₂))
      (volume.restrict (Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ
        Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi))) := by
  refine aestronglyMeasurable_of_continuousOn_sdiff_null (measurableSet_Icc.prod measurableSet_Icc)
    (measurableSet_singleton (0, 0))
    (by
      rw [show ({((0 : ℝ), (0 : ℝ))} : Set (ℝ × ℝ)) = {(0 : ℝ)} ×ˢ {(0 : ℝ)} by
          ext ⟨a, b⟩; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]) ?_
  refine (continuousOn_ndWeight_sdiff_zero hF).comp
    ((continuous_fst.div_const s₁).prodMk (continuous_snd.div_const s₂)).continuousOn
    fun u ⟨hu, hne⟩ ↦ ⟨?_, fun h0 ↦ hne (Prod.ext
      (div_eq_zero_iff.mp (congrArg Prod.fst h0) |>.resolve_right hs₁.ne')
      (div_eq_zero_iff.mp (congrArg Prod.snd h0) |>.resolve_right hs₂.ne'))⟩
  exact mem_piBox_iff.mpr
    ⟨abs_le.mp (by
        rw [abs_div, abs_of_pos hs₁, div_le_iff₀ hs₁]
        exact (abs_le.mpr ⟨by linarith [hu.1.1], hu.1.2⟩).trans_eq (mul_comm _ _)),
     abs_le.mp (by
        rw [abs_div, abs_of_pos hs₂, div_le_iff₀ hs₂]
        exact (abs_le.mpr ⟨by linarith [hu.2.1], hu.2.2⟩).trans_eq (mul_comm _ _))⟩

/-- Measurability of `ndWeight` on $\Pi^2$. -/
theorem aestronglyMeasurable_ndWeight_piBox {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) :
    AEStronglyMeasurable (ndWeight v₁ v₂ L f) (volume.restrict piBox) := by
  have hm := aestronglyMeasurable_ndWeight_rescaled hF zero_lt_one zero_lt_one
  simp only [neg_one_mul, one_mul, div_one, ← piBox_def] at hm
  exact hm

/-- Measurability of $\mathbf{u} \mapsto \widetilde{T}(u_1 / s_1, 0)$ on rescaled boxes. -/
theorem aestronglyMeasurable_ndWeight_fst_rescaled {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) :
    AEStronglyMeasurable (fun u : ℝ × ℝ ↦ ndWeight v₁ v₂ L f (u.1 / s₁, 0))
      (volume.restrict (Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ
        Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi))) := by
  refine aestronglyMeasurable_of_continuousOn_sdiff_null (measurableSet_Icc.prod measurableSet_Icc)
    ((measurableSet_singleton (0 : ℝ)).prod MeasurableSet.univ)
    (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]) ?_
  refine (continuousOn_ndWeight_sdiff_zero hF).comp
    ((continuous_fst.div_const s₁).prodMk continuous_const).continuousOn
    fun u ⟨hu, hne⟩ ↦ ⟨?_, fun h0 ↦ hne ⟨div_eq_zero_iff.mp (congrArg Prod.fst h0)
      |>.resolve_right hs₁.ne', trivial⟩⟩
  exact mem_piBox_iff.mpr
    ⟨abs_le.mp (by
        rw [abs_div, abs_of_pos hs₁, div_le_iff₀ hs₁]
        exact (abs_le.mpr ⟨by linarith [hu.1.1], hu.1.2⟩).trans_eq (mul_comm _ _)),
     ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩

/-- Measurability of $\mathbf{u} \mapsto \widetilde{T}(0, u_2 / s_2)$ on rescaled boxes. -/
theorem aestronglyMeasurable_ndWeight_snd_rescaled {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) {s₁ s₂ : ℝ} (hs₂ : 0 < s₂) :
    AEStronglyMeasurable (fun u : ℝ × ℝ ↦ ndWeight v₁ v₂ L f (0, u.2 / s₂))
      (volume.restrict (Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ
        Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi))) := by
  refine aestronglyMeasurable_of_continuousOn_sdiff_null (measurableSet_Icc.prod measurableSet_Icc)
    (MeasurableSet.univ.prod (measurableSet_singleton (0 : ℝ)))
    (by rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]) ?_
  refine (continuousOn_ndWeight_sdiff_zero hF).comp
    (continuous_const.prodMk (continuous_snd.div_const s₂)).continuousOn
    fun u ⟨hu, hne⟩ ↦ ⟨?_, fun h0 ↦ hne ⟨trivial, div_eq_zero_iff.mp (congrArg Prod.snd h0)
      |>.resolve_right hs₂.ne'⟩⟩
  exact mem_piBox_iff.mpr
    ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
     abs_le.mp (by
        rw [abs_div, abs_of_pos hs₂, div_le_iff₀ hs₂]
        exact (abs_le.mpr ⟨by linarith [hu.2.1], hu.2.2⟩).trans_eq (mul_comm _ _))⟩

/-- Pointwise axis continuity $\widetilde{T}(u_1, u_2 / \lambda^\beta) - \widetilde{T}(u_1, 0)
\to 0$ for fixed $u_1 \in [-\pi, \pi] \setminus \{0\}$. -/
theorem tendsto_ndWeight_fst_fixed {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) {beta : ℝ} (hbeta : 0 < beta)
    {u₁ u₂ : ℝ} (hu₁_mem : u₁ ∈ Set.Icc (-Real.pi) Real.pi) (hu₁ : u₁ ≠ 0) :
    Tendsto (fun lam : ℝ ↦
        ndWeight v₁ v₂ L f (u₁, u₂ / lam ^ beta) - ndWeight v₁ v₂ L f (u₁, 0))
      atTop (𝓝 0) := by
  have harg : Tendsto (fun lam : ℝ ↦ (u₁, u₂ / lam ^ beta)) atTop (𝓝 (u₁, 0)) := by
    rw [nhds_prod_eq]
    exact tendsto_const_nhds.prodMk
      ((tendsto_const_nhds (x := u₂)).div_atTop (tendsto_rpow_atTop hbeta))
  have hu₁0_pi : (u₁, (0 : ℝ)) ∈ piBox := mem_piBox_iff.mpr
    ⟨hu₁_mem, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  have hu₁0_ne : (u₁, (0 : ℝ)) ≠ (0, 0) := fun h ↦ hu₁ (congrArg Prod.fst h)
  have hpi : ∀ᶠ lam : ℝ in atTop, (u₁, u₂ / lam ^ beta) ∈ piBox := by
    filter_upwards [(tendsto_rpow_atTop hbeta).eventually
      (eventually_gt_atTop (|u₂| / Real.pi + 1))] with lam hlam
    have hlt : |u₂| / Real.pi < lam ^ beta := lt_trans (lt_add_one _) hlam
    have hlb : 0 < lam ^ beta := lt_of_le_of_lt (by positivity) hlt
    have h2 : |u₂ / lam ^ beta| ≤ Real.pi := by
      rw [abs_div, abs_of_pos hlb, div_le_iff₀ hlb]
      exact ((div_lt_iff₀ Real.pi_pos).mp hlt).le.trans_eq (mul_comm _ _)
    exact mem_piBox_iff.mpr ⟨hu₁_mem, abs_le.mp h2⟩
  have hL : Tendsto (fun lam : ℝ ↦ L (u₁, u₂ / lam ^ beta)) atTop (𝓝 (L (u₁, 0))) :=
    (hF.cont_L.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hu₁0_ne)).tendsto.comp harg
  have hT : Tendsto (fun lam : ℝ ↦ ndQuot v₁ v₂ L f (u₁, u₂ / lam ^ beta)) atTop
      (𝓝 (ndQuot v₁ v₂ L f (u₁, 0))) :=
    (continuousOn_ndQuot hF (u₁, 0) hu₁0_pi).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg hpi)
  have hW : Tendsto (fun lam : ℝ ↦ ndWeight v₁ v₂ L f (u₁, u₂ / lam ^ beta)) atTop
      (𝓝 (ndWeight v₁ v₂ L f (u₁, 0))) := by
    have hlim_eq : ndWeight v₁ v₂ L f (u₁, 0) = L (u₁, 0) * ndQuot v₁ v₂ L f (u₁, 0) := by
      simp only [ndWeight_def, hu₁0_ne, ↓reduceIte]
    rw [hlim_eq]
    refine (hL.mul hT).congr fun lam ↦ ?_
    have hne : (u₁, u₂ / lam ^ beta) ≠ (0, 0) := fun h ↦ hu₁ (congrArg Prod.fst h)
    simp only [ndWeight_def, hne, ↓reduceIte]
  simpa using hW.sub (tendsto_const_nhds (x := ndWeight v₁ v₂ L f (u₁, 0)))

end Papers.arxiv_2301_02015
