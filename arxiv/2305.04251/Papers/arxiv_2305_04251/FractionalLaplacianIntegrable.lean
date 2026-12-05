module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianni Pagnini and Claudio Runfola,
   "Mellin definition of the fractional Laplacian", arXiv:2305.04251v1 (main.tex, 2023-05-07),
   https://arxiv.org/abs/2305.04251v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2305_04251.FractionalLaplacian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Fourier.Inversion

/-!
# Integrability, Fourier Multiplier Law, and Ormerod Identity for `\mathcal{L}_\alpha f`

This module establishes continuity, uniform boundedness, `L¹` integrability, the Fourier
multiplier laws (`\eqref{eq:fourier}`), radial invariance of `\mathcal{L}_\alpha f` (`0 < α < 2`),
and Ormerod's functional equation (`\eqref{eq:th2}`) for integrable radial functions from
Gianni Pagnini and Claudio Runfola, *Mellin definition of the fractional Laplacian*
(`arXiv:2305.04251`, `main.tex`, Sections 1, 2, and 3.1).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform Pointwise RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2305_04251

/-! ### `L¹` integrability, Fourier multiplier identity (`\eqref{eq:fourier}`), and radiality -/

section FractionalLaplacianProperties

private lemma heatKernel_eq {n : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.heatKernel t y =
      (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (4 * t)) := by
  rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]

private lemma integrable_symbol_mul_fourier {n : ℕ} {α : ℝ} (hα : 0 < α)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (fun κ : EuclideanSpace ℝ (Fin n) ↦
      -(TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ : ℂ) * 𝓕 f κ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (α + (n : ℝ))
  obtain ⟨C₀, _, hC₀⟩ := (𝓕 f).decay 0 0
  obtain ⟨Cₖ, _, hCₖ⟩ := (𝓕 f).decay k 0
  let C : ℝ := (2 : ℝ) ^ k * (C₀ + Cₖ)
  have hdom : Integrable (fun κ : EuclideanSpace ℝ (Fin n) ↦
      (2 * Real.pi) ^ α * C * (1 + ‖κ‖) ^ (-((k : ℝ) - α))) := by
    have hint : Integrable (fun κ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖κ‖) ^ (-((k : ℝ) - α))) :=
      integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; linarith)
    exact hint.const_mul ((2 * Real.pi) ^ α * C)
  have hmeas : AEStronglyMeasurable (fun κ : EuclideanSpace ℝ (Fin n) ↦
      -(TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ : ℂ) * 𝓕 f κ) volume := by
    have hcont : Continuous fun κ : EuclideanSpace ℝ (Fin n) ↦
        -(TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ : ℂ) * 𝓕 f κ :=
      (Complex.continuous_ofReal.comp
        (TauCeti.PDE.continuous_fractionalLaplacianSymbol (by positivity))).neg.mul (𝓕 f).continuous
    exact hcont.aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun κ ↦ ?_)
  have h2pi_nn : 0 ≤ 2 * Real.pi := by positivity
  have hsym_eq : TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ = (2 * Real.pi * ‖κ‖) ^ α := by
    rw [TauCeti.PDE.fractionalLaplacianSymbol_apply]
    congr 1; ring
  have hdec0 := hC₀ κ
  have hdeck := hCₖ κ
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hdec0 hdeck
  have h1pow_le : (1 + ‖κ‖) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖κ‖ ^ k) := by
    have hle : 1 + ‖κ‖ ≤ 2 * max 1 ‖κ‖ := by
      have := le_max_left (1 : ℝ) ‖κ‖; have := le_max_right (1 : ℝ) ‖κ‖; linarith
    calc (1 + ‖κ‖) ^ k ≤ (2 * max 1 ‖κ‖) ^ k := pow_le_pow_left₀ (by positivity) hle k
      _ = (2 : ℝ) ^ k * (max 1 ‖κ‖) ^ k := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ k * (1 + ‖κ‖ ^ k) := by
          gcongr
          rcases le_total (1 : ℝ) ‖κ‖ with h1 | h1
          · rw [max_eq_right h1]; linarith
          · rw [max_eq_left h1, one_pow]; linarith [pow_nonneg (norm_nonneg κ) k]
  have hpoly_bound : (1 + ‖κ‖) ^ k * ‖(𝓕 f) κ‖ ≤ C := by
    dsimp only [C]
    calc (1 + ‖κ‖) ^ k * ‖(𝓕 f) κ‖
        ≤ ((2 : ℝ) ^ k * (1 + ‖κ‖ ^ k)) * ‖(𝓕 f) κ‖ :=
          mul_le_mul_of_nonneg_right h1pow_le (norm_nonneg _)
      _ = (2 : ℝ) ^ k * (‖(𝓕 f) κ‖ + ‖κ‖ ^ k * ‖(𝓕 f) κ‖) := by ring
      _ ≤ (2 : ℝ) ^ k * (C₀ + Cₖ) := by gcongr
  rw [norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (TauCeti.PDE.fractionalLaplacianSymbol_nonneg _ _), hsym_eq,
    Real.mul_rpow h2pi_nn (norm_nonneg κ)]
  have hnorm_le : ‖κ‖ ^ α ≤ (1 + ‖κ‖) ^ α :=
    Real.rpow_le_rpow (norm_nonneg κ) (le_add_of_nonneg_left zero_le_one) hα.le
  have h1pos : 0 < 1 + ‖κ‖ := by positivity
  have hF_le : ‖𝓕 f κ‖ ≤ C * (1 + ‖κ‖) ^ (-(k : ℝ)) := by
    have hpos : 0 < (1 + ‖κ‖) ^ k := pow_pos h1pos k
    rw [Real.rpow_neg h1pos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact hpoly_bound
  calc (2 * Real.pi) ^ α * ‖κ‖ ^ α * ‖𝓕 f κ‖
      ≤ (2 * Real.pi) ^ α * (1 + ‖κ‖) ^ α * (C * (1 + ‖κ‖) ^ (-(k : ℝ))) := by gcongr
    _ = (2 * Real.pi) ^ α * C * ((1 + ‖κ‖) ^ α * (1 + ‖κ‖) ^ (-(k : ℝ))) := by ring
    _ = (2 * Real.pi) ^ α * C * (1 + ‖κ‖) ^ (-((k : ℝ) - α)) := by
        rw [← Real.rpow_add h1pos]; congr 2; ring

private lemma ae_ne_zero_euclideanSpace {n : ℕ} (hn : 0 < n) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨radialUnitVec n hn, 0, fun h ↦ by
      have h1 := norm_radialUnitVec hn
      rw [h, norm_zero] at h1
      exact zero_ne_one h1⟩⟩
  rw [ae_iff]; simp

private noncomputable def unitHeatKernel {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.pi ^ (-(n : ℝ) / 2) * Real.exp (-‖w‖ ^ 2)

private lemma unitHeatKernel_pos {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    0 < unitHeatKernel w := by
  dsimp only [unitHeatKernel]
  positivity

private lemma integrable_norm_sq_mul_exp_neg_mul_sq {n : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-b * ‖w‖ ^ 2) * ‖w‖ ^ 2) := by
  have hb_re : 0 < ((b : ℝ) : ℂ).re := by simpa using hb
  let g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := SchwartzMap.gaussian hb_re
  obtain ⟨k, hk⟩ := exists_nat_gt ((n : ℝ) + 2)
  obtain ⟨C₀, _, hC₀⟩ := g.decay 0 0
  obtain ⟨Cₖ, _, hCₖ⟩ := g.decay k 0
  let C : ℝ := (2 : ℝ) ^ k * (C₀ + Cₖ)
  have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ C * (1 + ‖w‖) ^ (-((k : ℝ) - 2))) :=
    (integrable_one_add_norm (E := EuclideanSpace ℝ (Fin n)) (μ := volume)
      (r := (k : ℝ) - 2) (by rw [finrank_euclideanSpace_fin]; linarith)).const_mul C
  have hmeas : AEStronglyMeasurable
      (fun w : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-b * ‖w‖ ^ 2) * ‖w‖ ^ 2) volume := by
    have hc : Continuous fun w : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-b * ‖w‖ ^ 2) * ‖w‖ ^ 2 := by
      fun_prop
    exact hc.aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun w ↦ ?_)
  have h1pos : 0 < 1 + ‖w‖ := by positivity
  have hdec0 := hC₀ w
  have hdeck := hCₖ w
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, g, SchwartzMap.gaussian_apply,
    Complex.norm_exp] at hdec0 hdeck
  have hre : (-(b : ℂ) * (‖w‖ : ℂ) ^ 2).re = -b * ‖w‖ ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre] at hdec0 hdeck
  have h1pow : (1 + ‖w‖) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖w‖ ^ k) := by
    have hle : 1 + ‖w‖ ≤ 2 * max 1 ‖w‖ := by
      have := le_max_left (1 : ℝ) ‖w‖; have := le_max_right (1 : ℝ) ‖w‖; linarith
    calc (1 + ‖w‖) ^ k ≤ (2 * max 1 ‖w‖) ^ k := pow_le_pow_left₀ (by positivity) hle k
      _ = (2 : ℝ) ^ k * (max 1 ‖w‖) ^ k := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ k * (1 + ‖w‖ ^ k) := by
          gcongr
          rcases le_total (1 : ℝ) ‖w‖ with h1 | h1
          · rw [max_eq_right h1]; linarith
          · rw [max_eq_left h1, one_pow]; linarith [pow_nonneg (norm_nonneg w) k]
  have hpoly : (1 + ‖w‖) ^ k * Real.exp (-b * ‖w‖ ^ 2) ≤ C := by
    dsimp only [C]
    calc (1 + ‖w‖) ^ k * Real.exp (-b * ‖w‖ ^ 2)
        ≤ ((2 : ℝ) ^ k * (1 + ‖w‖ ^ k)) * Real.exp (-b * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_right h1pow (Real.exp_pos _).le
      _ = (2 : ℝ) ^ k * (Real.exp (-b * ‖w‖ ^ 2) + ‖w‖ ^ k * Real.exp (-b * ‖w‖ ^ 2)) := by ring
      _ ≤ (2 : ℝ) ^ k * (C₀ + Cₖ) := by gcongr
  have hexp_le : Real.exp (-b * ‖w‖ ^ 2) ≤ C * (1 + ‖w‖) ^ (-(k : ℝ)) := by
    have hpos : 0 < (1 + ‖w‖) ^ k := pow_pos h1pos k
    rw [Real.rpow_neg h1pos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact hpoly
  have hsq_le : ‖w‖ ^ 2 ≤ (1 + ‖w‖) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith [norm_nonneg w]
  have hnn : 0 ≤ Real.exp (-b * ‖w‖ ^ 2) * ‖w‖ ^ 2 :=
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  calc Real.exp (-b * ‖w‖ ^ 2) * ‖w‖ ^ 2
      ≤ (C * (1 + ‖w‖) ^ (-(k : ℝ))) * (1 + ‖w‖) ^ (2 : ℝ) := by gcongr
    _ = C * ((1 + ‖w‖) ^ (-(k : ℝ)) * (1 + ‖w‖) ^ (2 : ℝ)) := by ring
    _ = C * (1 + ‖w‖) ^ (-((k : ℝ) - 2)) := by
        rw [← Real.rpow_add h1pos]
        congr 2
        ring

private lemma integrable_unitHeatKernel_mul_norm_sq {n : ℕ} :
    Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ unitHeatKernel w * ‖w‖ ^ 2) := by
  have hg := integrable_norm_sq_mul_exp_neg_mul_sq (n := n) zero_lt_one
  refine (hg.const_mul (Real.pi ^ (-(n : ℝ) / 2))).congr (Eventually.of_forall fun w ↦ ?_)
  simp only [unitHeatKernel]
  ring_nf

private lemma integral_heatKernel_mul_norm_sq {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ y : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel t y * ‖y‖ ^ 2 =
      (4 * t) * ∫ w : EuclideanSpace ℝ (Fin n), unitHeatKernel w * ‖w‖ ^ 2 := by
  let c : ℝ := 2 * Real.sqrt t
  have hc : 0 < c := by positivity
  have : NeZero c := ⟨hc.ne'⟩
  have hmap : Measure.map (fun w : EuclideanSpace ℝ (Fin n) ↦ c • w) volume =
      ENNReal.ofReal (|c⁻¹| ^ n) • volume := by
    ext s hs
    have hpre : (fun x : EuclideanSpace ℝ (Fin n) ↦ c • x) ⁻¹' s = c⁻¹ • s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_smul_set]
      constructor
      · intro hx; exact ⟨c • x, hx, inv_smul_smul₀ hc.ne' x⟩
      · rintro ⟨y, hy, rfl⟩; simpa [smul_inv_smul₀ hc.ne'] using hy
    rw [Measure.map_apply (measurable_const_smul c) hs, hpre, smul_apply, smul_eq_mul,
      Measure.addHaar_smul volume c⁻¹ s, finrank_euclideanSpace_fin]
    simp only [abs_pow]
  have hmeas_emb : MeasurableEmbedding (fun w : EuclideanSpace ℝ (Fin n) ↦ c • w) :=
    (Homeomorph.smulOfNeZero c hc.ne').isClosedEmbedding.measurableEmbedding
  have hchange : (∫ y : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel t y * ‖y‖ ^ 2) =
      |c| ^ n * ∫ w : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel t (c • w) * ‖c • w‖ ^ 2 := by
    have h1 := hmeas_emb.integral_map (μ := volume)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ TauCeti.heatKernel t y * ‖y‖ ^ 2)
    rw [hmap, integral_smul_measure] at h1
    rw [ENNReal.toReal_ofReal (pow_nonneg (abs_nonneg _) _), smul_eq_mul] at h1
    have hinv_pow : |c⁻¹| ^ n * |c| ^ n = 1 := by
      rw [← mul_pow, abs_inv, inv_mul_cancel₀ (abs_pos.mpr hc.ne').ne', one_pow]
    calc ∫ y : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel t y * ‖y‖ ^ 2
        = 1 * ∫ y : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel t y * ‖y‖ ^ 2 := (one_mul _).symm
      _ = |c| ^ n *
            (|c⁻¹| ^ n * ∫ y : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel t y * ‖y‖ ^ 2) := by
          rw [← mul_assoc, mul_comm (|c| ^ n), hinv_pow]
      _ = |c| ^ n * ∫ w : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel t (c • w) * ‖c • w‖ ^ 2 := by
          rw [h1]
  rw [hchange, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  have hcsq : c ^ 2 = 4 * t := by
    dsimp only [c]
    rw [mul_pow, Real.sq_sqrt ht.le]
    ring
  have hnorm_cw : ‖c • w‖ ^ 2 = (4 * t) * ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow, hcsq]
  have hpref : |c| ^ n * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) = Real.pi ^ (-(n : ℝ) / 2) := by
    rw [abs_of_pos hc, ← Real.rpow_natCast c n]
    have hc_rpow : c ^ (n : ℝ) = (4 * t) ^ ((n : ℝ) / 2) := by
      have hsq_rpow : (c ^ (2 : ℝ)) ^ ((n : ℝ) / 2) = c ^ (n : ℝ) := by
        rw [← Real.rpow_mul hc.le]
        congr 1; ring
      rw [← hsq_rpow, Real.rpow_two, hcsq]
    rw [hc_rpow, Real.mul_rpow (by positivity) ht.le, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    have ht_cancel : t ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add ht]
      have hexp : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
      rw [hexp, Real.rpow_zero]
    have h4_cancel : (4 : ℝ) ^ ((n : ℝ) / 2) * (4 : ℝ) ^ (-(n : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
      have hexp : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
      rw [hexp, Real.rpow_zero]
    calc ((4 : ℝ) ^ ((n : ℝ) / 2) * t ^ ((n : ℝ) / 2)) *
          (((4 : ℝ) ^ (-(n : ℝ) / 2) * Real.pi ^ (-(n : ℝ) / 2)) * t ^ (-(n : ℝ) / 2))
        = ((4 : ℝ) ^ ((n : ℝ) / 2) * (4 : ℝ) ^ (-(n : ℝ) / 2)) *
            (t ^ ((n : ℝ) / 2) * t ^ (-(n : ℝ) / 2)) * Real.pi ^ (-(n : ℝ) / 2) := by ring
      _ = Real.pi ^ (-(n : ℝ) / 2) := by
          rw [h4_cancel, ht_cancel, one_mul, one_mul]
  simp only [heatKernel_eq, unitHeatKernel]
  rw [hnorm_cw]
  have hexp_arg : -((4 * t) * ‖w‖ ^ 2) / (4 * t) = -‖w‖ ^ 2 := by
    field_simp [ht.ne']
  rw [hexp_arg]
  calc |c| ^ n * ((4 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖w‖ ^ 2) * ((4 * t) * ‖w‖ ^ 2))
      = (4 * t) * ((|c| ^ n * (4 * Real.pi * t) ^ (-(n : ℝ) / 2)) *
          Real.exp (-‖w‖ ^ 2) * ‖w‖ ^ 2) := by ring
    _ = (4 * t) * (Real.pi ^ (-(n : ℝ) / 2) * Real.exp (-‖w‖ ^ 2) * ‖w‖ ^ 2) := by
        rw [hpref]

private lemma norm_second_diff_schwartz_le {n : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {x y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ ≤ 1) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ closedBall x 1, ‖iteratedFDeriv ℝ 2 (f : EuclideanSpace ℝ (Fin n) → ℂ) z‖ ≤ M) :
    ‖f (x + y) + f (x - y) - 2 * f x‖ ≤ 2 * M * ‖y‖ ^ 2 := by
  let g : ℝ → ℂ := fun s ↦ f (x + s • y) + f (x - s • y) - 2 * f x
  let g' : ℝ → ℂ := fun s ↦
    (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ) (x + s • y) -
      fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ) (x - s • y)) y
  have hf_sm : ContDiff ℝ (⊤ : ℕ∞) (f : EuclideanSpace ℝ (Fin n) → ℂ) := f.smooth ⊤
  have hf_diff : Differentiable ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ) :=
    hf_sm.differentiable (by simp)
  have hfd_diff : Differentiable ℝ (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ)) :=
    (hf_sm.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiable (by simp)
  have hderiv : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ x + u • y) y s := by
      simpa using ((hasDerivAt_id s).smul_const y).const_add x
    have h2 : HasDerivAt (fun u : ℝ ↦ x - u • y) (-y) s := by
      simpa using ((hasDerivAt_id s).smul_const y).const_sub x
    have hf1 : HasDerivAt (fun u : ℝ ↦ f (x + u • y))
        (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ) (x + s • y) y) s :=
      (hf_diff (x + s • y)).hasFDerivAt.comp_hasDerivAt s h1
    have hf2 : HasDerivAt (fun u : ℝ ↦ f (x - u • y))
        (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ) (x - s • y) (-y)) s :=
      (hf_diff (x - s • y)).hasFDerivAt.comp_hasDerivAt s h2
    refine ((hf1.add hf2).sub_const (2 * f x)).congr_deriv ?_
    simp [g', map_neg, sub_eq_add_neg]
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1, ‖g' s‖ ≤ 2 * M * ‖y‖ ^ 2 := by
    intro s hs
    have hconv : Convex ℝ (closedBall x 1) := convex_closedBall x 1
    have hmem1 : x + s • y ∈ closedBall x 1 := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      nlinarith [hs.1, hs.2, norm_nonneg y]
    have hmem2 : x - s • y ∈ closedBall x 1 := by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hs.1]
      nlinarith [hs.1, hs.2, norm_nonneg y]
    have hfd_bound : ∀ z ∈ closedBall x 1,
        ‖fderiv ℝ (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ)) z‖ ≤ M := by
      intro z hz
      let e₁ := (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin n)) ℂ).symm
      have heq1 : iteratedFDeriv ℝ 1 (f : EuclideanSpace ℝ (Fin n) → ℂ) =
          e₁.toContinuousLinearMap ∘ fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ) := by
        ext w m
        simp [e₁, iteratedFDeriv_one_apply]
      have h1 : fderiv ℝ (iteratedFDeriv ℝ 1 (f : EuclideanSpace ℝ (Fin n) → ℂ)) z =
          e₁.toContinuousLinearMap.comp
            (fderiv ℝ (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ)) z) := by
        rw [heq1]
        exact (e₁.toContinuousLinearMap.hasFDerivAt.comp z (hfd_diff z).hasFDerivAt).fderiv
      have hnorm1 : ‖fderiv ℝ (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ)) z‖ ≤
          ‖fderiv ℝ (iteratedFDeriv ℝ 1 (f : EuclideanSpace ℝ (Fin n) → ℂ)) z‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
        have hv : ‖e₁ ((fderiv ℝ (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ)) z) v)‖ =
            ‖(fderiv ℝ (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ)) z) v‖ := e₁.norm_map _
        have hcomp_v : (e₁.toContinuousLinearMap.comp
            (fderiv ℝ (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ)) z)) v =
            e₁ ((fderiv ℝ (fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ)) z) v) := rfl
        rw [← hv, ← hcomp_v, ← h1]
        exact ContinuousLinearMap.le_opNorm _ v
      have h2 : ‖fderiv ℝ (iteratedFDeriv ℝ 1 (f : EuclideanSpace ℝ (Fin n) → ℂ)) z‖ =
          ‖iteratedFDeriv ℝ 2 (f : EuclideanSpace ℝ (Fin n) → ℂ) z‖ := by
        rw [show (2 : ℕ) = 1 + 1 from rfl,
          iteratedFDeriv_succ_eq_comp_left (f := (f : EuclideanSpace ℝ (Fin n) → ℂ)) (n := 1)]
        simp
      exact hnorm1.trans (h2.trans_le (hM z hz))
    have hmvt := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hfd_diff z).hasFDerivAt.hasFDerivWithinAt) hfd_bound hmem2 hmem1
    have hdiff_pt : (x + s • y) - (x - s • y) = (2 * s) • y := by module
    rw [hdiff_pt, norm_smul, Real.norm_of_nonneg (by linarith [hs.1])] at hmvt
    calc ‖g' s‖
        ≤ ‖fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ) (x + s • y) -
            fderiv ℝ (f : EuclideanSpace ℝ (Fin n) → ℂ) (x - s • y)‖ * ‖y‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * (2 * s * ‖y‖)) * ‖y‖ := by gcongr
      _ = (2 * M * ‖y‖ ^ 2) * s := by ring
      _ ≤ (2 * M * ‖y‖ ^ 2) * 1 := by gcongr; exact hs.2
      _ = 2 * M * ‖y‖ ^ 2 := mul_one _
  have hmvt1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) hbound (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g, two_mul]
  have hg1 : g 1 = f (x + y) + f (x - y) - 2 * f x := by simp [g]
  simpa [hg1, hg0] using hmvt1

private lemma fourierChar_smul_eq' (t : ℝ) (z : ℂ) :
    𝐞 t • z = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) * z := by
  rw [Circle.smul_def, Real.fourierChar_apply, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring_nf

private noncomputable def euclInnerL (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v x : EuclideanSpace ℝ (Fin n) ↦ -⟪v, x⟫)
    (fun _ _ _ ↦ by rw [inner_add_left]; ring)
    (fun _ _ _ ↦ by simp [inner_smul_left])
    (fun _ _ _ ↦ by rw [inner_add_right]; ring)
    (fun _ _ _ ↦ by rw [inner_smul_right]; ring)

/-- Continuity of `fractionalLaplacian α f` on `EuclideanSpace ℝ (Fin n)` for `0 < α`. -/
theorem continuous_fractionalLaplacian {n : ℕ} {α : ℝ} (hα : 0 < α)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Continuous (fractionalLaplacian α f) := by
  have hint := integrable_symbol_mul_fourier hα f
  have heq : fractionalLaplacian α f = VectorFourier.fourierIntegral Real.fourierChar volume
      (euclInnerL n) (fun κ : EuclideanSpace ℝ (Fin n) ↦
        -(TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ : ℂ) * 𝓕 f κ) := by
    ext x
    rw [fractionalLaplacian_def, Real.fourierInv_eq]
    dsimp [VectorFourier.fourierIntegral, euclInnerL]
    simp only [neg_neg]
  rw [heq]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by dsimp [euclInnerL]; fun_prop) hint

/-- Uniform boundedness of `fractionalLaplacian α f` on `EuclideanSpace ℝ (Fin n)` for `0 < α`. -/
theorem bounded_fractionalLaplacian {n : ℕ} {α : ℝ} (_hα : 0 < α)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclideanSpace ℝ (Fin n), ‖fractionalLaplacian α f x‖ ≤ C := by
  refine ⟨∫ κ : EuclideanSpace ℝ (Fin n),
      ‖-(TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ : ℂ) * 𝓕 f κ‖,
    integral_nonneg fun _ ↦ norm_nonneg _, fun x ↦ ?_⟩
  rw [fractionalLaplacian_def, Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1 with κ
  simp [Circle.norm_smul]

private lemma heatPropagator_sub_self_eq_second_diff {n : ℕ} {t : ℝ} (ht : 0 < t)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    heatPropagator t f x - f x =
      (1 / 2 : ℂ) * ∫ y : EuclideanSpace ℝ (Fin n),
        (TauCeti.heatKernel t y : ℂ) * (f (x + y) + f (x - y) - 2 * f x) := by
  have hconv := heatPropagator_eq_conv ht f x
  have hsym_int : (∫ y : EuclideanSpace ℝ (Fin n), (TauCeti.heatKernel t y : ℂ) * f (x - y)) =
      ∫ y : EuclideanSpace ℝ (Fin n), (TauCeti.heatKernel t y : ℂ) * f (x + y) := by
    rw [← integral_neg_eq_self]
    congr 1 with y
    simp [heatKernel_eq, sub_neg_eq_add]
  have hhk_c : (∫ y : EuclideanSpace ℝ (Fin n), (TauCeti.heatKernel t y : ℂ)) = 1 := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm
      (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin n)) ht)
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [hcomm, TauCeti.integral_heatKernel ht, Complex.ofReal_one]
  have hconst_int : (∫ y : EuclideanSpace ℝ (Fin n), (TauCeti.heatKernel t y : ℂ) * f x) = f x := by
    rw [integral_mul_const, hhk_c, one_mul]
  have hint_sub : Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t y : ℂ) * f (x - y)) := by
    obtain ⟨B, _, hB⟩ := f.decay 0 0
    have hmeas : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t y : ℂ) * f (x - y)) volume := by
      have hc1 : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t y : ℂ) := by
        simp only [heatKernel_eq]; fun_prop
      exact (hc1.mul (f.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    refine ((TauCeti.integrable_heatKernel ht).mul_const B).mono' hmeas
      (Eventually.of_forall fun y ↦ ?_)
    have hb := hB (x - y)
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hb
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (TauCeti.heatKernel_pos ht y).le]
    exact mul_le_mul_of_nonneg_left hb (TauCeti.heatKernel_pos ht y).le
  have hint_add : Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t y : ℂ) * f (x + y)) := by
    have hcomp := hint_sub.comp_neg
    refine hcomp.congr (Eventually.of_forall fun y ↦ ?_)
    simp [heatKernel_eq, sub_neg_eq_add]
  have hint_const : Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t y : ℂ) * f x) := by
    have hmeas : AEStronglyMeasurable
        (fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t y : ℂ) * f x) volume := by
      have hc1 : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t y : ℂ) := by
        simp only [heatKernel_eq]; fun_prop
      exact (hc1.mul continuous_const).aestronglyMeasurable
    refine ((TauCeti.integrable_heatKernel ht).mul_const ‖f x‖).mono' hmeas
      (Eventually.of_forall fun y ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (TauCeti.heatKernel_pos ht y).le]
  have hint_2const : Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t y : ℂ) * (2 * f x)) := by
    refine (hint_const.const_mul (2 : ℂ)).congr (Eventually.of_forall fun y ↦ ?_)
    ring
  have hsplit : (∫ y : EuclideanSpace ℝ (Fin n),
        (TauCeti.heatKernel t y : ℂ) * (f (x + y) + f (x - y) - 2 * f x)) =
      (∫ y : EuclideanSpace ℝ (Fin n), (TauCeti.heatKernel t y : ℂ) * f (x + y)) +
        (∫ y : EuclideanSpace ℝ (Fin n), (TauCeti.heatKernel t y : ℂ) * f (x - y)) -
        (∫ y : EuclideanSpace ℝ (Fin n), (TauCeti.heatKernel t y : ℂ) * (2 * f x)) := by
    have hrew : (fun y : EuclideanSpace ℝ (Fin n) ↦
          (TauCeti.heatKernel t y : ℂ) * (f (x + y) + f (x - y) - 2 * f x)) =
        fun y ↦
          ((TauCeti.heatKernel t y : ℂ) * f (x + y) + (TauCeti.heatKernel t y : ℂ) * f (x - y)) -
          (TauCeti.heatKernel t y : ℂ) * (2 * f x) := by
      ext y; ring
    have hint_sum : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (TauCeti.heatKernel t y : ℂ) * f (x + y) + (TauCeti.heatKernel t y : ℂ) * f (x - y)) :=
      hint_add.add hint_sub
    rw [hrew, integral_sub hint_sum hint_2const, integral_add hint_add hint_sub]
  have h2const_val :
      (∫ y : EuclideanSpace ℝ (Fin n), (TauCeti.heatKernel t y : ℂ) * (2 * f x)) = 2 * f x := by
    have hrew : (fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t y : ℂ) * (2 * f x)) =
        fun y ↦ (2 : ℂ) * ((TauCeti.heatKernel t y : ℂ) * f x) := by
      ext y; ring
    rw [hrew, integral_const_mul, hconst_int]
  rw [hsplit, ← hsym_int, h2const_val, ← hconv]
  ring

private lemma exists_integral_norm_heatPropagator_sub_le {n : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ∫ x : EuclideanSpace ℝ (Fin n), ‖heatPropagator t f x - f x‖ ≤ C * t := by
  obtain ⟨k, hk⟩ := exists_nat_gt (n : ℝ)
  obtain ⟨C₀, _, hC₀⟩ := f.decay 0 2
  obtain ⟨Cₖ, _, hCₖ⟩ := f.decay k 2
  let C₂ : ℝ := (2 : ℝ) ^ k * (C₀ + Cₖ)
  let M : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    C₂ * (2 : ℝ) ^ k * (1 + ‖x‖) ^ (-(k : ℝ))
  have hM0 : ∀ x, 0 ≤ M x := fun x ↦ by
    dsimp only [M, C₂]
    positivity
  have hM_int : Integrable M := by
    have hint := integrable_one_add_norm (E := EuclideanSpace ℝ (Fin n)) (μ := volume)
      (r := (k : ℝ)) (by rw [finrank_euclideanSpace_fin]; exact hk)
    exact hint.const_mul (C₂ * (2 : ℝ) ^ k)
  have hM_bound : ∀ (x z : EuclideanSpace ℝ (Fin n)), z ∈ closedBall x 1 →
      ‖iteratedFDeriv ℝ 2 (f : EuclideanSpace ℝ (Fin n) → ℂ) z‖ ≤ M x := by
    intro x z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have h1pos_z : 0 < 1 + ‖z‖ := by positivity
    have h1pos_x : 0 < 1 + ‖x‖ := by positivity
    have h1pow_le : (1 + ‖z‖) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖z‖ ^ k) := by
      have hle : 1 + ‖z‖ ≤ 2 * max 1 ‖z‖ := by
        have := le_max_left (1 : ℝ) ‖z‖
        have := le_max_right (1 : ℝ) ‖z‖
        linarith
      calc (1 + ‖z‖) ^ k ≤ (2 * max 1 ‖z‖) ^ k := pow_le_pow_left₀ (by positivity) hle k
        _ = (2 : ℝ) ^ k * (max 1 ‖z‖) ^ k := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ k * (1 + ‖z‖ ^ k) := by
            gcongr
            rcases le_total (1 : ℝ) ‖z‖ with h1 | h1
            · rw [max_eq_right h1]; linarith
            · rw [max_eq_left h1, one_pow]; linarith [pow_nonneg (norm_nonneg z) k]
    have hdec0 := hC₀ z
    have hdeck := hCₖ z
    simp only [pow_zero, one_mul] at hdec0 hdeck
    have hpoly_z : ‖iteratedFDeriv ℝ 2 (f : EuclideanSpace ℝ (Fin n) → ℂ) z‖ ≤
        C₂ * (1 + ‖z‖) ^ (-(k : ℝ)) := by
      have hpos : 0 < (1 + ‖z‖) ^ k := pow_pos h1pos_z k
      rw [Real.rpow_neg h1pos_z.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
      dsimp only [C₂]
      calc ‖iteratedFDeriv ℝ 2 (f : EuclideanSpace ℝ (Fin n) → ℂ) z‖ * (1 + ‖z‖) ^ k
          ≤ ‖iteratedFDeriv ℝ 2 (f : EuclideanSpace ℝ (Fin n) → ℂ) z‖ *
              ((2 : ℝ) ^ k * (1 + ‖z‖ ^ k)) :=
            mul_le_mul_of_nonneg_left h1pow_le (norm_nonneg _)
        _ = (2 : ℝ) ^ k * (‖iteratedFDeriv ℝ 2 (f : EuclideanSpace ℝ (Fin n) → ℂ) z‖ +
              ‖z‖ ^ k * ‖iteratedFDeriv ℝ 2 (f : EuclideanSpace ℝ (Fin n) → ℂ) z‖) := by ring
        _ ≤ (2 : ℝ) ^ k * (C₀ + Cₖ) := by gcongr
    have hx_le : 1 + ‖x‖ ≤ 2 * (1 + ‖z‖) := by
      have htri : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
        simpa [sub_add_cancel] using norm_add_le (x - z) z
      rw [norm_sub_rev] at htri
      have hz' : ‖z - x‖ ≤ 1 := hz
      linarith [norm_nonneg z]
    have hcomp_pow : (1 + ‖z‖) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ k * (1 + ‖x‖) ^ (-(k : ℝ)) := by
      rw [Real.rpow_neg h1pos_z.le, Real.rpow_neg h1pos_x.le, Real.rpow_natCast, Real.rpow_natCast]
      have hpos_z : 0 < (1 + ‖z‖) ^ k := pow_pos h1pos_z k
      have hpos_x : 0 < (1 + ‖x‖) ^ k := pow_pos h1pos_x k
      rw [inv_le_iff_one_le_mul₀ hpos_z, mul_assoc, mul_comm (((1 + ‖x‖) ^ k)⁻¹), ← mul_assoc,
        ← div_eq_mul_inv, le_div_iff₀ hpos_x, one_mul]
      calc (1 + ‖x‖) ^ k ≤ (2 * (1 + ‖z‖)) ^ k := pow_le_pow_left₀ h1pos_x.le hx_le k
        _ = (2 : ℝ) ^ k * (1 + ‖z‖) ^ k := mul_pow _ _ _
    calc ‖iteratedFDeriv ℝ 2 (f : EuclideanSpace ℝ (Fin n) → ℂ) z‖
        ≤ C₂ * (1 + ‖z‖) ^ (-(k : ℝ)) := hpoly_z
      _ ≤ C₂ * ((2 : ℝ) ^ k * (1 + ‖x‖) ^ (-(k : ℝ))) :=
          mul_le_mul_of_nonneg_left hcomp_pow (by dsimp only [C₂]; positivity)
      _ = M x := by dsimp only [M]; ring
  let I_K : ℝ := ∫ w : EuclideanSpace ℝ (Fin n), unitHeatKernel w * ‖w‖ ^ 2
  have hI_K_nn : 0 ≤ I_K :=
    integral_nonneg fun w ↦ mul_nonneg (unitHeatKernel_pos w).le (sq_nonneg _)
  let I_f : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), ‖f x‖
  have hI_f_nn : 0 ≤ I_f := integral_nonneg fun _ ↦ norm_nonneg _
  let I_M : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), M x
  have hI_M_nn : 0 ≤ I_M := integral_nonneg hM0
  refine ⟨4 * I_K * (I_M + 2 * I_f), by positivity, fun t ht ↦ ?_⟩
  have hdiff_pw : ∀ x y : EuclideanSpace ℝ (Fin n),
      ‖f (x + y) + f (x - y) - 2 * f x‖ ≤
        (2 * M x + ‖f (x + y)‖ + ‖f (x - y)‖ + 2 * ‖f x‖) * ‖y‖ ^ 2 := by
    intro x y
    by_cases hy : ‖y‖ ≤ 1
    · have h1 := norm_second_diff_schwartz_le f hy (hM0 x) (hM_bound x)
      have hle : 2 * M x ≤ 2 * M x + ‖f (x + y)‖ + ‖f (x - y)‖ + 2 * ‖f x‖ := by
        linarith [norm_nonneg (f (x + y)), norm_nonneg (f (x - y)), norm_nonneg (f x)]
      exact h1.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
    · push Not at hy
      have h1 : 1 ≤ ‖y‖ ^ 2 := by nlinarith
      have h2norm : ‖(2 : ℂ) * f x‖ = 2 * ‖f x‖ := by rw [norm_mul, Complex.norm_ofNat]
      have htri : ‖f (x + y) + f (x - y) - 2 * f x‖ ≤
          ‖f (x + y)‖ + ‖f (x - y)‖ + 2 * ‖f x‖ := by
        calc ‖f (x + y) + f (x - y) - 2 * f x‖
            ≤ ‖f (x + y) + f (x - y)‖ + ‖(2 : ℂ) * f x‖ := norm_sub_le _ _
          _ ≤ (‖f (x + y)‖ + ‖f (x - y)‖) + 2 * ‖f x‖ := by
              rw [h2norm]; gcongr; exact norm_add_le _ _
          _ = ‖f (x + y)‖ + ‖f (x - y)‖ + 2 * ‖f x‖ := by ring
      have hle : ‖f (x + y)‖ + ‖f (x - y)‖ + 2 * ‖f x‖ ≤
          2 * M x + ‖f (x + y)‖ + ‖f (x - y)‖ + 2 * ‖f x‖ := by
        linarith [hM0 x]
      have hnonneg : 0 ≤ 2 * M x + ‖f (x + y)‖ + ‖f (x - y)‖ + 2 * ‖f x‖ := by
        linarith [hM0 x, norm_nonneg (f (x + y)), norm_nonneg (f (x - y)), norm_nonneg (f x)]
      calc ‖f (x + y) + f (x - y) - 2 * f x‖
          ≤ (‖f (x + y)‖ + ‖f (x - y)‖ + 2 * ‖f x‖) * 1 := by linarith
        _ ≤ (2 * M x + ‖f (x + y)‖ + ‖f (x - y)‖ + 2 * ‖f x‖) * ‖y‖ ^ 2 :=
            mul_le_mul hle h1 zero_le_one hnonneg
  have hK_sq_int :
      Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ TauCeti.heatKernel t y * ‖y‖ ^ 2) := by
    have hg := integrable_norm_sq_mul_exp_neg_mul_sq (n := n) (by positivity : 0 < (4 * t)⁻¹)
    refine (hg.const_mul ((4 * Real.pi * t) ^ (-(n : ℝ) / 2))).congr
      (Eventually.of_forall fun y ↦ ?_)
    simp only [heatKernel_eq, div_eq_mul_inv]
    ring_nf
  have hpw_x : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖heatPropagator t f x - f x‖ ≤
        (1 / 2 : ℝ) * (((2 * M x + 2 * ‖f x‖) * (4 * t * I_K)) +
          ∫ y : EuclideanSpace ℝ (Fin n),
            (TauCeti.heatKernel t y * ‖y‖ ^ 2) * (‖f (x + y)‖ + ‖f (x - y)‖)) := by
    intro x
    rw [heatPropagator_sub_self_eq_second_diff ht f x, norm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    obtain ⟨B, _, hB⟩ := f.decay 0 0
    have h1 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (TauCeti.heatKernel t y * ‖y‖ ^ 2) * (2 * M x + 2 * ‖f x‖)) := hK_sq_int.mul_const _
    have h2 : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (TauCeti.heatKernel t y * ‖y‖ ^ 2) * (‖f (x + y)‖ + ‖f (x - y)‖)) := by
      have hmeas2 : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦
          (TauCeti.heatKernel t y * ‖y‖ ^ 2) * (‖f (x + y)‖ + ‖f (x - y)‖)) volume := by
        have hc1 : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦
            TauCeti.heatKernel t y * ‖y‖ ^ 2 := by
          simp only [heatKernel_eq]; fun_prop
        exact (hc1.mul ((f.continuous.comp (continuous_const.add continuous_id)).norm.add
          (f.continuous.comp (continuous_const.sub continuous_id)).norm)).aestronglyMeasurable
      refine (hK_sq_int.mul_const (B + B)).mono' hmeas2 (Eventually.of_forall fun y ↦ ?_)
      have hb1 := hB (x + y)
      have hb2 := hB (x - y)
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hb1 hb2
      rw [Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg (TauCeti.heatKernel_pos ht y).le (sq_nonneg _))
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
      exact mul_le_mul_of_nonneg_left (add_le_add hb1 hb2)
        (mul_nonneg (TauCeti.heatKernel_pos ht y).le (sq_nonneg _))
    have hint_dom : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (TauCeti.heatKernel t y * ‖y‖ ^ 2) * (2 * M x + 2 * ‖f x‖) +
          (TauCeti.heatKernel t y * ‖y‖ ^ 2) * (‖f (x + y)‖ + ‖f (x - y)‖)) := h1.add h2
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_dom
      (Eventually.of_forall fun y ↦ ?_)).trans_eq ?_)
    · dsimp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (TauCeti.heatKernel_pos ht y).le]
      calc TauCeti.heatKernel t y * ‖f (x + y) + f (x - y) - 2 * f x‖
          ≤ TauCeti.heatKernel t y *
              ((2 * M x + ‖f (x + y)‖ + ‖f (x - y)‖ + 2 * ‖f x‖) * ‖y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hdiff_pw x y) (TauCeti.heatKernel_pos ht y).le
        _ = (TauCeti.heatKernel t y * ‖y‖ ^ 2) * (2 * M x + 2 * ‖f x‖) +
              (TauCeti.heatKernel t y * ‖y‖ ^ 2) * (‖f (x + y)‖ + ‖f (x - y)‖) := by ring
    · rw [integral_add h1 h2, integral_mul_const, integral_heatKernel_mul_norm_sq ht]
      ring
  have hprod_int : Integrable
      (Function.uncurry fun (x y : EuclideanSpace ℝ (Fin n)) ↦
        (TauCeti.heatKernel t y * ‖y‖ ^ 2) * (‖f (x + y)‖ + ‖f (x - y)‖))
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun (x y : EuclideanSpace ℝ (Fin n)) ↦
          (TauCeti.heatKernel t y * ‖y‖ ^ 2) * (‖f (x + y)‖ + ‖f (x - y)‖))
        (volume.prod volume) := by
      have hc : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (TauCeti.heatKernel t p.2 * ‖p.2‖ ^ 2) * (‖f (p.1 + p.2)‖ + ‖f (p.1 - p.2)‖) := by
        have hc1 : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦
            TauCeti.heatKernel t y * ‖y‖ ^ 2 := by
          simp only [heatKernel_eq]; fun_prop
        exact (hc1.comp continuous_snd).mul
          ((f.continuous.comp (continuous_fst.add continuous_snd)).norm.add
            (f.continuous.comp (continuous_fst.sub continuous_snd)).norm)
      exact hc.aestronglyMeasurable
    rw [integrable_prod_iff' hmeas]
    refine ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
    · have hint_x : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖f (x + y)‖ + ‖f (x - y)‖) :=
        (f.integrable.norm.comp_add_right y).add (f.integrable.norm.comp_sub_right y)
      simpa [Function.uncurry] using hint_x.const_mul (TauCeti.heatKernel t y * ‖y‖ ^ 2)
    · have hrew : (fun y : EuclideanSpace ℝ (Fin n) ↦
            ∫ x : EuclideanSpace ℝ (Fin n),
              ‖(TauCeti.heatKernel t y * ‖y‖ ^ 2) * (‖f (x + y)‖ + ‖f (x - y)‖)‖) =
          fun y ↦ (TauCeti.heatKernel t y * ‖y‖ ^ 2) * (2 * I_f) := by
        ext y
        have hnn : 0 ≤ TauCeti.heatKernel t y * ‖y‖ ^ 2 :=
          mul_nonneg (TauCeti.heatKernel_pos ht y).le (sq_nonneg _)
        have hrew_x : (fun x : EuclideanSpace ℝ (Fin n) ↦
              ‖(TauCeti.heatKernel t y * ‖y‖ ^ 2) * (‖f (x + y)‖ + ‖f (x - y)‖)‖) =
            fun x ↦ (TauCeti.heatKernel t y * ‖y‖ ^ 2) * (‖f (x + y)‖ + ‖f (x - y)‖) := by
          ext x
          rw [Real.norm_of_nonneg (mul_nonneg hnn (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
        rw [hrew_x, integral_const_mul,
          integral_add (f.integrable.norm.comp_add_right y) (f.integrable.norm.comp_sub_right y),
          integral_add_right_eq_self (fun x ↦ ‖f x‖) y,
          integral_sub_right_eq_self (fun x ↦ ‖f x‖) y]
        dsimp only [I_f]
        ring
      simp only [Function.uncurry_apply_pair]
      rw [hrew]
      exact hK_sq_int.mul_const _
  have hprod_left : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∫ y : EuclideanSpace ℝ (Fin n),
        (TauCeti.heatKernel t y * ‖y‖ ^ 2) * (‖f (x + y)‖ + ‖f (x - y)‖)) :=
    hprod_int.integral_prod_left
  have h1_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (2 * M x + 2 * ‖f x‖) * (4 * t * I_K)) :=
    ((hM_int.const_mul 2).add (f.integrable.norm.const_mul 2)).mul_const (4 * t * I_K)
  have houter_dom : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * (((2 * M x + 2 * ‖f x‖) * (4 * t * I_K)) +
        ∫ y : EuclideanSpace ℝ (Fin n),
          (TauCeti.heatKernel t y * ‖y‖ ^ 2) * (‖f (x + y)‖ + ‖f (x - y)‖))) :=
    (h1_int.add hprod_left).const_mul (1 / 2)
  have hmeas_lhs : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖heatPropagator t f x - f x‖) volume := by
    have hcont_hp : Continuous (heatPropagator t f) := by
      have heq_hp : heatPropagator t f = VectorFourier.fourierIntegral Real.fourierChar volume
          (euclInnerL n) (fun κ : EuclideanSpace ℝ (Fin n) ↦
            Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * t : ℝ) : ℂ)) * 𝓕 f κ) := by
        ext x
        rw [heatPropagator_def, Real.fourierInv_eq]
        dsimp [VectorFourier.fourierIntegral, euclInnerL]
        simp only [neg_neg]
      rw [heq_hp]
      refine VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by dsimp [euclInnerL]; fun_prop) ?_
      refine (𝓕 f).integrable.norm.mono' (by fun_prop) (Eventually.of_forall fun κ ↦ ?_)
      rw [norm_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hle : Real.exp (-((2 * Real.pi * ‖κ‖) ^ 2 * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      exact mul_le_of_le_one_left (norm_nonneg _) hle
    exact (hcont_hp.sub f.continuous).norm.aestronglyMeasurable
  have h1_eval : (∫ x : EuclideanSpace ℝ (Fin n), (2 * M x + 2 * ‖f x‖) * (4 * t * I_K)) =
      (2 * I_M + 2 * I_f) * (4 * t * I_K) := by
    rw [integral_mul_const]
    congr 1
    rw [integral_add (hM_int.const_mul 2) (f.integrable.norm.const_mul 2)]
    congr 1
    · exact integral_const_mul 2 M
    · exact integral_const_mul 2 (fun x ↦ ‖f x‖)
  calc ∫ x : EuclideanSpace ℝ (Fin n), ‖heatPropagator t f x - f x‖
      ≤ ∫ x : EuclideanSpace ℝ (Fin n),
          (1 / 2 : ℝ) * (((2 * M x + 2 * ‖f x‖) * (4 * t * I_K)) +
            ∫ y : EuclideanSpace ℝ (Fin n),
              (TauCeti.heatKernel t y * ‖y‖ ^ 2) * (‖f (x + y)‖ + ‖f (x - y)‖)) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) houter_dom
          (Eventually.of_forall hpw_x)
    _ = (1 / 2 : ℝ) * (((2 * I_M + 2 * I_f) * (4 * t * I_K)) +
          ∫ y : EuclideanSpace ℝ (Fin n), ∫ x : EuclideanSpace ℝ (Fin n),
            (TauCeti.heatKernel t y * ‖y‖ ^ 2) * (‖f (x + y)‖ + ‖f (x - y)‖)) := by
        rw [integral_const_mul, integral_add h1_int hprod_left, h1_eval,
          integral_integral_swap hprod_int]
    _ = (1 / 2 : ℝ) * (((2 * I_M + 2 * I_f) * (4 * t * I_K)) + (4 * t * I_K) * (2 * I_f)) := by
        congr 2
        have hswap_eval : (∫ y : EuclideanSpace ℝ (Fin n), ∫ x : EuclideanSpace ℝ (Fin n),
              (TauCeti.heatKernel t y * ‖y‖ ^ 2) * (‖f (x + y)‖ + ‖f (x - y)‖)) =
            (∫ y : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel t y * ‖y‖ ^ 2) * (2 * I_f) := by
          rw [← integral_mul_const]
          congr 1 with y
          rw [integral_const_mul,
            integral_add (f.integrable.norm.comp_add_right y) (f.integrable.norm.comp_sub_right y),
            integral_add_right_eq_self (fun x ↦ ‖f x‖) y,
            integral_sub_right_eq_self (fun x ↦ ‖f x‖) y]
          dsimp only [I_f]
          ring
        rw [hswap_eval, integral_heatKernel_mul_norm_sq ht]
    _ = (4 * I_K * (I_M + 2 * I_f)) * t := by ring

private lemma integrable_heatPropagator_and_norm_le {n : ℕ} {t : ℝ} (ht : 0 < t)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (heatPropagator t f) ∧
      ∫ x : EuclideanSpace ℝ (Fin n), ‖heatPropagator t f x‖ ≤
        ∫ x : EuclideanSpace ℝ (Fin n), ‖f x‖ := by
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun (x y : EuclideanSpace ℝ (Fin n)) ↦
        (TauCeti.heatKernel t y : ℂ) * f (x - y))
      (volume.prod volume) := by
    have hc : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (TauCeti.heatKernel t p.2 : ℂ) * f (p.1 - p.2) := by
      have hc1 : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ (TauCeti.heatKernel t y : ℂ) := by
        simp only [heatKernel_eq]; fun_prop
      exact (hc1.comp continuous_snd).mul (f.continuous.comp (continuous_fst.sub continuous_snd))
    exact hc.aestronglyMeasurable
  have hprod : Integrable
      (Function.uncurry fun (x y : EuclideanSpace ℝ (Fin n)) ↦
        (TauCeti.heatKernel t y : ℂ) * f (x - y))
      (volume.prod volume) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
    · simpa [Function.uncurry] using
        (f.integrable.comp_sub_right y).const_mul (TauCeti.heatKernel t y : ℂ)
    · have hrew : (fun y : EuclideanSpace ℝ (Fin n) ↦
            ∫ x : EuclideanSpace ℝ (Fin n), ‖(TauCeti.heatKernel t y : ℂ) * f (x - y)‖) =
          fun y ↦ TauCeti.heatKernel t y * ∫ x : EuclideanSpace ℝ (Fin n), ‖f x‖ := by
        ext y
        have hrew_x :
            (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖(TauCeti.heatKernel t y : ℂ) * f (x - y)‖) =
            fun x ↦ TauCeti.heatKernel t y * ‖f (x - y)‖ := by
          ext x
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (TauCeti.heatKernel_pos ht y).le]
        rw [hrew_x, integral_const_mul, integral_sub_right_eq_self (fun x ↦ ‖f x‖) y]
      simp only [Function.uncurry_apply_pair]
      rw [hrew]
      exact (TauCeti.integrable_heatKernel ht).mul_const _
  have hint_conv : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∫ y : EuclideanSpace ℝ (Fin n), (TauCeti.heatKernel t y : ℂ) * f (x - y)) :=
    hprod.integral_prod_left
  have hint_hp : Integrable (heatPropagator t f) :=
    hint_conv.congr (Eventually.of_forall fun x ↦ (heatPropagator_eq_conv ht f x).symm)
  refine ⟨hint_hp, ?_⟩
  have hdom_x : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∫ y : EuclideanSpace ℝ (Fin n), ‖(TauCeti.heatKernel t y : ℂ) * f (x - y)‖) :=
    hprod.norm.integral_prod_left
  calc ∫ x : EuclideanSpace ℝ (Fin n), ‖heatPropagator t f x‖
      = ∫ x : EuclideanSpace ℝ (Fin n),
          ‖∫ y : EuclideanSpace ℝ (Fin n), (TauCeti.heatKernel t y : ℂ) * f (x - y)‖ := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [heatPropagator_eq_conv ht f x]
    _ ≤ ∫ x : EuclideanSpace ℝ (Fin n),
          ∫ y : EuclideanSpace ℝ (Fin n), ‖(TauCeti.heatKernel t y : ℂ) * f (x - y)‖ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom_x
          (Eventually.of_forall fun x ↦ norm_integral_le_integral_norm _)
    _ = ∫ y : EuclideanSpace ℝ (Fin n),
          ∫ x : EuclideanSpace ℝ (Fin n), ‖(TauCeti.heatKernel t y : ℂ) * f (x - y)‖ :=
        integral_integral_swap hprod.norm
    _ = (∫ y : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel t y) *
          ∫ x : EuclideanSpace ℝ (Fin n), ‖f x‖ := by
        rw [← integral_mul_const]
        congr 1 with y
        have hrew_x :
            (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖(TauCeti.heatKernel t y : ℂ) * f (x - y)‖) =
            fun x ↦ TauCeti.heatKernel t y * ‖f (x - y)‖ := by
          ext x
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (TauCeti.heatKernel_pos ht y).le]
        rw [hrew_x, integral_const_mul, integral_sub_right_eq_self (fun x ↦ ‖f x‖) y]
    _ = ∫ x : EuclideanSpace ℝ (Fin n), ‖f x‖ := by rw [TauCeti.integral_heatKernel ht, one_mul]


/-- **`L¹` integrability of the fractional Laplacian**: for `0 < α < 2` and any Schwartz function
`f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)`, `fractionalLaplacian α f` is Bochner integrable. -/
theorem integrable_fractionalLaplacian {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (fractionalLaplacian α f) := by
  let F : ℝ × EuclideanSpace ℝ (Fin n) → ℂ := fun p ↦
    (heatPropagator p.1 f p.2 - f p.2) * ((p.1 ^ (-α / 2 - 1) : ℝ) : ℂ)
  have hcont_on_F : ContinuousOn F (Ioi (0 : ℝ) ×ˢ univ) := by
    have hcont_hp : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ heatPropagator p.1 f p.2) (Ioi 0 ×ˢ univ) := by
      have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ heatPropagator p.1 f p.2) =
          fun p ↦ ∫ κ : EuclideanSpace ℝ (Fin n),
            Complex.exp (2 * Real.pi * Complex.I * (⟪κ, p.2⟫ : ℂ)) *
              (Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * p.1 : ℝ) : ℂ)) * 𝓕 f κ) := by
        ext p
        rw [heatPropagator_def, Real.fourierInv_eq, SchwartzMap.fourier_coe]
        congr 1 with κ
        rw [fourierChar_smul_eq']
      rw [heq]
      refine continuousOn_of_dominated (bound := fun κ ↦ ‖𝓕 f κ‖) ?_ ?_ (𝓕 f).integrable.norm ?_
      · intro p _
        have hc : Continuous (𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ)) :=
          (SchwartzMap.fourier_coe (f := f)) ▸ (𝓕 f).continuous
        have hm : Measurable fun κ : EuclideanSpace ℝ (Fin n) ↦
            Complex.exp (2 * Real.pi * Complex.I * (⟪κ, p.2⟫ : ℂ)) *
              (Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * p.1 : ℝ) : ℂ)) * 𝓕 f κ) := by
          fun_prop
        exact hm.aestronglyMeasurable
      · intro p hp
        have ht : 0 < p.1 := hp.1
        filter_upwards with κ
        rw [← fourierChar_smul_eq', Circle.norm_smul, norm_mul, ← Complex.ofReal_neg,
          ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hle : Real.exp (-((2 * Real.pi * ‖κ‖) ^ 2 * p.1)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        exact mul_le_of_le_one_left (norm_nonneg _) hle
      · filter_upwards with κ
        have hc : Continuous (𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ)) :=
          (SchwartzMap.fourier_coe (f := f)) ▸ (𝓕 f).continuous
        exact (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (2 * Real.pi * Complex.I * (⟪κ, p.2⟫ : ℂ)) *
            (Complex.exp (-(((2 * Real.pi * ‖κ‖) ^ 2 * p.1 : ℝ) : ℂ)) * 𝓕 f κ)).continuousOn
    have hcont_sub : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ heatPropagator p.1 f p.2 - f p.2)
        (Ioi 0 ×ˢ univ) :=
      hcont_hp.sub (f.continuous.comp continuous_snd).continuousOn
    have hcont_pow : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ ((p.1 ^ (-α / 2 - 1) : ℝ) : ℂ))
        (Ioi 0 ×ˢ univ) := by
      refine Complex.continuous_ofReal.continuousOn.comp ?_ (mapsTo_univ _ _)
      exact ContinuousOn.rpow_const continuous_fst.continuousOn fun p hp ↦ Or.inl hp.1.ne'
    exact hcont_sub.mul hcont_pow
  obtain ⟨C_small, hC_small_nn, hC_small⟩ := exists_integral_norm_heatPropagator_sub_le f
  have hmeas_Ioc : AEStronglyMeasurable F ((volume.restrict (Ioc 0 1)).prod volume) := by
    nth_rw 2 [← Measure.restrict_univ (μ := volume)]
    rw [Measure.prod_restrict]
    exact (hcont_on_F.mono (prod_mono_left Ioc_subset_Ioi_self)).aestronglyMeasurable
      (measurableSet_Ioc.prod MeasurableSet.univ)
  have hmeas_Ioi1 : AEStronglyMeasurable F ((volume.restrict (Ioi 1)).prod volume) := by
    nth_rw 2 [← Measure.restrict_univ (μ := volume)]
    rw [Measure.prod_restrict]
    exact (hcont_on_F.mono (prod_mono_left (Ioi_subset_Ioi zero_le_one))).aestronglyMeasurable
      (measurableSet_Ioi.prod MeasurableSet.univ)
  have hslice_int : ∀ t : ℝ, 0 < t →
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ F (t, x)) volume := by
    intro t ht
    obtain ⟨hint_hp, _⟩ := integrable_heatPropagator_and_norm_le ht f
    simpa [F] using (hint_hp.sub f.integrable).mul_const ((t ^ (-α / 2 - 1) : ℝ) : ℂ)
  have hslice_norm_eq : ∀ t : ℝ, 0 < t →
      (∫ x : EuclideanSpace ℝ (Fin n), ‖F (t, x)‖) =
        (∫ x : EuclideanSpace ℝ (Fin n), ‖heatPropagator t f x - f x‖) * t ^ (-α / 2 - 1) := by
    intro t ht
    have hrew : (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖F (t, x)‖) =
        fun x ↦ ‖heatPropagator t f x - f x‖ * t ^ (-α / 2 - 1) := by
      ext x
      dsimp only [F]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    rw [hrew, integral_mul_const]
  have hint_prod_Ioc : Integrable F ((volume.restrict (Ioc 0 1)).prod volume) := by
    rw [integrable_prod_iff hmeas_Ioc]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hslice_int t ht.1
    · have hdom_t : IntegrableOn (fun t : ℝ ↦ C_small * t ^ (-α / 2)) (Ioc 0 1) := by
        have hpow : IntegrableOn (fun t : ℝ ↦ t ^ (-α / 2)) (Ioc 0 1) := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
          exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
        exact hpow.const_mul C_small
      have hmeas_t : AEStronglyMeasurable
          (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin n), ‖F (t, x)‖) (volume.restrict (Ioc 0 1)) :=
        hmeas_Ioc.norm.integral_prod_right'
      refine hdom_t.mono' hmeas_t ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hnn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin n), ‖F (t, x)‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnn, hslice_norm_eq t ht.1]
      calc (∫ x : EuclideanSpace ℝ (Fin n), ‖heatPropagator t f x - f x‖) * t ^ (-α / 2 - 1)
          ≤ (C_small * t) * t ^ (-α / 2 - 1) :=
            mul_le_mul_of_nonneg_right (hC_small t ht.1) (Real.rpow_nonneg ht.1.le _)
        _ = C_small * (t ^ (1 : ℝ) * t ^ (-α / 2 - 1)) := by rw [Real.rpow_one]; ring
        _ = C_small * t ^ (-α / 2) := by
            rw [← Real.rpow_add ht.1]
            congr 2
            ring
  have hint_prod_Ioi1 : Integrable F ((volume.restrict (Ioi 1)).prod volume) := by
    rw [integrable_prod_iff hmeas_Ioi1]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      exact hslice_int t (zero_lt_one.trans ht)
    · let M_f : ℝ := 2 * ∫ x : EuclideanSpace ℝ (Fin n), ‖f x‖
      have hdom_t : IntegrableOn (fun t : ℝ ↦ M_f * t ^ (-α / 2 - 1)) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul M_f
      have hmeas_t : AEStronglyMeasurable
          (fun t : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin n), ‖F (t, x)‖) (volume.restrict (Ioi 1)) :=
        hmeas_Ioi1.norm.integral_prod_right'
      refine hdom_t.mono' hmeas_t ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have ht0 : 0 < t := zero_lt_one.trans ht
      obtain ⟨hint_hp, hnorm_hp⟩ := integrable_heatPropagator_and_norm_le ht0 f
      have hnn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin n), ‖F (t, x)‖ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hnn, hslice_norm_eq t ht0]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le _)
      have hsub_le : (∫ x : EuclideanSpace ℝ (Fin n), ‖heatPropagator t f x - f x‖) ≤
          ∫ x : EuclideanSpace ℝ (Fin n), (‖heatPropagator t f x‖ + ‖f x‖) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hint_hp.norm.add f.integrable.norm)
          (Eventually.of_forall fun x ↦ norm_sub_le _ _)
      rw [integral_add hint_hp.norm f.integrable.norm] at hsub_le
      dsimp only [M_f]
      linarith
  have hsum_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (((-1 : ℝ) / Real.Gamma (-α / 2) : ℝ) : ℂ) *
        ((∫ t in Ioc (0 : ℝ) 1, F (t, x)) + ∫ t in Ioi (1 : ℝ), F (t, x))) :=
    (hint_prod_Ioc.integral_prod_right.add hint_prod_Ioi1.integral_prod_right).const_mul _
  refine hsum_int.congr ?_
  filter_upwards [hint_prod_Ioc.prod_left_ae, hint_prod_Ioi1.prod_left_ae] with x hx1 hx2
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [fractionalLaplacian_eq_heatSemigroup hα0 hα2 f x]
  congr 1
  change (∫ t in Ioc 0 1, F (t, x)) + ∫ t in Ioi 1, F (t, x) = ∫ t in Ioi 0, F (t, x)
  rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hx1 hx2]

/-- Standard Fourier transform of `fractionalLaplacian α f` for `0 < α < 2`. -/
theorem fourier_fractionalLaplacian {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (κ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (fractionalLaplacian α f) κ =
      -(TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ : ℂ) * 𝓕 f κ := by
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ ↦
    -(TauCeti.PDE.fractionalLaplacianSymbol (α / 2) ξ : ℂ) * 𝓕 f ξ
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp
      (TauCeti.PDE.continuous_fractionalLaplacianSymbol (by positivity))).neg.mul (𝓕 f).continuous
  have hg_int : Integrable g := integrable_symbol_mul_fourier hα0 f
  have hFg_int : Integrable (𝓕 g) := by
    have heq : 𝓕 g = fun x ↦ fractionalLaplacian α f (-x) := by
      ext x
      rw [fractionalLaplacian_def, Real.fourierInv_eq_fourier_neg]
      simp only [g, neg_neg, SchwartzMap.fourier_coe]
    rw [heq]
    exact (integrable_fractionalLaplacian hα0 hα2 f).comp_neg
  have hinv := congrFun (hg_cont.fourier_fourierInv_eq hg_int hFg_int) κ
  have hfl : fractionalLaplacian α f = 𝓕⁻ g := by
    ext x
    rw [fractionalLaplacian_def]
  rw [hfl]
  exact hinv

/-- **Fourier multiplier law (`\eqref{eq:fourier}`)**: for `0 < α < 2`,
`\mathcal{F}(\mathcal{L}_\alpha f)(\kappa) = -|\kappa|^\alpha \mathcal{F} f(\kappa)`. -/
theorem paperFourier_fractionalLaplacian {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (κ : EuclideanSpace ℝ (Fin n)) :
    paperFourier (fractionalLaplacian α f) κ =
      -((‖κ‖ ^ α : ℝ) : ℂ) * paperFourier f κ := by
  rw [paperFourier_eq_fourier, paperFourier_eq_fourier,
    fourier_fractionalLaplacian hα0 hα2 f (-(2 * Real.pi)⁻¹ • κ), SchwartzMap.fourier_coe]
  congr 1
  have hnorm : 2 * Real.pi * ‖-(2 * Real.pi)⁻¹ • κ‖ = ‖κ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    field_simp [Real.pi_ne_zero]
  rw [TauCeti.PDE.fractionalLaplacianSymbol_apply, show 2 * (α / 2) = α by ring, hnorm]

/-- **Rescaled Fourier multiplier law**: for `0 < α < 2`,
`\mathcal{F}'(\mathcal{L}_\alpha f)(\kappa) = -(2\pi |\kappa|)^\alpha \mathcal{F}' f(\kappa)`. -/
theorem paperFourierPrime_fractionalLaplacian {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (κ : EuclideanSpace ℝ (Fin n)) :
    paperFourierPrime (fractionalLaplacian α f) κ =
      -(((2 * Real.pi * ‖κ‖) ^ α : ℝ) : ℂ) * paperFourierPrime f κ := by
  rw [paperFourierPrime_eq_fourierInv, paperFourierPrime_eq_fourierInv,
    Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    fourier_fractionalLaplacian hα0 hα2 f (-κ), SchwartzMap.fourier_coe]
  rw [TauCeti.PDE.fractionalLaplacianSymbol_apply, show 2 * (α / 2) = α by ring, norm_neg]

/-- Uniform boundedness of `paperFourierPrime (fractionalLaplacian α f)` for `0 < α < 2`. -/
theorem bounded_paperFourierPrime_fractionalLaplacian {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : EuclideanSpace ℝ (Fin n),
      ‖paperFourierPrime (fractionalLaplacian α f) κ‖ ≤ C := by
  obtain ⟨k, hk⟩ := exists_nat_gt α
  obtain ⟨C₀, _, hC₀⟩ := (paperFourierPrimeSchwartz f).decay 0 0
  obtain ⟨Cₖ, _, hCₖ⟩ := (paperFourierPrimeSchwartz f).decay k 0
  let C : ℝ := (2 * Real.pi) ^ α * ((2 : ℝ) ^ k * (C₀ + Cₖ))
  refine ⟨C, by positivity, fun κ ↦ ?_⟩
  rw [paperFourierPrime_fractionalLaplacian hα0 hα2 f κ, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.mul_rpow (by positivity) (norm_nonneg κ), ← paperFourierPrimeSchwartz_apply]
  have h1pos : 0 < 1 + ‖κ‖ := by positivity
  have h1pow_le : (1 + ‖κ‖) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖κ‖ ^ k) := by
    have hle : 1 + ‖κ‖ ≤ 2 * max 1 ‖κ‖ := by
      have := le_max_left (1 : ℝ) ‖κ‖; have := le_max_right (1 : ℝ) ‖κ‖; linarith
    calc (1 + ‖κ‖) ^ k ≤ (2 * max 1 ‖κ‖) ^ k := pow_le_pow_left₀ (by positivity) hle k
      _ = (2 : ℝ) ^ k * (max 1 ‖κ‖) ^ k := mul_pow _ _ _
      _ ≤ (2 : ℝ) ^ k * (1 + ‖κ‖ ^ k) := by
          gcongr
          rcases le_total (1 : ℝ) ‖κ‖ with h1 | h1
          · rw [max_eq_right h1]; linarith
          · rw [max_eq_left h1, one_pow]; linarith [pow_nonneg (norm_nonneg κ) k]
  have hdec0 := hC₀ κ
  have hdeck := hCₖ κ
  simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at hdec0 hdeck
  have hnorm_le : ‖κ‖ ^ α ≤ (1 + ‖κ‖) ^ k := by
    calc ‖κ‖ ^ α ≤ (1 + ‖κ‖) ^ α :=
          Real.rpow_le_rpow (norm_nonneg κ) (le_add_of_nonneg_left zero_le_one) hα0.le
      _ ≤ (1 + ‖κ‖) ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg κ]) (by exact_mod_cast hk.le)
      _ = (1 + ‖κ‖) ^ k := Real.rpow_natCast _ _
  calc (2 * Real.pi) ^ α * ‖κ‖ ^ α * ‖paperFourierPrimeSchwartz f κ‖
      ≤ (2 * Real.pi) ^ α * ((1 + ‖κ‖) ^ k * ‖paperFourierPrimeSchwartz f κ‖) := by
        rw [← mul_assoc]; gcongr
    _ ≤ (2 * Real.pi) ^ α * (((2 : ℝ) ^ k * (1 + ‖κ‖ ^ k)) * ‖paperFourierPrimeSchwartz f κ‖) := by
        gcongr
    _ = (2 * Real.pi) ^ α * ((2 : ℝ) ^ k *
          (‖paperFourierPrimeSchwartz f κ‖ + ‖κ‖ ^ k * ‖paperFourierPrimeSchwartz f κ‖)) := by
        ring
    _ ≤ C := by dsimp only [C]; gcongr

/-- Continuity of `paperFourierPrime (fractionalLaplacian α f)` for `0 < α < 2`. -/
theorem continuous_paperFourierPrime_fractionalLaplacian {n : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Continuous (paperFourierPrime (fractionalLaplacian α f)) := by
  have heq : paperFourierPrime (fractionalLaplacian α f) =
      fun κ : EuclideanSpace ℝ (Fin n) ↦
        -(((2 * Real.pi * ‖κ‖) ^ α : ℝ) : ℂ) * paperFourierPrimeSchwartz f κ := by
    ext κ
    rw [paperFourierPrime_fractionalLaplacian hα0 hα2 f κ, paperFourierPrimeSchwartz_apply]
  rw [heq]
  have hpow_c : Continuous fun κ : EuclideanSpace ℝ (Fin n) ↦ (2 * Real.pi * ‖κ‖) ^ α :=
    (continuous_const.mul continuous_norm).rpow_const fun _ ↦ Or.inr hα0.le
  fun_prop

/-- `L¹` integrability of `paperFourierPrime (fractionalLaplacian α f)` for `0 < α < 2`. -/
theorem integrable_paperFourierPrime_fractionalLaplacian {n : ℕ} {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (paperFourierPrime (fractionalLaplacian α f)) := by
  have heq : paperFourierPrime (fractionalLaplacian α f) =
      fun κ : EuclideanSpace ℝ (Fin n) ↦
        -(((2 * Real.pi * ‖κ‖) ^ α : ℝ) : ℂ) * paperFourierPrimeSchwartz f κ := by
    ext κ
    rw [paperFourierPrime_fractionalLaplacian hα0 hα2 f κ, paperFourierPrimeSchwartz_apply]
  rw [heq]
  have hsym_eq : ∀ κ : EuclideanSpace ℝ (Fin n),
      (((2 * Real.pi * ‖κ‖) ^ α : ℝ) : ℂ) =
        (TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ : ℂ) := by
    intro κ
    rw [TauCeti.PDE.fractionalLaplacianSymbol_apply, show 2 * (α / 2) = α by ring]
  have hint := integrable_symbol_mul_fourier hα0 (𝓕⁻ (paperFourierPrimeSchwartz f))
  refine hint.congr (Eventually.of_forall fun κ ↦ ?_)
  dsimp only
  rw [hsym_eq, SchwartzMap.fourier_coe]
  have hfinv := DFunLike.congr_fun
    (FourierTransform.fourier_fourierInv_eq (paperFourierPrimeSchwartz f) :
      𝓕 (𝓕⁻ (paperFourierPrimeSchwartz f)) = paperFourierPrimeSchwartz f) κ
  rw [SchwartzMap.fourier_coe] at hfinv
  rw [hfinv]

/-- **Radial invariance of the fractional Laplacian**: if `f` is radial, then
`fractionalLaplacian α f` is radial. -/
theorem IsRadial.fractionalLaplacian {n : ℕ} {α : ℝ}
    {f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)}
    (hf : IsRadial (f : EuclideanSpace ℝ (Fin n) → ℂ)) :
    IsRadial (Papers.arxiv_2305_04251.fractionalLaplacian α f) := by
  have hmult_rad : IsRadial (fun κ : EuclideanSpace ℝ (Fin n) ↦
      -(TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ : ℂ) * 𝓕 f κ) := by
    rw [isRadial_iff]
    intro κ₁ κ₂ hκ
    have hsym : TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ₁ =
        TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ₂ := by
      simp [TauCeti.PDE.fractionalLaplacianSymbol_apply, hκ]
    have hF : (𝓕 f) κ₁ = (𝓕 f) κ₂ := by
      simpa [SchwartzMap.fourier_coe] using (isRadial_iff _).mp hf.fourier κ₁ κ₂ hκ
    rw [hsym, hF]
  have hfl : Papers.arxiv_2305_04251.fractionalLaplacian α f =
      𝓕⁻ (fun κ : EuclideanSpace ℝ (Fin n) ↦
        -(TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ : ℂ) * 𝓕 f κ) := by
    ext x
    rw [fractionalLaplacian_def]
  rw [hfl]
  exact hmult_rad.fourierInv

end FractionalLaplacianProperties

end Papers.arxiv_2305_04251
