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

public import Papers.arxiv_2301_02015.SpectralLimits

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2301_02015.LogAndDirichletLimits
import Papers.arxiv_2301_02015.RadialIntegrability

/-!
# Long-Range Negative Dependence: Exponents, Constants, and Spectral Bounds

Formalizes the scaling exponents, asymptotic variance constants, well-balanced spectral limit
weight, global spectral upper bounds on $\Pi^2$, and slice integrability / positivity for
Theorem 3 (`\label{thmGaussLRND}`) under `AssumptionFLRND2` in Donatas Surgailis, *Scaling
transition for singular linear random fields on $\mathbb{Z}^2$: spectral approach*
(`arXiv:2301.02015`).

## Main declarations
- `lrndHp1`, `lrndHp2`, `lrndHm1`, `lrndHm2`, `lrndGamma0`, `lrndH`, `lrndNorm`,
  `lrndKappaPlusSq`, `lrndKappaMinusSq`, `lrndSpectralWeight`: LRND Hurst indices, critical
  anisotropy ratio $\gamma_0 = \upsilon_1/\upsilon_2$, normalization, variance constants
  (`\eqref{HLRND}`, `\eqref{HgammaLRDN}`, `\eqref{kappaLRND}`, `\eqref{kappaLRND1}`), and
  well-balanced spectral weight $L(\mathbf{u})/\rho(\mathbf{u})$.
- `l_bound_axis_mu`, `exists_bound_flrnd2_rho`, `exists_bound_flrnd2_mu`, `ae_bound_flrnd2_mu`:
  global spectral density upper bounds on $\Pi^2$ under `AssumptionFLRND2`.
- `lrndKappaPlusSq_pos`, `lrndKappaMinusSq_pos`: strict positivity of asymptotic variance constants.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: `\eqref{FLRND}`–`\eqref{HLRND}`,
  `\eqref{HgammaLRDN}`, `\eqref{kappaLRND}`, `\eqref{kappaLRND1}`, Theorem 3
  (`\label{thmGaussLRND}`).

## Formalization notes
- Excludes $\upsilon_2 = 1$ (which requires an extra logarithmic factor when $\gamma < \gamma_0$)
  and corrects the critical condition $\upsilon_1 + \upsilon_2/\upsilon_1 \ne 1$ in the source
  statement to $\upsilon_1 + \mu \upsilon_1/\upsilon_2 \ne 1$.
- Includes the off-origin axis-decay bound on $f(\mathbf{u}) / |u_2|^\mu$ over $\Pi^2$ to justify
  dominated convergence away from the origin when $\gamma > \gamma_0$.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate

section LRNDDefinitions

/-- First unbalanced LRND Hurst index $H_1^+$ for $\gamma > \gamma_0$ (`\eqref{HLRND}`). -/
noncomputable def lrndHp1 (v₁ v₂ mu : ℝ) : ℝ :=
  (1 + min (v₁ + mu * v₁ / v₂) 1) / 2

theorem lrndHp1_def (v₁ v₂ mu : ℝ) :
    lrndHp1 v₁ v₂ mu = (1 + min (v₁ + mu * v₁ / v₂) 1) / 2 := by
  unfold lrndHp1; rfl

/-- Second unbalanced LRND Hurst index $H_2^+$ for $\gamma > \gamma_0$ (`\eqref{HLRND}`). -/
noncomputable def lrndHp2 (v₁ v₂ mu : ℝ) : ℝ :=
  (1 - min mu (v₂ / v₁ - v₂)) / 2

theorem lrndHp2_def (v₁ v₂ mu : ℝ) :
    lrndHp2 v₁ v₂ mu = (1 - min mu (v₂ / v₁ - v₂)) / 2 := by
  unfold lrndHp2; rfl

/-- First unbalanced LRND Hurst index $H_1^-$ for $\gamma < \gamma_0$ (`\eqref{HLRND}`). -/
noncomputable def lrndHm1 (v₁ v₂ : ℝ) : ℝ :=
  (1 + v₁ - v₁ / max v₂ 1) / 2

theorem lrndHm1_def (v₁ v₂ : ℝ) :
    lrndHm1 v₁ v₂ = (1 + v₁ - v₁ / max v₂ 1) / 2 := by
  unfold lrndHm1; rfl

/-- Second unbalanced LRND Hurst index $H_2^-$ for $\gamma < \gamma_0$ (`\eqref{HLRND}`). -/
noncomputable def lrndHm2 (v₂ : ℝ) : ℝ :=
  (1 + min v₂ 1) / 2

theorem lrndHm2_def (v₂ : ℝ) :
    lrndHm2 v₂ = (1 + min v₂ 1) / 2 := by
  unfold lrndHm2; rfl

/-- Critical LRND anisotropy ratio $\gamma_0 := \upsilon_1 / \upsilon_2$ (Theorem 3). -/
noncomputable def lrndGamma0 (v₁ v₂ : ℝ) : ℝ := v₁ / v₂

theorem lrndGamma0_def (v₁ v₂ : ℝ) : lrndGamma0 v₁ v₂ = v₁ / v₂ := by
  unfold lrndGamma0; rfl

/-- LRND scaling exponent $H(\gamma)$ (`\eqref{HgammaLRDN}`). -/
noncomputable def lrndH (v₁ v₂ mu gamma : ℝ) : ℝ :=
  if v₁ / v₂ ≤ gamma then lrndHp1 v₁ v₂ mu + gamma * lrndHp2 v₁ v₂ mu
  else lrndHm1 v₁ v₂ + gamma * lrndHm2 v₂

theorem lrndH_def (v₁ v₂ mu gamma : ℝ) :
    lrndH v₁ v₂ mu gamma =
      if v₁ / v₂ ≤ gamma then lrndHp1 v₁ v₂ mu + gamma * lrndHp2 v₁ v₂ mu
      else lrndHm1 v₁ v₂ + gamma * lrndHm2 v₂ := by
  unfold lrndH; rfl

/-- LRND normalization $d_{\lambda,\gamma} := \lambda^{H(\gamma)}$ (Theorem 3). -/
noncomputable def lrndNorm (v₁ v₂ mu gamma lam : ℝ) : ℝ := lam ^ lrndH v₁ v₂ mu gamma

theorem lrndNorm_def (v₁ v₂ mu gamma lam : ℝ) :
    lrndNorm v₁ v₂ mu gamma lam = lam ^ lrndH v₁ v₂ mu gamma := by
  unfold lrndNorm; rfl

/-- Squared LRND asymptotic constant $\kappa_+^2$ for $\gamma > \gamma_0$
(`\eqref{kappaLRND}`, `\eqref{kappaLRND1}`). -/
noncomputable def lrndKappaPlusSq (v₁ v₂ mu ell : ℝ) (L : ℝ × ℝ → ℝ) : ℝ :=
  if v₁ + mu * v₁ / v₂ < 1 then
    ell * fbmSpectralConst (lrndHp1 v₁ v₂ mu) * fbmSpectralConst (lrndHp2 v₁ v₂ mu)
  else
    fbmSpectralConst (lrndHp2 v₁ v₂ mu) * ∫ w : ℝ, L (w, 1) / (|w| ^ v₁ + 1)

theorem lrndKappaPlusSq_def (v₁ v₂ mu ell : ℝ) (L : ℝ × ℝ → ℝ) :
    lrndKappaPlusSq v₁ v₂ mu ell L =
      if v₁ + mu * v₁ / v₂ < 1 then
        ell * fbmSpectralConst (lrndHp1 v₁ v₂ mu) * fbmSpectralConst (lrndHp2 v₁ v₂ mu)
      else
        fbmSpectralConst (lrndHp2 v₁ v₂ mu) * ∫ w : ℝ, L (w, 1) / (|w| ^ v₁ + 1) := by
  unfold lrndKappaPlusSq; rfl

/-- Squared LRND asymptotic constant $\kappa_-^2$ for $0 < \gamma < \gamma_0$
(matching Theorem 1 `\eqref{kappa2}`). -/
noncomputable def lrndKappaMinusSq (v₁ v₂ : ℝ) (L : ℝ × ℝ → ℝ) : ℝ :=
  if v₂ < 1 then
    L (0, 1) * (2 * Real.pi) * fbmSpectralConst (lrndHm2 v₂)
  else
    fbmSpectralConst (lrndHm1 v₁ v₂) * ∫ w : ℝ, L (1, w) / (1 + |w| ^ v₂)

theorem lrndKappaMinusSq_def (v₁ v₂ : ℝ) (L : ℝ × ℝ → ℝ) :
    lrndKappaMinusSq v₁ v₂ L =
      if v₂ < 1 then
        L (0, 1) * (2 * Real.pi) * fbmSpectralConst (lrndHm2 v₂)
      else
        fbmSpectralConst (lrndHm1 v₁ v₂) * ∫ w : ℝ, L (1, w) / (1 + |w| ^ v₂) := by
  unfold lrndKappaMinusSq; rfl

/-- Well-balanced spectral limit weight $L(\mathbf{u}) / \rho(\mathbf{u})$ for $V_{0,1/\rho}$
(`\eqref{V0G}`). -/
noncomputable def lrndSpectralWeight (v₁ v₂ : ℝ) (L : ℝ × ℝ → ℝ) (u : ℝ × ℝ) : ℝ :=
  L u / anisoRadial v₁ v₂ u

theorem lrndSpectralWeight_def (v₁ v₂ : ℝ) (L : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    lrndSpectralWeight v₁ v₂ L u = L u / anisoRadial v₁ v₂ u := by
  unfold lrndSpectralWeight; rfl

theorem lrndGamma0_pos {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    0 < lrndGamma0 v₁ v₂ := by
  rw [lrndGamma0_def]; exact div_pos hv₁ hv₂

theorem lrndHp1_gt_half {v₁ v₂ mu : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hmu : 0 < mu) :
    1 / 2 < lrndHp1 v₁ v₂ mu := by
  rw [lrndHp1_def]
  have hpos : 0 < v₁ + mu * v₁ / v₂ := by positivity
  linarith [lt_min hpos zero_lt_one]

theorem lrndHp1_le_one (v₁ v₂ mu : ℝ) : lrndHp1 v₁ v₂ mu ≤ 1 := by
  rw [lrndHp1_def]; linarith [min_le_right (v₁ + mu * v₁ / v₂) 1]

theorem lrndHp1_lt_one_of_lt {v₁ v₂ mu : ℝ} (hlt : v₁ + mu * v₁ / v₂ < 1) :
    lrndHp1 v₁ v₂ mu < 1 := by
  rw [lrndHp1_def, min_eq_left hlt.le]; linarith

theorem lrndHp1_eq_one_of_gt {v₁ v₂ mu : ℝ} (hgt : 1 ≤ v₁ + mu * v₁ / v₂) :
    lrndHp1 v₁ v₂ mu = 1 := by
  rw [lrndHp1_def, min_eq_right hgt]; ring

theorem lrndHp2_pos {v₁ v₂ mu : ℝ} (hmu : mu < 1) : 0 < lrndHp2 v₁ v₂ mu := by
  rw [lrndHp2_def]
  linarith [min_le_left mu (v₂ / v₁ - v₂)]

theorem lrndHp2_lt_one {v₁ v₂ mu : ℝ} (_ : 0 < v₁) (hv₂ : 0 < v₂)
    (hup : 1 < anisoOrder v₁ v₂) (hmu : 0 < mu) : lrndHp2 v₁ v₂ mu < 1 := by
  rw [lrndHp2_def]
  have h1 : v₂ < v₂ / v₁ + 1 := by
    rw [anisoOrder_def, one_div, one_div] at hup
    have hmul := mul_lt_mul_of_pos_left hup hv₂
    rw [mul_one, mul_add, mul_inv_cancel₀ hv₂.ne'] at hmul
    linarith [show v₂ * v₁⁻¹ = v₂ / v₁ by ring]
  have hmin : -1 < min mu (v₂ / v₁ - v₂) := lt_min_iff.mpr ⟨by linarith, by linarith⟩
  linarith

theorem lrndHp2_lt_half_of_v1_lt_one {v₁ v₂ mu : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hv₁1 : v₁ < 1) (hmu : 0 < mu) : lrndHp2 v₁ v₂ mu < 1 / 2 := by
  rw [lrndHp2_def]
  have hdiff : 0 < v₂ / v₁ - v₂ := by
    rw [sub_pos, lt_div_iff₀ hv₁]; nlinarith
  linarith [lt_min hmu hdiff]

theorem lrndHm1_ge_half {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (_ : 0 < v₂) :
    1 / 2 ≤ lrndHm1 v₁ v₂ := by
  rw [lrndHm1_def]
  have hle : v₁ / max v₂ 1 ≤ v₁ := div_le_self hv₁.le (le_max_right v₂ 1)
  linarith

theorem lrndHm1_lt_one {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (_ : 0 < v₂)
    (hup : 1 < anisoOrder v₁ v₂) : lrndHm1 v₁ v₂ < 1 := by
  rw [lrndHm1_def]
  by_cases hv₂1 : v₂ ≤ 1
  · rw [max_eq_right hv₂1, div_one]; norm_num
  · have hv₂_gt : 1 < v₂ := not_le.mp hv₂1
    rw [max_eq_left hv₂_gt.le]
    rw [anisoOrder_def, one_div, one_div] at hup
    have hmul := mul_lt_mul_of_pos_left hup hv₁
    rw [mul_one, mul_add, mul_inv_cancel₀ hv₁.ne'] at hmul
    linarith [show v₁ * v₂⁻¹ = v₁ / v₂ by ring]

theorem lrndHm2_gt_half {v₂ : ℝ} (hv₂ : 0 < v₂) : 1 / 2 < lrndHm2 v₂ := by
  rw [lrndHm2_def]; linarith [lt_min hv₂ zero_lt_one]

theorem lrndHm2_le_one (v₂ : ℝ) : lrndHm2 v₂ ≤ 1 := by
  rw [lrndHm2_def]; linarith [min_le_right v₂ 1]

theorem lrndHm2_lt_one_of_lt {v₂ : ℝ} (hv₂ : v₂ < 1) : lrndHm2 v₂ < 1 := by
  rw [lrndHm2_def, min_eq_left hv₂.le]; linarith

theorem lrndHm2_eq_one_of_gt {v₂ : ℝ} (hv₂ : 1 ≤ v₂) : lrndHm2 v₂ = 1 := by
  rw [lrndHm2_def, min_eq_right hv₂]; ring

theorem lrndH_crit_eq {v₁ v₂ mu : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    lrndH v₁ v₂ mu (v₁ / v₂) = (1 + v₁ + v₁ / v₂) / 2 := by
  simp only [lrndH_def, le_refl, ↓reduceIte, lrndHp1_def, lrndHp2_def]
  have hiff : v₁ + mu * v₁ / v₂ ≤ 1 ↔ mu ≤ v₂ / v₁ - v₂ := by
    constructor <;> intro h
    · rw [le_sub_iff_add_le]
      have hm := mul_le_mul_of_nonneg_right h (div_pos hv₂ hv₁).le
      have heq : (v₁ + mu * v₁ / v₂) * (v₂ / v₁) = v₂ + mu := by
        field_simp [hv₁.ne', hv₂.ne']
      linarith
    · have hm := mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mp h) (div_pos hv₁ hv₂).le
      calc v₁ + mu * v₁ / v₂ = (mu + v₂) * (v₁ / v₂) := by field_simp [hv₁.ne', hv₂.ne']; ring
        _ ≤ (v₂ / v₁) * (v₁ / v₂) := hm
        _ = 1 := by field_simp [hv₁.ne', hv₂.ne']
  by_cases h1 : v₁ + mu * v₁ / v₂ ≤ 1
  · rw [min_eq_left h1, min_eq_left (hiff.mp h1)]
    field_simp [hv₂.ne']; ring
  · have h1' : 1 ≤ v₁ + mu * v₁ / v₂ := (not_le.mp h1).le
    have h2' : v₂ / v₁ - v₂ ≤ mu := (not_le.mp (mt hiff.mpr h1)).le
    rw [min_eq_right h1', min_eq_right h2']
    field_simp [hv₁.ne', hv₂.ne']; ring

theorem lrndH_pos {v₁ v₂ mu gamma : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hmu₀ : 0 < mu) (hmu₁ : mu < 1) (hgamma : 0 < gamma) :
    0 < lrndH v₁ v₂ mu gamma := by
  rw [lrndH_def]
  split_ifs
  · exact add_pos (lt_trans (by norm_num) (lrndHp1_gt_half hv₁ hv₂ hmu₀))
      (mul_pos hgamma (lrndHp2_pos hmu₁))
  · exact add_pos (lt_of_lt_of_le (by norm_num) (lrndHm1_ge_half hv₁ hv₂))
      (mul_pos hgamma (lt_trans (by norm_num) (lrndHm2_gt_half hv₂)))

theorem lrndH_gt_half_one_add_of_le {v₁ v₂ mu gamma : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hgamma : 0 < gamma) (hle : gamma ≤ lrndGamma0 v₁ v₂) :
    (1 + gamma) / 2 < lrndH v₁ v₂ mu gamma := by
  rw [lrndGamma0_def] at hle
  rcases lt_or_eq_of_le hle with hlt | rfl
  · simp only [lrndH_def, hlt.not_ge, ↓reduceIte]
    have h1 := lrndHm1_ge_half hv₁ hv₂
    have h2 := lrndHm2_gt_half hv₂
    nlinarith
  · rw [lrndH_crit_eq hv₁ hv₂]; linarith

theorem lrndH_pair_ne {v₁ v₂ mu : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hv₁_ne : v₁ ≠ 1) (hup : 1 < anisoOrder v₁ v₂) (hmu₀ : 0 < mu) :
    (lrndHp1 v₁ v₂ mu, lrndHp2 v₁ v₂ mu) ≠ (lrndHm1 v₁ v₂, lrndHm2 v₂) := by
  intro heq
  have hfst : lrndHp1 v₁ v₂ mu = lrndHm1 v₁ v₂ := congrArg Prod.fst heq
  have hsnd : lrndHp2 v₁ v₂ mu = lrndHm2 v₂ := congrArg Prod.snd heq
  rcases lt_or_gt_of_ne hv₁_ne with hv₁_lt | hv₁_gt
  · have hlt := lrndHp2_lt_half_of_v1_lt_one hv₁ hv₂ hv₁_lt hmu₀
    have hgt := lrndHm2_gt_half hv₂
    linarith
  · have h1 : 1 ≤ v₁ + mu * v₁ / v₂ := by nlinarith [div_pos (mul_pos hmu₀ hv₁) hv₂]
    have hp := lrndHp1_eq_one_of_gt h1
    have hm := lrndHm1_lt_one hv₁ hv₂ hup
    linarith

theorem lrndSpectralWeight_nonneg {v₁ v₂ mu ell : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L f) (u : ℝ × ℝ) :
    0 ≤ lrndSpectralWeight v₁ v₂ L u := by
  rw [lrndSpectralWeight_def]
  by_cases hu : u = (0, 0)
  · subst hu
    have hr : anisoRadial v₁ v₂ (0, 0) = 0 := by
      simp [anisoRadial_def, Real.zero_rpow hF.v₁_pos.ne', Real.zero_rpow hF.v₂_pos.ne']
    rw [hr, div_zero]
  · exact div_nonneg (hF.nonneg_L u hu)
      (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hu).le

theorem integrable_lrndSpectralWeight_sinc_bound {v₁ v₂ mu ell : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L f) :
    Integrable (fun u : ℝ × ℝ ↦
      (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * lrndSpectralWeight v₁ v₂ L u) volume := by
  obtain ⟨M, _, hL_bd⟩ := abs_le_of_isGeneralizedInvariant hF.v₁_pos hF.v₂_pos hF.cont_L hF.inv_L
  have hrho := integrable_anisoRadial_inv_mul_sinc_bound hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one
  have hL_meas : AEStronglyMeasurable L volume := by
    have hres : AEStronglyMeasurable L (volume.restrict {x : ℝ × ℝ | x ≠ (0, 0)}) :=
      hF.cont_L.aestronglyMeasurable isClosed_singleton.isOpen_compl.measurableSet
    have hae : ∀ᵐ x : ℝ × ℝ ∂volume, x ∈ {x : ℝ × ℝ | x ≠ (0, 0)} :=
      (Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0 : ℝ))).mono
        fun x hx h0 ↦ hx (congrArg Prod.fst h0)
    rwa [Measure.restrict_eq_self_of_ae_mem hae] at hres
  have hrho_meas : Measurable (anisoRadial v₁ v₂) :=
    ((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hF.v₁_pos.le).add
      ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hF.v₂_pos.le)
      |>.measurable
  have hmeas : AEStronglyMeasurable (fun u : ℝ × ℝ ↦
      (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * lrndSpectralWeight v₁ v₂ L u) volume := by
    simp_rw [lrndSpectralWeight_def, div_eq_mul_inv]
    exact (((measurable_const.add (measurable_fst.pow_const 2)).inv.mul
      (measurable_const.add (measurable_snd.pow_const 2)).inv).aestronglyMeasurable).mul
      (hL_meas.mul hrho_meas.inv.aestronglyMeasurable)
  refine (hrho.const_mul M).mono' hmeas (.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (lrndSpectralWeight_nonneg hF u))]
  rw [lrndSpectralWeight_def]
  by_cases hu : u = (0, 0)
  · subst hu
    have hr : anisoRadial v₁ v₂ (0, 0) = 0 := by
      simp [anisoRadial_def, Real.zero_rpow hF.v₁_pos.ne', Real.zero_rpow hF.v₂_pos.ne']
    simp [hr]
  · have hLu : L u ≤ M := (le_abs_self _).trans (hL_bd u hu)
    have hr_nn : 0 ≤ (anisoRadial v₁ v₂ u)⁻¹ :=
      inv_nonneg.mpr (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hu).le
    rw [div_eq_mul_inv]
    calc (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * (L u * (anisoRadial v₁ v₂ u)⁻¹)
        ≤ (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * (M * (anisoRadial v₁ v₂ u)⁻¹) := by
          gcongr
      _ = M * ((1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * (anisoRadial v₁ v₂ u)⁻¹) := by ring

end LRNDDefinitions

section FLRND2Bounds

theorem ae_axes_ne_zero_lrnd :
    ∀ᵐ u : ℝ × ℝ ∂volume, u.1 ≠ 0 ∧ u.2 ≠ 0 :=
  (Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0 : ℝ))).and
    (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (0 : ℝ)))

/-- Global off-axis $\mu$-decay bound for the generalized invariant function $L$ under
`AssumptionFLRND2`: $L(\mathbf{x}) \le C (|x_2| / \rho(\mathbf{x})^{1/\upsilon_2})^\mu$
whenever $x_2 \ne 0$. -/
theorem l_bound_axis_mu {v₁ v₂ mu ell : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L f) :
    ∃ C > 0, ∀ x : ℝ × ℝ, x.2 ≠ 0 →
      L x ≤ C * (|x.2| / anisoRadial v₁ v₂ x ^ (1 / v₂)) ^ mu := by
  obtain ⟨M_L, _, hL_bd⟩ :=
    abs_le_of_isGeneralizedInvariant hF.v₁_pos hF.v₂_pos hF.cont_L hF.inv_L
  have hnhds := hF.asymp_L_axis.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))
  rcases Metric.mem_nhdsWithin_iff.mp hnhds with ⟨δ, hδ_pos, hδ_sub⟩
  let δ₀ : ℝ := min δ 1 / 2
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_lt_one : 1 - δ₀ < 1 := by linarith
  have hδ₀_nn : 0 ≤ 1 - δ₀ := by dsimp [δ₀]; linarith [min_le_right δ 1]
  have h_gap : 0 < (1 - (1 - δ₀) ^ v₁) / 2 := by
    linarith [Real.rpow_lt_one hδ₀_nn hδ₀_lt_one hF.v₁_pos]
  let η : ℝ := min δ₀ (((1 - (1 - δ₀) ^ v₁) / 2) ^ (1 / v₂))
  have hη_pos : 0 < η := lt_min hδ₀_pos (Real.rpow_pos_of_pos h_gap _)
  let C : ℝ := max (2 * ell) (M_L / η ^ mu)
  have hell_pos : 0 < ell := hF.ell_pos
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x hx2 ↦ ?_⟩
  have hx_ne : x ≠ (0, 0) := fun h0 ↦ hx2 (congrArg Prod.snd h0)
  have hρ_pos : 0 < anisoRadial v₁ v₂ x := anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hx_ne
  let y : ℝ × ℝ :=
    (x.1 / anisoRadial v₁ v₂ x ^ (1 / v₁), x.2 / anisoRadial v₁ v₂ x ^ (1 / v₂))
  have hy_rho : anisoRadial v₁ v₂ y = 1 :=
    anisoRadial_proj_eq_one hF.v₁_pos hF.v₂_pos hx_ne
  have hy2 : y.2 ≠ 0 := div_ne_zero hx2 (Real.rpow_pos_of_pos hρ_pos _).ne'
  have hLy_eq : L x = L y := hF.inv_L.eq_proj hF.v₁_pos hF.v₂_pos hx_ne
  have hy2_abs : |y.2| = |x.2| / anisoRadial v₁ v₂ x ^ (1 / v₂) := by
    rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hρ_pos _)]
  rw [hLy_eq, ← hy2_abs]
  have hy_bd : ∀ z : ℝ × ℝ, anisoRadial v₁ v₂ z = 1 → z.2 ≠ 0 → 0 ≤ z.1 →
      L z ≤ C * |z.2| ^ mu := fun z hz_rho hz2 hz1 ↦ by
    have hz_ne : z ≠ (0, 0) := fun h0 ↦ hz2 (congrArg Prod.snd h0)
    by_cases hη_le : η ≤ |z.2|
    · have hLz : L z ≤ M_L := (le_abs_self _).trans (hL_bd z hz_ne)
      have hpow : η ^ mu ≤ |z.2| ^ mu :=
        Real.rpow_le_rpow hη_pos.le hη_le hF.mu_pos.le
      have hη_pow_pos : 0 < η ^ mu := Real.rpow_pos_of_pos hη_pos _
      calc L z ≤ M_L := hLz
        _ = (M_L / η ^ mu) * η ^ mu := by field_simp [hη_pow_pos.ne']
        _ ≤ C * |z.2| ^ mu :=
            mul_le_mul (le_max_right _ _) hpow hη_pow_pos.le (by positivity)
    · have hz2_lt : |z.2| < η := not_le.mp hη_le
      have hz2_pow : |z.2| ^ v₂ < (1 - (1 - δ₀) ^ v₁) / 2 := by
        have hlt : |z.2| < ((1 - (1 - δ₀) ^ v₁) / 2) ^ (1 / v₂) :=
          hz2_lt.trans_le (min_le_right _ _)
        calc |z.2| ^ v₂ < (((1 - (1 - δ₀) ^ v₁) / 2) ^ (1 / v₂)) ^ v₂ :=
              Real.rpow_lt_rpow (abs_nonneg _) hlt hF.v₂_pos
          _ = (1 - (1 - δ₀) ^ v₁) / 2 := by
              rw [← Real.rpow_mul h_gap.le, one_div_mul_cancel hF.v₂_pos.ne', Real.rpow_one]
      have hz1_pow_gt : (1 - δ₀) ^ v₁ < z.1 ^ v₁ := by
        rw [anisoRadial_def, abs_of_nonneg hz1] at hz_rho
        linarith
      have hz1_pow_le : z.1 ^ v₁ ≤ 1 := by
        rw [anisoRadial_def, abs_of_nonneg hz1] at hz_rho
        linarith [Real.rpow_nonneg (abs_nonneg z.2) v₂]
      have hz1_gt : 1 - δ₀ < z.1 := by
        by_contra hle; push Not at hle
        exact hz1_pow_gt.not_ge (Real.rpow_le_rpow hz1 hle hF.v₁_pos.le)
      have hz1_le : z.1 ≤ 1 := by
        by_contra hgt; push Not at hgt
        exact hz1_pow_le.not_gt (Real.one_lt_rpow hgt hF.v₁_pos)
      have hdist : dist z (1, 0) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
        have hδ₀_lt : δ₀ < δ := by dsimp [δ₀]; linarith [min_le_left δ 1, hδ_pos]
        refine max_lt ?_ ?_
        · rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        · exact hz2_lt.trans_le ((min_le_left _ _).trans hδ₀_lt.le)
      have hlt2 := hδ_sub ⟨hdist, hz2⟩
      have hden : 0 < ell * (|z.2| / anisoRadial v₁ v₂ z ^ (1 / v₂)) ^ mu := by
        rw [hz_rho, Real.one_rpow, div_one]
        exact mul_pos hF.ell_pos (Real.rpow_pos_of_pos (abs_pos.mpr hz2) _)
      have hLz : L z ≤ 2 * (ell * |z.2| ^ mu) := by
        have h := (div_lt_iff₀ hden).mp hlt2
        simpa [hz_rho] using h.le
      calc L z ≤ (2 * ell) * |z.2| ^ mu := by linarith
        _ ≤ C * |z.2| ^ mu :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _)
  rcases le_or_gt 0 y.1 with hy1 | hy1
  · exact hy_bd y hy_rho hy2 hy1
  · have hneg_rho : anisoRadial v₁ v₂ (-y) = 1 := by
      simpa [anisoRadial_def] using hy_rho
    have hneg_bd := hy_bd (-y) hneg_rho (neg_ne_zero.mpr hy2) (neg_nonneg.mpr hy1.le)
    have hev : L (-y) = L y := hF.even_L y
    simpa [hev] using hneg_bd

/-- Global $\rho(\mathbf{x})^{-1}$ upper bound on $f$ over $\Pi^2$ under `AssumptionFLRND2`. -/
theorem exists_bound_flrnd2_rho {v₁ v₂ mu ell : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L f) :
    ∃ K > 0, ∀ x ∈ piBox, x.2 ≠ 0 → f x ≤ K * (anisoRadial v₁ v₂ x)⁻¹ := by
  obtain ⟨M_L, _, hML⟩ := abs_le_of_isGeneralizedInvariant hF.v₁_pos hF.v₂_pos hF.cont_L hF.inv_L
  have hnhds := hF.asymp_f.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))
  rcases Metric.mem_nhdsWithin_iff.mp hnhds with ⟨δ, hδ_pos, hδ_sub⟩
  obtain ⟨M_out, hM_out⟩ := hF.bdd_away (δ / 2) (by positivity)
  let R₀ : ℝ := Real.pi ^ v₁ + Real.pi ^ v₂
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  let K : ℝ := max (2 * M_L) (max M_out 1 * R₀)
  refine ⟨K, by positivity, fun x hx hx2 ↦ ?_⟩
  have hx_ne : x ≠ (0, 0) := fun h0 ↦ hx2 (congrArg Prod.snd h0)
  have hρ_pos : 0 < anisoRadial v₁ v₂ x := anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hx_ne
  by_cases hnorm : l1Norm2 x ≤ δ / 2
  · have hdist : dist x (0, 0) < δ := by
      have hle : dist x (0, 0) ≤ l1Norm2 x := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, l1Norm2_def]
        exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
      linarith
    have hlt2 := hδ_sub ⟨hdist, hx2⟩
    have hLx_pos : 0 < L x := hF.pos_L_off_axis x hx2
    have hfx : f x * anisoRadial v₁ v₂ x ≤ 2 * L x := ((div_lt_iff₀ hLx_pos).mp hlt2).le
    have hLx : L x ≤ M_L := (le_abs_self _).trans (hML x hx_ne)
    calc f x = (f x * anisoRadial v₁ v₂ x) * (anisoRadial v₁ v₂ x)⁻¹ := by
          field_simp [hρ_pos.ne']
      _ ≤ (2 * M_L) * (anisoRadial v₁ v₂ x)⁻¹ :=
          mul_le_mul_of_nonneg_right (hfx.trans (by linarith)) (inv_nonneg.mpr hρ_pos.le)
      _ ≤ K * (anisoRadial v₁ v₂ x)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hρ_pos.le)
  · have hgt : δ / 2 < l1Norm2 x := lt_of_not_ge hnorm
    have hfx : f x ≤ M_out := hM_out x hx hgt
    have hρ_le : anisoRadial v₁ v₂ x ≤ R₀ := by
      rw [anisoRadial_def]
      have hx1 : |x.1| ≤ Real.pi := abs_le.mpr (mem_piBox_iff.mp hx).1
      have hx2' : |x.2| ≤ Real.pi := abs_le.mpr (mem_piBox_iff.mp hx).2
      exact add_le_add (Real.rpow_le_rpow (abs_nonneg _) hx1 hF.v₁_pos.le)
        (Real.rpow_le_rpow (abs_nonneg _) hx2' hF.v₂_pos.le)
    have h1_le : 1 ≤ R₀ * (anisoRadial v₁ v₂ x)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hρ_pos]; exact hρ_le
    calc f x ≤ max M_out 1 := hfx.trans (le_max_left _ _)
      _ ≤ max M_out 1 * (R₀ * (anisoRadial v₁ v₂ x)⁻¹) :=
          le_mul_of_one_le_right (by positivity) h1_le
      _ = (max M_out 1 * R₀) * (anisoRadial v₁ v₂ x)⁻¹ := by ring
      _ ≤ K * (anisoRadial v₁ v₂ x)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hρ_pos.le)

/-- Global $\mu$-weighted upper bound on $f$ over $\Pi^2$ under `AssumptionFLRND2` and the
off-origin axis decay bound. -/
theorem exists_bound_flrnd2_mu {v₁ v₂ mu ell : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L f)
    (hf_axis : ∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
      ∀ u ∈ piBox, delta < l1Norm2 u → f u ≤ M * |u.2| ^ mu) :
    ∃ K > 0, ∀ x ∈ piBox, x.2 ≠ 0 →
      f x ≤ K * |x.2| ^ mu * (anisoRadial v₁ v₂ x) ^ (-(1 + mu / v₂)) := by
  obtain ⟨C_L, hCL, hL_bd⟩ := l_bound_axis_mu hF
  have hnhds := hF.asymp_f.eventually (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2))
  rcases Metric.mem_nhdsWithin_iff.mp hnhds with ⟨δ, hδ_pos, hδ_sub⟩
  obtain ⟨M_out, hM_out⟩ := hf_axis (δ / 2) (by positivity)
  let R₀ : ℝ := Real.pi ^ v₁ + Real.pi ^ v₂
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  let w : ℝ := 1 + mu / v₂
  have hmu_pos := hF.mu_pos
  have hv₂_pos := hF.v₂_pos
  have hw_pos : 0 < w := by dsimp [w]; positivity
  let K : ℝ := max (2 * C_L) (max M_out 1 * R₀ ^ w)
  refine ⟨K, by positivity, fun x hx hx2 ↦ ?_⟩
  have hx_ne : x ≠ (0, 0) := fun h0 ↦ hx2 (congrArg Prod.snd h0)
  have hρ_pos : 0 < anisoRadial v₁ v₂ x := anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hx_ne
  have hpow_eq : (anisoRadial v₁ v₂ x)⁻¹ * (anisoRadial v₁ v₂ x ^ (1 / v₂)) ^ (-mu) =
      (anisoRadial v₁ v₂ x) ^ (-w) := by
    rw [← Real.rpow_mul hρ_pos.le, ← Real.rpow_neg_one, ← Real.rpow_add hρ_pos]
    congr 1; dsimp [w]; ring
  by_cases hnorm : l1Norm2 x ≤ δ / 2
  · have hdist : dist x (0, 0) < δ := by
      have hle : dist x (0, 0) ≤ l1Norm2 x := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, l1Norm2_def]
        exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
      linarith
    have hlt2 := hδ_sub ⟨hdist, hx2⟩
    have hLx_pos : 0 < L x := hF.pos_L_off_axis x hx2
    have hfx : f x * anisoRadial v₁ v₂ x ≤ 2 * L x := ((div_lt_iff₀ hLx_pos).mp hlt2).le
    have hL_x := hL_bd x hx2
    have hdiv_rpow : (|x.2| / anisoRadial v₁ v₂ x ^ (1 / v₂)) ^ mu =
        |x.2| ^ mu * (anisoRadial v₁ v₂ x ^ (1 / v₂)) ^ (-mu) := by
      rw [Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hρ_pos.le _), div_eq_mul_inv,
        Real.rpow_neg (Real.rpow_nonneg hρ_pos.le _)]
    rw [hdiv_rpow] at hL_x
    calc f x = (f x * anisoRadial v₁ v₂ x) * (anisoRadial v₁ v₂ x)⁻¹ := by
          field_simp [hρ_pos.ne']
      _ ≤ (2 * (C_L * (|x.2| ^ mu * (anisoRadial v₁ v₂ x ^ (1 / v₂)) ^ (-mu)))) *
            (anisoRadial v₁ v₂ x)⁻¹ :=
          mul_le_mul_of_nonneg_right (hfx.trans (by linarith)) (inv_nonneg.mpr hρ_pos.le)
      _ = (2 * C_L) * |x.2| ^ mu *
            ((anisoRadial v₁ v₂ x)⁻¹ * (anisoRadial v₁ v₂ x ^ (1 / v₂)) ^ (-mu)) := by ring
      _ = (2 * C_L) * |x.2| ^ mu * (anisoRadial v₁ v₂ x) ^ (-w) := by rw [hpow_eq]
      _ ≤ K * |x.2| ^ mu * (anisoRadial v₁ v₂ x) ^ (-w) := by
          gcongr; exact le_max_left _ _
  · have hgt : δ / 2 < l1Norm2 x := lt_of_not_ge hnorm
    have hfx : f x ≤ M_out * |x.2| ^ mu := hM_out x hx hgt
    have hρ_le : anisoRadial v₁ v₂ x ≤ R₀ := by
      rw [anisoRadial_def]
      have hx1 : |x.1| ≤ Real.pi := abs_le.mpr (mem_piBox_iff.mp hx).1
      have hx2' : |x.2| ≤ Real.pi := abs_le.mpr (mem_piBox_iff.mp hx).2
      exact add_le_add (Real.rpow_le_rpow (abs_nonneg _) hx1 hF.v₁_pos.le)
        (Real.rpow_le_rpow (abs_nonneg _) hx2' hF.v₂_pos.le)
    have h1_le : 1 ≤ R₀ ^ w * (anisoRadial v₁ v₂ x) ^ (-w) := by
      rw [Real.rpow_neg hρ_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hρ_pos _)]
      exact Real.rpow_le_rpow hρ_pos.le hρ_le hw_pos.le
    calc f x ≤ max M_out 1 * |x.2| ^ mu :=
          hfx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg (abs_nonneg _) _))
      _ ≤ max M_out 1 * |x.2| ^ mu * (R₀ ^ w * (anisoRadial v₁ v₂ x) ^ (-w)) :=
          le_mul_of_one_le_right (by positivity) h1_le
      _ = (max M_out 1 * R₀ ^ w) * |x.2| ^ mu * (anisoRadial v₁ v₂ x) ^ (-w) := by ring
      _ ≤ K * |x.2| ^ mu * (anisoRadial v₁ v₂ x) ^ (-w) := by
          gcongr; exact le_max_right _ _

theorem ae_bound_flrnd2_mu {v₁ v₂ mu ell : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L f)
    (hf_axis : ∀ delta : ℝ, 0 < delta → ∃ M : ℝ,
      ∀ u ∈ piBox, delta < l1Norm2 u → f u ≤ M * |u.2| ^ mu) :
    ∃ K > 0, ∀ᵐ x ∂volume.restrict piBox,
      f x ≤ K * |x.2| ^ mu * (anisoRadial v₁ v₂ x) ^ (-(1 + mu / v₂)) := by
  obtain ⟨K, hK, hbd⟩ := exists_bound_flrnd2_mu hF hf_axis
  refine ⟨K, hK, ?_⟩
  rw [piBox_def, ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
  filter_upwards [ae_axes_ne_zero_lrnd] with x ⟨_, hx2⟩ hx_pi
  exact hbd x hx_pi hx2

end FLRND2Bounds

section SliceIntegrals

theorem integrable_inv_one_add_rpow_of_gt {v : ℝ} (hv : 1 < v) :
    Integrable (fun w : ℝ ↦ (1 + |w| ^ v)⁻¹) volume := by
  have hv_pos : 0 < v := lt_trans zero_lt_one hv
  have hcont : Continuous (fun w : ℝ ↦ (1 + |w| ^ v)⁻¹) :=
    (continuous_const.add (continuous_abs.rpow_const fun _ ↦ Or.inr hv_pos.le)).inv₀
      fun w ↦ (by have := Real.rpow_nonneg (abs_nonneg w) v; simp only [Pi.add_apply]; linarith)
  have hIcc : IntegrableOn (fun w : ℝ ↦ (1 + |w| ^ v)⁻¹) (Set.Icc (-1) 1) volume :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hIoi : IntegrableOn (fun w : ℝ ↦ (1 + |w| ^ v)⁻¹) (Set.Ioi 1) volume := by
    have hint := integrableOn_Ioi_rpow_of_lt (a := -v) (by linarith) zero_lt_one
    refine hint.mono' hcont.measurable.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 1 < w)
    have hnn : 0 ≤ (1 + |w| ^ v)⁻¹ := by have := Real.rpow_nonneg (abs_nonneg w) v; positivity
    have hpos : 0 < 1 + |w| ^ v := by have := Real.rpow_nonneg (abs_nonneg w) v; linarith
    have hw_pos : 0 < w := zero_lt_one.trans hw
    rw [Real.norm_of_nonneg hnn, Real.rpow_neg hw_pos.le,
      inv_le_inv₀ hpos (Real.rpow_pos_of_pos hw_pos v), abs_of_pos hw_pos]
    linarith
  have hIio : IntegrableOn (fun w : ℝ ↦ (1 + |w| ^ v)⁻¹) (Set.Iio (-1)) volume := by
    have hpre := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding).mpr hIoi
    have hpre_eq : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi 1 = Set.Iio (-1 : ℝ) := by ext w; simp
    rw [hpre_eq] at hpre
    exact hpre.congr_fun (fun w _ ↦ by simp) measurableSet_Iio
  have huniv : Set.Iio (-1 : ℝ) ∪ Set.Icc (-1) 1 ∪ Set.Ioi 1 = Set.univ := by
    ext w
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases h1 : w < -1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : w ≤ 1
      · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
      · exact Or.inr (not_le.mp h2)
  rw [← integrableOn_univ, ← huniv]
  exact (hIio.union hIcc).union hIoi

private lemma integrable_L_slice_left {v₁ v₂ mu ell : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L f) (hcond : 1 < v₁ + mu * v₁ / v₂) :
    Integrable (fun w : ℝ ↦ L (w, 1) / (|w| ^ v₁ + 1)) volume := by
  obtain ⟨C_L, _, hL_bd⟩ := l_bound_axis_mu hF
  have hint := integrable_inv_anisoRadial_slice_mu
    hF.v₁_pos hF.v₂_pos hF.mu_pos hF.mu_lt_one hcond
  have hcont : Continuous (fun w : ℝ ↦ L (w, 1) / (|w| ^ v₁ + 1)) := by
    have hL1 : Continuous (fun w : ℝ ↦ L (w, 1)) :=
      hF.cont_L.comp_continuous (continuous_id.prodMk continuous_const) fun w h0 ↦ by
        have := congrArg Prod.snd h0; norm_num at this
    exact hL1.div ((continuous_abs.rpow_const fun _ ↦ Or.inr hF.v₁_pos.le).add continuous_const)
      fun w ↦ by have := Real.rpow_nonneg (abs_nonneg w) v₁; linarith
  refine (hint.const_mul C_L).mono' hcont.aestronglyMeasurable (.of_forall fun w ↦ ?_)
  have h1ne : ((w, (1 : ℝ)) : ℝ × ℝ).2 ≠ 0 := one_ne_zero
  have hden_pos : 0 < |w| ^ v₁ + 1 := by have := Real.rpow_nonneg (abs_nonneg w) v₁; linarith
  have hnn : 0 ≤ L (w, 1) / (|w| ^ v₁ + 1) :=
    div_nonneg (hF.nonneg_L _ fun h0 ↦ h1ne (congrArg Prod.snd h0)) hden_pos.le
  rw [Real.norm_of_nonneg hnn]
  have hL := hL_bd (w, 1) h1ne
  have hrho : anisoRadial v₁ v₂ (w, 1) = |w| ^ v₁ + 1 := by
    simp [anisoRadial_def, Real.one_rpow]
  rw [hrho] at hL
  calc L (w, 1) / (|w| ^ v₁ + 1)
      ≤ C_L * (|(1 : ℝ)| / (|w| ^ v₁ + 1) ^ (1 / v₂)) ^ mu / (|w| ^ v₁ + 1) :=
        div_le_div_of_nonneg_right hL hden_pos.le
    _ = C_L * ((1 / (|w| ^ v₁ + 1) ^ (1 / v₂)) ^ mu / (|w| ^ v₁ + 1)) := by
        simp only [abs_one]; ring

private lemma integral_L_slice_left_pos {v₁ v₂ mu ell : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L f) (hcond : 1 < v₁ + mu * v₁ / v₂) :
    0 < ∫ w : ℝ, L (w, 1) / (|w| ^ v₁ + 1) := by
  have hint := integrable_L_slice_left hF hcond
  have hnn : 0 ≤ᵐ[volume] fun w : ℝ ↦ L (w, 1) / (|w| ^ v₁ + 1) := .of_forall fun w ↦
    div_nonneg (hF.nonneg_L (w, 1) (by simp))
      (by have := Real.rpow_nonneg (abs_nonneg w) v₁; linarith)
  have hsupp : Function.support (fun w : ℝ ↦ L (w, 1) / (|w| ^ v₁ + 1)) = Set.univ :=
    Set.eq_univ_of_forall fun w ↦
      (div_pos (hF.pos_L_off_axis (w, 1) one_ne_zero)
        (by have := Real.rpow_nonneg (abs_nonneg w) v₁; linarith)).ne'
  exact (integral_pos_iff_support_of_nonneg_ae hnn hint).mpr (by rw [hsupp]; simp)

private lemma integrable_L_slice_right {v₁ v₂ mu ell : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L f) (hv₂ : 1 < v₂) :
    Integrable (fun w : ℝ ↦ L (1, w) / (1 + |w| ^ v₂)) volume := by
  obtain ⟨M_L, _, hL_bd⟩ :=
    abs_le_of_isGeneralizedInvariant hF.v₁_pos hF.v₂_pos hF.cont_L hF.inv_L
  have hint := integrable_inv_one_add_rpow_of_gt hv₂
  have hcont : Continuous (fun w : ℝ ↦ L (1, w) / (1 + |w| ^ v₂)) := by
    have hL2 : Continuous (fun w : ℝ ↦ L (1, w)) :=
      hF.cont_L.comp_continuous (continuous_const.prodMk continuous_id) fun w h0 ↦ by
        have := congrArg Prod.fst h0; norm_num at this
    exact hL2.div (continuous_const.add (continuous_abs.rpow_const fun _ ↦ Or.inr hF.v₂_pos.le))
      fun w ↦ by have := Real.rpow_nonneg (abs_nonneg w) v₂; linarith
  refine (hint.const_mul M_L).mono' hcont.aestronglyMeasurable (.of_forall fun w ↦ ?_)
  have h1ne : ((1 : ℝ), w) ≠ (0, 0) := by simp
  have hden_pos : 0 < 1 + |w| ^ v₂ := by have := Real.rpow_nonneg (abs_nonneg w) v₂; linarith
  rw [Real.norm_of_nonneg (div_nonneg (hF.nonneg_L _ h1ne) hden_pos.le)]
  have hL : L (1, w) ≤ M_L := (le_abs_self _).trans (hL_bd _ h1ne)
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hL (inv_nonneg.mpr hden_pos.le)

private lemma integral_L_slice_right_pos {v₁ v₂ mu ell : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L f) (hv₂ : 1 < v₂) :
    0 < ∫ w : ℝ, L (1, w) / (1 + |w| ^ v₂) := by
  have hint := integrable_L_slice_right hF hv₂
  have hnn : 0 ≤ᵐ[volume] fun w : ℝ ↦ L (1, w) / (1 + |w| ^ v₂) := .of_forall fun w ↦
    div_nonneg (hF.nonneg_L (1, w) (by simp))
      (by have := Real.rpow_nonneg (abs_nonneg w) v₂; linarith)
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Function.support (fun w : ℝ ↦ L (1, w) / (1 + |w| ^ v₂)) :=
    fun w hw ↦ (div_pos (hF.pos_L_off_axis (1, w) hw.1.ne')
      (by have := Real.rpow_nonneg (abs_nonneg w) v₂; linarith)).ne'
  have hpos : 0 < volume (Function.support (fun w : ℝ ↦ L (1, w) / (1 + |w| ^ v₂))) := by
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
    exact zero_lt_one
  exact (integral_pos_iff_support_of_nonneg_ae hnn hint).mpr hpos

theorem lrndKappaPlusSq_pos {v₁ v₂ mu ell : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L f) (hcrit : v₁ + mu * v₁ / v₂ ≠ 1) :
    0 < lrndKappaPlusSq v₁ v₂ mu ell L := by
  rw [lrndKappaPlusSq_def]
  have hp2_0 : 0 < lrndHp2 v₁ v₂ mu := lrndHp2_pos hF.mu_lt_one
  have hp2_1 : lrndHp2 v₁ v₂ mu < 1 :=
    lrndHp2_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one hF.mu_pos
  have hc2 := fbmSpectralConst_pos hp2_0 hp2_1
  split_ifs with hlt
  · have hp1_0 : 0 < lrndHp1 v₁ v₂ mu :=
      lt_trans (by norm_num) (lrndHp1_gt_half hF.v₁_pos hF.v₂_pos hF.mu_pos)
    have hp1_1 := lrndHp1_lt_one_of_lt hlt
    exact mul_pos (mul_pos hF.ell_pos (fbmSpectralConst_pos hp1_0 hp1_1)) hc2
  · have hgt : 1 < v₁ + mu * v₁ / v₂ := lt_of_le_of_ne (not_lt.mp hlt) hcrit.symm
    exact mul_pos hc2 (integral_L_slice_left_pos hF hgt)

theorem lrndKappaMinusSq_pos {v₁ v₂ mu ell : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRND2 v₁ v₂ mu ell L f) (hv₂ : v₂ ≠ 1) :
    0 < lrndKappaMinusSq v₁ v₂ L := by
  rw [lrndKappaMinusSq_def]
  split_ifs with hlt
  · have hL01 : 0 < L (0, 1) := hF.pos_L_off_axis (0, 1) one_ne_zero
    have hm2_0 : 0 < lrndHm2 v₂ := lt_trans (by norm_num) (lrndHm2_gt_half hF.v₂_pos)
    have hm2_1 := lrndHm2_lt_one_of_lt hlt
    exact mul_pos (mul_pos hL01 (by positivity)) (fbmSpectralConst_pos hm2_0 hm2_1)
  · have hv₂_gt : 1 < v₂ := lt_of_le_of_ne (not_lt.mp hlt) hv₂.symm
    have hm1_0 : 0 < lrndHm1 v₁ v₂ :=
      lt_of_lt_of_le (by norm_num) (lrndHm1_ge_half hF.v₁_pos hF.v₂_pos)
    have hm1_1 := lrndHm1_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one
    exact mul_pos (fbmSpectralConst_pos hm1_0 hm1_1) (integral_L_slice_right_pos hF hv₂_gt)

end SliceIntegrals

end Papers.arxiv_2301_02015
