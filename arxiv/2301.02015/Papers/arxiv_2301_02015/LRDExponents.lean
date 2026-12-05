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

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2301_02015.RadialIntegrability

/-!
# Long-Range Dependence Exponents, Normalizations, and Asymptotic Constants

Formalizes the Hurst exponents `\eqref{H+}`, `\eqref{Hgamma}`, anisotropic normalization
$d_{\lambda,\gamma}$, and asymptotic constants `\eqref{kappa1}`–`\eqref{kappa2}` (with the sharp
repair $4\pi L(1, 0)(\gamma \upsilon_2 - 1)$ at $\upsilon_1 = 1$) under Assumption
$(\mathrm{F})_{\mathrm{LRD}}$ in Donatas Surgailis, *Scaling transition for singular linear
random fields on $\mathbb{Z}^2$: spectral approach* (`arXiv:2301.02015`).

## Main declarations
- `lrdHp1`, `lrdHp2`, `lrdHm1`, `lrdHm2`, `lrdGamma0`, `lrdH`, `lrdNorm`, `lrdKappaPlusSq`.
- `lrdKappaPlusSq_pos`, `lrdKappaPlusSq_lt_one_eval`, `lrdKappaPlusSq_gt_one_eval`.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: `\eqref{H+}`, `\eqref{Hgamma}`,
  `\eqref{kappa1}`, `\eqref{kappa2}`, Theorem 1, Remark 1.

## Formalization notes
- In `\eqref{kappa1}` (TeX line 962), the paper writes $\kappa_+^2 = 4\pi L(1,0)\gamma\upsilon_2$
  for $\upsilon_1 = 1, \gamma > 1/\upsilon_2$; the true limit is
  $4\pi L(1,0)(\gamma \upsilon_2 - 1)$ because the Dirichlet factor
  $\lambda^{-1} D_{\lfloor \lambda x_1 \rfloor}(u_1 / \lambda^{\gamma\upsilon_2})$ decays once
  $|u_1| \gg \lambda^{\gamma\upsilon_2 - 1}$ rather than staying uniform up to
  $\lambda^{\gamma\upsilon_2}\pi$.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

section Exponents

/-- Upper-regime horizontal Hurst exponent $H^+_1 = \frac{1}{2}(1 + (\upsilon_1 \wedge 1))$
(`\eqref{H+}`). -/
noncomputable def lrdHp1 (v₁ : ℝ) : ℝ := (1 + min v₁ 1) / 2

/-- Definitional unfolding of `lrdHp1`. -/
theorem lrdHp1_def (v₁ : ℝ) : lrdHp1 v₁ = (1 + min v₁ 1) / 2 := by
  unfold lrdHp1; rfl

/-- Upper-regime vertical Hurst exponent
$H^+_2 = \frac{1}{2}(1 + \upsilon_2 - \upsilon_2 / (\upsilon_1 \vee 1))$ (`\eqref{H+}`). -/
noncomputable def lrdHp2 (v₁ v₂ : ℝ) : ℝ := (1 + v₂ - v₂ / max v₁ 1) / 2

/-- Definitional unfolding of `lrdHp2`. -/
theorem lrdHp2_def (v₁ v₂ : ℝ) : lrdHp2 v₁ v₂ = (1 + v₂ - v₂ / max v₁ 1) / 2 := by
  unfold lrdHp2; rfl

/-- Lower-regime horizontal Hurst exponent
$H^-_1 = \frac{1}{2}(1 + \upsilon_1 - \upsilon_1 / (\upsilon_2 \vee 1))$ (`\eqref{H+}`). -/
noncomputable def lrdHm1 (v₁ v₂ : ℝ) : ℝ := (1 + v₁ - v₁ / max v₂ 1) / 2

/-- Definitional unfolding of `lrdHm1`. -/
theorem lrdHm1_def (v₁ v₂ : ℝ) : lrdHm1 v₁ v₂ = (1 + v₁ - v₁ / max v₂ 1) / 2 := by
  unfold lrdHm1; rfl

/-- Lower-regime vertical Hurst exponent $H^-_2 = \frac{1}{2}(1 + (\upsilon_2 \wedge 1))$
(`\eqref{H+}`). -/
noncomputable def lrdHm2 (v₂ : ℝ) : ℝ := (1 + min v₂ 1) / 2

/-- Definitional unfolding of `lrdHm2`. -/
theorem lrdHm2_def (v₂ : ℝ) : lrdHm2 v₂ = (1 + min v₂ 1) / 2 := by
  unfold lrdHm2; rfl

/-- Critical anisotropy exponent $\gamma_0 = \upsilon_1 / \upsilon_2$. -/
noncomputable def lrdGamma0 (v₁ v₂ : ℝ) : ℝ := v₁ / v₂

/-- Definitional unfolding of `lrdGamma0`. -/
theorem lrdGamma0_def (v₁ v₂ : ℝ) : lrdGamma0 v₁ v₂ = v₁ / v₂ := by
  unfold lrdGamma0; rfl

/-- Anisotropic scaling exponent $H(\gamma)$ in `\eqref{Hgamma}`. -/
noncomputable def lrdH (v₁ v₂ gamma : ℝ) : ℝ :=
  if v₁ / v₂ ≤ gamma then lrdHp1 v₁ + gamma * lrdHp2 v₁ v₂
  else lrdHm1 v₁ v₂ + gamma * lrdHm2 v₂

/-- Definitional unfolding of `lrdH`. -/
theorem lrdH_def (v₁ v₂ gamma : ℝ) :
    lrdH v₁ v₂ gamma =
      if v₁ / v₂ ≤ gamma then lrdHp1 v₁ + gamma * lrdHp2 v₁ v₂
      else lrdHm1 v₁ v₂ + gamma * lrdHm2 v₂ := by
  unfold lrdH; rfl

@[simp]
theorem lrdHp1_of_le_one {v₁ : ℝ} (hv₁ : v₁ ≤ 1) : lrdHp1 v₁ = (1 + v₁) / 2 := by
  rw [lrdHp1_def, min_eq_left hv₁]

@[simp]
theorem lrdHp1_of_one_le {v₁ : ℝ} (hv₁ : 1 ≤ v₁) : lrdHp1 v₁ = 1 := by
  rw [lrdHp1_def, min_eq_right hv₁]; norm_num

@[simp]
theorem lrdHp2_of_le_one {v₁ : ℝ} (hv₁ : v₁ ≤ 1) (v₂ : ℝ) : lrdHp2 v₁ v₂ = 1 / 2 := by
  rw [lrdHp2_def, max_eq_right hv₁, div_one]; ring

@[simp]
theorem lrdHp2_of_one_le {v₁ : ℝ} (hv₁ : 1 ≤ v₁) (v₂ : ℝ) :
    lrdHp2 v₁ v₂ = (1 + v₂ - v₂ / v₁) / 2 := by
  rw [lrdHp2_def, max_eq_left hv₁]

@[simp]
theorem lrdHm1_of_le_one (v₁ : ℝ) {v₂ : ℝ} (hv₂ : v₂ ≤ 1) : lrdHm1 v₁ v₂ = 1 / 2 := by
  rw [lrdHm1_def, max_eq_right hv₂, div_one]; ring

@[simp]
theorem lrdHm1_of_one_le (v₁ : ℝ) {v₂ : ℝ} (hv₂ : 1 ≤ v₂) :
    lrdHm1 v₁ v₂ = (1 + v₁ - v₁ / v₂) / 2 := by
  rw [lrdHm1_def, max_eq_left hv₂]

@[simp]
theorem lrdHm2_of_le_one {v₂ : ℝ} (hv₂ : v₂ ≤ 1) : lrdHm2 v₂ = (1 + v₂) / 2 := by
  rw [lrdHm2_def, min_eq_left hv₂]

@[simp]
theorem lrdHm2_of_one_le {v₂ : ℝ} (hv₂ : 1 ≤ v₂) : lrdHm2 v₂ = 1 := by
  rw [lrdHm2_def, min_eq_right hv₂]; norm_num

theorem lrdHm2_eq_lrdHp1 (v₂ : ℝ) : lrdHm2 v₂ = lrdHp1 v₂ := by
  rw [lrdHm2_def, lrdHp1_def]

theorem lrdHm1_eq_lrdHp2 (v₁ v₂ : ℝ) : lrdHm1 v₁ v₂ = lrdHp2 v₂ v₁ := by
  rw [lrdHm1_def, lrdHp2_def]

theorem lrdH_of_le {v₁ v₂ gamma : ℝ} (h : v₁ / v₂ ≤ gamma) :
    lrdH v₁ v₂ gamma = lrdHp1 v₁ + gamma * lrdHp2 v₁ v₂ := by
  rw [lrdH_def]
  simp only [h, ↓reduceIte]

theorem lrdH_of_gt {v₁ v₂ gamma : ℝ} (h : gamma < v₁ / v₂) :
    lrdH v₁ v₂ gamma = lrdHm1 v₁ v₂ + gamma * lrdHm2 v₂ := by
  rw [lrdH_def]
  simp only [not_le.mpr h, ↓reduceIte]

/-- At $\gamma = \gamma_0 = \upsilon_1 / \upsilon_2$, the upper and lower formulas for $H(\gamma)$
agree and equal $(1 + \upsilon_1 + \upsilon_1 / \upsilon_2) / 2$. -/
theorem lrdH_gamma0 {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    lrdHp1 v₁ + (v₁ / v₂) * lrdHp2 v₁ v₂ = (1 + v₁ + v₁ / v₂) / 2 ∧
      lrdHm1 v₁ v₂ + (v₁ / v₂) * lrdHm2 v₂ = (1 + v₁ + v₁ / v₂) / 2 := by
  have hplus : lrdHp1 v₁ + (v₁ / v₂) * lrdHp2 v₁ v₂ = (1 + v₁ + v₁ / v₂) / 2 := by
    rcases le_total v₁ 1 with h1 | h1
    · rw [lrdHp1_of_le_one h1, lrdHp2_of_le_one h1]; ring
    · rw [lrdHp1_of_one_le h1, lrdHp2_of_one_le h1]
      field_simp [hv₁.ne', hv₂.ne']; ring
  have hminus : lrdHm1 v₁ v₂ + (v₁ / v₂) * lrdHm2 v₂ = (1 + v₁ + v₁ / v₂) / 2 := by
    rcases le_total v₂ 1 with h2 | h2
    · rw [lrdHm1_of_le_one v₁ h2, lrdHm2_of_le_one h2]
      field_simp [hv₂.ne']; ring
    · rw [lrdHm1_of_one_le v₁ h2, lrdHm2_of_one_le h2]
      field_simp [hv₂.ne']; ring
  exact ⟨hplus, hminus⟩

/-- Continuity of $\gamma \mapsto H(\gamma)$ on $\mathbb{R}$. -/
theorem continuous_lrdH {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    Continuous (lrdH v₁ v₂) := by
  have heq : lrdH v₁ v₂ = fun gamma ↦
      if gamma ≤ v₁ / v₂ then lrdHm1 v₁ v₂ + gamma * lrdHm2 v₂
      else lrdHp1 v₁ + gamma * lrdHp2 v₁ v₂ := by
    ext gamma
    rcases lt_trichotomy gamma (v₁ / v₂) with hlt | rfl | hgt
    · rw [lrdH_of_gt hlt]
      simp only [hlt.le, ↓reduceIte]
    · rw [lrdH_of_le le_rfl]
      simp only [le_rfl, ↓reduceIte, (lrdH_gamma0 hv₁ hv₂).1, (lrdH_gamma0 hv₁ hv₂).2]
    · rw [lrdH_of_le hgt.le]
      simp only [not_le.mpr hgt, ↓reduceIte]
  rw [heq]
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun _ h ↦ ?_
  rw [h, (lrdH_gamma0 hv₁ hv₂).1, (lrdH_gamma0 hv₁ hv₂).2]

theorem lrdHp1_pos_half_lt {v₁ : ℝ} (hv₁ : 0 < v₁) : 1 / 2 < lrdHp1 v₁ := by
  rw [lrdHp1_def]
  linarith [lt_min hv₁ zero_lt_one]

theorem lrdHp1_le_one (v₁ : ℝ) : lrdHp1 v₁ ≤ 1 := by
  rw [lrdHp1_def]
  linarith [min_le_right v₁ 1]

theorem lrdHp2_ge_half {v₁ v₂ : ℝ} (hv₂ : 0 < v₂) : 1 / 2 ≤ lrdHp2 v₁ v₂ := by
  rw [lrdHp2_def]
  have h1 : 1 ≤ max v₁ 1 := le_max_right _ _
  have hdiv : v₂ / max v₁ 1 ≤ v₂ := div_le_self hv₂.le h1
  linarith

theorem lrdHp2_lt_one {v₁ v₂ : ℝ} (_ : 0 < v₁) (hv₂ : 0 < v₂) (hup : 1 < anisoOrder v₁ v₂) :
    lrdHp2 v₁ v₂ < 1 := by
  rcases le_or_gt v₁ 1 with h1 | h1
  · rw [lrdHp2_of_le_one h1]; norm_num
  · rw [lrdHp2_of_one_le h1.le]
    rw [anisoOrder_def, one_div, one_div] at hup
    have h1v : 1 - v₁⁻¹ < v₂⁻¹ := by linarith
    have hmul : v₂ * (1 - v₁⁻¹) < 1 := by
      calc v₂ * (1 - v₁⁻¹) < v₂ * v₂⁻¹ := mul_lt_mul_of_pos_left h1v hv₂
        _ = 1 := mul_inv_cancel₀ hv₂.ne'
    have hdiv : v₂ - v₂ / v₁ = v₂ * (1 - v₁⁻¹) := by ring
    linarith

theorem lrdHm1_ge_half {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) : 1 / 2 ≤ lrdHm1 v₁ v₂ := by
  rw [lrdHm1_eq_lrdHp2]
  exact lrdHp2_ge_half hv₁

theorem lrdHm1_lt_one {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hup : 1 < anisoOrder v₁ v₂) :
    lrdHm1 v₁ v₂ < 1 := by
  rw [lrdHm1_eq_lrdHp2]
  exact lrdHp2_lt_one hv₂ hv₁ (by simpa [anisoOrder_def, add_comm] using hup)

theorem lrdHm2_pos_half_lt {v₂ : ℝ} (hv₂ : 0 < v₂) : 1 / 2 < lrdHm2 v₂ := by
  rw [lrdHm2_eq_lrdHp1]
  exact lrdHp1_pos_half_lt hv₂

theorem lrdHm2_le_one (v₂ : ℝ) : lrdHm2 v₂ ≤ 1 := by
  rw [lrdHm2_eq_lrdHp1]
  exact lrdHp1_le_one v₂

/-- Strict lower bound $(1 + \gamma) / 2 < H(\gamma)$ for all $\gamma > 0$, ensuring the
$\ell^2$ Lindeberg criterion `\eqref{LindX}`. -/
theorem lrdH_gt_half_one_add {v₁ v₂ gamma : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hgamma : 0 < gamma) : (1 + gamma) / 2 < lrdH v₁ v₂ gamma := by
  rcases le_or_gt (v₁ / v₂) gamma with h | h
  · rw [lrdH_of_le h]
    have h1 := lrdHp1_pos_half_lt hv₁
    have h2 := mul_le_mul_of_nonneg_left (lrdHp2_ge_half (v₁ := v₁) hv₂) hgamma.le
    linarith
  · rw [lrdH_of_gt h]
    have h1 := lrdHm1_ge_half (v₂ := v₂) hv₁
    have h2 := mul_lt_mul_of_pos_left (lrdHm2_pos_half_lt hv₂) hgamma
    linarith

/-- The upper and lower FBS Hurst pairs $(H^+_1, H^+_2)$ and $(H^-_1, H^-_2)$ are always
distinct under $\upsilon_1, \upsilon_2 > 0$ and $\Upsilon > 1$. -/
theorem lrdHp_ne_lrdHm {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hup : 1 < anisoOrder v₁ v₂) :
    (lrdHp1 v₁, lrdHp2 v₁ v₂) ≠ (lrdHm1 v₁ v₂, lrdHm2 v₂) := by
  intro heq
  have h1 : lrdHp1 v₁ = lrdHm1 v₁ v₂ := congrArg Prod.fst heq
  have h2 : lrdHp2 v₁ v₂ = lrdHm2 v₂ := congrArg Prod.snd heq
  rcases le_or_gt v₁ 1 with hv₁1 | hv₁1
  · rcases le_or_gt v₂ 1 with hv₂1 | hv₂1
    · rw [lrdHp1_of_le_one hv₁1, lrdHm1_of_le_one v₁ hv₂1] at h1
      linarith
    · rw [lrdHp2_of_le_one hv₁1, lrdHm2_of_one_le hv₂1.le] at h2
      norm_num at h2
  · rw [lrdHp1_of_one_le hv₁1.le] at h1
    linarith [lrdHm1_lt_one hv₁ hv₂ hup]

/-- Exact LRD normalization $d_{\lambda,\gamma}$ in Theorem 1 (matching
$\lambda^{H(\gamma)} (\log_+ \lambda)^{1/2}$ in the logarithmic boundary regimes and
$\lambda^{H(\gamma)}$ otherwise, with $\log_+ \lambda := \max(\log \lambda, 1)$). -/
noncomputable def lrdNorm (v₁ v₂ gamma lam : ℝ) : ℝ :=
  lam ^ lrdH v₁ v₂ gamma *
    if (v₁ / v₂ < gamma ∧ v₁ = 1) ∨ (gamma < v₁ / v₂ ∧ v₂ = 1) then
      Real.sqrt (max (Real.log lam) 1)
    else 1

/-- Definitional unfolding of `lrdNorm`. -/
theorem lrdNorm_def (v₁ v₂ gamma lam : ℝ) :
    lrdNorm v₁ v₂ gamma lam =
      lam ^ lrdH v₁ v₂ gamma *
        if (v₁ / v₂ < gamma ∧ v₁ = 1) ∨ (gamma < v₁ / v₂ ∧ v₂ = 1) then
          Real.sqrt (max (Real.log lam) 1)
        else 1 := by
  unfold lrdNorm; rfl

theorem lrdNorm_pos {v₁ v₂ gamma lam : ℝ} (hlam : 0 < lam) : 0 < lrdNorm v₁ v₂ gamma lam := by
  rw [lrdNorm_def]
  have h1 : 0 < lam ^ lrdH v₁ v₂ gamma := Real.rpow_pos_of_pos hlam _
  split_ifs
  · exact mul_pos h1 (Real.sqrt_pos.mpr (by positivity))
  · exact mul_pos h1 zero_lt_one

theorem lrdNorm_ne_zero {v₁ v₂ gamma lam : ℝ} (hlam : 0 < lam) :
    lrdNorm v₁ v₂ gamma lam ≠ 0 :=
  (lrdNorm_pos hlam).ne'

theorem rpow_lrdH_le_lrdNorm {v₁ v₂ gamma lam : ℝ} (hlam : 0 < lam) :
    lam ^ lrdH v₁ v₂ gamma ≤ lrdNorm v₁ v₂ gamma lam := by
  rw [lrdNorm_def]
  have h1 : 0 ≤ lam ^ lrdH v₁ v₂ gamma := (Real.rpow_pos_of_pos hlam _).le
  split_ifs
  · exact le_mul_of_one_le_right h1 ((Real.le_sqrt zero_le_one (by positivity)).mpr (by simp))
  · simp

/-- Squared asymptotic variance constant $\kappa_+^2$ in Theorem 1 (`\eqref{kappa1}` repaired
for $\upsilon_1 = 1$, `\eqref{kappa2}` for $\upsilon_1 \ne 1$). -/
noncomputable def lrdKappaPlusSq (v₁ v₂ gamma : ℝ) (L : ℝ × ℝ → ℝ) : ℝ :=
  if v₁ < 1 then
    L (1, 0) * (2 * Real.pi) * fbmSpectralConst (lrdHp1 v₁)
  else if v₁ = 1 then
    4 * Real.pi * L (1, 0) * (gamma * v₂ - 1)
  else
    fbmSpectralConst (lrdHp2 v₁ v₂) * ∫ w : ℝ, L (w, 1) / (|w| ^ v₁ + 1)

/-- Definitional unfolding of `lrdKappaPlusSq`. -/
theorem lrdKappaPlusSq_def (v₁ v₂ gamma : ℝ) (L : ℝ × ℝ → ℝ) :
    lrdKappaPlusSq v₁ v₂ gamma L =
      if v₁ < 1 then
        L (1, 0) * (2 * Real.pi) * fbmSpectralConst (lrdHp1 v₁)
      else if v₁ = 1 then
        4 * Real.pi * L (1, 0) * (gamma * v₂ - 1)
      else
        fbmSpectralConst (lrdHp2 v₁ v₂) * ∫ w : ℝ, L (w, 1) / (|w| ^ v₁ + 1) := by
  unfold lrdKappaPlusSq; rfl

theorem lrdKappaPlusSq_indep_of_ne_one {v₁ v₂ gamma gamma' : ℝ} (hv₁ : v₁ ≠ 1)
    (L : ℝ × ℝ → ℝ) :
    lrdKappaPlusSq v₁ v₂ gamma L = lrdKappaPlusSq v₁ v₂ gamma' L := by
  simp [lrdKappaPlusSq_def, hv₁]

end Exponents

section ConstantEval

private lemma integrable_inv_rpow_add_one {v₁ : ℝ} (hv₁ : 1 < v₁) :
    Integrable (fun w : ℝ ↦ (|w| ^ v₁ + 1)⁻¹) volume := by
  have hv₁0 : 0 < v₁ := zero_lt_one.trans hv₁
  have hden_ne : ∀ w : ℝ, |w| ^ v₁ + 1 ≠ 0 := fun w ↦
    (add_pos_of_nonneg_of_pos (Real.rpow_nonneg (abs_nonneg w) _) zero_lt_one).ne'
  have hcont : Continuous fun w : ℝ ↦ (|w| ^ v₁ + 1)⁻¹ :=
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hv₁0.le).add continuous_const).inv₀ hden_ne
  have hIcc : IntegrableOn (fun w : ℝ ↦ (|w| ^ v₁ + 1)⁻¹) (Set.Icc (-1) 1) volume :=
    hcont.continuousOn.integrableOn_Icc
  have hIoi : IntegrableOn (fun w : ℝ ↦ (|w| ^ v₁ + 1)⁻¹) (Set.Ioi 1) volume := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -v₁) (by linarith) zero_lt_one).mono'
      hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 1 < w)
    have hw_pos : 0 < w := zero_lt_one.trans hw
    have hden_pos : 0 < |w| ^ v₁ + 1 :=
      add_pos_of_nonneg_of_pos (Real.rpow_nonneg (abs_nonneg _) _) zero_lt_one
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hden_pos.le), Real.rpow_neg hw_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hw_pos v₁)
      (by rw [abs_of_pos hw_pos]; linarith)
  have hIio : IntegrableOn (fun w : ℝ ↦ (|w| ^ v₁ + 1)⁻¹) (Set.Iio (-1)) volume := by
    have hev : ∀ w : ℝ, (|-w| ^ v₁ + 1)⁻¹ = (|w| ^ v₁ + 1)⁻¹ := fun w ↦ by simp
    have hpre := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding
      (f := fun w : ℝ ↦ (|w| ^ v₁ + 1)⁻¹) (s := Set.Ioi 1)).mpr hIoi
    rw [show (Neg.neg ⁻¹' Set.Ioi (1 : ℝ)) = Set.Iio (-1) from by ext w; simp] at hpre
    exact hpre.congr_fun (fun w _ ↦ hev w) measurableSet_Iio
  have huniv : Set.Iio (-1 : ℝ) ∪ Set.Icc (-1) 1 ∪ Set.Ioi 1 = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases h1 : x < -1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : x ≤ 1
      · exact Or.inl (Or.inr ⟨not_lt.mp h1, h2⟩)
      · exact Or.inr (not_le.mp h2)
  rw [← integrableOn_univ, ← huniv]
  exact (hIio.union hIcc).union hIoi

private lemma integrable_L_slice_gt_one {v₁ v₂ : ℝ} (hv₁ : 1 < v₁) (hv₂ : 0 < v₂)
    {L : ℝ × ℝ → ℝ} (hcont : ContinuousOn L {x : ℝ × ℝ | x ≠ (0, 0)})
    (hinv : IsGeneralizedInvariant v₁ v₂ L) :
    Integrable (fun w : ℝ ↦ L (w, 1) / (|w| ^ v₁ + 1)) volume := by
  have hv₁0 : 0 < v₁ := zero_lt_one.trans hv₁
  obtain ⟨M, _, hM⟩ := IsGeneralizedInvariant.bdd_of_continuousOn hinv hcont hv₁0 hv₂
  have hden_pos : ∀ w : ℝ, 0 < |w| ^ v₁ + 1 := fun w ↦
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg (abs_nonneg w) _) zero_lt_one
  have hmeas : AEStronglyMeasurable (fun w : ℝ ↦ L (w, 1) / (|w| ^ v₁ + 1)) volume := by
    have hc : Continuous fun w : ℝ ↦ L (w, 1) / (|w| ^ v₁ + 1) :=
      (continuous_iff_continuousAt.mpr fun w ↦
        (hcont.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds (by simp))).comp
          (continuous_id.prodMk continuous_const).continuousAt).div
        ((continuous_abs.rpow_const fun _ ↦ Or.inr hv₁0.le).add continuous_const)
        fun w ↦ (hden_pos w).ne'
    exact hc.aestronglyMeasurable
  refine ((integrable_inv_rpow_add_one hv₁).const_mul M).mono' hmeas (.of_forall fun w ↦ ?_)
  have hden := hden_pos w
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hden, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hM (w, 1) (by simp)) (inv_nonneg.mpr hden.le)

private lemma integral_L_slice_gt_one_pos {v₁ v₂ : ℝ} (hv₁ : 1 < v₁) (hv₂ : 0 < v₂)
    {L : ℝ × ℝ → ℝ} (hcont : ContinuousOn L {x : ℝ × ℝ | x ≠ (0, 0)})
    (hpos : ∀ x : ℝ × ℝ, x ≠ (0, 0) → 0 < L x)
    (hinv : IsGeneralizedInvariant v₁ v₂ L) :
    0 < ∫ w : ℝ, L (w, 1) / (|w| ^ v₁ + 1) := by
  have hv₁0 : 0 < v₁ := zero_lt_one.trans hv₁
  have hint := integrable_L_slice_gt_one hv₁ hv₂ hcont hinv
  have hden_pos : ∀ w : ℝ, 0 < |w| ^ v₁ + 1 := fun w ↦
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg (abs_nonneg w) _) zero_lt_one
  have hcont_f : Continuous fun w : ℝ ↦ L (w, 1) / (|w| ^ v₁ + 1) :=
    (continuous_iff_continuousAt.mpr fun w ↦
      (hcont.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds (by simp))).comp
        (continuous_id.prodMk continuous_const).continuousAt).div
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hv₁0.le).add continuous_const)
      fun w ↦ (hden_pos w).ne'
  have h0_pos : 0 < L (0, 1) / (|(0 : ℝ)| ^ v₁ + 1) :=
    div_pos (hpos (0, 1) (by simp)) (hden_pos 0)
  obtain ⟨δ, hδ, hδ_pos⟩ := Metric.continuousAt_iff.mp (hcont_f.continuousAt (x := 0))
    (L (0, 1) / (|(0 : ℝ)| ^ v₁ + 1) / 2) (by positivity)
  have hsub : Set.Ioo (-δ) δ ⊆ Function.support fun w : ℝ ↦ L (w, 1) / (|w| ^ v₁ + 1) :=
    fun w hw ↦ by
      have hdist := hδ_pos (by simpa [Real.dist_eq, abs_lt] using hw)
      rw [Real.dist_eq, abs_lt] at hdist
      rw [Function.mem_support]
      linarith
  have hvol : 0 < volume (Function.support fun w : ℝ ↦ L (w, 1) / (|w| ^ v₁ + 1)) := by
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  refine (integral_pos_iff_support_of_nonneg_ae (.of_forall fun w ↦ ?_) hint).mpr hvol
  exact div_nonneg (hpos (w, 1) (by simp)).le (hden_pos w).le

/-- Positivity of $\kappa_+^2$ (`lrdKappaPlusSq`) under `AssumptionFLRD` and $\gamma > \gamma_0$. -/
theorem lrdKappaPlusSq_pos {v₁ v₂ gamma : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFLRD v₁ v₂ L f) (hgamma : v₁ / v₂ < gamma) :
    0 < lrdKappaPlusSq v₁ v₂ gamma L := by
  rw [lrdKappaPlusSq_def]
  split_ifs with h1 h2
  · have hL := hF.pos_L (1, 0) (by simp)
    have hH0 : 0 < lrdHp1 v₁ := by linarith [lrdHp1_pos_half_lt hF.v₁_pos]
    have hH1 : lrdHp1 v₁ < 1 := by
      rw [lrdHp1_of_le_one h1.le]; linarith
    exact mul_pos (mul_pos hL (by positivity)) (fbmSpectralConst_pos hH0 hH1)
  · subst h2
    have hL := hF.pos_L (1, 0) (by simp)
    have hgv : 0 < gamma * v₂ - 1 := sub_pos.mpr ((div_lt_iff₀ hF.v₂_pos).mp hgamma)
    exact mul_pos (mul_pos (by positivity) hL) hgv
  · have hv₁_gt : 1 < v₁ := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    have hH0 : 0 < lrdHp2 v₁ v₂ := by linarith [lrdHp2_ge_half (v₁ := v₁) hF.v₂_pos]
    have hH1 : lrdHp2 v₁ v₂ < 1 := lrdHp2_lt_one hF.v₁_pos hF.v₂_pos hF.upsilon_gt_one
    exact mul_pos (fbmSpectralConst_pos hH0 hH1)
      (integral_L_slice_gt_one_pos hv₁_gt hF.v₂_pos hF.cont_L hF.pos_L hF.inv_L)

theorem integral_slice_anisoRadial_gt_one {v₁ v₂ : ℝ} (hv₁ : 1 < v₁) (hv₂ : 0 < v₂)
    {L : ℝ × ℝ → ℝ} (heven : IsEven2D L) (hinv : IsGeneralizedInvariant v₁ v₂ L)
    {u₂ : ℝ} (hu₂ : u₂ ≠ 0) :
    ∫ u₁ : ℝ, L (u₁, u₂) / anisoRadial v₁ v₂ (u₁, u₂) =
      |u₂| ^ (1 - 2 * lrdHp2 v₁ v₂) * ∫ w : ℝ, L (w, 1) / (|w| ^ v₁ + 1) := by
  have hv₁0 : 0 < v₁ := zero_lt_one.trans hv₁
  set s : ℝ := |u₂| ^ (v₂ / v₁)
  have hs : 0 < s := Real.rpow_pos_of_pos (abs_pos.mpr hu₂) _
  have hsv : s ^ v₁ = |u₂| ^ v₂ := by
    dsimp only [s]
    rw [← Real.rpow_mul (abs_nonneg u₂), div_mul_cancel₀ _ hv₁0.ne']
  have hcomp := Measure.integral_comp_mul_left
    (fun u₁ : ℝ ↦ L (u₁, u₂) / anisoRadial v₁ v₂ (u₁, u₂)) s
  have h_eq : ∫ u₁ : ℝ, L (u₁, u₂) / anisoRadial v₁ v₂ (u₁, u₂) =
      s * ∫ w : ℝ, L (s * w, u₂) / anisoRadial v₁ v₂ (s * w, u₂) := by
    rw [hcomp, smul_eq_mul, abs_of_pos (inv_pos.mpr hs), ← mul_assoc,
      mul_inv_cancel₀ hs.ne', one_mul]
  have hden : ∀ w : ℝ, anisoRadial v₁ v₂ (s * w, u₂) = |u₂| ^ v₂ * (|w| ^ v₁ + 1) := fun w ↦ by
    rw [anisoRadial_apply, abs_mul, abs_of_pos hs, Real.mul_rpow hs.le (abs_nonneg w), hsv]; ring
  have hL_pos_case : 0 < u₂ →
      ∀ w : ℝ, L (s * w, u₂) = L (w, 1) := fun hu₂_pos w ↦ by
    have hlam : 0 < |u₂| ^ (-v₂) := Real.rpow_pos_of_pos (abs_pos.mpr hu₂) _
    have heq := hinv (|u₂| ^ (-v₂)) hlam (s * w, u₂) (fun h0 ↦ hu₂ (congrArg Prod.snd h0))
    have h1 : (|u₂| ^ (-v₂)) ^ (1 / v₁) * (s * w) = w := by
      dsimp only [s]
      rw [← Real.rpow_mul (abs_nonneg u₂), ← mul_assoc, ← Real.rpow_add (abs_pos.mpr hu₂)]
      have hexp : -v₂ * (1 / v₁) + v₂ / v₁ = 0 := by ring
      rw [hexp, Real.rpow_zero, one_mul]
    have h2 : (|u₂| ^ (-v₂)) ^ (1 / v₂) * u₂ = 1 := by
      rw [← Real.rpow_mul (abs_nonneg u₂), neg_mul, mul_one_div_cancel hv₂.ne',
        Real.rpow_neg_one, abs_of_pos hu₂_pos, inv_mul_cancel₀ hu₂]
    rw [h1, h2] at heq
    exact heq.symm
  have hL_neg_case : u₂ < 0 →
      ∀ w : ℝ, L (s * w, u₂) = L (-w, 1) := fun hu₂_neg w ↦ by
    have hlam : 0 < |u₂| ^ (-v₂) := Real.rpow_pos_of_pos (abs_pos.mpr hu₂) _
    have heq := hinv (|u₂| ^ (-v₂)) hlam (s * w, u₂) (fun h0 ↦ hu₂ (congrArg Prod.snd h0))
    have h1 : (|u₂| ^ (-v₂)) ^ (1 / v₁) * (s * w) = w := by
      dsimp only [s]
      rw [← Real.rpow_mul (abs_nonneg u₂), ← mul_assoc, ← Real.rpow_add (abs_pos.mpr hu₂)]
      have hexp : -v₂ * (1 / v₁) + v₂ / v₁ = 0 := by ring
      rw [hexp, Real.rpow_zero, one_mul]
    have h2 : (|u₂| ^ (-v₂)) ^ (1 / v₂) * u₂ = -1 := by
      rw [← Real.rpow_mul (abs_nonneg u₂), neg_mul, mul_one_div_cancel hv₂.ne',
        Real.rpow_neg_one, abs_of_neg hu₂_neg, inv_neg, neg_mul, inv_mul_cancel₀ hu₂]
    rw [h1, h2] at heq
    rw [← heq]
    simpa using (heven (-w, 1))
  have hpow : s / |u₂| ^ v₂ = |u₂| ^ (1 - 2 * lrdHp2 v₁ v₂) := by
    dsimp only [s]
    rw [← Real.rpow_sub (abs_pos.mpr hu₂), lrdHp2_of_one_le hv₁.le]
    congr 1; ring
  rw [h_eq]
  rcases lt_or_gt_of_ne hu₂ with hu₂_neg | hu₂_pos
  · have hneg_int : ∫ w : ℝ, L (s * w, u₂) / anisoRadial v₁ v₂ (s * w, u₂) =
        (|u₂| ^ v₂)⁻¹ * ∫ w : ℝ, L (-w, 1) / (|-w| ^ v₁ + 1) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      dsimp only
      rw [hden w, hL_neg_case hu₂_neg w, abs_neg, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    have hcomp_neg : ∫ w : ℝ, L (-w, 1) / (|-w| ^ v₁ + 1) =
        ∫ w : ℝ, L (w, 1) / (|w| ^ v₁ + 1) := by
      have hm := Measure.integral_comp_mul_left (fun w : ℝ ↦ L (w, 1) / (|w| ^ v₁ + 1)) (-1 : ℝ)
      simpa using hm
    rw [hneg_int, hcomp_neg, ← mul_assoc, ← div_eq_mul_inv, hpow]
  · have hpos_int : ∫ w : ℝ, L (s * w, u₂) / anisoRadial v₁ v₂ (s * w, u₂) =
        (|u₂| ^ v₂)⁻¹ * ∫ w : ℝ, L (w, 1) / (|w| ^ v₁ + 1) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      dsimp only
      rw [hden w, hL_pos_case hu₂_pos w, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [hpos_int, ← mul_assoc, ← div_eq_mul_inv, hpow]

theorem integrable_one_add_sq_inv_div_anisoRadial {v₁ v₂ : ℝ} (hv₁ : 1 < v₁)
    (hv₂ : 0 < v₂) (hup : 1 < anisoOrder v₁ v₂) :
    Integrable (fun u : ℝ × ℝ ↦ (1 + u.2 ^ 2)⁻¹ * (anisoRadial v₁ v₂ u)⁻¹) volume := by
  have hv₁0 : 0 < v₁ := zero_lt_one.trans hv₁
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ × ℝ ↦ (1 + u.2 ^ 2)⁻¹ * (anisoRadial v₁ v₂ u)⁻¹) volume := by
    have hm1 : Measurable fun u : ℝ × ℝ ↦ (1 + u.2 ^ 2)⁻¹ :=
      (measurable_const.add (measurable_snd.pow_const 2)).inv
    have hm2 : Measurable fun u : ℝ × ℝ ↦ (anisoRadial v₁ v₂ u)⁻¹ := by
      have ha : Measurable (anisoRadial v₁ v₂) :=
        (((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hv₁0.le).add
          ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hv₂.le)).measurable
      exact ha.inv
    exact (hm1.mul hm2).aestronglyMeasurable
  rw [Measure.volume_eq_prod] at hmeas ⊢
  rw [integrable_prod_iff' hmeas]
  have h1 : IsEven2D (fun _ : ℝ × ℝ ↦ (1 : ℝ)) := fun _ ↦ rfl
  have h2 : IsGeneralizedInvariant v₁ v₂ (fun _ : ℝ × ℝ ↦ (1 : ℝ)) := fun _ _ _ _ ↦ rfl
  have h_ae : ∀ᵐ u₂ : ℝ ∂volume,
      Integrable (fun u₁ : ℝ ↦ (1 + u₂ ^ 2)⁻¹ * (anisoRadial v₁ v₂ (u₁, u₂))⁻¹) volume := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u₂ hu₂
    have hs := (integrable_inv_rpow_add_one hv₁).comp_mul_left'
      ((Real.rpow_pos_of_pos (abs_pos.mpr hu₂) (-(v₂ / v₁))).ne')
    have hsc : Integrable (fun u₁ : ℝ ↦
        (|u₂| ^ v₂)⁻¹ * (|(|u₂| ^ (-(v₂ / v₁))) * u₁| ^ v₁ + 1)⁻¹) volume := hs.const_mul _
    refine (hsc.const_mul (1 + u₂ ^ 2)⁻¹).congr (.of_forall fun u₁ ↦ ?_)
    dsimp only
    have hpow : |(|u₂| ^ (-(v₂ / v₁))) * u₁| ^ v₁ = (|u₂| ^ v₂)⁻¹ * |u₁| ^ v₁ := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hu₂) _),
        Real.mul_rpow (by positivity) (abs_nonneg _), ← Real.rpow_mul (abs_nonneg u₂),
        neg_mul, div_mul_cancel₀ _ hv₁0.ne', Real.rpow_neg (abs_nonneg u₂)]
    rw [anisoRadial_apply, hpow]
    have hden : 0 < |u₂| ^ v₂ := Real.rpow_pos_of_pos (abs_pos.mpr hu₂) v₂
    have hden1 : 0 < |u₁| ^ v₁ + |u₂| ^ v₂ :=
      add_pos_of_nonneg_of_pos (Real.rpow_nonneg (abs_nonneg _) _) hden
    field_simp [hden.ne', hden1.ne']
  refine ⟨h_ae, ?_⟩
  have hH0 : 0 < lrdHp2 v₁ v₂ := by linarith [lrdHp2_ge_half (v₁ := v₁) hv₂]
  have hH1 : lrdHp2 v₁ v₂ < 1 := lrdHp2_lt_one hv₁0 hv₂ hup
  have hint_out := (integrable_rpow_mul_one_add_sq_inv
    (p := 1 - 2 * lrdHp2 v₁ v₂) (by linarith) (by linarith)).const_mul
    (∫ w : ℝ, (|w| ^ v₁ + 1)⁻¹)
  refine hint_out.congr ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u₂ hu₂
  have hnorm_eq : (∫ u₁ : ℝ, ‖(1 + u₂ ^ 2)⁻¹ * (anisoRadial v₁ v₂ (u₁, u₂))⁻¹‖) =
      (1 + u₂ ^ 2)⁻¹ * ∫ u₁ : ℝ, (1 : ℝ) / anisoRadial v₁ v₂ (u₁, u₂) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u₁ ↦ ?_)
    dsimp only
    have hnn : 0 ≤ (1 + u₂ ^ 2)⁻¹ * (anisoRadial v₁ v₂ (u₁, u₂))⁻¹ := by
      have : 0 ≤ anisoRadial v₁ v₂ (u₁, u₂) := anisoRadial_nonneg v₁ v₂ _
      positivity
    rw [Real.norm_of_nonneg hnn, one_div]
  rw [hnorm_eq, integral_slice_anisoRadial_gt_one hv₁ hv₂ h1 h2 hu₂]
  simp only [one_div]
  ring

theorem aesm_of_continuousOn_compl_zero {g : ℝ × ℝ → ℝ}
    (hcont : ContinuousOn g {x : ℝ × ℝ | x ≠ (0, 0)}) :
    AEStronglyMeasurable g volume := by
  let s : Set (ℝ × ℝ) := {x : ℝ × ℝ | x ≠ (0, 0)}
  have hs : MeasurableSet s := isClosed_singleton.isOpen_compl.measurableSet
  have h1 : AEStronglyMeasurable (s.indicator g) volume :=
    (aestronglyMeasurable_indicator_iff hs).mpr (hcont.aestronglyMeasurable hs)
  refine h1.congr ?_
  have h0 : volume ({(0, 0)} : Set (ℝ × ℝ)) = 0 := by
    rw [show ({(0, 0)} : Set (ℝ × ℝ)) = ({0} : Set ℝ) ×ˢ ({0} : Set ℝ) by
      ext; simp [Prod.ext_iff]]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  filter_upwards [compl_mem_ae_iff.mpr h0] with u hu
  exact Set.indicator_of_mem hu g

/-- Remark 1 explicit evaluation (`\eqref{kappa2}`) for $\upsilon_1 < 1$. -/
theorem lrdKappaPlusSq_lt_one_eval {v₁ v₂ gamma : ℝ} (hv₁0 : 0 < v₁) (hv₁1 : v₁ < 1)
    (L : ℝ × ℝ → ℝ) :
    lrdKappaPlusSq v₁ v₂ gamma L =
      L (1, 0) * ((2 * Real.pi) ^ 2 /
        (Real.Gamma (2 + v₁) * Real.sin ((1 + v₁) * Real.pi / 2))) ∧
    lrdKappaPlusSq v₁ v₂ gamma L =
      L (1, 0) * ∫ u : ℝ × ℝ,
        ‖(1 - Complex.exp (Complex.I * (u.1 : ℂ))) / (u.1 : ℂ)‖ ^ 2 *
          ‖(1 - Complex.exp (Complex.I * (u.2 : ℂ))) / (u.2 : ℂ)‖ ^ 2 * |u.1| ^ (-v₁) := by
  have hk : lrdKappaPlusSq v₁ v₂ gamma L =
      L (1, 0) * (2 * Real.pi * fbmSpectralConst ((1 + v₁) / 2)) := by
    simp [lrdKappaPlusSq_def, hv₁1, lrdHp1_of_le_one hv₁1.le, mul_assoc]
  have h1 : lrdKappaPlusSq v₁ v₂ gamma L =
      L (1, 0) * ((2 * Real.pi) ^ 2 /
        (Real.Gamma (2 + v₁) * Real.sin ((1 + v₁) * Real.pi / 2))) := by
    rw [hk, two_pi_mul_fbmSpectralConst_half_one_add hv₁0 hv₁1]
  have hH0 : 0 < (1 + v₁) / 2 := by linarith
  have hH1 : (1 + v₁) / 2 < 1 := by linarith
  have h_prod : ∫ u : ℝ × ℝ,
      ‖(1 - Complex.exp (Complex.I * (u.1 : ℂ))) / (u.1 : ℂ)‖ ^ 2 *
        ‖(1 - Complex.exp (Complex.I * (u.2 : ℂ))) / (u.2 : ℂ)‖ ^ 2 * |u.1| ^ (-v₁) =
      (∫ u₁ : ℝ, Complex.normSq
        ((1 - Complex.exp (Complex.I * (u₁ : ℂ))) / (u₁ : ℂ)) *
          |u₁| ^ (1 - 2 * ((1 + v₁) / 2))) *
      (∫ u₂ : ℝ, Complex.normSq ((1 - Complex.exp (Complex.I * (u₂ : ℂ))) / (u₂ : ℂ))) := by
    rw [Measure.volume_eq_prod]
    have hrew : (fun u : ℝ × ℝ ↦
        ‖(1 - Complex.exp (Complex.I * (u.1 : ℂ))) / (u.1 : ℂ)‖ ^ 2 *
          ‖(1 - Complex.exp (Complex.I * (u.2 : ℂ))) / (u.2 : ℂ)‖ ^ 2 * |u.1| ^ (-v₁)) =
        fun u : ℝ × ℝ ↦
          (Complex.normSq ((1 - Complex.exp (Complex.I * (u.1 : ℂ))) / (u.1 : ℂ)) *
            |u.1| ^ (1 - 2 * ((1 + v₁) / 2))) *
          Complex.normSq ((1 - Complex.exp (Complex.I * (u.2 : ℂ))) / (u.2 : ℂ)) := by
      ext u
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        show 1 - 2 * ((1 + v₁) / 2) = -v₁ by ring]
      ring
    rw [hrew]
    exact integral_prod_mul (fun u₁ : ℝ ↦
        Complex.normSq ((1 - Complex.exp (Complex.I * (u₁ : ℂ))) / (u₁ : ℂ)) *
          |u₁| ^ (1 - 2 * ((1 + v₁) / 2)))
      (fun u₂ : ℝ ↦ Complex.normSq ((1 - Complex.exp (Complex.I * (u₂ : ℂ))) / (u₂ : ℂ)))
  rw [h_prod, integral_normSq_one_sub_exp_div_mul_rpow hH0 hH1,
    integral_normSq_one_sub_exp_div] at *
  exact ⟨h1, by rw [hk, mul_comm (2 * Real.pi) (fbmSpectralConst _)]⟩

/-- Remark 1 explicit evaluation (`\eqref{kappa2}`) for $\upsilon_1 > 1$. -/
theorem lrdKappaPlusSq_gt_one_eval {v₁ v₂ gamma : ℝ} (hv₁ : 1 < v₁) (hv₂ : 0 < v₂)
    (hup : 1 < anisoOrder v₁ v₂) {L : ℝ × ℝ → ℝ}
    (hcont : ContinuousOn L {x : ℝ × ℝ | x ≠ (0, 0)}) (heven : IsEven2D L)
    (hinv : IsGeneralizedInvariant v₁ v₂ L) :
    lrdKappaPlusSq v₁ v₂ gamma L =
      ∫ u : ℝ × ℝ,
        ‖(1 - Complex.exp (Complex.I * (u.2 : ℂ))) / (u.2 : ℂ)‖ ^ 2 *
          (L u / anisoRadial v₁ v₂ u) := by
  have hv₁0 : 0 < v₁ := zero_lt_one.trans hv₁
  obtain ⟨M, _, hM⟩ := IsGeneralizedInvariant.bdd_of_continuousOn hinv hcont hv₁0 hv₂
  obtain ⟨C₂, _, hC₂⟩ := normSq_spectralFactor1D_le 1
  have hmeas : AEStronglyMeasurable (fun u : ℝ × ℝ ↦
      ‖(1 - Complex.exp (Complex.I * (u.2 : ℂ))) / (u.2 : ℂ)‖ ^ 2 *
        (L u / anisoRadial v₁ v₂ u)) volume := by
    have hm1 : Measurable fun u : ℝ × ℝ ↦
        ‖(1 - Complex.exp (Complex.I * (u.2 : ℂ))) / (u.2 : ℂ)‖ ^ 2 := by fun_prop
    have hm2 : Measurable fun u : ℝ × ℝ ↦ (anisoRadial v₁ v₂ u)⁻¹ :=
      ((((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hv₁0.le).add
        ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hv₂.le)).measurable).inv
    have hmL := aesm_of_continuousOn_compl_zero hcont
    exact (hm1.aestronglyMeasurable.mul (hmL.mul hm2.aestronglyMeasurable)).congr
      (.of_forall fun u ↦ by simp [div_eq_mul_inv])
  have hint_2d : Integrable (fun u : ℝ × ℝ ↦
      ‖(1 - Complex.exp (Complex.I * (u.2 : ℂ))) / (u.2 : ℂ)‖ ^ 2 *
        (L u / anisoRadial v₁ v₂ u)) volume := by
    refine ((integrable_one_add_sq_inv_div_anisoRadial hv₁ hv₂ hup).const_mul (C₂ * M)).mono'
      hmeas ?_
    have h0 : volume ({(0, 0)} : Set (ℝ × ℝ)) = 0 := by
      rw [show ({(0, 0)} : Set (ℝ × ℝ)) = ({0} : Set ℝ) ×ˢ ({0} : Set ℝ) by
        ext; simp [Prod.ext_iff]]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr h0] with u hu
    have hnorm : ‖(1 - Complex.exp (Complex.I * (u.2 : ℂ))) / (u.2 : ℂ)‖ ^ 2 ≤
        C₂ * (1 + u.2 ^ 2)⁻¹ := by
      simpa [normSq_spectralFactor1D, Complex.normSq_eq_norm_sq, div_pow, sq_abs] using hC₂ u.2
    have hden : 0 < anisoRadial v₁ v₂ u := anisoRadial_pos_of_ne_zero hv₁0 hv₂ hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_div, abs_of_pos hden]
    calc ‖(1 - Complex.exp (Complex.I * (u.2 : ℂ))) / (u.2 : ℂ)‖ ^ 2 * (|L u| / anisoRadial v₁ v₂ u)
        ≤ (C₂ * (1 + u.2 ^ 2)⁻¹) * (M / anisoRadial v₁ v₂ u) :=
          mul_le_mul hnorm (div_le_div_of_nonneg_right (hM u hu) hden.le)
            (by positivity) (by positivity)
      _ = C₂ * M * ((1 + u.2 ^ 2)⁻¹ * (anisoRadial v₁ v₂ u)⁻¹) := by ring
  rw [Measure.volume_eq_prod] at hint_2d ⊢
  rw [integral_prod_symm _ hint_2d]
  have hinner : ∀ u₂ : ℝ, u₂ ≠ 0 →
      (∫ u₁ : ℝ, ‖(1 - Complex.exp (Complex.I * (u₂ : ℂ))) / (u₂ : ℂ)‖ ^ 2 *
        (L (u₁, u₂) / anisoRadial v₁ v₂ (u₁, u₂))) =
      (Complex.normSq ((1 - Complex.exp (Complex.I * (u₂ : ℂ))) / (u₂ : ℂ)) *
        |u₂| ^ (1 - 2 * lrdHp2 v₁ v₂)) * ∫ w : ℝ, L (w, 1) / (|w| ^ v₁ + 1) := fun u₂ hu₂ ↦ by
    rw [integral_const_mul, integral_slice_anisoRadial_gt_one hv₁ hv₂ heven hinv hu₂,
      ← Complex.normSq_eq_norm_sq, mul_assoc]
  have hae : (fun u₂ : ℝ ↦ ∫ u₁ : ℝ,
      ‖(1 - Complex.exp (Complex.I * (u₂ : ℂ))) / (u₂ : ℂ)‖ ^ 2 *
        (L (u₁, u₂) / anisoRadial v₁ v₂ (u₁, u₂))) =ᵐ[volume]
      fun u₂ : ℝ ↦
        (Complex.normSq ((1 - Complex.exp (Complex.I * (u₂ : ℂ))) / (u₂ : ℂ)) *
          |u₂| ^ (1 - 2 * lrdHp2 v₁ v₂)) * ∫ w : ℝ, L (w, 1) / (|w| ^ v₁ + 1) := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u₂ hu₂
    exact hinner u₂ hu₂
  rw [integral_congr_ae hae, integral_mul_const]
  have hH0 : 0 < lrdHp2 v₁ v₂ := by linarith [lrdHp2_ge_half (v₁ := v₁) hv₂]
  have hH1 : lrdHp2 v₁ v₂ < 1 := lrdHp2_lt_one hv₁0 hv₂ hup
  rw [integral_normSq_one_sub_exp_div_mul_rpow hH0 hH1, lrdKappaPlusSq_def]
  simp only [not_lt.mpr hv₁.le, hv₁.ne', ↓reduceIte]

end ConstantEval

end Papers.arxiv_2301_02015
