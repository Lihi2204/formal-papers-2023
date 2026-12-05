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

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2301_02015.DirichletKernel
import Papers.arxiv_2301_02015.OscillatoryIntegrals
import Papers.arxiv_2301_02015.RadialIntegrability

/-!
# Negative Dependence Exponents, Constants, and Weight Decomposition

Formalizes the negative-dependence scaling exponents (`\eqref{H-}`, `\eqref{HgammaN}`), the
repaired logarithmic normalization `ndNorm` and symmetry-adjusted `ndEffNorm`, the asymptotic
variance constants `\eqref{kappa3}`, `\eqref{kappa4}`, `\eqref{kappa44}`, `\eqref{kappa5}`,
`\eqref{kappa6}` and their strict positivity, and structural bounds / weight decompositions under
`AssumptionFND` for Donatas Surgailis, *Scaling transition for singular linear random fields on
$\mathbb{Z}^2$: spectral approach* (`arXiv:2301.02015`).

## Main declarations
- `ndHp1`, `ndHm2`, `ndGamma0`, `ndH`, `ndHp1_pair_ne_ndHm2_pair`.
- `ndNorm`, `ndEffNorm`, `ndNorm_swap_ratio_tendsto`, `ndKappaPlusSq`, `ndKappaMinusSq`.
- `AssumptionFND.bdd_f`, `AssumptionFND.integrableOn_f`, `AssumptionFND.L_bounds`,
  `AssumptionFND.L_axis_fst`, `AssumptionFND.L_axis_snd`, `AssumptionFND.f_zero`.
- `ndQuot`, `continuousOn_ndQuot`, `ndWeight`, `ndWeight_bdd`, `f_eq_anisoRadial_mul_ndWeight`,
  `f_sub_fst_eq`, `f_sub_snd_eq`, `f_sub_axes_eq`, `integrableOn_f_fst_div_normSq`,
  `ndKappaPlusSq_pos`, `ndKappaMinusSq_pos`, `tendsto_ndWeight_sub_fst_axis`,
  `tendsto_ndWeight_snd_fixed`.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: Section 4 (`\eqref{H-}`,
  `\eqref{HgammaN}`, `\eqref{kappa3}`, `\eqref{kappa4}`, `\eqref{kappa44}`, `\eqref{kappa5}`,
  `\eqref{kappa6}`).

## Formalization notes
- In `\eqref{VgammaD}` of Theorem 2, the $(\log_+ \lambda)^{1/2}$ normalization factor occurs
  when $(\gamma \ge \gamma_0 \land \upsilon_1 = 1) \lor (\gamma \le \gamma_0 \land \upsilon_2 = 1)$,
  not whenever $H_1^+ = 0$ ($\upsilon_1 \ge 1$) or $H_2^- = 0$ ($\upsilon_2 \ge 1$).
- Symmetry for $\upsilon_2 = 1$ and $\gamma \le \gamma_0$ transforms $\log(\lambda)$ to
  $\log(\lambda^\gamma) = \gamma \log(\lambda)$, introducing a $\gamma$ factor under `ndNorm`
  (absorbed in `ndEffNorm`).
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate

/-! ### 1. Exponents, Normalization, and Asymptotic Constants -/

/-- Upper-regime horizontal Hurst exponent $H_1^+ = \frac{1}{2}(1 - (\upsilon_1 \wedge 1))$
(`\eqref{H-}`). -/
noncomputable def ndHp1 (v₁ : ℝ) : ℝ := (1 - min v₁ 1) / 2

theorem ndHp1_def (v₁ : ℝ) : ndHp1 v₁ = (1 - min v₁ 1) / 2 := by
  unfold ndHp1; rfl

theorem ndHp1_nonneg (v₁ : ℝ) : 0 ≤ ndHp1 v₁ := by
  rw [ndHp1_def]; linarith [min_le_right v₁ 1]

theorem ndHp1_lt_half {v₁ : ℝ} (hv₁ : 0 < v₁) : ndHp1 v₁ < 1 / 2 := by
  rw [ndHp1_def]; linarith [lt_min hv₁ zero_lt_one]

theorem ndHp1_le_half {v₁ : ℝ} (hv₁ : 0 ≤ v₁) : ndHp1 v₁ ≤ 1 / 2 := by
  rw [ndHp1_def]; linarith [le_min hv₁ zero_le_one]

theorem ndHp1_pos_of_lt_one {v₁ : ℝ} (hv₁ : v₁ < 1) : 0 < ndHp1 v₁ := by
  rw [ndHp1_def, min_eq_left hv₁.le]; linarith

theorem ndHp1_eq_zero_of_one_le {v₁ : ℝ} (hv₁ : 1 ≤ v₁) : ndHp1 v₁ = 0 := by
  rw [ndHp1_def, min_eq_right hv₁]; norm_num

/-- Lower-regime vertical Hurst exponent $H_2^- = \frac{1}{2}(1 - (\upsilon_2 \wedge 1))$
(`\eqref{H-}`). -/
noncomputable def ndHm2 (v₂ : ℝ) : ℝ := (1 - min v₂ 1) / 2

theorem ndHm2_def (v₂ : ℝ) : ndHm2 v₂ = (1 - min v₂ 1) / 2 := by
  unfold ndHm2; rfl

theorem ndHm2_nonneg (v₂ : ℝ) : 0 ≤ ndHm2 v₂ := ndHp1_nonneg v₂

theorem ndHm2_lt_half {v₂ : ℝ} (hv₂ : 0 < v₂) : ndHm2 v₂ < 1 / 2 := ndHp1_lt_half hv₂

theorem ndHm2_le_half {v₂ : ℝ} (hv₂ : 0 ≤ v₂) : ndHm2 v₂ ≤ 1 / 2 := ndHp1_le_half hv₂

theorem ndHm2_pos_of_lt_one {v₂ : ℝ} (hv₂ : v₂ < 1) : 0 < ndHm2 v₂ :=
  ndHp1_pos_of_lt_one hv₂

theorem ndHm2_eq_zero_of_one_le {v₂ : ℝ} (hv₂ : 1 ≤ v₂) : ndHm2 v₂ = 0 :=
  ndHp1_eq_zero_of_one_le hv₂

/-- Critical anisotropy exponent $\gamma_0 = (\upsilon_1 \wedge 1) / (\upsilon_2 \wedge 1)$
(`\eqref{H-}`). -/
noncomputable def ndGamma0 (v₁ v₂ : ℝ) : ℝ := min v₁ 1 / min v₂ 1

theorem ndGamma0_def (v₁ v₂ : ℝ) : ndGamma0 v₁ v₂ = min v₁ 1 / min v₂ 1 := by
  unfold ndGamma0; rfl

theorem ndGamma0_pos {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) : 0 < ndGamma0 v₁ v₂ := by
  rw [ndGamma0_def]; exact div_pos (lt_min hv₁ zero_lt_one) (lt_min hv₂ zero_lt_one)

theorem ndGamma0_swap (v₁ v₂ : ℝ) : ndGamma0 v₂ v₁ = (ndGamma0 v₁ v₂)⁻¹ := by
  rw [ndGamma0_def, ndGamma0_def, inv_div]

/-- Self-similarity scaling exponent $H(\gamma)$ under negative dependence (`\eqref{HgammaN}`). -/
noncomputable def ndH (v₁ v₂ gamma : ℝ) : ℝ :=
  if ndGamma0 v₁ v₂ ≤ gamma then ndHp1 v₁ + gamma / 2 else 1 / 2 + gamma * ndHm2 v₂

theorem ndH_def (v₁ v₂ gamma : ℝ) :
    ndH v₁ v₂ gamma =
      if ndGamma0 v₁ v₂ ≤ gamma then ndHp1 v₁ + gamma / 2 else 1 / 2 + gamma * ndHm2 v₂ := by
  unfold ndH; rfl

theorem ndH_of_ge {v₁ v₂ gamma : ℝ} (h : ndGamma0 v₁ v₂ ≤ gamma) :
    ndH v₁ v₂ gamma = ndHp1 v₁ + gamma / 2 := by
  simp only [ndH_def, h, ↓reduceIte]

theorem ndH_at_gamma0 {v₁ v₂ : ℝ} (hv₂ : 0 < v₂) :
    ndHp1 v₁ + ndGamma0 v₁ v₂ / 2 = 1 / 2 + ndGamma0 v₁ v₂ * ndHm2 v₂ := by
  rw [ndHp1_def, ndHm2_def, ndGamma0_def]
  have hm₂ : min v₂ 1 ≠ 0 := (lt_min hv₂ zero_lt_one).ne'
  field_simp [hm₂]
  ring

theorem ndH_of_le {v₁ v₂ gamma : ℝ} (hv₂ : 0 < v₂) (h : gamma ≤ ndGamma0 v₁ v₂) :
    ndH v₁ v₂ gamma = 1 / 2 + gamma * ndHm2 v₂ := by
  rw [ndH_def]
  split_ifs with hge
  · have heq : gamma = ndGamma0 v₁ v₂ := le_antisymm h hge
    rw [heq, ndH_at_gamma0 hv₂]
  · rfl

theorem continuous_ndH {v₁ v₂ : ℝ} (hv₂ : 0 < v₂) : Continuous (ndH v₁ v₂) := by
  have heq : ndH v₁ v₂ = fun gamma ↦
      if gamma ≤ ndGamma0 v₁ v₂ then 1 / 2 + gamma * ndHm2 v₂ else ndHp1 v₁ + gamma / 2 := by
    ext gamma
    by_cases h : gamma ≤ ndGamma0 v₁ v₂
    · simp only [h, ↓reduceIte, ndH_of_le hv₂ h]
    · simp only [h, ↓reduceIte, ndH_of_ge (not_le.mp h).le]
  rw [heq]
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro gamma h
  rw [h, ndH_at_gamma0 hv₂]

theorem ndH_pos {v₁ v₂ gamma : ℝ} (hv₂ : 0 < v₂) (hgamma : 0 < gamma) :
    0 < ndH v₁ v₂ gamma := by
  by_cases h : ndGamma0 v₁ v₂ ≤ gamma
  · rw [ndH_of_ge h]; linarith [ndHp1_nonneg v₁]
  · rw [ndH_of_le hv₂ (not_le.mp h).le]
    linarith [mul_nonneg hgamma.le (ndHm2_nonneg v₂)]

theorem ndH_swap {v₁ v₂ gamma : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hgamma : 0 < gamma) :
    gamma * ndH v₂ v₁ gamma⁻¹ = ndH v₁ v₂ gamma := by
  have hm₁ : ndHp1 v₁ = ndHm2 v₁ := rfl
  have hm₂ : ndHp1 v₂ = ndHm2 v₂ := rfl
  by_cases h : ndGamma0 v₁ v₂ ≤ gamma
  · have h' : gamma⁻¹ ≤ ndGamma0 v₂ v₁ := by
      rw [ndGamma0_swap]; exact inv_anti₀ (ndGamma0_pos hv₁ hv₂) h
    rw [ndH_of_ge h, ndH_of_le hv₁ h', ← hm₁]
    field_simp [hgamma.ne']
    ring
  · have hlt : gamma < ndGamma0 v₁ v₂ := not_le.mp h
    have h' : ndGamma0 v₂ v₁ ≤ gamma⁻¹ := by
      rw [ndGamma0_swap]; exact (inv_anti₀ hgamma hlt.le)
    rw [ndH_of_le hv₂ hlt.le, ndH_of_ge h', ← hm₂]
    field_simp [hgamma.ne']
    ring

/-- Distinctness of the unbalanced FBS Hurst pairs $(H_1^+, 1/2) \ne (1/2, H_2^-)$. -/
theorem ndHp1_pair_ne_ndHm2_pair {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) :
    (ndHp1 v₁, (1 / 2 : ℝ)) ≠ ((1 / 2 : ℝ), ndHm2 v₂) := by
  intro heq
  have h1 := congrArg Prod.fst heq
  exact (ndHp1_lt_half hv₁).ne h1

/-- Sharp repaired normalization $d_{\lambda,\gamma}$ for negative dependence:
the $(\log_+ \lambda)^{1/2}$ factor occurs iff
$(\gamma \ge \gamma_0 \land \upsilon_1 = 1) \lor (\gamma \le \gamma_0 \land \upsilon_2 = 1)$. -/
noncomputable def ndNorm (v₁ v₂ gamma lam : ℝ) : ℝ :=
  lam ^ ndH v₁ v₂ gamma *
    if (ndGamma0 v₁ v₂ ≤ gamma ∧ v₁ = 1) ∨ (gamma ≤ ndGamma0 v₁ v₂ ∧ v₂ = 1) then
      Real.sqrt (max (Real.log lam) 1)
    else 1

theorem ndNorm_def (v₁ v₂ gamma lam : ℝ) :
    ndNorm v₁ v₂ gamma lam =
      lam ^ ndH v₁ v₂ gamma *
        if (ndGamma0 v₁ v₂ ≤ gamma ∧ v₁ = 1) ∨ (gamma ≤ ndGamma0 v₁ v₂ ∧ v₂ = 1) then
          Real.sqrt (max (Real.log lam) 1)
        else 1 := by
  unfold ndNorm; rfl

theorem ndNorm_pos {v₁ v₂ gamma lam : ℝ} (hlam : 0 < lam) :
    0 < ndNorm v₁ v₂ gamma lam := by
  rw [ndNorm_def]
  refine mul_pos (Real.rpow_pos_of_pos hlam _) ?_
  split_ifs
  · exact Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  · exact zero_lt_one

theorem ndNorm_ne_zero {v₁ v₂ gamma lam : ℝ} (hlam : 0 < lam) :
    ndNorm v₁ v₂ gamma lam ≠ 0 :=
  (ndNorm_pos hlam).ne'

theorem ndNorm_ge_rpow {v₁ v₂ gamma lam : ℝ} (hlam : 0 < lam) :
    lam ^ ndH v₁ v₂ gamma ≤ ndNorm v₁ v₂ gamma lam := by
  rw [ndNorm_def]
  refine le_mul_of_one_le_right (Real.rpow_nonneg hlam.le _) ?_
  split_ifs
  · exact Real.one_le_sqrt.mpr (le_max_right _ _)
  · exact le_rfl

/-- Symmetry-adjusted normalization replacing $\log_+ \lambda$ by $\log_+(\lambda^\gamma)$ in
the $\upsilon_2 = 1$, $\gamma \le \gamma_0$ regime so $\kappa_-$ is independent of $\gamma$. -/
noncomputable def ndEffNorm (v₁ v₂ gamma lam : ℝ) : ℝ :=
  (if v₂ = 1 ∧ gamma ≤ ndGamma0 v₁ v₂ then Real.sqrt gamma else 1) *
    ndNorm v₁ v₂ gamma lam

theorem ndEffNorm_def (v₁ v₂ gamma lam : ℝ) :
    ndEffNorm v₁ v₂ gamma lam =
      (if v₂ = 1 ∧ gamma ≤ ndGamma0 v₁ v₂ then Real.sqrt gamma else 1) *
        ndNorm v₁ v₂ gamma lam := by
  unfold ndEffNorm; rfl

theorem ndEffNorm_pos {v₁ v₂ gamma lam : ℝ} (hgamma : 0 < gamma) (hlam : 0 < lam) :
    0 < ndEffNorm v₁ v₂ gamma lam := by
  rw [ndEffNorm_def]
  refine mul_pos ?_ (ndNorm_pos hlam)
  split_ifs
  · exact Real.sqrt_pos.mpr hgamma
  · exact zero_lt_one

theorem ndEffNorm_ne_zero {v₁ v₂ gamma lam : ℝ} (hgamma : 0 < gamma) (hlam : 0 < lam) :
    ndEffNorm v₁ v₂ gamma lam ≠ 0 :=
  (ndEffNorm_pos hgamma hlam).ne'

theorem eventually_rpow_ndH_le_ndEffNorm {v₁ v₂ gamma : ℝ} (hgamma : 0 < gamma) :
    ∀ᶠ lam in atTop, lam ^ ndH v₁ v₂ gamma ≤ ndEffNorm v₁ v₂ gamma lam := by
  filter_upwards [eventually_gt_atTop (Real.exp (max 1 gamma⁻¹))] with lam hlam
  have hlam1 : 1 < lam := lt_of_le_of_lt (Real.one_le_exp (by positivity)) hlam
  have hlam_pos : 0 < lam := by linarith
  have hlog : max 1 gamma⁻¹ < Real.log lam := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlam
  rw [ndEffNorm_def, ndNorm_def]
  by_cases hc : v₂ = 1 ∧ gamma ≤ ndGamma0 v₁ v₂
  · rcases hc with ⟨rfl, hgam⟩
    have hcond : (ndGamma0 v₁ 1 ≤ gamma ∧ v₁ = 1) ∨ (gamma ≤ ndGamma0 v₁ 1 ∧ (1 : ℝ) = 1) :=
      Or.inr ⟨hgam, rfl⟩
    have h_if1 : (if (1 : ℝ) = 1 ∧ gamma ≤ ndGamma0 v₁ 1 then Real.sqrt gamma else 1) =
        Real.sqrt gamma := ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨rfl, hgam⟩)
    have h_if2 : (if (ndGamma0 v₁ 1 ≤ gamma ∧ v₁ = 1) ∨ (gamma ≤ ndGamma0 v₁ 1 ∧ (1 : ℝ) = 1)
        then Real.sqrt (max (Real.log lam) 1) else 1) = Real.sqrt (max (Real.log lam) 1) :=
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hcond)
    rw [h_if1, h_if2, mul_left_comm, ← Real.sqrt_mul hgamma.le,
      max_eq_left (le_trans (le_max_left 1 gamma⁻¹) hlog.le)]
    have hge1 : 1 ≤ gamma * Real.log lam := by
      have hg : gamma⁻¹ ≤ Real.log lam := (le_max_right 1 gamma⁻¹).trans hlog.le
      calc 1 = gamma * gamma⁻¹ := (mul_inv_cancel₀ hgamma.ne').symm
        _ ≤ gamma * Real.log lam := mul_le_mul_of_nonneg_left hg hgamma.le
    exact le_mul_of_one_le_right (Real.rpow_nonneg hlam_pos.le _) (Real.one_le_sqrt.mpr hge1)
  · simp only [hc, ↓reduceIte, one_mul, ← ndNorm_def]
    exact ndNorm_ge_rpow hlam_pos

theorem ndNorm_swap_ratio_tendsto {v₁ v₂ gamma : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hgamma : 0 < gamma) :
    Tendsto (fun lam : ℝ ↦
        (ndNorm v₂ v₁ gamma⁻¹ (lam ^ gamma) / ndNorm v₁ v₂ gamma lam) ^ 2)
      atTop (𝓝 (if (ndGamma0 v₁ v₂ ≤ gamma ∧ v₁ = 1) ∨ (gamma ≤ ndGamma0 v₁ v₂ ∧ v₂ = 1)
        then gamma else 1)) := by
  have heqv : ((ndGamma0 v₂ v₁ ≤ gamma⁻¹ ∧ v₂ = 1) ∨ (gamma⁻¹ ≤ ndGamma0 v₂ v₁ ∧ v₁ = 1)) ↔
      ((ndGamma0 v₁ v₂ ≤ gamma ∧ v₁ = 1) ∨ (gamma ≤ ndGamma0 v₁ v₂ ∧ v₂ = 1)) := by
    rw [ndGamma0_swap]
    have h1 : (ndGamma0 v₁ v₂)⁻¹ ≤ gamma⁻¹ ↔ gamma ≤ ndGamma0 v₁ v₂ :=
      inv_le_inv₀ (ndGamma0_pos hv₁ hv₂) hgamma
    have h2 : gamma⁻¹ ≤ (ndGamma0 v₁ v₂)⁻¹ ↔ ndGamma0 v₁ v₂ ≤ gamma :=
      inv_le_inv₀ hgamma (ndGamma0_pos hv₁ hv₂)
    rw [h1, h2, or_comm]
  by_cases hcond : (ndGamma0 v₁ v₂ ≤ gamma ∧ v₁ = 1) ∨ (gamma ≤ ndGamma0 v₁ v₂ ∧ v₂ = 1)
  · have hcond' : (ndGamma0 v₂ v₁ ≤ gamma⁻¹ ∧ v₂ = 1) ∨ (gamma⁻¹ ≤ ndGamma0 v₂ v₁ ∧ v₁ = 1) :=
      heqv.mpr hcond
    simp only [hcond, ↓reduceIte]
    have ht : Tendsto (fun _ : ℝ ↦ gamma) atTop (𝓝 gamma) := tendsto_const_nhds
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp (max 1 gamma⁻¹))] with lam hlam
    have hlam1 : 1 < lam := lt_of_le_of_lt (Real.one_le_exp (by positivity)) hlam
    have hlam_pos : 0 < lam := by linarith
    have hlog_ge1 : 1 ≤ Real.log lam := by
      have := Real.log_lt_log (Real.exp_pos _) hlam
      rw [Real.log_exp] at this
      exact (le_max_left 1 gamma⁻¹).trans this.le
    have hglog_ge1 : 1 ≤ gamma * Real.log lam := by
      have := Real.log_lt_log (Real.exp_pos _) hlam
      rw [Real.log_exp] at this
      have hge : gamma⁻¹ ≤ Real.log lam := (le_max_right 1 gamma⁻¹).trans this.le
      calc 1 = gamma * gamma⁻¹ := (mul_inv_cancel₀ hgamma.ne').symm
        _ ≤ gamma * Real.log lam := mul_le_mul_of_nonneg_left hge hgamma.le
    rw [ndNorm_def, ndNorm_def]
    simp only [hcond', hcond, ↓reduceIte]
    rw [← Real.rpow_mul hlam_pos.le, ndH_swap hv₁ hv₂ hgamma,
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos hlam_pos _).ne',
      Real.log_rpow hlam_pos, max_eq_left hglog_ge1, max_eq_left hlog_ge1,
      div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hlog_ne : Real.log lam ≠ 0 := (lt_of_lt_of_le zero_lt_one hlog_ge1).ne'
    field_simp [hlog_ne]
  · have hcond' : ¬ ((ndGamma0 v₂ v₁ ≤ gamma⁻¹ ∧ v₂ = 1) ∨
        (gamma⁻¹ ≤ ndGamma0 v₂ v₁ ∧ v₁ = 1)) := by
      rwa [heqv]
    simp only [hcond, ↓reduceIte]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [ndNorm_def, ndNorm_def]
    simp only [hcond', hcond, ↓reduceIte, mul_one]
    rw [← Real.rpow_mul hlam.le, ndH_swap hv₁ hv₂ hgamma,
      div_self (Real.rpow_pos_of_pos hlam _).ne', one_pow]

/-- Upper asymptotic variance constant $\kappa_+^2$ (`\eqref{kappa3}`, `\eqref{kappa5}`,
`\eqref{kappa44}`). -/
noncomputable def ndKappaPlusSq (v₁ : ℝ) (L f : ℝ × ℝ → ℝ) : ℝ :=
  if v₁ < 1 then L (1, 0) * (2 * Real.pi) * fbmSpectralConst (ndHp1 v₁)
  else if v₁ = 1 then 4 * L (1, 0) * (2 * Real.pi)
  else 2 * (2 * Real.pi) * ∫ v in Set.Icc (-Real.pi) Real.pi,
    f (v, 0) / Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ)))

theorem ndKappaPlusSq_def (v₁ : ℝ) (L f : ℝ × ℝ → ℝ) :
    ndKappaPlusSq v₁ L f =
      if v₁ < 1 then L (1, 0) * (2 * Real.pi) * fbmSpectralConst (ndHp1 v₁)
      else if v₁ = 1 then 4 * L (1, 0) * (2 * Real.pi)
      else 2 * (2 * Real.pi) * ∫ v in Set.Icc (-Real.pi) Real.pi,
        f (v, 0) / Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ))) := by
  unfold ndKappaPlusSq; rfl

theorem ndKappaPlusSq_lt_one {v₁ : ℝ} (hv₁ : v₁ < 1) (L f : ℝ × ℝ → ℝ) :
    ndKappaPlusSq v₁ L f = L (1, 0) * (2 * Real.pi) * fbmSpectralConst (ndHp1 v₁) := by
  simp only [ndKappaPlusSq_def, hv₁, ↓reduceIte]

theorem ndKappaPlusSq_eq_one (L f : ℝ × ℝ → ℝ) :
    ndKappaPlusSq 1 L f = 4 * L (1, 0) * (2 * Real.pi) := by
  simp only [ndKappaPlusSq_def, lt_irrefl, ↓reduceIte]

theorem ndKappaPlusSq_gt_one {v₁ : ℝ} (hv₁ : 1 < v₁) (L f : ℝ × ℝ → ℝ) :
    ndKappaPlusSq v₁ L f = 2 * (2 * Real.pi) * ∫ v in Set.Icc (-Real.pi) Real.pi,
      f (v, 0) / Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ))) := by
  simp only [ndKappaPlusSq_def, hv₁.not_gt, hv₁.ne', ↓reduceIte]

theorem ndKappaPlusSq_lt_one_eq_spectralKernel2D {v₁ : ℝ} (hv₁0 : 0 < v₁) (hv₁1 : v₁ < 1)
    (L f : ℝ × ℝ → ℝ) (x y : PosQuad) :
    L (1, 0) * spectralKernel2D (fun u : ℝ × ℝ ↦ |u.1| ^ v₁) x y =
      ndKappaPlusSq v₁ L f * fbsKernel2D (ndHp1 v₁) (1 / 2) x y := by
  have hH0 : 0 < ndHp1 v₁ := ndHp1_pos_of_lt_one hv₁1
  have hH1 : ndHp1 v₁ < 1 := lt_trans (ndHp1_lt_half hv₁0) (by norm_num)
  have hexp : (fun u : ℝ × ℝ ↦ |u.1| ^ (1 - 2 * ndHp1 v₁)) = fun u ↦ |u.1| ^ v₁ := by
    ext u; rw [ndHp1_def, min_eq_left hv₁1.le]; ring_nf
  have hsk := spectralKernel2D_rpow_half_right hH0 hH1 x y
  rw [hexp] at hsk
  rw [hsk, ndKappaPlusSq_lt_one hv₁1]
  ring

/-- Lower asymptotic variance constant $\kappa_-^2$ (`\eqref{kappa4}`, `\eqref{kappa6}`). -/
noncomputable def ndKappaMinusSq (v₂ : ℝ) (L f : ℝ × ℝ → ℝ) : ℝ :=
  ndKappaPlusSq v₂ (fun u ↦ L u.swap) (fun u ↦ f u.swap)

theorem ndKappaMinusSq_def (v₂ : ℝ) (L f : ℝ × ℝ → ℝ) :
    ndKappaMinusSq v₂ L f = ndKappaPlusSq v₂ (fun u ↦ L u.swap) (fun u ↦ f u.swap) := by
  unfold ndKappaMinusSq; rfl

theorem ndKappaMinusSq_lt_one {v₂ : ℝ} (hv₂ : v₂ < 1) (L f : ℝ × ℝ → ℝ) :
    ndKappaMinusSq v₂ L f = L (0, 1) * (2 * Real.pi) * fbmSpectralConst (ndHm2 v₂) := by
  rw [ndKappaMinusSq_def, ndKappaPlusSq_lt_one hv₂]; rfl

theorem ndKappaMinusSq_eq_one (L f : ℝ × ℝ → ℝ) :
    ndKappaMinusSq 1 L f = 4 * L (0, 1) * (2 * Real.pi) := by
  rw [ndKappaMinusSq_def, ndKappaPlusSq_eq_one]; rfl

theorem ndKappaMinusSq_gt_one {v₂ : ℝ} (hv₂ : 1 < v₂) (L f : ℝ × ℝ → ℝ) :
    ndKappaMinusSq v₂ L f = 2 * (2 * Real.pi) * ∫ v in Set.Icc (-Real.pi) Real.pi,
      f (0, v) / Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ))) := by
  rw [ndKappaMinusSq_def, ndKappaPlusSq_gt_one hv₂]; rfl

theorem ndKappaPlusSq_swap (v : ℝ) (L f : ℝ × ℝ → ℝ) :
    ndKappaPlusSq v (fun u ↦ L u.swap) (fun u ↦ f u.swap) = ndKappaMinusSq v L f := by
  rw [ndKappaMinusSq_def]

theorem ndKappaMinusSq_swap (v : ℝ) (L f : ℝ × ℝ → ℝ) :
    ndKappaMinusSq v (fun u ↦ L u.swap) (fun u ↦ f u.swap) = ndKappaPlusSq v L f := by
  rw [ndKappaMinusSq_def]
  simp only [Prod.swap_swap]

/-! ### 2. `AssumptionFND` Properties, Quotient Continuity, and Weight Decomposition -/

theorem AssumptionFND.bdd_f {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ} (hF : AssumptionFND v₁ v₂ L f) :
    ∃ M > 0, ∀ u ∈ piBox, |f u| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (by simpa only [piBox_def] using hF.cont_f)
  exact ⟨max M 1, by positivity, fun u hu ↦
    (hM u (by simpa only [piBox_def] using hu)).trans (le_max_left M 1)⟩

theorem AssumptionFND.integrableOn_f {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) : IntegrableOn f piBox volume :=
  hF.cont_f.integrableOn_compact (by rw [piBox_def]; exact isCompact_Icc.prod isCompact_Icc)

theorem AssumptionFND.L_bounds {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ} (hF : AssumptionFND v₁ v₂ L f) :
    ∃ c M : ℝ, 0 < c ∧ c ≤ M ∧ ∀ x : ℝ × ℝ, x ≠ (0, 0) → c ≤ L x ∧ L x ≤ M := by
  let S₁ : Set (ℝ × ℝ) := {x : ℝ × ℝ | anisoRadial v₁ v₂ x = 1}
  have hcont_rho : Continuous (anisoRadial v₁ v₂) := by
    have h : anisoRadial v₁ v₂ = fun x : ℝ × ℝ ↦ |x.1| ^ v₁ + |x.2| ^ v₂ :=
      funext (anisoRadial_def _ _)
    rw [h]
    exact ((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hF.v₁_pos.le).add
      ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hF.v₂_pos.le)
  have hsub_ne : S₁ ⊆ {x : ℝ × ℝ | x ≠ (0, 0)} := fun x hx h0 ↦ by
    have hρ : anisoRadial v₁ v₂ (0, 0) = 0 := by
      simp [anisoRadial_apply, Real.zero_rpow hF.v₁_pos.ne', Real.zero_rpow hF.v₂_pos.ne']
    have h1 : anisoRadial v₁ v₂ x = 1 := hx
    rw [h0, hρ] at h1; norm_num at h1
  have hsub_box : S₁ ⊆ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := fun x hx ↦ by
    have h1 : anisoRadial v₁ v₂ x = 1 := hx
    rw [anisoRadial_def] at h1
    have hbd : ∀ {a v : ℝ}, 0 < v → a ^ v ≤ 1 → a ≤ 1 := fun hv hle ↦ by
      by_contra hgt; push Not at hgt; linarith [Real.one_lt_rpow hgt hv]
    exact ⟨abs_le.mp (hbd hF.v₁_pos (by linarith [Real.rpow_nonneg (abs_nonneg x.2) v₂])),
      abs_le.mp (hbd hF.v₂_pos (by linarith [Real.rpow_nonneg (abs_nonneg x.1) v₁]))⟩
  have hS₁_cpt : IsCompact S₁ :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_eq hcont_rho continuous_const)
      hsub_box
  have h10 : (1, 0) ∈ S₁ := by
    change anisoRadial v₁ v₂ (1, 0) = 1
    simp [anisoRadial_apply, Real.zero_rpow hF.v₂_pos.ne']
  obtain ⟨x_min, hx_min, hmin⟩ := hS₁_cpt.exists_isMinOn ⟨(1, 0), h10⟩ (hF.cont_L.mono hsub_ne)
  obtain ⟨x_max, hx_max, hmax⟩ := hS₁_cpt.exists_isMaxOn ⟨(1, 0), h10⟩ (hF.cont_L.mono hsub_ne)
  refine ⟨L x_min, L x_max, hF.pos_L x_min (hsub_ne hx_min), hmin hx_max, fun x hx ↦ ?_⟩
  let y : ℝ × ℝ :=
    (x.1 / (anisoRadial v₁ v₂ x) ^ (1 / v₁), x.2 / (anisoRadial v₁ v₂ x) ^ (1 / v₂))
  have hy_mem : y ∈ S₁ := anisoRadial_proj_eq_one hF.v₁_pos hF.v₂_pos hx
  rw [hF.inv_L.eq_proj hF.v₁_pos hF.v₂_pos hx]
  exact ⟨hmin hy_mem, hmax hy_mem⟩

theorem AssumptionFND.L_axis_fst {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ} (hF : AssumptionFND v₁ v₂ L f)
    {u₁ : ℝ} (hu₁ : u₁ ≠ 0) : L (u₁, 0) = L (1, 0) := by
  have h10 : ((1 : ℝ), (0 : ℝ)) ≠ (0, 0) := by simp
  rcases lt_or_gt_of_ne hu₁ with hneg | hpos
  · have hpos' : 0 < -u₁ := neg_pos.mpr hneg
    have hlam : 0 < (-u₁) ^ v₁ := Real.rpow_pos_of_pos hpos' v₁
    have hsc := hF.inv_L ((-u₁) ^ v₁) hlam (1, 0) h10
    rw [← Real.rpow_mul hpos'.le, mul_one_div_cancel hF.v₁_pos.ne', Real.rpow_one,
      mul_one, mul_zero] at hsc
    have hev := hF.even_L (-u₁, 0)
    simp only [neg_neg, neg_zero] at hev
    exact hev.trans hsc
  · have hlam : 0 < u₁ ^ v₁ := Real.rpow_pos_of_pos hpos v₁
    have hsc := hF.inv_L (u₁ ^ v₁) hlam (1, 0) h10
    rw [← Real.rpow_mul hpos.le, mul_one_div_cancel hF.v₁_pos.ne', Real.rpow_one,
      mul_one, mul_zero] at hsc
    exact hsc

theorem AssumptionFND.L_axis_snd {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ} (hF : AssumptionFND v₁ v₂ L f)
    {u₂ : ℝ} (hu₂ : u₂ ≠ 0) : L (0, u₂) = L (0, 1) := by
  simpa using hF.swap.L_axis_fst hu₂

theorem AssumptionFND.f_zero {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ} (hF : AssumptionFND v₁ v₂ L f) :
    f (0, 0) = 0 := by
  let seq : ℕ → ℝ × ℝ := fun n ↦ (((n : ℝ) + 1)⁻¹, 0)
  have hseq_tend : Tendsto seq atTop (𝓝 (0, 0)) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rw [nhds_prod_eq]
    exact h1.prodMk tendsto_const_nhds
  have hseq_ne : ∀ n : ℕ, seq n ≠ (0, 0) := fun n h ↦ by
    have hfst : ((n : ℝ) + 1)⁻¹ = 0 := congrArg Prod.fst h
    have hpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith
  have hseq_pi : ∀ᶠ n : ℕ in atTop, seq n ∈ piBox := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / Real.pi)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hlt : ((n : ℝ) + 1)⁻¹ < Real.pi := by
      rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
      have hgt : 1 / Real.pi < (n : ℝ) + 1 :=
        lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
      simpa [mul_comm] using (div_lt_iff₀ Real.pi_pos).mp hgt
    have hnn : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    refine mem_piBox_iff.mpr ⟨⟨by linarith [Real.pi_pos], hlt.le⟩,
      ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  have h_lim1 : Tendsto (fun n ↦ f (seq n)) atTop (𝓝 (f (0, 0))) :=
    (hF.cont_f (0, 0) (mem_piBox_iff.mpr ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
      ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend hseq_pi)
  have h_rhoL : Tendsto (fun n ↦ anisoRadial v₁ v₂ (seq n) * L (seq n)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ anisoRadial v₁ v₂ (seq n) * L (seq n)) =
        fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ v₁ * L (1, 0) := by
      ext n
      have hne : ((n : ℝ) + 1)⁻¹ ≠ 0 := by positivity
      rw [anisoRadial_apply, abs_of_pos (by positivity : 0 < ((n : ℝ) + 1)⁻¹), abs_zero,
        Real.zero_rpow hF.v₂_pos.ne', add_zero, hF.L_axis_fst hne]
    rw [heq]
    have hbase : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ v₁) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hF.v₁_pos.ne'] using
        ((Real.continuous_rpow_const hF.v₁_pos.le).tendsto 0).comp hbase
    simpa using hrpow.mul_const (L (1, 0))
  have h_q : Tendsto (fun n ↦ f (seq n) / (anisoRadial v₁ v₂ (seq n) * L (seq n))) atTop (𝓝 1) :=
    hF.asymp_f.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
      (.of_forall hseq_ne))
  have h_lim2 : Tendsto (fun n ↦ f (seq n)) atTop (𝓝 0) := by
    have hmul := h_q.mul h_rhoL
    rw [one_mul] at hmul
    refine hmul.congr fun n ↦ ?_
    have hden : anisoRadial v₁ v₂ (seq n) * L (seq n) ≠ 0 :=
      (mul_pos (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos (hseq_ne n))
        (hF.pos_L _ (hseq_ne n))).ne'
    exact div_mul_cancel₀ _ hden
  exact tendsto_nhds_unique h_lim1 h_lim2

/-- Continuous normalized spectral quotient $T(\mathbf{u}) = f(\mathbf{u}) / (\rho(\mathbf{u})
L(\mathbf{u}))$ extended by $1$ at $\mathbf{0}$. -/
noncomputable def ndQuot (v₁ v₂ : ℝ) (L f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) : ℝ :=
  if u = (0, 0) then 1 else f u / (anisoRadial v₁ v₂ u * L u)

theorem ndQuot_def (v₁ v₂ : ℝ) (L f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    ndQuot v₁ v₂ L f u = if u = (0, 0) then 1 else f u / (anisoRadial v₁ v₂ u * L u) := by
  unfold ndQuot; rfl

@[simp]
theorem ndQuot_zero (v₁ v₂ : ℝ) (L f : ℝ × ℝ → ℝ) : ndQuot v₁ v₂ L f (0, 0) = 1 := by
  simp only [ndQuot_def, ↓reduceIte]

theorem continuousOn_ndQuot {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ} (hF : AssumptionFND v₁ v₂ L f) :
    ContinuousOn (ndQuot v₁ v₂ L f) piBox := by
  intro u hu
  by_cases hu0 : u = (0, 0)
  · subst hu0
    rw [ContinuousWithinAt, ndQuot_zero, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    rcases Metric.tendsto_nhdsWithin_nhds.mp hF.asymp_f ε hε with ⟨δ, hδ, hprop⟩
    refine ⟨δ, hδ, fun x _ hdist ↦ ?_⟩
    by_cases hx0 : x = (0, 0)
    · subst hx0; simpa using hε
    · simp only [ndQuot_def, hx0, ↓reduceIte]
      exact hprop hx0 hdist
  · have hopen : {(0 : ℝ × ℝ)}ᶜ ∈ 𝓝 u := isClosed_singleton.isOpen_compl.mem_nhds hu0
    have hL_at : ContinuousWithinAt L piBox u :=
      (hF.cont_L.continuousAt hopen).continuousWithinAt
    have hrho_at : ContinuousWithinAt (anisoRadial v₁ v₂) piBox u := by
      have hcont : Continuous (anisoRadial v₁ v₂) := by
        have h : anisoRadial v₁ v₂ = fun x : ℝ × ℝ ↦ |x.1| ^ v₁ + |x.2| ^ v₂ :=
          funext (anisoRadial_def _ _)
        rw [h]
        exact ((continuous_abs.comp continuous_fst).rpow_const fun _ ↦ Or.inr hF.v₁_pos.le).add
          ((continuous_abs.comp continuous_snd).rpow_const fun _ ↦ Or.inr hF.v₂_pos.le)
      exact hcont.continuousWithinAt
    have hden_ne : anisoRadial v₁ v₂ u * L u ≠ 0 :=
      (mul_pos (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hu0) (hF.pos_L u hu0)).ne'
    have hdiv := (hF.cont_f u hu).div (hrho_at.mul hL_at) hden_ne
    refine hdiv.congr_of_eventuallyEq ?_
      (by simp only [ndQuot_def, hu0, ↓reduceIte, Pi.div_apply, Pi.mul_apply])
    filter_upwards [nhdsWithin_le_nhds hopen] with x (hx : x ≠ (0, 0))
    simp only [ndQuot_def, hx, ↓reduceIte, Pi.div_apply, Pi.mul_apply]

/-- Bounded spectral weight $\widetilde{T}(\mathbf{u}) = L(\mathbf{u}) T(\mathbf{u})$ extended by
$0$ at $\mathbf{0}$. -/
noncomputable def ndWeight (v₁ v₂ : ℝ) (L f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) : ℝ :=
  if u = (0, 0) then 0 else L u * ndQuot v₁ v₂ L f u

theorem ndWeight_def (v₁ v₂ : ℝ) (L f : ℝ × ℝ → ℝ) (u : ℝ × ℝ) :
    ndWeight v₁ v₂ L f u = if u = (0, 0) then 0 else L u * ndQuot v₁ v₂ L f u := by
  unfold ndWeight; rfl

theorem ndWeight_bdd {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ} (hF : AssumptionFND v₁ v₂ L f) :
    ∃ M > 0, ∀ u ∈ piBox, |ndWeight v₁ v₂ L f u| ≤ M := by
  obtain ⟨_, M_L, _, hML_nn, hL_bd⟩ := hF.L_bounds
  obtain ⟨M_T, hMT⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (by simpa only [piBox_def] using continuousOn_ndQuot hF)
  have hML : 0 < max M_L 1 := by positivity
  have hMT' : 0 < max M_T 1 := by positivity
  refine ⟨max M_L 1 * max M_T 1, mul_pos hML hMT', fun u hu ↦ ?_⟩
  by_cases hu0 : u = (0, 0)
  · simp only [ndWeight_def, hu0, ↓reduceIte, abs_zero]; positivity
  · simp only [ndWeight_def, hu0, ↓reduceIte]
    rw [abs_mul, abs_of_pos (hF.pos_L u hu0)]
    have h1 : L u ≤ max M_L 1 := (hL_bd u hu0).2.trans (le_max_left _ _)
    have h2 : |ndQuot v₁ v₂ L f u| ≤ max M_T 1 :=
      (hMT u (by simpa only [piBox_def] using hu)).trans (le_max_left _ _)
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

theorem f_eq_anisoRadial_mul_ndWeight {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) {u : ℝ × ℝ} (_ : u ∈ piBox) :
    f u = anisoRadial v₁ v₂ u * ndWeight v₁ v₂ L f u := by
  by_cases hu0 : u = (0, 0)
  · subst hu0; simp [hF.f_zero, ndWeight_def]
  · have hden : anisoRadial v₁ v₂ u * L u ≠ 0 :=
      (mul_pos (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hu0) (hF.pos_L u hu0)).ne'
    simp only [ndWeight_def, ndQuot_def, hu0, ↓reduceIte]
    rw [mul_left_comm, ← mul_assoc, mul_comm (L u) (anisoRadial v₁ v₂ u), mul_div_cancel₀ _ hden]

theorem f_sub_fst_eq {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ} (hF : AssumptionFND v₁ v₂ L f)
    {u : ℝ × ℝ} (hu : u ∈ piBox) :
    f u - f (u.1, 0) =
      |u.1| ^ v₁ * (ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (u.1, 0)) +
      |u.2| ^ v₂ * ndWeight v₁ v₂ L f u := by
  have hu1 : (u.1, 0) ∈ piBox := mem_piBox_iff.mpr
    ⟨(mem_piBox_iff.mp hu).1, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  rw [f_eq_anisoRadial_mul_ndWeight hF hu, f_eq_anisoRadial_mul_ndWeight hF hu1]
  simp only [anisoRadial_def, abs_zero, Real.zero_rpow hF.v₂_pos.ne', add_zero]
  ring

theorem f_sub_snd_eq {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ} (hF : AssumptionFND v₁ v₂ L f)
    {u : ℝ × ℝ} (hu : u ∈ piBox) :
    f u - f (0, u.2) =
      |u.1| ^ v₁ * ndWeight v₁ v₂ L f u +
      |u.2| ^ v₂ * (ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (0, u.2)) := by
  have hu2 : (0, u.2) ∈ piBox := mem_piBox_iff.mpr
    ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, (mem_piBox_iff.mp hu).2⟩
  rw [f_eq_anisoRadial_mul_ndWeight hF hu, f_eq_anisoRadial_mul_ndWeight hF hu2]
  simp only [anisoRadial_def, abs_zero, Real.zero_rpow hF.v₁_pos.ne', zero_add]
  ring

theorem f_sub_axes_eq {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ} (hF : AssumptionFND v₁ v₂ L f)
    {u : ℝ × ℝ} (hu : u ∈ piBox) :
    f u - f (u.1, 0) - f (0, u.2) =
      |u.1| ^ v₁ * (ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (u.1, 0)) +
      |u.2| ^ v₂ * (ndWeight v₁ v₂ L f u - ndWeight v₁ v₂ L f (0, u.2)) := by
  have hu2 : (0, u.2) ∈ piBox := mem_piBox_iff.mpr
    ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, (mem_piBox_iff.mp hu).2⟩
  rw [f_sub_fst_eq hF hu, f_eq_anisoRadial_mul_ndWeight hF hu2]
  simp only [anisoRadial_def, abs_zero, Real.zero_rpow hF.v₁_pos.ne', zero_add]
  ring

theorem integrableOn_f_fst_div_normSq {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (hv₁ : 1 < v₁) :
    IntegrableOn
      (fun v : ℝ ↦ f (v, 0) / Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ))))
      (Set.Icc (-Real.pi) Real.pi) volume := by
  obtain ⟨M_W, hMW, hW_bd⟩ := ndWeight_bdd hF
  have hcont_den : Continuous (fun v : ℝ ↦
      Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ)))) :=
    Complex.continuous_normSq.comp (continuous_const.sub
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
  have hcont_f1 : ContinuousOn (fun v : ℝ ↦ f (v, 0)) (Set.Icc (-Real.pi) Real.pi) :=
    hF.cont_f.comp (continuous_id.prodMk continuous_const).continuousOn fun v hv ↦
      mem_piBox_iff.mpr ⟨hv, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  have hmeas : AEStronglyMeasurable
      (fun v : ℝ ↦ f (v, 0) / Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ))))
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
    ((hcont_f1.aestronglyMeasurable measurableSet_Icc).mul
      hcont_den.measurable.inv.aestronglyMeasurable).congr
      (.of_forall fun v ↦ (div_eq_mul_inv _ _).symm)
  have hrpow_int :
      IntegrableOn (fun v : ℝ ↦ |v| ^ (v₁ - 2)) (Set.Icc (-Real.pi) Real.pi) volume := by
    have hpos : IntegrableOn (fun v : ℝ ↦ |v| ^ (v₁ - 2)) (Set.Ioc 0 Real.pi) volume :=
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < v₁ - 2)
        (a := 0) (b := Real.pi)).1).congr_fun
        (fun v hv ↦ by simp [abs_of_pos hv.1]) measurableSet_Ioc
    have hneg : IntegrableOn (fun v : ℝ ↦ |v| ^ (v₁ - 2)) (Set.Ioc (-Real.pi) 0) volume := by
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ico 0 Real.pi = Set.Ioc (-Real.pi) 0 := by
        ext v; simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      have hm := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun v : ℝ ↦ |v| ^ (v₁ - 2))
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
  refine (hrpow_int.const_mul (M_W * (Real.pi / 2) ^ 2)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with v hv hv0
  have hv_pi : (v, 0) ∈ piBox := mem_piBox_iff.mpr
    ⟨hv, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  have hf_le : |f (v, 0)| ≤ M_W * |v| ^ v₁ := by
    rw [f_eq_anisoRadial_mul_ndWeight hF hv_pi, anisoRadial_apply, abs_zero,
      Real.zero_rpow hF.v₂_pos.ne', add_zero, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hW_bd _ hv_pi) (Real.rpow_nonneg (abs_nonneg _) _)
  have hden_ge : (2 / Real.pi) ^ 2 * |v| ^ 2 ≤
      Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ))) := by
    rw [Complex.normSq_eq_norm_sq]
    have hge := norm_one_sub_exp_I_mul_ge hv
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hge 2
  have habs_pos : 0 < |v| := abs_pos.mpr hv0
  have hden_pos : 0 < (2 / Real.pi) ^ 2 * |v| ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Complex.normSq_nonneg _)]
  calc |f (v, 0)| / Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ)))
      ≤ (M_W * |v| ^ v₁) / ((2 / Real.pi) ^ 2 * |v| ^ 2) :=
        div_le_div₀ (by positivity) hf_le hden_pos hden_ge
    _ = M_W * (Real.pi / 2) ^ 2 * |v| ^ (v₁ - 2) := by
        rw [Real.rpow_sub habs_pos, Real.rpow_two]
        field_simp [Real.pi_pos.ne', habs_pos.ne']

theorem ndKappaPlusSq_pos {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (hf_nn : ∀ v ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f (v, 0)) :
    0 < ndKappaPlusSq v₁ L f := by
  have hL10 : 0 < L (1, 0) := hF.pos_L (1, 0) (by simp)
  rcases lt_trichotomy v₁ 1 with hv₁ | rfl | hv₁
  · rw [ndKappaPlusSq_lt_one hv₁]
    have hH0 : 0 < ndHp1 v₁ := ndHp1_pos_of_lt_one hv₁
    have hH1 : ndHp1 v₁ < 1 := lt_trans (ndHp1_lt_half hF.v₁_pos) (by norm_num)
    exact mul_pos (mul_pos hL10 (by positivity)) (fbmSpectralConst_pos hH0 hH1)
  · rw [ndKappaPlusSq_eq_one]
    positivity
  · rw [ndKappaPlusSq_gt_one hv₁]
    refine mul_pos (by positivity) ?_
    let g : ℝ → ℝ := fun v ↦
      f (v, 0) / Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ)))
    have hg_int : Integrable g (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
      integrableOn_f_fst_div_normSq hF hv₁
    have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)] g := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      exact div_nonneg (hf_nn v hv) (Complex.normSq_nonneg _)
    rcases Metric.tendsto_nhdsWithin_nhds.mp hF.asymp_f (1 / 2) (by norm_num) with
      ⟨δ, hδ, hprop⟩
    let b : ℝ := min (δ / 2) Real.pi
    have hb_pos : 0 < b := lt_min (half_pos hδ) Real.pi_pos
    have hsub : Set.Ioo 0 b ⊆ Function.support g ∩ Set.Icc (-Real.pi) Real.pi := fun v hv ↦ by
      have hv_pi : v ∈ Set.Icc (-Real.pi) Real.pi :=
        ⟨by linarith [hv.1, Real.pi_pos], hv.2.le.trans (min_le_right _ _)⟩
      have hne : (v, (0 : ℝ)) ≠ (0, 0) := fun h0 ↦ hv.1.ne' (congrArg Prod.fst h0)
      have hdist : dist (v, (0 : ℝ)) (0, 0) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_zero,
          abs_of_pos hv.1, max_eq_left hv.1.le]
        exact (hv.2.trans_le (min_le_left _ _)).trans (half_lt_self hδ)
      have hq := (abs_lt.mp (by simpa [Real.dist_eq] using hprop hne hdist)).1
      rw [Real.zero_rpow hF.v₂_pos.ne', add_zero] at hq
      have hrho_L : 0 < anisoRadial v₁ v₂ (v, 0) * L (v, 0) :=
        mul_pos (anisoRadial_pos_of_ne_zero hF.v₁_pos hF.v₂_pos hne) (hF.pos_L _ hne)
      have hgt : 1 / 2 < f (v, 0) / (anisoRadial v₁ v₂ (v, 0) * L (v, 0)) := by
        rw [anisoRadial_apply, abs_zero, Real.zero_rpow hF.v₂_pos.ne', add_zero]
        linarith
      have hf_pos : 0 < f (v, 0) := lt_trans (by positivity) ((lt_div_iff₀ hrho_L).mp hgt)
      have hden_pos : 0 < Complex.normSq (1 - Complex.exp (Complex.I * (v : ℂ))) := by
        rw [Complex.normSq_eq_norm_sq]
        have hge := norm_one_sub_exp_I_mul_ge hv_pi
        exact sq_pos_of_pos (lt_of_lt_of_le (mul_pos (by positivity) (abs_pos.mpr hv.1.ne')) hge)
      exact ⟨(div_pos hf_pos hden_pos).ne', hv_pi⟩
    have hvol_pos : 0 < volume (Function.support g ∩ Set.Icc (-Real.pi) Real.pi) := by
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]
      exact hb_pos
    exact (setIntegral_pos_iff_support_of_nonneg_ae hg_nn hg_int).mpr hvol_pos

theorem ndKappaMinusSq_pos {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) (hf_nn : ∀ v ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ f (0, v)) :
    0 < ndKappaMinusSq v₂ L f := by
  rw [ndKappaMinusSq_def]
  exact ndKappaPlusSq_pos hF.swap (fun v hv ↦ by simpa using hf_nn v hv)

theorem tendsto_ndWeight_sub_fst_axis {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) {gamma : ℝ} (hgamma : v₁ / v₂ < gamma)
    {u₁ u₂ : ℝ} (hu₁ : u₁ ≠ 0) :
    Tendsto (fun lam : ℝ ↦
      ndWeight v₁ v₂ L f (u₁ / lam, u₂ / lam ^ gamma) - ndWeight v₁ v₂ L f (u₁ / lam, 0))
      atTop (𝓝 0) := by
  have hgamma_pos : 0 < gamma := lt_trans (div_pos hF.v₁_pos hF.v₂_pos) hgamma
  have h_pt1 : Tendsto (fun lam : ℝ ↦ (u₁ / lam, u₂ / lam ^ gamma)) atTop (𝓝 (0, 0)) := by
    rw [nhds_prod_eq]
    exact ((tendsto_const_nhds (x := u₁)).div_atTop tendsto_id).prodMk
      ((tendsto_const_nhds (x := u₂)).div_atTop (tendsto_rpow_atTop hgamma_pos))
  have h_pt2 : Tendsto (fun lam : ℝ ↦ (u₁ / lam, (0 : ℝ))) atTop (𝓝 (0, 0)) := by
    rw [nhds_prod_eq]
    exact ((tendsto_const_nhds (x := u₁)).div_atTop tendsto_id).prodMk tendsto_const_nhds
  have hpi1 : ∀ᶠ lam : ℝ in atTop, (u₁ / lam, u₂ / lam ^ gamma) ∈ piBox := by
    filter_upwards [eventually_gt_atTop (max (|u₁| / Real.pi)
      ((|u₂| / Real.pi) ^ (1 / gamma)) + 1)] with lam hlam
    have hlt1 : max (|u₁| / Real.pi) ((|u₂| / Real.pi) ^ (1 / gamma)) < lam :=
      lt_trans (lt_add_one _) hlam
    have hlam1 : |u₁| / Real.pi < lam := lt_of_le_of_lt (le_max_left _ _) hlt1
    have hlam2 : (|u₂| / Real.pi) ^ (1 / gamma) < lam := lt_of_le_of_lt (le_max_right _ _) hlt1
    have hlam_pos : 0 < lam := lt_of_le_of_lt (by positivity) hlam1
    have h1 : |u₁ / lam| ≤ Real.pi := by
      rw [abs_div, abs_of_pos hlam_pos, div_le_iff₀ hlam_pos]
      exact ((div_lt_iff₀ Real.pi_pos).mp hlam1).le.trans_eq (mul_comm _ _)
    have h2 : |u₂ / lam ^ gamma| ≤ Real.pi := by
      rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hlam_pos _), div_le_iff₀
        (Real.rpow_pos_of_pos hlam_pos _)]
      have hpow := Real.rpow_lt_rpow (by positivity) hlam2 hgamma_pos
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hgamma_pos.ne',
        Real.rpow_one] at hpow
      exact ((div_lt_iff₀ Real.pi_pos).mp hpow).le.trans_eq (mul_comm _ _)
    exact mem_piBox_iff.mpr ⟨abs_le.mp h1, abs_le.mp h2⟩
  have hpi2 : ∀ᶠ lam : ℝ in atTop, (u₁ / lam, (0 : ℝ)) ∈ piBox := by
    filter_upwards [eventually_gt_atTop (|u₁| / Real.pi + 1)] with lam hlam
    have hlam1 : |u₁| / Real.pi < lam := lt_trans (lt_add_one _) hlam
    have hlam_pos : 0 < lam := lt_of_le_of_lt (by positivity) hlam1
    have h1 : |u₁ / lam| ≤ Real.pi := by
      rw [abs_div, abs_of_pos hlam_pos, div_le_iff₀ hlam_pos]
      exact ((div_lt_iff₀ Real.pi_pos).mp hlam1).le.trans_eq (mul_comm _ _)
    exact mem_piBox_iff.mpr ⟨abs_le.mp h1, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  have h0_pi : (0, 0) ∈ piBox := mem_piBox_iff.mpr
    ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  have hT1 :
      Tendsto (fun lam : ℝ ↦ ndQuot v₁ v₂ L f (u₁ / lam, u₂ / lam ^ gamma)) atTop (𝓝 1) :=
    ndQuot_zero v₁ v₂ L f ▸ (continuousOn_ndQuot hF (0, 0) h0_pi).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_pt1 hpi1)
  have hT2 : Tendsto (fun lam : ℝ ↦ ndQuot v₁ v₂ L f (u₁ / lam, 0)) atTop (𝓝 1) :=
    ndQuot_zero v₁ v₂ L f ▸ (continuousOn_ndQuot hF (0, 0) h0_pi).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_pt2 hpi2)
  have hL1 : Tendsto (fun lam : ℝ ↦ L (u₁ / lam, u₂ / lam ^ gamma)) atTop (𝓝 (L (1, 0))) := by
    have hinv_lim : Tendsto (fun lam : ℝ ↦ L (u₁, u₂ / lam ^ (gamma - v₁ / v₂)))
        atTop (𝓝 (L (1, 0))) := by
      have harg : Tendsto (fun lam : ℝ ↦ (u₁, u₂ / lam ^ (gamma - v₁ / v₂)))
          atTop (𝓝 (u₁, 0)) := by
        rw [nhds_prod_eq]
        exact tendsto_const_nhds.prodMk
          ((tendsto_const_nhds (x := u₂)).div_atTop (tendsto_rpow_atTop (sub_pos.mpr hgamma)))
      have hu10 : (u₁, (0 : ℝ)) ≠ (0, 0) := fun h ↦ hu₁ (congrArg Prod.fst h)
      have hL_cont :=
        (hF.cont_L.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds hu10)).tendsto
      rw [hF.L_axis_fst hu₁] at hL_cont
      exact hL_cont.comp harg
    refine hinv_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hmu : 0 < lam ^ v₁ := Real.rpow_pos_of_pos hlam v₁
    have hne : (u₁ / lam, u₂ / lam ^ gamma) ≠ (0, 0) :=
      fun h ↦ hu₁ (div_eq_zero_iff.mp (congrArg Prod.fst h) |>.resolve_right hlam.ne')
    have hsc := hF.inv_L (lam ^ v₁) hmu (u₁ / lam, u₂ / lam ^ gamma) hne
    have hf1 : (lam ^ v₁) ^ (1 / v₁) * (u₁ / lam) = u₁ := by
      rw [← Real.rpow_mul hlam.le, mul_one_div_cancel hF.v₁_pos.ne', Real.rpow_one,
        mul_div_cancel₀ _ hlam.ne']
    have hf2 : (lam ^ v₁) ^ (1 / v₂) * (u₂ / lam ^ gamma) = u₂ / lam ^ (gamma - v₁ / v₂) := by
      rw [← Real.rpow_mul hlam.le, mul_one_div, Real.rpow_sub hlam,
        div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_div]
      ring
    rw [hf1, hf2] at hsc
    exact hsc
  have hL2 : Tendsto (fun lam : ℝ ↦ L (u₁ / lam, 0)) atTop (𝓝 (L (1, 0))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact (hF.L_axis_fst (div_ne_zero hu₁ hlam.ne')).symm
  have hW1 : Tendsto (fun lam : ℝ ↦ ndWeight v₁ v₂ L f (u₁ / lam, u₂ / lam ^ gamma))
      atTop (𝓝 (L (1, 0) * 1)) := by
    refine (hL1.mul hT1).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hne : (u₁ / lam, u₂ / lam ^ gamma) ≠ (0, 0) :=
      fun h ↦ hu₁ (div_eq_zero_iff.mp (congrArg Prod.fst h) |>.resolve_right hlam.ne')
    simp only [ndWeight_def, hne, ↓reduceIte]
  have hW2 : Tendsto (fun lam : ℝ ↦ ndWeight v₁ v₂ L f (u₁ / lam, 0))
      atTop (𝓝 (L (1, 0) * 1)) := by
    refine (hL2.mul hT2).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hne : (u₁ / lam, (0 : ℝ)) ≠ (0, 0) :=
      fun h ↦ hu₁ (div_eq_zero_iff.mp (congrArg Prod.fst h) |>.resolve_right hlam.ne')
    simp only [ndWeight_def, hne, ↓reduceIte]
  simpa using hW1.sub hW2

theorem tendsto_ndWeight_snd_fixed {v₁ v₂ : ℝ} {L f : ℝ × ℝ → ℝ}
    (hF : AssumptionFND v₁ v₂ L f) {u₁ u₂ : ℝ} (hu₂_mem : u₂ ∈ Set.Icc (-Real.pi) Real.pi)
    (hu₂ : u₂ ≠ 0) :
    Tendsto (fun lam : ℝ ↦ ndWeight v₁ v₂ L f (u₁ / lam, u₂) - ndWeight v₁ v₂ L f (0, u₂))
      atTop (𝓝 0) := by
  have harg : Tendsto (fun lam : ℝ ↦ (u₁ / lam, u₂)) atTop (𝓝 (0, u₂)) := by
    rw [nhds_prod_eq]
    exact ((tendsto_const_nhds (x := u₁)).div_atTop tendsto_id).prodMk tendsto_const_nhds
  have h0u₂_pi : (0, u₂) ∈ piBox := mem_piBox_iff.mpr
    ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, hu₂_mem⟩
  have h0u₂_ne : ((0 : ℝ), u₂) ≠ (0, 0) := fun h ↦ hu₂ (congrArg Prod.snd h)
  have hpi : ∀ᶠ lam : ℝ in atTop, (u₁ / lam, u₂) ∈ piBox := by
    filter_upwards [eventually_gt_atTop (|u₁| / Real.pi + 1)] with lam hlam
    have hlam1 : |u₁| / Real.pi < lam := lt_trans (lt_add_one _) hlam
    have hlam_pos : 0 < lam := lt_of_le_of_lt (by positivity) hlam1
    have h1 : |u₁ / lam| ≤ Real.pi := by
      rw [abs_div, abs_of_pos hlam_pos, div_le_iff₀ hlam_pos]
      exact ((div_lt_iff₀ Real.pi_pos).mp hlam1).le.trans_eq (mul_comm _ _)
    exact mem_piBox_iff.mpr ⟨abs_le.mp h1, hu₂_mem⟩
  have hL : Tendsto (fun lam : ℝ ↦ L (u₁ / lam, u₂)) atTop (𝓝 (L (0, u₂))) :=
    (hF.cont_L.continuousAt (isClosed_singleton.isOpen_compl.mem_nhds h0u₂_ne)).tendsto.comp harg
  have hT : Tendsto (fun lam : ℝ ↦ ndQuot v₁ v₂ L f (u₁ / lam, u₂)) atTop
      (𝓝 (ndQuot v₁ v₂ L f (0, u₂))) :=
    (continuousOn_ndQuot hF (0, u₂) h0u₂_pi).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg hpi)
  have hW : Tendsto (fun lam : ℝ ↦ ndWeight v₁ v₂ L f (u₁ / lam, u₂)) atTop
      (𝓝 (ndWeight v₁ v₂ L f (0, u₂))) := by
    have hlim_eq : ndWeight v₁ v₂ L f (0, u₂) = L (0, u₂) * ndQuot v₁ v₂ L f (0, u₂) := by
      simp only [ndWeight_def, h0u₂_ne, ↓reduceIte]
    rw [hlim_eq]
    refine (hL.mul hT).congr fun lam ↦ ?_
    have hne : (u₁ / lam, u₂) ≠ (0, 0) := fun h ↦ hu₂ (congrArg Prod.snd h)
    simp only [ndWeight_def, hne, ↓reduceIte]
  simpa using hW.sub (tendsto_const_nhds (x := ndWeight v₁ v₂ L f (0, u₂)))

end Papers.arxiv_2301_02015
