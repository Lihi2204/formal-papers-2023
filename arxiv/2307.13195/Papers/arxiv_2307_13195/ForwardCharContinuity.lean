module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Alleaume, Miroslav Krstic,
   "Ensembles of Hyperbolic PDEs: Stabilization by Backstepping", arXiv:2307.13195 (v1),
   https://arxiv.org/abs/2307.13195, DOI: https://doi.org/10.1109/TAC.2024.3446723. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13195.CounterCharacteristics
public import Papers.arxiv_2307_13195.ForwardCharacteristics

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuity of Forward Characteristic Curves and Integral Power Estimates

This module completes the characteristic-curve regularity theory from `arXiv:2307.13195v1`,
Section 6.2–6.3, proving joint continuity of the forward-convecting characteristic curve
$(y, x, \xi, s) \mapsto \hat{\xi}(y, x, \xi, s)$ via parametric continuity of the antiderivative
diffeomorphism and its inverse, together with the power integral estimate along $\hat{x}$ (eq.
(140) `\eqref{ineqxhat}`).

## Main declarations

* `antiderivPos_param_diff_le`: Lipschitz parameter dependence of
  $y \mapsto \int_0^u \mathrm{posExt}(v \mapsto \lambda(v, y), v)^{-1}\,dv$ on $[0, 1]$.
* `continuousOn_charCurveXiHat`: joint continuity of $(y, x, \xi, s) \mapsto
  \hat{\xi}(y, x, \xi, s)$ on $([0, 1] \times \mathcal{T}) \times \mathbb{R}$.
* `integral_charCurveXHat_pow_le`: characteristic integral power bound
  $\int_0^{s_f(y, x, \xi)} \hat{x}(y, x, \xi, s)^m\,ds \le M_\mu \frac{x^{m + 1}}{m + 1}$.

## Source correspondence

* `JOURNAL-paper-ensemble-backstepping.tex` (`arXiv:2307.13195v1`):
  - Section 6.2: `continuousOn_charCurveXiHat`.
  - Section 6.3 (eq. (140) `\eqref{ineqxhat}`): `integral_charCurveXHat_pow_le`.

## Formalization Notes

* Eq. (140) (`\eqref{ineqxhat}`, `JOURNAL-paper-ensemble-backstepping.tex`, line 991 of
  `arXiv:2307.13195v1`) states
  $\int_0^{s_f(y, x, \xi)} \hat{x}(y, s)^m\,ds \le M_\lambda \frac{x^{m+1}}{m+1}$ via the
  erroneous substitution $d\varsigma = \lambda(y, x)\,ds$. By eq. (105) (`\eqref{xiotaeq}`), the
  exact ODE is $\frac{d\hat{x}}{ds}(y, s) = \mu(\hat{x}(y, s))$, so the change of variables
  $\varsigma = \hat{x}(y, s)$ yields $d\varsigma = \mu(\hat{x}(y, s))\,ds$ and the sharp bound
  $M_\mu \frac{x^{m+1}}{m+1}$ (where $\mu(u)^{-1} \le M_\mu$ on $[0, 1]$), rather than
  $M_\lambda \frac{x^{m+1}}{m+1}$ when $\inf_{[0,1]} \mu < \inf_{[0,1]^2} \lambda$.
  Theorem `integral_charCurveXHat_pow_le` establishes this corrected $M_\mu$ bound; see
  `Papers/arxiv_2307_13195/README.md#formalization-notes`.
-/

public section

open Set MeasureTheory intervalIntegral

namespace Papers.arxiv_2307_13195

/-- Parametric difference estimate for the reciprocal-speed antiderivative
$y \mapsto \mathrm{antiderivPos}(v \mapsto \lambda(v, y), u)$. -/
theorem antiderivPos_param_diff_le {lam : ℝ → ℝ → ℝ} {L_lam : NNReal} {εl : ℝ}
    (hlam_lip : LipschitzOnWith L_lam (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2)
    (hεl : 0 < εl)
    (hεl_le : ∀ p ∈ unitIcc ×ˢ unitIcc, εl ≤ lam p.1 p.2)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ unitIcc) (hy₂ : y₂ ∈ unitIcc) (u : ℝ) :
    |antiderivPos (fun v ↦ lam v y₁) u - antiderivPos (fun v ↦ lam v y₂) u| ≤
      |u| * ((L_lam : ℝ) / εl ^ 2) * |y₁ - y₂| := by
  have hc1 : Continuous (fun v ↦ (posExt (fun w ↦ lam w y₁) v)⁻¹) :=
    (continuous_posExt (hlam_slice_cont hlam_lip.continuousOn hy₁)
      (hlam_slice_pos hlam_pos hy₁)).inv₀ fun v ↦ (posExt_pos _ v).ne'
  have hc2 : Continuous (fun v ↦ (posExt (fun w ↦ lam w y₂) v)⁻¹) :=
    (continuous_posExt (hlam_slice_cont hlam_lip.continuousOn hy₂)
      (hlam_slice_pos hlam_pos hy₂)).inv₀ fun v ↦ (posExt_pos _ v).ne'
  rw [antiderivPos_apply, antiderivPos_apply,
    ← intervalIntegral.integral_sub (hc1.intervalIntegrable (μ := volume) 0 u)
      (hc2.intervalIntegrable (μ := volume) 0 u)]
  have hpt : ∀ v ∈ Set.uIcc 0 u,
      ‖(posExt (fun w ↦ lam w y₁) v)⁻¹ - (posExt (fun w ↦ lam w y₂) v)⁻¹‖ ≤
        ((L_lam : ℝ) / εl ^ 2) * |y₁ - y₂| := by
    intro v _
    rw [Real.norm_eq_abs]
    have h1 := posExt_pos (fun w ↦ lam w y₁) v
    have h2 := posExt_pos (fun w ↦ lam w y₂) v
    have hsub_inv : (posExt (fun w ↦ lam w y₁) v)⁻¹ - (posExt (fun w ↦ lam w y₂) v)⁻¹ =
        (posExt (fun w ↦ lam w y₂) v - posExt (fun w ↦ lam w y₁) v) /
          (posExt (fun w ↦ lam w y₁) v * posExt (fun w ↦ lam w y₂) v) := by
      field_simp [h1.ne', h2.ne']
    rw [hsub_inv, abs_div, abs_of_pos (mul_pos h1 h2)]
    have hnum : |posExt (fun w ↦ lam w y₂) v - posExt (fun w ↦ lam w y₁) v| ≤
        (L_lam : ℝ) * |y₁ - y₂| := by
      rw [posExt_eq_globExt (hlam_slice_pos hlam_pos hy₂),
        posExt_eq_globExt (hlam_slice_pos hlam_pos hy₁), globExt_apply, globExt_apply]
      have hl := hlam_lip.dist_le_mul (unitProj v, y₂) ⟨unitProj_mem_unitIcc v, hy₂⟩
        (unitProj v, y₁) ⟨unitProj_mem_unitIcc v, hy₁⟩
      rw [Real.dist_eq, Prod.dist_eq, dist_self, Real.dist_eq,
        max_eq_right (abs_nonneg _), abs_sub_comm y₂ y₁] at hl
      dsimp only at hl; exact hl
    have hden : εl ^ 2 ≤ posExt (fun w ↦ lam w y₁) v * posExt (fun w ↦ lam w y₂) v := by
      rw [posExt_eq_globExt (hlam_slice_pos hlam_pos hy₁),
        posExt_eq_globExt (hlam_slice_pos hlam_pos hy₂), globExt_apply, globExt_apply]
      nlinarith [hεl_le (unitProj v, y₁) ⟨unitProj_mem_unitIcc v, hy₁⟩,
        hεl_le (unitProj v, y₂) ⟨unitProj_mem_unitIcc v, hy₂⟩]
    calc |posExt (fun w ↦ lam w y₂) v - posExt (fun w ↦ lam w y₁) v| /
          (posExt (fun w ↦ lam w y₁) v * posExt (fun w ↦ lam w y₂) v)
        ≤ ((L_lam : ℝ) * |y₁ - y₂|) / εl ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos hεl) hden
      _ = ((L_lam : ℝ) / εl ^ 2) * |y₁ - y₂| := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun v hv ↦ hpt v (Set.uIoc_subset_uIcc hv))
  rw [Real.norm_eq_abs, sub_zero] at hnorm
  linarith

/-- Joint continuity of $(y, x, \xi, s) \mapsto \hat{\xi}(y, x, \xi, s)$ on
$([0, 1] \times \mathcal{T}) \times \mathbb{R}$ (`arXiv:2307.13195v1`, Section 6.2). -/
theorem continuousOn_charCurveXiHat {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ} {L_lam L_mu : NNReal}
    (hlam_lip : LipschitzOnWith L_lam (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hmu_lip : LipschitzOnWith L_mu mu unitIcc)
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2)
    (hmu_pos : ∀ x ∈ unitIcc, 0 < mu x) :
    ContinuousOn (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ charCurveXiHat lam mu q.1.1 q.1.2.1 q.1.2.2 q.2)
      ((unitIcc ×ˢ triDomain) ×ˢ univ) := by
  obtain ⟨_, hL⟩ := lipschitzOn_charTimef hlam_lip hmu_lip hlam_pos hmu_pos
  have hlam_cont := hlam_lip.continuousOn
  obtain ⟨pmin, hpmin_mem, hpmin⟩ :=
    (isCompact_unitIcc.prod isCompact_unitIcc).exists_isMinOn
      (nonempty_unitIcc.prod nonempty_unitIcc) hlam_cont
  obtain ⟨pmax, hpmax_mem, hpmax⟩ :=
    (isCompact_unitIcc.prod isCompact_unitIcc).exists_isMaxOn
      (nonempty_unitIcc.prod nonempty_unitIcc) hlam_cont
  set εl : ℝ := lam pmin.1 pmin.2
  set Ml : ℝ := lam pmax.1 pmax.2
  have hεl : 0 < εl := hlam_pos pmin hpmin_mem
  have hεlMl : εl ≤ Ml := hpmin hpmax_mem
  have hMl : 0 < Ml := lt_of_lt_of_le hεl hεlMl
  have hb_y : ∀ y ∈ unitIcc, ∀ u : ℝ,
      εl ≤ posExt (fun v ↦ lam v y) u ∧ posExt (fun v ↦ lam v y) u ≤ Ml := by
    intro y hy u
    rw [posExt_eq_globExt (hlam_slice_pos hlam_pos hy), globExt_apply]
    have h1 := isMinOn_iff.1 hpmin (unitProj u, y) ⟨unitProj_mem_unitIcc u, hy⟩
    have h2 := isMaxOn_iff.1 hpmax (unitProj u, y) ⟨unitProj_mem_unitIcc u, hy⟩
    dsimp only at h1 h2; exact ⟨h1, h2⟩
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦ antiderivPos (fun v ↦ lam v p.1) p.2)
      (unitIcc ×ˢ univ) := by
    rw [Metric.continuousOn_iff]
    rintro ⟨y₂, u₂⟩ ⟨hy₂, _⟩ δ hδ
    dsimp only at hy₂
    set C : ℝ := εl⁻¹ + |u₂| * ((L_lam : ℝ) / εl ^ 2) + 1
    have hC : 0 < C := by positivity
    refine ⟨δ / C, div_pos hδ hC, ?_⟩
    rintro ⟨y₁, u₁⟩ ⟨hy₁, _⟩ hp_dist
    dsimp only at hy₁
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hp_dist
    rw [Real.dist_eq]
    have hpart1 : |antiderivPos (fun v ↦ lam v y₁) u₁ - antiderivPos (fun v ↦ lam v y₁) u₂| ≤
        εl⁻¹ * |u₁ - u₂| := by
      have hm := (strictMono_antiderivPos (hlam_slice_cont hlam_cont hy₁)
        (hlam_slice_pos hlam_pos hy₁)).monotone
      rcases le_total u₂ u₁ with hu | hu
      · have h1 := (antiderivPos_sub_bounds (hlam_slice_cont hlam_cont hy₁)
          (hlam_slice_pos hlam_pos hy₁) hεl (hb_y y₁ hy₁) hu).2
        rw [abs_of_nonneg (sub_nonneg.2 (hm hu)), abs_of_nonneg (sub_nonneg.2 hu)]
        exact h1
      · have h1 := (antiderivPos_sub_bounds (hlam_slice_cont hlam_cont hy₁)
          (hlam_slice_pos hlam_pos hy₁) hεl (hb_y y₁ hy₁) hu).2
        rw [abs_of_nonpos (sub_nonpos.2 (hm hu)), abs_of_nonpos (sub_nonpos.2 hu)]
        linarith
    have hpart2 := antiderivPos_param_diff_le hlam_lip hlam_pos hεl (fun _ hp ↦ hpmin hp)
      hy₁ hy₂ u₂
    have htri : |antiderivPos (fun v ↦ lam v y₁) u₁ - antiderivPos (fun v ↦ lam v y₂) u₂| ≤
        εl⁻¹ * |u₁ - u₂| + |u₂| * ((L_lam : ℝ) / εl ^ 2) * |y₁ - y₂| := by
      have hsub : antiderivPos (fun v ↦ lam v y₁) u₁ - antiderivPos (fun v ↦ lam v y₂) u₂ =
          (antiderivPos (fun v ↦ lam v y₁) u₁ - antiderivPos (fun v ↦ lam v y₁) u₂) +
          (antiderivPos (fun v ↦ lam v y₁) u₂ - antiderivPos (fun v ↦ lam v y₂) u₂) := by ring
      rw [hsub]; exact (abs_add_le _ _).trans (add_le_add hpart1 hpart2)
    have h1 := mul_le_mul_of_nonneg_left hp_dist.2.le (inv_nonneg.2 hεl.le)
    have h2 : |u₂| * ((L_lam : ℝ) / εl ^ 2) * |y₁ - y₂| ≤
        |u₂| * ((L_lam : ℝ) / εl ^ 2) * (δ / C) :=
      mul_le_mul_of_nonneg_left hp_dist.1.le (by positivity)
    have h3 : (εl⁻¹ + |u₂| * ((L_lam : ℝ) / εl ^ 2)) * (δ / C) < C * (δ / C) :=
      mul_lt_mul_of_pos_right (by dsimp [C]; linarith) (div_pos hδ hC)
    have h4 : C * (δ / C) = δ := by field_simp [hC.ne']
    linarith
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ invAntiderivPos (fun v ↦ lam v p.1) p.2)
      (unitIcc ×ˢ univ) := by
    rw [Metric.continuousOn_iff]
    rintro ⟨y₂, r₂⟩ ⟨hy₂, _⟩ δ hδ
    dsimp only at hy₂
    set u₂ := invAntiderivPos (fun v ↦ lam v y₂) r₂
    set C : ℝ := Ml * (1 + |u₂| * ((L_lam : ℝ) / εl ^ 2)) + 1
    have hC : 0 < C := by positivity
    refine ⟨δ / C, div_pos hδ hC, ?_⟩
    rintro ⟨y₁, r₁⟩ ⟨hy₁, _⟩ hp_dist
    dsimp only at hy₁
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hp_dist
    rw [Real.dist_eq]
    have h1 := abs_invAntiderivPos_sub_le (hlam_slice_cont hlam_cont hy₁)
      (hlam_slice_pos hlam_pos hy₁) hεl hεlMl (hb_y y₁ hy₁) r₁
      (antiderivPos (fun v ↦ lam v y₁) u₂)
    rw [invAntiderivPos_antiderivPos (hlam_slice_cont hlam_cont hy₁)
      (hlam_slice_pos hlam_pos hy₁)] at h1
    have hr₂_eq := antiderivPos_invAntiderivPos (hlam_slice_cont hlam_cont hy₂)
      (hlam_slice_pos hlam_pos hy₂) r₂
    have hF_diff := antiderivPos_param_diff_le hlam_lip hlam_pos hεl (fun _ hp ↦ hpmin hp)
      hy₁ hy₂ u₂
    have hr_bound : |r₁ - antiderivPos (fun v ↦ lam v y₁) u₂| ≤
        |r₁ - r₂| + |u₂| * ((L_lam : ℝ) / εl ^ 2) * |y₁ - y₂| := by
      have hsub : r₁ - antiderivPos (fun v ↦ lam v y₁) u₂ =
          (r₁ - r₂) - (antiderivPos (fun v ↦ lam v y₁) u₂ - antiderivPos (fun v ↦ lam v y₂) u₂) :=
        by linarith
      rw [hsub]; exact (abs_sub _ _).trans (add_le_add_right hF_diff _)
    have hstep : |invAntiderivPos (fun v ↦ lam v y₁) r₁ - u₂| ≤
        Ml * (1 + |u₂| * ((L_lam : ℝ) / εl ^ 2)) * (δ / C) := by
      calc |invAntiderivPos (fun v ↦ lam v y₁) r₁ - u₂|
          ≤ Ml * |r₁ - antiderivPos (fun v ↦ lam v y₁) u₂| := h1
        _ ≤ Ml * (|r₁ - r₂| + |u₂| * ((L_lam : ℝ) / εl ^ 2) * |y₁ - y₂|) :=
            mul_le_mul_of_nonneg_left hr_bound hMl.le
        _ ≤ Ml * (δ / C + |u₂| * ((L_lam : ℝ) / εl ^ 2) * (δ / C)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add hp_dist.2.le (mul_le_mul_of_nonneg_left hp_dist.1.le (by positivity)))
              hMl.le
        _ = Ml * (1 + |u₂| * ((L_lam : ℝ) / εl ^ 2)) * (δ / C) := by ring
    have hlt : Ml * (1 + |u₂| * ((L_lam : ℝ) / εl ^ 2)) * (δ / C) < C * (δ / C) :=
      mul_lt_mul_of_pos_right (by dsimp [C]; linarith) (div_pos hδ hC)
    have hcancel : C * (δ / C) = δ := by field_simp [hC.ne']
    linarith
  have hy_cont : ContinuousOn (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ q.1.1)
      ((unitIcc ×ˢ triDomain) ×ˢ univ) :=
    (continuous_fst.comp continuous_fst).continuousOn
  have hξ_cont : ContinuousOn (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ q.1.2.2)
      ((unitIcc ×ˢ triDomain) ×ˢ univ) :=
    (continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousOn
  have hsf_cont : ContinuousOn
      (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ charTimef lam mu q.1.1 q.1.2.1 q.1.2.2)
      ((unitIcc ×ˢ triDomain) ×ˢ univ) :=
    hL.continuousOn.comp continuous_fst.continuousOn fun _ hq ↦ hq.1
  have hF_comp : ContinuousOn
      (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ antiderivPos (fun v ↦ lam v q.1.1) q.1.2.2)
      ((unitIcc ×ˢ triDomain) ×ˢ univ) :=
    hF_cont.comp (hy_cont.prodMk hξ_cont) fun _ hq ↦ ⟨hq.1.1, trivial⟩
  simp only [charCurveXiHat_apply, fwdW_apply]
  exact hG_cont.comp (hy_cont.prodMk (hF_comp.add (hsf_cont.sub continuous_snd.continuousOn)))
    fun _ hq ↦ ⟨hq.1.1, trivial⟩

/-- Characteristic integral power bound (`arXiv:2307.13195v1`, eq. (140) `\eqref{ineqxhat}`):
$\int_0^{s_f(y, x, \xi)} \hat{x}(y, x, \xi, s)^m\,ds \le M_\mu \frac{x^{m + 1}}{m + 1}$, using
the exact speed $\frac{d\hat{x}}{ds} = \mu(\hat{x})$ from eq. (105) (see
`README.md#formalization-notes` on the typographical $M_\lambda$ factor in eq. (140) of
`arXiv:2307.13195v1`). -/
theorem integral_charCurveXHat_pow_le {lam : ℝ → ℝ → ℝ} {mu : ℝ → ℝ} {M_mu : ℝ}
    (hlam_cont : ContinuousOn (fun p : ℝ × ℝ ↦ lam p.1 p.2) (unitIcc ×ˢ unitIcc))
    (hlam_pos : ∀ p ∈ unitIcc ×ˢ unitIcc, 0 < lam p.1 p.2)
    (hmu_cont : ContinuousOn mu unitIcc) (hmu_pos : ∀ u ∈ unitIcc, 0 < mu u)
    (hM_mu : ∀ u ∈ unitIcc, (mu u)⁻¹ ≤ M_mu)
    {y x ξ : ℝ} (hy : y ∈ unitIcc) (hp : (x, ξ) ∈ triDomain) (m : ℕ) :
    (∫ s in (0 : ℝ)..charTimef lam mu y x ξ, charCurveXHat lam mu y x ξ s ^ m) ≤
      M_mu * (x ^ (m + 1) / (m + 1)) :=
  integral_pow_le_of_deriv hmu_cont hmu_pos hM_mu
    (charTimef_nonneg hlam_cont hlam_pos hmu_cont hmu_pos hy hp)
    (fun _ hs ↦ charCurveXHat_mem_unitIcc hlam_cont hlam_pos hmu_cont hmu_pos hy hp hs)
    (fun _ hs ↦ hasDerivAt_charCurveXHat hlam_cont hlam_pos hmu_cont hmu_pos hy hp hs)
    (charCurveXHat_charTimef hmu_cont hmu_pos y x ξ) m

end Papers.arxiv_2307_13195
