module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harvey Klyne, Rajen D. Shah, "Average
   partial effect estimation using double machine learning", arXiv:2308.09207,
   https://arxiv.org/abs/2308.09207, DOI: https://doi.org/10.1214/25-aos2563. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2308_09207.ScoreSubgaussianMGF

import Mathlib.Analysis.Convex.Deriv

/-!
# Density Ratio Bounds, Exponential Tilting, Cramér–Rao Inequality, and Score Witnesses

Formalization of the density-ratio inequality, shifted
`L^{1+δ}` moment bound, exponential tilting, Appendix B local derivative domination, Cramér–Rao
sub-Gaussian lower bound, standard Gaussian
sharpness witness, and quartic non-Lipschitz-score counterexample from Section 4.1, Section 4.2.2,
and Appendix B of Harvey Klyne and Rajen D. Shah, *Average partial effect estimation using double
machine learning* (`main_aos.tex`), re-exporting
`Papers.arxiv_2308_09207.ScoreDensityBounds` and
`Papers.arxiv_2308_09207.ScoreSubgaussianMGF`.

## Main declarations

- **Density ratios, shifted moments & exponential tilting**:
  - `exp_sub_le_div_and_div_le_exp_add_of_univariateScore`, `exp_sub_le_density_ratio`,
    `density_ratio_le_exp_add`.
  - `integrable_and_integral_add_le_of_abs_deriv_univariateScore_le`,
    `integral_add_le_of_abs_deriv_univariateScore_le`.
  - `expTiltedDensity`, `expTiltedDensity_def`, `expTiltedDensity_apply`,
    `differentiable_expTiltedDensity`, `differentiable_deriv_expTiltedDensity`,
    `expTiltedDensity_pos`, `integral_expTiltedDensity_eq_one`, `univariateScore_expTiltedDensity`,
    `abs_deriv_univariateScore_expTiltedDensity_le`.
- **Appendix B domination & Cramér–Rao bound**:
  - `exists_integrable_bound_deriv_and_deriv_deriv_sub`.
  - `one_le_sqrt_mul_of_hasSubgaussianMGF_of_univariateScore`.
- **Gaussian sharpness witness & quartic non-Lipschitz-score counterexample**:
  - `univariateScore_gaussianPDFReal_zero_one`,
    `abs_deriv_univariateScore_gaussianPDFReal_zero_one`,
    `exists_nontrivial_lipschitz_univariateScore_witness`.
  - `quarticDensity`, `quarticDensity_def`, `quarticDensity_apply`, `quarticDensity_pos`,
    `integral_quarticDensity_eq_one`, `univariateScore_quarticDensity`,
    `deriv_univariateScore_quarticDensity`,
    `not_exists_abs_deriv_univariateScore_quarticDensity_le`,
    `not_exists_hasSubgaussianMGF_univariateScore_quarticDensity`.

## Source correspondence

- `main_aos.tex`:
  - Section 4.1:
    - Exponential tilting (lines 668–671): `expTiltedDensity`,
      `differentiable_expTiltedDensity`, `differentiable_deriv_expTiltedDensity`,
      `expTiltedDensity_pos`, `integral_expTiltedDensity_eq_one`,
      `univariateScore_expTiltedDensity`, `abs_deriv_univariateScore_expTiltedDensity_le`.
    - `\label{lem:densityratiobound}`: `exp_sub_le_div_and_div_le_exp_add_of_univariateScore`,
      `exp_sub_le_density_ratio`, `density_ratio_le_exp_add`.
    - Shifted `L^{1+δ}` moment bound (lines 701–708):
      `integrable_and_integral_add_le_of_abs_deriv_univariateScore_le`,
      `integral_add_le_of_abs_deriv_univariateScore_le`.
    - Witnesses: `exists_nontrivial_lipschitz_univariateScore_witness`, `quarticDensity`,
      `not_exists_abs_deriv_univariateScore_quarticDensity_le`,
      `not_exists_hasSubgaussianMGF_univariateScore_quarticDensity`.
  - Section 4.2.2 Cramér–Rao scale bound:
    `one_le_sqrt_mul_of_hasSubgaussianMGF_of_univariateScore`.
  - Appendix B:
    `exists_integrable_bound_deriv_and_deriv_deriv_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_09207

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory Nat NNReal ProbabilityTheory Topology

private lemma integrable_of_integral_eq_one {p : ℝ → ℝ} (hint : ∫ x, p x = 1) :
    Integrable p volume := by
  by_contra h
  rw [integral_undef h] at hint
  exact zero_ne_one hint

private lemma isProbabilityMeasure_withDensity_of_pos {p : ℝ → ℝ} (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) := by
  have hint_p := integrable_of_integral_eq_one hint
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint_p (.of_forall fun x ↦ (hpos x).le), hint,
    ENNReal.ofReal_one]

private lemma integrable_withDensity_ofReal_iff {p : ℝ → ℝ} (hp : Measurable p)
    (hpos : ∀ x, 0 < p x) {g : ℝ → ℝ} :
    Integrable g (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) ↔
      Integrable (fun x ↦ g x * p x) volume := by
  rw [integrable_withDensity_iff_integrable_smul' hp.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul, mul_comm]

private lemma integral_withDensity_ofReal_eq {p : ℝ → ℝ} (hp : Measurable p)
    (hpos : ∀ x, 0 < p x) (g : ℝ → ℝ) :
    ∫ x, g x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) = ∫ x, g x * p x := by
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul, mul_comm]


section DensityRatioAndTilting

/-! ### 4. Density Ratio Bounds, Shifted Moments, Tilting, and Cramér–Rao Inequality -/

/-- **Density Ratio Bound**: for any twice-differentiable strictly positive function `p : ℝ → ℝ`
whose score satisfies `|deriv (univariateScore p) y| ≤ C` everywhere, and any `x, u : ℝ`,
`exp (u * univariateScore p x - u ^ 2 / 2 * C) ≤ p (x + u) / p x ≤
  exp (u * univariateScore p x + u ^ 2 / 2 * C)`. -/
theorem exp_sub_le_div_and_div_le_exp_add_of_univariateScore {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) (x u : ℝ) :
    Real.exp (u * univariateScore p x - u ^ 2 / 2 * C) ≤ p (x + u) / p x ∧
      p (x + u) / p x ≤ Real.exp (u * univariateScore p x + u ^ 2 / 2 * C) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set L : ℝ → ℝ := fun t ↦ Real.log (p (x + t)) - Real.log (p x) - t * univariateScore p x
  have hL_deriv : ∀ t,
      HasDerivAt L (univariateScore p (x + t) - univariateScore p x) t := fun t ↦ by
    have hshift : HasDerivAt (fun s ↦ p (x + s)) (deriv p (x + t)) t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ x + s) 1 t := (hasDerivAt_id t).const_add x
      have h1 := (hp (x + t)).hasDerivAt.comp t h0
      exact h1.congr_deriv (mul_one _)
    have hlog := hshift.log (hpos (x + t)).ne'
    have hlin : HasDerivAt (fun s ↦ s * univariateScore p x) (univariateScore p x) t := by
      simpa using (hasDerivAt_id t).mul_const (univariateScore p x)
    exact ((hlog.sub_const (Real.log (p x))).sub hlin).congr_deriv
      (by simp only [univariateScore_apply])
  have hL_lip : ∀ t, |univariateScore p (x + t) - univariateScore p x| ≤ C * |t| := fun t ↦ by
    simpa only [add_sub_cancel_left] using abs_univariateScore_sub_le hp hp' hpos hC (x + t) x
  have hquad_bound : ∀ s : ℝ, s = 1 ∨ s = -1 → 0 ≤ C * u ^ 2 / 2 + s * L u := by
    intro s hs
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    set ψ : ℝ → ℝ := fun t ↦ C * t ^ 2 / 2 + s * L t
    have hψ_deriv : ∀ t, HasDerivAt ψ
        (C * t + s * (univariateScore p (x + t) - univariateScore p x)) t := fun t ↦ by
      have hq : HasDerivAt (fun w : ℝ ↦ C * w ^ 2 / 2) (C * t) t := by
        have h1 : HasDerivAt (fun w : ℝ ↦ C * w ^ 2) (C * ((2 : ℕ) * t ^ (2 - 1) * 1)) t := by
          simpa only [id_eq, Pi.pow_apply] using ((hasDerivAt_id t).pow 2).const_mul C
        exact (h1.div_const 2).congr_deriv (by ring)
      exact hq.add ((hL_deriv t).const_mul s)
    have hψ_diff : Differentiable ℝ ψ := fun t ↦ (hψ_deriv t).differentiableAt
    have hψ0 : ψ 0 = 0 := by simp [ψ, L]
    have h_abs : ∀ t,
        |s * (univariateScore p (x + t) - univariateScore p x)| ≤ C * |t| := fun t ↦ by
      rw [abs_mul, hs_abs, one_mul]; exact hL_lip t
    rcases le_total 0 u with hu | hu
    · have hm : MonotoneOn ψ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        hψ_diff.continuous.continuousOn hψ_diff.differentiableOn fun t ht ↦ by
          rw [interior_Ici] at ht; rw [(hψ_deriv t).deriv]
          have h1 := neg_le_of_abs_le (h_abs t)
          rw [abs_of_pos ht] at h1; linarith
      exact hψ0 ▸ hm self_mem_Ici hu hu
    · have ha : AntitoneOn ψ (Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
        hψ_diff.continuous.continuousOn hψ_diff.differentiableOn fun t ht ↦ by
          rw [interior_Iic] at ht; rw [(hψ_deriv t).deriv]
          have h1 := le_of_abs_le (h_abs t)
          rw [abs_of_neg ht] at h1; linarith
      exact hψ0 ▸ ha hu self_mem_Iic hu
  have h_pos1 := hquad_bound 1 (Or.inl rfl)
  have h_neg1 := hquad_bound (-1) (Or.inr rfl)
  dsimp only [L] at h_pos1 h_neg1
  rw [← Real.log_div (hpos (x + u)).ne' (hpos x).ne'] at h_pos1 h_neg1
  have hdiv_pos : 0 < p (x + u) / p x := div_pos (hpos (x + u)) (hpos x)
  rw [← Real.exp_log hdiv_pos]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

/-- Lower density-ratio bound `exp (u * univariateScore p x - u ^ 2 / 2 * C) ≤ p (x + u) / p x`. -/
theorem exp_sub_le_density_ratio {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) (x u : ℝ) :
    Real.exp (u * univariateScore p x - u ^ 2 / 2 * C) ≤ p (x + u) / p x :=
  (exp_sub_le_div_and_div_le_exp_add_of_univariateScore hp hp' hpos hC x u).1

/-- Upper density-ratio bound `p (x + u) / p x ≤ exp (u * univariateScore p x + u ^ 2 / 2 * C)`. -/
theorem density_ratio_le_exp_add {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) (x u : ℝ) :
    p (x + u) / p x ≤ Real.exp (u * univariateScore p x + u ^ 2 / 2 * C) :=
  (exp_sub_le_div_and_div_le_exp_add_of_univariateScore hp hp' hpos hC x u).2

/-- **Shifted `L^{1+δ}` Moment Bound**: for `X` with twice-differentiable positive unit-integral
density `p` whose score is `C`-Lipschitz, `0 < δ`, `u : ℝ`, and any nonnegative measurable
`h : ℝ → ℝ` with `MemLp (h ∘ X) (ENNReal.ofReal (1 + δ)) μ`, `ω ↦ h (X ω + u)` is `μ`-integrable
and `∫ ω, h (X ω + u) ∂μ ≤ (∫ ω, h (X ω) ^ (1 + δ) ∂μ) ^ (1 / (1 + δ)) *`
`exp (3 * (δ⁻¹ + 1) * u ^ 2 * C / 2)`. -/
theorem integrable_and_integral_add_le_of_abs_deriv_univariateScore_le {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {p h : ℝ → ℝ} {C δ : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) μ)
    (hδ : 0 < δ) (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_lp : MemLp (fun ω ↦ h (X ω)) (ENNReal.ofReal (1 + δ)) μ) (u : ℝ) :
    Integrable (fun ω ↦ h (X ω + u)) μ ∧
      ∫ ω, h (X ω + u) ∂μ ≤
        (∫ ω, h (X ω) ^ (1 + δ) ∂μ) ^ (1 / (1 + δ)) *
          Real.exp (3 * (δ⁻¹ + 1) * u ^ 2 * C / 2) := by
  have hC_pos : 0 < C := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hC
  have hp_meas : Measurable p := hp.continuous.measurable
  set μ_p := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
  have _ : IsProbabilityMeasure μ_p := isProbabilityMeasure_withDensity_of_pos hpos hint
  have hh_lp_p : MemLp h (ENNReal.ofReal (1 + δ)) μ_p := by
    rw [← hX.map_eq, memLp_map_measure_iff hh_meas.aestronglyMeasurable hX.aemeasurable]
    exact hh_lp
  set p₁ : ℝ := 1 + δ
  set q₁ : ℝ := (1 + δ) / δ
  have hp₁_pos : 0 < p₁ := by dsimp [p₁]; positivity
  have hq₁_pos : 0 < q₁ := by dsimp [q₁]; positivity
  have hpq : p₁.HolderConjugate q₁ := ⟨by dsimp [p₁, q₁]; field_simp, hp₁_pos, hq₁_pos⟩
  have hsub := hasSubgaussianMGF_univariateScore_withDensity hp hp' hpos hint hC
  set W : ℝ → ℝ := fun y ↦ Real.exp (u ^ 2 * C / 2) * Real.exp ((-u) * univariateScore p y)
  have hW_nonneg : ∀ y, 0 ≤ W y := fun y ↦ by dsimp [W]; positivity
  have hW_lp : MemLp W (ENNReal.ofReal q₁) μ_p := by
    have hexp_lp := hsub.memLp_exp_mul (-u) ⟨q₁, hq₁_pos.le⟩
    rw [ENNReal.ofReal_eq_coe_nnreal hq₁_pos.le]
    exact hexp_lp.const_mul (Real.exp (u ^ 2 * C / 2))
  have hh_rpow_int : Integrable (fun y ↦ h y ^ p₁) μ_p := by
    have h1 := hh_lp_p.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp₁_pos).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp₁_pos.le] at h1
    exact h1.congr (.of_forall fun y ↦ by
      dsimp only; rw [Real.norm_of_nonneg (hh_nonneg y)])
  have hW_rpow_int : Integrable (fun y ↦ W y ^ q₁) μ_p := by
    have h1 := hW_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq₁_pos).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq₁_pos.le] at h1
    exact h1.congr (.of_forall fun y ↦ by
      dsimp only; rw [Real.norm_of_nonneg (hW_nonneg y)])
  have hhW_int : Integrable (fun y ↦ h y * W y) μ_p := by
    refine Integrable.mono' ((hh_rpow_int.div_const p₁).add (hW_rpow_int.div_const q₁))
      (hh_meas.aestronglyMeasurable.mul hW_lp.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hh_nonneg y) (hW_nonneg y))]
    dsimp only [Pi.add_apply]
    have hyoung := Real.geom_mean_le_arith_mean2_weighted
      (inv_nonneg.mpr hp₁_pos.le) (inv_nonneg.mpr hq₁_pos.le)
      (Real.rpow_nonneg (hh_nonneg y) p₁) (Real.rpow_nonneg (hW_nonneg y) q₁)
      hpq.inv_add_inv_eq_one
    rw [← Real.rpow_mul (hh_nonneg y), ← Real.rpow_mul (hW_nonneg y),
      mul_inv_cancel₀ hp₁_pos.ne', mul_inv_cancel₀ hq₁_pos.ne', Real.rpow_one, Real.rpow_one]
      at hyoung
    simpa only [div_eq_inv_mul] using hyoung
  have hshift_lin : ∫⁻ x, ENNReal.ofReal (h (x + u)) ∂μ_p ≤
      ∫⁻ y, ENNReal.ofReal (h y * W y) ∂μ_p := by
    have hl1 : ∫⁻ x, ENNReal.ofReal (h (x + u)) ∂μ_p =
        ∫⁻ x, ENNReal.ofReal (h (x + u) * p x) := by
      have hwd : ∫⁻ x, ENNReal.ofReal (h (x + u)) ∂μ_p =
          ∫⁻ x, ENNReal.ofReal (p x) * ENNReal.ofReal (h (x + u)) :=
        lintegral_withDensity_eq_lintegral_mul₀ hp_meas.ennreal_ofReal.aemeasurable
          ((hh_meas.comp (measurable_id.add_const u)).ennreal_ofReal.aemeasurable)
      rw [hwd]
      refine lintegral_congr fun x ↦ ?_
      rw [mul_comm, ENNReal.ofReal_mul (hh_nonneg _)]
    have hl2 : ∫⁻ x, ENNReal.ofReal (h (x + u) * p x) =
        ∫⁻ y, ENNReal.ofReal (h y * p (y - u)) := by
      rw [← lintegral_add_right_eq_self (fun y ↦ ENNReal.ofReal (h y * p (y - u))) u]
      exact lintegral_congr fun x ↦ by simp [add_sub_cancel_right]
    have hl3 : ∫⁻ y, ENNReal.ofReal (h y * W y) ∂μ_p =
        ∫⁻ y, ENNReal.ofReal (h y * W y * p y) := by
      have hwd : ∫⁻ y, ENNReal.ofReal (h y * W y) ∂μ_p =
          ∫⁻ y, ENNReal.ofReal (p y) * ENNReal.ofReal (h y * W y) :=
        lintegral_withDensity_eq_lintegral_mul₀ hp_meas.ennreal_ofReal.aemeasurable
          ((hh_meas.mul (continuous_const.mul
            ((continuous_const.mul (continuous_univariateScore hp hp' hpos)).rexp)).measurable
            ).ennreal_ofReal.aemeasurable)
      rw [hwd]
      refine lintegral_congr fun y ↦ ?_
      rw [mul_comm, ENNReal.ofReal_mul (mul_nonneg (hh_nonneg y) (hW_nonneg y))]
    rw [hl1, hl2, hl3]
    refine lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal ?_
    have hrat := density_ratio_le_exp_add hp hp' hpos hC y (-u)
    rw [show y + -u = y - u by ring, div_le_iff₀ (hpos y)] at hrat
    have hW_eq : Real.exp (-u * univariateScore p y + (-u) ^ 2 / 2 * C) = W y := by
      dsimp [W]; rw [← Real.exp_add]; congr 1; ring
    rw [hW_eq] at hrat
    calc h y * p (y - u) ≤ h y * (W y * p y) := mul_le_mul_of_nonneg_left hrat (hh_nonneg y)
      _ = h y * W y * p y := by ring
  have hshift_int_p : Integrable (fun x ↦ h (x + u)) μ_p := by
    refine ⟨(hh_meas.comp (measurable_id.add_const u)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ hh_nonneg (x + u))]
    exact hshift_lin.trans_lt (by
      rw [← ofReal_integral_eq_lintegral_ofReal hhW_int
        (.of_forall fun y ↦ mul_nonneg (hh_nonneg y) (hW_nonneg y))]
      exact ENNReal.ofReal_lt_top)
  have hshift_le_p : ∫ x, h (x + u) ∂μ_p ≤
      (∫ x, h x ^ p₁ ∂μ_p) ^ (1 / p₁) * Real.exp (3 * (δ⁻¹ + 1) * u ^ 2 * C / 2) := by
    have hle1 : ∫ x, h (x + u) ∂μ_p ≤ ∫ y, h y * W y ∂μ_p := by
      rw [← ofReal_integral_eq_lintegral_ofReal hshift_int_p
        (.of_forall fun x ↦ hh_nonneg (x + u)),
        ← ofReal_integral_eq_lintegral_ofReal hhW_int
        (.of_forall fun y ↦ mul_nonneg (hh_nonneg y) (hW_nonneg y))] at hshift_lin
      exact (ENNReal.ofReal_le_ofReal_iff
        (integral_nonneg fun y ↦ mul_nonneg (hh_nonneg y) (hW_nonneg y))).mp hshift_lin
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (.of_forall hh_nonneg) (.of_forall hW_nonneg) hh_lp_p hW_lp
    have hW_bound : (∫ y, W y ^ q₁ ∂μ_p) ^ (1 / q₁) ≤
        Real.exp (3 * (δ⁻¹ + 1) * u ^ 2 * C / 2) := by
      have hWq_eq : (fun y ↦ W y ^ q₁) = fun y ↦
          Real.exp (q₁ * (u ^ 2 * C / 2)) * Real.exp ((q₁ * (-u)) * univariateScore p y) := by
        ext y; dsimp [W]
        rw [Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le,
          ← Real.exp_mul, ← Real.exp_mul, mul_comm _ q₁, mul_comm (-u * univariateScore p y) q₁,
          ← mul_assoc]
      have hmgf_le := hsub.mgf_le (q₁ * (-u))
      simp only [mgf] at hmgf_le
      have hint_Wq : ∫ y, W y ^ q₁ ∂μ_p ≤
          Real.exp (q₁ * (u ^ 2 * C / 2) + 2 * C * (q₁ * (-u)) ^ 2 / 2) := by
        rw [hWq_eq, integral_const_mul, Real.exp_add]
        exact mul_le_mul_of_nonneg_left hmgf_le (Real.exp_pos _).le
      calc (∫ y, W y ^ q₁ ∂μ_p) ^ (1 / q₁)
          ≤ (Real.exp (q₁ * (u ^ 2 * C / 2) + 2 * C * (q₁ * (-u)) ^ 2 / 2)) ^ (1 / q₁) :=
            Real.rpow_le_rpow (integral_nonneg fun y ↦ Real.rpow_nonneg (hW_nonneg y) q₁)
              hint_Wq (by positivity)
        _ = Real.exp ((1 / 2 + q₁) * u ^ 2 * C) := by
            rw [← Real.exp_mul]; congr 1
            have hq_alg : (q₁ * (u ^ 2 * C / 2) + 2 * C * (q₁ * (-u)) ^ 2 / 2) * (1 / q₁) =
                (1 / 2 + q₁) * u ^ 2 * C := by
              field_simp [hq₁_pos.ne']
            exact hq_alg
        _ ≤ Real.exp (3 * (δ⁻¹ + 1) * u ^ 2 * C / 2) := by
            refine Real.exp_le_exp.mpr ?_
            have hq_le : 1 / 2 + q₁ ≤ 3 * (δ⁻¹ + 1) / 2 := by
              have hq_eq : 1 / 2 + q₁ = (3 + 2 * δ⁻¹) / 2 := by
                dsimp [q₁]; field_simp [hδ.ne']; ring
              have hr_eq : 3 * (δ⁻¹ + 1) / 2 = (3 + 3 * δ⁻¹) / 2 := by ring
              have hd_inv : 0 < δ⁻¹ := inv_pos.mpr hδ
              linarith
            calc (1 / 2 + q₁) * u ^ 2 * C
                = (1 / 2 + q₁) * (u ^ 2 * C) := by ring
              _ ≤ (3 * (δ⁻¹ + 1) / 2) * (u ^ 2 * C) :=
                  mul_le_mul_of_nonneg_right hq_le (by positivity)
              _ = 3 * (δ⁻¹ + 1) * u ^ 2 * C / 2 := by ring
    exact hle1.trans (hholder.trans (mul_le_mul_of_nonneg_left hW_bound
      (Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hh_nonneg x) p₁) _)))
  have hshift_int_μ : Integrable (fun ω ↦ h (X ω + u)) μ := by
    rw [← hX.map_eq] at hshift_int_p
    exact (integrable_map_measure (hh_meas.comp (measurable_id.add_const u)).aestronglyMeasurable
      hX.aemeasurable).mp hshift_int_p
  refine ⟨hshift_int_μ, ?_⟩
  have heq_lhs : ∫ ω, h (X ω + u) ∂μ = ∫ x, h (x + u) ∂μ_p := by
    rw [← hX.map_eq, integral_map (f := fun x ↦ h (x + u)) hX.aemeasurable
      (hh_meas.comp (measurable_id.add_const u)).aestronglyMeasurable]
  have heq_rhs : ∫ ω, h (X ω) ^ p₁ ∂μ = ∫ x, h x ^ p₁ ∂μ_p := by
    rw [← hX.map_eq, integral_map (f := fun x ↦ h x ^ p₁) hX.aemeasurable
      (hh_meas.pow_const p₁).aestronglyMeasurable]
  rw [heq_lhs, heq_rhs]
  exact hshift_le_p

/-- Expectation-bound projection of
`integrable_and_integral_add_le_of_abs_deriv_univariateScore_le`. -/
theorem integral_add_le_of_abs_deriv_univariateScore_le {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {p h : ℝ → ℝ} {C δ : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) μ)
    (hδ : 0 < δ) (hh_meas : Measurable h) (hh_nonneg : ∀ x, 0 ≤ h x)
    (hh_lp : MemLp (fun ω ↦ h (X ω)) (ENNReal.ofReal (1 + δ)) μ) (u : ℝ) :
    ∫ ω, h (X ω + u) ∂μ ≤
      (∫ ω, h (X ω) ^ (1 + δ) ∂μ) ^ (1 / (1 + δ)) *
        Real.exp (3 * (δ⁻¹ + 1) * u ^ 2 * C / 2) :=
  (integrable_and_integral_add_le_of_abs_deriv_univariateScore_le
    hp hp' hpos hint hC hX hδ hh_meas hh_nonneg hh_lp u).2

/-- Exponentially tilted univariate density
`p_ϑ(x) = exp (s x * ϑ) * p₀ x / ∫ y, exp (s y * ϑ) * p₀ y`. -/
noncomputable def expTiltedDensity (p₀ s : ℝ → ℝ) (ϑ x : ℝ) : ℝ :=
  Real.exp (s x * ϑ) * p₀ x / ∫ y, Real.exp (s y * ϑ) * p₀ y

/-- Definitional unfolding of `expTiltedDensity`. -/
theorem expTiltedDensity_def (p₀ s : ℝ → ℝ) (ϑ : ℝ) :
    expTiltedDensity p₀ s ϑ =
      fun x ↦ Real.exp (s x * ϑ) * p₀ x / ∫ y, Real.exp (s y * ϑ) * p₀ y := by
  rfl

/-- Pointwise evaluation of `expTiltedDensity`. -/
@[simp, grind =]
theorem expTiltedDensity_apply (p₀ s : ℝ → ℝ) (ϑ x : ℝ) :
    expTiltedDensity p₀ s ϑ x =
      Real.exp (s x * ϑ) * p₀ x / ∫ y, Real.exp (s y * ϑ) * p₀ y := by
  rfl

private lemma integral_exp_mul_pos {p₀ s : ℝ → ℝ} {ϑ : ℝ} (hpos₀ : ∀ x, 0 < p₀ x)
    (hint : Integrable (fun y ↦ Real.exp (s y * ϑ) * p₀ y) volume) :
    0 < ∫ y, Real.exp (s y * ϑ) * p₀ y := by
  rw [integral_pos_iff_support_of_nonneg
    (fun y ↦ mul_nonneg (Real.exp_pos _).le (hpos₀ y).le) hint]
  have hsupp : Function.support (fun y ↦ Real.exp (s y * ϑ) * p₀ y) = univ := by
    ext y; simp [(Real.exp_pos _).ne', (hpos₀ y).ne']
  rw [hsupp, Real.volume_univ]
  exact ENNReal.top_ne_zero.bot_lt

/-- Differentiability of `expTiltedDensity p₀ s ϑ` when `p₀` and `s` are differentiable. -/
theorem differentiable_expTiltedDensity {p₀ s : ℝ → ℝ} (hp₀ : Differentiable ℝ p₀)
    (hs : Differentiable ℝ s) (ϑ : ℝ) :
    Differentiable ℝ (expTiltedDensity p₀ s ϑ) := by
  rw [expTiltedDensity_def]
  exact (((hs.mul_const ϑ).exp).mul hp₀).div_const _

/-- Differentiability of `deriv (expTiltedDensity p₀ s ϑ)` when `p₀` and `s` are twice
differentiable. -/
theorem differentiable_deriv_expTiltedDensity {p₀ s : ℝ → ℝ} (hp₀ : Differentiable ℝ p₀)
    (hp₀' : Differentiable ℝ (deriv p₀)) (hs : Differentiable ℝ s)
    (hs' : Differentiable ℝ (deriv s)) (ϑ : ℝ) :
    Differentiable ℝ (deriv (expTiltedDensity p₀ s ϑ)) := by
  have hd : deriv (expTiltedDensity p₀ s ϑ) = fun x ↦
      (Real.exp (s x * ϑ) * (deriv s x * ϑ * p₀ x + deriv p₀ x)) /
        ∫ y, Real.exp (s y * ϑ) * p₀ y := by
    ext x
    have h1 : HasDerivAt (fun z ↦ Real.exp (s z * ϑ))
        (Real.exp (s x * ϑ) * (deriv s x * ϑ)) x :=
      ((hs x).hasDerivAt.mul_const ϑ).exp
    have h2 := (h1.fun_mul (hp₀ x).hasDerivAt).div_const (∫ y, Real.exp (s y * ϑ) * p₀ y)
    rw [expTiltedDensity_def, h2.deriv]
    ring
  rw [hd]
  exact ((((hs.mul_const ϑ).exp).mul ((hs'.mul_const ϑ).mul hp₀ |>.add hp₀'))).div_const _

/-- Strict positivity of `expTiltedDensity p₀ s ϑ` when `p₀ > 0` and the tilting integral is
finite. -/
theorem expTiltedDensity_pos {p₀ s : ℝ → ℝ} {ϑ : ℝ} (hpos₀ : ∀ x, 0 < p₀ x)
    (hint : Integrable (fun y ↦ Real.exp (s y * ϑ) * p₀ y) volume) (x : ℝ) :
    0 < expTiltedDensity p₀ s ϑ x := by
  rw [expTiltedDensity_apply]
  exact div_pos (mul_pos (Real.exp_pos _) (hpos₀ x)) (integral_exp_mul_pos hpos₀ hint)

/-- Unit normalization `∫ x, expTiltedDensity p₀ s ϑ x = 1` when `p₀ > 0` and the tilting integral
is finite. -/
theorem integral_expTiltedDensity_eq_one {p₀ s : ℝ → ℝ} {ϑ : ℝ} (hpos₀ : ∀ x, 0 < p₀ x)
    (hint : Integrable (fun y ↦ Real.exp (s y * ϑ) * p₀ y) volume) :
    ∫ x, expTiltedDensity p₀ s ϑ x = 1 := by
  have hZ := integral_exp_mul_pos hpos₀ hint
  simp only [expTiltedDensity_apply]
  rw [integral_div, div_self hZ.ne']

/-- Score shift under exponential tilting:
`univariateScore (expTiltedDensity p₀ s ϑ) x = univariateScore p₀ x + ϑ * deriv s x`. -/
theorem univariateScore_expTiltedDensity {p₀ s : ℝ → ℝ} {ϑ : ℝ} (hp₀ : Differentiable ℝ p₀)
    (hpos₀ : ∀ x, 0 < p₀ x) (hs : Differentiable ℝ s)
    (hint : Integrable (fun y ↦ Real.exp (s y * ϑ) * p₀ y) volume) (x : ℝ) :
    univariateScore (expTiltedDensity p₀ s ϑ) x = univariateScore p₀ x + ϑ * deriv s x := by
  have hZ_ne : (∫ y, Real.exp (s y * ϑ) * p₀ y) ≠ 0 := (integral_exp_mul_pos hpos₀ hint).ne'
  have h1 : HasDerivAt (fun z ↦ Real.exp (s z * ϑ))
      (Real.exp (s x * ϑ) * (deriv s x * ϑ)) x :=
    ((hs x).hasDerivAt.mul_const ϑ).exp
  have h2 := (h1.fun_mul (hp₀ x).hasDerivAt).div_const (∫ y, Real.exp (s y * ϑ) * p₀ y)
  rw [univariateScore_apply, expTiltedDensity_def, h2.deriv, univariateScore_apply]
  have hexp_ne : Real.exp (s x * ϑ) ≠ 0 := (Real.exp_pos _).ne'
  have hp_ne : p₀ x ≠ 0 := (hpos₀ x).ne'
  have hZ_comm : ∫ y, Real.exp (s y * ϑ) * p₀ y = ∫ y, Real.exp (ϑ * s y) * p₀ y := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only; rw [mul_comm (s y) ϑ]
  have hZ_comm_ne : (∫ y, Real.exp (ϑ * s y) * p₀ y) ≠ 0 := hZ_comm ▸ hZ_ne
  rw [hZ_comm]
  field_simp [hZ_comm_ne, hexp_ne, hp_ne]
  ring

/-- Preservation of Lipschitz score under exponential tilting: if `p₀` has `C₀`-Lipschitz score
and `|deriv (deriv s) x| ≤ C_s` everywhere, then `expTiltedDensity p₀ s ϑ` has
`(C₀ + |ϑ| * C_s)`-Lipschitz score. -/
theorem abs_deriv_univariateScore_expTiltedDensity_le {p₀ s : ℝ → ℝ} {C₀ C_s ϑ : ℝ}
    (hp₀ : Differentiable ℝ p₀) (hp₀' : Differentiable ℝ (deriv p₀)) (hpos₀ : ∀ x, 0 < p₀ x)
    (hC₀ : ∀ x, |deriv (univariateScore p₀) x| ≤ C₀)
    (hs : Differentiable ℝ s) (hs' : Differentiable ℝ (deriv s))
    (hCs : ∀ x, |deriv (deriv s) x| ≤ C_s)
    (hint : Integrable (fun y ↦ Real.exp (s y * ϑ) * p₀ y) volume) (x : ℝ) :
    |deriv (univariateScore (expTiltedDensity p₀ s ϑ)) x| ≤ C₀ + |ϑ| * C_s := by
  have hfn : univariateScore (expTiltedDensity p₀ s ϑ) =
      fun z ↦ univariateScore p₀ z + ϑ * deriv s z :=
    funext (univariateScore_expTiltedDensity hp₀ hpos₀ hs hint)
  have hd : HasDerivAt (fun z ↦ univariateScore p₀ z + ϑ * deriv s z)
      (deriv (univariateScore p₀) x + ϑ * deriv (deriv s) x) x :=
    (differentiable_univariateScore hp₀ hp₀' hpos₀ x).hasDerivAt.add
      ((hs' x).hasDerivAt.const_mul ϑ)
  rw [hfn, hd.deriv]
  calc |deriv (univariateScore p₀) x + ϑ * deriv (deriv s) x|
      ≤ |deriv (univariateScore p₀) x| + |ϑ * deriv (deriv s) x| := abs_add_le _ _
    _ = |deriv (univariateScore p₀) x| + |ϑ| * |deriv (deriv s) x| := by rw [abs_mul]
    _ ≤ C₀ + |ϑ| * C_s := add_le_add (hC₀ x) (mul_le_mul_of_nonneg_left (hCs x) (abs_nonneg ϑ))

/-- **Local Integrable Domination of Translated Density Derivatives**: for any twice-differentiable
positive unit-integral density `p` with `C`-Lipschitz score and any `t₀ : ℝ`, there exists
`g : ℝ → ℝ` integrable on `ℝ` dominating both `|deriv p (x - t)|` and `|deriv (deriv p) (x - t)|`
uniformly for all `t ∈ [t₀ - 1, t₀ + 1]` and `x : ℝ`. -/
theorem exists_integrable_bound_deriv_and_deriv_deriv_sub {p : ℝ → ℝ} {C : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hC : ∀ x, |deriv (univariateScore p) x| ≤ C) (t₀ : ℝ) :
    ∃ g : ℝ → ℝ, Integrable g volume ∧
      ∀ x : ℝ, ∀ t ∈ Icc (t₀ - 1) (t₀ + 1),
        |deriv p (x - t)| ≤ g x ∧ |deriv (deriv p) (x - t)| ≤ g x := by
  have hC_pos : 0 < C := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hC
  have hp_meas : Measurable p := hp.continuous.measurable
  have hsub := hasSubgaussianMGF_univariateScore_withDensity hp hp' hpos hint hC
  set g₀ : ℝ → ℝ := fun y ↦
    3 * Real.exp (3 * C / 2) * Real.exp (2 * |univariateScore p y|) * p y
  have hg₀_int : Integrable g₀ volume := by
    have hpos2 := (integrable_withDensity_ofReal_iff hp_meas hpos).mp (hsub.integrable_exp_mul 2)
    have hneg2 := (integrable_withDensity_ofReal_iff hp_meas hpos).mp (hsub.integrable_exp_mul (-2))
    have habs2 : Integrable (fun y ↦ Real.exp (2 * |univariateScore p y|) * p y) volume := by
      refine Integrable.mono' (hpos2.add hneg2)
        ((((continuous_const.mul (continuous_univariateScore hp hp' hpos).abs).rexp).mul
          hp.continuous).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (hpos y))]
      dsimp only [Pi.add_apply]
      rcases le_total 0 (univariateScore p y) with hy | hy
      · rw [abs_of_nonneg hy]
        linarith [mul_pos (Real.exp_pos ((-2) * univariateScore p y)) (hpos y)]
      · rw [abs_of_nonpos hy, show 2 * -univariateScore p y = (-2) * univariateScore p y by ring]
        linarith [mul_pos (Real.exp_pos (2 * univariateScore p y)) (hpos y)]
    simpa only [g₀, mul_assoc] using habs2.const_mul (3 * Real.exp (3 * C / 2))
  refine ⟨fun x ↦ g₀ (x - t₀), hg₀_int.comp_sub_right t₀, fun x t ht ↦ ?_⟩
  set u : ℝ := t₀ - t
  have hu_abs : |u| ≤ 1 := by rw [abs_le]; constructor <;> dsimp [u] <;> linarith [ht.1, ht.2]
  have hx_eq : x - t = (x - t₀) + u := by dsimp [u]; ring
  set r : ℝ := |univariateScore p (x - t₀)|
  have hr0 : 0 ≤ r := abs_nonneg _
  set z : ℝ := C + r
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz_le_exp : z ≤ Real.exp z := (lt_add_one z).le.trans (Real.add_one_le_exp z)
  have hz2_le_exp : z ^ 2 ≤ 2 * Real.exp z := by
    have hsum := Real.sum_le_exp_of_nonneg hz0 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      zero_add, Nat.cast_one, div_one] at hsum
    linarith
  have hrho_xt : |univariateScore p (x - t)| ≤ z := by
    have hdiff := abs_univariateScore_sub_le hp hp' hpos hC (x - t) (x - t₀)
    rw [show (x - t) - (x - t₀) = u by dsimp [u]; ring] at hdiff
    have htri : |univariateScore p (x - t)| ≤
        |univariateScore p (x - t) - univariateScore p (x - t₀)| + r := by
      dsimp [r]
      simpa using abs_add_le (univariateScore p (x - t) - univariateScore p (x - t₀))
        (univariateScore p (x - t₀))
    have hCu : C * |u| ≤ C := mul_le_of_le_one_right hC_pos.le hu_abs
    dsimp [z]; linarith
  have hp_xt : p (x - t) ≤ Real.exp (r + C / 2) * p (x - t₀) := by
    have hrat := density_ratio_le_exp_add hp hp' hpos hC (x - t₀) u
    rw [← hx_eq, div_le_iff₀ (hpos (x - t₀))] at hrat
    refine hrat.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hpos (x - t₀)).le)
    have h1 : u * univariateScore p (x - t₀) ≤ |u| * r := by
      simpa only [abs_mul] using le_abs_self (u * univariateScore p (x - t₀))
    have h2 : |u| * r ≤ r := mul_le_of_le_one_left hr0 hu_abs
    have h3 : u ^ 2 ≤ 1 := by rw [ ← sq_abs]; nlinarith [abs_nonneg u]
    nlinarith
  have hg_eq : 3 * Real.exp z * (Real.exp (r + C / 2) * p (x - t₀)) = g₀ (x - t₀) := by
    dsimp only [g₀, z, r]
    have h1 : Real.exp (C + |univariateScore p (x - t₀)|) *
        Real.exp (|univariateScore p (x - t₀)| + C / 2) =
        Real.exp (3 * C / 2) * Real.exp (2 * |univariateScore p (x - t₀)|) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc 3 * Real.exp (C + |univariateScore p (x - t₀)|) *
          (Real.exp (|univariateScore p (x - t₀)| + C / 2) * p (x - t₀))
        = 3 * (Real.exp (C + |univariateScore p (x - t₀)|) *
            Real.exp (|univariateScore p (x - t₀)| + C / 2)) * p (x - t₀) := by ring
      _ = 3 * Real.exp (3 * C / 2) * Real.exp (2 * |univariateScore p (x - t₀)|) *
            p (x - t₀) := by rw [h1]; ring
  constructor
  · have hdp : |deriv p (x - t)| = |univariateScore p (x - t)| * p (x - t) := by
      have h1 : deriv p (x - t) = univariateScore p (x - t) * p (x - t) := by
        rw [univariateScore_apply, div_mul_cancel₀ _ (hpos _).ne']
      rw [h1, abs_mul, abs_of_pos (hpos _)]
    change |deriv p (x - t)| ≤ g₀ (x - t₀)
    rw [hdp, ← hg_eq]
    calc |univariateScore p (x - t)| * p (x - t)
        ≤ z * (Real.exp (r + C / 2) * p (x - t₀)) :=
          mul_le_mul hrho_xt hp_xt (hpos _).le hz0
      _ ≤ (3 * Real.exp z) * (Real.exp (r + C / 2) * p (x - t₀)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.exp_pos _).le (hpos _).le)
          linarith [Real.exp_pos z]
  · change |deriv (deriv p) (x - t)| ≤ g₀ (x - t₀)
    rw [deriv_deriv_eq_univariateScore hp hp' hpos (x - t), abs_mul, abs_of_pos (hpos _), ← hg_eq]
    have hcoef : |deriv (univariateScore p) (x - t) + (univariateScore p (x - t)) ^ 2| ≤
        3 * Real.exp z := by
      have h1 : |deriv (univariateScore p) (x - t) + (univariateScore p (x - t)) ^ 2| ≤
          C + (univariateScore p (x - t)) ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (sq_nonneg (univariateScore p (x - t)))]
        linarith [hC (x - t)]
      have h2 : (univariateScore p (x - t)) ^ 2 ≤ z ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrho_xt 2
      have hC_le_z : C ≤ z := by dsimp [z]; linarith
      linarith
    exact mul_le_mul hcoef hp_xt (hpos _).le (by positivity)

/-- **Cramér–Rao Sub-Gaussian Lower Bound**: if `X` has density `p` (twice differentiable, positive,
unit integral, `C_ρ`-Lipschitz score) and `HasSubgaussianMGF X ⟨C_ε ^ 2, sq_nonneg C_ε⟩ μ` with
`0 ≤ C_ε`, then `1 ≤ Real.sqrt C_ρ * C_ε`. -/
theorem one_le_sqrt_mul_of_hasSubgaussianMGF_of_univariateScore {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {p : ℝ → ℝ} {C_ρ C_ε : ℝ}
    (hp : Differentiable ℝ p) (hp' : Differentiable ℝ (deriv p)) (hpos : ∀ x, 0 < p x)
    (hint : ∫ x, p x = 1) (hCρ : ∀ x, |deriv (univariateScore p) x| ≤ C_ρ)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) μ)
    (hsub : HasSubgaussianMGF X ⟨C_ε ^ 2, sq_nonneg C_ε⟩ μ) (hCε : 0 ≤ C_ε) :
    1 ≤ Real.sqrt C_ρ * C_ε := by
  have hCρ_pos : 0 < C_ρ := pos_of_abs_deriv_univariateScore_le hp hp' hpos hint hCρ
  have hp_meas : Measurable p := hp.continuous.measurable
  set μ_p := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
  have _ : IsProbabilityMeasure μ_p := isProbabilityMeasure_withDensity_of_pos hpos hint
  have hsub_p : HasSubgaussianMGF id ⟨C_ε ^ 2, sq_nonneg C_ε⟩ μ_p := by
    rw [← hX.map_eq]
    exact (HasSubgaussianMGF.id_map_iff hX.aemeasurable).mpr hsub
  have hx_lp : MemLp id (ENNReal.ofReal 2) μ_p := by
    rw [ENNReal.ofReal_ofNat]; exact hsub_p.memLp 2
  have hsq_x_le : ∫ x, x ^ 2 ∂μ_p ≤ C_ε ^ 2 := by
    change ∫ x, (id x) ^ 2 ∂μ_p ≤ (⟨C_ε ^ 2, sq_nonneg C_ε⟩ : ℝ≥0)
    exact hasSubgaussianMGF_integral_sq_le hsub_p
  have hsub_rho := hasSubgaussianMGF_univariateScore_withDensity hp hp' hpos hint hCρ
  have hrho_lp : MemLp (univariateScore p) (ENNReal.ofReal 2) μ_p := by
    rw [ENNReal.ofReal_ofNat]; exact hsub_rho.memLp 2
  have hsq_rho_le : ∫ x, (univariateScore p x) ^ 2 ∂μ_p ≤ C_ρ := by
    rw [integral_withDensity_ofReal_eq hp_meas hpos]
    simpa using integral_univariateScore_pow_two_mul_mul_le hp hp' hpos hint hCρ 1
  have hint_xp : Integrable (fun x ↦ x * p x) volume :=
    (integrable_withDensity_ofReal_iff hp_meas hpos).mp hsub_p.integrable
  have hint_x2p : Integrable (fun x ↦ x ^ 2 * p x) volume :=
    (integrable_withDensity_ofReal_iff hp_meas hpos).mp (hsub_p.memLp 2).integrable_sq
  have hint_r2p : Integrable (fun x ↦ (univariateScore p x) ^ 2 * p x) volume := by
    simpa using integrable_univariateScore_pow_two_mul_mul hp hp' hpos hint hCρ 1
  have hint_xdp : Integrable (fun x ↦ x * deriv p x) volume := by
    refine Integrable.mono' (hint_x2p.add hint_r2p)
      ((continuous_id.mul hp'.continuous).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    have hdp : deriv p x = univariateScore p x * p x := by
      rw [univariateScore_apply, div_mul_cancel₀ _ (hpos x).ne']
    rw [hdp, Real.norm_eq_abs, ← mul_assoc, abs_mul, abs_of_pos (hpos x)]
    have hab : |x * univariateScore p x| ≤ x ^ 2 + (univariateScore p x) ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|x| - |univariateScore p x|), sq_abs x, sq_abs (univariateScore p x)]
    calc |x * univariateScore p x| * p x
        ≤ (x ^ 2 + (univariateScore p x) ^ 2) * p x := mul_le_mul_of_nonneg_right hab (hpos x).le
      _ = x ^ 2 * p x + (univariateScore p x) ^ 2 * p x := by ring
  have hibp : ∫ x, x * univariateScore p x ∂μ_p = -1 := by
    rw [integral_withDensity_ofReal_eq hp_meas hpos]
    have heq : (fun x ↦ x * univariateScore p x * p x) = fun x ↦ x * deriv p x := funext fun x ↦ by
      rw [mul_assoc, univariateScore_apply, div_mul_cancel₀ _ (hpos x).ne']
    rw [heq]
    have hderiv_xp : ∀ x, HasDerivAt (fun y ↦ y * p y) (p x + x * deriv p x) x := fun x ↦ by
      exact ((hasDerivAt_id x).fun_mul (hp x).hasDerivAt).congr_deriv (by simp)
    have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv_xp
      ((integrable_of_integral_eq_one hint).add hint_xdp) hint_xp
    rw [integral_add (integrable_of_integral_eq_one hint) hint_xdp, hint] at hzero
    linarith
  have hpq2 : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, zero_lt_two, zero_lt_two⟩
  have hcs := integral_mul_norm_le_Lp_mul_Lq hpq2 hx_lp hrho_lp
  have h1_le : (1 : ℝ) ≤ ∫ x, ‖id x‖ * ‖univariateScore p x‖ ∂μ_p := by
    calc (1 : ℝ) = |-1| := by norm_num
      _ = |∫ x, x * univariateScore p x ∂μ_p| := by rw [hibp]
      _ ≤ ∫ x, |x * univariateScore p x| ∂μ_p := abs_integral_le_integral_abs
      _ = ∫ x, ‖id x‖ * ‖univariateScore p x‖ ∂μ_p :=
          integral_congr_ae (.of_forall fun x ↦ by
            simp only [id_eq, Real.norm_eq_abs, abs_mul])
  have hx_norm_sq : (fun x : ℝ ↦ ‖id x‖ ^ (2 : ℝ)) = fun x ↦ x ^ 2 := funext fun x ↦ by
    rw [id_eq, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hr_norm_sq : (fun x : ℝ ↦ ‖univariateScore p x‖ ^ (2 : ℝ)) =
      fun x ↦ (univariateScore p x) ^ 2 := funext fun x ↦ by
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  rw [hx_norm_sq, hr_norm_sq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hcs
  calc (1 : ℝ) ≤ Real.sqrt (∫ x, x ^ 2 ∂μ_p) * Real.sqrt (∫ x, (univariateScore p x) ^ 2 ∂μ_p) :=
        h1_le.trans hcs
    _ ≤ Real.sqrt (C_ε ^ 2) * Real.sqrt C_ρ :=
        mul_le_mul (Real.sqrt_le_sqrt hsq_x_le) (Real.sqrt_le_sqrt hsq_rho_le)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt C_ρ * C_ε := by rw [Real.sqrt_sq hCε, mul_comm]

end DensityRatioAndTilting

/-! ### 5. Standard Gaussian Sharpness Witness and Quartic Non-Lipschitz Counterexample -/

section Witnesses

private lemma hasDerivAt_gaussianPDFReal_zero_one (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have heq : gaussianPDFReal 0 1 =
      fun y ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)) := by
    ext y
    simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, neg_div]
  rw [heq]
  have hq : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-x) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2 / 2)) (-((2 : ℕ) * x ^ (2 - 1) * 1 / 2)) x := by
      have h0 := (((hasDerivAt_id x).pow 2).div_const 2).neg
      exact h0
    exact h1.congr_deriv (by ring)
  exact (hq.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by ring)

/-- Univariate score of the standard Gaussian density `gaussianPDFReal 0 1`:
`univariateScore (gaussianPDFReal 0 1) x = -x`. -/
theorem univariateScore_gaussianPDFReal_zero_one (x : ℝ) :
    univariateScore (gaussianPDFReal 0 1) x = -x := by
  rw [univariateScore_apply, (hasDerivAt_gaussianPDFReal_zero_one x).deriv,
    mul_div_cancel_right₀ _ (gaussianPDFReal_pos 0 1 x one_ne_zero).ne']

/-- Exact constant score-derivative modulus `|deriv (univariateScore (gaussianPDFReal 0 1)) x| = 1`
for the standard Gaussian density (`C = 1`). -/
theorem abs_deriv_univariateScore_gaussianPDFReal_zero_one (x : ℝ) :
    |deriv (univariateScore (gaussianPDFReal 0 1)) x| = 1 := by
  rw [show univariateScore (gaussianPDFReal 0 1) = fun y ↦ -y from
    funext univariateScore_gaussianPDFReal_zero_one, (hasDerivAt_neg x).deriv, abs_neg, abs_one]

/-- Positive sharpness witness for Lipschitz-score sub-Gaussianity and Cramér–Rao equality: the
standard Gaussian density `gaussianPDFReal 0 1` satisfies all regularity and `C = 1`-Lipschitz-score
hypotheses, is symmetric, attains equality `√1 * 1 = 1` in the Cramér–Rao sub-Gaussian bound, and
achieves the sharp symmetric variance proxy `C = 1` (no `c < 1` bounds its score MGF). -/
theorem exists_nontrivial_lipschitz_univariateScore_witness :
    Differentiable ℝ (gaussianPDFReal 0 1) ∧
      Differentiable ℝ (deriv (gaussianPDFReal 0 1)) ∧
      (∀ x, 0 < gaussianPDFReal 0 1 x) ∧
      (∫ x, gaussianPDFReal 0 1 x = 1) ∧
      (∀ x, gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x) ∧
      (∀ x, |deriv (univariateScore (gaussianPDFReal 0 1)) x| ≤ 1) ∧
      HasSubgaussianMGF (univariateScore (gaussianPDFReal 0 1)) 1 (gaussianReal 0 1) ∧
      Real.sqrt 1 * 1 = 1 ∧
      ¬ ∃ c : ℝ≥0, c < 1 ∧
        HasSubgaussianMGF (univariateScore (gaussianPDFReal 0 1)) c (gaussianReal 0 1) := by
  have hdiff : Differentiable ℝ (gaussianPDFReal 0 1) :=
    fun x ↦ (hasDerivAt_gaussianPDFReal_zero_one x).differentiableAt
  have hderiv_eq : deriv (gaussianPDFReal 0 1) = fun x ↦ -x * gaussianPDFReal 0 1 x :=
    funext fun x ↦ (hasDerivAt_gaussianPDFReal_zero_one x).deriv
  have hdiff' : Differentiable ℝ (deriv (gaussianPDFReal 0 1)) := by
    rw [hderiv_eq]; exact differentiable_id.neg.mul hdiff
  have hpos : ∀ x, 0 < gaussianPDFReal 0 1 x := fun x ↦ gaussianPDFReal_pos 0 1 x one_ne_zero
  have hint : ∫ x, gaussianPDFReal 0 1 x = 1 := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  have heven : ∀ x, gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := fun x ↦ by
    simp [gaussianPDFReal_def]
  have hC1 : ∀ x, |deriv (univariateScore (gaussianPDFReal 0 1)) x| ≤ 1 := fun x ↦
    (abs_deriv_univariateScore_gaussianPDFReal_zero_one x).le
  have hwd_eq : gaussianReal 0 1 =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hsub1 : HasSubgaussianMGF (univariateScore (gaussianPDFReal 0 1)) 1 (gaussianReal 0 1) := by
    rw [hwd_eq]
    exact hasSubgaussianMGF_univariateScore_withDensity_of_even hdiff hdiff' hpos hint hC1 heven
  refine ⟨hdiff, hdiff', hpos, hint, heven, hC1, hsub1, by norm_num, ?_⟩
  rintro ⟨c, hc_lt, hc_sub⟩
  have hscore_eq : univariateScore (gaussianPDFReal 0 1) = fun x ↦ -x :=
    funext univariateScore_gaussianPDFReal_zero_one
  rw [hscore_eq] at hc_sub
  have hle := hc_sub.mgf_le (-1)
  have hmgf_eq : mgf (fun x : ℝ ↦ -x) (gaussianReal 0 1) (-1) = Real.exp (1 / 2) := by
    have heq_fn : (fun x : ℝ ↦ Real.exp ((-1 : ℝ) * -x)) = fun x ↦ Real.exp ((1 : ℝ) * x) :=
      funext fun x ↦ by ring_nf
    change ∫ x, Real.exp ((-1 : ℝ) * -x) ∂gaussianReal 0 1 = Real.exp (1 / 2)
    rw [heq_fn]
    have hmgf_id := congr_fun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) 1
    simp only [mgf, zero_mul, zero_add, NNReal.coe_one, one_mul] at hmgf_id
    simpa only [one_mul, NNReal.coe_one, one_pow] using hmgf_id
  rw [hmgf_eq] at hle
  have hexp := Real.exp_le_exp.mp hle
  have hc_lt' : (c : ℝ) < 1 := hc_lt
  linarith

/-- Normalized quartic exponential density `quarticDensity x = exp (-x ^ 4) / ∫ y, exp (-y ^ 4)`,
providing a smooth positive unit-integral density whose score has unbounded derivative and fails to
be sub-Gaussian. -/
noncomputable def quarticDensity (x : ℝ) : ℝ :=
  Real.exp (-x ^ 4) / ∫ y : ℝ, Real.exp (-y ^ 4)

/-- Definitional unfolding of `quarticDensity`. -/
theorem quarticDensity_def :
    quarticDensity = fun x ↦ Real.exp (-x ^ 4) / ∫ y : ℝ, Real.exp (-y ^ 4) := by
  rfl

/-- Pointwise evaluation of `quarticDensity`. -/
@[simp, grind =]
theorem quarticDensity_apply (x : ℝ) :
    quarticDensity x = Real.exp (-x ^ 4) / ∫ y : ℝ, Real.exp (-y ^ 4) := by
  rfl

private lemma integrable_exp_neg_pow_four : Integrable (fun y : ℝ ↦ Real.exp (-y ^ 4)) volume := by
  refine Integrable.mono' ((integrable_exp_neg_mul_sq one_pos).const_mul (Real.exp 1))
    (((continuous_id.pow 4).neg.rexp).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [sq_nonneg (y ^ 2 - 1 / 2)]

private lemma integral_exp_neg_pow_four_pos : 0 < ∫ y : ℝ, Real.exp (-y ^ 4) := by
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) integrable_exp_neg_pow_four]
  have hsupp : Function.support (fun y : ℝ ↦ Real.exp (-y ^ 4)) = univ := by
    ext y; simp [(Real.exp_pos _).ne']
  rw [hsupp, Real.volume_univ]
  exact ENNReal.top_ne_zero.bot_lt

/-- Strict positivity `0 < quarticDensity x` for all `x : ℝ`. -/
theorem quarticDensity_pos (x : ℝ) : 0 < quarticDensity x := by
  rw [quarticDensity_apply]
  exact div_pos (Real.exp_pos _) integral_exp_neg_pow_four_pos

/-- Unit normalization `∫ x, quarticDensity x = 1`. -/
theorem integral_quarticDensity_eq_one : ∫ x, quarticDensity x = 1 := by
  simp only [quarticDensity_apply]
  rw [integral_div, div_self integral_exp_neg_pow_four_pos.ne']

/-- Score of `quarticDensity`: `univariateScore quarticDensity x = -4 * x ^ 3`. -/
theorem univariateScore_quarticDensity (x : ℝ) :
    univariateScore quarticDensity x = -4 * x ^ 3 := by
  have hZ_ne : (∫ y : ℝ, Real.exp (-y ^ 4)) ≠ 0 := integral_exp_neg_pow_four_pos.ne'
  have hd : HasDerivAt quarticDensity
      ((-4 * x ^ 3 * Real.exp (-x ^ 4)) / ∫ y : ℝ, Real.exp (-y ^ 4)) x := by
    rw [quarticDensity_def]
    have h4 : HasDerivAt (fun y : ℝ ↦ -y ^ 4) (-4 * x ^ 3) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ -y ^ 4) (-((4 : ℕ) * x ^ (4 - 1) * 1)) x := by
        have h0 := ((hasDerivAt_id x).pow 4).neg
        exact h0
      exact h1.congr_deriv (by ring)
    exact (h4.exp.div_const _).congr_deriv (by ring)
  rw [univariateScore_apply, hd.deriv, quarticDensity_apply]
  have hexp_ne : Real.exp (-x ^ 4) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hZ_ne, hexp_ne]

/-- Derivative of the score of `quarticDensity`:
`deriv (univariateScore quarticDensity) x = -12 * x ^ 2`. -/
theorem deriv_univariateScore_quarticDensity (x : ℝ) :
    deriv (univariateScore quarticDensity) x = -12 * x ^ 2 := by
  rw [show univariateScore quarticDensity = fun y ↦ -4 * y ^ 3 from
    funext univariateScore_quarticDensity]
  have hd : HasDerivAt (fun y ↦ -4 * y ^ 3) (-12 * x ^ 2) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -4 * y ^ 3) (-4 * ((3 : ℕ) * x ^ (3 - 1) * 1)) x := by
      have h0 := ((hasDerivAt_id x).pow 3).const_mul (-4 : ℝ)
      exact h0
    exact h1.congr_deriv (by ring)
  exact hd.deriv

/-- Hypothesis-sharpness witness: `quarticDensity` is smooth, positive, and unit-normalized, yet its
score derivative `-12 * x ^ 2` is globally unbounded on `ℝ`. -/
theorem not_exists_abs_deriv_univariateScore_quarticDensity_le :
    ¬ ∃ C : ℝ, ∀ x : ℝ, |deriv (univariateScore quarticDensity) x| ≤ C := by
  rintro ⟨C, hC⟩
  set x : ℝ := max 1 C
  have hx1 : 1 ≤ x := le_max_left 1 C
  have hxC : C ≤ x := le_max_right 1 C
  have hle := hC x
  rw [deriv_univariateScore_quarticDensity, abs_mul, show |(-12 : ℝ)| = 12 by norm_num,
    abs_of_nonneg (sq_nonneg x)] at hle
  nlinarith

/-- Hypothesis-sharpness witness: without a global Lipschitz bound on the score,
`univariateScore quarticDensity` fails to be sub-Gaussian for every variance proxy `c : ℝ≥0` under
`volume.withDensity (fun x ↦ ENNReal.ofReal (quarticDensity x))`. -/
theorem not_exists_hasSubgaussianMGF_univariateScore_quarticDensity :
    ¬ ∃ c : ℝ≥0, HasSubgaussianMGF (univariateScore quarticDensity) c
      (volume.withDensity (fun x ↦ ENNReal.ofReal (quarticDensity x))) := by
  rintro ⟨c, hsub⟩
  set Z : ℝ := ∫ y : ℝ, Real.exp (-y ^ 4)
  have hZ_pos : 0 < Z := integral_exp_neg_pow_four_pos
  have hq_meas : Measurable quarticDensity := by
    rw [quarticDensity_def]
    exact (((measurable_id.pow_const 4).neg.exp).div_const _)
  set s : ℝ := max 1 (Z + (c : ℝ) + 1)
  have hs1 : 1 ≤ s := le_max_left _ _
  have hsZ : Z + (c : ℝ) + 1 ≤ s := le_max_right _ _
  have hint_s := (integrable_withDensity_ofReal_iff hq_meas quarticDensity_pos).mp
    (hsub.integrable_exp_mul (-s))
  have hmgf_le := hsub.mgf_le (-s)
  rw [mgf, integral_withDensity_ofReal_eq hq_meas quarticDensity_pos, neg_sq] at hmgf_le
  have hlow_sub : ∀ x ∈ Icc (2 * s) (3 * s),
      Real.exp (8 * s ^ 4) / Z ≤ Real.exp ((-s) * univariateScore quarticDensity x) *
        quarticDensity x := fun x hx ↦ by
    rw [univariateScore_quarticDensity, quarticDensity_apply,
      mul_div_assoc', ← Real.exp_add]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZ_pos.le
    have hx_pos : 0 ≤ x := by linarith [hx.1]
    have hx_cube : (2 * s) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hx.1 3
    have h4s : s ≤ 4 * s - x := by linarith [hx.2]
    calc 8 * s ^ 4 = (2 * s) ^ 3 * s := by ring
      _ ≤ x ^ 3 * (4 * s - x) :=
          mul_le_mul hx_cube h4s (by positivity) (pow_nonneg hx_pos 3)
      _ = (-s) * (-4 * x ^ 3) + -x ^ 4 := by ring
  have hlow_int : Real.exp (8 * s ^ 4) / Z ≤
      ∫ x, Real.exp ((-s) * univariateScore quarticDensity x) * quarticDensity x := by
    calc Real.exp (8 * s ^ 4) / Z
        ≤ s * (Real.exp (8 * s ^ 4) / Z) :=
          le_mul_of_one_le_left (div_nonneg (Real.exp_pos _).le hZ_pos.le) hs1
      _ = ∫ _ in Icc (2 * s) (3 * s), (Real.exp (8 * s ^ 4) / Z) := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
          ring
      _ ≤ ∫ x in Icc (2 * s) (3 * s),
            Real.exp ((-s) * univariateScore quarticDensity x) * quarticDensity x :=
          setIntegral_mono_on (integrableOn_const (by simp)) hint_s.integrableOn
            measurableSet_Icc hlow_sub
      _ ≤ ∫ x, Real.exp ((-s) * univariateScore quarticDensity x) * quarticDensity x :=
          setIntegral_le_integral hint_s (.of_forall fun x ↦
            mul_nonneg (Real.exp_pos _).le (quarticDensity_pos x).le)
  have hexp_bound : Real.exp (8 * s ^ 4) ≤ Real.exp (Z + (c : ℝ) * s ^ 2 / 2) := by
    have h1 : Real.exp (8 * s ^ 4) ≤ Real.exp ((c : ℝ) * s ^ 2 / 2) * Z :=
      (div_le_iff₀ hZ_pos).mp (hlow_int.trans hmgf_le)
    have hZ_exp : Z ≤ Real.exp Z := (lt_add_one Z).le.trans (Real.add_one_le_exp Z)
    calc Real.exp (8 * s ^ 4)
        ≤ Real.exp ((c : ℝ) * s ^ 2 / 2) * Z := h1
      _ ≤ Real.exp ((c : ℝ) * s ^ 2 / 2) * Real.exp Z :=
          mul_le_mul_of_nonneg_left hZ_exp (Real.exp_pos _).le
      _ = Real.exp (Z + (c : ℝ) * s ^ 2 / 2) := by rw [← Real.exp_add, add_comm]
  have hpoly := Real.exp_le_exp.mp hexp_bound
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hs4 : (Z + (c : ℝ) + 1) * s ^ 2 ≤ s ^ 4 := by
    calc (Z + (c : ℝ) + 1) * s ^ 2 ≤ s * s ^ 2 :=
          mul_le_mul_of_nonneg_right hsZ (sq_nonneg s)
      _ ≤ s ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg s)
      _ = s ^ 4 := by ring
  have hc0 : 0 ≤ (c : ℝ) := c.coe_nonneg
  nlinarith

end Witnesses

end Papers.arxiv_2308_09207
