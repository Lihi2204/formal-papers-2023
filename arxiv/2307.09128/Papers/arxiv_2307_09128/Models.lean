module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indrajyoti Gaine, Swadesh Pal, Poulami
   Chatterjee, Malay Banerjee, "Structural sensitivity of chaotic dynamics in Hastings-Powell's
   model", arXiv:2307.09128, https://arxiv.org/abs/2307.09128. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2307.09128/README.md.
-/

public import Papers.arxiv_2307_09128.Bifurcations
public import Papers.arxiv_2307_09128.Defs
public import Papers.arxiv_2307_09128.Equilibria
public import Papers.arxiv_2307_09128.Stability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2307_09128.IntervalCert
import Papers.arxiv_2307_09128.Responses

/-!
# Numerical Verification for Holling Type II (Table 1) and Ivlev (Table 2) Models

This module formalizes Section 5 (`\label{NumRes}`, lines 279-375, Tables 1 and 2) of
`arXiv:2307.09128`, certifying parameter hypotheses, bifurcation thresholds, Hopf bifurcation
points via Liu's criterion, and local exponential stability / spectral instability regimes for:
1. **Section 5.1 (Table 1, Holling type II)**: `a₁ = 498/100`, `b₁ = 62/10`, `a₂ = 46/100`,
   `b₂ = 2`, `d₁ = 2/5`.
2. **Section 5.2 (Table 2, Ivlev)**: `a₁ = 67/100`, `b₁ = 5349/1000`, `a₂ = 1647/10000`,
   `b₂ = 2457/1000`, `d₁ = 2/5`, via `IntervalCert` Taylor certificates and closed interval
   arithmetic.

## Main declarations

- `Papers.«arxiv-2307.09128».table1_hypotheses`, `table1_thresholds`,
  `table1_hopf_thresholds`, `table1_stability_regimes`, `table1_delta_deriv_zero`
- `Papers.«arxiv-2307.09128».table2_hypotheses`, `table2_thresholds`,
  `table2_hopf_thresholds`, `table2_stability_witnesses`

## Source correspondence

- `Arxiv_submission.tex` (`\label{NumRes}`, lines 279-375,
  Tables 1 and 2).

## Formalization notes

- `table1_delta_deriv_zero` independently corroborates on Table 1 the Section 4.3 derivative
  refutation proved in `HopfRefutations`.
-/

public section

open Filter Polynomial Set Topology
open scoped Matrix

namespace Papers.arxiv_2307_09128

/-! ### 1. Generic Instability, Local Exponential Decay, and Hopf Interval Helpers -/

private lemma exists_charpoly_re_pos_of_cubic_neg_quadCoeff
    {M : Matrix (Fin 3) (Fin 3) ℝ} {P₂ P₁ P₀ : ℝ}
    (hchar : M.charpoly = X ^ 3 + C P₂ * X ^ 2 + C P₁ * X + C P₀) (hP₂ : P₂ < 0) :
    ∃ μ : ℂ, aeval μ M.charpoly = 0 ∧ 0 < μ.re := by
  obtain ⟨r, hr⟩ := Polynomial.exists_real_root_of_cubic P₂ P₁ P₀
  by_cases hr_pos : 0 < r
  · refine ⟨(r : ℂ), ?_, by simpa using hr_pos⟩
    rw [hchar]; simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
    exact_mod_cast hr
  · have hr_le : r ≤ 0 := not_lt.mp hr_pos
    set p : ℝ := P₂ + r; set q : ℝ := P₁ + r * (P₂ + r)
    have hp_neg : p < 0 := by dsimp [p]; linarith
    have hfac_C : ∀ z : ℂ, z ^ 3 + (P₂ : ℂ) * z ^ 2 + (P₁ : ℂ) * z + (P₀ : ℂ) =
        (z - (r : ℂ)) * (z ^ 2 + (p : ℂ) * z + (q : ℂ)) := fun z ↦ by
      have hrC : (r : ℂ) ^ 3 + (P₂ : ℂ) * (r : ℂ) ^ 2 + (P₁ : ℂ) * (r : ℂ) + (P₀ : ℂ) = 0 := by
        exact_mod_cast hr
      simpa only [p, q, Complex.ofReal_add, Complex.ofReal_mul] using
        Polynomial.cubic_factor_of_root hrC z
    by_cases hdisc : 0 ≤ p ^ 2 - 4 * q
    · set s : ℝ := Real.sqrt (p ^ 2 - 4 * q); set u : ℝ := (-p + s) / 2
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hu_root : u ^ 2 + p * u + q = 0 := by
        have := Real.sq_sqrt hdisc; dsimp [u]; linear_combination (1 / 4 : ℝ) * this
      refine ⟨(u : ℂ), ?_, by dsimp [u]; linarith⟩
      rw [hchar]; simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
      rw [hfac_C, show (u : ℂ) ^ 2 + (p : ℂ) * (u : ℂ) + (q : ℂ) = 0 by exact_mod_cast hu_root,
        mul_zero]
    · push Not at hdisc
      set s : ℝ := Real.sqrt (4 * q - p ^ 2); let μ : ℂ := ⟨-p / 2, s / 2⟩
      have hμ_root : μ ^ 2 + (p : ℂ) * μ + (q : ℂ) = 0 := by
        have hs_sq := Real.sq_sqrt (by linarith : 0 ≤ 4 * q - p ^ 2)
        apply Complex.ext
        · simp only [μ, sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.zero_re]; linear_combination -(1 / 4 : ℝ) * hs_sq
        · simp only [μ, sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.zero_im, zero_mul, add_zero]; ring
      refine ⟨μ, ?_, by dsimp [μ]; linarith⟩
      rw [hchar]; simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
      rw [hfac_C, hμ_root, mul_zero]

private lemma branch_localExpDecay {f₁ f₂ : ℝ → ℝ} {f₁Inf f₂Inf : ℝ}
    (hf₁ : FunctionalResponseHyp f₁ f₁Inf) (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) (hp₂ : PerCapitaHyp f₂)
    {d₁ x : ℝ} (hx : x ∈ Ioo 0 1) (hd₁ : d₁ < f₁ x) (hP₂ : 0 < branchP₂ f₁ f₂ d₁ x)
    (hP₀ : 0 < branchP₀ f₁ f₂ d₁ x) (hΔ : 0 < branchDelta f₁ f₂ d₁ x) :
    let d₂ := branchD2 f₁ f₂ x; let E := ![x, branchY f₁ x, branchZ f₁ f₂ d₁ x]
    E ∈ interiorOctant ∧ feasibleEquilibrium f₁ f₂ d₁ d₂ E ∧
      (hpJacobian f₁ f₂ d₁ d₂ E).IsHurwitzStable ∧
      ∀ r > (0 : ℝ), ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ φ : ℝ → Fin 3 → ℝ, ContinuousOn φ (Ici 0) →
          (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (hpField f₁ f₂ d₁ d₂ (φ t)) (Ici 0) t) →
          ‖φ 0 - E‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖φ t - E‖ < r ∧ ‖φ t - E‖ ≤ K * Real.exp (-α * t) * ‖φ 0 - E‖ := by
  obtain ⟨hoct, hfeq⟩ :=
    branch_mem_interiorOctant hf₁.zero_at_zero hf₂.zero_at_zero hp₁ hp₂ hx hd₁
  refine ⟨hoct, hfeq, (isHurwitzStable_branch_iff f₁ f₂ d₁ x).mpr ⟨hP₂, hP₀, hΔ⟩, fun r hr ↦ ?_⟩
  have heq0 := (feasibleEquilibrium_iff _ _ _ _ _).mp hfeq |>.2
  have hRH : branchP₀ f₁ f₂ d₁ x < branchP₁ f₁ f₂ d₁ x * branchP₂ f₁ f₂ d₁ x := by
    rw [branchDelta_apply] at hΔ; linarith
  exact exists_ball_localExpDecay_interior hr heq0 (hf₁.differentiableAt hx.1.le)
    (hf₂.differentiableAt (branchY_nonneg hp₁ hx.1.le hx.2.le))
    (by simpa only [branchP₂_def] using hP₂) (by simpa only [branchP₀_def] using hP₀)
    (by simpa only [branchP₀_def, branchP₁_def, branchP₂_def] using hRH)

private lemma not_isLyapunovStable_branch_of_P₂_neg {f₁ f₂ : ℝ → ℝ} {f₁Inf f₂Inf : ℝ}
    (hf₁ : FunctionalResponseHyp f₁ f₁Inf) (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) (hp₂ : PerCapitaHyp f₂)
    {d₁ x : ℝ} (hx : x ∈ Ioo 0 1) (hd₁ : d₁ < f₁ x) (hP₂ : branchP₂ f₁ f₂ d₁ x < 0) :
    let d₂ := branchD2 f₁ f₂ x; let E := ![x, branchY f₁ x, branchZ f₁ f₂ d₁ x]
    E ∈ interiorOctant ∧ feasibleEquilibrium f₁ f₂ d₁ d₂ E ∧
      ¬ (hpJacobian f₁ f₂ d₁ d₂ E).IsHurwitzStable ∧
      ¬ ODE.IsLyapunovStable (hpField f₁ f₂ d₁ d₂) E := by
  intro d₂ E
  obtain ⟨hmem, hfeq⟩ := branch_mem_interiorOctant hf₁.zero_at_zero hf₂.zero_at_zero hp₁ hp₂ hx hd₁
  have heq : hpField f₁ f₂ d₁ d₂ E = 0 := (feasibleEquilibrium_iff _ _ _ _ _).mp hfeq |>.2
  have hy_nn := branchY_nonneg hp₁ hx.1.le hx.2.le
  have hc1 := contDiffAt_hpField (d₁ := d₁) (d₂ := d₂) (p := E)
    ((hf₁.contDiffAt_two x hx.1.le).of_le one_le_two)
    ((hf₂.contDiffAt_two _ hy_nn).of_le one_le_two)
  have hf' := hasFDerivAt_hpField_of_differentiableAt (d₁ := d₁) (d₂ := d₂) (p := E)
    (hf₁.differentiableAt hx.1.le) (hf₂.differentiableAt hy_nn)
  have hnotH : ¬ (hpJacobian f₁ f₂ d₁ d₂ E).IsHurwitzStable := by
    rw [isHurwitzStable_branch_iff]; rintro ⟨hpos, _⟩; linarith
  exact ⟨hmem, hfeq, hnotH,
    ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_charpoly_re_pos heq hc1 hf'
      (exists_charpoly_re_pos_of_cubic_neg_quadCoeff (charpoly_hpJacobian_branch f₁ f₂ d₁ x) hP₂)⟩

private lemma exists_hopf_of_interval {f₁ f₂ : ℝ → ℝ} {f₁Inf f₂Inf : ℝ}
    (hf₁ : FunctionalResponseHyp f₁ f₁Inf) (hp₁ : PerCapitaHyp f₁)
    (hf₂ : FunctionalResponseHyp f₂ f₂Inf) (hp₂ : PerCapitaHyp f₂)
    {d₁ xS a b : ℝ} (hxS : xS ∈ Ioo 0 1)
    (htanS : branchY f₁ xS * deriv (perCapita f₁) xS = -1)
    (hab : a < b) (hxa : xS < a) (hb1 : b < 1)
    (hΔ_opp : (0 < branchDelta f₁ f₂ d₁ a ∧ branchDelta f₁ f₂ d₁ b < 0) ∨
      (branchDelta f₁ f₂ d₁ a < 0 ∧ 0 < branchDelta f₁ f₂ d₁ b))
    (hbounds : ∀ x ∈ Icc a b, 0 < branchP₀ f₁ f₂ d₁ x ∧
      (0 < branchP₂ f₁ f₂ d₁ x ∨ 0 < branchP₁ f₁ f₂ d₁ x) ∧
      deriv (branchDelta f₁ f₂ d₁) x ≠ 0) :
    let P₂ : ℝ → ℝ := fun d ↦ branchP₂ f₁ f₂ d₁ (branchX f₁ f₂ xS d)
    let P₁ : ℝ → ℝ := fun d ↦ branchP₁ f₁ f₂ d₁ (branchX f₁ f₂ xS d)
    let P₀ : ℝ → ℝ := fun d ↦ branchP₀ f₁ f₂ d₁ (branchX f₁ f₂ xS d)
    ∃ d ∈ Ioo (branchD2 f₁ f₂ b) (branchD2 f₁ f₂ a), liuCriterion P₂ P₁ P₀ d := by
  intro P₂ P₁ P₀
  have hcont : ContinuousOn (branchDelta f₁ f₂ d₁) (Icc a b) := fun x hx ↦
    (differentiableAt_branchDelta hf₁ hp₁ hf₂ hp₂ (hxS.1.le.trans (hxa.le.trans hx.1))
      (hx.2.trans hb1.le)).continuousAt.continuousWithinAt
  obtain ⟨x, hxIcc, hΔx⟩ : ∃ x ∈ Icc a b, branchDelta f₁ f₂ d₁ x = 0 := by
    rcases hΔ_opp with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Icc' hab.le hcont ⟨hb.le, ha.le⟩
    · exact intermediate_value_Icc hab.le hcont ⟨ha.le, hb.le⟩
  have hx_a : a < x := lt_of_le_of_ne hxIcc.1 fun h ↦ by
    rw [← h] at hΔx; rcases hΔ_opp with ⟨ha, _⟩ | ⟨ha, _⟩ <;> linarith
  have hx_b : x < b := lt_of_le_of_ne hxIcc.2 fun h ↦ by
    rw [h] at hΔx; rcases hΔ_opp with ⟨_, hb⟩ | ⟨_, hb⟩ <;> linarith
  have hx_mem : x ∈ Ioo xS 1 := ⟨hxa.trans hx_a, hx_b.trans hb1⟩
  have hanti := strictAntiOn_branchD2 hp₁ hf₂ hxS.1.le htanS
  let d := branchD2 f₁ f₂ x
  have hd_mem : d ∈ Ioo (branchD2 f₁ f₂ b) (branchD2 f₁ f₂ a) :=
    ⟨hanti ⟨hx_mem.1.le, hx_mem.2.le⟩ ⟨(hxa.trans hab).le, hb1.le⟩ hx_b,
     hanti ⟨hxa.le, (hab.trans hb1).le⟩ ⟨hx_mem.1.le, hx_mem.2.le⟩ hx_a⟩
  have hd_range : d ∈ Ioo 0 (branchD2 f₁ f₂ xS) :=
    ⟨branchD2_pos hp₁ hf₂ (hxS.1.le.trans hx_mem.1.le) hx_mem.2,
     hanti ⟨le_rfl, hxS.2.le⟩ ⟨hx_mem.1.le, hx_mem.2.le⟩ hx_mem.1⟩
  have hX : branchX f₁ f₂ xS d = x := branchX_eq_of_mem hp₁ hf₂ hxS htanS hx_mem
  obtain ⟨hP₀x, hP₂_or_P₁, hΔ'x⟩ := hbounds x hxIcc
  have hP₂d : 0 < P₂ d := by
    dsimp [P₂]; rw [hX]
    rcases hP₂_or_P₁ with hP₂ | hP₁
    · exact hP₂
    · rw [branchDelta_apply] at hΔx; nlinarith
  have hev_Δ : liuDelta P₂ P₁ P₀ =ᶠ[𝓝 d] fun t ↦ branchDelta f₁ f₂ d₁ (branchX f₁ f₂ xS t) :=
    Eventually.of_forall fun t ↦ by simp only [liuDelta_apply, branchDelta_apply, P₂, P₁, P₀]
  have hdiffΔ : HasDerivAt (branchDelta f₁ f₂ d₁) (deriv (branchDelta f₁ f₂ d₁) x)
      (branchX f₁ f₂ xS d) := by
    rw [hX]
    exact (differentiableAt_branchDelta hf₁ hp₁ hf₂ hp₂ (hxS.1.le.trans hx_mem.1.le)
      hx_mem.2.le).hasDerivAt
  have hd_deriv : deriv (liuDelta P₂ P₁ P₀) d =
      deriv (branchDelta f₁ f₂ d₁) x / deriv (branchD2 f₁ f₂) x := by
    rw [hev_Δ.deriv_eq, deriv_comp_branchX hp₁ hf₂ hxS htanS hd_range hdiffΔ, hX]
  have hD2'_neg := deriv_branchD2_neg_of_mem_Ioo hp₁ hf₂ hxS.1.le htanS hx_mem
  refine ⟨d, hd_mem, ?_⟩; rw [liuCriterion_iff]
  exact ⟨by dsimp [P₀]; rwa [hX], hP₂d,
    by simp only [liuDelta_apply, P₂, P₁, P₀]; rw [hX]; simpa only [branchDelta_apply] using hΔx,
    by rw [hd_deriv]; exact div_ne_zero hΔ'x hD2'_neg.ne⟩

/-! ### 4. Section 5.1: Holling Type II Parameter Set (Table 1) -/

private lemma deriv_perCapita_hollingII {a b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) :
    deriv (perCapita (hollingII a b)) u = -a * b / (1 + b * u) ^ 2 := by
  have hev : perCapita (hollingII a b) =ᶠ[𝓝 u] fun t ↦ a / (1 + b * t) :=
    eventually_of_mem (Ioi_mem_nhds (by rw [neg_div]; linarith [div_pos one_pos hb]))
      fun t ht ↦ perCapita_hollingII hb ht
  have hden : 1 + b * u ≠ 0 := by nlinarith
  have hd : HasDerivAt (fun t ↦ a / (1 + b * t)) (-a * b / (1 + b * u) ^ 2) u :=
    ((hasDerivAt_const u a).fun_div
      ((hasDerivAt_const u (1 : ℝ)).fun_add ((hasDerivAt_id u).const_mul b)) hden).congr_deriv
      (by simp only [id_eq]; ring)
  rw [hev.deriv_eq, hd.deriv]

/-- **Section 5.1 (Table 1 hypotheses)**: the Holling type II parameter set
`a₁ = 498/100`, `b₁ = 62/10`, `a₂ = 46/100`, `b₂ = 2`, `d₁ = 2/5` satisfies `FunctionalResponseHyp`
and `PerCapitaHyp`, `0 < d₁ < f₁(1)`, `f̃₁'(0) / f̃₁(0) < -1`, instability of `E₁`, and existence
and uniqueness of the boundary equilibrium `E_b = (4/25, 42/125, 0)`. -/
theorem table1_hypotheses :
    let f₁ := hollingII (498 / 100) (62 / 10)
    let f₂ := hollingII (46 / 100) 2
    let d₁ : ℝ := 2 / 5
    (FunctionalResponseHyp f₁ ((498 / 100) / (62 / 10)) ∧ PerCapitaHyp f₁) ∧
    (FunctionalResponseHyp f₂ ((46 / 100) / 2) ∧ PerCapitaHyp f₂) ∧
    (0 < d₁ ∧ d₁ < f₁ 1) ∧ deriv (perCapita f₁) 0 / perCapita f₁ 0 < -1 ∧
    (∀ d₂ : ℝ, ¬ ODE.IsLyapunovStable (hpField f₁ f₂ d₁ d₂) E₁) ∧
    (∀ d₂ : ℝ, ∃! p : Fin 3 → ℝ,
      feasibleEquilibrium f₁ f₂ d₁ d₂ p ∧ 0 < p 0 ∧ 0 < p 1 ∧ p 2 = 0) ∧
    (∀ d₂ : ℝ, feasibleEquilibrium f₁ f₂ d₁ d₂ ![4 / 25, 42 / 125, 0]) := by
  intro f₁ f₂ d₁
  have hf₁ := functionalResponseHyp_hollingII (a := 498 / 100) (b := 62 / 10) (by norm_num)
    (by norm_num)
  have hp₁ := perCapitaHyp_hollingII (a := 498 / 100) (b := 62 / 10) (by norm_num) (by norm_num)
  have hf₂ := functionalResponseHyp_hollingII (a := 46 / 100) (b := 2) (by norm_num) (by norm_num)
  have hp₂ := perCapitaHyp_hollingII (a := 46 / 100) (b := 2) (by norm_num) (by norm_num)
  have hf1_1 : d₁ < f₁ 1 := by dsimp [f₁, d₁]; rw [hollingII_def]; norm_num
  have hslope : deriv (perCapita f₁) 0 / perCapita f₁ 0 < -1 := by
    rw [deriv_perCapita_hollingII (by norm_num) le_rfl, perCapita_hollingII (by norm_num)
      (by norm_num)]; norm_num
  have hE1 : ∀ d₂ : ℝ, ¬ ODE.IsLyapunovStable (hpField f₁ f₂ d₁ d₂) E₁ := fun d₂ ↦
    not_isLyapunovStable_E₁ hf₂.zero_at_zero ((hf₁.contDiffAt_two 1 zero_le_one).of_le one_le_two)
      ((hf₂.contDiffAt_two 0 le_rfl).of_le one_le_two) hf1_1
  have hEb_uniq : ∀ d₂ : ℝ, ∃! p : Fin 3 → ℝ,
      feasibleEquilibrium f₁ f₂ d₁ d₂ p ∧ 0 < p 0 ∧ 0 < p 1 ∧ p 2 = 0 := fun d₂ ↦
    (existsUnique_boundaryEquilibrium_iff hf₁ (d₁ := d₁) (d₂ := d₂) (by norm_num)).mpr
      (by rw [min_eq_left (hf₁.lt_asymptote zero_le_one).le]; exact hf1_1)
  have hEb : ∀ d₂ : ℝ, feasibleEquilibrium f₁ f₂ d₁ d₂ ![4 / 25, 42 / 125, 0] := fun d₂ ↦ by
    rw [feasibleEquilibrium_iff, mem_feasibleOctant_iff, hpField_eq_zero_iff]
    refine ⟨⟨by norm_num, by norm_num, le_rfl⟩, ?_, ?_, ?_⟩ <;>
      simp [f₁, f₂, d₁] <;> norm_num
  exact ⟨⟨hf₁, hp₁⟩, ⟨hf₂, hp₂⟩, ⟨by norm_num [d₁], hf1_1⟩, hslope, hE1, hEb_uniq, hEb⟩

/-- **Section 5.1 (Table 1 thresholds)**: exact transcritical threshold
`x_b = 4/25`, `y_b = 42/125`, `d₂^T = 483/5225 ∈ (0.0924, 0.0925)` and unique saddle-node
threshold `x_*^S = 13/31`, `y_*^S = 1080/2573`, `z_*^S = 7927775/11007294`,
`d₂^S = 2484/23665 ∈ (0.10496, 0.10497)` (`d₂^T < d₂^S`). -/
theorem table1_thresholds :
    let f₁ := hollingII (498 / 100) (62 / 10)
    let f₂ := hollingII (46 / 100) 2
    let d₁ : ℝ := 2 / 5
    (f₁ (4 / 25) = d₁ ∧ branchY f₁ (4 / 25) = 42 / 125 ∧
      branchD2 f₁ f₂ (4 / 25) = 483 / 5225 ∧
      branchD2 f₁ f₂ (4 / 25) ∈ Ioo (924 / 10000 : ℝ) (925 / 10000)) ∧
    (13 / 31 ∈ Ioo (0 : ℝ) 1 ∧ branchY f₁ (13 / 31) = 1080 / 2573 ∧
      branchY f₁ (13 / 31) * deriv (perCapita f₁) (13 / 31) = -1 ∧
      branchZ f₁ f₂ d₁ (13 / 31) = 7927775 / 11007294 ∧
      branchD2 f₁ f₂ (13 / 31) = 2484 / 23665 ∧
      branchD2 f₁ f₂ (13 / 31) ∈ Ioo (10496 / 100000 : ℝ) (10497 / 100000)) ∧
    (∀ xS : ℝ, xS ∈ Ioo 0 1 → branchY f₁ xS * deriv (perCapita f₁) xS = -1 → xS = 13 / 31) ∧
    branchD2 f₁ f₂ (4 / 25) < branchD2 f₁ f₂ (13 / 31) := by
  intro f₁ f₂ d₁
  have hf1_xb : f₁ (4 / 25) = d₁ := by dsimp [f₁, d₁]; rw [hollingII_def]; norm_num
  have hy_xb : branchY f₁ (4 / 25) = 42 / 125 := by
    rw [branchY_def, perCapita_hollingII (by norm_num) (by norm_num)]; norm_num
  have hd2_T : branchD2 f₁ f₂ (4 / 25) = 483 / 5225 := by
    rw [branchD2_def, hy_xb]; dsimp [f₂]; rw [hollingII_def]; norm_num
  have hy_S : branchY f₁ (13 / 31) = 1080 / 2573 := by
    rw [branchY_def, perCapita_hollingII (by norm_num) (by norm_num)]; norm_num
  have htan_S : branchY f₁ (13 / 31) * deriv (perCapita f₁) (13 / 31) = -1 := by
    rw [hy_S, deriv_perCapita_hollingII (by norm_num) (by norm_num)]; norm_num
  have hz_S : branchZ f₁ f₂ d₁ (13 / 31) = 7927775 / 11007294 := by
    rw [branchZ_def, hy_S, perCapita_hollingII (by norm_num) (by norm_num)]
    dsimp [f₁, d₁]; rw [hollingII_def]; norm_num
  have hd2_S : branchD2 f₁ f₂ (13 / 31) = 2484 / 23665 := by
    rw [branchD2_def, hy_S]; dsimp [f₂]; rw [hollingII_def]; norm_num
  have huniq : ∀ xS : ℝ, xS ∈ Ioo 0 1 → branchY f₁ xS * deriv (perCapita f₁) xS = -1 →
      xS = 13 / 31 := by
    intro xS hxS htan
    rw [branchY_def, perCapita_hollingII (by norm_num) (by linarith [hxS.1]),
      deriv_perCapita_hollingII (by norm_num) hxS.1.le] at htan
    have hden' : (10 : ℝ) + xS * 62 ≠ 0 := by linarith [hxS.1]
    field_simp [hden'] at htan; linarith
  refine ⟨⟨hf1_xb, hy_xb, hd2_T, by rw [hd2_T]; norm_num⟩,
    ⟨by norm_num, hy_S, htan_S, hz_S, hd2_S, by rw [hd2_S]; norm_num⟩,
    huniq, by rw [hd2_T, hd2_S]; norm_num⟩

private def table1Out (a₁ b₁ a₂ b₂ : ℤ) : ChainOut :=
  let I := RInt.span a₁ b₁ a₂ b₂
  let f₁t := evalHolling 498 100 62 10 I
  evalChain f₁t (evalHolling 46 100 2 1 ((I.mul ((RInt.rat 1 1).sub I)).div f₁t.1)) 2 5 I

private def table1Ok (a₁ b₁ a₂ b₂ : ℤ) : Bool :=
  let I := RInt.span a₁ b₁ a₂ b₂
  let f₁t := evalHolling 498 100 62 10 I
  let f₂t := evalHolling 46 100 2 1 ((I.mul ((RInt.rat 1 1).sub I)).div f₁t.1)
  evalHollingOk 62 10 I && evalHollingOk 2 1 ((I.mul ((RInt.rat 1 1).sub I)).div f₁t.1) &&
    evalChainOk f₁t f₂t

private lemma table1_evalChain_cert (a₁ b₁ a₂ b₂ : ℤ) {x : ℝ}
    (hx : x ∈ Icc ((a₁ : ℝ) / b₁) ((a₂ : ℝ) / b₂))
    (hok : (0 < b₁ ∧ 0 < b₂ ∧ 0 < a₁ ∧ a₂ < b₂ ∧ table1Ok a₁ b₁ a₂ b₂ = true) := by decide) :
    let f₁ := hollingII (498 / 100) (62 / 10)
    let f₂ := hollingII (46 / 100) 2
    let d₁ : ℝ := 2 / 5
    let out := table1Out a₁ b₁ a₂ b₂
    out.P₂.mem (branchP₂ f₁ f₂ d₁ x) ∧ out.P₁.mem (branchP₁ f₁ f₂ d₁ x) ∧
      out.P₀.mem (branchP₀ f₁ f₂ d₁ x) ∧ out.Δ.mem (branchDelta f₁ f₂ d₁ x) ∧
      out.Δ'.mem (deriv (branchDelta f₁ f₂ d₁) x) := by
  rcases hok with ⟨hb₁, hb₂, ha, hb, hok⟩
  have hx0 : 0 < x := lt_of_lt_of_le (div_pos (by exact_mod_cast ha) (by exact_mod_cast hb₁)) hx.1
  have hx1 : x < 1 :=
    lt_of_le_of_lt hx.2 ((div_lt_one (by exact_mod_cast hb₂)).mpr (by exact_mod_cast hb))
  rcases table1_hypotheses with ⟨⟨hf₁, hp₁⟩, ⟨hf₂, hp₂⟩, _⟩
  simp only [table1Ok, Bool.and_eq_true] at hok; rcases hok with ⟨⟨hok1, hok2⟩, hokc⟩
  have hxI := RInt.span_mem hb₁ hb₂ hx
  obtain ⟨hf10, hf11, hf12⟩ := evalHolling_sound (aN := 498) (aD := 100) (bN := 62) (bD := 10)
    (by norm_num) (by norm_num) (by norm_num) hx0.le hxI hok1
  simp only [Int.cast_ofNat] at hf10 hf11 hf12
  have hbr := branch_eq_evalChainR hf₁ hp₁ hf₂ hp₂ (d₁ := (2 / 5 : ℝ)) ⟨hx0, hx1⟩
  have hyI : ((RInt.span a₁ b₁ a₂ b₂).mul ((RInt.rat 1 1).sub (RInt.span a₁ b₁ a₂ b₂)) |>.div
      (evalHolling 498 100 62 10 (RInt.span a₁ b₁ a₂ b₂)).1).mem
      (branchY (hollingII (498 / 100) (62 / 10)) x) := by
    rw [hbr.1]
    exact RInt.div_mem (of_decide_eq_true hokc).1
      (RInt.mul_mem hxI (RInt.sub_mem (by simpa using RInt.rat_mem (a := 1) (b := 1) one_pos) hxI))
      hf10
  obtain ⟨hf20, hf21, hf22⟩ := evalHolling_sound (aN := 46) (aD := 100) (bN := 2) (bD := 1)
    (by norm_num) (by norm_num) (by norm_num) (branchY_pos hp₁ hx0.le hx1).le hyI hok2
  simp only [Int.cast_ofNat] at hf20 hf21 hf22
  have hch := evalChain_sound (d1N := 2) (d1D := 5) (by norm_num) hxI hf10 hf11 hf12
    hf20 hf21 hf22 hokc
  simp only [Int.cast_ofNat, Int.cast_one, div_one] at hch
  dsimp only [table1Out]
  rcases hbr with ⟨_, _, _, _, hP2eq, hP1eq, hP0eq, hΔeq, hΔd⟩
  exact ⟨hP2eq ▸ hch.2.2.2.1, hP1eq ▸ hch.2.2.2.2.1, hP0eq ▸ hch.2.2.2.2.2.1,
    hΔeq ▸ hch.2.2.2.2.2.2.1, hΔd.deriv ▸ hch.2.2.2.2.2.2.2⟩

/-- **Section 5.1 (Table 1 Hopf thresholds)**: existence of both Hopf bifurcation thresholds
`d₂^{H2} ∈ (d₂(66/100), d₂(131/200))` (near `0.09453397`) and
`d₂^{H1} ∈ (d₂(99/200), d₂(49/100))` (near `0.10406993`), ordered `d₂^T < d₂^{H2} < d₂^{H1} < d₂^S`,
both satisfying all four conditions of Liu's Hopf criterion (`liuCriterion`). -/
theorem table1_hopf_thresholds :
    let f₁ := hollingII (498 / 100) (62 / 10); let f₂ := hollingII (46 / 100) 2; let d₁ : ℝ := 2 / 5
    let P₂ : ℝ → ℝ := fun d ↦ branchP₂ f₁ f₂ d₁ (branchX f₁ f₂ (13 / 31) d)
    let P₁ : ℝ → ℝ := fun d ↦ branchP₁ f₁ f₂ d₁ (branchX f₁ f₂ (13 / 31) d)
    let P₀ : ℝ → ℝ := fun d ↦ branchP₀ f₁ f₂ d₁ (branchX f₁ f₂ (13 / 31) d)
    ∃ d₂H2 ∈ Ioo (branchD2 f₁ f₂ (33 / 50)) (branchD2 f₁ f₂ (131 / 200)),
    ∃ d₂H1 ∈ Ioo (branchD2 f₁ f₂ (99 / 200)) (branchD2 f₁ f₂ (49 / 100)),
      branchD2 f₁ f₂ (4 / 25) < d₂H2 ∧ d₂H2 < d₂H1 ∧ d₂H1 < branchD2 f₁ f₂ (13 / 31) ∧
      liuCriterion P₂ P₁ P₀ d₂H2 ∧ liuCriterion P₂ P₁ P₀ d₂H1 := by
  intro f₁ f₂ d₁ P₂ P₁ P₀
  rcases table1_hypotheses with ⟨⟨hf₁, hp₁⟩, ⟨hf₂, hp₂⟩, _⟩
  have h131 := table1_evalChain_cert 131 200 131 200 (x := 131 / 200) (by norm_num)
  have h33 := table1_evalChain_cert 33 50 33 50 (x := 33 / 50) (by norm_num)
  have h49 := table1_evalChain_cert 49 100 49 100 (x := 49 / 100) (by norm_num)
  have h99 := table1_evalChain_cert 99 200 99 200 (x := 99 / 200) (by norm_num)
  obtain ⟨d₂H2, hd₂H2, hliu2⟩ := exists_hopf_of_interval hf₁ hp₁ hf₂ hp₂
    (xS := 13 / 31) (by norm_num) table1_thresholds.2.1.2.2.1 (a := 131 / 200) (b := 33 / 50)
    (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨RInt.zero_lt (by decide) h131.2.2.2.1, RInt.lt_zero (by decide) h33.2.2.2.1⟩)
    fun x hx ↦ by
      have hc := table1_evalChain_cert 131 200 33 50 (by simpa using hx)
      exact ⟨RInt.zero_lt (by decide) hc.2.2.1, Or.inl (RInt.zero_lt (by decide) hc.1),
        (RInt.lt_zero (by decide) hc.2.2.2.2).ne⟩
  obtain ⟨d₂H1, hd₂H1, hliu1⟩ := exists_hopf_of_interval hf₁ hp₁ hf₂ hp₂
    (xS := 13 / 31) (by norm_num) table1_thresholds.2.1.2.2.1 (a := 49 / 100) (b := 99 / 200)
    (by norm_num) (by norm_num) (by norm_num)
    (Or.inr ⟨RInt.lt_zero (by decide) h49.2.2.2.1, RInt.zero_lt (by decide) h99.2.2.2.1⟩)
    fun x hx ↦ by
      have hc := table1_evalChain_cert 49 100 99 200 (by simpa using hx)
      exact ⟨RInt.zero_lt (by decide) hc.2.2.1, Or.inr (RInt.zero_lt (by decide) hc.2.1),
        (RInt.zero_lt (by decide) hc.2.2.2.2).ne'⟩
  have hd2_val : ∀ x : ℝ, 0 ≤ x → branchD2 f₁ f₂ x =
      (46 / 100) * ((1 - x) * (1 + 62 / 10 * x) / (498 / 100)) /
        (1 + 2 * ((1 - x) * (1 + 62 / 10 * x) / (498 / 100))) := fun x hx ↦ by
    rw [branchD2_def, branchY_def, perCapita_hollingII (by norm_num) (by linarith),
      div_div_eq_mul_div]
    dsimp [f₂]; rw [hollingII_def]
  refine ⟨d₂H2, hd₂H2, d₂H1, hd₂H1, ?_, ?_, ?_, hliu2, hliu1⟩
  · have h : branchD2 f₁ f₂ (4 / 25) < branchD2 f₁ f₂ (33 / 50) := by
      rw [table1_thresholds.1.2.2.1, hd2_val _ (by norm_num)]; norm_num
    dsimp only [f₁, f₂] at *; linarith [h, hd₂H2.1]
  · have h : branchD2 f₁ f₂ (131 / 200) < branchD2 f₁ f₂ (99 / 200) := by
      rw [hd2_val _ (by norm_num), hd2_val _ (by norm_num)]; norm_num
    dsimp only [f₁, f₂] at *; linarith [h, hd₂H2.2, hd₂H1.1]
  · have h : branchD2 f₁ f₂ (49 / 100) < branchD2 f₁ f₂ (13 / 31) := by
      rw [table1_thresholds.2.1.2.2.2.2.1, hd2_val _ (by norm_num)]; norm_num
    dsimp only [f₁, f₂] at *; linarith [h, hd₂H1.2]

/-- **Section 5.1 (Table 1 stability regimes)**:
1. At `x = 3/5` (`d₂ = 5428/54725 ∈ (d₂(655/1000), d₂(495/1000))`), `E_•` is Hurwitz-stable and
   locally exponentially decaying.
2. At `x = 9/20` (`d₂ = 95887/914900 ∈ (d₂(49/100), d₂^S)`), `P₂ < 0` (`trace > 0`), so `E_•` is
   neither Hurwitz-stable nor Lyapunov-stable. -/
theorem table1_stability_regimes :
    let f₁ := hollingII (498 / 100) (62 / 10); let f₂ := hollingII (46 / 100) 2; let d₁ : ℝ := 2 / 5
    (let d₂s := branchD2 f₁ f₂ (3 / 5)
     let Es := ![3 / 5, branchY f₁ (3 / 5), branchZ f₁ f₂ d₁ (3 / 5)]
     d₂s = 5428 / 54725 ∧ d₂s ∈ Ioo (branchD2 f₁ f₂ (131 / 200)) (branchD2 f₁ f₂ (99 / 200)) ∧
     Es ∈ interiorOctant ∧ feasibleEquilibrium f₁ f₂ d₁ d₂s Es ∧
     (hpJacobian f₁ f₂ d₁ d₂s Es).IsHurwitzStable ∧
     ∀ r > (0 : ℝ), ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
       ∀ φ : ℝ → Fin 3 → ℝ, ContinuousOn φ (Ici 0) →
         (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (hpField f₁ f₂ d₁ d₂s (φ t)) (Ici 0) t) →
         ‖φ 0 - Es‖ < δ →
         ∀ t ≥ (0 : ℝ), ‖φ t - Es‖ < r ∧
           ‖φ t - Es‖ ≤ K * Real.exp (-α * t) * ‖φ 0 - Es‖) ∧
    (let d₂u := branchD2 f₁ f₂ (9 / 20)
     let Eu := ![9 / 20, branchY f₁ (9 / 20), branchZ f₁ f₂ d₁ (9 / 20)]
     d₂u = 95887 / 914900 ∧ d₂u ∈ Ioo (branchD2 f₁ f₂ (49 / 100)) (branchD2 f₁ f₂ (13 / 31)) ∧
     branchP₂ f₁ f₂ d₁ (9 / 20) < 0 ∧ Eu ∈ interiorOctant ∧ feasibleEquilibrium f₁ f₂ d₁ d₂u Eu ∧
     ¬ (hpJacobian f₁ f₂ d₁ d₂u Eu).IsHurwitzStable ∧
     ¬ ODE.IsLyapunovStable (hpField f₁ f₂ d₁ d₂u) Eu) := by
  intro f₁ f₂ d₁
  rcases table1_hypotheses with ⟨⟨hf₁, hp₁⟩, ⟨hf₂, hp₂⟩, _⟩
  have hanti := strictAntiOn_branchD2 hp₁ hf₂ (xS := 13 / 31) (by norm_num)
    table1_thresholds.2.1.2.2.1
  have hs_d2 : branchD2 f₁ f₂ (3 / 5) = 5428 / 54725 := by
    rw [branchD2_def, branchY_def, perCapita_hollingII (by norm_num) (by norm_num)]
    dsimp [f₂]; rw [hollingII_def]; norm_num
  have hs_cert := table1_evalChain_cert 3 5 3 5 (x := 3 / 5) (by norm_num)
  obtain ⟨hs_oct, hs_feq, hs_H, hs_dec⟩ := branch_localExpDecay hf₁ hp₁ hf₂ hp₂
    (x := 3 / 5) (by norm_num) (by rw [hollingII_def]; norm_num)
    (RInt.zero_lt (by decide) hs_cert.1) (RInt.zero_lt (by decide) hs_cert.2.2.1)
    (RInt.zero_lt (by decide) hs_cert.2.2.2.1)
  have hu_d2 : branchD2 f₁ f₂ (9 / 20) = 95887 / 914900 := by
    rw [branchD2_def, branchY_def, perCapita_hollingII (by norm_num) (by norm_num)]
    dsimp [f₂]; rw [hollingII_def]; norm_num
  have hu_cert := table1_evalChain_cert 9 20 9 20 (x := 9 / 20) (by norm_num)
  have hu_P2 := RInt.lt_zero (by decide) hu_cert.1
  obtain ⟨hu_oct, hu_feq, hu_notH, hu_notL⟩ :=
    not_isLyapunovStable_branch_of_P₂_neg hf₁ hp₁ hf₂ hp₂ (x := 9 / 20) (by norm_num)
      (by rw [hollingII_def]; norm_num) hu_P2
  exact ⟨⟨hs_d2,
      ⟨hanti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num),
       hanti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)⟩,
      hs_oct, hs_feq, hs_H, hs_dec⟩,
    ⟨hu_d2,
      ⟨hanti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num),
       hanti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)⟩,
      hu_P2, hu_oct, hu_feq, hu_notH, hu_notL⟩⟩

/-- **Section 5.1 (Rolle witness and `x = 1/2` sign contrast on Table 1)**: between Table 1's two
Hopf bifurcation thresholds `d₂^{H2} < d₂^{H1}`, Rolle's theorem yields `c ∈ (d₂^{H2}, d₂^{H1})`
with `deriv Δ c = 0`; moreover, at `x = 1/2` (`d₂ = 943/9080`), `deriv Δ d₂ < 0` whereas the
expression `z_* f₂'(y_*) (f₁(x_*) - d₁ - z_* f₂'(y_*))` is strictly positive. -/
theorem table1_delta_deriv_zero :
    let f₁ := hollingII (498 / 100) (62 / 10); let f₂ := hollingII (46 / 100) 2; let d₁ : ℝ := 2 / 5
    let P₂ : ℝ → ℝ := fun d ↦ branchP₂ f₁ f₂ d₁ (branchX f₁ f₂ (13 / 31) d)
    let P₁ : ℝ → ℝ := fun d ↦ branchP₁ f₁ f₂ d₁ (branchX f₁ f₂ (13 / 31) d)
    let P₀ : ℝ → ℝ := fun d ↦ branchP₀ f₁ f₂ d₁ (branchX f₁ f₂ (13 / 31) d)
    let Δ := liuDelta P₂ P₁ P₀
    (∃ d₂H2 ∈ Ioo (branchD2 f₁ f₂ (33 / 50)) (branchD2 f₁ f₂ (131 / 200)),
      ∃ d₂H1 ∈ Ioo (branchD2 f₁ f₂ (99 / 200)) (branchD2 f₁ f₂ (49 / 100)),
        d₂H2 < d₂H1 ∧ liuCriterion P₂ P₁ P₀ d₂H2 ∧ liuCriterion P₂ P₁ P₀ d₂H1 ∧
        ∃ c ∈ Ioo d₂H2 d₂H1, deriv Δ c = 0) ∧
    (let d₂h := branchD2 f₁ f₂ (1 / 2); let yh := branchY f₁ (1 / 2)
     let zh := branchZ f₁ f₂ d₁ (1 / 2)
     deriv Δ d₂h < 0 ∧ 0 < zh * deriv f₂ yh * (f₁ (1 / 2) - d₁ - zh * deriv f₂ yh)) := by
  intro f₁ f₂ d₁ P₂ P₁ P₀ Δ
  rcases table1_hypotheses with ⟨⟨hf₁, hp₁⟩, ⟨hf₂, hp₂⟩, _⟩
  have htanS := table1_thresholds.2.1.2.2.1
  have hanti := strictAntiOn_branchD2 hp₁ hf₂ (xS := 13 / 31) (by norm_num) htanS
  obtain ⟨d₂H2, hd₂H2, d₂H1, hd₂H1, _, hlt, hltS, hliu2, hliu1⟩ := table1_hopf_thresholds
  have hcont : ContinuousOn Δ (Icc d₂H2 d₂H1) := fun d hd ↦ by
    have hd' : d ∈ Ioo 0 (branchD2 f₁ f₂ (13 / 31)) :=
      ⟨(branchD2_pos hp₁ hf₂ (by norm_num) (by norm_num)).trans (hd₂H2.1.trans_le hd.1),
       hd.2.trans_lt hltS⟩
    obtain ⟨hx_mem, _⟩ := branchX_spec hp₁ hf₂ (xS := 13 / 31) (by norm_num) htanS hd'
    have heq : Δ = fun t ↦ branchDelta f₁ f₂ d₁ (branchX f₁ f₂ (13 / 31) t) :=
      funext fun t ↦ by simp only [Δ, liuDelta_apply, branchDelta_apply, P₂, P₁, P₀]
    rw [heq]
    exact ((differentiableAt_branchDelta hf₁ hp₁ hf₂ hp₂
      (le_trans (by norm_num) hx_mem.1.le) hx_mem.2.le).continuousAt.comp
      (continuousAt_branchX hp₁ hf₂ (xS := 13 / 31) (by norm_num) htanS hd')).continuousWithinAt
  have hΔ_eq : Δ d₂H2 = Δ d₂H1 := by
    rw [liuCriterion_iff] at hliu2 hliu1; exact hliu2.2.2.1.trans hliu1.2.2.1.symm
  obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hlt hcont hΔ_eq
  set d₂h := branchD2 f₁ f₂ (1 / 2); set yh := branchY f₁ (1 / 2)
  set zh := branchZ f₁ f₂ d₁ (1 / 2)
  have hd2h_range : d₂h ∈ Ioo 0 (branchD2 f₁ f₂ (13 / 31)) :=
    ⟨branchD2_pos hp₁ hf₂ (by norm_num) (by norm_num),
     hanti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)⟩
  have hXh : branchX f₁ f₂ (13 / 31) d₂h = 1 / 2 :=
    branchX_eq_of_mem hp₁ hf₂ (xS := 13 / 31) (by norm_num) htanS (by norm_num)
  have hev_Δ : Δ =ᶠ[𝓝 d₂h] fun t ↦ branchDelta f₁ f₂ d₁ (branchX f₁ f₂ (13 / 31) t) :=
    Eventually.of_forall fun t ↦ by simp only [Δ, liuDelta_apply, branchDelta_apply, P₂, P₁, P₀]
  have hdiffΔ : HasDerivAt (branchDelta f₁ f₂ d₁) (deriv (branchDelta f₁ f₂ d₁) (1 / 2))
      (branchX f₁ f₂ (13 / 31) d₂h) := by
    rw [hXh]
    exact (differentiableAt_branchDelta hf₁ hp₁ hf₂ hp₂ (by norm_num) (by norm_num)).hasDerivAt
  have hc_half := table1_evalChain_cert 1 2 1 2 (x := 1 / 2) (by norm_num)
  have hderiv_neg : deriv Δ d₂h < 0 := by
    rw [hev_Δ.deriv_eq, deriv_comp_branchX hp₁ hf₂ (xS := 13 / 31) (by norm_num) htanS
      hd2h_range hdiffΔ, hXh]
    exact div_neg_of_pos_of_neg (RInt.zero_lt (by decide) hc_half.2.2.2.2)
      (deriv_branchD2_neg_of_mem_Ioo hp₁ hf₂ (xS := 13 / 31) (by norm_num) htanS (by norm_num))
  have hyh_eq : yh = 205 / 498 := by
    dsimp [yh]; rw [branchY_def, perCapita_hollingII (by norm_num) (by norm_num)]; norm_num
  have hzh_eq : zh = 192950 / 234807 := by
    dsimp [zh]
    rw [branchZ_def, show branchY f₁ (1 / 2) = yh from rfl, hyh_eq,
      perCapita_hollingII (by norm_num) (by norm_num)]
    dsimp [f₁, d₁]; rw [hollingII_def]; norm_num
  have hrhs_pos : 0 < zh * deriv f₂ yh * (f₁ (1 / 2) - d₁ - zh * deriv f₂ yh) := by
    rw [hzh_eq, hyh_eq, deriv_hollingII (by norm_num) (by norm_num)]
    dsimp [f₁, d₁]; rw [hollingII_def]; norm_num
  exact ⟨⟨d₂H2, hd₂H2, d₂H1, hd₂H1, hlt, hliu2, hliu1, c, hc, hdc⟩, hderiv_neg, hrhs_pos⟩

/-! ### 3. Section 5.2: Ivlev Parameter Set (Table 2) -/

private lemma hasDerivAt_perCapita_ivlev_zero {a b : ℝ} (hb : 0 < b) :
    HasDerivAt (perCapita (ivlev a b)) (-a * b ^ 2 / 2) 0 := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]; intro ε hε
  let C : ℝ := |a| * (2 / 9) * b ^ 3 + 1; have hC : 0 < C := by positivity
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min (one_div_pos.mpr hb) (div_pos hε hC))] with
    t ht ht0
  rw [mem_compl_iff, mem_singleton_iff] at ht0
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have ht_b : |-b * t| ≤ 1 := by
    rw [abs_mul, abs_neg, abs_of_pos hb]
    exact (mul_le_mul_of_nonneg_left (lt_of_lt_of_le ht (min_le_left _ _)).le hb.le).trans
      (by rw [mul_one_div_cancel hb.ne'])
  have hbd := Real.exp_bound (x := -b * t) ht_b (n := 3) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, (-b * t) ^ m / (m.factorial : ℝ) =
      1 + (-b * t) + (-b * t) ^ 2 / 2 := by simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hbd
  have hslope_eq : slope (perCapita (ivlev a b)) 0 t - (-a * b ^ 2 / 2) =
      -a * (Real.exp (-b * t) - (1 + (-b * t) + (-b * t) ^ 2 / 2)) / t ^ 2 := by
    rw [slope_def_field, sub_zero, perCapita_of_ne_zero _ ht0, perCapita_zero, deriv_ivlev]
    simp only [mul_zero, Real.exp_zero, mul_one, ivlev_def]; field_simp [ht0]; ring
  rw [Real.dist_eq, hslope_eq, abs_div, abs_mul, abs_neg, abs_pow]
  have herr_eq : |-b * t| ^ 3 * (↑(Nat.succ 3) / (↑(Nat.factorial 3) * (↑(3 : ℕ) : ℝ))) =
      (2 / 9 : ℝ) * b ^ 3 * |t| ^ 3 := by
    rw [abs_mul, abs_neg, abs_of_pos hb, mul_pow]; norm_num [Nat.factorial]; ring
  rw [herr_eq] at hbd
  have ht2_pos : 0 < |t| ^ 2 := sq_pos_of_pos (abs_pos.mpr ht0)
  calc |a| * |Real.exp (-b * t) - (1 + (-b * t) + (-b * t) ^ 2 / 2)| / |t| ^ 2
      ≤ |a| * ((2 / 9 : ℝ) * b ^ 3 * |t| ^ 3) / |t| ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbd (abs_nonneg _)) ht2_pos.le
    _ = |a| * (2 / 9) * b ^ 3 * |t| := by field_simp [ht2_pos.ne']
    _ ≤ C * |t| := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (abs_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left (lt_of_lt_of_le ht (min_le_right _ _)) hC
    _ = ε := mul_div_cancel₀ _ hC.ne'

/-- **Section 5.2 (Table 2 hypotheses)**: the Ivlev parameter set
`a₁ = 67/100`, `b₁ = 5349/1000`, `a₂ = 1647/10000`, `b₂ = 2457/1000`, `d₁ = 2/5` satisfies
`FunctionalResponseHyp` and `PerCapitaHyp`, `0 < d₁ < f₁(1)` (via `Real.add_one_lt_exp`),
`f̃₁'(0) / f̃₁(0) < -1`, instability of `E₁`, and existence and uniqueness of the boundary
equilibrium `E_b`. -/
theorem table2_hypotheses :
    let f₁ := ivlev (67 / 100) (5349 / 1000); let f₂ := ivlev (1647 / 10000) (2457 / 1000)
    let d₁ : ℝ := 2 / 5
    (FunctionalResponseHyp f₁ (67 / 100) ∧ PerCapitaHyp f₁) ∧
    (FunctionalResponseHyp f₂ (1647 / 10000) ∧ PerCapitaHyp f₂) ∧
    (0 < d₁ ∧ d₁ < f₁ 1) ∧ deriv (perCapita f₁) 0 / perCapita f₁ 0 < -1 ∧
    (∀ d₂ : ℝ, ¬ ODE.IsLyapunovStable (hpField f₁ f₂ d₁ d₂) E₁) ∧
    (∀ d₂ : ℝ, ∃! p : Fin 3 → ℝ,
      feasibleEquilibrium f₁ f₂ d₁ d₂ p ∧ 0 < p 0 ∧ 0 < p 1 ∧ p 2 = 0) := by
  intro f₁ f₂ d₁
  have hf₁ := functionalResponseHyp_ivlev (a := 67 / 100) (b := 5349 / 1000)
    (by norm_num) (by norm_num)
  have hp₁ := perCapitaHyp_ivlev (a := 67 / 100) (b := 5349 / 1000) (by norm_num) (by norm_num)
  have hf₂ := functionalResponseHyp_ivlev (a := 1647 / 10000) (b := 2457 / 1000)
    (by norm_num) (by norm_num)
  have hp₂ := perCapitaHyp_ivlev (a := 1647 / 10000) (b := 2457 / 1000) (by norm_num) (by norm_num)
  have hf1_1 : d₁ < f₁ 1 := by
    have hexp : (6349 / 1000 : ℝ) < Real.exp (5349 / 1000) := by
      simpa only [show (5349 / 1000 : ℝ) + 1 = 6349 / 1000 by norm_num] using
        Real.add_one_lt_exp (x := (5349 / 1000 : ℝ)) (by norm_num)
    have hinv : Real.exp (-(5349 / 1000 : ℝ)) < 1000 / 6349 := by
      rw [Real.exp_neg]; simpa using inv_strictAnti₀ (by norm_num) hexp
    dsimp [f₁, d₁]; rw [ivlev_def]; nlinarith
  have hslope : deriv (perCapita f₁) 0 / perCapita f₁ 0 < -1 := by
    rw [(hasDerivAt_perCapita_ivlev_zero (a := 67 / 100) (b := 5349 / 1000) (by norm_num)).deriv,
      perCapita_zero, deriv_ivlev]
    simp; norm_num
  have hE1 : ∀ d₂ : ℝ, ¬ ODE.IsLyapunovStable (hpField f₁ f₂ d₁ d₂) E₁ := fun d₂ ↦
    not_isLyapunovStable_E₁ hf₂.zero_at_zero ((hf₁.contDiffAt_two 1 zero_le_one).of_le one_le_two)
      ((hf₂.contDiffAt_two 0 le_rfl).of_le one_le_two) hf1_1
  have hEb_uniq : ∀ d₂ : ℝ, ∃! p : Fin 3 → ℝ,
      feasibleEquilibrium f₁ f₂ d₁ d₂ p ∧ 0 < p 0 ∧ 0 < p 1 ∧ p 2 = 0 := fun d₂ ↦
    (existsUnique_boundaryEquilibrium_iff hf₁ (d₁ := d₁) (d₂ := d₂) (by norm_num)).mpr
      (by rw [min_eq_left (hf₁.lt_asymptote zero_le_one).le]; exact hf1_1)
  exact ⟨⟨hf₁, hp₁⟩, ⟨hf₂, hp₂⟩, ⟨by norm_num [d₁], hf1_1⟩, hslope, hE1, hEb_uniq⟩

private def subBox3 (A B : RInt × RInt × RInt) : Bool :=
  A.1.subBox B.1 && A.2.1.subBox B.2.1 && A.2.2.subBox B.2.2

private lemma subBox3_mem {A B : RInt × RInt × RInt} {x y z : ℝ}
    (h : subBox3 A B = true) (hx : A.1.mem x) (hy : A.2.1.mem y) (hz : A.2.2.mem z) :
    B.1.mem x ∧ B.2.1.mem y ∧ B.2.2.mem z := by
  simp only [subBox3, Bool.and_eq_true] at h
  exact ⟨RInt.subBox_mem h.1.1 hx, RInt.subBox_mem h.1.2 hy, RInt.subBox_mem h.2 hz⟩

private def table2BoxOk (a₁ b₁ a₂ b₂ : ℤ) (f₁t : RInt × RInt × RInt) (Iy : RInt)
    (f₂t : RInt × RInt × RInt) : Bool :=
  let I := RInt.span a₁ b₁ a₂ b₂
  let ev1 := evalIvlev 67 100 5349 1000 4 7 I
  let ev2 := evalIvlev 1647 10000 2457 1000 2 6 Iy
  evalIvlevOk 5349 1000 4 7 I && subBox3 ev1 f₁t &&
    decide (0 < f₁t.1.lo) && ((I.mul ((RInt.rat 1 1).sub I)).div f₁t.1).subBox Iy &&
    evalIvlevOk 2457 1000 2 6 Iy && subBox3 ev2 f₂t && evalChainOk f₁t f₂t

private lemma table2_evalChain_cert (a₁ b₁ a₂ b₂ : ℤ) (f₁t : RInt × RInt × RInt) (Iy : RInt)
    (f₂t : RInt × RInt × RInt) {x : ℝ} (hx : x ∈ Icc ((a₁ : ℝ) / b₁) ((a₂ : ℝ) / b₂))
    (hok : (0 < b₁ ∧ 0 < b₂ ∧ 0 < a₁ ∧ a₂ < b₂ ∧
      table2BoxOk a₁ b₁ a₂ b₂ f₁t Iy f₂t = true) := by decide) :
    let f₁ := ivlev (67 / 100) (5349 / 1000)
    let f₂ := ivlev (1647 / 10000) (2457 / 1000)
    let d₁ : ℝ := 2 / 5
    let out := evalChain f₁t f₂t 2 5 (RInt.span a₁ b₁ a₂ b₂)
    out.d₂.mem (branchD2 f₁ f₂ x) ∧ out.z.mem (branchZ f₁ f₂ d₁ x) ∧
      out.a₁₁.mem (1 - 2 * x - branchY f₁ x * deriv f₁ x) ∧ out.P₂.mem (branchP₂ f₁ f₂ d₁ x) ∧
      out.P₁.mem (branchP₁ f₁ f₂ d₁ x) ∧ out.P₀.mem (branchP₀ f₁ f₂ d₁ x) ∧
      out.Δ.mem (branchDelta f₁ f₂ d₁ x) ∧ out.Δ'.mem (deriv (branchDelta f₁ f₂ d₁) x) := by
  rcases hok with ⟨hb₁, hb₂, ha, hb, hok⟩
  have hx0 : 0 < x := lt_of_lt_of_le (div_pos (by exact_mod_cast ha) (by exact_mod_cast hb₁)) hx.1
  have hx1 : x < 1 :=
    lt_of_le_of_lt hx.2 ((div_lt_one (by exact_mod_cast hb₂)).mpr (by exact_mod_cast hb))
  rcases table2_hypotheses with ⟨⟨hf₁, hp₁⟩, ⟨hf₂, hp₂⟩, _⟩
  simp only [table2BoxOk, Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hok1, hs1⟩, hf1p⟩, hsy⟩, hok2⟩, hs2⟩, hokc⟩
  have hxI := RInt.span_mem hb₁ hb₂ hx
  obtain ⟨ev10, ev11, ev12⟩ := evalIvlev_sound (aN := 67) (aD := 100) (bN := 5349) (bD := 1000)
    (by norm_num) (by norm_num) hxI hok1
  simp only [Int.cast_ofNat] at ev10 ev11 ev12
  obtain ⟨hf10, hf11, hf12⟩ := subBox3_mem hs1 ev10 ev11 ev12
  have hbr := branch_eq_evalChainR hf₁ hp₁ hf₂ hp₂ (d₁ := (2 / 5 : ℝ)) ⟨hx0, hx1⟩
  have hyI : Iy.mem (branchY (ivlev (67 / 100) (5349 / 1000)) x) := by
    rw [hbr.1]
    exact RInt.subBox_mem hsy (RInt.div_mem (of_decide_eq_true hf1p)
      (RInt.mul_mem hxI (RInt.sub_mem (by simpa using RInt.rat_mem (a := 1) (b := 1) one_pos) hxI))
      hf10)
  obtain ⟨ev20, ev21, ev22⟩ := evalIvlev_sound (aN := 1647) (aD := 10000) (bN := 2457) (bD := 1000)
    (by norm_num) (by norm_num) hyI hok2
  simp only [Int.cast_ofNat] at ev20 ev21 ev22
  obtain ⟨hf20, hf21, hf22⟩ := subBox3_mem hs2 ev20 ev21 ev22
  have hch := evalChain_sound (d1N := 2) (d1D := 5) (by norm_num) hxI hf10 hf11 hf12
    hf20 hf21 hf22 hokc
  simp only [Int.cast_ofNat] at hch
  rcases hbr with ⟨_, hd2eq, hzeq, ha11eq, hP2eq, hP1eq, hP0eq, hΔeq, hΔd⟩
  exact ⟨hd2eq ▸ hch.1, hzeq ▸ hch.2.1, ha11eq ▸ hch.2.2.1, hP2eq ▸ hch.2.2.2.1,
    hP1eq ▸ hch.2.2.2.2.1, hP0eq ▸ hch.2.2.2.2.2.1, hΔeq ▸ hch.2.2.2.2.2.2.1,
    hΔd.deriv ▸ hch.2.2.2.2.2.2.2⟩

private abbrev mkB (a b c d e f : ℤ) : RInt × RInt × RInt := (⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩)
private abbrev boxF1_4249 := mkB 60097237 60097376 36922139 36922879 (-197500475) (-197496525)
private abbrev boxY_4249 : RInt := ⟨40660675, 40660772⟩
private abbrev boxF2_4249 := mkB 10404805 10405192 14901234 14902182 (-36614662) (-36612332)
private abbrev boxF1_17_40 := mkB 60100928 60101067 36902396 36903135 (-197394868) (-197390918)
private abbrev boxF1_S := mkB 60097237 60101067 36902396 36922879 (-197500475) (-197390918)
private abbrev boxY_S : RInt := ⟨40651108, 40670341⟩
private abbrev boxF2_S := mkB 10403380 10406618 14897731 14905684 (-36623266) (-36603726)
private abbrev boxF1_46 := mkB 61278765 61278955 30601872 30602884 (-163694824) (-163689417)
private abbrev boxY_46 : RInt := ⟨40535939, 40536067⟩
private abbrev boxF2_46 := mkB 10386195 10386581 14946962 14947909 (-36727012) (-36724686)
private abbrev boxF1_51 := mkB 62621245 62621523 23420475 23421960 (-125284063) (-125276126)
private abbrev boxY_51 : RInt := ⟨39906407, 39906587⟩
private abbrev boxF2_51 := mkB 10291391 10291760 15179936 15180842 (-37299328) (-37297103)
private abbrev boxF1_52 := mkB 62849276 62849575 22200626 22202218 (-118759662) (-118751149)
private abbrev boxY_52 : RInt := ⟨39713872, 39714064⟩
private abbrev boxF2_52 := mkB 10262102 10262466 15251912 15252805 (-37476142) (-37473949)
private abbrev boxF1_H1 := mkB 62621245 62849575 22200626 23421960 (-125284063) (-118751149)
private abbrev boxY_H1 : RInt := ⟨38950143, 40689069⟩
private abbrev boxF2_H1 := mkB 10144545 10409407 14890877 15541642 (-38185814) (-36586887)
private abbrev boxF1_56 := mkB 63648647 63649029 17924346 17926386 (-95888238) (-95877329)
private abbrev boxY_56 : RInt := ⟨38712295, 38712530⟩
private abbrev boxF2_56 := mkB 10107481 10107816 15631886 15632708 (-38409563) (-38407545)
private abbrev boxF1_60 := mkB 64294018 64294492 14471763 14474294 (-77422998) (-77409463)
private abbrev boxY_60 : RInt := ⟨37328236, 37328514⟩
private abbrev boxF2_60 := mkB 9887449 9887746 16172599 16173328 (-39737867) (-39736078)
private abbrev boxF1_61 := mkB 64434911 64435407 13718008 13720661 (-73391816) (-73377629)
private abbrev boxY_61 : RInt := ⟨36920694, 36920981⟩
private abbrev boxF2_61 := mkB 9821219 9821506 16335352 16336055 (-40137687) (-40135960)
private abbrev boxF1_H2 := mkB 64294018 64435407 13718008 14474294 (-77422998) (-73377629)
private abbrev boxY_H2 : RInt := ⟨36315437, 37950656⟩
private abbrev boxF2_H2 := mkB 9721625 9987598 15927262 16580757 (-40738919) (-39133283)

private lemma saddleNode_numerator_strictAnti {f₁ : ℝ → ℝ} (hp₁ : PerCapitaHyp f₁) :
    StrictAntiOn (fun x ↦ -perCapita f₁ x - (1 - x) * deriv (perCapita f₁) x) (Icc 0 1) := by
  let G : ℝ → ℝ := fun x ↦ -perCapita f₁ x - (1 - x) * deriv (perCapita f₁) x
  have hG_deriv : ∀ x ≥ (0 : ℝ), HasDerivAt G (-(1 - x) * deriv (deriv (perCapita f₁)) x) x :=
    fun x hx ↦ by
      have h1x : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by simp)
      have h2' := ((hp₁.contDiffAt_two x hx).derivWithin (m := 1) (by norm_num)).differentiableAt
        (by norm_num)
      exact ((hp₁.differentiableAt hx).hasDerivAt.neg.sub (h1x.mul h2'.hasDerivAt)).congr_deriv
        (by ring)
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    (fun x hx ↦ (hG_deriv x hx.1).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [(hG_deriv x hx.1.le).deriv]
  have := hp₁.second_deriv_pos x hx.1.le; nlinarith [hx.2]

private lemma branchA11_eq_G {f₁ : ℝ → ℝ} (hf₁0 : f₁ 0 = 0) (hp₁ : PerCapitaHyp f₁)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    1 - 2 * x - branchY f₁ x * deriv f₁ x =
      x * (-perCapita f₁ x - (1 - x) * deriv (perCapita f₁) x) / perCapita f₁ x := by
  have hpc := hp₁.pos_of_nonneg hx.1.le
  have hroot : 1 - x = branchY f₁ x * perCapita f₁ x := by
    rw [branchY_def, div_mul_cancel₀ _ hpc.ne']
  rw [one_sub_two_mul_sub_mul_deriv_eq hf₁0 hp₁ hx.1.le hroot, branchY_def]
  field_simp [hpc.ne']; ring

/-- **Section 5.2 (Table 2 thresholds)**: unique boundary equilibrium prey coordinate
`x_b ∈ (0.16991, 531/3125)` with `y_b = x_b (1 - x_b) / d₁` and
`d₂^T ∈ (0.09544, 0.09545)`, and unique saddle-node threshold
`x_*^S ∈ (0.4249, 17/40)` with `0 < y_*^S`, `0 < z_*^S`, and `d₂^S ∈ (0.1040, 0.1041)`
(`d₂^T < d₂^S`). -/
theorem table2_thresholds :
    let f₁ := ivlev (67 / 100) (5349 / 1000); let f₂ := ivlev (1647 / 10000) (2457 / 1000)
    let d₁ : ℝ := 2 / 5
    (∃! xb : ℝ, 0 < xb ∧ f₁ xb = d₁) ∧
    (∃ xb ∈ Ioo (16991 / 100000 : ℝ) (531 / 3125),
      f₁ xb = d₁ ∧ branchY f₁ xb = xb * (1 - xb) / d₁ ∧
      branchD2 f₁ f₂ xb ∈ Ioo (9544 / 100000 : ℝ) (9545 / 100000)) ∧
    (∃! xS : ℝ, xS ∈ Ioo 0 1 ∧ branchY f₁ xS * deriv (perCapita f₁) xS = -1) ∧
    (∃ xS ∈ Ioo (4249 / 10000 : ℝ) (17 / 40),
      branchY f₁ xS * deriv (perCapita f₁) xS = -1 ∧ 0 < branchY f₁ xS ∧
      0 < branchZ f₁ f₂ d₁ xS ∧ branchD2 f₁ f₂ xS ∈ Ioo (1040 / 10000 : ℝ) (1041 / 10000)) := by
  intro f₁ f₂ d₁
  rcases table2_hypotheses with ⟨⟨hf₁, hp₁⟩, ⟨hf₂, hp₂⟩, ⟨hd₁_pos, hf1_1⟩, hslope, _⟩
  have hxb_uniq := hf₁.existsUnique_root hd₁_pos (hf1_1.trans (hf₁.lt_asymptote zero_le_one))
  obtain ⟨xb, ⟨hxb_pos, hf1_xb⟩, _⟩ := id hxb_uniq
  have hxa_bnd := evalIvlev_sound (aN := 67) (aD := 100) (bN := 5349) (bD := 1000) (m := 4) (n := 7)
    (by norm_num) (by norm_num) (RInt.rat_mem (a := 16991) (b := 100000) (by norm_num)) (by decide)
  have hxb_bnd := evalIvlev_sound (aN := 67) (aD := 100) (bN := 5349) (bD := 1000) (m := 4) (n := 7)
    (by norm_num) (by norm_num) (RInt.rat_mem (a := 531) (b := 3125) (by norm_num)) (by decide)
  simp only [Int.cast_ofNat] at hxa_bnd hxb_bnd
  have hfa_lt : f₁ (16991 / 100000) < d₁ :=
    RInt.lt_rat (a := 2) (b := 5) (by norm_num) hxa_bnd.1 (by decide)
  have hfb_gt : d₁ < f₁ (531 / 3125) :=
    RInt.rat_lt (a := 2) (b := 5) (by norm_num) hxb_bnd.1 (by decide)
  have hxb_lo : (16991 / 100000 : ℝ) < xb := by
    by_contra hle; push Not at hle
    have := hf₁.strictMonoOn.monotoneOn hxb_pos.le (by norm_num) hle; linarith
  have hxb_hi : xb < 531 / 3125 := by
    by_contra hle; push Not at hle
    have := hf₁.strictMonoOn.monotoneOn (by norm_num) hxb_pos.le hle; linarith
  have hyb_eq : branchY f₁ xb = xb * (1 - xb) / d₁ := by
    rw [branchY_def, perCapita_of_ne_zero f₁ hxb_pos.ne', show f₁ xb = d₁ from hf1_xb]
    field_simp [hxb_pos.ne', hd₁_pos.ne']
  have hxI_xb := RInt.span_mem (a₁ := 16991) (b₁ := 100000) (a₂ := 531) (b₂ := 3125)
    (by norm_num) (by norm_num) (by norm_num; exact ⟨hxb_lo.le, hxb_hi.le⟩)
  have hyb_mem := RInt.div_mem (B := RInt.rat 2 5) (by decide)
    (RInt.mul_mem hxI_xb (RInt.sub_mem (by simpa using RInt.rat_mem (a := 1) (b := 1) one_pos)
      hxI_xb))
    (by simpa [d₁] using RInt.rat_mem (a := 2) (b := 5) (by norm_num))
  rw [← hyb_eq] at hyb_mem
  have hd2T_bnd := evalIvlev_sound (aN := 1647) (aD := 10000) (bN := 2457) (bD := 1000)
    (m := 2) (n := 6) (by norm_num) (by norm_num) hyb_mem (by decide)
  simp only [Int.cast_ofNat] at hd2T_bnd
  have hd2T_mem : branchD2 f₁ f₂ xb ∈ Ioo (9544 / 100000 : ℝ) (9545 / 100000) := by
    rw [branchD2_def]
    exact ⟨RInt.rat_lt (a := 9544) (b := 100000) (by norm_num) hd2T_bnd.1 (by decide),
      RInt.lt_rat (a := 9545) (b := 100000) (by norm_num) hd2T_bnd.1 (by decide)⟩
  obtain ⟨xS, ⟨hxS, hyS_pos, _, _, htanS, _⟩, _⟩ := existsUnique_saddleNodeThreshold hp₁ hf₂ hslope
  have hyS_pos' : 0 < branchY f₁ xS := by simpa only [← branchY_def] using hyS_pos
  have htanS' : branchY f₁ xS * deriv (perCapita f₁) xS = -1 := by
    simpa only [← branchY_def] using htanS
  have hanti_G := saddleNode_numerator_strictAnti hp₁
  have hG_zero : ∀ x : ℝ, x ∈ Ioo 0 1 → branchY f₁ x * deriv (perCapita f₁) x = -1 →
      -perCapita f₁ x - (1 - x) * deriv (perCapita f₁) x = 0 := fun x hx htan ↦ by
    have hpc := (hp₁.pos_of_nonneg hx.1.le).ne'
    rw [branchY_def, div_mul_eq_mul_div, div_eq_iff hpc] at htan; linarith
  have hG_S := hG_zero xS hxS htanS'
  have hxS_uniq' : ∃! xS : ℝ, xS ∈ Ioo 0 1 ∧ branchY f₁ xS * deriv (perCapita f₁) xS = -1 := by
    refine ⟨xS, ⟨hxS, htanS'⟩, fun x' ⟨hx', htan'⟩ ↦ ?_⟩
    have hG' := hG_zero x' hx' htan'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hanti_G ⟨hx'.1.le, hx'.2.le⟩ ⟨hxS.1.le, hxS.2.le⟩ hlt; linarith
    · have := hanti_G ⟨hxS.1.le, hxS.2.le⟩ ⟨hx'.1.le, hx'.2.le⟩ hgt; linarith
  have hsa_cert := table2_evalChain_cert 4249 10000 4249 10000 boxF1_4249 boxY_4249 boxF2_4249
    (x := 4249 / 10000) (by norm_num)
  have hsb_cert := table2_evalChain_cert 17 40 17 40 boxF1_17_40 boxY_4249 boxF2_4249
    (x := 17 / 40) (by norm_num)
  have hxS_lo : (4249 / 10000 : ℝ) < xS := by
    have ha11 := RInt.zero_lt (by decide) hsa_cert.2.2.1
    rw [branchA11_eq_G hf₁.zero_at_zero hp₁ (by norm_num)] at ha11
    have hpc := hp₁.pos_of_nonneg (u := 4249 / 10000) (by norm_num)
    have hG_pos : 0 < -perCapita f₁ (4249 / 10000) -
        (1 - 4249 / 10000) * deriv (perCapita f₁) (4249 / 10000) := by
      have hm := (div_pos_iff_of_pos_right hpc).mp ha11; nlinarith
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hG_pos; linarith
    · have := hanti_G ⟨hxS.1.le, hxS.2.le⟩ (by norm_num) hlt; linarith
  have hxS_hi : xS < 17 / 40 := by
    have ha11 := RInt.lt_zero (by decide) hsb_cert.2.2.1
    rw [branchA11_eq_G hf₁.zero_at_zero hp₁ (by norm_num)] at ha11
    have hpc := hp₁.pos_of_nonneg (u := 17 / 40) (by norm_num)
    have hG_neg : -perCapita f₁ (17 / 40) - (1 - 17 / 40) * deriv (perCapita f₁) (17 / 40) < 0 := by
      have hm := (div_neg_iff.mp ha11).resolve_left fun h ↦ hpc.not_gt h.2
      nlinarith [hm.1, hm.2]
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hG_neg; linarith
    · have := hanti_G (by norm_num) ⟨hxS.1.le, hxS.2.le⟩ hlt; linarith
  have hs_box := table2_evalChain_cert 4249 10000 17 40 boxF1_S boxY_S boxF2_S
    (x := xS) (by norm_num; exact ⟨hxS_lo.le, hxS_hi.le⟩)
  refine ⟨hxb_uniq, ⟨xb, ⟨hxb_lo, hxb_hi⟩, hf1_xb, hyb_eq, hd2T_mem⟩, hxS_uniq',
    ⟨xS, ⟨hxS_lo, hxS_hi⟩, htanS', hyS_pos', RInt.zero_lt (by decide) hs_box.2.1,
      ⟨RInt.rat_lt (a := 1040) (b := 10000) (by norm_num) hs_box.1 (by decide),
       RInt.lt_rat (a := 1041) (b := 10000) (by norm_num) hs_box.1 (by decide)⟩⟩⟩

/-- **Section 5.2 (Table 2 Hopf thresholds)**: existence of both Ivlev Hopf bifurcation thresholds
`d₂^{H2}_ivlev ∈ (d₂(61/100), d₂(60/100))` (near `0.09840295`) and
`d₂^{H1}_ivlev ∈ (d₂(52/100), d₂(51/100))` (near `0.10275556`), ordered
`d₂^T < d₂^{H2}_ivlev < d₂^{H1}_ivlev < d₂^S`, both satisfying all four conditions of Liu's Hopf
criterion (`liuCriterion`, including `deriv Δ ≠ 0`). -/
theorem table2_hopf_thresholds :
    let f₁ := ivlev (67 / 100) (5349 / 1000); let f₂ := ivlev (1647 / 10000) (2457 / 1000)
    let d₁ : ℝ := 2 / 5
    ∃ xb ∈ Ioo (16991 / 100000 : ℝ) (531 / 3125),
    ∃ xS ∈ Ioo (4249 / 10000 : ℝ) (17 / 40),
      f₁ xb = d₁ ∧ branchY f₁ xS * deriv (perCapita f₁) xS = -1 ∧
      let P₂ : ℝ → ℝ := fun d ↦ branchP₂ f₁ f₂ d₁ (branchX f₁ f₂ xS d)
      let P₁ : ℝ → ℝ := fun d ↦ branchP₁ f₁ f₂ d₁ (branchX f₁ f₂ xS d)
      let P₀ : ℝ → ℝ := fun d ↦ branchP₀ f₁ f₂ d₁ (branchX f₁ f₂ xS d)
      ∃ d₂H2 ∈ Ioo (branchD2 f₁ f₂ (61 / 100)) (branchD2 f₁ f₂ (60 / 100)),
      ∃ d₂H1 ∈ Ioo (branchD2 f₁ f₂ (52 / 100)) (branchD2 f₁ f₂ (51 / 100)),
        branchD2 f₁ f₂ xb < d₂H2 ∧ d₂H2 < d₂H1 ∧ d₂H1 < branchD2 f₁ f₂ xS ∧
        liuCriterion P₂ P₁ P₀ d₂H2 ∧ liuCriterion P₂ P₁ P₀ d₂H1 := by
  intro f₁ f₂ d₁
  rcases table2_hypotheses with ⟨⟨hf₁, hp₁⟩, ⟨hf₂, hp₂⟩, _⟩
  obtain ⟨_, ⟨xb, hxb, hf1_xb, _, hd2T⟩, _, ⟨xS, hxS, htanS, _, _, hd2S⟩⟩ := table2_thresholds
  have hxS01 : xS ∈ Ioo (0 : ℝ) 1 :=
    ⟨(by norm_num : (0 : ℝ) < 4249 / 10000).trans hxS.1, hxS.2.trans (by norm_num)⟩
  have h51 := table2_evalChain_cert 51 100 51 100 boxF1_51 boxY_51 boxF2_51
    (x := 51 / 100) (by norm_num)
  have h52 := table2_evalChain_cert 52 100 52 100 boxF1_52 boxY_52 boxF2_52
    (x := 52 / 100) (by norm_num)
  have h60 := table2_evalChain_cert 60 100 60 100 boxF1_60 boxY_60 boxF2_60
    (x := 60 / 100) (by norm_num)
  have h61 := table2_evalChain_cert 61 100 61 100 boxF1_61 boxY_61 boxF2_61
    (x := 61 / 100) (by norm_num)
  obtain ⟨d₂H2, hd₂H2, hliu2⟩ := exists_hopf_of_interval hf₁ hp₁ hf₂ hp₂ hxS01 htanS
    (a := 60 / 100) (b := 61 / 100) (by norm_num) (hxS.2.trans (by norm_num)) (by norm_num)
    (Or.inl ⟨RInt.zero_lt (by decide) h60.2.2.2.2.2.2.1,
      RInt.lt_zero (by decide) h61.2.2.2.2.2.2.1⟩)
    fun x hx ↦ by
      have hc := table2_evalChain_cert 60 100 61 100 boxF1_H2 boxY_H2 boxF2_H2 (by simpa using hx)
      exact ⟨RInt.zero_lt (by decide) hc.2.2.2.2.2.1, Or.inl (RInt.zero_lt (by decide) hc.2.2.2.1),
        (RInt.lt_zero (by decide) hc.2.2.2.2.2.2.2).ne⟩
  obtain ⟨d₂H1, hd₂H1, hliu1⟩ := exists_hopf_of_interval hf₁ hp₁ hf₂ hp₂ hxS01 htanS
    (a := 51 / 100) (b := 52 / 100) (by norm_num) (hxS.2.trans (by norm_num)) (by norm_num)
    (Or.inr ⟨RInt.lt_zero (by decide) h51.2.2.2.2.2.2.1,
      RInt.zero_lt (by decide) h52.2.2.2.2.2.2.1⟩)
    fun x hx ↦ by
      have hc := table2_evalChain_cert 51 100 52 100 boxF1_H1 boxY_H1 boxF2_H1 (by simpa using hx)
      exact ⟨RInt.zero_lt (by decide) hc.2.2.2.2.2.1, Or.inl (RInt.zero_lt (by decide) hc.2.2.2.1),
        (RInt.zero_lt (by decide) hc.2.2.2.2.2.2.2).ne'⟩
  have hd2_ord : (9545 / 100000 : ℝ) < branchD2 f₁ f₂ (61 / 100) ∧
      branchD2 f₁ f₂ (60 / 100) < branchD2 f₁ f₂ (52 / 100) ∧
      branchD2 f₁ f₂ (51 / 100) < 1040 / 10000 :=
    ⟨RInt.rat_lt (a := 9545) (b := 100000) (by norm_num) h61.1 (by decide),
     (RInt.lt_rat (a := 1) (b := 10) (by norm_num) h60.1 (by decide)).trans
       (RInt.rat_lt (a := 1) (b := 10) (by norm_num) h52.1 (by decide)),
     RInt.lt_rat (a := 1040) (b := 10000) (by norm_num) h51.1 (by decide)⟩
  exact ⟨xb, hxb, xS, hxS, hf1_xb, htanS, d₂H2, hd₂H2, d₂H1, hd₂H1,
    hd2T.2.trans (hd2_ord.1.trans hd₂H2.1), hd₂H2.2.trans (hd2_ord.2.1.trans hd₂H1.1),
    hd₂H1.2.trans (hd2_ord.2.2.trans hd2S.1), hliu2, hliu1⟩

/-- **Section 5.2 (Table 2 stability witnesses)**:
1. At `x = 56/100` (`d₂ ∈ (d₂(60/100), d₂(52/100))`), `P₂ > 0`, `P₀ > 0`, `Δ > 0`, so `E_•` is
   Hurwitz-stable and locally exponentially decaying.
2. At `x = 46/100` (`d₂ ∈ (d₂(51/100), d₂^S)`), `P₂ < 0`, so `E_•` is neither Hurwitz-stable nor
   Lyapunov-stable. -/
theorem table2_stability_witnesses :
    let f₁ := ivlev (67 / 100) (5349 / 1000); let f₂ := ivlev (1647 / 10000) (2457 / 1000)
    let d₁ : ℝ := 2 / 5
    (let d₂s := branchD2 f₁ f₂ (56 / 100)
     let Es := ![56 / 100, branchY f₁ (56 / 100), branchZ f₁ f₂ d₁ (56 / 100)]
     d₂s ∈ Ioo (branchD2 f₁ f₂ (60 / 100)) (branchD2 f₁ f₂ (52 / 100)) ∧
     Es ∈ interiorOctant ∧ feasibleEquilibrium f₁ f₂ d₁ d₂s Es ∧
     (hpJacobian f₁ f₂ d₁ d₂s Es).IsHurwitzStable ∧
     ∀ r > (0 : ℝ), ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
       ∀ φ : ℝ → Fin 3 → ℝ, ContinuousOn φ (Ici 0) →
         (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (hpField f₁ f₂ d₁ d₂s (φ t)) (Ici 0) t) →
         ‖φ 0 - Es‖ < δ →
         ∀ t ≥ (0 : ℝ), ‖φ t - Es‖ < r ∧
           ‖φ t - Es‖ ≤ K * Real.exp (-α * t) * ‖φ 0 - Es‖) ∧
    (let d₂u := branchD2 f₁ f₂ (46 / 100)
     let Eu := ![46 / 100, branchY f₁ (46 / 100), branchZ f₁ f₂ d₁ (46 / 100)]
     (∃ xS ∈ Ioo (4249 / 10000 : ℝ) (17 / 40),
       branchY f₁ xS * deriv (perCapita f₁) xS = -1 ∧
       d₂u ∈ Ioo (branchD2 f₁ f₂ (51 / 100)) (branchD2 f₁ f₂ xS)) ∧
     branchP₂ f₁ f₂ d₁ (46 / 100) < 0 ∧ Eu ∈ interiorOctant ∧ feasibleEquilibrium f₁ f₂ d₁ d₂u Eu ∧
     ¬ (hpJacobian f₁ f₂ d₁ d₂u Eu).IsHurwitzStable ∧
     ¬ ODE.IsLyapunovStable (hpField f₁ f₂ d₁ d₂u) Eu) := by
  intro f₁ f₂ d₁
  rcases table2_hypotheses with ⟨⟨hf₁, hp₁⟩, ⟨hf₂, hp₂⟩, _⟩
  obtain ⟨_, _, _, ⟨xS, hxS, htanS, _⟩⟩ := table2_thresholds
  have hxS01 : xS ∈ Ioo (0 : ℝ) 1 :=
    ⟨(by norm_num : (0 : ℝ) < 4249 / 10000).trans hxS.1, hxS.2.trans (by norm_num)⟩
  have hanti := strictAntiOn_branchD2 hp₁ hf₂ hxS01.1.le htanS
  have hs_cert := table2_evalChain_cert 56 100 56 100 boxF1_56 boxY_56 boxF2_56
    (x := 56 / 100) (by norm_num)
  have hs_f1_bnd := evalIvlev_sound (aN := 67) (aD := 100) (bN := 5349) (bD := 1000)
    (m := 4) (n := 7) (by norm_num) (by norm_num)
    (RInt.rat_mem (a := 56) (b := 100) (by norm_num)) (by decide)
  simp only [Int.cast_ofNat] at hs_f1_bnd
  obtain ⟨hs_oct, hs_feq, hs_H, hs_dec⟩ := branch_localExpDecay hf₁ hp₁ hf₂ hp₂
    (x := 56 / 100) (by norm_num)
    (RInt.rat_lt (a := 2) (b := 5) (by norm_num) hs_f1_bnd.1 (by decide))
    (RInt.zero_lt (by decide) hs_cert.2.2.2.1) (RInt.zero_lt (by decide) hs_cert.2.2.2.2.2.1)
    (RInt.zero_lt (by decide) hs_cert.2.2.2.2.2.2.1)
  have hu_cert := table2_evalChain_cert 46 100 46 100 boxF1_46 boxY_46 boxF2_46
    (x := 46 / 100) (by norm_num)
  have hu_f1_bnd := evalIvlev_sound (aN := 67) (aD := 100) (bN := 5349) (bD := 1000)
    (m := 4) (n := 7) (by norm_num) (by norm_num)
    (RInt.rat_mem (a := 46) (b := 100) (by norm_num)) (by decide)
  simp only [Int.cast_ofNat] at hu_f1_bnd
  have hu_P2 := RInt.lt_zero (by decide) hu_cert.2.2.2.1
  obtain ⟨hu_oct, hu_feq, hu_notH, hu_notL⟩ :=
    not_isLyapunovStable_branch_of_P₂_neg hf₁ hp₁ hf₂ hp₂ (x := 46 / 100) (by norm_num)
      (RInt.rat_lt (a := 2) (b := 5) (by norm_num) hu_f1_bnd.1 (by decide)) hu_P2
  exact ⟨⟨⟨hanti ⟨(hxS.2.trans (by norm_num)).le, by norm_num⟩
        ⟨(hxS.2.trans (by norm_num)).le, by norm_num⟩ (by norm_num),
      hanti ⟨(hxS.2.trans (by norm_num)).le, by norm_num⟩
        ⟨(hxS.2.trans (by norm_num)).le, by norm_num⟩ (by norm_num)⟩,
      hs_oct, hs_feq, hs_H, hs_dec⟩,
    ⟨⟨xS, hxS, htanS, ⟨hanti ⟨(hxS.2.trans (by norm_num)).le, by norm_num⟩
        ⟨(hxS.2.trans (by norm_num)).le, by norm_num⟩ (by norm_num),
      hanti ⟨le_rfl, hxS01.2.le⟩ ⟨(hxS.2.trans (by norm_num)).le, by norm_num⟩
        (hxS.2.trans (by norm_num))⟩⟩,
      hu_P2, hu_oct, hu_feq, hu_notH, hu_notL⟩⟩

end Papers.arxiv_2307_09128
