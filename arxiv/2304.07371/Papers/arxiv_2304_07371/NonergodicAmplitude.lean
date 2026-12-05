module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex V. Plyukhin, "Nonergodic Brownian
   oscillator: High-frequency response", arXiv:2304.07371 (v1),
   https://arxiv.org/abs/2304.07371, DOI: https://doi.org/10.1103/PhysRevE.107.044107. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07371.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Papers.arxiv_2304_07371.Prelims
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Steady-State Amplitude in Nonergodic Configurations

Closed-form evaluation, removable-singularity extension, positivity, and strict monotonicity of
$A(\lambda, \Lambda)$ from Section 6 of Alex V. Plyukhin, *"Nonergodic Brownian oscillator:
High-frequency response"*, `arXiv:2304.07371v1` (Phys. Rev. E 107, 044107, 2023).

## Main declarations

- `Papers.arxiv_2304_07371.steadyAmplitude_eq_of_gt_critical_ne` (Eq. (32)),
  `Papers.arxiv_2304_07371.steadyAmplitude_eq_of_gt_critical_critDriveRatio` (Eq. (33)),
  `Papers.arxiv_2304_07371.tendsto_steadyAmplitude_critDriveRatio` (Eq. (33)):
  closed form and continuous extension at $\Lambda_0 = 2\lambda^2/\sqrt{4\lambda^2 - 1}$.
- `Papers.arxiv_2304_07371.steadyAmplitude_pos_of_gt_critical`,
  `Papers.arxiv_2304_07371.steadyAmplitude_strictAntiOn_of_gt_critical` (`paper.tex:689-693`):
  positivity and strict monotonic decrease in $\Lambda \ge 1$.
- `Papers.arxiv_2304_07371.erratum_amp4_nonsingular_at_sq_ratio`:
  verification of the missing square root on $\Lambda_0$ in `paper.tex:678`; see
  `Papers/arxiv_2304_07371/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2304_07371

/-! ### Shared parameter bounds, denominator estimates, and integrability -/

/-- Supercritical bound $1 / 2 < \lambda^2$ when $0 < \lambda$ and $\lambda_c < \lambda$. -/
lemma half_lt_sq_of_gt_criticalDimlessFreq {l : ℝ} (hl0 : 0 < l)
    (hl : criticalDimlessFreq < l) : 1 / 2 < l ^ 2 := by
  rw [criticalDimlessFreq_def, one_div_lt (Real.sqrt_pos.mpr two_pos) hl0] at hl
  have hsq : (1 / l) ^ 2 < (Real.sqrt 2) ^ 2 := by
    nlinarith [one_div_nonneg.mpr hl0.le, Real.sqrt_pos.mpr two_pos]
  rw [Real.sq_sqrt two_pos.le, one_div_pow, div_lt_iff₀ (sq_pos_of_pos hl0)] at hsq; linarith

/-- Positivity of $\min(4\lambda^4, (2\lambda^2 - 1)^2)$ for $1/2 < \lambda^2$. -/
lemma min_nonergodic_denom_pos {l : ℝ} (hl : 1 / 2 < l ^ 2) :
    0 < min (4 * l ^ 4) ((2 * l ^ 2 - 1) ^ 2) := by
  refine lt_min ?_ (sq_pos_of_pos (by linarith))
  have : 0 < l ^ 2 := by linarith
  nlinarith

/-- Uniform positive lower bound for $(1 - 4\lambda^2)x^2 + 4\lambda^4$ on $[0, 1]$. -/
lemma nonergodic_denom_ge_min {l : ℝ} (hl : 1 / 2 < l ^ 2) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    min (4 * l ^ 4) ((2 * l ^ 2 - 1) ^ 2) ≤ (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 := by
  have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  let m₀ := min (4 * l ^ 4) ((2 * l ^ 2 - 1) ^ 2)
  have hm1 : m₀ ≤ 4 * l ^ 4 := min_le_left _ _
  have hm2 : m₀ ≤ (2 * l ^ 2 - 1) ^ 2 := min_le_right _ _
  rw [show (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 =
      4 * l ^ 4 * (1 - x ^ 2) + (2 * l ^ 2 - 1) ^ 2 * x ^ 2 by ring]
  calc m₀ = m₀ * (1 - x ^ 2) + m₀ * x ^ 2 := by ring
    _ ≤ 4 * l ^ 4 * (1 - x ^ 2) + (2 * l ^ 2 - 1) ^ 2 * x ^ 2 := by nlinarith [sq_nonneg x]

/-- Strict positivity of $(1 - 4\lambda^2)x^2 + 4\lambda^4$ on $[0, 1]$ for $1/2 < \lambda^2$. -/
lemma nonergodic_denom_pos {l : ℝ} (hl : 1 / 2 < l ^ 2) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 :=
  lt_of_lt_of_le (min_nonergodic_denom_pos hl) (nonergodic_denom_ge_min hl hx0 hx1)

/-- Integrability of $1 / \sqrt{1 - x^2}$ on $(0, 1)$. -/
lemma integrableOn_inv_sqrt_one_sub_sq :
    IntegrableOn (fun x : ℝ ↦ 1 / Real.sqrt (1 - x ^ 2)) (Ioo 0 1) := by
  refine ((TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := 1 / 2) (by norm_num)).mono_set
    (Ioo_subset_Ioo_left (by norm_num))).congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  dsimp only
  rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1x2.le,
    ← Real.sqrt_eq_rpow, one_div]

/-- Interval integrability of the steady-amplitude integrand on $[0, 1]$ for $1/2 < \lambda^2$
and $\Lambda \ge 1$. -/
lemma intervalIntegrable_steadyAmplitude_gt {l L : ℝ} (hl : 1 / 2 < l ^ 2) (hL : 1 ≤ L) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ 2 * Real.sqrt (1 - x ^ 2) /
      (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  let m₀ := min (4 * l ^ 4) ((2 * l ^ 2 - 1) ^ 2)
  have hm₀ : 0 < m₀ := min_nonergodic_denom_pos hl
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 2 * Real.sqrt (1 - x ^ 2) /
      (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))) (Ioo 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ mul_ne_zero
      (nonergodic_denom_pos hl hx.1.le hx.2.le).ne' (by
        have : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
        have : 1 ≤ L ^ 2 := by nlinarith
        linarith)
  refine (integrableOn_inv_sqrt_one_sub_sq.const_mul (1 / m₀)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) (ae_restrict_of_forall_mem measurableSet_Ioo
      fun x hx ↦ ?_)
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hL2 : 1 - x ^ 2 ≤ L ^ 2 - x ^ 2 := by nlinarith
  have hden1 : 0 < (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 :=
    nonergodic_denom_pos hl hx.1.le hx.2.le
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos hden1,
    abs_of_pos (lt_of_lt_of_le h1x2 hL2), abs_of_nonneg (sq_nonneg x),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1x2
  calc x ^ 2 * Real.sqrt (1 - x ^ 2) /
        (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))
      ≤ (1 * Real.sqrt (1 - x ^ 2)) / (m₀ * (1 - x ^ 2)) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right (by nlinarith [hx.1, hx.2]) (Real.sqrt_nonneg _))
          (mul_pos hm₀ h1x2)
          (mul_le_mul (nonergodic_denom_ge_min hl hx.1.le hx.2.le) hL2 h1x2.le hden1.le)
    _ = 1 / m₀ * (1 / Real.sqrt (1 - x ^ 2)) := by
        rw [show m₀ * (1 - x ^ 2) = m₀ * Real.sqrt (1 - x ^ 2) ^ 2 by rw [Real.sq_sqrt h1x2.le]]
        field_simp [hm₀.ne', hsq_pos.ne']

/-! ### Private improper integrals and rational change of variables -/

private lemma integral_Ioi_inv_sq_mul_add_sq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ t in Ioi (0 : ℝ), 1 / (p ^ 2 * t ^ 2 + q ^ 2) = Real.pi / (2 * p * q) := by
  have htau := TauCeti.integral_rpow_div_sq_add_sq (s := 1) zero_lt_one one_lt_two
    (div_pos hq hp).ne'
  simp only [sub_self, Real.rpow_zero, show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
    abs_of_pos (div_pos hq hp), mul_one, Real.sin_pi_div_two, div_pow, inv_div] at htau
  have hcongr : (∫ t in Ioi (0 : ℝ), 1 / (p ^ 2 * t ^ 2 + q ^ 2)) =
      p⁻¹ ^ 2 * ∫ t in Ioi (0 : ℝ), 1 / (t ^ 2 + q ^ 2 / p ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    field_simp [hp.ne']
  rw [hcongr, htau]; field_simp [hp.ne', hq.ne']

private lemma integrableOn_Ioi_inv_sq_mul_add_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ 1 / (a ^ 2 * t ^ 2 + b ^ 2)) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ ↦ a⁻¹ ^ 2 * (t ^ ((1 : ℝ) - 1) / (t ^ 2 + (b / a) ^ 2)))
      (Ioi 0) volume :=
    (TauCeti.integrableOn_rpow_div_sq_add_sq (s := 1) zero_lt_one one_lt_two
      (div_pos hb ha).ne').const_mul (a⁻¹ ^ 2)
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [sub_self, Real.rpow_zero, div_pow]; field_simp [ha.ne']

private lemma integral_Ioi_inv_sq_mul_add_sq_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), 1 / (a ^ 2 * t ^ 2 + b ^ 2) ^ 2 = Real.pi / (4 * a * b ^ 3) := by
  let F : ℝ → ℝ := fun u ↦
    u / (2 * b ^ 2 * (a ^ 2 * u ^ 2 + b ^ 2)) + 1 / (2 * a * b ^ 3) * Real.arctan (a * u / b)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (1 / (a ^ 2 * t ^ 2 + b ^ 2) ^ 2) t := by
    intro t _; have hden : a ^ 2 * t ^ 2 + b ^ 2 ≠ 0 := by positivity
    have hq : HasDerivAt (fun u : ℝ ↦ u / (2 * b ^ 2 * (a ^ 2 * u ^ 2 + b ^ 2)))
        ((b ^ 2 - a ^ 2 * t ^ 2) / (2 * b ^ 2 * (a ^ 2 * t ^ 2 + b ^ 2) ^ 2)) t := by
      have hd : HasDerivAt (fun u : ℝ ↦ 2 * b ^ 2 * (a ^ 2 * u ^ 2 + b ^ 2))
          (2 * b ^ 2 * (a ^ 2 * (2 * t))) t := by
        simpa using
          (((hasDerivAt_id t).pow 2).const_mul (a ^ 2)).add_const (b ^ 2) |>.const_mul (2 * b ^ 2)
      refine ((hasDerivAt_id' t).div hd (by positivity)).congr_deriv ?_
      field_simp [hb.ne', hden]; ring
    have harc : HasDerivAt (fun u : ℝ ↦ 1 / (2 * a * b ^ 3) * Real.arctan (a * u / b))
        (1 / (2 * b ^ 2 * (a ^ 2 * t ^ 2 + b ^ 2))) t := by
      have ha1 : HasDerivAt (fun u : ℝ ↦ a * u / b) (a / b) t := by
        simpa using ((hasDerivAt_id t).const_mul a).div_const b
      refine (((Real.hasDerivAt_arctan _).comp t ha1).const_mul _).congr_deriv ?_
      field_simp [ha.ne', hb.ne', hden]; ring
    refine (hq.add harc).congr_deriv ?_; field_simp [hb.ne', hden]; ring
  have hlim : Tendsto F atTop (𝓝 (Real.pi / (4 * a * b ^ 3))) := by
    have h1 : Tendsto (fun u : ℝ ↦ u / (2 * b ^ 2 * (a ^ 2 * u ^ 2 + b ^ 2))) atTop (𝓝 0) := by
      have hlim0 := (tendsto_const_nhds (x := (2 * a ^ 2 * b ^ 2)⁻¹)).mul tendsto_inv_atTop_zero
      rw [mul_zero] at hlim0
      refine squeeze_zero_norm' ?_ hlim0
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hu, abs_of_pos (by positivity),
        ← one_div, ← one_div, show 1 / (2 * a ^ 2 * b ^ 2) * (1 / u) =
          1 / (2 * a ^ 2 * b ^ 2 * u) by ring, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg u, sq_nonneg b, sq_pos_of_pos ha, sq_pos_of_pos hb]
    have h2 : Tendsto (fun u : ℝ ↦ 1 / (2 * a * b ^ 3) * Real.arctan (a * u / b)) atTop
        (𝓝 (Real.pi / (4 * a * b ^ 3))) := by
      have hc := tendsto_const_nhds (x := 1 / (2 * a * b ^ 3)).mul
        ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          ((Tendsto.const_mul_atTop ha tendsto_id).atTop_div_const hb))
      rwa [show 1 / (2 * a * b ^ 3) * (Real.pi / 2) = Real.pi / (4 * a * b ^ 3) by ring] at hc
    simpa [F] using h1.add h2
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ ↦ by positivity) hlim) hlim]
  simp [F]

private lemma steadyAmplitude_eq_integral_Ioi {l L : ℝ} (hl : 1 / 2 < l ^ 2) (hL : 1 ≤ L) :
    steadyAmplitude l L =
      4 / Real.pi * ∫ t in Ioi (0 : ℝ),
        t ^ 2 / ((1 + t ^ 2) * ((2 * l ^ 2 - 1) ^ 2 * t ^ 2 + 4 * l ^ 4) *
          ((L ^ 2 - 1) * t ^ 2 + L ^ 2)) := by
  rw [steadyAmplitude_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  congr 1
  let φ : ℝ → ℝ := fun t ↦ t / Real.sqrt (1 + t ^ 2)
  let φ' : ℝ → ℝ := fun t ↦ 1 / (1 + t ^ 2) ^ ((3 : ℝ) / 2)
  have hr3_eq : ∀ t : ℝ, (1 + t ^ 2) ^ ((3 : ℝ) / 2) = (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) :=
    fun t ↦ by
      have hpos : 0 < 1 + t ^ 2 := by positivity
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
  have hφ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' t) (Ioi 0) t := by
    intro t _; have hpos : 0 < 1 + t ^ 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hpos
    have hd1 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_id t).pow 2).const_add 1
    refine (((hasDerivAt_id t).div ((Real.hasDerivAt_sqrt hpos.ne').comp t hd1)
      hsq_pos.ne').congr_deriv ?_).hasDerivWithinAt
    dsimp [φ']; rw [hr3_eq t]; field_simp [hsq_pos.ne', hpos.ne']; nlinarith [Real.sq_sqrt hpos.le]
  have hφ_inj : Set.InjOn φ (Ioi 0) := by
    intro t₁ ht₁ t₂ ht₂ heq; dsimp [φ] at heq
    have h1 : 0 < 1 + t₁ ^ 2 := by positivity
    have h2 : 0 < 1 + t₂ ^ 2 := by positivity
    have hcross : t₁ * Real.sqrt (1 + t₂ ^ 2) = t₂ * Real.sqrt (1 + t₁ ^ 2) := by
      rwa [div_eq_div_iff (Real.sqrt_pos.mpr h1).ne' (Real.sqrt_pos.mpr h2).ne'] at heq
    have hsq_simp : t₁ ^ 2 * (1 + t₂ ^ 2) = t₂ ^ 2 * (1 + t₁ ^ 2) := by
      calc t₁ ^ 2 * (1 + t₂ ^ 2) = (t₁ * Real.sqrt (1 + t₂ ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt h2.le]
        _ = (t₂ * Real.sqrt (1 + t₁ ^ 2)) ^ 2 := congrArg (· ^ 2) hcross
        _ = t₂ ^ 2 * (1 + t₁ ^ 2) := by rw [mul_pow, Real.sq_sqrt h1.le]
    nlinarith [ht₁.out.le, ht₂.out.le]
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext x; simp only [mem_image, mem_Ioi, mem_Ioo, φ]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hsq_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
      exact ⟨div_pos ht hsq_pos, (div_lt_one hsq_pos).mpr (Real.lt_sqrt_of_sq_lt (by linarith))⟩
    · rintro ⟨hx0, hx1⟩
      have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
      have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1x2
      refine ⟨x / Real.sqrt (1 - x ^ 2), div_pos hx0 hsq_pos, ?_⟩
      rw [show 1 + (x / Real.sqrt (1 - x ^ 2)) ^ 2 = 1 / (1 - x ^ 2) by
          rw [div_pow, Real.sq_sqrt h1x2.le]; field_simp [h1x2.ne']; ring,
        Real.sqrt_div zero_le_one, Real.sqrt_one]; field_simp [hsq_pos.ne']
  rw [← hφ_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hφ_deriv hφ_inj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hpos
  rw [smul_eq_mul, abs_of_pos (one_div_pos.mpr (Real.rpow_pos_of_pos hpos _))]
  dsimp [φ, φ']
  have hsq_1φ2 : Real.sqrt (1 - (t / Real.sqrt (1 + t ^ 2)) ^ 2) = 1 / Real.sqrt (1 + t ^ 2) := by
    rw [show 1 - (t / Real.sqrt (1 + t ^ 2)) ^ 2 = 1 / (1 + t ^ 2) by
        rw [div_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; ring,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hd1 : (1 - 4 * l ^ 2) * (t / Real.sqrt (1 + t ^ 2)) ^ 2 + 4 * l ^ 4 =
      ((2 * l ^ 2 - 1) ^ 2 * t ^ 2 + 4 * l ^ 4) / (1 + t ^ 2) := by
    rw [div_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; ring
  have hd2 : L ^ 2 - (t / Real.sqrt (1 + t ^ 2)) ^ 2 =
      ((L ^ 2 - 1) * t ^ 2 + L ^ 2) / (1 + t ^ 2) := by
    rw [div_pow, Real.sq_sqrt hpos.le]; field_simp [hpos.ne']; ring
  have hl2_pos : 0 < l ^ 2 := by linarith
  have hl4_pos : 0 < 4 * l ^ 4 := by nlinarith
  have ha_pos : 0 < (2 * l ^ 2 - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hd1_ne : (2 * l ^ 2 - 1) ^ 2 * t ^ 2 + 4 * l ^ 4 ≠ 0 := by positivity
  have hd2_ne : (L ^ 2 - 1) * t ^ 2 + L ^ 2 ≠ 0 := by
    have : 1 ≤ L ^ 2 := by nlinarith
    positivity
  rw [hsq_1φ2, hr3_eq t, hd1, hd2, div_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne', hsq_pos.ne', hd1_ne, hd2_ne]
  rw [Real.sq_sqrt hpos.le]

private lemma integral_Ioi_add3 {f1 f2 f3 : ℝ → ℝ} (c1 c2 c3 : ℝ)
    (h1 : IntegrableOn f1 (Ioi 0)) (h2 : IntegrableOn f2 (Ioi 0))
    (h3 : IntegrableOn f3 (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), (c1 * f1 t + c2 * f2 t + c3 * f3 t)) =
      c1 * (∫ t in Ioi (0 : ℝ), f1 t) + c2 * (∫ t in Ioi (0 : ℝ), f2 t) +
      c3 * (∫ t in Ioi (0 : ℝ), f3 t) := by
  have h12 : IntegrableOn (fun t ↦ c1 * f1 t + c2 * f2 t) (Ioi 0) :=
    (h1.const_mul c1).add (h2.const_mul c2)
  have h123 : (∫ t in Ioi (0 : ℝ), (c1 * f1 t + c2 * f2 t + c3 * f3 t)) =
      (∫ t in Ioi (0 : ℝ), (c1 * f1 t + c2 * f2 t)) + (∫ t in Ioi (0 : ℝ), c3 * f3 t) :=
    integral_add h12 (h3.const_mul c3)
  rw [h123, integral_add (h1.const_mul c1) (h2.const_mul c2),
    integral_const_mul, integral_const_mul, integral_const_mul]

private lemma nonergodic_integrand_nonneg {l L x : ℝ} (hl : 1 / 2 < l ^ 2) (hL : 1 ≤ L)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ x ^ 2 * Real.sqrt (1 - x ^ 2) /
      (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2)) := by
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt
  · simp
  · have hd1 : 0 < (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 := nonergodic_denom_pos hl hx0 hx1
    have hd2 : 0 < L ^ 2 - x ^ 2 := by
      have : x ^ 2 < 1 := by nlinarith
      nlinarith
    exact div_nonneg (mul_nonneg (sq_nonneg x) (Real.sqrt_nonneg _)) (mul_pos hd1 hd2).le

private lemma nonergodic_integrand_pos {l L x : ℝ} (hl : 1 / 2 < l ^ 2) (hL : 1 ≤ L)
    (hx0 : 0 < x) (hx1 : x < 1) :
    0 < x ^ 2 * Real.sqrt (1 - x ^ 2) /
      (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2)) := by
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
  have hd1 : 0 < (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 := nonergodic_denom_pos hl hx0.le hx1.le
  have hd2 : 0 < L ^ 2 - x ^ 2 := by
    have : x ^ 2 < 1 := by nlinarith
    nlinarith
  exact div_pos (mul_pos (sq_pos_of_pos hx0) (Real.sqrt_pos.mpr h1x2)) (mul_pos hd1 hd2)

/-! ### Closed-form evaluation, continuity at $\Lambda_0$, positivity, and monotonicity -/

/-- Closed-form steady-state amplitude in nonergodic configurations $\lambda > \lambda_c$ and
$\Lambda \ge 1$ away from the removable singularity $\Lambda = \Lambda_0$:
$A(\lambda, \Lambda) =
\frac{2(4\lambda^2 - 1)(\Lambda^2 - \Lambda\sqrt{\Lambda^2 - 1}) - 4\lambda^2}
{(4\lambda^2 - 1)(4\lambda^4 - 4\lambda^2\Lambda^2 + \Lambda^2)}$. -/
theorem steadyAmplitude_eq_of_gt_critical_ne {l L : ℝ} (hl0 : 0 < l)
    (hl : criticalDimlessFreq < l) (hL : 1 ≤ L) (hL0 : L ≠ critDriveRatio l) :
    steadyAmplitude l L =
      (2 * (4 * l ^ 2 - 1) * (L ^ 2 - L * Real.sqrt (L ^ 2 - 1)) - 4 * l ^ 2) /
        ((4 * l ^ 2 - 1) * (4 * l ^ 4 - 4 * l ^ 2 * L ^ 2 + L ^ 2)) := by
  have hl2 := half_lt_sq_of_gt_criticalDimlessFreq hl0 hl
  have ha : 0 < 2 * l ^ 2 - 1 := by linarith
  have hb : 0 < 2 * l ^ 2 := by linarith
  have h4l : 0 < 4 * l ^ 2 - 1 := by linarith
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hsing : 4 * l ^ 4 - 4 * l ^ 2 * L ^ 2 + L ^ 2 ≠ 0 := by
    intro heq; apply hL0; rw [critDriveRatio_def]
    have hL2 : L ^ 2 = (2 * l ^ 2 / Real.sqrt (4 * l ^ 2 - 1)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt h4l.le, eq_div_iff h4l.ne']; linear_combination -heq
    have hr_pos : 0 < 2 * l ^ 2 / Real.sqrt (4 * l ^ 2 - 1) := div_pos hb (Real.sqrt_pos.mpr h4l)
    nlinarith
  rw [steadyAmplitude_eq_integral_Ioi hl2 hL]
  let a := 2 * l ^ 2 - 1
  let b := 2 * l ^ 2
  let c := Real.sqrt (L ^ 2 - 1)
  have hc2 : c ^ 2 = L ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  let Δ := 4 * l ^ 4 - 4 * l ^ 2 * L ^ 2 + L ^ 2
  have hΔ : Δ ≠ 0 := hsing
  let C1 := -1 / (4 * l ^ 2 - 1)
  let C2 := a ^ 2 * b ^ 2 / ((4 * l ^ 2 - 1) * Δ)
  let C3 := -(c ^ 2 * L ^ 2) / Δ
  have hpf : ∀ t : ℝ,
      t ^ 2 / ((1 + t ^ 2) * (a ^ 2 * t ^ 2 + b ^ 2) * (c ^ 2 * t ^ 2 + L ^ 2)) =
        C1 * (1 + t ^ 2)⁻¹ + C2 * (1 / (a ^ 2 * t ^ 2 + b ^ 2)) +
        C3 * (1 / (c ^ 2 * t ^ 2 + L ^ 2)) := by
    intro t
    have hd1 : 1 + t ^ 2 ≠ 0 := by positivity
    have hd2 : a ^ 2 * t ^ 2 + b ^ 2 ≠ 0 := by positivity
    have hd3 : c ^ 2 * t ^ 2 + L ^ 2 ≠ 0 := by have : 0 ≤ c ^ 2 := sq_nonneg c; positivity
    have hD123 : (1 + t ^ 2) * (a ^ 2 * t ^ 2 + b ^ 2) * (c ^ 2 * t ^ 2 + L ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hd1 hd2) hd3
    have h4Δ : (4 * l ^ 2 - 1) * Δ ≠ 0 := mul_ne_zero h4l.ne' hΔ
    apply mul_right_cancel₀ hD123; apply mul_right_cancel₀ h4Δ
    rw [div_mul_cancel₀ _ hD123]; dsimp [C1, C2, C3]
    set P1 := 1 + t ^ 2
    set P2 := a ^ 2 * t ^ 2 + b ^ 2
    set P3 := c ^ 2 * t ^ 2 + L ^ 2
    symm
    calc (-1 / (4 * l ^ 2 - 1) * P1⁻¹ + a ^ 2 * b ^ 2 / ((4 * l ^ 2 - 1) * Δ) * (1 / P2) +
          -(c ^ 2 * L ^ 2) / Δ * (1 / P3)) * (P1 * P2 * P3) * ((4 * l ^ 2 - 1) * Δ)
        = (-1 / (4 * l ^ 2 - 1) * (4 * l ^ 2 - 1)) * (P1⁻¹ * P1) * Δ * P2 * P3 +
          (a ^ 2 * b ^ 2 / ((4 * l ^ 2 - 1) * Δ) * ((4 * l ^ 2 - 1) * Δ)) *
            (1 / P2 * P2) * P1 * P3 +
          (-(c ^ 2 * L ^ 2) / Δ * Δ) * (1 / P3 * P3) * (4 * l ^ 2 - 1) * P1 * P2 := by ring
      _ = (-1) * Δ * P2 * P3 + a ^ 2 * b ^ 2 * P1 * P3 +
            (-(c ^ 2 * L ^ 2)) * (4 * l ^ 2 - 1) * P1 * P2 := by
          rw [div_mul_cancel₀ _ h4l.ne', div_mul_cancel₀ _ h4Δ, div_mul_cancel₀ _ hΔ,
            inv_mul_cancel₀ hd1, one_div_mul_cancel hd2, one_div_mul_cancel hd3]; ring
      _ = t ^ 2 * ((4 * l ^ 2 - 1) * Δ) := by
          dsimp [P1, P2, P3, a, b, Δ]
          linear_combination -(4 * l ^ 4 * L ^ 2 * (t ^ 2 + 1) * (4 * l ^ 2 - 1) + t ^ 2 *
            (16 * l ^ 6 - 16 * l ^ 4 * L ^ 2 - 4 * l ^ 4 + 8 * l ^ 2 * L ^ 2 - L ^ 2)) * hc2
  have hint1 : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (Ioi 0) :=
    integrable_inv_one_add_sq.integrableOn
  have hint2 := integrableOn_Ioi_inv_sq_mul_add_sq ha hb
  rw [show (∫ t in Ioi (0 : ℝ), t ^ 2 / ((1 + t ^ 2) * ((2 * l ^ 2 - 1) ^ 2 * t ^ 2 + 4 * l ^ 4) *
      ((L ^ 2 - 1) * t ^ 2 + L ^ 2))) =
      ∫ t in Ioi (0 : ℝ), t ^ 2 / ((1 + t ^ 2) * (a ^ 2 * t ^ 2 + b ^ 2) * (c ^ 2 * t ^ 2 + L ^ 2))
    from setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [a, b]; rw [hc2]; ring]
  have hden_rhs : (4 * l ^ 2 - 1) * Δ ≠ 0 := mul_ne_zero h4l.ne' hΔ
  have hC1_t : (2 * C1) * ((4 * l ^ 2 - 1) * Δ) = (-2) * Δ := by dsimp [C1]; field_simp [h4l.ne']
  have hC2_t : (2 * C2 / (a * b)) * ((4 * l ^ 2 - 1) * Δ) = 2 * a * b := by
    dsimp [C2]; field_simp [ha.ne', hb.ne', h4l.ne', hΔ]
  by_cases hL1 : L = 1
  · subst hL1
    have hC3 : C3 = 0 := by dsimp [C3, c]; norm_num
    rw [show (∫ t in Ioi (0 : ℝ),
          t ^ 2 / ((1 + t ^ 2) * (a ^ 2 * t ^ 2 + b ^ 2) * (c ^ 2 * t ^ 2 + 1 ^ 2))) =
          ∫ t in Ioi (0 : ℝ), (C1 * (1 + t ^ 2)⁻¹ + C2 * (1 / (a ^ 2 * t ^ 2 + b ^ 2))) from
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [hpf t, hC3, zero_mul, add_zero],
      integral_add (hint1.const_mul C1) (hint2.const_mul C2), integral_const_mul,
      integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero,
      integral_Ioi_inv_sq_mul_add_sq ha hb]
    apply mul_right_cancel₀ hden_rhs
    rw [div_mul_cancel₀ _ hden_rhs, show 4 / Real.pi *
        (C1 * (Real.pi / 2) + C2 * (Real.pi / (2 * a * b))) = 2 * C1 + 2 * C2 / (a * b) by
        field_simp [Real.pi_ne_zero, ha.ne', hb.ne']; ring, add_mul, hC1_t, hC2_t]
    dsimp [a, b, Δ]; norm_num; ring
  · have hL_gt : 1 < L := lt_of_le_of_ne hL (Ne.symm hL1)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
    rw [show (∫ t in Ioi (0 : ℝ),
          t ^ 2 / ((1 + t ^ 2) * (a ^ 2 * t ^ 2 + b ^ 2) * (c ^ 2 * t ^ 2 + L ^ 2))) =
          ∫ t in Ioi (0 : ℝ), (C1 * (1 + t ^ 2)⁻¹ + C2 * (1 / (a ^ 2 * t ^ 2 + b ^ 2)) +
            C3 * (1 / (c ^ 2 * t ^ 2 + L ^ 2))) from
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hpf t,
      integral_Ioi_add3 C1 C2 C3 hint1 hint2 (integrableOn_Ioi_inv_sq_mul_add_sq hc_pos hL_pos),
      integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero, integral_Ioi_inv_sq_mul_add_sq ha hb,
      integral_Ioi_inv_sq_mul_add_sq hc_pos hL_pos]
    apply mul_right_cancel₀ hden_rhs
    rw [div_mul_cancel₀ _ hden_rhs, show 4 / Real.pi *
        (C1 * (Real.pi / 2) + C2 * (Real.pi / (2 * a * b)) + C3 * (Real.pi / (2 * c * L))) =
        2 * C1 + 2 * C2 / (a * b) + 2 * C3 / (c * L) by
        field_simp [Real.pi_ne_zero, ha.ne', hb.ne', hc_pos.ne', hL_pos.ne']; ring,
      add_mul, add_mul, hC1_t, hC2_t, show (2 * C3 / (c * L)) * ((4 * l ^ 2 - 1) * Δ) =
        (-2) * (4 * l ^ 2 - 1) * c * L by dsimp [C3]; field_simp [hc_pos.ne', hL_pos.ne', hΔ]]
    dsimp [a, b, Δ]; ring

/-- Exact value of the steady-state amplitude at the removable singularity $\Lambda = \Lambda_0$:
$A(\lambda, \Lambda_0) = \frac{1}{2\lambda^2 (4\lambda^2 - 1)(2\lambda^2 - 1)}$. -/
theorem steadyAmplitude_eq_of_gt_critical_critDriveRatio {l : ℝ} (hl0 : 0 < l)
    (hl : criticalDimlessFreq < l) :
    steadyAmplitude l (critDriveRatio l) =
      1 / (2 * l ^ 2 * (4 * l ^ 2 - 1) * (2 * l ^ 2 - 1)) := by
  have hl2 := half_lt_sq_of_gt_criticalDimlessFreq hl0 hl
  have hL : 1 ≤ critDriveRatio l := (one_lt_critDriveRatio hl2).le
  have ha : 0 < 2 * l ^ 2 - 1 := by linarith
  have hb : 0 < 2 * l ^ 2 := by linarith
  have h4l : 0 < 4 * l ^ 2 - 1 := by linarith
  rw [steadyAmplitude_eq_integral_Ioi hl2 hL]
  let a := 2 * l ^ 2 - 1
  let b := 2 * l ^ 2
  have hL0_sq : (critDriveRatio l) ^ 2 = 4 * l ^ 4 / (4 * l ^ 2 - 1) := by
    rw [critDriveRatio_def, div_pow, Real.sq_sqrt h4l.le]; ring
  have hfac : ∀ t : ℝ,
      ((critDriveRatio l) ^ 2 - 1) * t ^ 2 + (critDriveRatio l) ^ 2 =
        (a ^ 2 * t ^ 2 + b ^ 2) / (4 * l ^ 2 - 1) := by
    intro t; rw [hL0_sq]; dsimp [a, b]; field_simp [h4l.ne']; ring
  let D1 := -1 / (4 * l ^ 2 - 1)
  let D2 := a ^ 2 / (4 * l ^ 2 - 1)
  let D3 := b ^ 2
  have hpf : ∀ t : ℝ,
      t ^ 2 / ((1 + t ^ 2) * ((2 * l ^ 2 - 1) ^ 2 * t ^ 2 + 4 * l ^ 4) *
        (((critDriveRatio l) ^ 2 - 1) * t ^ 2 + (critDriveRatio l) ^ 2)) =
        D1 * (1 + t ^ 2)⁻¹ + D2 * (1 / (a ^ 2 * t ^ 2 + b ^ 2)) +
        D3 * (1 / (a ^ 2 * t ^ 2 + b ^ 2) ^ 2) := by
    intro t; rw [hfac t]
    have hd1 : 1 + t ^ 2 ≠ 0 := by positivity
    have hd2 : a ^ 2 * t ^ 2 + b ^ 2 ≠ 0 := by positivity
    have hd2_sq : (a ^ 2 * t ^ 2 + b ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hd2
    rw [show t ^ 2 / ((1 + t ^ 2) * ((2 * l ^ 2 - 1) ^ 2 * t ^ 2 + 4 * l ^ 4) *
          ((a ^ 2 * t ^ 2 + b ^ 2) / (4 * l ^ 2 - 1))) =
        t ^ 2 * (4 * l ^ 2 - 1) / ((1 + t ^ 2) * (a ^ 2 * t ^ 2 + b ^ 2) ^ 2) by
      have hb_sq : (2 * l ^ 2 - 1) ^ 2 * t ^ 2 + 4 * l ^ 4 = a ^ 2 * t ^ 2 + b ^ 2 := by
        dsimp [a, b]; ring
      rw [hb_sq, ← mul_div_assoc, div_div_eq_mul_div, mul_assoc (1 + t ^ 2), ← sq]]
    apply mul_right_cancel₀ (mul_ne_zero hd1 hd2_sq); apply mul_right_cancel₀ h4l.ne'
    rw [div_mul_cancel₀ _ (mul_ne_zero hd1 hd2_sq)]; dsimp [D1, D2, D3]
    set P1 := 1 + t ^ 2
    set P2 := a ^ 2 * t ^ 2 + b ^ 2
    symm
    calc (-1 / (4 * l ^ 2 - 1) * P1⁻¹ + a ^ 2 / (4 * l ^ 2 - 1) * (1 / P2) +
          b ^ 2 * (1 / P2 ^ 2)) * (P1 * P2 ^ 2) * (4 * l ^ 2 - 1)
        = (-1 / (4 * l ^ 2 - 1) * (4 * l ^ 2 - 1)) * (P1⁻¹ * P1) * P2 ^ 2 +
          (a ^ 2 / (4 * l ^ 2 - 1) * (4 * l ^ 2 - 1)) * (1 / P2 * P2) * P1 * P2 +
          b ^ 2 * (4 * l ^ 2 - 1) * (1 / P2 ^ 2 * P2 ^ 2) * P1 := by ring
      _ = t ^ 2 * (4 * l ^ 2 - 1) * (4 * l ^ 2 - 1) := by
          rw [div_mul_cancel₀ _ h4l.ne', div_mul_cancel₀ _ h4l.ne', inv_mul_cancel₀ hd1,
            one_div_mul_cancel hd2, one_div_mul_cancel hd2_sq]
          dsimp [P1, P2, a, b]; ring
  have hint1 : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (Ioi 0) :=
    integrable_inv_one_add_sq.integrableOn
  have hint2 : IntegrableOn (fun t : ℝ ↦ 1 / (a ^ 2 * t ^ 2 + b ^ 2)) (Ioi 0) :=
    integrableOn_Ioi_inv_sq_mul_add_sq ha hb
  have hint3 : IntegrableOn (fun t : ℝ ↦ 1 / (a ^ 2 * t ^ 2 + b ^ 2) ^ 2) (Ioi 0) := by
    have hcont : Continuous fun t : ℝ ↦ 1 / (a ^ 2 * t ^ 2 + b ^ 2) ^ 2 :=
      Continuous.div continuous_const (by fun_prop) fun _ ↦ by positivity
    refine hint2.mono' hcont.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi
      fun t _ ↦ ?_)
    have hden : 0 < a ^ 2 * t ^ 2 + b ^ 2 := by positivity
    have hb_ge1 : 1 ≤ b := by dsimp [b]; linarith
    have hden_ge1 : 1 ≤ a ^ 2 * t ^ 2 + b ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg t]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), sq, ← one_div_mul_one_div]
    calc (1 / (a ^ 2 * t ^ 2 + b ^ 2)) * (1 / (a ^ 2 * t ^ 2 + b ^ 2))
        ≤ 1 * (1 / (a ^ 2 * t ^ 2 + b ^ 2)) :=
          mul_le_mul_of_nonneg_right ((div_le_one hden).mpr hden_ge1) (by positivity)
      _ = 1 / (a ^ 2 * t ^ 2 + b ^ 2) := one_mul _
  rw [show (∫ t in Ioi (0 : ℝ),
        t ^ 2 / ((1 + t ^ 2) * ((2 * l ^ 2 - 1) ^ 2 * t ^ 2 + 4 * l ^ 4) *
          (((critDriveRatio l) ^ 2 - 1) * t ^ 2 + (critDriveRatio l) ^ 2))) =
        ∫ t in Ioi (0 : ℝ), (D1 * (1 + t ^ 2)⁻¹ + D2 * (1 / (a ^ 2 * t ^ 2 + b ^ 2)) +
          D3 * (1 / (a ^ 2 * t ^ 2 + b ^ 2) ^ 2)) from
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hpf t,
    integral_Ioi_add3 D1 D2 D3 hint1 hint2 hint3, integral_Ioi_inv_one_add_sq,
    Real.arctan_zero, sub_zero, integral_Ioi_inv_sq_mul_add_sq ha hb,
    integral_Ioi_inv_sq_mul_add_sq_sq ha hb]
  rw [show 4 / Real.pi *
      (D1 * (Real.pi / 2) + D2 * (Real.pi / (2 * a * b)) + D3 * (Real.pi / (4 * a * b ^ 3))) =
      2 * D1 + 2 * D2 / (a * b) + D3 / (a * b ^ 3) by
      field_simp [Real.pi_ne_zero, ha.ne', hb.ne']; ring]
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero h4l.ne' ha.ne') (pow_ne_zero 3 hb.ne'))
  have hLHS : (2 * D1 + 2 * D2 / (a * b) + D3 / (a * b ^ 3)) * ((4 * l ^ 2 - 1) * a * b ^ 3) =
      (-2) * a * b ^ 3 + 2 * a ^ 2 * b ^ 2 + b ^ 2 * (4 * l ^ 2 - 1) := by
    dsimp [D1, D2, D3]
    rw [show (2 * (-1 / (4 * l ^ 2 - 1)) + 2 * (a ^ 2 / (4 * l ^ 2 - 1)) / (a * b) +
          b ^ 2 / (a * b ^ 3)) * ((4 * l ^ 2 - 1) * a * b ^ 3) =
        2 * (-1 / (4 * l ^ 2 - 1) * (4 * l ^ 2 - 1)) * a * b ^ 3 +
        2 * (a ^ 2 / (4 * l ^ 2 - 1) * (4 * l ^ 2 - 1)) * b ^ 2 * ((a * b) / (a * b)) +
        b ^ 2 * (4 * l ^ 2 - 1) * ((a * b ^ 3) / (a * b ^ 3)) by ring,
      div_mul_cancel₀ _ h4l.ne', div_mul_cancel₀ _ h4l.ne',
      div_self (mul_ne_zero ha.ne' hb.ne'),
      div_self (mul_ne_zero ha.ne' (pow_ne_zero 3 hb.ne'))]; ring
  have hRHS : (1 / (2 * l ^ 2 * (4 * l ^ 2 - 1) * (2 * l ^ 2 - 1))) *
      ((4 * l ^ 2 - 1) * a * b ^ 3) = b ^ 2 := by
    rw [show 2 * l ^ 2 * (4 * l ^ 2 - 1) * (2 * l ^ 2 - 1) = b * (4 * l ^ 2 - 1) * a by
        dsimp [a, b],
      show (4 * l ^ 2 - 1) * a * b ^ 3 = (b * (4 * l ^ 2 - 1) * a) * b ^ 2 by ring,
      ← mul_assoc, one_div_mul_cancel (mul_ne_zero (mul_ne_zero hb.ne' h4l.ne') ha.ne'), one_mul]
  rw [hLHS, hRHS]; dsimp [a, b]; ring

/-- Continuity of $A(\lambda, \Lambda)$ across the removable singularity $\Lambda = \Lambda_0$:
$\lim_{\Lambda \to \Lambda_0} A(\lambda, \Lambda) = A(\lambda, \Lambda_0) =
\frac{1}{2\lambda^2 (4\lambda^2 - 1)(2\lambda^2 - 1)}$. -/
theorem tendsto_steadyAmplitude_critDriveRatio {l : ℝ} (hl0 : 0 < l)
    (hl : criticalDimlessFreq < l) :
    Tendsto (steadyAmplitude l) (𝓝 (critDriveRatio l))
      (𝓝 (1 / (2 * l ^ 2 * (4 * l ^ 2 - 1) * (2 * l ^ 2 - 1)))) := by
  have hl2 := half_lt_sq_of_gt_criticalDimlessFreq hl0 hl
  set L₀ := critDriveRatio l
  have hL0_gt : 1 < L₀ := one_lt_critDriveRatio hl2
  set m₀ := min (4 * l ^ 4) ((2 * l ^ 2 - 1) ^ 2)
  have hm₀ : 0 < m₀ := min_nonergodic_denom_pos hl2
  set δ := min ((L₀ - 1) / 2) 1
  have hδ : 0 < δ := lt_min (by linarith) zero_lt_one
  have hL0_lb2 : 1 + 2 * δ ≤ L₀ := by have : δ ≤ (L₀ - 1) / 2 := min_le_left _ _; linarith
  have hL0_lb : 1 + δ < L₀ := by linarith
  have hcont : ContinuousAt (steadyAmplitude l) L₀ := by
    rw [Metric.continuousAt_iff]; intro ε hε
    set B := (1 + δ) ^ 2 - 1
    have hB : 0 < B := by dsimp [B]; nlinarith
    set C := 4 / Real.pi * ((L₀ + 1 + L₀) / (m₀ * B ^ 2)) + 1
    have hC : 0 < C := by positivity
    refine ⟨min δ (ε / C), lt_min hδ (div_pos hε hC), fun {L} hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hL_diff : |L - L₀| < δ := lt_of_lt_of_le hdist (min_le_left _ _)
    have hL_lb : 1 + δ < L := by linarith [(abs_lt.mp hL_diff).1]
    have hL_ub : L < L₀ + 1 := by
      have : δ ≤ 1 := min_le_right _ _; linarith [(abs_lt.mp hL_diff).2]
    let g : ℝ → ℝ := fun x ↦ x ^ 2 * Real.sqrt (1 - x ^ 2) /
      (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2) * (L₀ ^ 2 - x ^ 2))
    have hdiff_int :
        (∫ x in (0 : ℝ)..1, x ^ 2 * Real.sqrt (1 - x ^ 2) /
          (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))) -
        (∫ x in (0 : ℝ)..1, x ^ 2 * Real.sqrt (1 - x ^ 2) /
          (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L₀ ^ 2 - x ^ 2))) =
        ∫ x in (0 : ℝ)..1, (L₀ ^ 2 - L ^ 2) * g x := by
      rw [← intervalIntegral.integral_sub (intervalIntegrable_steadyAmplitude_gt hl2 (by linarith))
        (intervalIntegrable_steadyAmplitude_gt hl2 hL0_gt.le)]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have hd1 : (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 ≠ 0 :=
        (nonergodic_denom_pos hl2 hx.1 hx.2).ne'
      have hdL : L ^ 2 - x ^ 2 ≠ 0 := by nlinarith
      have hdL0 : L₀ ^ 2 - x ^ 2 ≠ 0 := by nlinarith
      dsimp [g]; field_simp [hd1, hdL, hdL0]; ring
    have hint_bd : |∫ x in (0 : ℝ)..1, g x| ≤ 1 / (m₀ * B ^ 2) := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        ← show ∫ _ in Ioc (0 : ℝ) 1, (1 / (m₀ * B ^ 2) : ℝ) = 1 / (m₀ * B ^ 2) by simp]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (ae_of_all _ fun x ↦ norm_nonneg (g x))
        ((continuous_const : Continuous fun _ : ℝ ↦ (1 / (m₀ * B ^ 2) : ℝ)).integrableOn_Ioc
          (μ := volume)) (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_))
      have hd1 : 0 < (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 := nonergodic_denom_pos hl2 hx.1.le hx.2
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have hB_le : ∀ {M : ℝ}, 1 + δ < M → B ≤ M ^ 2 - x ^ 2 := fun {M} hM ↦ by
        have := mul_nonneg (by linarith : 0 ≤ M - (1 + δ)) (by linarith : 0 ≤ M + (1 + δ))
        dsimp [B]; nlinarith
      have hB_le_L := hB_le hL_lb
      have hB_le_L0 := hB_le hL0_lb
      have hden_ge : m₀ * B ^ 2 ≤
          ((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2) * (L₀ ^ 2 - x ^ 2) := by
        have h12 : m₀ * B ≤ ((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2) :=
          mul_le_mul (nonergodic_denom_ge_min hl2 hx.1.le hx.2) hB_le_L hB.le hd1.le
        calc m₀ * B ^ 2 = (m₀ * B) * B := by ring
          _ ≤ (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2)) * (L₀ ^ 2 - x ^ 2) :=
              mul_le_mul h12 hB_le_L0 hB.le (mul_pos hd1 (lt_of_lt_of_le hB hB_le_L)).le
      have hden_pos : 0 <
          ((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2) * (L₀ ^ 2 - x ^ 2) :=
        lt_of_lt_of_le (mul_pos hm₀ (sq_pos_of_pos hB)) hden_ge
      dsimp [g]
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg x) (Real.sqrt_nonneg _)) hden_pos.le)]
      have hsqrt_le : Real.sqrt (1 - x ^ 2) ≤ 1 :=
        (Real.sqrt_le_sqrt (sub_le_self 1 (sq_nonneg x))).trans_eq Real.sqrt_one
      exact div_le_div₀ zero_le_one
        (by simpa only [one_mul] using mul_le_mul hx2 hsqrt_le (Real.sqrt_nonneg _) zero_le_one)
        (mul_pos hm₀ (sq_pos_of_pos hB)) hden_ge
    have hL0_sub : |L₀ ^ 2 - L ^ 2| ≤ (L₀ + 1 + L₀) * |L - L₀| := by
      rw [show L₀ ^ 2 - L ^ 2 = -(L + L₀) * (L - L₀) by ring, abs_mul, abs_neg,
        abs_of_pos (by linarith)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    rw [steadyAmplitude_def, steadyAmplitude_def, ← mul_sub, abs_mul,
      abs_of_pos (by positivity : 0 < 4 / Real.pi), hdiff_int,
      intervalIntegral.integral_const_mul, abs_mul]
    calc 4 / Real.pi * (|L₀ ^ 2 - L ^ 2| * |∫ x in (0 : ℝ)..1, g x|)
        ≤ 4 / Real.pi * (((L₀ + 1 + L₀) * |L - L₀|) * (1 / (m₀ * B ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hL0_sub hint_bd (abs_nonneg _) (mul_nonneg (by linarith) (abs_nonneg _)))
            (by positivity)
      _ = (C - 1) * |L - L₀| := by dsimp [C]; ring
      _ ≤ C * |L - L₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hdist (min_le_right _ _)) hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  rw [← steadyAmplitude_eq_of_gt_critical_critDriveRatio hl0 hl]
  exact hcont.tendsto

/-- Positivity of the steady-state amplitude $A(\lambda, \Lambda) > 0$ for all
$\lambda > \lambda_c$ and $\Lambda \ge 1$. -/
theorem steadyAmplitude_pos_of_gt_critical {l L : ℝ} (hl0 : 0 < l)
    (hl : criticalDimlessFreq < l) (hL : 1 ≤ L) :
    0 < steadyAmplitude l L := by
  have hl2 := half_lt_sq_of_gt_criticalDimlessFreq hl0 hl
  rw [steadyAmplitude_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine mul_pos (by positivity) ?_
  have hint := (intervalIntegrable_steadyAmplitude_gt hl2 hL).1.mono_set Ioo_subset_Ioc_self
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
      nonergodic_integrand_nonneg hl2 hL hx.1.le hx.2.le) hint]
  exact lt_of_lt_of_le (by simp) (measure_mono (fun x hx ↦
    (nonergodic_integrand_pos hl2 hL hx.1 hx.2).ne' :
      Ioo (0 : ℝ) 1 ⊆ Function.support fun x : ℝ ↦ x ^ 2 * Real.sqrt (1 - x ^ 2) /
        (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))))

/-- Strict monotonic decrease of $A(\lambda, \Lambda)$ with respect to $\Lambda \ge 1$ for
every fixed nonergodic configuration $\lambda > \lambda_c$ (no resonance peak near
$\Lambda = \lambda$). -/
theorem steadyAmplitude_strictAntiOn_of_gt_critical {l : ℝ} (hl0 : 0 < l)
    (hl : criticalDimlessFreq < l) :
    StrictAntiOn (steadyAmplitude l) (Ici 1) := by
  intro L₁ hL₁ L₂ hL₂ hlt
  have hl2 := half_lt_sq_of_gt_criticalDimlessFreq hl0 hl
  rw [steadyAmplitude_def, steadyAmplitude_def,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  let f : ℝ → ℝ → ℝ := fun L x ↦ x ^ 2 * Real.sqrt (1 - x ^ 2) /
    (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))
  have hint1 : IntegrableOn (f L₁) (Ioo 0 1) :=
    (intervalIntegrable_steadyAmplitude_gt hl2 hL₁).1.mono_set Ioo_subset_Ioc_self
  have hint2 : IntegrableOn (f L₂) (Ioo 0 1) :=
    (intervalIntegrable_steadyAmplitude_gt hl2 hL₂).1.mono_set Ioo_subset_Ioc_self
  rw [← sub_pos, ← integral_sub hint1 hint2, MeasureTheory.integral_pos_iff_support_of_nonneg_ae
    (f := fun x ↦ f L₁ x - f L₂ x) ?_ (hint1.sub hint2)]
  · have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (fun x ↦ f L₁ x - f L₂ x) := fun x hx ↦ by
      dsimp [f]; rw [Function.mem_support, sub_ne_zero]
      have hx2 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
      have h1x2 : 0 < 1 - x ^ 2 := by linarith
      have hd1 : 0 < (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 :=
        nonergodic_denom_pos hl2 hx.1.le hx.2.le
      exact (div_lt_div_of_pos_left (mul_pos (sq_pos_of_pos hx.1) (Real.sqrt_pos.mpr h1x2))
        (mul_pos hd1 (by nlinarith [hL₁.out]))
        (mul_lt_mul_of_pos_left (by nlinarith [hL₁.out]) hd1)).ne'
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
    dsimp [f]; rw [sub_nonneg]
    have hx2 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    have hd1 : 0 < (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 :=
      nonergodic_denom_pos hl2 hx.1.le hx.2.le
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg x) (Real.sqrt_nonneg _))
      (mul_pos hd1 (by nlinarith [hL₁.out])) (mul_le_mul_of_nonneg_left (by nlinarith [hL₁.out])
        hd1.le)

/-- Erratum verification for `paper.tex:678` (Eq. (33)): the paper prints the removable
singularity of Eq. (32) as $\Lambda = 4\lambda^4 / (4\lambda^2 - 1)$ (missing the
square root on $\Lambda_0 = \omega_* / \omega_0 = 2\lambda^2 / \sqrt{4\lambda^2 - 1}$). At
$\lambda = 1$ and $\Lambda = 4 / 3$, neither the numerator nor the denominator of
Eq. (32) vanishes. -/
theorem erratum_amp4_nonsingular_at_sq_ratio :
    let l : ℝ := 1
    let L_printed : ℝ := 4 * l ^ 4 / (4 * l ^ 2 - 1)
    (4 * l ^ 2 - 1) * (4 * l ^ 4 - 4 * l ^ 2 * L_printed ^ 2 + L_printed ^ 2) ≠ 0 ∧
      2 * (4 * l ^ 2 - 1) * (L_printed ^ 2 - L_printed * Real.sqrt (L_printed ^ 2 - 1)) -
        4 * l ^ 2 ≠ 0 := by
  dsimp only; norm_num; intro heq
  have hsq : Real.sqrt 7 / Real.sqrt 9 = 5 / 6 := by linarith
  have hsq2 : (Real.sqrt 7 / Real.sqrt 9) ^ 2 = (5 / 6 : ℝ) ^ 2 := congrArg (· ^ 2) hsq
  rw [div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq2
  norm_num at hsq2

end Papers.arxiv_2304_07371
end
end
