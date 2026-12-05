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

public import Papers.arxiv_2304_07371.NonergodicAmplitude

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2304_07371.Prelims

/-!
# High-Frequency Response of Nonergodic Configurations

This module formalizes the time-domain ergodic/nonergodic response decomposition, asymptotic decay,
off-resonance beats, and unbounded resonance from Section 6 (`Response of nonergodic
configurations`) of Alex V. Plyukhin, *"Nonergodic Brownian oscillator: High-frequency response"*,
`arXiv:2304.07371v1` (Phys. Rev. E 107, 044107, 2023).

## Main declarations

- `Papers.arxiv_2304_07371.ergodicResponse_eq_steady_add_transient_of_gt_critical`,
  `Papers.arxiv_2304_07371.avgDisplacement_eq_steady_add_transient_add_nonergodic_of_gt_critical`:
  decompositions $q_e(t) = \frac{F_0}{m\omega_0^2}\{A\sin(\Omega t - \pi) + \varphi(t)\}$ and
  $q(t) = q_e(t) + q_{ne}(t)$ for $\omega > \omega_c$ and $\Omega \ge \omega_0$.
- `Papers.arxiv_2304_07371.tendsto_transientTerm_atTop_of_gt_critical`,
  `Papers.arxiv_2304_07371.tendsto_ergodicResponse_sub_steady_atTop_of_gt_critical`:
  asymptotic vanishing of $\varphi(t)$ and convergence of $q_e(t)$ to steady state as
  $t \to +\infty$.
- `Papers.arxiv_2304_07371.nonergodicResponse_eq_of_ne`,
  `Papers.arxiv_2304_07371.bddAbove_range_abs_nonergodicResponse_of_ne`:
  off-resonance beat formula and uniform boundedness of $q_{ne}(t)$ for $\Omega \ne \omega_*$.
- `Papers.arxiv_2304_07371.bddAbove_range_abs_avgDisplacement_of_ne`:
  uniform boundedness of the total response $q(t)$ for $\Omega \ge \omega_0$ with
  $\Omega \ne \omega_*$.
- `Papers.arxiv_2304_07371.nonergodicResponse_eq_of_eq`,
  `Papers.arxiv_2304_07371.unbounded_resonance_at_locModeFreq`:
  unbounded linear-in-$t$ resonance of $q_{ne}(t)$ and $q(t)$ at $\Omega = \omega_*$.

## Source correspondence

From `paper.tex` (`arXiv:2304.07371v1`, Section 6):
- Eqs. (30), (31): `ergodicResponse_eq_steady_add_transient_of_gt_critical`,
  `avgDisplacement_eq_steady_add_transient_add_nonergodic_of_gt_critical`.
- `paper.tex:695-714`: `tendsto_transientTerm_atTop_of_gt_critical`,
  `tendsto_ergodicResponse_sub_steady_atTop_of_gt_critical`.
- Eq. (34): `nonergodicResponse_eq_of_ne`,
  `bddAbove_range_abs_nonergodicResponse_of_ne`.
- `paper.tex:778-781`: `bddAbove_range_abs_avgDisplacement_of_ne`.
- Eq. (35): `nonergodicResponse_eq_of_eq`, `unbounded_resonance_at_locModeFreq`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval FourierTransform

namespace Papers.arxiv_2304_07371

/-! ### Private analytical helpers and exact sine-convolution integrals -/

private lemma intervalIntegrable_transient_gt {ω₀ l L t : ℝ} (hl : 1 / 2 < l ^ 2) (hL : 1 ≤ L) :
    IntervalIntegrable (fun x : ℝ ↦ x * Real.sqrt (1 - x ^ 2) * Real.sin (x * ω₀ * t) /
      (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  let m₀ := min (4 * l ^ 4) ((2 * l ^ 2 - 1) ^ 2)
  have hm₀ : 0 < m₀ := min_nonergodic_denom_pos hl
  have hcont : ContinuousOn (fun x : ℝ ↦ x * Real.sqrt (1 - x ^ 2) * Real.sin (x * ω₀ * t) /
      (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))) (Ioo 0 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ mul_ne_zero ?_ ?_
    · exact (nonergodic_denom_pos hl hx.1.le hx.2.le).ne'
    · have : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
      have : 1 ≤ L ^ 2 := by nlinarith
      linarith
  refine (integrableOn_inv_sqrt_one_sub_sq.const_mul (1 / m₀)).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hL2 : 1 - x ^ 2 ≤ L ^ 2 - x ^ 2 := by nlinarith
  have hden1 : 0 < (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 :=
    nonergodic_denom_pos hl hx.1.le hx.2.le
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hden1,
    abs_of_pos (lt_of_lt_of_le h1x2 hL2), abs_of_nonneg hx.1.le,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hnum1 : x * Real.sqrt (1 - x ^ 2) * |Real.sin (x * ω₀ * t)| ≤
      (1 * Real.sqrt (1 - x ^ 2)) * 1 := by
    refine mul_le_mul (mul_le_mul_of_nonneg_right hx.2.le (Real.sqrt_nonneg _))
      (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
  have hden_ge : m₀ * (1 - x ^ 2) ≤
      ((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2) :=
    mul_le_mul (nonergodic_denom_ge_min hl hx.1.le hx.2.le) hL2 h1x2.le hden1.le
  have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1x2
  have hsq2 : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x2.le
  calc x * Real.sqrt (1 - x ^ 2) * |Real.sin (x * ω₀ * t)| /
        (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))
      ≤ (1 * Real.sqrt (1 - x ^ 2)) / (m₀ * (1 - x ^ 2)) :=
        div_le_div₀ (by positivity) (by linarith) (mul_pos hm₀ h1x2) hden_ge
    _ = (1 * Real.sqrt (1 - x ^ 2)) / (m₀ * Real.sqrt (1 - x ^ 2) ^ 2) := by rw [hsq2]
    _ = 1 / m₀ * (1 / Real.sqrt (1 - x ^ 2)) := by field_simp [hm₀.ne', hsq_pos.ne']

private lemma integral_sin_sub_mul_sin_of_sq_ne {a b : ℝ} (hab : b ^ 2 ≠ a ^ 2) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, Real.sin (a * (t - τ)) * Real.sin (b * τ) =
      (b * Real.sin (a * t) - a * Real.sin (b * t)) / (b ^ 2 - a ^ 2) := by
  have hden : b ^ 2 - a ^ 2 ≠ 0 := sub_ne_zero.mpr hab
  let F : ℝ → ℝ := fun τ ↦
    -(a * Real.cos (a * (t - τ)) * Real.sin (b * τ) +
      b * Real.sin (a * (t - τ)) * Real.cos (b * τ)) / (b ^ 2 - a ^ 2)
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt F (Real.sin (a * (t - τ)) * Real.sin (b * τ)) τ := by
    intro τ _
    have h1 : HasDerivAt (fun s : ℝ ↦ a * (t - s)) (-a) τ := by
      have := ((hasDerivAt_id τ).const_sub t).const_mul a
      exact this.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ b * s) b τ := by
      simpa using (hasDerivAt_id τ).const_mul b
    have hc1 : HasDerivAt (fun s : ℝ ↦ Real.cos (a * (t - s)))
        (-Real.sin (a * (t - τ)) * (-a)) τ := (Real.hasDerivAt_cos _).comp τ h1
    have hs1 : HasDerivAt (fun s : ℝ ↦ Real.sin (a * (t - s)))
        (Real.cos (a * (t - τ)) * (-a)) τ := (Real.hasDerivAt_sin _).comp τ h1
    have hc2 : HasDerivAt (fun s : ℝ ↦ Real.cos (b * s))
        (-Real.sin (b * τ) * b) τ := (Real.hasDerivAt_cos _).comp τ h2
    have hs2 : HasDerivAt (fun s : ℝ ↦ Real.sin (b * s))
        (Real.cos (b * τ) * b) τ := (Real.hasDerivAt_sin _).comp τ h2
    have hnum : HasDerivAt
        (fun s : ℝ ↦ -(a * Real.cos (a * (t - s)) * Real.sin (b * s) +
          b * Real.sin (a * (t - s)) * Real.cos (b * s)))
        ((b ^ 2 - a ^ 2) * (Real.sin (a * (t - τ)) * Real.sin (b * τ))) τ := by
      have hp1 := (hc1.const_mul a).mul hs2
      have hp2 := (hs1.const_mul b).mul hc2
      exact (hp1.add hp2).neg.congr_deriv (by ring)
    exact (hnum.div_const (b ^ 2 - a ^ 2)).congr_deriv (by field_simp [hden])
  have hint : IntervalIntegrable (fun τ ↦ Real.sin (a * (t - τ)) * Real.sin (b * τ))
      volume 0 t :=
    (by fun_prop : Continuous fun τ : ℝ ↦
      Real.sin (a * (t - τ)) * Real.sin (b * τ)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  simp only [sub_self, mul_zero, Real.cos_zero, Real.sin_zero, sub_zero]
  ring

private lemma integral_sin_sub_mul_sin_of_eq {b : ℝ} (hb : b ≠ 0) (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, Real.sin (b * (t - τ)) * Real.sin (b * τ) =
      1 / 2 * (1 / b * Real.sin (b * t) - t * Real.cos (b * t)) := by
  let H : ℝ → ℝ := fun τ ↦
    1 / (4 * b) * Real.sin (b * (2 * τ - t)) - 1 / 2 * τ * Real.cos (b * t)
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt H (Real.sin (b * (t - τ)) * Real.sin (b * τ)) τ := by
    intro τ _
    have h1 : HasDerivAt (fun s : ℝ ↦ b * (2 * s - t)) (2 * b) τ := by
      have := (((hasDerivAt_id τ).const_mul 2).sub_const t).const_mul b
      exact this.congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 / (4 * b) * Real.sin (b * (2 * s - t)))
        (1 / 2 * Real.cos (b * (2 * τ - t))) τ := by
      have := ((Real.hasDerivAt_sin _).comp τ h1).const_mul (1 / (4 * b))
      exact this.congr_deriv (by field_simp [hb]; ring)
    have h3 : HasDerivAt (fun s : ℝ ↦ 1 / 2 * s * Real.cos (b * t))
        (1 / 2 * Real.cos (b * t)) τ := by
      convert ((hasDerivAt_id' τ).const_mul (1 / 2)).mul_const (Real.cos (b * t)) using 1
      ring
    refine (h2.sub h3).congr_deriv ?_
    have hadd : b * (t - τ) + b * τ = b * t := by ring
    have hsub : b * (2 * τ - t) = b * τ - b * (t - τ) := by ring
    rw [hsub, ← hadd, Real.cos_sub, Real.cos_add]
    ring
  have hint : IntervalIntegrable (fun τ ↦ Real.sin (b * (t - τ)) * Real.sin (b * τ))
      volume 0 t :=
    (by fun_prop : Continuous fun τ : ℝ ↦
      Real.sin (b * (t - τ)) * Real.sin (b * τ)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [H]
  have h1 : b * (2 * t - t) = b * t := by ring
  have h0 : b * (2 * 0 - t) = -(b * t) := by ring
  rw [h1, h0, Real.sin_neg]
  ring

/-! ### Nonergodic response component $q_{ne}(t)$ -/

/-- Off-resonance beat expression for the nonergodic response component
$q_{ne}(t) = \frac{F_0 G_0}{m} \frac{1}{\Omega^2 - \omega_*^2}
[\Omega \sin(\omega_* t) - \omega_* \sin(\Omega t)]$ for $\Omega^2 \ne \omega_*^2$. -/
theorem nonergodicResponse_eq_of_ne {m ω₀ ω F₀ Ω : ℝ}
    (hΩ : Ω ^ 2 ≠ locModeFreq ω₀ ω ^ 2) (t : ℝ) :
    nonergodicResponse m ω₀ ω F₀ Ω t =
      F₀ * locModeAmp ω₀ ω / m * (1 / (Ω ^ 2 - locModeFreq ω₀ ω ^ 2)) *
        (Ω * Real.sin (locModeFreq ω₀ ω * t) - locModeFreq ω₀ ω * Real.sin (Ω * t)) := by
  rw [nonergodicResponse_def]
  have hp : ∫ τ in (0 : ℝ)..t,
      (locModeAmp ω₀ ω * Real.sin (locModeFreq ω₀ ω * (t - τ))) * Real.sin (Ω * τ) =
      locModeAmp ω₀ ω * ∫ τ in (0 : ℝ)..t,
        Real.sin (locModeFreq ω₀ ω * (t - τ)) * Real.sin (Ω * τ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ by ring
  rw [hp, integral_sin_sub_mul_sin_of_sq_ne hΩ t]
  ring

/-- Uniform boundedness of $|q_{ne}(t)|$ in time when $\Omega^2 \ne \omega_*^2$. -/
theorem bddAbove_range_abs_nonergodicResponse_of_ne {m ω₀ ω F₀ Ω : ℝ}
    (hω₀ : 0 < ω₀) (hω : criticalFreq ω₀ < ω) (hΩ : Ω ^ 2 ≠ locModeFreq ω₀ ω ^ 2) :
    ∃ C > 0, ∀ t : ℝ, |nonergodicResponse m ω₀ ω F₀ Ω t| ≤ C := by
  have hG0 : 0 < locModeAmp ω₀ ω := locModeAmp_pos hω₀ hω
  have hωs : 0 < locModeFreq ω₀ ω := locModeFreq_pos hω₀ hω
  let C := |F₀| * locModeAmp ω₀ ω / |m| * (1 / |Ω ^ 2 - locModeFreq ω₀ ω ^ 2|) *
    (|Ω| + locModeFreq ω₀ ω) + 1
  refine ⟨C, by positivity, fun t ↦ ?_⟩
  rw [nonergodicResponse_eq_of_ne hΩ t, abs_mul, abs_mul, abs_div, abs_mul,
    abs_of_pos hG0, abs_one_div]
  have htri : |Ω * Real.sin (locModeFreq ω₀ ω * t) - locModeFreq ω₀ ω * Real.sin (Ω * t)| ≤
      |Ω| + locModeFreq ω₀ ω := by
    calc |Ω * Real.sin (locModeFreq ω₀ ω * t) - locModeFreq ω₀ ω * Real.sin (Ω * t)|
        ≤ |Ω * Real.sin (locModeFreq ω₀ ω * t)| + |locModeFreq ω₀ ω * Real.sin (Ω * t)| :=
          abs_sub _ _
      _ = |Ω| * |Real.sin (locModeFreq ω₀ ω * t)| +
            locModeFreq ω₀ ω * |Real.sin (Ω * t)| := by
          rw [abs_mul, abs_mul, abs_of_pos hωs]
      _ ≤ |Ω| * 1 + locModeFreq ω₀ ω * 1 := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_sin_le_one _
      _ = |Ω| + locModeFreq ω₀ ω := by ring
  have hpref : 0 ≤ |F₀| * locModeAmp ω₀ ω / |m| * (1 / |Ω ^ 2 - locModeFreq ω₀ ω ^ 2|) := by
    positivity
  calc |F₀| * locModeAmp ω₀ ω / |m| * (1 / |Ω ^ 2 - locModeFreq ω₀ ω ^ 2|) *
        |Ω * Real.sin (locModeFreq ω₀ ω * t) - locModeFreq ω₀ ω * Real.sin (Ω * t)|
      ≤ |F₀| * locModeAmp ω₀ ω / |m| * (1 / |Ω ^ 2 - locModeFreq ω₀ ω ^ 2|) *
          (|Ω| + locModeFreq ω₀ ω) :=
        mul_le_mul_of_nonneg_left htri hpref
    _ ≤ C := by dsimp [C]; linarith

/-- Unbounded resonance formula for the nonergodic response component at $\Omega = \omega_*$:
$q_{ne}(t) = \frac{F_0 G_0}{2m} \left[\frac{1}{\Omega}\sin(\Omega t) - t\cos(\Omega t)\right]$. -/
theorem nonergodicResponse_eq_of_eq {m ω₀ ω F₀ Ω : ℝ}
    (hω₀ : 0 < ω₀) (hω : criticalFreq ω₀ < ω) (hΩ : Ω = locModeFreq ω₀ ω) (t : ℝ) :
    nonergodicResponse m ω₀ ω F₀ Ω t =
      F₀ * locModeAmp ω₀ ω / (2 * m) * (1 / Ω * Real.sin (Ω * t) - t * Real.cos (Ω * t)) := by
  have hΩ_pos : 0 < Ω := hΩ ▸ locModeFreq_pos hω₀ hω
  rw [nonergodicResponse_def, hΩ]
  have hp : ∫ τ in (0 : ℝ)..t,
      (locModeAmp ω₀ ω * Real.sin (locModeFreq ω₀ ω * (t - τ))) *
        Real.sin (locModeFreq ω₀ ω * τ) =
      locModeAmp ω₀ ω * ∫ τ in (0 : ℝ)..t,
        Real.sin (locModeFreq ω₀ ω * (t - τ)) * Real.sin (locModeFreq ω₀ ω * τ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ by ring
  rw [hp, integral_sin_sub_mul_sin_of_eq (hΩ ▸ hΩ_pos.ne') t]
  ring

/-! ### Ergodic component $q_e(t)$, total decomposition, and transient asymptotics -/

/-- Decomposition of the ergodic response component for $\omega > \omega_c$ and
$\Omega \ge \omega_0$:
$q_e(t) = \frac{F_0}{m\omega_0^2}\{A(\lambda, \Lambda)\sin(\Omega t - \pi) + \varphi(t)\}$. -/
theorem ergodicResponse_eq_steady_add_transient_of_gt_critical {m ω₀ ω F₀ Ω : ℝ}
    (hω₀ : 0 < ω₀) (hω : criticalFreq ω₀ < ω) (hΩ : ω₀ ≤ Ω) (t : ℝ) :
    ergodicResponse m ω₀ ω F₀ Ω t =
      F₀ / (m * ω₀ ^ 2) *
        (steadyAmplitude (ω / ω₀) (Ω / ω₀) * Real.sin (Ω * t - Real.pi) +
          transientTerm ω₀ (ω / ω₀) (Ω / ω₀) t) := by
  have hl2 := half_lt_dimlessOscFreq_sq hω₀ hω
  have hL : 1 ≤ Ω / ω₀ := (one_le_div hω₀).mpr hΩ
  rw [ergodicResponse_def, steadyAmplitude_def, transientTerm_def, Real.sin_sub_pi]
  have hsw : (∫ τ in (0 : ℝ)..t, ergodicGreen ω₀ ω (t - τ) * Real.sin (Ω * τ)) =
      4 / (Real.pi * ω₀) * ∫ x in (0 : ℝ)..1,
        (x * Real.sqrt (1 - x ^ 2) / ((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4)) *
          (∫ τ in (0 : ℝ)..t, Real.sin (x * ω₀ * (t - τ)) * Real.sin (Ω * τ)) := by
    simp only [ergodicGreen_def]
    have hp1 : (∫ τ in (0 : ℝ)..t,
        4 / (Real.pi * ω₀) *
          (∫ x in (0 : ℝ)..1, Real.sin (x * ω₀ * (t - τ)) * x * Real.sqrt (1 - x ^ 2) /
            ((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4)) * Real.sin (Ω * τ)) =
        4 / (Real.pi * ω₀) * ∫ τ in (0 : ℝ)..t,
          ∫ x in (0 : ℝ)..1,
            (x * Real.sqrt (1 - x ^ 2) / ((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4)) *
              (Real.sin (x * ω₀ * (t - τ)) * Real.sin (Ω * τ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [mul_assoc]
      congr 1
      rw [mul_comm, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hp1]
    congr 1
    have hcont_prod : ContinuousOn
        (fun p : ℝ × ℝ ↦
          (p.2 * Real.sqrt (1 - p.2 ^ 2) /
            ((1 - 4 * (ω / ω₀) ^ 2) * p.2 ^ 2 + 4 * (ω / ω₀) ^ 4)) *
            (Real.sin (p.2 * ω₀ * (t - p.1)) * Real.sin (Ω * p.1)))
        (Set.uIcc 0 t ×ˢ Set.uIcc 0 1) := by
      refine ContinuousOn.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ ?_)
        (by fun_prop)
      rw [Set.uIcc_of_le zero_le_one] at hp
      exact (nonergodic_denom_pos hl2 hp.2.1 hp.2.2).ne'
    have hint_prod : IntegrableOn
        (fun p : ℝ × ℝ ↦
          (p.2 * Real.sqrt (1 - p.2 ^ 2) /
            ((1 - 4 * (ω / ω₀) ^ 2) * p.2 ^ 2 + 4 * (ω / ω₀) ^ 4)) *
            (Real.sin (p.2 * ω₀ * (t - p.1)) * Real.sin (Ω * p.1)))
        (Set.uIcc 0 t ×ˢ Set.uIcc 0 1) :=
      hcont_prod.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
    simp only [intervalIntegral.integral_of_le zero_le_one, ← Set.uIoc_of_le zero_le_one]
    rw [MeasureTheory.intervalIntegral_integral_swap (α := ℝ) (E := ℝ)
      (μ := volume.restrict (Ι (0 : ℝ) 1)) ?_]
    · refine setIntegral_congr_fun measurableSet_uIoc fun x _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
    · rw [Measure.prod_restrict]
      exact hint_prod.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  rw [hsw]
  have hint_split : (∫ x in (0 : ℝ)..1,
      (x * Real.sqrt (1 - x ^ 2) / ((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4)) *
        (∫ τ in (0 : ℝ)..t, Real.sin (x * ω₀ * (t - τ)) * Real.sin (Ω * τ))) =
      (∫ x in (0 : ℝ)..1,
        (Ω / ω₀ ^ 2) * (x * Real.sqrt (1 - x ^ 2) * Real.sin (x * ω₀ * t) /
          (((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4) * ((Ω / ω₀) ^ 2 - x ^ 2)))) -
      (∫ x in (0 : ℝ)..1,
        (Real.sin (Ω * t) / ω₀) * (x ^ 2 * Real.sqrt (1 - x ^ 2) /
          (((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4) * ((Ω / ω₀) ^ 2 - x ^ 2)))) := by
    rw [← intervalIntegral.integral_sub
      ((intervalIntegrable_transient_gt hl2 hL).const_mul (Ω / ω₀ ^ 2))
      ((intervalIntegrable_steadyAmplitude_gt hl2 hL).const_mul (Real.sin (Ω * t) / ω₀))]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
    · simp
    · have hsq_ne : Ω ^ 2 ≠ (x * ω₀) ^ 2 := by
        have : x * ω₀ < ω₀ := mul_lt_of_lt_one_left hω₀ hx_lt
        have : 0 ≤ x * ω₀ := mul_nonneg hx.1 hω₀.le
        nlinarith
      rw [integral_sin_sub_mul_sin_of_sq_ne hsq_ne t]
      have hden1 : (1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4 ≠ 0 :=
        (nonergodic_denom_pos hl2 hx.1 hx.2).ne'
      have hden2 : (Ω / ω₀) ^ 2 - x ^ 2 ≠ 0 := by
        have : x ^ 2 < 1 := by nlinarith [hx.1, hx_lt]
        have : 1 ≤ (Ω / ω₀) ^ 2 := by nlinarith
        linarith
      have hrel : Ω ^ 2 - (x * ω₀) ^ 2 = ω₀ ^ 2 * ((Ω / ω₀) ^ 2 - x ^ 2) := by
        field_simp [hω₀.ne']
      rw [hrel]
      field_simp [hω₀.ne', hden1, hden2]
  rw [hint_split, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    div_mul_eq_div_div]
  set I1 := ∫ x in (0 : ℝ)..1, x * Real.sqrt (1 - x ^ 2) * Real.sin (x * ω₀ * t) /
    (((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4) * ((Ω / ω₀) ^ 2 - x ^ 2))
  set I2 := ∫ x in (0 : ℝ)..1, x ^ 2 * Real.sqrt (1 - x ^ 2) /
    (((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4) * ((Ω / ω₀) ^ 2 - x ^ 2))
  field_simp [hω₀.ne', Real.pi_ne_zero]
  ring

/-- Combined total-response decomposition in nonergodic configurations ($\omega > \omega_c$,
$\Omega \ge \omega_0$) combining Eqs. (30) and (31):
$q(t) = \frac{F_0}{m\omega_0^2}\{A(\lambda, \Lambda)\sin(\Omega t - \pi) + \varphi(t)\} +
q_{ne}(t)$. -/
theorem avgDisplacement_eq_steady_add_transient_add_nonergodic_of_gt_critical {m ω₀ ω F₀ Ω : ℝ}
    (hω₀ : 0 < ω₀) (hω : criticalFreq ω₀ < ω) (hΩ : ω₀ ≤ Ω) (t : ℝ) :
    avgDisplacement m ω₀ ω F₀ Ω t =
      F₀ / (m * ω₀ ^ 2) *
        (steadyAmplitude (ω / ω₀) (Ω / ω₀) * Real.sin (Ω * t - Real.pi) +
          transientTerm ω₀ (ω / ω₀) (Ω / ω₀) t) +
      nonergodicResponse m ω₀ ω F₀ Ω t := by
  rw [avgDisplacement_eq_ergodicResponse_add_nonergodicResponse hω₀ hω t,
    ergodicResponse_eq_steady_add_transient_of_gt_critical hω₀ hω hΩ t]

private lemma nonergodic_wave_integrand_norm_le {l L s x : ℝ} (hl : 1 / 2 < l ^ 2) (hL : 1 ≤ L)
    (hx0 : 0 < x) (hx1 : x < 1) :
    ‖x * Real.sqrt (1 - x ^ 2) * s / (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))‖ ≤
      |s| * (1 / min (4 * l ^ 4) ((2 * l ^ 2 - 1) ^ 2) * (1 / Real.sqrt (1 - x ^ 2))) := by
  let m₀ := min (4 * l ^ 4) ((2 * l ^ 2 - 1) ^ 2)
  have hm₀ : 0 < m₀ := min_nonergodic_denom_pos hl
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
  have hL2 : 1 - x ^ 2 ≤ L ^ 2 - x ^ 2 := by nlinarith
  have hd1 : 0 < (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 :=
    nonergodic_denom_pos hl hx0.le hx1.le
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos hd1,
    abs_of_pos (lt_of_lt_of_le h1x2 hL2), abs_of_nonneg hx0.le,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hnum : x * Real.sqrt (1 - x ^ 2) * |s| ≤ |s| * Real.sqrt (1 - x ^ 2) := by
    have := mul_le_mul_of_nonneg_right hx1.le (mul_nonneg (Real.sqrt_nonneg (1 - x ^ 2))
      (abs_nonneg s))
    linarith
  have hden_ge : m₀ * (1 - x ^ 2) ≤
      ((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2) :=
    mul_le_mul (nonergodic_denom_ge_min hl hx0.le hx1.le) hL2 h1x2.le hd1.le
  have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1x2
  calc x * Real.sqrt (1 - x ^ 2) * |s| /
        (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))
      ≤ (|s| * Real.sqrt (1 - x ^ 2)) / (m₀ * (1 - x ^ 2)) :=
        div_le_div₀ (by positivity) hnum (mul_pos hm₀ h1x2) hden_ge
    _ = (|s| * Real.sqrt (1 - x ^ 2)) / (m₀ * Real.sqrt (1 - x ^ 2) ^ 2) := by
        rw [Real.sq_sqrt h1x2.le]
    _ = |s| * (1 / m₀ * (1 / Real.sqrt (1 - x ^ 2))) := by field_simp [hm₀.ne', hsq_pos.ne']

/-- Transient decay $\varphi(t) \to 0$ as $t \to +\infty$ in nonergodic configurations
($\lambda > \lambda_c$, $\Lambda \ge 1$). -/
theorem tendsto_transientTerm_atTop_of_gt_critical {ω₀ l L : ℝ} (hω₀ : 0 < ω₀)
    (hl0 : 0 < l) (hl : criticalDimlessFreq < l) (hL : 1 ≤ L) :
    Tendsto (transientTerm ω₀ l L) atTop (𝓝 0) := by
  have hl2 := half_lt_sq_of_gt_criticalDimlessFreq hl0 hl
  let w : ℝ → ℝ := fun x ↦
    if x ∈ Ioo (0 : ℝ) 1 then
      x * Real.sqrt (1 - x ^ 2) / (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))
    else 0
  have hw_nn : ∀ x, 0 ≤ w x := by
    intro x; dsimp [w]
    split_ifs with hx
    · have hd1 : 0 < (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 :=
        nonergodic_denom_pos hl2 hx.1.le hx.2.le
      have hd2 : 0 < L ^ 2 - x ^ 2 := by
        have : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
        nlinarith
      exact div_nonneg (mul_nonneg hx.1.le (Real.sqrt_nonneg _)) (mul_pos hd1 hd2).le
    · exact le_rfl
  have hw_int : Integrable w := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Ioo (0 : ℝ) 1)]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_inv_sqrt_one_sub_sq.const_mul
        (1 / min (4 * l ^ 4) ((2 * l ^ 2 - 1) ^ 2))).mono' ?_ ?_
      · have hcont : ContinuousOn (fun x : ℝ ↦
            x * Real.sqrt (1 - x ^ 2) /
              (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))) (Ioo 0 1) := by
          refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ mul_ne_zero ?_ ?_
          · exact (nonergodic_denom_pos hl2 hx.1.le hx.2.le).ne'
          · have : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
            nlinarith
        exact (hcont.aestronglyMeasurable measurableSet_Ioo).congr
          (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
            dsimp [w]; exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)).symm)
      · refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
        have hwx : w x = x * Real.sqrt (1 - x ^ 2) * 1 /
            (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2)) := by
          dsimp [w]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hx), mul_one]
        rw [hwx]
        simpa using nonergodic_wave_integrand_norm_le (s := 1) hl2 hL hx.1 hx.2
    · refine (integrableOn_zero (μ := volume) (s := (Ioo 0 1)ᶜ)).congr_fun ?_
        measurableSet_Ioo.compl
      intro x hx; dsimp [w]; exact (ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)).symm
  have hrl := Real.tendsto_integral_exp_smul_cocompact (fun x : ℝ ↦ (w x : ℂ))
  have him : Tendsto (fun u : ℝ ↦ -(∫ x : ℝ, 𝐞 (-(x * u)) • (w x : ℂ)).im) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Complex.continuous_im.tendsto 0).neg.comp (hrl.mono_left (atTop_le_cocompact (α := ℝ)))
  have hscale : Tendsto
      (fun t : ℝ ↦ -(∫ x : ℝ, 𝐞 (-(x * (ω₀ * t / (2 * Real.pi)))) • (w x : ℂ)).im)
      atTop (𝓝 0) :=
    him.comp ((Tendsto.const_mul_atTop hω₀ tendsto_id).atTop_div_const (by positivity))
  have hmul : Tendsto (fun t : ℝ ↦
      4 * L / Real.pi *
        (-(∫ x : ℝ, 𝐞 (-(x * (ω₀ * t / (2 * Real.pi)))) • (w x : ℂ)).im))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hscale.const_mul (4 * L / Real.pi)
  refine hmul.congr fun t ↦ ?_
  rw [transientTerm_def]
  congr 1
  have htot_int : Integrable (fun x : ℝ ↦ 𝐞 (-(x * (ω₀ * t / (2 * Real.pi)))) • (w x : ℂ)) := by
    refine Integrable.mono' hw_int ?_ ?_
    · exact ((by fun_prop : Continuous fun x : ℝ ↦
        𝐞 (-(x * (ω₀ * t / (2 * Real.pi))))).aestronglyMeasurable).smul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hw_int.aestronglyMeasurable)
    · refine ae_of_all _ fun x ↦ ?_
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hw_nn x)]
  have hint_eq : (∫ x : ℝ, 𝐞 (-(x * (ω₀ * t / (2 * Real.pi)))) • (w x : ℂ)).im =
      ∫ x in (0 : ℝ)..1,
        -(x * Real.sqrt (1 - x ^ 2) * Real.sin (x * ω₀ * t) /
          (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm htot_int,
      ← setIntegral_univ, ← Set.union_compl_self (Ioo (0 : ℝ) 1),
      setIntegral_union disjoint_compl_right measurableSet_Ioo.compl
        (Complex.imCLM.integrable_comp htot_int).integrableOn
        (Complex.imCLM.integrable_comp htot_int).integrableOn]
    have hzero : ∫ x in (Ioo (0 : ℝ) 1)ᶜ,
        Complex.imCLM (𝐞 (-(x * (ω₀ * t / (2 * Real.pi)))) • (w x : ℂ)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      dsimp [w]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hx h)]; simp
    rw [hzero, add_zero]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hwx : w x = x * Real.sqrt (1 - x ^ 2) /
        (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2)) := by
      dsimp [w]; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)
    rw [Complex.imCLM_apply, hwx, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    have harg : (2 * Real.pi * -(x * (ω₀ * t / (2 * Real.pi))) : ℝ) * Complex.I =
        (-(x * ω₀ * t) : ℝ) * Complex.I := by
      push_cast; field_simp [Real.pi_ne_zero]
    rw [harg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  rw [hint_eq, intervalIntegral.integral_neg, neg_neg]

/-- Asymptotic convergence of the ergodic component $q_e(t)$ to its steady-state oscillation
$\frac{F_0 A}{m\omega_0^2}\sin(\Omega t - \pi)$ as $t \to +\infty$ in nonergodic configurations. -/
theorem tendsto_ergodicResponse_sub_steady_atTop_of_gt_critical {m ω₀ ω F₀ Ω : ℝ}
    (hω₀ : 0 < ω₀) (hω : criticalFreq ω₀ < ω) (hΩ : ω₀ ≤ Ω) :
    Tendsto (fun t : ℝ ↦ ergodicResponse m ω₀ ω F₀ Ω t -
        F₀ / (m * ω₀ ^ 2) * (steadyAmplitude (ω / ω₀) (Ω / ω₀) * Real.sin (Ω * t - Real.pi)))
      atTop (𝓝 0) := by
  have hl0 : 0 < ω / ω₀ := div_pos (lt_trans (criticalFreq_pos hω₀) hω) hω₀
  have hl : criticalDimlessFreq < ω / ω₀ := (dimlessOscFreq_gt_critical_iff hω₀).mpr hω
  have hL : 1 ≤ Ω / ω₀ := (one_le_div hω₀).mpr hΩ
  have hlim := (tendsto_transientTerm_atTop_of_gt_critical hω₀ hl0 hl hL).const_mul
    (F₀ / (m * ω₀ ^ 2))
  rw [mul_zero] at hlim
  refine hlim.congr fun t ↦ ?_
  rw [ergodicResponse_eq_steady_add_transient_of_gt_critical hω₀ hω hΩ t]; ring

private lemma abs_ergodicResponse_le_of_gt_critical {m ω₀ ω F₀ Ω : ℝ}
    (hω₀ : 0 < ω₀) (hω : criticalFreq ω₀ < ω) (hΩ : ω₀ ≤ Ω) :
    ∃ Ce ≥ 0, ∀ t : ℝ, |ergodicResponse m ω₀ ω F₀ Ω t| ≤ Ce := by
  have hl2 := half_lt_dimlessOscFreq_sq hω₀ hω
  have hΩ_pos : 0 < Ω := lt_of_lt_of_le hω₀ hΩ
  have hL : 1 ≤ Ω / ω₀ := (one_le_div hω₀).mpr hΩ
  let m₀ := min (4 * (ω / ω₀) ^ 4) ((2 * (ω / ω₀) ^ 2 - 1) ^ 2)
  have hm₀ : 0 < m₀ := min_nonergodic_denom_pos hl2
  let Ce := |F₀ / (m * ω₀ ^ 2)| *
    (|steadyAmplitude (ω / ω₀) (Ω / ω₀)| +
      4 * (Ω / ω₀) / Real.pi * ∫ x in Ioo (0 : ℝ) 1, 1 / m₀ * (1 / Real.sqrt (1 - x ^ 2)))
  refine ⟨Ce, mul_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _)
    (mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ by positivity))), fun t ↦ ?_⟩
  rw [ergodicResponse_eq_steady_add_transient_of_gt_critical hω₀ hω hΩ t, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : |steadyAmplitude (ω / ω₀) (Ω / ω₀) * Real.sin (Ω * t - Real.pi)| ≤
      |steadyAmplitude (ω / ω₀) (Ω / ω₀)| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have h2 : |transientTerm ω₀ (ω / ω₀) (Ω / ω₀) t| ≤
      4 * (Ω / ω₀) / Real.pi * ∫ x in Ioo (0 : ℝ) 1, 1 / m₀ * (1 / Real.sqrt (1 - x ^ 2)) := by
    rw [transientTerm_def, abs_mul, abs_of_pos (by positivity : 0 < 4 * (Ω / ω₀) / Real.pi)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun x ↦
          norm_nonneg (x * Real.sqrt (1 - x ^ 2) * Real.sin (x * ω₀ * t) /
            (((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4) *
              ((Ω / ω₀) ^ 2 - x ^ 2))))
        (integrableOn_inv_sqrt_one_sub_sq.const_mul (1 / m₀)) ?_)
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
    calc ‖x * Real.sqrt (1 - x ^ 2) * Real.sin (x * ω₀ * t) /
            (((1 - 4 * (ω / ω₀) ^ 2) * x ^ 2 + 4 * (ω / ω₀) ^ 4) * ((Ω / ω₀) ^ 2 - x ^ 2))‖
        ≤ |Real.sin (x * ω₀ * t)| * (1 / m₀ * (1 / Real.sqrt (1 - x ^ 2))) :=
          nonergodic_wave_integrand_norm_le hl2 hL hx.1 hx.2
      _ ≤ 1 * (1 / m₀ * (1 / Real.sqrt (1 - x ^ 2))) :=
          mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
      _ = 1 / m₀ * (1 / Real.sqrt (1 - x ^ 2)) := one_mul _
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-! ### Off-resonance boundedness and unbounded total resonance at $\Omega = \omega_*$ -/

/-- Uniform boundedness of the total response $|q(t)|$ in time for off-resonance high
frequencies $\Omega \ge \omega_0$ with $\Omega \ne \omega_*$ in nonergodic configurations
($\omega > \omega_c$). -/
theorem bddAbove_range_abs_avgDisplacement_of_ne {m ω₀ ω F₀ Ω : ℝ}
    (hω₀ : 0 < ω₀) (hω : criticalFreq ω₀ < ω) (hΩ_ge : ω₀ ≤ Ω)
    (hΩ_ne : Ω ≠ locModeFreq ω₀ ω) :
    ∃ C > 0, ∀ t : ℝ, |avgDisplacement m ω₀ ω F₀ Ω t| ≤ C := by
  have hΩ_pos : 0 < Ω := lt_of_lt_of_le hω₀ hΩ_ge
  have hωs_pos : 0 < locModeFreq ω₀ ω := locModeFreq_pos hω₀ hω
  have hΩ_sq_ne : Ω ^ 2 ≠ locModeFreq ω₀ ω ^ 2 := fun hsq ↦ by
    have habs := (sq_eq_sq_iff_abs_eq_abs Ω (locModeFreq ω₀ ω)).mp hsq
    rw [abs_of_pos hΩ_pos, abs_of_pos hωs_pos] at habs
    exact hΩ_ne habs
  obtain ⟨Ce, hCe, hqe⟩ :=
    abs_ergodicResponse_le_of_gt_critical (m := m) (F₀ := F₀) hω₀ hω hΩ_ge
  obtain ⟨Cne, hCne, hqne⟩ :=
    bddAbove_range_abs_nonergodicResponse_of_ne (m := m) (F₀ := F₀) hω₀ hω hΩ_sq_ne
  refine ⟨Ce + Cne, by linarith, fun t ↦ ?_⟩
  rw [avgDisplacement_eq_ergodicResponse_add_nonergodicResponse hω₀ hω t]
  exact (abs_add_le _ _).trans (add_le_add (hqe t) (hqne t))

/-- Unbounded linear-in-$t$ resonance of the total response $q(t) = q_e(t) + q_{ne}(t)$ when a
nonergodic oscillator ($\omega > \omega_c$) is driven at the localized normal mode frequency
$\Omega = \omega_*$. -/
theorem unbounded_resonance_at_locModeFreq {m ω₀ ω F₀ Ω : ℝ}
    (hm : m ≠ 0) (hω₀ : 0 < ω₀) (hω : criticalFreq ω₀ < ω) (hF₀ : F₀ ≠ 0)
    (hΩ : Ω = locModeFreq ω₀ ω) :
    ∀ M : ℝ, ∃ t : ℝ, 0 < t ∧ M < |avgDisplacement m ω₀ ω F₀ Ω t| := by
  intro M
  have hΩ_gt : ω₀ < Ω := hΩ ▸ locModeFreq_gt_cutoff hω₀ hω
  have hΩ_pos : 0 < Ω := lt_trans hω₀ hΩ_gt
  obtain ⟨Ce, _, hqe_bd⟩ :=
    abs_ergodicResponse_le_of_gt_critical (m := m) (F₀ := F₀) hω₀ hω hΩ_gt.le
  have hG0 : 0 < locModeAmp ω₀ ω := locModeAmp_pos hω₀ hω
  let c₀ := |F₀ * locModeAmp ω₀ ω / (2 * m)|
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((max M 0 + Ce) / (c₀ * (2 * Real.pi / Ω)))
  let n := k + 1
  let t := 2 * Real.pi * (n : ℝ) / Ω
  have ht_pos : 0 < t := by dsimp [t]; positivity
  refine ⟨t, ht_pos, ?_⟩
  rw [avgDisplacement_eq_ergodicResponse_add_nonergodicResponse hω₀ hω t,
    nonergodicResponse_eq_of_eq hω₀ hω hΩ t]
  have harg : Ω * t = ((2 * n : ℕ) : ℝ) * Real.pi := by
    dsimp [t]; push_cast; field_simp [hΩ_pos.ne']
  have hsin_zero : Real.sin (Ω * t) = 0 := by rw [harg]; exact Real.sin_nat_mul_pi (2 * n)
  have hcos_one : Real.cos (Ω * t) = 1 := by
    rw [harg, Real.cos_nat_mul_pi (2 * n), pow_mul, neg_one_sq, one_pow]
  have hqne_abs :
      |F₀ * locModeAmp ω₀ ω / (2 * m) * (1 / Ω * Real.sin (Ω * t) - t * Real.cos (Ω * t))| =
        c₀ * t := by
    rw [hsin_zero, hcos_one, mul_zero, zero_sub, mul_one, mul_neg, abs_neg, abs_mul,
      abs_of_pos ht_pos]
  have htri : |ergodicResponse m ω₀ ω F₀ Ω t +
        F₀ * locModeAmp ω₀ ω / (2 * m) * (1 / Ω * Real.sin (Ω * t) - t * Real.cos (Ω * t))| ≥
      c₀ * t - Ce := by
    have hsub := abs_sub_abs_le_abs_sub
      (F₀ * locModeAmp ω₀ ω / (2 * m) * (1 / Ω * Real.sin (Ω * t) - t * Real.cos (Ω * t)))
      (-ergodicResponse m ω₀ ω F₀ Ω t)
    rw [sub_neg_eq_add, add_comm, abs_neg, hqne_abs] at hsub
    linarith [hqe_bd t]
  have hct_gt : max M 0 + Ce < c₀ * t := by
    have hk_lt : (max M 0 + Ce) / (c₀ * (2 * Real.pi / Ω)) < (n : ℝ) := by
      dsimp [n]; push_cast; linarith
    rw [div_lt_iff₀ (by positivity)] at hk_lt
    calc max M 0 + Ce < (n : ℝ) * (c₀ * (2 * Real.pi / Ω)) := hk_lt
      _ = c₀ * t := by dsimp [t]; ring
  linarith [le_max_left M 0]

end Papers.arxiv_2304_07371
end
end
