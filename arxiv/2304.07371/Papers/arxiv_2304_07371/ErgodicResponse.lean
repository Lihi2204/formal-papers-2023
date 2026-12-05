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

public import Papers.arxiv_2304_07371.ErgodicAmplitude

import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Response of General Ergodic Configurations

This module formalizes the dynamical decomposition, $(\lambda = 1/2, \Lambda = 1)$ transient
recovery, and long-time steady-state asymptotics in Section 5 (*"Response of general ergodic
configurations"*) of Alex V. Plyukhin, *"Nonergodic Brownian oscillator: High-frequency
response"*, `arXiv:2304.07371v1` (Phys. Rev. E 107, 044107, 2023),
`paper.tex` (lines 467–615), building on
`Papers.arxiv_2304_07371.ErgodicAmplitude`.

## Main declarations

- `Papers.arxiv_2304_07371.transientTerm_integrable_of_le_critical`,
  `Papers.arxiv_2304_07371.transientTerm_not_integrable_critical`,
  `Papers.arxiv_2304_07371.transientTerm_not_integrable_critical_witness`:
  convergence of the transient integral on
  $(\lambda \le \lambda_c, \Lambda \ge 1) \setminus \{(\lambda_c, 1)\}$ and divergence at
  $(\lambda_c, 1)$ when $\sin(\omega_0 t) \neq 0$.
- `Papers.arxiv_2304_07371.ergodicResponse_eq_steady_add_transient`,
  `Papers.arxiv_2304_07371.avgDisplacement_eq_steady_pi_shift_of_le_critical`:
  decomposition $q(t) = \frac{F_0}{m\omega_0^2}\{-A\sin(\Omega t) + \varphi(t)\} =
  \frac{F_0}{m\omega_0^2}\{A\sin(\Omega t - \pi) + \varphi(t)\}$ for ergodic configurations.
- `Papers.arxiv_2304_07371.transientTerm_half_one`,
  `Papers.arxiv_2304_07371.ergodicResponse_half_one_recovers_special`:
  special ergodic evaluation $\varphi(t) = 8 J_1(\omega_0 t)$ at $(\lambda = 1/2, \Lambda = 1)$
  and recovery of Eq. (22).
- `Papers.arxiv_2304_07371.tendsto_transientTerm_atTop_of_le_critical`,
  `Papers.arxiv_2304_07371.tendsto_transientTerm_atTop_of_lt_critical`,
  `Papers.arxiv_2304_07371.tendsto_avgDisplacement_sub_steady_atTop_of_le_critical`,
  `Papers.arxiv_2304_07371.tendsto_avgDisplacement_sub_steady_atTop_of_lt_critical`:
  vanishing of the transient $\varphi(t) \to 0$ and asymptotic convergence to the
  $\pi$-phase-shifted steady-state oscillation as $t \to \infty$ for $0 < \lambda \le \lambda_c$
  and $\Lambda \ge 1$ with $(\lambda, \Lambda) \neq (\lambda_c, 1)$.

## Source correspondence

From `paper.tex` (`arXiv:2304.07371v1`, Section V, lines 467–615):
- `paper.tex:515-521`: `transientTerm_integrable_of_le_critical`,
  `transientTerm_not_integrable_critical`, `transientTerm_not_integrable_critical_witness`.
- Eqs. (23), (28): `ergodicResponse_eq_steady_add_transient`,
  `avgDisplacement_eq_steady_pi_shift_of_le_critical`.
- `paper.tex:540-544`: `transientTerm_half_one`, `ergodicResponse_half_one_recovers_special`.
- Eq. (29), `paper.tex:582-592`: `tendsto_transientTerm_atTop_of_le_critical`,
  `tendsto_transientTerm_atTop_of_lt_critical`,
  `tendsto_avgDisplacement_sub_steady_atTop_of_le_critical`,
  `tendsto_avgDisplacement_sub_steady_atTop_of_lt_critical`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2304_07371

/-! ### Integrability and critical divergence of the transient integral -/

/-- For $(\lambda \le \lambda_c, \Lambda \ge 1) \setminus \{(\lambda_c, 1)\}$, the integrand of
$\varphi(t)$ is interval integrable on $[0, 1]$ (`paper.tex:515-518`). -/
theorem transientTerm_integrable_of_le_critical {ω₀ l L t : ℝ} (hl0 : 0 ≤ l)
    (hl : l ≤ criticalDimlessFreq) (hL : 1 ≤ L)
    (hne : ¬ (l = criticalDimlessFreq ∧ L = 1)) :
    IntervalIntegrable
      (fun x : ℝ ↦ x * Real.sqrt (1 - x ^ 2) * Real.sin (x * ω₀ * t) /
        (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2)))
      volume 0 1 := by
  have hbase := intervalIntegrable_ergodic_weighted
    (φ := fun x ↦ x * Real.sin (x * ω₀ * t)) (M := |ω₀| * |t| + 1)
    hl0 hl hL hne (by fun_prop) fun x hx ↦ ?_
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hbase ⊢
    exact hbase.congr_fun (fun x _ ↦ by ring) measurableSet_Ioo
  · rw [abs_mul, abs_of_pos hx.1]
    have hsin : |Real.sin (x * ω₀ * t)| ≤ x * |ω₀| * |t| :=
      Real.abs_sin_le_abs.trans_eq
        (by rw [abs_mul, abs_mul, abs_of_pos hx.1])
    have h1 : x * |Real.sin (x * ω₀ * t)| ≤ x * (x * |ω₀| * |t|) :=
      mul_le_mul_of_nonneg_left hsin hx.1.le
    nlinarith [sq_nonneg x]

/-- At the critical point $(\lambda_c, 1)$, if $\sin(\omega_0 t) \neq 0$, the integrand of
$\varphi(t)$ behaves as $(1 - x^2)^{-3/2}$ near $x = 1$ and is not integrable on $[0, 1]$
(`paper.tex:519-521`). -/
theorem transientTerm_not_integrable_critical {ω₀ t : ℝ} (hsin : Real.sin (ω₀ * t) ≠ 0) :
    ¬ IntervalIntegrable
      (fun x : ℝ ↦ x * Real.sqrt (1 - x ^ 2) * Real.sin (x * ω₀ * t) /
        (((1 - 4 * criticalDimlessFreq ^ 2) * x ^ 2 + 4 * criticalDimlessFreq ^ 4) *
          ((1 : ℝ) ^ 2 - x ^ 2)))
      volume 0 1 := by
  intro hint
  set s : ℝ := |Real.sin (ω₀ * t)|
  have hs_pos : 0 < s := abs_pos.mpr hsin
  have hcont : ContinuousAt (fun x : ℝ ↦ Real.sin (x * ω₀ * t)) 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.sin (x * ω₀ * t)).continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (s / 2) (half_pos hs_pos)
  set a : ℝ := max (1 / 2) (1 - δ)
  have ha_ge : (1 / 2 : ℝ) ≤ a := le_max_left _ _
  have ha_lt : a < 1 := max_lt (by norm_num) (sub_lt_self 1 hδ_pos)
  have hIoo : IntegrableOn
      (fun x : ℝ ↦ x * Real.sqrt (1 - x ^ 2) * Real.sin (x * ω₀ * t) /
        (((1 - 4 * criticalDimlessFreq ^ 2) * x ^ 2 + 4 * criticalDimlessFreq ^ 4) *
          ((1 : ℝ) ^ 2 - x ^ 2)))
      (Ioo a 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 hint).mono_set
      (Ioo_subset_Ioo (by linarith) le_rfl)
  have hc4 : criticalDimlessFreq ^ 4 = 1 / 4 := by
    calc criticalDimlessFreq ^ 4 = (criticalDimlessFreq ^ 2) ^ 2 := by ring
      _ = 1 / 4 := by rw [criticalDimlessFreq_sq]; norm_num
  set c : ℝ := (1 / 2) * (s / 2) * (2 : ℝ) ^ (-3 / 2 : ℝ)
  have hc_pos : 0 < c := by positivity
  have hdom : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ (-3 / 2 : ℝ)) (Ioo a 1) := by
    have hcont_dom : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ (-3 / 2 : ℝ)) (Ioo a 1) :=
      ContinuousOn.rpow_const (by fun_prop) fun x hx ↦
        Or.inl (sub_ne_zero.mpr hx.2.ne')
    have hmeas_dom : AEStronglyMeasurable (fun x : ℝ ↦ (1 - x) ^ (-3 / 2 : ℝ))
        (volume.restrict (Ioo a 1)) :=
      hcont_dom.aestronglyMeasurable measurableSet_Ioo
    refine (hIoo.abs.const_mul c⁻¹).mono' hmeas_dom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_half : (1 / 2 : ℝ) < x := lt_of_le_of_lt ha_ge hx.1
    have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx_half, hx.2]
    have hx0 : 0 < 1 - x := sub_pos.mpr hx.2
    have hdist : dist x 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2), neg_sub]
      linarith [le_max_right (1 / 2 : ℝ) (1 - δ), hx.1]
    have hsin_x : s / 2 ≤ |Real.sin (x * ω₀ * t)| := by
      have h1 := hδ hdist
      rw [Real.dist_eq, one_mul] at h1
      have h2 : s - |Real.sin (x * ω₀ * t)| ≤ |Real.sin (x * ω₀ * t) - Real.sin (ω₀ * t)| := by
        simpa [s, abs_sub_comm] using abs_sub_abs_le_abs_sub (Real.sin (ω₀ * t))
          (Real.sin (x * ω₀ * t))
      linarith
    have hden : ((1 - 4 * criticalDimlessFreq ^ 2) * x ^ 2 + 4 * criticalDimlessFreq ^ 4) *
        ((1 : ℝ) ^ 2 - x ^ 2) = (1 - x ^ 2) ^ 2 := by
      rw [criticalDimlessFreq_sq, hc4]; ring
    have hrpow : Real.sqrt (1 - x ^ 2) / (1 - x ^ 2) ^ 2 = (1 - x ^ 2) ^ (-3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 - x ^ 2) 2, ← Real.rpow_sub hx1]; norm_num
    have hrpow_le : (2 : ℝ) ^ (-3 / 2 : ℝ) * (1 - x) ^ (-3 / 2 : ℝ) ≤
        (1 - x ^ 2) ^ (-3 / 2 : ℝ) := by
      rw [← Real.mul_rpow two_pos.le hx0.le]
      exact Real.rpow_le_rpow_of_nonpos hx1 (by nlinarith [hx_half, hx.2]) (by norm_num)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _), hden,
      abs_div, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < x),
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (sq_pos_of_pos hx1)]
    have hrew : x * Real.sqrt (1 - x ^ 2) * |Real.sin (x * ω₀ * t)| / (1 - x ^ 2) ^ 2 =
        x * |Real.sin (x * ω₀ * t)| * (1 - x ^ 2) ^ (-3 / 2 : ℝ) := by
      rw [← hrpow]; ring
    rw [hrew]
    calc (1 - x) ^ (-3 / 2 : ℝ)
        = c⁻¹ * ((1 / 2) * (s / 2) * ((2 : ℝ) ^ (-3 / 2 : ℝ) * (1 - x) ^ (-3 / 2 : ℝ))) := by
            dsimp [c]; field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * (x * |Real.sin (x * ω₀ * t)| * (1 - x ^ 2) ^ (-3 / 2 : ℝ)) := by
            gcongr
  set d : ℝ := 1 - a
  have hd_pos : 0 < d := sub_pos.mpr ha_lt
  have hint_u : IntervalIntegrable (fun u : ℝ ↦ u ^ (-3 / 2 : ℝ)) volume 0 d := by
    have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le ha_lt.le).2 hdom
    have hsym := (h1.comp_sub_left 1).symm
    have heq0 : (1 : ℝ) - 1 = 0 := sub_self 1
    have heq1 : (1 : ℝ) - a = d := rfl
    rw [heq0, heq1] at hsym
    exact hsym.congr fun u _ ↦ by rw [sub_sub_cancel]
  have hIoo_u : IntegrableOn (fun u : ℝ ↦ u ^ (-3 / 2 : ℝ)) (Ioo 0 d) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hd_pos.le).1 hint_u
  set M : ℝ := ∫ u in Ioo (0 : ℝ) d, u ^ (-3 / 2 : ℝ)
  set C : ℝ := 2 * d ^ (-1 / 2 : ℝ)
  set B : ℝ := |M| + |C| + 1
  have hB : 0 < B := by positivity
  set ε : ℝ := min (d / 2) (B⁻¹ ^ 2)
  have hε0 : 0 < ε := lt_min (half_pos hd_pos) (sq_pos_of_pos (inv_pos.mpr hB))
  have hε_d : ε ≤ d := (min_le_left _ _).trans (half_le_self hd_pos.le)
  have hle_M : ∫ u in ε..d, u ^ (-3 / 2 : ℝ) ≤ M := by
    rw [intervalIntegral.integral_of_le hε_d, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set hIoo_u
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ Real.rpow_nonneg hu.1.le _)
      (Eventually.of_forall fun u hu ↦ ⟨lt_trans hε0 hu.1, hu.2⟩)
  have heval : ∫ u in ε..d, u ^ (-3 / 2 : ℝ) = 2 * ε ^ (-1 / 2 : ℝ) - C := by
    rw [integral_rpow (Or.inr ⟨by norm_num, fun h ↦ by
      rw [uIcc_of_le hε_d] at h; linarith [h.1]⟩)]
    rw [show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num]; dsimp [C]; ring
  rw [heval] at hle_M
  have hε_rpow : B ≤ ε ^ (-1 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hε0 (min_le_right (d / 2) (B⁻¹ ^ 2))
      (by norm_num : (-1 / 2 : ℝ) ≤ 0)
    have h2 : (B⁻¹ ^ 2) ^ (-1 / 2 : ℝ) = B := by
      rw [← Real.rpow_natCast (B⁻¹) 2, ← Real.rpow_mul (inv_nonneg.mpr hB.le)]
      norm_num [Real.rpow_neg_one, inv_inv]
    linarith
  have hM_le : M ≤ |M| := le_abs_self M
  have hC_le : C ≤ |C| := le_abs_self C
  have hM0 : 0 ≤ |M| := abs_nonneg M
  have hC0 : 0 ≤ |C| := abs_nonneg C
  have hB_def : B = |M| + |C| + 1 := rfl
  linarith

/-- Non-vacuity witness for `transientTerm_not_integrable_critical` at
$\omega_0 = 1$, $t = \pi / 2$. -/
theorem transientTerm_not_integrable_critical_witness :
    ¬ IntervalIntegrable
      (fun x : ℝ ↦ x * Real.sqrt (1 - x ^ 2) * Real.sin (x * 1 * (Real.pi / 2)) /
        (((1 - 4 * criticalDimlessFreq ^ 2) * x ^ 2 + 4 * criticalDimlessFreq ^ 4) *
          ((1 : ℝ) ^ 2 - x ^ 2)))
      volume 0 1 :=
  transientTerm_not_integrable_critical (ω₀ := 1) (t := Real.pi / 2)
    (by rw [one_mul, Real.sin_pi_div_two]; exact one_ne_zero)

/-! ### Decomposition into steady-state and transient terms -/

private lemma integral_sin_sub_mul_sin {a b : ℝ} (t : ℝ) (hba : a ≠ b) (hba' : a + b ≠ 0) :
    ∫ τ in (0 : ℝ)..t, Real.sin (a * (t - τ)) * Real.sin (b * τ) =
      (-a * Real.sin (b * t) + b * Real.sin (a * t)) / (b ^ 2 - a ^ 2) := by
  have hsub : b - a ≠ 0 := sub_ne_zero.mpr hba.symm
  have hadd : b + a ≠ 0 := by rwa [add_comm]
  have hprod : (fun τ : ℝ ↦ Real.sin (a * (t - τ)) * Real.sin (b * τ)) =
      fun τ : ℝ ↦ (Real.cos ((b + a) * τ - a * t) - Real.cos ((b - a) * τ + a * t)) / 2 := by
    ext τ
    have hc1 : Real.cos ((b + a) * τ - a * t) =
        Real.cos (b * τ) * Real.cos (a * (t - τ)) + Real.sin (b * τ) * Real.sin (a * (t - τ)) := by
      rw [show (b + a) * τ - a * t = b * τ - a * (t - τ) by ring, Real.cos_sub]
    have hc2 : Real.cos ((b - a) * τ + a * t) =
        Real.cos (b * τ) * Real.cos (a * (t - τ)) - Real.sin (b * τ) * Real.sin (a * (t - τ)) := by
      rw [show (b - a) * τ + a * t = b * τ + a * (t - τ) by ring, Real.cos_add]
    linarith [mul_comm (Real.sin (a * (t - τ))) (Real.sin (b * τ))]
  rw [hprod, intervalIntegral.integral_div, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun τ : ℝ ↦ Real.cos ((b + a) * τ - a * t)).intervalIntegrable 0 t)
    ((by fun_prop : Continuous fun τ : ℝ ↦ Real.cos ((b - a) * τ + a * t)).intervalIntegrable 0 t)]
  have hi1 : ∫ τ in (0 : ℝ)..t, Real.cos ((b + a) * τ - a * t) =
      (Real.sin (b * t) + Real.sin (a * t)) / (b + a) := by
    have h := intervalIntegral.integral_comp_mul_sub (fun u ↦ Real.cos u) hadd (a := (0 : ℝ))
      (b := t) (d := a * t)
    rw [integral_cos, smul_eq_mul, mul_zero, zero_sub, Real.sin_neg,
      show (b + a) * t - a * t = b * t by ring] at h
    rw [h, inv_mul_eq_div]; congr 1; ring
  have hi2 : ∫ τ in (0 : ℝ)..t, Real.cos ((b - a) * τ + a * t) =
      (Real.sin (b * t) - Real.sin (a * t)) / (b - a) := by
    have h := intervalIntegral.integral_comp_mul_add (fun u ↦ Real.cos u) hsub (a := (0 : ℝ))
      (b := t) (d := a * t)
    rw [integral_cos, smul_eq_mul, mul_zero, zero_add,
      show (b - a) * t + a * t = b * t by ring] at h
    rw [h, inv_mul_eq_div]
  rw [hi1, hi2]
  have hsq : b ^ 2 - a ^ 2 ≠ 0 := by
    rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring]; exact mul_ne_zero hsub hadd
  field_simp [hsub, hadd, hsq]; ring

/-- Exact decomposition of the average displacement $q(t)$ in ergodic configurations
$(\omega \le \omega_c, \Omega \ge \omega_0) \setminus \{(\omega_c, \omega_0)\}$ into the
steady-state amplitude $A(\lambda, \Lambda)$ and transient $\varphi(t)$ (Eq. (23)). -/
theorem ergodicResponse_eq_steady_add_transient {m ω₀ ω F₀ Ω : ℝ}
    (hω₀ : 0 < ω₀) (hω0 : 0 ≤ ω) (hω : ω ≤ criticalFreq ω₀) (hΩ : ω₀ ≤ Ω)
    (hne : ¬ (ω = criticalFreq ω₀ ∧ Ω = ω₀)) (t : ℝ) :
    avgDisplacement m ω₀ ω F₀ Ω t =
      F₀ / (m * ω₀ ^ 2) *
        (-steadyAmplitude (ω / ω₀) (Ω / ω₀) * Real.sin (Ω * t) +
          transientTerm ω₀ (ω / ω₀) (Ω / ω₀) t) := by
  have hl0 : 0 ≤ ω / ω₀ := div_nonneg hω0 hω₀.le
  have hl : ω / ω₀ ≤ criticalDimlessFreq := (dimlessOscFreq_le_critical_iff hω₀).2 hω
  have hL : 1 ≤ Ω / ω₀ := (one_le_div hω₀).2 hΩ
  have hne' : ¬ (ω / ω₀ = criticalDimlessFreq ∧ Ω / ω₀ = 1) := fun h ↦ hne
    ⟨(dimlessOscFreq_eq_critical_iff hω₀).1 h.1, (div_eq_one_iff_eq hω₀.ne').1 h.2⟩
  set l : ℝ := ω / ω₀
  set L : ℝ := Ω / ω₀
  have hΩ_eq : Ω = L * ω₀ := by dsimp [L]; field_simp [hω₀.ne']
  rw [avgDisplacement_eq_ergodicResponse hω t, ergodicResponse_def]
  let K : ℝ → ℝ := fun x ↦ x * Real.sqrt (1 - x ^ 2) / ((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4)
  let F : ℝ → ℝ → ℝ := fun τ x ↦ K x * Real.sin (x * ω₀ * (t - τ)) * Real.sin (Ω * τ)
  have hswap : (∫ τ in (0 : ℝ)..t, ∫ x in (0 : ℝ)..1, F τ x) =
      ∫ x in (0 : ℝ)..1, ∫ τ in (0 : ℝ)..t, F τ x := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.intervalIntegral_integral_swap ?_
    have hfin_τ : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) t)) :=
      isFiniteMeasure_restrict.mpr (by simp)
    have hfin_x : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.mpr (by simp)
    have hF_meas : AEStronglyMeasurable (Function.uncurry F)
        ((volume.restrict (uIoc 0 t)).prod (volume.restrict (Ioc 0 1))) :=
      (by fun_prop : Measurable (Function.uncurry F)).aestronglyMeasurable
    have hae_x : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), x ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with x hx1 hx
      exact ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
    rcases hl0.eq_or_lt with hl_zero | hl_pos
    · refine (integrable_const (ω₀ * |t|)).mono' hF_meas ?_
      have hae_τ : ∀ᵐ τ ∂volume.restrict (uIoc (0 : ℝ) t), τ ∈ uIcc (0 : ℝ) t := by
        rw [ae_restrict_iff' measurableSet_uIoc]
        exact ae_of_all _ fun _ hτ ↦ Ioc_subset_Icc_self hτ
      have hprod_x :
          ∀ᵐ z ∂(volume.restrict (uIoc (0 : ℝ) t)).prod (volume.restrict (Ioc (0 : ℝ) 1)),
            z.2 ∈ Ioo (0 : ℝ) 1 :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_snd)).mpr
          (Eventually.of_forall fun _ ↦ hae_x)
      have hprod_τ :
          ∀ᵐ z ∂(volume.restrict (uIoc (0 : ℝ) t)).prod (volume.restrict (Ioc (0 : ℝ) 1)),
            z.1 ∈ uIcc (0 : ℝ) t :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_uIcc.preimage measurable_fst)).mpr
          (hae_τ.mono fun _ hτ ↦ Eventually.of_forall fun _ ↦ hτ)
      filter_upwards [hprod_x, hprod_τ] with ⟨τ, x⟩ hx hτ
      have hx0 : x ≠ 0 := hx.1.ne'
      have hsub_le : |t - τ| ≤ |t| := by
        rcases le_total 0 t with ht0 | ht0
        · rw [uIcc_of_le ht0] at hτ
          rw [abs_of_nonneg (sub_nonneg.mpr hτ.2), abs_of_nonneg ht0]; linarith [hτ.1]
        · rw [uIcc_of_ge ht0] at hτ
          rw [abs_of_nonpos (sub_nonpos.mpr hτ.1), abs_of_nonpos ht0]; linarith [hτ.2]
      have hK0 : K x = Real.sqrt (1 - x ^ 2) / x := by
        dsimp [K]; rw [← hl_zero]; field_simp [hx0]; ring
      have hsin1 : |Real.sin (x * ω₀ * (t - τ))| ≤ x * ω₀ * |t| := by
        calc |Real.sin (x * ω₀ * (t - τ))| ≤ |x * ω₀ * (t - τ)| := Real.abs_sin_le_abs
          _ = x * ω₀ * |t - τ| := by rw [abs_mul, abs_mul, abs_of_pos hx.1, abs_of_pos hω₀]
          _ ≤ x * ω₀ * |t| := mul_le_mul_of_nonneg_left hsub_le (mul_nonneg hx.1.le hω₀.le)
      have hsqrt1 : Real.sqrt (1 - x ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_left zero_le_one]; nlinarith [hx.1, hx.2]
      dsimp [Function.uncurry, F]
      rw [hK0, abs_mul, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hx.1]
      have h1_bd : Real.sqrt (1 - x ^ 2) / x * |Real.sin (x * ω₀ * (t - τ))| ≤
          (1 / x) * (x * ω₀ * |t|) :=
        mul_le_mul (div_le_div_of_nonneg_right hsqrt1 hx.1.le) hsin1
          (abs_nonneg _) (div_nonneg zero_le_one hx.1.le)
      calc Real.sqrt (1 - x ^ 2) / x * |Real.sin (x * ω₀ * (t - τ))| * |Real.sin (Ω * τ)|
          ≤ ((1 / x) * (x * ω₀ * |t|)) * 1 :=
              mul_le_mul h1_bd (Real.abs_sin_le_one _) (abs_nonneg _)
                (mul_nonneg (div_nonneg zero_le_one hx.1.le)
                  (mul_nonneg (mul_nonneg hx.1.le hω₀.le) (abs_nonneg t)))
        _ = ω₀ * |t| := by field_simp [hx0]
    · have hl4 : 0 < 4 * l ^ 4 := by positivity
      have hdom_x : Integrable (fun x : ℝ ↦ (4 * l ^ 4)⁻¹ * (1 - x ^ 2) ^ (-1 / 2 : ℝ))
          (volume.restrict (Ioc 0 1)) :=
        (integrableOn_Ioo_one_sub_sq_inv_sqrt.congr_set_ae
          (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1)).symm).const_mul _
      refine (hdom_x.comp_snd (μ := volume.restrict (uIoc 0 t))).mono' hF_meas ?_
      have hprod_x :
          ∀ᵐ z ∂(volume.restrict (uIoc (0 : ℝ) t)).prod (volume.restrict (Ioc (0 : ℝ) 1)),
            z.2 ∈ Ioo (0 : ℝ) 1 :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_snd)).mpr
          (Eventually.of_forall fun _ ↦ hae_x)
      filter_upwards [hprod_x] with ⟨τ, x⟩ hx
      have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hd1_ge : 4 * l ^ 4 * (1 - x ^ 2) ≤ (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 := by
        have hid : (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 =
            (2 * l ^ 2 - 1) ^ 2 * x ^ 2 + 4 * l ^ 4 * (1 - x ^ 2) := by ring
        rw [hid]; nlinarith [sq_nonneg ((2 * l ^ 2 - 1) * x)]
      have hd1_pos : 0 < (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 :=
        lt_of_lt_of_le (mul_pos hl4 hx1) hd1_ge
      dsimp [Function.uncurry, F, K]
      rw [abs_mul, abs_mul, abs_div,
        abs_of_nonneg (mul_nonneg hx.1.le (Real.sqrt_nonneg _)), abs_of_pos hd1_pos,
        ← sqrt_div_one_sub_sq hx1]
      have hk_bd : x * Real.sqrt (1 - x ^ 2) / ((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) ≤
          1 * Real.sqrt (1 - x ^ 2) / (4 * l ^ 4 * (1 - x ^ 2)) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right hx.2.le (Real.sqrt_nonneg _))
          (mul_pos hl4 hx1) hd1_ge
      have h1_bd : x * Real.sqrt (1 - x ^ 2) / ((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) *
            |Real.sin (x * ω₀ * (t - τ))| ≤
          (1 * Real.sqrt (1 - x ^ 2) / (4 * l ^ 4 * (1 - x ^ 2))) * 1 :=
        mul_le_mul hk_bd (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      calc x * Real.sqrt (1 - x ^ 2) / ((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) *
            |Real.sin (x * ω₀ * (t - τ))| * |Real.sin (Ω * τ)|
          ≤ ((1 * Real.sqrt (1 - x ^ 2) / (4 * l ^ 4 * (1 - x ^ 2))) * 1) * 1 :=
              mul_le_mul h1_bd (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
        _ = (4 * l ^ 4)⁻¹ * (Real.sqrt (1 - x ^ 2) / (1 - x ^ 2)) := by
              field_simp [hl4.ne', hx1.ne']
  have houter : (∫ τ in (0 : ℝ)..t, ergodicGreen ω₀ ω (t - τ) * Real.sin (Ω * τ)) =
      4 / (Real.pi * ω₀) * ∫ τ in (0 : ℝ)..t, ∫ x in (0 : ℝ)..1, F τ x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [ergodicGreen_def, mul_assoc, ← intervalIntegral.integral_mul_const]
    congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_; dsimp [F, K, l]; ring
  rw [houter, hswap]
  have hinner : ∫ x in (0 : ℝ)..1, (∫ τ in (0 : ℝ)..t, F τ x) =
      ∫ x in (0 : ℝ)..1,
        (-(x ^ 2 * Real.sqrt (1 - x ^ 2) /
            (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))) * Real.sin (Ω * t) +
          L * (x * Real.sqrt (1 - x ^ 2) * Real.sin (x * ω₀ * t) /
            (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2)))) / ω₀ := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hK_int : (∫ τ in (0 : ℝ)..t, F τ x) =
        K x * ∫ τ in (0 : ℝ)..t, Real.sin (x * ω₀ * (t - τ)) * Real.sin (Ω * τ) := by
      dsimp [F]; simp_rw [mul_assoc (K x)]; exact intervalIntegral.integral_const_mul _ _
    rw [hK_int, integral_sin_sub_mul_sin t (by nlinarith [hx.2] : x * ω₀ ≠ Ω)
      (by nlinarith [hx.1] : x * ω₀ + Ω ≠ 0), hΩ_eq]
    dsimp [K]; have hL2x : L ^ 2 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    field_simp [hω₀.ne', hL2x]
  rw [hinner, intervalIntegral.integral_div]
  have hint1 : IntervalIntegrable
      (fun x : ℝ ↦ -(x ^ 2 * Real.sqrt (1 - x ^ 2) /
        (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))) * Real.sin (Ω * t))
      volume 0 1 :=
    (steadyAmplitude_integrable_of_le_critical hl0 hl hL hne').neg.mul_const _
  have hint2 : IntervalIntegrable
      (fun x : ℝ ↦ L * (x * Real.sqrt (1 - x ^ 2) * Real.sin (x * ω₀ * t) /
        (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))))
      volume 0 1 :=
    (transientTerm_integrable_of_le_critical hl0 hl hL hne').const_mul L
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    steadyAmplitude_def l L, transientTerm_def ω₀ l L t]
  have hc1 : F₀ / m * (4 / (Real.pi * ω₀) * ((-1) / ω₀)) =
      F₀ / (m * ω₀ ^ 2) * (-(4 / Real.pi)) := by
    field_simp [hω₀.ne', Real.pi_ne_zero]
  have hc2 : F₀ / m * (4 / (Real.pi * ω₀) * (L / ω₀)) =
      F₀ / (m * ω₀ ^ 2) * (4 * L / Real.pi) := by
    field_simp [hω₀.ne', Real.pi_ne_zero]
  linear_combination
    (∫ x in (0 : ℝ)..1, x ^ 2 * Real.sqrt (1 - x ^ 2) /
      (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))) * Real.sin (Ω * t) * hc1 +
    (∫ x in (0 : ℝ)..1, x * Real.sqrt (1 - x ^ 2) * Real.sin (x * ω₀ * t) /
      (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))) * hc2

/-- Equivalent $\pi$-phase-shifted form of the ergodic response (Eq. (28)):
$q(t) = \frac{F_0}{m\omega_0^2}\{A\sin(\Omega t - \pi) + \varphi(t)\}$. -/
theorem avgDisplacement_eq_steady_pi_shift_of_le_critical {m ω₀ ω F₀ Ω : ℝ}
    (hω₀ : 0 < ω₀) (hω0 : 0 ≤ ω) (hω : ω ≤ criticalFreq ω₀) (hΩ : ω₀ ≤ Ω)
    (hne : ¬ (ω = criticalFreq ω₀ ∧ Ω = ω₀)) (t : ℝ) :
    avgDisplacement m ω₀ ω F₀ Ω t =
      F₀ / (m * ω₀ ^ 2) *
        (steadyAmplitude (ω / ω₀) (Ω / ω₀) * Real.sin (Ω * t - Real.pi) +
          transientTerm ω₀ (ω / ω₀) (Ω / ω₀) t) := by
  rw [ergodicResponse_eq_steady_add_transient hω₀ hω0 hω hΩ hne t, Real.sin_sub_pi]; ring

/-! ### Special ergodic configuration $(\lambda = 1/2, \Lambda = 1)$ -/

/-- At $(\lambda = 1/2, \Lambda = 1)$, the transient term reduces to
$\varphi(t) = 8 J_1(\omega_0 t)$ (`paper.tex:540-544`). -/
theorem transientTerm_half_one {ω₀ : ℝ} (hω₀ : 0 < ω₀) (t : ℝ) :
    transientTerm ω₀ (1 / 2) 1 t = 8 * Real.besselJ 1 (ω₀ * t) := by
  have hpos_case (s : ℝ) (hs : 0 < s) :
      transientTerm ω₀ (1 / 2) 1 s = 8 * Real.besselJ 1 (ω₀ * s) := by
    set z : ℝ := ω₀ * s
    have hz : 0 < z := mul_pos hω₀ hs
    rw [transientTerm_def]
    have hcongr : (∫ x in (0 : ℝ)..1,
          x * Real.sqrt (1 - x ^ 2) * Real.sin (x * ω₀ * s) /
            (((1 - 4 * (1 / 2 : ℝ) ^ 2) * x ^ 2 + 4 * (1 / 2 : ℝ) ^ 4) * ((1 : ℝ) ^ 2 - x ^ 2))) =
        4 * ∫ x in (0 : ℝ)..1, x / Real.sqrt (1 - x ^ 2) * Real.sin (z * x) := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hsx : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hx1
      have hsq : 1 - x ^ 2 = (Real.sqrt (1 - x ^ 2)) ^ 2 := (Real.sq_sqrt hx1.le).symm
      have harg : x * ω₀ * s = z * x := by dsimp [z]; ring
      rw [harg]
      calc x * Real.sqrt (1 - x ^ 2) * Real.sin (z * x) /
            (((1 - 4 * (1 / 2 : ℝ) ^ 2) * x ^ 2 + 4 * (1 / 2 : ℝ) ^ 4) * ((1 : ℝ) ^ 2 - x ^ 2))
          = 4 * (x * Real.sqrt (1 - x ^ 2) * Real.sin (z * x) / (Real.sqrt (1 - x ^ 2)) ^ 2) := by
              rw [← hsq]; field_simp [hsx.ne']; ring
        _ = 4 * (x / Real.sqrt (1 - x ^ 2) * Real.sin (z * x)) := by
              field_simp [hsx.ne']
    let F : ℝ → ℝ := fun x ↦ -Real.sqrt (1 - x ^ 2) * Real.sin (z * x)
    have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt F
          (x / Real.sqrt (1 - x ^ 2) * Real.sin (z * x) -
            z * Real.sqrt (1 - x ^ 2) * Real.cos (z * x)) x := by
      intro x hx
      have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hsx : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hx1
      have hu : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x := by
        simpa using ((hasDerivAt_pow 2 x).const_sub 1)
      have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (z * y)) (Real.cos (z * x) * z) x := by
        simpa using ((hasDerivAt_id' x).const_mul z).sin
      have hd := (hu.sqrt hx1.ne').neg.mul hsin
      refine hd.congr_deriv ?_
      simp only [Pi.neg_apply]
      field_simp [hsx.ne']
      ring
    have hint_a : IntervalIntegrable
        (fun x : ℝ ↦ x / Real.sqrt (1 - x ^ 2) * Real.sin (z * x)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      have hmeas_a : AEStronglyMeasurable
          (fun x : ℝ ↦ x / Real.sqrt (1 - x ^ 2) * Real.sin (z * x))
          (volume.restrict (Ioo 0 1)) :=
        ((ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦
          (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])).ne').mul
            (by fun_prop)).aestronglyMeasurable measurableSet_Ioo
      refine integrableOn_Ioo_one_sub_sq_inv_sqrt.mono' hmeas_a ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hsx : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hx1
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hx.1.le, abs_of_pos hsx,
        ← sqrt_div_one_sub_sq hx1]
      calc x / Real.sqrt (1 - x ^ 2) * |Real.sin (z * x)|
          ≤ 1 / Real.sqrt (1 - x ^ 2) * 1 := by
              gcongr
              · exact hx.2.le
              · exact Real.abs_sin_le_one _
        _ = Real.sqrt (1 - x ^ 2) / (1 - x ^ 2) := by
              have hsq : 1 - x ^ 2 = (Real.sqrt (1 - x ^ 2)) ^ 2 := (Real.sq_sqrt hx1.le).symm
              calc 1 / Real.sqrt (1 - x ^ 2) * 1
                  = Real.sqrt (1 - x ^ 2) / (Real.sqrt (1 - x ^ 2)) ^ 2 := by
                      field_simp [hsx.ne']
                _ = Real.sqrt (1 - x ^ 2) / (1 - x ^ 2) := by rw [← hsq]
    have hint_b : IntervalIntegrable
        (fun x : ℝ ↦ z * Real.sqrt (1 - x ^ 2) * Real.cos (z * x)) volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦
        z * Real.sqrt (1 - x ^ 2) * Real.cos (z * x)).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (by fun_prop : ContinuousOn F (Icc 0 1)) hF_deriv (hint_a.sub hint_b)
    rw [intervalIntegral.integral_sub hint_a hint_b] at hftc
    have hF0 : F 0 = 0 := by simp [F]
    have hF1 : F 1 = 0 := by simp [F]
    rw [hF1, hF0, sub_self, sub_eq_zero] at hftc
    have hibp : (∫ x in (0 : ℝ)..1, x / Real.sqrt (1 - x ^ 2) * Real.sin (z * x)) =
        z * ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.cos (z * x) := by
      rw [hftc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ by ring
    have hsym : (∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.cos (z * x)) =
        2 * ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.cos (z * x) := by
      let g : ℝ → ℝ := fun x ↦ Real.sqrt (1 - x ^ 2) * Real.cos (z * x)
      have hg_int (a b : ℝ) : IntervalIntegrable g volume a b :=
        (by fun_prop : Continuous g).intervalIntegrable a b
      have hneg : (∫ x in (-1 : ℝ)..0, g x) = ∫ x in (0 : ℝ)..1, g x := by
        have h := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) g).symm
        rw [neg_zero] at h; rw [h]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        dsimp [g]; rw [neg_sq, mul_neg, Real.cos_neg]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int (-1) 0) (hg_int 0 1), hneg,
        two_mul]
    have hpoisson := Real.besselJ_eq_poisson_integral (ν := 1) (by norm_num) hz
    have hgam : Real.Gamma ((1 : ℝ) + 1 / 2) = 1 / 2 * Real.sqrt Real.pi := by
      rw [show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
    have hpow_int : (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ ((1 : ℝ) - 1 / 2) * Real.cos (z * x)) =
        ∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.cos (z * x) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by ring, ← Real.sqrt_eq_rpow]
    rw [hpow_int, hsym, hgam, Real.rpow_one] at hpoisson
    rw [hcongr, hibp]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpi_sq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hbess : Real.besselJ 1 z =
        2 * z / Real.pi * ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) * Real.cos (z * x) := by
      rw [hpoisson]
      field_simp [hpi, Real.pi_ne_zero]
      rw [hpi_sq]; ring
    rw [hbess]
    field_simp [Real.pi_ne_zero]
    ring
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hneg := hpos_case (-t) (neg_pos.mpr ht_neg)
    have htrans_neg : transientTerm ω₀ (1 / 2) 1 t = -transientTerm ω₀ (1 / 2) 1 (-t) := by
      rw [transientTerm_def, transientTerm_def, ← mul_neg, ← intervalIntegral.integral_neg]
      congr 1
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [show x * ω₀ * -t = -(x * ω₀ * t) by ring, Real.sin_neg]
      ring
    have hbess_neg : Real.besselJ 1 (ω₀ * t) = -Real.besselJ 1 (ω₀ * -t) := by
      have h := Real.besselJ_int_neg 1 (ω₀ * -t)
      simpa [show -(ω₀ * -t) = ω₀ * t by ring] using h
    rw [htrans_neg, hneg, hbess_neg]
    ring
  · simp [Real.besselJ_zero]
  · exact hpos_case t ht_pos

/-- Recovery of the special ergodic configuration (Eq. (22), `paper.tex:542-544`) from the
general ergodic decomposition (Eq. (28)) at $(\lambda = 1/2, \Lambda = 1)$. -/
theorem ergodicResponse_half_one_recovers_special (m ω₀ F₀ t : ℝ) (hω₀ : 0 < ω₀) :
    F₀ / (m * ω₀ ^ 2) *
        (steadyAmplitude (1 / 2) 1 * Real.sin (ω₀ * t - Real.pi) +
          transientTerm ω₀ (1 / 2) 1 t) =
      4 * F₀ / (m * ω₀ ^ 2) * (Real.sin (ω₀ * t - Real.pi) + 2 * Real.besselJ 1 (ω₀ * t)) := by
  rw [steadyAmplitude_half_one, transientTerm_half_one hω₀ t]
  ring

/-! ### Long-time decay of the transient and convergence to steady state -/

/-- For ergodic oscillators $0 < \lambda \le \lambda_c$ with $\Lambda \ge 1$ and
$(\lambda, \Lambda) \neq (\lambda_c, 1)$, the transient term vanishes as $t \to \infty$:
$\varphi(t) \to 0$ (`paper.tex:582-585`).
Note: at the free-particle boundary $\lambda = 0$ ($\omega = 0$),
$\varphi(t) \to 2 / \Lambda \ne 0$. -/
theorem tendsto_transientTerm_atTop_of_le_critical {ω₀ l L : ℝ}
    (hω₀ : 0 < ω₀) (hl0 : 0 < l) (hl : l ≤ criticalDimlessFreq) (hL : 1 ≤ L)
    (hne : ¬ (l = criticalDimlessFreq ∧ L = 1)) :
    Tendsto (transientTerm ω₀ l L) atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun x ↦
    x * Real.sqrt (1 - x ^ 2) / (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))
  let f : ℝ → ℂ := (Ioo (0 : ℝ) 1).indicator fun x ↦ (g x : ℂ)
  have hrl := Real.tendsto_integral_exp_smul_cocompact f
  have hw_tendsto : Tendsto (fun t : ℝ ↦ ω₀ * t / (2 * Real.pi)) atTop (cocompact ℝ) :=
    ((tendsto_id.const_mul_atTop hω₀).atTop_div_const (by positivity)).mono_right
      atTop_le_cocompact
  have him_tendsto : Tendsto
      (fun t : ℝ ↦
        (∫ x : ℝ, Real.fourierChar (-(x * (ω₀ * t / (2 * Real.pi)))) • f x).im)
      atTop (𝓝 0) :=
    (Complex.imCLM.continuous.tendsto 0).comp (hrl.comp hw_tendsto)
  have hg_int : IntegrableOn g (Ioo 0 1) := by
    have hmeas_g : AEStronglyMeasurable g (volume.restrict (Ioo 0 1)) :=
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦
        ergodicDenom_ne_zero_Ioo hl0.le hl hL hx).aestronglyMeasurable measurableSet_Ioo
    rcases hL.eq_or_lt with rfl | hL_gt
    · obtain ⟨c, hc, hden⟩ :=
        ergodicDenom_pos_of_pos_lt_critical hl0 (lt_of_le_of_ne hl fun h ↦ hne ⟨h, rfl⟩)
      refine (integrableOn_Ioo_one_sub_sq_inv_sqrt.const_mul c⁻¹).mono' hmeas_g ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hd1 : 0 < (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 :=
        lt_of_lt_of_le hc (hden x ⟨hx.1.le, hx.2.le⟩)
      dsimp [g]
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hx.1.le,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hd1,
        abs_of_pos (by linarith : 0 < (1 : ℝ) ^ 2 - x ^ 2), ← sqrt_div_one_sub_sq hx1]
      calc x * Real.sqrt (1 - x ^ 2) /
            (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * ((1 : ℝ) ^ 2 - x ^ 2))
          ≤ 1 * Real.sqrt (1 - x ^ 2) / (c * (1 - x ^ 2)) := by
              gcongr
              · exact hx.2.le
              · exact hden x ⟨hx.1.le, hx.2.le⟩
              · nlinarith
        _ = c⁻¹ * (Real.sqrt (1 - x ^ 2) / (1 - x ^ 2)) := by field_simp [hc.ne', hx1.ne']
    · have hl4 : 0 < 4 * l ^ 4 := by positivity
      have hL2 : 0 < L ^ 2 - 1 := by nlinarith
      refine (integrableOn_Ioo_one_sub_sq_inv_sqrt.const_mul
        ((4 * l ^ 4) * (L ^ 2 - 1))⁻¹).mono' hmeas_g ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx1 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hLx : 0 < L ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hd1_ge : 4 * l ^ 4 * (1 - x ^ 2) ≤ (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 := by
        have hid : (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 =
            (2 * l ^ 2 - 1) ^ 2 * x ^ 2 + 4 * l ^ 4 * (1 - x ^ 2) := by ring
        rw [hid]; nlinarith [sq_nonneg ((2 * l ^ 2 - 1) * x)]
      have hd1_pos : 0 < (1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4 :=
        lt_of_lt_of_le (mul_pos hl4 hx1) hd1_ge
      dsimp [g]
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hx.1.le,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hd1_pos, abs_of_pos hLx,
        ← sqrt_div_one_sub_sq hx1]
      calc x * Real.sqrt (1 - x ^ 2) /
            (((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2))
          ≤ 1 * Real.sqrt (1 - x ^ 2) / ((4 * l ^ 4 * (1 - x ^ 2)) * (L ^ 2 - 1)) := by
              have hdenx : (4 * l ^ 4 * (1 - x ^ 2)) * (L ^ 2 - 1) ≤
                  ((1 - 4 * l ^ 2) * x ^ 2 + 4 * l ^ 4) * (L ^ 2 - x ^ 2) := by
                have hLx' : L ^ 2 - 1 ≤ L ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
                exact mul_le_mul hd1_ge hLx' hL2.le hd1_pos.le
              exact div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right hx.2.le (Real.sqrt_nonneg _))
                (by positivity) hdenx
        _ = ((4 * l ^ 4) * (L ^ 2 - 1))⁻¹ * (Real.sqrt (1 - x ^ 2) / (1 - x ^ 2)) := by
              field_simp [hl4.ne', hL2.ne', hx1.ne']
  have heq (t : ℝ) : transientTerm ω₀ l L t =
      -(4 * L / Real.pi) *
        (∫ x : ℝ, Real.fourierChar (-(x * (ω₀ * t / (2 * Real.pi)))) • f x).im := by
    rw [transientTerm_def, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
    have hf_int : Integrable f := by
      refine ((hg_int.integrable_indicator measurableSet_Ioo).ofReal (𝕜 := ℂ)).congr
        (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> simp [f, hx]
    have hint_f : Integrable (fun x : ℝ ↦
        (Real.fourierChar (-(x * (ω₀ * t / (2 * Real.pi)))) : ℂ) * f x) := by
      refine hf_int.bdd_mul (c := 1) ?_ (ae_of_all _ fun x ↦ ?_)
      · exact (by simp only [Real.fourierChar_apply]; fun_prop : Continuous fun x : ℝ ↦
          (Real.fourierChar (-(x * (ω₀ * t / (2 * Real.pi)))) : ℂ)).aestronglyMeasurable
      · simp
    have hre : (∫ x : ℝ, Real.fourierChar (-(x * (ω₀ * t / (2 * Real.pi)))) • f x).im =
        ∫ x : ℝ, (Real.fourierChar (-(x * (ω₀ * t / (2 * Real.pi)))) • f x).im := by
      have h1 : (∫ x : ℝ, Real.fourierChar (-(x * (ω₀ * t / (2 * Real.pi)))) • f x) =
          ∫ x : ℝ, (Real.fourierChar (-(x * (ω₀ * t / (2 * Real.pi)))) : ℂ) * f x :=
        integral_congr_ae (ae_of_all _ fun x ↦ Circle.smul_def _ _)
      rw [h1, ← RCLike.im_to_complex, ← integral_im hint_f]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [RCLike.im_to_complex]; exact congrArg Complex.im (Circle.smul_def _ _).symm)
    rw [hre, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hexp : (Real.fourierChar (-(x * (ω₀ * t / (2 * Real.pi)))) : ℂ) =
        Complex.exp (((-(x * ω₀ * t) : ℝ) : ℂ) * Complex.I) := by
      rw [Real.fourierChar_apply]
      congr 2
      norm_cast
      field_simp [Real.pi_ne_zero]
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · simp only [f, hx, indicator_of_mem, Circle.smul_def, smul_eq_mul, hexp]
      rw [mul_comm (Complex.exp _), Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
        Real.sin_neg]
      dsimp [g]
      ring
    · simp [f, hx]
  have hlim := him_tendsto.const_mul (-(4 * L / Real.pi))
  simp only [mul_zero] at hlim
  exact hlim.congr fun t ↦ (heq t).symm

/-- For subcritical oscillators $0 < \lambda < \lambda_c$ with $\Lambda \ge 1$ and $\omega_0 > 0$,
the transient term vanishes as $t \to \infty$: $\varphi(t) \to 0$ (`paper.tex:582-585`). -/
theorem tendsto_transientTerm_atTop_of_lt_critical {ω₀ l L : ℝ}
    (hω₀ : 0 < ω₀) (hl0 : 0 < l) (hl : l < criticalDimlessFreq) (hL : 1 ≤ L) :
    Tendsto (transientTerm ω₀ l L) atTop (𝓝 0) :=
  tendsto_transientTerm_atTop_of_le_critical hω₀ hl0 hl.le hL fun h ↦ hl.ne h.1

/-- Asymptotic convergence of the ergodic oscillator displacement $q(t)$ to the
$\pi$-phase-shifted steady-state response $\frac{F_0 A}{m\omega_0^2}\sin(\Omega t - \pi)$
as $t \to \infty$ for $0 < \omega \le \omega_c$ and $\Omega \ge \omega_0$ with
$(\omega, \Omega) \neq (\omega_c, \omega_0)$ (Eq. (29), `paper.tex:585-592`). -/
theorem tendsto_avgDisplacement_sub_steady_atTop_of_le_critical {m ω₀ ω F₀ Ω : ℝ}
    (hω₀ : 0 < ω₀) (hω0 : 0 < ω) (hω : ω ≤ criticalFreq ω₀) (hΩ : ω₀ ≤ Ω)
    (hne : ¬ (ω = criticalFreq ω₀ ∧ Ω = ω₀)) :
    Tendsto
      (fun t : ℝ ↦
        avgDisplacement m ω₀ ω F₀ Ω t -
          F₀ * steadyAmplitude (ω / ω₀) (Ω / ω₀) / (m * ω₀ ^ 2) *
            Real.sin (Ω * t - Real.pi))
      atTop (𝓝 0) := by
  have hne' : ¬ (ω / ω₀ = criticalDimlessFreq ∧ Ω / ω₀ = 1) := fun h ↦ hne
    ⟨(dimlessOscFreq_eq_critical_iff hω₀).1 h.1, (div_eq_one_iff_eq hω₀.ne').1 h.2⟩
  have hl_le : ω / ω₀ ≤ criticalDimlessFreq := (dimlessOscFreq_le_critical_iff hω₀).2 hω
  have hL : 1 ≤ Ω / ω₀ := (one_le_div hω₀).2 hΩ
  have heq (t : ℝ) :
      avgDisplacement m ω₀ ω F₀ Ω t -
        F₀ * steadyAmplitude (ω / ω₀) (Ω / ω₀) / (m * ω₀ ^ 2) *
          Real.sin (Ω * t - Real.pi) =
      F₀ / (m * ω₀ ^ 2) * transientTerm ω₀ (ω / ω₀) (Ω / ω₀) t := by
    rw [avgDisplacement_eq_steady_pi_shift_of_le_critical hω₀ hω0.le hω hΩ hne t]
    ring
  have hlim := (tendsto_transientTerm_atTop_of_le_critical hω₀ (div_pos hω0 hω₀)
    hl_le hL hne').const_mul (F₀ / (m * ω₀ ^ 2))
  simp only [mul_zero] at hlim
  exact hlim.congr fun t ↦ (heq t).symm

/-- Asymptotic convergence of the ergodic oscillator displacement $q(t)$ to the
$\pi$-phase-shifted steady-state response $\frac{F_0 A}{m\omega_0^2}\sin(\Omega t - \pi)$
as $t \to \infty$ for $0 < \omega < \omega_c$ and $\Omega \ge \omega_0$ (Eq. (29),
`paper.tex:585-592`). -/
theorem tendsto_avgDisplacement_sub_steady_atTop_of_lt_critical {m ω₀ ω F₀ Ω : ℝ}
    (hω₀ : 0 < ω₀) (hω0 : 0 < ω) (hω : ω < criticalFreq ω₀) (hΩ : ω₀ ≤ Ω) :
    Tendsto
      (fun t : ℝ ↦
        avgDisplacement m ω₀ ω F₀ Ω t -
          F₀ * steadyAmplitude (ω / ω₀) (Ω / ω₀) / (m * ω₀ ^ 2) *
            Real.sin (Ω * t - Real.pi))
      atTop (𝓝 0) :=
  tendsto_avgDisplacement_sub_steady_atTop_of_le_critical hω₀ hω0 hω.le hΩ fun h ↦ hω.ne h.1

end Papers.arxiv_2304_07371

end
end
