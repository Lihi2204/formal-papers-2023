module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvam Pal, Gourab Kumar Sar, Dibakar Ghosh,
   Arnab Pal, "Directional synchrony among self-propelled particles under spatial influence",
   arXiv:2312.09581 (v1), https://arxiv.org/abs/2312.09581. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Papers.arxiv_2312_09581.Model

/-!
# Continuum Effective Coupling Strength and Binder's Cumulant (`arXiv:2312.09581v1`)

This module formalizes Section III.B (`Case II: α ≠ 0`, Eqs. 23–29, Eqs. B1–B2, long-range vs.
short-range dominance) and Section IV (`Finite size scaling analysis`, Binder's cumulant $U_4$,
Eq. 31) from Pal, Sar, Ghosh, and Pal, *Directional synchrony among self-propelled particles under
spatial influence* (`arXiv:2312.09581v1`), using standard Lean axioms.
-/

namespace Papers.arxiv_2312_09581

open Real Filter MeasureTheory intervalIntegral
open scoped BigOperators Topology

public section

noncomputable section

/-! ### Section III.B: Continuum effective coupling and critical transition condition -/

/-- Continuum annealed effective coupling strength
$K^{\mathrm{eff}}(\alpha) = \frac{K}{L/\sqrt{2} - \Delta}\int_{\Delta}^{L/\sqrt{2}} x^\alpha\,dx$
from Eq. (23) of `arXiv:2312.09581v1`. -/
def effectiveCoupling (K α Δ L : ℝ) : ℝ :=
  (K / (L / Real.sqrt 2 - Δ)) * ∫ x in Δ..(L / Real.sqrt 2), x ^ α

theorem effectiveCoupling_def (K α Δ L : ℝ) :
    effectiveCoupling K α Δ L =
      (K / (L / Real.sqrt 2 - Δ)) * ∫ x in Δ..(L / Real.sqrt 2), x ^ α := by
  unfold effectiveCoupling; rfl

/-- Critical synchronization condition $K^{\mathrm{eff}}_c(\alpha) = 2D$ with $2D = \eta^2 / 12$
from Eq. (25) of `arXiv:2312.09581v1`. -/
def IsCriticalTransition (K α Δ L η : ℝ) : Prop :=
  effectiveCoupling K α Δ L = 2 * noiseDiffusionCoeff η

@[simp]
theorem isCriticalTransition_iff (K α Δ L η : ℝ) :
    IsCriticalTransition K α Δ L η ↔ effectiveCoupling K α Δ L = 2 * noiseDiffusionCoeff η :=
  Iff.rfl

theorem isCriticalTransition_def (K α Δ L η : ℝ) :
    IsCriticalTransition K α Δ L η ↔ effectiveCoupling K α Δ L = 2 * noiseDiffusionCoeff η :=
  Iff.rfl

/-- Scaling of `effectiveCoupling` with bare coupling strength `K`. -/
theorem effectiveCoupling_mul_left (c K α Δ L : ℝ) :
    effectiveCoupling (c * K) α Δ L = c * effectiveCoupling K α Δ L := by
  rw [effectiveCoupling_def, effectiveCoupling_def]
  ring

/-- Vanishing of `effectiveCoupling` at `K = 0`. -/
@[simp]
theorem effectiveCoupling_zero_left (α Δ L : ℝ) : effectiveCoupling 0 α Δ L = 0 := by
  rw [effectiveCoupling_def, zero_div, zero_mul]

/-- Nonnegativity of `effectiveCoupling` for `0 ≤ K`, `0 ≤ Δ`, and `Δ ≤ L / Real.sqrt 2`. -/
theorem effectiveCoupling_nonneg {K Δ L : ℝ} (hK : 0 ≤ K) (hΔ : 0 ≤ Δ)
    (hΔL : Δ ≤ L / Real.sqrt 2) (α : ℝ) :
    0 ≤ effectiveCoupling K α Δ L := by
  rw [effectiveCoupling_def]
  refine mul_nonneg (div_nonneg hK (sub_nonneg.mpr hΔL)) ?_
  refine integral_nonneg hΔL fun x hx ↦ ?_
  exact Real.rpow_nonneg (le_trans hΔ hx.1) α

/-! ### Section III.B.1: Long-range dominance (`α > 0`, Eqs. 24–27) -/

/-- Closed-form continuum effective coupling for long-range interactions ($\alpha > 0$) with
vanishing collision cutoff $\Delta = 0$ (Eq. 24):
$K^{\mathrm{eff}}(\alpha) = \frac{K}{\alpha + 1}(L/\sqrt{2})^\alpha$. -/
theorem effectiveCoupling_alpha_pos {α L : ℝ} (hα : 0 < α) (hL : 0 < L) (K : ℝ) :
    effectiveCoupling K α 0 L = (K / (α + 1)) * (L / Real.sqrt 2) ^ α := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hdiag : 0 < L / Real.sqrt 2 := div_pos hL hsqrt
  have hα1 : α + 1 ≠ 0 := by linarith
  rw [effectiveCoupling_def, sub_zero, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow hα1, sub_zero, Real.rpow_add_one hdiag.ne']
  field_simp [hdiag.ne', hα1]

/-- Asymptotic small-cutoff limit $\Delta(\alpha) \to 0^+$ of Eq. (23) for $\alpha > 0$
(Section III.B.1, line 213), recovering Eq. (24). -/
theorem tendsto_effectiveCoupling_nhdsWithin_zero {α L : ℝ} (hα : 0 < α) (hL : 0 < L) (K : ℝ) :
    Tendsto (fun Δ ↦ effectiveCoupling K α Δ L) (𝓝[>] 0)
      (𝓝 ((K / (α + 1)) * (L / Real.sqrt 2) ^ α)) := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hdiag : 0 < L / Real.sqrt 2 := div_pos hL hsqrt
  have hα1 : α + 1 ≠ 0 := by linarith
  have heq :
      (fun Δ ↦ effectiveCoupling K α Δ L) =
        fun Δ ↦ (K / (L / Real.sqrt 2 - Δ)) *
          (((L / Real.sqrt 2) ^ (α + 1) - Δ ^ (α + 1)) / (α + 1)) := by
    ext Δ
    rw [effectiveCoupling_def, integral_rpow (Or.inl (by linarith))]
  rw [heq, ← effectiveCoupling_alpha_pos hα hL K, effectiveCoupling_def,
    integral_rpow (Or.inl (by linarith))]
  refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
  refine ContinuousAt.tendsto ?_
  refine ContinuousAt.mul ?_ ?_
  · refine ContinuousAt.div continuousAt_const (continuousAt_const.sub continuousAt_id) ?_
    simpa using hdiag.ne'
  · refine ContinuousAt.div_const ?_ _
    refine continuousAt_const.sub ?_
    exact (Real.continuous_rpow_const (by linarith : 0 ≤ α + 1)).continuousAt

/-- Critical synchronization curve for $\alpha > 0$ (Eq. 26):
$\frac{K_c}{\alpha + 1}(L/\sqrt{2})^\alpha = \eta_c^2 / 12$. -/
theorem isCriticalTransition_alpha_pos_iff {α L : ℝ} (hα : 0 < α) (hL : 0 < L) (K η : ℝ) :
    IsCriticalTransition K α 0 L η ↔ (K / (α + 1)) * (L / Real.sqrt 2) ^ α = η ^ 2 / 12 := by
  rw [isCriticalTransition_iff, effectiveCoupling_alpha_pos hα hL K, two_mul_noiseDiffusionCoeff]

/-- Critical synchronization curve for $\alpha = 1$ (Eq. 27):
$\eta_c^2 = 3\sqrt{2} K_c L$. -/
theorem isCriticalTransition_one_iff {L : ℝ} (hL : 0 < L) (K η : ℝ) :
    IsCriticalTransition K 1 0 L η ↔ η ^ 2 = 3 * Real.sqrt 2 * K * L := by
  rw [isCriticalTransition_alpha_pos_iff (by norm_num : (0 : ℝ) < 1) hL K η, Real.rpow_one]
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (K / (1 + 1)) * (L / Real.sqrt 2) = (3 * Real.sqrt 2 * K * L) / 12 := by
    have hmul : (K / (1 + 1)) * (L / Real.sqrt 2) = (K * L) / (2 * Real.sqrt 2) := by ring
    rw [hmul, div_eq_div_iff (by positivity) (by norm_num)]
    calc
      K * L * 12 = 6 * K * L * 2 := by ring
      _ = 6 * K * L * Real.sqrt 2 ^ 2 := by rw [hsq]
      _ = 3 * Real.sqrt 2 * K * L * (2 * Real.sqrt 2) := by ring
  rw [h1]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Critical synchronization curve for $\alpha = 2$ (Section III.B.1, line 247):
$\eta_c^2 = 2 K_c L^2$. -/
theorem isCriticalTransition_two_iff {L : ℝ} (hL : 0 < L) (K η : ℝ) :
    IsCriticalTransition K 2 0 L η ↔ η ^ 2 = 2 * K * L ^ 2 := by
  rw [isCriticalTransition_alpha_pos_iff (by norm_num : (0 : ℝ) < 2) hL K η]
  have hpow : (L / Real.sqrt 2) ^ (2 : ℝ) = L ^ 2 / 2 := by
    rw [Real.rpow_two, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hpow]
  constructor
  · intro h; linarith
  · intro h; linarith

/-! ### Section III.B.2: Short-range dominance (`α < 0`, Eqs. 28–29, B1–B2) -/

/-- Short-range regularization cutoff distance $\Delta(\alpha) = (0.1)^{1/|\alpha|}$ chosen so that
$d_{ij}^\alpha \le 10$ for $d_{ij} \ge \Delta(\alpha)$ (Section III.B.2, line 251). -/
def cutoffDist (α : ℝ) : ℝ := (0.1 : ℝ) ^ (1 / |α|)

theorem cutoffDist_def (α : ℝ) : cutoffDist α = (0.1 : ℝ) ^ (1 / |α|) := by
  unfold cutoffDist; rfl

theorem cutoffDist_pos (α : ℝ) : 0 < cutoffDist α := by
  rw [cutoffDist_def]
  exact Real.rpow_pos_of_pos (by norm_num) _

theorem cutoffDist_lt_one {α : ℝ} (hα : α < 0) : cutoffDist α < 1 := by
  rw [cutoffDist_def]
  have habs : 0 < |α| := abs_pos.mpr hα.ne
  exact Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)

/-- At the cutoff distance $\Delta(\alpha) = (0.1)^{1/|\alpha|}$ with $\alpha < 0$, the interaction
weight equals $\Delta(\alpha)^\alpha = 10$. -/
theorem cutoffDist_rpow_self {α : ℝ} (hα : α < 0) : (cutoffDist α) ^ α = 10 := by
  rw [cutoffDist_def, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 0.1)]
  have hexp : (1 / |α|) * α = -1 := by
    rw [abs_of_neg hα]
    field_simp [hα.ne]
  rw [hexp, Real.rpow_neg_one]
  norm_num

/-- Upper bound $x^\alpha \le 10$ for all distances $x \ge \Delta(\alpha)$ when $\alpha < 0$. -/
theorem rpow_le_ten_of_cutoffDist_le {α x : ℝ} (hα : α < 0) (hx : cutoffDist α ≤ x) :
    x ^ α ≤ 10 := by
  calc
    x ^ α ≤ (cutoffDist α) ^ α :=
      Real.rpow_le_rpow_of_nonpos (cutoffDist_pos α) hx hα.le
    _ = 10 := cutoffDist_rpow_self hα

@[simp]
theorem cutoffDist_neg_one : cutoffDist (-1) = 0.1 := by
  rw [cutoffDist_def]
  norm_num

@[simp]
theorem cutoffDist_neg_two : cutoffDist (-2) = Real.sqrt 0.1 := by
  rw [cutoffDist_def, Real.sqrt_eq_rpow]
  norm_num

/-- Continuum effective coupling for $\alpha = -1$ and $0 < \Delta < L/\sqrt{2}$
(Eq. 28, first branch):
$K^{\mathrm{eff}}(-1) = \frac{K}{L/\sqrt{2} - \Delta}\ln\left(\frac{L}{\sqrt{2}\Delta}\right)$. -/
theorem effectiveCoupling_neg_one {Δ L : ℝ} (hΔ : 0 < Δ) (hΔL : Δ < L / Real.sqrt 2) (K : ℝ) :
    effectiveCoupling K (-1) Δ L =
      (K / (L / Real.sqrt 2 - Δ)) * Real.log (L / (Real.sqrt 2 * Δ)) := by
  rw [effectiveCoupling_def]
  have hdiag : 0 < L / Real.sqrt 2 := lt_trans hΔ hΔL
  have hint : ∫ x in Δ..(L / Real.sqrt 2), x ^ (-1 : ℝ) = Real.log ((L / Real.sqrt 2) / Δ) := by
    have hcongr :
        (∫ x in Δ..(L / Real.sqrt 2), x ^ (-1 : ℝ)) =
          ∫ x in Δ..(L / Real.sqrt 2), x⁻¹ := by
      refine integral_congr fun x _ ↦ Real.rpow_neg_one x
    rw [hcongr, integral_inv_of_pos hΔ hdiag]
  rw [hint, div_div]

/-- Continuum effective coupling for $\alpha \ne -1$ and $0 < \Delta < L/\sqrt{2}$
(Eq. 28, second branch). -/
theorem effectiveCoupling_alpha_ne_neg_one {α Δ L : ℝ} (hα1 : α ≠ -1)
    (hΔ : 0 < Δ) (hΔL : Δ < L / Real.sqrt 2) (K : ℝ) :
    effectiveCoupling K α Δ L =
      (K / (L / Real.sqrt 2 - Δ)) *
        (((L / Real.sqrt 2) ^ (α + 1) - Δ ^ (α + 1)) / (α + 1)) := by
  have hnotmem : (0 : ℝ) ∉ Set.uIcc Δ (L / Real.sqrt 2) := by
    rw [Set.uIcc_of_le hΔL.le]
    intro h0
    linarith [h0.1]
  rw [effectiveCoupling_def, integral_rpow (Or.inr ⟨hα1, hnotmem⟩)]

/-- Critical synchronization curve for $\alpha = -1$ (Eq. 29):
$\eta_c^2 = \frac{12 K_c}{L/\sqrt{2} - \Delta}\ln\left(\frac{L}{\sqrt{2}\Delta}\right)$. -/
theorem isCriticalTransition_neg_one_iff {Δ L : ℝ} (hΔ : 0 < Δ) (hΔL : Δ < L / Real.sqrt 2)
    (K η : ℝ) :
    IsCriticalTransition K (-1) Δ L η ↔
      η ^ 2 = (12 * K / (L / Real.sqrt 2 - Δ)) * Real.log (L / (Real.sqrt 2 * Δ)) := by
  rw [isCriticalTransition_iff, effectiveCoupling_neg_one hΔ hΔL K, two_mul_noiseDiffusionCoeff]
  have hring :
      (12 * K / (L / Real.sqrt 2 - Δ)) * Real.log (L / (Real.sqrt 2 * Δ)) =
        12 * ((K / (L / Real.sqrt 2 - Δ)) * Real.log (L / (Real.sqrt 2 * Δ))) := by ring
  rw [hring]
  constructor <;> intro h <;> linarith

/-- Continuum effective coupling for $\alpha = -2$ with cutoff $\Delta(-2) = \sqrt{0.1}$
(Appendix Eq. B1). -/
theorem effectiveCoupling_neg_two {L : ℝ} (hL : Real.sqrt 0.1 < L / Real.sqrt 2) (K : ℝ) :
    effectiveCoupling K (-2) (Real.sqrt 0.1) L =
      (K / (L / Real.sqrt 2 - Real.sqrt 0.1)) * (1 / Real.sqrt 0.1 - Real.sqrt 2 / L) := by
  have hΔ : 0 < Real.sqrt 0.1 := Real.sqrt_pos.mpr (by norm_num)
  have hdiag : 0 < L / Real.sqrt 2 := lt_trans hΔ hL
  rw [effectiveCoupling_alpha_ne_neg_one (by norm_num) hΔ hL K]
  congr 1
  have hexp : (-2 : ℝ) + 1 = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one, Real.rpow_neg_one]
  field_simp [hΔ.ne', hdiag.ne']
  ring

/-- Critical synchronization curve for $\alpha = -2$ with cutoff $\Delta(-2) = \sqrt{0.1}$
(Appendix Eq. B2). -/
theorem isCriticalTransition_neg_two_iff {L : ℝ} (hL : Real.sqrt 0.1 < L / Real.sqrt 2)
    (K η : ℝ) :
    IsCriticalTransition K (-2) (Real.sqrt 0.1) L η ↔
      η ^ 2 = (12 * K / (L / Real.sqrt 2 - Real.sqrt 0.1)) *
        (1 / Real.sqrt 0.1 - Real.sqrt 2 / L) := by
  rw [isCriticalTransition_iff, effectiveCoupling_neg_two hL K, two_mul_noiseDiffusionCoeff]
  have hring :
      (12 * K / (L / Real.sqrt 2 - Real.sqrt 0.1)) * (1 / Real.sqrt 0.1 - Real.sqrt 2 / L) =
        12 * ((K / (L / Real.sqrt 2 - Real.sqrt 0.1)) *
          (1 / Real.sqrt 0.1 - Real.sqrt 2 / L)) := by ring
  rw [hring]
  constructor <;> intro h <;> linarith

/-! ### Long-range vs. short-range synchrony enhancement -/

private lemma sqrt_two_bounds : (1.4 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.5 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Long-range dominance yields strictly larger effective coupling than short-range dominance
at $L = 10$ for every $K > 0$: $K^{\mathrm{eff}}(-1) < K^{\mathrm{eff}}(1)$
(Section III.B, lines 210, 265, 320). -/
theorem effectiveCoupling_neg_one_lt_one_at_ten {K : ℝ} (hK : 0 < K) :
    effectiveCoupling K (-1) (cutoffDist (-1)) 10 < effectiveCoupling K 1 0 10 := by
  obtain ⟨hsqrt_lo, hsqrt_hi⟩ := sqrt_two_bounds
  have hsqrt_pos : 0 < Real.sqrt 2 := by linarith
  have hΔ : (0 : ℝ) < 0.1 := by norm_num
  have hΔL : (0.1 : ℝ) < 10 / Real.sqrt 2 := by
    rw [lt_div_iff₀ hsqrt_pos]
    linarith
  rw [cutoffDist_neg_one, effectiveCoupling_neg_one hΔ hΔL K,
    effectiveCoupling_alpha_pos (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 10) K,
    Real.rpow_one]
  have harg_pos : 0 < 10 / (Real.sqrt 2 * 0.1) := by positivity
  have harg_le : 10 / (Real.sqrt 2 * 0.1) ≤ (3 : ℝ) ^ 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hlog : Real.log (10 / (Real.sqrt 2 * 0.1)) ≤ 8 := by
    calc
      Real.log (10 / (Real.sqrt 2 * 0.1))
        ≤ Real.log ((3 : ℝ) ^ 4) := Real.log_le_log harg_pos harg_le
      _ = (4 : ℕ) * Real.log 3 := Real.log_pow 3 4
      _ ≤ 4 * (3 - 1) := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
          norm_num at this ⊢
          linarith
      _ = 8 := by norm_num
  have hden : 6 < 10 / Real.sqrt 2 - 0.1 := by
    have : 6.1 < 10 / Real.sqrt 2 := by
      rw [lt_div_iff₀ hsqrt_pos]
      linarith
    linarith
  have hden_pos : 0 < 10 / Real.sqrt 2 - 0.1 := by linarith
  have hcoeff_pos : 0 < K / (10 / Real.sqrt 2 - 0.1) := div_pos hK hden_pos
  have hlhs :
      (K / (10 / Real.sqrt 2 - 0.1)) * Real.log (10 / (Real.sqrt 2 * 0.1)) < K * (4 / 3) := by
    calc
      (K / (10 / Real.sqrt 2 - 0.1)) * Real.log (10 / (Real.sqrt 2 * 0.1))
        ≤ (K / (10 / Real.sqrt 2 - 0.1)) * 8 := mul_le_mul_of_nonneg_left hlog hcoeff_pos.le
      _ < (K / 6) * 8 := by
          gcongr
      _ = K * (4 / 3) := by ring
  have hrhs : K * (4 / 3) < (K / (1 + 1)) * (10 / Real.sqrt 2) := by
    have h1 : (4 : ℝ) / 3 < (1 / 2) * (10 / Real.sqrt 2) := by
      rw [one_div, inv_mul_eq_div, div_div, lt_div_iff₀ (by positivity)]
      linarith
    calc
      K * (4 / 3) < K * ((1 / 2) * (10 / Real.sqrt 2)) := mul_lt_mul_of_pos_left h1 hK
      _ = (K / (1 + 1)) * (10 / Real.sqrt 2) := by ring
  exact lt_trans hlhs hrhs

/-- Consequently, at $L = 10$ and $K > 0$, the critical noise threshold sustaining synchrony is
strictly smaller for short-range ($\alpha = -1$) than for long-range ($\alpha = 1$) coupling:
$\eta_c(\alpha = -1) < \eta_c(\alpha = 1)$ (Section III.B, lines 265, 320). -/
theorem criticalNoise_neg_one_lt_one_at_ten {K η₁ η₂ : ℝ} (hK : 0 < K)
    (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂)
    (hc₁ : IsCriticalTransition K (-1) (cutoffDist (-1)) 10 η₁)
    (hc₂ : IsCriticalTransition K 1 0 10 η₂) :
    η₁ < η₂ := by
  rw [isCriticalTransition_iff, two_mul_noiseDiffusionCoeff] at hc₁ hc₂
  have hsq : η₁ ^ 2 < η₂ ^ 2 := by
    have hlt := effectiveCoupling_neg_one_lt_one_at_ten hK
    linarith
  nlinarith

/-! ### Section IV: Finite size scaling analysis and Binder's cumulant (`Eq. 31`) -/

/-- Fourth-order Binder cumulant
$U_4 = 1 - \frac{\langle r^4 \rangle}{3 \langle r^2 \rangle^2}$
of an ensemble of $M$ order-parameter realizations $r_0, \dots, r_{M-1}$
(Section IV, Eq. 31, lines 302–306). -/
def binderCumulant {M : ℕ} (r : Fin M → ℝ) : ℝ :=
  1 - ((∑ m : Fin M, r m ^ 4) / (M : ℝ)) / (3 * ((∑ m : Fin M, r m ^ 2) / (M : ℝ)) ^ 2)

theorem binderCumulant_def {M : ℕ} (r : Fin M → ℝ) :
    binderCumulant r =
      1 - ((∑ m : Fin M, r m ^ 4) / (M : ℝ)) / (3 * ((∑ m : Fin M, r m ^ 2) / (M : ℝ)) ^ 2) := by
  unfold binderCumulant; rfl

/-- Scale invariance of Binder's cumulant $U_4(c \cdot r) = U_4(r)$ for every $c \ne 0$. -/
theorem binderCumulant_smul {M : ℕ} {c : ℝ} (hc : c ≠ 0) (r : Fin M → ℝ) :
    binderCumulant (fun m ↦ c * r m) = binderCumulant r := by
  rw [binderCumulant_def, binderCumulant_def]
  have hs4 : (∑ m : Fin M, (c * r m) ^ 4) = c ^ 4 * ∑ m : Fin M, r m ^ 4 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hs2 : (∑ m : Fin M, (c * r m) ^ 2) = c ^ 2 * ∑ m : Fin M, r m ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hs4, hs2]
  congr 1
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  calc
    (c ^ 4 * ∑ m : Fin M, r m ^ 4) / (M : ℝ) /
        (3 * ((c ^ 2 * ∑ m : Fin M, r m ^ 2) / (M : ℝ)) ^ 2)
      = (c ^ 4 * ((∑ m : Fin M, r m ^ 4) / (M : ℝ))) /
          (c ^ 4 * (3 * ((∑ m : Fin M, r m ^ 2) / (M : ℝ)) ^ 2)) := by ring
    _ = ((∑ m : Fin M, r m ^ 4) / (M : ℝ)) /
          (3 * ((∑ m : Fin M, r m ^ 2) / (M : ℝ)) ^ 2) :=
        mul_div_mul_left _ _ hc4

private lemma sum_sub_sq_eq {M : ℕ} (a : Fin M → ℝ) :
    ∑ m₁ : Fin M, ∑ m₂ : Fin M, (a m₁ - a m₂) ^ 2 =
      2 * ((M : ℝ) * ∑ m : Fin M, a m ^ 2 - (∑ m : Fin M, a m) ^ 2) := by
  have h1 :
      ∑ m₁ : Fin M, ∑ m₂ : Fin M, (a m₁ - a m₂) ^ 2 =
        ∑ m₁ : Fin M, (∑ m₂ : Fin M, a m₁ ^ 2 - 2 * a m₁ * ∑ m₂ : Fin M, a m₂ +
          ∑ m₂ : Fin M, a m₂ ^ 2) := by
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma sq_sum_le_card_mul_sum_sq_fin {M : ℕ} (a : Fin M → ℝ) :
    (∑ m : Fin M, a m) ^ 2 ≤ (M : ℝ) * ∑ m : Fin M, a m ^ 2 := by
  have hnonneg : 0 ≤ ∑ m₁ : Fin M, ∑ m₂ : Fin M, (a m₁ - a m₂) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [sum_sub_sq_eq] at hnonneg
  linarith

private lemma sq_sum_eq_card_mul_sum_sq_fin_iff {M : ℕ} (a : Fin M → ℝ) :
    (∑ m : Fin M, a m) ^ 2 = (M : ℝ) * ∑ m : Fin M, a m ^ 2 ↔
      ∀ m₁ m₂ : Fin M, a m₁ = a m₂ := by
  rw [← sub_eq_zero]
  have hvar :
      ∑ m₁ : Fin M, ∑ m₂ : Fin M, (a m₁ - a m₂) ^ 2 =
        2 * ((M : ℝ) * ∑ m : Fin M, a m ^ 2 - (∑ m : Fin M, a m) ^ 2) :=
    sum_sub_sq_eq a
  constructor
  · intro h
    have hzero : ∑ m₁ : Fin M, ∑ m₂ : Fin M, (a m₁ - a m₂) ^ 2 = 0 := by
      rw [hvar]
      linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hzero
    intro m₁ m₂
    have hm₁ := hzero m₁ (Finset.mem_univ m₁)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hm₁
    have hm₂ := hm₁ m₂ (Finset.mem_univ m₂)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hm₂)
  · intro hall
    have hzero : ∑ m₁ : Fin M, ∑ m₂ : Fin M, (a m₁ - a m₂) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun m₂ _ ↦ ?_
      rw [hall m₁ m₂, sub_self, sq, zero_mul]
    rw [hvar] at hzero
    linarith

private lemma sum_sq_pos_of_ne_zero {M : ℕ} {r : Fin M → ℝ} (hr : ∃ m, r m ≠ 0) :
    0 < ∑ m : Fin M, r m ^ 2 := by
  rcases hr with ⟨m₀, hm₀⟩
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hm₀)
    (Finset.single_le_sum (fun m _ ↦ sq_nonneg (r m)) (Finset.mem_univ m₀))

/-- Universal upper bound $U_4 \le 2/3$ on Binder's cumulant for any non-vanishing ensemble
(Section IV, line 306). -/
theorem binderCumulant_le_two_thirds {M : ℕ} (hM : 0 < M) {r : Fin M → ℝ}
    (hr : ∃ m, r m ≠ 0) :
    binderCumulant r ≤ 2 / 3 := by
  rw [binderCumulant_def]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hs2_pos : 0 < ∑ m : Fin M, r m ^ 2 := sum_sq_pos_of_ne_zero hr
  have hs4_eq : (∑ m : Fin M, (r m ^ 2) ^ 2) = ∑ m : Fin M, r m ^ 4 :=
    Finset.sum_congr rfl fun m _ ↦ by ring
  have hcs : (∑ m : Fin M, r m ^ 2) ^ 2 ≤ (M : ℝ) * ∑ m : Fin M, r m ^ 4 := by
    rw [← hs4_eq]
    exact sq_sum_le_card_mul_sum_sq_fin (fun m ↦ r m ^ 2)
  have hmom : ((∑ m : Fin M, r m ^ 2) / (M : ℝ)) ^ 2 ≤ (∑ m : Fin M, r m ^ 4) / (M : ℝ) := by
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_ne_zero hM_pos.ne') hM_pos]
    calc
      (∑ m : Fin M, r m ^ 2) ^ 2 * (M : ℝ)
        ≤ ((M : ℝ) * ∑ m : Fin M, r m ^ 4) * (M : ℝ) :=
          mul_le_mul_of_nonneg_right hcs hM_pos.le
      _ = (∑ m : Fin M, r m ^ 4) * (M : ℝ) ^ 2 := by ring
  have hden_pos : 0 < 3 * ((∑ m : Fin M, r m ^ 2) / (M : ℝ)) ^ 2 := by positivity
  have hratio :
      (1 : ℝ) / 3 ≤
        ((∑ m : Fin M, r m ^ 4) / (M : ℝ)) /
          (3 * ((∑ m : Fin M, r m ^ 2) / (M : ℝ)) ^ 2) := by
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    linarith
  linarith

/-- Zero-fluctuation saturation $U_4 = 2/3 \iff \forall m_1 m_2,\; r_{m_1}^2 = r_{m_2}^2$
(Section IV, line 306). -/
theorem binderCumulant_eq_two_thirds_iff {M : ℕ} (hM : 0 < M) {r : Fin M → ℝ}
    (hr : ∃ m, r m ≠ 0) :
    binderCumulant r = 2 / 3 ↔ ∀ m₁ m₂ : Fin M, r m₁ ^ 2 = r m₂ ^ 2 := by
  rw [binderCumulant_def]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hs2_pos : 0 < ∑ m : Fin M, r m ^ 2 := sum_sq_pos_of_ne_zero hr
  have hden_pos : 0 < 3 * ((∑ m : Fin M, r m ^ 2) / (M : ℝ)) ^ 2 := by positivity
  have heq_iff :
      1 - ((∑ m : Fin M, r m ^ 4) / (M : ℝ)) /
          (3 * ((∑ m : Fin M, r m ^ 2) / (M : ℝ)) ^ 2) = 2 / 3 ↔
        (∑ m : Fin M, r m ^ 2) ^ 2 = (M : ℝ) * ∑ m : Fin M, r m ^ 4 := by
    constructor
    · intro h
      have h1 : ((∑ m : Fin M, r m ^ 4) / (M : ℝ)) /
          (3 * ((∑ m : Fin M, r m ^ 2) / (M : ℝ)) ^ 2) = 1 / 3 := by linarith
      rw [div_eq_div_iff hden_pos.ne' (by norm_num : (3 : ℝ) ≠ 0)] at h1
      have h2 : (∑ m : Fin M, r m ^ 4) / (M : ℝ) = ((∑ m : Fin M, r m ^ 2) / (M : ℝ)) ^ 2 := by
        linarith
      rw [div_pow, div_eq_div_iff hM_pos.ne' (pow_ne_zero 2 hM_pos.ne')] at h2
      have h3 : ((∑ m : Fin M, r m ^ 4) * (M : ℝ) - (∑ m : Fin M, r m ^ 2) ^ 2) * (M : ℝ) = 0 := by
        linarith
      rcases mul_eq_zero.mp h3 with h4 | hM0
      · linarith
      · exact False.elim (hM_pos.ne' hM0)
    · intro h
      have h2 : (∑ m : Fin M, r m ^ 4) / (M : ℝ) = ((∑ m : Fin M, r m ^ 2) / (M : ℝ)) ^ 2 := by
        rw [div_pow, div_eq_div_iff hM_pos.ne' (pow_ne_zero 2 hM_pos.ne')]
        calc
          (∑ m : Fin M, r m ^ 4) * (M : ℝ) ^ 2
            = ((M : ℝ) * ∑ m : Fin M, r m ^ 4) * (M : ℝ) := by ring
          _ = (∑ m : Fin M, r m ^ 2) ^ 2 * (M : ℝ) := by rw [← h]
      rw [h2]
      have hsq_pos : 0 < ((∑ m : Fin M, r m ^ 2) / (M : ℝ)) ^ 2 := by positivity
      have h3 : ((∑ m : Fin M, r m ^ 2) / (M : ℝ)) ^ 2 /
          (3 * ((∑ m : Fin M, r m ^ 2) / (M : ℝ)) ^ 2) = 1 / 3 := by field_simp [hsq_pos.ne']
      linarith
  have hs4_eq : (∑ m : Fin M, (r m ^ 2) ^ 2) = ∑ m : Fin M, r m ^ 4 :=
    Finset.sum_congr rfl fun m _ ↦ by ring
  rw [heq_iff, ← hs4_eq]
  exact sq_sum_eq_card_mul_sum_sq_fin_iff (fun m ↦ r m ^ 2)

/-- Saturation $U_4 = 2/3$ on any constant nonzero ensemble. -/
theorem binderCumulant_const {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : c ≠ 0) :
    binderCumulant (fun _ : Fin M ↦ c) = 2 / 3 :=
  (binderCumulant_eq_two_thirds_iff hM ⟨⟨0, hM⟩, hc⟩).mpr fun _ _ ↦ rfl

/-- Unbounded negative excursions of Binder's cumulant (characteristic of first-order phase
coexistence, Section IV, line 306): for every bound $B \in \mathbb{R}$, there exists an
ensemble $r : \mathrm{Fin}\, M \to [0, 1]$ with at least one nonzero realization and
$U_4(r) < B$. -/
theorem binderCumulant_unbounded_below (B : ℝ) :
    ∃ (M : ℕ) (r : Fin M → ℝ),
      0 < M ∧ (∀ m, r m ∈ Set.Icc (0 : ℝ) 1) ∧ (∃ m, r m ≠ 0) ∧ binderCumulant r < B := by
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max 1 (3 * (1 - B)))
  have hM1 : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM_gt
  have hMB : 3 * (1 - B) < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_gt
  have hM : 0 < M := by
    by_contra h0
    simp only [not_lt, Nat.le_zero] at h0
    subst h0
    norm_num at hM1
  let m₀ : Fin M := ⟨0, hM⟩
  let r : Fin M → ℝ := fun m ↦ if m = m₀ then 1 else 0
  have hsum (k : ℕ) (hk : k ≠ 0) : (∑ m : Fin M, r m ^ k) = 1 := by
    rw [Finset.sum_eq_single m₀]
    · simp [r]
    · intro m _ hm; simp [r, hm, hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ m₀))
  refine ⟨M, r, hM, ?_, ⟨m₀, by simp [r]⟩, ?_⟩
  · intro m; by_cases hm : m = m₀ <;> simp [r, hm]
  · have hM_ne : (M : ℝ) ≠ 0 := by linarith
    rw [binderCumulant_def, hsum 4 (by norm_num), hsum 2 (by norm_num)]
    have hval : 1 - (1 / (M : ℝ)) / (3 * (1 / (M : ℝ)) ^ 2) = 1 - (M : ℝ) / 3 := by
      field_simp [hM_ne]
    rw [hval]
    linarith

end

end

end Papers.arxiv_2312_09581
