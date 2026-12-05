module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iasson Karafyllis, Filippos Vokos, and Miroslav Krstic, "Feedback Stabilization of Tank-Liquid
System with Robustness to Surface Tension", arXiv:2301.01688 (2023-01-04),
https://arxiv.org/abs/2301.01688v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_01688.StateBounds
public import Papers.arxiv_2301_01688.EnergyDeriv

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz

/-!
# Tank-Liquid System: Stabilization Estimates and Main Theorem

CLF dissipation estimates, norm equivalence, feedback differential inequality, and exponential
stabilization for Karafyllis, Vokos, and Krstic (2023), *Feedback Stabilization of Tank-Liquid
System with Robustness to Surface Tension* (`arXiv:2301.01688`):

1. **Auxiliary positivity/enclosure of `Q₁, Q₂` on `[0, R)`**: `boundQ1_pos_of_lt_radius`,
   `boundQ1_boundQ2_of_lt_radius`, `boundQ2_pos_of_lt_radius`.
2. **Lemma 3 (`lemma3_dissipation_bound`, `(38)`)**: non-decreasing function
   `Λ : [0, R) → (0, ∞)` (`lemma3Lambda`) comparing `V / Λ(V)` against the dissipation terms.
   Omits `h ∈ H²(0, L)` and `0 < k` since the `h''` integral on the right-hand side is nonnegative
   and `κ₃ = q * max 1 (k²)` stays positive for any `k : ℝ`.
3. **Lemma 4 (`lemma4_upper_bound`, `lemma4_lower_bound`, `(39)`–`(40)`)**: non-decreasing
   equivalence weights `G₁, G₂ : [0, R) → (0, ∞)` (`lemma4G1`, `lemma4G2`) relating `V` and
   `‖(ξ, w, h - h* χ_{[0, L]}, v)‖_X²`.
4. **Lemma 5 (`lemma5_lyapV_deriv_le`, `(41)`)**: feedback dissipation inequality along closed-loop
   classical solutions when `V(t) < R` (allowing arbitrary `k : ℝ`).
5. **Theorem 1 (`theorem1_stabilization`, `(35)`)**: forward invariance of `X_V(r)` and global
   exponential convergence in the `X`-norm for initial states in `X_V(r)`, `r ∈ [0, R)`, when
   `k < q * θ(r)`.

## Main declarations

* `Papers.arxiv_2301_01688.TankParameters.lemma3Lambda`,
  `Papers.arxiv_2301_01688.TankParameters.lemma3_dissipation_bound`
* `Papers.arxiv_2301_01688.TankParameters.lemma4G1`,
  `Papers.arxiv_2301_01688.TankParameters.lemma4G2`
* `Papers.arxiv_2301_01688.TankParameters.lemma4_upper_bound`,
  `Papers.arxiv_2301_01688.TankParameters.lemma4_lower_bound`
* `Papers.arxiv_2301_01688.TankParameters.lemma5_lyapV_deriv_le`
* `Papers.arxiv_2301_01688.TankParameters.theorem1Beta`,
  `Papers.arxiv_2301_01688.TankParameters.theorem1_stabilization`,
  `Papers.arxiv_2301_01688.TankParameters.theorem1_stabilization_ambient`

## Source correspondence

* `main.tex`: Section 3.3 Theorem 1 (, `(32)`–
  `(35)`), Section 4 Lemmas 3–5 (, , , `(38)`–
  `(41)`, `(61)`–`(80)`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_01688

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal Interval Real Topology

namespace TankParameters

/-! ### 1. Sub-radius Enclosure of `Q₁, Q₂` and Elementary Inequalities -/

section Helpers

variable {P : TankParameters}

private lemma memS_realSqrt_equilibrium (P : TankParameters) {s : ℝ} :
    P.MemS (Real.sqrt s) 0 P.hEq 0 := by
  have heq := P.equilibrium_memS
  rw [memS_iff] at heq ⊢
  exact heq

/-- For `δ > 0` and `s ∈ [0, R)`, we have `0 < Q₁(s) ≤ h* ≤ Q₂(s) < Hmax`. -/
theorem boundQ1_boundQ2_of_lt_radius {P : TankParameters} {δ s : ℝ} (hδ : 0 < δ)
    (hs0 : 0 ≤ s) (hsR : s < P.radius δ) :
    0 < P.boundQ1 δ s ∧ P.boundQ1 δ s ≤ P.hStar ∧
      P.hStar ≤ P.boundQ2 δ s ∧ P.boundQ2 δ s < P.Hmax := by
  have hs_mem : P.MemS (Real.sqrt s) 0 P.hEq 0 := memS_realSqrt_equilibrium P
  have hV_eq : P.lyapV 1 1 δ (Real.sqrt s) 0 P.hEq 0 = s := by
    rw [P.lyapV_def, P.energyE_equilibrium, P.energyW_equilibrium]
    simp only [mul_zero, add_zero, zero_add, one_pow, mul_one, one_mul, Real.sq_sqrt hs0]
    ring
  have hV_lt : P.lyapV 1 1 δ (Real.sqrt s) 0 P.hEq 0 < P.radius δ := hV_eq.symm ▸ hsR
  have hb := P.state_bounds_of_lt_radius (q := 1) (k := 1) zero_le_one hδ hs_mem hV_lt
    (left_mem_Icc.2 P.L_pos.le)
  rw [hV_eq, P.hEq_apply_mem (left_mem_Icc.2 P.L_pos.le)] at hb
  exact hb

/-- Strict positivity `0 < Q₁(s)` on `[0, R)`. -/
theorem boundQ1_pos_of_lt_radius {P : TankParameters} {δ s : ℝ} (hδ : 0 < δ)
    (hs0 : 0 ≤ s) (hsR : s < P.radius δ) : 0 < P.boundQ1 δ s :=
  (P.boundQ1_boundQ2_of_lt_radius hδ hs0 hsR).1

/-- Strict positivity `0 < Q₂(s)` on `[0, R)`. -/
theorem boundQ2_pos_of_lt_radius {P : TankParameters} {δ s : ℝ} (hδ : 0 < δ)
    (hs0 : 0 ≤ s) (hsR : s < P.radius δ) : 0 < P.boundQ2 δ s :=
  P.hStar_pos.trans_le (P.boundQ1_boundQ2_of_lt_radius hδ hs0 hsR).2.2.1

private lemma sqrt_one_add_sq_sub_one_le_sq (y : ℝ) :
    Real.sqrt (1 + y ^ 2) - 1 ≤ y ^ 2 := by
  have hsq : Real.sqrt (1 + y ^ 2) ≤ 1 + y ^ 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg y]
  linarith

private lemma three_term_cauchy_schwarz {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₃ : 0 < c₃) (x₁ x₂ x₃ : ℝ) :
    (x₁ + x₂ + x₃) ^ 2 ≤
      (c₁ + c₂ + c₃) * (x₁ ^ 2 / c₁ + x₂ ^ 2 / c₂ + x₃ ^ 2 / c₃) := by
  have hdiff :
      (c₁ + c₂ + c₃) * (x₁ ^ 2 / c₁ + x₂ ^ 2 / c₂ + x₃ ^ 2 / c₃) - (x₁ + x₂ + x₃) ^ 2 =
        (c₁ * x₂ - c₂ * x₁) ^ 2 / (c₁ * c₂) + (c₁ * x₃ - c₃ * x₁) ^ 2 / (c₁ * c₃) +
          (c₂ * x₃ - c₃ * x₂) ^ 2 / (c₂ * c₃) := by
    field_simp [hc₁.ne', hc₂.ne', hc₃.ne']
    ring
  have hnn :
      0 ≤ (c₁ * x₂ - c₂ * x₁) ^ 2 / (c₁ * c₂) + (c₁ * x₃ - c₃ * x₁) ^ 2 / (c₁ * c₃) +
        (c₂ * x₃ - c₃ * x₂) ^ 2 / (c₂ * c₃) := by
    positivity
  linarith [hdiff, hnn]

private lemma viscous_energy_le {P : TankParameters} {ξ w : ℝ} {h v : ℝ → ℝ}
    (hs : P.MemS ξ w h v) :
    (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * (h x * v x + P.μ * deriv h x) ^ 2) ≤
      (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) +
        P.μ ^ 2 * (∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * deriv h x ^ 2) := by
  have hi_v := hs.intervalIntegrable_h_mul_v_sq
  have hi_inv_dh2 := hs.intervalIntegrable_inv_h_mul_deriv_h_sq
  have hi_phi := hs.intervalIntegrable_inv_h_mul_phi_sq
  have hrhs_eq :
      (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) +
        P.μ ^ 2 * (∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * deriv h x ^ 2) =
      ∫ x in (0 : ℝ)..P.L, (h x * v x ^ 2 + P.μ ^ 2 * ((h x)⁻¹ * deriv h x ^ 2)) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi_v (hi_inv_dh2.const_mul _)]
  rw [← intervalIntegral.integral_const_mul, hrhs_eq]
  refine intervalIntegral.integral_mono_on P.L_pos.le (hi_phi.const_mul _)
    (hi_v.add (hi_inv_dh2.const_mul _)) fun x hxI ↦ ?_
  have hpos := hs.h_pos x hxI
  have hsq : (h x * v x + P.μ * deriv h x) ^ 2 ≤
      2 * (h x * v x) ^ 2 + 2 * (P.μ * deriv h x) ^ 2 := by
    nlinarith [sq_nonneg (h x * v x - P.μ * deriv h x)]
  calc (1 / 2 : ℝ) * ((h x)⁻¹ * (h x * v x + P.μ * deriv h x) ^ 2)
      ≤ (1 / 2 : ℝ) * ((h x)⁻¹ * (2 * (h x * v x) ^ 2 + 2 * (P.μ * deriv h x) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (inv_nonneg.2 hpos.le))
          (by norm_num)
    _ = h x * v x ^ 2 + P.μ ^ 2 * ((h x)⁻¹ * deriv h x ^ 2) := by
        field_simp [hpos.ne']

end Helpers

/-! ### 2. Lemma 3 (`(38)`) and Lemma 4 (`(39)`–`(40)`) -/

section Lemmas3And4

variable {P : TankParameters}

/-- Non-decreasing comparison function `Λ : [0, R) → (0, ∞)` defined in `(63)` of Lemma 3. -/
def lemma3Lambda (P : TankParameters) (q k δ s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * max ((δ + 1) * (P.g * P.L ^ 2 + 2 * P.σ) + 2 * P.μ ^ 2 / P.boundQ1 δ s)
    (max ((P.L ^ 2 * (δ + 2) / Real.pi ^ 2) * P.boundQ2 δ s / P.boundQ1 δ s)
      (q * max 1 (k ^ 2)))

/-- Unfolding identity for `TankParameters.lemma3Lambda`. -/
theorem lemma3Lambda_def (P : TankParameters) (q k δ s : ℝ) :
    P.lemma3Lambda q k δ s =
      (1 / 2 : ℝ) * max ((δ + 1) * (P.g * P.L ^ 2 + 2 * P.σ) + 2 * P.μ ^ 2 / P.boundQ1 δ s)
        (max ((P.L ^ 2 * (δ + 2) / Real.pi ^ 2) * P.boundQ2 δ s / P.boundQ1 δ s)
          (q * max 1 (k ^ 2))) := rfl

/-- Positivity of `P.lemma3Lambda q k δ s` for `q > 0`. -/
theorem lemma3Lambda_pos {q k δ s : ℝ} (hq : 0 < q) :
    0 < P.lemma3Lambda q k δ s := by
  rw [P.lemma3Lambda_def]
  have h1 : (1 : ℝ) ≤ max 1 (k ^ 2) := le_max_left _ _
  have h2 : q ≤ q * max 1 (k ^ 2) := le_mul_of_one_le_right hq.le h1
  have h3 : q * max 1 (k ^ 2) ≤
      max ((δ + 1) * (P.g * P.L ^ 2 + 2 * P.σ) + 2 * P.μ ^ 2 / P.boundQ1 δ s)
        (max ((P.L ^ 2 * (δ + 2) / Real.pi ^ 2) * P.boundQ2 δ s / P.boundQ1 δ s)
          (q * max 1 (k ^ 2))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  linarith [hq, h2, h3]

/-- Monotonicity of `P.lemma3Lambda q k δ` on `[0, R)` for `δ > 0`. -/
theorem lemma3Lambda_monotoneOn {q k δ : ℝ} (hδ : 0 < δ) :
    MonotoneOn (P.lemma3Lambda q k δ) (Ico 0 (P.radius δ)) := by
  intro s₁ hs₁ s₂ hs₂ hle
  rw [P.lemma3Lambda_def, P.lemma3Lambda_def]
  have hQ1_pos1 := P.boundQ1_pos_of_lt_radius hδ hs₁.1 hs₁.2
  have hQ1_pos2 := P.boundQ1_pos_of_lt_radius hδ hs₂.1 hs₂.2
  have hQ2_pos2 := P.boundQ2_pos_of_lt_radius hδ hs₂.1 hs₂.2
  have hQ1_anti : P.boundQ1 δ s₂ ≤ P.boundQ1 δ s₁ :=
    P.boundQ1_antitoneOn hδ hs₁.1 hs₂.1 hle
  have hQ2_mono : P.boundQ2 δ s₁ ≤ P.boundQ2 δ s₂ :=
    P.boundQ2_monotoneOn hδ hs₁.1 hs₂.1 hle
  have hterm1 : (δ + 1) * (P.g * P.L ^ 2 + 2 * P.σ) + 2 * P.μ ^ 2 / P.boundQ1 δ s₁ ≤
      (δ + 1) * (P.g * P.L ^ 2 + 2 * P.σ) + 2 * P.μ ^ 2 / P.boundQ1 δ s₂ := by
    have hinv : (P.boundQ1 δ s₁)⁻¹ ≤ (P.boundQ1 δ s₂)⁻¹ :=
      (inv_le_inv₀ hQ1_pos1 hQ1_pos2).2 hQ1_anti
    have hdiv : 2 * P.μ ^ 2 / P.boundQ1 δ s₁ ≤ 2 * P.μ ^ 2 / P.boundQ1 δ s₂ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    linarith
  have hterm2 : (P.L ^ 2 * (δ + 2) / Real.pi ^ 2) * P.boundQ2 δ s₁ / P.boundQ1 δ s₁ ≤
      (P.L ^ 2 * (δ + 2) / Real.pi ^ 2) * P.boundQ2 δ s₂ / P.boundQ1 δ s₂ := by
    have hc : 0 ≤ P.L ^ 2 * (δ + 2) / Real.pi ^ 2 := by positivity
    have hmul :
        (P.L ^ 2 * (δ + 2) / Real.pi ^ 2) * P.boundQ2 δ s₁ ≤
          (P.L ^ 2 * (δ + 2) / Real.pi ^ 2) * P.boundQ2 δ s₂ :=
      mul_le_mul_of_nonneg_left hQ2_mono hc
    exact div_le_div₀ (mul_nonneg hc hQ2_pos2.le) hmul hQ1_pos2 hQ1_anti
  exact mul_le_mul_of_nonneg_left
    (max_le_max hterm1 (max_le_max hterm2 le_rfl)) (by norm_num)

private lemma lemma3_energy_sum_le {P : TankParameters} {q k δ : ℝ} (hq : 0 < q) (hδ : 0 < δ)
    {ξ w : ℝ} {h v : ℝ → ℝ} (hx : P.MemX ξ w h v)
    (hv_w1p : ∃ uv : TauCeti.W1p volume ⟨Ioo 0 P.L, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value uv : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.L)] v)
    (hV : P.lyapV q k δ ξ w h v < P.radius δ) :
    P.lyapV q k δ ξ w h v ≤
      ((P.L ^ 2 * (δ + 2) / Real.pi ^ 2) * P.boundQ2 δ (P.lyapV q k δ ξ w h v) /
          P.boundQ1 δ (P.lyapV q k δ ξ w h v) / 2) *
          (∫ x in (0 : ℝ)..P.L, h x * deriv v x ^ 2) +
        (((δ + 1) * (P.g * P.L ^ 2 + 2 * P.σ) +
            2 * P.μ ^ 2 / P.boundQ1 δ (P.lyapV q k δ ξ w h v)) / 2) *
          (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) +
        (q * k ^ 2 / 2) * ξ ^ 2 + (q / 2) * (w + k * ξ) ^ 2 := by
  have hs : P.MemS ξ w h v := P.memX_memS hx
  set V := P.lyapV q k δ ξ w h v
  have hV_nn : 0 ≤ V := P.lyapV_nonneg hq.le hδ.le hs
  have hQ1_pos : 0 < P.boundQ1 δ V := P.boundQ1_pos_of_lt_radius hδ hV_nn hV
  have hQ2_pos : 0 < P.boundQ2 δ V := P.boundQ2_pos_of_lt_radius hδ hV_nn hV
  have hi_v := hs.intervalIntegrable_h_mul_v_sq
  have hi_v2 : IntervalIntegrable (fun x ↦ v x ^ 2) volume 0 P.L :=
    (hs.v_cont.pow 2).intervalIntegrable_of_Icc P.L_pos.le
  have hi_dv2 : IntervalIntegrable (fun x ↦ deriv v x ^ 2) volume 0 P.L :=
    (TauCeti.W1p.intervalIntegrable_deriv_sq_of_continuousOn P.L_pos hv_w1p.choose hs.v_cont
      hv_w1p.choose_spec).1
  have hi_hdv2 : IntervalIntegrable (fun x ↦ h x * deriv v x ^ 2) volume 0 P.L := by
    have hm_h : AEStronglyMeasurable h (volume.restrict (Ι 0 P.L)) := by
      rw [uIoc_of_le P.L_pos.le]
      exact (hs.h_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hm_dv : AEStronglyMeasurable (deriv v) (volume.restrict (Ι 0 P.L)) := by
      have h_ae := TauCeti.W1p.deriv_ae_eq_gradient_of_continuousOn P.L_pos hv_w1p.choose
        hs.v_cont hv_w1p.choose_spec
      rw [uIoc_of_le P.L_pos.le, ← restrict_Ioo_eq_restrict_Ioc]
      exact (Lp.memLp (TauCeti.W1p.gradient hv_w1p.choose)).aestronglyMeasurable.congr h_ae.symm
    refine (hi_dv2.const_mul P.Hmax).mono_fun (hm_h.mul (hm_dv.pow 2)) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with x hx_u
    have hxI : x ∈ Icc 0 P.L := uIoc_subset_uIcc.trans (uIcc_of_le P.L_pos.le).subset hx_u
    have h1 := (hs.h_pos x hxI).le
    have h2 := (P.memX_lt_Hmax hx hxI).le
    have hnn1 : 0 ≤ h x * deriv v x ^ 2 := mul_nonneg h1 (sq_nonneg _)
    have hnn2 : 0 ≤ P.Hmax * deriv v x ^ 2 := mul_nonneg P.Hmax_pos.le (sq_nonneg _)
    simp only [Real.norm_eq_abs, abs_of_nonneg hnn1, abs_of_nonneg hnn2]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hi_dh2 := hs.intervalIntegrable_deriv_h_sq
  have hi_inv_dh2 := hs.intervalIntegrable_inv_h_mul_deriv_h_sq
  have h_visc_le := viscous_energy_le hs
  have h_hv2_le :
      ∫ x in (0 : ℝ)..P.L, h x * v x ^ 2 ≤ P.boundQ2 δ V * ∫ x in (0 : ℝ)..P.L, v x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on P.L_pos.le hi_v (hi_v2.const_mul _) fun x hxI ↦ ?_
    exact mul_le_mul_of_nonneg_right (P.lemma1_bounds (k := k) hq.le hδ hs hxI).2 (sq_nonneg _)
  have h_wirt_v :
      ∫ x in (0 : ℝ)..P.L, v x ^ 2 ≤
        (P.L / Real.pi) ^ 2 * ∫ x in (0 : ℝ)..P.L, deriv v x ^ 2 := by
    simpa only [sub_zero] using
      TauCeti.integral_sq_le_wirtinger_of_continuousOn_w1p P.L_pos hs.v_cont hv_w1p
        hs.v_zero_left hs.v_zero_right
  have h_dv2_le :
      ∫ x in (0 : ℝ)..P.L, deriv v x ^ 2 ≤
        (P.boundQ1 δ V)⁻¹ * ∫ x in (0 : ℝ)..P.L, h x * deriv v x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on P.L_pos.le hi_dv2 (hi_hdv2.const_mul _)
      fun x hxI ↦ ?_
    have hlo := (P.lemma1_bounds (k := k) hq.le hδ hs hxI).1
    have hmul := mul_le_mul_of_nonneg_right hlo (sq_nonneg (deriv v x))
    have hle1 : deriv v x ^ 2 ≤ (P.boundQ1 δ V)⁻¹ * (h x * deriv v x ^ 2) := by
      have h' := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 hQ1_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hQ1_pos.ne', one_mul] at h'
    exact hle1
  have h_kin_tot :
      ((δ + 2) / 2) * (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) ≤
        ((P.L ^ 2 * (δ + 2) / Real.pi ^ 2) * P.boundQ2 δ V / P.boundQ1 δ V / 2) *
          (∫ x in (0 : ℝ)..P.L, h x * deriv v x ^ 2) := by
    have hstep1 : ∫ x in (0 : ℝ)..P.L, h x * v x ^ 2 ≤
        (P.boundQ2 δ V * (P.L / Real.pi) ^ 2 * (P.boundQ1 δ V)⁻¹) *
          ∫ x in (0 : ℝ)..P.L, h x * deriv v x ^ 2 := by
      calc ∫ x in (0 : ℝ)..P.L, h x * v x ^ 2
          ≤ P.boundQ2 δ V * ∫ x in (0 : ℝ)..P.L, v x ^ 2 := h_hv2_le
        _ ≤ P.boundQ2 δ V * ((P.L / Real.pi) ^ 2 * ∫ x in (0 : ℝ)..P.L, deriv v x ^ 2) :=
            mul_le_mul_of_nonneg_left h_wirt_v hQ2_pos.le
        _ ≤ P.boundQ2 δ V * ((P.L / Real.pi) ^ 2 *
              ((P.boundQ1 δ V)⁻¹ * ∫ x in (0 : ℝ)..P.L, h x * deriv v x ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_dv2_le (by positivity))
              hQ2_pos.le
        _ = (P.boundQ2 δ V * (P.L / Real.pi) ^ 2 * (P.boundQ1 δ V)⁻¹) *
              ∫ x in (0 : ℝ)..P.L, h x * deriv v x ^ 2 := by ring
    have hmul := mul_le_mul_of_nonneg_left hstep1 (by linarith : 0 ≤ (δ + 2) / 2)
    refine hmul.trans_eq ?_
    ring
  have h_inv_dh2 :
      ∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * deriv h x ^ 2 ≤
        (P.boundQ1 δ V)⁻¹ * ∫ x in (0 : ℝ)..P.L, deriv h x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on P.L_pos.le hi_inv_dh2 (hi_dh2.const_mul _)
      fun x hxI ↦ ?_
    have hlo := (P.lemma1_bounds (k := k) hq.le hδ hs hxI).1
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hs.h_pos x hxI) hQ1_pos).2 hlo) (sq_nonneg _)
  have h_poinc_h :
      ∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2 ≤
        P.L ^ 2 * ∫ x in (0 : ℝ)..P.L, deriv h x ^ 2 := by
    have hm : ∫ x in (0 : ℝ)..P.L, h x = (P.L - 0) * P.hStar := by
      rw [sub_zero, hs.mass_eq, mul_comm, P.hStar_mul_L]
    simpa only [sub_zero] using
      TauCeti.integral_sub_const_sq_le_length_sq_of_integral_eq P.L_pos hs.h_cont hs.h_w1p hm
  have h_surf_le :
      ∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h x ^ 2) - 1) ≤
        ∫ x in (0 : ℝ)..P.L, deriv h x ^ 2 :=
    intervalIntegral.integral_mono_on P.L_pos.le
      hs.intervalIntegrable_sqrt_one_add_deriv_sq_sub_one hi_dh2
      fun x _ ↦ sqrt_one_add_sq_sub_one_le_sq (deriv h x)
  have hsplit_kin :
      (δ / 2) * (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) + (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) =
        ((δ + 2) / 2) * (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) := by ring
  have hgrav_mul :
      ((δ + 1) * P.g / 2) * (∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2) ≤
        ((δ + 1) * P.g * P.L ^ 2 / 2) * (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) :=
    (mul_le_mul_of_nonneg_left h_poinc_h (by have := P.g_pos; positivity)).trans_eq (by ring)
  have hst_mul :
      (P.σ * (δ + 1)) * (∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h x ^ 2) - 1)) ≤
        (P.σ * (δ + 1)) * (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) :=
    mul_le_mul_of_nonneg_left h_surf_le (mul_nonneg P.sigma_pos.le (by linarith))
  have hvisc_mul :
      P.μ ^ 2 * (∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * deriv h x ^ 2) ≤
        (P.μ ^ 2 / P.boundQ1 δ V) * (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) := by
    have h2 := mul_le_mul_of_nonneg_left h_inv_dh2 (sq_nonneg P.μ)
    simpa only [div_eq_mul_inv, mul_assoc] using h2
  have h_alg :
      ((δ + 1) * P.g * P.L ^ 2 / 2) * (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) +
        (P.σ * (δ + 1)) * (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) +
        (P.μ ^ 2 / P.boundQ1 δ V) * (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) =
      (((δ + 1) * (P.g * P.L ^ 2 + 2 * P.σ) + 2 * P.μ ^ 2 / P.boundQ1 δ V) / 2) *
        (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) := by ring
  have hV_split := P.lyapV_split_eq q k δ ξ w (h := h) (v := v)
  linarith [hV_split, h_visc_le, hsplit_kin, h_kin_tot, hgrav_mul, hst_mul, hvisc_mul, h_alg]

/-- **Lemma 3 (`lemma3`, `(38)`)**: For `q, δ > 0` and every `(ξ, w, h, v) ∈ X` with
`v ∈ H¹(0, L)` and `V(ξ, w, h, v) < R`, we have
`V / Λ(V) ≤ ‖h'‖₂² + ∫₀ᴸ (h'')² / (1 + (h')²)^{3/2} dx + ∫₀ᴸ h (v')² dx + ξ² + (w + k ξ)²`.
Generalizes `main.tex` Lemma 3 by allowing arbitrary `k : ℝ` and omitting `h ∈ H²(0, L)` because
the `h''` integral on the right-hand side is nonnegative. -/
theorem lemma3_dissipation_bound {P : TankParameters} {q k δ : ℝ} (hq : 0 < q) (hδ : 0 < δ)
    {ξ w : ℝ} {h v : ℝ → ℝ} (hx : P.MemX ξ w h v)
    (hv_w1p : ∃ uv : TauCeti.W1p volume ⟨Ioo 0 P.L, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value uv : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.L)] v)
    (hV : P.lyapV q k δ ξ w h v < P.radius δ) :
    P.lyapV q k δ ξ w h v / P.lemma3Lambda q k δ (P.lyapV q k δ ξ w h v) ≤
      (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) +
        (∫ x in (0 : ℝ)..P.L,
          iteratedDeriv 2 h x ^ 2 / (1 + deriv h x ^ 2) ^ (3 / 2 : ℝ)) +
        (∫ x in (0 : ℝ)..P.L, h x * deriv v x ^ 2) +
        ξ ^ 2 + (w + k * ξ) ^ 2 := by
  have hs : P.MemS ξ w h v := P.memX_memS hx
  set V := P.lyapV q k δ ξ w h v
  have hΛ_pos : 0 < P.lemma3Lambda q k δ V := P.lemma3Lambda_pos hq
  have hV_bd1 := P.lemma3_energy_sum_le hq hδ hx hv_w1p hV
  set Λ := P.lemma3Lambda q k δ V
  have hΛ_def : Λ =
      (1 / 2 : ℝ) * max ((δ + 1) * (P.g * P.L ^ 2 + 2 * P.σ) + 2 * P.μ ^ 2 / P.boundQ1 δ V)
        (max ((P.L ^ 2 * (δ + 2) / Real.pi ^ 2) * P.boundQ2 δ V / P.boundQ1 δ V)
          (q * max 1 (k ^ 2))) :=
    P.lemma3Lambda_def q k δ V
  have hc_dh : ((δ + 1) * (P.g * P.L ^ 2 + 2 * P.σ) + 2 * P.μ ^ 2 / P.boundQ1 δ V) / 2 ≤ Λ := by
    rw [hΛ_def]
    linarith [le_max_left ((δ + 1) * (P.g * P.L ^ 2 + 2 * P.σ) +
      2 * P.μ ^ 2 / P.boundQ1 δ V) (max ((P.L ^ 2 * (δ + 2) / Real.pi ^ 2) *
        P.boundQ2 δ V / P.boundQ1 δ V) (q * max 1 (k ^ 2)))]
  have hc_dv : (P.L ^ 2 * (δ + 2) / Real.pi ^ 2) * P.boundQ2 δ V / P.boundQ1 δ V / 2 ≤ Λ := by
    rw [hΛ_def]
    have hle := le_trans (le_max_left _ _) (le_max_right ((δ + 1) * (P.g * P.L ^ 2 + 2 * P.σ) +
      2 * P.μ ^ 2 / P.boundQ1 δ V) (max ((P.L ^ 2 * (δ + 2) / Real.pi ^ 2) *
        P.boundQ2 δ V / P.boundQ1 δ V) (q * max 1 (k ^ 2))))
    linarith [hle]
  have hc_xi : q * k ^ 2 / 2 ≤ Λ := by
    rw [hΛ_def]
    have hk2 : k ^ 2 ≤ max 1 (k ^ 2) := le_max_right _ _
    have hqk : q * k ^ 2 ≤ q * max 1 (k ^ 2) := mul_le_mul_of_nonneg_left hk2 hq.le
    have hle := le_trans (le_max_right _ _) (le_max_right ((δ + 1) * (P.g * P.L ^ 2 + 2 * P.σ) +
      2 * P.μ ^ 2 / P.boundQ1 δ V) (max ((P.L ^ 2 * (δ + 2) / Real.pi ^ 2) *
        P.boundQ2 δ V / P.boundQ1 δ V) (q * max 1 (k ^ 2))))
    linarith [hqk, hle]
  have hc_w : q / 2 ≤ Λ := by
    rw [hΛ_def]
    have h1 : (1 : ℝ) ≤ max 1 (k ^ 2) := le_max_left _ _
    have hq1 : q ≤ q * max 1 (k ^ 2) := le_mul_of_one_le_right hq.le h1
    have hle := le_trans (le_max_right _ _) (le_max_right ((δ + 1) * (P.g * P.L ^ 2 + 2 * P.σ) +
      2 * P.μ ^ 2 / P.boundQ1 δ V) (max ((P.L ^ 2 * (δ + 2) / Real.pi ^ 2) *
        P.boundQ2 δ V / P.boundQ1 δ V) (q * max 1 (k ^ 2))))
    linarith [hq1, hle]
  have hnn_dh : 0 ≤ ∫ x in (0 : ℝ)..P.L, deriv h x ^ 2 :=
    intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ sq_nonneg _
  have hnn_dv : 0 ≤ ∫ x in (0 : ℝ)..P.L, h x * deriv v x ^ 2 :=
    intervalIntegral.integral_nonneg P.L_pos.le fun x hxI ↦
      mul_nonneg (hs.h_pos x hxI).le (sq_nonneg _)
  have hnn_d2h : 0 ≤ ∫ x in (0 : ℝ)..P.L,
      iteratedDeriv 2 h x ^ 2 / (1 + deriv h x ^ 2) ^ (3 / 2 : ℝ) :=
    intervalIntegral.integral_nonneg P.L_pos.le fun x _ ↦
      div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have hV_le_Λ :
      V ≤ Λ * ((∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) +
        (∫ x in (0 : ℝ)..P.L,
          iteratedDeriv 2 h x ^ 2 / (1 + deriv h x ^ 2) ^ (3 / 2 : ℝ)) +
        (∫ x in (0 : ℝ)..P.L, h x * deriv v x ^ 2) + ξ ^ 2 + (w + k * ξ) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right hc_dh hnn_dh
    have h2 := mul_le_mul_of_nonneg_right hc_dv hnn_dv
    have h3 := mul_le_mul_of_nonneg_right hc_xi (sq_nonneg ξ)
    have h4 := mul_le_mul_of_nonneg_right hc_w (sq_nonneg (w + k * ξ))
    have h5 := mul_nonneg hΛ_pos.le hnn_d2h
    linarith [hV_bd1, h1, h2, h3, h4, h5]
  exact (div_le_iff₀' hΛ_pos).2 hV_le_Λ

/-- Upper norm-equivalence weight `G₁ : [0, R) → (0, ∞)` in Lemma 4 `(39)`. -/
def lemma4G1 (P : TankParameters) (q k δ s : ℝ) : ℝ :=
  2 / (q * k ^ 2) + 4 / q + 2 / ((δ + 1) * P.g) +
    2 * (1 + δ) * P.boundQ2 δ s / (δ * P.μ ^ 2) + 2 / (δ * P.boundQ1 δ s)

/-- Unfolding identity for `TankParameters.lemma4G1`. -/
theorem lemma4G1_def (P : TankParameters) (q k δ s : ℝ) :
    P.lemma4G1 q k δ s =
      2 / (q * k ^ 2) + 4 / q + 2 / ((δ + 1) * P.g) +
        2 * (1 + δ) * P.boundQ2 δ s / (δ * P.μ ^ 2) + 2 / (δ * P.boundQ1 δ s) := rfl

/-- Positivity of `P.lemma4G1 q k δ s` for `q, k, δ > 0` and `s ∈ [0, R)`. -/
theorem lemma4G1_pos {q k δ s : ℝ} (hq : 0 < q) (hk : 0 < k) (hδ : 0 < δ)
    (hs0 : 0 ≤ s) (hsR : s < P.radius δ) : 0 < P.lemma4G1 q k δ s := by
  rw [P.lemma4G1_def]
  have hQ1 := P.boundQ1_pos_of_lt_radius hδ hs0 hsR
  have hQ2 := P.boundQ2_pos_of_lt_radius hδ hs0 hsR
  have := P.g_pos; have := P.mu_pos
  positivity

/-- Monotonicity of `P.lemma4G1 q k δ` on `[0, R)` for `δ > 0`. -/
theorem lemma4G1_monotoneOn {q k δ : ℝ} (hδ : 0 < δ) :
    MonotoneOn (P.lemma4G1 q k δ) (Ico 0 (P.radius δ)) := by
  intro s₁ hs₁ s₂ hs₂ hle
  rw [P.lemma4G1_def, P.lemma4G1_def]
  have hQ1_pos1 := P.boundQ1_pos_of_lt_radius hδ hs₁.1 hs₁.2
  have hQ1_pos2 := P.boundQ1_pos_of_lt_radius hδ hs₂.1 hs₂.2
  have hQ1_anti : P.boundQ1 δ s₂ ≤ P.boundQ1 δ s₁ :=
    P.boundQ1_antitoneOn hδ hs₁.1 hs₂.1 hle
  have hQ2_mono : P.boundQ2 δ s₁ ≤ P.boundQ2 δ s₂ :=
    P.boundQ2_monotoneOn hδ hs₁.1 hs₂.1 hle
  have h1 : 2 * (1 + δ) * P.boundQ2 δ s₁ / (δ * P.μ ^ 2) ≤
      2 * (1 + δ) * P.boundQ2 δ s₂ / (δ * P.μ ^ 2) := by
    have := P.mu_pos
    gcongr
  have h2 : 2 / (δ * P.boundQ1 δ s₁) ≤ 2 / (δ * P.boundQ1 δ s₂) := by
    have hpos1 : 0 < δ * P.boundQ1 δ s₁ := mul_pos hδ hQ1_pos1
    have hpos2 : 0 < δ * P.boundQ1 δ s₂ := mul_pos hδ hQ1_pos2
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hpos1 hpos2).2
      (mul_le_mul_of_nonneg_left hQ1_anti hδ.le)) zero_le_two
  linarith [h1, h2]

/-- Lower norm-equivalence weight `G₂ : [0, R) → (0, ∞)` in Lemma 4 `(40)`. -/
def lemma4G2 (P : TankParameters) (q k δ s : ℝ) : ℝ :=
  max ((δ + 2) * P.Hmax / 2)
    (max ((δ + 1) * P.g / 2)
      (max (P.μ ^ 2 / P.boundQ1 δ s + P.σ * (δ + 1)) (max (3 * q * k ^ 2 / 2) q)))

/-- Unfolding identity for `TankParameters.lemma4G2`. -/
theorem lemma4G2_def (P : TankParameters) (q k δ s : ℝ) :
    P.lemma4G2 q k δ s =
      max ((δ + 2) * P.Hmax / 2)
        (max ((δ + 1) * P.g / 2)
          (max (P.μ ^ 2 / P.boundQ1 δ s + P.σ * (δ + 1)) (max (3 * q * k ^ 2 / 2) q))) := rfl

/-- Positivity of `P.lemma4G2 q k δ s` for `q > 0`. -/
theorem lemma4G2_pos {q k δ s : ℝ} (hq : 0 < q) : 0 < P.lemma4G2 q k δ s := by
  rw [P.lemma4G2_def]
  exact lt_of_lt_of_le hq (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))))

/-- Monotonicity of `P.lemma4G2 q k δ` on `[0, R)` for `δ > 0`. -/
theorem lemma4G2_monotoneOn {q k δ : ℝ} (hδ : 0 < δ) :
    MonotoneOn (P.lemma4G2 q k δ) (Ico 0 (P.radius δ)) := by
  intro s₁ hs₁ s₂ hs₂ hle
  rw [P.lemma4G2_def, P.lemma4G2_def]
  have hQ1_pos1 := P.boundQ1_pos_of_lt_radius hδ hs₁.1 hs₁.2
  have hQ1_pos2 := P.boundQ1_pos_of_lt_radius hδ hs₂.1 hs₂.2
  have hQ1_anti : P.boundQ1 δ s₂ ≤ P.boundQ1 δ s₁ :=
    P.boundQ1_antitoneOn hδ hs₁.1 hs₂.1 hle
  have hinv : P.μ ^ 2 / P.boundQ1 δ s₁ ≤ P.μ ^ 2 / P.boundQ1 δ s₂ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hQ1_pos1 hQ1_pos2).2 hQ1_anti) (sq_nonneg _)
  exact max_le_max le_rfl (max_le_max le_rfl (max_le_max (by linarith) le_rfl))

/-- **Lemma 4, part (i) (`lemma4`, `(39)`)**: For `q, k, δ > 0` and `(ξ, w, h, v) ∈ X` with
`V(ξ, w, h, v) < R`, we have `‖(ξ, w, h - h* χ_{[0, L]}, v)‖_X² ≤ V · G₁(V)`. -/
theorem lemma4_upper_bound {P : TankParameters} {q k δ : ℝ} (hq : 0 < q) (hk : 0 < k)
    (hδ : 0 < δ) {ξ w : ℝ} {h v : ℝ → ℝ} (hx : P.MemX ξ w h v)
    (hV : P.lyapV q k δ ξ w h v < P.radius δ) :
    tankNormX P.L ξ w (fun x ↦ h x - P.hEq x) v ^ 2 ≤
      P.lyapV q k δ ξ w h v * P.lemma4G1 q k δ (P.lyapV q k δ ξ w h v) := by
  have hs := P.memX_memS hx
  set V := P.lyapV q k δ ξ w h v
  have hV_nn : 0 ≤ V := P.lyapV_nonneg hq.le hδ.le hs
  have hQ1_pos := P.boundQ1_pos_of_lt_radius hδ hV_nn hV
  have h1 : 0 ≤ (δ / 2) * (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) :=
    mul_nonneg (div_nonneg hδ.le zero_le_two)
      (intervalIntegral.integral_nonneg P.L_pos.le fun x hxI ↦
        mul_nonneg (hs.h_pos x hxI).le (sq_nonneg _))
  have h2 : 0 ≤ (1 / 2 : ℝ) *
      (∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * (h x * v x + P.μ * deriv h x) ^ 2) :=
    mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg P.L_pos.le fun x hxI ↦
        mul_nonneg (inv_nonneg.2 (hs.h_pos x hxI).le) (sq_nonneg _))
  have h3 : 0 ≤ ((δ + 1) * P.g / 2) * (∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2) :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) P.g_pos.le) zero_le_two)
      (intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ sq_nonneg _)
  have h4 : 0 ≤ (P.σ * (δ + 1)) * (∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h x ^ 2) - 1)) := by
    refine mul_nonneg (mul_nonneg P.sigma_pos.le (by linarith)) ?_
    refine intervalIntegral.integral_nonneg P.L_pos.le fun x _ ↦ ?_
    have hge : 1 ≤ Real.sqrt (1 + deriv h x ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      linarith [sq_nonneg (deriv h x)]
    linarith
  have h_split := P.lyapV_split_eq q k δ ξ w (h := h) (v := v)
  have h_xi_le : ξ ^ 2 ≤ (2 / (q * k ^ 2)) * V := by
    have hle : (q * k ^ 2 / 2) * ξ ^ 2 ≤ V :=
      by linarith [h_split, h1, h2, h3, h4,
        mul_nonneg (div_nonneg hq.le zero_le_two) (sq_nonneg (w + k * ξ))]
    have hc : 0 < q * k ^ 2 / 2 := by positivity
    have hdiv := (le_div_iff₀' hc).2 hle
    refine hdiv.trans_eq ?_
    field_simp [hq.ne', hk.ne']
  have h_w_le : w ^ 2 ≤ (4 / q) * V := by
    have hwk : (q * k ^ 2 / 2) * ξ ^ 2 + (q / 2) * (w + k * ξ) ^ 2 ≤ V := by
      linarith [h_split, h1, h2, h3, h4]
    have hw_alg : w ^ 2 ≤ 2 * (w + k * ξ) ^ 2 + 2 * k ^ 2 * ξ ^ 2 := by
      nlinarith [sq_nonneg (w + 2 * k * ξ)]
    have hmul : (q / 4) * w ^ 2 ≤ (q * k ^ 2 / 2) * ξ ^ 2 + (q / 2) * (w + k * ξ) ^ 2 := by
      have h' := mul_le_mul_of_nonneg_left hw_alg (by positivity : 0 ≤ q / 4)
      linarith [h']
    have hle := hmul.trans hwk
    have hc : 0 < q / 4 := by positivity
    have hdiv := (le_div_iff₀' hc).2 hle
    refine hdiv.trans_eq ?_
    field_simp [hq.ne']
  have h_grav_le : ∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2 ≤ (2 / ((δ + 1) * P.g)) * V := by
    have hle : ((δ + 1) * P.g / 2) * (∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2) ≤ V := by
      linarith [h_split, h1, h2, h4,
        mul_nonneg (by positivity : 0 ≤ q * k ^ 2 / 2) (sq_nonneg ξ),
        mul_nonneg (div_nonneg hq.le zero_le_two) (sq_nonneg (w + k * ξ))]
    have hc : 0 < (δ + 1) * P.g / 2 := by have := P.g_pos; positivity
    have hdiv := (le_div_iff₀' hc).2 hle
    refine hdiv.trans_eq ?_
    field_simp [(by linarith : δ + 1 ≠ 0), P.g_pos.ne']
  have h_dh_le :
      ∫ x in (0 : ℝ)..P.L, deriv h x ^ 2 ≤
        (2 * (1 + δ) * P.boundQ2 δ V / (δ * P.μ ^ 2)) * V := by
    have hcoerc := lyapV_ge_gravity_add_viscous (k := k) hq.le hδ.le hs
    have hB_le : (δ * P.μ ^ 2 / (2 * (1 + δ))) * (∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * deriv h x ^ 2) ≤
        V := by linarith [h3]
    have hc : 0 < δ * P.μ ^ 2 / (2 * (1 + δ)) := by have := P.mu_pos; positivity
    have hB_bd :
        ∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * deriv h x ^ 2 ≤ (2 * (1 + δ) / (δ * P.μ ^ 2)) * V := by
      have hdiv := (le_div_iff₀' hc).2 hB_le
      refine hdiv.trans_eq ?_
      field_simp [hδ.ne', P.mu_pos.ne', (by linarith : 1 + δ ≠ 0)]
    have hpt : ∫ x in (0 : ℝ)..P.L, deriv h x ^ 2 ≤
        P.boundQ2 δ V * ∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * deriv h x ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on P.L_pos.le hs.intervalIntegrable_deriv_h_sq
        (hs.intervalIntegrable_inv_h_mul_deriv_h_sq.const_mul _) fun x hxI ↦ ?_
      have hhi := (P.lemma1_bounds (k := k) hq.le hδ hs hxI).2
      have hpos := hs.h_pos x hxI
      have hinv : deriv h x ^ 2 ≤ P.boundQ2 δ V * ((h x)⁻¹ * deriv h x ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_right hhi
          (mul_nonneg (inv_nonneg.2 hpos.le) (sq_nonneg (deriv h x)))
        calc deriv h x ^ 2 = h x * ((h x)⁻¹ * deriv h x ^ 2) := by field_simp [hpos.ne']
          _ ≤ P.boundQ2 δ V * ((h x)⁻¹ * deriv h x ^ 2) := hmul
      exact hinv
    have hQ2_pos := P.boundQ2_pos_of_lt_radius hδ hV_nn hV
    calc ∫ x in (0 : ℝ)..P.L, deriv h x ^ 2
        ≤ P.boundQ2 δ V * ∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * deriv h x ^ 2 := hpt
      _ ≤ P.boundQ2 δ V * ((2 * (1 + δ) / (δ * P.μ ^ 2)) * V) :=
          mul_le_mul_of_nonneg_left hB_bd hQ2_pos.le
      _ = (2 * (1 + δ) * P.boundQ2 δ V / (δ * P.μ ^ 2)) * V := by ring
  have h_v_le : ∫ x in (0 : ℝ)..P.L, v x ^ 2 ≤ (2 / (δ * P.boundQ1 δ V)) * V := by
    have hle : (δ / 2) * (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) ≤ V := by
      linarith [h_split, h2, h3, h4,
        mul_nonneg (by positivity : 0 ≤ q * k ^ 2 / 2) (sq_nonneg ξ),
        mul_nonneg (div_nonneg hq.le zero_le_two) (sq_nonneg (w + k * ξ))]
    have hc : 0 < δ / 2 := half_pos hδ
    have hhv_bd : ∫ x in (0 : ℝ)..P.L, h x * v x ^ 2 ≤ (2 / δ) * V := by
      have hdiv := (le_div_iff₀' hc).2 hle
      refine hdiv.trans_eq ?_
      field_simp [hδ.ne']
    have hpt :
        ∫ x in (0 : ℝ)..P.L, v x ^ 2 ≤
          (P.boundQ1 δ V)⁻¹ * ∫ x in (0 : ℝ)..P.L, h x * v x ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on P.L_pos.le
        ((hs.v_cont.pow 2).intervalIntegrable_of_Icc P.L_pos.le)
        (hs.intervalIntegrable_h_mul_v_sq.const_mul _) fun x hxI ↦ ?_
      have hlo := (P.lemma1_bounds (k := k) hq.le hδ hs hxI).1
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo (sq_nonneg (v x)))
        (inv_nonneg.2 hQ1_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hQ1_pos.ne', one_mul] at hmul
    calc ∫ x in (0 : ℝ)..P.L, v x ^ 2
        ≤ (P.boundQ1 δ V)⁻¹ * ∫ x in (0 : ℝ)..P.L, h x * v x ^ 2 := hpt
      _ ≤ (P.boundQ1 δ V)⁻¹ * ((2 / δ) * V) :=
          mul_le_mul_of_nonneg_left hhv_bd (inv_nonneg.2 hQ1_pos.le)
      _ = (2 / (δ * P.boundQ1 δ V)) * V := by ring
  rw [tankNormX_sq P.L_pos.le, tankNormXSq_sub_hEq, P.lemma4G1_def]
  linarith [h_xi_le, h_w_le, h_grav_le, h_dh_le, h_v_le]

/-- **Lemma 4, part (ii) (`lemma4`, `(40)`)**: For `q, δ > 0` and `(ξ, w, h, v) ∈ X` with
`V(ξ, w, h, v) < R`, we have `V / G₂(V) ≤ ‖(ξ, w, h - h* χ_{[0, L]}, v)‖_X²`.
Generalizes `main.tex` Lemma 4 `(40)` by allowing arbitrary `k : ℝ`. -/
theorem lemma4_lower_bound {P : TankParameters} {q k δ : ℝ} (hq : 0 < q) (hδ : 0 < δ)
    {ξ w : ℝ} {h v : ℝ → ℝ} (hx : P.MemX ξ w h v)
    (hV : P.lyapV q k δ ξ w h v < P.radius δ) :
    P.lyapV q k δ ξ w h v / P.lemma4G2 q k δ (P.lyapV q k δ ξ w h v) ≤
      tankNormX P.L ξ w (fun x ↦ h x - P.hEq x) v ^ 2 := by
  have hs := P.memX_memS hx
  set V := P.lyapV q k δ ξ w h v
  have hV_nn : 0 ≤ V := P.lyapV_nonneg hq.le hδ.le hs
  have hQ1_pos := P.boundQ1_pos_of_lt_radius hδ hV_nn hV
  have hG2_pos : 0 < P.lemma4G2 q k δ V := P.lemma4G2_pos hq
  have hi_v := hs.intervalIntegrable_h_mul_v_sq
  have hi_v2 : IntervalIntegrable (fun x ↦ v x ^ 2) volume 0 P.L :=
    (hs.v_cont.pow 2).intervalIntegrable_of_Icc P.L_pos.le
  have hi_dh2 := hs.intervalIntegrable_deriv_h_sq
  have hi_inv_dh2 := hs.intervalIntegrable_inv_h_mul_deriv_h_sq
  have h_visc_le := viscous_energy_le hs
  have h_kin_le :
      ∫ x in (0 : ℝ)..P.L, h x * v x ^ 2 ≤ P.Hmax * ∫ x in (0 : ℝ)..P.L, v x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on P.L_pos.le hi_v (hi_v2.const_mul _) fun x hxI ↦
      mul_le_mul_of_nonneg_right (P.memX_lt_Hmax hx hxI).le (sq_nonneg _)
  have h_dh_inv_le :
      ∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * deriv h x ^ 2 ≤
        (P.boundQ1 δ V)⁻¹ * ∫ x in (0 : ℝ)..P.L, deriv h x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on P.L_pos.le hi_inv_dh2 (hi_dh2.const_mul _)
      fun x hxI ↦ ?_
    have hlo := (P.lemma1_bounds (k := k) hq.le hδ hs hxI).1
    exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hs.h_pos x hxI) hQ1_pos).2 hlo) (sq_nonneg _)
  have h_st_le :
      ∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h x ^ 2) - 1) ≤
        ∫ x in (0 : ℝ)..P.L, deriv h x ^ 2 :=
    intervalIntegral.integral_mono_on P.L_pos.le
      hs.intervalIntegrable_sqrt_one_add_deriv_sq_sub_one hi_dh2
      fun x _ ↦ sqrt_one_add_sq_sub_one_le_sq (deriv h x)
  have h_quad : (q * k ^ 2 / 2) * ξ ^ 2 + (q / 2) * (w + k * ξ) ^ 2 ≤
      (3 * q * k ^ 2 / 2) * ξ ^ 2 + q * w ^ 2 := by
    have hwk : (w + k * ξ) ^ 2 ≤ 2 * w ^ 2 + 2 * (k * ξ) ^ 2 := by
      nlinarith [sq_nonneg (w - k * ξ)]
    have hmul := mul_le_mul_of_nonneg_left hwk (div_nonneg hq.le zero_le_two)
    linarith [hmul]
  have hV_step :
      V ≤ ((δ + 2) * P.Hmax / 2) * (∫ x in (0 : ℝ)..P.L, v x ^ 2) +
        q * w ^ 2 + (3 * q * k ^ 2 / 2) * ξ ^ 2 +
        (P.μ ^ 2 / P.boundQ1 δ V + P.σ * (δ + 1)) * (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) +
        ((δ + 1) * P.g / 2) * (∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2) := by
    have hsplit_kin :
        (δ / 2) * (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) + (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) =
          ((δ + 2) / 2) * (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) := by ring
    have h_kin_mul :
        ((δ + 2) / 2) * (∫ x in (0 : ℝ)..P.L, h x * v x ^ 2) ≤
          ((δ + 2) * P.Hmax / 2) * (∫ x in (0 : ℝ)..P.L, v x ^ 2) := by
      have h2 := mul_le_mul_of_nonneg_left h_kin_le (by linarith : 0 ≤ (δ + 2) / 2)
      linarith [h2]
    have h_visc_mul :
        P.μ ^ 2 * (∫ x in (0 : ℝ)..P.L, (h x)⁻¹ * deriv h x ^ 2) ≤
          (P.μ ^ 2 / P.boundQ1 δ V) * (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) := by
      have h2 := mul_le_mul_of_nonneg_left h_dh_inv_le (sq_nonneg P.μ)
      simpa only [div_eq_mul_inv, mul_assoc] using h2
    have h_st_mul :
        (P.σ * (δ + 1)) * (∫ x in (0 : ℝ)..P.L, (Real.sqrt (1 + deriv h x ^ 2) - 1)) ≤
          (P.σ * (δ + 1)) * (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) :=
      mul_le_mul_of_nonneg_left h_st_le (mul_nonneg P.sigma_pos.le (by linarith))
    have h_dh_alg :
        (P.μ ^ 2 / P.boundQ1 δ V) * (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) +
          (P.σ * (δ + 1)) * (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) =
        (P.μ ^ 2 / P.boundQ1 δ V + P.σ * (δ + 1)) * (∫ x in (0 : ℝ)..P.L, deriv h x ^ 2) := by
      ring
    have hV_split := P.lyapV_split_eq q k δ ξ w (h := h) (v := v)
    linarith [hV_split, h_visc_le, hsplit_kin, h_kin_mul, h_visc_mul, h_st_mul, h_quad, h_dh_alg]
  set G2 := P.lemma4G2 q k δ V
  have hG2_def := P.lemma4G2_def q k δ V
  have hc_v : (δ + 2) * P.Hmax / 2 ≤ G2 := by dsimp only [G2]; rw [hG2_def]; exact le_max_left _ _
  have hc_h : (δ + 1) * P.g / 2 ≤ G2 := by
    dsimp only [G2]; rw [hG2_def]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hc_dh : P.μ ^ 2 / P.boundQ1 δ V + P.σ * (δ + 1) ≤ G2 := by
    dsimp only [G2]; rw [hG2_def]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hc_xi : 3 * q * k ^ 2 / 2 ≤ G2 := by
    dsimp only [G2]; rw [hG2_def]
    exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hc_w : q ≤ G2 := by
    dsimp only [G2]; rw [hG2_def]
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  have h_nn_v : 0 ≤ ∫ x in (0 : ℝ)..P.L, v x ^ 2 :=
    intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ sq_nonneg _
  have h_nn_dh : 0 ≤ ∫ x in (0 : ℝ)..P.L, deriv h x ^ 2 :=
    intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ sq_nonneg _
  have h_nn_h : 0 ≤ ∫ x in (0 : ℝ)..P.L, (h x - P.hStar) ^ 2 :=
    intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ sq_nonneg _
  have hV_le : V ≤ G2 * tankNormX P.L ξ w (fun x ↦ h x - P.hEq x) v ^ 2 := by
    rw [tankNormX_sq P.L_pos.le, tankNormXSq_sub_hEq]
    have hv1 := mul_le_mul_of_nonneg_right hc_v h_nn_v
    have hh1 := mul_le_mul_of_nonneg_right hc_h h_nn_h
    have hdh1 := mul_le_mul_of_nonneg_right hc_dh h_nn_dh
    have hxi1 := mul_le_mul_of_nonneg_right hc_xi (sq_nonneg ξ)
    have hw1 := mul_le_mul_of_nonneg_right hc_w (sq_nonneg w)
    linarith [hV_step, hv1, hh1, hdh1, hxi1, hw1]
  exact (div_le_iff₀' hG2_pos).2 hV_le

end Lemmas3And4

/-! ### 3. Lemma 5 (`(41)`) and Theorem 1 (`(35)`) -/

section Stabilization

variable {P : TankParameters}

private lemma integral_deriv_h_eq_sub {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : 0 < t) :
    ∫ x in (0 : ℝ)..P.L, deriv (h t) x = h t P.L - h t 0 := by
  have hs := sol.memS ht.le
  set u := hs.h_w1p.choose
  have hu_ae := hs.h_w1p.choose_spec
  have hd_ae := TauCeti.W1p.deriv_ae_eq_gradient_of_continuousOn P.L_pos u hs.h_cont hu_ae
  have h1 : ∫ x in (0 : ℝ)..P.L, deriv (h t) x = ∫ x in (0 : ℝ)..P.L, TauCeti.W1p.gradient u x := by
    rw [intervalIntegral.integral_of_le P.L_pos.le, intervalIntegral.integral_of_le P.L_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae hd_ae
  have h2 := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub P.L_pos u
    ⟨0, left_mem_Icc.2 P.L_pos.le⟩ ⟨P.L, right_mem_Icc.2 P.L_pos.le⟩
  have h0_eq :
      TauCeti.W1p.intervalRepresentativeL P.L_pos u ⟨0, left_mem_Icc.2 P.L_pos.le⟩ = h t 0 :=
    TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn P.L_pos u hs.h_cont hu_ae
      (left_mem_Icc.2 P.L_pos.le)
  have hL_eq :
      TauCeti.W1p.intervalRepresentativeL P.L_pos u ⟨P.L, right_mem_Icc.2 P.L_pos.le⟩ = h t P.L :=
    TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn P.L_pos u hs.h_cont hu_ae
      (right_mem_Icc.2 P.L_pos.le)
  rw [h1, h2, hL_eq, h0_eq]

private lemma sq_sub_bc_le {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : 0 < t) :
    (h t P.L - h t 0) ^ 2 ≤ P.L * ∫ x in (0 : ℝ)..P.L, deriv (h t) x ^ 2 := by
  have hs := sol.memS ht.le
  rw [← integral_deriv_h_eq_sub sol ht]
  have hcs_abs : |∫ x in (0 : ℝ)..P.L, deriv (h t) x| ≤
      Real.sqrt P.L * Real.sqrt (∫ x in (0 : ℝ)..P.L, deriv (h t) x ^ 2) := by
    have hle : ∫ x in (0 : ℝ)..P.L, |deriv (h t) x| ≤
        Real.sqrt P.L * Real.sqrt (∫ x in (0 : ℝ)..P.L, deriv (h t) x ^ 2) := by
      have h0 := TauCeti.integral_le_sqrt_mul_sqrt_integral_sq (g := fun x ↦ |deriv (h t) x|)
        P.L_pos.le (by simpa only [sq_abs] using hs.intervalIntegrable_deriv_h_sq)
      simpa only [sub_zero, sq_abs] using h0
    exact (intervalIntegral.abs_integral_le_integral_abs P.L_pos.le).trans hle
  have hsq : |∫ x in (0 : ℝ)..P.L, deriv (h t) x| ^ 2 ≤
      (Real.sqrt P.L * Real.sqrt (∫ x in (0 : ℝ)..P.L, deriv (h t) x ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hcs_abs 2
  rw [sq_abs, mul_pow, Real.sq_sqrt P.L_pos.le,
    Real.sq_sqrt (intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ sq_nonneg _)] at hsq
  exact hsq

private lemma sq_integral_h_mul_v_le {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f) {t : ℝ} (ht : 0 < t) :
    (∫ x in (0 : ℝ)..P.L, h t x * v t x) ^ 2 ≤
      P.m * ∫ x in (0 : ℝ)..P.L, h t x * v t x ^ 2 := by
  have hs := sol.memS ht.le
  have hm1 : AEStronglyMeasurable (fun x ↦ Real.sqrt (h t x)) (volume.restrict (Ioc 0 P.L)) :=
    ((Real.continuous_sqrt.comp_continuousOn hs.h_cont).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hm2 : AEStronglyMeasurable (fun x ↦ Real.sqrt (h t x) * v t x)
      (volume.restrict (Ioc 0 P.L)) :=
    (((Real.continuous_sqrt.comp_continuousOn hs.h_cont).mul hs.v_cont).mono
      Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hsq1 : IntervalIntegrable (fun x ↦ Real.sqrt (h t x) ^ 2) volume 0 P.L :=
    ((Real.continuous_sqrt.comp_continuousOn hs.h_cont).pow 2).intervalIntegrable_of_Icc
      P.L_pos.le
  have hsq2 : IntervalIntegrable (fun x ↦ (Real.sqrt (h t x) * v t x) ^ 2) volume 0 P.L :=
    (((Real.continuous_sqrt.comp_continuousOn hs.h_cont).mul hs.v_cont).pow 2)
      |>.intervalIntegrable_of_Icc P.L_pos.le
  have hlp1 : MemLp (fun x ↦ Real.sqrt (h t x)) 2 (volume.restrict (Ioc 0 P.L)) :=
    (memLp_two_iff_integrable_sq hm1).2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le P.L_pos.le).1 hsq1)
  have hlp2 : MemLp (fun x ↦ Real.sqrt (h t x) * v t x) 2 (volume.restrict (Ioc 0 P.L)) :=
    (memLp_two_iff_integrable_sq hm2).2
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le P.L_pos.le).1 hsq2)
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hlp1 hlp2
  rw [← intervalIntegral.integral_of_le P.L_pos.le,
    ← intervalIntegral.integral_of_le P.L_pos.le,
    ← intervalIntegral.integral_of_le P.L_pos.le] at hcs
  have hL_eq :
      ∫ x in (0 : ℝ)..P.L, Real.sqrt (h t x) * (Real.sqrt (h t x) * v t x) =
        ∫ x in (0 : ℝ)..P.L, h t x * v t x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    have hxI : x ∈ Icc 0 P.L := uIcc_of_le P.L_pos.le ▸ hx
    rw [← mul_assoc, Real.mul_self_sqrt (hs.h_pos x hxI).le]
  have hR1_eq : ∫ x in (0 : ℝ)..P.L, Real.sqrt (h t x) ^ 2 = P.m := by
    rw [← hs.mass_eq]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    exact Real.sq_sqrt (hs.h_pos x (uIcc_of_le P.L_pos.le ▸ hx)).le
  have hR2_eq :
      ∫ x in (0 : ℝ)..P.L, (Real.sqrt (h t x) * v t x) ^ 2 =
        ∫ x in (0 : ℝ)..P.L, h t x * v t x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hs.h_pos x (uIcc_of_le P.L_pos.le ▸ hx)).le]
  rwa [hL_eq, hR1_eq, hR2_eq] at hcs

private lemma lemma5_intermediate_deriv {P : TankParameters} {ω k q δ r : ℝ}
    (hω : 0 < ω) (hδ : 0 < δ) (hr0 : 0 ≤ r) (hrR : r < P.radius δ)
    {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f)
    (hfb : ∀ s > 0, f s = P.feedbackLaw ω q k δ (h s) (v s) (ξ s) (w s))
    {t : ℝ} (ht : 0 < t) :
    ∃ V' : ℝ, HasDerivAt (fun s ↦ P.lyapV q k δ (ξ s) (w s) (h s) (v s)) V' t ∧
      V' ≤ -(3 * P.μ * P.g / 4) * (∫ x in (0 : ℝ)..P.L, deriv (h t) x ^ 2) -
        P.μ * δ * (∫ x in (0 : ℝ)..P.L, h t x * deriv (v t) x ^ 2) -
        P.μ * P.σ * (∫ x in (0 : ℝ)..P.L,
          iteratedDeriv 2 (h t) x ^ 2 / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ)) -
        q * (q * P.theta ω δ r - k) * (w t + k * ξ t) ^ 2 -
        q * k ^ 3 * ξ t ^ 2 +
        (P.μ * δ * Real.pi ^ 2 * P.boundQ1 δ r / (2 * P.L ^ 2 * P.Hmax)) *
          (∫ x in (0 : ℝ)..P.L, h t x * v t x ^ 2) := by
  have hd := sol.hasDerivAt_lyapV q k δ ht
  refine ⟨_, hd, ?_⟩
  have hs := sol.memS ht.le
  have hQ1_pos := P.boundQ1_pos_of_lt_radius hδ hr0 hrR
  have h_phi_eq :
      ∫ x in (0 : ℝ)..P.L, (h t x * v t x + P.μ * deriv (h t) x) =
        (∫ x in (0 : ℝ)..P.L, h t x * v t x) + P.μ * (h t P.L - h t 0) := by
    have hi1 : IntervalIntegrable (fun x ↦ h t x * v t x) volume 0 P.L :=
      (hs.h_cont.mul hs.v_cont).intervalIntegrable_of_Icc P.L_pos.le
    have hi2 : IntervalIntegrable (fun x ↦ P.μ * deriv (h t) x) volume 0 P.L :=
      hs.intervalIntegrable_deriv_h.const_mul P.μ
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      integral_deriv_h_eq_sub sol ht]
  set U := (δ + 1) * (∫ x in (0 : ℝ)..P.L, h t x * v t x) +
    P.μ * (h t P.L - h t 0) - q * (w t + k * ξ t)
  have hf_eq : f t = -ω * U := by
    rw [hfb t ht, P.feedbackLaw_def]
  have hV'_eq :
      δ * (-P.μ * (∫ x in (0 : ℝ)..P.L, h t x * deriv (v t) x ^ 2) +
          f t * (∫ x in (0 : ℝ)..P.L, h t x * v t x)) +
        (-P.μ * P.g * (∫ x in (0 : ℝ)..P.L, deriv (h t) x ^ 2) -
          P.μ * P.σ * (∫ x in (0 : ℝ)..P.L,
            iteratedDeriv 2 (h t) x ^ 2 / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ)) +
          f t * (∫ x in (0 : ℝ)..P.L, (h t x * v t x + P.μ * deriv (h t) x))) +
        q * k ^ 2 * ξ t * w t + q * (w t + k * ξ t) * (-f t + k * w t) =
      -P.μ * δ * (∫ x in (0 : ℝ)..P.L, h t x * deriv (v t) x ^ 2) -
        P.μ * P.g * (∫ x in (0 : ℝ)..P.L, deriv (h t) x ^ 2) -
        P.μ * P.σ * (∫ x in (0 : ℝ)..P.L,
          iteratedDeriv 2 (h t) x ^ 2 / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ)) -
        ω * U ^ 2 + q * k * (w t + k * ξ t) ^ 2 - q * k ^ 3 * ξ t ^ 2 := by
    rw [h_phi_eq, hf_eq]
    dsimp only [U]
    ring
  rw [hV'_eq]
  set c₁ := 1 / ω
  set c₂ := 2 * P.L ^ 2 * P.m * P.Hmax * (δ + 1) ^ 2 /
    (P.μ * δ * Real.pi ^ 2 * P.boundQ1 δ r)
  set c₃ := 4 * P.L * P.μ / P.g
  have hpi := Real.pi_pos
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by
    have := P.L_pos; have := P.m_pos; have := P.Hmax_pos; have := P.mu_pos
    positivity
  have hc₃ : 0 < c₃ := by have := P.L_pos; have := P.mu_pos; have := P.g_pos; positivity
  have hsum_c : c₁ + c₂ + c₃ = 1 / P.theta ω δ r := by
    rw [P.theta_def]
    dsimp only [c₁, c₂, c₃]
    have hden : P.g * P.μ * δ * Real.pi ^ 2 * P.boundQ1 δ r +
        2 * ω * P.L * (P.m * P.g * P.L * P.Hmax * (δ + 1) ^ 2 +
          2 * P.μ ^ 2 * δ * Real.pi ^ 2 * P.boundQ1 δ r) ≠ 0 := by
      have := P.g_pos; have := P.mu_pos; have := P.L_pos; have := P.m_pos; have := P.Hmax_pos
      positivity
    field_simp [hω.ne', P.g_pos.ne', P.mu_pos.ne', hδ.ne', hpi.ne', hQ1_pos.ne', hden]
    ring
  have hcs3 := three_term_cauchy_schwarz hc₁ hc₂ hc₃ (-U)
    ((δ + 1) * (∫ x in (0 : ℝ)..P.L, h t x * v t x)) (P.μ * (h t P.L - h t 0))
  have h_sum_x : -U + (δ + 1) * (∫ x in (0 : ℝ)..P.L, h t x * v t x) +
      P.μ * (h t P.L - h t 0) = q * (w t + k * ξ t) := by
    dsimp only [U]
    ring
  rw [h_sum_x, hsum_c] at hcs3
  have hθ_pos := P.theta_pos hω hδ hQ1_pos
  have h_theta_mul := mul_le_mul_of_nonneg_left hcs3 hθ_pos.le
  rw [← mul_assoc, mul_one_div_cancel hθ_pos.ne', one_mul] at h_theta_mul
  have ht1 : (-U) ^ 2 / c₁ = ω * U ^ 2 := by
    dsimp only [c₁]
    field_simp [hω.ne']
  have ht2 : ((δ + 1) * (∫ x in (0 : ℝ)..P.L, h t x * v t x)) ^ 2 / c₂ ≤
      (P.μ * δ * Real.pi ^ 2 * P.boundQ1 δ r / (2 * P.L ^ 2 * P.Hmax)) *
        (∫ x in (0 : ℝ)..P.L, h t x * v t x ^ 2) := by
    have hsq := sq_integral_h_mul_v_le sol ht
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (δ + 1))
    have hmul_c := div_le_div_of_nonneg_right hmul hc₂.le
    rw [mul_pow]
    refine hmul_c.trans_eq ?_
    dsimp only [c₂]
    field_simp [P.L_pos.ne', P.m_pos.ne', P.Hmax_pos.ne', (by linarith : δ + 1 ≠ 0),
      P.mu_pos.ne', hδ.ne', hpi.ne', hQ1_pos.ne']
  have ht3 : (P.μ * (h t P.L - h t 0)) ^ 2 / c₃ ≤
      (P.μ * P.g / 4) * (∫ x in (0 : ℝ)..P.L, deriv (h t) x ^ 2) := by
    have hsq := sq_sub_bc_le sol ht
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg P.μ)
    have hmul_c := div_le_div_of_nonneg_right hmul hc₃.le
    rw [mul_pow]
    refine hmul_c.trans_eq ?_
    dsimp only [c₃]
    field_simp [P.L_pos.ne', P.mu_pos.ne', P.g_pos.ne']
  have hθ_q : P.theta ω δ r * (q * (w t + k * ξ t)) ^ 2 =
      q ^ 2 * P.theta ω δ r * (w t + k * ξ t) ^ 2 := by ring
  rw [hθ_q, ht1] at h_theta_mul
  have h_ωU2 : q ^ 2 * P.theta ω δ r * (w t + k * ξ t) ^ 2 ≤
      ω * U ^ 2 +
        (P.μ * δ * Real.pi ^ 2 * P.boundQ1 δ r / (2 * P.L ^ 2 * P.Hmax)) *
          (∫ x in (0 : ℝ)..P.L, h t x * v t x ^ 2) +
        (P.μ * P.g / 4) * (∫ x in (0 : ℝ)..P.L, deriv (h t) x ^ 2) := by
    linarith [h_theta_mul, ht2, ht3]
  have hk_neg : -q * (q * P.theta ω δ r - k) * (w t + k * ξ t) ^ 2 =
      -q ^ 2 * P.theta ω δ r * (w t + k * ξ t) ^ 2 + q * k * (w t + k * ξ t) ^ 2 := by ring
  linarith [h_ωU2, hk_neg]

/-- **Lemma 5 (`lemma5`, `(41)`)**: Along any closed-loop classical solution with feedback `(34)`
at a time `t > 0` where `V(t) < R`, we have the dissipation inequality `(41)`. Generalizes
`main.tex` Lemma 5 by allowing arbitrary `k : ℝ`. -/
theorem lemma5_lyapV_deriv_le {P : TankParameters} {ω k q δ r : ℝ}
    (hω : 0 < ω) (hq : 0 < q) (hδ : 0 < δ)
    (hr0 : 0 ≤ r) (hrR : r < P.radius δ)
    {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f)
    (hfb : ∀ s > 0, f s = P.feedbackLaw ω q k δ (h s) (v s) (ξ s) (w s))
    {t : ℝ} (ht : 0 < t)
    (hV : P.lyapV q k δ (ξ t) (w t) (h t) (v t) < P.radius δ) :
    ∃ V' : ℝ, HasDerivAt (fun s ↦ P.lyapV q k δ (ξ s) (w s) (h s) (v s)) V' t ∧
      V' ≤ -(3 * P.μ * P.g / 4) * (∫ x in (0 : ℝ)..P.L, deriv (h t) x ^ 2) -
        q * k ^ 3 * ξ t ^ 2 -
        (P.μ * δ / (2 * P.Hmax)) *
          (2 * P.Hmax - P.boundQ1 δ r *
            (P.boundQ2 δ (P.lyapV q k δ (ξ t) (w t) (h t) (v t)) /
              P.boundQ1 δ (P.lyapV q k δ (ξ t) (w t) (h t) (v t)))) *
          (∫ x in (0 : ℝ)..P.L, h t x * deriv (v t) x ^ 2) -
        P.μ * P.σ * (∫ x in (0 : ℝ)..P.L,
          iteratedDeriv 2 (h t) x ^ 2 / (1 + deriv (h t) x ^ 2) ^ (3 / 2 : ℝ)) -
        q * (q * P.theta ω δ r - k) * (w t + k * ξ t) ^ 2 := by
  obtain ⟨V', hd, hbd⟩ := lemma5_intermediate_deriv hω hδ hr0 hrR sol hfb ht
  refine ⟨V', hd, ?_⟩
  have hs := sol.memS ht.le
  set V := P.lyapV q k δ (ξ t) (w t) (h t) (v t)
  have hV_nn : 0 ≤ V := P.lyapV_nonneg hq.le hδ.le hs
  have hQ1V_pos := P.boundQ1_pos_of_lt_radius hδ hV_nn hV
  have hQ2V_pos := P.boundQ2_pos_of_lt_radius hδ hV_nn hV
  have hi_v := hs.intervalIntegrable_h_mul_v_sq
  have hi_v2 : IntervalIntegrable (fun x ↦ v t x ^ 2) volume 0 P.L :=
    (hs.v_cont.pow 2).intervalIntegrable_of_Icc P.L_pos.le
  have hi_hdv2 := sol.intervalIntegrable_h_mul_deriv_v_sq ht
  have hi_dv2 : IntervalIntegrable (fun x ↦ deriv (v t) x ^ 2) volume 0 P.L := by
    obtain ⟨uv, huv, -⟩ := TauCeti.W1p.exists_of_contDiffOn_Icc P.L_pos (sol.v_slice_contDiffOn ht)
    exact (TauCeti.W1p.intervalIntegrable_deriv_sq_of_continuousOn P.L_pos uv hs.v_cont huv).1
  have h_hv2_le :
      ∫ x in (0 : ℝ)..P.L, h t x * v t x ^ 2 ≤
        P.boundQ2 δ V * ∫ x in (0 : ℝ)..P.L, v t x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on P.L_pos.le hi_v (hi_v2.const_mul _) fun x hxI ↦ ?_
    exact mul_le_mul_of_nonneg_right (P.lemma1_bounds (k := k) hq.le hδ hs hxI).2 (sq_nonneg _)
  have h_wirt :
      ∫ x in (0 : ℝ)..P.L, v t x ^ 2 ≤
        (P.L / Real.pi) ^ 2 * ∫ x in (0 : ℝ)..P.L, deriv (v t) x ^ 2 := by
    simpa only [sub_zero] using
      TauCeti.integral_sq_le_wirtinger_of_contDiffOn P.L_pos (sol.v_slice_contDiffOn ht)
        (sol.v_bc_left t ht.le) (sol.v_bc_right t ht.le)
  have h_dv2_le :
      ∫ x in (0 : ℝ)..P.L, deriv (v t) x ^ 2 ≤
        (P.boundQ1 δ V)⁻¹ * ∫ x in (0 : ℝ)..P.L, h t x * deriv (v t) x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on P.L_pos.le hi_dv2 (hi_hdv2.const_mul _)
      fun x hxI ↦ ?_
    have hlo := (P.lemma1_bounds (k := k) hq.le hδ hs hxI).1
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hlo (sq_nonneg (deriv (v t) x))) (inv_nonneg.2 hQ1V_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hQ1V_pos.ne', one_mul] at hmul
  have h_hv2_chain :
      ∫ x in (0 : ℝ)..P.L, h t x * v t x ^ 2 ≤
        ((P.L ^ 2 / Real.pi ^ 2) * (P.boundQ2 δ V / P.boundQ1 δ V)) *
          ∫ x in (0 : ℝ)..P.L, h t x * deriv (v t) x ^ 2 := by
    calc ∫ x in (0 : ℝ)..P.L, h t x * v t x ^ 2
        ≤ P.boundQ2 δ V * ∫ x in (0 : ℝ)..P.L, v t x ^ 2 := h_hv2_le
      _ ≤ P.boundQ2 δ V * ((P.L / Real.pi) ^ 2 * ∫ x in (0 : ℝ)..P.L, deriv (v t) x ^ 2) :=
          mul_le_mul_of_nonneg_left h_wirt hQ2V_pos.le
      _ ≤ P.boundQ2 δ V * ((P.L / Real.pi) ^ 2 *
            ((P.boundQ1 δ V)⁻¹ * ∫ x in (0 : ℝ)..P.L, h t x * deriv (v t) x ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_dv2_le (by positivity))
            hQ2V_pos.le
      _ = ((P.L ^ 2 / Real.pi ^ 2) * (P.boundQ2 δ V / P.boundQ1 δ V)) *
            ∫ x in (0 : ℝ)..P.L, h t x * deriv (v t) x ^ 2 := by ring
  have hQ1r_pos := P.boundQ1_pos_of_lt_radius hδ hr0 hrR
  have h_coef_nn : 0 ≤ P.μ * δ * Real.pi ^ 2 * P.boundQ1 δ r / (2 * P.L ^ 2 * P.Hmax) := by
    have := P.mu_pos; have := P.L_pos; have := P.Hmax_pos; positivity
  have h_hv2_mul := mul_le_mul_of_nonneg_left h_hv2_chain h_coef_nn
  have h_coef_eq :
      (P.μ * δ * Real.pi ^ 2 * P.boundQ1 δ r / (2 * P.L ^ 2 * P.Hmax)) *
          ((P.L ^ 2 / Real.pi ^ 2) * (P.boundQ2 δ V / P.boundQ1 δ V)) =
        (P.μ * δ / (2 * P.Hmax)) * (P.boundQ1 δ r * (P.boundQ2 δ V / P.boundQ1 δ V)) := by
    field_simp [P.L_pos.ne', Real.pi_ne_zero, P.Hmax_pos.ne']
  rw [← mul_assoc, h_coef_eq] at h_hv2_mul
  have h_alg :
      -(P.μ * δ * (∫ x in (0 : ℝ)..P.L, h t x * deriv (v t) x ^ 2)) +
          (P.μ * δ / (2 * P.Hmax)) * (P.boundQ1 δ r * (P.boundQ2 δ V / P.boundQ1 δ V)) *
            (∫ x in (0 : ℝ)..P.L, h t x * deriv (v t) x ^ 2) =
        -((P.μ * δ / (2 * P.Hmax)) *
            (2 * P.Hmax - P.boundQ1 δ r * (P.boundQ2 δ V / P.boundQ1 δ V)) *
            (∫ x in (0 : ℝ)..P.L, h t x * deriv (v t) x ^ 2)) := by
    field_simp [P.Hmax_pos.ne']
    ring
  linarith [hbd, h_hv2_mul, h_alg]

/-- Decay rate constant `β(r)` defined in `(75)` of Theorem 1. -/
def theorem1Beta (P : TankParameters) (ω q k δ r : ℝ) : ℝ :=
  min (3 * P.μ * P.g / 4)
    (min (P.μ * δ * (2 * P.Hmax - P.boundQ2 δ r) / (2 * P.Hmax))
      (min (q * k ^ 3) (min (q * (q * P.theta ω δ r - k)) (P.μ * P.σ))))

/-- Unfolding identity for `TankParameters.theorem1Beta`. -/
theorem theorem1Beta_def (P : TankParameters) (ω q k δ r : ℝ) :
    P.theorem1Beta ω q k δ r =
      min (3 * P.μ * P.g / 4)
        (min (P.μ * δ * (2 * P.Hmax - P.boundQ2 δ r) / (2 * P.Hmax))
          (min (q * k ^ 3) (min (q * (q * P.theta ω δ r - k)) (P.μ * P.σ)))) := rfl

/-- Strict positivity of `P.theorem1Beta ω q k δ r` under Theorem 1 hypotheses. -/
theorem theorem1Beta_pos {P : TankParameters} {ω k q δ r : ℝ}
    (hk : 0 < k) (hq : 0 < q) (hδ : 0 < δ)
    (hr0 : 0 ≤ r) (hrR : r < P.radius δ) (hgain : k < q * P.theta ω δ r) :
    0 < P.theorem1Beta ω q k δ r := by
  rw [P.theorem1Beta_def]
  have hQ2_lt := P.boundQ2_lt_Hmax_of_lt_radius hδ hr0 hrR
  have h2H : 0 < 2 * P.Hmax - P.boundQ2 δ r := by linarith [P.Hmax_pos]
  have h1 : 0 < 3 * P.μ * P.g / 4 := by have := P.mu_pos; have := P.g_pos; positivity
  have h2 : 0 < P.μ * δ * (2 * P.Hmax - P.boundQ2 δ r) / (2 * P.Hmax) := by
    have := P.mu_pos; have := P.Hmax_pos; positivity
  have h3 : 0 < q * k ^ 3 := by positivity
  have h4 : 0 < q * (q * P.theta ω δ r - k) := mul_pos hq (sub_pos.2 hgain)
  have h5 : 0 < P.μ * P.σ := mul_pos P.mu_pos P.sigma_pos
  exact lt_min h1 (lt_min h2 (lt_min h3 (lt_min h4 h5)))

private lemma exists_rBar_in_Ioo {P : TankParameters} {δ r : ℝ} (hδ : 0 < δ)
    (hr0 : 0 ≤ r) (hrR : r < P.radius δ) :
    ∃ rBar : ℝ, r < rBar ∧ rBar < P.radius δ ∧ 0 < P.boundQ1 δ rBar ∧
      P.boundQ2 δ rBar / P.boundQ1 δ rBar < 2 * P.Hmax / P.boundQ1 δ r := by
  have hQ1_r := P.boundQ1_pos_of_lt_radius hδ hr0 hrR
  have hQ2_lt := P.boundQ2_lt_Hmax_of_lt_radius hδ hr0 hrR
  have hlt_r : P.boundQ2 δ r / P.boundQ1 δ r < 2 * P.Hmax / P.boundQ1 δ r :=
    div_lt_div_of_pos_right (by linarith [P.Hmax_pos]) hQ1_r
  have hcont_div : ContinuousAt (fun s ↦ P.boundQ2 δ s / P.boundQ1 δ s) r :=
    (P.boundQ2_continuous δ).continuousAt.div (P.boundQ1_continuous δ).continuousAt hQ1_r.ne'
  have hev1 : ∀ᶠ s in 𝓝 r, P.boundQ2 δ s / P.boundQ1 δ s < 2 * P.Hmax / P.boundQ1 δ r :=
    hcont_div.eventually (Iio_mem_nhds hlt_r)
  have hev2 : ∀ᶠ s in 𝓝 r, 0 < P.boundQ1 δ s :=
    (P.boundQ1_continuous δ).continuousAt.eventually (Ioi_mem_nhds hQ1_r)
  have hev3 : ∀ᶠ s in 𝓝 r, s < P.radius δ := Iio_mem_nhds hrR
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ((hev1.and hev2).and hev3)
  let rBar := r + ε / 2
  have hdist : dist rBar r < ε := by
    rw [Real.dist_eq, show rBar - r = ε / 2 by ring, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨⟨h_div, h_q1⟩, h_R⟩ := hball hdist
  exact ⟨rBar, by dsimp only [rBar]; linarith, h_R, h_q1, h_div⟩

private lemma lyapV_le_of_theorem1 {P : TankParameters} {ω k q δ r : ℝ}
    (hω : 0 < ω) (hk : 0 < k) (hq : 0 < q) (hδ : 0 < δ)
    (hr0 : 0 ≤ r) (hrR : r < P.radius δ) (hgain : k < q * P.theta ω δ r)
    {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f)
    (hfb : ∀ s > 0, f s = P.feedbackLaw ω q k δ (h s) (v s) (ξ s) (w s))
    (hinit : P.MemXV q k δ r (ξ 0) (w 0) (h 0) (v 0)) :
    ∀ t ≥ 0, P.lyapV q k δ (ξ t) (w t) (h t) (v t) ≤ r := by
  let V : ℝ → ℝ := fun s ↦ P.lyapV q k δ (ξ s) (w s) (h s) (v s)
  have hV_cont : ContinuousOn V (Ici 0) := sol.continuousOn_lyapV q k δ
  have hV0 : V 0 ≤ r := memXV_lyapV_le hinit
  obtain ⟨rBar, hr_rBar, hrBar_R, hQ1_rBar, hdiv_rBar⟩ := exists_rBar_in_Ioo hδ hr0 hrR
  have hQ1_r := P.boundQ1_pos_of_lt_radius hδ hr0 hrR
  have hQ2_rBar := P.boundQ2_pos_of_lt_radius hδ (hr0.trans hr_rBar.le) hrBar_R
  have himp : ∀ s > 0, V s ≤ rBar →
      ∃ V', HasDerivAt V V' s ∧ V' ≤ 0 := by
    intro s hs_pos hVs_le
    have hVs_R : V s < P.radius δ := hVs_le.trans_lt hrBar_R
    obtain ⟨V', hd, hbd⟩ := lemma5_lyapV_deriv_le hω hq hδ hr0 hrR sol hfb hs_pos hVs_R
    refine ⟨V', hd, ?_⟩
    have hVs_nn : 0 ≤ V s := P.lyapV_nonneg hq.le hδ.le (sol.memS hs_pos.le)
    have hQ1_mono : P.boundQ1 δ rBar ≤ P.boundQ1 δ (V s) :=
      P.boundQ1_antitoneOn hδ hVs_nn (hr0.trans hr_rBar.le) hVs_le
    have hQ2_mono : P.boundQ2 δ (V s) ≤ P.boundQ2 δ rBar :=
      P.boundQ2_monotoneOn hδ hVs_nn (hr0.trans hr_rBar.le) hVs_le
    have hdiv_le : P.boundQ2 δ (V s) / P.boundQ1 δ (V s) ≤
        P.boundQ2 δ rBar / P.boundQ1 δ rBar :=
      div_le_div₀ hQ2_rBar.le hQ2_mono hQ1_rBar hQ1_mono
    have h2H_pos : 0 ≤ 2 * P.Hmax - P.boundQ1 δ r * (P.boundQ2 δ (V s) / P.boundQ1 δ (V s)) := by
      have h1 : P.boundQ1 δ r * (P.boundQ2 δ (V s) / P.boundQ1 δ (V s)) ≤
          P.boundQ1 δ r * (P.boundQ2 δ rBar / P.boundQ1 δ rBar) :=
        mul_le_mul_of_nonneg_left hdiv_le hQ1_r.le
      have h2 : P.boundQ1 δ r * (P.boundQ2 δ rBar / P.boundQ1 δ rBar) < 2 * P.Hmax := by
        have hm := mul_lt_mul_of_pos_left hdiv_rBar hQ1_r
        rwa [mul_div_cancel₀ _ hQ1_r.ne'] at hm
      linarith
    have hnn_dh : 0 ≤ ∫ x in (0 : ℝ)..P.L, deriv (h s) x ^ 2 :=
      intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ sq_nonneg _
    have hnn_dv : 0 ≤ ∫ x in (0 : ℝ)..P.L, h s x * deriv (v s) x ^ 2 :=
      intervalIntegral.integral_nonneg P.L_pos.le fun x hxI ↦
        mul_nonneg (sol.h_pos s hs_pos.le x hxI).le (sq_nonneg _)
    have hnn_d2h : 0 ≤ ∫ x in (0 : ℝ)..P.L,
        iteratedDeriv 2 (h s) x ^ 2 / (1 + deriv (h s) x ^ 2) ^ (3 / 2 : ℝ) :=
      intervalIntegral.integral_nonneg P.L_pos.le fun x _ ↦
        div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
    have ht1 : 0 ≤ (3 * P.μ * P.g / 4) * (∫ x in (0 : ℝ)..P.L, deriv (h s) x ^ 2) := by
      have := P.mu_pos; have := P.g_pos; positivity
    have ht2 : 0 ≤ q * k ^ 3 * ξ s ^ 2 := by positivity
    have ht3 : 0 ≤ (P.μ * δ / (2 * P.Hmax)) *
        (2 * P.Hmax - P.boundQ1 δ r * (P.boundQ2 δ (V s) / P.boundQ1 δ (V s))) *
        (∫ x in (0 : ℝ)..P.L, h s x * deriv (v s) x ^ 2) := by
      have := P.mu_pos; have := P.Hmax_pos; positivity
    have ht4 : 0 ≤ P.μ * P.σ * (∫ x in (0 : ℝ)..P.L,
        iteratedDeriv 2 (h s) x ^ 2 / (1 + deriv (h s) x ^ 2) ^ (3 / 2 : ℝ)) := by
      have := P.mu_pos; have := P.sigma_pos; positivity
    have ht5 : 0 ≤ q * (q * P.theta ω δ r - k) * (w s + k * ξ s) ^ 2 :=
      mul_nonneg (mul_nonneg hq.le (sub_nonneg.2 hgain.le)) (sq_nonneg _)
    linarith [hbd, ht1, ht2, ht3, ht4, ht5]
  have hle_rBar : ∀ t ≥ 0, V t < rBar := by
    intro t ht
    by_contra hge
    push Not at hge
    let B : Set ℝ := {s ∈ Icc 0 t | rBar ≤ V s}
    have hB_ne : B.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hge⟩
    have hB_bdd : BddBelow B := ⟨0, fun s hs ↦ hs.1.1⟩
    let tStar := sInf B
    have hB_closed : IsClosed {s ∈ Icc 0 t | rBar ≤ V s} := by
      have hcont_t : ContinuousOn V (Icc 0 t) := hV_cont.mono Icc_subset_Ici_self
      exact hcont_t.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have htStar_mem : tStar ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
    have htStar_pos : 0 < tStar := by
      rcases eq_or_lt_of_le htStar_mem.1.1 with h0 | hpos
      · exfalso
        have h0_mem : 0 ∈ B := h0 ▸ htStar_mem
        linarith [hV0, hr_rBar, h0_mem.2]
      · exact hpos
    have hV_sub : ∀ s ∈ Ioo 0 tStar, V s < rBar := by
      intro s hs
      by_contra hnot
      push Not at hnot
      have hsB : s ∈ B := ⟨⟨hs.1.le, hs.2.le.trans htStar_mem.1.2⟩, hnot⟩
      exact (csInf_le hB_bdd hsB).not_gt hs.2
    have hanti : AntitoneOn V (Icc 0 tStar) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 tStar)
        (hV_cont.mono Icc_subset_Ici_self) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        exact (himp s hs.1 (hV_sub s hs).le).choose_spec.1.differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        obtain ⟨V', hd, hle⟩ := himp s hs.1 (hV_sub s hs).le
        rwa [hd.deriv]
    have hle := hanti (left_mem_Icc.2 htStar_pos.le) (right_mem_Icc.2 htStar_pos.le) htStar_pos.le
    linarith [hle, hV0, hr_rBar, htStar_mem.2]
  have hanti_all : AntitoneOn V (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hV_cont ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      exact (himp s hs (hle_rBar s hs.le).le).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      obtain ⟨V', hd, hle⟩ := himp s hs (hle_rBar s hs.le).le
      rwa [hd.deriv]
  intro t ht
  exact (hanti_all Set.self_mem_Ici ht ht).trans hV0

private lemma theorem1_deriv_le_neg_beta_div_lambda {P : TankParameters} {ω k q δ r : ℝ}
    (hω : 0 < ω) (hk : 0 < k) (hq : 0 < q) (hδ : 0 < δ)
    (hr0 : 0 ≤ r) (hrR : r < P.radius δ) (hgain : k < q * P.theta ω δ r)
    {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (sol : P.IsTankClassicalSolution ξ w h v f)
    (hfb : ∀ s > 0, f s = P.feedbackLaw ω q k δ (h s) (v s) (ξ s) (w s))
    (hV_le : ∀ s ≥ 0, P.lyapV q k δ (ξ s) (w s) (h s) (v s) ≤ r) :
    ∀ s > 0, ∃ V' : ℝ,
      HasDerivAt (fun t ↦ P.lyapV q k δ (ξ t) (w t) (h t) (v t)) V' s ∧
        V' ≤ -(P.theorem1Beta ω q k δ r / P.lemma3Lambda q k δ r) *
          P.lyapV q k δ (ξ s) (w s) (h s) (v s) := by
  intro s hs_pos
  set V := fun t ↦ P.lyapV q k δ (ξ t) (w t) (h t) (v t)
  set Λr := P.lemma3Lambda q k δ r
  set βr := P.theorem1Beta ω q k δ r
  have hβr_pos : 0 < βr := P.theorem1Beta_pos hk hq hδ hr0 hrR hgain
  have hVs_r : V s ≤ r := hV_le s hs_pos.le
  have hVs_nn : 0 ≤ V s := P.lyapV_nonneg hq.le hδ.le (sol.memS hs_pos.le)
  have hVs_R : V s < P.radius δ := hVs_r.trans_lt hrR
  obtain ⟨V', hd, hbd⟩ := lemma5_lyapV_deriv_le hω hq hδ hr0 hrR sol hfb hs_pos hVs_R
  refine ⟨V', hd, ?_⟩
  have hQ1_pos_r := P.boundQ1_pos_of_lt_radius hδ hr0 hrR
  have hQ2_pos_r := P.boundQ2_pos_of_lt_radius hδ hr0 hrR
  have hQ1_mono : P.boundQ1 δ r ≤ P.boundQ1 δ (V s) :=
    P.boundQ1_antitoneOn hδ hVs_nn hr0 hVs_r
  have hQ2_mono : P.boundQ2 δ (V s) ≤ P.boundQ2 δ r :=
    P.boundQ2_monotoneOn hδ hVs_nn hr0 hVs_r
  have hdiv_le : P.boundQ2 δ (V s) / P.boundQ1 δ (V s) ≤ P.boundQ2 δ r / P.boundQ1 δ r :=
    div_le_div₀ hQ2_pos_r.le hQ2_mono hQ1_pos_r hQ1_mono
  have hgap_le : 2 * P.Hmax - P.boundQ2 δ r ≤
      2 * P.Hmax - P.boundQ1 δ r * (P.boundQ2 δ (V s) / P.boundQ1 δ (V s)) := by
    have hm := mul_le_mul_of_nonneg_left hdiv_le hQ1_pos_r.le
    rw [mul_div_cancel₀ _ hQ1_pos_r.ne'] at hm
    linarith
  have hβ_def := P.theorem1Beta_def ω q k δ r
  have hc1 : βr ≤ 3 * P.μ * P.g / 4 := by dsimp only [βr]; rw [hβ_def]; exact min_le_left _ _
  have hc2 : βr ≤ P.μ * δ * (2 * P.Hmax - P.boundQ2 δ r) / (2 * P.Hmax) := by
    dsimp only [βr]; rw [hβ_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hc3 : βr ≤ q * k ^ 3 := by
    dsimp only [βr]; rw [hβ_def]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hc4 : βr ≤ q * (q * P.theta ω δ r - k) := by
    dsimp only [βr]; rw [hβ_def]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hc5 : βr ≤ P.μ * P.σ := by
    dsimp only [βr]; rw [hβ_def]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hnn_dh : 0 ≤ ∫ x in (0 : ℝ)..P.L, deriv (h s) x ^ 2 :=
    intervalIntegral.integral_nonneg P.L_pos.le fun _ _ ↦ sq_nonneg _
  have hnn_dv : 0 ≤ ∫ x in (0 : ℝ)..P.L, h s x * deriv (v s) x ^ 2 :=
    intervalIntegral.integral_nonneg P.L_pos.le fun x hxI ↦
      mul_nonneg (sol.h_pos s hs_pos.le x hxI).le (sq_nonneg _)
  have hnn_d2h : 0 ≤ ∫ x in (0 : ℝ)..P.L,
      iteratedDeriv 2 (h s) x ^ 2 / (1 + deriv (h s) x ^ 2) ^ (3 / 2 : ℝ) :=
    intervalIntegral.integral_nonneg P.L_pos.le fun x _ ↦
      div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have h_vcoef : βr ≤ P.μ * δ / (2 * P.Hmax) *
      (2 * P.Hmax - P.boundQ1 δ r * (P.boundQ2 δ (V s) / P.boundQ1 δ (V s))) := by
    have hc_nn : 0 ≤ P.μ * δ / (2 * P.Hmax) := by
      have := P.mu_pos; have := P.Hmax_pos; positivity
    have hm := mul_le_mul_of_nonneg_left hgap_le hc_nn
    refine hc2.trans ?_
    linarith [hm, show P.μ * δ * (2 * P.Hmax - P.boundQ2 δ r) / (2 * P.Hmax) =
      P.μ * δ / (2 * P.Hmax) * (2 * P.Hmax - P.boundQ2 δ r) by ring]
  have h_sum_bd :
      V' ≤ -βr * ((∫ x in (0 : ℝ)..P.L, deriv (h s) x ^ 2) +
        (∫ x in (0 : ℝ)..P.L,
          iteratedDeriv 2 (h s) x ^ 2 / (1 + deriv (h s) x ^ 2) ^ (3 / 2 : ℝ)) +
        (∫ x in (0 : ℝ)..P.L, h s x * deriv (v s) x ^ 2) +
        ξ s ^ 2 + (w s + k * ξ s) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right hc1 hnn_dh
    have h2 := mul_le_mul_of_nonneg_right h_vcoef hnn_dv
    have h3 := mul_le_mul_of_nonneg_right hc3 (sq_nonneg (ξ s))
    have h4 := mul_le_mul_of_nonneg_right hc4 (sq_nonneg (w s + k * ξ s))
    have h5 := mul_le_mul_of_nonneg_right hc5 hnn_d2h
    linarith [hbd, h1, h2, h3, h4, h5]
  obtain ⟨uv, huv, -⟩ :=
    TauCeti.W1p.exists_of_contDiffOn_Icc P.L_pos (sol.v_slice_contDiffOn hs_pos)
  have hXs := P.memX_of_lt_radius hq.le hδ (sol.memS hs_pos.le) hVs_R
  have hlem3 := P.lemma3_dissipation_bound hq hδ hXs ⟨uv, huv⟩ hVs_R
  have hΛ_mono : P.lemma3Lambda q k δ (V s) ≤ Λr :=
    P.lemma3Lambda_monotoneOn hδ ⟨hVs_nn, hVs_R⟩ ⟨hr0, hrR⟩ hVs_r
  have hΛ_s_pos : 0 < P.lemma3Lambda q k δ (V s) := P.lemma3Lambda_pos hq
  have hVs_div : V s / Λr ≤ V s / P.lemma3Lambda q k δ (V s) :=
    div_le_div_of_nonneg_left hVs_nn hΛ_s_pos hΛ_mono
  have h_fin := hVs_div.trans hlem3
  have hmul := mul_le_mul_of_nonneg_left h_fin hβr_pos.le
  refine h_sum_bd.trans ?_
  linarith [hmul, show βr * (V s / Λr) = (βr / Λr) * V s by ring]

/-- **Theorem 1 (`theorem1`, `(35)`)**: Let arbitrary constants `ω, k, q, δ > 0`, `r ∈ [0, R)`,
and `k < q θ(r)` be given. Then there exist constants `M, λ > 0` such that every classical solution
of the closed-loop system `(6)–(9), (10), (12), (34)` starting in `X_V(r)` stays in `X_V(r)`
for all `t ≥ 0` and converges exponentially in `X` to `(0, 0, h* χ_{[0, L]}, 0)`:
`‖(ξ(t), w(t), h[t] - h* χ_{[0, L]}, v[t])‖_X` is bounded by
`M exp(-λ t) ‖(ξ(0), w(0), h[0] - h* χ_{[0, L]}, v[0])‖_X`. -/
theorem theorem1_stabilization {P : TankParameters} {ω k q δ r : ℝ}
    (hω : 0 < ω) (hk : 0 < k) (hq : 0 < q) (hδ : 0 < δ)
    (hr0 : 0 ≤ r) (hrR : r < P.radius δ) (hgain : k < q * P.theta ω δ r) :
    ∃ M > 0, ∃ lam > 0,
      ∀ {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ},
        P.IsTankClassicalSolution ξ w h v f →
        (∀ t > 0, f t = P.feedbackLaw ω q k δ (h t) (v t) (ξ t) (w t)) →
        P.MemXV q k δ r (ξ 0) (w 0) (h 0) (v 0) →
        ∀ t ≥ 0,
          P.MemXV q k δ r (ξ t) (w t) (h t) (v t) ∧
            tankNormX P.L (ξ t) (w t) (fun x ↦ h t x - P.hEq x) (v t) ≤
              M * Real.exp (-lam * t) *
                tankNormX P.L (ξ 0) (w 0) (fun x ↦ h 0 x - P.hEq x) (v 0) := by
  let G1 := P.lemma4G1 q k δ r
  let G2 := P.lemma4G2 q k δ r
  let Λr := P.lemma3Lambda q k δ r
  let βr := P.theorem1Beta ω q k δ r
  have hG1_pos : 0 < G1 := P.lemma4G1_pos hq hk hδ hr0 hrR
  have hG2_pos : 0 < G2 := P.lemma4G2_pos hq
  have hΛr_pos : 0 < Λr := P.lemma3Lambda_pos hq
  have hβr_pos : 0 < βr := P.theorem1Beta_pos hk hq hδ hr0 hrR hgain
  let M := Real.sqrt (G1 * G2)
  let lam := βr / (2 * Λr)
  have hM_pos : 0 < M := Real.sqrt_pos.2 (mul_pos hG1_pos hG2_pos)
  have hlam_pos : 0 < lam := by positivity
  refine ⟨M, hM_pos, lam, hlam_pos, fun {ξ w h v f} sol hfb hinit t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ P.lyapV q k δ (ξ s) (w s) (h s) (v s)
  have hV_le : ∀ s ≥ 0, V s ≤ r := lyapV_le_of_theorem1 hω hk hq hδ hr0 hrR hgain sol hfb hinit
  have hxv_t : P.MemXV q k δ r (ξ t) (w t) (h t) (v t) := ⟨sol.memS ht, hV_le t ht⟩
  refine ⟨hxv_t, ?_⟩
  have hV_deriv :=
    theorem1_deriv_le_neg_beta_div_lambda hω hk hq hδ hr0 hrR hgain sol hfb hV_le
  have hV_exp : V t ≤ V 0 * Real.exp (-(βr / Λr) * t) := by
    have hcont_t : ContinuousOn V (Icc 0 t) :=
      (sol.continuousOn_lyapV q k δ).mono Icc_subset_Ici_self
    have hode := TauCeti.le_mul_exp_integral_of_deriv_le_mul (a := 0) (b := t) ht
      (f := V) (f' := deriv V) (q := fun _ ↦ -(βr / Λr)) hcont_t continuousOn_const
      intervalIntegrable_const
      (fun s hs ↦ (hV_deriv s hs.1).choose_spec.1.differentiableAt.hasDerivAt)
      (fun s hs ↦ by
        obtain ⟨V', hd, hbd⟩ := hV_deriv s hs.1
        rwa [hd.deriv])
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hode
    simpa only [mul_comm t (-(βr / Λr))] using hode
  have hXt : P.MemX (ξ t) (w t) (h t) (v t) := P.memX_of_memXV hq.le hδ hrR hxv_t
  have hX0 : P.MemX (ξ 0) (w 0) (h 0) (v 0) := P.memX_of_memXV hq.le hδ hrR hinit
  have hVt_R : V t < P.radius δ := (hV_le t ht).trans_lt hrR
  have hV0_R : V 0 < P.radius δ := (memXV_lyapV_le hinit).trans_lt hrR
  have hVt_nn : 0 ≤ V t := P.lyapV_nonneg hq.le hδ.le (sol.memS ht)
  have hV0_nn : 0 ≤ V 0 := P.lyapV_nonneg hq.le hδ.le (sol.memS Set.self_mem_Ici)
  have hG1_mono : P.lemma4G1 q k δ (V t) ≤ G1 :=
    P.lemma4G1_monotoneOn hδ ⟨hVt_nn, hVt_R⟩ ⟨hr0, hrR⟩ (hV_le t ht)
  have hG2_mono : P.lemma4G2 q k δ (V 0) ≤ G2 :=
    P.lemma4G2_monotoneOn hδ ⟨hV0_nn, hV0_R⟩ ⟨hr0, hrR⟩ (memXV_lyapV_le hinit)
  have h_up := P.lemma4_upper_bound hq hk hδ hXt hVt_R
  have h_lo := P.lemma4_lower_bound hq hδ hX0 hV0_R
  have hV0_bound : V 0 ≤ G2 * tankNormX P.L (ξ 0) (w 0) (fun x ↦ h 0 x - P.hEq x) (v 0) ^ 2 := by
    have h1 := (div_le_iff₀' (P.lemma4G2_pos hq)).1 h_lo
    have h2 : P.lemma4G2 q k δ (V 0) *
        tankNormX P.L (ξ 0) (w 0) (fun x ↦ h 0 x - P.hEq x) (v 0) ^ 2 ≤
        G2 * tankNormX P.L (ξ 0) (w 0) (fun x ↦ h 0 x - P.hEq x) (v 0) ^ 2 :=
      mul_le_mul_of_nonneg_right hG2_mono (sq_nonneg _)
    exact h1.trans h2
  have h_sq :
      tankNormX P.L (ξ t) (w t) (fun x ↦ h t x - P.hEq x) (v t) ^ 2 ≤
        (G1 * G2) * Real.exp (-(βr / Λr) * t) *
          tankNormX P.L (ξ 0) (w 0) (fun x ↦ h 0 x - P.hEq x) (v 0) ^ 2 := by
    calc tankNormX P.L (ξ t) (w t) (fun x ↦ h t x - P.hEq x) (v t) ^ 2
        ≤ V t * P.lemma4G1 q k δ (V t) := h_up
      _ ≤ V t * G1 := mul_le_mul_of_nonneg_left hG1_mono hVt_nn
      _ ≤ (V 0 * Real.exp (-(βr / Λr) * t)) * G1 := mul_le_mul_of_nonneg_right hV_exp hG1_pos.le
      _ ≤ ((G2 * tankNormX P.L (ξ 0) (w 0) (fun x ↦ h 0 x - P.hEq x) (v 0) ^ 2) *
            Real.exp (-(βr / Λr) * t)) * G1 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV0_bound (Real.exp_pos _).le)
            hG1_pos.le
      _ = (G1 * G2) * Real.exp (-(βr / Λr) * t) *
            tankNormX P.L (ξ 0) (w 0) (fun x ↦ h 0 x - P.hEq x) (v 0) ^ 2 := by ring
  have h_exp_sq : Real.exp (-(βr / Λr) * t) = Real.exp (-lam * t) ^ 2 := by
    dsimp only [lam]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [h_exp_sq] at h_sq
  have h_rhs_sq :
      (G1 * G2) * Real.exp (-lam * t) ^ 2 *
          tankNormX P.L (ξ 0) (w 0) (fun x ↦ h 0 x - P.hEq x) (v 0) ^ 2 =
        (M * Real.exp (-lam * t) *
          tankNormX P.L (ξ 0) (w 0) (fun x ↦ h 0 x - P.hEq x) (v 0)) ^ 2 := by
    dsimp only [M]
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_pos hG1_pos hG2_pos).le]
  rw [h_rhs_sq] at h_sq
  have h_rhs_nn :
      0 ≤ M * Real.exp (-lam * t) * tankNormX P.L (ξ 0) (w 0) (fun x ↦ h 0 x - P.hEq x) (v 0) :=
    mul_nonneg (mul_nonneg hM_pos.le (Real.exp_pos _).le) (tankNormX_nonneg _ _ _ _ _)
  exact abs_le_of_sq_le_sq' h_sq h_rhs_nn |>.2

/-- **Theorem 1 (`theorem1`, `(35)`) in the Hilbert ambient metric `TankAmbient P.L`**:
under the same hypotheses as `theorem1_stabilization`, every closed-loop classical solution
starting in `X_V(r)` stays in `X_V(r)` and converges exponentially to the equilibrium state
`(0, 0, h* χ_{[0, L]}, 0)` in `TankAmbient P.L = ℝ² × H¹(0, L) × L²(0, L)`. -/
theorem theorem1_stabilization_ambient {P : TankParameters} {ω k q δ r : ℝ}
    (hω : 0 < ω) (hk : 0 < k) (hq : 0 < q) (hδ : 0 < δ)
    (hr0 : 0 ≤ r) (hrR : r < P.radius δ) (hgain : k < q * P.theta ω δ r) :
    ∃ M > 0, ∃ lam > 0,
      ∀ {ξ w : ℝ → ℝ} {h v : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
        (sol : P.IsTankClassicalSolution ξ w h v f),
        (∀ t > 0, f t = P.feedbackLaw ω q k δ (h t) (v t) (ξ t) (w t)) →
        P.MemXV q k δ r (ξ 0) (w 0) (h 0) (v 0) →
        ∀ t (ht : t ≥ 0),
          P.MemXV q k δ r (ξ t) (w t) (h t) (v t) ∧
            dist (P.toTankAmbient (ξ t) (w t) (h t) (v t)
                (sol.memS ht).h_w1p (sol.memS ht).v_cont)
              (P.toTankAmbient 0 0 P.hEq 0
                P.equilibrium_memS.h_w1p P.equilibrium_memS.v_cont) ≤
              M * Real.exp (-lam * t) *
                dist (P.toTankAmbient (ξ 0) (w 0) (h 0) (v 0)
                    (sol.memS Set.self_mem_Ici).h_w1p
                    (sol.memS Set.self_mem_Ici).v_cont)
                  (P.toTankAmbient 0 0 P.hEq 0
                    P.equilibrium_memS.h_w1p P.equilibrium_memS.v_cont) := by
  obtain ⟨M, hM, lam, hlam, hstab⟩ :=
    P.theorem1_stabilization hω hk hq hδ hr0 hrR hgain
  refine ⟨M, hM, lam, hlam, fun {ξ w h v f} sol hfb hinit t ht ↦ ?_⟩
  obtain ⟨hxv_t, hbd⟩ := hstab sol hfb hinit t ht
  refine ⟨hxv_t, ?_⟩
  have hst := sol.memS ht
  have hs0 := sol.memS Set.self_mem_Ici
  have heq := P.equilibrium_memS
  rw [P.dist_toTankAmbient_eq_tankNormX (ξ t) (w t) 0 0 (h t) (v t) P.hEq 0
    hst.h_cont hst.h_w1p hst.v_cont heq.h_cont heq.h_w1p heq.v_cont]
  rw [P.dist_toTankAmbient_eq_tankNormX (ξ 0) (w 0) 0 0 (h 0) (v 0) P.hEq 0
    hs0.h_cont hs0.h_w1p hs0.v_cont heq.h_cont heq.h_w1p heq.v_cont]
  simpa only [sub_zero, Pi.zero_apply] using hbd

end Stabilization

end TankParameters

end Papers.arxiv_2301_01688
