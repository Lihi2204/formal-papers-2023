module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Johan Ulander, "Boundary-preserving Lamperti-splitting schemes for some stochastic differential
equations", arXiv:2308.04075 (v2), https://arxiv.org/abs/2308.04075. Original paper copyright
(c) 2023 Johan Ulander, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2308_04075.ExactSolution
public import Papers.arxiv_2308_04075.ODEIntegrators
public import Papers.arxiv_2308_04075.StochasticBounds

/-!
# Fully Discrete Boundary-Preserving Lamperti-Splitting Integrator and Convergence

This module formalizes Section 4 of Johan Ulander, *Boundary-preserving Lamperti-splitting schemes
for some stochastic differential equations* (`arXiv:2308.04075v2`), replacing the exact nonlinear
ODE flow in the Lie–Trotter splitting step by a deterministic local order-2 one-step integrator:
1. **Fully discrete scheme (`discreteY`, `discreteX`)**: recursive update from $\Phi(x_0)$, pullback
   $\hat{X}^{\mathrm{LS}}_m = \Phi^{-1}(\hat{Y}^{\mathrm{LS}}_m)$, telescoping representation
   (`discreteY_sum_representation`), and measurability (`aemeasurable_discreteY`,
   `aemeasurable_discreteX`).
2. **Boundary preservation (`discreteX_mem_Ioo`, `ae_discreteX_mem_Ioo`)** and **$\mu$-independent
   uniform bound (`sup_abs_discreteY_le_of_continuous`, `ae_sup_abs_discreteY_le`)**.
3. **Order-$1$ strong $L^p(\Omega)$ convergence (`discreteDriftConst`, `discreteErrorConst`,
   `discreteScheme_integrable_sup_error_rpow`, `discreteScheme_lp_error_le`,
   `eulerDiscreteScheme_lp_error_le`)** and **order-$(1 - \varepsilon)$ almost-sure pathwise
   convergence (`discreteScheme_ae_error_le`, `exists_wienerSpace_sis_eulerDiscreteScheme`)**.

## Main declarations

* `Papers.arxiv_2308_04075.discreteY`, `discreteX`, `discreteY_sum_representation`,
  `aemeasurable_discreteY`, `aemeasurable_discreteX`, `discreteX_mem_Ioo`, `ae_discreteX_mem_Ioo`.
* `Papers.arxiv_2308_04075.sup_abs_discreteY_le_of_continuous`,
  `ae_sup_abs_discreteY_le`, `discreteDriftConst`, `discreteErrorConst`,
  `discreteScheme_integrable_sup_error_rpow`, `discreteScheme_lp_error_le`,
  `eulerDiscreteScheme_lp_error_le`, `discreteScheme_ae_error_le`,
  `exists_wienerSpace_sis_eulerDiscreteScheme`.

## Source correspondence

Section 4 of `arXiv:2308.04075`
`Boundary-preserving_Lamperti-Splitting_for_some_Stochastic_Differential_Equations.tex`:
* `\label{eq:LampSplitDisc2}`, `\label{eq:expresshatYLS}`: `discreteY`, `discreteX`,
  `discreteY_sum_representation`, `aemeasurable_discreteY`, `aemeasurable_discreteX`.
* `\label{propo:BP-scheme_v2}`: `discreteX_mem_Ioo`, `ae_discreteX_mem_Ioo`.
* `\label{prop:LSbound}`: `sup_abs_discreteY_le_of_continuous`, `ae_sup_abs_discreteY_le`.
* `\label{theo:main_v3}`: `discreteDriftConst`, `discreteErrorConst`,
  `discreteScheme_integrable_sup_error_rpow`, `discreteScheme_lp_error_le`,
  `eulerDiscreteScheme_lp_error_le`.
* `\label{cor:as_conv2}`: `discreteScheme_ae_error_le`,
  `exists_wienerSpace_sis_eulerDiscreteScheme`.

## Formalization Notes

In the proof of `\label{theo:main_v3}`, `\label{eq:Hito}` has the same display slips noted in
`ExactSolution.lean`, the display before `\label{eq:asconv}` bounds the stochastic double integral
at $t_m$ by its value at $T$ rather than its running maximum over $n \le M$, and the final display
cites `\label{lem:aux}` with $L_H$ for $L_H^p$; `discreteErrorConst` uses
`integral_finset_sup_sum_stochDoubleInt_rpow_le` and records $|\Phi(x_0)|$ from
`\label{prop:LSbound}`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2308_04075

private lemma sqrt_one_add_sq_le (y : ℝ) : Real.sqrt (1 + y ^ 2) ≤ 1 + |y| :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs y, abs_nonneg y]⟩

private lemma mul_gridStep_eq_T {T : ℝ≥0} {M : ℕ} (hM : 0 < M) :
    (M : ℝ) * (gridStep T M : ℝ) = (T : ℝ) := by
  rw [gridStep_def, NNReal.coe_div, NNReal.coe_natCast,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM.ne')]

private lemma natCast_mul_gridStep_le_T {T : ℝ≥0} {M m : ℕ} (hM : 0 < M) (hm : m ≤ M) :
    (m : ℝ) * (gridStep T M : ℝ) ≤ (T : ℝ) :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (gridStep T M).coe_nonneg).trans_eq
    (mul_gridStep_eq_T hM)

private lemma abs_sum_le_mul_T_gridStep {T : ℝ≥0} {M m : ℕ} (hM : 0 < M) (hm : m ≤ M)
    {C : ℝ} (hC : 0 ≤ C) {u : ℕ → ℝ}
    (hu : ∀ k ∈ Finset.range m, |u k| ≤ C * (gridStep T M : ℝ) ^ 2) :
    |∑ k ∈ Finset.range m, u k| ≤ C * (T : ℝ) * (gridStep T M : ℝ) := by
  calc |∑ k ∈ Finset.range m, u k|
      ≤ ∑ _k ∈ Finset.range m, C * (gridStep T M : ℝ) ^ 2 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hu)
    _ = C * ((m : ℝ) * (gridStep T M : ℝ)) * (gridStep T M : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ C * (T : ℝ) * (gridStep T M : ℝ) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (natCast_mul_gridStep_le_T hM hm) hC) (gridStep T M).coe_nonneg

private lemma nnvolume_real_Ioc_gridTime (T : ℝ≥0) (M k : ℕ) :
    nnvolume.real (Ioc (gridTime T M k) (gridTime T M (k + 1))) = (gridStep T M : ℝ) := by
  rw [Measure.real_def, nnvolume_Ioc, gridTime_succ, add_tsub_cancel_left, ENNReal.coe_toReal]

private lemma nnvolume_real_Ioc_le_gridStep {T : ℝ≥0} {M k : ℕ} {s : ℝ≥0}
    (hs : s ∈ Ioc (gridTime T M k) (gridTime T M (k + 1))) :
    nnvolume.real (Ioc (gridTime T M k) s) ≤ (gridStep T M : ℝ) := by
  rw [Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal]
  exact NNReal.coe_le_coe.mpr (tsub_le_iff_left.mpr (hs.2.trans_eq (gridTime_succ T M k)))

private lemma finset_sup'_abs_nonneg {M : ℕ} (g : ℕ → ℝ) :
    0 ≤ (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩ (fun m ↦ |g m|) :=
  (abs_nonneg (g 0)).trans (Finset.le_sup' (fun m ↦ |g m|) (Finset.mem_range.mpr (Nat.succ_pos M)))

private lemma add_three_rpow_le {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hp : 0 ≤ p) : (a + b + c) ^ p ≤ 3 ^ p * (a ^ p + b ^ p + c ^ p) := by
  let u := max a (max b c)
  have hu_nn : 0 ≤ u := ha.trans (le_max_left _ _)
  have hsum : a + b + c ≤ 3 * u := by
    linarith [le_max_left a (max b c), (le_max_left b c).trans (le_max_right a (max b c)),
      (le_max_right b c).trans (le_max_right a (max b c))]
  have hup : u ^ p ≤ a ^ p + b ^ p + c ^ p := by
    have := Real.rpow_nonneg ha p; have := Real.rpow_nonneg hb p; have := Real.rpow_nonneg hc p
    rcases max_choice a (max b c) with h1 | h1
    · rw [show u = a from h1]; linarith
    · rw [show u = max b c from h1]; rcases max_choice b c with h2 | h2 <;> rw [h2] <;> linarith
  exact ((Real.rpow_le_rpow (by positivity) hsum hp).trans_eq
    (Real.mul_rpow (by norm_num) hu_nn)).trans
    (mul_le_mul_of_nonneg_left hup (Real.rpow_nonneg (by norm_num) p))

private lemma aemeasurable_finset_sup' {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset ℕ) (hs : s.Nonempty) {F : ℕ → Ω → ℝ} (hF : ∀ m ∈ s, AEMeasurable (F m) P) :
    AEMeasurable (fun ω ↦ s.sup' hs (fun m ↦ F m ω)) P := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hF a (Finset.mem_insert_self a ∅)
    · rw [show (fun ω ↦ (insert a s).sup' hs (fun m ↦ F m ω)) =
          fun ω ↦ max (F a ω) (s.sup' hne (fun m ↦ F m ω)) from funext fun _ ↦
        Finset.sup'_insert hne _]
      exact (hF a (Finset.mem_insert_self a s)).max
        (ih hne fun m hm ↦ hF m (Finset.mem_insert_of_mem hm))

/-! ### 1. Fully discrete Lamperti-splitting scheme -/

/-- Transformed-coordinate iterates $\hat{Y}^{\mathrm{LS}}_m(\omega)$ of the fully discrete
Lamperti-splitting scheme with one-step ODE integrator `step`, starting at $\Phi(x_0)$ and
advancing via $\hat{Y}^{\mathrm{LS}}_{m+1} = \mathrm{step}(\hat{Y}^{\mathrm{LS}}_m, \Delta t,
\Delta t) + \mu\,\Delta t + (B_{t_{m+1}} - B_{t_m})$. -/
def discreteY {Ω : Type*} (g : ℝ → ℝ) (w₀ μ x₀ : ℝ) (step : ℝ → ℝ → ℝ → ℝ)
    (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => lampertiTransform g w₀ x₀
  | m + 1, ω =>
      step (discreteY g w₀ μ x₀ step T M B m ω) (gridStep T M : ℝ) (gridStep T M : ℝ) +
        μ * (gridStep T M : ℝ) + (B (gridTime T M (m + 1)) ω - B (gridTime T M m) ω)

@[simp, grind =]
theorem discreteY_zero {Ω : Type*} (g : ℝ → ℝ) (w₀ μ x₀ : ℝ) (step : ℝ → ℝ → ℝ → ℝ)
    (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    discreteY g w₀ μ x₀ step T M B 0 ω = lampertiTransform g w₀ x₀ := rfl

@[simp, grind =]
theorem discreteY_succ {Ω : Type*} (g : ℝ → ℝ) (w₀ μ x₀ : ℝ) (step : ℝ → ℝ → ℝ → ℝ)
    (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    discreteY g w₀ μ x₀ step T M B (m + 1) ω =
      step (discreteY g w₀ μ x₀ step T M B m ω) (gridStep T M : ℝ) (gridStep T M : ℝ) +
        μ * (gridStep T M : ℝ) + (B (gridTime T M (m + 1)) ω - B (gridTime T M m) ω) := rfl

/-- Original-coordinate iterates $\hat{X}^{\mathrm{LS}}_m(\omega) =
\Phi^{-1}(\hat{Y}^{\mathrm{LS}}_m(\omega))$ of the fully discrete Lamperti-splitting scheme. -/
def discreteX {Ω : Type*} (l r : ℝ) (g : ℝ → ℝ) (w₀ μ x₀ : ℝ) (step : ℝ → ℝ → ℝ → ℝ)
    (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  lampertiInvOn l r g w₀ (discreteY g w₀ μ x₀ step T M B m ω)

/-- Definitional unfolding of `discreteX`. -/
theorem discreteX_def {Ω : Type*} (l r : ℝ) (g : ℝ → ℝ) (w₀ μ x₀ : ℝ) (step : ℝ → ℝ → ℝ → ℝ)
    (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) : discreteX l r g w₀ μ x₀ step T M B =
      fun m ω ↦ lampertiInvOn l r g w₀ (discreteY g w₀ μ x₀ step T M B m ω) := rfl

@[simp, grind =]
theorem discreteX_apply {Ω : Type*} (l r : ℝ) (g : ℝ → ℝ) (w₀ μ x₀ : ℝ) (step : ℝ → ℝ → ℝ → ℝ)
    (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) : discreteX l r g w₀ μ x₀ step T M B m ω =
      lampertiInvOn l r g w₀ (discreteY g w₀ μ x₀ step T M B m ω) := rfl

/-- Initial value $\hat{X}^{\mathrm{LS}}_0(\omega) = x_0$ when $x_0 \in (l, r)$. -/
theorem discreteX_zero {Ω : Type*} {l r : ℝ} {g : ℝ → ℝ} (hg : IsLampertiDiffusion l r g)
    {w₀ x₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (hx₀ : x₀ ∈ Ioo l r) (μ : ℝ) (step : ℝ → ℝ → ℝ → ℝ)
    (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) : discreteX l r g w₀ μ x₀ step T M B 0 ω = x₀ := by
  rw [discreteX_apply, discreteY_zero, lampertiInvOn_lampertiTransform hg hw₀ hx₀]

/-- Applying `lampertiTransform` to `discreteX` recovers `discreteY` everywhere. -/
theorem lampertiTransform_discreteX {Ω : Type*} {l r : ℝ} {g : ℝ → ℝ}
    (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ x₀ : ℝ)
    (step : ℝ → ℝ → ℝ → ℝ) (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    lampertiTransform g w₀ (discreteX l r g w₀ μ x₀ step T M B m ω) =
      discreteY g w₀ μ x₀ step T M B m ω := lampertiTransform_lampertiInvOn hg hw₀ _

/-- Telescoping sum-and-integral representation of `discreteY` relative to `ODE.globalSolution`. -/
theorem discreteY_sum_representation {Ω : Type*} (H : ℝ → ℝ) {L : ℝ≥0} (hLip : LipschitzWith L H)
    (g : ℝ → ℝ) (w₀ μ x₀ : ℝ) (step : ℝ → ℝ → ℝ → ℝ) (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) (m : ℕ)
    (ω : Ω) : discreteY g w₀ μ x₀ step T M B m ω = lampertiTransform g w₀ x₀ +
      (∑ k ∈ Finset.range m,
        (step (discreteY g w₀ μ x₀ step T M B k ω) (gridStep T M : ℝ) (gridStep T M : ℝ) -
          ODE.globalSolution H hLip (discreteY g w₀ μ x₀ step T M B k ω) (gridStep T M : ℝ))) +
      (∑ k ∈ Finset.range m, ∫ s in (0 : ℝ)..(gridStep T M : ℝ),
        (H (ODE.globalSolution H hLip (discreteY g w₀ μ x₀ step T M B k ω) s) + μ)) +
      (B (gridTime T M m) ω - B 0 ω) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let yk := discreteY g w₀ μ x₀ step T M B m ω; let dt : ℝ := (gridStep T M : ℝ)
    have hsucc : discreteY g w₀ μ x₀ step T M B (m + 1) ω =
        step yk dt dt + μ * dt + (B (gridTime T M (m + 1)) ω - B (gridTime T M m) ω) := rfl
    have hsol := ODE.globalSolution_eq_integral H hLip yk dt
    have hcont : Continuous (fun s ↦ H (ODE.globalSolution H hLip yk s)) :=
      hLip.continuous.comp (ODE.continuous_globalSolution_apply H hLip yk)
    have hint_add : (∫ s in (0 : ℝ)..dt, H (ODE.globalSolution H hLip yk s)) + μ * dt =
        ∫ s in (0 : ℝ)..dt, (H (ODE.globalSolution H hLip yk s) + μ) := by
      rw [show μ * dt = ∫ _ in (0 : ℝ)..dt, μ by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm],
        ← intervalIntegral.integral_add (hcont.intervalIntegrable 0 dt) intervalIntegrable_const]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    dsimp only [yk, dt] at hsucc hsol hint_add; linarith [hsucc, ih, hsol, hint_add]

/-- Almost-everywhere measurability of `discreteY` when `y₀ ↦ step y₀ dt dt` is Borel measurable. -/
theorem aemeasurable_discreteY {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} (g : ℝ → ℝ)
    (w₀ μ x₀ : ℝ) {step : ℝ → ℝ → ℝ → ℝ} (hstep_meas : ∀ dt, Measurable (fun y₀ ↦ step y₀ dt dt))
    (T : ℝ≥0) (M : ℕ) {B : ℝ≥0 → Ω → ℝ} (hB_meas : ∀ t, AEMeasurable (B t) P) (m : ℕ) :
    AEMeasurable (discreteY g w₀ μ x₀ step T M B m) P := by
  induction m with
  | zero => exact aemeasurable_const
  | succ m ih =>
    change AEMeasurable (fun ω ↦
      step (discreteY g w₀ μ x₀ step T M B m ω) (gridStep T M : ℝ) (gridStep T M : ℝ) +
        μ * (gridStep T M : ℝ) + (B (gridTime T M (m + 1)) ω - B (gridTime T M m) ω)) P
    exact (((hstep_meas _).comp_aemeasurable ih).add_const _).add ((hB_meas _).sub (hB_meas _))

/-- Almost-everywhere measurability of `discreteX` under `IsLampertiDiffusion`. -/
theorem aemeasurable_discreteX {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {l r : ℝ}
    {g : ℝ → ℝ} (hg : IsLampertiDiffusion l r g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ x₀ : ℝ)
    {step : ℝ → ℝ → ℝ → ℝ} (hstep_meas : ∀ dt, Measurable (fun y₀ ↦ step y₀ dt dt))
    (T : ℝ≥0) (M : ℕ) {B : ℝ≥0 → Ω → ℝ} (hB_meas : ∀ t, AEMeasurable (B t) P) (m : ℕ) :
    AEMeasurable (discreteX l r g w₀ μ x₀ step T M B m) P :=
  (continuous_lampertiInvOn hg hw₀).measurable.comp_aemeasurable
    (aemeasurable_discreteY g w₀ μ x₀ hstep_meas T M hB_meas m)

/-! ### 2. Boundary preservation and $\mu$-independent `discreteY` bound -/

/-- Deterministic boundary preservation: $\hat{X}^{\mathrm{LS}}_m(\omega) \in (l, r)$ everywhere. -/
theorem discreteX_mem_Ioo {Ω : Type*} {l r : ℝ} {g : ℝ → ℝ} (hg : IsLampertiDiffusion l r g)
    {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ x₀ : ℝ) (step : ℝ → ℝ → ℝ → ℝ) (T : ℝ≥0) (M : ℕ)
    (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) : discreteX l r g w₀ μ x₀ step T M B m ω ∈ Ioo l r :=
  lampertiInvOn_mem_Ioo hg hw₀ _

/-- Almost-sure boundary preservation: almost surely, $\hat{X}^{\mathrm{LS}}_m \in (l, r)$ for
every grid index $m \le M$. -/
theorem ae_discreteX_mem_Ioo {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) {l r : ℝ}
    {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ x₀ : ℝ)
    (step : ℝ → ℝ → ℝ → ℝ) (T : ℝ≥0) (M : ℕ) (B : ℝ≥0 → Ω → ℝ) :
    ∀ᵐ ω ∂P, ∀ m ≤ M, discreteX l r g w₀ μ x₀ step T M B m ω ∈ Ioo l r :=
  .of_forall fun ω m _ ↦ discreteX_mem_Ioo hfg.diffusion hw₀ μ x₀ step T M B m ω

/-- Deterministic trajectory bound on $\max_{0 \le m \le M} |\hat{Y}^{\mathrm{LS}}_m(\omega)|$
along any continuous path $t \mapsto B_t(\omega)$ with $B_0(\omega) = 0$, independent of $\mu$. -/
theorem sup_abs_discreteY_le_of_continuous {Ω : Type*} {l r : ℝ} {f g : ℝ → ℝ}
    (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ x₀ : ℝ) {K : ℝ}
    {step : ℝ → ℝ → ℝ → ℝ} (hInt : IsLocalOrderTwoIntegrator (lampertiH l r f g w₀ μ)
      (lipschitzWith_lampertiH hfg hw₀ μ) K step) (T : ℝ≥0) {M : ℕ} (hM : 0 < M)
    {B : ℝ≥0 → Ω → ℝ} {ω : Ω} (hBc : Continuous (fun t ↦ B t ω)) (hB0 : B 0 ω = 0) :
    (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
        (fun m ↦ |discreteY g w₀ μ x₀ step T M B m ω|) ≤
      (K * (T : ℝ) * (gridStep T M : ℝ) + lampertiHConst l r f g w₀ * (T : ℝ) +
          |lampertiTransform g w₀ x₀| + sSup ((fun t ↦ |B t ω|) '' Icc 0 T)) *
        Real.exp (K * (T : ℝ) * (gridStep T M : ℝ)) := by
  let H := lampertiH l r f g w₀ μ; let hLip := lipschitzWith_lampertiH hfg hw₀ μ
  let L_H := lampertiHConst l r f g w₀; let dt : ℝ := (gridStep T M : ℝ)
  let M_B : ℝ := sSup ((fun t ↦ |B t ω|) '' Icc 0 T); let C : ℝ := K * dt ^ 2
  let Y (k : ℕ) : ℝ := discreteY g w₀ μ x₀ step T M B k ω
  let A : ℝ := K * (T : ℝ) * dt + L_H * (T : ℝ) + |lampertiTransform g w₀ x₀| + M_B
  have hK_pos : 0 < K := hInt.1; have hdt_nn : 0 ≤ dt := (gridStep T M).coe_nonneg
  have hLH_nn : 0 ≤ L_H := lampertiHConst_nonneg l r f g w₀
  have hMB_nn : 0 ≤ M_B := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hbdd_B : BddAbove ((fun t ↦ |B t ω|) '' Icc 0 T) := (isCompact_Icc.image hBc.abs).bddAbove
  have hrec : ∀ m ≤ M, |Y m| ≤ A + C * ∑ k ∈ Finset.range m, |Y k| := fun m hm ↦ by
    have hrep := discreteY_sum_representation H hLip g w₀ μ x₀ step T M B m ω
    rw [hB0, sub_zero] at hrep
    have hsum1 : |∑ k ∈ Finset.range m, (step (Y k) dt dt - ODE.globalSolution H hLip (Y k) dt)| ≤
        K * (T : ℝ) * dt + C * ∑ k ∈ Finset.range m, |Y k| := by
      have hterm (k : ℕ) : |step (Y k) dt dt - ODE.globalSolution H hLip (Y k) dt| ≤
          K * dt ^ 2 + C * |Y k| :=
        ((hInt.2 (Y k) dt hdt_nn dt ⟨hdt_nn, le_rfl⟩).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sqrt_one_add_sq_le (Y k)) hK_pos.le)
          (sq_nonneg dt))).trans_eq (by dsimp only [C]; ring)
      calc |∑ k ∈ Finset.range m, (step (Y k) dt dt - ODE.globalSolution H hLip (Y k) dt)|
          ≤ ∑ k ∈ Finset.range m, (K * dt ^ 2 + C * |Y k|) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm k)
        _ = K * ((m : ℝ) * dt) * dt + C * ∑ k ∈ Finset.range m, |Y k| := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← Finset.mul_sum]; ring
        _ ≤ K * (T : ℝ) * dt + C * ∑ k ∈ Finset.range m, |Y k| := by
            gcongr; exact natCast_mul_gridStep_le_T hM hm
    have hsum2 : |∑ k ∈ Finset.range m,
          ∫ s in (0 : ℝ)..dt, (H (ODE.globalSolution H hLip (Y k) s) + μ)| ≤ L_H * (T : ℝ) := by
      have hterm2 (k : ℕ) :
          |∫ s in (0 : ℝ)..dt, (H (ODE.globalSolution H hLip (Y k) s) + μ)| ≤ L_H * dt := by
        have hcont : Continuous (fun s ↦ H (ODE.globalSolution H hLip (Y k) s) + μ) :=
          (hLip.continuous.comp (ODE.continuous_globalSolution_apply H hLip (Y k))).add
            continuous_const
        exact (intervalIntegral.abs_integral_le_integral_abs hdt_nn).trans
          ((intervalIntegral.integral_mono_on hdt_nn (hcont.abs.intervalIntegrable 0 dt)
            intervalIntegrable_const fun _ _ ↦
              abs_lampertiH_add_mu_le_lampertiHConst hfg hw₀ μ _).trans_eq
            (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]))
      calc |∑ k ∈ Finset.range m, ∫ s in (0 : ℝ)..dt, (H (ODE.globalSolution H hLip (Y k) s) + μ)|
          ≤ ∑ _k ∈ Finset.range m, L_H * dt :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm2 k)
        _ = L_H * ((m : ℝ) * dt) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ L_H * (T : ℝ) := mul_le_mul_of_nonneg_left (natCast_mul_gridStep_le_T hM hm) hLH_nn
    have hBm : |B (gridTime T M m) ω| ≤ M_B :=
      le_csSup hbdd_B ⟨gridTime T M m, ⟨zero_le, gridTime_le_T hm⟩, rfl⟩
    let S₁ := ∑ k ∈ Finset.range m, (step (Y k) dt dt - ODE.globalSolution H hLip (Y k) dt)
    let S₂ := ∑ k ∈ Finset.range m, ∫ s in (0 : ℝ)..dt, (H (ODE.globalSolution H hLip (Y k) s) + μ)
    have hYm_eq : Y m = lampertiTransform g w₀ x₀ + S₁ + S₂ + B (gridTime T M m) ω := hrep
    have htri : |Y m| ≤ |lampertiTransform g w₀ x₀| + |S₁| + |S₂| + |B (gridTime T M m) ω| := by
      rw [hYm_eq]
      linarith [abs_add_le (lampertiTransform g w₀ x₀ + S₁ + S₂) (B (gridTime T M m) ω),
        abs_add_le (lampertiTransform g w₀ x₀ + S₁) S₂, abs_add_le (lampertiTransform g w₀ x₀) S₁]
    dsimp only [A, S₁, S₂] at htri ⊢; linarith
  have hCM : C * (M : ℝ) = K * (T : ℝ) * dt := by
    calc C * (M : ℝ) = K * ((M : ℝ) * dt) * dt := by dsimp only [C]; ring
      _ = K * (T : ℝ) * dt := by rw [mul_gridStep_eq_T hM]
  have hgron := le_mul_exp_max_of_le_add_sum hA_nn hC_nn hrec
  exact Finset.sup'_le _ _ fun m hm ↦ by
    simpa only [hCM, A, Y, dt, L_H, M_B] using hgron m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))

/-- Almost-sure $\mu$-independent uniform bound on $\max_{0 \le m \le M} |\hat{Y}^{\mathrm{LS}}_m|$
driven by an a.s.-continuous pre-Brownian motion $B$. -/
theorem ae_sup_abs_discreteY_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {l r : ℝ}
    {f g : ℝ → ℝ} (hfg : IsLampertiCoeffs l r f g) {w₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) (μ x₀ : ℝ)
    {K : ℝ} {step : ℝ → ℝ → ℝ → ℝ} (hInt : IsLocalOrderTwoIntegrator (lampertiH l r f g w₀ μ)
      (lipschitzWith_lampertiH hfg hw₀ μ) K step) (T : ℝ≥0) {M : ℕ} (hM : 0 < M)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω)) :
    ∀ᵐ ω ∂P, (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
        (fun m ↦ |discreteY g w₀ μ x₀ step T M B m ω|) ≤
      (K * (T : ℝ) * (gridStep T M : ℝ) + lampertiHConst l r f g w₀ * (T : ℝ) +
          |lampertiTransform g w₀ x₀| + sSup ((fun t ↦ |B t ω|) '' Icc 0 T)) *
        Real.exp (K * (T : ℝ) * (gridStep T M : ℝ)) := by
  filter_upwards [hc, hB.eval_zero_ae_eq_zero] with ω hBc hB0
  exact sup_abs_discreteY_le_of_continuous hfg hw₀ μ x₀ hInt T hM hBc hB0

/-! ### 3. Order-$1$ strong $L^p(\Omega)$ and order-$(1 - \varepsilon)$ pathwise convergence -/

/-- Deterministic drift-and-integrator prefactor entering `discreteErrorConst`. -/
def discreteDriftConst (l r : ℝ) (f g : ℝ → ℝ) (w₀ x₀ K : ℝ) (T : ℝ≥0) (μ γ : ℝ) : ℝ :=
  max K 0 * (T : ℝ) * (1 + (max γ 0 + lampertiHConst l r f g w₀ * (T : ℝ) +
    |lampertiTransform g w₀ x₀|) * Real.exp γ) +
    lampertiHConst l r f g w₀ * (2 * lampertiHConst l r f g w₀ + |μ| + 1 / 2) * (T : ℝ)

/-- Definitional unfolding of `discreteDriftConst`. -/
theorem discreteDriftConst_def (l r : ℝ) (f g : ℝ → ℝ) (w₀ x₀ K : ℝ) (T : ℝ≥0) (μ γ : ℝ) :
    discreteDriftConst l r f g w₀ x₀ K T μ γ = max K 0 * (T : ℝ) * (1 + (max γ 0 +
      lampertiHConst l r f g w₀ * (T : ℝ) + |lampertiTransform g w₀ x₀|) * Real.exp γ) +
      lampertiHConst l r f g w₀ * (2 * lampertiHConst l r f g w₀ + |μ| + 1 / 2) * (T : ℝ) := rfl

/-- Nonnegativity of `discreteDriftConst` for all parameter values. -/
theorem discreteDriftConst_nonneg (l r : ℝ) (f g : ℝ → ℝ) (w₀ x₀ K : ℝ) (T : ℝ≥0) (μ γ : ℝ) :
    0 ≤ discreteDriftConst l r f g w₀ x₀ K T μ γ := by
  have := lampertiHConst_nonneg l r f g w₀; rw [discreteDriftConst_def]; positivity

/-- Explicit constant $C(p, l, r, f, g, w_0, x_0, K, T, \mu, \gamma)$ (independent of $M$ and
$\Delta t = T / M$) governing the order-$1$ strong $L^p(\Omega)$ error bound under
$K T \Delta t \le \gamma$. -/
def discreteErrorConst (p : ℝ) (l r : ℝ) (f g : ℝ → ℝ) (w₀ x₀ : ℝ)
    (K : ℝ) (T : ℝ≥0) (μ γ : ℝ) : ℝ :=
  3 * (lampertiInvLipConst l r g : ℝ) * Real.exp (lampertiHConst l r f g w₀ * (T : ℝ)) *
    (discreteDriftConst l r f g w₀ x₀ K T μ γ ^ p + (max K 0 * (T : ℝ) * Real.exp γ) ^ p *
      brownianSupMomentConst p T + bdgConst p * lampertiHConst l r f g w₀ ^ p * (T : ℝ) ^ (p / 2)) ^
      (1 / p)

/-- Definitional unfolding of `discreteErrorConst`. -/
theorem discreteErrorConst_def (p : ℝ) (l r : ℝ) (f g : ℝ → ℝ) (w₀ x₀ : ℝ)
    (K : ℝ) (T : ℝ≥0) (μ γ : ℝ) : discreteErrorConst p l r f g w₀ x₀ K T μ γ =
      3 * (lampertiInvLipConst l r g : ℝ) * Real.exp (lampertiHConst l r f g w₀ * (T : ℝ)) *
        (discreteDriftConst l r f g w₀ x₀ K T μ γ ^ p + (max K 0 * (T : ℝ) * Real.exp γ) ^ p *
          brownianSupMomentConst p T + bdgConst p * lampertiHConst l r f g w₀ ^ p *
          (T : ℝ) ^ (p / 2)) ^ (1 / p) := rfl

/-- Nonnegativity of `discreteErrorConst` for all parameter values. -/
theorem discreteErrorConst_nonneg (p : ℝ) (l r : ℝ) (f g : ℝ → ℝ) (w₀ x₀ : ℝ)
    (K : ℝ) (T : ℝ≥0) (μ γ : ℝ) : 0 ≤ discreteErrorConst p l r f g w₀ x₀ K T μ γ := by
  have := discreteDriftConst_nonneg l r f g w₀ x₀ K T μ γ
  have := lampertiHConst_nonneg l r f g w₀
  have := brownianSupMomentConst_nonneg p T; have := bdgConst_nonneg p
  rw [discreteErrorConst_def]; positivity

section Convergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {l r : ℝ} {f g : ℝ → ℝ}

private def stochDoubleIntSup (hB : IsFilteredPreBrownianReal ℱ B P) (X : ℝ≥0 → Ω → ℝ)
    (l r : ℝ) (f g : ℝ → ℝ) (w₀ μ : ℝ) (T : ℝ≥0) (M : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩ fun n ↦
    |∑ k ∈ Finset.range n, ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
      (hB.itoIntegral
          (fun τ ω' ↦ deriv (lampertiH l r f g w₀ μ) (lampertiTransform g w₀ (X τ ω'))) s ω -
        hB.itoIntegral
          (fun τ ω' ↦ deriv (lampertiH l r f g w₀ μ) (lampertiTransform g w₀ (X τ ω')))
          (gridTime T M k) ω) ∂nnvolume|

private lemma stochDoubleIntSup_nonneg (hB : IsFilteredPreBrownianReal ℱ B P) (X : ℝ≥0 → Ω → ℝ)
    (l r : ℝ) (f g : ℝ → ℝ) (w₀ μ : ℝ) (T : ℝ≥0) (M : ℕ) (ω : Ω) :
    0 ≤ stochDoubleIntSup hB X l r f g w₀ μ T M ω := finset_sup'_abs_nonneg _

private def discreteMajorant (hB : IsFilteredPreBrownianReal ℱ B P) (X : ℝ≥0 → Ω → ℝ)
    (l r : ℝ) (f g : ℝ → ℝ) (w₀ x₀ K : ℝ) (T : ℝ≥0) (M : ℕ) (μ γ : ℝ) (ω : Ω) : ℝ :=
  (lampertiInvLipConst l r g : ℝ) * Real.exp (lampertiHConst l r f g w₀ * (T : ℝ)) *
    (discreteDriftConst l r f g w₀ x₀ K T μ γ * (gridStep T M : ℝ) +
      (max K 0 * (T : ℝ) * Real.exp γ) * (gridStep T M : ℝ) *
        sSup ((fun t ↦ |B t ω|) '' Icc 0 T) + stochDoubleIntSup hB X l r f g w₀ μ T M ω)

private lemma discreteMajorant_nonneg (hB : IsFilteredPreBrownianReal ℱ B P) (X : ℝ≥0 → Ω → ℝ)
    (l r : ℝ) (f g : ℝ → ℝ) (w₀ x₀ K : ℝ) (T : ℝ≥0) (M : ℕ) (μ γ : ℝ) (ω : Ω) :
    0 ≤ discreteMajorant hB X l r f g w₀ x₀ K T M μ γ ω := by
  have := discreteDriftConst_nonneg l r f g w₀ x₀ K T μ γ
  have : 0 ≤ sSup ((fun t ↦ |B t ω|) '' Icc 0 T) :=
    Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
  have := stochDoubleIntSup_nonneg hB X l r f g w₀ μ T M ω
  change 0 ≤ (lampertiInvLipConst l r g : ℝ) * Real.exp (lampertiHConst l r f g w₀ * (T : ℝ)) * _
  positivity

private lemma ae_abs_sum_ito_drift_sub_le (hfg : IsLampertiCoeffs l r f g)
    {w₀ x₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStrongSDESolution ℱ B P l r f g x₀ X) (μ : ℝ) (T : ℝ≥0) {M : ℕ} (hM : 0 < M) :
    ∀ᵐ ω ∂P, ∀ m ≤ M,
      |∑ k ∈ Finset.range m, ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
          (lampertiH l r f g w₀ μ (lampertiTransform g w₀ (X s ω)) -
            lampertiH l r f g w₀ μ (lampertiTransform g w₀ (X (gridTime T M k) ω))) ∂nnvolume| ≤
        (lampertiHConst l r f g w₀ ^ 2 + (1 / 2) * lampertiHConst l r f g w₀) *
            (T : ℝ) * (gridStep T M : ℝ) +
          stochDoubleIntSup hX.isItoProcess.isFilteredPreBrownian X l r f g w₀ μ T M ω := by
  let hB := hX.isItoProcess.isFilteredPreBrownian; have hcB := hX.isItoProcess.ae_continuous_W
  have hbi := hX.brownianIntegrable_deriv_lampertiH hfg hw₀ μ
  let H := lampertiH l r f g w₀ μ; let hLip := lipschitzWith_lampertiH hfg hw₀ μ
  let L_H := lampertiHConst l r f g w₀; have hLH_nn : 0 ≤ L_H := lampertiHConst_nonneg l r f g w₀
  let dt : ℝ := (gridStep T M : ℝ)
  filter_upwards [hX.lampertiTransform_indist_transformedProcess hfg hw₀,
    ae_continuous_transformedProcess hfg hw₀ x₀ hcB, hX.ito_lampertiH_sub_ae hfg hw₀ μ,
    hB.ae_continuous_itoIntegral hcB hbi] with ω hYX_tp hcTP hIto hcI m hm
  let YX (t : ℝ≥0) : ℝ := lampertiTransform g w₀ (X t ω)
  have hcYX : Continuous YX := hcTP.congr fun t ↦ (hYX_tp t).symm
  let Iω (t : ℝ≥0) : ℝ :=
    hB.itoIntegral (fun τ ω' ↦ deriv H (lampertiTransform g w₀ (X τ ω'))) t ω
  let Dcell (k : ℕ) (s : ℝ≥0) : ℝ := ∫ τ in Ioc (gridTime T M k) s,
    (deriv H (YX τ) * lampertiTildeH l r f g w₀ (YX τ) + (1 / 2) * deriv (deriv H) (YX τ)) ∂nnvolume
  let Icell (k : ℕ) (s : ℝ≥0) : ℝ := Iω s - Iω (gridTime T M k)
  have hcell_eq (k : ℕ) : ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
        (H (YX s) - H (YX (gridTime T M k))) ∂nnvolume =
      (∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)), Dcell k s ∂nnvolume) +
        (∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)), Icell k s ∂nnvolume) := by
    have hHI_int : IntegrableOn (fun s ↦ H (YX s) - H (YX (gridTime T M k)))
        (Ioc (gridTime T M k) (gridTime T M (k + 1))) nnvolume :=
      (((hLip.continuous.comp hcYX).sub continuous_const).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hIc_int : IntegrableOn (Icell k)
        (Ioc (gridTime T M k) (gridTime T M (k + 1))) nnvolume :=
      (((hcI.sub continuous_const).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self)
    have hDc_eq : EqOn ((fun s ↦ H (YX s) - H (YX (gridTime T M k))) - Icell k) (Dcell k)
        (Ioc (gridTime T M k) (gridTime T M (k + 1))) := fun s hs ↦ by
      dsimp only [Pi.sub_apply, Dcell, Icell, Iω, H, YX]; linarith [hIto (gridTime T M k) s hs.1.le]
    rw [← integral_add ((hHI_int.sub hIc_int).congr_fun hDc_eq measurableSet_Ioc) hIc_int]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      have h := hDc_eq hs; dsimp only [Pi.sub_apply] at h; linarith
  have hD_bound (k : ℕ) : |∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
      Dcell k s ∂nnvolume| ≤ (L_H ^ 2 + (1 / 2) * L_H) * dt ^ 2 := by
    have hD_pt : ∀ s ∈ Ioc (gridTime T M k) (gridTime T M (k + 1)),
        ‖Dcell k s‖ ≤ (L_H ^ 2 + (1 / 2) * L_H) * dt := by
      intro s hs; rw [Real.norm_eq_abs]
      have hϕ_bdd : ∀ τ : ℝ≥0, ‖deriv H (YX τ) * lampertiTildeH l r f g w₀ (YX τ) +
          (1 / 2) * deriv (deriv H) (YX τ)‖ ≤ L_H ^ 2 + (1 / 2) * L_H := fun τ ↦ by
        rw [Real.norm_eq_abs]
        have hm1 : |deriv H (YX τ) * lampertiTildeH l r f g w₀ (YX τ)| ≤ L_H ^ 2 := by
          rw [abs_mul, sq]; exact mul_le_mul (abs_deriv_lampertiH_le hfg hw₀ μ _)
            (abs_lampertiTildeH_le_lampertiHConst hfg hw₀ _) (abs_nonneg _) hLH_nn
        have hm2 : |(1 / 2 : ℝ) * deriv (deriv H) (YX τ)| ≤ (1 / 2) * L_H := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          exact mul_le_mul_of_nonneg_left (abs_deriv_deriv_lampertiH_le hfg hw₀ μ _) (by norm_num)
        exact (abs_add_le _ _).trans (add_le_add hm1 hm2)
      have h1 : |Dcell k s| ≤ (L_H ^ 2 + (1 / 2) * L_H) * nnvolume.real (Ioc (gridTime T M k) s) :=
        by
          simpa only [Real.norm_eq_abs, Dcell] using norm_setIntegral_le_of_norm_le_const
            (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top) fun τ _ ↦ hϕ_bdd τ
      exact h1.trans (mul_le_mul_of_nonneg_left (nnvolume_real_Ioc_le_gridStep hs) (by positivity))
    have h2 : |∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)), Dcell k s ∂nnvolume| ≤
        ((L_H ^ 2 + (1 / 2) * L_H) * dt) *
          nnvolume.real (Ioc (gridTime T M k) (gridTime T M (k + 1))) := by
      simpa only [Real.norm_eq_abs] using norm_setIntegral_le_of_norm_le_const
        (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top) hD_pt
    exact h2.trans_eq (by rw [nnvolume_real_Ioc_gridTime]; ring)
  have hD_sum := abs_sum_le_mul_T_gridStep hM hm (C := L_H ^ 2 + (1 / 2) * L_H) (by positivity)
    fun k _ ↦ hD_bound k
  have hI_sum : |∑ k ∈ Finset.range m,
        ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)), Icell k s ∂nnvolume| ≤
      stochDoubleIntSup hB X l r f g w₀ μ T M ω :=
    Finset.le_sup' (fun n ↦ |∑ k ∈ Finset.range n,
      ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)), Icell k s ∂nnvolume|)
      (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hm))
  change |∑ k ∈ Finset.range m, ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
      (H (YX s) - H (YX (gridTime T M k))) ∂nnvolume| ≤
    (L_H ^ 2 + (1 / 2) * L_H) * (T : ℝ) * dt + stochDoubleIntSup hB X l r f g w₀ μ T M ω
  simp_rw [hcell_eq, Finset.sum_add_distrib]
  exact (abs_add_le _ _).trans (add_le_add hD_sum hI_sum)

private lemma ae_sup_discreteX_sub_le_majorant (hfg : IsLampertiCoeffs l r f g)
    {w₀ x₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStrongSDESolution ℱ B P l r f g x₀ X) (μ : ℝ) {K : ℝ} {step : ℝ → ℝ → ℝ → ℝ}
    (hInt : IsLocalOrderTwoIntegrator (lampertiH l r f g w₀ μ)
      (lipschitzWith_lampertiH hfg hw₀ μ) K step)
    (T : ℝ≥0) {M : ℕ} (hM : 0 < M) {γ : ℝ} (hγ : 0 < γ)
    (hstep_le : K * (T : ℝ) * (gridStep T M : ℝ) ≤ γ) :
    ∀ᵐ ω ∂P, (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
        (fun m ↦ |discreteX l r g w₀ μ x₀ step T M B m ω - X (gridTime T M m) ω|) ≤
      discreteMajorant hX.isItoProcess.isFilteredPreBrownian X l r f g w₀ x₀ K T M μ γ ω := by
  let hB := hX.isItoProcess.isFilteredPreBrownian; have hcB := hX.isItoProcess.ae_continuous_W
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let H := lampertiH l r f g w₀ μ; let hLip := lipschitzWith_lampertiH hfg hw₀ μ
  let L_H := lampertiHConst l r f g w₀; let dt : ℝ := (gridStep T M : ℝ)
  let YX (t : ℝ≥0) (ω : Ω) : ℝ := lampertiTransform g w₀ (X t ω)
  have hK_pos : 0 < K := hInt.1; have hdt_nn : 0 ≤ dt := (gridStep T M).coe_nonneg
  have hLH_nn : 0 ≤ L_H := lampertiHConst_nonneg l r f g w₀
  have hLip_coe : ((lampertiHConst l r f g w₀).toNNReal : ℝ) = L_H :=
    Real.coe_toNNReal (lampertiHConst l r f g w₀) hLH_nn
  filter_upwards [hcB, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero, hX.ae_mem_Ioo,
    hX.lampertiTransform_indist_transformedProcess hfg hw₀,
    transformedProcess_integral_Ioc_brownian_ae hfg hw₀ x₀ hB hcB,
    ae_continuous_transformedProcess hfg hw₀ x₀ hcB, ae_abs_sum_ito_drift_sub_le hfg hw₀ hX μ T hM]
    with ω hBcω hB0ω hmemω hYX_tp hTP_int hcTPω hito_bd
  have hcYX : Continuous (fun t ↦ YX t ω) := hcTPω.congr fun t ↦ (hYX_tp t).symm
  have hYX_int (t : ℝ≥0) : YX t ω = lampertiTransform g w₀ x₀ +
      (∫ s in Ioc 0 t, (H (YX s ω) + μ) ∂nnvolume) + B t ω := by
    have hint := setIntegral_congr_fun measurableSet_Ioc (μ := nnvolume) (s := Ioc 0 t)
      (f := fun s ↦ lampertiTildeH l r f g w₀ (transformedProcess l r f g w₀ x₀ B s ω))
      (g := fun s ↦ H (YX s ω) + μ) fun s _ ↦ by
        dsimp only [H, YX]; rw [lampertiH_apply, sub_add_cancel, hYX_tp s]
    dsimp only [YX]; rw [hYX_tp t, hTP_int t, hint]
  let Yhat (k : ℕ) : ℝ := discreteY g w₀ μ x₀ step T M B k ω
  let M_B : ℝ := sSup ((fun t ↦ |B t ω|) '' Icc 0 T)
  have hMB_nn : 0 ≤ M_B := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
  let B_Y : ℝ := (γ + L_H * (T : ℝ) + |lampertiTransform g w₀ x₀| + M_B) * Real.exp γ
  have hsupY_le (k : ℕ) (hk : k ≤ M) : |Yhat k| ≤ B_Y :=
    ((Finset.le_sup' (fun m ↦ |Yhat m|) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk))).trans
      (sup_abs_discreteY_le_of_continuous hfg hw₀ μ x₀ hInt T hM hBcω hB0ω)).trans
      (mul_le_mul (by linarith) (Real.exp_le_exp.mpr hstep_le) (Real.exp_pos _).le (by positivity))
  let A_err : ℝ := discreteDriftConst l r f g w₀ x₀ K T μ γ * dt +
    (max K 0 * (T : ℝ) * Real.exp γ) * dt * M_B + stochDoubleIntSup hB X l r f g w₀ μ T M ω
  have hA_err_eq : A_err = (K * (T : ℝ) * (1 + B_Y) + L_H * (L_H + |μ|) * (T : ℝ) +
      (L_H ^ 2 + (1 / 2) * L_H) * (T : ℝ)) * dt + stochDoubleIntSup hB X l r f g w₀ μ T M ω := by
    dsimp only [A_err, discreteDriftConst, B_Y, L_H]; rw [max_eq_left hK_pos.le, max_eq_left hγ.le]
    ring
  have hA_err_nn : 0 ≤ A_err := by
    have := discreteDriftConst_nonneg l r f g w₀ x₀ K T μ γ
    have := stochDoubleIntSup_nonneg hB X l r f g w₀ μ T M ω; dsimp only [A_err]; positivity
  have hY_rec (m : ℕ) (hm : m ≤ M) : |Yhat m - YX (gridTime T M m) ω| ≤
      A_err + (L_H * dt) * ∑ k ∈ Finset.range m, |Yhat k - YX (gridTime T M k) ω| := by
    have hrep := discreteY_sum_representation H hLip g w₀ μ x₀ step T M B m ω
    rw [hB0ω, sub_zero] at hrep
    have hcHμ : Continuous (fun s ↦ H (YX s ω) + μ) :=
      (hLip.continuous.comp hcYX).add continuous_const
    have hpart_YX : ∫ s in Ioc 0 (gridTime T M m), (H (YX s ω) + μ) ∂nnvolume =
        ∑ k ∈ Finset.range m, ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
          (H (YX s ω) + μ) ∂nnvolume := by
      rw [← biUnion_Ioc_gridTime T M m, integral_biUnion_finset (Finset.range m)
        (fun _ _ ↦ measurableSet_Ioc) (fun _ _ _ _ hij ↦ disjoint_Ioc_gridTime hij)
        (fun _ _ ↦ (hcHμ.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Ioc_subset_Icc_self)]
    have hcell (k : ℕ) : (∫ s in (0 : ℝ)..dt, (H (ODE.globalSolution H hLip (Yhat k) s) + μ)) -
        (∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)), (H (YX s ω) + μ) ∂nnvolume) =
        (∫ s in (0 : ℝ)..dt, (H (ODE.globalSolution H hLip (Yhat k) s) - H (Yhat k))) +
          dt * (H (Yhat k) - H (YX (gridTime T M k) ω)) -
          (∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
            (H (YX s ω) - H (YX (gridTime T M k) ω)) ∂nnvolume) := by
      have hc1 : Continuous (fun s ↦ H (ODE.globalSolution H hLip (Yhat k) s) + μ) :=
        (hLip.continuous.comp (ODE.continuous_globalSolution_apply H hLip (Yhat k))).add
          continuous_const
      have h1 : (∫ s in (0 : ℝ)..dt, (H (ODE.globalSolution H hLip (Yhat k) s) + μ)) -
          dt * (H (Yhat k) + μ) =
          ∫ s in (0 : ℝ)..dt, (H (ODE.globalSolution H hLip (Yhat k) s) - H (Yhat k)) := by
        rw [show dt * (H (Yhat k) + μ) = ∫ _ in (0 : ℝ)..dt, (H (Yhat k) + μ) by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero],
          ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 dt) intervalIntegrable_const]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      have hc2 : IntegrableOn (fun s ↦ H (YX s ω) + μ)
          (Ioc (gridTime T M k) (gridTime T M (k + 1))) nnvolume :=
        (hcHμ.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hc2_c : IntegrableOn (fun _ : ℝ≥0 ↦ H (YX (gridTime T M k) ω) + μ)
          (Ioc (gridTime T M k) (gridTime T M (k + 1))) nnvolume :=
        integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
      have h2 : (∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)), (H (YX s ω) + μ) ∂nnvolume) -
          dt * (H (YX (gridTime T M k) ω) + μ) = ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
            (H (YX s ω) - H (YX (gridTime T M k) ω)) ∂nnvolume := by
        rw [show dt * (H (YX (gridTime T M k) ω) + μ) = ∫ _ in Ioc (gridTime T M k)
              (gridTime T M (k + 1)), (H (YX (gridTime T M k) ω) + μ) ∂nnvolume by
            rw [setIntegral_const, smul_eq_mul, nnvolume_real_Ioc_gridTime],
          ← integral_sub hc2 hc2_c]
        exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
      linarith
    let S₁ := ∑ k ∈ Finset.range m, (step (Yhat k) dt dt - ODE.globalSolution H hLip (Yhat k) dt)
    let S₂ := ∑ k ∈ Finset.range m,
      ∫ s in (0 : ℝ)..dt, (H (ODE.globalSolution H hLip (Yhat k) s) - H (Yhat k))
    let S₃ := ∑ k ∈ Finset.range m, dt * (H (Yhat k) - H (YX (gridTime T M k) ω))
    let S₄ := ∑ k ∈ Finset.range m, ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
      (H (YX s ω) - H (YX (gridTime T M k) ω)) ∂nnvolume
    have hdiff_eq : Yhat m - YX (gridTime T M m) ω = S₁ + S₂ + S₃ - S₄ := by
      have hsum_split : (∑ k ∈ Finset.range m,
            ∫ s in (0 : ℝ)..dt, (H (ODE.globalSolution H hLip (Yhat k) s) + μ)) -
          (∑ k ∈ Finset.range m,
            ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)), (H (YX s ω) + μ) ∂nnvolume) =
          S₂ + S₃ - S₄ := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [hcell, Finset.sum_sub_distrib, Finset.sum_add_distrib]; dsimp only [S₂, S₃, S₄]
      change discreteY g w₀ μ x₀ step T M B m ω - YX (gridTime T M m) ω = _
      rw [hrep, hYX_int (gridTime T M m), hpart_YX]; dsimp only [Yhat, S₁] at hsum_split ⊢; linarith
    have : 0 ≤ 1 + B_Y := by linarith [(abs_nonneg _).trans (hsupY_le 0 (Nat.zero_le M))]
    have hb1 : |S₁| ≤ K * (T : ℝ) * (1 + B_Y) * dt :=
      (abs_sum_le_mul_T_gridStep hM hm (C := K * (1 + B_Y)) (by positivity)
        (u := fun k ↦ step (Yhat k) dt dt - ODE.globalSolution H hLip (Yhat k) dt) fun k hk ↦
        (hInt.2 (Yhat k) dt hdt_nn dt ⟨hdt_nn, le_rfl⟩).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((sqrt_one_add_sq_le _).trans (add_le_add_right
            (hsupY_le k ((Finset.mem_range.mp hk).le.trans hm)) 1)) hK_pos.le)
          (sq_nonneg dt))).trans_eq (by ring)
    have hb2 : |S₂| ≤ L_H * (L_H + |μ|) * (T : ℝ) * dt :=
      abs_sum_le_mul_T_gridStep hM hm (by positivity) fun k _ ↦ by
        have h := abs_integral_comp_globalSolution_sub_le hLip
          (abs_lampertiH_le hfg hw₀ μ) (Yhat k) hdt_nn; rwa [hLip_coe] at h
    have hb3 : |S₃| ≤ (L_H * dt) * ∑ k ∈ Finset.range m, |Yhat k - YX (gridTime T M k) ω| := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)).trans_eq
        (Finset.mul_sum _ _ _).symm
      rw [abs_mul, abs_of_nonneg hdt_nn]
      have hLk : |H (Yhat k) - H (YX (gridTime T M k) ω)| ≤
          L_H * |Yhat k - YX (gridTime T M k) ω| := by
        simpa only [Real.dist_eq, hLip_coe] using hLip.dist_le_mul (Yhat k) (YX (gridTime T M k) ω)
      linarith [mul_le_mul_of_nonneg_left hLk hdt_nn]
    have hb4 := hito_bd m hm
    have htri : |Yhat m - YX (gridTime T M m) ω| ≤ |S₁| + |S₂| + |S₃| + |S₄| := by
      rw [hdiff_eq]; linarith [abs_sub (S₁ + S₂ + S₃) S₄, abs_add_le (S₁ + S₂) S₃, abs_add_le S₁ S₂]
    rw [hA_err_eq]; dsimp only [S₄, H, YX, L_H, dt, hB] at hb4 ⊢; linarith
  have hCM : L_H * dt * (M : ℝ) = L_H * (T : ℝ) := by
    rw [show L_H * dt * (M : ℝ) = L_H * ((M : ℝ) * dt) by ring, mul_gridStep_eq_T hM]
  have hgron := le_mul_exp_max_of_le_add_sum hA_err_nn (mul_nonneg hLH_nn hdt_nn) hY_rec
  refine Finset.sup'_le _ _ fun m hm ↦ ?_
  have hm_le : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hLipInv : |discreteX l r g w₀ μ x₀ step T M B m ω - X (gridTime T M m) ω| ≤
      (lampertiInvLipConst l r g : ℝ) * |Yhat m - YX (gridTime T M m) ω| := by
    rw [discreteX_apply,
      ← lampertiInvOn_lampertiTransform hfg.diffusion hw₀ (hmemω (gridTime T M m))]
    simpa only [Real.dist_eq] using (lipschitzWith_lampertiInvOn hfg.diffusion hw₀).dist_le_mul
      (Yhat m) (YX (gridTime T M m) ω)
  refine (hLipInv.trans (mul_le_mul_of_nonneg_left (hgron m hm_le)
    (lampertiInvLipConst l r g).coe_nonneg)).trans_eq ?_
  rw [hCM]; dsimp only [discreteMajorant, A_err, dt, L_H, M_B]; ring

private lemma aemeasurable_discreteMajorant (hfg : IsLampertiCoeffs l r f g)
    {w₀ x₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStrongSDESolution ℱ B P l r f g x₀ X) (K : ℝ) (T : ℝ≥0) (M : ℕ) (μ γ : ℝ) :
    AEMeasurable (discreteMajorant hX.isItoProcess.isFilteredPreBrownian X
      l r f g w₀ x₀ K T M μ γ) P := by
  let hB := hX.isItoProcess.isFilteredPreBrownian; have hcB := hX.isItoProcess.ae_continuous_W
  have hbi := hX.brownianIntegrable_deriv_lampertiH hfg hw₀ μ
  have hMB : AEMeasurable (fun ω ↦ sSup ((fun t ↦ |B t ω|) '' Icc 0 T)) P := by
    simpa only [Real.rpow_one] using
      (integrable_sSup_abs_brownian_rpow hB.toIsPreBrownianReal hcB T le_rfl).aemeasurable
  have hS : AEMeasurable (stochDoubleIntSup hB X l r f g w₀ μ T M) P := by
    change AEMeasurable (fun ω ↦ (Finset.range (M + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩ fun n ↦
        |∑ k ∈ Finset.range n, ∫ s in Ioc (gridTime T M k) (gridTime T M (k + 1)),
          (hB.itoIntegral (fun τ ω' ↦ deriv (lampertiH l r f g w₀ μ)
              (lampertiTransform g w₀ (X τ ω'))) s ω -
            hB.itoIntegral (fun τ ω' ↦ deriv (lampertiH l r f g w₀ μ)
              (lampertiTransform g w₀ (X τ ω'))) (gridTime T M k) ω) ∂nnvolume|) P
    simpa only [Real.rpow_one] using
      (integrable_finset_sup_sum_stochDoubleInt_rpow hB hcB hbi (lampertiHConst_nonneg l r f g w₀)
        (fun _ _ ↦ abs_deriv_lampertiH_le hfg hw₀ μ _) T M le_rfl).aemeasurable
  change AEMeasurable (fun ω ↦
    (lampertiInvLipConst l r g : ℝ) * Real.exp (lampertiHConst l r f g w₀ * (T : ℝ)) *
      (discreteDriftConst l r f g w₀ x₀ K T μ γ * (gridStep T M : ℝ) +
        (max K 0 * (T : ℝ) * Real.exp γ) * (gridStep T M : ℝ) *
          sSup ((fun t ↦ |B t ω|) '' Icc 0 T) +
        stochDoubleIntSup hB X l r f g w₀ μ T M ω)) P
  exact ((aemeasurable_const.add (hMB.const_mul _)).add hS).const_mul _

private lemma integrable_and_lp_discreteMajorant (hfg : IsLampertiCoeffs l r f g)
    {w₀ x₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) {X : ℝ≥0 → Ω → ℝ} (hX : IsStrongSDESolution ℱ B P l r f g x₀ X)
    (K : ℝ) (T : ℝ≥0) (M : ℕ) (μ γ : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ (discreteMajorant hX.isItoProcess.isFilteredPreBrownian X
        l r f g w₀ x₀ K T M μ γ ω) ^ p) P ∧
      (∫ ω, (discreteMajorant hX.isItoProcess.isFilteredPreBrownian X
          l r f g w₀ x₀ K T M μ γ ω) ^ p ∂P) ^ (1 / p) ≤
        discreteErrorConst p l r f g w₀ x₀ K T μ γ * (gridStep T M : ℝ) := by
  let hB := hX.isItoProcess.isFilteredPreBrownian; have hcB := hX.isItoProcess.ae_continuous_W
  have := (hB.hasLaw_eval 0).isProbabilityMeasure; have hp_pos : 0 < p := zero_lt_one.trans_le hp
  let L_H := lampertiHConst l r f g w₀; have hLH_nn : 0 ≤ L_H := lampertiHConst_nonneg l r f g w₀
  let dt : ℝ := (gridStep T M : ℝ); have hdt_nn : 0 ≤ dt := (gridStep T M).coe_nonneg
  let C_pre : ℝ := (lampertiInvLipConst l r g : ℝ) * Real.exp (L_H * (T : ℝ))
  have hCpre_nn : 0 ≤ C_pre := by positivity
  let C_det : ℝ := discreteDriftConst l r f g w₀ x₀ K T μ γ
  have hCdet_nn : 0 ≤ C_det := discreteDriftConst_nonneg l r f g w₀ x₀ K T μ γ
  let C_BM : ℝ := max K 0 * (T : ℝ) * Real.exp γ; have hCBM_nn : 0 ≤ C_BM := by positivity
  have hbi := hX.brownianIntegrable_deriv_lampertiH hfg hw₀ μ
  let M_B (ω : Ω) : ℝ := sSup ((fun t ↦ |B t ω|) '' Icc 0 T)
  let S_stoch (ω : Ω) : ℝ := stochDoubleIntSup hB X l r f g w₀ μ T M ω
  have hMB_int := integrable_sSup_abs_brownian_rpow hB.toIsPreBrownianReal hcB T hp
  have hMB_le := integral_sSup_abs_brownian_rpow_le hB.toIsPreBrownianReal hcB T hp
  have hS_int : Integrable (fun ω ↦ (S_stoch ω) ^ p) P :=
    integrable_finset_sup_sum_stochDoubleInt_rpow hB hcB hbi hLH_nn
      (fun _ _ ↦ abs_deriv_lampertiH_le hfg hw₀ μ _) T M hp
  have hS_le : ∫ ω, (S_stoch ω) ^ p ∂P ≤ bdgConst p * L_H ^ p * (T : ℝ) ^ (p / 2) * dt ^ p :=
    integral_finset_sup_sum_stochDoubleInt_rpow_le hB hcB hbi hLH_nn
      (fun _ _ ↦ abs_deriv_lampertiH_le hfg hw₀ μ _) T M hp
  let dom (ω : Ω) : ℝ :=
    C_pre ^ p * 3 ^ p * ((C_det * dt) ^ p + (C_BM * dt) ^ p * (M_B ω) ^ p + (S_stoch ω) ^ p)
  have hdom_int : Integrable dom P := (((integrable_const ((C_det * dt) ^ p)).add
    (hMB_int.const_mul ((C_BM * dt) ^ p))).add hS_int).const_mul (C_pre ^ p * 3 ^ p)
  have hmaj_le_dom (ω : Ω) :
      (discreteMajorant hB X l r f g w₀ x₀ K T M μ γ ω) ^ p ≤ dom ω := by
    have hMB_nn : 0 ≤ M_B ω := Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _
    have hS_nn : 0 ≤ S_stoch ω := stochDoubleIntSup_nonneg hB X l r f g w₀ μ T M ω
    have h3 := add_three_rpow_le (mul_nonneg hCdet_nn hdt_nn)
      (mul_nonneg (mul_nonneg hCBM_nn hdt_nn) hMB_nn) hS_nn hp_pos.le
    have hmaj_eq : discreteMajorant hB X l r f g w₀ x₀ K T M μ γ ω =
        C_pre * (C_det * dt + C_BM * dt * M_B ω + S_stoch ω) := rfl
    rw [hmaj_eq, Real.mul_rpow hCpre_nn (by positivity)]
    exact (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hCpre_nn p)).trans_eq
      (by rw [Real.mul_rpow (mul_nonneg hCBM_nn hdt_nn) hMB_nn]; dsimp only [dom]; ring)
  have hmaj_int : Integrable
      (fun ω ↦ (discreteMajorant hB X l r f g w₀ x₀ K T M μ γ ω) ^ p) P :=
    hdom_int.mono' (((measurable_id.pow_const p).comp_aemeasurable
      (aemeasurable_discreteMajorant hfg hw₀ hX K T M μ γ)).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg
          (discreteMajorant_nonneg hB X l r f g w₀ x₀ K T M μ γ ω) p)]; exact hmaj_le_dom ω)
  refine ⟨hmaj_int, ?_⟩
  let K_p : ℝ := C_det ^ p + C_BM ^ p * brownianSupMomentConst p T +
    bdgConst p * L_H ^ p * (T : ℝ) ^ (p / 2)
  have hKp_nn : 0 ≤ K_p := by
    have := brownianSupMomentConst_nonneg p T; have := bdgConst_nonneg p
    dsimp only [K_p]; positivity
  have hint_dom_le : ∫ ω, dom ω ∂P ≤ (discreteErrorConst p l r f g w₀ x₀ K T μ γ * dt) ^ p := by
    have hi_a := integrable_const (μ := P) ((C_det * dt) ^ p)
    have hi_b : Integrable (fun ω ↦ (C_BM * dt) ^ p * (M_B ω) ^ p) P :=
      hMB_int.const_mul ((C_BM * dt) ^ p)
    have had1 := integral_add (hi_a.add hi_b) hS_int; have had2 := integral_add hi_a hi_b
    dsimp only [Pi.add_apply] at had1 had2
    have h_int_eq : ∫ ω, dom ω ∂P = C_pre ^ p * 3 ^ p *
        ((C_det * dt) ^ p + (C_BM * dt) ^ p * (∫ ω, (M_B ω) ^ p ∂P) + ∫ ω, (S_stoch ω) ^ p ∂P) := by
      dsimp only [dom]; rw [integral_const_mul, had1, had2, integral_const, probReal_univ, one_smul,
        integral_const_mul]
    have h_inner_le : (C_det * dt) ^ p + (C_BM * dt) ^ p * (∫ ω, (M_B ω) ^ p ∂P) +
        ∫ ω, (S_stoch ω) ^ p ∂P ≤ K_p * dt ^ p := by
      rw [Real.mul_rpow hCdet_nn hdt_nn, Real.mul_rpow hCBM_nn hdt_nn]
      have h1 : C_BM ^ p * dt ^ p * (∫ ω, (M_B ω) ^ p ∂P) ≤
          C_BM ^ p * brownianSupMomentConst p T * dt ^ p :=
        (mul_le_mul_of_nonneg_left hMB_le (by positivity)).trans_eq (by ring)
      dsimp only [K_p]; linarith [hS_le]
    have hp1 : (3 * C_pre * K_p ^ (1 / p)) ^ p = C_pre ^ p * 3 ^ p * K_p := by
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hCpre_nn,
        ← Real.rpow_mul hKp_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]; ring
    have hdec : discreteErrorConst p l r f g w₀ x₀ K T μ γ = 3 * C_pre * K_p ^ (1 / p) := by
      rw [discreteErrorConst_def]; dsimp only [C_pre, K_p, C_det, L_H]; ring
    have h_rhs_eq : C_pre ^ p * 3 ^ p * (K_p * dt ^ p) =
        (discreteErrorConst p l r f g w₀ x₀ K T μ γ * dt) ^ p := by
      rw [hdec, Real.mul_rpow (by positivity) hdt_nn, hp1]; ring
    rw [h_int_eq, ← h_rhs_eq]; exact mul_le_mul_of_nonneg_left h_inner_le (by positivity)
  have h_nn_int : 0 ≤ ∫ ω, (discreteMajorant hB X l r f g w₀ x₀ K T M μ γ ω) ^ p ∂P :=
    integral_nonneg fun ω ↦
      Real.rpow_nonneg (discreteMajorant_nonneg hB X l r f g w₀ x₀ K T M μ γ ω) p
  have h_rhs_nn := mul_nonneg (discreteErrorConst_nonneg p l r f g w₀ x₀ K T μ γ) hdt_nn
  exact (Real.rpow_le_rpow h_nn_int
    ((integral_mono hmaj_int hdom_int hmaj_le_dom).trans hint_dom_le) (by positivity)).trans_eq
    (by rw [← Real.rpow_mul h_rhs_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one])

/-- $L^1(P)$ integrability of the $p$-th power ($p \ge 1$) of the maximal grid error when
`y₀ ↦ step y₀ dt dt` is Borel measurable. -/
theorem discreteScheme_integrable_sup_error_rpow (hfg : IsLampertiCoeffs l r f g)
    {w₀ x₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) {X : ℝ≥0 → Ω → ℝ} (hX : IsStrongSDESolution ℱ B P l r f g x₀ X)
    (μ : ℝ) {step : ℝ → ℝ → ℝ → ℝ} (hstep_meas : ∀ dt, Measurable (fun y₀ ↦ step y₀ dt dt))
    (T : ℝ≥0) (M : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ ((Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
      (fun m ↦ |discreteX l r g w₀ μ x₀ step T M B m ω - X (gridTime T M m) ω|)) ^ p) P := by
  have hB := hX.isItoProcess.isFilteredPreBrownian
  have := (hB.hasLaw_eval 0).isProbabilityMeasure; have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hB_meas : ∀ t, AEMeasurable (B t) P := fun _ ↦ hB.adapted.measurable.aemeasurable
  have hX_meas : ∀ t, AEMeasurable (X t) P := fun t ↦
    ((hX.isItoProcess.stronglyAdapted_X t).mono (ℱ.le t)).measurable.aemeasurable
  have hsup_meas := aemeasurable_finset_sup' (Finset.range (M + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩ fun m _ ↦
      continuous_abs.measurable.comp_aemeasurable ((aemeasurable_discreteX hfg.diffusion hw₀ μ x₀
        hstep_meas T M hB_meas m).sub (hX_meas (gridTime T M m)))
  refine (integrable_const ((r - l) ^ p)).mono'
    ((measurable_id.pow_const p).comp_aemeasurable hsup_meas).aestronglyMeasurable
    (hX.ae_mem_Ioo.mono fun ω hmem ↦ ?_)
  have hnn := finset_sup'_abs_nonneg (M := M)
    fun m ↦ discreteX l r g w₀ μ x₀ step T M B m ω - X (gridTime T M m) ω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn p)]
  refine Real.rpow_le_rpow hnn (Finset.sup'_le _ _ fun m _ ↦ ?_) hp_pos.le
  have hd := discreteX_mem_Ioo hfg.diffusion hw₀ μ x₀ step T M B m ω
  have hx := hmem (gridTime T M m)
  exact abs_le.mpr ⟨by linarith [hd.1, hx.2], by linarith [hd.2, hx.1]⟩

/-- **Order-$1$ strong $L^p(\Omega)$ convergence** of the fully discrete boundary-preserving
Lamperti-splitting scheme: for every $p \ge 1$ and $M > 0$ satisfying $K T \Delta t \le \gamma$,
$(\mathbb{E}[\sup_{0 \le m \le M} |\hat{X}^{\mathrm{LS}}_m - X(t_m)|^p])^{1/p} \le C\,\Delta t$. -/
theorem discreteScheme_lp_error_le (hfg : IsLampertiCoeffs l r f g)
    {w₀ x₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStrongSDESolution ℱ B P l r f g x₀ X) (μ : ℝ) {K : ℝ} {step : ℝ → ℝ → ℝ → ℝ}
    (hInt : IsLocalOrderTwoIntegrator (lampertiH l r f g w₀ μ)
      (lipschitzWith_lampertiH hfg hw₀ μ) K step)
    (hstep_meas : ∀ dt, Measurable (fun y₀ ↦ step y₀ dt dt))
    (T : ℝ≥0) {M : ℕ} (hM : 0 < M) {γ : ℝ} (hγ : 0 < γ)
    (hstep_le : K * (T : ℝ) * (gridStep T M : ℝ) ≤ γ) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, ((Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
        (fun m ↦ |discreteX l r g w₀ μ x₀ step T M B m ω - X (gridTime T M m) ω|)) ^ p ∂P) ^
        (1 / p) ≤ discreteErrorConst p l r f g w₀ x₀ K T μ γ * (gridStep T M : ℝ) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have herr_int := discreteScheme_integrable_sup_error_rpow hfg hw₀ hX μ hstep_meas T M hp
  obtain ⟨hmaj_int, hmaj_lp⟩ := integrable_and_lp_discreteMajorant hfg hw₀ hX K T M μ γ hp
  have hae_le := ae_sup_discreteX_sub_le_majorant hfg hw₀ hX μ hInt T hM hγ hstep_le
  have herr_nn (ω : Ω) := finset_sup'_abs_nonneg (M := M)
    fun m ↦ discreteX l r g w₀ μ x₀ step T M B m ω - X (gridTime T M m) ω
  have hint_le := integral_mono_ae herr_int hmaj_int
    (hae_le.mono fun ω hω ↦ Real.rpow_le_rpow (herr_nn ω) hω hp_pos.le)
  exact (Real.rpow_le_rpow (integral_nonneg fun ω ↦ Real.rpow_nonneg (herr_nn ω) p)
    hint_le (by positivity)).trans hmaj_lp

/-- **Explicit Euler specialization of order-$1$ strong $L^p(\Omega)$ convergence**: `eulerStep`
satisfies the local order-$2$ integrator assumption and Borel measurability automatically for any
$K > 0$ with $L_H(L_H + |\mu|)/2 \le K$. -/
theorem eulerDiscreteScheme_lp_error_le (hfg : IsLampertiCoeffs l r f g)
    {w₀ x₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStrongSDESolution ℱ B P l r f g x₀ X) (μ : ℝ) {K : ℝ} (hK_pos : 0 < K)
    (hK : lampertiHConst l r f g w₀ * (lampertiHConst l r f g w₀ + |μ|) / 2 ≤ K)
    (T : ℝ≥0) {M : ℕ} (hM : 0 < M) {γ : ℝ} (hγ : 0 < γ)
    (hstep_le : K * (T : ℝ) * (gridStep T M : ℝ) ≤ γ) {p : ℝ} (hp : 1 ≤ p) :
    (∫ ω, ((Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
        (fun m ↦ |discreteX l r g w₀ μ x₀ (eulerStep (lampertiH l r f g w₀ μ)) T M B m ω -
          X (gridTime T M m) ω|)) ^ p ∂P) ^ (1 / p) ≤
      discreteErrorConst p l r f g w₀ x₀ K T μ γ * (gridStep T M : ℝ) := by
  have hLH_nn := lampertiHConst_nonneg l r f g w₀
  have hInt := isLocalOrderTwoIntegrator_euler (lipschitzWith_lampertiH hfg hw₀ μ)
    (abs_lampertiH_le hfg hw₀ μ) hK_pos (by simpa only [Real.coe_toNNReal _ hLH_nn] using hK)
  have hmeas : ∀ dt, Measurable (fun y₀ ↦ eulerStep (lampertiH l r f g w₀ μ) y₀ dt dt) :=
    fun dt ↦ (continuous_eulerStep (lipschitzWith_lampertiH hfg hw₀ μ).continuous dt dt).measurable
  exact discreteScheme_lp_error_le hfg hw₀ hX μ hInt hmeas T hM hγ hstep_le hp

/-- **Order-$(1 - \varepsilon)$ almost-sure pathwise convergence** of the fully discrete
Lamperti-splitting scheme: for every $\varepsilon > 0$, there exists a nonnegative random variable
$\zeta_\varepsilon$ with finite $p$-th moments for all $p \ge 1$ such that, almost surely, for
every $M > 0$ with $K T \Delta t \le \gamma$,
$\sup_{0 \le m \le M} |\hat{X}^{\mathrm{LS}}_m - X(t_m)| \le
\zeta_\varepsilon\,\Delta t^{1 - \varepsilon}$. -/
theorem discreteScheme_ae_error_le (hfg : IsLampertiCoeffs l r f g)
    {w₀ x₀ : ℝ} (hw₀ : w₀ ∈ Ioo l r) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStrongSDESolution ℱ B P l r f g x₀ X) (μ : ℝ) {K : ℝ} {step : ℝ → ℝ → ℝ → ℝ}
    (hInt : IsLocalOrderTwoIntegrator (lampertiH l r f g w₀ μ)
      (lipschitzWith_lampertiH hfg hw₀ μ) K step)
    {T : ℝ≥0} (hT : 0 < T) {γ : ℝ} (hγ : 0 < γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ : Ω → ℝ, AEMeasurable ζ P ∧ (∀ ω, 0 ≤ ζ ω) ∧
      (∀ p : ℝ, 1 ≤ p → Integrable (fun ω ↦ |ζ ω| ^ p) P) ∧
      ∀ᵐ ω ∂P, ∀ M : ℕ, 0 < M → K * (T : ℝ) * (gridStep T M : ℝ) ≤ γ →
        (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
          (fun m ↦ |discreteX l r g w₀ μ x₀ step T M B m ω - X (gridTime T M m) ω|) ≤
          ζ ω * (gridStep T M : ℝ) ^ (1 - ε) := by
  let hB := hX.isItoProcess.isFilteredPreBrownian; have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let M₀ : ℕ := max 1 ⌈K * (T : ℝ) ^ 2 / γ⌉₊; have hM₀ : 1 ≤ M₀ := le_max_left _ _
  let U (M : ℕ) (ω : Ω) : ℝ := discreteMajorant hB X l r f g w₀ x₀ K T M μ γ ω
  have hU_rate : ∀ p : ℝ, 1 ≤ p → ∃ C ≥ 0, ∀ M ≥ M₀,
      (∫ ω, (U M ω) ^ p ∂P) ^ (1 / p) ≤ C * ((T : ℝ) / (M : ℝ)) ^ (1 : ℝ) ∧
        Integrable (fun ω ↦ (U M ω) ^ p) P := fun p hp ↦
    ⟨discreteErrorConst p l r f g w₀ x₀ K T μ γ,
      discreteErrorConst_nonneg p l r f g w₀ x₀ K T μ γ, fun M _ ↦ by
        obtain ⟨hint, hlp⟩ := integrable_and_lp_discreteMajorant hfg hw₀ hX K T M μ γ hp
        exact ⟨by simpa only [Real.rpow_one, gridStep_def, NNReal.coe_div, NNReal.coe_natCast] using
          hlp, hint⟩⟩
  obtain ⟨ζ, hζ_nn, hζ_int, hζ_ae⟩ := exists_ae_bound_of_lp_rate (NNReal.coe_pos.mpr hT)
    zero_lt_one hM₀ (fun M _ ω ↦ discreteMajorant_nonneg hB X l r f g w₀ x₀ K T M μ γ ω)
    (fun M _ ↦ aemeasurable_discreteMajorant hfg hw₀ hX K T M μ γ) hU_rate hε
  have hζ_meas : AEMeasurable ζ P := by
    have hi1 := hζ_int 1 le_rfl
    rw [show (fun ω ↦ |ζ ω| ^ (1 : ℝ)) = ζ from funext fun ω ↦ by
      rw [Real.rpow_one, abs_of_nonneg (hζ_nn ω)]] at hi1; exact hi1.aemeasurable
  have hae_dom : ∀ᵐ ω ∂P, ∀ M : ℕ, 0 < M → K * (T : ℝ) * (gridStep T M : ℝ) ≤ γ →
      (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
        (fun m ↦ |discreteX l r g w₀ μ x₀ step T M B m ω - X (gridTime T M m) ω|) ≤ U M ω := by
    rw [ae_all_iff]; intro M; by_cases hcond : 0 < M ∧ K * (T : ℝ) * (gridStep T M : ℝ) ≤ γ
    · exact (ae_sup_discreteX_sub_le_majorant hfg hw₀ hX μ hInt T hcond.1 hγ hcond.2).mono
        fun _ hω _ _ ↦ hω
    · exact .of_forall fun _ hM hle ↦ absurd ⟨hM, hle⟩ hcond
  refine ⟨ζ, hζ_meas, hζ_nn, hζ_int, ?_⟩
  filter_upwards [hae_dom, hζ_ae] with ω hdom hrate M hM hstep_le
  have hM_ge : M₀ ≤ M := max_le (Nat.succ_le_of_lt hM) (Nat.ceil_le.mpr <| by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM; rw [div_le_iff₀ hγ]
    have hstep' : K * (T : ℝ) * ((T : ℝ) / (M : ℝ)) ≤ γ := by
      simpa only [gridStep_def, NNReal.coe_div, NNReal.coe_natCast] using hstep_le
    calc K * (T : ℝ) ^ 2 = (M : ℝ) * (K * (T : ℝ) * ((T : ℝ) / (M : ℝ))) := by
            field_simp [hM_pos.ne']
      _ ≤ (M : ℝ) * γ := mul_le_mul_of_nonneg_left hstep' hM_pos.le)
  exact (hdom M hM hstep_le).trans ((hrate M hM_ge).trans_eq
    (by rw [gridStep_def, NNReal.coe_div, NNReal.coe_natCast]))

end Convergence

/-- **Concrete Wiener-space realization for the SIS epidemic SDE** on $(0, 1)$: standard Wiener
space carries a strong solution and explicit Euler Lamperti-splitting scheme that remains in
$(0, 1)$ and achieves strong $L^2(\Omega)$ rate $O(\Delta t)$ and pathwise rate
$O(\Delta t^{1/2})$. -/
theorem exists_wienerSpace_sis_eulerDiscreteScheme :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (B X : ℝ≥0 → Ω → ℝ) (step : ℝ → ℝ → ℝ → ℝ) (M₀ : ℕ) (C : ℝ) (ζ : Ω → ℝ),
      Nontrivial Ω ∧ 0 < M₀ ∧ 0 ≤ C ∧ Integrable (fun ω ↦ |ζ ω| ^ (2 : ℝ)) P ∧
      IsStrongSDESolution ℱ B P 0 1 (fun x ↦ x * (1 - x)) (fun x ↦ 1 * x * (1 - x)) (1 / 2) X ∧
      (∀ M m ω, discreteX 0 1 (fun x ↦ 1 * x * (1 - x)) (1 / 2) 0 (1 / 2) step 1 M B m ω ∈
        Set.Ioo 0 1) ∧
      (∀ M ≥ M₀, (∫ ω, ((Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
          (fun m ↦ |discreteX 0 1 (fun x ↦ 1 * x * (1 - x)) (1 / 2) 0 (1 / 2) step 1 M B m ω -
            X (gridTime 1 M m) ω|)) ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) ≤ C * (gridStep 1 M : ℝ)) ∧
      (∀ᵐ ω ∂P, ∀ M ≥ M₀, (Finset.range (M + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
        (fun m ↦ |discreteX 0 1 (fun x ↦ 1 * x * (1 - x)) (1 / 2) 0 (1 / 2) step 1 M B m ω -
          X (gridTime 1 M m) ω|) ≤ ζ ω * (gridStep 1 M : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
  have hw₀ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨Ω, mΩ, P, hP, ℱ, B, X, hnt, _, hX, _⟩ :=
    exists_wienerSpace_strongSDESolution zero_lt_one hw₀
  let f : ℝ → ℝ := fun x ↦ x * (1 - x); let g : ℝ → ℝ := fun x ↦ 1 * x * (1 - x)
  have hfg : IsLampertiCoeffs 0 1 f g := isLampertiCoeffs_sis zero_lt_one
  let step := eulerStep (lampertiH 0 1 f g (1 / 2) 0); let L_H := lampertiHConst 0 1 f g (1 / 2)
  let K : ℝ := max 1 (L_H * (L_H + |0|) / 2)
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK_ge : L_H * (L_H + |(0 : ℝ)|) / 2 ≤ K := le_max_right _ _
  have hLH_nn := lampertiHConst_nonneg 0 1 f g (1 / 2)
  have hInt := isLocalOrderTwoIntegrator_euler (lipschitzWith_lampertiH hfg hw₀ 0)
    (abs_lampertiH_le hfg hw₀ 0) hK_pos (by simpa only [Real.coe_toNNReal _ hLH_nn] using hK_ge)
  let M₀ : ℕ := max 1 ⌈K⌉₊
  have hM₀_pos : 0 < M₀ := Nat.lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hstep_le : ∀ M ≥ M₀, K * ((1 : ℝ≥0) : ℝ) * (gridStep 1 M : ℝ) ≤ 1 := fun M hM ↦ by
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (hM₀_pos.trans_le hM)
    have hceil := (Nat.le_ceil K).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hM))
    rw [gridStep_def, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast, mul_one, mul_div_assoc',
      mul_one, div_le_one hM_rpos]; exact hceil
  obtain ⟨ζ, _, _, hζ_int, hζ_ae⟩ := discreteScheme_ae_error_le hfg hw₀ hX 0 hInt
    (T := 1) zero_lt_one zero_lt_one (ε := 1 / 2) (by norm_num)
  exact ⟨Ω, mΩ, P, hP, ℱ, B, X, step, M₀, discreteErrorConst 2 0 1 f g (1 / 2) (1 / 2) K 1 0 1, ζ,
    hnt, hM₀_pos, discreteErrorConst_nonneg 2 0 1 f g (1 / 2) (1 / 2) K 1 0 1,
    hζ_int 2 one_le_two, hX,
    fun M m ω ↦ discreteX_mem_Ioo hfg.diffusion hw₀ 0 (1 / 2) step 1 M B m ω,
    fun M hM ↦ eulerDiscreteScheme_lp_error_le hfg hw₀ hX 0 hK_pos hK_ge 1 (hM₀_pos.trans_le hM)
      zero_lt_one (hstep_le M hM) one_le_two,
    hζ_ae.mono fun ω hω M hM ↦ hω M (hM₀_pos.trans_le hM) (hstep_le M hM)⟩

end Papers.arxiv_2308_04075

end
end
