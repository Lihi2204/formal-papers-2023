module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Adriana C. Briozzo,
   Stanislav N. Kharin, Targyn A. Nauryz, "Mathematical model of thermal phenomena of closure
   electrical contact with Joule heat source and nonlinear thermal coefficients",
   arXiv:2311.03165, https://arxiv.org/abs/2311.03165, DOI:
   https://doi.org/10.1016/j.ijnonlinmec.2023.104568. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03165.LiquidModuli

/-!
# Liquid-Phase A Priori Bounds and Lipschitz Kernel Estimates

A priori bounds and quantitative Lipschitz kernel estimates for `StefanJoule.integE1`,
`StefanJoule.chi1`, `StefanJoule.auxI`, and `StefanJoule.phi1` in Section 3 of Julieta Bollati,
Adriana C. Briozzo, Stanislav N. Kharin, and Targyn A. Nauryz, *Mathematical model of thermal
phenomena of closure electrical contact with Joule heat source and nonlinear thermal coefficients*
(`arXiv:2311.03165`, `BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`,
lines 448–540 and 599–680).

## Main declarations

* **Integrability and kernel bounds**: `StefanJoule.integrable_chi1_Icc`,
  `StefanJoule.integE1_bounds`, `StefanJoule.chi1_le_auxH`, `StefanJoule.auxI_bounds`.
* **Lipschitz kernel estimates**: `StefanJoule.abs_integE1_sub_le`,
  `StefanJoule.abs_chi1_sub_le`, `StefanJoule.abs_phi1_sub_le`,
  `StefanJoule.abs_phi1_sub_phi1_sub_le`.

## Source correspondence

`BoBrKhaNa-Arxiv-6-11-2023-JouleSource.tex`:
* `\label{lem1}` (`\eqref{56}`, `\eqref{58}`): `StefanJoule.integE1_bounds`,
  `StefanJoule.chi1_le_auxH`.
* `\label{lem2}` (`\eqref{600}`, `\eqref{60a}`): `StefanJoule.abs_integE1_sub_le`,
  `StefanJoule.abs_chi1_sub_le`.
* `\label{lem3}` (`\eqref{62}`): `StefanJoule.abs_phi1_sub_le`,
  `StefanJoule.abs_phi1_sub_phi1_sub_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace Papers.arxiv_2311_03165
namespace StefanJoule

/-! ### Private integrability and exponential helpers -/

private lemma lip_nonneg {f : ℝ → ℝ} {C : ℝ} (hf : ∀ x y, |f x - f y| ≤ C * |x - y|) : 0 ≤ C := by
  simpa using (abs_nonneg (f 1 - f 0)).trans (hf 1 0)

private lemma intervalIntegral_id_eq {a b : ℝ} : ∫ v in a..b, v = (b ^ 2 - a ^ 2) / 2 := by
  have hd : ∀ v ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) v v := fun v _ ↦
    ((hasDerivAt_pow 2 v).div_const 2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable a b)]
  ring

private lemma integrable_inv_sq_Icc {α₀ η₁ η₂ : ℝ} (hα₀ : 0 < α₀) (h₁ : α₀ ≤ η₁) (h₂ : η₁ ≤ η₂) :
    IntervalIntegrable (fun v : ℝ ↦ (v ^ 2)⁻¹) volume η₁ η₂ :=
  ((continuousOn_pow 2).inv₀ (s := Set.Icc η₁ η₂)
    fun _ hv ↦ pow_ne_zero 2 (hα₀.trans_le (h₁.trans hv.1)).ne').intervalIntegrable_of_Icc h₂

private lemma integrable_one_sub_sq_div_sq_Icc {α₀ η₁ η₂ : ℝ} (hα₀ : 0 < α₀)
    (h₁ : α₀ ≤ η₁) (h₂ : η₁ ≤ η₂) :
    IntervalIntegrable (fun v : ℝ ↦ (v ^ 2 - α₀ ^ 2) / v ^ 2) volume η₁ η₂ :=
  (((continuousOn_pow 2).sub continuousOn_const).div (continuousOn_pow 2) (s := Set.Icc η₁ η₂)
    fun _ hv ↦ pow_ne_zero 2 (hα₀.trans_le (h₁.trans hv.1)).ne').intervalIntegrable_of_Icc h₂

private lemma integrable_NL_mul_id {N₁ L₁ u₁ : ℝ → ℝ} {α₀ η : ℝ}
    (hαη : α₀ ≤ η) (hLpos : ∀ x, 0 < L₁ x)
    (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hu₁ : ContinuousOn u₁ (Set.Icc α₀ η)) :
    IntervalIntegrable (fun v ↦ v * (N₁ (u₁ v) / L₁ (u₁ v))) volume α₀ η :=
  (continuousOn_id.mul ((hcN₁.continuousOn.comp hu₁ (mapsTo_image _ _)).div
    (hcL₁.continuousOn.comp hu₁ (mapsTo_image _ _))
    fun v _ ↦ (hLpos (u₁ v)).ne')).intervalIntegrable_of_Icc hαη

/-- Interval integrability of the `chi1` integrand on `[α₀, η]` for globally continuous profiles. -/
theorem integrable_chi1_Icc {a α₀ η : ℝ} {N₁ L₁ u : ℝ → ℝ}
    (hα₀ : 0 < α₀) (hαη : α₀ ≤ η) (hLpos : ∀ x, 0 < L₁ x)
    (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hu : Continuous u) :
    IntervalIntegrable (fun v ↦ integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v))) volume α₀ η :=
  ((continuous_integE1_of_continuous a α₀ hu hcN₁ hcL₁ hLpos).continuousOn.div
    ((continuousOn_pow 2).mul (hcL₁.comp hu).continuousOn) (s := Set.Icc α₀ η)
    fun _ hv ↦ mul_ne_zero (pow_ne_zero 2 (hα₀.trans_le hv.1).ne')
      (hLpos _).ne').intervalIntegrable_of_Icc hαη

private lemma integrable_auxI_Icc {a α₀ v : ℝ} {N₁ L₁ K₁ u : ℝ → ℝ}
    (hα₀ : 0 < α₀) (h₁ : α₀ ≤ v) (hLpos : ∀ x, 0 < L₁ x)
    (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hcK₁ : Continuous K₁) (hu : Continuous u) :
    IntervalIntegrable (fun s ↦ K₁ (u s) / (s ^ 2 * integE1 a N₁ L₁ α₀ u s)) volume α₀ v :=
  ((hcK₁.comp hu).continuousOn.div ((continuousOn_pow 2).mul
    (continuous_integE1_of_continuous a α₀ hu hcN₁ hcL₁ hLpos).continuousOn) (s := Set.Icc α₀ v)
    fun _ hs ↦ mul_ne_zero (pow_ne_zero 2 (hα₀.trans_le hs.1).ne')
      (integE1_pos _ _ _ _ _ _).ne').intervalIntegrable_of_Icc h₁

private lemma exp_neg_le_integE1 {a N_M L_m α₀ η : ℝ} {N₁ L₁ u₁ : ℝ → ℝ}
    (hα₀ : 0 ≤ α₀) (hαη : α₀ ≤ η) (hLm : 0 < L_m) (hNM : 0 ≤ N_M)
    (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, N₁ x ≤ N_M)
    (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hu₁ : ContinuousOn u₁ (Set.Icc α₀ η)) :
    Real.exp (-a ^ 2 * (N_M / L_m) * (η ^ 2 - α₀ ^ 2)) ≤ integE1 a N₁ L₁ α₀ u₁ η := by
  have hle : ∫ v in α₀..η, v * (N₁ (u₁ v) / L₁ (u₁ v)) ≤ ∫ v in α₀..η, (N_M / L_m) * v := by
    refine intervalIntegral.integral_mono_on hαη
      (integrable_NL_mul_id hαη (fun x ↦ hLm.trans_le (hL₁ x)) hcN₁ hcL₁ hu₁)
      ((continuous_id.const_mul (N_M / L_m)).intervalIntegrable _ _) fun v hv ↦ ?_
    calc v * (N₁ (u₁ v) / L₁ (u₁ v)) ≤ v * (N_M / L_m) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ hNM (hN₁ _) hLm (hL₁ _)) (hα₀.trans hv.1)
      _ = (N_M / L_m) * v := by ring
  rw [intervalIntegral.integral_const_mul, intervalIntegral_id_eq] at hle
  rw [integE1_def, Real.exp_le_exp]
  have hmul := mul_le_mul_of_nonpos_left hle (show -2 * a ^ 2 ≤ 0 by nlinarith [sq_nonneg a])
  linarith

private lemma integE1_le_one_of_nonneg {a α₀ η : ℝ} {N₁ L₁ u₁ : ℝ → ℝ}
    (hα₀ : 0 ≤ α₀) (hαη : α₀ ≤ η) (hLpos : ∀ x, 0 < L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x) :
    integE1 a N₁ L₁ α₀ u₁ η ≤ 1 := by
  rw [integE1_def, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg a])
    (intervalIntegral.integral_nonneg hαη fun v hv ↦
      mul_nonneg (hα₀.trans hv.1) (div_nonneg (hN₁ _) (hLpos _).le))

/-! ### Kernel bounds and Lipschitz estimates -/

/-- Two-sided exponential bounds on `StefanJoule.integE1` from coefficient bounds. -/
theorem integE1_bounds {a N_m N_M L_m L_M α₀ η : ℝ} {N₁ L₁ u₁ : ℝ → ℝ}
    (hα₀ : 0 ≤ α₀) (hαη : α₀ ≤ η) (hLm : 0 < L_m) (hNm : 0 ≤ N_m)
    (hL₁ : ∀ x, L_m ≤ L₁ x ∧ L₁ x ≤ L_M) (hN₁ : ∀ x, N_m ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hu₁ : ContinuousOn u₁ (Set.Icc α₀ η)) :
    Real.exp (-a ^ 2 * (N_M / L_m) * (η ^ 2 - α₀ ^ 2)) ≤ integE1 a N₁ L₁ α₀ u₁ η ∧
      integE1 a N₁ L₁ α₀ u₁ η ≤ Real.exp (-a ^ 2 * (N_m / L_M) * (η ^ 2 - α₀ ^ 2)) := by
  have hNM : 0 ≤ N_M := hNm.trans ((hN₁ 0).1.trans (hN₁ 0).2)
  have hLpos : ∀ x, 0 < L₁ x := fun x ↦ hLm.trans_le (hL₁ x).1
  refine ⟨exp_neg_le_integE1 hα₀ hαη hLm hNM (fun x ↦ (hL₁ x).1) (fun x ↦ (hN₁ x).2)
    hcN₁ hcL₁ hu₁, ?_⟩
  have hle : ∫ v in α₀..η, (N_m / L_M) * v ≤ ∫ v in α₀..η, v * (N₁ (u₁ v) / L₁ (u₁ v)) := by
    refine intervalIntegral.integral_mono_on hαη
      ((continuous_id.const_mul (N_m / L_M)).intervalIntegrable _ _)
      (integrable_NL_mul_id hαη hLpos hcN₁ hcL₁ hu₁) fun v hv ↦ ?_
    have hdiv := div_le_div₀ (hNm.trans (hN₁ (u₁ v)).1) (hN₁ (u₁ v)).1 (hLpos (u₁ v))
      (hL₁ (u₁ v)).2
    calc (N_m / L_M) * v = v * (N_m / L_M) := by ring
      _ ≤ v * (N₁ (u₁ v) / L₁ (u₁ v)) := mul_le_mul_of_nonneg_left hdiv (hα₀.trans hv.1)
  rw [intervalIntegral.integral_const_mul, intervalIntegral_id_eq] at hle
  rw [integE1_def, Real.exp_le_exp]
  have hmul := mul_le_mul_of_nonpos_left hle (show -2 * a ^ 2 ≤ 0 by nlinarith [sq_nonneg a])
  linarith

/-- Upper bound on `StefanJoule.chi1` in terms of `StefanJoule.auxH`. -/
theorem chi1_le_auxH {a N_m N_M L_m L_M α₀ η : ℝ} {N₁ L₁ u₁ : ℝ → ℝ}
    (ha : 0 < a) (hα₀ : 0 < α₀) (hαη : α₀ ≤ η) (hLm : 0 < L_m) (hNm : 0 < N_m)
    (hL₁ : ∀ x, L_m ≤ L₁ x ∧ L₁ x ≤ L_M) (hN₁ : ∀ x, N_m ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hu₁ : ContinuousOn u₁ (Set.Icc α₀ η)) :
    chi1 a N₁ L₁ α₀ u₁ η ≤
      (a * Real.exp (a ^ 2 * (N_m / L_M) * α₀ ^ 2) / L_m) * √(N_m / L_M) *
        auxH a η N_m L_M α₀ := by
  have hLpos : ∀ x, 0 < L₁ x := fun x ↦ hLm.trans_le (hL₁ x).1
  have hLM : 0 < L_M := hLm.trans_le ((hL₁ 0).1.trans (hL₁ 0).2)
  have hE_cont : ContinuousOn (integE1 a N₁ L₁ α₀ u₁) (Set.Icc α₀ η) := by
    rw [funext fun v ↦ integE1_def a N₁ L₁ α₀ u₁ v]
    have hprim := intervalIntegral.continuousOn_primitive_interval'
      (integrable_NL_mul_id hαη hLpos hcN₁ hcL₁ hu₁) (a := α₀) left_mem_uIcc
    rw [Set.uIcc_of_le hαη] at hprim
    exact Real.continuous_exp.continuousOn.comp (continuousOn_const.mul hprim) fun _ _ ↦ mem_univ _
  have hf_int : IntervalIntegrable
      (fun v ↦ integE1 a N₁ L₁ α₀ u₁ v / (v ^ 2 * L₁ (u₁ v))) volume α₀ η :=
    (hE_cont.div ((continuousOn_pow 2).mul (hcL₁.continuousOn.comp hu₁ (mapsTo_image _ _)))
      (s := Set.Icc α₀ η) fun _ hv ↦
      mul_ne_zero (pow_ne_zero 2 (hα₀.trans_le hv.1).ne') (hLpos _).ne').intervalIntegrable_of_Icc
      hαη
  have hb_int : IntervalIntegrable (fun v ↦ (Real.exp (a ^ 2 * (N_m / L_M) * α₀ ^ 2) / L_m) *
      (Real.exp (-a ^ 2 * (N_m / L_M) * v ^ 2) / v ^ 2)) volume α₀ η :=
    (continuousOn_const.mul ((Real.continuous_exp.continuousOn.comp
      (continuousOn_const.mul (continuousOn_pow 2)) fun _ _ ↦ mem_univ _).div
      (continuousOn_pow 2) (s := Set.Icc α₀ η) fun _ hv ↦
        pow_ne_zero 2 (hα₀.trans_le hv.1).ne')).intervalIntegrable_of_Icc hαη
  have hmono : ∫ v in α₀..η, integE1 a N₁ L₁ α₀ u₁ v / (v ^ 2 * L₁ (u₁ v)) ≤
      ∫ v in α₀..η, (Real.exp (a ^ 2 * (N_m / L_M) * α₀ ^ 2) / L_m) *
        (Real.exp (-a ^ 2 * (N_m / L_M) * v ^ 2) / v ^ 2) := by
    refine intervalIntegral.integral_mono_on hαη hf_int hb_int fun v hv ↦ ?_
    have hEv := (integE1_bounds (a := a) hα₀.le hv.1 hLm hNm.le hL₁ hN₁ hcN₁ hcL₁
      (hu₁.mono (Set.Icc_subset_Icc_right hv.2))).2
    rw [show Real.exp (-a ^ 2 * (N_m / L_M) * (v ^ 2 - α₀ ^ 2)) =
        Real.exp (a ^ 2 * (N_m / L_M) * α₀ ^ 2) * Real.exp (-a ^ 2 * (N_m / L_M) * v ^ 2)
      by rw [← Real.exp_add]; congr 1; ring] at hEv
    calc integE1 a N₁ L₁ α₀ u₁ v / (v ^ 2 * L₁ (u₁ v))
        ≤ (Real.exp (a ^ 2 * (N_m / L_M) * α₀ ^ 2) *
            Real.exp (-a ^ 2 * (N_m / L_M) * v ^ 2)) / (v ^ 2 * L_m) :=
          div_le_div₀ (by positivity) hEv (mul_pos (sq_pos_of_pos (hα₀.trans_le hv.1)) hLm)
            (mul_le_mul_of_nonneg_left (hL₁ _).1 (sq_nonneg v))
      _ = (Real.exp (a ^ 2 * (N_m / L_M) * α₀ ^ 2) / L_m) *
            (Real.exp (-a ^ 2 * (N_m / L_M) * v ^ 2) / v ^ 2) := by ring
  rw [chi1_def]
  calc ∫ v in α₀..η, integE1 a N₁ L₁ α₀ u₁ v / (v ^ 2 * L₁ (u₁ v))
      ≤ (Real.exp (a ^ 2 * (N_m / L_M) * α₀ ^ 2) / L_m) *
          ∫ v in α₀..η, Real.exp (-a ^ 2 * (N_m / L_M) * v ^ 2) / v ^ 2 := by
        simpa only [intervalIntegral.integral_const_mul] using hmono
    _ = (a * Real.exp (a ^ 2 * (N_m / L_M) * α₀ ^ 2) / L_m) * √(N_m / L_M) *
          auxH a η N_m L_M α₀ := by
        rw [integral_exp_neg_sq_div_sq ha hNm hLM hα₀ hαη]; ring

/-- Lipschitz bound on `StefanJoule.integE1` with modulus `StefanJoule.tildeE1`. -/
theorem abs_integE1_sub_le {a N_M L_m Ntilde₁ Ltilde₁ α₀ ξ η : ℝ} {N₁ L₁ : ℝ → ℝ}
    (hα₀ : 0 ≤ α₀) (hαξ : α₀ ≤ ξ) (hη : η ∈ Set.Icc α₀ ξ) (hLm : 0 < L_m)
    (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hN₁lip : ∀ x y, |N₁ x - N₁ y| ≤ Ntilde₁ * |x - y|)
    (hL₁lip : ∀ x y, |L₁ x - L₁ y| ≤ Ltilde₁ * |x - y|) (u₁ v₁ : C(Set.Icc α₀ ξ, ℝ)) :
    |integE1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ u₁) η -
        integE1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ v₁) η| ≤
      tildeE1 a N_M L_m Ntilde₁ Ltilde₁ α₀ η * dist u₁ v₁ := by
  let u := liquidExt α₀ ξ hαξ u₁; let w := liquidExt α₀ ξ hαξ v₁
  have hcN₁ := continuous_of_abs_sub_le hN₁lip; have hcL₁ := continuous_of_abs_sub_le hL₁lip
  have hLpos : ∀ x, 0 < L₁ x := fun x ↦ hLm.trans_le (hL₁ x)
  have hu_int := integrable_NL_mul_id hη.1 hLpos hcN₁ hcL₁
    (continuous_liquidExt α₀ ξ hαξ u₁).continuousOn
  have hw_int := integrable_NL_mul_id hη.1 hLpos hcN₁ hcL₁
    (continuous_liquidExt α₀ ξ hαξ v₁).continuousOn
  have hd_int : IntervalIntegrable (fun s ↦ s * (N₁ (u s) / L₁ (u s) - N₁ (w s) / L₁ (w s)))
      volume α₀ η :=
    (continuous_id.mul (((hcN₁.comp (continuous_liquidExt α₀ ξ hαξ u₁)).div
      (hcL₁.comp (continuous_liquidExt α₀ ξ hαξ u₁)) fun _ ↦ (hLpos _).ne').sub
      ((hcN₁.comp (continuous_liquidExt α₀ ξ hαξ v₁)).div
        (hcL₁.comp (continuous_liquidExt α₀ ξ hαξ v₁)) fun _ ↦ (hLpos _).ne'))).intervalIntegrable
      _ _
  have hx0 : 0 ≤ 2 * a ^ 2 * ∫ s in α₀..η, s * (N₁ (u s) / L₁ (u s)) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hη.1 fun s hs ↦
      mul_nonneg (hα₀.trans hs.1) (div_nonneg (hN₁ _).1 (hLpos _).le))
  have hy0 : 0 ≤ 2 * a ^ 2 * ∫ s in α₀..η, s * (N₁ (w s) / L₁ (w s)) :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hη.1 fun s hs ↦
      mul_nonneg (hα₀.trans hs.1) (div_nonneg (hN₁ _).1 (hLpos _).le))
  have hexp : |integE1 a N₁ L₁ α₀ u η - integE1 a N₁ L₁ α₀ w η| ≤
      2 * a ^ 2 * |∫ s in α₀..η, s * (N₁ (u s) / L₁ (u s) - N₁ (w s) / L₁ (w s))| := by
    rw [integE1_def, integE1_def]
    have h1 := abs_exp_neg_sub_exp_neg_le hx0 hy0
    simp only [← neg_mul] at h1
    refine h1.trans_eq ?_
    rw [← mul_sub (2 * a ^ 2), abs_mul, abs_of_nonneg (show 0 ≤ 2 * a ^ 2 by positivity),
      ← intervalIntegral.integral_sub hu_int hw_int]
    congr 2; exact intervalIntegral.integral_congr fun s _ ↦ by ring
  have hbound : ∫ s in α₀..η, ‖s * (N₁ (u s) / L₁ (u s) - N₁ (w s) / L₁ (w s))‖ ≤
      ((Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) * dist u₁ v₁) * ((η ^ 2 - α₀ ^ 2) / 2) := by
    have hmono := intervalIntegral.integral_mono_on hη.1 hd_int.norm
      ((continuous_id.const_mul _).intervalIntegrable _ _) fun s hs ↦ by
        have hs0 : 0 ≤ s := hα₀.trans hs.1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs0]
        have hsub := abs_div_sub_div_le hLm (hL₁ (u s)) (hL₁ (w s))
          (show |N₁ (w s)| ≤ N_M by rw [abs_of_nonneg (hN₁ _).1]; exact (hN₁ _).2)
          ((hN₁lip (u s) (w s)).trans
            (mul_le_mul_of_nonneg_left (abs_liquidExt_sub_le α₀ ξ hαξ u₁ v₁ s) (lip_nonneg hN₁lip)))
          ((hL₁lip (u s) (w s)).trans
            (mul_le_mul_of_nonneg_left (abs_liquidExt_sub_le α₀ ξ hαξ u₁ v₁ s) (lip_nonneg hL₁lip)))
        have hsub' : |N₁ (u s) / L₁ (u s) - N₁ (w s) / L₁ (w s)| ≤
            (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) * dist u₁ v₁ := hsub.trans_eq (by ring)
        calc s * |N₁ (u s) / L₁ (u s) - N₁ (w s) / L₁ (w s)|
            ≤ s * ((Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) * dist u₁ v₁) :=
              mul_le_mul_of_nonneg_left hsub' hs0
          _ = ((Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) * dist u₁ v₁) * s := by ring
    rw [intervalIntegral.integral_const_mul] at hmono
    simpa only [id_eq, intervalIntegral_id_eq] using hmono
  have hnorm : |∫ s in α₀..η, s * (N₁ (u s) / L₁ (u s) - N₁ (w s) / L₁ (w s))| ≤
      ∫ s in α₀..η, ‖s * (N₁ (u s) / L₁ (u s) - N₁ (w s) / L₁ (w s))‖ := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun s ↦ s * (N₁ (u s) / L₁ (u s) - N₁ (w s) / L₁ (w s))) hη.1
  calc |integE1 a N₁ L₁ α₀ u η - integE1 a N₁ L₁ α₀ w η|
      ≤ 2 * a ^ 2 * |∫ s in α₀..η, s * (N₁ (u s) / L₁ (u s) - N₁ (w s) / L₁ (w s))| := hexp
    _ ≤ 2 * a ^ 2 * ∫ s in α₀..η, ‖s * (N₁ (u s) / L₁ (u s) - N₁ (w s) / L₁ (w s))‖ :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ 2 * a ^ 2 * (((Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) * dist u₁ v₁) *
          ((η ^ 2 - α₀ ^ 2) / 2)) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = tildeE1 a N_M L_m Ntilde₁ Ltilde₁ α₀ η * dist u₁ v₁ := by rw [tildeE1_def]; ring

/-- Lipschitz bound on `StefanJoule.chi1` with modulus `StefanJoule.tildeChi1`. -/
theorem abs_chi1_sub_le {a N_M L_m Ntilde₁ Ltilde₁ α₀ ξ η : ℝ} {N₁ L₁ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hη : η ∈ Set.Icc α₀ ξ) (hLm : 0 < L_m)
    (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hN₁lip : ∀ x y, |N₁ x - N₁ y| ≤ Ntilde₁ * |x - y|)
    (hL₁lip : ∀ x y, |L₁ x - L₁ y| ≤ Ltilde₁ * |x - y|) (u₁ v₁ : C(Set.Icc α₀ ξ, ℝ)) :
    |chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ u₁) η -
        chi1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ v₁) η| ≤
      tildeChi1 a N_M L_m Ntilde₁ Ltilde₁ α₀ η * dist u₁ v₁ := by
  let u := liquidExt α₀ ξ hαξ u₁; let w := liquidExt α₀ ξ hαξ v₁
  have hcN₁ := continuous_of_abs_sub_le hN₁lip; have hcL₁ := continuous_of_abs_sub_le hL₁lip
  have hLpos : ∀ x, 0 < L₁ x := fun x ↦ hLm.trans_le (hL₁ x)
  have hu_int := integrable_chi1_Icc (a := a) hα₀ hη.1 hLpos hcN₁ hcL₁
    (continuous_liquidExt α₀ ξ hαξ u₁)
  have hw_int := integrable_chi1_Icc (a := a) hα₀ hη.1 hLpos hcN₁ hcL₁
    (continuous_liquidExt α₀ ξ hαξ v₁)
  have hi1 := integrable_one_sub_sq_div_sq_Icc hα₀ le_rfl hη.1
  have hi2 := integrable_inv_sq_Icc hα₀ le_rfl hη.1
  have hle : ∫ v in α₀..η, ‖integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v)) -
        integE1 a N₁ L₁ α₀ w v / (v ^ 2 * L₁ (w v))‖ ≤
      ∫ v in α₀..η, ((a ^ 2 / L_m) * (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) *
        ((v ^ 2 - α₀ ^ 2) / v ^ 2) + (Ltilde₁ / L_m ^ 2) * (v ^ 2)⁻¹) * dist u₁ v₁ := by
    refine intervalIntegral.integral_mono_on hη.1 (hu_int.sub hw_int).norm
      (((hi1.const_mul _).add (hi2.const_mul _)).mul_const _) fun v hv ↦ ?_
    have hEw_le : |integE1 a N₁ L₁ α₀ w v| ≤ 1 := by
      rw [abs_of_pos (integE1_pos _ _ _ _ _ _)]
      exact integE1_le_one_of_nonneg hα₀.le hv.1 hLpos (fun x ↦ (hN₁ x).1)
    have hdiv := abs_div_sub_div_le hLm (hL₁ (u v)) (hL₁ (w v)) hEw_le
      (abs_integE1_sub_le hα₀.le hαξ ⟨hv.1, hv.2.trans hη.2⟩ hLm hL₁ hN₁ hN₁lip hL₁lip u₁ v₁)
      ((hL₁lip (u v) (w v)).trans
        (mul_le_mul_of_nonneg_left (abs_liquidExt_sub_le α₀ ξ hαξ u₁ v₁ v) (lip_nonneg hL₁lip)))
    rw [Real.norm_eq_abs, show integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v)) -
        integE1 a N₁ L₁ α₀ w v / (v ^ 2 * L₁ (w v)) =
      (v ^ 2)⁻¹ * (integE1 a N₁ L₁ α₀ u v / L₁ (u v) - integE1 a N₁ L₁ α₀ w v / L₁ (w v))
      by ring, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg v))]
    refine (mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr (sq_nonneg v))).trans_eq ?_
    rw [tildeE1_def]; simp only [div_eq_mul_inv]; ring
  have hnorm : |∫ v in α₀..η, (integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v)) -
        integE1 a N₁ L₁ α₀ w v / (v ^ 2 * L₁ (w v)))| ≤
      ∫ v in α₀..η, ‖integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v)) -
        integE1 a N₁ L₁ α₀ w v / (v ^ 2 * L₁ (w v))‖ := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun v ↦ integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v)) -
        integE1 a N₁ L₁ α₀ w v / (v ^ 2 * L₁ (w v))) hη.1
  rw [chi1_def, chi1_def, ← intervalIntegral.integral_sub hu_int hw_int]
  refine (hnorm.trans hle).trans_eq ?_
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_one_sub_sq_div_sq hα₀ (hα₀.trans_le hη.1),
    integral_inv_sq hα₀ (hα₀.trans_le hη.1), tildeChi1_def]

/-- Two-sided bounds on `StefanJoule.auxI` on `[α₀, η₂]`. -/
theorem auxI_bounds {a N_M L_m K_M α₀ v η₂ : ℝ} {N₁ L₁ K₁ u : ℝ → ℝ}
    (hα₀ : 0 < α₀) (h₁ : α₀ ≤ v) (h₂ : v ≤ η₂) (hLm : 0 < L_m) (hNM : 0 ≤ N_M)
    (hL₁ : ∀ x, L_m ≤ L₁ x) (hK₁ : ∀ x, 0 ≤ K₁ x ∧ K₁ x ≤ K_M)
    (hN₁ : ∀ x, N₁ x ≤ N_M) (hcN₁ : Continuous N₁) (hcL₁ : Continuous L₁) (hcK₁ : Continuous K₁)
    (hu : Continuous u) :
    0 ≤ auxI a N₁ L₁ K₁ α₀ v u ∧
      auxI a N₁ L₁ K₁ α₀ v u ≤
        K_M * Real.exp (a ^ 2 * (N_M / L_m) * (η₂ ^ 2 - α₀ ^ 2)) * ∫ s in α₀..v, (s ^ 2)⁻¹ := by
  have hLpos : ∀ x, 0 < L₁ x := fun x ↦ hLm.trans_le (hL₁ x)
  have hKM : 0 ≤ K_M := (hK₁ 0).1.trans (hK₁ 0).2
  rw [auxI_def]
  refine ⟨intervalIntegral.integral_nonneg h₁ fun s _ ↦
    div_nonneg (hK₁ _).1 (mul_nonneg (sq_nonneg s) (integE1_pos _ _ _ _ _ _).le), ?_⟩
  calc ∫ s in α₀..v, K₁ (u s) / (s ^ 2 * integE1 a N₁ L₁ α₀ u s)
      ≤ ∫ s in α₀..v, K_M * Real.exp (a ^ 2 * (N_M / L_m) * (η₂ ^ 2 - α₀ ^ 2)) * (s ^ 2)⁻¹ := by
        refine intervalIntegral.integral_mono_on h₁
          (integrable_auxI_Icc hα₀ h₁ hLpos hcN₁ hcL₁ hcK₁ hu)
          ((integrable_inv_sq_Icc hα₀ le_rfl h₁).const_mul _) fun s hs ↦ ?_
        have hEs := exp_neg_le_integE1 (a := a) hα₀.le hs.1 hLm hNM hL₁ hN₁ hcN₁ hcL₁
          hu.continuousOn
        have hsq := sub_le_sub_right (pow_le_pow_left₀ (hα₀.trans_le hs.1).le (hs.2.trans h₂) 2)
          (α₀ ^ 2)
        have hbm : Real.exp (-a ^ 2 * (N_M / L_m) * (η₂ ^ 2 - α₀ ^ 2)) ≤ integE1 a N₁ L₁ α₀ u s :=
          (Real.exp_le_exp.mpr (by
            have h := mul_le_mul_of_nonneg_left hsq (show 0 ≤ a ^ 2 * (N_M / L_m) by positivity)
            linarith)).trans hEs
        have hinv : (integE1 a N₁ L₁ α₀ u s)⁻¹ ≤
            Real.exp (a ^ 2 * (N_M / L_m) * (η₂ ^ 2 - α₀ ^ 2)) :=
          (inv_anti₀ (Real.exp_pos _) hbm).trans_eq (by rw [← Real.exp_neg]; congr 1; ring)
        calc K₁ (u s) / (s ^ 2 * integE1 a N₁ L₁ α₀ u s)
            = K₁ (u s) * (integE1 a N₁ L₁ α₀ u s)⁻¹ * (s ^ 2)⁻¹ := by ring
          _ ≤ K_M * Real.exp (a ^ 2 * (N_M / L_m) * (η₂ ^ 2 - α₀ ^ 2)) * (s ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right (mul_le_mul (hK₁ _).2 hinv
                (inv_nonneg.mpr (integE1_pos _ _ _ _ _ _).le) hKM) (inv_nonneg.mpr (sq_nonneg s))
    _ = K_M * Real.exp (a ^ 2 * (N_M / L_m) * (η₂ ^ 2 - α₀ ^ 2)) * ∫ s in α₀..v, (s ^ 2)⁻¹ := by
        rw [intervalIntegral.integral_const_mul]

private lemma abs_auxI_sub_le {a N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ ξ v η₂ : ℝ}
    {N₁ L₁ K₁ : ℝ → ℝ} (hα₀ : 0 < α₀) (h₁ : α₀ ≤ v) (h₂ : v ≤ η₂) (h₃ : η₂ ≤ ξ)
    (hLm : 0 < L_m) (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hK₁ : ∀ x, 0 ≤ K₁ x ∧ K₁ x ≤ K_M) (hN₁lip : ∀ x y, |N₁ x - N₁ y| ≤ Ntilde₁ * |x - y|)
    (hL₁lip : ∀ x y, |L₁ x - L₁ y| ≤ Ltilde₁ * |x - y|)
    (hK₁lip : ∀ x y, |K₁ x - K₁ y| ≤ Ktilde₁ * |x - y|) (u₁ v₁ : C(Set.Icc α₀ ξ, ℝ)) :
    |auxI a N₁ L₁ K₁ α₀ v (liquidExt α₀ ξ (h₁.trans (h₂.trans h₃)) u₁) -
        auxI a N₁ L₁ K₁ α₀ v (liquidExt α₀ ξ (h₁.trans (h₂.trans h₃)) v₁)| ≤
      (Ktilde₁ * Real.exp (a ^ 2 * (N_M / L_m) * (η₂ ^ 2 - α₀ ^ 2)) * (∫ s in α₀..v, (s ^ 2)⁻¹) +
        K_M * a ^ 2 * (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) *
          Real.exp (a ^ 2 * (N_M / L_m) * (η₂ ^ 2 - α₀ ^ 2)) ^ 2 *
          ∫ s in α₀..v, (s ^ 2 - α₀ ^ 2) / s ^ 2) * dist u₁ v₁ := by
  have hαξ := h₁.trans (h₂.trans h₃)
  let u := liquidExt α₀ ξ hαξ u₁; let w := liquidExt α₀ ξ hαξ v₁
  have hcN₁ := continuous_of_abs_sub_le hN₁lip; have hcL₁ := continuous_of_abs_sub_le hL₁lip
  have hcK₁ := continuous_of_abs_sub_le hK₁lip
  have hLpos : ∀ x, 0 < L₁ x := fun x ↦ hLm.trans_le (hL₁ x)
  have hu_int := integrable_auxI_Icc (a := a) hα₀ h₁ hLpos hcN₁ hcL₁ hcK₁
    (continuous_liquidExt α₀ ξ hαξ u₁)
  have hw_int := integrable_auxI_Icc (a := a) hα₀ h₁ hLpos hcN₁ hcL₁ hcK₁
    (continuous_liquidExt α₀ ξ hαξ v₁)
  set Eexp := Real.exp (a ^ 2 * (N_M / L_m) * (η₂ ^ 2 - α₀ ^ 2))
  set bm := Real.exp (-a ^ 2 * (N_M / L_m) * (η₂ ^ 2 - α₀ ^ 2))
  have hbm_inv : bm⁻¹ = Eexp := by rw [← Real.exp_neg]; congr 1; ring
  have hbm_sq : (bm ^ 2)⁻¹ = Eexp ^ 2 := by rw [← inv_pow, hbm_inv]
  have hi1 := integrable_inv_sq_Icc hα₀ le_rfl h₁
  have hi2 := integrable_one_sub_sq_div_sq_Icc hα₀ le_rfl h₁
  have hle : ∫ s in α₀..v, ‖K₁ (u s) / (s ^ 2 * integE1 a N₁ L₁ α₀ u s) -
        K₁ (w s) / (s ^ 2 * integE1 a N₁ L₁ α₀ w s)‖ ≤
      ∫ s in α₀..v, (Ktilde₁ * Eexp * (s ^ 2)⁻¹ +
        K_M * a ^ 2 * (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) * Eexp ^ 2 *
          ((s ^ 2 - α₀ ^ 2) / s ^ 2)) * dist u₁ v₁ := by
    refine intervalIntegral.integral_mono_on h₁ (hu_int.sub hw_int).norm
      (((hi1.const_mul _).add (hi2.const_mul _)).mul_const _) fun s hs ↦ ?_
    have hs0 : 0 < s := hα₀.trans_le hs.1
    have hbm_le : ∀ g : C(Set.Icc α₀ ξ, ℝ), bm ≤ integE1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ g) s := by
      intro g
      have hsq := sub_le_sub_right (pow_le_pow_left₀ hs0.le (hs.2.trans h₂) 2) (α₀ ^ 2)
      have hNM : 0 ≤ N_M := (hN₁ 0).1.trans (hN₁ 0).2
      have hle_exp := mul_le_mul_of_nonneg_left hsq (show 0 ≤ a ^ 2 * (N_M / L_m) by positivity)
      exact (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_le_integE1 (a := a) hα₀.le hs.1
        hLm hNM hL₁ (fun x ↦ (hN₁ x).2) hcN₁ hcL₁ (continuous_liquidExt α₀ ξ hαξ g).continuousOn)
    have hdiv := abs_div_sub_div_le (Real.exp_pos _) (hbm_le u₁) (hbm_le v₁)
      (show |K₁ (w s)| ≤ K_M by rw [abs_of_nonneg (hK₁ _).1]; exact (hK₁ _).2)
      ((hK₁lip (u s) (w s)).trans
        (mul_le_mul_of_nonneg_left (abs_liquidExt_sub_le α₀ ξ hαξ u₁ v₁ s) (lip_nonneg hK₁lip)))
      (abs_integE1_sub_le hα₀.le hαξ ⟨hs.1, hs.2.trans (h₂.trans h₃)⟩ hLm hL₁ hN₁ hN₁lip hL₁lip
        u₁ v₁)
    rw [Real.norm_eq_abs, show K₁ (u s) / (s ^ 2 * integE1 a N₁ L₁ α₀ u s) -
        K₁ (w s) / (s ^ 2 * integE1 a N₁ L₁ α₀ w s) =
      (s ^ 2)⁻¹ * (K₁ (u s) / integE1 a N₁ L₁ α₀ u s - K₁ (w s) / integE1 a N₁ L₁ α₀ w s)
      by ring, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s))]
    refine (mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr (sq_nonneg s))).trans_eq ?_
    rw [div_eq_mul_inv (Ktilde₁ * _), hbm_inv, div_eq_mul_inv (K_M * _), hbm_sq, tildeE1_def]
    simp only [div_eq_mul_inv]; ring
  have hnorm : |∫ s in α₀..v, (K₁ (u s) / (s ^ 2 * integE1 a N₁ L₁ α₀ u s) -
        K₁ (w s) / (s ^ 2 * integE1 a N₁ L₁ α₀ w s))| ≤
      ∫ s in α₀..v, ‖K₁ (u s) / (s ^ 2 * integE1 a N₁ L₁ α₀ u s) -
        K₁ (w s) / (s ^ 2 * integE1 a N₁ L₁ α₀ w s)‖ := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun s ↦ K₁ (u s) / (s ^ 2 * integE1 a N₁ L₁ α₀ u s) -
        K₁ (w s) / (s ^ 2 * integE1 a N₁ L₁ α₀ w s)) h₁
  rw [auxI_def, auxI_def, ← intervalIntegral.integral_sub hu_int hw_int]
  refine (hnorm.trans hle).trans_eq ?_
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private def phi1DiffBound (a N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η₂ v : ℝ) : ℝ :=
  let Eexp := Real.exp (a ^ 2 * (N_M / L_m) * (η₂ ^ 2 - α₀ ^ 2))
  (K_M / L_m) * a ^ 2 * (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) * Eexp *
      (((v ^ 2 - α₀ ^ 2) / v ^ 2) * ∫ s in α₀..v, (s ^ 2)⁻¹) +
    (K_M * Ltilde₁ / L_m ^ 2 + Ktilde₁ / L_m) * Eexp * ((v ^ 2)⁻¹ * ∫ s in α₀..v, (s ^ 2)⁻¹) +
    (K_M / L_m) * a ^ 2 * (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) * Eexp ^ 2 *
      ((v ^ 2)⁻¹ * ∫ s in α₀..v, (s ^ 2 - α₀ ^ 2) / s ^ 2)

private lemma continuousOn_phi1DiffBound {a N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η₂ : ℝ}
    (hα₀ : 0 < α₀) :
    ContinuousOn (phi1DiffBound a N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η₂) (Set.Icc α₀ η₂) := by
  have hc2 : ContinuousOn (fun v ↦ (v ^ 2)⁻¹ * ∫ s in α₀..v, (s ^ 2)⁻¹) (Set.Icc α₀ η₂) :=
    ((continuousOn_pow 2).inv₀ (s := Set.Icc α₀ η₂)
      fun _ hv ↦ pow_ne_zero 2 (hα₀.trans_le hv.1).ne').mul
      ((continuousOn_intervalIntegral_Ioi hα₀ ((continuousOn_pow 2).inv₀
        fun _ hs ↦ pow_ne_zero 2 hs.ne')).mono
        fun _ (hv : _ ∈ Set.Icc α₀ η₂) ↦ hα₀.trans_le hv.1)
  exact ((continuousOn_const.mul ((phiTerm1_cont hα₀).mono
      fun _ (hv : _ ∈ Set.Icc α₀ η₂) ↦ hv.1)).add
    (continuousOn_const.mul hc2)).add
    (continuousOn_const.mul ((phiTerm3_cont hα₀).mono
      fun _ (hv : _ ∈ Set.Icc α₀ η₂) ↦ hv.1))

private lemma phi1DiffBound_eval {a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η₂ : ℝ}
    (hα₀ : 0 < α₀) (hη₂ : α₀ ≤ η₂) :
    (k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2)) *
        ∫ v in α₀..η₂, phi1DiffBound a N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η₂ v =
      tildePhi1Rep a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η₂ := by
  have hc1 : IntervalIntegrable
      (fun v ↦ ((v ^ 2 - α₀ ^ 2) / v ^ 2) * ∫ s in α₀..v, (s ^ 2)⁻¹) volume α₀ η₂ :=
    ((phiTerm1_cont hα₀).mono fun _ (hv : _ ∈ Set.Icc α₀ η₂) ↦ hv.1).intervalIntegrable_of_Icc hη₂
  have hc2 : IntervalIntegrable (fun v ↦ (v ^ 2)⁻¹ * ∫ s in α₀..v, (s ^ 2)⁻¹) volume α₀ η₂ :=
    (((continuousOn_pow 2).inv₀ (s := Set.Icc α₀ η₂)
      fun _ hv ↦ pow_ne_zero 2 (hα₀.trans_le hv.1).ne').mul
      ((continuousOn_intervalIntegral_Ioi hα₀ ((continuousOn_pow 2).inv₀
        fun _ hs ↦ pow_ne_zero 2 hs.ne')).mono
        fun _ (hv : _ ∈ Set.Icc α₀ η₂) ↦ hα₀.trans_le hv.1)).intervalIntegrable_of_Icc hη₂
  have hc3 : IntervalIntegrable
      (fun v ↦ (v ^ 2)⁻¹ * ∫ s in α₀..v, (s ^ 2 - α₀ ^ 2) / s ^ 2) volume α₀ η₂ :=
    ((phiTerm3_cont hα₀).mono fun _ (hv : _ ∈ Set.Icc α₀ η₂) ↦ hv.1).intervalIntegrable_of_Icc hη₂
  have hB_int : ∫ v in α₀..η₂, phi1DiffBound a N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η₂ v =
      (K_M / L_m) * a ^ 2 * (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) *
          Real.exp (a ^ 2 * (N_M / L_m) * (η₂ ^ 2 - α₀ ^ 2)) *
        (∫ v in α₀..η₂, ((v ^ 2 - α₀ ^ 2) / v ^ 2) * ∫ s in α₀..v, (s ^ 2)⁻¹) +
      (K_M * Ltilde₁ / L_m ^ 2 + Ktilde₁ / L_m) *
          Real.exp (a ^ 2 * (N_M / L_m) * (η₂ ^ 2 - α₀ ^ 2)) *
        (∫ v in α₀..η₂, (v ^ 2)⁻¹ * ∫ s in α₀..v, (s ^ 2)⁻¹) +
      (K_M / L_m) * a ^ 2 * (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) *
          Real.exp (a ^ 2 * (N_M / L_m) * (η₂ ^ 2 - α₀ ^ 2)) ^ 2 *
        ∫ v in α₀..η₂, (v ^ 2)⁻¹ * ∫ s in α₀..v, (s ^ 2 - α₀ ^ 2) / s ^ 2 := by
    simp only [phi1DiffBound]
    rw [intervalIntegral.integral_add ((hc1.const_mul _).add (hc2.const_mul _)) (hc3.const_mul _),
      intervalIntegral.integral_add (hc1.const_mul _) (hc2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hη₂_pos : 0 < η₂ := hα₀.trans_le hη₂
  have ht2 : 1 / (2 * α₀ ^ 2) + 1 / (2 * η₂ ^ 2) - 1 / (α₀ * η₂) =
      (1 / α₀ - 1 / η₂) ^ 2 / 2 := by
    field_simp [hα₀.ne', hη₂_pos.ne']; ring
  rw [hB_int, integral_double_inv_sq_mul hα₀ hη₂_pos, integral_double_inv_sq hα₀ hη₂_pos,
    integral_inv_sq_mul_integral_one_sub_sq_div_sq hα₀ hη₂_pos, ← ht2, tildePhi1Rep_def]
  ring

private lemma abs_phi1_sub_interval_le {a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ ξ η₁ η₂ : ℝ}
    {N₁ L₁ K₁ : ℝ → ℝ} (hα₀ : 0 < α₀) (h₁ : α₀ ≤ η₁) (h₂ : η₁ ≤ η₂) (h₃ : η₂ ≤ ξ)
    (hLm : 0 < L_m) (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hK₁ : ∀ x, 0 ≤ K₁ x ∧ K₁ x ≤ K_M) (hN₁lip : ∀ x y, |N₁ x - N₁ y| ≤ Ntilde₁ * |x - y|)
    (hL₁lip : ∀ x y, |L₁ x - L₁ y| ≤ Ltilde₁ * |x - y|)
    (hK₁lip : ∀ x y, |K₁ x - K₁ y| ≤ Ktilde₁ * |x - y|) (u₁ v₁ : C(Set.Icc α₀ ξ, ℝ)) :
    |(phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ (h₁.trans (h₂.trans h₃)) u₁) η₂ -
        phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ (h₁.trans (h₂.trans h₃)) u₁) η₁) -
      (phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ (h₁.trans (h₂.trans h₃)) v₁) η₂ -
        phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ (h₁.trans (h₂.trans h₃)) v₁) η₁)| ≤
      tildePhi1Rep a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η₂ * dist u₁ v₁ := by
  have hαξ := h₁.trans (h₂.trans h₃)
  let u := liquidExt α₀ ξ hαξ u₁; let w := liquidExt α₀ ξ hαξ v₁
  have hcN₁ := continuous_of_abs_sub_le hN₁lip; have hcL₁ := continuous_of_abs_sub_le hL₁lip
  have hcK₁ := continuous_of_abs_sub_le hK₁lip
  have hLpos : ∀ x, 0 < L₁ x := fun x ↦ hLm.trans_le (hL₁ x)
  have hNM : 0 ≤ N_M := (hN₁ 0).1.trans (hN₁ 0).2
  have hcontF : ∀ g : C(Set.Icc α₀ ξ, ℝ), ContinuousOn
      (fun v ↦ (integE1 a N₁ L₁ α₀ (liquidExt α₀ ξ hαξ g) v /
        (v ^ 2 * L₁ (liquidExt α₀ ξ hαξ g v))) * auxI a N₁ L₁ K₁ α₀ v (liquidExt α₀ ξ hαξ g))
      (Set.Icc α₀ η₂) := fun g ↦
    (((continuous_integE1_of_continuous a α₀ (continuous_liquidExt α₀ ξ hαξ g)
      hcN₁ hcL₁ hLpos).continuousOn.div
      ((continuousOn_pow 2).mul (hcL₁.comp (continuous_liquidExt α₀ ξ hαξ g)).continuousOn)
      (s := Set.Icc α₀ η₂)
      fun _ hv ↦ mul_ne_zero (pow_ne_zero 2 (hα₀.trans_le hv.1).ne') (hLpos _).ne')).mul
      ((continuousOn_auxI_of_continuous hα₀ (continuous_liquidExt α₀ ξ hαξ g)
        hcN₁ hcL₁ hcK₁ hLpos).mono fun _ (hv : _ ∈ Set.Icc α₀ η₂) ↦ hα₀.trans_le hv.1)
  have hu_int : IntervalIntegrable (fun v ↦ (integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v))) *
      auxI a N₁ L₁ K₁ α₀ v u) volume η₁ η₂ :=
    ((hcontF u₁).mono (Set.Icc_subset_Icc_left h₁)).intervalIntegrable_of_Icc h₂
  have hw_int : IntervalIntegrable (fun v ↦ (integE1 a N₁ L₁ α₀ w v / (v ^ 2 * L₁ (w v))) *
      auxI a N₁ L₁ K₁ α₀ v w) volume η₁ η₂ :=
    ((hcontF v₁).mono (Set.Icc_subset_Icc_left h₁)).intervalIntegrable_of_Icc h₂
  let B := phi1DiffBound a N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η₂
  have hB_cont : ContinuousOn B (Set.Icc α₀ η₂) := continuousOn_phi1DiffBound hα₀
  have hB_nonneg : ∀ v ∈ Set.Icc α₀ η₂, 0 ≤ B v := fun v hv ↦ by
    have hKM : 0 ≤ K_M := (hK₁ 0).1.trans (hK₁ 0).2
    have hNt := lip_nonneg hN₁lip; have hLt := lip_nonneg hL₁lip; have hKt := lip_nonneg hK₁lip
    have hint1 : 0 ≤ ∫ s in α₀..v, (s ^ 2)⁻¹ :=
      intervalIntegral.integral_nonneg hv.1 fun _ _ ↦ inv_nonneg.mpr (sq_nonneg _)
    have hint2 : 0 ≤ ∫ s in α₀..v, (s ^ 2 - α₀ ^ 2) / s ^ 2 :=
      intervalIntegral.integral_nonneg hv.1 fun _ hs ↦
        div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hα₀.le hs.1 2)) (sq_nonneg _)
    have hsq : 0 ≤ (v ^ 2 - α₀ ^ 2) / v ^ 2 :=
      div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hα₀.le hv.1 2)) (sq_nonneg _)
    dsimp only [B, phi1DiffBound]; positivity
  have hpt : ∀ v ∈ Set.Icc η₁ η₂,
      ‖(integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v))) * auxI a N₁ L₁ K₁ α₀ v u -
          (integE1 a N₁ L₁ α₀ w v / (v ^ 2 * L₁ (w v))) * auxI a N₁ L₁ K₁ α₀ v w‖ ≤
        B v * dist u₁ v₁ := by
    intro v hv
    have hv_η₂ : v ∈ Set.Icc α₀ η₂ := ⟨h₁.trans hv.1, hv.2⟩
    have hEw_le : |integE1 a N₁ L₁ α₀ w v| ≤ 1 := by
      rw [abs_of_pos (integE1_pos _ _ _ _ _ _)]
      exact integE1_le_one_of_nonneg hα₀.le hv_η₂.1 hLpos (fun x ↦ (hN₁ x).1)
    have hEL := abs_div_sub_div_le hLm (hL₁ (u v)) (hL₁ (w v)) hEw_le
      (abs_integE1_sub_le hα₀.le hαξ ⟨h₁.trans hv.1, hv.2.trans h₃⟩ hLm hL₁ hN₁ hN₁lip hL₁lip
        u₁ v₁)
      ((hL₁lip (u v) (w v)).trans
        (mul_le_mul_of_nonneg_left (abs_liquidExt_sub_le α₀ ξ hαξ u₁ v₁ v) (lip_nonneg hL₁lip)))
    have hIu := auxI_bounds (a := a) hα₀ hv_η₂.1 hv_η₂.2 hLm hNM hL₁ hK₁
      (fun x ↦ (hN₁ x).2) hcN₁ hcL₁ hcK₁ (continuous_liquidExt α₀ ξ hαξ u₁)
    have hI_diff := abs_auxI_sub_le (a := a) hα₀ hv_η₂.1 hv_η₂.2 h₃ hLm hL₁ hN₁ hK₁
      hN₁lip hL₁lip hK₁lip u₁ v₁
    have hEwL : |integE1 a N₁ L₁ α₀ w v / L₁ (w v)| ≤ 1 / L_m := by
      rw [abs_div, abs_of_pos (hLpos (w v))]; exact div_le_div₀ zero_le_one hEw_le hLm (hL₁ (w v))
    have hT1 : |(integE1 a N₁ L₁ α₀ u v / L₁ (u v) - integE1 a N₁ L₁ α₀ w v / L₁ (w v)) *
          auxI a N₁ L₁ K₁ α₀ v u| ≤
        (tildeE1 a N_M L_m Ntilde₁ Ltilde₁ α₀ v * dist u₁ v₁ / L_m +
            1 * (Ltilde₁ * dist u₁ v₁) / L_m ^ 2) *
          (K_M * Real.exp (a ^ 2 * (N_M / L_m) * (η₂ ^ 2 - α₀ ^ 2)) * ∫ s in α₀..v, (s ^ 2)⁻¹) := by
      have htildeE_nn : 0 ≤ tildeE1 a N_M L_m Ntilde₁ Ltilde₁ α₀ v :=
        tildeE1_nonneg hLm hNM (lip_nonneg hN₁lip) (lip_nonneg hL₁lip) hα₀.le hv_η₂.1
      have hLt_nn : 0 ≤ Ltilde₁ := lip_nonneg hL₁lip
      rw [abs_mul, abs_of_nonneg hIu.1]
      exact mul_le_mul hEL hIu.2 hIu.1 (by positivity)
    have hT2 : |(integE1 a N₁ L₁ α₀ w v / L₁ (w v)) *
          (auxI a N₁ L₁ K₁ α₀ v u - auxI a N₁ L₁ K₁ α₀ v w)| ≤
        (1 / L_m) * ((Ktilde₁ * Real.exp (a ^ 2 * (N_M / L_m) * (η₂ ^ 2 - α₀ ^ 2)) *
            (∫ s in α₀..v, (s ^ 2)⁻¹) + K_M * a ^ 2 * (Ntilde₁ / L_m + N_M * Ltilde₁ / L_m ^ 2) *
            Real.exp (a ^ 2 * (N_M / L_m) * (η₂ ^ 2 - α₀ ^ 2)) ^ 2 *
            ∫ s in α₀..v, (s ^ 2 - α₀ ^ 2) / s ^ 2) * dist u₁ v₁) := by
      rw [abs_mul]; exact mul_le_mul hEwL hI_diff (abs_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, show (integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v))) *
          auxI a N₁ L₁ K₁ α₀ v u - (integE1 a N₁ L₁ α₀ w v / (v ^ 2 * L₁ (w v))) *
          auxI a N₁ L₁ K₁ α₀ v w =
        (v ^ 2)⁻¹ * ((integE1 a N₁ L₁ α₀ u v / L₁ (u v) -
            integE1 a N₁ L₁ α₀ w v / L₁ (w v)) * auxI a N₁ L₁ K₁ α₀ v u +
          (integE1 a N₁ L₁ α₀ w v / L₁ (w v)) * (auxI a N₁ L₁ K₁ α₀ v u - auxI a N₁ L₁ K₁ α₀ v w))
        by ring, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg v))]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hT1 hT2))
      (inv_nonneg.mpr (sq_nonneg v))).trans_eq ?_
    dsimp only [B, phi1DiffBound]; rw [tildeE1_def]; simp only [div_eq_mul_inv]; ring
  have hmono_int : ∫ v in η₁..η₂, ‖(integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v))) *
        auxI a N₁ L₁ K₁ α₀ v u - (integE1 a N₁ L₁ α₀ w v / (v ^ 2 * L₁ (w v))) *
        auxI a N₁ L₁ K₁ α₀ v w‖ ≤ (∫ v in α₀..η₂, B v) * dist u₁ v₁ := by
    have h1 := intervalIntegral.integral_mono_on h₂ (hu_int.sub hw_int).norm
      (((hB_cont.mono (Set.Icc_subset_Icc_left h₁)).intervalIntegrable_of_Icc h₂).mul_const _) hpt
    rw [intervalIntegral.integral_mul_const] at h1
    have hsplit_B := intervalIntegral.integral_add_adjacent_intervals
      ((hB_cont.mono (Set.Icc_subset_Icc_right h₂)).intervalIntegrable_of_Icc (μ := volume) h₁)
      ((hB_cont.mono (Set.Icc_subset_Icc_left h₁)).intervalIntegrable_of_Icc (μ := volume) h₂)
    have hleft0 : 0 ≤ ∫ v in α₀..η₁, B v :=
      intervalIntegral.integral_nonneg h₁ fun v hv ↦ hB_nonneg v ⟨hv.1, hv.2.trans h₂⟩
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (dist_nonneg : 0 ≤ dist u₁ v₁))
  rw [phi1_sub_eq_integral (k := k) hα₀ h₁ h₂ (a := a)
      (continuous_liquidExt α₀ ξ hαξ u₁).continuousOn hcN₁ hcL₁ hcK₁ hLpos,
    phi1_sub_eq_integral (k := k) hα₀ h₁ h₂ (a := a)
      (continuous_liquidExt α₀ ξ hαξ v₁).continuousOn hcN₁ hcL₁ hcK₁ hLpos,
    ← mul_sub, ← intervalIntegral.integral_sub hu_int hw_int, abs_mul,
    abs_of_nonneg (show 0 ≤ k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) by positivity)]
  have hnorm : |∫ v in η₁..η₂, ((integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v))) *
        auxI a N₁ L₁ K₁ α₀ v u - (integE1 a N₁ L₁ α₀ w v / (v ^ 2 * L₁ (w v))) *
        auxI a N₁ L₁ K₁ α₀ v w)| ≤
      ∫ v in η₁..η₂, ‖(integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v))) *
        auxI a N₁ L₁ K₁ α₀ v u - (integE1 a N₁ L₁ α₀ w v / (v ^ 2 * L₁ (w v))) *
        auxI a N₁ L₁ K₁ α₀ v w‖ := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
      (f := fun v ↦ (integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v))) * auxI a N₁ L₁ K₁ α₀ v u -
        (integE1 a N₁ L₁ α₀ w v / (v ^ 2 * L₁ (w v))) * auxI a N₁ L₁ K₁ α₀ v w) h₂
  calc k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) *
        |∫ v in η₁..η₂, ((integE1 a N₁ L₁ α₀ u v / (v ^ 2 * L₁ (u v))) *
          auxI a N₁ L₁ K₁ α₀ v u - (integE1 a N₁ L₁ α₀ w v / (v ^ 2 * L₁ (w v))) *
          auxI a N₁ L₁ K₁ α₀ v w)|
      ≤ k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * ∫ v in η₁..η₂, ‖(integE1 a N₁ L₁ α₀ u v /
          (v ^ 2 * L₁ (u v))) * auxI a N₁ L₁ K₁ α₀ v u - (integE1 a N₁ L₁ α₀ w v /
          (v ^ 2 * L₁ (w v))) * auxI a N₁ L₁ K₁ α₀ v w‖ :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ k ^ 2 / (16 * a ^ 2 * Real.pi ^ 2) * ((∫ v in α₀..η₂, B v) * dist u₁ v₁) :=
        mul_le_mul_of_nonneg_left hmono_int (by positivity)
    _ = tildePhi1Rep a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η₂ * dist u₁ v₁ := by
        rw [← mul_assoc, phi1DiffBound_eval hα₀ (h₁.trans h₂)]

/-- Repaired Lipschitz bound on `StefanJoule.phi1` with modulus `StefanJoule.tildePhi1Rep`. -/
theorem abs_phi1_sub_le {a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ ξ η : ℝ} {N₁ L₁ K₁ : ℝ → ℝ}
    (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hη : η ∈ Set.Icc α₀ ξ) (hLm : 0 < L_m)
    (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hK₁ : ∀ x, 0 ≤ K₁ x ∧ K₁ x ≤ K_M) (hN₁lip : ∀ x y, |N₁ x - N₁ y| ≤ Ntilde₁ * |x - y|)
    (hL₁lip : ∀ x y, |L₁ x - L₁ y| ≤ Ltilde₁ * |x - y|)
    (hK₁lip : ∀ x y, |K₁ x - K₁ y| ≤ Ktilde₁ * |x - y|) (u₁ v₁ : C(Set.Icc α₀ ξ, ℝ)) :
    |phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ u₁) η -
        phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ v₁) η| ≤
      tildePhi1Rep a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ η * dist u₁ v₁ := by
  simpa [phi1_self] using abs_phi1_sub_interval_le (a := a) (k := k) hα₀ le_rfl hη.1 hη.2
    hLm hL₁ hN₁ hK₁ hN₁lip hL₁lip hK₁lip u₁ v₁

/-- Repaired Lipschitz bound on the endpoint difference `phi1 ... ξ - phi1 ... η` for
`η ∈ [α₀, ξ]`. -/
theorem abs_phi1_sub_phi1_sub_le {a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ ξ η : ℝ}
    {N₁ L₁ K₁ : ℝ → ℝ} (hα₀ : 0 < α₀) (hαξ : α₀ ≤ ξ) (hη : η ∈ Set.Icc α₀ ξ) (hLm : 0 < L_m)
    (hL₁ : ∀ x, L_m ≤ L₁ x) (hN₁ : ∀ x, 0 ≤ N₁ x ∧ N₁ x ≤ N_M)
    (hK₁ : ∀ x, 0 ≤ K₁ x ∧ K₁ x ≤ K_M) (hN₁lip : ∀ x y, |N₁ x - N₁ y| ≤ Ntilde₁ * |x - y|)
    (hL₁lip : ∀ x y, |L₁ x - L₁ y| ≤ Ltilde₁ * |x - y|)
    (hK₁lip : ∀ x y, |K₁ x - K₁ y| ≤ Ktilde₁ * |x - y|) (u₁ v₁ : C(Set.Icc α₀ ξ, ℝ)) :
    |(phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ u₁) ξ -
        phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ u₁) η) -
      (phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ v₁) ξ -
        phi1 a k N₁ L₁ K₁ α₀ (liquidExt α₀ ξ hαξ v₁) η)| ≤
      tildePhi1Rep a k N_M L_m K_M Ntilde₁ Ltilde₁ Ktilde₁ α₀ ξ * dist u₁ v₁ :=
  abs_phi1_sub_interval_le (a := a) (k := k) hα₀ hη.1 hη.2 le_rfl
    hLm hL₁ hN₁ hK₁ hN₁lip hL₁lip hK₁lip u₁ v₁

end StefanJoule
end Papers.arxiv_2311_03165

end
