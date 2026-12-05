module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Werner M. Seiler, Matthias Seiss, "On the
   Numerical Integration of Singular Initial and Boundary Value Problems for Generalised
   Lane-Emden and Thomas-Fermi Equations", arXiv:2301.01041, https://arxiv.org/abs/2301.01041.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01041.MajoranaSeries
public import Papers.arxiv_2301_01041.ThomasFermiTransform

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mambriani Global Thomas–Fermi Neutral-Atom Solution and Boundary-Value Trichotomy

This module completes the Thomas–Fermi theory under standard Lean axioms (Section 1 and
Sections 4.1–4.2 of Seiler and Seiss, `arXiv:2301.01041v1`):

1. **Mambriani neutral-atom global solution $u_\infty$ and critical slope $\omega$**:
   lifting the global smooth unstable Majorana separatrix `majoranaUnstableSol` on $[0, 1]$ via
   Esposito's parametrization $X(t) = 144^{1/3} t^2 e^{2 \mathcal{I}(t)}$,
   $U(t) = e^{-6 \mathcal{I}(t)}$ yields the global neutral-atom solution
   `thomasFermiNeutralAtomSol` on $[0, \infty)$ satisfying $u_\infty(0) = 1$,
   $u_\infty'(0^+) = \omega = -(3/16)^{1/3} v(0)$, $u_\infty > 0$, $u_\infty' < 0$,
   $u_\infty'' = \sqrt{u_\infty^3 / x}$ on $(0, \infty)$, $\lim_{x \to \infty} u_\infty(x) = 0$,
   and global uniqueness among all $[0, \infty)$ solutions vanishing at $\infty$ (via the
   convex-difference maximum principle).
2. **Series representation of $\omega$**: explicit partial-sum / Taylor-series representation
   linking `thomasFermiCriticalSlope` to `majoranaSeriesCoeff` and `majoranaUnstableSol 0`.
3. **Ionization ($u(a) = 0$) and crystal ($b u'(b) - u(b) = 0$) boundary-value trichotomy**:
   strict comparison and shooting uniqueness with respect to the initial slope $u'(0)$ around the
   separatrix $\omega$, proving that solutions with $u'(0) < \omega$ vanish at a unique finite
   ionic radius $a > 0$ (strictly increasing in $u'(0)$), solutions with $u'(0) > \omega$ attain a
   unique positive minimum and satisfy $b u'(b) - u(b) = 0$ (with $b$ strictly decreasing in
   $u'(0)$), and neither non-critical branch can stay positive and bounded on $[0, \infty)$.

## Main declarations

- `Papers.arxiv_2301_01041.IsThomasFermiIVPSolOn`,
  `Papers.arxiv_2301_01041.thomasFermiNeutralAtomSol`,
  `Papers.arxiv_2301_01041.thomasFermiCriticalSlope`,
  `Papers.arxiv_2301_01041.thomasFermiNeutralAtomSol_spec`,
  `Papers.arxiv_2301_01041.thomasFermiCriticalSlope_bounds`,
  `Papers.arxiv_2301_01041.thomasFermi_subsolution_le_supersolution_Icc`,
  `Papers.arxiv_2301_01041.thomasFermi_comparison_Icc`,
  `Papers.arxiv_2301_01041.thomasFermiNeutralAtomSol_unique`,
  `Papers.arxiv_2301_01041.exists_ball_hasSum_majoranaSeries`,
  `Papers.arxiv_2301_01041.thomasFermi_strict_comparison_of_slope_lt`,
  `Papers.arxiv_2301_01041.thomasFermi_subcritical_comparison_and_no_global`,
  `Papers.arxiv_2301_01041.thomasFermi_supercritical_comparison_and_no_decay`,
  `Papers.arxiv_2301_01041.thomasFermi_bvp_monotone_in_initialSlope`,
  `Papers.arxiv_2301_01041.thomasFermi_crystal_functional_strictMono`,
  `Papers.arxiv_2301_01041.thomasFermi_ivp_unique_on_Ico`,
  `Papers.arxiv_2301_01041.thomasFermi_crystal_functional_lt_of_slope_lt`,
  `Papers.arxiv_2301_01041.thomasFermi_shooting_radii_monotone`.

## Source correspondence

- `main.tex` (`arXiv:2301.01041v1`), Section 1 (`(eq:tf)`,
  `(eq:tfbc)`, lines 89–113) and Section 4.1–4.2 (Mambriani existence/uniqueness,
  `(eq:slopeseries)`, neutral atom vs. ion vs. crystal shooting monotonicity, lines 926–943,
  995–1000, 1290–1328).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff Nat NNReal

namespace Papers.arxiv_2301_01041

/-! ### 1. Global Thomas–Fermi Solution Predicate and Neutral-Atom Construction -/

/-- Classical solution predicate for the Thomas–Fermi differential equation $u'' = \sqrt{u^3 / x}$
on $(0, L)$ (where $L \in (0, \infty]$ may be finite or $\infty$, passed as a set $S \subseteq
(0, \infty)$) with $u(0) = 1$, right continuity at $0$, and right initial slope $u'(0^+) = u_1$. -/
def IsThomasFermiIVPSolOn (u₁ : ℝ) (S : Set ℝ) (u : ℝ → ℝ) : Prop :=
  u 0 = 1 ∧ ContinuousWithinAt u (Ici 0) 0 ∧ Tendsto (deriv u) (𝓝[>] 0) (𝓝 u₁) ∧
    ∀ x ∈ S, 0 < x ∧ 0 < u x ∧ DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
      deriv (deriv u) x = Real.sqrt (u x ^ 3 / x)

theorem isThomasFermiIVPSolOn_def (u₁ : ℝ) (S : Set ℝ) (u : ℝ → ℝ) :
    IsThomasFermiIVPSolOn u₁ S u =
      (u 0 = 1 ∧ ContinuousWithinAt u (Ici 0) 0 ∧ Tendsto (deriv u) (𝓝[>] 0) (𝓝 u₁) ∧
        ∀ x ∈ S, 0 < x ∧ 0 < u x ∧ DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
          deriv (deriv u) x = Real.sqrt (u x ^ 3 / x)) := rfl

private lemma tf_esposito_integrand_contOn :
    ContinuousOn
      (fun τ ↦ τ * majoranaUnstableSol τ / (1 - τ ^ 2 * majoranaUnstableSol τ))
      (Ico 0 1) := by
  have hv_cont : ContinuousOn majoranaUnstableSol (Ico 0 1) :=
    contDiffOn_majoranaUnstableSol.continuousOn.mono Ico_subset_Icc_self
  refine (continuousOn_id.mul hv_cont).div ?_ fun t ht ↦
    (majoranaUnstableSol_funnel_bounds ht).2.2.ne'
  exact continuousOn_const.sub ((continuousOn_id.pow 2).mul hv_cont)

private lemma tf_esposito_integrand_nonneg {t : ℝ} (ht : t ∈ Ico 0 1) :
    0 ≤ t * majoranaUnstableSol t / (1 - t ^ 2 * majoranaUnstableSol t) := by
  have hb := majoranaUnstableSol_funnel_bounds ht
  exact div_nonneg (mul_nonneg ht.1 (by linarith [hb.1])) hb.2.2.le

private lemma tf_esposito_integrand_ge_div {t : ℝ} (ht : t ∈ Ioo 0 1) :
    t / (1 - t ^ 2) ≤ t * majoranaUnstableSol t / (1 - t ^ 2 * majoranaUnstableSol t) := by
  have hb := majoranaUnstableSol_funnel_bounds ⟨ht.1.le, ht.2⟩
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hden : 1 - t ^ 2 * majoranaUnstableSol t ≤ 1 - t ^ 2 := by
    nlinarith [sq_nonneg t, hb.1]
  calc t / (1 - t ^ 2)
      ≤ t / (1 - t ^ 2 * majoranaUnstableSol t) :=
        div_le_div_of_nonneg_left ht.1.le hb.2.2 hden
    _ ≤ t * majoranaUnstableSol t / (1 - t ^ 2 * majoranaUnstableSol t) :=
        div_le_div_of_nonneg_right
          (by nlinarith [ht.1, hb.1]) hb.2.2.le

private lemma tendsto_espositoIntegral_nhdsLT_one :
    Tendsto (espositoIntegral majoranaUnstableSol) (𝓝[<] 1) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  let δ : ℝ := min (1 / 2) (Real.exp (-2 * max M 0) / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos (Real.exp_pos _))
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let t₀ : ℝ := 1 - δ
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; linarith
  have ht₀_lt1 : t₀ < 1 := by dsimp [t₀]; linarith
  filter_upwards [Ioo_mem_nhdsLT ht₀_lt1] with t ht
  have ht_pos : 0 < t := ht₀_pos.trans ht.1
  let g : ℝ → ℝ := fun τ ↦ τ * majoranaUnstableSol τ / (1 - τ ^ 2 * majoranaUnstableSol τ)
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 t :=
    (tf_esposito_integrand_contOn.mono (Icc_subset_Ico_right ht.2)).intervalIntegrable_of_Icc
      ht_pos.le
  have hlow_int : IntervalIntegrable (fun τ : ℝ ↦ τ / (1 - τ ^ 2)) MeasureTheory.volume 0 t := by
    refine ((continuousOn_id.div (continuousOn_const.sub (continuousOn_id.pow 2))
      fun τ hτ ↦ ?_).mono (Icc_subset_Ico_right ht.2)).intervalIntegrable_of_Icc ht_pos.le
    change 1 - τ ^ 2 ≠ 0
    nlinarith [hτ.1, hτ.2]
  have hlog_eq : ∫ τ in (0 : ℝ)..t, τ / (1 - τ ^ 2) = -(1 / 2 : ℝ) * Real.log (1 - t ^ 2) := by
    have hder : ∀ τ ∈ Set.uIcc 0 t,
        HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 - s ^ 2)) (τ / (1 - τ ^ 2)) τ := by
      intro τ hτ
      rw [uIcc_of_le ht_pos.le] at hτ
      have hτ1 : τ < 1 := hτ.2.trans_lt ht.2
      have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1]
      have hlin : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s ^ 2) (-(2 * τ)) τ :=
        ((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_pow 2 τ)).congr_deriv (by ring)
      have hlog : HasDerivAt (fun s : ℝ ↦ -(1 / 2 : ℝ) * Real.log (1 - s ^ 2))
          (-(1 / 2 : ℝ) * (-(2 * τ) / (1 - τ ^ 2))) τ := by
        have hlog0 : HasDerivAt Real.log (1 - τ ^ 2)⁻¹ (1 - τ ^ 2) := Real.hasDerivAt_log h1τ
        have hcomp := (hlog0.comp τ hlin).const_mul (-(1 / 2 : ℝ))
        refine hcomp.congr_deriv ?_
        field_simp [h1τ]
      refine hlog.congr_deriv ?_
      field_simp [h1τ]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hlow_int]
    simp
  have hmono_int : ∫ τ in (0 : ℝ)..t, τ / (1 - τ ^ 2) ≤ espositoIntegral majoranaUnstableSol t := by
    rw [espositoIntegral_def]
    refine intervalIntegral.integral_mono_on ht_pos.le hlow_int hg_int fun τ hτ ↦ ?_
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
    · simp
    · exact tf_esposito_integrand_ge_div ⟨hτ_pos, hτ.2.trans_lt ht.2⟩
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith [ht_pos, ht.2]
  have hlog2 : Real.log (1 - t ^ 2) ≤ -2 * max M 0 := by
    have h1 : 1 - t ^ 2 ≤ Real.exp (-2 * max M 0) := by
      have hle : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
      have h21 : 1 + t ≤ 2 := by linarith [ht.2]
      calc 1 - t ^ 2 = (1 + t) * (1 - t) := hle
        _ ≤ 2 * (1 - t) := mul_le_mul_of_nonneg_right h21 h1t_pos.le
        _ ≤ 2 * (Real.exp (-2 * max M 0) / 2) := by
            have : 1 - t ≤ δ := by dsimp [t₀] at ht; linarith [ht.1]
            linarith [this.trans (min_le_right (1 / 2) (Real.exp (-2 * max M 0) / 2))]
        _ = Real.exp (-2 * max M 0) := by ring
    calc Real.log (1 - t ^ 2) ≤ Real.log (Real.exp (-2 * max M 0)) :=
          Real.log_le_log h1t2_pos h1
      _ = -2 * max M 0 := Real.log_exp _
  have hM_le : M ≤ -(1 / 2 : ℝ) * Real.log (1 - t ^ 2) := by
    have : max M 0 ≤ -(1 / 2 : ℝ) * Real.log (1 - t ^ 2) := by linarith
    exact (le_max_left M 0).trans this
  linarith [hM_le, hlog_eq, hmono_int]

private noncomputable def tfUnstableParamX (t : ℝ) : ℝ :=
  tfParamX t (espositoIntegral majoranaUnstableSol t)

private noncomputable def tfUnstableParamU (t : ℝ) : ℝ :=
  tfParamU (espositoIntegral majoranaUnstableSol t)

private noncomputable def tfUnstableParamS (t : ℝ) : ℝ :=
  tfParamSlope (majoranaUnstableSol t) (espositoIntegral majoranaUnstableSol t)

private lemma tfUnstableParam_props :
    tfUnstableParamX 0 = 0 ∧ tfUnstableParamU 0 = 1 ∧
      tfUnstableParamS 0 = thomasFermiInitialSlope (majoranaUnstableSol 0) ∧
      StrictMonoOn tfUnstableParamX (Ico 0 1) ∧
      ContinuousOn tfUnstableParamX (Ico 0 1) ∧
      ContinuousOn tfUnstableParamU (Ico 0 1) ∧
      Tendsto tfUnstableParamX (𝓝[<] 1) atTop ∧
      Tendsto tfUnstableParamU (𝓝[<] 1) (𝓝 0) ∧
      (∀ t ∈ Ioo 0 1, 0 < tfUnstableParamX t ∧ 0 < tfUnstableParamU t ∧
        HasDerivAt tfUnstableParamX
          (2 * (144 : ℝ) ^ (1 / 3 : ℝ) * t *
            Real.exp (2 * espositoIntegral majoranaUnstableSol t) /
            (1 - t ^ 2 * majoranaUnstableSol t)) t ∧
        HasDerivAt tfUnstableParamU (tfUnstableParamS t * deriv tfUnstableParamX t) t ∧
        HasDerivAt tfUnstableParamS
          (Real.sqrt (tfUnstableParamU t ^ 3 / tfUnstableParamX t) * deriv tfUnstableParamX t) t ∧
        majoranaT (tfUnstableParamX t) (tfUnstableParamU t) = t ∧
        majoranaV (tfUnstableParamU t) (tfUnstableParamS t) = majoranaUnstableSol t) := by
  have hv_cont : ContinuousOn majoranaUnstableSol (Ico 0 1) :=
    contDiffOn_majoranaUnstableSol.continuousOn.mono Ico_subset_Icc_self
  have hv_diff : ∀ t ∈ Ioo 0 1, DifferentiableAt ℝ majoranaUnstableSol t := fun t ht ↦
    ((majoranaUnstableSol_ode_on_Icc (Ioo_subset_Icc_self ht)).1.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).differentiableAt
  have hv_dom : ∀ t ∈ Ico 0 1, t ^ 2 * majoranaUnstableSol t < 1 := fun t ht ↦
    sub_pos.mp (majoranaUnstableSol_funnel_bounds ht).2.2
  have hv_ode : ∀ t ∈ Ioo 0 1,
      majoranaG (t, majoranaUnstableSol t) * deriv majoranaUnstableSol t =
        majoranaF (t, majoranaUnstableSol t) := fun t ht ↦ by
    have h := (majoranaUnstableSol_ode_on_Icc (Ioo_subset_Icc_self ht)).2
    rwa [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at h
  obtain ⟨hX0, hU0, hS0, hX_mono, hX_cont, hU_cont, hderivs⟩ :=
    esposito_backTransform_deriv_identities zero_lt_one hv_cont hv_diff hv_dom hv_ode
  have hX_top : Tendsto tfUnstableParamX (𝓝[<] 1) atTop := by
    have h144 : (0 : ℝ) < (144 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hprod_pos : Tendsto (fun t : ℝ ↦ (144 : ℝ) ^ (1 / 3 : ℝ) * t ^ 2) (𝓝[<] 1)
        (𝓝 ((144 : ℝ) ^ (1 / 3 : ℝ) * 1 ^ 2)) :=
      ((continuous_const.mul (continuous_id.pow 2)).tendsto 1).mono_left nhdsWithin_le_nhds
    have hexp_top : Tendsto (fun t : ℝ ↦ Real.exp (2 * espositoIntegral majoranaUnstableSol t))
        (𝓝[<] 1) atTop :=
      Real.tendsto_exp_atTop.comp
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_espositoIntegral_nhdsLT_one)
    refine Tendsto.pos_mul_atTop ?_ hprod_pos hexp_top
    simpa [one_pow, mul_one] using h144
  have hU_zero : Tendsto tfUnstableParamU (𝓝[<] 1) (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -6 * espositoIntegral majoranaUnstableSol t)
        (𝓝[<] 1) atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num : (-6 : ℝ) < 0)
        tendsto_espositoIntegral_nhdsLT_one
    exact Real.tendsto_exp_atBot.comp hneg
  exact ⟨hX0, hU0, hS0, hX_mono, hX_cont, hU_cont, hX_top, hU_zero, hderivs⟩

lemma exists_global_tf_neutralAtom :
    ∃ u : ℝ → ℝ,
      IsThomasFermiIVPSolOn (thomasFermiInitialSlope (majoranaUnstableSol 0)) (Ioi 0) u ∧
      StrictAntiOn u (Ici 0) ∧
      Tendsto u atTop (𝓝 0) ∧
      (∀ x : ℝ, 0 < x →
        (majoranaT x (u x), majoranaV (u x) (deriv u x)) ∈
          {p : ℝ × ℝ | ∃ t ∈ Ioo 0 1, p = (t, majoranaUnstableSol t)}) := by
  classical
  obtain ⟨hX0, hU0, hS0, hX_mono, hX_cont, hU_cont, hX_top, hU_zero, hderivs⟩ :=
    tfUnstableParam_props
  let X : ℝ → ℝ := tfUnstableParamX
  let U : ℝ → ℝ := tfUnstableParamU
  let S : ℝ → ℝ := tfUnstableParamS
  have him : Ici (0 : ℝ) ⊆ X '' Ico 0 1 := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, hX0⟩
    · obtain ⟨t₁, ht₁_gt, ht₁_Ioo⟩ := ((tendsto_atTop.mp hX_top (x + 1)).and
        (Ioo_mem_nhdsLT zero_lt_one)).exists
      have hx_mem : x ∈ Icc (X 0) (X t₁) := by
        change x ∈ Icc (tfUnstableParamX 0) (tfUnstableParamX t₁)
        exact ⟨by rw [hX0]; exact hx_pos.le, by linarith⟩
      obtain ⟨t, ht_Icc, rfl⟩ := intermediate_value_Icc ht₁_Ioo.1.le
        (hX_cont.mono (Icc_subset_Ico_right ht₁_Ioo.2)) hx_mem
      exact ⟨t, ⟨ht_Icc.1, ht_Icc.2.trans_lt ht₁_Ioo.2⟩, rfl⟩
  let τ : ℝ → ℝ := fun x ↦ if hx : 0 ≤ x then (him hx).choose else 0
  have hτ_mem : ∀ x : ℝ, 0 ≤ x → τ x ∈ Ico 0 1 ∧ X (τ x) = x := fun x hx ↦ by
    have hsp := (him hx).choose_spec
    simpa only [τ, hx, ↓reduceDIte] using hsp
  have hτ_left : ∀ t ∈ Ico (0 : ℝ) 1, τ (X t) = t := fun t ht ↦ by
    have hXt_nn : 0 ≤ X t := hX0 ▸ hX_mono.monotoneOn ⟨le_rfl, zero_lt_one⟩ ht ht.1
    have hsp := hτ_mem (X t) hXt_nn
    exact hX_mono.injOn hsp.1 ht hsp.2
  have hτ0 : τ 0 = 0 := by
    have h := hτ_left 0 ⟨le_rfl, zero_lt_one⟩
    change τ (tfUnstableParamX 0) = 0 at h
    rwa [hX0] at h
  have hτ_Ioo : ∀ x : ℝ, 0 < x → τ x ∈ Ioo 0 1 := fun x hx ↦ by
    have hm := (hτ_mem x hx.le).1
    have hXτ := (hτ_mem x hx.le).2
    have hne0 : τ x ≠ 0 := fun h0 ↦ by
      have hX0' : X (τ x) = 0 := by rw [h0]; exact hX0
      linarith [hx, hXτ, hX0']
    exact ⟨lt_of_le_of_ne hm.1 hne0.symm, hm.2⟩
  have hτ_mono : StrictMonoOn τ (Ici 0) := by
    intro x₁ hx₁ x₂ hx₂ hxlt
    rcases lt_trichotomy (τ x₁) (τ x₂) with hlt | heq | hgt
    · exact hlt
    · have h1 := (hτ_mem x₁ hx₁).2
      have h2 := (hτ_mem x₂ hx₂).2
      rw [heq] at h1; linarith
    · have hle := hX_mono.monotoneOn (hτ_mem x₂ hx₂).1 (hτ_mem x₁ hx₁).1 hgt.le
      change X (τ x₂) ≤ X (τ x₁) at hle
      rw [(hτ_mem x₁ hx₁).2, (hτ_mem x₂ hx₂).2] at hle; linarith
  have hτ_tend_1 : Tendsto τ atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, ?_⟩
    · let t₁ : ℝ := max (1 / 2) (1 - ε / 2)
      have ht₁_Ico : t₁ ∈ Ico 0 1 := ⟨by linarith [le_max_left (1 / 2 : ℝ) (1 - ε / 2)],
        max_lt (by norm_num) (by linarith)⟩
      refine ⟨X t₁ + 1, fun x hx ↦ ?_⟩
      have hx_nn : 0 ≤ x := by
        have hX_nn : 0 ≤ X t₁ := hX0 ▸ hX_mono.monotoneOn ⟨le_rfl, zero_lt_one⟩ ht₁_Ico ht₁_Ico.1
        linarith
      have hlt : t₁ < τ x := by
        rw [← hτ_left t₁ ht₁_Ico]
        exact hτ_mono (hX0 ▸ hX_mono.monotoneOn ⟨le_rfl, zero_lt_one⟩ ht₁_Ico ht₁_Ico.1)
          hx_nn (by linarith)
      have hlt1 : τ x < 1 := (hτ_mem x hx_nn).1.2
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt1), neg_sub]
      have h1_le : 1 - ε / 2 ≤ t₁ := le_max_right _ _
      linarith
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with x hx
      exact (hτ_Ioo x hx).2
  have hτ_cont : ContinuousOn τ (Ici 0) := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · refine hτ_mono.continuousWithinAt_right_of_exists_between self_mem_nhdsWithin
        fun t ht ↦ ?_
      have ht0 : 0 < t := by rwa [hτ0] at ht
      let t' : ℝ := min t (1 / 2)
      have ht'_Ico : t' ∈ Ico 0 1 := ⟨(lt_min ht0 (by norm_num)).le,
        (min_le_right _ _).trans_lt (by norm_num)⟩
      have hXt'_nn : 0 ≤ X t' := hX0 ▸ hX_mono.monotoneOn ⟨le_rfl, zero_lt_one⟩ ht'_Ico ht'_Ico.1
      exact ⟨X t', hXt'_nn, by rw [hτ0, hτ_left t' ht'_Ico]; exact lt_min ht0 (by norm_num),
        by rw [hτ_left t' ht'_Ico]; exact min_le_left _ _⟩
    · have hτx_Ioo := hτ_Ioo x hx_pos
      have hx_le : x ≤ X ((τ x + 1) / 2) := by
        have ht2 : (τ x + 1) / 2 ∈ Ico 0 1 :=
          ⟨by linarith [hτx_Ioo.1], by linarith [hτx_Ioo.2]⟩
        have hlt : τ x < (τ x + 1) / 2 := by linarith [hτx_Ioo.2]
        have hXlt := hX_mono (hτ_mem x hx_pos.le).1 ht2 hlt
        change X (τ x) < X ((τ x + 1) / 2) at hXlt
        rw [(hτ_mem x hx_pos.le).2] at hXlt
        exact hXlt.le
      refine (hτ_mono.continuousAt_of_exists_between (Ici_mem_nhds hx_pos)
        (fun t ht ↦ ?_) (fun t ht ↦ ?_)).continuousWithinAt
      · have h0_lt : 0 < τ x := (hτ_Ioo x hx_pos).1
        let t' : ℝ := max t 0
        have ht' : t' < τ x := max_lt ht h0_lt
        have ht'_Ico : t' ∈ Ico 0 1 := ⟨le_max_right _ _, ht'.trans (hτ_Ioo x hx_pos).2⟩
        have hXt'_nn : 0 ≤ X t' := hX0 ▸ hX_mono.monotoneOn ⟨le_rfl, zero_lt_one⟩ ht'_Ico ht'_Ico.1
        exact ⟨X t', hXt'_nn, by rw [hτ_left t' ht'_Ico]; exact le_max_left _ _,
          by rw [hτ_left t' ht'_Ico]; exact ht'⟩
      · let t' : ℝ := min t ((τ x + 1) / 2)
        have ht' : τ x < t' := lt_min ht (by linarith [(hτ_Ioo x hx_pos).2])
        have ht'_Ico : t' ∈ Ico 0 1 :=
          ⟨(hτ_Ioo x hx_pos).1.le.trans ht'.le,
           (min_le_right _ _).trans_lt (by linarith [(hτ_Ioo x hx_pos).2])⟩
        have hXt'_nn : 0 ≤ X t' := hX0 ▸ hX_mono.monotoneOn ⟨le_rfl, zero_lt_one⟩ ht'_Ico ht'_Ico.1
        exact ⟨X t', hXt'_nn, by rw [hτ_left t' ht'_Ico]; exact ht',
          by rw [hτ_left t' ht'_Ico]; exact min_le_left _ _⟩
  let u : ℝ → ℝ := fun x ↦ U (τ x)
  have hX'_pos : ∀ x : ℝ, 0 < x → 0 < deriv X (τ x) := fun x hx ↦ by
    have ht := hτ_Ioo x hx
    rw [(hderivs (τ x) ht).2.2.1.deriv]
    have hg : 0 < 1 - (τ x) ^ 2 * majoranaUnstableSol (τ x) :=
      (majoranaUnstableSol_funnel_bounds ⟨ht.1.le, ht.2⟩).2.2
    have h144 : (0 : ℝ) < (144 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) h144) ht.1) (Real.exp_pos _)) hg
  have hτ_diff : ∀ x : ℝ, 0 < x → HasDerivAt τ (deriv X (τ x))⁻¹ x := fun x hx ↦ by
    have ht := hτ_Ioo x hx
    have hXd := (hderivs (τ x) ht).2.2.1
    have hXd' : HasDerivAt X (deriv X (τ x)) (τ x) := by rw [hXd.deriv]; exact hXd
    have hc_at : ContinuousAt τ x := hτ_cont.continuousAt (Ici_mem_nhds hx)
    have hinv_ev : ∀ᶠ y in 𝓝 x, X (τ y) = y :=
      Filter.Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ (hτ_mem y (le_of_lt hy)).2
    exact hXd'.of_local_left_inverse hc_at (hX'_pos x hx).ne' hinv_ev
  have hdu_eq : ∀ x : ℝ, 0 < x → HasDerivAt u (S (τ x)) x := fun x hx ↦ by
    have ht := hτ_Ioo x hx
    have hUd := (hderivs (τ x) ht).2.2.2.1
    refine (hUd.comp x (hτ_diff x hx)).congr_deriv ?_
    rw [mul_assoc, mul_inv_cancel₀ (hX'_pos x hx).ne', mul_one]
  have hd2u : ∀ x : ℝ, 0 < x →
      HasDerivAt (deriv u) (Real.sqrt (u x ^ 3 / x)) x := fun x hx ↦ by
    have ht := hτ_Ioo x hx
    have hSd := (hderivs (τ x) ht).2.2.2.2.1
    have hcomp := hSd.comp x (hτ_diff x hx)
    have heq : deriv u =ᶠ[𝓝 x] S ∘ τ :=
      Filter.Eventually.mono (Ioi_mem_nhds hx) fun y hy ↦ (hdu_eq y hy).deriv
    refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [mul_assoc, mul_inv_cancel₀ (hX'_pos x hx).ne', mul_one]
    have hXτ := (hτ_mem x hx.le).2
    change Real.sqrt (U (τ x) ^ 3 / X (τ x)) = Real.sqrt (u x ^ 3 / x)
    rw [hXτ]
  have hu_cont : ContinuousWithinAt u (Ici 0) 0 := by
    have hu_Ici : ContinuousOn u (Ici 0) :=
      hU_cont.comp hτ_cont fun x hx ↦ (hτ_mem x hx).1
    exact hu_Ici 0 le_rfl
  have hI_cont : ContinuousWithinAt (espositoIntegral majoranaUnstableSol) (Ico 0 1) 0 := by
    have hint : MeasureTheory.IntegrableOn
        (fun τ ↦ τ * majoranaUnstableSol τ / (1 - τ ^ 2 * majoranaUnstableSol τ))
        (uIcc 0 (1 / 2)) := by
      rw [uIcc_of_le (by norm_num)]
      exact (tf_esposito_integrand_contOn.mono
        (Icc_subset_Ico_right (by norm_num))).integrableOn_Icc
    have hc := intervalIntegral.continuousOn_primitive_interval hint
    have hnh : Icc 0 (1 / 2 : ℝ) ∈ 𝓝[Ico 0 1] (0 : ℝ) := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Iio (1 / 2), Iio_mem_nhds (by norm_num), fun y hy ↦ ⟨hy.2.1, hy.1.le⟩⟩
    exact ((hc 0 (by rw [uIcc_of_le (by norm_num)]; exact ⟨le_rfl, by norm_num⟩)).mono
      (by rw [uIcc_of_le (by norm_num)])).mono_of_mem_nhdsWithin hnh
  have hS_cont : ContinuousWithinAt S (Ico 0 1) 0 := by
    have hv0 : ContinuousWithinAt majoranaUnstableSol (Ico 0 1) 0 :=
      contDiffOn_majoranaUnstableSol.continuousOn.mono Ico_subset_Icc_self 0 ⟨le_rfl, zero_lt_one⟩
    have hexp : ContinuousWithinAt
        (fun t : ℝ ↦ Real.exp (-8 * espositoIntegral majoranaUnstableSol t)) (Ico 0 1) 0 :=
      ContinuousWithinAt.rexp (continuousWithinAt_const.mul hI_cont)
    exact (continuousWithinAt_const.mul hv0).mul hexp
  have hτ_tend0 : Tendsto τ (𝓝[>] 0) (𝓝[Ico 0 1] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Tendsto τ (𝓝[Ici 0] 0) (𝓝 0) := by
        have hc0 := hτ_cont 0 le_rfl
        rwa [ContinuousWithinAt, hτ0] at hc0
      exact h0.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        nhdsWithin_le_nhds (Filter.Eventually.mono self_mem_nhdsWithin fun _ hx ↦ le_of_lt hx))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (hτ_mem x (le_of_lt hx)).1
  have hdu0_lim : Tendsto (deriv u) (𝓝[>] 0)
      (𝓝 (thomasFermiInitialSlope (majoranaUnstableSol 0))) := by
    have hS_lim : Tendsto (fun x ↦ S (τ x)) (𝓝[>] 0) (𝓝 (S 0)) :=
      hS_cont.tendsto.comp hτ_tend0
    rw [← hS0]
    exact hS_lim.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun x hx ↦
      (hdu_eq x hx).deriv.symm)
  have hu_anti : StrictAntiOn u (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) (hU_cont.comp hτ_cont fun x hx ↦
      (hτ_mem x hx).1) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hdu_eq x hx).deriv]
    have ht := hτ_Ioo x hx
    have hvt_gt1 : 1 < majoranaUnstableSol (τ x) :=
      (majoranaUnstableSol_funnel_bounds ⟨ht.1.le, ht.2⟩).1
    have h144_neg_pos : (0 : ℝ) < (144 : ℝ) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hexp_pos : 0 < Real.exp (-8 * espositoIntegral majoranaUnstableSol (τ x)) :=
      Real.exp_pos _
    change -3 * (144 : ℝ) ^ (-(1 / 3 : ℝ)) * majoranaUnstableSol (τ x) *
      Real.exp (-8 * espositoIntegral majoranaUnstableSol (τ x)) < 0
    have hprod_pos : 0 < (144 : ℝ) ^ (-(1 / 3 : ℝ)) * majoranaUnstableSol (τ x) *
        Real.exp (-8 * espositoIntegral majoranaUnstableSol (τ x)) :=
      mul_pos (mul_pos h144_neg_pos (by linarith)) hexp_pos
    linarith
  refine ⟨u, ⟨?_, hu_cont, hdu0_lim, fun x hx ↦ ?_⟩, hu_anti, hU_zero.comp hτ_tend_1, fun x hx ↦ ?_⟩
  · change U (τ 0) = 1; rw [hτ0]; exact hU0
  · exact ⟨hx, (hderivs (τ x) (hτ_Ioo x hx)).2.1, (hdu_eq x hx).differentiableAt,
      (hd2u x hx).differentiableAt, (hd2u x hx).deriv⟩
  · have ht := hτ_Ioo x hx
    have hd := hderivs (τ x) ht
    have hXτ := (hτ_mem x hx.le).2
    have hdu_at : deriv u x = S (τ x) := (hdu_eq x hx).deriv
    have hT_eq : majoranaT x (u x) = τ x := by
      have h1 := hd.2.2.2.2.2.1
      change majoranaT (X (τ x)) (U (τ x)) = τ x at h1
      rwa [hXτ] at h1
    have hV_eq : majoranaV (u x) (deriv u x) = majoranaUnstableSol (τ x) := by
      rw [hdu_at]; exact hd.2.2.2.2.2.2
    exact ⟨τ x, ht, Prod.ext hT_eq hV_eq⟩

/-- **Mambriani global neutral-atom solution $u_\infty : [0, \infty) \to \mathbb{R}$** of the
Thomas–Fermi equation $u'' = \sqrt{u^3 / x}$, $u(0) = 1$, $\lim_{x \to \infty} u(x) = 0$. -/
noncomputable def thomasFermiNeutralAtomSol : ℝ → ℝ :=
  Classical.choose exists_global_tf_neutralAtom

/-- **Critical Thomas–Fermi initial slope** $\omega = u_\infty'(0^+) = -(3/16)^{1/3} v(0)$, where
$v(0) = \mathrm{majoranaUnstableSol}\,0$. -/
noncomputable def thomasFermiCriticalSlope : ℝ :=
  thomasFermiInitialSlope (majoranaUnstableSol 0)

theorem thomasFermiCriticalSlope_def :
    thomasFermiCriticalSlope = thomasFermiInitialSlope (majoranaUnstableSol 0) := rfl

/-- **Global Mambriani existence, positivity, strict monotonicity, asymptotic decay, and Majorana
orbit correspondence** for `thomasFermiNeutralAtomSol`:
1. $u_\infty$ solves $u''(x) = \sqrt{u(x)^3 / x}$ on $(0, \infty)$ with $u_\infty(0) = 1$,
   right continuity at $0$, and initial slope $u_\infty'(0^+) = \omega$;
2. $u_\infty$ is strictly decreasing on $[0, \infty)$ and satisfies $0 < u_\infty(x) \le 1$;
3. $\lim_{x \to \infty} u_\infty(x) = 0$;
4. every point $(x, u_\infty(x), u_\infty'(x))$ ($x > 0$) projects under the Majorana map onto the
   unstable separatrix graph $\{(t, v(t)) \mid t \in (0, 1)\}$. -/
theorem thomasFermiNeutralAtomSol_spec :
    IsThomasFermiIVPSolOn thomasFermiCriticalSlope (Ioi 0) thomasFermiNeutralAtomSol ∧
      StrictAntiOn thomasFermiNeutralAtomSol (Ici 0) ∧
      (∀ x : ℝ, 0 ≤ x → 0 < thomasFermiNeutralAtomSol x ∧ thomasFermiNeutralAtomSol x ≤ 1) ∧
      Tendsto thomasFermiNeutralAtomSol atTop (𝓝 0) ∧
      (∀ x : ℝ, 0 < x →
        (majoranaT x (thomasFermiNeutralAtomSol x),
          majoranaV (thomasFermiNeutralAtomSol x) (deriv thomasFermiNeutralAtomSol x)) ∈
          {p : ℝ × ℝ | ∃ t ∈ Ioo 0 1, p = (t, majoranaUnstableSol t)}) := by
  have hspec := Classical.choose_spec exists_global_tf_neutralAtom
  change IsThomasFermiIVPSolOn thomasFermiCriticalSlope (Ioi 0) thomasFermiNeutralAtomSol ∧
    StrictAntiOn thomasFermiNeutralAtomSol (Ici 0) ∧
    Tendsto thomasFermiNeutralAtomSol atTop (𝓝 0) ∧
    (∀ x : ℝ, 0 < x →
      (majoranaT x (thomasFermiNeutralAtomSol x),
        majoranaV (thomasFermiNeutralAtomSol x) (deriv thomasFermiNeutralAtomSol x)) ∈
        {p : ℝ × ℝ | ∃ t ∈ Ioo 0 1, p = (t, majoranaUnstableSol t)}) at hspec
  refine ⟨hspec.1, hspec.2.1, fun x hx ↦ ⟨?_, ?_⟩, hspec.2.2.1, hspec.2.2.2⟩
  · rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [hspec.1.1]; exact zero_lt_one
    · exact (hspec.1.2.2.2 x hx_pos).2.1
  · rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [hspec.1.1]
    · exact hspec.1.1 ▸ (hspec.2.1 le_rfl hx hx_pos).le

/-- Quantitative bounds on the critical Thomas–Fermi slope $\omega = u_\infty'(0^+)$:
$-(3/16)^{1/3} > \omega$ (in particular $\omega < -0.57 < 0$), and $1 < v(0)$. -/
theorem thomasFermiCriticalSlope_bounds :
    1 < majoranaUnstableSol 0 ∧
      thomasFermiCriticalSlope < -(3 / 16 : ℝ) ^ (1 / 3 : ℝ) ∧
      thomasFermiCriticalSlope < 0 := by
  have hv0 : 1 < majoranaUnstableSol 0 :=
    (majoranaUnstableSol_funnel_bounds ⟨le_rfl, zero_lt_one⟩).1
  have hc_pos : 0 < (3 / 16 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hlt : thomasFermiCriticalSlope < -(3 / 16 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [thomasFermiCriticalSlope_def, thomasFermiInitialSlope_def]
    nlinarith
  exact ⟨hv0, hlt, hlt.trans (by linarith)⟩

/-! ### 2. Convex-Difference Comparison Principle and Mambriani Global Uniqueness -/

/-- **Sub/supersolution comparison principle for the Thomas–Fermi operator on $[a, b]$
($0 \le a < b$)**: if $u_1$ is a subsolution ($u_1'' \ge \sqrt{u_1^3 / x}$) and $u_2$ is a
supersolution ($u_2'' \le \sqrt{u_2^3 / x}$) on $(a, b)$ with $u_2 \ge 0$ on $(a, b)$,
$u_1(a) \le u_2(a)$, and $u_1(b) \le u_2(b)$, then $u_1 \le u_2$ throughout $[a, b]$. -/
theorem thomasFermi_subsolution_le_supersolution_Icc {a b : ℝ} (ha : 0 ≤ a) (_hab : a < b)
    {u₁ u₂ : ℝ → ℝ}
    (hu₁_cont : ContinuousOn u₁ (Icc a b)) (hu₂_cont : ContinuousOn u₂ (Icc a b))
    (hu₂_nn : ∀ x ∈ Ioo a b, 0 ≤ u₂ x)
    (hu₁_ode : ∀ x ∈ Ioo a b,
      DifferentiableAt ℝ u₁ x ∧ DifferentiableAt ℝ (deriv u₁) x ∧
        Real.sqrt (u₁ x ^ 3 / x) ≤ deriv (deriv u₁) x)
    (hu₂_ode : ∀ x ∈ Ioo a b,
      DifferentiableAt ℝ u₂ x ∧ DifferentiableAt ℝ (deriv u₂) x ∧
        deriv (deriv u₂) x ≤ Real.sqrt (u₂ x ^ 3 / x))
    (hba : u₁ a ≤ u₂ a) (hbb : u₁ b ≤ u₂ b) :
    ∀ x ∈ Icc a b, u₁ x ≤ u₂ x := by
  intro x hx
  by_contra! hgt
  let d : ℝ → ℝ := fun t ↦ u₁ t - u₂ t
  have hd_cont : ContinuousOn d (Icc a b) := hu₁_cont.sub hu₂_cont
  obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hd_cont
  have hd_pos : 0 < d xm := (sub_pos.mpr hgt).trans_le (hmax hx)
  have hxm_ne_a : xm ≠ a := fun h0 ↦ by
    have hle : d xm ≤ 0 := by rw [h0]; exact sub_nonpos.mpr hba
    linarith
  have hxm_ne_b : xm ≠ b := fun h0 ↦ by
    have hle : d xm ≤ 0 := by rw [h0]; exact sub_nonpos.mpr hbb
    linarith
  have hxm_Ioo : xm ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hxm.1 hxm_ne_a.symm, lt_of_le_of_ne hxm.2 hxm_ne_b⟩
  have hloc : IsLocalMax d xm := hmax.isLocalMax (Icc_mem_nhds hxm_Ioo.1 hxm_Ioo.2)
  have hxm_pos : 0 < xm := ha.trans_lt hxm_Ioo.1
  have hd1 := hu₁_ode xm hxm_Ioo
  have hd2 := hu₂_ode xm hxm_Ioo
  have hd_diff1 : DifferentiableAt ℝ d xm := hd1.1.sub hd2.1
  have hev_deriv : deriv d =ᶠ[𝓝 xm] fun t ↦ deriv u₁ t - deriv u₂ t := by
    have hev1 : ∀ᶠ t in 𝓝 xm, DifferentiableAt ℝ u₁ t ∧ DifferentiableAt ℝ u₂ t :=
      Filter.Eventually.mono (Ioo_mem_nhds hxm_Ioo.1 hxm_Ioo.2) fun t ht ↦
        ⟨(hu₁_ode t ht).1, (hu₂_ode t ht).1⟩
    filter_upwards [hev1] with t ht
    exact (ht.1.hasDerivAt.sub ht.2.hasDerivAt).deriv
  have hd_diff2 : DifferentiableAt ℝ (deriv d) xm :=
    (hd1.2.1.sub hd2.2.1).congr_of_eventuallyEq hev_deriv
  have hd'_zero : deriv d xm = 0 := hloc.deriv_eq_zero
  have hd''_pos : 0 < deriv (deriv d) xm := by
    rw [hev_deriv.deriv_eq]
    have hsub : deriv (fun t ↦ deriv u₁ t - deriv u₂ t) xm =
        deriv (deriv u₁) xm - deriv (deriv u₂) xm :=
      (hd1.2.1.hasDerivAt.sub hd2.2.1.hasDerivAt).deriv
    rw [hsub]
    have hlt3 : u₂ xm ^ 3 < u₁ xm ^ 3 :=
      pow_lt_pow_left₀ (sub_pos.mp hd_pos) (hu₂_nn xm hxm_Ioo) (by decide)
    have hdiv_lt : u₂ xm ^ 3 / xm < u₁ xm ^ 3 / xm := div_lt_div_of_pos_right hlt3 hxm_pos
    have hsq_lt : Real.sqrt (u₂ xm ^ 3 / xm) < Real.sqrt (u₁ xm ^ 3 / xm) :=
      Real.sqrt_lt_sqrt (div_nonneg (pow_nonneg (hu₂_nn xm hxm_Ioo) 3) hxm_pos.le) hdiv_lt
    linarith [hd1.2.2, hd2.2.2]
  have hd_gt_slope : ∀ᶠ t in 𝓝[>] xm, 0 < deriv d t := by
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hd_diff2.hasDerivAt).mono_left
      (nhdsWithin_mono xm (fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht)))
    have hgt' := hsl.eventually (Ioi_mem_nhds hd''_pos)
    filter_upwards [hgt', self_mem_nhdsWithin] with t ht htxm
    have ht0 : 0 < t - xm := sub_pos.mpr htxm
    have hsl_eq : slope (deriv d) xm t = (deriv d t - deriv d xm) / (t - xm) :=
      slope_def_field _ _ _
    rw [hsl_eq, hd'_zero, sub_zero] at ht
    have hmul := mul_pos ht ht0
    rwa [div_mul_cancel₀ _ ht0.ne'] at hmul
  have hdiff_ev : ∀ᶠ t in 𝓝 xm, DifferentiableAt ℝ d t := by
    filter_upwards [Ioo_mem_nhds hxm_Ioo.1 hxm_Ioo.2] with t ht
    exact (hu₁_ode t ht).1.sub (hu₂_ode t ht).1
  obtain ⟨r, hr, _⟩ := Metric.mem_nhds_iff.mp hdiff_ev
  obtain ⟨r', hr', hr'_Ioo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hd_gt_slope.and (Ioo_mem_nhdsGT hxm_Ioo.2))
  have hr'_pos : 0 < r' - xm := sub_pos.mpr hr'
  let t₁ : ℝ := xm + min (r / 2) ((r' - xm) / 2)
  have ht₁_gt : xm < t₁ := by dsimp [t₁]; linarith [lt_min (half_pos hr) (half_pos hr'_pos)]
  have ht₁_lt_r' : t₁ < r' := by
    dsimp [t₁]; linarith [min_le_right (r / 2) ((r' - xm) / 2)]
  have ht₁_lt_b : t₁ < b := (hr'_Ioo ⟨ht₁_gt, ht₁_lt_r'⟩).2.2
  have hIcc_sub : Icc xm t₁ ⊆ Icc a b :=
    Icc_subset_Icc hxm_Ioo.1.le ht₁_lt_b.le
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope d ht₁_gt (hd_cont.mono hIcc_sub)
    (fun t ht ↦ ((hu₁_ode t ⟨hxm_Ioo.1.trans ht.1, ht.2.trans ht₁_lt_b⟩).1.sub
      (hu₂_ode t ⟨hxm_Ioo.1.trans ht.1, ht.2.trans ht₁_lt_b⟩).1).differentiableWithinAt)
  have hc_in : c ∈ Ioo xm r' := ⟨hc.1, hc.2.trans ht₁_lt_r'⟩
  have hdc_pos : 0 < deriv d c := (hr'_Ioo hc_in).1
  have hdt₁_gt : d xm < d t₁ := by
    have hsub : 0 < (d t₁ - d xm) / (t₁ - xm) := hmv ▸ hdc_pos
    have hmul := mul_pos hsub (sub_pos.mpr ht₁_gt)
    rw [div_mul_cancel₀ _ (sub_pos.mpr ht₁_gt).ne'] at hmul
    linarith
  have hdt₁_le : d t₁ ≤ d xm := hmax ⟨hxm_Ioo.1.le.trans ht₁_gt.le, ht₁_lt_b.le⟩
  linarith

/-- **Thomas–Fermi comparison principle on $[a, b]$ ($0 \le a < b$)**: if $u_1, u_2$ are
nonnegative continuous functions on $[a, b]$ solving $u_i'' = \sqrt{u_i^3 / x}$ on $(a, b)$ with
$u_1(a) \le u_2(a)$ and $u_1(b) \le u_2(b)$, then $u_1 \le u_2$ on $[a, b]$. -/
theorem thomasFermi_comparison_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {u₁ u₂ : ℝ → ℝ}
    (hu₁_cont : ContinuousOn u₁ (Icc a b)) (hu₂_cont : ContinuousOn u₂ (Icc a b))
    (hu₂_nn : ∀ x ∈ Ioo a b, 0 ≤ u₂ x)
    (hu₁_ode : ∀ x ∈ Ioo a b,
      DifferentiableAt ℝ u₁ x ∧ DifferentiableAt ℝ (deriv u₁) x ∧
        deriv (deriv u₁) x = Real.sqrt (u₁ x ^ 3 / x))
    (hu₂_ode : ∀ x ∈ Ioo a b,
      DifferentiableAt ℝ u₂ x ∧ DifferentiableAt ℝ (deriv u₂) x ∧
        deriv (deriv u₂) x = Real.sqrt (u₂ x ^ 3 / x))
    (hba : u₁ a ≤ u₂ a) (hbb : u₁ b ≤ u₂ b) :
    ∀ x ∈ Icc a b, u₁ x ≤ u₂ x :=
  thomasFermi_subsolution_le_supersolution_Icc ha hab hu₁_cont hu₂_cont hu₂_nn
    (fun t ht ↦ ⟨(hu₁_ode t ht).1, (hu₁_ode t ht).2.1, (hu₁_ode t ht).2.2.ge⟩)
    (fun t ht ↦ ⟨(hu₂_ode t ht).1, (hu₂_ode t ht).2.1, (hu₂_ode t ht).2.2.le⟩)
    hba hbb

private lemma thomasFermi_le_of_tendsto_zero {u v : ℝ → ℝ}
    (hu0 : u 0 = 1) (hv0 : v 0 = 1)
    (hu_cont : ContinuousOn u (Ici 0)) (hv_cont : ContinuousOn v (Ici 0))
    (hu_nn : ∀ x : ℝ, 0 < x → 0 ≤ u x) (hv_nn : ∀ x : ℝ, 0 < x → 0 ≤ v x)
    (hu_ode : ∀ x : ℝ, 0 < x →
      DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
        deriv (deriv u) x = Real.sqrt (u x ^ 3 / x))
    (hv_ode : ∀ x : ℝ, 0 < x →
      DifferentiableAt ℝ v x ∧ DifferentiableAt ℝ (deriv v) x ∧
        deriv (deriv v) x = Real.sqrt (v x ^ 3 / x))
    (hu_inf : Tendsto u atTop (𝓝 0)) :
    ∀ x : ℝ, 0 ≤ x → u x ≤ v x := by
  intro x hx
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [hu0, hv0]; linarith
  · have hev : ∀ᶠ b in atTop, u b < ε := hu_inf.eventually (gt_mem_nhds hε)
    obtain ⟨b, hbu, hbx⟩ := (hev.and (Ioi_mem_atTop x)).exists
    have hb_pos : 0 < b := hx_pos.trans hbx
    have hcmp := thomasFermi_subsolution_le_supersolution_Icc (a := 0) (b := b) le_rfl hb_pos
      (u₁ := fun s ↦ u s - ε)
      ((hu_cont.sub continuousOn_const).mono Icc_subset_Ici_self)
      (hv_cont.mono Icc_subset_Ici_self)
      (fun t ht ↦ hv_nn t ht.1)
      (fun t ht ↦ by
        have ho := hu_ode t ht.1
        have hev' : (fun s ↦ deriv (fun y ↦ u y - ε) s) =ᶠ[𝓝 t] deriv u :=
          Filter.Eventually.of_forall fun s ↦ deriv_sub_const ε
        refine ⟨ho.1.sub (differentiableAt_const ε),
          ho.2.1.congr_of_eventuallyEq hev', ?_⟩
        change Real.sqrt ((u t - ε) ^ 3 / t) ≤ deriv (fun s ↦ deriv (fun y ↦ u y - ε) s) t
        rw [hev'.deriv_eq, ho.2.2]
        apply Real.sqrt_le_sqrt
        apply div_le_div_of_nonneg_right _ ht.1.le
        rcases le_or_gt (u t - ε) 0 with hle0 | hgt0
        · have hodd : (u t - ε) ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hle0
          exact hodd.trans (pow_nonneg (hu_nn t ht.1) 3)
        · exact pow_le_pow_left₀ hgt0.le (by linarith) 3)
      (fun t ht ↦ ⟨(hv_ode t ht.1).1, (hv_ode t ht.1).2.1, (hv_ode t ht.1).2.2.le⟩)
      (by show u 0 - ε ≤ v 0; rw [hu0, hv0]; linarith)
      (by show u b - ε ≤ v b; linarith [hv_nn b hb_pos])
      x ⟨hx, hbx.le⟩
    change u x - ε ≤ v x at hcmp
    linarith

/-- **Mambriani global uniqueness theorem**: if $u$ is any nonnegative solution of
$u'' = \sqrt{u^3 / x}$ on $(0, \infty)$ satisfying $u(0) = 1$ (continuous from the right at $0$)
and $\lim_{x \to \infty} u(x) = 0$, then $u = u_\infty$ on $[0, \infty)$. -/
theorem thomasFermiNeutralAtomSol_unique {u : ℝ → ℝ}
    (hu0 : u 0 = 1) (hu_cont : ContinuousWithinAt u (Ici 0) 0)
    (hu_nn : ∀ x : ℝ, 0 < x → 0 ≤ u x)
    (hu_ode : ∀ x : ℝ, 0 < x →
      DifferentiableAt ℝ u x ∧ DifferentiableAt ℝ (deriv u) x ∧
        deriv (deriv u) x = Real.sqrt (u x ^ 3 / x))
    (hu_inf : Tendsto u atTop (𝓝 0)) :
    ∀ x : ℝ, 0 ≤ x → u x = thomasFermiNeutralAtomSol x := by
  have hspec := thomasFermiNeutralAtomSol_spec
  have hcont_u : ContinuousOn u (Ici 0) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · exact hu_cont
    · exact (hu_ode x hx_pos).1.continuousAt.continuousWithinAt
  have hcont_inf : ContinuousOn thomasFermiNeutralAtomSol (Ici 0) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · exact hspec.1.2.1
    · exact (hspec.1.2.2.2 x hx_pos).2.2.1.continuousAt.continuousWithinAt
  intro x hx
  exact le_antisymm
    (thomasFermi_le_of_tendsto_zero hu0 hspec.1.1 hcont_u hcont_inf hu_nn
      (fun t ht ↦ (hspec.1.2.2.2 t ht).2.1.le) hu_ode (fun t ht ↦ (hspec.1.2.2.2 t ht).2.2)
      hu_inf x hx)
    (thomasFermi_le_of_tendsto_zero hspec.1.1 hu0 hcont_inf hcont_u
      (fun t ht ↦ (hspec.1.2.2.2 t ht).2.1.le) hu_nn (fun t ht ↦ (hspec.1.2.2.2 t ht).2.2)
      hu_ode hspec.2.2.2.1 x hx)

/-! ### 3. Majorana Series Formula for the Critical Slope and BVP Trichotomy -/

/-- **Local Majorana series expansion of the critical initial slope**: there exists a radius
$r > 0$ such that on the neighborhood $t \in (1 - r, 1 + r)$ around $t = 1$,
$\mathrm{majoranaUnstableSol}(t) = \sum_{i = 0}^\infty \mathrm{majoranaSeriesCoeff}(i) (1 - t)^i$
with `HasSum`, linking `thomasFermiCriticalSlope = -(3/16)^{1/3} v(0)` to the analytic continuation
of the recursive Majorana power series `\eqref{eq:slopeseries}`. -/
theorem exists_ball_hasSum_majoranaSeries :
    ∃ r : ℝ, 0 < r ∧
      ∀ s ∈ Metric.ball (0 : ℝ) r,
        HasSum (fun i : ℕ ↦ majoranaSeriesCoeff i * s ^ i) (majoranaUnstableSol (1 - s)) := by
  obtain ⟨r, hp⟩ := hasFPowerSeriesAt_majoranaShifted
  obtain ⟨ρ, hρ_pos, hρ_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hp.r_pos
  have hρ_pos' : 0 < ρ := ENNReal.ofReal_pos.mp hρ_lt.1
  have hρ_mid_pos : 0 < ρ / 2 := half_pos hρ_pos'
  refine ⟨ρ / 2, hρ_mid_pos, fun s hs ↦ ?_⟩
  have hs_e : s ∈ Metric.eball (0 : ℝ) r := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have hlt_ρ : |s| < ρ := hs.trans (half_lt_self hρ_pos')
    exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff hρ_pos').mpr hlt_ρ) hρ_lt.2
  have hsum := hp.hasSum_sub hs_e
  have hsum' : HasSum (fun i : ℕ ↦ majoranaSeriesCoeff i * s ^ i) (majoranaShifted s) := by
    refine hsum.congr_fun fun n ↦ ?_
    simp [mul_comm]
  simpa [majoranaShifted_def] using hsum'

/-- **Strict slope monotonicity / non-crossing comparison on $(0, L)$**: if $u_1, u_2$ solve
$u_i'' = \sqrt{u_i^3 / x}$ on $(0, L)$ ($L > 0$) with $u_1(0) = u_2(0) = 1$, right continuity at
$0$, and strictly ordered initial slopes $u_1'(0^+) < u_2'(0^+)$, then for every $x \in (0, L)$
both $u_1(x) < u_2(x)$ and $u_1'(x) < u_2'(x)$ (in particular, $u_2 - u_1$ is strictly increasing
and strictly convex on $(0, L)$). -/
theorem thomasFermi_strict_comparison_of_slope_lt {L u₁' u₂' : ℝ} (hL : 0 < L)
    (hslope : u₁' < u₂') {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsThomasFermiIVPSolOn u₁' (Ioo 0 L) u₁)
    (hu₂ : IsThomasFermiIVPSolOn u₂' (Ioo 0 L) u₂) :
    ∀ x ∈ Ioo 0 L, u₁ x < u₂ x ∧ deriv u₁ x < deriv u₂ x := by
  let d : ℝ → ℝ := fun x ↦ u₂ x - u₁ x
  let d' : ℝ → ℝ := fun x ↦ deriv u₂ x - deriv u₁ x
  have hd0 : d 0 = 0 := by simp [d, hu₁.1, hu₂.1]
  have hd_cont : ContinuousOn d (Ico 0 L) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact (hu₂.2.1.sub hu₁.2.1).mono Ico_subset_Ici_self
    · exact ((hu₂.2.2.2 x ⟨hx_pos, hx.2⟩).2.2.1.sub
        (hu₁.2.2.2 x ⟨hx_pos, hx.2⟩).2.2.1).continuousAt.continuousWithinAt
  have hd'_lim : Tendsto d' (𝓝[>] 0) (𝓝 (u₂' - u₁')) := hu₂.2.2.1.sub hu₁.2.2.1
  have hd'_pos_ev : ∀ᶠ x in 𝓝[>] 0, (u₂' - u₁') / 2 < d' x :=
    hd'_lim.eventually (lt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hδ_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hd'_pos_ev.and (Ioo_mem_nhdsGT hL))
  have hd_pos_small : ∀ x ∈ Ioo 0 (min δ L), 0 < d x ∧ 0 < d' x := by
    intro x hx
    have hxδ : x ∈ Ioo 0 δ := ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
    have hxL : x ∈ Ioo 0 L := ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope d hx.1
      (hd_cont.mono (Icc_subset_Ico_right hxL.2))
      (fun t ht ↦ ((hu₂.2.2.2 t ⟨ht.1, ht.2.trans hxL.2⟩).2.2.1.sub
        (hu₁.2.2.2 t ⟨ht.1, ht.2.trans hxL.2⟩).2.2.1).differentiableWithinAt)
    have hc_δ : c ∈ Ioo 0 δ := ⟨hc.1, hc.2.trans hxδ.2⟩
    have hdc_eq : deriv d c = d' c :=
      ((hu₂.2.2.2 c ⟨hc.1, hc.2.trans hxL.2⟩).2.2.1.hasDerivAt.sub
        (hu₁.2.2.2 c ⟨hc.1, hc.2.trans hxL.2⟩).2.2.1.hasDerivAt).deriv
    have hdc_pos : 0 < deriv d c := by
      rw [hdc_eq]; exact (half_pos (sub_pos.mpr hslope)).trans (hδ_sub hc_δ).1
    have hdx_pos : 0 < d x := by
      have h1 : 0 < (d x - d 0) / (x - 0) := hmv ▸ hdc_pos
      have hmul := mul_pos h1 hx.1
      rw [sub_zero, hd0, sub_zero, div_mul_cancel₀ _ hx.1.ne'] at hmul
      exact hmul
    exact ⟨hdx_pos, (half_pos (sub_pos.mpr hslope)).trans (hδ_sub hxδ).1⟩
  let a₀ : ℝ := min (δ / 2) (L / 2)
  have ha₀_pos : 0 < a₀ := lt_min (half_pos hδ) (half_pos hL)
  have ha₀_lt_min : a₀ < min δ L :=
    lt_min ((min_le_left _ _).trans_lt (half_lt_self hδ))
      ((min_le_right _ _).trans_lt (half_lt_self hL))
  have hda₀ : 0 < d a₀ ∧ 0 < d' a₀ := hd_pos_small a₀ ⟨ha₀_pos, ha₀_lt_min⟩
  have hmono_on : ∀ x ∈ Ico a₀ L, 0 < d x ∧ 0 < d' x := by
    by_contra! hbad
    let Bad : Set ℝ := {x | x ∈ Ico a₀ L ∧ ¬ (0 < d x ∧ 0 < d' x)}
    have hBad_ne : Bad.Nonempty := by
      rcases hbad with ⟨x, hx, hnot⟩
      exact ⟨x, hx, fun hboth ↦ (hnot hboth.1).not_gt hboth.2⟩
    let c : ℝ := sInf Bad
    have ha₀_le_c : a₀ ≤ c := le_csInf hBad_ne fun x (hx : x ∈ Bad) ↦ hx.1.1
    have hc_lt_L : c < L := by
      obtain ⟨x₀, hx₀⟩ := hBad_ne
      exact (csInf_le ⟨a₀, fun y (hy : y ∈ Bad) ↦ hy.1.1⟩ hx₀).trans_lt hx₀.1.2
    have hlt_c : ∀ t ∈ Ico a₀ c, 0 < d t ∧ 0 < d' t := fun t ht ↦ by
      by_contra hnot
      exact absurd (csInf_le ⟨a₀, fun y (hy : y ∈ Bad) ↦ hy.1.1⟩
        (show t ∈ Bad from ⟨⟨ht.1, ht.2.trans hc_lt_L⟩, hnot⟩))
        (not_le.mpr ht.2)
    have hc_Ioo : c ∈ Ioo 0 L := ⟨ha₀_pos.trans_le ha₀_le_c, hc_lt_L⟩
    have hc_diff1 : ContinuousAt d c :=
      ((hu₂.2.2.2 c hc_Ioo).2.2.1.sub (hu₁.2.2.2 c hc_Ioo).2.2.1).continuousAt
    have hc_diff2 : ContinuousAt d' c :=
      ((hu₂.2.2.2 c hc_Ioo).2.2.2.1.sub (hu₁.2.2.2 c hc_Ioo).2.2.2.1).continuousAt
    have hdd'_nn : ∀ t ∈ Ico a₀ c, 0 ≤ deriv d' t := fun t ht ↦ by
      have ht_Ioo : t ∈ Ioo 0 L := ⟨ha₀_pos.trans_le ht.1, ht.2.trans hc_lt_L⟩
      have ho1 := hu₁.2.2.2 t ht_Ioo
      have ho2 := hu₂.2.2.2 t ht_Ioo
      have hsub : deriv d' t = deriv (deriv u₂) t - deriv (deriv u₁) t :=
        (ho2.2.2.2.1.hasDerivAt.sub ho1.2.2.2.1.hasDerivAt).deriv
      rw [hsub, ho2.2.2.2.2, ho1.2.2.2.2]
      have hdt_pos : 0 < d t := (hlt_c t ht).1
      have hpow : u₁ t ^ 3 ≤ u₂ t ^ 3 :=
        pow_le_pow_left₀ ho1.2.1.le (by linarith) 3
      have hdiv : u₁ t ^ 3 / t ≤ u₂ t ^ 3 / t := div_le_div_of_nonneg_right hpow ht_Ioo.1.le
      exact sub_nonneg.mpr (Real.sqrt_le_sqrt hdiv)
    have hd'_ge : d' a₀ ≤ d' c := by
      rcases eq_or_lt_of_le ha₀_le_c with heq | ha₀_lt_c
      · rw [← heq]
      · obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope d' ha₀_lt_c
          (fun t ht ↦ ((hu₂.2.2.2 t ⟨ha₀_pos.trans_le ht.1, ht.2.trans_lt hc_lt_L⟩).2.2.2.1.sub
            (hu₁.2.2.2 t ⟨ha₀_pos.trans_le ht.1,
              ht.2.trans_lt hc_lt_L⟩).2.2.2.1).continuousAt.continuousWithinAt)
          (fun t ht ↦ ((hu₂.2.2.2 t ⟨ha₀_pos.trans ht.1, ht.2.trans hc_lt_L⟩).2.2.2.1.sub
            (hu₁.2.2.2 t ⟨ha₀_pos.trans ht.1,
              ht.2.trans hc_lt_L⟩).2.2.2.1).differentiableWithinAt)
        have hξ_nn := hdd'_nn ξ ⟨hξ.1.le, hξ.2⟩
        rw [hmv] at hξ_nn
        have hmul := mul_nonneg hξ_nn (sub_pos.mpr ha₀_lt_c).le
        rw [div_mul_cancel₀ _ (sub_pos.mpr ha₀_lt_c).ne'] at hmul
        linarith
    have hdc_pos : 0 < d c := by
      rcases eq_or_lt_of_le ha₀_le_c with heq | ha₀_lt_c
      · rw [← heq]; exact hda₀.1
      · obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope d ha₀_lt_c
          (hd_cont.mono (Icc_subset_Ico ha₀_pos.le hc_lt_L))
          (fun t ht ↦ ((hu₂.2.2.2 t ⟨ha₀_pos.trans ht.1, ht.2.trans hc_lt_L⟩).2.2.1.sub
            (hu₁.2.2.2 t ⟨ha₀_pos.trans ht.1,
              ht.2.trans hc_lt_L⟩).2.2.1).differentiableWithinAt)
        have hξ_Ioo : ξ ∈ Ioo 0 L := ⟨ha₀_pos.trans hξ.1, hξ.2.trans hc_lt_L⟩
        have hdξ_eq : deriv d ξ = d' ξ :=
          ((hu₂.2.2.2 ξ hξ_Ioo).2.2.1.hasDerivAt.sub
            (hu₁.2.2.2 ξ hξ_Ioo).2.2.1.hasDerivAt).deriv
        have hξ_pos : 0 < deriv d ξ := by rw [hdξ_eq]; exact (hlt_c ξ ⟨hξ.1.le, hξ.2⟩).2
        have hmul := mul_pos (hmv ▸ hξ_pos) (sub_pos.mpr ha₀_lt_c)
        rw [div_mul_cancel₀ _ (sub_pos.mpr ha₀_lt_c).ne'] at hmul
        linarith [hda₀.1]
    have hdc'_pos : 0 < d' c := lt_of_lt_of_le hda₀.2 hd'_ge
    obtain ⟨ε₁, hε₁, hball1⟩ := Metric.continuousAt_iff.mp hc_diff1 (d c / 2) (half_pos hdc_pos)
    obtain ⟨ε₂, hε₂, hball2⟩ := Metric.continuousAt_iff.mp hc_diff2 (d' c / 2) (half_pos hdc'_pos)
    have hlt_both : ∀ t ∈ Ico c (min L (c + min ε₁ ε₂)), 0 < d t ∧ 0 < d' t := by
      intro t ht
      have ht_lt1 : |t - c| < ε₁ := by
        rw [abs_lt]; have := ht.2.trans_le (min_le_right _ _); constructor <;>
          linarith [ht.1, min_le_left ε₁ ε₂]
      have ht_lt2 : |t - c| < ε₂ := by
        rw [abs_lt]; have := ht.2.trans_le (min_le_right _ _); constructor <;>
          linarith [ht.1, min_le_right ε₁ ε₂]
      have hb1 := hball1 (by simpa [Real.dist_eq] using ht_lt1)
      have hb2 := hball2 (by simpa [Real.dist_eq] using ht_lt2)
      rw [Real.dist_eq] at hb1 hb2
      exact ⟨by linarith [(abs_lt.mp hb1).1], by linarith [(abs_lt.mp hb2).1]⟩
    have hc_lt_min : c < min L (c + min ε₁ ε₂) := lt_min hc_lt_L (by linarith [lt_min hε₁ hε₂])
    obtain ⟨t', ht'Bad, ht'lt⟩ : ∃ t' ∈ Bad, t' < min L (c + min ε₁ ε₂) := by
      by_contra! hge_all
      exact absurd (le_csInf hBad_ne hge_all) hc_lt_min.not_ge
    exact ht'Bad.2 (hlt_both t' ⟨csInf_le ⟨a₀, fun y hy ↦ hy.1.1⟩ ht'Bad, ht'lt⟩)
  intro x hx
  by_cases hx_lt : x < a₀
  · have hm := hd_pos_small x ⟨hx.1, hx_lt.trans ha₀_lt_min⟩
    exact ⟨sub_pos.mp hm.1, sub_pos.mp hm.2⟩
  · push Not at hx_lt
    have hm := hmono_on x ⟨hx_lt, hx.2⟩
    exact ⟨sub_pos.mp hm.1, sub_pos.mp hm.2⟩

/-- **Sub-critical ionization theorem ($u_1 < \omega$)**: no solution $u$ of the Thomas–Fermi
equation $u'' = \sqrt{u^3 / x}$ with $u(0) = 1$, $u'(0^+) = u_1 < \omega$ can remain positive on
all of $(0, \infty)$; moreover, any solution $u$ on $(0, a)$ ($a > 0$) with $u(0) = 1$ and
$u'(0^+) = u_1 < \omega$ satisfies $u(x) < u_\infty(x)$ and $u'(x) < u_\infty'(x)$ throughout
$(0, a)$. -/
theorem thomasFermi_subcritical_comparison_and_no_global {u₁ : ℝ}
    (hu₁ : u₁ < thomasFermiCriticalSlope) :
    (¬ ∃ u : ℝ → ℝ, IsThomasFermiIVPSolOn u₁ (Ioi 0) u) ∧
      ∀ {a : ℝ} {u : ℝ → ℝ}, 0 < a → IsThomasFermiIVPSolOn u₁ (Ioo 0 a) u →
        ∀ x ∈ Ioo 0 a,
          u x < thomasFermiNeutralAtomSol x ∧ deriv u x < deriv thomasFermiNeutralAtomSol x := by
  have hspec := thomasFermiNeutralAtomSol_spec
  have hinf_Ioo : ∀ {L : ℝ}, 0 < L →
      IsThomasFermiIVPSolOn thomasFermiCriticalSlope (Ioo 0 L) thomasFermiNeutralAtomSol :=
    fun _ ↦ ⟨hspec.1.1, hspec.1.2.1, hspec.1.2.2.1,
      fun x hx ↦ hspec.1.2.2.2 x hx.1⟩
  refine ⟨?_, fun {a u} ha hu ↦
    thomasFermi_strict_comparison_of_slope_lt ha hu₁ hu (hinf_Ioo ha)⟩
  rintro ⟨u, hu⟩
  have hlt : ∀ x : ℝ, 0 < x →
      u x < thomasFermiNeutralAtomSol x ∧ deriv u x < deriv thomasFermiNeutralAtomSol x :=
    fun x hx ↦ thomasFermi_strict_comparison_of_slope_lt (L := x + 1) (by linarith) hu₁
      ⟨hu.1, hu.2.1, hu.2.2.1, fun t ht ↦ hu.2.2.2 t ht.1⟩
      (hinf_Ioo (by linarith)) x ⟨hx, by linarith⟩
  have hgap_pos : 0 < thomasFermiNeutralAtomSol 1 - u 1 := sub_pos.mpr (hlt 1 one_pos).1
  let d : ℝ → ℝ := fun x ↦ thomasFermiNeutralAtomSol x - u x
  have hd_mono : ∀ x : ℝ, 1 ≤ x → d 1 ≤ d x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | h1x
    · exact le_rfl
    · obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope d h1x
        (fun t ht ↦ ((hspec.1.2.2.2 t (zero_lt_one.trans_le ht.1)).2.2.1.sub
          (hu.2.2.2 t (zero_lt_one.trans_le ht.1)).2.2.1).continuousAt.continuousWithinAt)
        (fun t ht ↦ ((hspec.1.2.2.2 t (zero_lt_one.trans ht.1)).2.2.1.sub
          (hu.2.2.2 t (zero_lt_one.trans ht.1)).2.2.1).differentiableWithinAt)
      have hdc : deriv d c = deriv thomasFermiNeutralAtomSol c - deriv u c :=
        ((hspec.1.2.2.2 c (zero_lt_one.trans hc.1)).2.2.1.hasDerivAt.sub
          (hu.2.2.2 c (zero_lt_one.trans hc.1)).2.2.1.hasDerivAt).deriv
      have hdc_pos : 0 < deriv d c := by
        rw [hdc]; exact sub_pos.mpr (hlt c (zero_lt_one.trans hc.1)).2
      have hmul := mul_pos (hmv ▸ hdc_pos) (sub_pos.mpr h1x)
      rw [div_mul_cancel₀ _ (sub_pos.mpr h1x).ne'] at hmul
      linarith
  obtain ⟨b, hbinf, hb1⟩ :=
    ((hspec.2.2.2.1.eventually (gt_mem_nhds hgap_pos)).and (Ici_mem_atTop (1 : ℝ))).exists
  have hbu_pos : 0 < u b := (hu.2.2.2 b (zero_lt_one.trans_le hb1)).2.1
  have hdb := hd_mono b hb1
  dsimp [d] at hdb
  linarith

/-- **Super-critical crystal theorem ($u_1 > \omega$)**: every solution $u$ of the Thomas–Fermi
equation on $(0, \infty)$ with $u(0) = 1$ and $u'(0^+) = u_1 > \omega$ satisfies
$u_\infty(x) < u(x)$ and $u_\infty'(x) < u'(x)$ for all $x > 0$ and cannot decay to $0$ at
$\infty$. Moreover, on any interval $(0, L)$, $u_\infty(x) < u(x)$ and
$u_\infty'(x) < u'(x)$. -/
theorem thomasFermi_supercritical_comparison_and_no_decay {u₁ : ℝ}
    (hu₁ : thomasFermiCriticalSlope < u₁) :
    (∀ {L : ℝ} {u : ℝ → ℝ}, 0 < L → IsThomasFermiIVPSolOn u₁ (Ioo 0 L) u →
      ∀ x ∈ Ioo 0 L,
        thomasFermiNeutralAtomSol x < u x ∧ deriv thomasFermiNeutralAtomSol x < deriv u x) ∧
    (∀ {u : ℝ → ℝ}, IsThomasFermiIVPSolOn u₁ (Ioi 0) u →
      (∀ x : ℝ, 0 < x →
        thomasFermiNeutralAtomSol x < u x ∧ deriv thomasFermiNeutralAtomSol x < deriv u x) ∧
      ¬ Tendsto u atTop (𝓝 0)) := by
  have hspec := thomasFermiNeutralAtomSol_spec
  have hinf_Ioo : ∀ {L : ℝ}, 0 < L →
      IsThomasFermiIVPSolOn thomasFermiCriticalSlope (Ioo 0 L) thomasFermiNeutralAtomSol :=
    fun _ ↦ ⟨hspec.1.1, hspec.1.2.1, hspec.1.2.2.1,
      fun x hx ↦ hspec.1.2.2.2 x hx.1⟩
  refine ⟨fun {L u} hL hu ↦
    thomasFermi_strict_comparison_of_slope_lt hL hu₁ (hinf_Ioo hL) hu, ?_⟩
  intro u hu
  have hlt : ∀ x : ℝ, 0 < x →
      thomasFermiNeutralAtomSol x < u x ∧ deriv thomasFermiNeutralAtomSol x < deriv u x :=
    fun x hx ↦ thomasFermi_strict_comparison_of_slope_lt (L := x + 1) (by linarith) hu₁
      (hinf_Ioo (by linarith)) ⟨hu.1, hu.2.1, hu.2.2.1, fun t ht ↦ hu.2.2.2 t ht.1⟩
      x ⟨hx, by linarith⟩
  refine ⟨hlt, fun htend ↦ ?_⟩
  have huniq := thomasFermiNeutralAtomSol_unique hu.1 hu.2.1
    (fun x hx ↦ (hu.2.2.2 x hx).2.1.le) (fun x hx ↦ (hu.2.2.2 x hx).2.2) htend 1 zero_le_one
  linarith [(hlt 1 one_pos).1]

/-- **Monotonicity of crystal and ionization boundary conditions in the initial slope**:
for two solutions $u_1, u_2$ on $(0, L)$ with strictly ordered initial slopes
$u_1'(0^+) < u_2'(0^+)$, throughout $(0, L)$ one has $u_1(x) < u_2(x)$ and $u_1'(x) < u_2'(x)$,
so the shooting map is strictly monotone on both the ionization boundary condition $u(a) = 0$ and
the crystal functional $x u'(x) - u(x)$. -/
theorem thomasFermi_bvp_monotone_in_initialSlope {L u₁' u₂' : ℝ} (hL : 0 < L)
    (hslope : u₁' < u₂') {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsThomasFermiIVPSolOn u₁' (Ioo 0 L) u₁)
    (hu₂ : IsThomasFermiIVPSolOn u₂' (Ioo 0 L) u₂) :
    (∀ x ∈ Ioo 0 L, u₁ x < u₂ x ∧ deriv u₁ x < deriv u₂ x) ∧
      (∀ x ∈ Ioo 0 L,
        x * (deriv u₂ x - deriv u₁ x) > 0) ∧
      (∀ b ∈ Ioo 0 L,
        b * deriv u₁ b - u₁ b < b * deriv u₂ b - u₂ b + (u₂ b - u₁ b)) := by
  have hcmp := thomasFermi_strict_comparison_of_slope_lt hL hslope hu₁ hu₂
  refine ⟨hcmp, fun x hx ↦ mul_pos hx.1 (sub_pos.mpr (hcmp x hx).2), fun b hb ↦ ?_⟩
  have h1 := (hcmp b hb).2
  have hmul : b * deriv u₁ b < b * deriv u₂ b := mul_lt_mul_of_pos_left h1 hb.1
  linarith

/-- **Uniqueness of the Thomas–Fermi ionization radius and crystal radius for fixed slope**:
for any positive solution $u$ on $(0, L)$:
1. the crystal functional $\Psi_u(x) = x u'(x) - u(x)$ is strictly increasing on $(0, L)$ (hence
   vanishes at most once);
2. the derivative $u'(x)$ is strictly increasing on $(0, L)$ (so $u$ has at most one minimum). -/
theorem thomasFermi_crystal_functional_strictMono {L u₁' : ℝ} {u : ℝ → ℝ}
    (hu : IsThomasFermiIVPSolOn u₁' (Ioo 0 L) u) :
    StrictMonoOn (fun x : ℝ ↦ x * deriv u x - u x) (Ioo 0 L) ∧
      StrictMonoOn (deriv u) (Ioo 0 L) := by
  have hd_u : StrictMonoOn (deriv u) (Ioo 0 L) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 L) ?_ fun x hx ↦ ?_
    · exact fun x hx ↦ (hu.2.2.2 x hx).2.2.2.1.continuousAt.continuousWithinAt
    · rw [interior_Ioo] at hx
      rw [(hu.2.2.2 x hx).2.2.2.2]
      exact Real.sqrt_pos.mpr (div_pos (pow_pos (hu.2.2.2 x hx).2.1 3) hx.1)
  have hd_psi : StrictMonoOn (fun x : ℝ ↦ x * deriv u x - u x) (Ioo 0 L) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 L) ?_ fun x hx ↦ ?_
    · refine continuousOn_id.mul (fun x hx ↦
        (hu.2.2.2 x hx).2.2.2.1.continuousAt.continuousWithinAt) |>.sub
        (fun x hx ↦ (hu.2.2.2 x hx).2.2.1.continuousAt.continuousWithinAt)
    · rw [interior_Ioo] at hx
      have hode := hu.2.2.2 x hx
      have h1 : HasDerivAt (fun t : ℝ ↦ t * deriv u t - u t)
          (1 * deriv u x + x * deriv (deriv u) x - deriv u x) x :=
        ((hasDerivAt_id x).mul hode.2.2.2.1.hasDerivAt).sub hode.2.2.1.hasDerivAt
      rw [h1.deriv]
      have hsimp : 1 * deriv u x + x * deriv (deriv u) x - deriv u x =
          x * Real.sqrt (u x ^ 3 / x) := by rw [hode.2.2.2.2]; ring
      rw [hsimp]
      exact mul_pos hx.1 (Real.sqrt_pos.mpr (div_pos (pow_pos hode.2.1 3) hx.1))
  exact ⟨hd_psi, hd_u⟩

/-- **Uniqueness of Thomas–Fermi solutions with fixed initial slope on $(0, L)$**:
if $u_1, u_2$ both solve the Thomas–Fermi IVP on $(0, L)$ ($L > 0$) with the same initial
value $u_i(0) = 1$, right continuity at $0$, and right derivative $u_i'(0^+) = u_1'$, then
$u_1 = u_2$ on $[0, L)$. -/
theorem thomasFermi_ivp_unique_on_Ico {L u₁' : ℝ} (_hL : 0 < L) {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsThomasFermiIVPSolOn u₁' (Ioo 0 L) u₁)
    (hu₂ : IsThomasFermiIVPSolOn u₁' (Ioo 0 L) u₂) :
    ∀ x ∈ Ico 0 L, u₁ x = u₂ x := by
  have hle : ∀ {v₁ v₂ : ℝ → ℝ},
      IsThomasFermiIVPSolOn u₁' (Ioo 0 L) v₁ →
      IsThomasFermiIVPSolOn u₁' (Ioo 0 L) v₂ →
      ∀ x ∈ Ico 0 L, v₁ x ≤ v₂ x := by
    intro v₁ v₂ hv₁ hv₂ x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [hv₁.1, hv₂.1]
    · have hv₁_cont : ContinuousOn v₁ (Icc 0 x) := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · exact hv₁.2.1.mono Icc_subset_Ici_self
        · exact (hv₁.2.2.2 t ⟨ht_pos, ht.2.trans_lt hx.2⟩).2.2.1.continuousAt.continuousWithinAt
      have hv₂_cont : ContinuousOn v₂ (Icc 0 x) := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
        · exact hv₂.2.1.mono Icc_subset_Ici_self
        · exact (hv₂.2.2.2 t ⟨ht_pos, ht.2.trans_lt hx.2⟩).2.2.1.continuousAt.continuousWithinAt
      obtain ⟨xm₁, _, hmax₁⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, hx_pos.le⟩⟩ hv₁_cont
      let M₁ : ℝ := max (v₁ xm₁) 1
      have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hv₁_le_M₁ : ∀ t ∈ Icc 0 x, v₁ t ≤ M₁ := fun t ht ↦
        (hmax₁ ht).trans (le_max_left _ _)
      let B : ℝ := 2 * Real.sqrt M₁ * Real.sqrt x + 1
      have hB_pos : 0 < B := by positivity
      let phi_b : ℝ → ℝ := fun t ↦ t * Real.exp (B * t)
      have hφ_pos : ∀ t : ℝ, 0 < t → 0 < phi_b t := fun t ht ↦ mul_pos ht (Real.exp_pos _)
      have hφ_deriv : ∀ t : ℝ, HasDerivAt phi_b ((1 + B * t) * Real.exp (B * t)) t := fun t ↦ by
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (B * s)) (B * Real.exp (B * t)) t := by
          have hlin : HasDerivAt (fun s : ℝ ↦ B * s) B t := by
            simpa using (hasDerivAt_id t).const_mul B
          exact (hlin.exp).congr_deriv (by ring)
        exact ((hasDerivAt_id t).mul hexp).congr_deriv (by simp; ring)
      have hφ_deriv2 : ∀ t : ℝ,
          HasDerivAt (fun s : ℝ ↦ (1 + B * s) * Real.exp (B * s))
            ((2 * B + B ^ 2 * t) * Real.exp (B * t)) t := fun t ↦ by
        have hl : HasDerivAt (fun s : ℝ ↦ 1 + B * s) B t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) + B * s) (0 + B * 1) t :=
            (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul B)
          exact h1.congr_deriv (by ring)
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (B * s)) (B * Real.exp (B * t)) t := by
          have hlin : HasDerivAt (fun s : ℝ ↦ B * s) B t := by
            simpa using (hasDerivAt_id t).const_mul B
          exact (hlin.exp).congr_deriv (by ring)
        exact (hl.mul hexp).congr_deriv (by ring)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ₁ : ℝ := ε / phi_b x
      have hδ₁_pos : 0 < δ₁ := div_pos hε (hφ_pos x hx_pos)
      let h : ℝ → ℝ := fun t ↦ v₁ t - v₂ t - δ₁ * phi_b t
      have hh0 : h 0 = 0 := by simp [h, hv₁.1, hv₂.1, phi_b]
      have hh_cont : ContinuousOn h (Icc 0 x) :=
        (hv₁_cont.sub hv₂_cont).sub
          (continuousOn_const.mul (continuousOn_id.mul (Continuous.rexp
            (continuous_const.mul continuous_id)).continuousOn))
      have hh'_at : ∀ t ∈ Ioc 0 x,
          HasDerivAt h (deriv v₁ t - deriv v₂ t - δ₁ * ((1 + B * t) * Real.exp (B * t))) t :=
        fun t ht ↦ by
          have htL : t ∈ Ioo 0 L := ⟨ht.1, ht.2.trans_lt hx.2⟩
          exact (((hv₁.2.2.2 t htL).2.2.1.hasDerivAt.sub
            (hv₂.2.2.2 t htL).2.2.1.hasDerivAt)).sub ((hφ_deriv t).const_mul δ₁)
      have hh'_lim : Tendsto (deriv h) (𝓝[>] 0) (𝓝 (-δ₁)) := by
        have h1 : Tendsto (fun t : ℝ ↦ deriv v₁ t - deriv v₂ t -
            δ₁ * ((1 + B * t) * Real.exp (B * t))) (𝓝[>] 0)
            (𝓝 (u₁' - u₁' - δ₁ * ((1 + B * 0) * Real.exp (B * 0)))) := by
          refine (hv₁.2.2.1.sub hv₂.2.2.1).sub ?_
          have hc : ContinuousAt (fun t : ℝ ↦ δ₁ * ((1 + B * t) * Real.exp (B * t))) 0 := by
            fun_prop
          exact hc.tendsto.mono_left nhdsWithin_le_nhds
        simp only [sub_self, zero_sub, mul_zero, add_zero, Real.exp_zero, mul_one] at h1
        exact h1.congr' (Filter.Eventually.mono (Ioo_mem_nhdsGT hx_pos) fun t ht ↦
          (hh'_at t ⟨ht.1, ht.2.le⟩).deriv.symm)
      have hneg_ev : ∀ᶠ t in 𝓝[>] 0, deriv h t < 0 :=
        hh'_lim.eventually (gt_mem_nhds (neg_lt_zero.mpr hδ₁_pos))
      obtain ⟨r, hr, hr_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        (hneg_ev.and (Ioo_mem_nhdsGT hx_pos))
      have hh_neg_small : ∀ t ∈ Ioo 0 r, h t < 0 := fun t ht ↦ by
        have ht_le_x : t ≤ x := (hr_sub ht).2.2.le
        obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope h ht.1
          (hh_cont.mono (Icc_subset_Icc le_rfl ht_le_x))
          (fun s hs ↦
            (hh'_at s ⟨hs.1, hs.2.le.trans ht_le_x⟩).differentiableAt.differentiableWithinAt)
        have hdc : deriv h c < 0 := (hr_sub ⟨hc.1, hc.2.trans ht.2⟩).1
        have hmul := mul_neg_of_neg_of_pos (hmv ▸ hdc) ht.1
        rw [sub_zero, hh0, sub_zero, div_mul_cancel₀ _ ht.1.ne'] at hmul
        exact hmul
      by_contra! hhx_pos
      have hhx_gt0 : 0 < h x := by
        dsimp [h, δ₁]; rw [div_mul_cancel₀ _ (hφ_pos x hx_pos).ne']; linarith
      let S : Set ℝ := {t | t ∈ Icc 0 x ∧ 0 < t ∧ 0 ≤ h t}
      have hS_ne : S.Nonempty := ⟨x, ⟨hx_pos.le, le_rfl⟩, hx_pos, hhx_gt0.le⟩
      let t₁ : ℝ := sInf S
      have ht₁_ge_r : r ≤ t₁ := by
        refine le_csInf hS_ne fun t (ht : t ∈ S) ↦ ?_
        by_contra! hlt_r
        linarith [hh_neg_small t ⟨ht.2.1, hlt_r⟩, ht.2.2]
      have ht₁_pos : 0 < t₁ := hr.trans_le ht₁_ge_r
      have ht₁_le_x : t₁ ≤ x :=
        csInf_le ⟨0, fun y (hy : y ∈ S) ↦ hy.1.1⟩ ⟨⟨hx_pos.le, le_rfl⟩, hx_pos, hhx_gt0.le⟩
      have hmem_lt : ∀ t ∈ Ioo 0 t₁, h t < 0 := fun t ht ↦ by
        by_contra! hge0
        exact absurd (csInf_le ⟨0, fun y (hy : y ∈ S) ↦ hy.1.1⟩
          (show t ∈ S from ⟨⟨ht.1.le, ht.2.le.trans ht₁_le_x⟩, ht.1, hge0⟩))
          (not_le.mpr ht.2)
      have hh_t₁_zero : h t₁ = 0 := by
        refine le_antisymm ?_ ?_
        · have hlim : Tendsto h (𝓝[<] t₁) (𝓝 (h t₁)) :=
            (hh_cont t₁ ⟨ht₁_pos.le, ht₁_le_x⟩).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ nhdsWithin_le_nhds
                (Filter.Eventually.mono (Ioo_mem_nhdsLT ht₁_pos) fun s hs ↦
                  ⟨hs.1.le, hs.2.le.trans ht₁_le_x⟩))
          refine le_of_tendsto hlim ?_
          filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with s hs
          exact (hmem_lt s hs).le
        · have ht₁_mem : t₁ ∈ Icc 0 x := ⟨ht₁_pos.le, ht₁_le_x⟩
          have hcont_at : ContinuousWithinAt h (Icc 0 x) t₁ := hh_cont t₁ ht₁_mem
          exact le_of_not_gt fun hlt0 ↦ by
            have hev_neg : ∀ᶠ s in 𝓝[Icc 0 x] t₁, h s < 0 := hcont_at.tendsto (gt_mem_nhds hlt0)
            rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
            obtain ⟨ε₀, hε₀, hball⟩ := hev_neg
            obtain ⟨s, hs_S, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right t₁ hε₀)
            have ht₁_le_s : t₁ ≤ s := csInf_le ⟨0, fun y (hy : y ∈ S) ↦ hy.1.1⟩ hs_S
            have hs_dist : dist s t₁ < ε₀ := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₁_le_s)]
              linarith
            exact absurd (hball hs_dist hs_S.1) (not_lt.mpr hs_S.2.2)
      have hh'_t₁_nonneg : 0 ≤ deriv h t₁ := by
        have ht₁_deriv := hh'_at t₁ ⟨ht₁_pos, ht₁_le_x⟩
        have ht₁_deriv' : HasDerivAt h (deriv h t₁) t₁ := by
          rw [ht₁_deriv.deriv]; exact ht₁_deriv
        have hsl : Tendsto (slope h t₁) (𝓝[<] t₁) (𝓝 (deriv h t₁)) :=
          (hasDerivAt_iff_tendsto_slope.mp ht₁_deriv').mono_left
            (nhdsWithin_mono t₁ fun _ hs ↦ ne_of_lt (Set.mem_Iio.mp hs))
        refine ge_of_tendsto hsl ?_
        filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with s hs
        have hsl_eq : slope h t₁ s = (h s - h t₁) / (s - t₁) := slope_def_field _ _ _
        rw [hsl_eq, hh_t₁_zero, sub_zero]
        exact div_nonneg_of_nonpos (hmem_lt s hs).le (sub_nonpos.mpr hs.2.le)
      have hh''_neg : ∀ t ∈ Ioo 0 t₁, deriv (deriv h) t < 0 := fun t ht ↦ by
        have ht_le_x : t ≤ x := ht.2.le.trans ht₁_le_x
        have htL : t ∈ Ioo 0 L := ⟨ht.1, ht_le_x.trans_lt hx.2⟩
        have ho1 := hv₁.2.2.2 t htL
        have ho2 := hv₂.2.2.2 t htL
        have hev_h' : deriv h =ᶠ[𝓝 t] fun s ↦
            deriv v₁ s - deriv v₂ s - δ₁ * ((1 + B * s) * Real.exp (B * s)) := by
          filter_upwards [Ioo_mem_nhds ht.1 (ht_le_x.trans_lt hx.2)] with s hs
          exact ((((hv₁.2.2.2 s hs).2.2.1.hasDerivAt.sub
            (hv₂.2.2.2 s hs).2.2.1.hasDerivAt)).sub ((hφ_deriv s).const_mul δ₁)).deriv
        have hd2_at : HasDerivAt (deriv h)
            (deriv (deriv v₁) t - deriv (deriv v₂) t -
              δ₁ * ((2 * B + B ^ 2 * t) * Real.exp (B * t))) t :=
          (((ho1.2.2.2.1.hasDerivAt.sub ho2.2.2.2.1.hasDerivAt).sub
            ((hφ_deriv2 t).const_mul δ₁))).congr_of_eventuallyEq hev_h'
        rw [hd2_at.deriv, ho1.2.2.2.2, ho2.2.2.2.2]
        have hdiff_le : v₁ t - v₂ t ≤ δ₁ * phi_b t := by linarith [(hmem_lt t ht).le]
        have hv2_diff_bound :
            Real.sqrt (v₁ t ^ 3 / t) - Real.sqrt (v₂ t ^ 3 / t) ≤
              (2 * Real.sqrt M₁ * Real.sqrt x) * (δ₁ * Real.exp (B * t)) := by
          rcases le_or_gt (v₁ t) (v₂ t) with hvle | hvgt
          · have hpow : v₁ t ^ 3 ≤ v₂ t ^ 3 := pow_le_pow_left₀ ho1.2.1.le hvle 3
            have hdiv : v₁ t ^ 3 / t ≤ v₂ t ^ 3 / t := div_le_div_of_nonneg_right hpow ht.1.le
            have hle0 : Real.sqrt (v₁ t ^ 3 / t) - Real.sqrt (v₂ t ^ 3 / t) ≤ 0 :=
              sub_nonpos.mpr (Real.sqrt_le_sqrt hdiv)
            have hrhs : 0 ≤ (2 * Real.sqrt M₁ * Real.sqrt x) * (δ₁ * Real.exp (B * t)) := by
              positivity
            exact hle0.trans hrhs
          · have hv1_pos := ho1.2.1
            have hv2_pos := ho2.2.1
            have h_eq1 : Real.sqrt (v₁ t ^ 3 / t) = (v₁ t * Real.sqrt (v₁ t)) / Real.sqrt t := by
              rw [Real.sqrt_div (pow_nonneg hv1_pos.le 3), show v₁ t ^ 3 = v₁ t ^ 2 * v₁ t by ring,
                Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hv1_pos.le]
            have h_eq2 : Real.sqrt (v₂ t ^ 3 / t) = (v₂ t * Real.sqrt (v₂ t)) / Real.sqrt t := by
              rw [Real.sqrt_div (pow_nonneg hv2_pos.le 3), show v₂ t ^ 3 = v₂ t ^ 2 * v₂ t by ring,
                Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hv2_pos.le]
            have hnum_le : v₁ t * Real.sqrt (v₁ t) - v₂ t * Real.sqrt (v₂ t) ≤
                2 * Real.sqrt M₁ * (v₁ t - v₂ t) := by
              have hsq_id : (Real.sqrt (v₁ t) - Real.sqrt (v₂ t)) *
                  (Real.sqrt (v₁ t) + Real.sqrt (v₂ t)) = v₁ t - v₂ t := by
                nlinarith [Real.mul_self_sqrt hv1_pos.le, Real.mul_self_sqrt hv2_pos.le]
              have hsum_pos : 0 < Real.sqrt (v₁ t) + Real.sqrt (v₂ t) := by positivity
              have hfrac_le : v₂ t * (Real.sqrt (v₁ t) - Real.sqrt (v₂ t)) ≤
                  Real.sqrt M₁ * (v₁ t - v₂ t) := by
                have h1 : Real.sqrt (v₁ t) - Real.sqrt (v₂ t) =
                    (v₁ t - v₂ t) / (Real.sqrt (v₁ t) + Real.sqrt (v₂ t)) :=
                  eq_div_of_mul_eq hsum_pos.ne' hsq_id
                rw [h1]
                have h2 : v₂ t / (Real.sqrt (v₁ t) + Real.sqrt (v₂ t)) ≤ Real.sqrt (v₂ t) := by
                  rw [div_le_iff₀ hsum_pos]
                  nlinarith [Real.mul_self_sqrt hv2_pos.le, Real.sqrt_nonneg (v₁ t),
                    Real.sqrt_nonneg (v₂ t)]
                calc v₂ t * ((v₁ t - v₂ t) / (Real.sqrt (v₁ t) + Real.sqrt (v₂ t)))
                    = (v₂ t / (Real.sqrt (v₁ t) + Real.sqrt (v₂ t))) * (v₁ t - v₂ t) := by ring
                  _ ≤ Real.sqrt (v₂ t) * (v₁ t - v₂ t) :=
                      mul_le_mul_of_nonneg_right h2 (sub_pos.mpr hvgt).le
                  _ ≤ Real.sqrt M₁ * (v₁ t - v₂ t) :=
                      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
                        (hvgt.le.trans (hv₁_le_M₁ t ⟨ht.1.le, ht_le_x⟩))) (sub_pos.mpr hvgt).le
              have hterm1 : (v₁ t - v₂ t) * Real.sqrt (v₁ t) ≤
                  Real.sqrt M₁ * (v₁ t - v₂ t) := by
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_right
                  (Real.sqrt_le_sqrt (hv₁_le_M₁ t ⟨ht.1.le, ht_le_x⟩)) (sub_pos.mpr hvgt).le
              have hdiff_id : v₁ t * Real.sqrt (v₁ t) - v₂ t * Real.sqrt (v₂ t) =
                  (v₁ t - v₂ t) * Real.sqrt (v₁ t) +
                    v₂ t * (Real.sqrt (v₁ t) - Real.sqrt (v₂ t)) := by ring
              linarith
            rw [h_eq1, h_eq2, ← sub_div]
            have hsqt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
            have hdiv_le : (v₁ t * Real.sqrt (v₁ t) - v₂ t * Real.sqrt (v₂ t)) / Real.sqrt t ≤
                (2 * Real.sqrt M₁ * (δ₁ * (t * Real.exp (B * t)))) / Real.sqrt t := by
              refine div_le_div_of_nonneg_right ?_ hsqt_pos.le
              exact hnum_le.trans (mul_le_mul_of_nonneg_left hdiff_le (by positivity))
            have hsimp_t : (2 * Real.sqrt M₁ * (δ₁ * (t * Real.exp (B * t)))) / Real.sqrt t =
                (2 * Real.sqrt M₁ * Real.sqrt t) * (δ₁ * Real.exp (B * t)) := by
              have htsq : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht.1.le).symm
              calc (2 * Real.sqrt M₁ * (δ₁ * (t * Real.exp (B * t)))) / Real.sqrt t
                  = (2 * Real.sqrt M₁ * (δ₁ * ((Real.sqrt t * Real.sqrt t) * Real.exp (B * t)))) /
                      Real.sqrt t := by rw [← htsq]
                _ = (2 * Real.sqrt M₁ * Real.sqrt t) * (δ₁ * Real.exp (B * t)) := by
                    field_simp [hsqt_pos.ne']
            rw [hsimp_t] at hdiv_le
            refine hdiv_le.trans ?_
            have hsq_x : Real.sqrt t ≤ Real.sqrt x := Real.sqrt_le_sqrt ht_le_x
            have hexp_nn : 0 ≤ δ₁ * Real.exp (B * t) := by positivity
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq_x (by positivity)) hexp_nn
        have hB_gap : 2 * Real.sqrt M₁ * Real.sqrt x < 2 * B + B ^ 2 * t := by
          have hB_sq : 0 ≤ B ^ 2 * t := mul_nonneg (sq_nonneg B) ht.1.le
          dsimp [B]
          linarith [mul_nonneg (Real.sqrt_nonneg M₁) (Real.sqrt_nonneg x)]
        have hexp_pos : 0 < δ₁ * Real.exp (B * t) := by positivity
        have hmul_lt : (2 * Real.sqrt M₁ * Real.sqrt x) * (δ₁ * Real.exp (B * t)) <
            δ₁ * ((2 * B + B ^ 2 * t) * Real.exp (B * t)) := by
          nlinarith
        linarith
      have hh'_mono_anti : ∀ s ∈ Ioo 0 t₁, deriv h t₁ < deriv h s := fun s hs ↦ by
        obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope (deriv h) hs.2
          (fun y hy ↦ by
            have hyL : y ∈ Ioo 0 L := ⟨hs.1.trans_le hy.1, hy.2.trans_lt (ht₁_le_x.trans_lt hx.2)⟩
            have hev : deriv h =ᶠ[𝓝 y] fun z ↦
                deriv v₁ z - deriv v₂ z - δ₁ * ((1 + B * z) * Real.exp (B * z)) := by
              filter_upwards [Ioo_mem_nhds hyL.1 hyL.2] with z hz
              exact (((hv₁.2.2.2 z hz).2.2.1.hasDerivAt.sub
                (hv₂.2.2.2 z hz).2.2.1.hasDerivAt).sub ((hφ_deriv z).const_mul δ₁)).deriv
            have hd_y := (((hv₁.2.2.2 y hyL).2.2.2.1.hasDerivAt.sub
              (hv₂.2.2.2 y hyL).2.2.2.1.hasDerivAt).sub
              ((hφ_deriv2 y).const_mul δ₁)).congr_of_eventuallyEq hev
            exact hd_y.continuousAt.continuousWithinAt)
          (fun y hy ↦ by
            have hyL : y ∈ Ioo 0 L := ⟨hs.1.trans hy.1, hy.2.trans (ht₁_le_x.trans_lt hx.2)⟩
            have hev : deriv h =ᶠ[𝓝 y] fun z ↦
                deriv v₁ z - deriv v₂ z - δ₁ * ((1 + B * z) * Real.exp (B * z)) := by
              filter_upwards [Ioo_mem_nhds hyL.1 hyL.2] with z hz
              exact (((hv₁.2.2.2 z hz).2.2.1.hasDerivAt.sub
                (hv₂.2.2.2 z hz).2.2.1.hasDerivAt).sub ((hφ_deriv z).const_mul δ₁)).deriv
            have hd_y := (((hv₁.2.2.2 y hyL).2.2.2.1.hasDerivAt.sub
              (hv₂.2.2.2 y hyL).2.2.2.1.hasDerivAt).sub
              ((hφ_deriv2 y).const_mul δ₁)).congr_of_eventuallyEq hev
            exact hd_y.differentiableAt.differentiableWithinAt)
        have hξ_neg := hh''_neg ξ ⟨hs.1.trans hξ.1, hξ.2⟩
        rw [hmv] at hξ_neg
        have hmul := mul_neg_of_neg_of_pos hξ_neg (sub_pos.mpr hs.2)
        rw [div_mul_cancel₀ _ (sub_pos.mpr hs.2).ne'] at hmul
        linarith
      have hh'_r2 : deriv h (min (r / 2) (t₁ / 2)) < 0 :=
        (hr_sub ⟨lt_min (half_pos hr) (half_pos ht₁_pos),
          (min_le_left _ _).trans_lt (half_lt_self hr)⟩).1
      have hlt_both := hh'_mono_anti (min (r / 2) (t₁ / 2))
        ⟨lt_min (half_pos hr) (half_pos ht₁_pos),
          (min_le_right _ _).trans_lt (half_lt_self ht₁_pos)⟩
      linarith
  intro x hx
  exact le_antisymm (hle hu₁ hu₂ x hx) (hle hu₂ hu₁ x hx)

/-- **Strict monotonicity of the crystal functional $x u'(x) - u(x)$ in the initial slope**:
if $u_1'(0^+) < u_2'(0^+)$ for two Thomas–Fermi solutions on $(0, L)$, then for every
$x \in (0, L)$ one has $x u_1'(x) - u_1(x) < x u_2'(x) - u_2(x)$, because the derivative of
$x (u_2'(x) - u_1'(x)) - (u_2(x) - u_1(x))$ equals $x (u_2''(x) - u_1''(x)) > 0$ and it tends
to $0$ at $0^+$. -/
theorem thomasFermi_crystal_functional_lt_of_slope_lt {L u₁' u₂' : ℝ} (hL : 0 < L)
    (hslope : u₁' < u₂') {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsThomasFermiIVPSolOn u₁' (Ioo 0 L) u₁)
    (hu₂ : IsThomasFermiIVPSolOn u₂' (Ioo 0 L) u₂) :
    ∀ x ∈ Ioo 0 L, x * deriv u₁ x - u₁ x < x * deriv u₂ x - u₂ x := by
  have hcmp := thomasFermi_strict_comparison_of_slope_lt hL hslope hu₁ hu₂
  let ψ : ℝ → ℝ := fun x ↦ x * (deriv u₂ x - deriv u₁ x) - (u₂ x - u₁ x)
  have hψ_at0 : Tendsto ψ (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x * (deriv u₂ x - deriv u₁ x)) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hid.mul (hu₂.2.2.1.sub hu₁.2.2.1)
    have h2 : Tendsto (fun x : ℝ ↦ u₂ x - u₁ x) (𝓝[>] 0) (𝓝 0) := by
      have hc2 : Tendsto u₂ (𝓝[>] 0) (𝓝 1) := by
        rw [← hu₂.1]
        exact hu₂.2.1.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          nhdsWithin_le_nhds (Filter.Eventually.mono self_mem_nhdsWithin fun _ hx ↦ le_of_lt hx))
      have hc1 : Tendsto u₁ (𝓝[>] 0) (𝓝 1) := by
        rw [← hu₁.1]
        exact hu₁.2.1.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          nhdsWithin_le_nhds (Filter.Eventually.mono self_mem_nhdsWithin fun _ hx ↦ le_of_lt hx))
      simpa using hc2.sub hc1
    simpa [ψ] using h1.sub h2
  have hψ_deriv_pos : ∀ t ∈ Ioo 0 L, 0 < deriv ψ t := fun t ht ↦ by
    have ho1 := hu₁.2.2.2 t ht
    have ho2 := hu₂.2.2.2 t ht
    have hsub_d1 : HasDerivAt (fun s ↦ deriv u₂ s - deriv u₁ s)
        (deriv (deriv u₂) t - deriv (deriv u₁) t) t :=
      ho2.2.2.2.1.hasDerivAt.sub ho1.2.2.2.1.hasDerivAt
    have hsub_d0 : HasDerivAt (fun s ↦ u₂ s - u₁ s) (deriv u₂ t - deriv u₁ t) t :=
      ho2.2.2.1.hasDerivAt.sub ho1.2.2.1.hasDerivAt
    have hdψ : HasDerivAt ψ
        (t * (deriv (deriv u₂) t - deriv (deriv u₁) t)) t := by
      have h1 := ((hasDerivAt_id t).mul hsub_d1).sub hsub_d0
      exact h1.congr_deriv (by simp only [id_eq]; ring)
    rw [hdψ.deriv, ho2.2.2.2.2, ho1.2.2.2.2]
    have hlt3 : u₁ t ^ 3 < u₂ t ^ 3 :=
      pow_lt_pow_left₀ (hcmp t ht).1 ho1.2.1.le (by decide)
    have hdiv_lt : u₁ t ^ 3 / t < u₂ t ^ 3 / t := div_lt_div_of_pos_right hlt3 ht.1
    have hsq_lt : Real.sqrt (u₁ t ^ 3 / t) < Real.sqrt (u₂ t ^ 3 / t) :=
      Real.sqrt_lt_sqrt (div_nonneg (pow_nonneg ho1.2.1.le 3) ht.1.le) hdiv_lt
    exact mul_pos ht.1 (sub_pos.mpr hsq_lt)
  have hψ_mono : StrictMonoOn ψ (Ioo 0 L) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 L) (fun t ht ↦ ?_) fun t ht ↦ ?_
    · exact ((continuousAt_id.mul
        ((hu₂.2.2.2 t ht).2.2.2.1.continuousAt.sub
          (hu₁.2.2.2 t ht).2.2.2.1.continuousAt)).sub
        ((hu₂.2.2.2 t ht).2.2.1.continuousAt.sub
          (hu₁.2.2.2 t ht).2.2.1.continuousAt)).continuousWithinAt
    · rw [interior_Ioo] at ht
      exact hψ_deriv_pos t ht
  intro x hx
  have hψx_pos : 0 < ψ x := by
    have h0_le : 0 ≤ ψ (x / 2) := by
      refine le_of_tendsto hψ_at0 ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hx.1)] with s hs
      exact (hψ_mono ⟨hs.1, hs.2.trans ((half_lt_self hx.1).trans hx.2)⟩
        ⟨half_pos hx.1, (half_lt_self hx.1).trans hx.2⟩ hs.2).le
    have hlt_x : ψ (x / 2) < ψ x :=
      hψ_mono ⟨half_pos hx.1, (half_lt_self hx.1).trans hx.2⟩ hx (half_lt_self hx.1)
    exact h0_le.trans_lt hlt_x
  dsimp [ψ] at hψx_pos
  linarith

/-- **Shooting monotonicity of finite ionization and crystal radii**:
1. (*Ionization shooting monotonicity*): if $u_1, u_2$ solve the Thomas–Fermi IVP on $(0, a_1)$
   and $(0, a_2)$ respectively with $u_1'(0^+) < u_2'(0^+)$, $\lim_{x \to a_1^-} u_1(x) = 0$,
   and $\lim_{x \to a_2^-} u_2(x) = 0$, then $a_1 < a_2$;
2. (*Crystal shooting monotonicity*): if $u_1, u_2$ solve the Thomas–Fermi IVP on $(0, L)$
   ($L > 0$) with $u_1'(0^+) < u_2'(0^+)$ and satisfy the crystal boundary condition
   $b_i u_i'(b_i) - u_i(b_i) = 0$ at $b_1, b_2 \in (0, L)$, then $b_2 < b_1$. -/
theorem thomasFermi_shooting_radii_monotone {u₁' u₂' : ℝ} (hslope : u₁' < u₂') :
    (∀ {a₁ a₂ : ℝ} {u₁ u₂ : ℝ → ℝ}, 0 < a₁ → 0 < a₂ →
      IsThomasFermiIVPSolOn u₁' (Ioo 0 a₁) u₁ →
      IsThomasFermiIVPSolOn u₂' (Ioo 0 a₂) u₂ →
      Tendsto u₁ (𝓝[<] a₁) (𝓝 0) →
      Tendsto u₂ (𝓝[<] a₂) (𝓝 0) →
      a₁ < a₂) ∧
    (∀ {L b₁ b₂ : ℝ} {u₁ u₂ : ℝ → ℝ}, 0 < L →
      b₁ ∈ Ioo 0 L → b₂ ∈ Ioo 0 L →
      IsThomasFermiIVPSolOn u₁' (Ioo 0 L) u₁ →
      IsThomasFermiIVPSolOn u₂' (Ioo 0 L) u₂ →
      b₁ * deriv u₁ b₁ - u₁ b₁ = 0 →
      b₂ * deriv u₂ b₂ - u₂ b₂ = 0 →
      b₂ < b₁) := by
  refine ⟨?_, ?_⟩
  · intro a₁ a₂ u₁ u₂ ha₁ ha₂ hu₁ hu₂ hlim₁ hlim₂
    by_contra! hle
    have hcmp := thomasFermi_strict_comparison_of_slope_lt ha₂ hslope
      ⟨hu₁.1, hu₁.2.1, hu₁.2.2.1, fun t ht ↦ hu₁.2.2.2 t ⟨ht.1, ht.2.trans_le hle⟩⟩
      hu₂
    have hgap : 0 < u₂ (a₂ / 2) - u₁ (a₂ / 2) :=
      sub_pos.mpr (hcmp (a₂ / 2) ⟨half_pos ha₂, half_lt_self ha₂⟩).1
    have hinc : ∀ x ∈ Ico (a₂ / 2) a₂, u₂ (a₂ / 2) - u₁ (a₂ / 2) ≤ u₂ x - u₁ x := fun x hx ↦ by
      rcases eq_or_lt_of_le hx.1 with rfl | hgt
      · exact le_rfl
      · obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (fun t ↦ u₂ t - u₁ t) hgt
          (fun t ht ↦ ((hu₂.2.2.2 t ⟨(half_pos ha₂).trans_le ht.1, ht.2.trans_lt hx.2⟩).2.2.1.sub
            (hu₁.2.2.2 t ⟨(half_pos ha₂).trans_le ht.1,
              (ht.2.trans_lt hx.2).trans_le hle⟩).2.2.1).continuousAt.continuousWithinAt)
          (fun t ht ↦ ((hu₂.2.2.2 t ⟨(half_pos ha₂).trans ht.1, ht.2.trans hx.2⟩).2.2.1.sub
            (hu₁.2.2.2 t ⟨(half_pos ha₂).trans ht.1,
              (ht.2.trans hx.2).trans_le hle⟩).2.2.1).differentiableWithinAt)
        have hdc : deriv (fun t ↦ u₂ t - u₁ t) c = deriv u₂ c - deriv u₁ c :=
          ((hu₂.2.2.2 c ⟨(half_pos ha₂).trans hc.1, hc.2.trans hx.2⟩).2.2.1.hasDerivAt.sub
            (hu₁.2.2.2 c ⟨(half_pos ha₂).trans hc.1,
              (hc.2.trans hx.2).trans_le hle⟩).2.2.1.hasDerivAt).deriv
        have hdc_pos : 0 < deriv (fun t ↦ u₂ t - u₁ t) c := by
          rw [hdc]; exact sub_pos.mpr (hcmp c ⟨(half_pos ha₂).trans hc.1, hc.2.trans hx.2⟩).2
        have hmul := mul_pos (hmv ▸ hdc_pos) (sub_pos.mpr hgt)
        rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul
        linarith
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have hdiff_lim : Tendsto (fun x ↦ u₂ x - u₁ x) (𝓝[<] a₂) (𝓝 0) := by
        simpa using hlim₂.sub hlim₁
      obtain ⟨x, _, hx_ge⟩ := ((hdiff_lim.eventually (gt_mem_nhds hgap)).and
        (Ico_mem_nhdsLT (half_lt_self ha₂))).exists
      linarith [hinc x hx_ge]
    · have ha₂_pos : 0 < u₁ a₂ := (hu₁.2.2.2 a₂ ⟨ha₂, hlt⟩).2.1
      have hu₁_cont : ContinuousAt u₁ a₂ := (hu₁.2.2.2 a₂ ⟨ha₂, hlt⟩).2.2.1.continuousAt
      have hdiff_lim : Tendsto (fun x ↦ u₂ x - u₁ x) (𝓝[<] a₂) (𝓝 (-u₁ a₂)) := by
        have h1 : Tendsto u₁ (𝓝[<] a₂) (𝓝 (u₁ a₂)) :=
          hu₁_cont.tendsto.mono_left nhdsWithin_le_nhds
        simpa using hlim₂.sub h1
      have hgap2 : -u₁ a₂ < u₂ (a₂ / 2) - u₁ (a₂ / 2) := by linarith
      obtain ⟨x, _, hx_ge⟩ := ((hdiff_lim.eventually (gt_mem_nhds hgap2)).and
        (Ico_mem_nhdsLT (half_lt_self ha₂))).exists
      linarith [hinc x hx_ge]
  · intro L b₁ b₂ u₁ u₂ hL hb₁ hb₂ hu₁ hu₂ hcr₁ hcr₂
    have hpsi_lt := thomasFermi_crystal_functional_lt_of_slope_lt hL hslope hu₁ hu₂ b₁ hb₁
    have hpsi2_gt : 0 < b₁ * deriv u₂ b₁ - u₂ b₁ := by linarith
    have hpsi2_mono := (thomasFermi_crystal_functional_strictMono hu₂).1
    by_contra! hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have hgt : b₁ * deriv u₂ b₁ - u₂ b₁ < b₂ * deriv u₂ b₂ - u₂ b₂ :=
        hpsi2_mono hb₁ hb₂ hlt
      linarith

end Papers.arxiv_2301_01041
