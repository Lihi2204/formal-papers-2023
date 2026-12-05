module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Budd, Rachel Kuske, "Dynamic tipping
   and cyclic folds, in a one-dimensional non-smooth dynamical system linked to climate models",
   arXiv:2305.09902, https://arxiv.org/abs/2305.09902v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09902.CyclicFoldAsymptotics
public import Papers.arxiv_2305_09902.SlowDrift
public import Papers.arxiv_2305_09902.Smoothing
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Tipping Under Oscillatory Forcing and Slow Drift

Formalization of Section 1.4 (Lemma C) and Sections 4.1–4.3 (large-frequency averaging estimate,
zero-drift limit, explicit positive/negative branch solutions, continuous parameter dependence,
and Lemma 5) of Budd and Kuske (`arXiv:2305.09902v1`) for
`dx/dt = 2|x| - μ(t) + A cos(ω t)` and its smoothed counterpart with `μ(t) = μ₀ - ε t`.

## Main results

* **Lemma C** (`symmetric_periodic_sol_at_cf_lt`, `nonSmoothTippingMu_lt_cyclicFoldMu`,
  `tippingMu_lt_cyclicFoldMu`, `lemmaC_tipping_bounds`): for `A > 0`, `ω ≠ 0`, `ε > 0`, `x₀ ≤ 0`,
  and `A ≤ K`, `μ_TP(α) ≤ μ_TP(0) < μ_CF < μ_G` for every `α ≥ 0`.
* **Zero-drift limit** (`tendsto_nonSmoothTippingMu_cyclicFoldMu`): for `A > 0`, `ω ≠ 0`,
  `x₀ ≤ 0`, `A ≤ K`, and `μ_CF ≤ μ₀`, `μ_TP(ε) → μ_CF` as `ε → 0⁺`.
* **Large-frequency averaging estimate** (`largeOmegaAveragingCoeff`, `largeOmegaTippingApprox`,
  `largeOmegaTippingLeading`, `largeOmegaTippingCritOmega`): strict monotonicity in `ε > 0`,
  convergence to `μ_CF` as `ε → 0⁺`, and exact monotonicity threshold `ω_crit` for the leading
  large-`ω` approximation.
* **Explicit branch solutions and crossing dichotomy** (`driftNegSol`, `particularPosSol`,
  `driftPosSol`, `driftPosSol_crossing_coeff_pos_iff`, `driftPosSol_crossing_coeff_neg_iff`):
  closed-form ODE solutions on `x ≤ 0` and `x ≥ 0`, exponential stability on `x ≤ 0`, and sign
  criterion for the unstable exponential coefficient `C⁺` at a zero crossing.
* **Continuous parameter dependence** (`dist_smoothedSol_params_le`,
  `continuous_nonSmoothSol_omega_eps`, `continuousAt_nonSmoothTippingTime_omega_eps`,
  `continuousAt_nonSmoothTippingMu_omega_eps`): Grönwall stability in `(ω, ε)` and continuity of
  `t_TP` and `μ_TP` at transverse tipping points.
* **Lemma 5** (`lemma5_particularPosSol_neg`, `lemma5_crossing_coeff_pos`): under
  `2 μ₀ + 2 A / √(1 + ω² / 4) < ε`, the particular solution `x_P(t)` stays strictly negative for
  all `t ≥ 0`, forcing `C⁺ > 0` at every nonnegative zero crossing.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2305_09902

open Filter Function Set Topology

/-! ### 1. Periodic Orbit Upper Bound and Lemma C -/

/-- At the cyclic fold threshold `μ = cyclicFoldMu A ω` (`A > 0`, `ω > 0`), the symmetric periodic
orbit starting at `x(0) = 0` remains strictly below `A` for all time `t : ℝ`. -/
theorem symmetric_periodic_sol_at_cf_lt {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    nonSmoothSol (cyclicFoldMu A ω) 0 A ω 0 0 = 0 ∧
      ∀ t : ℝ, nonSmoothSol (cyclicFoldMu A ω) 0 A ω 0 t < A := by
  refine ⟨nonSmoothSol_zero_time _ _ _ _ _, fun t ↦ ?_⟩
  set μ := cyclicFoldMu A ω
  have hμ_eq : μ = (4 * A / (4 + ω ^ 2)) * Real.cosh (Real.pi / ω) / Real.sinh (Real.pi / ω) :=
    cyclicFoldMu_eq hA hω
  have hsym := symmetric_periodic_sol_at_cf hA hω
  rw [← hμ_eq] at hsym
  rcases hsym with ⟨hT_zero, hper, hpos_Ioo, _⟩
  set x := nonSmoothSol μ 0 A ω 0
  set T := 2 * Real.pi / ω
  have hT_pos : 0 < T := div_pos (by positivity) hω
  obtain ⟨t_m, ht_m_mem, ht_m_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT_pos.le⟩
    (continuous_nonSmoothSol μ 0 A ω 0).continuousOn
  have hhalf_mem : Real.pi / (2 * ω) ∈ Ioo 0 (Real.pi / ω) := by
    refine ⟨div_pos Real.pi_pos (by positivity), ?_⟩
    rw [div_lt_div_iff₀ (by positivity) hω]
    nlinarith [Real.pi_pos]
  have hhalf_Icc : Real.pi / (2 * ω) ∈ Icc 0 T := by
    refine ⟨hhalf_mem.1.le, hhalf_mem.2.le.trans ?_⟩
    rw [div_le_div_iff₀ hω hω]
    nlinarith [Real.pi_pos]
  have hxm_pos : 0 < x t_m := (hpos_Ioo _ hhalf_mem).trans_le (ht_m_max hhalf_Icc)
  have ht_m_ne_zero : t_m ≠ 0 := by
    intro h0
    dsimp only [x] at hxm_pos
    rw [h0, nonSmoothSol_zero_time] at hxm_pos
    exact lt_irrefl 0 hxm_pos
  have ht_m_ne_T : t_m ≠ T := by
    intro hT
    rw [hT, hT_zero] at hxm_pos
    exact lt_irrefl 0 hxm_pos
  have ht_m_Ioo : t_m ∈ Ioo 0 T :=
    ⟨lt_of_le_of_ne ht_m_mem.1 (Ne.symm ht_m_ne_zero), lt_of_le_of_ne ht_m_mem.2 ht_m_ne_T⟩
  have hloc : IsLocalMax x t_m := ht_m_max.isLocalMax (Icc_mem_nhds ht_m_Ioo.1 ht_m_Ioo.2)
  have hder0 : 2 * |x t_m| - μ + oscForcing A ω t_m = 0 := by
    have hd := hasDerivAt_nonSmoothSol_constMu μ A ω 0 t_m
    rw [nonSmoothVF_apply] at hd
    rw [← hd.deriv]
    exact hloc.deriv_eq_zero
  have hxm_lt : x t_m < A := by
    rw [abs_of_pos hxm_pos, oscForcing_apply] at hder0
    have hμ_lt : μ < A := cyclicFoldMu_lt_self hA hω.ne'
    have hcos : -A ≤ A * Real.cos (ω * t_m) := by
      nlinarith [Real.neg_one_le_cos (ω * t_m)]
    linarith
  have hper_fun : Function.Periodic x T := hper.1
  let k : ℤ := ⌊t / T⌋
  let s : ℝ := t - k * T
  have hs_mem : s ∈ Icc 0 T := by
    have hfl := Int.floor_le (t / T)
    have hlt := Int.lt_floor_add_one (t / T)
    have h1 : (k : ℝ) * T ≤ t := (le_div_iff₀ hT_pos).mp hfl
    have h2 : t < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT_pos).mp hlt
    exact ⟨by linarith, by linarith⟩
  have hxt_eq : x t = x s := by
    have hts : t = s + k * T := by dsimp only [s]; ring
    rw [hts, hper_fun.int_mul k]
  rw [hxt_eq]
  exact (ht_m_max hs_mem).trans_lt hxm_lt

private theorem nonSmoothTippingTime_neg_omega (μ₀ ε A ω x₀ K : ℝ) :
    nonSmoothTippingTime μ₀ ε A (-ω) x₀ K = nonSmoothTippingTime μ₀ ε A ω x₀ K := by
  simp only [nonSmoothTippingTime_def, tippingTime_def, smoothedSol_zero_alpha]
  congr 1
  ext t
  simp [nonSmoothSol_neg_omega]

private theorem nonSmoothTippingMu_neg_omega (μ₀ ε A ω x₀ K : ℝ) :
    nonSmoothTippingMu μ₀ ε A (-ω) x₀ K = nonSmoothTippingMu μ₀ ε A ω x₀ K := by
  simp only [nonSmoothTippingMu_def, nonSmoothTippingTime_neg_omega]

private theorem nonSmoothTippingMu_lt_cyclicFoldMu_of_pos {μ₀ ε A ω x₀ K : ℝ}
    (hA : 0 < A) (hω : 0 < ω) (hε : 0 < ε) (hx₀ : x₀ ≤ 0) (hK : A ≤ K) :
    nonSmoothTippingMu μ₀ ε A ω x₀ K < cyclicFoldMu A ω := by
  have hx₀_lt : x₀ < K := by linarith
  rcases le_or_gt μ₀ (cyclicFoldMu A ω) with hμ₀ | hμ₀
  · have ht_pos : 0 < nonSmoothTippingTime μ₀ ε A ω x₀ K := by
      rw [nonSmoothTippingTime_def]
      exact tippingTime_pos le_rfl hε hx₀_lt
    rw [nonSmoothTippingMu_def]
    nlinarith
  · set μCF := cyclicFoldMu A ω
    set T := (μ₀ - μCF) / ε
    have hT_pos : 0 < T := div_pos (sub_pos.mpr hμ₀) hε
    have hcomp : ∀ t ∈ Icc 0 T,
        nonSmoothSol μ₀ ε A ω x₀ t ≤ nonSmoothSol μCF 0 A ω 0 t := by
      refine ODE.ode_comparison_le_of_le (K := 2)
        (F := nonSmoothVF (fun _ ↦ μCF) (oscForcing A ω)) (by norm_num)
        (continuous_nonSmoothSol μ₀ ε A ω x₀).continuousOn
        (continuous_nonSmoothSol μCF 0 A ω 0).continuousOn
        (fun s _ ↦ hasDerivAt_nonSmoothSol μ₀ ε A ω x₀ s)
        (fun s _ ↦ hasDerivAt_nonSmoothSol_constMu μCF A ω 0 s)
        (fun s _ y₁ y₂ hle ↦ by
          have h := norm_nonSmoothVF_sub_le (fun _ ↦ μCF) (oscForcing A ω) s y₁ y₂
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at h
          exact (le_abs_self _).trans h)
        (fun s hs ↦ ?_)
        (fun _ _ ↦ le_rfl)
        (by simpa [nonSmoothSol_zero_time] using hx₀)
      simp only [nonSmoothVF_apply, driftParam_apply]
      have hμ_ge : μCF ≤ μ₀ - ε * s := by
        have hsT : ε * s ≤ μ₀ - μCF := by
          calc ε * s ≤ ε * T := mul_le_mul_of_nonneg_left hs.2.le hε.le
            _ = μ₀ - μCF := mul_div_cancel₀ _ hε.ne'
        linarith
      linarith
    have hcf_lt := (symmetric_periodic_sol_at_cf_lt hA hω).2
    have hT_lt : T < nonSmoothTippingTime μ₀ ε A ω x₀ K := by
      rw [nonSmoothTippingTime_def]
      refine lt_tippingTime_of_forall_lt le_rfl hε hT_pos.le fun s hs ↦ ?_
      rw [smoothedSol_zero_alpha]
      exact (hcomp s hs).trans_lt ((hcf_lt s).trans_le hK)
    rw [nonSmoothTippingMu_def]
    have hmul : μ₀ - μCF < ε * nonSmoothTippingTime μ₀ ε A ω x₀ K := by
      calc μ₀ - μCF = ε * T := (mul_div_cancel₀ _ hε.ne').symm
        _ < ε * nonSmoothTippingTime μ₀ ε A ω x₀ K := mul_lt_mul_of_pos_left hT_lt hε
    linarith

/-- Strict upper bound `nonSmoothTippingMu < cyclicFoldMu` for forced slow drift with `A > 0`,
`ω ≠ 0`, `ε > 0`, `x₀ ≤ 0`, and `A ≤ K`. -/
theorem nonSmoothTippingMu_lt_cyclicFoldMu {μ₀ ε A ω x₀ K : ℝ}
    (hA : 0 < A) (hω : ω ≠ 0) (hε : 0 < ε) (hx₀ : x₀ ≤ 0) (hK : A ≤ K) :
    nonSmoothTippingMu μ₀ ε A ω x₀ K < cyclicFoldMu A ω := by
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · rw [← nonSmoothTippingMu_neg_omega, ← cyclicFoldMu_neg_omega]
    exact nonSmoothTippingMu_lt_cyclicFoldMu_of_pos hA (neg_pos.mpr hneg) hε hx₀ hK
  · exact nonSmoothTippingMu_lt_cyclicFoldMu_of_pos hA hpos hε hx₀ hK

/-- Strict upper bound `tippingMu α < cyclicFoldMu` for every smoothing parameter `α ≥ 0`. -/
theorem tippingMu_lt_cyclicFoldMu {α μ₀ ε A ω x₀ K : ℝ}
    (hα : 0 ≤ α) (hA : 0 < A) (hω : ω ≠ 0) (hε : 0 < ε) (hx₀ : x₀ ≤ 0) (hK : A ≤ K) :
    tippingMu α μ₀ ε A ω x₀ K < cyclicFoldMu A ω := by
  have hle : tippingMu α μ₀ ε A ω x₀ K ≤ nonSmoothTippingMu μ₀ ε A ω x₀ K := by
    rw [← tippingMu_zero_alpha]
    exact tippingMu_le_of_le le_rfl hα μ₀ hε A ω x₀ K
  exact hle.trans_lt (nonSmoothTippingMu_lt_cyclicFoldMu hA hω hε hx₀ hK)

/-- Ordering of tipping, cyclic fold, and grazing thresholds: for `A > 0`, `ω ≠ 0`, `ε > 0`,
`x₀ ≤ 0`, and `A ≤ K`, `μ_TP(α) ≤ μ_TP(0) < μ_CF < μ_G` for every `α ≥ 0`, and if additionally
`μ₀ + A < 2 * K` then the non-smooth solution tips transversely at `nonSmoothTippingTime`. -/
theorem lemmaC_tipping_bounds {μ₀ ε A ω x₀ K : ℝ}
    (hA : 0 < A) (hω : ω ≠ 0) (hε : 0 < ε) (hx₀ : x₀ ≤ 0) (hK : A ≤ K) :
    nonSmoothTippingMu μ₀ ε A ω x₀ K < cyclicFoldMu A ω ∧
      cyclicFoldMu A ω < grazingMu A ω ∧
      (∀ α ≥ 0, tippingMu α μ₀ ε A ω x₀ K < cyclicFoldMu A ω) ∧
      (μ₀ + A < 2 * K →
        IsTippingAt K (nonSmoothSol μ₀ ε A ω x₀) (nonSmoothTippingTime μ₀ ε A ω x₀ K)) := by
  refine ⟨nonSmoothTippingMu_lt_cyclicFoldMu hA hω hε hx₀ hK,
    cyclicFoldMu_lt_grazingMu hA hω,
    fun α hα ↦ tippingMu_lt_cyclicFoldMu hα hA hω hε hx₀ hK,
    fun hthresh ↦ ?_⟩
  have hK_pos : 0 < K := lt_of_lt_of_le hA hK
  have hx₀_lt : x₀ < K := lt_of_le_of_lt hx₀ hK_pos
  have hthresh' : μ₀ + |A| < smoothedNonlin 0 K := by
    rw [abs_of_pos hA, smoothedNonlin_zero_left, abs_of_pos hK_pos]
    exact hthresh
  have htip := (isTippingAt_tippingTime_of_threshold (ω := ω) le_rfl hε hK_pos hx₀_lt hthresh').1
  simpa only [smoothedSol_zero_alpha, tippingTime_zero_alpha] using htip

/-! ### 2. Zero-Drift Limit `μ_TP(ε) → μ_CF` as `ε → 0⁺` -/

private theorem nonSmoothSol_ge_lower_barrier {μ₀ ε A ω x₀ t : ℝ}
    (hA : 0 < A) (hε : 0 < ε) (ht : 0 ≤ t) :
    min x₀ (-(μ₀ + A) / 2) ≤ nonSmoothSol μ₀ ε A ω x₀ t := by
  set M₀ := min x₀ (-(μ₀ + A) / 2)
  have hcomp := ODE.ode_comparison_le_of_le (a := 0) (b := t) (K := 2)
    (F := nonSmoothVF (driftParam μ₀ ε) (oscForcing A ω)) (by norm_num)
    continuousOn_const
    (continuous_nonSmoothSol μ₀ ε A ω x₀).continuousOn
    (fun s _ ↦ hasDerivAt_const s M₀)
    (fun s _ ↦ hasDerivAt_nonSmoothSol μ₀ ε A ω x₀ s)
    (fun s _ y₁ y₂ hle ↦ by
      have h := norm_nonSmoothVF_sub_le (driftParam μ₀ ε) (oscForcing A ω) s y₁ y₂
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at h
      exact (le_abs_self _).trans h)
    (fun s hs ↦ by
      simp only [nonSmoothVF_apply, driftParam_apply, oscForcing_apply]
      have hM : M₀ ≤ -(μ₀ + A) / 2 := min_le_right _ _
      have habs : -M₀ ≤ |M₀| := neg_le_abs M₀
      have hcos : -A ≤ A * Real.cos (ω * s) := by
        nlinarith [Real.neg_one_le_cos (ω * s)]
      have hes : 0 ≤ ε * s := mul_nonneg hε.le hs.1.le
      linarith)
    (fun _ _ ↦ le_rfl)
    (by rw [nonSmoothSol_zero_time]; exact min_le_left _ _)
  exact hcomp t ⟨ht, le_rfl⟩

/-- As the drift rate `ε → 0⁺`, the non-smooth tipping threshold `nonSmoothTippingMu` converges to
the cyclic fold value `cyclicFoldMu A ω` from below whenever `A > 0`, `ω ≠ 0`, `x₀ ≤ 0`, `A ≤ K`,
and `cyclicFoldMu A ω ≤ μ₀`. -/
theorem tendsto_nonSmoothTippingMu_cyclicFoldMu {μ₀ A ω x₀ K : ℝ}
    (hA : 0 < A) (hω : ω ≠ 0) (hx₀ : x₀ ≤ 0) (hK : A ≤ K) (hμ₀ : cyclicFoldMu A ω ≤ μ₀) :
    Tendsto (fun ε ↦ nonSmoothTippingMu μ₀ ε A ω x₀ K) (𝓝[>] 0) (𝓝 (cyclicFoldMu A ω)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · set μCF := cyclicFoldMu A ω
    set δ := (μCF - a) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr ha)
    set μ₁ := μCF - δ
    have hμ₁_lt : μ₁ < μCF := sub_lt_self μCF hδ
    have hμ₁_lt_μ₀ : μ₁ < μ₀ := hμ₁_lt.trans_le hμ₀
    set M₀ := min x₀ (-(μ₀ + A) / 2)
    have hdiv := (tendsto_nonSmoothSol_atTop_of_lt_cyclicFoldMu hA hω hμ₁_lt).2 M₀
    obtain ⟨S₀, hS₀⟩ := (tendsto_atTop.mp hdiv K).exists_forall_of_atTop
    let S := max S₀ 0
    have hS_nn : 0 ≤ S := le_max_right _ _
    have hKS : K ≤ nonSmoothSol μ₁ 0 A ω M₀ S := hS₀ S (le_max_left _ _)
    set T := 2 * Real.pi / |ω|
    have hω_abs : 0 < |ω| := abs_pos.mpr hω
    have hT_pos : 0 < T := div_pos (by positivity) hω_abs
    have hper_osc : ∀ (n : ℕ) (s : ℝ), oscForcing A ω ((n : ℝ) * T + s) = oscForcing A ω s := by
      intro n s
      have hosc_abs : ∀ r : ℝ, oscForcing A ω r = oscForcing A |ω| r := by
        intro r
        rcases le_or_gt 0 ω with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, oscForcing_neg_omega]
      rw [hosc_abs, hosc_abs, add_comm]
      exact (periodic_oscForcing A hω_abs.ne').nat_mul n s
    set ε₀ := δ / (T + S + 1)
    have hε₀_pos : 0 < ε₀ := div_pos hδ (by linarith)
    filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
    have hε_pos : 0 < ε := hε.1
    set t₁ := (μ₀ - μ₁) / ε
    have ht₁_pos : 0 < t₁ := div_pos (sub_pos.mpr hμ₁_lt_μ₀) hε_pos
    let n : ℕ := ⌈t₁ / T⌉₊
    set t₂ := (n : ℝ) * T
    have ht₁_le_t₂ : t₁ ≤ t₂ := by
      have h1 : t₁ / T ≤ (n : ℝ) := Nat.le_ceil (t₁ / T)
      calc t₁ = (t₁ / T) * T := (div_mul_cancel₀ t₁ hT_pos.ne').symm
        _ ≤ (n : ℝ) * T := mul_le_mul_of_nonneg_right h1 hT_pos.le
    have ht₂_le : t₂ ≤ t₁ + T := by
      have h1 : (n : ℝ) < t₁ / T + 1 := Nat.ceil_lt_add_one (div_nonneg ht₁_pos.le hT_pos.le)
      have h2 : (n : ℝ) * T < (t₁ / T + 1) * T := mul_lt_mul_of_pos_right h1 hT_pos
      have h3 : (t₁ / T + 1) * T = t₁ + T := by
        rw [add_mul, div_mul_cancel₀ t₁ hT_pos.ne', one_mul]
      linarith
    have ht₂_nn : 0 ≤ t₂ := ht₁_pos.le.trans ht₁_le_t₂
    have hbar : M₀ ≤ nonSmoothSol μ₀ ε A ω x₀ t₂ :=
      nonSmoothSol_ge_lower_barrier hA hε_pos ht₂_nn
    have hcomp : ∀ s ∈ Icc 0 S,
        nonSmoothSol μ₁ 0 A ω M₀ s ≤ nonSmoothSol μ₀ ε A ω x₀ (t₂ + s) := by
      refine ODE.ode_comparison_le_of_le (K := 2)
        (F := nonSmoothVF (fun _ ↦ μ₁) (oscForcing A ω)) (by norm_num)
        (continuous_nonSmoothSol μ₁ 0 A ω M₀).continuousOn
        ((continuous_nonSmoothSol μ₀ ε A ω x₀).comp
          (continuous_const.add continuous_id)).continuousOn
        (fun s _ ↦ hasDerivAt_nonSmoothSol_constMu μ₁ A ω M₀ s)
        (fun s _ ↦ by
          have hd := (hasDerivAt_nonSmoothSol μ₀ ε A ω x₀ (t₂ + s)).comp s
            ((hasDerivAt_id s).const_add t₂)
          simpa only [mul_one, Function.comp_def] using hd)
        (fun s _ y₁ y₂ hle ↦ by
          have h := norm_nonSmoothVF_sub_le (fun _ ↦ μ₁) (oscForcing A ω) s y₁ y₂
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at h
          exact (le_abs_self _).trans h)
        (fun _ _ ↦ le_rfl)
        (fun s hs ↦ ?_)
        (by simpa [nonSmoothSol_zero_time] using hbar)
      simp only [nonSmoothVF_apply, driftParam_apply]
      rw [hper_osc n s]
      have hμ_le : μ₀ - ε * (t₂ + s) ≤ μ₁ := by
        have h1 : μ₀ - μ₁ ≤ ε * t₂ := by
          calc μ₀ - μ₁ = ε * t₁ := (mul_div_cancel₀ _ hε_pos.ne').symm
            _ ≤ ε * t₂ := mul_le_mul_of_nonneg_left ht₁_le_t₂ hε_pos.le
        nlinarith [hs.1]
      linarith
    have hge_K : K ≤ nonSmoothSol μ₀ ε A ω x₀ (t₂ + S) := hKS.trans (hcomp S ⟨hS_nn, le_rfl⟩)
    have htp_le : nonSmoothTippingTime μ₀ ε A ω x₀ K ≤ t₂ + S := by
      rw [nonSmoothTippingTime_def]
      exact tippingTime_le_of_ge (add_nonneg ht₂_nn hS_nn) (by simpa using hge_K)
    have hε_bound : ε * (T + S) < δ := by
      have hTS_pos : 0 < T + S + 1 := by linarith
      calc ε * (T + S) < ε * (T + S + 1) := mul_lt_mul_of_pos_left (by linarith) hε_pos
        _ < ε₀ * (T + S + 1) := mul_lt_mul_of_pos_right hε.2 hTS_pos
        _ = δ := div_mul_cancel₀ δ hTS_pos.ne'
    have hε_t₂ : ε * (t₂ + S) ≤ (μ₀ - μ₁) + ε * (T + S) := by
      have h1 : ε * t₂ ≤ (μ₀ - μ₁) + ε * T := by
        calc ε * t₂ ≤ ε * (t₁ + T) := mul_le_mul_of_nonneg_left ht₂_le hε_pos.le
          _ = ε * t₁ + ε * T := mul_add _ _ _
          _ = (μ₀ - μ₁) + ε * T := by rw [mul_div_cancel₀ _ hε_pos.ne']
      linarith
    rw [nonSmoothTippingMu_def]
    have hmul : ε * nonSmoothTippingTime μ₀ ε A ω x₀ K ≤ ε * (t₂ + S) :=
      mul_le_mul_of_nonneg_left htp_le hε_pos.le
    have hμ₁_sub : μ₁ - δ = a := by dsimp only [μ₁, δ]; ring
    linarith
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (nonSmoothTippingMu_lt_cyclicFoldMu hA hω hε hx₀ hK).trans hb

/-! ### 3. Large-Frequency Averaging Estimate -/

/-- Averaging lag coefficient `M = c₀ * (π / 2)^(1 / 3)` where `c₀ = airyFirstZero`. -/
noncomputable def largeOmegaAveragingCoeff : ℝ :=
  airyFirstZero * (Real.pi / 2) ^ ((1 : ℝ) / 3)

theorem largeOmegaAveragingCoeff_def :
    largeOmegaAveragingCoeff = airyFirstZero * (Real.pi / 2) ^ ((1 : ℝ) / 3) := by rfl

/-- Strict positivity of `largeOmegaAveragingCoeff`. -/
theorem largeOmegaAveragingCoeff_pos : 0 < largeOmegaAveragingCoeff := by
  rw [largeOmegaAveragingCoeff_def]
  exact mul_pos airyFirstZero_pos (Real.rpow_pos_of_pos (half_pos Real.pi_pos) _)

/-- Large-frequency averaging approximation to the tipping threshold:
`μ_CF(A, ω) - M * (A * ε² / ω)^(1 / 3)`. -/
noncomputable def largeOmegaTippingApprox (A ω ε : ℝ) : ℝ :=
  cyclicFoldMu A ω - largeOmegaAveragingCoeff * (A * ε ^ 2 / ω) ^ ((1 : ℝ) / 3)

theorem largeOmegaTippingApprox_def (A ω : ℝ) :
    largeOmegaTippingApprox A ω =
      fun ε ↦ cyclicFoldMu A ω - largeOmegaAveragingCoeff * (A * ε ^ 2 / ω) ^ ((1 : ℝ) / 3) := by
  rfl

@[simp, grind =]
theorem largeOmegaTippingApprox_apply (A ω ε : ℝ) :
    largeOmegaTippingApprox A ω ε =
      cyclicFoldMu A ω - largeOmegaAveragingCoeff * (A * ε ^ 2 / ω) ^ ((1 : ℝ) / 3) := by
  rfl

/-- Leading-order large-frequency tipping approximation:
`4 * A / (π * ω) - M * (A * ε² / ω)^(1 / 3)`. -/
noncomputable def largeOmegaTippingLeading (A ω ε : ℝ) : ℝ :=
  4 * A / (Real.pi * ω) - largeOmegaAveragingCoeff * (A * ε ^ 2 / ω) ^ ((1 : ℝ) / 3)

theorem largeOmegaTippingLeading_def (A ε : ℝ) :
    (fun ω ↦ largeOmegaTippingLeading A ω ε) =
      fun ω ↦ 4 * A / (Real.pi * ω) -
        largeOmegaAveragingCoeff * (A * ε ^ 2 / ω) ^ ((1 : ℝ) / 3) := by
  rfl

@[simp, grind =]
theorem largeOmegaTippingLeading_apply (A ω ε : ℝ) :
    largeOmegaTippingLeading A ω ε =
      4 * A / (Real.pi * ω) - largeOmegaAveragingCoeff * (A * ε ^ 2 / ω) ^ ((1 : ℝ) / 3) := by
  rfl

/-- For `A > 0`, `ω > 0`, and `ε > 0`, the large-frequency averaging approximation lies strictly
below the cyclic fold value `cyclicFoldMu A ω`. -/
theorem largeOmegaTippingApprox_lt_cyclicFoldMu {A ω ε : ℝ}
    (hA : 0 < A) (hω : 0 < ω) (hε : 0 < ε) :
    largeOmegaTippingApprox A ω ε < cyclicFoldMu A ω := by
  rw [largeOmegaTippingApprox_apply]
  have hlag : 0 < largeOmegaAveragingCoeff * (A * ε ^ 2 / ω) ^ ((1 : ℝ) / 3) :=
    mul_pos largeOmegaAveragingCoeff_pos (Real.rpow_pos_of_pos (by positivity) _)
  linarith

/-- Derivative of `largeOmegaTippingApprox A ω` with respect to `ε > 0`. -/
theorem hasDerivAt_largeOmegaTippingApprox_eps {A ω ε : ℝ}
    (hA : 0 < A) (hω : 0 < ω) (hε : 0 < ε) :
    HasDerivAt (largeOmegaTippingApprox A ω)
      (-(2 / 3) * largeOmegaAveragingCoeff * (A / ω) ^ ((1 : ℝ) / 3) * ε ^ (-(1 : ℝ) / 3)) ε := by
  have heq : largeOmegaTippingApprox A ω =ᶠ[𝓝 ε]
      fun e ↦ cyclicFoldMu A ω -
        (largeOmegaAveragingCoeff * (A / ω) ^ ((1 : ℝ) / 3)) * e ^ ((2 : ℝ) / 3) := by
    filter_upwards [Ioi_mem_nhds hε] with e (he : 0 < e)
    rw [largeOmegaTippingApprox_apply]
    have hsplit : A * e ^ 2 / ω = (A / ω) * e ^ 2 := by ring
    rw [hsplit, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast e 2, ← Real.rpow_mul he.le]
    norm_num
    ring
  have hd_pow : HasDerivAt (fun e : ℝ ↦ e ^ ((2 : ℝ) / 3))
      (((2 : ℝ) / 3) * ε ^ ((2 : ℝ) / 3 - 1)) ε :=
    Real.hasDerivAt_rpow_const (Or.inl hε.ne')
  have hd : HasDerivAt
      (fun e : ℝ ↦ cyclicFoldMu A ω -
        (largeOmegaAveragingCoeff * (A / ω) ^ ((1 : ℝ) / 3)) * e ^ ((2 : ℝ) / 3))
      (-((largeOmegaAveragingCoeff * (A / ω) ^ ((1 : ℝ) / 3)) *
        (((2 : ℝ) / 3) * ε ^ ((2 : ℝ) / 3 - 1)))) ε := by
    simpa using (hd_pow.const_mul (largeOmegaAveragingCoeff * (A / ω) ^ ((1 : ℝ) / 3))).const_sub
      (cyclicFoldMu A ω)
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  have hexp : (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 := by norm_num
  rw [hexp]
  ring

/-- `largeOmegaTippingApprox A ω` is strictly decreasing on `(0, ∞)` for `A > 0` and `ω > 0`. -/
theorem strictAntiOn_largeOmegaTippingApprox_eps {A ω : ℝ} (hA : 0 < A) (hω : 0 < ω) :
    StrictAntiOn (largeOmegaTippingApprox A ω) (Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  rw [largeOmegaTippingApprox_apply, largeOmegaTippingApprox_apply]
  have h1 : A * ε₁ ^ 2 / ω < A * ε₂ ^ 2 / ω := by
    refine div_lt_div_of_pos_right ?_ hω
    exact mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith [mem_Ioi.mp hε₁]) hlt) hA
  have h2 : (A * ε₁ ^ 2 / ω) ^ ((1 : ℝ) / 3) < (A * ε₂ ^ 2 / ω) ^ ((1 : ℝ) / 3) :=
    Real.rpow_lt_rpow (by positivity) h1 (by norm_num)
  have h3 := mul_lt_mul_of_pos_left h2 largeOmegaAveragingCoeff_pos
  linarith

/-- As `ε → 0⁺`, `largeOmegaTippingApprox A ω ε` converges to `cyclicFoldMu A ω`. -/
theorem tendsto_largeOmegaTippingApprox_eps_zero (A ω : ℝ) :
    Tendsto (largeOmegaTippingApprox A ω) (𝓝[>] 0) (𝓝 (cyclicFoldMu A ω)) := by
  have hcont : Continuous (largeOmegaTippingApprox A ω) := by
    rw [largeOmegaTippingApprox_def]
    refine continuous_const.sub (continuous_const.mul ?_)
    have hinner : Continuous (fun ε : ℝ ↦ A * ε ^ 2 / ω) :=
      (continuous_const.mul (continuous_pow 2)).div_const ω
    exact hinner.rpow_const fun _ ↦ Or.inr (by norm_num)
  have h0 : largeOmegaTippingApprox A ω 0 = cyclicFoldMu A ω := by
    simp [largeOmegaTippingApprox_apply]
  exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [h0])

/-- Critical frequency `ω_crit` where the `ω`-derivative of `largeOmegaTippingLeading A · ε`
vanishes: below `ω_crit` the leading approximation decreases in `ω`, and above `ω_crit` it
increases in `ω`. -/
noncomputable def largeOmegaTippingCritOmega (A ε : ℝ) : ℝ :=
  (12 * A / (Real.pi * largeOmegaAveragingCoeff * (A * ε ^ 2) ^ ((1 : ℝ) / 3))) ^ ((3 : ℝ) / 2)

theorem largeOmegaTippingCritOmega_def (A : ℝ) :
    largeOmegaTippingCritOmega A =
      fun ε ↦ (12 * A /
        (Real.pi * largeOmegaAveragingCoeff * (A * ε ^ 2) ^ ((1 : ℝ) / 3))) ^ ((3 : ℝ) / 2) := by
  rfl

@[simp, grind =]
theorem largeOmegaTippingCritOmega_apply (A ε : ℝ) :
    largeOmegaTippingCritOmega A ε =
      (12 * A /
        (Real.pi * largeOmegaAveragingCoeff * (A * ε ^ 2) ^ ((1 : ℝ) / 3))) ^ ((3 : ℝ) / 2) := by
  rfl

/-- Strict positivity of `largeOmegaTippingCritOmega A ε` for `A > 0` and `ε > 0`. -/
theorem largeOmegaTippingCritOmega_pos {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    0 < largeOmegaTippingCritOmega A ε := by
  rw [largeOmegaTippingCritOmega_apply]
  have hden : 0 < Real.pi * largeOmegaAveragingCoeff * (A * ε ^ 2) ^ ((1 : ℝ) / 3) :=
    mul_pos (mul_pos Real.pi_pos largeOmegaAveragingCoeff_pos)
      (Real.rpow_pos_of_pos (by positivity) _)
  exact Real.rpow_pos_of_pos (div_pos (by positivity) hden) _

/-- Derivative of `largeOmegaTippingLeading A · ε` with respect to `ω > 0`. -/
theorem hasDerivAt_largeOmegaTippingLeading_omega {A ω ε : ℝ}
    (hA : 0 < A) (hω : 0 < ω) (hε : 0 < ε) :
    HasDerivAt (fun w ↦ largeOmegaTippingLeading A w ε)
      (-4 * A / (Real.pi * ω ^ 2) +
        (1 / 3) * largeOmegaAveragingCoeff * (A * ε ^ 2) ^ ((1 : ℝ) / 3) *
          ω ^ (-(4 : ℝ) / 3)) ω := by
  have heq : (fun w ↦ largeOmegaTippingLeading A w ε) =ᶠ[𝓝 ω]
      fun w ↦ (4 * A / Real.pi) * w⁻¹ -
        (largeOmegaAveragingCoeff * (A * ε ^ 2) ^ ((1 : ℝ) / 3)) * w ^ (-(1 : ℝ) / 3) := by
    filter_upwards [Ioi_mem_nhds hω] with w (hw : 0 < w)
    rw [largeOmegaTippingLeading_apply,
      Real.div_rpow (by positivity : 0 ≤ A * ε ^ 2) hw.le,
      div_eq_mul_inv (a := (A * ε ^ 2) ^ ((1 : ℝ) / 3)),
      ← Real.rpow_neg hw.le]
    have hneg : -((1 : ℝ) / 3) = -(1 : ℝ) / 3 := by ring
    rw [hneg]
    ring
  have hd1 : HasDerivAt (fun w : ℝ ↦ (4 * A / Real.pi) * w⁻¹)
      ((4 * A / Real.pi) * (-(ω ^ 2)⁻¹)) ω :=
    (hasDerivAt_inv hω.ne').const_mul (4 * A / Real.pi)
  have hd2 : HasDerivAt
      (fun w : ℝ ↦ (largeOmegaAveragingCoeff * (A * ε ^ 2) ^ ((1 : ℝ) / 3)) *
        w ^ (-(1 : ℝ) / 3))
      ((largeOmegaAveragingCoeff * (A * ε ^ 2) ^ ((1 : ℝ) / 3)) *
        ((-(1 : ℝ) / 3) * ω ^ (-(1 : ℝ) / 3 - 1))) ω :=
    (Real.hasDerivAt_rpow_const (Or.inl hω.ne')).const_mul _
  refine ((hd1.sub hd2).congr_of_eventuallyEq heq).congr_deriv ?_
  have hexp : -(1 : ℝ) / 3 - 1 = -(4 : ℝ) / 3 := by norm_num
  rw [hexp]
  field_simp [Real.pi_pos.ne', hω.ne']
  ring

private theorem deriv_largeOmegaTippingLeading_sign {A ω ε : ℝ}
    (hA : 0 < A) (hω : 0 < ω) (hε : 0 < ε) :
    let d := -4 * A / (Real.pi * ω ^ 2) +
      (1 / 3) * largeOmegaAveragingCoeff * (A * ε ^ 2) ^ ((1 : ℝ) / 3) * ω ^ (-(4 : ℝ) / 3)
    (ω < largeOmegaTippingCritOmega A ε → d < 0) ∧
      (largeOmegaTippingCritOmega A ε < ω → 0 < d) := by
  intro d
  set C := 12 * A / (Real.pi * largeOmegaAveragingCoeff * (A * ε ^ 2) ^ ((1 : ℝ) / 3))
  have hM : 0 < largeOmegaAveragingCoeff := largeOmegaAveragingCoeff_pos
  have hAe : 0 < (A * ε ^ 2) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by positivity) _
  have hden : 0 < Real.pi * largeOmegaAveragingCoeff * (A * ε ^ 2) ^ ((1 : ℝ) / 3) :=
    mul_pos (mul_pos Real.pi_pos hM) hAe
  have hC_pos : 0 < C := div_pos (by positivity) hden
  have hcrit_pow : (largeOmegaTippingCritOmega A ε) ^ ((2 : ℝ) / 3) = C := by
    rw [largeOmegaTippingCritOmega_apply, ← Real.rpow_mul hC_pos.le]
    norm_num
  have hpow_prod : ω ^ (2 : ℝ) * ω ^ (-(4 : ℝ) / 3) = ω ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hω]
    norm_num
  have hpow2 : ω ^ (2 : ℝ) = ω ^ (2 : ℕ) := Real.rpow_two ω
  have hfactor : (3 * Real.pi * ω ^ 2) * d =
      Real.pi * largeOmegaAveragingCoeff * (A * ε ^ 2) ^ ((1 : ℝ) / 3) *
        (ω ^ ((2 : ℝ) / 3) - C) := by
    dsimp only [d]
    have hmul1 : (3 * Real.pi * ω ^ 2) * (-4 * A / (Real.pi * ω ^ 2)) = -12 * A := by
      field_simp [Real.pi_pos.ne', hω.ne']
      ring
    have hmul2 : (3 * Real.pi * ω ^ 2) *
        ((1 / 3) * largeOmegaAveragingCoeff * (A * ε ^ 2) ^ ((1 : ℝ) / 3) *
          ω ^ (-(4 : ℝ) / 3)) =
        Real.pi * largeOmegaAveragingCoeff * (A * ε ^ 2) ^ ((1 : ℝ) / 3) *
          ω ^ ((2 : ℝ) / 3) := by
      have h1 : ω ^ (2 : ℕ) * ω ^ (-(4 : ℝ) / 3) = ω ^ ((2 : ℝ) / 3) := by
        rw [← hpow2, hpow_prod]
      calc (3 * Real.pi * ω ^ 2) *
            ((1 / 3) * largeOmegaAveragingCoeff * (A * ε ^ 2) ^ ((1 : ℝ) / 3) *
              ω ^ (-(4 : ℝ) / 3))
          = Real.pi * largeOmegaAveragingCoeff * (A * ε ^ 2) ^ ((1 : ℝ) / 3) *
              (ω ^ (2 : ℕ) * ω ^ (-(4 : ℝ) / 3)) := by ring
        _ = Real.pi * largeOmegaAveragingCoeff * (A * ε ^ 2) ^ ((1 : ℝ) / 3) *
              ω ^ ((2 : ℝ) / 3) := by rw [h1]
    have hmul3 : Real.pi * largeOmegaAveragingCoeff * (A * ε ^ 2) ^ ((1 : ℝ) / 3) * C =
        12 * A := by
      dsimp only [C]
      exact mul_div_cancel₀ _ hden.ne'
    rw [mul_add, hmul1, hmul2, mul_sub, hmul3]
    ring
  have hscale_pos : 0 < 3 * Real.pi * ω ^ 2 := by positivity
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hpow_lt : ω ^ ((2 : ℝ) / 3) < C := by
      rw [← hcrit_pow]
      exact Real.rpow_lt_rpow hω.le hlt (by norm_num)
    have hprod_neg : (3 * Real.pi * ω ^ 2) * d < 0 := by
      rw [hfactor]
      exact mul_neg_of_pos_of_neg hden (sub_neg.mpr hpow_lt)
    exact (mul_neg_iff.mp hprod_neg).resolve_right (fun h ↦ not_lt_of_gt hscale_pos h.1) |>.2
  · have hpow_gt : C < ω ^ ((2 : ℝ) / 3) := by
      rw [← hcrit_pow]
      exact Real.rpow_lt_rpow (largeOmegaTippingCritOmega_pos hA hε).le hgt (by norm_num)
    have hprod_pos : 0 < (3 * Real.pi * ω ^ 2) * d := by
      rw [hfactor]
      exact mul_pos hden (sub_pos.mpr hpow_gt)
    exact (mul_pos_iff.mp hprod_pos).resolve_right (fun h ↦ not_lt_of_gt hscale_pos h.1) |>.2

/-- Below `largeOmegaTippingCritOmega A ε`, the leading large-frequency tipping approximation is
strictly decreasing in `ω`. -/
theorem strictAntiOn_largeOmegaTippingLeading_omega {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    StrictAntiOn (fun ω ↦ largeOmegaTippingLeading A ω ε)
      (Ioo 0 (largeOmegaTippingCritOmega A ε)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (largeOmegaTippingCritOmega A ε)) ?_ ?_
  · intro ω hω
    exact (hasDerivAt_largeOmegaTippingLeading_omega hA hω.1 hε).continuousAt.continuousWithinAt
  · intro ω hω
    rw [interior_Ioo] at hω
    rw [(hasDerivAt_largeOmegaTippingLeading_omega hA hω.1 hε).deriv]
    exact (deriv_largeOmegaTippingLeading_sign hA hω.1 hε).1 hω.2

/-- Above `largeOmegaTippingCritOmega A ε`, the leading large-frequency tipping approximation is
strictly increasing in `ω`. -/
theorem strictMonoOn_largeOmegaTippingLeading_omega {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    StrictMonoOn (fun ω ↦ largeOmegaTippingLeading A ω ε)
      (Ioi (largeOmegaTippingCritOmega A ε)) := by
  have hcrit_pos : 0 < largeOmegaTippingCritOmega A ε := largeOmegaTippingCritOmega_pos hA hε
  refine strictMonoOn_of_deriv_pos (convex_Ioi (largeOmegaTippingCritOmega A ε)) ?_ ?_
  · intro ω hω
    exact (hasDerivAt_largeOmegaTippingLeading_omega hA (hcrit_pos.trans hω) hε).continuousAt
      |>.continuousWithinAt
  · intro ω hω
    rw [interior_Ioi] at hω
    have hω_pos : 0 < ω := hcrit_pos.trans hω
    rw [(hasDerivAt_largeOmegaTippingLeading_omega hA hω_pos hε).deriv]
    exact (deriv_largeOmegaTippingLeading_sign hA hω_pos hε).2 hω

/-! ### 4. Explicit Branch Solutions, Crossing Dichotomy, Continuous Dependence, and Lemma 5 -/

/-- Explicit general solution of the negative-branch linear ODE
`x' = -2 x - μ(t) + A cos(ω t)`. -/
noncomputable def driftNegSol (μ₀ ε A ω Cm t : ℝ) : ℝ :=
  Cm * Real.exp (-2 * t) - μ₀ / 2 + ε * t / 2 - ε / 4 +
    (A / (4 + ω ^ 2)) * (ω * Real.sin (ω * t) + 2 * Real.cos (ω * t))

theorem driftNegSol_def (μ₀ ε A ω Cm : ℝ) :
    driftNegSol μ₀ ε A ω Cm = fun t ↦
      Cm * Real.exp (-2 * t) - μ₀ / 2 + ε * t / 2 - ε / 4 +
        (A / (4 + ω ^ 2)) * (ω * Real.sin (ω * t) + 2 * Real.cos (ω * t)) := by
  rfl

@[simp, grind =]
theorem driftNegSol_apply (μ₀ ε A ω Cm t : ℝ) :
    driftNegSol μ₀ ε A ω Cm t =
      Cm * Real.exp (-2 * t) - μ₀ / 2 + ε * t / 2 - ε / 4 +
        (A / (4 + ω ^ 2)) * (ω * Real.sin (ω * t) + 2 * Real.cos (ω * t)) := by
  rfl

/-- Derivative of `driftNegSol`: it solves `x' = -2 x - (μ₀ - ε t) + A cos(ω t)` globally. -/
theorem hasDerivAt_driftNegSol (μ₀ ε A ω Cm t : ℝ) :
    HasDerivAt (driftNegSol μ₀ ε A ω Cm)
      (-2 * driftNegSol μ₀ ε A ω Cm t - driftParam μ₀ ε t + oscForcing A ω t) t := by
  have hd_exp : HasDerivAt (fun s ↦ Cm * Real.exp (-2 * s))
      (Cm * (Real.exp (-2 * t) * (-2))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    exact (Real.hasDerivAt_exp (-2 * t)).comp t h1 |>.const_mul Cm
  have hd_lin : HasDerivAt (fun s ↦ -μ₀ / 2 + ε * s / 2 - ε / 4) (ε / 2) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ε * s / 2) (ε / 2) t := by
      simpa using ((hasDerivAt_id t).const_mul ε).div_const 2
    simpa using (h1.const_add (-μ₀ / 2)).sub_const (ε / 4)
  have hd_sin : HasDerivAt (fun s ↦ ω * Real.sin (ω * s)) (ω * (Real.cos (ω * t) * ω)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    exact ((Real.hasDerivAt_sin (ω * t)).comp t h1).const_mul ω
  have hd_cos : HasDerivAt (fun s ↦ 2 * Real.cos (ω * s)) (2 * (-Real.sin (ω * t) * ω)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    exact ((Real.hasDerivAt_cos (ω * t)).comp t h1).const_mul 2
  have hd_trig : HasDerivAt
      (fun s ↦ (A / (4 + ω ^ 2)) * (ω * Real.sin (ω * s) + 2 * Real.cos (ω * s)))
      ((A / (4 + ω ^ 2)) * (ω * (Real.cos (ω * t) * ω) + 2 * (-Real.sin (ω * t) * ω))) t :=
    (hd_sin.add hd_cos).const_mul (A / (4 + ω ^ 2))
  have hd_sum : HasDerivAt (driftNegSol μ₀ ε A ω Cm)
      (Cm * (Real.exp (-2 * t) * (-2)) + ε / 2 +
        (A / (4 + ω ^ 2)) * (ω * (Real.cos (ω * t) * ω) + 2 * (-Real.sin (ω * t) * ω))) t := by
    have hcomb := (hd_exp.add hd_lin).add hd_trig
    exact hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      dsimp only [Pi.add_apply]; simp only [driftNegSol_apply]; ring)
  refine hd_sum.congr_deriv ?_
  have hden : (4 + ω ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [driftNegSol_apply, driftParam_apply, oscForcing_apply]
  field_simp [hden]
  ring

/-- Whenever `driftNegSol` matches `nonSmoothSol` at `t₀` and remains nonpositive on `[t₀, T]`,
it agrees with `nonSmoothSol` throughout `[t₀, T]`. -/
theorem eqOn_nonSmoothSol_driftNegSol {μ₀ ε A ω x₀ Cm t₀ T : ℝ}
    (hinit : nonSmoothSol μ₀ ε A ω x₀ t₀ = driftNegSol μ₀ ε A ω Cm t₀)
    (hnonpos : ∀ t ∈ Icc t₀ T, driftNegSol μ₀ ε A ω Cm t ≤ 0) :
    EqOn (nonSmoothSol μ₀ ε A ω x₀) (driftNegSol μ₀ ε A ω Cm) (Icc t₀ T) := by
  intro t ht
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun s ↦ nonSmoothSol μ₀ ε A ω x₀ s - driftNegSol μ₀ ε A ω Cm s)
    (f' := fun s ↦ nonSmoothVF (driftParam μ₀ ε) (oscForcing A ω) s
      (nonSmoothSol μ₀ ε A ω x₀ s) -
      (-2 * driftNegSol μ₀ ε A ω Cm s - driftParam μ₀ ε s + oscForcing A ω s))
    (a := t₀) (b := T) (t₀ := t₀) (δ := 0) (K := 2) (ε := 0)
    ⟨le_rfl, ht.1.trans ht.2⟩
    ((continuous_nonSmoothSol μ₀ ε A ω x₀).sub
      (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_driftNegSol μ₀ ε A ω Cm s).continuousAt) |>.continuousOn)
    (fun s _ ↦ (hasDerivAt_nonSmoothSol μ₀ ε A ω x₀ s).sub (hasDerivAt_driftNegSol μ₀ ε A ω Cm s))
    (by simp [hinit])
    (fun s hs ↦ by
      have hneg : 2 * |driftNegSol μ₀ ε A ω Cm s| = -2 * driftNegSol μ₀ ε A ω Cm s := by
        rw [abs_of_nonpos (hnonpos s ⟨hs.1.le, hs.2.le⟩)]; ring
      have hsub : nonSmoothVF (driftParam μ₀ ε) (oscForcing A ω) s
          (nonSmoothSol μ₀ ε A ω x₀ s) -
          (-2 * driftNegSol μ₀ ε A ω Cm s - driftParam μ₀ ε s + oscForcing A ω s) =
          nonSmoothVF (driftParam μ₀ ε) (oscForcing A ω) s (nonSmoothSol μ₀ ε A ω x₀ s) -
            nonSmoothVF (driftParam μ₀ ε) (oscForcing A ω) s (driftNegSol μ₀ ε A ω Cm s) := by
        simp only [nonSmoothVF_apply, hneg]
      rw [hsub]
      simpa only [add_zero] using
        norm_nonSmoothVF_sub_le (driftParam μ₀ ε) (oscForcing A ω) s _ _)
    t ht
  rw [gronwallBound_ε0, zero_mul, Real.norm_eq_abs] at hgr
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hgr)

/-- Exponential stability of the negative branch: any two `driftNegSol` trajectories converge to
one another exponentially fast as `t → +∞`. -/
theorem driftNegSol_sub_tendsto_zero (μ₀ ε A ω Cm₁ Cm₂ : ℝ) :
    Tendsto (fun t ↦ driftNegSol μ₀ ε A ω Cm₁ t - driftNegSol μ₀ ε A ω Cm₂ t) atTop (𝓝 0) := by
  have heq : (fun t ↦ driftNegSol μ₀ ε A ω Cm₁ t - driftNegSol μ₀ ε A ω Cm₂ t) =
      fun t ↦ (Cm₁ - Cm₂) * Real.exp (-2 * t) := by
    funext t
    simp only [driftNegSol_apply]
    ring
  rw [heq]
  have hlin : Tendsto (fun t : ℝ ↦ -2 * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  simpa using hexp.const_mul (Cm₁ - Cm₂)

/-- Particular solution `x_P(t)` of the positive-branch linear ODE
`x' = 2 x - μ(t) + A cos(ω t)`. -/
noncomputable def particularPosSol (μ₀ ε A ω t : ℝ) : ℝ :=
  driftParam μ₀ ε t / 2 - ε / 4 +
    (A / (4 + ω ^ 2)) * (ω * Real.sin (ω * t) - 2 * Real.cos (ω * t))

theorem particularPosSol_def (μ₀ ε A ω : ℝ) :
    particularPosSol μ₀ ε A ω = fun t ↦
      driftParam μ₀ ε t / 2 - ε / 4 +
        (A / (4 + ω ^ 2)) * (ω * Real.sin (ω * t) - 2 * Real.cos (ω * t)) := by
  rfl

@[simp, grind =]
theorem particularPosSol_apply (μ₀ ε A ω t : ℝ) :
    particularPosSol μ₀ ε A ω t =
      driftParam μ₀ ε t / 2 - ε / 4 +
        (A / (4 + ω ^ 2)) * (ω * Real.sin (ω * t) - 2 * Real.cos (ω * t)) := by
  rfl

/-- Derivative of `particularPosSol`: it solves `x' = 2 x - (μ₀ - ε t) + A cos(ω t)` globally. -/
theorem hasDerivAt_particularPosSol (μ₀ ε A ω t : ℝ) :
    HasDerivAt (particularPosSol μ₀ ε A ω)
      (2 * particularPosSol μ₀ ε A ω t - driftParam μ₀ ε t + oscForcing A ω t) t := by
  have hd_lin : HasDerivAt (fun s ↦ driftParam μ₀ ε s / 2 - ε / 4) (-ε / 2) t :=
    ((hasDerivAt_driftParam μ₀ ε t).div_const 2).sub_const (ε / 4)
  have hd_sin : HasDerivAt (fun s ↦ ω * Real.sin (ω * s)) (ω * (Real.cos (ω * t) * ω)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    exact ((Real.hasDerivAt_sin (ω * t)).comp t h1).const_mul ω
  have hd_cos : HasDerivAt (fun s ↦ 2 * Real.cos (ω * s)) (2 * (-Real.sin (ω * t) * ω)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    exact ((Real.hasDerivAt_cos (ω * t)).comp t h1).const_mul 2
  have hd_trig : HasDerivAt
      (fun s ↦ (A / (4 + ω ^ 2)) * (ω * Real.sin (ω * s) - 2 * Real.cos (ω * s)))
      ((A / (4 + ω ^ 2)) * (ω * (Real.cos (ω * t) * ω) - 2 * (-Real.sin (ω * t) * ω))) t :=
    (hd_sin.sub hd_cos).const_mul (A / (4 + ω ^ 2))
  have hd_sum : HasDerivAt (particularPosSol μ₀ ε A ω)
      (-ε / 2 + (A / (4 + ω ^ 2)) *
        (ω * (Real.cos (ω * t) * ω) - 2 * (-Real.sin (ω * t) * ω))) t :=
    (hd_lin.add hd_trig).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine hd_sum.congr_deriv ?_
  have hden : (4 + ω ^ 2 : ℝ) ≠ 0 := by positivity
  simp only [particularPosSol_apply, driftParam_apply, oscForcing_apply]
  field_simp [hden]
  ring

/-- Envelope upper bound for `particularPosSol` when `0 ≤ A`. -/
theorem particularPosSol_le {A : ℝ} (hA : 0 ≤ A) (μ₀ ε ω t : ℝ) :
    particularPosSol μ₀ ε A ω t ≤
      μ₀ / 2 + A / (2 * Real.sqrt (1 + ω ^ 2 / 4)) - ε * t / 2 - ε / 4 := by
  rw [particularPosSol_apply, driftParam_apply]
  have hcs : (ω * Real.sin (ω * t) - 2 * Real.cos (ω * t)) ^ 2 ≤ 4 + ω ^ 2 := by
    have hsc : Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2 = 1 := Real.sin_sq_add_cos_sq (ω * t)
    have hid : (ω * Real.sin (ω * t) - 2 * Real.cos (ω * t)) ^ 2 +
        (2 * Real.sin (ω * t) + ω * Real.cos (ω * t)) ^ 2 =
        (4 + ω ^ 2) * (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2) := by ring
    rw [hsc, mul_one] at hid
    nlinarith [sq_nonneg (2 * Real.sin (ω * t) + ω * Real.cos (ω * t))]
  have htrig_le : ω * Real.sin (ω * t) - 2 * Real.cos (ω * t) ≤ Real.sqrt (4 + ω ^ 2) := by
    calc ω * Real.sin (ω * t) - 2 * Real.cos (ω * t)
        ≤ |ω * Real.sin (ω * t) - 2 * Real.cos (ω * t)| := le_abs_self _
      _ = Real.sqrt ((ω * Real.sin (ω * t) - 2 * Real.cos (ω * t)) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (4 + ω ^ 2) := Real.sqrt_le_sqrt hcs
  have hsqrt_eq : Real.sqrt (4 + ω ^ 2) = 2 * Real.sqrt (1 + ω ^ 2 / 4) := by
    have h1 : (4 + ω ^ 2 : ℝ) = 2 ^ 2 * (1 + ω ^ 2 / 4) := by ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsqrt_pos : 0 < Real.sqrt (4 + ω ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (4 + ω ^ 2) * Real.sqrt (4 + ω ^ 2) = 4 + ω ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  have hterm : (A / (4 + ω ^ 2)) * (ω * Real.sin (ω * t) - 2 * Real.cos (ω * t)) ≤
      A / (2 * Real.sqrt (1 + ω ^ 2 / 4)) := by
    calc (A / (4 + ω ^ 2)) * (ω * Real.sin (ω * t) - 2 * Real.cos (ω * t))
        ≤ (A / (4 + ω ^ 2)) * Real.sqrt (4 + ω ^ 2) :=
          mul_le_mul_of_nonneg_left htrig_le (div_nonneg hA (by positivity))
      _ = A / Real.sqrt (4 + ω ^ 2) := by
          rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) hsqrt_pos.ne']
          linear_combination A * hsq
      _ = A / (2 * Real.sqrt (1 + ω ^ 2 / 4)) := by rw [hsqrt_eq]
  linarith

/-- For `ε > 0`, the particular positive-branch solution diverges to `-∞` as `t → +∞`. -/
theorem tendsto_particularPosSol_atBot (μ₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (A ω : ℝ) :
    Tendsto (particularPosSol μ₀ ε A ω) atTop atBot := by
  have hbound : ∀ t : ℝ, particularPosSol μ₀ ε A ω t ≤
      μ₀ / 2 + |A| / (2 * Real.sqrt (1 + ω ^ 2 / 4)) - ε / 4 + (-(ε / 2)) * t := by
    intro t
    rw [particularPosSol_apply, driftParam_apply]
    have hcs : |ω * Real.sin (ω * t) - 2 * Real.cos (ω * t)| ≤ Real.sqrt (4 + ω ^ 2) := by
      have hsc : Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2 = 1 := Real.sin_sq_add_cos_sq (ω * t)
      have hid : (ω * Real.sin (ω * t) - 2 * Real.cos (ω * t)) ^ 2 +
          (2 * Real.sin (ω * t) + ω * Real.cos (ω * t)) ^ 2 =
          (4 + ω ^ 2) * (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2) := by ring
      rw [hsc, mul_one] at hid
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt
        (by nlinarith [sq_nonneg (2 * Real.sin (ω * t) + ω * Real.cos (ω * t))])
    have hsqrt_eq : Real.sqrt (4 + ω ^ 2) = 2 * Real.sqrt (1 + ω ^ 2 / 4) := by
      have h2 : (4 + ω ^ 2 : ℝ) = 2 ^ 2 * (1 + ω ^ 2 / 4) := by ring
      rw [h2, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsqrt_pos : 0 < Real.sqrt (4 + ω ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt (4 + ω ^ 2) * Real.sqrt (4 + ω ^ 2) = 4 + ω ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    have hterm : (A / (4 + ω ^ 2)) * (ω * Real.sin (ω * t) - 2 * Real.cos (ω * t)) ≤
        |A| / (2 * Real.sqrt (1 + ω ^ 2 / 4)) := by
      calc (A / (4 + ω ^ 2)) * (ω * Real.sin (ω * t) - 2 * Real.cos (ω * t))
          ≤ |(A / (4 + ω ^ 2)) * (ω * Real.sin (ω * t) - 2 * Real.cos (ω * t))| := le_abs_self _
        _ = (|A| / (4 + ω ^ 2)) * |ω * Real.sin (ω * t) - 2 * Real.cos (ω * t)| := by
            rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 + ω ^ 2)]
        _ ≤ (|A| / (4 + ω ^ 2)) * Real.sqrt (4 + ω ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (div_nonneg (abs_nonneg A) (by positivity))
        _ = |A| / Real.sqrt (4 + ω ^ 2) := by
            rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) hsqrt_pos.ne']
            linear_combination |A| * hsq
        _ = |A| / (2 * Real.sqrt (1 + ω ^ 2 / 4)) := by rw [hsqrt_eq]
    linarith
  have hlin : Tendsto
      (fun t : ℝ ↦ μ₀ / 2 + |A| / (2 * Real.sqrt (1 + ω ^ 2 / 4)) - ε / 4 + (-(ε / 2)) * t)
      atTop atBot :=
    tendsto_atBot_add_const_left _ _
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hε)) tendsto_id)
  exact tendsto_atBot_mono hbound hlin

/-- Explicit general solution of the positive-branch linear ODE `x' = 2 x - μ(t) + A cos(ω t)`. -/
noncomputable def driftPosSol (μ₀ ε A ω Cp t : ℝ) : ℝ :=
  particularPosSol μ₀ ε A ω t + Cp * Real.exp (2 * t)

theorem driftPosSol_def (μ₀ ε A ω Cp : ℝ) :
    driftPosSol μ₀ ε A ω Cp = fun t ↦ particularPosSol μ₀ ε A ω t + Cp * Real.exp (2 * t) := by
  rfl

@[simp, grind =]
theorem driftPosSol_apply (μ₀ ε A ω Cp t : ℝ) :
    driftPosSol μ₀ ε A ω Cp t = particularPosSol μ₀ ε A ω t + Cp * Real.exp (2 * t) := by
  rfl

/-- Derivative of `driftPosSol`: it solves `x' = 2 x - (μ₀ - ε t) + A cos(ω t)` globally. -/
theorem hasDerivAt_driftPosSol (μ₀ ε A ω Cp t : ℝ) :
    HasDerivAt (driftPosSol μ₀ ε A ω Cp)
      (2 * driftPosSol μ₀ ε A ω Cp t - driftParam μ₀ ε t + oscForcing A ω t) t := by
  have hd_exp : HasDerivAt (fun s ↦ Cp * Real.exp (2 * s)) (Cp * (Real.exp (2 * t) * 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    exact ((Real.hasDerivAt_exp (2 * t)).comp t h1).const_mul Cp
  have hd := (hasDerivAt_particularPosSol μ₀ ε A ω t).add hd_exp
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [driftPosSol_apply]
  ring

/-- Whenever `driftPosSol` matches `nonSmoothSol` at `t₀` and remains nonnegative on `[t₀, T]`,
it agrees with `nonSmoothSol` throughout `[t₀, T]`. -/
theorem eqOn_nonSmoothSol_driftPosSol {μ₀ ε A ω x₀ Cp t₀ T : ℝ}
    (hinit : nonSmoothSol μ₀ ε A ω x₀ t₀ = driftPosSol μ₀ ε A ω Cp t₀)
    (hnonneg : ∀ t ∈ Icc t₀ T, 0 ≤ driftPosSol μ₀ ε A ω Cp t) :
    EqOn (nonSmoothSol μ₀ ε A ω x₀) (driftPosSol μ₀ ε A ω Cp) (Icc t₀ T) := by
  intro t ht
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := fun s ↦ nonSmoothSol μ₀ ε A ω x₀ s - driftPosSol μ₀ ε A ω Cp s)
    (f' := fun s ↦ nonSmoothVF (driftParam μ₀ ε) (oscForcing A ω) s
      (nonSmoothSol μ₀ ε A ω x₀ s) -
      (2 * driftPosSol μ₀ ε A ω Cp s - driftParam μ₀ ε s + oscForcing A ω s))
    (a := t₀) (b := T) (t₀ := t₀) (δ := 0) (K := 2) (ε := 0)
    ⟨le_rfl, ht.1.trans ht.2⟩
    ((continuous_nonSmoothSol μ₀ ε A ω x₀).sub
      (continuous_iff_continuousAt.mpr fun s ↦
        (hasDerivAt_driftPosSol μ₀ ε A ω Cp s).continuousAt) |>.continuousOn)
    (fun s _ ↦ (hasDerivAt_nonSmoothSol μ₀ ε A ω x₀ s).sub (hasDerivAt_driftPosSol μ₀ ε A ω Cp s))
    (by simp [hinit])
    (fun s hs ↦ by
      have hpos : 2 * |driftPosSol μ₀ ε A ω Cp s| = 2 * driftPosSol μ₀ ε A ω Cp s := by
        rw [abs_of_nonneg (hnonneg s ⟨hs.1.le, hs.2.le⟩)]
      have hsub : nonSmoothVF (driftParam μ₀ ε) (oscForcing A ω) s
          (nonSmoothSol μ₀ ε A ω x₀ s) -
          (2 * driftPosSol μ₀ ε A ω Cp s - driftParam μ₀ ε s + oscForcing A ω s) =
          nonSmoothVF (driftParam μ₀ ε) (oscForcing A ω) s (nonSmoothSol μ₀ ε A ω x₀ s) -
            nonSmoothVF (driftParam μ₀ ε) (oscForcing A ω) s (driftPosSol μ₀ ε A ω Cp s) := by
        simp only [nonSmoothVF_apply, hpos]
      rw [hsub]
      simpa only [add_zero] using
        norm_nonSmoothVF_sub_le (driftParam μ₀ ε) (oscForcing A ω) s _ _)
    t ht
  rw [gronwallBound_ε0, zero_mul, Real.norm_eq_abs] at hgr
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hgr)

/-- Exact formula for the unstable coefficient `Cp` at a zero crossing `tStar`. -/
theorem driftPosSol_crossing_coeff_eq {μ₀ ε A ω Cp tStar : ℝ}
    (hcross : driftPosSol μ₀ ε A ω Cp tStar = 0) :
    Cp = -particularPosSol μ₀ ε A ω tStar * Real.exp (-2 * tStar) := by
  rw [driftPosSol_apply] at hcross
  have h1 : Cp * Real.exp (2 * tStar) = -particularPosSol μ₀ ε A ω tStar := by linarith
  have hexp : Real.exp (2 * tStar) * Real.exp (-2 * tStar) = 1 := by
    rw [← Real.exp_add]
    norm_num
  calc Cp = Cp * (Real.exp (2 * tStar) * Real.exp (-2 * tStar)) := by rw [hexp, mul_one]
    _ = (Cp * Real.exp (2 * tStar)) * Real.exp (-2 * tStar) := by ring
    _ = -particularPosSol μ₀ ε A ω tStar * Real.exp (-2 * tStar) := by rw [h1]

/-- At a zero crossing `driftPosSol ... tStar = 0`, `Cp > 0` if and only if
`particularPosSol ... tStar < 0`. -/
theorem driftPosSol_crossing_coeff_pos_iff {μ₀ ε A ω Cp tStar : ℝ}
    (hcross : driftPosSol μ₀ ε A ω Cp tStar = 0) :
    0 < Cp ↔ particularPosSol μ₀ ε A ω tStar < 0 := by
  rw [driftPosSol_crossing_coeff_eq hcross]
  have hexp : 0 < Real.exp (-2 * tStar) := Real.exp_pos _
  constructor
  · intro h
    have hneg : 0 < -particularPosSol μ₀ ε A ω tStar := by
      nlinarith [mul_pos_iff.mp h]
    linarith
  · intro h
    exact mul_pos (neg_pos.mpr h) hexp

/-- At a zero crossing `driftPosSol ... tStar = 0`, `Cp < 0` if and only if
`0 < particularPosSol ... tStar`. -/
theorem driftPosSol_crossing_coeff_neg_iff {μ₀ ε A ω Cp tStar : ℝ}
    (hcross : driftPosSol μ₀ ε A ω Cp tStar = 0) :
    Cp < 0 ↔ 0 < particularPosSol μ₀ ε A ω tStar := by
  rw [driftPosSol_crossing_coeff_eq hcross]
  have hexp : 0 < Real.exp (-2 * tStar) := Real.exp_pos _
  constructor
  · intro h
    have hneg : -particularPosSol μ₀ ε A ω tStar < 0 := by
      rcases mul_neg_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd h2 (not_lt_of_gt hexp)
      · exact h1
    linarith
  · intro h
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos h) hexp

/-! ### 5. Continuous Dependence on `(ω, ε)` -/

/-- Grönwall stability of `smoothedSol` with respect to `(ε, ω)` on any bounded interval
`|t| ≤ T`. -/
theorem dist_smoothedSol_params_le (α μ₀ ε₁ ε₂ A ω₁ ω₂ x₀ : ℝ) {T t : ℝ} (ht : |t| ≤ T) :
    |smoothedSol α μ₀ ε₁ A ω₁ x₀ t - smoothedSol α μ₀ ε₂ A ω₂ x₀ t| ≤
      ((|ε₁ - ε₂| * T + |A| * T * |ω₁ - ω₂|) / 2) * (Real.exp (2 * |t|) - 1) := by
  let s₁ := smoothedSol α μ₀ ε₁ A ω₁ x₀
  let s₂ := smoothedSol α μ₀ ε₂ A ω₂ x₀
  set M := |ε₁ - ε₂| * T + |A| * T * |ω₁ - ω₂|
  have hT_nn : 0 ≤ T := (abs_nonneg t).trans ht
  have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := fun s ↦ s₁ s - s₂ s)
    (f' := fun s ↦ smoothedVF α (driftParam μ₀ ε₁) (oscForcing A ω₁) s (s₁ s) -
      smoothedVF α (driftParam μ₀ ε₂) (oscForcing A ω₂) s (s₂ s))
    (a := min 0 t) (b := max 0 t) (t₀ := 0) (δ := 0) (K := 2) (ε := M)
    ⟨min_le_left _ _, le_max_left _ _⟩
    ((continuous_smoothedSol α μ₀ ε₁ A ω₁ x₀).sub
      (continuous_smoothedSol α μ₀ ε₂ A ω₂ x₀)).continuousOn
    (fun s _ ↦ (hasDerivAt_smoothedSol α μ₀ ε₁ A ω₁ x₀ s).sub
      (hasDerivAt_smoothedSol α μ₀ ε₂ A ω₂ x₀ s))
    (by simp [s₁, s₂])
    (fun s hs ↦ by
      have hs_abs : |s| ≤ T := by
        rw [abs_le]
        have hlo : -|t| ≤ s := by
          rcases le_or_gt 0 t with h | h
          · linarith [hs.1, min_eq_left h, abs_of_nonneg h]
          · linarith [hs.1, min_eq_right h.le, abs_of_neg h]
        have hhi : s ≤ |t| := by
          rcases le_or_gt 0 t with h | h
          · linarith [hs.2, max_eq_right h, abs_of_nonneg h]
          · linarith [hs.2, max_eq_left h.le, abs_of_neg h]
        exact ⟨by linarith, by linarith⟩
      have hvf : smoothedVF α (driftParam μ₀ ε₁) (oscForcing A ω₁) s (s₁ s) -
          smoothedVF α (driftParam μ₀ ε₂) (oscForcing A ω₂) s (s₂ s) =
          (smoothedNonlin α (s₁ s) - smoothedNonlin α (s₂ s)) +
            ((ε₁ - ε₂) * s + A * (Real.cos (ω₁ * s) - Real.cos (ω₂ * s))) := by
        simp only [smoothedVF_apply, driftParam_apply, oscForcing_apply]
        ring
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hvf]
      have hcos : |Real.cos (ω₁ * s) - Real.cos (ω₂ * s)| ≤ |ω₁ - ω₂| * |s| := by
        have hlip := Real.abs_cos_sub_cos_le (ω₁ * s) (ω₂ * s)
        simpa [← sub_mul, abs_mul] using hlip
      have hpert : |(ε₁ - ε₂) * s + A * (Real.cos (ω₁ * s) - Real.cos (ω₂ * s))| ≤ M := by
        calc |(ε₁ - ε₂) * s + A * (Real.cos (ω₁ * s) - Real.cos (ω₂ * s))|
            ≤ |(ε₁ - ε₂) * s| + |A * (Real.cos (ω₁ * s) - Real.cos (ω₂ * s))| := abs_add_le _ _
          _ = |ε₁ - ε₂| * |s| + |A| * |Real.cos (ω₁ * s) - Real.cos (ω₂ * s)| := by
              rw [abs_mul, abs_mul]
          _ ≤ |ε₁ - ε₂| * T + |A| * (|ω₁ - ω₂| * T) := by
              gcongr
              exact hcos.trans (mul_le_mul_of_nonneg_left hs_abs (abs_nonneg _))
          _ = M := by dsimp only [M]; ring
      exact (abs_add_le _ _).trans (add_le_add (abs_smoothedNonlin_sub_le α (s₁ s) (s₂ s)) hpert))
    t ⟨min_le_right _ _, le_max_right _ _⟩
  rw [Real.norm_eq_abs, gronwallBound_of_K_ne_0 (by norm_num : (2 : ℝ) ≠ 0), sub_zero] at hgr
  simpa only [zero_mul, zero_add] using hgr

/-- Joint continuity of `smoothedSol` in the parameters `(ω, ε)`. -/
theorem continuous_smoothedSol_omega_eps (α μ₀ A x₀ t : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ smoothedSol α μ₀ p.2 A p.1 x₀ t) := by
  rw [continuous_iff_continuousAt]
  intro ⟨ω₀, ε₀⟩
  rw [Metric.continuousAt_iff]
  intro η hη
  set C := (1 + |A|) * |t| * Real.exp (2 * |t|) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨η / C, div_pos hη hC_pos, fun {p} hp ↦ ?_⟩
  rw [Real.dist_eq]
  have hp1 : |p.1 - ω₀| < η / C := by
    have h := (Prod.dist_eq (x := p) (y := (ω₀, ε₀))).symm ▸ hp
    exact (le_max_left _ _).trans_lt h
  have hp2 : |p.2 - ε₀| < η / C := by
    have h := (Prod.dist_eq (x := p) (y := (ω₀, ε₀))).symm ▸ hp
    exact (le_max_right _ _).trans_lt h
  have hgr := dist_smoothedSol_params_le α μ₀ p.2 ε₀ A p.1 ω₀ x₀ (T := |t|) le_rfl
  have hexp_le : Real.exp (2 * |t|) - 1 ≤ Real.exp (2 * |t|) := by linarith
  have hexp_nn : 0 ≤ Real.exp (2 * |t|) - 1 := by
    linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * |t|)]
  have hM : (|p.2 - ε₀| * |t| + |A| * |t| * |p.1 - ω₀|) / 2 ≤
      (1 + |A|) * |t| * (η / C) := by
    have h1 : |p.2 - ε₀| * |t| ≤ (η / C) * |t| := mul_le_mul_of_nonneg_right hp2.le (abs_nonneg t)
    have h2 : |A| * |t| * |p.1 - ω₀| ≤ |A| * |t| * (η / C) :=
      mul_le_mul_of_nonneg_left hp1.le (by positivity)
    have hsum : |p.2 - ε₀| * |t| + |A| * |t| * |p.1 - ω₀| ≤ (1 + |A|) * |t| * (η / C) := by
      linarith [show (1 + |A|) * |t| * (η / C) = (η / C) * |t| + |A| * |t| * (η / C) by ring]
    have hnn : 0 ≤ (1 + |A|) * |t| * (η / C) := by positivity
    linarith
  calc |smoothedSol α μ₀ p.2 A p.1 x₀ t - smoothedSol α μ₀ ε₀ A ω₀ x₀ t|
      ≤ ((|p.2 - ε₀| * |t| + |A| * |t| * |p.1 - ω₀|) / 2) * (Real.exp (2 * |t|) - 1) := hgr
    _ ≤ ((1 + |A|) * |t| * (η / C)) * Real.exp (2 * |t|) := by
        exact mul_le_mul hM hexp_le hexp_nn (by positivity)
    _ = ((1 + |A|) * |t| * Real.exp (2 * |t|)) * (η / C) := by ring
    _ < C * (η / C) := mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) (div_pos hη hC_pos)
    _ = η := mul_div_cancel₀ η hC_pos.ne'

/-- Joint continuity of `nonSmoothSol` in the parameters `(ω, ε)`. -/
theorem continuous_nonSmoothSol_omega_eps (μ₀ A x₀ t : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ nonSmoothSol μ₀ p.2 A p.1 x₀ t) := by
  simpa only [← smoothedSol_zero_alpha] using continuous_smoothedSol_omega_eps 0 μ₀ A x₀ t

/-- Continuity of `nonSmoothTippingTime` in `(ω, ε)` at any point `(ω₀, ε₀)` with `ε₀ > 0`,
`x₀ < K`, and positive crossing velocity `deriv (nonSmoothSol ...) t_TP > 0`. -/
theorem continuousAt_nonSmoothTippingTime_omega_eps {μ₀ ε₀ A ω₀ x₀ K : ℝ}
    (hε₀ : 0 < ε₀) (hx₀ : x₀ < K)
    (hd_pos : 0 < deriv (nonSmoothSol μ₀ ε₀ A ω₀ x₀) (nonSmoothTippingTime μ₀ ε₀ A ω₀ x₀ K)) :
    ContinuousAt (fun p : ℝ × ℝ ↦ nonSmoothTippingTime μ₀ p.2 A p.1 x₀ K) (ω₀, ε₀) := by
  set t₀ := nonSmoothTippingTime μ₀ ε₀ A ω₀ x₀ K
  have ht₀_pos : 0 < t₀ := by
    dsimp only [t₀]
    rw [nonSmoothTippingTime_def]
    exact tippingTime_pos le_rfl hε₀ hx₀
  rw [Metric.continuousAt_iff]
  intro η hη
  let r := min (t₀ / 2) (η / 2)
  have hr : 0 < r := lt_min (half_pos ht₀_pos) (half_pos hη)
  have hsol_t₀ : nonSmoothSol μ₀ ε₀ A ω₀ x₀ t₀ = K := by
    dsimp only [t₀]
    rw [nonSmoothTippingTime_def, ← smoothedSol_zero_alpha]
    exact smoothedSol_tippingTime le_rfl hε₀ hx₀.le
  have hder : HasDerivAt (nonSmoothSol μ₀ ε₀ A ω₀ x₀)
      (deriv (nonSmoothSol μ₀ ε₀ A ω₀ x₀) t₀) t₀ := by
    rw [deriv_nonSmoothSol]
    exact hasDerivAt_nonSmoothSol μ₀ ε₀ A ω₀ x₀ t₀
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hder).mono_left
    (nhdsWithin_mono (s := Ioi t₀) t₀ fun _ hs ↦ (Set.mem_Ioi.mp hs).ne')
  obtain ⟨s_hi, hs_slope, hs_gt⟩ := ((hslope.eventually (lt_mem_nhds hd_pos)).and
    (Ioo_mem_nhdsGT (lt_add_of_pos_right t₀ hr))).frequently.exists
  have hs_hi_gtK : K < nonSmoothSol μ₀ ε₀ A ω₀ x₀ s_hi := by
    rw [slope_def_field, hsol_t₀, lt_div_iff₀ (sub_pos.mpr hs_gt.1)] at hs_slope
    nlinarith [hs_gt.1]
  have hs_hi_pos : 0 < s_hi := ht₀_pos.trans hs_gt.1
  let s_lo := t₀ - r
  have hs_lo_nn : 0 ≤ s_lo := by linarith [min_le_left (t₀ / 2) (η / 2)]
  obtain ⟨s_max, hs_max_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hs_lo_nn⟩
    (continuous_nonSmoothSol μ₀ ε₀ A ω₀ x₀).continuousOn
  have hm_ltK : nonSmoothSol μ₀ ε₀ A ω₀ x₀ s_max < K := by
    simpa only [smoothedSol_zero_alpha] using
      smoothedSol_lt_of_lt_tippingTime (α := 0) hs_max_mem.1 (by
        rw [← nonSmoothTippingTime_def]
        linarith [hs_max_mem.2])
  let gap := min (K - nonSmoothSol μ₀ ε₀ A ω₀ x₀ s_max) (nonSmoothSol μ₀ ε₀ A ω₀ x₀ s_hi - K)
  have hgap : 0 < gap := lt_min (sub_pos.mpr hm_ltK) (sub_pos.mpr hs_hi_gtK)
  set C := (1 + |A|) * s_hi * Real.exp (2 * s_hi) + 1
  have hC_pos : 0 < C := by positivity
  let δ := min (ε₀ / 2) (gap / C)
  have hδ_pos : 0 < δ := lt_min (half_pos hε₀) (div_pos hgap hC_pos)
  refine ⟨δ, hδ_pos, fun {p} hp ↦ ?_⟩
  have hp1 : |p.1 - ω₀| < δ := by
    have h := (Prod.dist_eq (x := p) (y := (ω₀, ε₀))).symm ▸ hp
    exact (le_max_left _ _).trans_lt h
  have hp2 : |p.2 - ε₀| < δ := by
    have h := (Prod.dist_eq (x := p) (y := (ω₀, ε₀))).symm ▸ hp
    exact (le_max_right _ _).trans_lt h
  have hp2_pos : 0 < p.2 := by
    have h := (abs_lt.mp hp2).1
    linarith [min_le_left (ε₀ / 2) (gap / C)]
  have herr : ∀ s ∈ Icc 0 s_hi,
      |nonSmoothSol μ₀ p.2 A p.1 x₀ s - nonSmoothSol μ₀ ε₀ A ω₀ x₀ s| < gap := fun s hs ↦ by
    have hgr := dist_smoothedSol_params_le 0 μ₀ p.2 ε₀ A p.1 ω₀ x₀ (T := s_hi)
      (by rw [abs_of_nonneg hs.1]; exact hs.2)
    rw [smoothedSol_zero_alpha, smoothedSol_zero_alpha, abs_of_nonneg hs.1] at hgr
    have hexp_le : Real.exp (2 * s) - 1 ≤ Real.exp (2 * s_hi) := by
      linarith [Real.exp_le_exp.mpr (by linarith [hs.2] : 2 * s ≤ 2 * s_hi)]
    have hexp_nn : 0 ≤ Real.exp (2 * s) - 1 := by
      linarith [Real.one_le_exp (by linarith [hs.1] : 0 ≤ 2 * s)]
    have hM : (|p.2 - ε₀| * s_hi + |A| * s_hi * |p.1 - ω₀|) / 2 ≤
        (1 + |A|) * s_hi * (gap / C) := by
      have hδ2 : δ ≤ gap / C := min_le_right _ _
      have h1 : |p.2 - ε₀| * s_hi ≤ (gap / C) * s_hi :=
        mul_le_mul_of_nonneg_right (hp2.le.trans hδ2) hs_hi_pos.le
      have h2 : |A| * s_hi * |p.1 - ω₀| ≤ |A| * s_hi * (gap / C) :=
        mul_le_mul_of_nonneg_left (hp1.le.trans hδ2) (by positivity)
      have hsum : |p.2 - ε₀| * s_hi + |A| * s_hi * |p.1 - ω₀| ≤
          (1 + |A|) * s_hi * (gap / C) := by
        linarith [show (1 + |A|) * s_hi * (gap / C) =
          (gap / C) * s_hi + |A| * s_hi * (gap / C) by ring]
      have hnn : 0 ≤ (1 + |A|) * s_hi * (gap / C) := by positivity
      linarith
    calc |nonSmoothSol μ₀ p.2 A p.1 x₀ s - nonSmoothSol μ₀ ε₀ A ω₀ x₀ s|
        ≤ ((|p.2 - ε₀| * s_hi + |A| * s_hi * |p.1 - ω₀|) / 2) * (Real.exp (2 * s) - 1) := hgr
      _ ≤ ((1 + |A|) * s_hi * (gap / C)) * Real.exp (2 * s_hi) :=
          mul_le_mul hM hexp_le hexp_nn (by positivity)
      _ = ((1 + |A|) * s_hi * Real.exp (2 * s_hi)) * (gap / C) := by ring
      _ < C * (gap / C) :=
          mul_lt_mul_of_pos_right (by dsimp only [C]; linarith) (div_pos hgap hC_pos)
      _ = gap := mul_div_cancel₀ gap hC_pos.ne'
  have hlo : s_lo < nonSmoothTippingTime μ₀ p.2 A p.1 x₀ K := by
    rw [nonSmoothTippingTime_def]
    refine lt_tippingTime_of_forall_lt le_rfl hp2_pos hs_lo_nn fun s hs ↦ ?_
    rw [smoothedSol_zero_alpha]
    have h1 := (abs_lt.mp (herr s ⟨hs.1, hs.2.trans (by linarith [hs_gt.1])⟩)).2
    have h2 : nonSmoothSol μ₀ ε₀ A ω₀ x₀ s ≤ nonSmoothSol μ₀ ε₀ A ω₀ x₀ s_max := hs_max hs
    linarith [min_le_left (K - nonSmoothSol μ₀ ε₀ A ω₀ x₀ s_max)
      (nonSmoothSol μ₀ ε₀ A ω₀ x₀ s_hi - K)]
  have hhi : nonSmoothTippingTime μ₀ p.2 A p.1 x₀ K ≤ s_hi := by
    rw [nonSmoothTippingTime_def]
    refine tippingTime_le_of_ge hs_hi_pos.le ?_
    rw [smoothedSol_zero_alpha]
    have h1 := (abs_lt.mp (herr s_hi ⟨hs_hi_pos.le, le_rfl⟩)).1
    linarith [min_le_right (K - nonSmoothSol μ₀ ε₀ A ω₀ x₀ s_max)
      (nonSmoothSol μ₀ ε₀ A ω₀ x₀ s_hi - K)]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [min_le_right (t₀ / 2) (η / 2)],
    by linarith [hs_gt.2, min_le_right (t₀ / 2) (η / 2)]⟩

/-- Continuity of `nonSmoothTippingMu` in `(ω, ε)` at any transverse tipping point `(ω₀, ε₀)`. -/
theorem continuousAt_nonSmoothTippingMu_omega_eps {μ₀ ε₀ A ω₀ x₀ K : ℝ}
    (hε₀ : 0 < ε₀) (hx₀ : x₀ < K)
    (hd_pos : 0 < deriv (nonSmoothSol μ₀ ε₀ A ω₀ x₀) (nonSmoothTippingTime μ₀ ε₀ A ω₀ x₀ K)) :
    ContinuousAt (fun p : ℝ × ℝ ↦ nonSmoothTippingMu μ₀ p.2 A p.1 x₀ K) (ω₀, ε₀) := by
  have heq : (fun p : ℝ × ℝ ↦ nonSmoothTippingMu μ₀ p.2 A p.1 x₀ K) =
      fun p : ℝ × ℝ ↦ μ₀ - p.2 * nonSmoothTippingTime μ₀ p.2 A p.1 x₀ K := by
    funext p
    rw [nonSmoothTippingMu_def]
  rw [heq]
  exact continuousAt_const.sub
    (continuous_snd.continuousAt.mul (continuousAt_nonSmoothTippingTime_omega_eps hε₀ hx₀ hd_pos))

/-- Under the large-threshold condition `μ₀ + |A| < 2 * K` (`0 < ε₀`, `0 < K`, `x₀ < K`),
`nonSmoothTippingTime` is continuous in `(ω, ε)` at `(ω₀, ε₀)`. -/
theorem continuousAt_nonSmoothTippingTime_omega_eps_of_threshold {μ₀ ε₀ A ω₀ x₀ K : ℝ}
    (hε₀ : 0 < ε₀) (hK : 0 < K) (hx₀ : x₀ < K) (hthresh : μ₀ + |A| < 2 * K) :
    ContinuousAt (fun p : ℝ × ℝ ↦ nonSmoothTippingTime μ₀ p.2 A p.1 x₀ K) (ω₀, ε₀) := by
  have hthresh' : μ₀ + |A| < smoothedNonlin 0 K := by
    rwa [smoothedNonlin_zero_left, abs_of_pos hK]
  have htip := (isTippingAt_tippingTime_of_threshold (ω := ω₀) le_rfl hε₀ hK hx₀ hthresh').1
  rw [smoothedSol_zero_alpha, tippingTime_zero_alpha, isTippingAt_iff] at htip
  exact continuousAt_nonSmoothTippingTime_omega_eps hε₀ hx₀ htip.2.2

/-- Under the large-threshold condition `μ₀ + |A| < 2 * K` (`0 < ε₀`, `0 < K`, `x₀ < K`),
`nonSmoothTippingMu` is continuous in `(ω, ε)` at `(ω₀, ε₀)`. -/
theorem continuousAt_nonSmoothTippingMu_omega_eps_of_threshold {μ₀ ε₀ A ω₀ x₀ K : ℝ}
    (hε₀ : 0 < ε₀) (hK : 0 < K) (hx₀ : x₀ < K) (hthresh : μ₀ + |A| < 2 * K) :
    ContinuousAt (fun p : ℝ × ℝ ↦ nonSmoothTippingMu μ₀ p.2 A p.1 x₀ K) (ω₀, ε₀) := by
  have hthresh' : μ₀ + |A| < smoothedNonlin 0 K := by
    rwa [smoothedNonlin_zero_left, abs_of_pos hK]
  have htip := (isTippingAt_tippingTime_of_threshold (ω := ω₀) le_rfl hε₀ hK hx₀ hthresh').1
  rw [smoothedSol_zero_alpha, tippingTime_zero_alpha, isTippingAt_iff] at htip
  exact continuousAt_nonSmoothTippingMu_omega_eps hε₀ hx₀ htip.2.2

/-! ### 6. Absence of Sharp Transitions for Large Drift (Lemma 5) -/

/-- If `A ≥ 0`, `ε > 0`, and `2 * μ₀ + 2 * A / √(1 + ω² / 4) < ε`, then `particularPosSol` stays
strictly negative for every `t ≥ 0`. -/
theorem lemma5_particularPosSol_neg {μ₀ ε A ω : ℝ}
    (hA : 0 ≤ A) (hε : 0 < ε) (hcond : 2 * μ₀ + 2 * A / Real.sqrt (1 + ω ^ 2 / 4) < ε) :
    ∀ t ≥ 0, particularPosSol μ₀ ε A ω t < 0 := by
  intro t ht
  have hle := particularPosSol_le hA μ₀ ε ω t
  have hdiv : A / (2 * Real.sqrt (1 + ω ^ 2 / 4)) =
      (2 * A / Real.sqrt (1 + ω ^ 2 / 4)) / 4 := by ring
  rw [hdiv] at hle
  have het : 0 ≤ ε * t := mul_nonneg hε.le ht
  linarith

/-- Under the hypothesis of `lemma5_particularPosSol_neg`, any zero crossing `tStar ≥ 0` of
`driftPosSol` has strictly positive unstable exponential coefficient `0 < Cp`. -/
theorem lemma5_crossing_coeff_pos {μ₀ ε A ω Cp tStar : ℝ}
    (hA : 0 ≤ A) (hε : 0 < ε) (hcond : 2 * μ₀ + 2 * A / Real.sqrt (1 + ω ^ 2 / 4) < ε)
    (htStar : 0 ≤ tStar) (hcross : driftPosSol μ₀ ε A ω Cp tStar = 0) :
    0 < Cp :=
  (driftPosSol_crossing_coeff_pos_iff hcross).mpr
    (lemma5_particularPosSol_neg hA hε hcond tStar htStar)

end Papers.arxiv_2305_09902
