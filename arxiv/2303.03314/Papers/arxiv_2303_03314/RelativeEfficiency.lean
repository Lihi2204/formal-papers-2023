module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Efficiency of the
   Multisection Method", arXiv:2303.03314, https://arxiv.org/abs/2303.03314v1, DOI:
   https://doi.org/10.1016/j.jcmds.2024.100106. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03314.EfficiencyModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.Basic

/-!
# Relative Efficiency, Asymptotics, and Numerical Bounds (`arXiv:2303.03314`)

This module formalizes the second half of Section 3 (*Theory*) of J. S. C. Prentice, *Efficiency
of the Multisection Method* (`arXiv:2303.03314v1`, lines 191–226), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Discrete integer optimization over $N \in \{N \in \mathbb{N} \mid N \ge 2\}$: unconditional
  superiority of trisection ($N = 3$) over bisection ($N = 2$) (`physicalTime_three_lt_two`) and
  existence of an integer minimizer $N^* \ge 3$ (`exists_isMinOn_nat_physicalTime`).
* Relative efficiency $\mathrm{RelEff}(R) = T_t(N_{\min}(R)) / T_t(2)$ (`relEff`, `_def`,
  `_apply`), simplified representations (`relEff_eq_optimalSections_mul_log_two_div`,
  `relEff_eq_log_two_div_lambertW`), strict monotonicity on $(0, \infty)$ (`strictAntiOn_relEff`),
  sharp bounds $0 < \mathrm{RelEff}(R) < \frac{e \ln 2}{2} < 1$ (`relEff_pos`, `relEff_lt_one`,
  `relEff_lt_exp_mul_log_two_div_two`), and limits as $R \to 0^+$ and $R \to +\infty$
  (`tendsto_relEff_nhdsGT_zero`, `tendsto_relEff_atTop`).
* Monotonicity, infimum, and non-attainment of a minimum for $N_{\min}(R)$
  (`strictMonoOn_optimalSections`, `tendsto_optimalSections_nhdsGT_zero`,
  `tendsto_optimalSections_atTop`, `sInf_optimalSections_Ioi`,
  `not_exists_isLeast_optimalSections`), refutation of the Section 3 line 219 claim that
  $\min N_{\min} = 2.73$ (`optimalSections_point_zero_one_lt`,
  `not_isLeast_optimalSections_273_div_100`), quantitative Figure 1–2 range bounds over
  $R \in [10^{-2}, 10^4]$ (`figure1_figure2_range_bounds`), and the Table 1 Row 1 witness
  (`table1_sin_cos_witness`).
-/

public section

namespace Papers.arxiv_2303_03314

open Filter Set
open scoped Topology

/-! ### Discrete integer optimality -/

/-- Unconditional integer superiority of trisection ($N = 3$) over bisection ($N = 2$): because
$3 \ln 2 = \ln 8 < \ln 9 = 2 \ln 3$ and $\ln 2 < \ln 3$, `physicalTime m c a b μ 3` is strictly
less than `physicalTime m c a b μ 2` for every positive `m, c` and `0 < μ < b - a`. -/
theorem physicalTime_three_lt_two {m c a b μ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hμ : 0 < μ) (hba : μ < b - a) :
    physicalTime m c a b μ 3 < physicalTime m c a b μ 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog23 : Real.log 2 < Real.log 3 := Real.log_lt_log zero_lt_two (by norm_num)
  have hlog89 : 3 * Real.log 2 < 2 * Real.log 3 := by
    have hlt : Real.log ((2 : ℝ) ^ (3 : ℕ)) < Real.log ((3 : ℝ) ^ (2 : ℕ)) :=
      Real.log_lt_log (by positivity) (by norm_num)
    simpa only [Real.log_pow, Nat.cast_ofNat] using hlt
  have hnum : (m * 3 + c) * Real.log 2 < (m * 2 + c) * Real.log 3 := by
    have hm' : m * (3 * Real.log 2) < m * (2 * Real.log 3) :=
      mul_lt_mul_of_pos_left hlog89 hm
    have hc' : c * Real.log 2 < c * Real.log 3 :=
      mul_lt_mul_of_pos_left hlog23 hc
    linarith
  have hdiv : (m * 3 + c) / Real.log 3 < (m * 2 + c) / Real.log 2 :=
    (div_lt_div_iff₀ hlog3_pos hlog2_pos).mpr hnum
  have hlog_ba : 0 < Real.log ((b - a) / μ) := Real.log_pos ((one_lt_div hμ).mpr hba)
  rw [physicalTime_apply, physicalTime_apply, mul_div_right_comm, mul_div_right_comm]
  exact mul_lt_mul_of_pos_right hdiv hlog_ba

/-- Discrete integer optimality over $N \in \{N \in \mathbb{N} \mid N \ge 2\}$: for every `0 < m`,
`0 < c`, and `0 < μ < b - a`, `physicalTime` attains its minimum over integers `N ≥ 2` at an
integer `N_star ≥ 3` (adjacent to `optimalSections (c / m)`), yielding strictly smaller execution
time than bisection (`N = 2`). -/
theorem exists_isMinOn_nat_physicalTime {m c a b μ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hμ : 0 < μ) (hba : μ < b - a) :
    ∃ N_star : ℕ, 3 ≤ N_star ∧
      IsMinOn (fun N : ℕ ↦ physicalTime m c a b μ (N : ℝ)) {N : ℕ | 2 ≤ N} N_star ∧
      physicalTime m c a b μ (N_star : ℝ) < physicalTime m c a b μ 2 := by
  let R : ℝ := c / m
  let opt : ℝ := optimalSections R
  have hR : 0 < R := div_pos hc hm
  have hopt_gt2 : 2 < opt := two_lt_optimalSections hR
  let fN : ℕ := Nat.floor opt
  let cN : ℕ := Nat.ceil opt
  have hfN_le_opt : (fN : ℝ) ≤ opt := Nat.floor_le (by positivity)
  have hopt_le_cN : opt ≤ (cN : ℝ) := Nat.le_ceil opt
  have hcN_ge3 : 3 ≤ cN := by
    have hlt : (2 : ℝ) < (cN : ℝ) := hopt_gt2.trans_le hopt_le_cN
    have h2 : (2 : ℕ) < cN := by exact_mod_cast hlt
    omega
  have hmono := strictMonoOn_physicalTime hm hc hμ hba
  have hanti := strictAntiOn_physicalTime hm hc hμ hba
  rcases Nat.lt_or_ge fN 3 with hfN_lt3 | hfN_ge3
  · have hfN_ge2 : 2 ≤ fN := Nat.le_floor (by norm_cast; exact hopt_gt2.le)
    have hfN_eq2 : fN = 2 := by omega
    have hopt_lt3 : opt < 3 := by
      have h : opt < (⌊opt⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one opt
      have hfN_cast : (⌊opt⌋₊ : ℝ) = 2 := by exact_mod_cast hfN_eq2
      linarith
    refine ⟨3, le_rfl, fun N hN ↦ ?_, by simpa using physicalTime_three_lt_two hm hc hμ hba⟩
    have hN2 : 2 ≤ N := hN
    rcases eq_or_lt_of_le hN2 with rfl | hN_gt2
    · exact (physicalTime_three_lt_two hm hc hμ hba).le
    · have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_gt2
      simpa using hmono.monotoneOn hopt_lt3.le (hopt_lt3.le.trans hN_ge3) hN_ge3
  · have hfN_mem : (fN : ℝ) ∈ Set.Ioc 1 opt :=
      ⟨by exact_mod_cast (by omega : 1 < fN), hfN_le_opt⟩
    have hmin_le : ∀ N : ℕ, 2 ≤ N →
        min (physicalTime m c a b μ (fN : ℝ)) (physicalTime m c a b μ (cN : ℝ)) ≤
          physicalTime m c a b μ (N : ℝ) := by
      intro N hN
      rcases le_total (N : ℝ) opt with hle | hge
      · have hNf : N ≤ fN := Nat.le_floor hle
        have hN_mem : (N : ℝ) ∈ Set.Ioc 1 opt := ⟨by exact_mod_cast (by omega : 1 < N), hle⟩
        exact le_trans (min_le_left _ _)
          (hanti.antitoneOn hN_mem hfN_mem (by exact_mod_cast hNf))
      · have hcN : cN ≤ N := Nat.ceil_le.mpr hge
        exact le_trans (min_le_right _ _)
          (hmono.monotoneOn hopt_le_cN hge (by exact_mod_cast hcN))
    have hlt_two : min (physicalTime m c a b μ (fN : ℝ)) (physicalTime m c a b μ (cN : ℝ)) <
        physicalTime m c a b μ 2 := by
      have h3 := hmin_le 3 (by omega)
      have h3' : physicalTime m c a b μ ((3 : ℕ) : ℝ) < physicalTime m c a b μ 2 := by
        simpa using physicalTime_three_lt_two hm hc hμ hba
      exact h3.trans_lt h3'
    rcases le_total (physicalTime m c a b μ (fN : ℝ)) (physicalTime m c a b μ (cN : ℝ)) with
        hfc | hcf
    · refine ⟨fN, hfN_ge3, fun N hN ↦ ?_, (min_eq_left hfc).symm ▸ hlt_two⟩
      change physicalTime m c a b μ (fN : ℝ) ≤ physicalTime m c a b μ (N : ℝ)
      rw [← min_eq_left hfc]
      exact hmin_le N hN
    · refine ⟨cN, hcN_ge3, fun N hN ↦ ?_, (min_eq_right hcf).symm ▸ hlt_two⟩
      change physicalTime m c a b μ (cN : ℝ) ≤ physicalTime m c a b μ (N : ℝ)
      rw [← min_eq_right hcf]
      exact hmin_le N hN

/-! ### Relative efficiency `relEff` -/

/-- Relative efficiency $\mathrm{RelEff}(R) = T_t(N_{\min}(R)) / T_t(2) =
\left(\frac{R \ln 2}{2 + R}\right)\left(\frac{N_{\min}(R) + R}{R \ln N_{\min}(R)}\right)$
comparing optimal multisection against bisection. -/
noncomputable def relEff (R : ℝ) : ℝ :=
  (R * Real.log 2 / (2 + R)) *
    ((optimalSections R + R) / (R * Real.log (optimalSections R)))

/-- Definitional unfolding of `relEff`. -/
theorem relEff_def :
    relEff = fun R ↦ (R * Real.log 2 / (2 + R)) *
      ((optimalSections R + R) / (R * Real.log (optimalSections R))) := by
  rfl

/-- Pointwise evaluation of `relEff`. -/
@[simp, grind =]
theorem relEff_apply (R : ℝ) :
    relEff R = (R * Real.log 2 / (2 + R)) *
      ((optimalSections R + R) / (R * Real.log (optimalSections R))) := by
  rfl

/-- Ratio of optimal physical time to bisection physical time equals `relEff (c / m)`. -/
theorem physicalTime_optimalSections_div_two_eq_relEff {m c a b μ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hμ : 0 < μ) (hba : μ < b - a) :
    physicalTime m c a b μ (optimalSections (c / m)) / physicalTime m c a b μ 2 =
      relEff (c / m) := by
  have hlog_ba : Real.log ((b - a) / μ) ≠ 0 := (Real.log_pos ((one_lt_div hμ).mpr hba)).ne'
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h2R : 2 + c / m ≠ 0 := (add_pos two_pos (div_pos hc hm)).ne'
  have hlog_opt : Real.log (optimalSections (c / m)) ≠ 0 :=
    (Real.log_pos (one_lt_optimalSections (div_pos hc hm))).ne'
  rw [physicalTime_optimalSections_eq hm hc, physicalTime_apply, relEff_apply]
  field_simp [hm.ne', hc.ne', hlog_ba, hlog2, h2R, hlog_opt]

/-- Simplified expression for relative efficiency: for `0 < R`,
`relEff R = optimalSections R * Real.log 2 / (2 + R)`. -/
theorem relEff_eq_optimalSections_mul_log_two_div {R : ℝ} (hR : 0 < R) :
    relEff R = optimalSections R * Real.log 2 / (2 + R) := by
  have hlog : Real.log (optimalSections R) ≠ 0 :=
    (Real.log_pos (one_lt_optimalSections hR)).ne'
  rw [relEff_apply, ← optimalSections_mul_log_eq_add hR]
  field_simp [hR.ne', hlog]

/-- Lambert $W$ expression for relative efficiency: for `0 < R`,
`relEff R = R * Real.log 2 / ((2 + R) * Real.lambertW (R * Real.exp (-1)))`. -/
theorem relEff_eq_log_two_div_lambertW {R : ℝ} (hR : 0 < R) :
    relEff R = R * Real.log 2 / ((2 + R) * Real.lambertW (R * Real.exp (-1))) := by
  rw [relEff_eq_optimalSections_mul_log_two_div hR, optimalSections_apply,
    div_mul_eq_mul_div, div_div, mul_comm (Real.lambertW _) (2 + R)]

/-! ### Monotonicity, limits, bounds, and infimum analysis -/

private lemma optimalSections_eq_exp_one_mul_invMulLog (R : ℝ) :
    optimalSections R = Real.exp 1 * Real.invMulLog (R * Real.exp (-1)) := by
  rw [optimalSections_apply, Real.invMulLog_apply]
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    R / Real.lambertW (R * Real.exp (-1))
      = (Real.exp 1 * Real.exp (-1)) * R / Real.lambertW (R * Real.exp (-1)) := by
          rw [hexp, one_mul]
    _ = Real.exp 1 * (R * Real.exp (-1) / Real.lambertW (R * Real.exp (-1))) := by ring

/-- `optimalSections` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_optimalSections : StrictMonoOn optimalSections (Set.Ioi 0) := by
  intro R₁ hR₁ R₂ hR₂ hlt
  rw [optimalSections_eq_exp_one_mul_invMulLog, optimalSections_eq_exp_one_mul_invMulLog]
  have hx₁ : 0 < R₁ * Real.exp (-1) := mul_pos hR₁ (Real.exp_pos (-1))
  have hx₂ : 0 < R₂ * Real.exp (-1) := mul_pos hR₂ (Real.exp_pos (-1))
  have hxlt : R₁ * Real.exp (-1) < R₂ * Real.exp (-1) :=
    mul_lt_mul_of_pos_right hlt (Real.exp_pos (-1))
  exact mul_lt_mul_of_pos_left (Real.strictMonoOn_invMulLog hx₁ hx₂ hxlt) (Real.exp_pos 1)

/-- Right-hand limit of `optimalSections` at `0`: `optimalSections R → Real.exp 1` as `R → 0⁺`. -/
theorem tendsto_optimalSections_nhdsGT_zero :
    Tendsto optimalSections (𝓝[>] 0) (𝓝 (Real.exp 1)) := by
  have hcontW : ContinuousAt (fun R : ℝ ↦ Real.exp (Real.lambertW (R * Real.exp (-1)) + 1)) 0 := by
    have h0 : -Real.exp (-1) < (0 : ℝ) * Real.exp (-1) := by linarith [Real.exp_pos (-1)]
    have hmul : ContinuousAt (fun R : ℝ ↦ R * Real.exp (-1)) 0 := by fun_prop
    have hW : ContinuousAt (fun R : ℝ ↦ Real.lambertW (R * Real.exp (-1))) 0 :=
      ContinuousAt.comp (g := Real.lambertW) (f := fun R : ℝ ↦ R * Real.exp (-1))
        (Real.continuousAt_lambertW h0) hmul
    exact Real.continuous_exp.continuousAt.comp (hW.add continuousAt_const)
  have ht : Tendsto (fun R : ℝ ↦ Real.exp (Real.lambertW (R * Real.exp (-1)) + 1))
      (𝓝[>] 0) (𝓝 (Real.exp 1)) := by
    simpa [Real.lambertW_zero] using hcontW.tendsto.mono_left nhdsWithin_le_nhds
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hR
  exact (optimalSections_eq_exp_lambertW_add_one hR).symm

/-- Unbounded growth of `optimalSections`: `optimalSections R → +∞` as `R → +∞`. -/
theorem tendsto_optimalSections_atTop :
    Tendsto optimalSections atTop atTop := by
  have harg : Tendsto (fun R : ℝ ↦ R * Real.exp (-1)) atTop atTop :=
    tendsto_id.atTop_mul_const (Real.exp_pos (-1))
  have hinv : Tendsto (fun R : ℝ ↦ Real.invMulLog (R * Real.exp (-1))) atTop atTop :=
    Real.tendsto_invMulLog_atTop.comp harg
  have hmul : Tendsto (fun R : ℝ ↦ Real.exp 1 * Real.invMulLog (R * Real.exp (-1))) atTop atTop :=
    hinv.const_mul_atTop (Real.exp_pos 1)
  exact hmul.congr fun R ↦ (optimalSections_eq_exp_one_mul_invMulLog R).symm

/-- Exact infimum of `optimalSections` over `(0, ∞)`: `sInf (optimalSections '' Set.Ioi 0) = exp 1`.
-/
theorem sInf_optimalSections_Ioi :
    sInf (optimalSections '' Set.Ioi 0) = Real.exp 1 := by
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨optimalSections 1, 1, zero_lt_one, rfl⟩
    ?_ ?_
  · rintro _ ⟨R, hR, rfl⟩
    exact (exp_one_lt_optimalSections hR).le
  · intro w hw
    have hev : ∀ᶠ R in 𝓝[>] (0 : ℝ), optimalSections R < w :=
      tendsto_optimalSections_nhdsGT_zero.eventually (Iio_mem_nhds hw)
    obtain ⟨R, hRlt, hRpos⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨optimalSections R, ⟨R, hRpos, rfl⟩, hRlt⟩

/-- `optimalSections` attains no least value on `(0, ∞)`. -/
theorem not_exists_isLeast_optimalSections :
    ¬ ∃ m, IsLeast (optimalSections '' Set.Ioi 0) m := by
  rintro ⟨m, hm⟩
  have hmin : m = Real.exp 1 := by
    rw [← hm.csInf_eq, sInf_optimalSections_Ioi]
  rcases hm.1 with ⟨R, hR, rfl⟩
  exact (exp_one_lt_optimalSections hR).ne' hmin

private lemma optimalSections_point_zero_one_bounds :
    2728 / 1000 < optimalSections (1 / 100) ∧ optimalSections (1 / 100) < 2729 / 1000 := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  constructor
  · rw [lt_optimalSections_iff (by norm_num) (by norm_num)]
    have hlog_ub :=
      Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 2728 / 1000) hexp_pos)
    rw [Real.log_div (by norm_num) hexp_pos.ne', Real.log_exp] at hlog_ub
    have hmul : (2728 / 1000 : ℝ) * Real.log (2728 / 1000) - 2728 / 1000 ≤
        (2728 / 1000 : ℝ) ^ 2 / Real.exp 1 - 2728 / 1000 := by
      have h := mul_le_mul_of_nonneg_left hlog_ub (by norm_num : (0 : ℝ) ≤ 2728 / 1000)
      have hid : (2728 / 1000 : ℝ) * ((2728 / 1000 : ℝ) / Real.exp 1 - 1) =
          (2728 / 1000 : ℝ) ^ 2 / Real.exp 1 - 2728 / 1000 := by ring
      nlinarith
    have hdiv_lt : (2728 / 1000 : ℝ) ^ 2 / Real.exp 1 < (2728 / 1000 : ℝ) ^ 2 / 2.7182818283 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) Real.exp_one_gt_d9
    linarith
  · rw [optimalSections_lt_iff (by norm_num) (by norm_num)]
    have hlog_lb :=
      Real.one_sub_inv_le_log_of_pos (div_pos (by norm_num : (0 : ℝ) < 2729 / 1000) hexp_pos)
    rw [Real.log_div (by norm_num) hexp_pos.ne', Real.log_exp, inv_div] at hlog_lb
    have hmul : (2729 / 1000 : ℝ) - Real.exp 1 ≤
        (2729 / 1000 : ℝ) * Real.log (2729 / 1000) - 2729 / 1000 := by
      have h := mul_le_mul_of_nonneg_left hlog_lb (by norm_num : (0 : ℝ) ≤ 2729 / 1000)
      have hid : (2729 / 1000 : ℝ) * (1 - Real.exp 1 / (2729 / 1000)) =
          2729 / 1000 - Real.exp 1 := by ring
      nlinarith
    linarith [Real.exp_one_lt_d9]

/-- Sharp upper bound `optimalSections (1 / 100) < 273 / 100`, refuting the claim that `2.73` is a
lower bound for `optimalSections` on `(0, ∞)` or `[1 / 100, ∞)`. -/
theorem optimalSections_point_zero_one_lt :
    optimalSections (1 / 100) < 273 / 100 := by
  linarith [optimalSections_point_zero_one_bounds.2]

/-- Disproof of the claim that `2.73` is the minimum value of `N_min`: `273 / 100` is neither
the least value on `(0, ∞)` nor on `[1 / 100, ∞)`. -/
theorem not_isLeast_optimalSections_273_div_100 :
    ¬ IsLeast (optimalSections '' Set.Ioi 0) (273 / 100) ∧
      ¬ IsLeast (optimalSections '' Set.Ici (1 / 100)) (273 / 100) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h.2 ⟨1 / 100, by norm_num, rfl⟩; linarith [optimalSections_point_zero_one_lt]
  · have := h.2 ⟨1 / 100, le_rfl, rfl⟩; linarith [optimalSections_point_zero_one_lt]

private lemma strictMonoOn_two_div_add_log_sub_one :
    StrictMonoOn (fun y : ℝ ↦ 2 / y + Real.log y - 1) (Set.Ici 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 2) ?_ ?_
  · refine ((continuousOn_const.div continuousOn_id fun y hy ↦ ?_).add
      (Real.continuousOn_log.mono fun y hy ↦ ?_)).sub continuousOn_const
    · change y ≠ 0; linarith [mem_Ici.mp hy]
    · change y ≠ 0; linarith [mem_Ici.mp hy]
  · intro y hy
    rw [interior_Ici] at hy
    have hy0 : 0 < y := by linarith [mem_Ioi.mp hy]
    have hd1 : HasDerivAt (fun t : ℝ ↦ 2 / t) (-2 / y ^ 2) y := by
      simpa [div_eq_mul_inv] using
        ((hasDerivAt_inv hy0.ne').const_mul (2 : ℝ)).congr_deriv (by ring)
    have hd : HasDerivAt (fun t : ℝ ↦ 2 / t + Real.log t - 1) (-2 / y ^ 2 + y⁻¹) y :=
      (hd1.add (Real.hasDerivAt_log hy0.ne')).sub_const 1
    rw [hd.deriv, show -2 / y ^ 2 + y⁻¹ = (y - 2) / y ^ 2 by field_simp [hy0.ne']; ring]
    exact div_pos (sub_pos.mpr hy) (sq_pos_of_pos hy0)

private lemma relEff_eq_log_two_div {R : ℝ} (hR : 0 < R) :
    relEff R = Real.log 2 / (2 / optimalSections R + Real.log (optimalSections R) - 1) := by
  have hN0 : 0 < optimalSections R := zero_lt_one.trans (one_lt_optimalSections hR)
  have h2R : 0 < 2 + R := add_pos two_pos hR
  have hmul : optimalSections R * Real.log (optimalSections R) = optimalSections R + R :=
    optimalSections_mul_log_eq_add hR
  have hid : optimalSections R * (2 / optimalSections R + Real.log (optimalSections R) - 1) =
      2 + R := by
    field_simp [hN0.ne']; linarith
  have hden : 2 / optimalSections R + Real.log (optimalSections R) - 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hid
    exact h2R.ne' hid.symm
  rw [relEff_eq_optimalSections_mul_log_two_div hR, ← hid]
  field_simp [hN0.ne', hden]

/-- Strict positivity of relative efficiency for all `0 < R`. -/
theorem relEff_pos {R : ℝ} (hR : 0 < R) : 0 < relEff R := by
  rw [relEff_eq_optimalSections_mul_log_two_div hR]
  have hN : 0 < optimalSections R := zero_lt_one.trans (one_lt_optimalSections hR)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

/-- Relative efficiency is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_relEff : StrictAntiOn relEff (Set.Ioi 0) := by
  intro R₁ hR₁ R₂ hR₂ hlt
  have hN1 : (2 : ℝ) ≤ optimalSections R₁ := (two_lt_optimalSections hR₁).le
  have hN2 : (2 : ℝ) ≤ optimalSections R₂ := (two_lt_optimalSections hR₂).le
  have hNlt : optimalSections R₁ < optimalSections R₂ := strictMonoOn_optimalSections hR₁ hR₂ hlt
  have hden_lt := strictMonoOn_two_div_add_log_sub_one hN1 hN2 hNlt
  have hden1_pos : 0 < 2 / optimalSections R₁ + Real.log (optimalSections R₁) - 1 := by
    have hlog2_pos : 0 < 2 / (2 : ℝ) + Real.log 2 - 1 := by linarith [Real.log_pos one_lt_two]
    exact hlog2_pos.trans
      (strictMonoOn_two_div_add_log_sub_one le_rfl hN1 (two_lt_optimalSections hR₁))
  rw [relEff_eq_log_two_div hR₁, relEff_eq_log_two_div hR₂]
  exact div_lt_div_of_pos_left (Real.log_pos one_lt_two) hden1_pos hden_lt

/-- Optimal multisection strictly outperforms bisection for every `0 < R`: `relEff R < 1`. -/
theorem relEff_lt_one {R : ℝ} (hR : 0 < R) : relEff R < 1 := by
  have hN_gt : 2 < optimalSections R := two_lt_optimalSections hR
  have hden_gt : Real.log 2 < 2 / optimalSections R + Real.log (optimalSections R) - 1 := by
    have h := strictMonoOn_two_div_add_log_sub_one le_rfl hN_gt.le hN_gt
    linarith
  rw [relEff_eq_log_two_div hR]
  exact (div_lt_one ((Real.log_pos one_lt_two).trans hden_gt)).mpr hden_gt

/-- Sharp upper bound `relEff R < Real.exp 1 * Real.log 2 / 2` for all `0 < R`. -/
theorem relEff_lt_exp_mul_log_two_div_two {R : ℝ} (hR : 0 < R) :
    relEff R < Real.exp 1 * Real.log 2 / 2 := by
  have he_mem : Real.exp 1 ∈ Set.Ici (2 : ℝ) := Real.exp_one_gt_two.le
  have hN_gt : Real.exp 1 < optimalSections R := exp_one_lt_optimalSections hR
  have hden_gt : 2 / Real.exp 1 < 2 / optimalSections R + Real.log (optimalSections R) - 1 := by
    have h := strictMonoOn_two_div_add_log_sub_one he_mem (he_mem.trans hN_gt.le) hN_gt
    simpa [Real.log_exp] using h
  have hlt := div_lt_div_of_pos_left (Real.log_pos one_lt_two)
    (div_pos two_pos (Real.exp_pos 1)) hden_gt
  rw [relEff_eq_log_two_div hR]
  refine hlt.trans_eq ?_
  field_simp [(Real.exp_pos 1).ne']

/-- Right-hand limit of relative efficiency at `0`:
`relEff R → Real.exp 1 * Real.log 2 / 2` as `R → 0⁺`. -/
theorem tendsto_relEff_nhdsGT_zero :
    Tendsto relEff (𝓝[>] 0) (𝓝 (Real.exp 1 * Real.log 2 / 2)) := by
  have hden : Tendsto (fun R : ℝ ↦ 2 + R) (𝓝[>] 0) (𝓝 2) := by
    have hcont : Continuous fun R : ℝ ↦ 2 + R := continuous_const.add continuous_id
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun R : ℝ ↦ optimalSections R * Real.log 2 / (2 + R))
      (𝓝[>] 0) (𝓝 (Real.exp 1 * Real.log 2 / 2)) :=
    (tendsto_optimalSections_nhdsGT_zero.mul tendsto_const_nhds).div hden two_ne_zero
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hR
  exact (relEff_eq_optimalSections_mul_log_two_div hR).symm

/-- Asymptotic decay of relative efficiency: `relEff R → 0` as `R → +∞`. -/
theorem tendsto_relEff_atTop :
    Tendsto relEff atTop (𝓝 0) := by
  have hlog_top : Tendsto (fun R : ℝ ↦ Real.log (optimalSections R)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_optimalSections_atTop
  have hden_top :
      Tendsto (fun R : ℝ ↦ 2 / optimalSections R + Real.log (optimalSections R) - 1)
        atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-1) hlog_top)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hN0 : 0 < optimalSections R := zero_lt_one.trans (one_lt_optimalSections hR)
    linarith [div_pos two_pos hN0]
  have hlim :
      Tendsto (fun R : ℝ ↦ Real.log 2 /
          (2 / optimalSections R + Real.log (optimalSections R) - 1))
        atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden_top
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (relEff_eq_log_two_div hR).symm

/-! ### Figure 1–2 range bounds and Table 1 Row 1 witness -/

private lemma log_1500_eq :
    Real.log 1500 = 2 * Real.log 2 + Real.log 3 + 3 * Real.log 5 := by
  have h : (1500 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * 3 * (5 : ℝ) ^ (3 : ℕ) := by norm_num
  rw [h, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  ring

private lemma optimalSections_10000_bounds :
    1572 < optimalSections 10000 ∧ optimalSections 10000 < 1573 := by
  constructor
  · rw [lt_optimalSections_iff (by norm_num) (by norm_num)]
    have hlog : Real.log 1572 ≤ Real.log 1500 + 6 / 125 := by
      have hdiv : Real.log (1572 / 1500) ≤ (1572 : ℝ) / 1500 - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num)] at hdiv
      linarith
    rw [log_1500_eq] at hlog
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  · rw [optimalSections_lt_iff (by norm_num) (by norm_num)]
    have hlog : Real.log 1500 + 73 / 1573 ≤ Real.log 1573 := by
      have hdiv : 1 - ((1573 : ℝ) / 1500)⁻¹ ≤ Real.log (1573 / 1500) :=
        Real.one_sub_inv_le_log_of_pos (by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num)] at hdiv
      linarith
    rw [log_1500_eq] at hlog
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]

/-- Rigorous endpoint and extremum bounds across the plotted domain `Set.Icc (1 / 100 : ℝ) 10000`
of Figures 1 and 2 (`N_min` vs `R` and `RelEff` vs `R`):
* `2.728 < optimalSections (1 / 100) < 2.729` and `1572 < optimalSections 10000 < 1573`;
* `0.940 < relEff (1 / 100) < 0.942` and `0.1089 < relEff 10000 < 0.1091`;
* `relEff` attains its global minimum on `[1 / 100, 10000]` at the right endpoint `R = 10000`. -/
theorem figure1_figure2_range_bounds :
    2728 / 1000 < optimalSections (1 / 100) ∧
      optimalSections (1 / 100) < 2729 / 1000 ∧
      1572 < optimalSections 10000 ∧
      optimalSections 10000 < 1573 ∧
      940 / 1000 < relEff (1 / 100) ∧
      relEff (1 / 100) < 942 / 1000 ∧
      1089 / 10000 < relEff 10000 ∧
      relEff 10000 < 1091 / 10000 ∧
      IsMinOn relEff (Set.Icc (1 / 100) 10000) 10000 := by
  obtain ⟨hopt_low_gt, hopt_low_lt⟩ := optimalSections_point_zero_one_bounds
  obtain ⟨hopt_hi_gt, hopt_hi_lt⟩ := optimalSections_10000_bounds
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  have hrel_low_gt : 940 / 1000 < relEff (1 / 100) := by
    rw [relEff_eq_optimalSections_mul_log_two_div (by norm_num), lt_div_iff₀ (by norm_num)]
    nlinarith
  have hrel_low_lt : relEff (1 / 100) < 942 / 1000 := by
    rw [relEff_eq_optimalSections_mul_log_two_div (by norm_num), div_lt_iff₀ (by norm_num)]
    nlinarith
  have hrel_hi_gt : 1089 / 10000 < relEff 10000 := by
    rw [relEff_eq_optimalSections_mul_log_two_div (by norm_num), lt_div_iff₀ (by norm_num)]
    nlinarith
  have hrel_hi_lt : relEff 10000 < 1091 / 10000 := by
    rw [relEff_eq_optimalSections_mul_log_two_div (by norm_num), div_lt_iff₀ (by norm_num)]
    nlinarith
  have hmin : IsMinOn relEff (Set.Icc (1 / 100) 10000) 10000 := by
    intro R hR
    have hR0 : 0 < R := by
      have hlo : (1 / 100 : ℝ) ≤ R := hR.1
      linarith
    exact strictAntiOn_relEff.antitoneOn hR0 (by norm_num) hR.2
  exact ⟨hopt_low_gt, hopt_low_lt, hopt_hi_gt, hopt_hi_lt,
    hrel_low_gt, hrel_low_lt, hrel_hi_gt, hrel_hi_lt, hmin⟩

/-- Joint intended-domain satisfiability witness modeled on the first Table 1 benchmark
($f(x) = \sin x - \cos x$ on $[0, \pi / 2]$ with $m = 1$, $c = 273$, $R = 273$, and
$\mu = \mathrm{binary64MachineEps} = 2^{-52}$): verifies all standing hypotheses simultaneously,
continuous and discrete-integer global minimization of `physicalTime`, strict superiority over
bisection, the `relEff` identity, `0 < relEff 273 < 1`, and `80 < optimalSections 273 < 81`. -/
theorem table1_sin_cos_witness :
    let m : ℝ := 1
    let c : ℝ := 273
    let a : ℝ := 0
    let b : ℝ := Real.pi / 2
    let μ : ℝ := FloatingPoint.binary64MachineEps
    0 < m ∧ 0 < c ∧ a < b ∧ 0 < μ ∧ μ < b - a ∧
      IsMinOn (physicalTime m c a b μ) (Set.Ioi 1) (optimalSections (c / m)) ∧
      (∃ N_star : ℕ, 3 ≤ N_star ∧
        IsMinOn (fun N : ℕ ↦ physicalTime m c a b μ (N : ℝ)) {N : ℕ | 2 ≤ N} N_star ∧
        physicalTime m c a b μ (N_star : ℝ) < physicalTime m c a b μ 2) ∧
      physicalTime m c a b μ (optimalSections (c / m)) < physicalTime m c a b μ 2 ∧
      physicalTime m c a b μ (optimalSections (c / m)) / physicalTime m c a b μ 2 =
        relEff (c / m) ∧
      0 < relEff (c / m) ∧ relEff (c / m) < 1 ∧
      80 < optimalSections (c / m) ∧ optimalSections (c / m) < 81 := by
  intro m c a b μ
  have hm : 0 < m := by norm_num [m]
  have hc : 0 < c := by norm_num [c]
  have hab : a < b := by have hpi := Real.two_le_pi; dsimp [a, b]; linarith
  have hμ : 0 < μ := by
    rw [show μ = (2 : ℝ) ^ (-(52 : ℤ)) from FloatingPoint.binary64MachineEps_eq]; positivity
  have hμ_lt_one : μ < 1 := by
    have hz : (2 : ℝ) ^ (-(52 : ℤ)) < (2 : ℝ) ^ (0 : ℤ) :=
      zpow_lt_zpow_right₀ one_lt_two (by norm_num)
    simpa [μ, FloatingPoint.binary64MachineEps_eq] using hz
  have hba : μ < b - a := by have hpi := Real.two_le_pi; dsimp [a, b]; linarith
  have hR : 0 < c / m := div_pos hc hm
  have h80_lt : 80 < optimalSections (c / m) := by
    rw [show c / m = 273 by norm_num [c, m], lt_optimalSections_iff (by norm_num) (by norm_num)]
    have hlog80 : Real.log 80 = 4 * Real.log 2 + Real.log 5 := by
      have hmul : (80 : ℝ) = (2 : ℝ) ^ (4 : ℕ) * 5 := by norm_num
      rw [hmul, Real.log_mul (by positivity) (by norm_num), Real.log_pow]; ring
    rw [hlog80]; linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have h_lt_81 : optimalSections (c / m) < 81 := by
    rw [show c / m = 273 by norm_num [c, m], optimalSections_lt_iff (by norm_num) (by norm_num)]
    have hlog81 : Real.log 81 = 4 * Real.log 3 := by
      have hpow : (81 : ℝ) = (3 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [hpow, Real.log_pow]; ring
    rw [hlog81]; linarith [Real.log_three_gt_d9]
  refine ⟨hm, hc, hab, hμ, hba,
    isMinOn_physicalTime_optimalSections hm hc hμ hba,
    exists_isMinOn_nat_physicalTime hm hc hμ hba,
    physicalTime_optimalSections_lt hm hc hμ hba (by norm_num) (two_lt_optimalSections hR).ne,
    physicalTime_optimalSections_div_two_eq_relEff hm hc hμ hba,
    relEff_pos hR, relEff_lt_one hR, h80_lt, h_lt_81⟩

end Papers.arxiv_2303_03314
