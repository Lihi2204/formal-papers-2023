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

public import Papers.arxiv_2301_01041.MajoranaPhasePortrait

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Positive-Quadrant Barriers and Global Smooth Unstable Separatrix on $[0, 1]$

This module formalizes the positive-quadrant barrier and trapping theorems for the stable
manifold of the reduced Majorana equation and constructs the unique global smooth ($C^\infty$)
unstable separatrix on $[0, 1]$ analytic in a neighborhood of $t = 1$, establishing its global
positive-quadrant funnel bounds $1 < v(t) < 1 / \sqrt{t}$ and $1 - t^2 v(t) > 0$ on $[0, 1)$,
strictly negative derivative $v'(t) < 0$ on $[0, 1]$ (with $v'(0) = -8$), and global uniqueness on
$[a, 1]$ ($0 \le a < 1$) under standard Lean axioms.

## Main declarations

- **Positive-quadrant barrier theorems for the stable manifold**:
  `Papers.arxiv_2301_01041.majorana_stable_enters_upper_region`,
  `Papers.arxiv_2301_01041.majorana_stable_trapped_away_from_vAxis`.
- **Global smooth unstable separatrix on $[0, 1]$**:
  `Papers.arxiv_2301_01041.majoranaUnstableSol`,
  `Papers.arxiv_2301_01041.contDiffOn_majoranaUnstableSol`,
  `Papers.arxiv_2301_01041.analyticAt_majoranaUnstableSol_one`,
  `Papers.arxiv_2301_01041.majoranaUnstableSol_one`,
  `Papers.arxiv_2301_01041.deriv_majoranaUnstableSol_one`,
  `Papers.arxiv_2301_01041.majoranaUnstableSol_ode_on_Icc`,
  `Papers.arxiv_2301_01041.majoranaUnstableSol_funnel_bounds`,
  `Papers.arxiv_2301_01041.deriv_majoranaUnstableSol_neg_on_Icc`,
  `Papers.arxiv_2301_01041.eqOn_majoranaUnstableSol_Icc`.

## Source correspondence

- `main.tex` (`arXiv:2301.01041v1`), Section 4.1 (lines 922–934):
  positive-quadrant trapping of the stable manifold above $v = 1 / t^2$ away from $t = 0$, and
  global continuation of the unstable separatrix from $(1, 1)$ across the funnel
  $1 < v < 1 / \sqrt{t}$ to the $v$-axis $t = 0$.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff Nat NNReal

namespace Papers.arxiv_2301_01041

private lemma tendsto_slope_left_one {f : ℝ → ℝ} {f' : ℝ}
    (hd : HasDerivAt f f' 1) :
    Tendsto (fun t : ℝ ↦ (f t - f 1) / (t - 1)) (𝓝[<] 1) (𝓝 f') := by
  have hmap : Tendsto (fun t : ℝ ↦ t - 1) (𝓝[<] 1) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right (1 : ℝ)).tendsto 1).mono_left nhdsWithin_le_nhds |>.mono_right
        (by norm_num))
      (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦ sub_ne_zero.mpr (mem_Iio.mp ht).ne)
  refine (hd.tendsto_slope_zero.comp hmap).congr fun t ↦ ?_
  simp only [Function.comp_apply, smul_eq_mul, inv_mul_eq_div]
  rw [add_sub_cancel]

/-- **Stable separatrix enters the upper barrier region `v > 1 / t ^ 2` for `t < 1` near `1`**:
for any solution `v` through `(1, 1)` with stable slope `majoranaStableSlope = -9 - √73`, there is
a punctured left neighborhood of `1` on which `0 < t`, `1 / t ^ 2 < v t`, and hence
`1 < t ^ 2 * v t` and `1 < t * v t ^ 2`. -/
theorem majorana_stable_enters_upper_region {v : ℝ → ℝ}
    (hsl : Tendsto (fun t ↦ (v t - 1) / (t - 1)) (𝓝[<] 1) (𝓝 majoranaStableSlope)) :
    ∀ᶠ t in 𝓝[<] 1, 0 < t ∧ 1 / t ^ 2 < v t ∧ 1 < t ^ 2 * v t ∧ 1 < t * v t ^ 2 := by
  have hlt_sl : majoranaStableSlope < -3 := by
    linarith [majorana_eigenvalue_and_slope_bounds.2.2.2.2.2.2]
  have hinv_sl : Tendsto (fun t : ℝ ↦ ((1 / t ^ 2) - 1) / (t - 1)) (𝓝[<] 1) (𝓝 (-2)) := by
    have hd : HasDerivAt (fun t : ℝ ↦ 1 / t ^ 2) (-2) 1 := by
      have h1 := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).div ((hasDerivAt_id (1 : ℝ)).pow 2)
        (by norm_num)
      exact h1.congr_deriv (by norm_num)
    simpa using tendsto_slope_left_one hd
  have h1 : ∀ᶠ t in 𝓝[<] 1, (v t - 1) / (t - 1) < -3 :=
    hsl.eventually (gt_mem_nhds hlt_sl)
  have h2 : ∀ᶠ t : ℝ in 𝓝[<] 1, (-5 / 2 : ℝ) < ((1 / t ^ 2) - 1) / (t - 1) :=
    hinv_sl.eventually (lt_mem_nhds (by norm_num : (-5 / 2 : ℝ) < -2))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one, h1, h2] with t ht h1t h2t
  have ht_pos : 0 < t := ht.1
  have ht_lt : t < 1 := ht.2
  have hneg : t - 1 < 0 := sub_neg.mpr ht_lt
  have hdiff_q : (v t - 1) / (t - 1) < ((1 / t ^ 2) - 1) / (t - 1) := by linarith
  have hmul := mul_lt_mul_of_neg_right hdiff_q hneg
  rw [div_mul_cancel₀ _ hneg.ne, div_mul_cancel₀ _ hneg.ne] at hmul
  have hv_gt : 1 / t ^ 2 < v t := by linarith
  have ht2v : 1 < t ^ 2 * v t := by
    have hpos2 : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    calc (1 : ℝ) = t ^ 2 * (1 / t ^ 2) := by field_simp [ht_pos.ne']
      _ < t ^ 2 * v t := mul_lt_mul_of_pos_left hv_gt hpos2
  have htv2 : 1 < t * v t ^ 2 := by
    have h1_lt : 1 / t ^ 3 < t * v t ^ 2 := by
      have hsq : (1 / t ^ 2) ^ 2 < v t ^ 2 :=
        pow_lt_pow_left₀ hv_gt (by positivity) (by decide)
      calc 1 / t ^ 3 = t * (1 / t ^ 2) ^ 2 := by field_simp [ht_pos.ne']
        _ < t * v t ^ 2 := mul_lt_mul_of_pos_left hsq ht_pos
    have ht3_lt : t ^ 3 < 1 := by
      simpa using pow_lt_pow_left₀ ht_lt ht_pos.le (by decide : 3 ≠ 0)
    have hgt1 : 1 < 1 / t ^ 3 := (one_lt_div (pow_pos ht_pos 3)).mpr ht3_lt
    linarith
  exact ⟨ht_pos, hv_gt, ht2v, htv2⟩

/-- **Stable-manifold positive-quadrant trapping and exclusion of `t = 0`**:
if a solution `v` of the reduced Majorana ODE on `(t₀, t₁]` (`0 ≤ t₀ < t₁ < 1`), continuous on
`[t₀, t₁]`, lies above the `t`-nullcline at `t₁` (`1 / t₁ ^ 2 < v t₁`), then `v` remains strictly
trapped above `1 / t ^ 2` with `deriv v t < 0` throughout `(t₀, t₁]`, and in particular `t₀ ≠ 0`
(the branch cannot reach the `v`-axis `t = 0` at any finite height). -/
theorem majorana_stable_trapped_away_from_vAxis {v : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁ : t₁ < 1)
    (hv_cont : ContinuousOn v (Icc t₀ t₁))
    (hode : ∀ t ∈ Ioc t₀ t₁, DifferentiableAt ℝ v t ∧
      majoranaG (t, v t) * deriv v t = majoranaF (t, v t))
    (hv₁ : 1 / t₁ ^ 2 < v t₁) :
    (∀ t ∈ Ioc t₀ t₁, 1 / t ^ 2 < v t ∧ deriv v t < 0) ∧ t₀ ≠ 0 := by
  have htrap : ∀ t ∈ Ioc t₀ t₁, 1 / t ^ 2 < v t := by
    by_contra! hbad
    obtain ⟨tb, htb_mem, htb_le⟩ := hbad
    have htb_pos : 0 < tb := lt_of_le_of_lt ht₀ htb_mem.1
    have htb_lt : tb < t₁ := lt_of_le_of_ne htb_mem.2 fun heq ↦ by
      rw [heq] at htb_le; linarith
    let g : ℝ → ℝ := fun t ↦ v t - 1 / t ^ 2
    have hg_cont : ContinuousOn g (Icc tb t₁) := by
      refine (hv_cont.mono (Icc_subset_Icc htb_mem.1.le le_rfl)).sub ?_
      exact continuousOn_const.div (continuousOn_id.pow 2) fun t ht ↦
        pow_ne_zero 2 (lt_of_lt_of_le htb_pos ht.1).ne'
    let S : Set ℝ := {t ∈ Icc tb t₁ | g t ≤ 0}
    have hS_closed : IsClosed S :=
      isClosed_Icc.isClosed_le hg_cont continuousOn_const
    have hS_bdd : BddAbove S := ⟨t₁, fun t ht ↦ ht.1.2⟩
    have hS_ne : S.Nonempty := ⟨tb, ⟨le_rfl, htb_lt.le⟩, sub_nonpos.mpr htb_le⟩
    let c := sSup S
    have hc_mem : c ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hc_pos : 0 < c := lt_of_lt_of_le htb_pos hc_mem.1.1
    have hc_lt : c < t₁ := lt_of_le_of_ne hc_mem.1.2 fun heq ↦ by
      have : g t₁ ≤ 0 := heq ▸ hc_mem.2
      dsimp [g] at this; linarith
    have hc_eq0 : g c = 0 := by
      refine le_antisymm hc_mem.2 ?_
      by_contra! hneg
      have hcont_c : ContinuousWithinAt g (Icc tb t₁) c := hg_cont c hc_mem.1
      have hev : ∀ᶠ t in 𝓝[Icc tb t₁] c, g t < 0 := hcont_c.eventually (gt_mem_nhds hneg)
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
      let t' := min (c + r / 2) t₁
      have hct' : c < t' := lt_min (by linarith) hc_lt
      have ht'_Icc : t' ∈ Icc tb t₁ := ⟨hc_mem.1.1.trans hct'.le, min_le_right _ _⟩
      have ht'_ball : t' ∈ ball c r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_left (c + r / 2) t₁]
      have ht'_S : t' ∈ S := ⟨ht'_Icc, (hball t' ht'_ball ht'_Icc).le⟩
      exact absurd (le_csSup hS_bdd ht'_S) (not_le.mpr hct')
    have hvc : v c = 1 / c ^ 2 := by dsimp [g] at hc_eq0; linarith
    have hc_Ioc : c ∈ Ioc t₀ t₁ := ⟨lt_of_lt_of_le htb_mem.1 hc_mem.1.1, hc_lt.le⟩
    have hode_c := (hode c hc_Ioc).2
    have hGc : majoranaG (c, v c) = 0 := by
      rw [majoranaG_apply, hvc]; field_simp [hc_pos.ne']; ring
    rw [hGc, zero_mul] at hode_c
    have hFc : majoranaF (c, v c) > 0 := by
      rw [majoranaF_apply, hvc]
      have hc3_pos : 0 < c ^ 3 := pow_pos hc_pos 3
      have hc3_lt : c ^ 3 < 1 := by
        simpa using pow_lt_pow_left₀ (hc_lt.trans ht₁) hc_pos.le (by decide : 3 ≠ 0)
      have h1 : c * (1 / c ^ 2) ^ 2 = 1 / c ^ 3 := by field_simp [hc_pos.ne']
      rw [h1]
      have : 1 < 1 / c ^ 3 := (one_lt_div hc3_pos).mpr hc3_lt
      linarith
    linarith
  have hder_neg : ∀ t ∈ Ioc t₀ t₁, deriv v t < 0 := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_le_of_lt ht₀ ht.1
    have ht_lt1 : t < 1 := lt_of_le_of_lt ht.2 ht₁
    have hv_gt := htrap t ht
    have hG_neg : majoranaG (t, v t) < 0 := by
      rw [majoranaG_apply]
      have : 1 < t ^ 2 * v t := by
        calc (1 : ℝ) = t ^ 2 * (1 / t ^ 2) := by field_simp [ht_pos.ne']
          _ < t ^ 2 * v t := mul_lt_mul_of_pos_left hv_gt (sq_pos_of_pos ht_pos)
      linarith
    have hF_pos : 0 < majoranaF (t, v t) := by
      rw [majoranaF_apply]
      have hsq : (1 / t ^ 2) ^ 2 < v t ^ 2 :=
        pow_lt_pow_left₀ hv_gt (by positivity) (by decide)
      have h1 : 1 / t ^ 3 < t * v t ^ 2 := by
        calc 1 / t ^ 3 = t * (1 / t ^ 2) ^ 2 := by field_simp [ht_pos.ne']
          _ < t * v t ^ 2 := mul_lt_mul_of_pos_left hsq ht_pos
      have ht3_lt : t ^ 3 < 1 := by
        simpa using pow_lt_pow_left₀ ht_lt1 ht_pos.le (by decide : 3 ≠ 0)
      have hgt1 : 1 < 1 / t ^ 3 := (one_lt_div (pow_pos ht_pos 3)).mpr ht3_lt
      linarith
    have hode_t := (hode t ht).2
    by_contra! hnonneg
    have : majoranaG (t, v t) * deriv v t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hG_neg.le hnonneg
    linarith
  refine ⟨fun t ht ↦ ⟨htrap t ht, hder_neg t ht⟩, ?_⟩
  intro ht0_eq
  subst ht0_eq
  have hv0_cont : ContinuousWithinAt v (Icc 0 t₁) 0 := hv_cont 0 ⟨le_rfl, ht₀₁.le⟩
  have hlt_v0 : v 0 < |v 0| + 2 := by linarith [le_abs_self (v 0)]
  have hev0 : ∀ᶠ x in 𝓝[Icc 0 t₁] 0, v x < |v 0| + 2 :=
    hv0_cont.eventually (gt_mem_nhds hlt_v0)
  rw [eventually_nhdsWithin_iff] at hev0
  obtain ⟨B, hB_pos, hB⟩ := Metric.eventually_nhds_iff_ball.mp hev0
  let M : ℝ := max (|v 0| + 2) 1
  have hM_pos : 0 < M := lt_max_of_lt_right zero_lt_one
  let τ : ℝ := min (t₁ / 2) (min (B / 2) (1 / (2 * Real.sqrt M)))
  have ht1_pos : 0 < t₁ := ht₀₁
  have hτ_pos : 0 < τ := lt_min (half_pos ht1_pos)
    (lt_min (half_pos hB_pos) (div_pos zero_lt_one (by positivity)))
  have hτ_Ioc : τ ∈ Ioc 0 t₁ := ⟨hτ_pos, (min_le_left _ _).trans (half_lt_self ht1_pos).le⟩
  have hτ_ball : τ ∈ ball 0 B := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hτ_pos]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hB_pos)
  have hvτ_lt : v τ < M :=
    (hB τ hτ_ball ⟨hτ_pos.le, hτ_Ioc.2⟩).trans_le (le_max_left _ _)
  have hτ_le_inv : τ ≤ 1 / (2 * Real.sqrt M) := (min_le_right _ _).trans (min_le_right _ _)
  have hτ2_le : τ ^ 2 ≤ 1 / (4 * M) := by
    calc τ ^ 2 ≤ (1 / (2 * Real.sqrt M)) ^ 2 :=
        pow_le_pow_left₀ hτ_pos.le hτ_le_inv 2
      _ = 1 / (4 * M) := by
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hM_pos.le]; ring
  have hvτ_gt : 4 * M ≤ 1 / τ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hτ_pos)]
    calc 4 * M * τ ^ 2 ≤ 4 * M * (1 / (4 * M)) :=
        mul_le_mul_of_nonneg_left hτ2_le (by positivity)
      _ = 1 := by field_simp [hM_pos.ne']
  have := htrap τ hτ_Ioc
  linarith

/-! #### Construction of the global unstable separatrix on `[0, 1]` -/

private lemma sdiff_Ici_singleton (c : ℝ) : Ici c \ {c} = Ioi c := by
  ext x; simp [lt_iff_le_and_ne]

private lemma majorana_unstable_funnel_apriori {v : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁_half : 1 / 2 ≤ t₁) (ht₁ : t₁ < 1)
    (hv_cont : ContinuousOn v (Icc t₀ t₁))
    (hode : ∀ t ∈ Icc t₀ t₁, DifferentiableWithinAt ℝ v (Icc t₀ t₁) t ∧
      0 < majoranaG (t, v t) ∧
      HasDerivWithinAt v (majoranaF (t, v t) / majoranaG (t, v t)) (Icc t₀ t₁) t)
    (hv₁_gt : 1 < v t₁) (hv₁_lt : v t₁ < 1 / Real.sqrt t₁) :
    ∀ t ∈ Icc t₀ t₁,
      1 < v t ∧ (0 < t → v t < 1 / Real.sqrt t) ∧
        1 - t₁ * Real.sqrt t₁ < majoranaG (t, v t) ∧ v t < 11 := by
  have ht₁_pos : 0 < t₁ := by linarith
  have hsqrt_id : ∀ x : ℝ, 0 < x → x ^ 2 * (1 / Real.sqrt x) = x * Real.sqrt x := fun x hx ↦ by
    have hrt : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    rw [mul_one_div, div_eq_iff hrt]
    calc x ^ 2 = x * x := by ring
      _ = x * (Real.sqrt x * Real.sqrt x) := by rw [Real.mul_self_sqrt hx.le]
      _ = x * Real.sqrt x * Real.sqrt x := by ring
  have hupper_sqrt : ∀ t ∈ Icc t₀ t₁, 0 < t → v t < 1 / Real.sqrt t := by
    intro t ht ht_pos
    by_contra! hge
    let g : ℝ → ℝ := fun x ↦ v x - 1 / Real.sqrt x
    have hg_cont : ContinuousOn g (Icc t t₁) := by
      refine (hv_cont.mono (Icc_subset_Icc ht.1 le_rfl)).sub ?_
      exact continuousOn_const.div Real.continuous_sqrt.continuousOn fun x hx ↦
        (Real.sqrt_pos.mpr (lt_of_lt_of_le ht_pos hx.1)).ne'
    let S : Set ℝ := {x ∈ Icc t t₁ | 0 ≤ g x}
    have hS_closed : IsClosed S := isClosed_Icc.isClosed_le continuousOn_const hg_cont
    have hS_bdd : BddAbove S := ⟨t₁, fun x hx ↦ hx.1.2⟩
    have hS_ne : S.Nonempty := ⟨t, ⟨le_rfl, ht.2⟩, sub_nonneg.mpr hge⟩
    let c := sSup S
    have hc_mem : c ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hc_pos : 0 < c := lt_of_lt_of_le ht_pos hc_mem.1.1
    have hc_lt : c < t₁ := lt_of_le_of_ne hc_mem.1.2 fun heq ↦ by
      have : 0 ≤ g t₁ := heq ▸ hc_mem.2
      dsimp [g] at this; linarith
    have hc_eq0 : g c = 0 := by
      refine le_antisymm ?_ hc_mem.2
      by_contra! hpos
      have hev := (hg_cont c hc_mem.1).eventually (lt_mem_nhds hpos)
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
      let x' := min (c + r / 2) t₁
      have hcx' : c < x' := lt_min (by linarith) hc_lt
      have hx'_Icc : x' ∈ Icc t t₁ := ⟨hc_mem.1.1.trans hcx'.le, min_le_right _ _⟩
      have hx'_ball : x' ∈ ball c r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_left (c + r / 2) t₁]
      exact absurd (le_csSup hS_bdd ⟨hx'_Icc, (hball x' hx'_ball hx'_Icc).le⟩) (not_le.mpr hcx')
    have hvc : v c = 1 / Real.sqrt c := by dsimp [g] at hc_eq0; linarith
    have hc_Icc : c ∈ Icc t₀ t₁ := ⟨ht.1.trans hc_mem.1.1, hc_lt.le⟩
    have hFc : majoranaF (c, v c) = 0 := by
      rw [majoranaF_apply, hvc, div_pow, one_pow, Real.sq_sqrt hc_pos.le,
        mul_one_div_cancel hc_pos.ne', sub_self, mul_zero]
    have hd_v_right : HasDerivWithinAt v 0 (Ici c) c := by
      have hd : HasDerivWithinAt v 0 (Icc c t₁) c := by
        have h0 := (hode c hc_Icc).2.2.mono
          (fun x (hx : x ∈ Icc c t₁) ↦ ⟨hc_Icc.1.trans hx.1, hx.2⟩)
        rwa [hFc, zero_div] at h0
      exact hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hc_lt)
    have hd_sq_at : HasDerivAt (fun x : ℝ ↦ 1 / Real.sqrt x)
        (-1 / (2 * c * Real.sqrt c)) c := by
      have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt c)) c := Real.hasDerivAt_sqrt hc_pos.ne'
      have hdiv := (hasDerivAt_const c (1 : ℝ)).div hs (Real.sqrt_pos.mpr hc_pos).ne'
      exact hdiv.congr_deriv (by
        have hrt : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
        rw [Real.sq_sqrt hc_pos.le]; field_simp [hrt, hc_pos.ne']; ring)
    have hd_g : HasDerivWithinAt g (1 / (2 * c * Real.sqrt c)) (Ici c) c :=
      (hd_v_right.sub hd_sq_at.hasDerivWithinAt).congr_deriv (by ring)
    have hd_pos : 0 < 1 / (2 * c * Real.sqrt c) :=
      div_pos zero_lt_one (mul_pos (mul_pos zero_lt_two hc_pos) (Real.sqrt_pos.mpr hc_pos))
    have hsl : Tendsto (slope g c) (𝓝[>] c) (𝓝 (1 / (2 * c * Real.sqrt c))) := by
      have h := hasDerivWithinAt_iff_tendsto_slope.mp hd_g
      rwa [sdiff_Ici_singleton] at h
    have hev_pos : ∀ᶠ x in 𝓝[>] c, 0 < slope g c x := hsl.eventually (lt_mem_nhds hd_pos)
    rw [eventually_nhdsWithin_iff] at hev_pos
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev_pos
    let x' := min (c + r / 2) t₁
    have hcx' : c < x' := lt_min (by linarith) hc_lt
    have hx'_ball : x' ∈ ball c r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left (c + r / 2) t₁]
    have hsl_x' : 0 < (g x' - g c) / (x' - c) := by
      simpa [slope_def_field] using hball x' hx'_ball hcx'
    have hgx'_pos : 0 < g x' := by
      have := mul_pos hsl_x' (sub_pos.mpr hcx')
      rw [div_mul_cancel₀ _ (sub_pos.mpr hcx').ne', hc_eq0, sub_zero] at this
      exact this
    have hx'_Icc : x' ∈ Icc t t₁ := ⟨hc_mem.1.1.trans hcx'.le, min_le_right _ _⟩
    exact absurd (le_csSup hS_bdd ⟨hx'_Icc, hgx'_pos.le⟩) (not_le.mpr hcx')
  have hG_lb : ∀ t ∈ Icc t₀ t₁, 1 - t₁ * Real.sqrt t₁ < majoranaG (t, v t) := by
    intro t ht
    rw [majoranaG_apply]
    rcases eq_or_lt_of_le (ht₀.trans ht.1) with ht0_eq | ht_pos
    · rw [← ht0_eq]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
        sub_zero]
      have hpos_prod : 0 < t₁ * Real.sqrt t₁ := mul_pos ht₁_pos (Real.sqrt_pos.mpr ht₁_pos)
      linarith
    · have hv_ub := hupper_sqrt t ht ht_pos
      have ht2v_lt : t ^ 2 * v t < t * Real.sqrt t := by
        calc t ^ 2 * v t < t ^ 2 * (1 / Real.sqrt t) :=
            mul_lt_mul_of_pos_left hv_ub (sq_pos_of_pos ht_pos)
          _ = t * Real.sqrt t := hsqrt_id t ht_pos
      have hmono : t * Real.sqrt t ≤ t₁ * Real.sqrt t₁ :=
        mul_le_mul ht.2 (Real.sqrt_le_sqrt ht.2) (Real.sqrt_nonneg _) ht₁_pos.le
      linarith
  have hlower_one : ∀ t ∈ Icc t₀ t₁, 1 < v t := by
    intro t ht
    by_contra! hle
    let S : Set ℝ := {x ∈ Icc t t₁ | v x ≤ 1}
    have hS_closed : IsClosed S :=
      isClosed_Icc.isClosed_le (hv_cont.mono (Icc_subset_Icc ht.1 le_rfl)) continuousOn_const
    have hS_bdd : BddAbove S := ⟨t₁, fun x hx ↦ hx.1.2⟩
    have hS_ne : S.Nonempty := ⟨t, ⟨le_rfl, ht.2⟩, hle⟩
    let c := sSup S
    have hc_mem : c ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have hc_lt : c < t₁ := lt_of_le_of_ne hc_mem.1.2 fun heq ↦ by
      have : v t₁ ≤ 1 := heq ▸ hc_mem.2; linarith
    have hvc : v c = 1 := by
      refine le_antisymm hc_mem.2 ?_
      by_contra! hlt1
      have hev := (hv_cont c ⟨ht.1.trans hc_mem.1.1, hc_lt.le⟩).eventually (gt_mem_nhds hlt1)
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
      let x' := min (c + r / 2) t₁
      have hcx' : c < x' := lt_min (by linarith) hc_lt
      have hx'_Icc0 : x' ∈ Icc t₀ t₁ := ⟨ht.1.trans (hc_mem.1.1.trans hcx'.le), min_le_right _ _⟩
      have hx'_Icc : x' ∈ Icc t t₁ := ⟨hc_mem.1.1.trans hcx'.le, min_le_right _ _⟩
      have hx'_ball : x' ∈ ball c r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_left (c + r / 2) t₁]
      exact absurd (le_csSup hS_bdd ⟨hx'_Icc, (hball x' hx'_ball hx'_Icc0).le⟩) (not_le.mpr hcx')
    have hc_Icc : c ∈ Icc t₀ t₁ := ⟨ht.1.trans hc_mem.1.1, hc_lt.le⟩
    have hc_lt1 : c < 1 := hc_lt.trans ht₁
    have hFc_neg : majoranaF (c, v c) < 0 := by
      rw [majoranaF_apply, hvc]; linarith
    have hGc_pos : 0 < majoranaG (c, v c) := (hode c hc_Icc).2.1
    have hslope_neg : majoranaF (c, v c) / majoranaG (c, v c) < 0 :=
      div_neg_of_neg_of_pos hFc_neg hGc_pos
    have hd_right : HasDerivWithinAt v (majoranaF (c, v c) / majoranaG (c, v c)) (Ici c) c :=
      ((hode c hc_Icc).2.2.mono
        (fun x (hx : x ∈ Icc c t₁) ↦ ⟨hc_Icc.1.trans hx.1, hx.2⟩)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE hc_lt)
    have hsl : Tendsto (slope v c) (𝓝[>] c)
        (𝓝 (majoranaF (c, v c) / majoranaG (c, v c))) := by
      have h := hasDerivWithinAt_iff_tendsto_slope.mp hd_right
      rwa [sdiff_Ici_singleton] at h
    have hev_neg : ∀ᶠ x in 𝓝[>] c, slope v c x < 0 := hsl.eventually (gt_mem_nhds hslope_neg)
    rw [eventually_nhdsWithin_iff] at hev_neg
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev_neg
    let x' := min (c + r / 2) t₁
    have hcx' : c < x' := lt_min (by linarith) hc_lt
    have hx'_ball : x' ∈ ball c r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left (c + r / 2) t₁]
    have hsl_x' : (v x' - v c) / (x' - c) < 0 := by
      simpa [slope_def_field] using hball x' hx'_ball hcx'
    have hvx'_lt : v x' < 1 := by
      have := mul_neg_of_neg_of_pos hsl_x' (sub_pos.mpr hcx')
      rw [div_mul_cancel₀ _ (sub_pos.mpr hcx').ne', hvc] at this
      linarith
    have hx'_Icc : x' ∈ Icc t t₁ := ⟨hc_mem.1.1.trans hcx'.le, min_le_right _ _⟩
    exact absurd (le_csSup hS_bdd ⟨hx'_Icc, hvx'_lt.le⟩) (not_le.mpr hcx')
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhalf_ub : ∀ x ∈ Icc t₀ t₁, 1 / 2 ≤ x → v x < 2 := fun x hx hxh ↦ by
    have hx_pos : 0 < x := by linarith
    have hv_ub := hupper_sqrt x hx hx_pos
    have hrt : 1 / Real.sqrt 2 ≤ Real.sqrt x := by
      have h12 : Real.sqrt (1 / 2) ≤ Real.sqrt x := Real.sqrt_le_sqrt hxh
      rwa [Real.sqrt_div zero_le_one, Real.sqrt_one] at h12
    have hub2 : 1 / Real.sqrt x ≤ Real.sqrt 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hx_pos)]
      have := mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg 2)
      rwa [mul_one_div_cancel (Real.sqrt_pos.mpr zero_lt_two).ne'] at this
    linarith
  have hupper_11 : ∀ t ∈ Icc t₀ t₁, v t < 11 := by
    intro t ht
    by_cases ht_half : 1 / 2 ≤ t
    · linarith [hhalf_ub t ht ht_half]
    · push Not at ht_half
      have hhalf_Icc : (1 / 2 : ℝ) ∈ Icc t₀ t₁ := ⟨ht.1.trans ht_half.le, ht₁_half⟩
      have hv_half : v (1 / 2) < 2 := hhalf_ub (1 / 2) hhalf_Icc le_rfl
      have hsub_Icc : Icc t (1 / 2) ⊆ Icc t₀ t₁ := Icc_subset_Icc ht.1 ht₁_half
      have hdiff_Ioo : DifferentiableOn ℝ v (Ioo t (1 / 2)) := fun x hx ↦
        ((hode x (hsub_Icc (Ioo_subset_Icc_self hx))).2.2.differentiableWithinAt.mono
          (Ioo_subset_Icc_self.trans hsub_Icc))
      obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope v ht_half (hv_cont.mono hsub_Icc) hdiff_Ioo
      have hc_Icc : c ∈ Icc t₀ t₁ := hsub_Icc (Ioo_subset_Icc_self hc)
      have hc_pos : 0 < c := lt_of_le_of_lt (ht₀.trans ht.1) hc.1
      have hd_c : deriv v c = majoranaF (c, v c) / majoranaG (c, v c) :=
        ((hode c hc_Icc).2.2.hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt ht.1 hc.1) (lt_of_lt_of_le hc.2 ht₁_half))).deriv
      have hGc_gt : 1 / 2 < majoranaG (c, v c) := by
        rw [majoranaG_apply]
        have hvc_ub := hupper_sqrt c hc_Icc hc_pos
        have hc2v : c ^ 2 * v c < c * Real.sqrt c := by
          calc c ^ 2 * v c < c ^ 2 * (1 / Real.sqrt c) :=
              mul_lt_mul_of_pos_left hvc_ub (sq_pos_of_pos hc_pos)
            _ = c * Real.sqrt c := hsqrt_id c hc_pos
        have hc_rt : Real.sqrt c < 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hc_pos.le (by linarith [hc.2])
        have : c * Real.sqrt c < (1 / 2) * 1 :=
          mul_lt_mul'' hc.2 hc_rt hc_pos.le (Real.sqrt_nonneg _)
        linarith
      have hFc_ge : -8 ≤ majoranaF (c, v c) := by
        rw [majoranaF_apply]
        nlinarith [mul_nonneg hc_pos.le (sq_nonneg (v c))]
      have hder_ge : -16 ≤ deriv v c := by
        rw [hd_c, le_div_iff₀ (by linarith : 0 < majoranaG (c, v c))]
        linarith
      have hpos_len : 0 < 1 / 2 - t := sub_pos.mpr ht_half
      have hmul := mul_le_mul_of_nonneg_right hder_ge hpos_len.le
      rw [hmv, div_mul_cancel₀ _ hpos_len.ne'] at hmul
      have ht_nn : 0 ≤ t := ht₀.trans ht.1
      linarith
  exact fun t ht ↦ ⟨hlower_one t ht, hupper_sqrt t ht, hG_lb t ht, hupper_11 t ht⟩

private lemma exists_backward_continuation_from_funnel {t₁ v₁ : ℝ}
    (ht₁_half : 1 / 2 ≤ t₁) (ht₁_lt : t₁ < 1)
    (hv₁_gt : 1 < v₁) (hv₁_lt : v₁ < 1 / Real.sqrt t₁) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ u t₁ = v₁ ∧
      (∀ᶠ t in 𝓝 t₁, 0 < majoranaG (t, u t) ∧
        HasDerivAt u (majoranaF (t, u t) / majoranaG (t, u t)) t) ∧
      ∀ t ∈ Icc 0 t₁,
        1 < u t ∧ (0 < t → u t < 1 / Real.sqrt t) ∧
          0 < majoranaG (t, u t) ∧
          HasDerivAt u (majoranaF (t, u t) / majoranaG (t, u t)) t := by
  have ht₁_pos : 0 < t₁ := by linarith
  have hrt1_lt : Real.sqrt t₁ < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht₁_pos.le ht₁_lt
  have hprod_lt1 : t₁ * Real.sqrt t₁ < 1 := by
    have := mul_lt_mul'' ht₁_lt hrt1_lt ht₁_pos.le (Real.sqrt_nonneg _)
    linarith
  let η : ℝ := (1 - t₁ * Real.sqrt t₁) / 2
  have hη_pos : 0 < η := half_pos (sub_pos.mpr hprod_lt1)
  let c₀ : ℝ := (2 * η + 4) / 2
  let rIn : ℝ := (4 - 2 * η) / 2
  let rOut : ℝ := rIn + η / 2
  have hrIn_pos : 0 < rIn := by
    dsimp [rIn, η]; nlinarith [mul_nonneg ht₁_pos.le (Real.sqrt_nonneg t₁)]
  have hrIn_lt : rIn < rOut := by dsimp [rOut]; linarith
  let ψ_bump : ContDiffBump c₀ := ⟨rIn, rOut, hrIn_pos, hrIn_lt⟩
  let χ_t : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 3 / 2, by norm_num, by norm_num⟩
  let χ_v : ContDiffBump (6 : ℝ) := ⟨5, 6, by norm_num, by norm_num⟩
  let W_v : ℝ × ℝ → ℝ := fun p ↦
    χ_t p.1 * χ_v p.2 * ψ_bump (majoranaG p) * (-majoranaF p / majoranaG p)
  have hW_v_smooth : ContDiff ℝ ∞ W_v := by
    rw [contDiff_iff_contDiffAt]
    intro p₀
    by_cases hG : majoranaG p₀ ≤ η / 2
    · have hev : ∀ᶠ p in 𝓝 p₀, majoranaG p < η :=
        (analyticAt_majoranaG p₀).continuousAt.eventually (gt_mem_nhds (by linarith))
      have hzero : W_v =ᶠ[𝓝 p₀] 0 := by
        filter_upwards [hev] with p hp
        dsimp only [W_v, Pi.zero_apply]
        have hdist : ψ_bump.rOut ≤ dist (majoranaG p) c₀ := by
          rw [Real.dist_eq]
          have hlt_c : majoranaG p < c₀ := by dsimp [c₀]; linarith
          rw [abs_of_neg (sub_neg.mpr hlt_c)]
          dsimp [ψ_bump, rOut, rIn, c₀]; linarith
        rw [ψ_bump.zero_of_le_dist hdist]; ring
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hzero
    · push Not at hG
      have hG_ne : majoranaG p₀ ≠ 0 := by linarith
      have hc1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ χ_t p.1) p₀ :=
        χ_t.contDiff.contDiffAt.comp p₀ contDiffAt_fst
      have hc2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ χ_v p.2) p₀ :=
        χ_v.contDiff.contDiffAt.comp p₀ contDiffAt_snd
      have hcG : ContDiffAt ℝ ∞ majoranaG p₀ := (analyticAt_majoranaG p₀).contDiffAt
      have hcF : ContDiffAt ℝ ∞ majoranaF p₀ := (analyticAt_majoranaF p₀).contDiffAt
      have hc3 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ ψ_bump (majoranaG p)) p₀ :=
        ψ_bump.contDiff.contDiffAt.comp p₀ hcG
      exact ((hc1.mul hc2).mul hc3).mul (hcF.neg.div hcG hG_ne)
  have hW_v_cpt : HasCompactSupport W_v := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 2) |>.prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 12))) fun p hp ↦ ?_
    dsimp only [W_v]
    by_cases h1 : p.1 ∈ Icc (-1 : ℝ) 2
    · have h2 : p.2 ∉ Icc (0 : ℝ) 12 := fun h2 ↦ hp ⟨h1, h2⟩
      have hdist : χ_v.rOut ≤ dist p.2 6 := by
        rw [Real.dist_eq]
        rw [mem_Icc, not_and_or] at h2
        rcases h2 with hlt | hgt
        · rw [abs_of_neg (by linarith)]; dsimp [χ_v]; linarith
        · rw [abs_of_pos (by linarith)]; dsimp [χ_v]; linarith
      rw [χ_v.zero_of_le_dist hdist]; ring
    · have hdist : χ_t.rOut ≤ dist p.1 (1 / 2) := by
        rw [Real.dist_eq]
        rw [mem_Icc, not_and_or] at h1
        rcases h1 with hlt | hgt
        · rw [abs_of_neg (by linarith)]; dsimp [χ_t]; linarith
        · rw [abs_of_pos (by linarith)]; dsimp [χ_t]; linarith
      rw [χ_t.zero_of_le_dist hdist]; ring
  have hW_v_c1 : ContDiff ℝ 1 W_v :=
    hW_v_smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  obtain ⟨K_v, hLip_v⟩ := hW_v_c1.lipschitzWith_of_hasCompactSupport hW_v_cpt one_ne_zero
  let W : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-1, W_v p)
  have hW_lip : LipschitzWith (max 0 K_v) W := (LipschitzWith.const (-1 : ℝ)).prodMk hLip_v
  have hW_smooth : ContDiff ℝ ((⊤ : ℕ∞) + 1) W := contDiff_const.prodMk hW_v_smooth
  let γ : ℝ → ℝ × ℝ := ODE.globalSolution W hW_lip (t₁, v₁)
  have hγ0 : γ 0 = (t₁, v₁) := ODE.globalSolution_zero W hW_lip (t₁, v₁)
  have hγ_der : ∀ s, HasDerivAt γ (W (γ s)) s := ODE.hasDerivAt_globalSolution W hW_lip (t₁, v₁)
  have hγ_smooth : ContDiff ℝ ∞ γ := by
    have hjoint := ODE.contDiff_globalSolution (n := ⊤) W hW_lip hW_smooth
    have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ∞ := by
      rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
    rw [htop] at hjoint
    exact hjoint.comp (contDiff_const.prodMk contDiff_id)
  have hγ_fst : ∀ s, (γ s).1 = t₁ - s := by
    intro s
    have hd : ∀ r, HasDerivAt (fun r ↦ (γ r).1 - (t₁ - r)) 0 r := fun r ↦ by
      have h1 : HasDerivAt (fun r ↦ (γ r).1) (-1) r := (hγ_der r).fst
      have h2 : HasDerivAt (fun r ↦ t₁ - r) (-1) r :=
        ((hasDerivAt_const r t₁).sub (hasDerivAt_id r)).congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have hconst := is_const_of_deriv_eq_zero
      (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) s 0
    have h0 : (γ 0).1 = t₁ := congrArg Prod.fst hγ0
    linarith
  let u : ℝ → ℝ := fun t ↦ (γ (t₁ - t)).2
  have hu_smooth : ContDiff ℝ ∞ u :=
    contDiff_snd.comp (hγ_smooth.comp (contDiff_const.sub contDiff_id))
  have hu_t1 : u t₁ = v₁ := by simp [u, hγ0]
  have hu_der : ∀ t, HasDerivAt u (-W_v (t, u t)) t := fun t ↦ by
    have hd2 : HasDerivAt (Prod.snd ∘ γ) (W_v (γ (t₁ - t))) (t₁ - t) := (hγ_der (t₁ - t)).snd
    have hlin : HasDerivAt (fun x ↦ t₁ - x) (-1) t :=
      ((hasDerivAt_const t t₁).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hcomp : HasDerivAt ((Prod.snd ∘ γ) ∘ fun x ↦ t₁ - x)
        (W_v (γ (t₁ - t)) * (-1)) t := hd2.comp t hlin
    have hpair : γ (t₁ - t) = (t, u t) := Prod.ext (by rw [hγ_fst]; ring) rfl
    rw [hpair] at hcomp
    exact hcomp.congr_deriv (by ring)
  have hW_eq_on_box : ∀ t ∈ Icc 0 1, u t ∈ Icc 1 11 → 2 * η ≤ majoranaG (t, u t) →
      -W_v (t, u t) = majoranaF (t, u t) / majoranaG (t, u t) := by
    intro t ht hut hG_ge
    have hχt : χ_t t = 1 := by
      apply χ_t.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp [χ_t]; constructor <;> linarith [ht.1, ht.2]
    have hχv : χ_v (u t) = 1 := by
      apply χ_v.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      dsimp [χ_v]; constructor <;> linarith [hut.1, hut.2]
    have hG_le4 : majoranaG (t, u t) ≤ 4 := by
      rw [majoranaG_apply]; nlinarith [sq_nonneg t, hut.1]
    have hψ : ψ_bump (majoranaG (t, u t)) = 1 := by
      apply ψ_bump.one_of_mem_closedBall
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      change -((4 - 2 * η) / 2) ≤ majoranaG (t, u t) - (2 * η + 4) / 2 ∧
        majoranaG (t, u t) - (2 * η + 4) / 2 ≤ (4 - 2 * η) / 2
      constructor <;> linarith [hG_ge, hG_le4]
    dsimp only [W_v]; rw [hχt, hχv, hψ]; ring
  have hv1_lt2 : v₁ < 2 := by
    have hrt : 1 / Real.sqrt 2 ≤ Real.sqrt t₁ := by
      have := Real.sqrt_le_sqrt ht₁_half
      rwa [Real.sqrt_div zero_le_one, Real.sqrt_one] at this
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hub : 1 / Real.sqrt t₁ ≤ Real.sqrt 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr ht₁_pos)]
      have := mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg 2)
      rwa [mul_one_div_cancel (Real.sqrt_pos.mpr zero_lt_two).ne'] at this
    linarith
  have hG_t1_gt : 2 * η < majoranaG (t₁, v₁) := by
    rw [majoranaG_apply]
    have ht2v1 : t₁ ^ 2 * v₁ < t₁ * Real.sqrt t₁ := by
      calc t₁ ^ 2 * v₁ < t₁ ^ 2 * (1 / Real.sqrt t₁) :=
          mul_lt_mul_of_pos_left hv₁_lt (sq_pos_of_pos ht₁_pos)
        _ = t₁ * Real.sqrt t₁ := by
          have hrt : Real.sqrt t₁ ≠ 0 := (Real.sqrt_pos.mpr ht₁_pos).ne'
          rw [mul_one_div, div_eq_iff hrt]
          calc t₁ ^ 2 = t₁ * t₁ := by ring
            _ = t₁ * (Real.sqrt t₁ * Real.sqrt t₁) := by rw [Real.mul_self_sqrt ht₁_pos.le]
            _ = t₁ * Real.sqrt t₁ * Real.sqrt t₁ := by ring
    dsimp [η]; linarith
  have hcontG_u : Continuous fun t ↦ majoranaG (t, u t) := by
    have hcu := hu_smooth.continuous
    simp_rw [majoranaG_apply]; fun_prop
  have hev_nhds_t1 : ∀ᶠ t in 𝓝 t₁, 0 < majoranaG (t, u t) ∧
      HasDerivAt u (majoranaF (t, u t) / majoranaG (t, u t)) t := by
    have h1 := Ioo_mem_nhds ht₁_pos ht₁_lt
    have hu_gt1 : 1 < u t₁ := by rwa [hu_t1]
    have hu_lt11 : u t₁ < 11 := by rw [hu_t1]; linarith
    have h2 := hu_smooth.continuous.continuousAt.eventually (Ioo_mem_nhds hu_gt1 hu_lt11)
    have h3 := hcontG_u.continuousAt.eventually
      (lt_mem_nhds (show 2 * η < majoranaG (t₁, u t₁) by rwa [hu_t1]))
    filter_upwards [h1, h2, h3] with t ht hut hGt
    have hd := hu_der t
    rw [hW_eq_on_box t (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hut) hGt.le] at hd
    exact ⟨by linarith, hd⟩
  have hstay : ∀ t ∈ Icc 0 t₁,
      1 < u t ∧ u t < 11 ∧ 2 * η < majoranaG (t, u t) := by
    by_contra! hbad
    obtain ⟨tb, htb_mem, htb_fail⟩ := hbad
    let Bad : Set ℝ := {t ∈ Icc 0 t₁ | u t ≤ 1 ∨ 11 ≤ u t ∨ majoranaG (t, u t) ≤ 2 * η}
    have hBad_closed : IsClosed Bad := by
      refine isClosed_Icc.inter ((isClosed_le hu_smooth.continuous continuous_const).union
        ((isClosed_le continuous_const hu_smooth.continuous).union
          (isClosed_le hcontG_u continuous_const)))
    have hBad_bdd : BddAbove Bad := ⟨t₁, fun t ht ↦ ht.1.2⟩
    have hBad_ne : Bad.Nonempty := ⟨tb, htb_mem, by
      by_contra! hall
      exact not_lt_of_ge (htb_fail hall.1 hall.2.1) hall.2.2⟩
    let t₀ := sSup Bad
    have ht₀_Bad : t₀ ∈ Bad := hBad_closed.csSup_mem hBad_ne hBad_bdd
    have ht₁_not_Bad : t₁ ∉ Bad := by
      rintro ⟨_, h1 | h2 | h3⟩
      · linarith [hu_t1]
      · linarith [hu_t1]
      · rw [hu_t1] at h3; linarith
    have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_Bad.1.2 fun heq ↦ ht₁_not_Bad (heq ▸ ht₀_Bad)
    have hgood_Ioc : ∀ t ∈ Ioc t₀ t₁,
        1 < u t ∧ u t < 11 ∧ 2 * η < majoranaG (t, u t) := fun t ht ↦ by
      by_contra! hf
      have ht_Bad : t ∈ Bad := ⟨⟨ht₀_Bad.1.1.trans ht.1.le, ht.2⟩, by
        by_contra! hall
        exact not_lt_of_ge (hf hall.1 hall.2.1) hall.2.2⟩
      exact absurd (le_csSup hBad_bdd ht_Bad) (not_le.mpr ht.1)
    have hbox_Icc : ∀ t ∈ Icc t₀ t₁, u t ∈ Icc 1 11 ∧ 2 * η ≤ majoranaG (t, u t) := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · have hlim_Ioi : ∀ᶠ x in 𝓝[>] t₀, x ∈ Ioc t₀ t₁ := Ioc_mem_nhdsGT ht₀_lt
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact ge_of_tendsto
            (hu_smooth.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (hlim_Ioi.mono fun x hx ↦ (hgood_Ioc x hx).1.le)
        · exact le_of_tendsto
            (hu_smooth.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (hlim_Ioi.mono fun x hx ↦ (hgood_Ioc x hx).2.1.le)
        · exact ge_of_tendsto (hcontG_u.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (hlim_Ioi.mono fun x hx ↦ (hgood_Ioc x hx).2.2.le)
      · have hg := hgood_Ioc t ⟨hgt, ht.2⟩
        exact ⟨⟨hg.1.le, hg.2.1.le⟩, hg.2.2.le⟩
    have hode_Icc : ∀ t ∈ Icc t₀ t₁, DifferentiableWithinAt ℝ u (Icc t₀ t₁) t ∧
        0 < majoranaG (t, u t) ∧
        HasDerivWithinAt u (majoranaF (t, u t) / majoranaG (t, u t)) (Icc t₀ t₁) t := by
      intro t ht
      have hb := hbox_Icc t ht
      have hd := (hu_der t).hasDerivWithinAt (s := Icc t₀ t₁)
      rw [hW_eq_on_box t ⟨ht₀_Bad.1.1.trans ht.1, ht.2.trans ht₁_lt.le⟩ hb.1 hb.2] at hd
      exact ⟨hd.differentiableWithinAt, by linarith [hb.2], hd⟩
    have hap := majorana_unstable_funnel_apriori ht₀_Bad.1.1 ht₁_half ht₁_lt
      hu_smooth.continuous.continuousOn hode_Icc
      (by rwa [hu_t1]) (by rwa [hu_t1]) t₀ ⟨le_rfl, ht₀_lt.le⟩
    have h2η : 2 * η = 1 - t₁ * Real.sqrt t₁ := by dsimp [η]; ring
    rcases ht₀_Bad.2 with h1 | h2 | h3
    · linarith [hap.1]
    · linarith [hap.2.2.2]
    · linarith [hap.2.2.1]
  have hode_0 : ∀ t ∈ Icc 0 t₁,
      0 < majoranaG (t, u t) ∧
      HasDerivAt u (majoranaF (t, u t) / majoranaG (t, u t)) t := by
    intro t ht
    have hs := hstay t ht
    have hd := hu_der t
    rw [hW_eq_on_box t ⟨ht.1, ht.2.trans ht₁_lt.le⟩ ⟨hs.1.le, hs.2.1.le⟩ hs.2.2.le] at hd
    exact ⟨by linarith [hs.2.2], hd⟩
  have hap0 := majorana_unstable_funnel_apriori le_rfl ht₁_half ht₁_lt
    hu_smooth.continuous.continuousOn
    (fun t ht ↦ ⟨(hode_0 t ht).2.differentiableAt.differentiableWithinAt,
      (hode_0 t ht).1, (hode_0 t ht).2.hasDerivWithinAt⟩)
    (by rwa [hu_t1]) (by rwa [hu_t1])
  exact ⟨u, hu_smooth, hu_t1, hev_nhds_t1, fun t ht ↦
    ⟨(hap0 t ht).1, (hap0 t ht).2.1, (hode_0 t ht).1, (hode_0 t ht).2⟩⟩

private lemma exists_global_majoranaUnstableSol :
    ∃ v : ℝ → ℝ, ContDiffOn ℝ ∞ v (Icc 0 1) ∧ AnalyticAt ℝ v 1 ∧
      v 1 = 1 ∧ deriv v 1 = majoranaUnstableSlope ∧
      (∀ t ∈ Icc 0 1,
        HasDerivWithinAt v (if t = 1 then majoranaUnstableSlope
          else majoranaF (t, v t) / majoranaG (t, v t)) (Icc 0 1) t ∧
        majoranaG (t, v t) * derivWithin v (Icc 0 1) t = majoranaF (t, v t)) ∧
      (∀ t ∈ Ico 0 1,
        1 < v t ∧ (0 < t → v t < 1 / Real.sqrt t) ∧ 0 < majoranaG (t, v t)) := by
  obtain ⟨v_loc, hv_loc, _⟩ := exists_unique_majorana_analytic_unstable
  have hv_ana : AnalyticAt ℝ v_loc 1 := hv_loc.1
  have hv1 : v_loc 1 = 1 := hv_loc.2.1
  have hd1 : deriv v_loc 1 = majoranaUnstableSlope := hv_loc.2.2.1
  have hhd1 : HasDerivAt v_loc majoranaUnstableSlope 1 := by
    rw [← hd1]; exact hv_ana.differentiableAt.hasDerivAt
  obtain ⟨r_ana, hr_ana, hana_ball⟩ := hv_ana.exists_ball_analyticOnNhd
  have hb := majorana_eigenvalue_and_slope_bounds
  have hsl_vloc : Tendsto (fun t ↦ (v_loc t - 1) / (t - 1)) (𝓝[<] 1)
      (𝓝 majoranaUnstableSlope) := by
    simpa [hv1] using tendsto_slope_left_one hhd1
  have hsl_sqrt : Tendsto (fun t : ℝ ↦ (1 / Real.sqrt t - 1) / (t - 1)) (𝓝[<] 1)
      (𝓝 (-1 / 2)) := by
    have hs1 : HasDerivAt (fun t : ℝ ↦ 1 / Real.sqrt t) (-1 / 2) 1 := by
      have hs := Real.hasDerivAt_sqrt one_ne_zero
      have hdiv := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).div hs (by norm_num)
      exact hdiv.congr_deriv (by norm_num)
    simpa using tendsto_slope_left_one hs1
  let mid : ℝ := (majoranaUnstableSlope + (-1 / 2)) / 2
  have hmid1 : mid < majoranaUnstableSlope := by dsimp [mid]; linarith [hb.2.2.1]
  have hmid2 : -1 / 2 < mid := by dsimp [mid]; linarith [hb.2.2.1]
  have hev_funnel : ∀ᶠ t in 𝓝[<] 1,
      1 < v_loc t ∧ v_loc t < 1 / Real.sqrt t ∧ 0 < majoranaG (t, v_loc t) := by
    have h1 := hsl_vloc.eventually (Ioo_mem_nhds hmid1 hb.2.2.2.1)
    have h2 := hsl_sqrt.eventually (gt_mem_nhds hmid2)
    have hG_der : HasDerivAt (fun t ↦ majoranaG (t, v_loc t)) (-2 - majoranaUnstableSlope) 1 := by
      have hp := ((hasDerivAt_id (1 : ℝ)).pow 2).mul hhd1
      have hsub := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub hp
      exact hsub.congr_deriv (by simp only [Pi.pow_apply, id_eq, hv1]; ring)
    have hG_sl : Tendsto (fun t ↦ majoranaG (t, v_loc t) / (t - 1)) (𝓝[<] 1)
        (𝓝 (-2 - majoranaUnstableSlope)) := by
      have h0 : majoranaG (1, v_loc 1) = 0 := by simp [hv1]
      simpa [h0] using tendsto_slope_left_one hG_der
    have h3 := hG_sl.eventually (gt_mem_nhds (show -2 - majoranaUnstableSlope < -1 by
      linarith [hb.2.2.1, hb.2.2.2.1]))
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, h1, h2, h3] with t ht h1t h2t h3t
    have hneg : t - 1 < 0 := sub_neg.mpr ht.2
    have hv_gt1 : 1 < v_loc t := by
      have := mul_pos_of_neg_of_neg h1t.2 hneg
      rw [div_mul_cancel₀ _ hneg.ne] at this; linarith
    have hv_lt_sq : v_loc t < 1 / Real.sqrt t := by
      have hlt_q : (1 / Real.sqrt t - 1) / (t - 1) < (v_loc t - 1) / (t - 1) :=
        h2t.trans h1t.1
      have := mul_lt_mul_of_neg_right hlt_q hneg
      rw [div_mul_cancel₀ _ hneg.ne, div_mul_cancel₀ _ hneg.ne] at this; linarith
    have hG_pos : 0 < majoranaG (t, v_loc t) := by
      have := mul_pos_of_neg_of_neg (h3t.trans (by norm_num)) hneg
      rwa [div_mul_cancel₀ _ hneg.ne] at this
    exact ⟨hv_gt1, hv_lt_sq, hG_pos⟩
  obtain ⟨δ_ode, hδ_ode, hode_ball⟩ := Metric.eventually_nhds_iff_ball.mp hv_loc.2.2.2
  obtain ⟨δ_fun, hδ_fun, hfun_Ioo⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev_funnel
  let δ : ℝ := min (1 / 4) (min (r_ana / 2) (min (δ_ode / 2) ((1 - δ_fun) / 2)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (half_pos hr_ana)
    (lt_min (half_pos hδ_ode) (half_pos (sub_pos.mpr hδ_fun))))
  let t₁ : ℝ := 1 - δ
  have ht₁_half : 1 / 2 ≤ t₁ := by
    have : δ ≤ 1 / 4 := min_le_left _ _
    dsimp [t₁]; linarith
  have ht₁_lt : t₁ < 1 := by dsimp [t₁]; linarith
  have hsub_fun : Ico t₁ 1 ⊆ Ioo δ_fun 1 := fun x hx ↦ by
    have hle : δ ≤ (1 - δ_fun) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨by dsimp [t₁] at hx; linarith [hx.1], hx.2⟩
  have ht₁_fun := hfun_Ioo (hsub_fun ⟨le_rfl, ht₁_lt⟩)
  obtain ⟨u, hu_smooth, hu_t1, hu_nhds_t1, hu_props⟩ :=
    exists_backward_continuation_from_funnel ht₁_half ht₁_lt ht₁_fun.1 ht₁_fun.2.1
  -- Prove `u =ᶠ[𝓝 t₁] v_loc` via local ODE uniqueness (`ODE_solution_unique_of_eventually`).
  have hu_eq_vloc_nhds : u =ᶠ[𝓝 t₁] v_loc := by
    let Φ : ℝ → ℝ → ℝ := fun t w ↦ majoranaF (t, w) / majoranaG (t, w)
    have hG_t1_pos : 0 < majoranaG (t₁, v_loc t₁) := ht₁_fun.2.2
    have hΦ_c1 : ContDiffAt ℝ 1 (Function.uncurry Φ) (t₁, v_loc t₁) := by
      have hcF : ContDiffAt ℝ 1 majoranaF (t₁, v_loc t₁) :=
        (analyticAt_majoranaF (t₁, v_loc t₁)).contDiffAt.of_le le_top
      have hcG : ContDiffAt ℝ 1 majoranaG (t₁, v_loc t₁) :=
        (analyticAt_majoranaG (t₁, v_loc t₁)).contDiffAt.of_le le_top
      exact hcF.div hcG hG_t1_pos.ne'
    obtain ⟨K_Φ, U_Φ, hU_nhds, hLip_U⟩ := hΦ_c1.exists_lipschitzOnWith
    rw [Metric.mem_nhds_iff] at hU_nhds
    obtain ⟨ε_U, hε_U, hball_U⟩ := hU_nhds
    have hLip_ev : ∀ᶠ t in 𝓝 t₁, LipschitzOnWith K_Φ (Φ t) (ball (v_loc t₁) (ε_U / 2)) := by
      filter_upwards [ball_mem_nhds t₁ (half_pos hε_U)] with t ht
      refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ ?_
      have hp1 : (t, w₁) ∈ U_Φ := hball_U (by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (lt_trans ht (half_lt_self hε_U)) (lt_trans hw₁ (half_lt_self hε_U)))
      have hp2 : (t, w₂) ∈ U_Φ := hball_U (by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (lt_trans ht (half_lt_self hε_U)) (lt_trans hw₂ (half_lt_self hε_U)))
      have hle := hLip_U.dist_le_mul (t, w₁) hp1 (t, w₂) hp2
      simpa [Function.uncurry, Prod.dist_eq] using hle
    have ht₁_ball_ana : t₁ ∈ ball 1 r_ana := by
      rw [Metric.mem_ball, Real.dist_eq]
      have : δ ≤ r_ana / 2 := (min_le_right _ _).trans (min_le_left _ _)
      rw [show t₁ - 1 = -δ by dsimp [t₁]; ring, abs_neg, abs_of_pos hδ_pos]; linarith
    have ht₁_ball_ode : t₁ ∈ ball 1 δ_ode := by
      rw [Metric.mem_ball, Real.dist_eq]
      have : δ ≤ δ_ode / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      rw [show t₁ - 1 = -δ by dsimp [t₁]; ring, abs_neg, abs_of_pos hδ_pos]; linarith
    have hv_loc_ca : ContinuousAt v_loc t₁ := (hana_ball t₁ ht₁_ball_ana).continuousAt
    have hu_ev : ∀ᶠ t in 𝓝 t₁, HasDerivAt u (Φ t (u t)) t ∧ u t ∈ ball (v_loc t₁) (ε_U / 2) := by
      have hmem : ∀ᶠ t in 𝓝 t₁, u t ∈ ball (v_loc t₁) (ε_U / 2) :=
        hu_smooth.continuous.continuousAt.eventually
          (by rw [hu_t1]; exact ball_mem_nhds _ (half_pos hε_U))
      filter_upwards [hu_nhds_t1, hmem] with t ht hmt
      exact ⟨ht.2, hmt⟩
    have hv_ev : ∀ᶠ t in 𝓝 t₁,
        HasDerivAt v_loc (Φ t (v_loc t)) t ∧ v_loc t ∈ ball (v_loc t₁) (ε_U / 2) := by
      have hmem := hv_loc_ca.eventually (ball_mem_nhds _ (half_pos hε_U))
      have hG_pos_ev : ∀ᶠ t in 𝓝 t₁, 0 < majoranaG (t, v_loc t) := by
        have hcG : ContinuousAt (fun t ↦ majoranaG (t, v_loc t)) t₁ :=
          ((analyticAt_majoranaG _).continuousAt).comp_of_eq
            (continuousAt_id.prodMk hv_loc_ca) rfl
        exact hcG.eventually (lt_mem_nhds hG_t1_pos)
      filter_upwards [isOpen_ball.mem_nhds ht₁_ball_ana, isOpen_ball.mem_nhds ht₁_ball_ode,
        Iio_mem_nhds ht₁_lt, hmem, hG_pos_ev] with t hta hto _ hmt hGt
      have hd_at := (hana_ball t hta).differentiableAt.hasDerivAt
      have heq_ode := hode_ball t hto
      have hder_eq : deriv v_loc t = Φ t (v_loc t) := by
        change deriv v_loc t = majoranaF (t, v_loc t) / majoranaG (t, v_loc t)
        rw [eq_div_iff hGt.ne', mul_comm, heq_ode]
      rw [hder_eq] at hd_at
      exact ⟨hd_at, hmt⟩
    exact ODE_solution_unique_of_eventually hLip_ev hu_ev hv_ev hu_t1
  -- Glue `u` on `(-∞, t₁]` and `v_loc` on `(t₁, +∞)` smoothly!
  let v : ℝ → ℝ := fun t ↦ if t ≤ t₁ then u t else v_loc t
  have hv_eq_u_Iic : EqOn v u (Iic t₁) := fun t (ht : t ≤ t₁) ↦ by
    dsimp [v]; rw [ite_eq_left ht]
  have hv_eq_vloc_nhds_ge : v =ᶠ[𝓝 t₁] u := by
    filter_upwards [hu_eq_vloc_nhds] with t ht
    dsimp [v]; split_ifs <;> [rfl; exact ht.symm]
  have hv_eq_vloc_gt : ∀ t, t₁ < t → v t = v_loc t := fun t ht ↦ by
    dsimp [v]; rw [ite_eq_right (not_le.mpr ht)]
  have hv_eq_vloc_nhds1 : v =ᶠ[𝓝 1] v_loc := by
    filter_upwards [Ioi_mem_nhds ht₁_lt] with t ht
    exact hv_eq_vloc_gt t ht
  have hv_ana1 : AnalyticAt ℝ v 1 := hv_ana.congr hv_eq_vloc_nhds1.symm
  have hv_smooth_Icc : ContDiffOn ℝ ∞ v (Icc 0 1) := by
    intro t ht
    by_cases hle : t < t₁
    · exact ((hu_smooth.contDiffAt (x := t)).congr_of_eventuallyEq
        (Filter.Eventually.mono (Iio_mem_nhds hle) fun x hx ↦
          hv_eq_u_Iic (mem_Iio.mp hx).le)).contDiffWithinAt
    · push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hgt
      · exact ((hu_smooth.contDiffAt (x := t₁)).congr_of_eventuallyEq
          hv_eq_vloc_nhds_ge).contDiffWithinAt
      · have ht_ball : t ∈ ball 1 r_ana := by
          rw [Metric.mem_ball, Real.dist_eq]
          have : δ ≤ r_ana / 2 := (min_le_right _ _).trans (min_le_left _ _)
          rw [abs_lt]; dsimp [t₁] at hgt; constructor <;> linarith [ht.2, hδ_pos]
        have hana_t : AnalyticAt ℝ v_loc t := hana_ball t ht_ball
        exact (hana_t.contDiffAt.congr_of_eventuallyEq
          (Filter.Eventually.mono (Ioi_mem_nhds hgt) fun x hx ↦
            hv_eq_vloc_gt x hx)).contDiffWithinAt
  have hv_at_1 : v 1 = 1 := by rw [hv_eq_vloc_gt 1 ht₁_lt, hv1]
  have hdv_at_1 : deriv v 1 = majoranaUnstableSlope := by
    rw [hv_eq_vloc_nhds1.deriv_eq, hd1]
  have hv_funnel_Ico : ∀ t ∈ Ico 0 1,
      1 < v t ∧ (0 < t → v t < 1 / Real.sqrt t) ∧ 0 < majoranaG (t, v t) := by
    intro t ht
    by_cases hle : t ≤ t₁
    · rw [hv_eq_u_Iic hle]
      have hp := hu_props t ⟨ht.1, hle⟩
      exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
    · push Not at hle
      rw [hv_eq_vloc_gt t hle]
      have hf := hfun_Ioo (hsub_fun ⟨hle.le, ht.2⟩)
      exact ⟨hf.1, fun _ ↦ hf.2.1, hf.2.2⟩
  have hv_ode_Icc : ∀ t ∈ Icc 0 1,
      HasDerivWithinAt v (if t = 1 then majoranaUnstableSlope
        else majoranaF (t, v t) / majoranaG (t, v t)) (Icc 0 1) t ∧
      majoranaG (t, v t) * derivWithin v (Icc 0 1) t = majoranaF (t, v t) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt1
    · simp only [↓reduceIte]
      have hd_at : HasDerivAt v majoranaUnstableSlope 1 :=
        hhd1.congr_of_eventuallyEq hv_eq_vloc_nhds1
      have hdw := hd_at.hasDerivWithinAt (s := Icc 0 1)
      refine ⟨hdw, ?_⟩
      rw [hdw.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 ht), hv_at_1,
        majoranaG_apply, majoranaF_apply]
      norm_num
    · rw [ite_eq_right hlt1.ne]
      have hd_at : HasDerivAt v (majoranaF (t, v t) / majoranaG (t, v t)) t := by
        by_cases hle : t < t₁
        · have h0 := (hu_props t ⟨ht.1, hle.le⟩).2.2.2
          have heq : v =ᶠ[𝓝 t] u :=
            Filter.Eventually.mono (Iio_mem_nhds hle) fun x hx ↦ hv_eq_u_Iic (mem_Iio.mp hx).le
          rw [hv_eq_u_Iic hle.le]
          exact h0.congr_of_eventuallyEq heq
        · push Not at hle
          rcases eq_or_lt_of_le hle with rfl | hgt
          · have h0 := (hu_props t₁ ⟨ht.1, le_rfl⟩).2.2.2
            rw [hv_eq_u_Iic le_rfl]
            exact h0.congr_of_eventuallyEq hv_eq_vloc_nhds_ge
          · have ht_ball_ana : t ∈ ball 1 r_ana := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have : δ ≤ r_ana / 2 := (min_le_right _ _).trans (min_le_left _ _)
              dsimp [t₁] at hgt; constructor <;> linarith [hδ_pos]
            have ht_ball_ode : t ∈ ball 1 δ_ode := by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              have : δ ≤ δ_ode / 2 :=
                (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
              dsimp [t₁] at hgt; constructor <;> linarith [hδ_pos]
            have hd_loc := (hana_ball t ht_ball_ana).differentiableAt.hasDerivAt
            have heq_ode := hode_ball t ht_ball_ode
            have hGt : 0 < majoranaG (t, v_loc t) :=
              (hfun_Ioo (hsub_fun ⟨hgt.le, hlt1⟩)).2.2
            have hd_eq : deriv v_loc t = majoranaF (t, v_loc t) / majoranaG (t, v_loc t) := by
              rw [eq_div_iff hGt.ne', mul_comm, heq_ode]
            rw [hd_eq] at hd_loc
            rw [hv_eq_vloc_gt t hgt]
            exact hd_loc.congr_of_eventuallyEq
              (Filter.Eventually.mono (Ioi_mem_nhds hgt) fun x hx ↦ hv_eq_vloc_gt x hx)
      have hdw := hd_at.hasDerivWithinAt (s := Icc 0 1)
      refine ⟨hdw, ?_⟩
      rw [hdw.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      exact mul_div_cancel₀ _ (hv_funnel_Ico t ⟨ht.1, hlt1⟩).2.2.ne'
  exact ⟨v, hv_smooth_Icc, hv_ana1, hv_at_1, hdv_at_1, hv_ode_Icc, hv_funnel_Ico⟩

/-- **The global unstable separatrix `v : ℝ → ℝ` of the reduced Majorana equation on `[0, 1]`**,
connecting `(1, 1)` smoothly all the way to the `v`-axis `t = 0` inside the funnel
`1 < v(t) < 1 / √t`. -/
noncomputable def majoranaUnstableSol : ℝ → ℝ :=
  exists_global_majoranaUnstableSol.choose

/-- `majoranaUnstableSol` is `C^∞` on `[0, 1]`. -/
theorem contDiffOn_majoranaUnstableSol : ContDiffOn ℝ ∞ majoranaUnstableSol (Icc 0 1) :=
  exists_global_majoranaUnstableSol.choose_spec.1

/-- `majoranaUnstableSol` is real-analytic in a neighborhood of `t = 1`. -/
theorem analyticAt_majoranaUnstableSol_one : AnalyticAt ℝ majoranaUnstableSol 1 :=
  exists_global_majoranaUnstableSol.choose_spec.2.1

/-- Initial value `majoranaUnstableSol 1 = 1` at the saddle equilibrium. -/
@[simp, grind =]
theorem majoranaUnstableSol_one : majoranaUnstableSol 1 = 1 :=
  exists_global_majoranaUnstableSol.choose_spec.2.2.1

/-- Tangent slope `deriv majoranaUnstableSol 1 = majoranaUnstableSlope = -9 + √73` at `t = 1`. -/
@[simp, grind =]
theorem deriv_majoranaUnstableSol_one :
    deriv majoranaUnstableSol 1 = majoranaUnstableSlope :=
  exists_global_majoranaUnstableSol.choose_spec.2.2.2.1

/-- On all of `[0, 1]`, `majoranaUnstableSol` satisfies the reduced Majorana ODE
`(1 - t ^ 2 * v(t)) * derivWithin v [0, 1] t = 8 * (t * v(t) ^ 2 - 1)` together with explicit
`HasDerivWithinAt` formulas. -/
theorem majoranaUnstableSol_ode_on_Icc {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt majoranaUnstableSol
      (if t = 1 then majoranaUnstableSlope
        else majoranaF (t, majoranaUnstableSol t) / majoranaG (t, majoranaUnstableSol t))
      (Icc 0 1) t ∧
      majoranaG (t, majoranaUnstableSol t) * derivWithin majoranaUnstableSol (Icc 0 1) t =
        majoranaF (t, majoranaUnstableSol t) :=
  exists_global_majoranaUnstableSol.choose_spec.2.2.2.2.1 t ht

/-- **Global positive-quadrant funnel bounds on `[0, 1)`**: for every `t ∈ [0, 1)`,
`1 < majoranaUnstableSol t`, `0 < t → majoranaUnstableSol t < 1 / √t`, and the singular multiplier
`1 - t ^ 2 * majoranaUnstableSol t` is strictly positive (`majoranaUnstableSol` never hits the
`t`-nullcline `1 / t ^ 2` on `[0, 1)`). -/
theorem majoranaUnstableSol_funnel_bounds {t : ℝ} (ht : t ∈ Ico 0 1) :
    1 < majoranaUnstableSol t ∧
      (0 < t → majoranaUnstableSol t < 1 / Real.sqrt t) ∧
      0 < majoranaG (t, majoranaUnstableSol t) :=
  exists_global_majoranaUnstableSol.choose_spec.2.2.2.2.2 t ht

/-- `majoranaUnstableSol` has strictly negative derivative throughout `[0, 1]` (with
`derivWithin majoranaUnstableSol (Icc 0 1) 0 = -8` at `t = 0`), so it is strictly decreasing on
`[0, 1]`. -/
theorem deriv_majoranaUnstableSol_neg_on_Icc :
    derivWithin majoranaUnstableSol (Icc 0 1) 0 = -8 ∧
      (∀ t ∈ Icc 0 1, derivWithin majoranaUnstableSol (Icc 0 1) t < 0) ∧
      StrictAntiOn majoranaUnstableSol (Icc 0 1) := by
  have hd0 : derivWithin majoranaUnstableSol (Icc 0 1) 0 = -8 := by
    have h0 := (majoranaUnstableSol_ode_on_Icc ⟨le_rfl, zero_le_one⟩).1
    rw [ite_eq_right zero_ne_one] at h0
    rw [h0.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩),
      majoranaF_apply, majoranaG_apply]
    norm_num
  have hd_neg : ∀ t ∈ Icc 0 1, derivWithin majoranaUnstableSol (Icc 0 1) t < 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | hlt1
    · have h1 := (majoranaUnstableSol_ode_on_Icc ht).1
      simp only [↓reduceIte] at h1
      rw [h1.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 ht)]
      exact majorana_eigenvalue_and_slope_bounds.2.2.2.1
    · have h1 := (majoranaUnstableSol_ode_on_Icc ht).1
      rw [ite_eq_right hlt1.ne] at h1
      rw [h1.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
      have hf := majoranaUnstableSol_funnel_bounds ⟨ht.1, hlt1⟩
      refine div_neg_of_neg_of_pos ?_ hf.2.2
      rw [majoranaF_apply]
      rcases eq_or_lt_of_le ht.1 with ht0 | ht_pos
      · rw [← ht0]; norm_num
      · have hub := hf.2.1 ht_pos
        have hsq : majoranaUnstableSol t ^ 2 < (1 / Real.sqrt t) ^ 2 :=
          pow_lt_pow_left₀ hub (by linarith [hf.1]) (by decide)
        have htv2 : t * majoranaUnstableSol t ^ 2 < 1 := by
          calc t * majoranaUnstableSol t ^ 2 < t * (1 / Real.sqrt t) ^ 2 :=
              mul_lt_mul_of_pos_left hsq ht_pos
            _ = 1 := by
              rw [div_pow, one_pow, Real.sq_sqrt ht_pos.le, mul_one_div_cancel ht_pos.ne']
        linarith
  have hanti : StrictAntiOn majoranaUnstableSol (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) contDiffOn_majoranaUnstableSol.continuousOn
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hmem : t ∈ Icc 0 1 := Ioo_subset_Icc_self ht
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact hd_neg t hmem
  exact ⟨hd0, hd_neg, hanti⟩

/-- **Global uniqueness of the unstable Majorana separatrix on `[a, 1]` (`0 ≤ a < 1`)**:
any continuous function `w` on `[a, 1]` that satisfies the reduced Majorana ODE with
`majoranaG (t, w t) ≠ 0` on `[a, 1)` and approaches `(1, 1)` with the unstable slope
`majoranaUnstableSlope` coincides with `majoranaUnstableSol` throughout `[a, 1]`. -/
theorem eqOn_majoranaUnstableSol_Icc {w : ℝ → ℝ} {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hw_cont : ContinuousOn w (Icc a 1)) (hw1 : w 1 = 1)
    (hw_sl : Tendsto (fun t ↦ (w t - 1) / (t - 1)) (𝓝[<] 1) (𝓝 majoranaUnstableSlope))
    (hw_ode : ∀ t ∈ Ico a 1, DifferentiableWithinAt ℝ w (Icc a 1) t ∧
      majoranaG (t, w t) ≠ 0 ∧
      majoranaG (t, w t) * derivWithin w (Icc a 1) t = majoranaF (t, w t)) :
    EqOn w majoranaUnstableSol (Icc a 1) := by
  -- Step 1: local left-sided `C^1` uniqueness at `1⁻` gives `w =ᶠ[𝓝[<] 1] majoranaUnstableSol`.
  have hw_ev : ∀ᶠ t in 𝓝[<] 1, DifferentiableAt ℝ w t ∧
      majoranaG (t, w t) * deriv w t = majoranaF (t, w t) := by
    filter_upwards [Ioo_mem_nhdsLT ha1] with t ht
    have hnhds : Icc a 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have h := hw_ode t ⟨ht.1.le, ht.2⟩
    exact ⟨h.1.differentiableAt hnhds, by rw [← derivWithin_of_mem_nhds hnhds]; exact h.2.2⟩
  have hv_sl : Tendsto (fun t ↦ (majoranaUnstableSol t - 1) / (t - 1)) (𝓝[<] 1)
      (𝓝 majoranaUnstableSlope) := by
    have hd : HasDerivAt majoranaUnstableSol majoranaUnstableSlope 1 := by
      rw [← deriv_majoranaUnstableSol_one]
      exact analyticAt_majoranaUnstableSol_one.differentiableAt.hasDerivAt
    simpa [majoranaUnstableSol_one] using tendsto_slope_left_one hd
  have hv_ev : ∀ᶠ t in 𝓝[<] 1, DifferentiableAt ℝ majoranaUnstableSol t ∧
      majoranaG (t, majoranaUnstableSol t) * deriv majoranaUnstableSol t =
        majoranaF (t, majoranaUnstableSol t) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have hnhds : Icc 0 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have h := majoranaUnstableSol_ode_on_Icc (Ioo_subset_Icc_self ht)
    exact ⟨(h.1.hasDerivAt hnhds).differentiableAt,
      by rw [← derivWithin_of_mem_nhds hnhds]; exact h.2⟩
  have heq_left := eventuallyEq_nhdsWithin_Iio_majorana_unstable hw_sl hw_ev hv_sl hv_ev
  obtain ⟨b, hb_lt1, heq_Ioo⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp heq_left
  intro t ht
  by_contra hne_t
  let Diff : Set ℝ := {x ∈ Icc a 1 | w x ≠ majoranaUnstableSol x}
  have hDiff_bdd : BddAbove Diff := ⟨1, fun x hx ↦ hx.1.2⟩
  have hDiff_ne : Diff.Nonempty := ⟨t, ht, hne_t⟩
  let c := sSup Diff
  have hc_le1 : c ≤ 1 := csSup_le hDiff_ne fun x hx ↦ hx.1.2
  have ha_lec : a ≤ c := le_trans ht.1 (le_csSup hDiff_bdd ⟨ht, hne_t⟩)
  have hc_le_b : c ≤ max a b := csSup_le hDiff_ne fun x hx ↦ by
    by_contra! hgt
    have hx_gt_b : b < x := (le_max_right a b).trans_lt hgt
    rcases eq_or_lt_of_le hx.1.2 with rfl | hlt1
    · exact hx.2 (by rw [hw1, majoranaUnstableSol_one])
    · exact hx.2 (heq_Ioo ⟨hx_gt_b, hlt1⟩)
  have hc_lt1 : c < 1 := hc_le_b.trans_lt (max_lt ha1 hb_lt1)
  have hc_Icc : c ∈ Icc a 1 := ⟨ha_lec, hc_lt1.le⟩
  have heq_Ioc : ∀ x ∈ Ioc c 1, w x = majoranaUnstableSol x := fun x hx ↦ by
    by_contra hx_ne
    exact absurd (le_csSup hDiff_bdd ⟨⟨ha_lec.trans hx.1.le, hx.2⟩, hx_ne⟩) (not_le.mpr hx.1)
  have hwc : w c = majoranaUnstableSol c := by
    have hmem_gt : Ioc c 1 ∈ 𝓝[>] c := Ioc_mem_nhdsGT hc_lt1
    have hlim_w : Tendsto w (𝓝[>] c) (𝓝 (w c)) :=
      ((hw_cont c hc_Icc).mono (fun x (hx : x ∈ Ioc c 1) ↦ ⟨ha_lec.trans hx.1.le, hx.2⟩)).tendsto
        |>.mono_left (nhdsWithin_le_iff.mpr hmem_gt)
    have hlim_v : Tendsto majoranaUnstableSol (𝓝[>] c) (𝓝 (majoranaUnstableSol c)) :=
      ((contDiffOn_majoranaUnstableSol.continuousOn c ⟨ha0.trans ha_lec, hc_lt1.le⟩).mono
        (fun x (hx : x ∈ Ioc c 1) ↦ ⟨(ha0.trans ha_lec).trans hx.1.le, hx.2⟩)).tendsto
        |>.mono_left (nhdsWithin_le_iff.mpr hmem_gt)
    exact tendsto_nhds_unique hlim_w (hlim_v.congr'
      (Filter.Eventually.mono hmem_gt fun x hx ↦ (heq_Ioc x hx).symm))
  have hac_lt : a < c := lt_of_le_of_ne ha_lec fun heq ↦ by
    have hta : t = c := by
      have hle : t ≤ c := le_csSup hDiff_bdd ⟨ht, hne_t⟩
      linarith [ht.1]
    exact hne_t (hta ▸ hwc)
  let Φ : ℝ → ℝ → ℝ := fun x y ↦ majoranaF (x, y) / majoranaG (x, y)
  have hGc_pos : 0 < majoranaG (c, majoranaUnstableSol c) :=
    (majoranaUnstableSol_funnel_bounds ⟨ha0.trans ha_lec, hc_lt1⟩).2.2
  have hΦ_c1 : ContDiffAt ℝ 1 (Function.uncurry Φ) (c, majoranaUnstableSol c) := by
    have hcF : ContDiffAt ℝ 1 majoranaF (c, majoranaUnstableSol c) :=
      (analyticAt_majoranaF (c, majoranaUnstableSol c)).contDiffAt.of_le le_top
    have hcG : ContDiffAt ℝ 1 majoranaG (c, majoranaUnstableSol c) :=
      (analyticAt_majoranaG (c, majoranaUnstableSol c)).contDiffAt.of_le le_top
    exact hcF.div hcG hGc_pos.ne'
  obtain ⟨K_Φ, U_Φ, hU_nhds, hLip_U⟩ := hΦ_c1.exists_lipschitzOnWith
  rw [Metric.mem_nhds_iff] at hU_nhds
  obtain ⟨ε_U, hε_U, hball_U⟩ := hU_nhds
  have hw_ca_left : ContinuousWithinAt w (Icc a c) c :=
    (hw_cont c hc_Icc).mono (Icc_subset_Icc le_rfl hc_lt1.le)
  have hv_ca_left : ContinuousWithinAt majoranaUnstableSol (Icc a c) c :=
    (contDiffOn_majoranaUnstableSol.continuousOn c ⟨ha0.trans ha_lec, hc_lt1.le⟩).mono
      (Icc_subset_Icc ha0 hc_lt1.le)
  have hev_w_ball := hw_ca_left.eventually
    (by rw [hwc]; exact ball_mem_nhds (majoranaUnstableSol c) (half_pos hε_U))
  have hev_v_ball := hv_ca_left.eventually
    (ball_mem_nhds (majoranaUnstableSol c) (half_pos hε_U))
  rw [eventually_nhdsWithin_iff] at hev_w_ball hev_v_ball
  obtain ⟨r₁, hr₁, hbw⟩ := Metric.eventually_nhds_iff_ball.mp hev_w_ball
  obtain ⟨r₂, hr₂, hbv⟩ := Metric.eventually_nhds_iff_ball.mp hev_v_ball
  let ρ : ℝ := min ((c - a) / 2) (min (ε_U / 4) (min (r₁ / 2) (r₂ / 2)))
  have hρ_pos : 0 < ρ := lt_min (half_pos (sub_pos.mpr hac_lt))
    (lt_min (by linarith) (lt_min (half_pos hr₁) (half_pos hr₂)))
  have hcρ_gt_a : a < c - ρ := by
    have : ρ ≤ (c - a) / 2 := min_le_left _ _
    linarith
  have hLip_Ioc : ∀ x ∈ Ioc (c - ρ) c,
      LipschitzOnWith K_Φ (Φ x) (ball (majoranaUnstableSol c) (ε_U / 2)) := by
    intro x hx
    have hx_ball : x ∈ ball c (ε_U / 2) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : ρ ≤ ε_U / 4 := (min_le_right _ _).trans (min_le_left _ _)
      constructor <;> linarith [hx.1, hx.2]
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    have hp1 : (x, y₁) ∈ U_Φ := hball_U (by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (lt_trans hx_ball (half_lt_self hε_U)) (lt_trans hy₁ (half_lt_self hε_U)))
    have hp2 : (x, y₂) ∈ U_Φ := hball_U (by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (lt_trans hx_ball (half_lt_self hε_U)) (lt_trans hy₂ (half_lt_self hε_U)))
    simpa [Function.uncurry, Prod.dist_eq] using hLip_U.dist_le_mul (x, y₁) hp1 (x, y₂) hp2
  have hw_Ioc_der : ∀ x ∈ Ioc (c - ρ) c, HasDerivWithinAt w (Φ x (w x)) (Iic x) x := by
    intro x hx
    have hx_Ioo : x ∈ Ioo a 1 := ⟨lt_trans hcρ_gt_a hx.1, lt_of_le_of_lt hx.2 hc_lt1⟩
    have hnhds : Icc a 1 ∈ 𝓝 x := Icc_mem_nhds hx_Ioo.1 hx_Ioo.2
    have h := hw_ode x ⟨hx_Ioo.1.le, hx_Ioo.2⟩
    have hd_at := (h.1.differentiableAt hnhds).hasDerivAt
    have hder_eq : deriv w x = Φ x (w x) := by
      rw [← derivWithin_of_mem_nhds hnhds]
      change derivWithin w (Icc a 1) x = majoranaF (x, w x) / majoranaG (x, w x)
      rw [eq_div_iff h.2.1, mul_comm, h.2.2]
    rw [hder_eq] at hd_at
    exact hd_at.hasDerivWithinAt
  have hv_Ioc_der : ∀ x ∈ Ioc (c - ρ) c,
      HasDerivWithinAt majoranaUnstableSol (Φ x (majoranaUnstableSol x)) (Iic x) x := by
    intro x hx
    have hx_Ioo : x ∈ Ioo 0 1 :=
      ⟨lt_of_le_of_lt ha0 (lt_trans hcρ_gt_a hx.1), lt_of_le_of_lt hx.2 hc_lt1⟩
    have hnhds : Icc 0 1 ∈ 𝓝 x := Icc_mem_nhds hx_Ioo.1 hx_Ioo.2
    have h := (majoranaUnstableSol_ode_on_Icc (Ioo_subset_Icc_self hx_Ioo)).1
    rw [ite_eq_right hx_Ioo.2.ne] at h
    exact (h.hasDerivAt hnhds).hasDerivWithinAt
  have hw_mem_ball : ∀ x ∈ Ioc (c - ρ) c, w x ∈ ball (majoranaUnstableSol c) (ε_U / 2) := by
    intro x hx
    have hxb : x ∈ ball c r₁ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : ρ ≤ r₁ / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      constructor <;> linarith [hx.1, hx.2]
    exact hbw x hxb ⟨(lt_trans hcρ_gt_a hx.1).le, hx.2⟩
  have hv_mem_ball : ∀ x ∈ Ioc (c - ρ) c,
      majoranaUnstableSol x ∈ ball (majoranaUnstableSol c) (ε_U / 2) := by
    intro x hx
    have hxb : x ∈ ball c r₂ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : ρ ≤ r₂ / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      constructor <;> linarith [hx.1, hx.2]
    exact hbv x hxb ⟨(lt_trans hcρ_gt_a hx.1).le, hx.2⟩
  have heq_left_c := ODE_solution_unique_of_mem_Icc_left hLip_Ioc
    (hw_cont.mono (Icc_subset_Icc hcρ_gt_a.le hc_lt1.le)) hw_Ioc_der hw_mem_ball
    (contDiffOn_majoranaUnstableSol.continuousOn.mono
      (Icc_subset_Icc (ha0.trans hcρ_gt_a.le) hc_lt1.le)) hv_Ioc_der hv_mem_ball hwc
  -- Every `x ∈ Diff` must satisfy `x ≤ c - ρ`, contradicting `c = sSup Diff`!
  have hle_cρ : c ≤ c - ρ := csSup_le hDiff_ne fun x hx ↦ by
    by_contra! hgt
    by_cases hxc : x ≤ c
    · exact hx.2 (heq_left_c ⟨hgt.le, hxc⟩)
    · push Not at hxc
      exact hx.2 (heq_Ioc x ⟨hxc, hx.1.2⟩)
  linarith


end Papers.arxiv_2301_01041
