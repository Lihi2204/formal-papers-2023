module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Alleaume, Miroslav Krstic,
   "Ensembles of Hyperbolic PDEs: Stabilization by Backstepping", arXiv:2307.13195 (v1),
   https://arxiv.org/abs/2307.13195, DOI: https://doi.org/10.1109/TAC.2024.3446723. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13195.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characteristic Exit/Meeting Lemmas and Antiderivative Diffeomorphisms

This module formalizes the foundational characteristic-curve infrastructure for
`arXiv:2307.13195v1`, Section 6.1: global $[0, 1]$ extensions, autonomous ODE exit and meeting
lemmas (Lemmas 2 and 3), and positive-velocity antiderivative diffeomorphisms used by the
counter-convecting and forward-convecting characteristic families.

## Main declarations

* `unitProj`, `globExt`: retraction onto $[0, 1]$ and continuous/Lipschitz extension from
  $[0, 1]$.
* `exists_char_hit_zero`: Lemma 2, existence of exit time $T$ where a backward
  characteristic reaches $0$ while preserving $0 \le w(s) \le z(s) \le z_0 \le 1$.
* `exists_char_meet`: Lemma 3, existence of meeting time $T$ where forward and
  backward characteristics intersect while preserving $w_0 \le w(s) \le z(s) \le z_0 \le 1$.
* `posExt`, `antiderivPos`, `invAntiderivPos`: strictly positive extension on $[0, 1]$, its
  antiderivative diffeomorphism $u \mapsto \int_0^u \mathrm{posExt}(f, v)^{-1}\,dv$, and inverse.

## Source correspondence

* `JOURNAL-paper-ensemble-backstepping.tex` (`arXiv:2307.13195v1`):
  - Section 6.1 (`\label{sec-charac_curves}`, Lemmas 2 & 3 = `\label{5.1}`).

## Formalization Notes

None.
-/

public section

open Set MeasureTheory intervalIntegral

namespace Papers.arxiv_2307_13195

/-! ### 1. Global Extensions and Autonomous ODE Trajectories -/

/-- Projection of $\mathbb{R}$ onto $[0, 1]$. -/
noncomputable def unitProj (x : ℝ) : ℝ := max 0 (min 1 x)

theorem unitProj_def : unitProj = fun x ↦ max 0 (min 1 x) := by
  ext x; rw [unitProj]

theorem unitProj_apply (x : ℝ) : unitProj x = max 0 (min 1 x) := by
  rw [unitProj]

theorem unitProj_mem_unitIcc (x : ℝ) : unitProj x ∈ unitIcc := by
  rw [unitProj_apply]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem unitProj_of_mem {x : ℝ} (hx : x ∈ unitIcc) : unitProj x = x := by
  simp [unitProj_apply, min_eq_right hx.2, max_eq_right hx.1]

theorem abs_unitProj_sub_le (x y : ℝ) : |unitProj x - unitProj y| ≤ |x - y| := by
  simp only [unitProj_apply, max_def, min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [abs_nonneg (x - y), le_abs_self (x - y), neg_abs_le (x - y)]

theorem continuous_unitProj : Continuous unitProj := by
  rw [unitProj_def]
  exact continuous_const.max (continuous_const.min continuous_id)

private lemma exists_lipschitzOnWith_unitIcc {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f unitIcc) :
    ∃ K : NNReal, LipschitzOnWith K f unitIcc := by
  have hdiff : DifferentiableOn ℝ f unitIcc := hf.differentiableOn one_ne_zero
  have hcont_d : ContinuousOn (derivWithin f unitIcc) unitIcc :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨M, hM⟩ := isCompact_unitIcc.exists_bound_of_continuousOn hcont_d
  refine ⟨Real.toNNReal (max M 0),
    convex_unitIcc.lipschitzOnWith_of_nnNorm_derivWithin_le hdiff fun x hx ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right M 0)]
  exact (hM x hx).trans (le_max_left M 0)

private lemma exists_bound_unitIcc {f : ℝ → ℝ} (hf : ContinuousOn f unitIcc) :
    ∃ L : NNReal, ∀ x ∈ unitIcc, ‖f x‖ ≤ L := by
  obtain ⟨M, hM⟩ := isCompact_unitIcc.exists_bound_of_continuousOn hf
  refine ⟨Real.toNNReal (max M 0), fun x hx ↦ ?_⟩
  rw [Real.coe_toNNReal _ (le_max_right M 0)]
  exact (hM x hx).trans (le_max_left M 0)

/-- Global extension of $f : \mathbb{R} \to \mathbb{R}$ from $[0, 1]$ via `unitProj`. -/
noncomputable def globExt (f : ℝ → ℝ) (x : ℝ) : ℝ := f (unitProj x)

theorem globExt_def (f : ℝ → ℝ) : globExt f = fun x ↦ f (unitProj x) := by
  ext x; rw [globExt]

theorem globExt_apply (f : ℝ → ℝ) (x : ℝ) : globExt f x = f (unitProj x) := by
  rw [globExt]

theorem globExt_eq_of_mem {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ unitIcc) : globExt f x = f x := by
  rw [globExt_apply, unitProj_of_mem hx]

private lemma lipschitzWith_globExt {f : ℝ → ℝ} {K : NNReal}
    (hK : LipschitzOnWith K f unitIcc) : LipschitzWith K (globExt f) := by
  intro x y
  rw [edist_dist, edist_dist, globExt_apply, globExt_apply]
  have h1 := hK.dist_le_mul (unitProj x) (unitProj_mem_unitIcc x)
    (unitProj y) (unitProj_mem_unitIcc y)
  have h2 : dist (unitProj x) (unitProj y) ≤ dist x y := by
    simpa [Real.dist_eq] using abs_unitProj_sub_le x y
  have h3 : dist (f (unitProj x)) (f (unitProj y)) ≤ (K : ℝ) * dist x y :=
    h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
  calc ENNReal.ofReal (dist (f (unitProj x)) (f (unitProj y)))
      ≤ ENNReal.ofReal ((K : ℝ) * dist x y) := ENNReal.ofReal_le_ofReal h3
    _ = ↑K * ENNReal.ofReal (dist x y) := by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal]

private lemma continuous_globExt {f : ℝ → ℝ} (hf : ContinuousOn f unitIcc) :
    Continuous (globExt f) := by
  rw [globExt_def]
  exact hf.comp_continuous continuous_unitProj unitProj_mem_unitIcc

private lemma exists_auto_ode_Icc {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f unitIcc)
    {T : ℝ} (hT : 0 ≤ T) {u0 : ℝ} (hu0 : u0 ∈ unitIcc) :
    ∃ u : ℝ → ℝ, u 0 = u0 ∧ ∀ s ∈ Set.Icc 0 T, HasDerivAt u (globExt f (u s)) s := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_unitIcc hf
  obtain ⟨L, hL⟩ := exists_bound_unitIcc hf.continuousOn
  have hK_glob : LipschitzWith K (globExt f) := lipschitzWith_globExt hK
  have hL_glob : ∀ x : ℝ, ‖globExt f x‖ ≤ L := fun x ↦ by
    rw [globExt_apply]
    exact hL (unitProj x) (unitProj_mem_unitIcc x)
  have hPL : IsPicardLindelof (fun _ ↦ globExt f) (tmin := 0) (tmax := T)
      ⟨0, le_rfl, hT⟩ (0 : ℝ) (1 + L * Real.toNNReal T) 1 L K := by
    refine IsPicardLindelof.of_time_independent (fun x _ ↦ hL_glob x)
      hK_glob.lipschitzOnWith ?_
    have hmax : max (T - 0) (0 - 0) = T := by simp [hT]
    rw [hmax]
    simp only [NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul, Real.coe_toNNReal T hT]
    linarith
  have hu0_ball : u0 ∈ Metric.closedBall (0 : ℝ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hu0.1], hu0.2⟩
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL hu0_ball
  let u : ℝ → ℝ := fun s ↦ u0 + ∫ τ in (0 : ℝ)..s, globExt f (α.compProj τ)
  refine ⟨u, by simp [u], fun s hs ↦ ?_⟩
  have hderiv_all : HasDerivAt u (globExt f (α.compProj s)) s :=
    ((Continuous.integral_hasStrictDerivAt
      ((continuous_globExt hf.continuousOn).comp α.continuous_compProj)
      0 s).hasDerivAt).const_add u0
  have hu_eq : u s = α.compProj s := by
    have hfix := (ODE.FunSpace.isFixedPt_next_iff hPL hu0_ball).1 hα ⟨s, hs⟩
    rw [α.compProj_of_mem hs, hfix, ODE.picard_apply]
  rwa [← hu_eq] at hderiv_all

private lemma antitoneOn_of_deriv_le_neg {w w' : ℝ → ℝ} {Tmax ε : ℝ}
    (hε : 0 ≤ ε) (hw_deriv : ∀ s ∈ Set.Icc 0 Tmax, HasDerivAt w (w' s) s)
    (hw' : ∀ s, w' s ≤ -ε) :
    AntitoneOn w (Set.Icc 0 Tmax) :=
  antitoneOn_of_deriv_nonpos (convex_Icc 0 Tmax)
    (fun s hs ↦ (hw_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hw_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hw_deriv s (interior_subset hs)).deriv]
      linarith [hw' s])

private lemma auto_ode_eq_of_eq {h : ℝ → ℝ} {K : NNReal} (hK : LipschitzWith K (globExt h))
    {w z : ℝ → ℝ} {Tmax s0 s : ℝ} (hs0 : 0 ≤ s0) (hs0s : s0 ≤ s) (hs : s ≤ Tmax)
    (hw_deriv : ∀ τ ∈ Set.Icc 0 Tmax, HasDerivAt w (globExt h (w τ)) τ)
    (hz_deriv : ∀ τ ∈ Set.Icc 0 Tmax, HasDerivAt z (globExt h (z τ)) τ)
    (heq0 : w s0 = z s0) : w s = z s := by
  have hsub : Set.Icc s0 s ⊆ Set.Icc 0 Tmax := Set.Icc_subset_Icc hs0 hs
  have hgron := dist_le_of_trajectories_ODE (v := fun _ ↦ globExt h) (fun _ ↦ hK)
    (fun τ hτ ↦ (hw_deriv τ (hsub hτ)).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hw_deriv τ (hsub (Set.Ico_subset_Icc_self hτ))).hasDerivWithinAt)
    (fun τ hτ ↦ (hz_deriv τ (hsub hτ)).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hz_deriv τ (hsub (Set.Ico_subset_Icc_self hτ))).hasDerivWithinAt)
    (by rw [Real.dist_eq, heq0, sub_self, abs_zero]) s ⟨hs0s, le_rfl⟩
  simp only [Real.dist_eq, zero_mul, abs_nonpos_iff, sub_eq_zero] at hgron
  exact hgron

/-! ### 2. Exit and Meeting Time Lemmas (Section 6.1, Lemmas 2 & 3) -/

/-- **Lemma 2** (`\label{5.1}`, `arXiv:2307.13195v1` Section 6.1): Given $0 \le w_0 \le z_0 \le 1$
and $h \in C^1([0, 1])$ strictly negative on $[0, 1]$, the backward characteristics solving
$w'(s) = h(w(s))$ and $z'(s) = h(z(s))$ from $w(0) = w_0$, $z(0) = z_0$ reach $w(T) = 0$ at
some $T \ge 0$ (with $T > 0$ when $w_0 > 0$) while preserving $0 \le w(s) \le z(s) \le z_0 \le 1$.
-/
theorem exists_char_hit_zero {w0 z0 : ℝ} (hw0 : 0 ≤ w0) (hwz : w0 ≤ z0) (hz0 : z0 ≤ 1)
    {h : ℝ → ℝ} (hh_diff : ContDiffOn ℝ 1 h unitIcc) (hh_neg : ∀ x ∈ unitIcc, h x < 0) :
    ∃ (w z : ℝ → ℝ) (T : ℝ),
      0 ≤ T ∧ (0 < w0 → 0 < T) ∧ w 0 = w0 ∧ z 0 = z0 ∧
      (∀ s ∈ Set.Icc 0 T,
        HasDerivAt w (h (w s)) s ∧ HasDerivAt z (h (z s)) s ∧
        0 ≤ w s ∧ w s ≤ z s ∧ z s ≤ z0) ∧
      w T = 0 ∧ 0 ≤ z T := by
  obtain ⟨xm, hxm_mem, hxm_max⟩ :=
    isCompact_unitIcc.exists_isMaxOn nonempty_unitIcc hh_diff.continuousOn
  set ε : ℝ := -h xm
  have hε_pos : 0 < ε := neg_pos.2 (hh_neg xm hxm_mem)
  have hh_upper : ∀ x : ℝ, globExt h x ≤ -ε := fun x ↦ by
    have hle : h (unitProj x) ≤ h xm := hxm_max (unitProj_mem_unitIcc x)
    rw [globExt_apply]
    have hε_eq : ε = -h xm := rfl
    linarith
  set Tmax : ℝ := 1 / ε
  have hTmax_pos : 0 < Tmax := one_div_pos.2 hε_pos
  obtain ⟨w, hw0_eq, hw_deriv⟩ := exists_auto_ode_Icc hh_diff hTmax_pos.le ⟨hw0, hwz.trans hz0⟩
  obtain ⟨z, hz0_eq, hz_deriv⟩ := exists_auto_ode_Icc hh_diff hTmax_pos.le ⟨hw0.trans hwz, hz0⟩
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_unitIcc hh_diff
  have hK_glob := lipschitzWith_globExt hK
  have hw_cont : ContinuousOn w (Set.Icc 0 Tmax) := fun s hs ↦
    (hw_deriv s hs).continuousAt.continuousWithinAt
  have hz_cont : ContinuousOn z (Set.Icc 0 Tmax) := fun s hs ↦
    (hz_deriv s hs).continuousAt.continuousWithinAt
  have hw_anti := antitoneOn_of_deriv_le_neg hε_pos.le hw_deriv fun s ↦ hh_upper (w s)
  have hz_anti := antitoneOn_of_deriv_le_neg hε_pos.le hz_deriv fun s ↦ hh_upper (z s)
  have hw_Tmax_le : w Tmax ≤ 0 := by
    have hw_comp_cont : ContinuousOn (fun τ ↦ globExt h (w τ)) (Set.Icc 0 Tmax) :=
      (continuous_globExt hh_diff.continuousOn).comp_continuousOn hw_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ by rw [Set.uIcc_of_le hTmax_pos.le] at hτ; exact hw_deriv τ hτ)
      (hw_comp_cont.intervalIntegrable_of_Icc hTmax_pos.le)
    have hmono : (∫ τ in (0 : ℝ)..Tmax, globExt h (w τ)) ≤ ∫ _ in (0 : ℝ)..Tmax, (-ε) :=
      intervalIntegral.integral_mono_on hTmax_pos.le
        (hw_comp_cont.intervalIntegrable_of_Icc hTmax_pos.le)
        (intervalIntegrable_const (μ := volume)) fun τ _ ↦ hh_upper (w τ)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hTε : Tmax * -ε = -1 := by dsimp [Tmax]; field_simp [hε_pos.ne']
    linarith [hwz.trans hz0]
  obtain ⟨T, hT_mem, hWT⟩ := intermediate_value_Icc' hTmax_pos.le hw_cont
    ⟨hw_Tmax_le, by linarith⟩
  refine ⟨w, z, T, hT_mem.1, fun hw0_pos ↦ ?_, hw0_eq, hz0_eq, fun s hs ↦ ?_, hWT, ?_⟩
  · by_contra hT0
    have hTeq : T = 0 := le_antisymm (not_lt.1 hT0) hT_mem.1
    linarith [hWT, hw0_eq, hTeq ▸ hWT]
  · have hs_max : s ∈ Set.Icc 0 Tmax := ⟨hs.1, hs.2.trans hT_mem.2⟩
    have hws_nonneg : 0 ≤ w s := by rw [← hWT]; exact hw_anti hs_max hT_mem hs.2
    have hzs_le_z0 : z s ≤ z0 := by
      rw [← hz0_eq]
      exact hz_anti ⟨le_rfl, hTmax_pos.le⟩ hs_max hs.1
    have hws_le_zs : w s ≤ z s := by
      by_contra hlt
      push Not at hlt
      have hsub_max : Set.Icc 0 s ⊆ Set.Icc 0 Tmax :=
        Set.Icc_subset_Icc_right (hs.2.trans hT_mem.2)
      have hiv : (0 : ℝ) ∈ (fun τ ↦ w τ - z τ) '' Set.Icc 0 s :=
        intermediate_value_Icc hs.1 ((hw_cont.mono hsub_max).sub (hz_cont.mono hsub_max))
          ⟨by simp only [Pi.sub_apply]; linarith [hw0_eq, hz0_eq],
            by simp only [Pi.sub_apply]; linarith⟩
      obtain ⟨s0, hs0_mem, hs0_eq⟩ := hiv
      have heq := auto_ode_eq_of_eq hK_glob hs0_mem.1 hs0_mem.2 (hs.2.trans hT_mem.2)
        hw_deriv hz_deriv (sub_eq_zero.1 hs0_eq)
      linarith
    have hws_mem : w s ∈ unitIcc := ⟨hws_nonneg, hws_le_zs.trans (hzs_le_z0.trans hz0)⟩
    have hzs_mem : z s ∈ unitIcc := ⟨hws_nonneg.trans hws_le_zs, hzs_le_z0.trans hz0⟩
    refine ⟨?_, ?_, hws_nonneg, hws_le_zs, hzs_le_z0⟩
    · have hd := hw_deriv s hs_max; rwa [globExt_eq_of_mem hws_mem] at hd
    · have hd := hz_deriv s hs_max; rwa [globExt_eq_of_mem hzs_mem] at hd
  · by_contra hzt
    push Not at hzt
    have hsub_T : Set.Icc 0 T ⊆ Set.Icc 0 Tmax := Set.Icc_subset_Icc_right hT_mem.2
    have hiv : (0 : ℝ) ∈ (fun τ ↦ w τ - z τ) '' Set.Icc 0 T :=
      intermediate_value_Icc hT_mem.1 ((hw_cont.mono hsub_T).sub (hz_cont.mono hsub_T))
        ⟨by simp only [Pi.sub_apply]; linarith [hw0_eq, hz0_eq],
          by simp only [Pi.sub_apply]; linarith⟩
    obtain ⟨s0, hs0_mem, hs0_eq⟩ := hiv
    have heq := auto_ode_eq_of_eq hK_glob hs0_mem.1 hs0_mem.2 hT_mem.2
      hw_deriv hz_deriv (sub_eq_zero.1 hs0_eq)
    linarith

/-- **Lemma 3** (`\label{5.2}`, `arXiv:2307.13195v1` Section 6.1): Given
$0 \le w_0 \le z_0 \le 1$, $h \in C^1([0, 1])$ strictly negative on $[0, 1]$, and
$g \in C^1([0, 1])$ strictly positive on $[0, 1]$, the forward characteristic $w'(s) = g(w(s))$
($w(0) = w_0$) and backward characteristic $z'(s) = h(z(s))$ ($z(0) = z_0$) intersect at some
$T \ge 0$ (with $T > 0$ when $w_0 < z_0$) while preserving
$w_0 \le w(s) \le z(s) \le z_0 \le 1$. -/
theorem exists_char_meet {w0 z0 : ℝ} (hw0 : 0 ≤ w0) (hwz : w0 ≤ z0) (hz0 : z0 ≤ 1)
    {h g : ℝ → ℝ} (hh_diff : ContDiffOn ℝ 1 h unitIcc) (hg_diff : ContDiffOn ℝ 1 g unitIcc)
    (hh_neg : ∀ x ∈ unitIcc, h x < 0) (hg_pos : ∀ x ∈ unitIcc, 0 < g x) :
    ∃ (w z : ℝ → ℝ) (T : ℝ),
      0 ≤ T ∧ (w0 < z0 → 0 < T) ∧ w 0 = w0 ∧ z 0 = z0 ∧
      (∀ s ∈ Set.Icc 0 T,
        HasDerivAt w (g (w s)) s ∧ HasDerivAt z (h (z s)) s ∧
        w0 ≤ w s ∧ w s ≤ z s ∧ z s ≤ z0) ∧
      w T = z T := by
  obtain ⟨xh, hxh_mem, hxh_max⟩ :=
    isCompact_unitIcc.exists_isMaxOn nonempty_unitIcc hh_diff.continuousOn
  obtain ⟨xg, hxg_mem, hxg_min⟩ :=
    isCompact_unitIcc.exists_isMinOn nonempty_unitIcc hg_diff.continuousOn
  set εh : ℝ := -h xh
  set εg : ℝ := g xg
  have hεh_pos : 0 < εh := neg_pos.2 (hh_neg xh hxh_mem)
  have hεg_pos : 0 < εg := hg_pos xg hxg_mem
  have hε_pos : 0 < εh + εg := add_pos hεh_pos hεg_pos
  have hh_upper : ∀ x : ℝ, globExt h x ≤ -εh := fun x ↦ by
    have hle : h (unitProj x) ≤ h xh := hxh_max (unitProj_mem_unitIcc x)
    rw [globExt_apply]
    have hεh_eq : εh = -h xh := rfl
    linarith
  have hg_lower : ∀ x : ℝ, εg ≤ globExt g x := fun x ↦ by
    have hle : g xg ≤ g (unitProj x) := hxg_min (unitProj_mem_unitIcc x)
    rw [globExt_apply]
    exact hle
  set ε : ℝ := εh + εg
  set Tmax : ℝ := 1 / ε
  have hTmax_pos : 0 < Tmax := one_div_pos.2 hε_pos
  obtain ⟨w, hw0_eq, hw_deriv⟩ := exists_auto_ode_Icc hg_diff hTmax_pos.le ⟨hw0, hwz.trans hz0⟩
  obtain ⟨z, hz0_eq, hz_deriv⟩ := exists_auto_ode_Icc hh_diff hTmax_pos.le ⟨hw0.trans hwz, hz0⟩
  have hw_cont : ContinuousOn w (Set.Icc 0 Tmax) := fun s hs ↦
    (hw_deriv s hs).continuousAt.continuousWithinAt
  have hz_cont : ContinuousOn z (Set.Icc 0 Tmax) := fun s hs ↦
    (hz_deriv s hs).continuousAt.continuousWithinAt
  have hw_mono : MonotoneOn w (Set.Icc 0 Tmax) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 Tmax) hw_cont
      (fun s hs ↦ (hw_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hw_deriv s (interior_subset hs)).deriv]
        linarith [hg_lower (w s), hεg_pos])
  have hz_anti := antitoneOn_of_deriv_le_neg hεh_pos.le hz_deriv fun s ↦ hh_upper (z s)
  let d : ℝ → ℝ := fun s ↦ z s - w s
  have hd_deriv : ∀ s ∈ Set.Icc 0 Tmax, HasDerivAt d (globExt h (z s) - globExt g (w s)) s :=
    fun s hs ↦ (hz_deriv s hs).sub (hw_deriv s hs)
  have hd_cont : ContinuousOn d (Set.Icc 0 Tmax) := hz_cont.sub hw_cont
  have hd_anti := antitoneOn_of_deriv_le_neg hε_pos.le hd_deriv fun s ↦ by
    have hε_eq : ε = εh + εg := rfl
    linarith [hh_upper (z s), hg_lower (w s)]
  have hd_Tmax_le : d Tmax ≤ 0 := by
    have hdiff_cont : ContinuousOn (fun τ ↦ globExt h (z τ) - globExt g (w τ))
        (Set.Icc 0 Tmax) :=
      ((continuous_globExt hh_diff.continuousOn).comp_continuousOn hz_cont).sub
        ((continuous_globExt hg_diff.continuousOn).comp_continuousOn hw_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ by rw [Set.uIcc_of_le hTmax_pos.le] at hτ; exact hd_deriv τ hτ)
      (hdiff_cont.intervalIntegrable_of_Icc hTmax_pos.le)
    have hmono : (∫ τ in (0 : ℝ)..Tmax, globExt h (z τ) - globExt g (w τ)) ≤
        ∫ _ in (0 : ℝ)..Tmax, (-ε) :=
      intervalIntegral.integral_mono_on hTmax_pos.le
        (hdiff_cont.intervalIntegrable_of_Icc hTmax_pos.le)
        (intervalIntegrable_const (μ := volume)) fun τ _ ↦ by
          have hε_eq : ε = εh + εg := rfl
          linarith [hh_upper (z τ), hg_lower (w τ)]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    have hTε : Tmax * -ε = -1 := by dsimp [Tmax]; field_simp [hε_pos.ne']
    have hd0 : d 0 = z0 - w0 := by simp [d, hz0_eq, hw0_eq]
    linarith
  obtain ⟨T, hT_mem, hdT⟩ := intermediate_value_Icc' hTmax_pos.le hd_cont
    ⟨hd_Tmax_le, by dsimp [d]; linarith⟩
  have hWT_ZT : w T = z T := (eq_of_sub_eq_zero (by simpa [d] using hdT)).symm
  refine ⟨w, z, T, hT_mem.1, fun hwz_lt ↦ ?_, hw0_eq, hz0_eq, fun s hs ↦ ?_, hWT_ZT⟩
  · by_contra hT0
    have hTeq : T = 0 := le_antisymm (not_lt.1 hT0) hT_mem.1
    subst hTeq; linarith
  · have hs_max : s ∈ Set.Icc 0 Tmax := ⟨hs.1, hs.2.trans hT_mem.2⟩
    have hw0_le : w0 ≤ w s := by
      rw [← hw0_eq]
      exact hw_mono ⟨le_rfl, hTmax_pos.le⟩ hs_max hs.1
    have hzs_le : z s ≤ z0 := by
      rw [← hz0_eq]
      exact hz_anti ⟨le_rfl, hTmax_pos.le⟩ hs_max hs.1
    have hws_le_zs : w s ≤ z s := by
      have hds := hd_anti hs_max hT_mem hs.2
      dsimp [d] at hds hdT; linarith
    have hws_mem : w s ∈ unitIcc := ⟨hw0.trans hw0_le, hws_le_zs.trans (hzs_le.trans hz0)⟩
    have hzs_mem : z s ∈ unitIcc := ⟨hw0.trans (hw0_le.trans hws_le_zs), hzs_le.trans hz0⟩
    refine ⟨?_, ?_, hw0_le, hws_le_zs, hzs_le⟩
    · have hd := hw_deriv s hs_max; rwa [globExt_eq_of_mem hws_mem] at hd
    · have hd := hz_deriv s hs_max; rwa [globExt_eq_of_mem hzs_mem] at hd

/-! ### 3. Positive-Velocity Extensions and Antiderivative Diffeomorphisms -/

/-- Strictly positive global extension of $f$ from $[0, 1]$ (defaulting to $1$ if nonpositive). -/
noncomputable def posExt (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < f (unitProj x) then f (unitProj x) else 1

theorem posExt_def (f : ℝ → ℝ) :
    posExt f = fun x ↦ if 0 < f (unitProj x) then f (unitProj x) else 1 := by ext x; rw [posExt]

theorem posExt_apply (f : ℝ → ℝ) (x : ℝ) :
    posExt f x = if 0 < f (unitProj x) then f (unitProj x) else 1 := by rw [posExt]

theorem posExt_pos (f : ℝ → ℝ) (x : ℝ) : 0 < posExt f x := by
  rw [posExt_apply]; split_ifs with h <;> [exact h; exact zero_lt_one]

theorem posExt_eq_globExt {f : ℝ → ℝ} (hf_pos : ∀ u ∈ unitIcc, 0 < f u) (x : ℝ) :
    posExt f x = globExt f x := by
  simp [posExt_apply, globExt_apply, hf_pos (unitProj x) (unitProj_mem_unitIcc x)]

theorem posExt_eq_of_mem {f : ℝ → ℝ} (hf_pos : ∀ u ∈ unitIcc, 0 < f u) {x : ℝ}
    (hx : x ∈ unitIcc) : posExt f x = f x := by
  rw [posExt_eq_globExt hf_pos, globExt_eq_of_mem hx]

theorem continuous_posExt {f : ℝ → ℝ} (hf_cont : ContinuousOn f unitIcc)
    (hf_pos : ∀ u ∈ unitIcc, 0 < f u) : Continuous (posExt f) := by
  have heq : posExt f = globExt f := funext (posExt_eq_globExt hf_pos)
  rw [heq]
  exact continuous_globExt hf_cont

theorem exists_posExt_bounds {f : ℝ → ℝ} (hf_cont : ContinuousOn f unitIcc)
    (hf_pos : ∀ u ∈ unitIcc, 0 < f u) :
    ∃ ε M : ℝ, 0 < ε ∧ ε ≤ M ∧ ∀ x : ℝ, ε ≤ posExt f x ∧ posExt f x ≤ M := by
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_unitIcc.exists_isMinOn nonempty_unitIcc hf_cont
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_unitIcc.exists_isMaxOn nonempty_unitIcc hf_cont
  refine ⟨f xmin, f xmax, hf_pos xmin hxmin_mem, hxmin hxmax_mem, fun x ↦ ?_⟩
  rw [posExt_eq_globExt hf_pos, globExt_apply]
  exact ⟨hxmin (unitProj_mem_unitIcc x), hxmax (unitProj_mem_unitIcc x)⟩

/-- Antiderivative $u \mapsto \int_0^u \mathrm{posExt}(f, v)^{-1}\,dv$ of the reciprocal speed. -/
noncomputable def antiderivPos (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..u, (posExt f v)⁻¹

theorem antiderivPos_def (f : ℝ → ℝ) :
    antiderivPos f = fun u ↦ ∫ v in (0 : ℝ)..u, (posExt f v)⁻¹ := by ext u; rw [antiderivPos]

theorem antiderivPos_apply (f : ℝ → ℝ) (u : ℝ) :
    antiderivPos f u = ∫ v in (0 : ℝ)..u, (posExt f v)⁻¹ := by rw [antiderivPos]

theorem antiderivPos_zero (f : ℝ → ℝ) : antiderivPos f 0 = 0 := by simp [antiderivPos_apply]

theorem hasDerivAt_antiderivPos {f : ℝ → ℝ} (hf_cont : ContinuousOn f unitIcc)
    (hf_pos : ∀ u ∈ unitIcc, 0 < f u) (u : ℝ) :
    HasDerivAt (antiderivPos f) (posExt f u)⁻¹ u := by
  rw [antiderivPos_def]
  exact (Continuous.integral_hasStrictDerivAt
    ((continuous_posExt hf_cont hf_pos).inv₀ fun v ↦ (posExt_pos f v).ne') 0 u).hasDerivAt

theorem contDiff_antiderivPos {f : ℝ → ℝ} (hf_cont : ContinuousOn f unitIcc)
    (hf_pos : ∀ u ∈ unitIcc, 0 < f u) : ContDiff ℝ 1 (antiderivPos f) := by
  refine contDiff_one_iff_deriv.2
    ⟨fun u ↦ (hasDerivAt_antiderivPos hf_cont hf_pos u).differentiableAt, ?_⟩
  have hderiv : deriv (antiderivPos f) = fun u ↦ (posExt f u)⁻¹ :=
    funext fun u ↦ (hasDerivAt_antiderivPos hf_cont hf_pos u).deriv
  rw [hderiv]
  exact (continuous_posExt hf_cont hf_pos).inv₀ fun v ↦ (posExt_pos f v).ne'

theorem antiderivPos_sub_bounds {f : ℝ → ℝ} (hf_cont : ContinuousOn f unitIcc)
    (hf_pos : ∀ u ∈ unitIcc, 0 < f u) {ε M : ℝ} (hε : 0 < ε)
    (hbounds : ∀ x : ℝ, ε ≤ posExt f x ∧ posExt f x ≤ M) {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    M⁻¹ * (u₂ - u₁) ≤ antiderivPos f u₂ - antiderivPos f u₁ ∧
      antiderivPos f u₂ - antiderivPos f u₁ ≤ ε⁻¹ * (u₂ - u₁) := by
  have hcont_inv : Continuous (fun v ↦ (posExt f v)⁻¹) :=
    (continuous_posExt hf_cont hf_pos).inv₀ fun v ↦ (posExt_pos f v).ne'
  have hsub : antiderivPos f u₂ - antiderivPos f u₁ = ∫ v in u₁..u₂, (posExt f v)⁻¹ := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hcont_inv.intervalIntegrable (μ := volume) 0 u₁)
      (hcont_inv.intervalIntegrable (μ := volume) u₁ u₂)
    rw [antiderivPos_apply, antiderivPos_apply]; linarith
  rw [hsub]
  constructor
  · have hmono := intervalIntegral.integral_mono_on hu (intervalIntegrable_const (μ := volume))
      (hcont_inv.intervalIntegrable (μ := volume) u₁ u₂) fun v _ ↦
      inv_anti₀ (posExt_pos f v) (hbounds v).2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith
  · have hmono := intervalIntegral.integral_mono_on hu
      (hcont_inv.intervalIntegrable (μ := volume) u₁ u₂)
      (intervalIntegrable_const (μ := volume)) fun v _ ↦ inv_anti₀ hε (hbounds v).1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith

theorem strictMono_antiderivPos {f : ℝ → ℝ} (hf_cont : ContinuousOn f unitIcc)
    (hf_pos : ∀ u ∈ unitIcc, 0 < f u) : StrictMono (antiderivPos f) := by
  obtain ⟨ε, M, hε, hεM, hbounds⟩ := exists_posExt_bounds hf_cont hf_pos
  have hM : 0 < M := lt_of_lt_of_le hε hεM
  intro u₁ u₂ hlt
  have h1 := (antiderivPos_sub_bounds hf_cont hf_pos hε hbounds hlt.le).1
  have hpos : 0 < M⁻¹ * (u₂ - u₁) := mul_pos (inv_pos.2 hM) (sub_pos.2 hlt)
  linarith

theorem bijective_antiderivPos {f : ℝ → ℝ} (hf_cont : ContinuousOn f unitIcc)
    (hf_pos : ∀ u ∈ unitIcc, 0 < f u) : Function.Bijective (antiderivPos f) := by
  refine ⟨(strictMono_antiderivPos hf_cont hf_pos).injective, fun r ↦ ?_⟩
  obtain ⟨ε, M, hε, hεM, hbounds⟩ := exists_posExt_bounds hf_cont hf_pos
  have hM : 0 < M := lt_of_lt_of_le hε hεM
  set R : ℝ := M * (|r| + 1) + 1
  have hR_pos : 0 < R := by positivity
  have hMR : M⁻¹ * R = |r| + 1 + M⁻¹ := by dsimp [R]; field_simp [hM.ne']
  have hlo : antiderivPos f (-R) ≤ r := by
    have h1 := (antiderivPos_sub_bounds hf_cont hf_pos hε hbounds (by linarith : -R ≤ 0)).1
    rw [antiderivPos_zero] at h1
    linarith [neg_abs_le r, inv_pos.2 hM]
  have hhi : r ≤ antiderivPos f R := by
    have h1 := (antiderivPos_sub_bounds hf_cont hf_pos hε hbounds hR_pos.le).1
    rw [antiderivPos_zero] at h1
    linarith [le_abs_self r, inv_pos.2 hM]
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
    (contDiff_antiderivPos hf_cont hf_pos).continuous.continuousOn ⟨hlo, hhi⟩
  exact ⟨u, hu⟩

/-- Global inverse diffeomorphism of `antiderivPos f`. -/
noncomputable def invAntiderivPos (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  Function.invFun (antiderivPos f) r

theorem invAntiderivPos_def (f : ℝ → ℝ) :
    invAntiderivPos f = Function.invFun (antiderivPos f) := by ext r; rw [invAntiderivPos]

theorem invAntiderivPos_apply (f : ℝ → ℝ) (r : ℝ) :
    invAntiderivPos f r = Function.invFun (antiderivPos f) r := by rw [invAntiderivPos]

theorem antiderivPos_invAntiderivPos {f : ℝ → ℝ} (hf_cont : ContinuousOn f unitIcc)
    (hf_pos : ∀ u ∈ unitIcc, 0 < f u) (r : ℝ) :
    antiderivPos f (invAntiderivPos f r) = r := by
  rw [invAntiderivPos_apply]
  exact Function.rightInverse_invFun (bijective_antiderivPos hf_cont hf_pos).surjective r

theorem invAntiderivPos_antiderivPos {f : ℝ → ℝ} (hf_cont : ContinuousOn f unitIcc)
    (hf_pos : ∀ u ∈ unitIcc, 0 < f u) (u : ℝ) :
    invAntiderivPos f (antiderivPos f u) = u := by
  rw [invAntiderivPos_apply]
  exact Function.leftInverse_invFun (bijective_antiderivPos hf_cont hf_pos).injective u

theorem invAntiderivPos_zero {f : ℝ → ℝ} (hf_cont : ContinuousOn f unitIcc)
    (hf_pos : ∀ u ∈ unitIcc, 0 < f u) : invAntiderivPos f 0 = 0 := by
  have h0 := invAntiderivPos_antiderivPos hf_cont hf_pos 0
  rwa [antiderivPos_zero] at h0

theorem strictMono_invAntiderivPos {f : ℝ → ℝ} (hf_cont : ContinuousOn f unitIcc)
    (hf_pos : ∀ u ∈ unitIcc, 0 < f u) : StrictMono (invAntiderivPos f) := by
  intro r₁ r₂ hlt
  by_contra hle
  push Not at hle
  have hmono := (strictMono_antiderivPos hf_cont hf_pos).monotone hle
  rw [antiderivPos_invAntiderivPos hf_cont hf_pos,
    antiderivPos_invAntiderivPos hf_cont hf_pos] at hmono
  linarith

theorem abs_invAntiderivPos_sub_le {f : ℝ → ℝ} (hf_cont : ContinuousOn f unitIcc)
    (hf_pos : ∀ u ∈ unitIcc, 0 < f u) {ε M : ℝ} (hε : 0 < ε) (hεM : ε ≤ M)
    (hbounds : ∀ x : ℝ, ε ≤ posExt f x ∧ posExt f x ≤ M) (r₁ r₂ : ℝ) :
    |invAntiderivPos f r₁ - invAntiderivPos f r₂| ≤ M * |r₁ - r₂| := by
  have hM : 0 < M := lt_of_lt_of_le hε hεM
  have haux : ∀ a b : ℝ, invAntiderivPos f a ≤ invAntiderivPos f b →
      invAntiderivPos f b - invAntiderivPos f a ≤ M * (b - a) := by
    intro a b hu
    have h1 := (antiderivPos_sub_bounds hf_cont hf_pos hε hbounds hu).1
    rw [antiderivPos_invAntiderivPos hf_cont hf_pos,
      antiderivPos_invAntiderivPos hf_cont hf_pos] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hM.le
    have hcancel : M * (M⁻¹ * (invAntiderivPos f b - invAntiderivPos f a)) =
        invAntiderivPos f b - invAntiderivPos f a := by field_simp [hM.ne']
    linarith
  rcases le_total (invAntiderivPos f r₁) (invAntiderivPos f r₂) with hu | hu
  · have h := haux r₁ r₂ hu
    have hr : 0 ≤ r₂ - r₁ := by nlinarith [sub_nonneg.2 hu]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu), abs_sub_comm, abs_of_nonneg hr]
    exact h
  · have h := haux r₂ r₁ hu
    have hr : 0 ≤ r₁ - r₂ := by nlinarith [sub_nonneg.2 hu]
    rw [abs_of_nonneg (sub_nonneg.2 hu), abs_of_nonneg hr]
    exact h

theorem continuous_invAntiderivPos {f : ℝ → ℝ} (hf_cont : ContinuousOn f unitIcc)
    (hf_pos : ∀ u ∈ unitIcc, 0 < f u) : Continuous (invAntiderivPos f) := by
  obtain ⟨ε, M, hε, hεM, hbounds⟩ := exists_posExt_bounds hf_cont hf_pos
  have hM : 0 < M := lt_of_lt_of_le hε hεM
  rw [Metric.continuous_iff]
  intro r δ hδ
  refine ⟨δ / M, div_pos hδ hM, fun r' hr' ↦ ?_⟩
  rw [Real.dist_eq] at hr' ⊢
  calc |invAntiderivPos f r' - invAntiderivPos f r|
      ≤ M * |r' - r| := abs_invAntiderivPos_sub_le hf_cont hf_pos hε hεM hbounds r' r
    _ < M * (δ / M) := mul_lt_mul_of_pos_left hr' hM
    _ = δ := by field_simp [hM.ne']

theorem hasDerivAt_invAntiderivPos {f : ℝ → ℝ} (hf_cont : ContinuousOn f unitIcc)
    (hf_pos : ∀ u ∈ unitIcc, 0 < f u) (r : ℝ) :
    HasDerivAt (invAntiderivPos f) (posExt f (invAntiderivPos f r)) r := by
  have hd := hasDerivAt_antiderivPos hf_cont hf_pos (invAntiderivPos f r)
  have hne : (posExt f (invAntiderivPos f r))⁻¹ ≠ 0 := inv_ne_zero (posExt_pos f _).ne'
  have hinv := hd.of_local_left_inverse
    (continuous_invAntiderivPos hf_cont hf_pos).continuousAt hne
    (Filter.Eventually.of_forall (antiderivPos_invAntiderivPos hf_cont hf_pos))
  rwa [inv_inv] at hinv

end Papers.arxiv_2307_13195
