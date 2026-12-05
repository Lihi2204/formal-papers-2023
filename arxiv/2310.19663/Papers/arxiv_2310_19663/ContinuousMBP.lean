module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dianming Hou, Zhonghua Qiao, Lili Ju, "A
   linear doubly stabilized Crank-Nicolson scheme for the Allen-Cahn equation with a general
   mobility", arXiv:2310.19663 (v1), https://arxiv.org/abs/2310.19663. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19663.ContinuousModel
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Maximum Bound Principle and Non-Constant Exact Solutions

Proves the continuous maximum bound principle (MBP) for classical solutions of the 2D Allen–Cahn
equation with general mobility and homogeneous Neumann boundary conditions, and constructs two
non-constant, strictly time-evolving exact PDE solutions (with constant mobility $M \equiv 1$ and
variable mobility $M(\rho) = (2 + \rho^2)^{-1}$) exhibiting strictly positive free energy and
strictly negative continuous energy dissipation rate.

## Main declarations

- Continuous maximum bound principle:
  `Papers.arxiv_2310_19663.IsAllenCahnSolution.abs_le_one_of_init_nonneg`,
  `Papers.arxiv_2310_19663.IsAllenCahnSolution.abs_le_one_of_init`.
- Non-constant exact PDE solution (constant mobility $M \equiv 1$):
  `Papers.arxiv_2310_19663.exactSolConst`,
  `Papers.arxiv_2310_19663.isAllenCahnSolution_exactSolConst`,
  `Papers.arxiv_2310_19663.hasSection3Regularity_exactSolConst`,
  `Papers.arxiv_2310_19663.exactSolConst_init_abs_le_one`,
  `Papers.arxiv_2310_19663.exactSolConst_energy_pos_and_deriv_neg`.
- Non-constant exact PDE solution (variable mobility $M(\rho) = (2 + \rho^2)^{-1}$, varying in
  $x$, $y$, and $t$):
  `Papers.arxiv_2310_19663.varMobilityCos`,
  `Papers.arxiv_2310_19663.varMobilityCos_props`,
  `Papers.arxiv_2310_19663.exactSolCos`,
  `Papers.arxiv_2310_19663.isAllenCahnSolution_exactSolCos`,
  `Papers.arxiv_2310_19663.hasSection3Regularity_exactSolCos`,
  `Papers.arxiv_2310_19663.exactSolCos_init_abs_le_one`,
  `Papers.arxiv_2310_19663.exactSolCos_energy_pos_and_deriv_neg`.

## Source correspondence

- `CN-AC-older-version.tex` (`arXiv:2310.19663v1`):
  - Section 1 (`tex:178`): continuous maximum bound principle
    $|\phi(\mathbf{x}, 0)| \le 1 \implies |\phi(\mathbf{x}, t)| \le 1$ for $t \ge 0$.
  - Section 1, Equations (1.1)–(1.3):
    non-constant exact solutions witnessing non-trivial PDE evolution and strictly negative energy
    dissipation rate.
-/

@[expose] public section

namespace Papers.arxiv_2310_19663

open scoped Topology Interval

/-! ### Continuous Maximum Bound Principle (Section 1) -/

section ContinuousMBP

private lemma derivWithin_eq_zero_of_max_neumann {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 L))
    (h0 : derivWithin f (Set.Icc 0 L) 0 = 0) (hR : derivWithin f (Set.Icc 0 L) L = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc 0 L) (hmax : ∀ x ∈ Set.Icc 0 L, f x ≤ f x₀) :
    derivWithin f (Set.Icc 0 L) x₀ = 0 := by
  by_cases hleft : x₀ = 0
  · subst hleft; exact h0
  · by_cases hright : x₀ = L
    · subst hright; exact hR
    · have hx_oo : x₀ ∈ Set.Ioo 0 L :=
        ⟨lt_of_le_of_ne hx₀.1 (Ne.symm hleft), lt_of_le_of_ne hx₀.2 hright⟩
      have hd : HasDerivWithinAt f (derivWithin f (Set.Icc 0 L) x₀) (Set.Icc 0 L) x₀ :=
        ((hf.differentiableOn one_ne_zero) x₀ hx₀).hasDerivWithinAt
      have hd_at : HasDerivAt f (derivWithin f (Set.Icc 0 L) x₀) x₀ :=
        hd.hasDerivAt (Icc_mem_nhds hx_oo.1 hx_oo.2)
      have hloc : IsLocalMax f x₀ :=
        Filter.eventually_of_mem (Icc_mem_nhds hx_oo.1 hx_oo.2) hmax
      exact hloc.hasDerivAt_eq_zero hd_at

private lemma second_derivWithin_nonpos_of_max {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 L)) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc 0 L)
    (hmax : ∀ x ∈ Set.Icc 0 L, f x ≤ f x₀)
    (hd0 : derivWithin f (Set.Icc 0 L) x₀ = 0) :
    iteratedDerivWithin 2 f (Set.Icc 0 L) x₀ ≤ 0 := by
  have huniq : UniqueDiffOn ℝ (Set.Icc 0 L) := uniqueDiffOn_Icc hL
  have hdf : ∀ x ∈ Set.Icc 0 L,
      HasDerivWithinAt f (derivWithin f (Set.Icc 0 L) x) (Set.Icc 0 L) x :=
    fun x hx ↦ ((hf.differentiableOn (by norm_num)) x hx).hasDerivWithinAt
  have hd2 : HasDerivWithinAt (derivWithin f (Set.Icc 0 L))
      (iteratedDerivWithin 2 f (Set.Icc 0 L) x₀) (Set.Icc 0 L) x₀ := by
    have hcd1 : ContDiffOn ℝ 1 (derivWithin f (Set.Icc 0 L)) (Set.Icc 0 L) :=
      hf.derivWithin huniq (m := 1) (by norm_num)
    have h1 := ((hcd1.differentiableOn one_ne_zero) x₀ hx₀).hasDerivWithinAt
    rwa [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  by_contra hpos_not
  have hpos : 0 < iteratedDerivWithin 2 f (Set.Icc 0 L) x₀ := lt_of_not_ge hpos_not
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds] at hd2
  obtain ⟨r, hr_pos, hr⟩ := hd2 (iteratedDerivWithin 2 f (Set.Icc 0 L) x₀ / 2) (half_pos hpos)
  by_cases hxL : x₀ < L
  · let y := min L (x₀ + r / 2)
    have hy_gt : x₀ < y := lt_min hxL (by linarith)
    have hy_mem : y ∈ Set.Icc 0 L := ⟨le_trans hx₀.1 hy_gt.le, min_le_left _ _⟩
    have hd_pos : ∀ z ∈ Set.Ioo x₀ y, 0 < derivWithin f (Set.Icc 0 L) z := by
      intro z hz
      have hz_mem : z ∈ Set.Icc 0 L \ {x₀} :=
        ⟨⟨le_trans hx₀.1 hz.1.le, le_trans hz.2.le hy_mem.2⟩, ne_of_gt hz.1⟩
      have hz_dist : dist z x₀ < r := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.2 hz.1)]
        have : y ≤ x₀ + r / 2 := min_le_right _ _
        linarith [hz.2]
      have hsl := hr hz_mem hz_dist
      rw [Real.dist_eq, slope_def_field, hd0, sub_zero] at hsl
      have hgt : iteratedDerivWithin 2 f (Set.Icc 0 L) x₀ / 2 <
          derivWithin f (Set.Icc 0 L) z / (z - x₀) := by linarith [(abs_lt.1 hsl).1]
      exact (div_pos_iff_of_pos_right (sub_pos.2 hz.1)).1 (lt_trans (half_pos hpos) hgt)
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (derivWithin f (Set.Icc 0 L)) hy_gt
      (hf.continuousOn.mono (Set.Icc_subset_Icc hx₀.1 hy_mem.2))
      fun z hz ↦ (hdf z ⟨le_trans hx₀.1 hz.1.le, le_trans hz.2.le hy_mem.2⟩).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt hx₀.1 hz.1) (lt_of_lt_of_le hz.2 hy_mem.2))
    have hfy_gt : f x₀ < f y := by
      have h1 := hd_pos c hc_mem
      rw [hc_eq, div_pos_iff_of_pos_right (sub_pos.2 hy_gt)] at h1
      linarith
    linarith [hmax y hy_mem]
  · have hx_eq : x₀ = L := le_antisymm hx₀.2 (not_lt.1 hxL)
    let y := max 0 (x₀ - r / 2)
    have hy_lt : y < x₀ := max_lt (hx_eq ▸ hL) (by linarith)
    have hy_mem : y ∈ Set.Icc 0 L := ⟨le_max_left _ _, hy_lt.le.trans hx₀.2⟩
    have hd_neg : ∀ z ∈ Set.Ioo y x₀, derivWithin f (Set.Icc 0 L) z < 0 := by
      intro z hz
      have hz_mem : z ∈ Set.Icc 0 L \ {x₀} :=
        ⟨⟨le_trans hy_mem.1 hz.1.le, le_trans hz.2.le hx₀.2⟩, ne_of_lt hz.2⟩
      have hz_dist : dist z x₀ < r := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.2 hz.2)]
        have : x₀ - r / 2 ≤ y := le_max_right _ _
        linarith [hz.1]
      have hsl := hr hz_mem hz_dist
      rw [Real.dist_eq, slope_def_field, hd0, sub_zero] at hsl
      have hgt : iteratedDerivWithin 2 f (Set.Icc 0 L) x₀ / 2 <
          derivWithin f (Set.Icc 0 L) z / (z - x₀) := by linarith [(abs_lt.1 hsl).1]
      have hmul := mul_lt_mul_of_neg_right hgt (sub_neg.2 hz.2)
      rw [div_mul_cancel₀ _ (sub_ne_zero.2 (ne_of_lt hz.2))] at hmul
      nlinarith [sub_neg.2 hz.2, half_pos hpos]
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (derivWithin f (Set.Icc 0 L)) hy_lt
      (hf.continuousOn.mono (Set.Icc_subset_Icc hy_mem.1 hx₀.2))
      fun z hz ↦ (hdf z ⟨le_trans hy_mem.1 hz.1.le, le_trans hz.2.le hx₀.2⟩).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt hy_mem.1 hz.1) (lt_of_lt_of_le hz.2 hx₀.2))
    have hfy_gt : f x₀ < f y := by
      have h1 := hd_neg c hc_mem
      rw [hc_eq, div_neg_iff] at h1
      rcases h1 with ⟨_, hbad⟩ | ⟨hnum, _⟩
      · linarith [sub_pos.2 hy_lt]
      · linarith
    linarith [hmax y hy_mem]

private lemma derivWithin_nonneg_of_max_gt_left {a b : ℝ} {g : ℝ → ℝ}
    (hg : DifferentiableOn ℝ g (Set.Icc a b)) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioc a b)
    (hmax : ∀ t ∈ Set.Icc a b, g t ≤ g t₀) :
    0 ≤ derivWithin g (Set.Icc a b) t₀ := by
  have hd : HasDerivWithinAt g (derivWithin g (Set.Icc a b) t₀) (Set.Icc a b) t₀ :=
    (hg t₀ ⟨ht₀.1.le, ht₀.2⟩).hasDerivWithinAt
  by_contra hneg_not
  have hneg : derivWithin g (Set.Icc a b) t₀ < 0 := lt_of_not_ge hneg_not
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds] at hd
  obtain ⟨r, hr_pos, hr⟩ := hd (-derivWithin g (Set.Icc a b) t₀ / 2) (by linarith)
  let s := max ((a + t₀) / 2) (t₀ - r / 2)
  have hs_lt : s < t₀ := max_lt (by linarith [ht₀.1]) (by linarith)
  have hs_mem : s ∈ Set.Icc a b \ {t₀} :=
    ⟨⟨le_trans (by linarith [ht₀.1]) (le_max_left _ _), hs_lt.le.trans ht₀.2⟩, ne_of_lt hs_lt⟩
  have hs_dist : dist s t₀ < r := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.2 hs_lt)]
    have : t₀ - r / 2 ≤ s := le_max_right _ _
    linarith
  have hsl := hr hs_mem hs_dist
  rw [Real.dist_eq, slope_def_field] at hsl
  have hlt : (g s - g t₀) / (s - t₀) < derivWithin g (Set.Icc a b) t₀ / 2 := by
    linarith [(abs_lt.1 hsl).2]
  have hmul := mul_lt_mul_of_neg_right hlt (sub_neg.2 hs_lt)
  rw [div_mul_cancel₀ _ (sub_ne_zero.2 (ne_of_lt hs_lt))] at hmul
  have hgs_gt : g t₀ < g s := by nlinarith [sub_neg.2 hs_lt, hneg]
  linarith [hmax s hs_mem.1]

private lemma sol_le_one_slab {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) {t_a t_b : ℝ} (hta : 0 ≤ t_a) (htb : t_b ≤ T)
    (hab : t_a ≤ t_b)
    (hmob : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc t_a t_b,
      1 < φ (x, y, t) → 0 ≤ mob (φ (x, y, t)))
    (hinit : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, φ (x, y, t_a) ≤ 1) :
    ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc t_a t_b, φ (x, y, t) ≤ 1 := by
  intro x₀ hx₀ y₀ hy₀ t₀ ht₀
  by_cases heq : t_a = t_b
  · have ht_eq : t₀ = t_a := le_antisymm (ht₀.2.trans heq.symm.le) ht₀.1
    rw [ht_eq]; exact hinit x₀ hx₀ y₀ hy₀
  · have hlt_ab : t_a < t_b := lt_of_le_of_ne hab heq
    by_contra hgt_not
    have hgt : 1 < φ (x₀, y₀, t₀) := lt_of_not_ge hgt_not
    set δ := (φ (x₀, y₀, t₀) - 1) / (2 * (t_b - t_a))
    have hδ_pos : 0 < δ := div_pos (sub_pos.2 hgt) (by linarith)
    let K : Set (ℝ × ℝ × ℝ) := Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ ×ˢ Set.Icc t_a t_b
    have hK_sub : K ⊆ Set.Icc 0 LΩ ×ˢ Set.Icc 0 LΩ ×ˢ Set.Icc 0 T :=
      fun p hp ↦ ⟨hp.1, hp.2.1, hta.trans hp.2.2.1, hp.2.2.2.trans htb⟩
    let g : ℝ × ℝ × ℝ → ℝ := fun p ↦ φ p - δ * (p.2.2 - t_a)
    have hg_cont : ContinuousOn g K :=
      (hφ.contDiff.continuousOn.mono hK_sub).sub
        (continuousOn_const.mul ((by fun_prop : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ p.2.2) K).sub
          continuousOn_const))
    have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    obtain ⟨⟨xm, ym, tm⟩, ⟨hxm, hym, htm⟩, hmax⟩ :=
      hK_comp.exists_isMaxOn ⟨(x₀, y₀, t₀), hx₀, hy₀, ht₀⟩ hg_cont
    dsimp only at hxm hym htm
    have hg_le : ∀ p ∈ K, g p ≤ g (xm, ym, tm) := fun p hp ↦ hmax hp
    have hg_x₀ : 1 < g (x₀, y₀, t₀) := by
      dsimp only [g, δ]
      have hle : t₀ - t_a ≤ t_b - t_a := by linarith [ht₀.2]
      have hmul : (φ (x₀, y₀, t₀) - 1) / (2 * (t_b - t_a)) * (t₀ - t_a) ≤
          (φ (x₀, y₀, t₀) - 1) / 2 := by
        have hpos_ab : 0 < 2 * (t_b - t_a) := by linarith
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos_ab (by norm_num)]
        nlinarith [hgt, hle]
      linarith
    have hg_max_gt : 1 < g (xm, ym, tm) := lt_of_lt_of_le hg_x₀ (hg_le _ ⟨hx₀, hy₀, ht₀⟩)
    have htm_gt : t_a < tm := by
      by_contra hle_ta
      have htm_eq : tm = t_a := le_antisymm (not_lt.1 hle_ta) htm.1
      have hg_ta : g (xm, ym, tm) ≤ 1 := by
        dsimp only [g]; rw [htm_eq, sub_self, mul_zero, sub_zero]
        exact hinit xm hxm ym hym
      linarith
    have hφ_gt : 1 < φ (xm, ym, tm) := by dsimp only [g] at hg_max_gt; nlinarith [hδ_pos, htm_gt]
    have htm_T : tm ∈ Set.Icc 0 T := ⟨hta.trans htm.1, htm.2.trans htb⟩
    have hx_cd : ContDiffOn ℝ 2 (fun ξ ↦ φ (ξ, ym, tm)) (Set.Icc 0 LΩ) :=
      hφ.contDiff.comp (f := fun ξ : ℝ ↦ (ξ, ym, tm)) (by fun_prop) fun ξ hξ ↦ ⟨hξ, hym, htm_T⟩
    have hx_max : ∀ ξ ∈ Set.Icc 0 LΩ, φ (ξ, ym, tm) ≤ φ (xm, ym, tm) := fun ξ hξ ↦ by
      have hm := hg_le (ξ, ym, tm) ⟨hξ, hym, htm⟩; dsimp only [g] at hm; linarith
    have hdx0 := derivWithin_eq_zero_of_max_neumann hφ.LΩ_pos (hx_cd.of_le one_le_two)
      (hφ.neumann_left ym hym tm htm_T) (hφ.neumann_right ym hym tm htm_T) hxm hx_max
    have hd2x := second_derivWithin_nonpos_of_max hφ.LΩ_pos hx_cd hxm hx_max hdx0
    have hy_cd : ContDiffOn ℝ 2 (fun η ↦ φ (xm, η, tm)) (Set.Icc 0 LΩ) :=
      hφ.contDiff.comp (f := fun η : ℝ ↦ (xm, η, tm)) (by fun_prop) fun η hη ↦ ⟨hxm, hη, htm_T⟩
    have hy_max : ∀ η ∈ Set.Icc 0 LΩ, φ (xm, η, tm) ≤ φ (xm, ym, tm) := fun η hη ↦ by
      have hm := hg_le (xm, η, tm) ⟨hxm, hη, htm⟩; dsimp only [g] at hm; linarith
    have hdy0 := derivWithin_eq_zero_of_max_neumann hφ.LΩ_pos (hy_cd.of_le one_le_two)
      (hφ.neumann_bottom xm hxm tm htm_T) (hφ.neumann_top xm hxm tm htm_T) hym hy_max
    have hd2y := second_derivWithin_nonpos_of_max hφ.LΩ_pos hy_cd hym hy_max hdy0
    have hlap_nonpos : laplacianWithinφ φ LΩ xm ym tm ≤ 0 := by
      rw [laplacianWithinφ_def]; linarith
    have ht_cd_T : ContDiffOn ℝ 2 (fun s ↦ φ (xm, ym, s)) (Set.Icc 0 T) :=
      hφ.contDiff.comp (f := fun s : ℝ ↦ (xm, ym, s)) (by fun_prop) fun s hs ↦ ⟨hxm, hym, hs⟩
    have hdf_T : HasDerivWithinAt (fun s ↦ φ (xm, ym, s))
        (derivWithin (fun s ↦ φ (xm, ym, s)) (Set.Icc 0 T) tm) (Set.Icc 0 T) tm :=
      ((ht_cd_T.differentiableOn (by norm_num)) tm htm_T).hasDerivWithinAt
    have hdf_ab : HasDerivWithinAt (fun s ↦ φ (xm, ym, s))
        (derivWithin (fun s ↦ φ (xm, ym, s)) (Set.Icc 0 T) tm) (Set.Icc t_a t_b) tm :=
      hdf_T.mono (Set.Icc_subset_Icc hta htb)
    have hlin_d : HasDerivWithinAt (fun s ↦ δ * (s - t_a)) δ (Set.Icc t_a t_b) tm := by
      simpa using (((hasDerivAt_id tm).sub_const t_a).const_mul δ).hasDerivWithinAt
    have hdg_ab : HasDerivWithinAt (fun s ↦ g (xm, ym, s))
        (derivWithin (fun s ↦ φ (xm, ym, s)) (Set.Icc 0 T) tm - δ) (Set.Icc t_a t_b) tm :=
      hdf_ab.sub hlin_d
    have hg_diff_ab : DifferentiableOn ℝ (fun s ↦ g (xm, ym, s)) (Set.Icc t_a t_b) := by
      intro s hs
      have hs_T : s ∈ Set.Icc 0 T := ⟨hta.trans hs.1, hs.2.trans htb⟩
      exact (((ht_cd_T.differentiableOn (by norm_num)) s hs_T).mono
        (Set.Icc_subset_Icc hta htb)).sub
        (((differentiableAt_id.sub_const t_a).const_mul δ).differentiableWithinAt)
    have hdg_nonneg := derivWithin_nonneg_of_max_gt_left hg_diff_ab ⟨htm_gt, htm.2⟩
      fun s hs ↦ hg_le (xm, ym, s) ⟨hxm, hym, hs⟩
    rw [hdg_ab.derivWithin (uniqueDiffOn_Icc hlt_ab tm htm)] at hdg_nonneg
    have hpde := hφ.pde xm hxm ym hym tm htm_T
    have hmob_nn := hmob xm hxm ym hym tm htm hφ_gt
    have hF'_pos : 0 < doubleWellDeriv (φ (xm, ym, tm)) := by
      rw [doubleWellDeriv_def, show φ (xm, ym, tm) ^ 3 - φ (xm, ym, tm) =
        φ (xm, ym, tm) * (φ (xm, ym, tm) - 1) * (φ (xm, ym, tm) + 1) by ring]
      exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hmu_pos : 0 < -ε ^ 2 * laplacianWithinφ φ LΩ xm ym tm +
        doubleWellDeriv (φ (xm, ym, tm)) := by nlinarith [sq_nonneg ε, hlap_nonpos, hF'_pos]
    have hrhs_nonpos : -mob (φ (xm, ym, tm)) *
        (-ε ^ 2 * laplacianWithinφ φ LΩ xm ym tm + doubleWellDeriv (φ (xm, ym, tm))) ≤ 0 := by
      nlinarith [hmob_nn, hmu_pos]
    linarith [hdg_nonneg, hδ_pos, hpde, hrhs_nonpos]

private lemma sol_le_one_of_nhds_nonneg {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ) {η : ℝ} (hη : 0 < η)
    (hmob : ∀ ρ, 1 < ρ → ρ ≤ 1 + η → 0 ≤ mob ρ)
    (hinit : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, φ (x, y, 0) ≤ 1) :
    ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, φ (x, y, t) ≤ 1 := by
  obtain ⟨Mt, hMt_nn, hMt⟩ := hφ.exists_deriv_t_bound
  have hlip : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      |φ (x, y, t₂) - φ (x, y, t₁)| ≤ Mt * |t₂ - t₁| := by
    intro x hx y hy t₁ ht₁ t₂ ht₂
    have hdiff : DifferentiableOn ℝ (fun s ↦ φ (x, y, s)) (Set.Icc 0 T) :=
      (hφ.contDiff.comp (f := fun s : ℝ ↦ (x, y, s)) (by fun_prop)
        fun s hs ↦ ⟨hx, hy, hs⟩).differentiableOn (by norm_num)
    have hbd : ∀ s ∈ Set.Icc 0 T, ‖derivWithin (fun r ↦ φ (x, y, r)) (Set.Icc 0 T) s‖ ≤ Mt :=
      fun s hs ↦ by rw [Real.norm_eq_abs]; exact hMt x hx y hy s hs
    simpa only [Real.norm_eq_abs, mul_comm] using
      Convex.norm_image_sub_le_of_norm_derivWithin_le hdiff hbd (convex_Icc (0 : ℝ) T) ht₁ ht₂
  set Δ : ℝ := η / (Mt + 1)
  have hΔ_pos : 0 < Δ := div_pos hη (by linarith)
  have hMt_Δ : Mt * Δ ≤ η := by
    dsimp only [Δ]
    rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < Mt + 1)]
    nlinarith [hMt_nn, hη]
  have hstep : ∀ k : ℕ, ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ,
      ∀ t ∈ Set.Icc 0 (min T ((k : ℝ) * Δ)), φ (x, y, t) ≤ 1 := by
    intro k
    induction k with
    | zero =>
      intro x hx y hy t ht
      have ht0 : t = 0 := by
        have hmin : min T ((0 : ℕ) * Δ) = 0 := by simp [hφ.T_pos.le]
        rw [hmin] at ht; exact le_antisymm ht.2 ht.1
      rw [ht0]; exact hinit x hx y hy
    | succ k ih =>
      set ta : ℝ := min T ((k : ℝ) * Δ)
      set tb : ℝ := min T (((k + 1 : ℕ) : ℝ) * Δ)
      have hta_nn : 0 ≤ ta := le_min hφ.T_pos.le (mul_nonneg (Nat.cast_nonneg k) hΔ_pos.le)
      have htb_le : tb ≤ T := min_le_left _ _
      have hta_le_tb : ta ≤ tb := min_le_min_left T (by push_cast; nlinarith [hΔ_pos])
      have htb_sub : tb - ta ≤ Δ := by
        dsimp only [ta, tb]
        by_cases h1 : T ≤ (k : ℝ) * Δ
        · have h2 : T ≤ ((k + 1 : ℕ) : ℝ) * Δ := by push_cast; linarith
          rw [min_eq_left h1, min_eq_left h2, sub_self]; exact hΔ_pos.le
        · rw [min_eq_right (le_of_not_ge h1)]
          calc min T (((k + 1 : ℕ) : ℝ) * Δ) - (k : ℝ) * Δ
              ≤ ((k + 1 : ℕ) : ℝ) * Δ - (k : ℝ) * Δ := sub_le_sub_right (min_le_right _ _) _
            _ = Δ := by push_cast; ring
      have hinit_ta : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, φ (x, y, ta) ≤ 1 :=
        fun x hx y hy ↦ ih x hx y hy ta ⟨hta_nn, le_rfl⟩
      have hslab := sol_le_one_slab hφ hta_nn htb_le hta_le_tb
        (fun x hx y hy t ht hgt ↦ ?_) hinit_ta
      · intro x hx y hy t ht
        by_cases hle : t ≤ ta
        · exact ih x hx y hy t ⟨ht.1, hle⟩
        · exact hslab x hx y hy t ⟨le_of_not_ge hle, ht.2⟩
      · have hdiff := hlip x hx y hy ta ⟨hta_nn, min_le_left _ _⟩ t
          ⟨hta_nn.trans ht.1, ht.2.trans htb_le⟩
        have hdt : |t - ta| ≤ Δ := by
          rw [abs_of_nonneg (sub_nonneg.2 ht.1)]; linarith [ht.2, htb_sub]
        have hle_eta : φ (x, y, t) ≤ 1 + η := by
          have h1 : φ (x, y, t) - φ (x, y, ta) ≤ Mt * Δ :=
            (le_abs_self _).trans (hdiff.trans (mul_le_mul_of_nonneg_left hdt hMt_nn))
          linarith [hinit_ta x hx y hy, hMt_Δ]
        exact hmob (φ (x, y, t)) hgt hle_eta
  intro x hx y hy t ht
  obtain ⟨K, hK⟩ := exists_nat_gt (T / Δ)
  have hT_le : T ≤ (K : ℝ) * Δ := (div_lt_iff₀ hΔ_pos).1 hK |>.le
  exact hstep K x hx y hy t ⟨ht.1, le_min ht.2 (ht.2.trans hT_le)⟩

/-- Continuous maximum bound principle under global nonnegativity of the mobility outside `[-1, 1]`:
if `|φ(x, y, 0)| ≤ 1` on `[0, LΩ]^2` and `0 ≤ mob ρ` whenever `1 < |ρ|`, then `|φ(x, y, t)| ≤ 1`
for all `(x, y, t) ∈ [0, LΩ]^2 × [0, T]`. -/
theorem IsAllenCahnSolution.abs_le_one_of_init_nonneg
    {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ)
    (hmob : ∀ ρ : ℝ, 1 < |ρ| → 0 ≤ mob ρ)
    (hinit : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, |φ (x, y, 0)| ≤ 1) :
    ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, |φ (x, y, t)| ≤ 1 := by
  have hup := sol_le_one_slab hφ le_rfl le_rfl hφ.T_pos.le
    (fun x _ y _ t _ hgt ↦ hmob _ (by rw [abs_of_pos (by linarith)]; exact hgt))
    (fun x hx y hy ↦ (abs_le.1 (hinit x hx y hy)).2)
  have hdn := sol_le_one_slab hφ.neg_sol le_rfl le_rfl hφ.T_pos.le
    (fun x _ y _ t _ hgt ↦ by
      rw [neg_neg]
      exact hmob (φ (x, y, t)) (by rw [abs_of_neg (by linarith)]; exact hgt))
    (fun x hx y hy ↦ by linarith [(abs_le.1 (hinit x hx y hy)).1])
  intro x hx y hy t ht
  rw [abs_le]
  exact ⟨by have h := hdn x hx y hy t ht; linarith, hup x hx y hy t ht⟩

/-- Continuous maximum bound principle for classical Allen–Cahn solutions with mobility continuous
and strictly positive at `±1`: if `|φ(x, y, 0)| ≤ 1` on `[0, LΩ]^2`, then `|φ(x, y, t)| ≤ 1` on
`[0, LΩ]^2 × [0, T]`. -/
theorem IsAllenCahnSolution.abs_le_one_of_init
    {LΩ T ε : ℝ} {mob : ℝ → ℝ} {φ : ℝ × ℝ × ℝ → ℝ}
    (hφ : IsAllenCahnSolution LΩ T ε mob φ)
    (hcont1 : ContinuousAt mob 1) (hcont_neg1 : ContinuousAt mob (-1))
    (hpos1 : 0 < mob 1) (hpos_neg1 : 0 < mob (-1))
    (hinit : ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, |φ (x, y, 0)| ≤ 1) :
    ∀ x ∈ Set.Icc 0 LΩ, ∀ y ∈ Set.Icc 0 LΩ, ∀ t ∈ Set.Icc 0 T, |φ (x, y, t)| ≤ 1 := by
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.1 hcont1 (mob 1 / 2) (half_pos hpos1)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.1 hcont_neg1 (mob (-1) / 2)
    (half_pos hpos_neg1)
  have hup := sol_le_one_of_nhds_nonneg hφ (half_pos hδ₁_pos) (fun ρ hgt hle ↦ by
    have hd : dist ρ 1 < δ₁ := by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
    have hm := hδ₁ hd; rw [Real.dist_eq] at hm; linarith [(abs_lt.1 hm).1])
    (fun x hx y hy ↦ (abs_le.1 (hinit x hx y hy)).2)
  have hdn := sol_le_one_of_nhds_nonneg hφ.neg_sol (half_pos hδ₂_pos) (fun ρ hgt hle ↦ by
    have hd : dist (-ρ) (-1) < δ₂ := by
      rw [Real.dist_eq, show -ρ - -1 = -(ρ - 1) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith
    have hm := hδ₂ hd; rw [Real.dist_eq] at hm; linarith [(abs_lt.1 hm).1])
    (fun x hx y hy ↦ by linarith [(abs_le.1 (hinit x hx y hy)).1])
  intro x hx y hy t ht
  rw [abs_le]
  exact ⟨by have h := hdn x hx y hy t ht; linarith, hup x hx y hy t ht⟩

end ContinuousMBP

/-! ### Non-Constant Exact PDE Solutions (Constant and Variable Mobility) -/

/-- Smooth spatially uniform, strictly time-evolving exact Allen–Cahn solution
`φ(x, y, t) = (1 + 3 e^{-2t})^{-1/2}` for constant mobility `M ≡ 1`, satisfying `φ(x, y, 0) = 1/2`
and `∂_t φ = φ - φ^3 = -F'(φ) > 0`. -/
noncomputable def exactSolConst (p : ℝ × ℝ × ℝ) : ℝ :=
  (Real.sqrt (1 + 3 * Real.exp (-2 * p.2.2)))⁻¹

lemma exactSolConst_def (p : ℝ × ℝ × ℝ) :
    exactSolConst p = (Real.sqrt (1 + 3 * Real.exp (-2 * p.2.2)))⁻¹ := rfl

private lemma exactSolConst_pos_denom (t : ℝ) : 0 < 1 + 3 * Real.exp (-2 * t) := by
  have := Real.exp_pos (-2 * t); linarith

private lemma exactSolConst_contDiff : ContDiff ℝ ⊤ exactSolConst := by
  have h1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ 1 + 3 * Real.exp (-2 * p.2.2)) := by fun_prop
  have h2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ ↦ Real.sqrt (1 + 3 * Real.exp (-2 * p.2.2))) :=
    h1.sqrt (fun p ↦ (exactSolConst_pos_denom p.2.2).ne')
  exact h2.inv fun p ↦ (Real.sqrt_pos.2 (exactSolConst_pos_denom p.2.2)).ne'

private lemma hasDerivAt_exactSolConst_t (x y t : ℝ) :
    HasDerivAt (fun s ↦ exactSolConst (x, y, s))
      (-doubleWellDeriv (exactSolConst (x, y, t))) t := by
  set u : ℝ := 1 + 3 * Real.exp (-2 * t) with hu_def
  have hu : 0 < u := exactSolConst_pos_denom t
  have hs_pos : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  have h_inner : HasDerivAt (fun s : ℝ ↦ 1 + 3 * Real.exp (-2 * s)) (-6 * Real.exp (-2 * t)) t := by
    have h_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
    convert (hasDerivAt_const t (1 : ℝ)).add (h_exp.const_mul 3) using 1; ring
  have h_sqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + 3 * Real.exp (-2 * s)))
      ((-6 * Real.exp (-2 * t)) / (2 * Real.sqrt u)) t := by
    convert h_inner.sqrt hu.ne' using 1
  have h_inv : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (1 + 3 * Real.exp (-2 * s)))⁻¹)
      (-((-6 * Real.exp (-2 * t)) / (2 * Real.sqrt u)) / (Real.sqrt u) ^ 2) t :=
    h_sqrt.inv hs_pos.ne'
  refine h_inv.congr_deriv ?_
  rw [exactSolConst, doubleWellDeriv_def, ← hu_def]
  have hsq : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt hu.le
  have hs_ne : Real.sqrt u ≠ 0 := hs_pos.ne'
  have h6e : 6 * Real.exp (-(2 * t)) = 2 * (u - 1) := by
    rw [hu_def, show -(2 * t) = -2 * t by ring]; ring
  field_simp [hs_ne]
  rw [hsq]; linarith [h6e]

/-- `exactSolConst` is a classical `IsAllenCahnSolution` for constant mobility `M ≡ 1` on any
positive box `[0, LΩ]^2 × [0, T]` and any `ε > 0`. -/
theorem isAllenCahnSolution_exactSolConst {LΩ T ε : ℝ} (hLΩ : 0 < LΩ) (hT : 0 < T) (hε : 0 < ε) :
    IsAllenCahnSolution LΩ T ε (fun _ ↦ 1) exactSolConst where
  LΩ_pos := hLΩ; T_pos := hT; eps_pos := hε
  contDiff := exactSolConst_contDiff.contDiffOn.of_le (by simp)
  pde := fun x _ y _ t ht ↦ by
    have hlap : laplacianWithinφ exactSolConst LΩ x y t = 0 := by
      rw [laplacianWithinφ_def]; simp [exactSolConst, iteratedDerivWithin_const]
    have hdt : derivWithin (fun s ↦ exactSolConst (x, y, s)) (Set.Icc 0 T) t =
        -doubleWellDeriv (exactSolConst (x, y, t)) :=
      (hasDerivAt_exactSolConst_t x y t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)
    rw [hlap, hdt]; ring
  neumann_left := fun _ _ _ _ ↦ by simp [exactSolConst]
  neumann_right := fun _ _ _ _ ↦ by simp [exactSolConst]
  neumann_bottom := fun _ _ _ _ ↦ by simp [exactSolConst]
  neumann_top := fun _ _ _ _ ↦ by simp [exactSolConst]

/-- `exactSolConst` satisfies `HasSection3Regularity LΩ T` on any positive box
`[0, LΩ]^2 × [0, T]`. -/
theorem hasSection3Regularity_exactSolConst {LΩ T : ℝ} (hLΩ : 0 < LΩ) (hT : 0 < T) :
    HasSection3Regularity LΩ T exactSolConst :=
  HasSection3Regularity.of_contDiffOn_four hLΩ hT
    (exactSolConst_contDiff.contDiffOn.of_le (by simp))

/-- At `t = 0`, `exactSolConst (x, y, 0) = 1 / 2`, so `|exactSolConst (x, y, 0)| ≤ 1`. -/
theorem exactSolConst_init_abs_le_one (x y : ℝ) :
    exactSolConst (x, y, 0) = 1 / 2 ∧ |exactSolConst (x, y, 0)| ≤ 1 := by
  have h0 : exactSolConst (x, y, 0) = 1 / 2 := by
    simp only [exactSolConst, mul_zero, Real.exp_zero, mul_one]
    rw [show (1 + 3 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact ⟨h0, by rw [h0]; norm_num⟩

/-- `exactSolConst` has strictly positive free energy and strictly negative continuous free-energy
time derivative at every `t ∈ [0, T]` (`LΩ, T, ε > 0`). -/
theorem exactSolConst_energy_pos_and_deriv_neg {LΩ T ε t : ℝ} (hLΩ : 0 < LΩ) (hT : 0 < T)
    (hε : 0 < ε) (ht : t ∈ Set.Icc 0 T) :
    0 < continuousFreeEnergy LΩ ε (fun p ↦ exactSolConst (p.1, p.2, t)) ∧
      derivWithin (fun s ↦ continuousFreeEnergy LΩ ε (fun p ↦ exactSolConst (p.1, p.2, s)))
        (Set.Icc 0 T) t < 0 := by
  set u : ℝ := 1 + 3 * Real.exp (-2 * t)
  have hu_gt : 1 < u := by have := Real.exp_pos (-2 * t); linarith
  have hs_gt : 1 < Real.sqrt u := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hu_gt
  have hφ_pos : 0 < exactSolConst (0, 0, t) := by
    simp only [exactSolConst]; exact inv_pos.2 (by linarith)
  have hφ_lt1 : exactSolConst (0, 0, t) < 1 := by
    simp only [exactSolConst]; exact inv_lt_one_of_one_lt₀ hs_gt
  have hF_pos : 0 < doubleWell (exactSolConst (0, 0, t)) := by
    rw [doubleWell_def]
    have hsq_lt : (exactSolConst (0, 0, t)) ^ 2 < 1 := by nlinarith
    positivity
  have hF'_ne : doubleWellDeriv (exactSolConst (0, 0, t)) ≠ 0 := by
    rw [doubleWellDeriv_def, show exactSolConst (0, 0, t) ^ 3 - exactSolConst (0, 0, t) =
      exactSolConst (0, 0, t) * (exactSolConst (0, 0, t) - 1) *
        (exactSolConst (0, 0, t) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero hφ_pos.ne' (by linarith)) (by linarith)
  refine ⟨?_, ?_⟩
  · have hE : continuousFreeEnergy LΩ ε (fun p ↦ exactSolConst (p.1, p.2, t)) =
        LΩ * (LΩ * doubleWell (exactSolConst (0, 0, t))) := by
      rw [continuousFreeEnergy_def]; simp [exactSolConst]
    rw [hE]; exact mul_pos hLΩ (mul_pos hLΩ hF_pos)
  · rw [derivWithin_continuousFreeEnergy_eq (isAllenCahnSolution_exactSolConst hLΩ hT hε) ht]
    have hint : (∫ x in (0 : ℝ)..LΩ, ∫ y in (0 : ℝ)..LΩ,
          (1 : ℝ) * (-ε ^ 2 * laplacianWithinφ exactSolConst LΩ x y t +
            doubleWellDeriv (exactSolConst (x, y, t))) ^ 2) =
        LΩ * (LΩ * (doubleWellDeriv (exactSolConst (0, 0, t))) ^ 2) := by
      simp [laplacianWithinφ_def, exactSolConst, iteratedDerivWithin_const]
    rw [hint, neg_lt_zero]
    exact mul_pos hLΩ (mul_pos hLΩ (sq_pos_of_ne_zero hF'_ne))

/-- Smooth strictly positive variable mobility `M(ρ) = (2 + ρ ^ 2)⁻¹`. -/
noncomputable def varMobilityCos (ρ : ℝ) : ℝ := (2 + ρ ^ 2)⁻¹

/-- Properties of `varMobilityCos`: globally `C^∞`, bounded in `[1/3, 1/2]` on `[-1, 1]`, and
satisfying the stabilizer condition `M'(ρ) F'(ρ) + M(ρ) F''(ρ) ≤ 1` on `[-1, 1]`. -/
theorem varMobilityCos_props :
    ContDiff ℝ ⊤ varMobilityCos ∧
      (∀ ρ ∈ Set.Icc (-1 : ℝ) 1, (1 / 3 : ℝ) ≤ varMobilityCos ρ ∧ varMobilityCos ρ ≤ 1 / 2) ∧
      (∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
        derivWithin varMobilityCos (Set.Icc (-1) 1) ρ * doubleWellDeriv ρ +
          varMobilityCos ρ * doubleWellSecondDeriv ρ ≤ 1) := by
  have hpos : ∀ ρ : ℝ, 0 < 2 + ρ ^ 2 := fun ρ ↦ by positivity
  have hcd : ContDiff ℝ ⊤ varMobilityCos :=
    (show ContDiff ℝ ⊤ (fun ρ : ℝ ↦ 2 + ρ ^ 2) by fun_prop).inv fun ρ ↦ (hpos ρ).ne'
  refine ⟨hcd, fun ρ hρ ↦ ?_, fun ρ hρ ↦ ?_⟩
  · have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
    dsimp only [varMobilityCos]
    constructor
    · rw [one_div, inv_le_inv₀ (by norm_num) (hpos ρ)]; linarith
    · rw [one_div, inv_le_inv₀ (hpos ρ) (by norm_num)]; linarith [sq_nonneg ρ]
  · have hd : HasDerivAt varMobilityCos (-(2 * ρ) / (2 + ρ ^ 2) ^ 2) ρ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 2 + x ^ 2) (2 * ρ) ρ := by
        convert (hasDerivAt_const ρ (2 : ℝ)).add (hasDerivAt_pow 2 ρ) using 1; ring
      exact h1.inv (hpos ρ).ne'
    have hdw : derivWithin varMobilityCos (Set.Icc (-1) 1) ρ = -(2 * ρ) / (2 + ρ ^ 2) ^ 2 :=
      hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) ρ hρ)
    rw [hdw, varMobilityCos, doubleWellDeriv_def, doubleWellSecondDeriv_def]
    have hd_pos : 0 < (2 + ρ ^ 2) ^ 2 := sq_pos_of_pos (hpos ρ)
    have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith [hρ.1, hρ.2]
    have hnum : -(2 * ρ) * (ρ ^ 3 - ρ) + (2 + ρ ^ 2) * (3 * ρ ^ 2 - 1) ≤ (2 + ρ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ρ, sq_nonneg (ρ ^ 2)]
    have hne : (2 + ρ ^ 2) ≠ 0 := (hpos ρ).ne'
    have heq : -(2 * ρ) / (2 + ρ ^ 2) ^ 2 * (ρ ^ 3 - ρ) + (2 + ρ ^ 2)⁻¹ * (3 * ρ ^ 2 - 1) =
        (-(2 * ρ) * (ρ ^ 3 - ρ) + (2 + ρ ^ 2) * (3 * ρ ^ 2 - 1)) / (2 + ρ ^ 2) ^ 2 := by
      field_simp [hne]
    rw [heq]
    exact (div_le_one hd_pos).2 hnum

/-- Smooth exact solution `φ(x, y, t) = (1/4) e^{-t} (cos x + cos y)` to the 2D Allen–Cahn
equation on `[0, π]^2 × [0, T]` with `ε = √3` and variable mobility `varMobilityCos`, varying
non-trivially in `x`, `y`, and `t`. -/
noncomputable def exactSolCos (p : ℝ × ℝ × ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.exp (-p.2.2) * (Real.cos p.1 + Real.cos p.2.1)

lemma exactSolCos_def (p : ℝ × ℝ × ℝ) :
    exactSolCos p = (1 / 4 : ℝ) * Real.exp (-p.2.2) * (Real.cos p.1 + Real.cos p.2.1) := rfl

private lemma exactSolCos_contDiff : ContDiff ℝ ⊤ exactSolCos := by
  unfold exactSolCos; fun_prop

private lemma derivWithin_exactSolCos_x (x y t : ℝ) (hx : x ∈ Set.Icc 0 Real.pi) :
    derivWithin (fun ξ ↦ exactSolCos (ξ, y, t)) (Set.Icc 0 Real.pi) x =
      -(1 / 4 : ℝ) * Real.exp (-t) * Real.sin x := by
  have hd : HasDerivAt (fun ξ : ℝ ↦ exactSolCos (ξ, y, t))
      (-(1 / 4 : ℝ) * Real.exp (-t) * Real.sin x) x := by
    unfold exactSolCos
    convert (((Real.hasDerivAt_cos x).add (hasDerivAt_const x (Real.cos y))).const_mul
      ((1 / 4 : ℝ) * Real.exp (-t))) using 1; ring
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc Real.pi_pos x hx)

private lemma derivWithin_exactSolCos_y (x y t : ℝ) (hy : y ∈ Set.Icc 0 Real.pi) :
    derivWithin (fun η ↦ exactSolCos (x, η, t)) (Set.Icc 0 Real.pi) y =
      -(1 / 4 : ℝ) * Real.exp (-t) * Real.sin y := by
  have hd : HasDerivAt (fun η : ℝ ↦ exactSolCos (x, η, t))
      (-(1 / 4 : ℝ) * Real.exp (-t) * Real.sin y) y := by
    unfold exactSolCos
    convert (((hasDerivAt_const y (Real.cos x)).add (Real.hasDerivAt_cos y)).const_mul
      ((1 / 4 : ℝ) * Real.exp (-t))) using 1; ring
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc Real.pi_pos y hy)

private lemma laplacianWithin_exactSolCos (x y t : ℝ) (hx : x ∈ Set.Icc 0 Real.pi)
    (hy : y ∈ Set.Icc 0 Real.pi) :
    laplacianWithinφ exactSolCos Real.pi x y t = -exactSolCos (x, y, t) := by
  have hx2 : iteratedDerivWithin 2 (fun ξ ↦ exactSolCos (ξ, y, t)) (Set.Icc 0 Real.pi) x =
      -(1 / 4 : ℝ) * Real.exp (-t) * Real.cos x := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    have hcongr : Set.EqOn (derivWithin (fun ξ ↦ exactSolCos (ξ, y, t)) (Set.Icc 0 Real.pi))
        (fun ξ ↦ -(1 / 4 : ℝ) * Real.exp (-t) * Real.sin ξ) (Set.Icc 0 Real.pi) :=
      fun ξ hξ ↦ derivWithin_exactSolCos_x ξ y t hξ
    rw [derivWithin_congr hcongr (hcongr hx)]
    have hd : HasDerivAt (fun ξ : ℝ ↦ -(1 / 4 : ℝ) * Real.exp (-t) * Real.sin ξ)
        (-(1 / 4 : ℝ) * Real.exp (-t) * Real.cos x) x := by
      convert (Real.hasDerivAt_sin x).const_mul (-(1 / 4 : ℝ) * Real.exp (-t)) using 1
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc Real.pi_pos x hx)
  have hy2 : iteratedDerivWithin 2 (fun η ↦ exactSolCos (x, η, t)) (Set.Icc 0 Real.pi) y =
      -(1 / 4 : ℝ) * Real.exp (-t) * Real.cos y := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    have hcongr : Set.EqOn (derivWithin (fun η ↦ exactSolCos (x, η, t)) (Set.Icc 0 Real.pi))
        (fun η ↦ -(1 / 4 : ℝ) * Real.exp (-t) * Real.sin η) (Set.Icc 0 Real.pi) :=
      fun η hη ↦ derivWithin_exactSolCos_y x η t hη
    rw [derivWithin_congr hcongr (hcongr hy)]
    have hd : HasDerivAt (fun η : ℝ ↦ -(1 / 4 : ℝ) * Real.exp (-t) * Real.sin η)
        (-(1 / 4 : ℝ) * Real.exp (-t) * Real.cos y) y := by
      convert (Real.hasDerivAt_sin y).const_mul (-(1 / 4 : ℝ) * Real.exp (-t)) using 1
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc Real.pi_pos y hy)
  rw [laplacianWithinφ_def, hx2, hy2, exactSolCos]; ring

/-- `exactSolCos` is an exact `IsAllenCahnSolution` on `[0, π]^2 × [0, T]` with `ε = √3` and
variable mobility `varMobilityCos`. -/
theorem isAllenCahnSolution_exactSolCos {T : ℝ} (hT : 0 < T) :
    IsAllenCahnSolution Real.pi T (Real.sqrt 3) varMobilityCos exactSolCos where
  LΩ_pos := Real.pi_pos; T_pos := hT; eps_pos := Real.sqrt_pos.2 (by norm_num)
  contDiff := exactSolCos_contDiff.contDiffOn.of_le (by simp)
  pde := fun x hx y hy t ht ↦ by
    have hdt : derivWithin (fun s ↦ exactSolCos (x, y, s)) (Set.Icc 0 T) t =
        -exactSolCos (x, y, t) := by
      have hd : HasDerivAt (fun s : ℝ ↦ exactSolCos (x, y, s)) (-exactSolCos (x, y, t)) t := by
        unfold exactSolCos
        have h_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using ((hasDerivAt_id t).neg).exp
        convert (h_exp.const_mul (1 / 4 : ℝ)).mul_const (Real.cos x + Real.cos y) using 1; ring
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)
    rw [hdt, laplacianWithin_exactSolCos x y t hx hy, Real.sq_sqrt (by norm_num),
      varMobilityCos, doubleWellDeriv_def]
    have hden : 2 + exactSolCos (x, y, t) ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  neumann_left := fun y _ t _ ↦ by
    rw [derivWithin_exactSolCos_x 0 y t (Set.left_mem_Icc.2 Real.pi_pos.le),
      Real.sin_zero, mul_zero]
  neumann_right := fun y _ t _ ↦ by
    rw [derivWithin_exactSolCos_x Real.pi y t (Set.right_mem_Icc.2 Real.pi_pos.le),
      Real.sin_pi, mul_zero]
  neumann_bottom := fun x _ t _ ↦ by
    rw [derivWithin_exactSolCos_y x 0 t (Set.left_mem_Icc.2 Real.pi_pos.le),
      Real.sin_zero, mul_zero]
  neumann_top := fun x _ t _ ↦ by
    rw [derivWithin_exactSolCos_y x Real.pi t (Set.right_mem_Icc.2 Real.pi_pos.le),
      Real.sin_pi, mul_zero]

/-- `exactSolCos` satisfies `HasSection3Regularity Real.pi T` on `[0, π]^2 × [0, T]`. -/
theorem hasSection3Regularity_exactSolCos {T : ℝ} (hT : 0 < T) :
    HasSection3Regularity Real.pi T exactSolCos :=
  HasSection3Regularity.of_contDiffOn_four Real.pi_pos hT
    (exactSolCos_contDiff.contDiffOn.of_le (by simp))

/-- At `t = 0`, `|exactSolCos (x, y, 0)| ≤ 1 / 2 ≤ 1` for all `x, y : ℝ`. -/
theorem exactSolCos_init_abs_le_one (x y : ℝ) : |exactSolCos (x, y, 0)| ≤ 1 := by
  have hcos : |Real.cos x + Real.cos y| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one x, Real.abs_cos_le_one y])
  rw [exactSolCos, neg_zero, Real.exp_zero, mul_one, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  linarith

private lemma continuousOn_intervalIntegral_pi {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi)) :
    ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..Real.pi, g x y) (Set.Icc 0 Real.pi) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hg.abs
  intro x₀ hx₀
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ C) ?_ ?_
    intervalIntegrable_const ?_
  · refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_; rw [Set.uIoc_of_le Real.pi_pos.le]
    exact ((hg.comp (f := fun y : ℝ ↦ (x, y)) (by fun_prop) fun y hy ↦ ⟨hx, hy⟩).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · refine eventually_nhdsWithin_of_forall fun x hx ↦ Filter.Eventually.of_forall fun y hy ↦ ?_
    rw [Set.uIoc_of_le Real.pi_pos.le] at hy; rw [Real.norm_eq_abs]
    exact hC (Set.mem_image_of_mem _ (Set.mk_mem_prod hx (Set.Ioc_subset_Icc_self hy)))
  · refine Filter.Eventually.of_forall fun y hy ↦ ?_; rw [Set.uIoc_of_le Real.pi_pos.le] at hy
    exact (hg (x₀, y) (Set.mk_mem_prod hx₀ (Set.Ioc_subset_Icc_self hy))).comp
      (f := fun x : ℝ ↦ (x, y)) (by fun_prop) fun x hx ↦
        Set.mk_mem_prod hx (Set.Ioc_subset_Icc_self hy)

/-- `exactSolCos` has strictly positive free energy and strictly negative continuous free-energy
time derivative at every `t ∈ [0, T]` (`T > 0`). -/
theorem exactSolCos_energy_pos_and_deriv_neg {T t : ℝ} (hT : 0 < T) (ht : t ∈ Set.Icc 0 T) :
    0 < continuousFreeEnergy Real.pi (Real.sqrt 3) (fun p ↦ exactSolCos (p.1, p.2, t)) ∧
      derivWithin (fun s ↦ continuousFreeEnergy Real.pi (Real.sqrt 3)
          (fun p ↦ exactSolCos (p.1, p.2, s))) (Set.Icc 0 T) t < 0 := by
  let gE : ℝ → ℝ → ℝ := fun x y ↦
    ((Real.sqrt 3) ^ 2 / 2) * ((-(1 / 4 : ℝ) * Real.exp (-t) * Real.sin x) ^ 2 +
      (-(1 / 4 : ℝ) * Real.exp (-t) * Real.sin y) ^ 2) +
    doubleWell (exactSolCos (x, y, t))
  have hcont_E : ContinuousOn (fun p : ℝ × ℝ ↦ gE p.1 p.2)
      (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi) := by
    simp only [gE, doubleWell_def, exactSolCos]; fun_prop
  have hE_eq : continuousFreeEnergy Real.pi (Real.sqrt 3) (fun p ↦ exactSolCos (p.1, p.2, t)) =
      ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, gE x y := by
    rw [continuousFreeEnergy_def]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hx
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hy
    dsimp only [gE]
    rw [derivWithin_exactSolCos_x x y t hx, derivWithin_exactSolCos_y x y t hy]
  refine ⟨?_, ?_⟩
  · rw [hE_eq]
    have hpi2 : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hgE_nn : ∀ x y : ℝ, 0 ≤ gE x y := fun x y ↦ by
      dsimp only [gE]; have := doubleWell_nonneg (exactSolCos (x, y, t)); positivity
    refine intervalIntegral.integral_pos Real.pi_pos (continuousOn_intervalIntegral_pi hcont_E)
      (fun x _ ↦ intervalIntegral.integral_nonneg Real.pi_pos.le fun y _ ↦ hgE_nn x y)
      ⟨Real.pi / 2, hpi2, ?_⟩
    refine intervalIntegral.integral_pos Real.pi_pos
      (hcont_E.comp (f := fun y : ℝ ↦ (Real.pi / 2, y)) (by fun_prop) fun y hy ↦ ⟨hpi2, hy⟩)
      (fun y _ ↦ hgE_nn (Real.pi / 2) y) ⟨Real.pi / 2, hpi2, ?_⟩
    have h0 : exactSolCos (Real.pi / 2, Real.pi / 2, t) = 0 := by
      simp [exactSolCos, Real.cos_pi_div_two]
    dsimp only [gE]; rw [h0, doubleWell_zero]; positivity
  · rw [derivWithin_continuousFreeEnergy_eq (isAllenCahnSolution_exactSolCos hT) ht, neg_lt_zero]
    let d : ℝ → ℝ → ℝ := fun x y ↦
      (2 + exactSolCos (x, y, t) ^ 2) * exactSolCos (x, y, t) ^ 2
    have hd_eq : (∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi,
          varMobilityCos (exactSolCos (x, y, t)) *
            (-(Real.sqrt 3) ^ 2 * laplacianWithinφ exactSolCos Real.pi x y t +
              doubleWellDeriv (exactSolCos (x, y, t))) ^ 2) =
        ∫ x in (0 : ℝ)..Real.pi, ∫ y in (0 : ℝ)..Real.pi, d x y := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hx
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hy
      rw [laplacianWithin_exactSolCos x y t hx hy, Real.sq_sqrt (by norm_num), varMobilityCos,
        doubleWellDeriv_def]
      dsimp only [d]
      have hden : 2 + exactSolCos (x, y, t) ^ 2 ≠ 0 := by positivity
      field_simp [hden]; ring
    rw [hd_eq]
    have hcont_d : ContinuousOn (fun p : ℝ × ℝ ↦ d p.1 p.2)
        (Set.Icc 0 Real.pi ×ˢ Set.Icc 0 Real.pi) := by
      dsimp only [d]; unfold exactSolCos; fun_prop
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := Set.left_mem_Icc.2 Real.pi_pos.le
    refine intervalIntegral.integral_pos Real.pi_pos (continuousOn_intervalIntegral_pi hcont_d)
      (fun x _ ↦ intervalIntegral.integral_nonneg Real.pi_pos.le fun y _ ↦ by
        dsimp only [d]; positivity)
      ⟨0, h0_mem, ?_⟩
    refine intervalIntegral.integral_pos Real.pi_pos
      (hcont_d.comp (f := fun y : ℝ ↦ (0, y)) (by fun_prop) fun y hy ↦ ⟨h0_mem, hy⟩)
      (fun y _ ↦ by dsimp only [d]; positivity) ⟨0, h0_mem, ?_⟩
    have hval : exactSolCos (0, 0, t) = (1 / 2 : ℝ) * Real.exp (-t) := by
      simp [exactSolCos]; ring
    dsimp only [d]; rw [hval]
    have hexp : 0 < Real.exp (-t) := Real.exp_pos (-t)
    positivity

end Papers.arxiv_2310_19663
