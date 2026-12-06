/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "On the
   Absence and Non-Uniqueness of Classical Solutions of Mixed Problems for the Telegraph
   Equation with a Nonlinear Potential", arXiv:2303.17483, https://arxiv.org/abs/2303.17483.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17483.QuadrantCalculus

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite Speed of Propagation for the Nonlinear Telegraph Equation (Section 4)

This module proves finite speed of propagation on the first quadrant under Condition 1 (`F ≡ 0`,
`μ ≡ 0`, `f(t, x, z) = -g(z)` with `g(0) = 0`, `g ∈ C¹(ℝ)`, and `φ, ψ ∈ C_c²([0, ∞))`): if
`φ(x) = ψ(x) = 0` for `x ≥ R` (`R ≥ 0`), then every classical `C²(Q̄)` solution satisfies
`u(t, x) = 0` for all `t ≥ 0` and `x ≥ R + a * t`.

## Main declarations

* `Papers.arxiv_2303_17483.eq_zero_of_isClassicalMixedSol_ge_add_mul`: finite speed of
  propagation via a light-cone energy estimate and Grönwall's inequality.

## Source correspondence

* `main.tex` (`arXiv:2303.17483v1`, 2023-03-21), Section 4:
  finite propagation speed for compactly supported initial data under Condition 1.
-/

public section

namespace Papers.arxiv_2303_17483

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

section FiniteSpeed

/-- Local Lipschitz constant for `g ∈ C¹(ℝ)` on `[-M, M]`. -/
private lemma exists_lipschitz_bound_of_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z₁ z₂ : ℝ, |z₁| ≤ M → |z₂| ≤ M → |g z₁ - g z₂| ≤ K * |z₁ - z₂| := by
  have hc : Continuous (deriv g) := (contDiff_one_iff_deriv.mp hg).2
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn : ContinuousOn (deriv g) (Set.Icc (-max M 0) (max M 0)))
  refine ⟨max B 0, le_max_right _ _, fun z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  have hz₁' : z₁ ∈ Set.Icc (-max M 0) (max M 0) :=
    ⟨by linarith [(abs_le.mp hz₁).1, le_max_left M 0], (abs_le.mp hz₁).2.trans (le_max_left M 0)⟩
  have hz₂' : z₂ ∈ Set.Icc (-max M 0) (max M 0) :=
    ⟨by linarith [(abs_le.mp hz₂).1, le_max_left M 0], (abs_le.mp hz₂).2.trans (le_max_left M 0)⟩
  have hmv := (convex_Icc (-max M 0) (max M 0)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ hg.differentiable one_ne_zero x)
    (fun x hx ↦ (hB x hx).trans (le_max_left B 0)) hz₂' hz₁'
  simpa [Real.norm_eq_abs] using hmv

/-- **Finite speed of propagation** on the first quadrant under Condition 1:
if `u` is a classical solution of the homogeneous problem with `f(t, x, z) = -g(z)`, `g(0) = 0`,
`g ∈ C¹(ℝ)`, and `φ, ψ` vanish for `x ≥ R` (`R ≥ 0`), then `u(t, x) = 0` for all `t ≥ 0` and
`x ≥ R + a * t`. -/
theorem eq_zero_of_isClassicalMixedSol_ge_add_mul {a : ℝ} (ha : 0 < a)
    {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} {φ ψ μ g : ℝ → ℝ} {B : BoundaryOp}
    {u : ℝ × ℝ → ℝ} (hc1 : Condition1 f F φ ψ μ g)
    (hu : IsClassicalMixedSol a f F φ ψ μ B u)
    {R : ℝ} (hR : 0 ≤ R) (hφ_zero : ∀ x ≥ R, φ x = 0) (hψ_zero : ∀ x ≥ R, ψ x = 0) :
    ∀ t ≥ 0, ∀ x ≥ R + a * t, u (t, x) = 0 := by
  intro T hT x₀ hx₀
  by_contra hne
  set T₀ : ℝ := max T 1
  have hT₀ : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set X₁ : ℝ := max (x₀ + 1) (R + a * T₀ + 1)
  have hX₁ : R + a * T₀ < X₁ := by linarith [le_max_right (x₀ + 1) (R + a * T₀ + 1)]
  set M_box : Set (ℝ × ℝ) := Set.Icc 0 T₀ ×ˢ Set.Icc 0 (X₁ + a * T₀)
  have hbox_sub : M_box ⊆ closedQuadrant := by
    rw [closedQuadrant_def]
    exact Set.prod_mono Set.Icc_subset_Ici_self Set.Icc_subset_Ici_self
  have hbox_compact : IsCompact M_box := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Mu, hMu⟩ :=
    hbox_compact.exists_bound_of_continuousOn (hu.contDiffOn.continuousOn.mono hbox_sub)
  obtain ⟨K, hK0, hKlip⟩ := exists_lipschitz_bound_of_contDiff hc1.g_contDiff (max Mu 0)
  have hg0 : g 0 = 0 := hc1.g_zero
  have hg_bound : ∀ t ∈ Set.Icc 0 T₀, ∀ x ∈ Set.Icc (R + a * t) (X₁ + a * (T₀ - t)),
      |g (u (t, x))| ≤ K * |u (t, x)| := by
    intro t ht x hx
    have hx_nonneg : 0 ≤ x := by
      have : 0 ≤ R + a * t := add_nonneg hR (mul_nonneg ha.le ht.1)
      linarith [hx.1]
    have hx_le : x ≤ X₁ + a * T₀ := by
      have : a * (T₀ - t) ≤ a * T₀ := by nlinarith [ht.1]
      linarith [hx.2]
    have hum : |u (t, x)| ≤ max Mu 0 :=
      le_trans (by simpa [Real.norm_eq_abs] using hMu (t, x) ⟨ht, ⟨hx_nonneg, hx_le⟩⟩)
        (le_max_left _ _)
    have h0m : |(0 : ℝ)| ≤ max Mu 0 := by
      rw [abs_zero]
      exact le_max_right _ _
    simpa [hg0, sub_zero] using hKlip (u (t, x)) 0 hum h0m
  let K_en : ℝ × ℝ → ℝ := fun p ↦
    1 / 2 * (partialT u p ^ 2 + a ^ 2 * partialX u p ^ 2 + u p ^ 2)
  let b : ℝ → ℝ := fun t ↦ R + a * t
  let c : ℝ → ℝ := fun t ↦ X₁ + a * (T₀ - t)
  let e : ℝ → ℝ := fun t ↦ ∫ x in b t..c t, K_en (t, x)
  have hb_le_c : ∀ t ∈ Set.Icc 0 T₀, b t ≤ c t := by
    intro t ht
    dsimp [b, c]
    nlinarith [ht.1, ht.2, hX₁]
  have hb_mem : ∀ t ∈ Set.Icc 0 T₀, b t ∈ Set.Icc 0 (X₁ + a * T₀) := by
    intro t ht
    have hbc := hb_le_c t ht
    refine ⟨add_nonneg hR (mul_nonneg ha.le ht.1), ?_⟩
    dsimp [c] at hbc
    nlinarith [ht.1, hbc]
  have hc_mem : ∀ t ∈ Set.Icc 0 T₀, c t ∈ Set.Icc 0 (X₁ + a * T₀) := by
    intro t ht
    have hbc := hb_le_c t ht
    have hb0 := (hb_mem t ht).1
    refine ⟨hb0.trans hbc, ?_⟩
    dsimp [c]
    nlinarith [ht.1]
  have hK_cont : ContinuousOn K_en closedQuadrant := by
    have h1 := continuousOn_partialT (hu.contDiffOn.of_le (by norm_num))
    have h2 := continuousOn_partialX (hu.contDiffOn.of_le (by norm_num))
    have h3 := hu.contDiffOn.continuousOn
    fun_prop
  have he_cont : ContinuousOn e (Set.Icc 0 T₀) :=
    continuousOn_intervalIntegral_moving hT₀.le (by positivity) (hK_cont.mono hbox_sub)
      (by fun_prop) (by fun_prop) hb_mem hc_mem
  have he0 : e 0 = 0 := by
    dsimp [e, b, c]
    rw [mul_zero, add_zero, sub_zero]
    have hle : R ≤ X₁ + a * T₀ := by linarith [hX₁, mul_pos ha hT₀]
    rw [intervalIntegral.integral_of_le hle]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hxR : R < x := hx.1
    have hx0' : 0 ≤ x := hR.trans hxR.le
    have hux : u (0, x) = 0 := (hu.initial_val hx0').trans (hφ_zero x hxR.le)
    have hptx : partialT u (0, x) = 0 := (hu.initial_deriv hx0').trans (hψ_zero x hxR.le)
    have hpxx : partialX u (0, x) = 0 := by
      have hcon : (fun y ↦ u (0, y)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hxR] with y hy
        exact (hu.initial_val (hR.trans hy.le)).trans (hφ_zero y hy.le)
      rw [partialX_def, derivWithin_of_mem_nhds (Ici_mem_nhds (hR.trans_lt hxR)), hcon.deriv_eq,
        deriv_const]
    simp [K_en, hux, hptx, hpxx]
  have h2u : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) u closedQuadrant := by
    rw [show ((1 : WithTop ℕ∞) + 1) = 2 by rfl]
    exact hu.contDiffOn
  have hK_cd : ContDiffOn ℝ 1 K_en openQuadrant := by
    have h1 : ContDiffOn ℝ 1 (partialT u) openQuadrant :=
      (contDiffOn_partialT h2u).mono openQuadrant_subset_closedQuadrant
    have h2' : ContDiffOn ℝ 1 (partialX u) openQuadrant :=
      (contDiffOn_partialX h2u).mono openQuadrant_subset_closedQuadrant
    have h3 : ContDiffOn ℝ 1 u openQuadrant :=
      (hu.contDiffOn.of_le (by norm_num)).mono openQuadrant_subset_closedQuadrant
    exact (contDiffOn_const.mul (((h1.pow 2).add (contDiffOn_const.mul (h2'.pow 2))).add
      (h3.pow 2)))
  have he_deriv : ∀ t ∈ Set.Ioo 0 T₀, ∃ e' : ℝ,
      HasDerivAt e e' t ∧ e' ≤ (K + 1) * e t := by
    intro t ht
    have hbt_pos : 0 < b t := by dsimp [b]; nlinarith [ht.1]
    have hbc_lt : b t < c t := by dsimp [b, c]; nlinarith [ht.2, hX₁]
    have hsub_uIcc : ∀ x ∈ Set.uIcc (b t) (c t), (t, x) ∈ openQuadrant := by
      intro x hx
      rw [Set.uIcc_of_le hbc_lt.le] at hx
      exact mem_openQuadrant.mpr ⟨ht.1, lt_of_lt_of_le hbt_pos hx.1⟩
    have hdb : HasDerivAt b a t := by
      have h : HasDerivAt (fun s ↦ R + a * s) (0 + a * 1) t :=
        (hasDerivAt_const t R).add ((hasDerivAt_id t).const_mul a)
      simpa [b] using h
    have hdc : HasDerivAt c (-a) t := by
      have h : HasDerivAt (fun s ↦ X₁ + a * (T₀ - s)) (0 + a * (0 - 1)) t :=
        (hasDerivAt_const t X₁).add (((hasDerivAt_const t T₀).sub (hasDerivAt_id t)).const_mul a)
      simpa [c] using h
    have hmv := hasDerivAt_intervalIntegral_moving isOpen_openQuadrant hK_cd hdb hdc hsub_uIcc
    refine ⟨_, hmv, ?_⟩
    have hint_id : ∀ x ∈ Set.Icc (b t) (c t),
        fderiv ℝ K_en (t, x) (1, 0) =
          a ^ 2 * deriv (fun y ↦ partialX u (t, y) * partialT u (t, y)) x +
            partialT u (t, x) * (u (t, x) - g (u (t, x))) := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hbt_pos hx.1
      have hpx_mem : (t, x) ∈ openQuadrant := mem_openQuadrant.mpr ⟨ht.1, hxpos⟩
      have hfdK : HasFDerivAt K_en (fderiv ℝ K_en (t, x)) (t, x) :=
        ((hK_cd.contDiffAt (isOpen_openQuadrant.mem_nhds hpx_mem)).differentiableAt
          one_ne_zero).hasFDerivAt
      have hline0 : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      have hlineK : HasDerivAt (fun s ↦ K_en (s, x)) (fderiv ℝ K_en (t, x) (1, 0)) t := by
        simpa [Function.comp_def] using hfdK.comp_hasDerivAt t hline0
      obtain ⟨m, hmx, hmt⟩ := hasDerivAt_partialX_t_eq_partialT_x hu.contDiffOn ht.1 hxpos
      have hd_t := hasDerivAt_t_of_contDiffOn hu.contDiffOn ht.1 hxpos
      have hd_pt := hasDerivAt_partialT_t hu.contDiffOn ht.1 hxpos
      have hd_K_explicit : HasDerivAt (fun s ↦ K_en (s, x))
          (partialT u (t, x) * partialTT u (t, x) +
            a ^ 2 * (partialX u (t, x) * m) + u (t, x) * partialT u (t, x)) t := by
        have hsq1 : HasDerivAt (fun s ↦ partialT u (s, x) ^ 2)
            (2 * partialT u (t, x) * partialTT u (t, x)) t := by
          convert hd_pt.pow 2 using 1
          ring
        have hsq2 : HasDerivAt (fun s ↦ a ^ 2 * partialX u (s, x) ^ 2)
            (a ^ 2 * (2 * partialX u (t, x) * m)) t := by
          convert (hmx.pow 2).const_mul (a ^ 2) using 1
          ring
        have hsq3 : HasDerivAt (fun s ↦ u (s, x) ^ 2) (2 * u (t, x) * partialT u (t, x)) t := by
          convert hd_t.pow 2 using 1
          ring
        have hsum := ((hsq1.add hsq2).add hsq3).const_mul (1 / 2 : ℝ)
        convert hsum using 1
        ring
      have hfderiv_eq := hlineK.unique hd_K_explicit
      have hd_px := hasDerivAt_partialX_x hu.contDiffOn ht.1 hxpos
      have hd_prod : HasDerivAt (fun y ↦ partialX u (t, y) * partialT u (t, y))
          (partialXX u (t, x) * partialT u (t, x) + partialX u (t, x) * m) x :=
        hd_px.mul hmt
      rw [hfderiv_eq, hd_prod.deriv]
      have hpde := hu.pde ht.1 hxpos
      rw [hc1.f_eq (mem_closedQuadrant.mpr ⟨ht.1.le, hxpos.le⟩),
        hc1.F_eq_zero (mem_closedQuadrant.mpr ⟨ht.1.le, hxpos.le⟩)] at hpde
      have hpde' : partialTT u (t, x) = a ^ 2 * partialXX u (t, x) - g (u (t, x)) := by
        linarith
      rw [hpde']
      ring
    have hdiff_prod : ∀ x ∈ Set.Icc (b t) (c t),
        HasDerivAt (fun y ↦ partialX u (t, y) * partialT u (t, y))
          (partialXX u (t, x) * partialT u (t, x) +
            partialX u (t, x) * deriv (fun y ↦ partialT u (t, y)) x) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hbt_pos hx.1
      obtain ⟨m, _, hmt⟩ := hasDerivAt_partialX_t_eq_partialT_x hu.contDiffOn ht.1 hxpos
      have hd_px := hasDerivAt_partialX_x hu.contDiffOn ht.1 hxpos
      have hmt' : HasDerivAt (fun y ↦ partialT u (t, y))
          (deriv (fun y ↦ partialT u (t, y)) x) x := hmt.deriv ▸ hmt
      exact hd_px.mul hmt'
    have hcont_deriv_prod : ContinuousOn
        (fun x ↦ deriv (fun y ↦ partialX u (t, y) * partialT u (t, y)) x)
        (Set.Icc (b t) (c t)) := by
      have h1 : ContinuousOn (fun x ↦ partialXX u (t, x) * partialT u (t, x))
          (Set.Icc (b t) (c t)) :=
        ((continuousOn_partialXX hu.contDiffOn).comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun x (hx : x ∈ Set.Icc (b t) (c t)) ↦
            mem_closedQuadrant.mpr ⟨ht.1.le, hbt_pos.le.trans hx.1⟩).mul
          ((continuousOn_partialT (hu.contDiffOn.of_le (by norm_num))).comp
            (continuous_const.prodMk continuous_id).continuousOn
            fun x (hx : x ∈ Set.Icc (b t) (c t)) ↦
              mem_closedQuadrant.mpr ⟨ht.1.le, hbt_pos.le.trans hx.1⟩)
      have hpt1 : ContDiffOn ℝ 1 (partialT u) openQuadrant :=
        (contDiffOn_partialT h2u).mono openQuadrant_subset_closedQuadrant
      have h2' : ContinuousOn
          (fun x ↦ partialX u (t, x) * fderiv ℝ (partialT u) (t, x) (0, 1))
          (Set.Icc (b t) (c t)) := by
        have hfd_pt : ContinuousOn (fun x ↦ fderiv ℝ (partialT u) (t, x) (0, 1))
            (Set.Icc (b t) (c t)) :=
          ((hpt1.continuousOn_fderiv_of_isOpen isOpen_openQuadrant le_rfl).clm_apply
            continuousOn_const).comp (continuous_const.prodMk continuous_id).continuousOn
            fun x hx ↦ mem_openQuadrant.mpr ⟨ht.1, lt_of_lt_of_le hbt_pos hx.1⟩
        exact ((continuousOn_partialX (hu.contDiffOn.of_le (by norm_num))).comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun x (hx : x ∈ Set.Icc (b t) (c t)) ↦
            mem_closedQuadrant.mpr ⟨ht.1.le, hbt_pos.le.trans hx.1⟩).mul hfd_pt
      refine (h1.add h2').congr fun x hx ↦ ?_
      have hxpos : 0 < x := lt_of_lt_of_le hbt_pos hx.1
      have hpx_mem : (t, x) ∈ openQuadrant := mem_openQuadrant.mpr ⟨ht.1, hxpos⟩
      have hline0 : HasDerivAt (fun y : ℝ ↦ (t, y)) ((0 : ℝ), (1 : ℝ)) x :=
        (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
      have hd_pt_x : HasDerivAt (fun y ↦ partialT u (t, y))
          (fderiv ℝ (partialT u) (t, x) (0, 1)) x :=
        ((hpt1.contDiffAt (isOpen_openQuadrant.mem_nhds hpx_mem)).differentiableAt
          one_ne_zero).hasFDerivAt.comp_hasDerivAt x hline0
      dsimp only [Pi.add_apply]
      rw [(hdiff_prod x hx).deriv, hd_pt_x.deriv]
    have hint_ftc :
        (∫ x in b t..c t, deriv (fun y ↦ partialX u (t, y) * partialT u (t, y)) x) =
          partialX u (t, c t) * partialT u (t, c t) -
            partialX u (t, b t) * partialT u (t, b t) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y ↦ partialX u (t, y) * partialT u (t, y))
        (f' := fun y ↦ deriv (fun z ↦ partialX u (t, z) * partialT u (t, z)) y) ?_ ?_
      · intro x hx
        rw [Set.uIcc_of_le hbc_lt.le] at hx
        exact (hdiff_prod x hx).deriv.symm ▸ hdiff_prod x hx
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hbc_lt.le]
        exact hcont_deriv_prod.integrableOn_Icc
    have hint_A : IntervalIntegrable
        (fun x ↦ a ^ 2 * deriv (fun y ↦ partialX u (t, y) * partialT u (t, y)) x)
        volume (b t) (c t) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hbc_lt.le]
      exact (continuousOn_const.mul hcont_deriv_prod).integrableOn_Icc
    have hint_B : IntervalIntegrable
        (fun x ↦ partialT u (t, x) * (u (t, x) - g (u (t, x)))) volume (b t) (c t) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hbc_lt.le]
      refine ContinuousOn.integrableOn_Icc ?_
      have h1 : ContinuousOn (fun x ↦ partialT u (t, x)) (Set.Icc (b t) (c t)) :=
        (continuousOn_partialT (hu.contDiffOn.of_le (by norm_num))).comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ mem_closedQuadrant.mpr ⟨ht.1.le, hbt_pos.le.trans hx.1⟩
      have h2' : ContinuousOn (fun x ↦ u (t, x)) (Set.Icc (b t) (c t)) :=
        hu.contDiffOn.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ mem_closedQuadrant.mpr ⟨ht.1.le, hbt_pos.le.trans hx.1⟩
      have h3 : ContinuousOn (fun x ↦ g (u (t, x))) (Set.Icc (b t) (c t)) :=
        hc1.g_contDiff.continuous.comp_continuousOn h2'
      exact h1.mul (h2'.sub h3)
    have hint_split :
        (∫ x in b t..c t, fderiv ℝ K_en (t, x) (1, 0)) =
          a ^ 2 * (partialX u (t, c t) * partialT u (t, c t) -
            partialX u (t, b t) * partialT u (t, b t)) +
            ∫ x in b t..c t, partialT u (t, x) * (u (t, x) - g (u (t, x))) := by
      have hcongr : Set.EqOn (fun x ↦ fderiv ℝ K_en (t, x) (1, 0))
          (fun x ↦ a ^ 2 * deriv (fun y ↦ partialX u (t, y) * partialT u (t, y)) x +
            partialT u (t, x) * (u (t, x) - g (u (t, x)))) (Set.uIcc (b t) (c t)) := by
        intro x hx
        rw [Set.uIcc_of_le hbc_lt.le] at hx
        exact hint_id x hx
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hint_A hint_B,
        intervalIntegral.integral_const_mul, hint_ftc]
    rw [hint_split]
    have hbd_c :
        (-a) * K_en (t, c t) + a ^ 2 * (partialX u (t, c t) * partialT u (t, c t)) ≤ 0 := by
      dsimp [K_en]
      have hsq : 0 ≤ (partialT u (t, c t) - a * partialX u (t, c t)) ^ 2 := sq_nonneg _
      have hu2 : 0 ≤ a * u (t, c t) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
      nlinarith
    have hbd_b :
        -(a * K_en (t, b t)) - a ^ 2 * (partialX u (t, b t) * partialT u (t, b t)) ≤ 0 := by
      dsimp [K_en]
      have hsq : 0 ≤ (partialT u (t, b t) + a * partialX u (t, b t)) ^ 2 := sq_nonneg _
      have hu2 : 0 ≤ a * u (t, b t) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
      nlinarith
    have hint_le :
        (∫ x in b t..c t, partialT u (t, x) * (u (t, x) - g (u (t, x)))) ≤ (K + 1) * e t := by
      have hKen_int : IntervalIntegrable (fun x ↦ (K + 1) * K_en (t, x)) volume (b t) (c t) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hbc_lt.le]
        exact (continuousOn_const.mul
          (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun x (hx : x ∈ Set.Icc (b t) (c t)) ↦ mem_closedQuadrant.mpr
              ⟨ht.1.le, hbt_pos.le.trans hx.1⟩)).integrableOn_Icc
      have hm := intervalIntegral.integral_mono_on hbc_lt.le hint_B hKen_int fun x hx ↦ ?_
      · simpa [e, intervalIntegral.integral_const_mul] using hm
      have hgb := hg_bound t ⟨ht.1.le, ht.2.le⟩ x hx
      have h1 : |partialT u (t, x) * (u (t, x) - g (u (t, x)))| ≤
          (K + 1) * |partialT u (t, x)| * |u (t, x)| := by
        rw [abs_mul]
        have hsub : |u (t, x) - g (u (t, x))| ≤ (K + 1) * |u (t, x)| := by
          calc
            |u (t, x) - g (u (t, x))| ≤ |u (t, x)| + |g (u (t, x))| := abs_sub _ _
            _ ≤ |u (t, x)| + K * |u (t, x)| := add_le_add le_rfl hgb
            _ = (K + 1) * |u (t, x)| := by ring
        calc
          |partialT u (t, x)| * |u (t, x) - g (u (t, x))|
              ≤ |partialT u (t, x)| * ((K + 1) * |u (t, x)|) :=
            mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
          _ = (K + 1) * |partialT u (t, x)| * |u (t, x)| := by ring
      have h2'' : |partialT u (t, x)| * |u (t, x)| ≤
          1 / 2 * (partialT u (t, x) ^ 2 + u (t, x) ^ 2) := by
        nlinarith [sq_nonneg (|partialT u (t, x)| - |u (t, x)|), sq_abs (partialT u (t, x)),
          sq_abs (u (t, x))]
      have h3 : 1 / 2 * (partialT u (t, x) ^ 2 + u (t, x) ^ 2) ≤ K_en (t, x) := by
        dsimp [K_en]
        nlinarith [sq_nonneg (a * partialX u (t, x))]
      calc
        partialT u (t, x) * (u (t, x) - g (u (t, x)))
            ≤ |partialT u (t, x) * (u (t, x) - g (u (t, x)))| := le_abs_self _
        _ ≤ (K + 1) * |partialT u (t, x)| * |u (t, x)| := h1
        _ = (K + 1) * (|partialT u (t, x)| * |u (t, x)|) := by ring
        _ ≤ (K + 1) * (1 / 2 * (partialT u (t, x) ^ 2 + u (t, x) ^ 2)) :=
          mul_le_mul_of_nonneg_left h2'' (by linarith)
        _ ≤ (K + 1) * K_en (t, x) := mul_le_mul_of_nonneg_left h3 (by linarith)
    linarith
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · exact hne ((hu.initial_val (hR.trans (by simpa using hx₀))).trans
      (hφ_zero x₀ (by simpa using hx₀)))
  have he_le_T : e T ≤ 0 := by
    have he_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) T,
        e T ≤ gronwallBound (e ε) (K + 1) 0 (T - ε) := by
      intro ε hε
      have he_cont_ε : ContinuousOn e (Set.Icc ε T₀) :=
        he_cont.mono (Set.Icc_subset_Icc hε.1.le le_rfl)
      refine le_gronwallBound_of_liminf_deriv_right_le (f' := deriv e) he_cont_ε ?_ le_rfl ?_ T
        ⟨hε.2.le, le_max_left _ _⟩
      · intro s hs r hr
        have hs_oo : s ∈ Set.Ioo 0 T₀ := ⟨lt_of_lt_of_le hε.1 hs.1, hs.2⟩
        obtain ⟨e', he', _⟩ := he_deriv s hs_oo
        rw [he'.deriv] at hr
        exact (he'.hasDerivWithinAt (s := Set.Ici s)).liminf_right_slope_le hr
      · intro s hs
        have hs_oo : s ∈ Set.Ioo 0 T₀ := ⟨lt_of_lt_of_le hε.1 hs.1, hs.2⟩
        obtain ⟨e', he', he'_le⟩ := he_deriv s hs_oo
        have : deriv e s = e' := he'.deriv
        linarith
    have he_at0 : Tendsto e (𝓝[>] (0 : ℝ)) (𝓝 (e 0)) := by
      have h_mem : Set.Icc (0 : ℝ) T₀ ∈ 𝓝[>] (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhdsGT hT₀] with s hs
        exact ⟨hs.1.le, hs.2.le⟩
      exact (he_cont.continuousWithinAt ⟨le_rfl, hT₀.le⟩).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr h_mem))
    have hgb_lim : Tendsto (fun ε : ℝ ↦ gronwallBound (e ε) (K + 1) 0 (T - ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (gronwallBound (e 0) (K + 1) 0 (T - 0))) := by
      have hKpos : K + 1 ≠ 0 := by linarith
      have hcont_gb : Continuous (fun p : ℝ × ℝ ↦ p.1 * Real.exp ((K + 1) * (T - p.2))) :=
        continuous_fst.mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_snd)))
      have hlim_exp : Tendsto (fun ε : ℝ ↦ e ε * Real.exp ((K + 1) * (T - ε)))
          (𝓝[>] (0 : ℝ)) (𝓝 (e 0 * Real.exp ((K + 1) * (T - 0)))) :=
        (hcont_gb.continuousAt.tendsto).comp (he_at0.prodMk_nhds
          (tendsto_id.mono_left nhdsWithin_le_nhds))
      have hgb_eq : ∀ ε : ℝ, gronwallBound (e ε) (K + 1) 0 (T - ε) =
          e ε * Real.exp ((K + 1) * (T - ε)) := by
        intro ε
        rw [gronwallBound_of_K_ne_0 hKpos]
        ring
      simpa only [hgb_eq] using hlim_exp
    have he_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), e T ≤ gronwallBound (e ε) (K + 1) 0 (T - ε) := by
      filter_upwards [Ioo_mem_nhdsGT hTpos] with ε hε
      exact he_eps ε hε
    have hle_lim : e T ≤ gronwallBound (e 0) (K + 1) 0 (T - 0) :=
      ge_of_tendsto hgb_lim he_ev
    rw [he0, gronwallBound_of_K_ne_0 (by linarith)] at hle_lim
    simpa using hle_lim
  have hKen_nonneg : ∀ x : ℝ, 0 ≤ K_en (T, x) := fun x ↦ by
    dsimp [K_en]
    positivity
  have hx₀_mem : x₀ ∈ Set.Icc (b T) (c T) := by
    refine ⟨hx₀, ?_⟩
    dsimp [c]
    have hTle : T ≤ T₀ := le_max_left _ _
    have hX1le : x₀ + 1 ≤ X₁ := le_max_left _ _
    nlinarith
  have hK_pos : 0 < K_en (T, x₀) := by
    dsimp [K_en]
    have hsq : 0 < u (T, x₀) ^ 2 := sq_pos_of_ne_zero hne
    nlinarith [sq_nonneg (partialT u (T, x₀)), sq_nonneg (a * partialX u (T, x₀))]
  have hbcT : b T < c T := (hb_le_c T ⟨hTpos.le, le_max_left _ _⟩).lt_of_ne (by
    dsimp [b, c]
    have : T ≤ T₀ := le_max_left _ _
    nlinarith)
  have hcont_x : ContinuousOn (fun x ↦ K_en (T, x)) (Set.Icc (b T) (c T)) :=
    hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ mem_closedQuadrant.mpr
        ⟨hTpos.le, (hb_mem T ⟨hTpos.le, le_max_left _ _⟩).1.trans hx.1⟩
  have hpos_int : 0 < e T := by
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcont_x x₀ hx₀_mem
      (K_en (T, x₀) / 2) (half_pos hK_pos)
    set l : ℝ := max (b T) (x₀ - δ / 2)
    set r : ℝ := min (c T) (x₀ + δ / 2)
    have hlr : l < r := by
      dsimp [l, r]
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨hbcT, by linarith [hx₀_mem.2]⟩, ⟨by linarith [hx₀_mem.1], by linarith⟩⟩
    have hl_mem : b T ≤ l := le_max_left _ _
    have hr_mem : r ≤ c T := min_le_left _ _
    have hsub_int : ∀ x ∈ Set.Icc l r, K_en (T, x₀) / 2 ≤ K_en (T, x) := by
      intro x hx
      have hx_in : x ∈ Set.Icc (b T) (c T) := ⟨hl_mem.trans hx.1, hx.2.trans hr_mem⟩
      have hx_dist : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor
        · have : x₀ - δ / 2 ≤ l := le_max_right _ _
          linarith [hx.1]
        · have : r ≤ x₀ + δ / 2 := min_le_right _ _
          linarith [hx.2]
      have hbd := hball x hx_in hx_dist
      rw [Real.dist_eq, abs_lt] at hbd
      linarith [hbd.1]
    have hint_all : IntervalIntegrable (fun x ↦ K_en (T, x)) volume (b T) (c T) :=
      (hcont_x.mono (by rw [Set.uIcc_of_le hbcT.le])).intervalIntegrable
    have hint_1 : IntervalIntegrable (fun x ↦ K_en (T, x)) volume (b T) l :=
      hint_all.mono_set
        (by rw [Set.uIcc_of_le hbcT.le, Set.uIcc_of_le hl_mem]
            exact Set.Icc_subset_Icc le_rfl (hlr.le.trans hr_mem))
    have hint_2 : IntervalIntegrable (fun x ↦ K_en (T, x)) volume l r :=
      hint_all.mono_set (by
        rw [Set.uIcc_of_le hbcT.le, Set.uIcc_of_le hlr.le]
        exact Set.Icc_subset_Icc hl_mem hr_mem)
    have hint_3 : IntervalIntegrable (fun x ↦ K_en (T, x)) volume r (c T) :=
      hint_all.mono_set
        (by rw [Set.uIcc_of_le hbcT.le, Set.uIcc_of_le hr_mem]
            exact Set.Icc_subset_Icc (hl_mem.trans hlr.le) le_rfl)
    have hsplit_e : e T = (∫ x in b T..l, K_en (T, x)) + (∫ x in l..r, K_en (T, x)) +
        (∫ x in r..c T, K_en (T, x)) := by
      dsimp [e]
      have ha1 := intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2
      have ha2 := intervalIntegral.integral_add_adjacent_intervals (hint_1.trans hint_2) hint_3
      linarith
    have h1_nonneg : 0 ≤ ∫ x in b T..l, K_en (T, x) :=
      intervalIntegral.integral_nonneg hl_mem fun x _ ↦ hKen_nonneg x
    have h3_nonneg : 0 ≤ ∫ x in r..c T, K_en (T, x) :=
      intervalIntegral.integral_nonneg hr_mem fun x _ ↦ hKen_nonneg x
    have h2_pos : (K_en (T, x₀) / 2) * (r - l) ≤ ∫ x in l..r, K_en (T, x) := by
      have hm := intervalIntegral.integral_mono_on hlr.le intervalIntegrable_const hint_2
        fun x hx ↦ hsub_int x hx
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      linarith
    have h2_strict : 0 < (K_en (T, x₀) / 2) * (r - l) :=
      mul_pos (half_pos hK_pos) (sub_pos.mpr hlr)
    linarith
  linarith

end FiniteSpeed

end Papers.arxiv_2303_17483
