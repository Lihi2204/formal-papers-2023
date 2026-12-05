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

public import Papers.arxiv_2303_17483.FiniteSpeed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Energy Conservation for the Homogeneous Mixed Problem (Section 4)

This module proves conservation of the total energy `E(t) = E(0)` for all `t ≥ 0` for classical
`C²(Q̄)` solutions of the mixed problem under Condition 1 (`F ≡ 0`, `μ ≡ 0`, `f(t, x, z) = -g(z)`
with `g(0) = 0`, `g ∈ C¹(ℝ)`, and `φ, ψ ∈ C_c²([0, ∞))`) and either Dirichlet (`B = I`) or Neumann
(`B = ∂_x`) boundary conditions.

## Main declarations

* `Papers.arxiv_2303_17483.telegraphEnergy_eq_initial`: energy conservation `E(t) = E(0)` for all
  `t ≥ 0`.

## Source correspondence

* `main.tex` (`arXiv:2303.17483v1`, 2023-03-21), Section 4:
  conservation of `E(t)` along classical solutions under Condition 1.
-/

public section

namespace Papers.arxiv_2303_17483

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval

section EnergyConservation

/-- Under Condition 1 (`μ ≡ 0`, `F ≡ 0`, `f(t, x, z) = -g(z)` with `g(0) = 0`), a classical
solution `u` on `Q̄` has vanishing boundary energy flux `∂_x u(t, 0) * ∂_t u(t, 0) = 0` for all
`t ≥ 0` under either Dirichlet (`B = I`) or Neumann (`B = ∂_x`) boundary conditions. -/
private lemma boundary_flux_eq_zero {a : ℝ} {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ}
    {φ ψ μ g : ℝ → ℝ} {B : BoundaryOp} {u : ℝ × ℝ → ℝ}
    (hc1 : Condition1 f F φ ψ μ g) (hu : IsClassicalMixedSol a f F φ ψ μ B u) :
    ∀ t ≥ 0, partialX u (t, 0) * partialT u (t, 0) = 0 := by
  intro t ht
  cases B with
  | dirichlet =>
    have hux : EqOn (fun s ↦ u (s, 0)) (fun _ ↦ (0 : ℝ)) (Set.Ici 0) := by
      intro s hs
      have hb := hu.boundary hs
      rw [BoundaryOp.apply_dirichlet] at hb
      exact hb.trans (hc1.mu_eq_zero hs)
    have hpt0 : partialT u (t, 0) = 0 := by
      rw [partialT_def, derivWithin_congr hux (hux ht)]
      simp
    rw [hpt0, mul_zero]
  | neumann =>
    have hpx0 : partialX u (t, 0) = 0 := by
      have hb := hu.boundary ht
      rw [BoundaryOp.apply_neumann] at hb
      exact hb.trans (hc1.mu_eq_zero ht)
    rw [hpx0, zero_mul]

/-- **Energy conservation** under Condition 1: for any classical solution `u` on `Q̄` of the
homogeneous mixed problem with `a > 0` and either `B = I` or `B = ∂_x`,
`E(t) = E(0)` for every `t ≥ 0`. -/
theorem telegraphEnergy_eq_initial {a : ℝ} (ha : 0 < a)
    {f : ℝ × ℝ → ℝ → ℝ} {F : ℝ × ℝ → ℝ} {φ ψ μ g : ℝ → ℝ} {B : BoundaryOp}
    {u : ℝ × ℝ → ℝ} (hc1 : Condition1 f F φ ψ μ g)
    (hu : IsClassicalMixedSol a f F φ ψ μ B u) :
    ∀ t ≥ 0, telegraphEnergy a (potentialPrimitive g) u t =
      telegraphInitialEnergy a (potentialPrimitive g) φ ψ := by
  intro T hT
  rcases eq_or_lt_of_le hT with rfl | hTpos
  · exact telegraphEnergy_zero_eq_telegraphInitialEnergy
      fun x hx ↦ ⟨hu.initial_val hx, hu.initial_deriv hx⟩
  obtain ⟨Rφ, hRφ, hφ_zero⟩ := hasCompactSupportOnNonneg_iff.mp hc1.phi_compactSupport
  obtain ⟨Rψ, hRψ, hψ_zero⟩ := hasCompactSupportOnNonneg_iff.mp hc1.psi_compactSupport
  set R : ℝ := max Rφ Rψ
  have hR : 0 ≤ R := le_max_of_le_left hRφ
  have hvan : ∀ t ≥ 0, ∀ x ≥ R + a * t, u (t, x) = 0 :=
    eq_zero_of_isClassicalMixedSol_ge_add_mul ha hc1 hu hR
      (fun x hx ↦ hφ_zero x ((le_max_left _ _).trans hx))
      (fun x hx ↦ hψ_zero x ((le_max_right _ _).trans hx))
  set X : ℝ := R + a * T + 1
  have hXpos : 0 < X := by positivity
  let K_E : ℝ × ℝ → ℝ := fun p ↦
    1 / 2 * (partialT u p ^ 2 + a ^ 2 * partialX u p ^ 2) + potentialPrimitive g (u p)
  have hK_zero_right : ∀ t ∈ Set.Icc 0 T, ∀ x ≥ X, K_E (t, x) = 0 := by
    intro t ht x hx
    have hgt : R + a * t < x := by
      have : a * t ≤ a * T := by nlinarith [ht.2]
      linarith
    have hux : u (t, x) = 0 := hvan t ht.1 x hgt.le
    have hpt : partialT u (t, x) = 0 := by
      have hlim : (fun s ↦ u (s, x)) =ᶠ[𝓝[Set.Ici 0] t] fun _ ↦ (0 : ℝ) := by
        have hlt : t < (x - R) / a := by rw [lt_div_iff₀ ha]; linarith
        refine mem_nhdsWithin.mpr ⟨Set.Iio ((x - R) / a), isOpen_Iio, hlt, fun s ⟨hs, hs0⟩ ↦ ?_⟩
        have hs' : R + a * s ≤ x := by
          have : s < (x - R) / a := hs
          rw [lt_div_iff₀ ha] at this
          linarith
        exact hvan s hs0 x hs'
      rw [partialT_def, hlim.derivWithin_eq (hvan t ht.1 x hgt.le)]
      simp
    have hpx : partialX u (t, x) = 0 := by
      have hcon : (fun y ↦ u (t, y)) =ᶠ[𝓝[Set.Ici 0] x] fun _ ↦ (0 : ℝ) := by
        refine mem_nhdsWithin.mpr ⟨Set.Ioi (R + a * t), isOpen_Ioi, hgt, fun y ⟨hy, _⟩ ↦ ?_⟩
        exact hvan t ht.1 y hy.le
      rw [partialX_def, hcon.derivWithin_eq (hvan t ht.1 x hgt.le)]
      simp
    simp [K_E, hux, hpt, hpx]
  let E_trunc : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..X, K_E (t, x)
  have hK_cont : ContinuousOn K_E closedQuadrant := by
    have h1 := continuousOn_partialT (hu.contDiffOn.of_le (by norm_num))
    have h2 := continuousOn_partialX (hu.contDiffOn.of_le (by norm_num))
    have hg_cont : Continuous g := hc1.g_contDiff.continuous
    have hG_cont : Continuous (potentialPrimitive g) :=
      continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_potentialPrimitive hg_cont z).continuousAt
    have h3 : ContinuousOn (fun p ↦ potentialPrimitive g (u p)) closedQuadrant :=
      hG_cont.comp_continuousOn hu.contDiffOn.continuousOn
    fun_prop
  have hE_eq_trunc :
      ∀ t ∈ Set.Icc 0 T, telegraphEnergy a (potentialPrimitive g) u t = E_trunc t := by
    intro t ht
    rw [telegraphEnergy_def]
    have hIoi : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) X ∪ Set.Ioi X := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx
        rcases le_or_gt x X with hle | hgt
        · exact Or.inl ⟨hx, hle⟩
        · exact Or.inr hgt
      · rintro (⟨hx, _⟩ | hx)
        · exact hx
        · exact hXpos.trans hx
    have h_int1 : IntegrableOn (fun x ↦ K_E (t, x)) (Set.Ioc 0 X) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hXpos.le]
      exact (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ by
        rw [Set.uIcc_of_le hXpos.le] at hx
        exact mem_closedQuadrant.mpr ⟨ht.1, hx.1⟩).intervalIntegrable
    have h_int2 : IntegrableOn (fun x ↦ K_E (t, x)) (Set.Ioi X) volume := by
      refine (integrableOn_zero (μ := volume) (s := Set.Ioi X)).congr_fun ?_ measurableSet_Ioi
      intro x hx
      exact (hK_zero_right t ht x (le_of_lt hx)).symm
    have hsplit_set :
        (∫ x in Set.Ioi (0 : ℝ), K_E (t, x)) =
          (∫ x in Set.Ioc (0 : ℝ) X, K_E (t, x)) + (∫ x in Set.Ioi X, K_E (t, x)) := by
      rw [hIoi, setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi h_int1 h_int2]
    have hzero2 : (∫ x in Set.Ioi X, K_E (t, x)) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hK_zero_right t ht x (le_of_lt hx)
    change (∫ x in Set.Ioi (0 : ℝ), K_E (t, x)) = E_trunc t
    rw [hsplit_set, hzero2, add_zero, ← intervalIntegral.integral_of_le hXpos.le]
  have hE_cont : ContinuousOn E_trunc (Set.Icc 0 T) :=
    continuousOn_intervalIntegral_moving hTpos.le hXpos.le
      (hK_cont.mono (by
        rw [closedQuadrant_def]
        exact Set.prod_mono Set.Icc_subset_Ici_self Set.Icc_subset_Ici_self))
      continuousOn_const continuousOn_const
      (fun _ _ ↦ ⟨le_rfl, hXpos.le⟩) (fun _ _ ↦ ⟨hXpos.le, le_rfl⟩)
  have h2u : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1) u closedQuadrant := by
    rw [show ((1 : WithTop ℕ∞) + 1) = 2 by rfl]
    exact hu.contDiffOn
  have hK_cd : ContDiffOn ℝ 1 K_E openQuadrant := by
    have h1 : ContDiffOn ℝ 1 (partialT u) openQuadrant :=
      (contDiffOn_partialT h2u).mono openQuadrant_subset_closedQuadrant
    have h2' : ContDiffOn ℝ 1 (partialX u) openQuadrant :=
      (contDiffOn_partialX h2u).mono openQuadrant_subset_closedQuadrant
    have h3 : ContDiffOn ℝ 1 u openQuadrant :=
      (hu.contDiffOn.of_le (by norm_num)).mono openQuadrant_subset_closedQuadrant
    have hG_cd : ContDiff ℝ 1 (potentialPrimitive g) := by
      rw [show (1 : WithTop ℕ∞) = ((0 : WithTop ℕ∞) + 1) by rfl, contDiff_succ_iff_deriv]
      have hg_cont : Continuous g := hc1.g_contDiff.continuous
      refine ⟨fun z ↦ (hasDerivAt_potentialPrimitive hg_cont z).differentiableAt,
        fun h ↦ by simp at h, ?_⟩
      have hdeq : deriv (potentialPrimitive g) = g :=
        funext fun z ↦ (hasDerivAt_potentialPrimitive hg_cont z).deriv
      rw [hdeq]
      exact contDiff_zero.mpr hg_cont
    exact (contDiffOn_const.mul ((h1.pow 2).add (contDiffOn_const.mul (h2'.pow 2)))).add
      (hG_cd.contDiffOn.comp h3 fun _ _ ↦ mem_univ _)
  have hE_eps_deriv : ∀ ε ∈ Set.Ioo 0 X, ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s ↦ ∫ x in ε..X, K_E (s, x))
        (-(a ^ 2 * (partialX u (t, ε) * partialT u (t, ε)))) t := by
    intro ε hε t ht
    have hsub : {t} ×ˢ Set.uIcc ε X ⊆ openQuadrant := by
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      rw [Set.mem_singleton_iff] at hs
      subst hs
      rw [Set.uIcc_of_le hε.2.le] at hx
      exact mem_openQuadrant.mpr ⟨ht.1, lt_of_lt_of_le hε.1 hx.1⟩
    have hd_fixed := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_openQuadrant
      hK_cd hsub).2
    have hcon_id : ∀ x ∈ Set.Icc ε X,
        fderiv ℝ K_E (t, x) (1, 0) =
          a ^ 2 * deriv (fun y ↦ partialX u (t, y) * partialT u (t, y)) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hε.1 hx.1
      have hpx_mem : (t, x) ∈ openQuadrant := mem_openQuadrant.mpr ⟨ht.1, hxpos⟩
      have hfdK : HasFDerivAt K_E (fderiv ℝ K_E (t, x)) (t, x) :=
        ((hK_cd.contDiffAt (isOpen_openQuadrant.mem_nhds hpx_mem)).differentiableAt
          one_ne_zero).hasFDerivAt
      have hline0 : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      have hlineK : HasDerivAt (fun s ↦ K_E (s, x)) (fderiv ℝ K_E (t, x) (1, 0)) t := by
        simpa [Function.comp_def] using hfdK.comp_hasDerivAt t hline0
      obtain ⟨m, hmx, hmt⟩ := hasDerivAt_partialX_t_eq_partialT_x hu.contDiffOn ht.1 hxpos
      have hd_t := hasDerivAt_t_of_contDiffOn hu.contDiffOn ht.1 hxpos
      have hd_pt := hasDerivAt_partialT_t hu.contDiffOn ht.1 hxpos
      have hd_G : HasDerivAt (fun s ↦ potentialPrimitive g (u (s, x)))
          (g (u (t, x)) * partialT u (t, x)) t := by
        simpa [Function.comp_def] using
          (hasDerivAt_potentialPrimitive hc1.g_contDiff.continuous (u (t, x))).comp t hd_t
      have hd_K_explicit : HasDerivAt (fun s ↦ K_E (s, x))
          (partialT u (t, x) * partialTT u (t, x) + a ^ 2 * (partialX u (t, x) * m) +
            g (u (t, x)) * partialT u (t, x)) t := by
        have hsq1 : HasDerivAt (fun s ↦ partialT u (s, x) ^ 2)
            (2 * partialT u (t, x) * partialTT u (t, x)) t := by
          convert hd_pt.pow 2 using 1
          ring
        have hsq2 : HasDerivAt (fun s ↦ a ^ 2 * partialX u (s, x) ^ 2)
            (a ^ 2 * (2 * partialX u (t, x) * m)) t := by
          convert (hmx.pow 2).const_mul (a ^ 2) using 1
          ring
        have hsum := ((hsq1.add hsq2).const_mul (1 / 2 : ℝ)).add hd_G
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
    have hdiff_prod : ∀ x ∈ Set.Icc ε X,
        HasDerivAt (fun y ↦ partialX u (t, y) * partialT u (t, y))
          (partialXX u (t, x) * partialT u (t, x) +
            partialX u (t, x) * deriv (fun y ↦ partialT u (t, y)) x) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hε.1 hx.1
      obtain ⟨m, _, hmt⟩ := hasDerivAt_partialX_t_eq_partialT_x hu.contDiffOn ht.1 hxpos
      have hd_px := hasDerivAt_partialX_x hu.contDiffOn ht.1 hxpos
      have hmt' : HasDerivAt (fun y ↦ partialT u (t, y))
          (deriv (fun y ↦ partialT u (t, y)) x) x := hmt.deriv ▸ hmt
      exact hd_px.mul hmt'
    have hcont_deriv_prod : ContinuousOn
        (fun x ↦ deriv (fun y ↦ partialX u (t, y) * partialT u (t, y)) x) (Set.Icc ε X) := by
      have h1 : ContinuousOn (fun x ↦ partialXX u (t, x) * partialT u (t, x)) (Set.Icc ε X) :=
        ((continuousOn_partialXX hu.contDiffOn).comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun x (hx : x ∈ Set.Icc ε X) ↦
            mem_closedQuadrant.mpr ⟨ht.1.le, hε.1.le.trans hx.1⟩).mul
          ((continuousOn_partialT (hu.contDiffOn.of_le (by norm_num))).comp
            (continuous_const.prodMk continuous_id).continuousOn
            fun x (hx : x ∈ Set.Icc ε X) ↦
              mem_closedQuadrant.mpr ⟨ht.1.le, hε.1.le.trans hx.1⟩)
      have hpt1 : ContDiffOn ℝ 1 (partialT u) openQuadrant :=
        (contDiffOn_partialT h2u).mono openQuadrant_subset_closedQuadrant
      have h2' : ContinuousOn
          (fun x ↦ partialX u (t, x) * fderiv ℝ (partialT u) (t, x) (0, 1)) (Set.Icc ε X) := by
        have hfd_pt : ContinuousOn (fun x ↦ fderiv ℝ (partialT u) (t, x) (0, 1)) (Set.Icc ε X) :=
          ((hpt1.continuousOn_fderiv_of_isOpen isOpen_openQuadrant le_rfl).clm_apply
            continuousOn_const).comp (continuous_const.prodMk continuous_id).continuousOn
            fun x hx ↦ mem_openQuadrant.mpr ⟨ht.1, lt_of_lt_of_le hε.1 hx.1⟩
        exact ((continuousOn_partialX (hu.contDiffOn.of_le (by norm_num))).comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun x (hx : x ∈ Set.Icc ε X) ↦
            mem_closedQuadrant.mpr ⟨ht.1.le, hε.1.le.trans hx.1⟩).mul hfd_pt
      refine (h1.add h2').congr fun x hx ↦ ?_
      have hxpos : 0 < x := lt_of_lt_of_le hε.1 hx.1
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
        (∫ x in ε..X, deriv (fun y ↦ partialX u (t, y) * partialT u (t, y)) x) =
          partialX u (t, X) * partialT u (t, X) - partialX u (t, ε) * partialT u (t, ε) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y ↦ partialX u (t, y) * partialT u (t, y))
        (f' := fun y ↦ deriv (fun z ↦ partialX u (t, z) * partialT u (t, z)) y) ?_ ?_
      · intro x hx
        rw [Set.uIcc_of_le hε.2.le] at hx
        exact (hdiff_prod x hx).deriv.symm ▸ hdiff_prod x hx
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hε.2.le]
        exact hcont_deriv_prod.integrableOn_Icc
    have hpxX : partialX u (t, X) = 0 := by
      have hcon : (fun y ↦ u (t, y)) =ᶠ[𝓝 X] fun _ ↦ (0 : ℝ) := by
        have hgt : R + a * t < X := by
          have : a * t ≤ a * T := by nlinarith [ht.2]
          linarith
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
        exact hvan t ht.1.le y hy.le
      rw [partialX_def, derivWithin_of_mem_nhds (Ici_mem_nhds hXpos), hcon.deriv_eq, deriv_const]
    have hcon_uIcc : Set.EqOn (fun x ↦ fderiv ℝ K_E (t, x) (1, 0))
        (fun x ↦ a ^ 2 * deriv (fun y ↦ partialX u (t, y) * partialT u (t, y)) x)
        (Set.uIcc ε X) := by
      intro x hx
      rw [Set.uIcc_of_le hε.2.le] at hx
      exact hcon_id x hx
    rw [intervalIntegral.integral_congr hcon_uIcc, intervalIntegral.integral_const_mul, hint_ftc,
      hpxX, zero_mul, zero_sub, mul_neg] at hd_fixed
    exact hd_fixed
  have hE_const_oo : ∀ s₀ s₁ : ℝ, 0 < s₀ → s₀ ≤ s₁ → s₁ < T → E_trunc s₁ = E_trunc s₀ := by
    intro s₀ s₁ hs₀ hs₀₁ hs₁
    have hflux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ -(a ^ 2 * (partialX u p * partialT u p)))
        closedQuadrant := by
      have h1 := continuousOn_partialX (hu.contDiffOn.of_le (by norm_num))
      have h2' := continuousOn_partialT (hu.contDiffOn.of_le (by norm_num))
      fun_prop
    have h_eps_eq : ∀ ε ∈ Set.Ioo 0 X,
        (∫ x in ε..X, K_E (s₁, x)) - (∫ x in ε..X, K_E (s₀, x)) =
          ∫ t in s₀..s₁, -(a ^ 2 * (partialX u (t, ε) * partialT u (t, ε))) := by
      intro ε hε
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ ∫ x in ε..X, K_E (t, x))
        (f' := fun t ↦ -(a ^ 2 * (partialX u (t, ε) * partialT u (t, ε)))) ?_ ?_
      · intro t ht
        rw [Set.uIcc_of_le hs₀₁] at ht
        exact hE_eps_deriv ε hε t ⟨lt_of_lt_of_le hs₀ ht.1, lt_of_le_of_lt ht.2 hs₁⟩
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs₀₁]
        exact (hflux_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t (ht : t ∈ Set.Icc s₀ s₁) ↦
            mem_closedQuadrant.mpr ⟨hs₀.le.trans ht.1, hε.1.le⟩).integrableOn_Icc
    have hIccX_mem : Set.Icc (0 : ℝ) X ∈ 𝓝[>] (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT hXpos] with ε hε
      exact ⟨hε.1.le, hε.2.le⟩
    have hlim_lhs : Tendsto (fun ε : ℝ ↦ (∫ x in ε..X, K_E (s₁, x)) - (∫ x in ε..X, K_E (s₀, x)))
        (𝓝[>] (0 : ℝ)) (𝓝 (E_trunc s₁ - E_trunc s₀)) := by
      have h1 : Tendsto (fun ε : ℝ ↦ ∫ x in ε..X, K_E (s₁, x)) (𝓝[>] (0 : ℝ)) (𝓝 (E_trunc s₁)) := by
        have hc : ContinuousOn (fun ε : ℝ ↦ ∫ x in ε..X, K_E (s₁, x)) (Set.Icc 0 X) :=
          continuousOn_intervalIntegral_moving hXpos.le hXpos.le
            (hK_cont.comp (continuous_const.prodMk continuous_snd).continuousOn fun p hp ↦
              mem_closedQuadrant.mpr ⟨hs₀.le.trans hs₀₁, hp.2.1⟩)
            continuousOn_id continuousOn_const
            (fun ε hε ↦ hε) (fun _ _ ↦ ⟨hXpos.le, le_rfl⟩)
        exact (hc.continuousWithinAt ⟨le_rfl, hXpos.le⟩).tendsto.mono_left
          (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hIccX_mem))
      have h0 : Tendsto (fun ε : ℝ ↦ ∫ x in ε..X, K_E (s₀, x)) (𝓝[>] (0 : ℝ)) (𝓝 (E_trunc s₀)) := by
        have hc : ContinuousOn (fun ε : ℝ ↦ ∫ x in ε..X, K_E (s₀, x)) (Set.Icc 0 X) :=
          continuousOn_intervalIntegral_moving hXpos.le hXpos.le
            (hK_cont.comp (continuous_const.prodMk continuous_snd).continuousOn fun p hp ↦
              mem_closedQuadrant.mpr ⟨hs₀.le, hp.2.1⟩)
            continuousOn_id continuousOn_const
            (fun ε hε ↦ hε) (fun _ _ ↦ ⟨hXpos.le, le_rfl⟩)
        exact (hc.continuousWithinAt ⟨le_rfl, hXpos.le⟩).tendsto.mono_left
          (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hIccX_mem))
      exact h1.sub h0
    have hlim_rhs :
        Tendsto (fun ε : ℝ ↦ ∫ t in s₀..s₁, -(a ^ 2 * (partialX u (t, ε) * partialT u (t, ε))))
          (𝓝[>] (0 : ℝ))
          (𝓝 (∫ t in s₀..s₁, -(a ^ 2 * (partialX u (t, 0) * partialT u (t, 0))))) := by
      have hcont_int : ContinuousOn
          (fun ε : ℝ ↦ ∫ t in s₀..s₁, -(a ^ 2 * (partialX u (t, ε) * partialT u (t, ε))))
          (Set.Icc 0 X) := by
        have hc_flux' : ContinuousOn
            (fun p : ℝ × ℝ ↦ -(a ^ 2 * (partialX u (p.2, p.1) * partialT u (p.2, p.1))))
            (Set.Icc 0 X ×ˢ Set.Icc 0 T) :=
          hflux_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn fun p hp ↦
            mem_closedQuadrant.mpr ⟨hp.2.1, hp.1.1⟩
        exact continuousOn_intervalIntegral_moving hXpos.le hTpos.le hc_flux'
          continuousOn_const continuousOn_const
          (fun _ _ ↦ ⟨hs₀.le, hs₀₁.trans hs₁.le⟩) (fun _ _ ↦ ⟨hs₀.le.trans hs₀₁, hs₁.le⟩)
      exact (hcont_int.continuousWithinAt ⟨le_rfl, hXpos.le⟩).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hIccX_mem))
    have hrhs0 : (∫ t in s₀..s₁, -(a ^ 2 * (partialX u (t, 0) * partialT u (t, 0)))) = 0 := by
      rw [intervalIntegral.integral_of_le hs₀₁]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [boundary_flux_eq_zero hc1 hu t (hs₀.le.trans ht.1.le), mul_zero, neg_zero]
    have hlim_rhs0 :
        Tendsto (fun ε : ℝ ↦ ∫ t in s₀..s₁, -(a ^ 2 * (partialX u (t, ε) * partialT u (t, ε))))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [hrhs0] at hlim_rhs
      exact hlim_rhs
    have hlim_eq : Tendsto
        (fun ε : ℝ ↦ (∫ x in ε..X, K_E (s₁, x)) - (∫ x in ε..X, K_E (s₀, x)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      refine hlim_rhs0.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hXpos] with ε hε
      exact (h_eps_eq ε hε).symm
    have hsub0 : E_trunc s₁ - E_trunc s₀ = 0 := tendsto_nhds_unique hlim_lhs hlim_eq
    linarith
  have hE_eq0 : E_trunc T = E_trunc 0 := by
    have hIccT_gt : Set.Icc (0 : ℝ) T ∈ 𝓝[>] (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT hTpos] with s hs
      exact ⟨hs.1.le, hs.2.le⟩
    have hIccT_lt : Set.Icc (0 : ℝ) T ∈ 𝓝[<] T := by
      filter_upwards [Ioo_mem_nhdsLT hTpos] with s hs
      exact ⟨hs.1.le, hs.2.le⟩
    have h_mid : E_trunc (T / 2) = E_trunc 0 := by
      have h1 : Tendsto E_trunc (𝓝[>] (0 : ℝ)) (𝓝 (E_trunc (T / 2))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos hTpos)] with s hs
        exact hE_const_oo s (T / 2) hs.1 hs.2.le (half_lt_self hTpos)
      have h2' : Tendsto E_trunc (𝓝[>] (0 : ℝ)) (𝓝 (E_trunc 0)) :=
        (hE_cont.continuousWithinAt ⟨le_rfl, hTpos.le⟩).tendsto.mono_left
          (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hIccT_gt))
      exact tendsto_nhds_unique h1 h2'
    have h1 : Tendsto E_trunc (𝓝[<] T) (𝓝 (E_trunc (T / 2))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (half_lt_self hTpos)] with s hs
      exact (hE_const_oo (T / 2) s (half_pos hTpos) hs.1.le hs.2).symm
    have h2' : Tendsto E_trunc (𝓝[<] T) (𝓝 (E_trunc T)) :=
      (hE_cont.continuousWithinAt ⟨hTpos.le, le_rfl⟩).tendsto.mono_left
        (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hIccT_lt))
    have h_top : E_trunc (T / 2) = E_trunc T := tendsto_nhds_unique h1 h2'
    linarith
  rw [hE_eq_trunc T ⟨hTpos.le, le_rfl⟩, hE_eq0, ← hE_eq_trunc 0 ⟨le_rfl, hTpos.le⟩]
  exact telegraphEnergy_zero_eq_telegraphInitialEnergy
    fun x hx ↦ ⟨hu.initial_val hx, hu.initial_deriv hx⟩

end EnergyConservation

end Papers.arxiv_2303_17483
