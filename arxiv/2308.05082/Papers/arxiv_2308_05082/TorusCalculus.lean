module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2308_05082.TorusTranslations

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Torus Integral Variational Calculus Engines

This module supplies the three torus variational calculus engines on `TorusC1` used across the
continuous and discrete symmetric-criticality arguments (`SymmetricCriticality.tex` Section 5 and
`Appendix.tex` `\label{sec:ProofPalaisTW}`):

1. `torus_integral_translate_eq`: shift invariance of double torus integrals of bi-periodic
   integrands.
2. `hasFDerivAt_torusIntegral_comp`: Fréchet differentiability of integral functionals of the form
   `u ↦ ∫₀^{T_end} ∫₀ᵇ Φ (J u (t, x)) dx dt`.
3. `eq_zero_of_torusIntegral_eq_zero`: fundamental lemma of the calculus of variations on
   `TorusC1 b₀ b₁ E`, proved via periodic smooth bump test functions (`periodicBump1D`).

## Main declarations

- `Papers.arxiv_2308_05082.torus_integral_translate_eq`: translation invariance of double
  periodic integrals.
- `Papers.arxiv_2308_05082.hasFDerivAt_torusIntegral_comp`: Fréchet derivative of composed
  integral functionals on normed spaces.
- `Papers.arxiv_2308_05082.eq_zero_of_torusIntegral_eq_zero`: fundamental lemma of variational
  calculus on `TorusC1`.

## Source correspondence

* `Appendix.tex`, `\label{sec:ProofPalaisTW}` (lines 299–330) and `SymmetricCriticality.tex`
  (lines 20–100).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology Interval

namespace Papers.arxiv_2308_05082

section TorusCalculusEngines

/-- Shift invariance of any torus integral of a bi-periodic integrand under
`(t, x) ↦ (t + Δt, x + Δx)`. -/
theorem torus_integral_translate_eq {T₀ b T_end : ℝ}
    (hT_eq : T_end = T₀ ∨ T_end = -T₀)
    {g : ℝ × ℝ → ℝ}
    (hper₁ : ∀ t x, g (t + T₀, x) = g (t, x))
    (hper₂ : ∀ t x, g (t, x + b) = g (t, x))
    (Δt Δx : ℝ) :
    ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b, g (t + Δt, x + Δx) =
      ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b, g (t, x) := by
  have hinner : ∀ t : ℝ, ∫ x in (0 : ℝ)..b, g (t + Δt, x + Δx) =
      ∫ x in (0 : ℝ)..b, g (t + Δt, x) := fun t ↦ by
    rw [intervalIntegral.integral_comp_add_right (f := fun x ↦ g (t + Δt, x)) Δx]
    have hp : Function.Periodic (fun x ↦ g (t + Δt, x)) b := fun x ↦ hper₂ (t + Δt) x
    simpa [add_comm] using hp.intervalIntegral_add_eq Δx 0
  simp_rw [hinner]
  rw [intervalIntegral.integral_comp_add_right (f := fun t ↦ ∫ x in (0 : ℝ)..b, g (t, x)) Δt]
  have hp₀ : Function.Periodic (fun t ↦ ∫ x in (0 : ℝ)..b, g (t, x)) T₀ := fun t ↦
    intervalIntegral.integral_congr fun x _ ↦ hper₁ t x
  have hp_end : Function.Periodic (fun t ↦ ∫ x in (0 : ℝ)..b, g (t, x)) T_end := by
    rcases hT_eq with rfl | rfl
    · exact hp₀
    · intro t
      have h := hp₀ (t + -T₀)
      have hadd : t + -T₀ + T₀ = t := by ring
      rw [hadd] at h
      exact h.symm
  simpa [add_comm] using hp_end.intervalIntegral_add_eq Δt 0

/-- General Fréchet-differentiability engine for integral functionals of the form
`u ↦ ∫₀^{T_end} ∫₀ᵇ Φ (J u (t, x)) dx dt`, where `Φ : F → ℝ` is `C^1` and `J : W → ℝ × ℝ → F`
is linear in `u`, continuous in `p`, and uniformly bounded by `‖J v p‖ ≤ C * ‖v‖`. -/
theorem hasFDerivAt_torusIntegral_comp {W F : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T_end b C : ℝ} (hC : 0 ≤ C)
    (J : W → ℝ × ℝ → F)
    (hJ_add : ∀ u v p, J (u + v) p = J u p + J v p)
    (hJ_smul : ∀ (a : ℝ) u p, J (a • u) p = a • J u p)
    (hJ_cont : ∀ u, Continuous (J u))
    (hJ_bound : ∀ v p, ‖J v p‖ ≤ C * ‖v‖)
    {Φ : F → ℝ} (hΦ : ContDiff ℝ 1 Φ) (u : W) :
    ∃ D : W →L[ℝ] ℝ,
      (∀ v : W, D v =
        ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b, fderiv ℝ Φ (J u (t, x)) (J v (t, x))) ∧
      HasFDerivAt (fun w : W ↦ ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b, Φ (J w (t, x))) D u := by
  classical
  let K : Set (ℝ × ℝ) := Set.uIcc 0 T_end ×ˢ Set.uIcc 0 b
  have hK : IsCompact K := isCompact_uIcc.prod isCompact_uIcc
  have hΦ'_cont : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv one_ne_zero
  have hcomp_cont : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ Φ (J u p)) := hΦ'_cont.comp (hJ_cont u)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ ≥ (0 : ℝ), ∀ p ∈ K, ‖fderiv ℝ Φ (J u p)‖ ≤ M₀ := by
    have hbdd := (hK.image hcomp_cont.norm).bddAbove
    refine ⟨max 0 (sSup ((fun p ↦ ‖fderiv ℝ Φ (J u p)‖) '' K)), le_max_left _ _, fun p hp ↦ ?_⟩
    exact (le_csSup hbdd ⟨p, hp, rfl⟩).trans (le_max_right _ _)
  have hD_int_inner : ∀ v t, Continuous (fun x ↦ fderiv ℝ Φ (J u (t, x)) (J v (t, x))) :=
    fun v t ↦ (hcomp_cont.comp (continuous_const.prodMk continuous_id)).clm_apply
      ((hJ_cont v).comp (continuous_const.prodMk continuous_id))
  have hD_int_outer : ∀ v, Continuous (fun t ↦ ∫ x in (0 : ℝ)..b,
      fderiv ℝ Φ (J u (t, x)) (J v (t, x))) := fun v ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (hcomp_cont.clm_apply (hJ_cont v)) 0 b
  let Dlin : W →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b,
        fderiv ℝ Φ (J u (t, x)) (J v (t, x))
      map_add' := fun v₁ v₂ ↦ by
        have h1 : ∀ t, ∫ x in (0 : ℝ)..b, fderiv ℝ Φ (J u (t, x)) (J (v₁ + v₂) (t, x)) =
            (∫ x in (0 : ℝ)..b, fderiv ℝ Φ (J u (t, x)) (J v₁ (t, x))) +
            (∫ x in (0 : ℝ)..b, fderiv ℝ Φ (J u (t, x)) (J v₂ (t, x))) := fun t ↦ by
          simp_rw [hJ_add, map_add]
          exact intervalIntegral.integral_add
            ((hD_int_inner v₁ t).intervalIntegrable 0 b)
            ((hD_int_inner v₂ t).intervalIntegrable 0 b)
        simp_rw [h1]
        exact intervalIntegral.integral_add
          ((hD_int_outer v₁).intervalIntegrable 0 T_end)
          ((hD_int_outer v₂).intervalIntegrable 0 T_end)
      map_smul' := fun a v ↦ by
        have h1 : ∀ t, ∫ x in (0 : ℝ)..b, fderiv ℝ Φ (J u (t, x)) (J (a • v) (t, x)) =
            a * ∫ x in (0 : ℝ)..b, fderiv ℝ Φ (J u (t, x)) (J v (t, x)) := fun t ↦ by
          simp_rw [hJ_smul, map_smul, smul_eq_mul]
          exact intervalIntegral.integral_const_mul a _
        simp_rw [h1, RingHom.id_apply, smul_eq_mul]
        exact intervalIntegral.integral_const_mul a _ }
  let D : W →L[ℝ] ℝ := Dlin.mkContinuous (|T_end| * |b| * M₀ * C) (fun v ↦ by
    change ‖∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b, fderiv ℝ Φ (J u (t, x)) (J v (t, x))‖ ≤ _
    have hinner_bd : ∀ t ∈ Set.uIcc 0 T_end,
        ‖∫ x in (0 : ℝ)..b, fderiv ℝ Φ (J u (t, x)) (J v (t, x))‖ ≤
          (|b| * M₀ * C * ‖v‖) := fun t ht ↦ by
      calc ‖∫ x in (0 : ℝ)..b, fderiv ℝ Φ (J u (t, x)) (J v (t, x))‖
          ≤ (M₀ * (C * ‖v‖)) * |b - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ by
              have hmem : (t, x) ∈ K := ⟨ht, Set.uIoc_subset_uIcc hx⟩
              calc ‖fderiv ℝ Φ (J u (t, x)) (J v (t, x))‖
                  ≤ ‖fderiv ℝ Φ (J u (t, x))‖ * ‖J v (t, x)‖ :=
                    ContinuousLinearMap.le_opNorm _ _
                _ ≤ M₀ * (C * ‖v‖) :=
                    mul_le_mul (hM₀.2 _ hmem) (hJ_bound v (t, x)) (norm_nonneg _) hM₀.1
        _ = |b| * M₀ * C * ‖v‖ := by rw [sub_zero]; ring
    calc ‖∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b, fderiv ℝ Φ (J u (t, x)) (J v (t, x))‖
        ≤ (|b| * M₀ * C * ‖v‖) * |T_end - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
            hinner_bd t (Set.uIoc_subset_uIcc ht)
      _ = |T_end| * |b| * M₀ * C * ‖v‖ := by rw [sub_zero]; ring)
  refine ⟨D, fun _ ↦ rfl, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  by_cases hvol : |T_end| * |b| * C = 0
  · refine Filter.Eventually.of_forall fun h ↦ ?_
    rcases mul_eq_zero.mp hvol with hTb | hC0
    · rcases mul_eq_zero.mp hTb with hT0 | hb0
      · simp [D, Dlin, abs_eq_zero.mp hT0, mul_nonneg hε.le (norm_nonneg h)]
      · simp [D, Dlin, abs_eq_zero.mp hb0, mul_nonneg hε.le (norm_nonneg h)]
    · have hJh : ∀ p, J h p = 0 := fun p ↦ by
        have := hJ_bound h p; rw [hC0, zero_mul] at this
        exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
      have hdiff0 : (∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b, Φ (J (u + h) (t, x))) -
          (∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b, Φ (J u (t, x))) - D h = 0 := by
        simp [D, Dlin, hJ_add, hJh]
      rw [hdiff0, norm_zero]
      exact mul_nonneg hε.le (norm_nonneg h)
  have hvol_pos : 0 < |T_end| * |b| * C :=
    lt_of_le_of_ne (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hC) (Ne.symm hvol)
  have hC_pos : 0 < C := by
    by_contra hle; push Not at hle
    exact hvol (by simp [le_antisymm hle hC])
  let ε' : ℝ := ε / (|T_end| * |b| * C)
  have hε' : 0 < ε' := div_pos hε hvol_pos
  let S : Set F := J u '' K
  have hS : IsCompact S := hK.image (hJ_cont u)
  have hδ_exists : ∃ δ > 0, ∀ z ∈ S, ∀ w : F, ‖w‖ < δ →
      ‖fderiv ℝ Φ (z + w) - fderiv ℝ Φ z‖ ≤ ε' := by
    have hcover : ∀ z : F, ∃ r > 0, ∀ y : F, dist y z < 2 * r →
        ‖fderiv ℝ Φ y - fderiv ℝ Φ z‖ < ε' / 2 := fun z ↦ by
      obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hΦ'_cont.continuousAt (ε' / 2)
        (half_pos hε')
      exact ⟨r / 2, half_pos hr, fun y hy ↦ by
        have hy' : dist y z < r := by linarith
        simpa [dist_eq_norm] using hball hy'⟩
    choose r hr_pos hr_bound using hcover
    obtain ⟨t, _, ht_cov⟩ := hS.elim_nhds_subcover (fun z ↦ Metric.ball z (r z))
      (fun z _ ↦ Metric.ball_mem_nhds z (hr_pos z))
    have hS_nonempty : S.Nonempty :=
      ⟨J u (0, 0), (0, 0), ⟨Set.left_mem_uIcc, Set.left_mem_uIcc⟩, rfl⟩
    have ht_nonempty : t.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty; subst hempty
      obtain ⟨z, hz⟩ := hS_nonempty
      have := ht_cov hz; simp at this
    let δ : ℝ := t.inf' ht_nonempty r
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff ht_nonempty).mpr fun z _ ↦ hr_pos z
    refine ⟨δ, hδ_pos, fun z hz w hw ↦ ?_⟩
    obtain ⟨z₀, hz₀t, hz_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hz)
    have hδ_le : δ ≤ r z₀ := Finset.inf'_le r hz₀t
    have hdist1 : dist z z₀ < 2 * r z₀ := by
      have : dist z z₀ < r z₀ := Metric.mem_ball.mp hz_ball
      linarith [hr_pos z₀]
    have hdist2 : dist (z + w) z₀ < 2 * r z₀ := by
      calc dist (z + w) z₀ ≤ dist (z + w) z + dist z z₀ := dist_triangle _ _ _
        _ = ‖w‖ + dist z z₀ := by rw [dist_eq_norm, add_sub_cancel_left]
        _ < δ + r z₀ := add_lt_add hw (Metric.mem_ball.mp hz_ball)
        _ ≤ 2 * r z₀ := by linarith
    calc ‖fderiv ℝ Φ (z + w) - fderiv ℝ Φ z‖
        = ‖(fderiv ℝ Φ (z + w) - fderiv ℝ Φ z₀) - (fderiv ℝ Φ z - fderiv ℝ Φ z₀)‖ := by
          congr 1; abel
      _ ≤ ‖fderiv ℝ Φ (z + w) - fderiv ℝ Φ z₀‖ + ‖fderiv ℝ Φ z - fderiv ℝ Φ z₀‖ :=
          norm_sub_le _ _
      _ ≤ ε' / 2 + ε' / 2 := add_le_add (hr_bound z₀ (z + w) hdist2).le (hr_bound z₀ z hdist1).le
      _ = ε' := add_halves ε'
  obtain ⟨δ, hδ_pos, hδ⟩ := hδ_exists
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ / C, div_pos hδ_pos hC_pos, fun h hh ↦ ?_⟩
  have hh_norm : ‖h‖ < δ / C := by simpa [dist_zero_right] using hh
  have hrem : ∀ p ∈ K,
      ‖Φ (J (u + h) p) - Φ (J u p) - fderiv ℝ Φ (J u p) (J h p)‖ ≤ ε' * C * ‖h‖ := fun p hp ↦ by
    let g : ℝ → ℝ := fun θ ↦ Φ (J u p + θ • J h p) - θ * fderiv ℝ Φ (J u p) (J h p)
    have hg_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt g ((fderiv ℝ Φ (J u p + θ • J h p) - fderiv ℝ Φ (J u p)) (J h p)) θ := by
      intro θ _
      have hpath : HasDerivAt (fun s : ℝ ↦ J u p + s • J h p) (J h p) θ := by
        simpa using (hasDerivAt_const θ (J u p)).fun_add ((hasDerivAt_id θ).smul_const (J h p))
      have hcomp : HasDerivAt (fun s : ℝ ↦ Φ (J u p + s • J h p))
          (fderiv ℝ Φ (J u p + θ • J h p) (J h p)) θ :=
        ((hΦ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt θ hpath
      have hlin : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ Φ (J u p) (J h p))
          (fderiv ℝ Φ (J u p) (J h p)) θ := by
        simpa using (hasDerivAt_id θ).mul_const (fderiv ℝ Φ (J u p) (J h p))
      simpa [g] using hcomp.fun_sub hlin
    have hg_bound : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        ‖(fderiv ℝ Φ (J u p + θ • J h p) - fderiv ℝ Φ (J u p)) (J h p)‖ ≤ ε' * (C * ‖h‖) := by
      intro θ hθ
      have hθw : ‖θ • J h p‖ < δ := by
        rw [norm_smul, Real.norm_of_nonneg hθ.1]
        calc θ * ‖J h p‖ ≤ 1 * ‖J h p‖ := mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg _)
          _ = ‖J h p‖ := one_mul _
          _ ≤ C * ‖h‖ := hJ_bound h p
          _ < C * (δ / C) := mul_lt_mul_of_pos_left hh_norm hC_pos
          _ = δ := mul_div_cancel₀ δ hC_pos.ne'
      have hdf := hδ (J u p) ⟨p, hp, rfl⟩ (θ • J h p) hθw
      calc ‖(fderiv ℝ Φ (J u p + θ • J h p) - fderiv ℝ Φ (J u p)) (J h p)‖
          ≤ ‖fderiv ℝ Φ (J u p + θ • J h p) - fderiv ℝ Φ (J u p)‖ * ‖J h p‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ε' * (C * ‖h‖) := mul_le_mul hdf (hJ_bound h p) (norm_nonneg _) hε'.le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (s := Set.Icc 0 1) (C := ε' * (C * ‖h‖))
      (fun θ hθ ↦ (hg_deriv θ hθ).hasDerivWithinAt) hg_bound (convex_Icc 0 1)
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    have heq : g 1 - g 0 = Φ (J (u + h) p) - Φ (J u p) - fderiv ℝ Φ (J u p) (J h p) := by
      simp [g, hJ_add]; ring
    rw [heq] at hmvt
    simpa [mul_assoc] using hmvt
  have hΦ_cont_w : ∀ w : W, Continuous (fun p : ℝ × ℝ ↦ Φ (J w p)) := fun w ↦
    hΦ.continuous.comp (hJ_cont w)
  have hΦ_outer : ∀ w : W, Continuous (fun t ↦ ∫ x in (0 : ℝ)..b, Φ (J w (t, x))) := fun w ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hΦ_cont_w w) 0 b
  have houter_diff : IntervalIntegrable
      (fun t ↦ (∫ x in (0 : ℝ)..b, Φ (J (u + h) (t, x))) -
        (∫ x in (0 : ℝ)..b, Φ (J u (t, x)))) volume 0 T_end :=
    ((hΦ_outer (u + h)).sub (hΦ_outer u)).intervalIntegrable 0 T_end
  have hsub_eq : (∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b, Φ (J (u + h) (t, x))) -
      (∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b, Φ (J u (t, x))) - D h =
      ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b,
        (Φ (J (u + h) (t, x)) - Φ (J u (t, x)) - fderiv ℝ Φ (J u (t, x)) (J h (t, x))) := by
    change (∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b, Φ (J (u + h) (t, x))) -
      (∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b, Φ (J u (t, x))) -
      (∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b, fderiv ℝ Φ (J u (t, x)) (J h (t, x))) = _
    rw [← intervalIntegral.integral_sub ((hΦ_outer (u + h)).intervalIntegrable 0 T_end)
          ((hΦ_outer u).intervalIntegrable 0 T_end),
        ← intervalIntegral.integral_sub houter_diff ((hD_int_outer h).intervalIntegrable 0 T_end)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hi1 : IntervalIntegrable (fun x ↦ Φ (J (u + h) (t, x))) volume 0 b :=
      ((hΦ_cont_w (u + h)).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 b
    have hi2 : IntervalIntegrable (fun x ↦ Φ (J u (t, x))) volume 0 b :=
      ((hΦ_cont_w u).comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 b
    have hi3 : IntervalIntegrable (fun x ↦ fderiv ℝ Φ (J u (t, x)) (J h (t, x))) volume 0 b :=
      (hD_int_inner h t).intervalIntegrable 0 b
    have hi12 : IntervalIntegrable
        (fun x ↦ Φ (J (u + h) (t, x)) - Φ (J u (t, x))) volume 0 b := hi1.sub hi2
    rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_sub hi12 hi3]
  rw [hsub_eq]
  have hinner_bd : ∀ t ∈ Set.uIcc 0 T_end,
      ‖∫ x in (0 : ℝ)..b,
        (Φ (J (u + h) (t, x)) - Φ (J u (t, x)) - fderiv ℝ Φ (J u (t, x)) (J h (t, x)))‖ ≤
        (ε' * C * ‖h‖) * |b| := fun t ht ↦ by
    simpa [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := b)
      (C := ε' * C * ‖h‖) fun x hx ↦ hrem (t, x) ⟨ht, Set.uIoc_subset_uIcc hx⟩
  calc ‖∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b,
          (Φ (J (u + h) (t, x)) - Φ (J u (t, x)) - fderiv ℝ Φ (J u (t, x)) (J h (t, x)))‖
      ≤ ((ε' * C * ‖h‖) * |b|) * |T_end - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
          hinner_bd t (Set.uIoc_subset_uIcc ht)
    _ = ε' * (|T_end| * |b| * C) * ‖h‖ := by rw [sub_zero]; ring
    _ = ε * ‖h‖ := by simp only [ε', div_mul_cancel₀ _ hvol_pos.ne']

private noncomputable def periodicBump1D {T : ℝ} (hT : 0 < T) (x₀ : ℝ) {r : ℝ}
    (hr : 0 < r) (hrT : r < T / 2) : CircleC1 T ℝ :=
  let η : ContDiffBump (0 : ℝ) :=
    { rIn := Real.sin (Real.pi * r / (2 * T)) ^ 2
      rOut := Real.sin (Real.pi * r / T) ^ 2
      rIn_pos := by
        have h1 : 0 < Real.pi * r / (2 * T) := div_pos (mul_pos Real.pi_pos hr) (by linarith)
        have h2 : Real.pi * r / (2 * T) < Real.pi := by
          have : r / (2 * T) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          calc Real.pi * r / (2 * T) = Real.pi * (r / (2 * T)) := by ring
            _ < Real.pi * 1 := mul_lt_mul_of_pos_left this Real.pi_pos
            _ = Real.pi := mul_one _
        exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi h1 h2)
      rIn_lt_rOut := by
        have h1 : 0 < Real.pi * r / (2 * T) := div_pos (mul_pos Real.pi_pos hr) (by linarith)
        have h2 : Real.pi * r / (2 * T) < Real.pi * r / T :=
          div_lt_div_of_pos_left (mul_pos Real.pi_pos hr) hT (by linarith)
        have h3 : Real.pi * r / T < Real.pi / 2 := by
          have : r / T < 1 / 2 := (div_lt_iff₀ hT).mpr (by linarith)
          calc Real.pi * r / T = Real.pi * (r / T) := by ring
            _ < Real.pi * (1 / 2) := mul_lt_mul_of_pos_left this Real.pi_pos
            _ = Real.pi / 2 := by ring
        have hsin_lt : Real.sin (Real.pi * r / (2 * T)) < Real.sin (Real.pi * r / T) :=
          Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
            ⟨by linarith [Real.pi_pos], h3.le⟩ h2
        have hsin_pos : 0 < Real.sin (Real.pi * r / (2 * T)) :=
          Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)
        nlinarith }
  { toFun := fun x ↦ η (Real.sin (Real.pi * (x - x₀) / T) ^ 2)
    contDiff := η.contDiff.comp
      ((Real.contDiff_sin.comp
        ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const T)).pow 2)
    periodic := fun x ↦ by
      have harg : Real.pi * (x + T - x₀) / T = Real.pi * (x - x₀) / T + Real.pi := by
        field_simp [hT.ne']; ring
      rw [harg, Real.sin_add_pi, neg_sq] }

private lemma periodicBump1D_nonneg {T : ℝ} (hT : 0 < T) (x₀ : ℝ) {r : ℝ}
    (hr : 0 < r) (hrT : r < T / 2) (x : ℝ) : 0 ≤ periodicBump1D hT x₀ hr hrT x :=
  ContDiffBump.nonneg _

private lemma periodicBump1D_self {T : ℝ} (hT : 0 < T) (x₀ : ℝ) {r : ℝ}
    (hr : 0 < r) (hrT : r < T / 2) : periodicBump1D hT x₀ hr hrT x₀ = 1 := by
  simp only [periodicBump1D, CircleC1.coe_mk, sub_self, mul_zero, zero_div, Real.sin_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  exact ContDiffBump.one_of_mem_closedBall _
    (Metric.mem_closedBall_self (le_of_lt (ContDiffBump.rIn_pos _)))

private lemma periodicBump1D_eq_zero_of_dist {T : ℝ} (hT : 0 < T) {x₀ x : ℝ}
    (hx₀ : x₀ ∈ Set.Icc 0 T) (hx : x ∈ Set.Icc 0 T) {r : ℝ} (hr : 0 < r) (hrT : r < T / 2)
    (hfar : r ≤ |x - x₀| ∧ |x - x₀| ≤ T - r) :
    periodicBump1D hT x₀ hr hrT x = 0 := by
  apply ContDiffBump.zero_of_le_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
  have habs_sin : |Real.sin (Real.pi * (x - x₀) / T)| = Real.sin (Real.pi * |x - x₀| / T) := by
    have h1 : 0 ≤ Real.pi * |x - x₀| / T :=
      div_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg _)) hT.le
    have h2 : Real.pi * |x - x₀| / T ≤ Real.pi := by
      have : |x - x₀| ≤ T := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hx₀.1, hx₀.2]
      calc Real.pi * |x - x₀| / T ≤ Real.pi * T / T :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this Real.pi_pos.le) hT.le
        _ = Real.pi := mul_div_cancel_right₀ Real.pi hT.ne'
    have hpos := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
    rcases le_total 0 (x - x₀) with hge | hle
    · rw [abs_of_nonneg hge] at hpos ⊢
      exact abs_of_nonneg hpos
    · have hneg : |x - x₀| = -(x - x₀) := abs_of_nonpos hle
      rw [hneg] at hpos ⊢
      have heq : Real.pi * (x - x₀) / T = -(Real.pi * -(x - x₀) / T) := by ring
      rw [heq, Real.sin_neg, abs_neg, abs_of_nonneg hpos]
  have hge_sin : Real.sin (Real.pi * r / T) ≤ Real.sin (Real.pi * |x - x₀| / T) := by
    have hr_half : Real.pi * r / T ≤ Real.pi / 2 := by
      have : r / T < 1 / 2 := (div_lt_iff₀ hT).mpr (by linarith)
      calc Real.pi * r / T = Real.pi * (r / T) := by ring
        _ ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left this.le Real.pi_pos.le
        _ = Real.pi / 2 := by ring
    by_cases hmid : |x - x₀| ≤ T / 2
    · exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos, div_pos (mul_pos Real.pi_pos hr) hT], hr_half⟩
        ⟨by linarith [Real.pi_pos,
              div_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg (x - x₀))) hT.le],
         by have : |x - x₀| / T ≤ 1 / 2 := (div_le_iff₀ hT).mpr (by linarith)
            calc Real.pi * |x - x₀| / T = Real.pi * (|x - x₀| / T) := by ring
              _ ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left this Real.pi_pos.le
              _ = Real.pi / 2 := by ring⟩
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfar.1 Real.pi_pos.le) hT.le)
    · push Not at hmid
      have hsym : Real.sin (Real.pi * |x - x₀| / T) = Real.sin (Real.pi * (T - |x - x₀|) / T) := by
        have harg : Real.pi * (T - |x - x₀|) / T = Real.pi - Real.pi * |x - x₀| / T := by
          field_simp [hT.ne']
        rw [harg, Real.sin_pi_sub]
      rw [hsym]
      exact Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos, div_pos (mul_pos Real.pi_pos hr) hT], hr_half⟩
        ⟨by linarith [Real.pi_pos,
            div_nonneg (mul_nonneg Real.pi_pos.le (by linarith [hfar.2] : 0 ≤ T - |x - x₀|)) hT.le],
         by have : (T - |x - x₀|) / T ≤ 1 / 2 := (div_le_iff₀ hT).mpr (by linarith)
            calc Real.pi * (T - |x - x₀|) / T = Real.pi * ((T - |x - x₀|) / T) := by ring
              _ ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left this Real.pi_pos.le
              _ = Real.pi / 2 := by ring⟩
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith [hfar.2]) Real.pi_pos.le) hT.le)
  have hsq : Real.sin (Real.pi * r / T) ^ 2 ≤ |Real.sin (Real.pi * (x - x₀) / T)| ^ 2 := by
    rw [habs_sin]
    have hsin_r_nonneg : 0 ≤ Real.sin (Real.pi * r / T) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (mul_nonneg Real.pi_pos.le hr.le) hT.le)
        (by have : r / T < 1 / 2 := (div_lt_iff₀ hT).mpr (by linarith)
            calc Real.pi * r / T = Real.pi * (r / T) := by ring
              _ ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left this.le Real.pi_pos.le
              _ ≤ Real.pi := by linarith [Real.pi_pos])
    nlinarith
  simpa [sq_abs] using hsq

/-- Fundamental lemma of the calculus of variations on `TorusC1 b₀ b₁ E`: if
`F : ℝ × ℝ → (E →L[ℝ] ℝ)` is continuous and bi-periodic of periods `(b₀, b₁)` and
`∫₀^{T_end} ∫₀^{b₁} F(t, x)(v(t, x)) dx dt = 0` for all `v : TorusC1 b₀ b₁ E` (with
`T_end = ±b₀`), then `F(t, x) = 0` for all `(t, x) ∈ ℝ × ℝ`. -/
theorem eq_zero_of_torusIntegral_eq_zero {b₀ b₁ T_end : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (0 < b₀)] [Fact (0 < b₁)]
    (hT_eq : T_end = b₀ ∨ T_end = -b₀)
    {F : ℝ × ℝ → (E →L[ℝ] ℝ)} (hF_cont : Continuous F)
    (hF_per₁ : ∀ t x, F (t + b₀, x) = F (t, x))
    (hF_per₂ : ∀ t x, F (t, x + b₁) = F (t, x))
    (hzero : ∀ v : TorusC1 b₀ b₁ E,
      ∫ t in (0 : ℝ)..T_end, ∫ x in (0 : ℝ)..b₁, F (t, x) (v (t, x)) = 0) :
    ∀ t x : ℝ, F (t, x) = 0 := by
  have hb₀ : 0 < b₀ := Fact.out
  have hb₁ : 0 < b₁ := Fact.out
  have hzero_pos : ∀ v : TorusC1 b₀ b₁ E,
      ∫ t in (0 : ℝ)..b₀, ∫ x in (0 : ℝ)..b₁, F (t, x) (v (t, x)) = 0 := by
    intro v
    rcases hT_eq with rfl | rfl
    · exact hzero v
    · have hneg := hzero v
      have hper_t : Function.Periodic (fun t ↦ ∫ x in (0 : ℝ)..b₁, F (t, x) (v (t, x))) b₀ := by
        intro t
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [hF_per₁ t x, v.periodic_fst_apply t x]
      have hshift := hper_t.intervalIntegral_add_eq (-b₀) 0
      simp only [neg_add_cancel, zero_add] at hshift
      rw [intervalIntegral.integral_symm (-b₀) 0] at hneg
      have h0 : ∫ t in (-b₀)..0, ∫ x in (0 : ℝ)..b₁, F (t, x) (v (t, x)) = 0 := by linarith
      rw [← hshift, h0]
  by_contra hne
  push Not at hne
  obtain ⟨t₀, x₀, hFt₀⟩ := hne
  have hex_w : ∃ w : E, 0 < F (t₀, x₀) w := by
    by_contra hall
    push Not at hall
    apply hFt₀
    ext w
    have h1 := hall w
    have h2 := hall (-w)
    rw [map_neg (F (t₀, x₀)) w] at h2
    simp only [zero_apply]
    linarith
  obtain ⟨w, hw_pos⟩ := hex_w
  let G : ℝ × ℝ → ℝ := fun p ↦ F (p.1 + (t₀ - b₀ / 2), p.2 + (x₀ - b₁ / 2)) w
  have hG_cont : Continuous G :=
    ((ContinuousLinearMap.apply ℝ ℝ w).continuous.comp hF_cont).comp
      ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const))
  have hG_mid : 0 < G (b₀ / 2, b₁ / 2) := by
    have : (b₀ / 2 + (t₀ - b₀ / 2), b₁ / 2 + (x₀ - b₁ / 2)) = (t₀, x₀) :=
      Prod.ext (by ring) (by ring)
    simpa [G, this] using hw_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hG_cont.continuousAt (G (b₀ / 2, b₁ / 2) / 2)
    (half_pos hG_mid)
  let r : ℝ := min (min (b₀ / 4) (b₁ / 4)) (δ / 2)
  have hr_pos : 0 < r := lt_min (lt_min (by linarith) (by linarith)) (half_pos hδ_pos)
  have hr₀ : r < b₀ / 2 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hr₁ : r < b₁ / 2 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hrδ : r < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  let φ₁ := periodicBump1D hb₀ (b₀ / 2) hr_pos hr₀
  let φ₂ := periodicBump1D hb₁ (b₁ / 2) hr_pos hr₁
  let v_shift : TorusC1 b₀ b₁ E :=
    { toFun := fun p ↦ (φ₁ p.1 * φ₂ p.2) • w
      contDiff := ((φ₁.contDiff.comp contDiff_fst).mul (φ₂.contDiff.comp contDiff_snd)).smul
        contDiff_const
      periodic_fst := fun t x ↦ by rw [φ₁.periodic_apply t]
      periodic_snd := fun t x ↦ by rw [φ₂.periodic_apply x] }
  let v : TorusC1 b₀ b₁ E := TorusC1.translateLIE (-(t₀ - b₀ / 2)) (-(x₀ - b₁ / 2)) v_shift
  have hval_zero : ∫ t in (0 : ℝ)..b₀, ∫ x in (0 : ℝ)..b₁, (φ₁ t * φ₂ x) * G (t, x) = 0 := by
    have h0 := hzero_pos v
    have hper₁ : ∀ t x, F (t, x) (v (t, x)) = F (t + b₀, x) (v (t + b₀, x)) := fun t x ↦ by
      rw [hF_per₁ t x, v.periodic_fst_apply t x]
    have hper₂ : ∀ t x, F (t, x) (v (t, x)) = F (t, x + b₁) (v (t, x + b₁)) := fun t x ↦ by
      rw [hF_per₂ t x, v.periodic_snd_apply t x]
    have htr := torus_integral_translate_eq (T₀ := b₀) (b := b₁) (T_end := b₀) (Or.inl rfl)
      (g := fun p ↦ F p (v p)) (fun t x ↦ (hper₁ t x).symm) (fun t x ↦ (hper₂ t x).symm)
      (t₀ - b₀ / 2) (x₀ - b₁ / 2)
    rw [h0] at htr
    have heq : ∀ t x, F (t + (t₀ - b₀ / 2), x + (x₀ - b₁ / 2))
        (v (t + (t₀ - b₀ / 2), x + (x₀ - b₁ / 2))) = (φ₁ t * φ₂ x) * G (t, x) := fun t x ↦ by
      have hv_eq : v (t + (t₀ - b₀ / 2), x + (x₀ - b₁ / 2)) = (φ₁ t * φ₂ x) • w := by
        simp only [v, v_shift, TorusC1.translateLIE_apply]
        change (φ₁ (t + (t₀ - b₀ / 2) + -(t₀ - b₀ / 2)) *
          φ₂ (x + (x₀ - b₁ / 2) + -(x₀ - b₁ / 2))) • w = (φ₁ t * φ₂ x) • w
        have ht_eq : t + (t₀ - b₀ / 2) + -(t₀ - b₀ / 2) = t := by ring
        have hx_eq : x + (x₀ - b₁ / 2) + -(x₀ - b₁ / 2) = x := by ring
        rw [ht_eq, hx_eq]
      rw [hv_eq, map_smul, smul_eq_mul]
    simp_rw [heq] at htr
    exact htr
  have hnonneg : ∀ t ∈ Set.Icc 0 b₀, ∀ x ∈ Set.Icc 0 b₁, 0 ≤ (φ₁ t * φ₂ x) * G (t, x) := by
    intro t ht x hx
    by_cases hnear : |t - b₀ / 2| < r ∧ |x - b₁ / 2| < r
    · have hdist : dist (t, x) (b₀ / 2, b₁ / 2) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (hnear.1.trans hrδ) (hnear.2.trans hrδ)
      have hG_pos : 0 < G (t, x) := by
        have hd := hδ hdist; rw [Real.dist_eq, abs_lt] at hd; linarith [hd.1]
      exact mul_nonneg (mul_nonneg (periodicBump1D_nonneg hb₀ _ hr_pos hr₀ t)
        (periodicBump1D_nonneg hb₁ _ hr_pos hr₁ x)) hG_pos.le
    · push Not at hnear
      by_cases ht_far : r ≤ |t - b₀ / 2|
      · have hfar_t : r ≤ |t - b₀ / 2| ∧ |t - b₀ / 2| ≤ b₀ - r :=
          ⟨ht_far, by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hr₀]⟩
        have hφ₁0 : φ₁ t = 0 :=
          periodicBump1D_eq_zero_of_dist hb₀ ⟨by linarith, by linarith⟩ ht hr_pos hr₀ hfar_t
        rw [hφ₁0]; norm_num
      · push Not at ht_far
        have hfar_x : r ≤ |x - b₁ / 2| ∧ |x - b₁ / 2| ≤ b₁ - r :=
          ⟨hnear ht_far, by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hr₁]⟩
        have hφ₂0 : φ₂ x = 0 :=
          periodicBump1D_eq_zero_of_dist hb₁ ⟨by linarith, by linarith⟩ hx hr_pos hr₁ hfar_x
        rw [hφ₂0]; norm_num
  let I : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..b₁, (φ₁ t * φ₂ x) * G (t, x)
  have hI_cont : Continuous I :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((φ₁.continuous.comp continuous_fst).mul (φ₂.continuous.comp continuous_snd)).mul hG_cont)
      0 b₁
  have hI_nonneg : ∀ t ∈ Set.Icc 0 b₀, 0 ≤ I t := fun t ht ↦
    intervalIntegral.integral_nonneg hb₁.le fun x hx ↦ hnonneg t ht x hx
  have hI_mid_pos : 0 < I (b₀ / 2) := by
    have hcont_x : Continuous (fun x ↦ (φ₁ (b₀ / 2) * φ₂ x) * G (b₀ / 2, x)) :=
      (continuous_const.mul φ₂.continuous).mul
        (hG_cont.comp (continuous_const.prodMk continuous_id))
    refine intervalIntegral.integral_pos hb₁ hcont_x.continuousOn
      (fun x hx ↦ hnonneg (b₀ / 2) ⟨by linarith, by linarith⟩ x (Set.Ioc_subset_Icc_self hx))
      ⟨b₁ / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [periodicBump1D_self hb₀ _ hr_pos hr₀, periodicBump1D_self hb₁ _ hr_pos hr₁]
    simpa using hG_mid
  have hdouble_pos : 0 < ∫ t in (0 : ℝ)..b₀, I t :=
    intervalIntegral.integral_pos hb₀ hI_cont.continuousOn
      (fun t ht ↦ hI_nonneg t (Set.Ioc_subset_Icc_self ht))
      ⟨b₀ / 2, ⟨by linarith, by linarith⟩, hI_mid_pos⟩
  exact hdouble_pos.ne' hval_zero

end TorusCalculusEngines

end Papers.arxiv_2308_05082
