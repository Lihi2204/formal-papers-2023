module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikun Bai, Ivan Medri, Rocio Diaz Martin,
   Rana Muhammad Shahroz Khan, Soheil Kolouri, "Linear Optimal Partial Transport Embedding",
   arXiv:2302.03232 (v5), https://arxiv.org/abs/2302.03232. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03232.DiscreteLOPT
public import Papers.arxiv_2302_03232.DynamicOPT
public import PaperLib.MeasureTheory.OptimalTransport.DynamicUnbalancedTransport
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.MapInterpolation

/-!
# Discrete OPT and LOPT Interpolating Curves

This module formalizes Section 3.5 (`\label{sec: interpolation}`) of Y. Bai, I. Medri,
R. Diaz Martin, R. M. S. Khan, and S. Kolouri, *Linear Optimal Partial Transport Embedding*,
`arXiv:2302.03232v5` (`arxiv.tex`), proved under standard Lean axioms:

1. **OPT interpolating curve**: `optInterpolatingCurve_isFiniteMeasure`,
   `optInterpolatingCurve_real_univ`, `continuousOn_optInterpolatingCurve`, dynamic
   action-plus-source optimality `isContinuityEquationWithSignedSource_optInterpolatingCurve`,
   and equivalence with the general dynamic OPT curve `optInterpolatingCurve_eq_optDynamicCurve`.
2. **LOPT interpolating curve**: `loptInterpolatingCurve_eq_sum_univ`,
   `loptInterpolatingCurve_real_univ`, barycentric endpoints
   `loptInterpolatingCurve_barycentric_zero` and `loptInterpolatingCurve_barycentric_one`,
   finiteness `loptInterpolatingCurve_isFiniteMeasure`, and narrow continuity
   `continuousOn_loptInterpolatingCurve`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_03232

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal NNReal Topology

/-! ### 1. OPT and LOPT interpolating curves (Section 3.5) -/

/-- For any weights and support points, `optInterpolatingCurve xᵢ pᵢ xⱼ γⱼ t` is a finite Borel
measure. -/
theorem optInterpolatingCurve_isFiniteMeasure {d Nᵢ Nⱼ : ℕ}
    (xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)) (pᵢ : Fin Nᵢ → ℝ)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) (γⱼ : Fin Nᵢ → Fin Nⱼ → ℝ) (t : ℝ) :
    IsFiniteMeasure (optInterpolatingCurve xᵢ pᵢ xⱼ γⱼ t) := by
  rw [optInterpolatingCurve_def]; exact ⟨by
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact ENNReal.add_lt_top.2 ⟨measure_lt_top _ univ,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ univ)⟩⟩

/-- Total real mass `(optInterpolatingCurve xᵢ pᵢ xⱼ γⱼ t).real univ` along `t ∈ [0, 1]`. -/
theorem optInterpolatingCurve_real_univ {d Nᵢ Nⱼ : ℕ}
    (xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)) {pᵢ : Fin Nᵢ → ℝ}
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin Nᵢ → Fin Nⱼ → ℝ} (hγ : IsDiscreteSubCoupling pᵢ pⱼ γⱼ)
    {t : ℝ} (ht1 : t ≤ 1) :
    (optInterpolatingCurve xᵢ pᵢ xⱼ γⱼ t).real Set.univ =
      (1 - t) * (∑ n, pᵢ n) + t * (∑ n, optBarycentricWeight γⱼ n) := by
  let q := optBarycentricWeight γⱼ
  have hq : ∀ n, 0 ≤ q n := optBarycentricWeight_nonneg hγ.nonneg
  have hsub : ∀ n, 0 ≤ pᵢ n - q n := fun n ↦ sub_nonneg.mpr (optBarycentricWeight_le hγ n)
  rw [optInterpolatingCurve_def, MeasureTheory.measureReal_def, add_apply, smul_apply,
    smul_eq_mul, MeasureTheory.finiteProbMeasure_apply _ q MeasurableSet.univ,
    MeasureTheory.finiteProbMeasure_apply _ _ MeasurableSet.univ]
  simp only [indicator_univ, Pi.one_apply, mul_one]
  have h1 : 0 ≤ ∑ n, q n := Finset.sum_nonneg fun n _ ↦ hq n
  have h2 : 0 ≤ (1 - t) * ∑ n, (pᵢ n - q n) :=
    mul_nonneg (sub_nonneg.mpr ht1) (Finset.sum_nonneg fun n _ ↦ hsub n)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hq n),
    ← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hsub n), ← ENNReal.ofReal_mul (sub_nonneg.mpr ht1),
    ← ENNReal.ofReal_add h1 h2, ENNReal.toReal_ofReal (add_nonneg h1 h2), Finset.sum_sub_distrib]
  ring

/-- Narrow continuity on `[0, 1]` of the OPT interpolating curve `optInterpolatingCurve`. -/
theorem continuousOn_optInterpolatingCurve {d Nᵢ Nⱼ : ℕ}
    (xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)) {pᵢ : Fin Nᵢ → ℝ}
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin Nᵢ → Fin Nⱼ → ℝ} (hγ : IsDiscreteSubCoupling pᵢ pⱼ γⱼ) :
    ContinuousOn (show ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin d)) from fun t ↦
        ⟨optInterpolatingCurve xᵢ pᵢ xⱼ γⱼ t,
          optInterpolatingCurve_isFiniteMeasure xᵢ pᵢ xⱼ γⱼ t⟩) (Icc 0 1) := by
  let q := optBarycentricWeight γⱼ
  have hq : ∀ n, 0 ≤ q n := optBarycentricWeight_nonneg hγ.nonneg
  have hsub : ∀ n, 0 ≤ pᵢ n - q n := fun n ↦ sub_nonneg.mpr (optBarycentricWeight_le hγ n)
  intro t₀ _
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_
  change Filter.Tendsto (fun t ↦ ∫ x, f x ∂optInterpolatingCurve xᵢ pᵢ xⱼ γⱼ t)
    (𝓝[Icc 0 1] t₀) (𝓝 (∫ x, f x ∂optInterpolatingCurve xᵢ pᵢ xⱼ γⱼ t₀))
  have hrew (t : ℝ) : ∫ x, f x ∂(optInterpolatingCurve xᵢ pᵢ xⱼ γⱼ t) =
      (∑ n : Fin Nᵢ, q n * f ((1 - t) • xᵢ n + t • optBarycentricPoint xᵢ xⱼ γⱼ n)) +
        max (1 - t) 0 * ∑ n : Fin Nᵢ, (pᵢ n - q n) * f (xᵢ n) := by
    have : IsFiniteMeasure (ENNReal.ofReal (1 - t) •
        MeasureTheory.finiteProbMeasure xᵢ (fun n ↦ pᵢ n - q n)) :=
      ⟨by simp [ENNReal.mul_lt_top, ENNReal.ofReal_lt_top]⟩
    rw [optInterpolatingCurve_def, integral_add_measure (f.integrable _) (f.integrable _),
      integral_smul_measure, ENNReal.toReal_ofReal',
      MeasureTheory.integral_finiteProbMeasure _ hq,
      MeasureTheory.integral_finiteProbMeasure _ hsub]
    simp only [smul_eq_mul]
  simp_rw [hrew]
  refine Continuous.continuousAt (Continuous.add ?_ ?_) |>.tendsto.mono_left nhdsWithin_le_nhds
  · have hc (n : Fin Nᵢ) : Continuous fun t : ℝ ↦
        q n * f ((1 - t) • xᵢ n + t • optBarycentricPoint xᵢ xⱼ γⱼ n) :=
      continuous_const.mul (f.continuous.comp
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)))
    exact Finset.induction_on (Finset.univ : Finset (Fin Nᵢ))
      (by simpa using continuous_const) fun n s hns hs ↦ by
        simp_rw [Finset.sum_insert hns]; exact (hc n).add hs
  · exact ((continuous_const.sub continuous_id).max continuous_const).mul continuous_const

private lemma optInterpolating_noncrossing {d Nᵢ Nⱼ : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)} (hxᵢ : Function.Injective xᵢ)
    {pᵢ : Fin Nᵢ → ℝ} (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin Nᵢ → Fin Nⱼ → ℝ} (hγⱼ : IsDiscreteSubCoupling pᵢ pⱼ γⱼ)
    (hopt : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam)
      (MeasureTheory.discreteCouplingMeasure xᵢ xⱼ γⱼ)
      (MeasureTheory.finiteProbMeasure xᵢ pᵢ) (MeasureTheory.finiteProbMeasure xⱼ pⱼ))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {n m : Fin Nᵢ}
    (hqn : 0 < optBarycentricWeight γⱼ n) (hne : optBarycentricPoint xᵢ xⱼ γⱼ n ≠ xᵢ n)
    (hqm : optBarycentricWeight γⱼ m < pᵢ m) :
    xᵢ m ≠ (1 - t) • xᵢ n + t • discretePointMap xᵢ (optBarycentricPoint xᵢ xⱼ γⱼ) (xᵢ n) := by
  classical
  intro hpt
  let q := optBarycentricWeight γⱼ
  let xhat := optBarycentricPoint xᵢ xⱼ γⱼ
  have hq : ∀ k, 0 ≤ q k := optBarycentricWeight_nonneg hγⱼ.nonneg
  have hmn : m ≠ n := fun hmn_eq ↦ by
    rw [hmn_eq] at hpt
    have h1 : xᵢ n = (1 - t) • xᵢ n + t • xhat n := by
      simpa [discretePointMap_apply_of_injective hxᵢ] using hpt
    have hsub_t : t • (xhat n - xᵢ n) = 0 := by
      calc t • (xhat n - xᵢ n) = ((1 - t) • xᵢ n + t • xhat n) - xᵢ n := by module
        _ = 0 := sub_eq_zero.mpr h1.symm
    rcases smul_eq_zero.1 hsub_t with ht0 | hdiff0
    · exact ht.1.ne' ht0
    · exact hne (sub_eq_zero.mp hdiff0)
  let eps : ℝ := min (q n) (pᵢ m - q m)
  have heps : 0 < eps := lt_min hqn (sub_pos.mpr hqm)
  let γ' : Fin Nᵢ → Fin Nᵢ → ℝ := fun a b ↦
    if a = n ∧ b = n then q n - eps else if a = m ∧ b = n then eps else discreteDiagPlan q a b
  have hcol : ∀ b : Fin Nᵢ, ∑ a : Fin Nᵢ, γ' a b = q b := fun b ↦ by
    by_cases hbn : b = n
    · subst hbn
      rw [Finset.sum_eq_add b m hmn.symm (fun a _ ⟨ha1, ha2⟩ ↦ by
        simp [γ', ha1, ha2, discreteDiagPlan_of_ne _ ha1])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [γ', and_self, ↓reduceIte, hmn, false_and]; ring
    · rw [Finset.sum_eq_single b (fun a _ ha ↦ by
        simp [γ', hbn, discreteDiagPlan_of_ne _ ha]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [γ', hbn, discreteDiagPlan_self]
  have hγ' : IsDiscreteSubCoupling pᵢ q γ' := by
    refine isDiscreteSubCoupling_iff.mpr ⟨fun a b ↦ ?_, fun a ↦ ?_, fun b ↦ (hcol b).le⟩
    · dsimp only [γ']; split_ifs
      · exact sub_nonneg.mpr (min_le_left _ _)
      · exact heps.le
      · exact discreteDiagPlan_nonneg hq a b
    · by_cases han : a = n
      · subst han
        rw [Finset.sum_eq_single a (fun b _ hb ↦ by
            simp [γ', hb, discreteDiagPlan_of_ne _ hb.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [γ', and_self, ↓reduceIte]
        exact (sub_le_self _ heps.le).trans (optBarycentricWeight_le hγⱼ a)
      · by_cases ham : a = m
        · subst ham
          rw [Finset.sum_eq_add a n hmn (fun b _ ⟨hb1, hb2⟩ ↦ by
            simp [γ', han, hb2, discreteDiagPlan_of_ne _ hb1.symm])
            (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp only [γ', han, false_and, ↓reduceIte, true_and, and_true, discreteDiagPlan_self]
          linarith [min_le_right (q n) (pᵢ a - q a)]
        · rw [Finset.sum_eq_single a (fun b _ hb ↦ by
            simp [γ', han, ham, discreteDiagPlan_of_ne _ hb.symm])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp only [γ', han, ham, false_and, ↓reduceIte, discreteDiagPlan_self]
          exact optBarycentricWeight_le hγⱼ a
  have hmin_opt := (isOptimalSubCoupling_discreteCouplingMeasure_iff hlam xᵢ pᵢ xⱼ pⱼ hγⱼ).mp hopt
  have hdiag_le := discreteOPTPlanCost_diag_barycentric_le lam xᵢ xⱼ hγⱼ hmin_opt hγ'
  have hdiag_dsc := isDiscreteSubCoupling_discreteDiagPlan
    fun k ↦ ⟨hq k, optBarycentricWeight_le hγⱼ k⟩
  rw [discreteOPTPlanCost_of_nonneg lam xᵢ hdiag_dsc.left_nonneg xhat hq hdiag_dsc.nonneg,
    discreteOPTPlanCost_of_nonneg lam xᵢ hdiag_dsc.left_nonneg xhat hq hγ'.nonneg] at hdiag_le
  have hsum_eq : (∑ a : Fin Nᵢ, ∑ b : Fin Nᵢ, discreteDiagPlan q a b) =
      ∑ a : Fin Nᵢ, ∑ b : Fin Nᵢ, γ' a b := by
    rw [Finset.sum_comm]; nth_rw 2 [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [sum_discreteDiagPlan_left, hcol b]
  have hcost_diff : (∑ a : Fin Nᵢ, ∑ b : Fin Nᵢ, ‖xᵢ a - xhat b‖ ^ 2 * γ' a b) -
      (∑ a : Fin Nᵢ, ∑ b : Fin Nᵢ, ‖xᵢ a - xhat b‖ ^ 2 * discreteDiagPlan q a b) =
        eps * (‖xᵢ m - xhat n‖ ^ 2 - ‖xᵢ n - xhat n‖ ^ 2) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_add n m hmn.symm (fun a _ ⟨ha1, ha2⟩ ↦ by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_eq_zero fun b _ ↦ by simp [γ', ha1, ha2])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    have ht_n : (∑ b : Fin Nᵢ, ‖xᵢ n - xhat b‖ ^ 2 * γ' n b) -
        (∑ b : Fin Nᵢ, ‖xᵢ n - xhat b‖ ^ 2 * discreteDiagPlan q n b) =
        -(eps * ‖xᵢ n - xhat n‖ ^ 2) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single n
        (fun b _ hb ↦ by simp [γ', hmn.symm, hb]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [γ', discreteDiagPlan_self]; ring
    have ht_m : (∑ b : Fin Nᵢ, ‖xᵢ m - xhat b‖ ^ 2 * γ' m b) -
        (∑ b : Fin Nᵢ, ‖xᵢ m - xhat b‖ ^ 2 * discreteDiagPlan q m b) =
        eps * ‖xᵢ m - xhat n‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single n
        (fun b _ hb ↦ by simp [γ', hmn, hb]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [γ', hmn, discreteDiagPlan_of_ne _ hmn]; ring
    rw [ht_n, ht_m]; ring
  have hgeom : xᵢ m - xhat n = (1 - t) • (xᵢ n - xhat n) := by
    have h1 : xᵢ m = (1 - t) • xᵢ n + t • xhat n := by
      simpa [discretePointMap_apply_of_injective hxᵢ] using hpt
    rw [h1]; module
  have hnorm_lt : ‖xᵢ m - xhat n‖ ^ 2 < ‖xᵢ n - xhat n‖ ^ 2 := by
    rw [hgeom, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsq_pos : 0 < ‖xᵢ n - xhat n‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hne (sub_eq_zero.mp h0).symm)
    have hlt1 : (1 - t) ^ 2 < 1 := by nlinarith [ht.1, ht.2]
    nlinarith
  rw [hsum_eq] at hdiag_le; linarith [mul_neg_of_pos_of_neg heps (sub_neg.mpr hnorm_lt)]

/-- **Section 3.5 dynamic optimality of `optInterpolatingCurve`**: when `0 ≤ lam`, `xᵢ` is
injective, and `γʲ` is an optimal discrete sub-coupling for `OPT_λ(μⁱ, μʲ)`, the curve
`optInterpolatingCurve xᵢ pᵢ xⱼ γʲ` solves `IsContinuityEquationWithSignedSource` on `(0, 1)`
between `μⁱ` and `μ̂ʲ` and attains the minimum dynamic action-plus-source cost
`ENNReal.ofReal (optCost lam μⁱ μ̂ʲ)`. -/
theorem isContinuityEquationWithSignedSource_optInterpolatingCurve {d Nᵢ Nⱼ : ℕ} {lam : ℝ}
    (hlam : 0 ≤ lam) {xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)} (hxᵢ : Function.Injective xᵢ)
    {pᵢ : Fin Nᵢ → ℝ} (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin Nᵢ → Fin Nⱼ → ℝ} (hγⱼ : IsDiscreteSubCoupling pᵢ pⱼ γⱼ)
    (hopt : MeasureTheory.IsOptimalSubCoupling sqDistCost (ENNReal.ofReal lam)
      (MeasureTheory.discreteCouplingMeasure xᵢ xⱼ γⱼ)
      (MeasureTheory.finiteProbMeasure xᵢ pᵢ) (MeasureTheory.finiteProbMeasure xⱼ pⱼ)) :
    let q := optBarycentricWeight γⱼ
    let μᵢ := MeasureTheory.finiteProbMeasure xᵢ pᵢ
    let μhatⱼ := optBarycentricMeasure xᵢ xⱼ γⱼ
    let νres := MeasureTheory.finiteProbMeasure xᵢ (fun n ↦ pᵢ n - q n)
    let curve : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin d)) := fun t ↦
      ⟨optInterpolatingCurve xᵢ pᵢ xⱼ γⱼ t, optInterpolatingCurve_isFiniteMeasure xᵢ pᵢ xⱼ γⱼ t⟩
    ∃ v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      (curve 0 : Measure (EuclideanSpace ℝ (Fin d))) = μᵢ ∧
      (curve 1 : Measure (EuclideanSpace ℝ (Fin d))) = μhatⱼ ∧
      ContinuousOn curve (Icc 0 1) ∧
      MeasureTheory.IsContinuityEquationWithSignedSource
        (fun t ↦ (curve t : Measure (EuclideanSpace ℝ (Fin d)))) v (fun _ ↦ -νres.toSignedMeasure)
        0 1 ∧
      IsLeast {A : ℝ≥0∞ | ∃ (η : ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin d)))
          (w : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
          (ζ : ℝ → SignedMeasure (EuclideanSpace ℝ (Fin d))),
          MeasureTheory.IsContinuityEquationWithSignedSource
            (fun t ↦ (η t : Measure (EuclideanSpace ℝ (Fin d)))) w ζ 0 1 ∧
            ContinuousOn η (Icc 0 1) ∧
            (η 0 : Measure (EuclideanSpace ℝ (Fin d))) = μᵢ ∧
            (η 1 : Measure (EuclideanSpace ℝ (Fin d))) = μhatⱼ ∧
            (∫⁻ t in Ioo 0 1, ∫⁻ y, ‖w t y‖ₑ ^ (2 : ℝ)
                ∂(η t : Measure (EuclideanSpace ℝ (Fin d)))) +
              ENNReal.ofReal lam * ∫⁻ t in Ioo 0 1, (ζ t).totalVariation Set.univ = A}
        (ENNReal.ofReal (optCost lam μᵢ μhatⱼ)) ∧
      (∫⁻ t in Ioo 0 1, ∫⁻ y, ‖v t y‖ₑ ^ (2 : ℝ)
          ∂(curve t : Measure (EuclideanSpace ℝ (Fin d)))) +
        ENNReal.ofReal lam * ∫⁻ _ in Ioo (0 : ℝ) 1,
            (-νres.toSignedMeasure).totalVariation Set.univ =
          ENNReal.ofReal (optCost lam μᵢ μhatⱼ) := by
  classical
  intro q μᵢ μhatⱼ νres curve
  let xhat := optBarycentricPoint xᵢ xⱼ γⱼ
  let T := discretePointMap xᵢ xhat
  have hq : ∀ n, 0 ≤ q n := optBarycentricWeight_nonneg hγⱼ.nonneg
  have hsub : ∀ n, 0 ≤ pᵢ n - q n := fun n ↦ sub_nonneg.mpr (optBarycentricWeight_le hγⱼ n)
  have hopt_hat :=
    isOptimalSubCoupling_graphPlan_discretePointMap_optBarycentric hlam hxᵢ xⱼ hγⱼ hopt
  have hTm : Measurable T := measurable_discretePointMap _ _
  have hsnd_T : (TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure xᵢ q)).snd = μhatⱼ := by
    rw [TauCeti.snd_graphPlan hTm.aemeasurable, MeasureTheory.map_finiteProbMeasure xᵢ _ hTm,
      show μhatⱼ = optBarycentricMeasure xᵢ xⱼ γⱼ from rfl, optBarycentricMeasure_def]
    congr 1; funext n; exact discretePointMap_apply_of_injective hxᵢ _ n
  have : IsFiniteMeasure μhatⱼ := by dsimp [μhatⱼ]; rw [optBarycentricMeasure_def]; infer_instance
  have hopt_bal : TauCeti.IsOptimalCoupling sqDistCost
      (TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure xᵢ q))
      (MeasureTheory.finiteProbMeasure xᵢ q) μhatⱼ := by
    have hbal := hopt_hat.1.isOptimalCoupling ENNReal.ofReal_ne_top
    rwa [TauCeti.fst_graphPlan hTm.aemeasurable, hsnd_T] at hbal
  have hcost_eq : (sqDistCost (d := d)) = fun z ↦ edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal := by
    ext z; simpa using sqDistCost_eq_edist_rpow_two z
  have hfin_bal : TauCeti.wassersteinEDist 2 (MeasureTheory.finiteProbMeasure xᵢ q) μhatⱼ ≠ ∞ := by
    have hlt := hopt_hat.1.lintegral_lt_top ENNReal.ofReal_ne_top
    have htwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [hopt_bal.lintegral_eq, hcost_eq,
      ← TauCeti.wassersteinEDist_rpow_eq_transportCost continuous_edist.measurable two_ne_zero
        ENNReal.ofNat_ne_top] at hlt
    exact fun htop ↦ hlt.ne (by rw [htop, htwo]; norm_num)
  obtain ⟨v₀, hce₀, hv₀, hact₀⟩ :=
    TauCeti.exists_isContinuityEquation_map_smul_add_smul_of_isOptimalCoupling
      (MeasureTheory.finiteProbMeasure xᵢ q) hTm ENNReal.one_lt_two ENNReal.ofNat_ne_top
      (hcost_eq ▸ hopt_bal) hfin_bal
  let E_act : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    ⋃ n ∈ Finset.univ.filter (fun n ↦ 0 < q n ∧ xhat n ≠ xᵢ n),
      {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 = (1 - p.1) • xᵢ n + p.1 • T (xᵢ n)}
  have hE_act : MeasurableSet E_act :=
    Finset.measurableSet_biUnion _ fun _ _ ↦ (measurable_fst measurableSet_Ioo).inter
      (measurableSet_eq_fun measurable_snd
        ((((continuous_const.sub continuous_fst).smul continuous_const).add
          (continuous_fst.smul continuous_const)).measurable))
  let v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun t y ↦ if (t, y) ∈ E_act then v₀ t y else 0
  have hv_meas : Measurable (uncurry v) :=
    Measurable.ite hE_act hce₀.measurable_velocity measurable_const
  have hmap (t : ℝ) : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ (1 - t) • x + t • T x :=
    (measurable_id.const_smul (1 - t)).add (hTm.const_smul t)
  have hcurve_trans : (fun t : ℝ ↦ MeasureTheory.finiteProbMeasure
      (fun n ↦ (1 - t) • xᵢ n + t • xhat n) q) =
      fun t ↦ (MeasureTheory.finiteProbMeasure xᵢ q).map (fun x ↦ (1 - t) • x + t • T x) := by
    funext t; rw [MeasureTheory.map_finiteProbMeasure xᵢ q (hmap t)]
    congr 1; funext n; simp only [Function.comp_apply, T, discretePointMap_apply_of_injective hxᵢ]
  have hnoncross : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ m : Fin Nᵢ, q m < pᵢ m → (t, xᵢ m) ∉ E_act := by
    intro t ht m hqm hmem
    simp only [E_act, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
      at hmem
    obtain ⟨n, ⟨hqn, hne⟩, _, hpt⟩ := hmem
    exact optInterpolating_noncrossing hlam hxᵢ xⱼ hγⱼ hopt ht hqn hne hqm hpt
  have hae_pos : ∀ᵐ x ∂MeasureTheory.finiteProbMeasure xᵢ q, ∃ n : Fin Nᵢ, 0 < q n ∧ x = xᵢ n := by
    rw [ae_iff, MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    by_cases hqn : 0 < q n
    · exact mul_eq_zero.2 (Or.inr (indicator_of_notMem (by simpa using ⟨n, hqn, rfl⟩) _))
    · simp [ENNReal.ofReal_of_nonpos (not_lt.mp hqn)]
  have hae_v : ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → v₀ t =ᵐ[(MeasureTheory.finiteProbMeasure xᵢ q).map
      (fun x ↦ (1 - t) • x + t • T x)] v t := by
    filter_upwards [hv₀] with t ht hmem
    have hae_x : ∀ᵐ x ∂MeasureTheory.finiteProbMeasure xᵢ q,
        v₀ t ((1 - t) • x + t • T x) = v t ((1 - t) • x + t • T x) := by
      filter_upwards [ht hmem, hae_pos] with x hx0 ⟨n, hqn, hxn⟩
      subst hxn
      by_cases hmemE : (t, (1 - t) • xᵢ n + t • T (xᵢ n)) ∈ E_act
      · simp [v, hmemE]
      · have heqn : xhat n = xᵢ n := by
          by_contra hne
          exact hmemE (by simp only [E_act, mem_iUnion, Finset.mem_filter, Finset.mem_univ,
            true_and, mem_ofPred_eq]; exact ⟨n, ⟨hqn, hne⟩, hmem, rfl⟩)
        have hTx : T (xᵢ n) = xᵢ n := by
          dsimp only [T]; rw [discretePointMap_apply_of_injective hxᵢ, heqn]
        rw [hTx] at hmemE hx0 ⊢
        simp only [v, hmemE, ↓reduceIte, hx0, sub_self]
    exact ae_map_iff (hmap t).aemeasurable
      (measurableSet_eq_fun (hce₀.measurable_velocity.comp measurable_prodMk_left)
        (hv_meas.comp measurable_prodMk_left)) |>.2 hae_x
  have hce₀' : TauCeti.IsContinuityEquation (fun t ↦
      MeasureTheory.finiteProbMeasure (fun n ↦ (1 - t) • xᵢ n + t • xhat n) q) v 0 1 := by
    rw [hcurve_trans]; exact hce₀.congr hv_meas hae_v
  have haff : MeasureTheory.IsContinuityEquationWithSignedSource
      (fun t ↦ ENNReal.ofReal (1 - t) • νres + ENNReal.ofReal t • 0) v
      (fun _ ↦ (0 : Measure (EuclideanSpace ℝ (Fin d))).toSignedMeasure - νres.toSignedMeasure)
      0 1 := by
    refine MeasureTheory.isContinuityEquationWithSignedSource_affine νres 0 hv_meas ?_
    refine Filter.Eventually.of_forall fun t ht ↦ ⟨?_, ?_⟩
    · rw [Filter.EventuallyEq, ae_iff,
        MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hqm : q m < pᵢ m
      · simp [v, hnoncross t ht m hqm]
      · simp [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (not_lt.mp hqm))]
    · rw [Filter.EventuallyEq, ae_zero]; exact Filter.eventually_bot
  have hce_signed : MeasureTheory.IsContinuityEquationWithSignedSource
      (fun t ↦ (curve t : Measure (EuclideanSpace ℝ (Fin d)))) v
      (fun _ ↦ -νres.toSignedMeasure) 0 1 := by
    have hadd := ((MeasureTheory.isContinuityEquationWithSignedSource_zero_iff).mpr hce₀').add haff
    convert hadd using 1
    · funext t; simp [curve, optInterpolatingCurve_def, νres, q, xhat]
    · funext t; simp [Measure.toSignedMeasure_zero]
  have hcont : ContinuousOn curve (Icc 0 1) := continuousOn_optInterpolatingCurve xᵢ xⱼ hγⱼ
  have hj_neg : (-νres.toSignedMeasure).toJordanDecomposition =
      ⟨0, νres, Measure.MutuallySingular.zero_left⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  have htv_neg : (-νres.toSignedMeasure).totalVariation Set.univ = νres Set.univ := by
    simp [SignedMeasure.totalVariation, hj_neg]
  have hact_curve : (∫⁻ t in Ioo 0 1, ∫⁻ y, ‖v t y‖ₑ ^ (2 : ℝ)
      ∂(curve t : Measure (EuclideanSpace ℝ (Fin d)))) + ENNReal.ofReal lam *
      ∫⁻ _ in Ioo (0 : ℝ) 1, (-νres.toSignedMeasure).totalVariation Set.univ =
      ENNReal.ofReal (optCost lam μᵢ μhatⱼ) := by
    have hsplit_act : ∀ t ∈ Ioo (0 : ℝ) 1, (∫⁻ y, ‖v t y‖ₑ ^ (2 : ℝ)
        ∂(curve t : Measure (EuclideanSpace ℝ (Fin d)))) = ∫⁻ y, ‖v t y‖ₑ ^ (2 : ℝ)
        ∂((MeasureTheory.finiteProbMeasure xᵢ q).map (fun x ↦ (1 - t) • x + t • T x)) :=
      fun t ht ↦ by
        have hcurve_pt : (curve t : Measure (EuclideanSpace ℝ (Fin d))) =
            (MeasureTheory.finiteProbMeasure xᵢ q).map (fun x ↦ (1 - t) • x + t • T x) +
              ENNReal.ofReal (1 - t) • νres := by
          rw [show (curve t : Measure (EuclideanSpace ℝ (Fin d))) =
              optInterpolatingCurve xᵢ pᵢ xⱼ γⱼ t from rfl,
            optInterpolatingCurve_def, ← congrFun hcurve_trans t]
        have hzero : ∫⁻ y, ‖v t y‖ₑ ^ (2 : ℝ) ∂νres = 0 := by
          rw [MeasureTheory.lintegral_finiteProbMeasure]
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          by_cases hqm : q m < pᵢ m
          · simp [v, hnoncross t ht m hqm]
          · simp [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (not_lt.mp hqm))]
        rw [hcurve_pt, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, hzero, mul_zero,
          add_zero]
    have hact_kin : (∫⁻ t in Ioo 0 1, ∫⁻ y, ‖v t y‖ₑ ^ (2 : ℝ)
        ∂(curve t : Measure (EuclideanSpace ℝ (Fin d)))) =
        TauCeti.wassersteinEDist 2 (MeasureTheory.finiteProbMeasure xᵢ q) μhatⱼ ^ (2 : ℝ) := by
      have hset : (∫⁻ t in Ioo 0 1, ∫⁻ y, ‖v t y‖ₑ ^ (2 : ℝ)
          ∂(curve t : Measure (EuclideanSpace ℝ (Fin d)))) = ∫⁻ t in Ioo 0 1, ∫⁻ y,
            ‖v₀ t y‖ₑ ^ (2 : ℝ) ∂((MeasureTheory.finiteProbMeasure xᵢ q).map
              (fun x ↦ (1 - t) • x + t • T x)) := by
        refine setLIntegral_congr_fun_ae measurableSet_Ioo (hae_v.mono fun t ht hmem ↦ ?_)
        rw [hsplit_act t hmem]
        exact lintegral_congr_ae ((ht hmem).mono fun y hy ↦ by dsimp only; rw [← hy])
      rw [hset]; simpa using hact₀
    have htwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    have hbal_eq : TauCeti.wassersteinEDist 2 (MeasureTheory.finiteProbMeasure xᵢ q) μhatⱼ ^
        (2 : ℝ) = ∫⁻ z, sqDistCost z
          ∂(TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure xᵢ q)) := by
      rw [← htwo, TauCeti.wassersteinEDist_rpow_eq_transportCost continuous_edist.measurable
        two_ne_zero ENNReal.ofNat_ne_top, ← hcost_eq, hopt_bal.lintegral_eq]
    have hcost_univ : (∫⁻ z, sqDistCost z
        ∂(TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure xᵢ q))) +
        ENNReal.ofReal lam * νres Set.univ = ENNReal.ofReal (optCost lam μᵢ μhatⱼ) := by
      have hm_eq : (TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure xᵢ q)) Set.univ =
          (MeasureTheory.finiteProbMeasure xᵢ q) Set.univ := by
        rw [← Measure.fst_univ, TauCeti.fst_graphPlan hTm.aemeasurable]
      have huc := hopt_hat.1.cost_eq; rw [MeasureTheory.unbalancedPlanCost_def] at huc
      have hnu : νres Set.univ = μᵢ Set.univ -
          (TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure xᵢ q)) Set.univ := by
        rw [hm_eq]
        simp only [νres, μᵢ, MeasureTheory.finiteProbMeasure_apply _ _ MeasurableSet.univ,
          indicator_univ, Pi.one_apply, mul_one]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hsub n),
          ← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hγⱼ.left_nonneg n),
          ← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ hq n),
          ← ENNReal.ofReal_sub _ (Finset.sum_nonneg fun n _ ↦ hq n), Finset.sum_sub_distrib]
      have hmuhat : μhatⱼ Set.univ -
          (TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure xᵢ q)) Set.univ = 0 := by
        rw [← Measure.snd_univ, hsnd_T, tsub_self]
      rw [ofReal_optCost lam μᵢ μhatⱼ, ← huc]
      change _ = (∫⁻ z, sqDistCost z ∂TauCeti.graphPlan T
          (MeasureTheory.finiteProbMeasure xᵢ q)) + ENNReal.ofReal lam *
        ((μᵢ Set.univ - (TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure xᵢ q)) univ) +
          (μhatⱼ Set.univ - (TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure xᵢ q)) univ))
      rw [hmuhat, add_zero, ← hnu]
    rw [hact_kin, hbal_eq, htv_neg, setLIntegral_const, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_one, mul_one]; exact hcost_univ
  refine ⟨v, optInterpolatingCurve_zero xᵢ xⱼ hγⱼ, optInterpolatingCurve_one xᵢ pᵢ xⱼ γⱼ, hcont,
    hce_signed, ⟨⟨curve, v, fun _ ↦ -νres.toSignedMeasure, hce_signed, hcont,
      optInterpolatingCurve_zero xᵢ xⱼ hγⱼ, optInterpolatingCurve_one xᵢ pᵢ xⱼ γⱼ,
      hact_curve⟩, ?_⟩, hact_curve⟩
  rintro A ⟨η, w, ζ, hce_η, hcont_η, hη0, hη1, rfl⟩
  let lamNN : ℝ≥0 := ⟨lam, hlam⟩
  have hlow := hce_η.unbalancedTransportCost_rpow_le_totalVariation hcont_η one_le_two lamNN
  have hcost2 : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      edist z.1 z.2 ^ (2 : ℝ)) = sqDistCost := funext fun z ↦ (sqDistCost_eq_edist_rpow_two z).symm
  rw [hη0, hη1, hcost2, show (lamNN : ℝ≥0∞) = ENNReal.ofReal lam from
      (ENNReal.ofReal_eq_coe_nnreal hlam).symm, ← ofReal_optCost lam μᵢ μhatⱼ] at hlow
  exact hlow

/-- When `xᵢ` is injective and `γⱼ` is a discrete sub-coupling, `optInterpolatingCurve xᵢ pᵢ xⱼ γⱼ`
coincides pointwise in `t` with the three-part dynamic OPT interpolating curve `optDynamicCurve`
between `finiteProbMeasure xᵢ pᵢ` and `optBarycentricMeasure xᵢ xⱼ γⱼ` along the barycentric
graph plan. -/
theorem optInterpolatingCurve_eq_optDynamicCurve {d Nᵢ Nⱼ : ℕ}
    {xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)} (hxᵢ : Function.Injective xᵢ)
    {pᵢ : Fin Nᵢ → ℝ} (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {pⱼ : Fin Nⱼ → ℝ}
    {γⱼ : Fin Nᵢ → Fin Nⱼ → ℝ} (hγ : IsDiscreteSubCoupling pᵢ pⱼ γⱼ) (t : ℝ) :
    optInterpolatingCurve xᵢ pᵢ xⱼ γⱼ t =
      optDynamicCurve (MeasureTheory.finiteProbMeasure xᵢ pᵢ)
        (optBarycentricMeasure xᵢ xⱼ γⱼ)
        (TauCeti.graphPlan (discretePointMap xᵢ (optBarycentricPoint xᵢ xⱼ γⱼ))
          (MeasureTheory.finiteProbMeasure xᵢ (optBarycentricWeight γⱼ)))
        (discretePointMap xᵢ (optBarycentricPoint xᵢ xⱼ γⱼ)) t := by
  let q := optBarycentricWeight γⱼ
  let xhat := optBarycentricPoint xᵢ xⱼ γⱼ
  let T := discretePointMap xᵢ xhat
  have hTm : Measurable T := measurable_discretePointMap xᵢ xhat
  have hfst : (TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure xᵢ q)).fst =
      MeasureTheory.finiteProbMeasure xᵢ q :=
    TauCeti.fst_graphPlan hTm.aemeasurable
  have hsnd : (TauCeti.graphPlan T (MeasureTheory.finiteProbMeasure xᵢ q)).snd =
      optBarycentricMeasure xᵢ xⱼ γⱼ := by
    rw [TauCeti.snd_graphPlan hTm.aemeasurable, MeasureTheory.map_finiteProbMeasure xᵢ q hTm,
      optBarycentricMeasure_def]
    congr 1; funext n; exact discretePointMap_apply_of_injective hxᵢ xhat n
  have hsub_meas : MeasureTheory.finiteProbMeasure xᵢ pᵢ -
      MeasureTheory.finiteProbMeasure xᵢ q =
      MeasureTheory.finiteProbMeasure xᵢ (fun n ↦ pᵢ n - q n) := by
    have hsum : MeasureTheory.finiteProbMeasure xᵢ q +
        MeasureTheory.finiteProbMeasure xᵢ (fun n ↦ pᵢ n - q n) =
        MeasureTheory.finiteProbMeasure xᵢ pᵢ := by
      simp only [MeasureTheory.finiteProbMeasure_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← add_smul, ← ENNReal.ofReal_add (optBarycentricWeight_nonneg hγ.nonneg n)
        (sub_nonneg.mpr (optBarycentricWeight_le hγ n)), add_sub_cancel]
    ext s hs
    have hle : MeasureTheory.finiteProbMeasure xᵢ q ≤ MeasureTheory.finiteProbMeasure xᵢ pᵢ := by
      rw [← hsum]
      exact Measure.le_add_right le_rfl
    rw [Measure.sub_apply hs hle, ← hsum]
    change (MeasureTheory.finiteProbMeasure xᵢ q s +
        MeasureTheory.finiteProbMeasure xᵢ (fun n ↦ pᵢ n - q n) s) -
      MeasureTheory.finiteProbMeasure xᵢ q s = _
    exact ENNReal.add_sub_cancel_left (measure_ne_top _ s)
  rw [optDynamicCurve_def, hfst, hsnd, Measure.sub_self, smul_zero, add_zero, hsub_meas,
    MeasureTheory.map_finiteProbMeasure xᵢ q (measurable_interpMap hTm t),
    optInterpolatingCurve_def]
  congr 2
  funext n
  simp only [Function.comp_apply, interpMap_apply, T, discretePointMap_apply_of_injective hxᵢ]
  rfl

/-- Linear total mass interpolation for Definition 3.8 (`loptInterpolatingCurve`) on `t ∈ [0, 1]`.
-/
theorem loptInterpolatingCurve_eq_sum_univ {d N₀ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    (qᵢ qⱼ : Fin N₀ → ℝ) (t : ℝ) :
    loptInterpolatingCurve x₀ uᵢ uⱼ qᵢ qⱼ t =
      (∑ k : Fin N₀, ENNReal.ofReal (min (qᵢ k) (qⱼ k)) •
          Measure.dirac (x₀ k + lotGeodesicVec uᵢ uⱼ t k)) +
        ENNReal.ofReal (1 - t) • (∑ k : Fin N₀,
          ENNReal.ofReal (qᵢ k - min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + uᵢ k)) +
        ENNReal.ofReal t • (∑ k : Fin N₀,
          ENNReal.ofReal (qⱼ k - min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + uⱼ k)) := by
  have hT : (∑ k ∈ loptTransportSet qᵢ qⱼ, ENNReal.ofReal (min (qᵢ k) (qⱼ k)) •
        Measure.dirac (x₀ k + lotGeodesicVec uᵢ uⱼ t k)) =
      ∑ k, ENNReal.ofReal (min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + lotGeodesicVec uᵢ uⱼ t k) :=
    Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
      rw [mem_loptTransportSet, not_lt] at hk; rw [ENNReal.ofReal_of_nonpos hk, zero_smul]
  have hD : (∑ k ∈ loptDestroySet qᵢ qⱼ,
        ENNReal.ofReal (qᵢ k - min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + uᵢ k)) =
      ∑ k, ENNReal.ofReal (qᵢ k - min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + uᵢ k) :=
    Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
      rw [mem_loptDestroySet, not_lt] at hk
      rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hk), zero_smul]
  have hC : (∑ k ∈ loptCreateSet qᵢ qⱼ,
        ENNReal.ofReal (qⱼ k - min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + uⱼ k)) =
      ∑ k, ENNReal.ofReal (qⱼ k - min (qᵢ k) (qⱼ k)) • Measure.dirac (x₀ k + uⱼ k) :=
    Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
      rw [mem_loptCreateSet, not_lt] at hk
      rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hk), zero_smul]
  rw [loptInterpolatingCurve_def, hT, hD, hC]

/-- Real total mass `(loptInterpolatingCurve x₀ uᵢ uⱼ qᵢ qⱼ t).real Set.univ` along `t ∈ [0, 1]`.
-/
theorem loptInterpolatingCurve_real_univ {d N₀ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    {qᵢ qⱼ : Fin N₀ → ℝ} (hqᵢ : ∀ k, 0 ≤ qᵢ k) (hqⱼ : ∀ k, 0 ≤ qⱼ k)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (loptInterpolatingCurve x₀ uᵢ uⱼ qᵢ qⱼ t).real Set.univ =
      (1 - t) * (∑ k, qᵢ k) + t * (∑ k, qⱼ k) := by
  have h1 : 0 ≤ ∑ k, min (qᵢ k) (qⱼ k) := Finset.sum_nonneg fun k _ ↦ le_min (hqᵢ k) (hqⱼ k)
  have h2 : 0 ≤ (1 - t) * ∑ k : Fin N₀, (qᵢ k - min (qᵢ k) (qⱼ k)) :=
    mul_nonneg (sub_nonneg.mpr ht1) (Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (min_le_left _ _))
  have h3 : 0 ≤ t * ∑ k : Fin N₀, (qⱼ k - min (qᵢ k) (qⱼ k)) :=
    mul_nonneg ht0 (Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (min_le_right _ _))
  rw [loptInterpolatingCurve_eq_sum_univ x₀ uᵢ uⱼ qᵢ qⱼ t, MeasureTheory.measureReal_def,
    add_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply, mem_univ,
    indicator_of_mem, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ le_min (hqᵢ k) (hqⱼ k)),
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ sub_nonneg.mpr (min_le_left _ _)),
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ sub_nonneg.mpr (min_le_right _ _)),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr ht1), ← ENNReal.ofReal_mul ht0,
    ← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3,
    ENNReal.toReal_ofReal (add_nonneg (add_nonneg h1 h2) h3)]
  simp only [Finset.sum_sub_distrib]; ring

/-- At `t = 0`, the discrete LOPT interpolating curve built from barycentric velocities and
weights of nonnegative plans `γᵢ, γⱼ` recovers `optBarycentricMeasure x₀ xᵢ γᵢ`. -/
theorem loptInterpolatingCurve_barycentric_zero {d N₀ Nᵢ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    (xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)) {γᵢ : Fin N₀ → Fin Nᵢ → ℝ}
    (hγᵢ : ∀ n m, 0 ≤ γᵢ n m)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {γⱼ : Fin N₀ → Fin Nⱼ → ℝ}
    (hγⱼ : ∀ n m, 0 ≤ γⱼ n m) :
    loptInterpolatingCurve x₀ (discreteLOPTVelocity x₀ xᵢ γᵢ) (discreteLOPTVelocity x₀ xⱼ γⱼ)
        (optBarycentricWeight γᵢ) (optBarycentricWeight γⱼ) 0 =
      optBarycentricMeasure x₀ xᵢ γᵢ := by
  rw [loptInterpolatingCurve_zero x₀ _ _ (optBarycentricWeight_nonneg hγᵢ)
    (optBarycentricWeight_nonneg hγⱼ), optBarycentricMeasure_def]
  congr 1; funext k; simp [discreteLOPTVelocity_apply]

/-- At `t = 1`, the discrete LOPT interpolating curve built from barycentric velocities and
weights of nonnegative plans `γᵢ, γⱼ` recovers `optBarycentricMeasure x₀ xⱼ γⱼ`. -/
theorem loptInterpolatingCurve_barycentric_one {d N₀ Nᵢ Nⱼ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    (xᵢ : Fin Nᵢ → EuclideanSpace ℝ (Fin d)) {γᵢ : Fin N₀ → Fin Nᵢ → ℝ}
    (hγᵢ : ∀ n m, 0 ≤ γᵢ n m)
    (xⱼ : Fin Nⱼ → EuclideanSpace ℝ (Fin d)) {γⱼ : Fin N₀ → Fin Nⱼ → ℝ}
    (hγⱼ : ∀ n m, 0 ≤ γⱼ n m) :
    loptInterpolatingCurve x₀ (discreteLOPTVelocity x₀ xᵢ γᵢ) (discreteLOPTVelocity x₀ xⱼ γⱼ)
        (optBarycentricWeight γᵢ) (optBarycentricWeight γⱼ) 1 =
      optBarycentricMeasure x₀ xⱼ γⱼ := by
  rw [loptInterpolatingCurve_one x₀ _ _ (optBarycentricWeight_nonneg hγᵢ)
    (optBarycentricWeight_nonneg hγⱼ), optBarycentricMeasure_def]
  congr 1; funext k; simp [discreteLOPTVelocity_apply]

/-- For any weights, velocities, and time `t`, `loptInterpolatingCurve x₀ uᵢ uⱼ qᵢ qⱼ t` is a
finite Borel measure. -/
theorem loptInterpolatingCurve_isFiniteMeasure {d N₀ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    (qᵢ qⱼ : Fin N₀ → ℝ) (t : ℝ) :
    IsFiniteMeasure (loptInterpolatingCurve x₀ uᵢ uⱼ qᵢ qⱼ t) := by
  rw [loptInterpolatingCurve_def]
  refine ⟨?_⟩
  simp only [add_apply, smul_apply, sum_apply, smul_eq_mul]
  refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨?_, ?_⟩, ?_⟩
  · exact ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (measure_lt_top _ univ)
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 fun _ _ ↦
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ univ))
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 fun _ _ ↦
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ univ))

/-- Narrow continuity on `[0, 1]` of the discrete LOPT interpolating curve
`loptInterpolatingCurve` in `FiniteMeasure (EuclideanSpace ℝ (Fin d))`. -/
theorem continuousOn_loptInterpolatingCurve {d N₀ : ℕ}
    (x₀ : Fin N₀ → EuclideanSpace ℝ (Fin d)) (uᵢ uⱼ : Fin N₀ → EuclideanSpace ℝ (Fin d))
    {qᵢ qⱼ : Fin N₀ → ℝ} (hqᵢ : ∀ k, 0 ≤ qᵢ k) (hqⱼ : ∀ k, 0 ≤ qⱼ k) :
    ContinuousOn (show ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin d)) from fun t ↦
        ⟨loptInterpolatingCurve x₀ uᵢ uⱼ qᵢ qⱼ t,
          loptInterpolatingCurve_isFiniteMeasure x₀ uᵢ uⱼ qᵢ qⱼ t⟩) (Icc 0 1) := by
  intro t₀ _
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun f ↦ ?_
  change Filter.Tendsto (fun t ↦ ∫ x, f x ∂loptInterpolatingCurve x₀ uᵢ uⱼ qᵢ qⱼ t)
    (𝓝[Icc 0 1] t₀) (𝓝 (∫ x, f x ∂loptInterpolatingCurve x₀ uᵢ uⱼ qᵢ qⱼ t₀))
  have hrew (t : ℝ) : ∫ x, f x ∂loptInterpolatingCurve x₀ uᵢ uⱼ qᵢ qⱼ t =
      (∑ k : Fin N₀, min (qᵢ k) (qⱼ k) * f (x₀ k + lotGeodesicVec uᵢ uⱼ t k)) +
        max (1 - t) 0 * ∑ k : Fin N₀, (qᵢ k - min (qᵢ k) (qⱼ k)) * f (x₀ k + uᵢ k) +
        max t 0 * ∑ k : Fin N₀, (qⱼ k - min (qᵢ k) (qⱼ k)) * f (x₀ k + uⱼ k) := by
    have h1 : (∑ k : Fin N₀, ENNReal.ofReal (min (qᵢ k) (qⱼ k)) •
        Measure.dirac (x₀ k + lotGeodesicVec uᵢ uⱼ t k)) =
        MeasureTheory.finiteProbMeasure (fun k ↦ x₀ k + lotGeodesicVec uᵢ uⱼ t k)
          (fun k ↦ min (qᵢ k) (qⱼ k)) := by simp [MeasureTheory.finiteProbMeasure_def]
    have h2 : (∑ k : Fin N₀, ENNReal.ofReal (qᵢ k - min (qᵢ k) (qⱼ k)) •
        Measure.dirac (x₀ k + uᵢ k)) =
        MeasureTheory.finiteProbMeasure (fun k ↦ x₀ k + uᵢ k)
          (fun k ↦ qᵢ k - min (qᵢ k) (qⱼ k)) := by simp [MeasureTheory.finiteProbMeasure_def]
    have h3 : (∑ k : Fin N₀, ENNReal.ofReal (qⱼ k - min (qᵢ k) (qⱼ k)) •
        Measure.dirac (x₀ k + uⱼ k)) =
        MeasureTheory.finiteProbMeasure (fun k ↦ x₀ k + uⱼ k)
          (fun k ↦ qⱼ k - min (qᵢ k) (qⱼ k)) := by simp [MeasureTheory.finiteProbMeasure_def]
    have hf1 : IsFiniteMeasure (ENNReal.ofReal (1 - t) •
        MeasureTheory.finiteProbMeasure (fun k ↦ x₀ k + uᵢ k)
          (fun k ↦ qᵢ k - min (qᵢ k) (qⱼ k))) :=
      ⟨by simp [ENNReal.mul_lt_top, ENNReal.ofReal_lt_top]⟩
    have hf2 : IsFiniteMeasure (ENNReal.ofReal t •
        MeasureTheory.finiteProbMeasure (fun k ↦ x₀ k + uⱼ k)
          (fun k ↦ qⱼ k - min (qᵢ k) (qⱼ k))) :=
      ⟨by simp [ENNReal.mul_lt_top, ENNReal.ofReal_lt_top]⟩
    rw [loptInterpolatingCurve_eq_sum_univ x₀ uᵢ uⱼ qᵢ qⱼ t, h1, h2, h3,
      integral_add_measure (f.integrable _) (f.integrable _),
      integral_add_measure (f.integrable _) (f.integrable _),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal',
      MeasureTheory.integral_finiteProbMeasure _ (fun k ↦ le_min (hqᵢ k) (hqⱼ k)),
      MeasureTheory.integral_finiteProbMeasure _ (fun k ↦ sub_nonneg.mpr (min_le_left _ _)),
      MeasureTheory.integral_finiteProbMeasure _ (fun k ↦ sub_nonneg.mpr (min_le_right _ _))]
    simp only [smul_eq_mul]
  simp_rw [hrew]
  refine Continuous.continuousAt (Continuous.add (Continuous.add ?_ ?_) ?_) |>.tendsto.mono_left
    nhdsWithin_le_nhds
  · have hc (k : Fin N₀) : Continuous fun t : ℝ ↦
        min (qᵢ k) (qⱼ k) * f (x₀ k + lotGeodesicVec uᵢ uⱼ t k) := by
      simp_rw [lotGeodesicVec_apply]
      exact continuous_const.mul (f.continuous.comp (continuous_const.add
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))))
    exact Finset.induction_on (Finset.univ : Finset (Fin N₀))
      (by simpa using continuous_const) fun k s hks hs ↦ by
        simp_rw [Finset.sum_insert hks]; exact (hc k).add hs
  · exact ((continuous_const.sub continuous_id).max continuous_const).mul continuous_const
  · exact (continuous_id.max continuous_const).mul continuous_const

end Papers.arxiv_2302_03232
