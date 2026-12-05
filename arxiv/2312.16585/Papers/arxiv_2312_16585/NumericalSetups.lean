module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ruo Li, Yixiao Lu, Yanli Wang,
"A highly efficient asymptotic preserving IMEX method for the quantum BGK equation",
arXiv:2312.16585 (v1), https://arxiv.org/abs/2312.16585v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_16585.NonlinearSystem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2312_16585.PolylogQuadrature

/-!
# Analytical Problem Setups, Bounds, and Equilibrium Normalization for Numerical Benchmarks

Formalization of the analytical initial data, parameter bounds, spatial averages, variable
Knudsen number, homogeneous source term, and fugacity-normalization solvability results from
Section 5 (`article_experiment.tex`) and Appendix B (`article_appendix.tex`) of Li, Lu, and Wang
(`arXiv:2312.16585v1`), proved under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2312_16585`:

* Periodic AP test (Section 5.1): `apTestDensity`, `apTestTemp`, `apTestVelocity`, `apTestInit`,
  `apTestDensity_mem_Icc`, `apTestTemp_mem_Icc`, `apTestDensity_pos`, `apTestTemp_pos`,
  `integral_apTestDensity_zero_one`, `integral_apTestTemp_zero_one`, `isPauliBounded_apTestInit`,
  `macroDensity_apTestInit_eq_polylog`, `existsUnique_apTestInit_fugacity_fermi`,
  `existsUnique_apTestInit_fugacity_bose`, `apTestInit_bose_subcritical_of_macroDensity`.
* Quantum Sod shock tube (Section 5.2): `sodInitDensity`, `sodInitTemp`, `sodInitVelocity`,
  `sodInitDensity_mem_Icc`, `sodInitDensity_pos`, `sodInitTemp_mem_Icc`, `sodInitTemp_pos`,
  `macroDensity_sodInit_two_dim_eq_log`, `existsUnique_sodInit_fugacity`,
  `existsUnique_sodInit_fugacity_paper_cases`.
* Mixing regime problem (Section 5.3): `mixInitDensity`, `mixInitTemp`, `mixInitVelocity`,
  `mixKnudsen`, `mixInitDensity_mem_Icc`, `mixInitDensity_pos`, `mixInitTemp_mem_Icc`,
  `mixInitTemp_pos`, `mixKnudsen_ge_of_nonneg`, `mixKnudsen_paper_ge`, `mixKnudsen_paper_pos`,
  `strictMono_mixKnudsen`, `strictMonoOn_mixKnudsen_Ici`.
* Homogeneous source and mixture Newton test (Appendix B): `newtonTestSource`,
  `newtonTestInit`, `newtonTestSource_pos`, `integrable_newtonTestSource`,
  `macroDensity_newtonTestSource`, `macroVelocity_newtonTestSource`,
  `macroInternalEnergy_newtonTestSource`, `newtonTestInit_nonneg`, `newtonTestInit_pos`,
  `newtonTestInit_pos_of_bose_critical`, `isPauliBounded_newtonTestInit`,
  `integrable_newtonTestInit`, `macroDensity_newtonTestInit_eq_polylog`,
  `macroDensity_newtonTestInit_zero_theta`, `integrable_smul_newtonTestInit`,
  `macroVelocity_newtonTestInit_eq_zero`, `existsUnique_newtonTestInit_fugacity_fermi`,
  `existsUnique_newtonTestInit_fugacity_bose`,
  `existsUnique_newtonTestInit_fugacity_paper_cases`, `SatisfiesHomogeneousSourceODE`,
  `satisfiesHomogeneousSourceODE_def`, `satisfiesHomogeneousSourceODE_iff`,
  `satisfiesHomogeneousSourceODE_const_zero_source`,
  `satisfiesHomogeneousSourceODE_exp_growth_classical`,
  `macroDensity_hasDerivAt_of_satisfiesHomogeneousSourceODE`,
  `momentum_hasDerivAt_of_satisfiesHomogeneousSourceODE`,
  `kineticEnergy_hasDerivAt_of_satisfiesHomogeneousSourceODE`,
  `newtonTestInit_newtonTestSource_ode_rhs_nonvacuous`.

## Source correspondence

* `article_experiment.tex`, Section 5.1 (`\label{sec:exp_AP}`, lines 62–70): `\label{eq:Ini-AP}`,
  spatial average `[\overline{\mathbf{u}}, \overline{T}] = [0, 3/4]`, and `\theta_0 = \pm 9`.
* `article_experiment.tex`, Section 5.2 (`\label{sec:sod}`, lines 95–105): `\label{eq:Ini-Sod}`
  and `\theta_0 = \pm 9, -0.01`.
* `article_experiment.tex`, Section 5.3 (`\label{sec:mix}`, lines 164–171): `\label{eq:ini_Mix}`,
  `\label{eq:mix_Kn}`.
* `article_appendix.tex`, Appendix B (`\label{app:Newton}`, lines 82–96):
  `\label{eq:exp_Newton}`, and
  `\theta_0 = \pm 0.01, \pm 9`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2312_16585

/-! ### Shared Fixed-Temperature Fugacity and Trigonometric Integral Helpers -/

private lemma integral_sin_two_pi_zero_one :
    ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * x) = 0 := by
  have h := intervalIntegral.integral_comp_mul_left Real.sin (a := (0 : ℝ)) (b := (1 : ℝ))
    (c := 2 * Real.pi) (by positivity)
  rw [smul_eq_mul, mul_zero, mul_one, integral_sin, Real.cos_zero, Real.cos_two_pi, sub_self,
    mul_zero] at h
  exact h

private lemma strictAntiOn_neg_polylog_three_halves :
    StrictAntiOn (fun y : ℝ ↦ -Real.boseEinsteinIntegral (3 / 2) y) (Set.Iic 0) := by
  have hcont : ContinuousOn (fun y : ℝ ↦ -Real.boseEinsteinIntegral (3 / 2) y) (Set.Iic 0) :=
    ((Real.continuousOn_boseEinsteinIntegral_Iio (by norm_num : (0 : ℝ) < 3 / 2)).mono
      fun _ hy ↦ lt_of_le_of_lt hy zero_lt_one).neg
  refine strictAntiOn_of_deriv_neg (convex_Iic 0) hcont fun y hy ↦ ?_
  rw [interior_Iic] at hy
  have hd := (Real.hasDerivAt_boseEinsteinIntegral (by norm_num : (1 : ℝ) < 3 / 2)
    (lt_trans hy zero_lt_one) hy.ne).neg
  rw [show (fun t : ℝ ↦ -Real.boseEinsteinIntegral (3 / 2) t) =
        -Real.boseEinsteinIntegral (3 / 2) from rfl,
    hd.deriv, show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, neg_lt_zero]
  exact div_pos_of_neg_of_neg
    (Real.boseEinsteinIntegral_neg_of_neg (α := 1 / 2) (by norm_num) hy) hy

private lemma tendsto_neg_polylog_three_halves_atBot :
    Tendsto (fun y : ℝ ↦ -Real.boseEinsteinIntegral (3 / 2) y) atBot atTop := by
  have hlog : Tendsto (fun y : ℝ ↦ (Real.log (-y)) ^ (3 / 2 : ℝ)) atBot atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
      (Real.tendsto_log_atTop.comp tendsto_neg_atBot_atTop)
  have hpos : 0 < 1 / Real.Gamma ((3 / 2 : ℝ) + 1) :=
    div_pos zero_lt_one (Real.Gamma_pos_of_pos (by positivity))
  have hprod := Filter.Tendsto.pos_mul_atTop hpos
    (Real.tendsto_neg_boseEinsteinIntegral_div_log_rpow_atBot (by norm_num : (0 : ℝ) < 3 / 2)) hlog
  refine hprod.congr' ?_
  filter_upwards [eventually_lt_atBot (-1 : ℝ)] with y hy
  have hlog_pos : 0 < Real.log (-y) := Real.log_pos (by linarith)
  exact div_mul_cancel₀ (-Real.boseEinsteinIntegral (3 / 2) y)
    (Real.rpow_pos_of_pos hlog_pos (3 / 2 : ℝ)).ne'

private lemma strictMonoOn_polylog_three_halves :
    StrictMonoOn (Real.boseEinsteinIntegral (3 / 2)) (Set.Icc 0 1) := by
  have hcont : ContinuousOn (Real.boseEinsteinIntegral (3 / 2)) (Set.Icc 0 1) :=
    (Real.continuousOn_boseEinsteinIntegral_Iic (by norm_num : (1 : ℝ) < 3 / 2)).mono
      Icc_subset_Iic_self
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont fun y hy ↦ ?_
  rw [interior_Icc] at hy
  have hd := Real.hasDerivAt_boseEinsteinIntegral (by norm_num : (1 : ℝ) < 3 / 2) hy.2 hy.1.ne'
  rw [hd.deriv]
  exact div_pos (Real.boseEinsteinIntegral_pos_of_mem_Ioo (s := 3 / 2 - 1) (by norm_num) hy) hy.1

private lemma existsUnique_neg_polylog_three_halves_eq {c : ℝ} (hc : 0 < c) :
    ∃! y : ℝ, y < 0 ∧ -Real.boseEinsteinIntegral (3 / 2) y = c := by
  obtain ⟨Y, hYc, hY0⟩ :=
    ((tendsto_atTop.mp tendsto_neg_polylog_three_halves_atBot c).and
      (eventually_lt_atBot (0 : ℝ))).exists
  have hmem : -c ∈
      Set.Icc (Real.boseEinsteinIntegral (3 / 2) Y) (Real.boseEinsteinIntegral (3 / 2) 0) := by
    rw [Real.boseEinsteinIntegral_zero]
    exact ⟨by linarith, by linarith⟩
  have hcont : ContinuousOn (Real.boseEinsteinIntegral (3 / 2)) (Set.Icc Y 0) :=
    (Real.continuousOn_boseEinsteinIntegral_Iio (by norm_num : (0 : ℝ) < 3 / 2)).mono
      fun _ hy ↦ lt_of_le_of_lt hy.2 zero_lt_one
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hY0.le hcont hmem
  have hy_lt : y < 0 := lt_of_le_of_ne hy_mem.2 fun h0 ↦ by
    rw [h0, Real.boseEinsteinIntegral_zero] at hy_eq
    linarith
  have hy_neg : -Real.boseEinsteinIntegral (3 / 2) y = c := by linarith
  refine ⟨y, ⟨hy_lt, hy_neg⟩, ?_⟩
  rintro y' ⟨hy'_lt, hy'_eq⟩
  exact strictAntiOn_neg_polylog_three_halves.injOn hy'_lt.le hy_lt.le (hy'_eq.trans hy_neg.symm)

private lemma existsUnique_pos_polylog_three_halves_eq {c : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ Real.boseEinsteinIntegral (3 / 2) 1) :
    ∃! y : ℝ, y ∈ Set.Ioc 0 1 ∧ Real.boseEinsteinIntegral (3 / 2) y = c := by
  have hmem : c ∈
      Set.Icc (Real.boseEinsteinIntegral (3 / 2) 0) (Real.boseEinsteinIntegral (3 / 2) 1) := by
    rw [Real.boseEinsteinIntegral_zero]
    exact ⟨hc0.le, hc1⟩
  have hcont : ContinuousOn (Real.boseEinsteinIntegral (3 / 2)) (Set.Icc 0 1) :=
    (Real.continuousOn_boseEinsteinIntegral_Iic (by norm_num : (1 : ℝ) < 3 / 2)).mono
      Icc_subset_Iic_self
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc zero_le_one hcont hmem
  have hy_pos : 0 < y := lt_of_le_of_ne hy_mem.1 fun h0 ↦ by
    rw [← h0, Real.boseEinsteinIntegral_zero] at hy_eq
    linarith
  refine ⟨y, ⟨⟨hy_pos, hy_mem.2⟩, hy_eq⟩, ?_⟩
  rintro y' ⟨hy'_mem, hy'_eq⟩
  exact strictMonoOn_polylog_three_halves.injOn (Ioc_subset_Icc_self hy'_mem) hy_mem
    (hy'_eq.trans hy_eq.symm)

private lemma existsUnique_fermi_fugacity_fixed_temp {θ₀ T ρ : ℝ} (hθ : 0 < θ₀) (hT : 0 < T)
    (hρ : 0 < ρ) :
    ∃! z : ℝ, 0 < z ∧ -(1 / θ₀) * (2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (3 / 2 : ℝ) *
      Real.boseEinsteinIntegral (3 / 2) (-z * θ₀) = ρ := by
  set K : ℝ := (2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (3 / 2 : ℝ)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hT _)
  set c : ℝ := θ₀ * ρ / K
  obtain ⟨y, ⟨hy_lt, hy_eq⟩, hy_uniq⟩ :=
    existsUnique_neg_polylog_three_halves_eq (div_pos (mul_pos hθ hρ) hK)
  set z₀ : ℝ := -y / θ₀
  have hz₀ : 0 < z₀ := div_pos (neg_pos.mpr hy_lt) hθ
  have hy_val : -z₀ * θ₀ = y := by dsimp [z₀]; field_simp [hθ.ne']
  have hsol : -(1 / θ₀) * (2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (3 / 2 : ℝ) *
      Real.boseEinsteinIntegral (3 / 2) (-z₀ * θ₀) = ρ := by
    rw [hy_val]
    have hmul : -Real.boseEinsteinIntegral (3 / 2) y * K = θ₀ * ρ := by
      rw [hy_eq]; field_simp [hK.ne']
    rw [show -(1 / θ₀) * (2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (3 / 2 : ℝ) *
        Real.boseEinsteinIntegral (3 / 2) y =
        (-Real.boseEinsteinIntegral (3 / 2) y * K) / θ₀ by dsimp [K]; ring,
      hmul, mul_div_cancel_left₀ _ hθ.ne']
  refine ⟨z₀, ⟨hz₀, hsol⟩, fun z ⟨_, hz_eq⟩ ↦ ?_⟩
  have hy'_eq : -Real.boseEinsteinIntegral (3 / 2) (-z * θ₀) = c := by
    dsimp [c]
    have hmul := congrArg (θ₀ * ·) hz_eq
    rw [show θ₀ * (-(1 / θ₀) * (2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (3 / 2 : ℝ) *
        Real.boseEinsteinIntegral (3 / 2) (-z * θ₀)) =
        -Real.boseEinsteinIntegral (3 / 2) (-z * θ₀) * K by dsimp [K]; field_simp [hθ.ne']] at hmul
    exact (eq_div_iff hK.ne').mpr hmul
  have hy'_same := hy_uniq (-z * θ₀) ⟨by nlinarith, hy'_eq⟩
  exact mul_right_cancel₀ hθ.ne' (by linarith [hy_val])

private lemma existsUnique_bose_fugacity_fixed_temp {θ₀ T ρ : ℝ} (hθ : θ₀ < 0) (hT : 0 < T)
    (hρ : 0 < ρ)
    (hbound : ρ ≤ -(1 / θ₀) * (2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (3 / 2 : ℝ) *
      Real.boseEinsteinIntegral (3 / 2) 1) :
    ∃! z : ℝ, z ∈ Set.Ioc 0 (-θ₀⁻¹) ∧
      -(1 / θ₀) * (2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (3 / 2 : ℝ) *
        Real.boseEinsteinIntegral (3 / 2) (-z * θ₀) = ρ := by
  set K : ℝ := (2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (3 / 2 : ℝ)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hT _)
  set c : ℝ := (-θ₀) * ρ / K
  have hc0 : 0 < c := div_pos (mul_pos (neg_pos.mpr hθ) hρ) hK
  have hc1 : c ≤ Real.boseEinsteinIntegral (3 / 2) 1 := by
    dsimp [c]; rw [div_le_iff₀ hK]
    have hmul := mul_le_mul_of_nonneg_left hbound (neg_pos.mpr hθ).le
    have hleft : (-θ₀) * (-(1 / θ₀) * (2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (3 / 2 : ℝ) *
        Real.boseEinsteinIntegral (3 / 2) 1) = Real.boseEinsteinIntegral (3 / 2) 1 * K := by
      dsimp [K]; field_simp [hθ.ne]
    linarith
  obtain ⟨y, ⟨hy_mem, hy_eq⟩, hy_uniq⟩ := existsUnique_pos_polylog_three_halves_eq hc0 hc1
  set z₀ : ℝ := -y / θ₀
  have hz₀_pos : 0 < z₀ := div_pos_of_neg_of_neg (neg_lt_zero.mpr hy_mem.1) hθ
  have hz₀_le : z₀ ≤ -θ₀⁻¹ := by
    calc z₀ = y * (-θ₀)⁻¹ := by dsimp [z₀]; ring
      _ ≤ 1 * (-θ₀)⁻¹ := mul_le_mul_of_nonneg_right hy_mem.2 (inv_pos.mpr (neg_pos.mpr hθ)).le
      _ = -θ₀⁻¹ := by ring
  have hy_val : -z₀ * θ₀ = y := by dsimp [z₀]; field_simp [hθ.ne]
  have hsol : -(1 / θ₀) * (2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (3 / 2 : ℝ) *
      Real.boseEinsteinIntegral (3 / 2) (-z₀ * θ₀) = ρ := by
    rw [hy_val, hy_eq, show -(1 / θ₀) * (2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (3 / 2 : ℝ) * c =
      -(1 / θ₀) * K * c by dsimp [K]; ring]
    dsimp [c]; field_simp [hθ.ne, hK.ne']
  refine ⟨z₀, ⟨⟨hz₀_pos, hz₀_le⟩, hsol⟩, fun z ⟨hz_mem, hz_eq⟩ ↦ ?_⟩
  have hy'_mem : -z * θ₀ ∈ Set.Ioc 0 1 := by
    refine ⟨by nlinarith [hz_mem.1], ?_⟩
    have hmul := mul_le_mul_of_nonneg_right hz_mem.2 (neg_nonneg.mpr hθ.le)
    have h1 : (-θ₀⁻¹) * (-θ₀) = 1 := by field_simp [hθ.ne]
    linarith
  have hy'_eq : Real.boseEinsteinIntegral (3 / 2) (-z * θ₀) = c := by
    dsimp [c]
    have hmul := congrArg ((-θ₀) * ·) hz_eq
    rw [show (-θ₀) * (-(1 / θ₀) * (2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (3 / 2 : ℝ) *
        Real.boseEinsteinIntegral (3 / 2) (-z * θ₀)) =
        Real.boseEinsteinIntegral (3 / 2) (-z * θ₀) * K by dsimp [K]; field_simp [hθ.ne]] at hmul
    exact (eq_div_iff hK.ne').mpr hmul
  have hy'_same := hy_uniq (-z * θ₀) ⟨hy'_mem, hy'_eq⟩
  exact mul_right_cancel₀ hθ.ne (by linarith [hy_val])

private lemma rpow_three_halves_sq_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx,
    show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma nine_lt_pi_rpow_mul_polylog :
    (9 : ℝ) < Real.pi ^ (3 / 2 : ℝ) * Real.boseEinsteinIntegral (3 / 2) 1 := by
  have h314_lt : (5.55 : ℝ) < (3.14 : ℝ) ^ (3 / 2 : ℝ) := (sq_lt_sq₀ (by norm_num)
    (by positivity)).mp (by rw [rpow_three_halves_sq_of_nonneg (by norm_num)]; norm_num)
  have hpi_gt := h314_lt.trans (Real.rpow_lt_rpow (by norm_num) Real.pi_gt_d2 (by norm_num))
  have hs := Real.hasSum_boseEinsteinIntegral_one (by norm_num : (1 : ℝ) < 3 / 2)
  have hsum4 := hs.summable.sum_le_tsum (Finset.range 4) (fun _ _ ↦ by positivity)
  rw [hs.tsum_eq] at hsum4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, Real.one_rpow, div_one] at hsum4
  have h2_lt : (2 : ℝ) ^ (3 / 2 : ℝ) < 2.83 := (sq_lt_sq₀ (by positivity) (by norm_num)).mp
    (by rw [rpow_three_halves_sq_of_nonneg (by norm_num)]; norm_num)
  have h3_lt : (3 : ℝ) ^ (3 / 2 : ℝ) < 5.2 := (sq_lt_sq₀ (by positivity) (by norm_num)).mp
    (by rw [rpow_three_halves_sq_of_nonneg (by norm_num)]; norm_num)
  have h4_eq : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := (sq_eq_sq₀ (by positivity) (by norm_num)).mp
    (by rw [rpow_three_halves_sq_of_nonneg (by norm_num)]; norm_num)
  have ht1 : (0.35 : ℝ) < 1 / (2 : ℝ) ^ (3 / 2 : ℝ) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have ht2 : (0.19 : ℝ) < 1 / (3 : ℝ) ^ (3 / 2 : ℝ) := by rw [lt_div_iff₀ (by positivity)]; linarith
  rw [show ((1 : ℝ) + 1) = 2 by norm_num, show ((2 : ℝ) + 1) = 3 by norm_num,
    show ((3 : ℝ) + 1) = 4 by norm_num, h4_eq] at hsum4
  have hpoly_gt : (1.66 : ℝ) < Real.boseEinsteinIntegral (3 / 2) 1 := by linarith
  nlinarith

private lemma one_lt_bose_nine_critical_density {T : ℝ} (hT : 1 / 2 ≤ T) :
    1 < -(1 / (-9 : ℝ)) * (2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (3 / 2 : ℝ) *
      Real.boseEinsteinIntegral (3 / 2) 1 := by
  have hT_pos : 0 < T := by linarith
  have hpi_le : Real.pi ^ (3 / 2 : ℝ) ≤ (2 * Real.pi) ^ (3 / 2 : ℝ) * T ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hT_pos.le]
    exact Real.rpow_le_rpow Real.pi_pos.le (by nlinarith [Real.pi_pos]) (by norm_num)
  have h9 := nine_lt_pi_rpow_mul_polylog.trans_le (mul_le_mul_of_nonneg_right hpi_le
    (Real.boseEinsteinIntegral_one_right_pos (by norm_num)).le)
  linarith

/-! ### Section 1: Periodic Asymptotic-Preserving (AP) Test -/

/-- Initial macroscopic density profile $\rho(x) = \frac{2 + \sin(2 \pi x)}{3}$ for the periodic
AP test. -/
noncomputable def apTestDensity (x : ℝ) : ℝ := (2 + Real.sin (2 * Real.pi * x)) / 3

/-- Definitional unfolding of `apTestDensity`. -/
theorem apTestDensity_def (x : ℝ) :
    apTestDensity x = (2 + Real.sin (2 * Real.pi * x)) / 3 := by rfl

@[simp, grind =]
lemma apTestDensity_apply (x : ℝ) :
    apTestDensity x = (2 + Real.sin (2 * Real.pi * x)) / 3 := by rfl

/-- Initial macroscopic temperature profile $T(x) = \frac{3 + \sin(2 \pi x)}{4}$ for the
periodic AP test. -/
noncomputable def apTestTemp (x : ℝ) : ℝ := (3 + Real.sin (2 * Real.pi * x)) / 4

/-- Definitional unfolding of `apTestTemp`. -/
theorem apTestTemp_def (x : ℝ) :
    apTestTemp x = (3 + Real.sin (2 * Real.pi * x)) / 4 := by rfl

@[simp, grind =]
lemma apTestTemp_apply (x : ℝ) :
    apTestTemp x = (3 + Real.sin (2 * Real.pi * x)) / 4 := by rfl

/-- Zero initial bulk velocity $\mathbf{u} = 0 \in \mathbb{R}^3$ for the periodic AP test. -/
def apTestVelocity : EuclideanSpace ℝ (Fin 3) := 0

/-- Definitional unfolding of `apTestVelocity`. -/
theorem apTestVelocity_def : apTestVelocity = 0 := by rfl

@[simp, grind =]
lemma apTestVelocity_apply (i : Fin 3) : apTestVelocity i = 0 := by rfl

/-- Initial local quantum Maxwellian equilibrium $\mathcal{M}_q(v)$ for the periodic AP test at
fugacity $z$, quantum parameter $\theta_0$, and spatial point $x$. -/
noncomputable def apTestInit (z θ₀ x : ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  quantumMaxwellian z apTestVelocity (apTestTemp x) θ₀

/-- Definitional unfolding of `apTestInit`. -/
theorem apTestInit_def (z θ₀ x : ℝ) :
    apTestInit z θ₀ x = quantumMaxwellian z apTestVelocity (apTestTemp x) θ₀ := by rfl

@[simp, grind =]
lemma apTestInit_apply (z θ₀ x : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    apTestInit z θ₀ x v = quantumMaxwellian z apTestVelocity (apTestTemp x) θ₀ v := by rfl

/-- Uniform bounds $\frac{1}{3} \le \rho(x) \le 1$ on `apTestDensity`. -/
theorem apTestDensity_mem_Icc (x : ℝ) : 1 / 3 ≤ apTestDensity x ∧ apTestDensity x ≤ 1 := by
  rw [apTestDensity_apply]
  exact ⟨by linarith [Real.neg_one_le_sin (2 * Real.pi * x)],
    by linarith [Real.sin_le_one (2 * Real.pi * x)]⟩

/-- Uniform bounds $\frac{1}{2} \le T(x) \le 1$ on `apTestTemp`. -/
theorem apTestTemp_mem_Icc (x : ℝ) : 1 / 2 ≤ apTestTemp x ∧ apTestTemp x ≤ 1 := by
  rw [apTestTemp_apply]
  exact ⟨by linarith [Real.neg_one_le_sin (2 * Real.pi * x)],
    by linarith [Real.sin_le_one (2 * Real.pi * x)]⟩

/-- Strict positivity $\rho(x) > 0$ of `apTestDensity`. -/
theorem apTestDensity_pos (x : ℝ) : 0 < apTestDensity x :=
  lt_of_lt_of_le (by norm_num) (apTestDensity_mem_Icc x).1

/-- Strict positivity $T(x) > 0$ of `apTestTemp`. -/
theorem apTestTemp_pos (x : ℝ) : 0 < apTestTemp x :=
  lt_of_lt_of_le (by norm_num) (apTestTemp_mem_Icc x).1

/-- Exact spatial average $\int_0^1 \rho(x)\, \mathrm{d}x = \frac{2}{3}$ of `apTestDensity`. -/
theorem integral_apTestDensity_zero_one :
    ∫ x in (0 : ℝ)..1, apTestDensity x = 2 / 3 := by
  have heq : apTestDensity = fun x : ℝ ↦ (2 / 3 : ℝ) + (1 / 3 : ℝ) * Real.sin (2 * Real.pi * x) :=
    funext fun x ↦ by rw [apTestDensity_apply]; ring
  have hc1 : IntervalIntegrable (fun _ : ℝ ↦ (2 / 3 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hc2 : IntervalIntegrable
      (fun x : ℝ ↦ (1 / 3 : ℝ) * Real.sin (2 * Real.pi * x)) volume 0 1 :=
    (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [heq, intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_sin_two_pi_zero_one]
  norm_num

/-- Exact spatial average $\int_0^1 T(x)\, \mathrm{d}x = \frac{3}{4}$ of `apTestTemp`, matching
the expansion center $[\overline{\mathbf{u}}, \overline{T}] = [0, 3/4]$. -/
theorem integral_apTestTemp_zero_one :
    ∫ x in (0 : ℝ)..1, apTestTemp x = 3 / 4 := by
  have heq : apTestTemp = fun x : ℝ ↦ (3 / 4 : ℝ) + (1 / 4 : ℝ) * Real.sin (2 * Real.pi * x) :=
    funext fun x ↦ by rw [apTestTemp_apply]; ring
  have hc1 : IntervalIntegrable (fun _ : ℝ ↦ (3 / 4 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hc2 : IntervalIntegrable
      (fun x : ℝ ↦ (1 / 4 : ℝ) * Real.sin (2 * Real.pi * x)) volume 0 1 :=
    (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [heq, intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_sin_two_pi_zero_one]
  norm_num

/-- Pauli exclusion bound `IsPauliBounded θ₀ (apTestInit z θ₀ x)` for every Fermi–Dirac
parameter $\theta_0 > 0$ (in particular $\theta_0 = 9$) and $z > 0$. -/
theorem isPauliBounded_apTestInit {z θ₀ : ℝ} (hθ : 0 < θ₀) (hz : 0 < z) (x : ℝ) :
    IsPauliBounded θ₀ (apTestInit z θ₀ x) := by
  rw [apTestInit_def]
  exact isPauliBounded_quantumMaxwellian hθ hz (apTestTemp_pos x) apTestVelocity

/-- Macroscopic density of `apTestInit z θ₀ x` in terms of
`Real.boseEinsteinIntegral (3 / 2) (-z * θ₀)`. -/
theorem macroDensity_apTestInit_eq_polylog {z θ₀ : ℝ} (hz : 0 < z) (hθ : θ₀ ≠ 0)
    (hdom : -1 ≤ z * θ₀) (x : ℝ) :
    macroDensity (apTestInit z θ₀ x) =
      -(1 / θ₀) * (2 * Real.pi) ^ (3 / 2 : ℝ) * (apTestTemp x) ^ (3 / 2 : ℝ) *
        Real.boseEinsteinIntegral (3 / 2) (-z * θ₀) := by
  have hdom3 : (-1 < z * θ₀ ∧ 0 < 3) ∨ (z * θ₀ = -1 ∧ 3 ≤ 3) :=
    (lt_or_eq_of_le hdom).elim (fun h ↦ Or.inl ⟨h, by norm_num⟩) fun h ↦ Or.inr ⟨h.symm, le_rfl⟩
  rw [apTestInit_def]
  simpa using macroDensity_quantumMaxwellian_eq_polylog (D := 3) apTestVelocity hz
    (apTestTemp_pos x) hθ hdom3

/-- Unique Fermi–Dirac fugacity $z > 0$ matching `(apTestDensity x, apTestTemp x)` at every
spatial point $x \in \mathbb{R}$ for $\theta_0 > 0$ (in particular $\theta_0 = 9$). -/
theorem existsUnique_apTestInit_fugacity_fermi {θ₀ : ℝ} (hθ : 0 < θ₀) (x : ℝ) :
    ∃! z : ℝ, 0 < z ∧ macroDensity (apTestInit z θ₀ x) = apTestDensity x := by
  obtain ⟨z₀, ⟨hz₀, hsol₀⟩, huniq⟩ :=
    existsUnique_fermi_fugacity_fixed_temp hθ (apTestTemp_pos x) (apTestDensity_pos x)
  refine ⟨z₀, ⟨hz₀, ?_⟩, ?_⟩
  · rw [macroDensity_apTestInit_eq_polylog hz₀ hθ.ne' (by nlinarith) x, hsol₀]
  · rintro z ⟨hz, hdens⟩
    rw [macroDensity_apTestInit_eq_polylog hz hθ.ne' (by nlinarith) x] at hdens
    exact huniq z ⟨hz, hdens⟩

/-- Unique subcritical Bose–Einstein fugacity $z \in (0, 1 / 9]$ matching
`(apTestDensity x, apTestTemp x)` at every spatial point $x \in \mathbb{R}$ for
$\theta_0 = -9$. -/
theorem existsUnique_apTestInit_fugacity_bose (x : ℝ) :
    ∃! z : ℝ, z ∈ Set.Ioc 0 (1 / 9 : ℝ) ∧
      macroDensity (apTestInit z (-9) x) = apTestDensity x := by
  have hcrit_gt : apTestDensity x <
      -(1 / (-9 : ℝ)) * (2 * Real.pi) ^ (3 / 2 : ℝ) * (apTestTemp x) ^ (3 / 2 : ℝ) *
        Real.boseEinsteinIntegral (3 / 2) 1 :=
    (apTestDensity_mem_Icc x).2.trans_lt
      (one_lt_bose_nine_critical_density (apTestTemp_mem_Icc x).1)
  have htop : (-(-9 : ℝ)⁻¹) = (1 / 9 : ℝ) := by norm_num
  obtain ⟨z₀, ⟨hz₀_mem, hsol₀⟩, huniq⟩ := existsUnique_bose_fugacity_fixed_temp
    (by norm_num : (-9 : ℝ) < 0) (apTestTemp_pos x) (apTestDensity_pos x) hcrit_gt.le
  rw [htop] at hz₀_mem
  have hz₀_dom : -1 ≤ z₀ * (-9 : ℝ) := by linarith [hz₀_mem.2]
  refine ⟨z₀, ⟨hz₀_mem, ?_⟩, ?_⟩
  · rw [macroDensity_apTestInit_eq_polylog hz₀_mem.1 (by norm_num) hz₀_dom x, hsol₀]
  · rintro z ⟨hz_mem, hdens⟩
    have hz_dom : -1 ≤ z * (-9 : ℝ) := by linarith [hz_mem.2]
    rw [macroDensity_apTestInit_eq_polylog hz_mem.1 (by norm_num) hz_dom x] at hdens
    exact huniq z ⟨by rwa [htop], hdens⟩

/-- Strict positivity and zero bulk velocity for the Bose–Einstein AP initial state at
$\theta_0 = -9$: the normalizing fugacity $z \in (0, 1 / 9]$ is strictly subcritical
($-1 < z \theta_0$), so `apTestInit z (-9) x` is everywhere strictly positive with bulk velocity
equal to `apTestVelocity`. -/
theorem apTestInit_bose_subcritical_of_macroDensity {x z : ℝ}
    (hz_mem : z ∈ Set.Ioc 0 (1 / 9 : ℝ))
    (hdens : macroDensity (apTestInit z (-9) x) = apTestDensity x) :
    -1 < z * (-9 : ℝ) ∧ (∀ v, 0 < apTestInit z (-9) x v) ∧
      macroVelocity (apTestInit z (-9) x) = apTestVelocity := by
  have hz_dom : -1 ≤ z * (-9 : ℝ) := by linarith [hz_mem.2]
  have hlt : z < 1 / 9 := lt_of_le_of_ne hz_mem.2 fun heq ↦ by
    have hpoly : macroDensity (apTestInit z (-9) x) =
        -(1 / (-9 : ℝ)) * (2 * Real.pi) ^ (3 / 2 : ℝ) * (apTestTemp x) ^ (3 / 2 : ℝ) *
          Real.boseEinsteinIntegral (3 / 2) 1 := by
      rw [macroDensity_apTestInit_eq_polylog hz_mem.1 (by norm_num) hz_dom x, heq]; norm_num
    have hgt : 1 < -(1 / (-9 : ℝ)) * (2 * Real.pi) ^ (3 / 2 : ℝ) * (apTestTemp x) ^ (3 / 2 : ℝ) *
        Real.boseEinsteinIntegral (3 / 2) 1 :=
      one_lt_bose_nine_critical_density (apTestTemp_mem_Icc x).1
    linarith [(apTestDensity_mem_Icc x).2]
  have hsub : -1 < z * (-9 : ℝ) := by linarith
  have hθz : 0 < z⁻¹ + (-9 : ℝ) := by
    have : z * (z⁻¹ + (-9 : ℝ)) = 1 + z * (-9 : ℝ) := by rw [mul_add, mul_inv_cancel₀ hz_mem.1.ne']
    nlinarith [hz_mem.1]
  refine ⟨hsub, fun v ↦ ?_, ?_⟩
  · rw [apTestInit_apply]
    exact quantumMaxwellian_pos hz_mem.1 (apTestTemp_pos x) hθz apTestVelocity v
  · rw [apTestInit_def]
    exact macroVelocity_quantumMaxwellian hz_mem.1 (apTestTemp_pos x) hθz apTestVelocity

/-! ### Section 2: 1D–2V Quantum Sod Shock Tube -/

/-- Initial density profile $\rho(x)$ for the 1D–2V quantum Sod shock tube. -/
noncomputable def sodInitDensity (x : ℝ) : ℝ := if x < 1 / 2 then 1 else 0.125

/-- Definitional unfolding of `sodInitDensity`. -/
theorem sodInitDensity_def (x : ℝ) :
    sodInitDensity x = if x < 1 / 2 then 1 else 0.125 := by rfl

@[simp, grind =]
lemma sodInitDensity_apply (x : ℝ) :
    sodInitDensity x = if x < 1 / 2 then 1 else 0.125 := by rfl

/-- Initial temperature profile $T(x)$ for the 1D–2V quantum Sod shock tube. -/
noncomputable def sodInitTemp (x : ℝ) : ℝ := if x < 1 / 2 then 1 else 0.25

/-- Definitional unfolding of `sodInitTemp`. -/
theorem sodInitTemp_def (x : ℝ) :
    sodInitTemp x = if x < 1 / 2 then 1 else 0.25 := by rfl

@[simp, grind =]
lemma sodInitTemp_apply (x : ℝ) :
    sodInitTemp x = if x < 1 / 2 then 1 else 0.25 := by rfl

/-- Zero initial bulk velocity $\mathbf{u} = 0 \in \mathbb{R}^2$ for the 1D–2V quantum Sod
problem. -/
def sodInitVelocity : EuclideanSpace ℝ (Fin 2) := 0

/-- Definitional unfolding of `sodInitVelocity`. -/
theorem sodInitVelocity_def : sodInitVelocity = 0 := by rfl

@[simp, grind =]
lemma sodInitVelocity_apply (i : Fin 2) : sodInitVelocity i = 0 := by rfl

/-- Uniform bounds $0.125 \le \rho(x) \le 1$ on `sodInitDensity`. -/
theorem sodInitDensity_mem_Icc (x : ℝ) :
    0.125 ≤ sodInitDensity x ∧ sodInitDensity x ≤ 1 := by
  rw [sodInitDensity_apply]
  split_ifs <;> norm_num

/-- Strict positivity $\rho(x) > 0$ of `sodInitDensity`. -/
theorem sodInitDensity_pos (x : ℝ) : 0 < sodInitDensity x :=
  lt_of_lt_of_le (by norm_num) (sodInitDensity_mem_Icc x).1

/-- Uniform bounds $0.25 \le T(x) \le 1$ on `sodInitTemp`. -/
theorem sodInitTemp_mem_Icc (x : ℝ) :
    0.25 ≤ sodInitTemp x ∧ sodInitTemp x ≤ 1 := by
  rw [sodInitTemp_apply]
  split_ifs <;> norm_num

/-- Strict positivity $T(x) > 0$ of `sodInitTemp`. -/
theorem sodInitTemp_pos (x : ℝ) : 0 < sodInitTemp x :=
  lt_of_lt_of_le (by norm_num) (sodInitTemp_mem_Icc x).1

/-- Exact two-dimensional ($D = 2$) macroscopic density of the Sod quantum Maxwellian in terms of
`Real.log (1 + z * θ₀)`, using `Real.boseEinsteinIntegral 1 (-z * θ₀) = -Real.log (1 + z * θ₀)`. -/
theorem macroDensity_sodInit_two_dim_eq_log {z θ₀ : ℝ} (hz : 0 < z) (hθ : θ₀ ≠ 0)
    (hdom : -1 < z * θ₀) (x : ℝ) :
    macroDensity (quantumMaxwellian z sodInitVelocity (sodInitTemp x) θ₀) =
      (2 * Real.pi * sodInitTemp x / θ₀) * Real.log (1 + z * θ₀) := by
  have h := macroDensity_quantumMaxwellian_eq_polylog (D := 2) sodInitVelocity hz
    (sodInitTemp_pos x) hθ (Or.inl ⟨hdom, by norm_num⟩)
  rw [h, show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one,
    Real.boseEinsteinIntegral_one_eq_neg_log (by linarith),
    show 1 - -z * θ₀ = 1 + z * θ₀ by ring]
  ring

/-- Unique normalizing fugacity $z > 0$ with $-1 < z \theta_0$ matching
`(sodInitDensity x, sodInitTemp x)` in velocity dimension $D = 2$ for every $\theta_0 \ne 0$
(covering both Fermi–Dirac $\theta_0 > 0$ and Bose–Einstein $\theta_0 < 0$ without condensation
threshold). -/
theorem existsUnique_sodInit_fugacity {θ₀ : ℝ} (hθ : θ₀ ≠ 0) (x : ℝ) :
    ∃! z : ℝ, 0 < z ∧ -1 < z * θ₀ ∧
      macroDensity (quantumMaxwellian z sodInitVelocity (sodInitTemp x) θ₀) =
        sodInitDensity x := by
  set ρ := sodInitDensity x
  set T := sodInitTemp x
  have hρ : 0 < ρ := sodInitDensity_pos x
  have hT : 0 < T := sodInitTemp_pos x
  let a : ℝ := θ₀ * ρ / (2 * Real.pi * T)
  let z₀ : ℝ := (Real.exp a - 1) / θ₀
  have h1z₀ : 1 + z₀ * θ₀ = Real.exp a := by
    dsimp [z₀]; field_simp [hθ]; ring
  have hdom₀ : -1 < z₀ * θ₀ := by linarith [Real.exp_pos a]
  have hz₀_pos : 0 < z₀ := by
    rcases lt_or_gt_of_ne hθ with hθn | hθp
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr
        (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hθn hρ) (by positivity)))) hθn
    · exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr
        (div_pos (mul_pos hθp hρ) (by positivity)))) hθp
  have hdens₀ : macroDensity (quantumMaxwellian z₀ sodInitVelocity T θ₀) = ρ := by
    rw [macroDensity_sodInit_two_dim_eq_log hz₀_pos hθ hdom₀ x, h1z₀, Real.log_exp]
    change (2 * Real.pi * T / θ₀) * a = ρ
    dsimp [a]; field_simp [Real.pi_pos.ne', hT.ne', hθ]
  refine ⟨z₀, ⟨hz₀_pos, hdom₀, hdens₀⟩, ?_⟩
  rintro z ⟨hz_pos, hdom, hdens⟩
  rw [macroDensity_sodInit_two_dim_eq_log hz_pos hθ hdom x] at hdens
  change (2 * Real.pi * T / θ₀) * Real.log (1 + z * θ₀) = ρ at hdens
  have hlog : Real.log (1 + z * θ₀) = a := by
    have heq := congrArg (θ₀ / (2 * Real.pi * T) * ·) hdens
    dsimp [a]; field_simp [Real.pi_pos.ne', hT.ne', hθ] at heq ⊢; linarith
  have hexp : 1 + z * θ₀ = Real.exp a := by
    rw [← Real.exp_log (by linarith : 0 < 1 + z * θ₀), hlog]
  exact mul_right_cancel₀ hθ (by linarith)

/-- Parameter verification for the 1D–2V quantum Sod shock tube (`article_experiment.tex:105`):
each of $\theta_0 \in \{9, -9, -0.01\}$ admits a unique normalizing fugacity $z > 0$ with
$-1 < z \theta_0$ at every spatial point $x \in \mathbb{R}$. -/
theorem existsUnique_sodInit_fugacity_paper_cases (x : ℝ) :
    (∃! z : ℝ, 0 < z ∧ -1 < z * (9 : ℝ) ∧
        macroDensity (quantumMaxwellian z sodInitVelocity (sodInitTemp x) 9) =
          sodInitDensity x) ∧
      (∃! z : ℝ, 0 < z ∧ -1 < z * (-9 : ℝ) ∧
        macroDensity (quantumMaxwellian z sodInitVelocity (sodInitTemp x) (-9)) =
          sodInitDensity x) ∧
      (∃! z : ℝ, 0 < z ∧ -1 < z * (-0.01 : ℝ) ∧
        macroDensity (quantumMaxwellian z sodInitVelocity (sodInitTemp x) (-0.01)) =
          sodInitDensity x) :=
  ⟨existsUnique_sodInit_fugacity (by norm_num) x,
    existsUnique_sodInit_fugacity (by norm_num) x,
    existsUnique_sodInit_fugacity (by norm_num) x⟩

/-! ### Section 3: Mixing Regime Problem -/

/-- Initial macroscopic density profile $\rho(x) = 1 + \frac{1}{2} \sin(2 \pi x)$ for the mixing
regime problem. -/
noncomputable def mixInitDensity (x : ℝ) : ℝ := 1 + (1 / 2 : ℝ) * Real.sin (2 * Real.pi * x)

/-- Definitional unfolding of `mixInitDensity`. -/
theorem mixInitDensity_def (x : ℝ) :
    mixInitDensity x = 1 + (1 / 2 : ℝ) * Real.sin (2 * Real.pi * x) := by rfl

@[simp, grind =]
lemma mixInitDensity_apply (x : ℝ) :
    mixInitDensity x = 1 + (1 / 2 : ℝ) * Real.sin (2 * Real.pi * x) := by rfl

/-- Initial macroscopic temperature profile $T(x) = 1 + \frac{1}{4} \sin(2 \pi x)$ for the
mixing regime problem. -/
noncomputable def mixInitTemp (x : ℝ) : ℝ := 1 + (1 / 4 : ℝ) * Real.sin (2 * Real.pi * x)

/-- Definitional unfolding of `mixInitTemp`. -/
theorem mixInitTemp_def (x : ℝ) :
    mixInitTemp x = 1 + (1 / 4 : ℝ) * Real.sin (2 * Real.pi * x) := by rfl

@[simp, grind =]
lemma mixInitTemp_apply (x : ℝ) :
    mixInitTemp x = 1 + (1 / 4 : ℝ) * Real.sin (2 * Real.pi * x) := by rfl

/-- Zero initial bulk velocity $\mathbf{u} = 0 \in \mathbb{R}^3$ for the mixing regime
problem. -/
def mixInitVelocity : EuclideanSpace ℝ (Fin 3) := 0

/-- Definitional unfolding of `mixInitVelocity`. -/
theorem mixInitVelocity_def : mixInitVelocity = 0 := by rfl

@[simp, grind =]
lemma mixInitVelocity_apply (i : Fin 3) : mixInitVelocity i = 0 := by rfl

/-- Spatially varying Knudsen number $\epsilon(x) = \epsilon_0 + 0.005 (\exp(3 x) - 1)$ for the
mixing regime problem. -/
noncomputable def mixKnudsen (ε₀ x : ℝ) : ℝ := ε₀ + 0.005 * (Real.exp (3 * x) - 1)

/-- Definitional unfolding of `mixKnudsen`. -/
theorem mixKnudsen_def (ε₀ x : ℝ) :
    mixKnudsen ε₀ x = ε₀ + 0.005 * (Real.exp (3 * x) - 1) := by rfl

@[simp, grind =]
lemma mixKnudsen_apply (ε₀ x : ℝ) :
    mixKnudsen ε₀ x = ε₀ + 0.005 * (Real.exp (3 * x) - 1) := by rfl

/-- Uniform bounds $\frac{1}{2} \le \rho(x) \le \frac{3}{2}$ on `mixInitDensity`. -/
theorem mixInitDensity_mem_Icc (x : ℝ) : 1 / 2 ≤ mixInitDensity x ∧ mixInitDensity x ≤ 3 / 2 := by
  rw [mixInitDensity_apply]
  exact ⟨by linarith [Real.neg_one_le_sin (2 * Real.pi * x)],
    by linarith [Real.sin_le_one (2 * Real.pi * x)]⟩

/-- Strict positivity $\rho(x) > 0$ of `mixInitDensity`. -/
theorem mixInitDensity_pos (x : ℝ) : 0 < mixInitDensity x :=
  lt_of_lt_of_le (by norm_num) (mixInitDensity_mem_Icc x).1

/-- Uniform bounds $\frac{3}{4} \le T(x) \le \frac{5}{4}$ on `mixInitTemp`. -/
theorem mixInitTemp_mem_Icc (x : ℝ) : 3 / 4 ≤ mixInitTemp x ∧ mixInitTemp x ≤ 5 / 4 := by
  rw [mixInitTemp_apply]
  exact ⟨by linarith [Real.neg_one_le_sin (2 * Real.pi * x)],
    by linarith [Real.sin_le_one (2 * Real.pi * x)]⟩

/-- Strict positivity $T(x) > 0$ of `mixInitTemp`. -/
theorem mixInitTemp_pos (x : ℝ) : 0 < mixInitTemp x :=
  lt_of_lt_of_le (by norm_num) (mixInitTemp_mem_Icc x).1

/-- Lower bound $\epsilon_0 \le \epsilon(x)$ on `mixKnudsen ε₀ x` for $x \ge 0$. -/
theorem mixKnudsen_ge_of_nonneg (ε₀ : ℝ) {x : ℝ} (hx : 0 ≤ x) : ε₀ ≤ mixKnudsen ε₀ x := by
  rw [mixKnudsen_apply]; linarith [Real.one_le_exp (by linarith : 0 ≤ 3 * x)]

/-- Lower bound $0.001 \le \epsilon(x)$ on $[0, \infty)$ for the reference value
$\epsilon_0 = 0.001$. -/
theorem mixKnudsen_paper_ge {x : ℝ} (hx : x ∈ Set.Ici 0) : 0.001 ≤ mixKnudsen 0.001 x :=
  mixKnudsen_ge_of_nonneg 0.001 hx

/-- Strict positivity $0 < \epsilon(x)$ on $[0, \infty)$ for $\epsilon_0 = 0.001$. -/
theorem mixKnudsen_paper_pos {x : ℝ} (hx : 0 ≤ x) : 0 < mixKnudsen 0.001 x :=
  lt_of_lt_of_le (by norm_num) (mixKnudsen_paper_ge hx)

/-- Global strict monotonicity of `mixKnudsen ε₀` on $\mathbb{R}$. -/
theorem strictMono_mixKnudsen (ε₀ : ℝ) : StrictMono (mixKnudsen ε₀) := by
  intro x y hxy; rw [mixKnudsen_apply, mixKnudsen_apply]
  linarith [Real.exp_lt_exp.mpr (by linarith : 3 * x < 3 * y)]

/-- Strict monotonicity of `mixKnudsen ε₀` on $[0, \infty)$. -/
theorem strictMonoOn_mixKnudsen_Ici (ε₀ : ℝ) : StrictMonoOn (mixKnudsen ε₀) (Set.Ici 0) :=
  (strictMono_mixKnudsen ε₀).strictMonoOn (Set.Ici 0)

/-! ### Section 4: Homogeneous Source and Mixture Newton Test -/

/-- Homogeneous classical Maxwellian source term
$\mathcal{S}(v) = \frac{\rho_r}{(2 \pi T_r)^{3/2}} \exp\big(-\frac{\lVert v \rVert^2}{2 T_r}\big)$
in velocity dimension $D = 3$. -/
noncomputable def newtonTestSource (ρr Tr : ℝ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  globalMaxwellian ρr 0 Tr

/-- Definitional unfolding of `newtonTestSource`. -/
theorem newtonTestSource_def (ρr Tr : ℝ) :
    newtonTestSource ρr Tr = globalMaxwellian ρr 0 Tr := by rfl

@[simp, grind =]
lemma newtonTestSource_apply (ρr Tr : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    newtonTestSource ρr Tr v = globalMaxwellian ρr 0 Tr v := by rfl

/-- Symmetric two-stream quantum Maxwellian mixture initial condition
$f(0, v) = \frac{1}{2} \big(\mathcal{M}_q^{e_0, 1}(v) + \mathcal{M}_q^{-e_0, 1}(v)\big)$ with
$e_0 = (1, 0, 0)$ and $T = 1$. -/
noncomputable def newtonTestInit (z θ₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * (quantumMaxwellian z (EuclideanSpace.single 0 1) 1 θ₀ v +
    quantumMaxwellian z (-EuclideanSpace.single 0 1) 1 θ₀ v)

/-- Definitional unfolding of `newtonTestInit`. -/
theorem newtonTestInit_def (z θ₀ : ℝ) :
    newtonTestInit z θ₀ = fun v ↦
      (1 / 2 : ℝ) * (quantumMaxwellian z (EuclideanSpace.single 0 1) 1 θ₀ v +
        quantumMaxwellian z (-EuclideanSpace.single 0 1) 1 θ₀ v) := by rfl

@[simp, grind =]
lemma newtonTestInit_apply (z θ₀ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    newtonTestInit z θ₀ v =
      (1 / 2 : ℝ) * (quantumMaxwellian z (EuclideanSpace.single 0 1) 1 θ₀ v +
        quantumMaxwellian z (-EuclideanSpace.single 0 1) 1 θ₀ v) := by rfl

/-- Strict pointwise positivity of `newtonTestSource ρr Tr` for $\rho_r > 0$ and $T_r > 0$. -/
theorem newtonTestSource_pos {ρr Tr : ℝ} (hρ : 0 < ρr) (hT : 0 < Tr)
    (v : EuclideanSpace ℝ (Fin 3)) : 0 < newtonTestSource ρr Tr v := by
  rw [newtonTestSource_apply, globalMaxwellian_apply]
  simp only [Nat.cast_ofNat]
  positivity [Real.rpow_pos_of_pos (by positivity : 0 < 2 * Real.pi * Tr) (-(3 : ℝ) / 2)]

private lemma newtonTestSource_eq_quantumMaxwellian (ρr Tr : ℝ) :
    newtonTestSource ρr Tr =
      quantumMaxwellian (ρr * (2 * Real.pi * Tr) ^ (-(3 : ℝ) / 2))
        (0 : EuclideanSpace ℝ (Fin 3)) Tr 0 := by
  ext v
  rw [newtonTestSource_apply]
  simpa using (quantumMaxwellian_zero_eq_globalMaxwellian (D := 3) ρr 0 Tr v).symm

/-- Bochner integrability of `newtonTestSource ρr Tr` for $\rho_r > 0$ and $T_r > 0$. -/
theorem integrable_newtonTestSource {ρr Tr : ℝ} (hρ : 0 < ρr) (hT : 0 < Tr) :
    Integrable (newtonTestSource ρr Tr) volume := by
  rw [newtonTestSource_eq_quantumMaxwellian]
  exact integrable_quantumMaxwellian
    (mul_pos hρ (Real.rpow_pos_of_pos (by positivity) _)) hT (by positivity) 0

/-- Exact macroscopic mass density `macroDensity (newtonTestSource ρr Tr) = ρr` for $\rho_r > 0$
and $T_r > 0$. -/
theorem macroDensity_newtonTestSource {ρr Tr : ℝ} (hρ : 0 < ρr) (hT : 0 < Tr) :
    macroDensity (newtonTestSource ρr Tr) = ρr := by
  set z : ℝ := ρr * (2 * Real.pi * Tr) ^ (-(3 : ℝ) / 2)
  have hmom : macroDensity (quantumMaxwellian z (0 : EuclideanSpace ℝ (Fin 3)) Tr 0) =
      maxwellianMonomialMoment z (0 : EuclideanSpace ℝ (Fin 3)) Tr 0 0 := by
    rw [macroDensity_def, maxwellianMonomialMoment_def]; simp_rw [velocityMonomial_zero, mul_one]
  rw [newtonTestSource_eq_quantumMaxwellian, hmom]
  dsimp [z]
  rw [show (-(3 : ℝ) / 2) = -((3 : ℕ) : ℝ) / 2 by norm_num,
    maxwellianMonomialMoment_zero_theta (D := 3) (α := (0 : Fin 3 → ℕ)) hρ hT
      (fun _ ↦ Even.zero), multiHalfGamma_zero]
  simp only [Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero, zero_add]
  calc Real.pi ^ (((3 : ℕ) : ℝ) / 2) * (2 * Tr) ^ (((3 : ℕ) : ℝ) / 2) *
        (ρr * (2 * Real.pi * Tr) ^ (-((3 : ℕ) : ℝ) / 2))
      = ρr * ((Real.pi * (2 * Tr)) ^ ((3 : ℝ) / 2) * (2 * Real.pi * Tr) ^ (-(3 : ℝ) / 2)) := by
        rw [← Real.mul_rpow Real.pi_pos.le (by positivity)]; push_cast; ring
    _ = ρr := by
        rw [show Real.pi * (2 * Tr) = 2 * Real.pi * Tr by ring,
          ← Real.rpow_add (by positivity : 0 < 2 * Real.pi * Tr)]; norm_num

/-- Vanishing macroscopic bulk velocity `macroVelocity (newtonTestSource ρr Tr) = 0` for
$\rho_r > 0$ and $T_r > 0$. -/
theorem macroVelocity_newtonTestSource {ρr Tr : ℝ} (hρ : 0 < ρr) (hT : 0 < Tr) :
    macroVelocity (newtonTestSource ρr Tr) = 0 := by
  rw [newtonTestSource_eq_quantumMaxwellian]
  exact macroVelocity_quantumMaxwellian
    (mul_pos hρ (Real.rpow_pos_of_pos (by positivity) _)) hT (by positivity) 0

/-- Exact macroscopic internal energy `macroInternalEnergy (newtonTestSource ρr Tr) = 3 / 2 * Tr`
for $\rho_r > 0$ and $T_r > 0$. -/
theorem macroInternalEnergy_newtonTestSource {ρr Tr : ℝ} (hρ : 0 < ρr) (hT : 0 < Tr) :
    macroInternalEnergy (newtonTestSource ρr Tr) = (3 / 2 : ℝ) * Tr := by
  set z : ℝ := ρr * (2 * Real.pi * Tr) ^ (-(3 : ℝ) / 2)
  have hz : 0 < z := mul_pos hρ (Real.rpow_pos_of_pos (by positivity) _)
  have hsum_fn : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        ‖v - (0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 * quantumMaxwellian z 0 Tr 0 v) =
      fun v ↦ ∑ k : Fin 3, quantumMaxwellian z 0 Tr 0 v * velocityMonomial (Pi.single k 2) v := by
    ext v; rw [sub_zero, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq, mul_comm]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [velocityMonomial_single, Real.norm_eq_abs, sq_abs]
  have hint_sum : (∫ v : EuclideanSpace ℝ (Fin 3),
        ∑ k : Fin 3, quantumMaxwellian z 0 Tr 0 v * velocityMonomial (Pi.single k 2) v) =
      ∑ k : Fin 3, maxwellianMonomialMoment z 0 Tr 0 (Pi.single k 2) := by
    rw [integral_finsetSum Finset.univ fun k _ ↦
      integrable_quantumMaxwellian_mul_velocityMonomial hz hT (by positivity) 0 (Pi.single k 2)]
    simp only [maxwellianMonomialMoment_def]
  have heval_k : ∀ k : Fin 3, maxwellianMonomialMoment z 0 Tr 0 (Pi.single k 2) = Tr * ρr :=
    fun k ↦ by
      let e2 : Fin 3 → ℕ := Pi.single k 2
      have heven : ∀ d : Fin 3, Even (e2 d) := fun d ↦ by
        dsimp [e2]; by_cases hdk : d = k
        · subst hdk; rw [Pi.single_eq_same]; exact ⟨1, rfl⟩
        · rw [Pi.single_eq_of_ne hdk]; exact ⟨0, rfl⟩
      have hsum_single : (∑ d : Fin 3, e2 d) = 2 := by
        dsimp [e2]
        rw [Finset.sum_eq_single k (fun d _ hdk ↦ Pi.single_eq_of_ne hdk 2)
          (fun hk ↦ absurd (Finset.mem_univ k) hk), Pi.single_eq_same]
      rw [show Pi.single k 2 = e2 from rfl]; dsimp [z]
      rw [show (-(3 : ℝ) / 2) = -((3 : ℕ) : ℝ) / 2 by norm_num,
        maxwellianMonomialMoment_zero_theta (D := 3) (α := e2) hρ hT heven,
        multiHalfGamma_single_two, hsum_single,
        show (2 * Tr) ^ ((((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2) =
          (2 * Tr) * (2 * Tr) ^ ((3 : ℝ) / 2) by
          rw [show ((((2 : ℕ) : ℝ) + ((3 : ℕ) : ℝ)) / 2) = 1 + (3 : ℝ) / 2 by norm_num,
            Real.rpow_add (by positivity), Real.rpow_one]]
      calc (1 / 2 : ℝ) * Real.pi ^ (((3 : ℕ) : ℝ) / 2) * ((2 * Tr) * (2 * Tr) ^ ((3 : ℝ) / 2)) *
            (ρr * (2 * Real.pi * Tr) ^ (-((3 : ℕ) : ℝ) / 2))
          = (Tr * ρr) * ((Real.pi * (2 * Tr)) ^ ((3 : ℝ) / 2) *
              (2 * Real.pi * Tr) ^ (-(3 : ℝ) / 2)) := by
            push_cast; rw [Real.mul_rpow Real.pi_pos.le (by positivity)]; ring
        _ = Tr * ρr := by
            rw [show Real.pi * (2 * Tr) = 2 * Real.pi * Tr by ring,
              ← Real.rpow_add (by positivity : 0 < 2 * Real.pi * Tr)]; norm_num
  rw [macroInternalEnergy_def, macroDensity_newtonTestSource hρ hT,
    macroVelocity_newtonTestSource hρ hT, newtonTestSource_eq_quantumMaxwellian, hsum_fn,
    hint_sum, Finset.sum_congr rfl (fun k _ ↦ heval_k k), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hρ.ne']; norm_num

/-- Strict pointwise positivity of `newtonTestInit z θ₀` for $z > 0$ and $-1 < z \theta_0$. -/
theorem newtonTestInit_pos {z θ₀ : ℝ} (hz : 0 < z) (hdom : -1 < z * θ₀)
    (v : EuclideanSpace ℝ (Fin 3)) : 0 < newtonTestInit z θ₀ v := by
  have hθz : 0 < z⁻¹ + θ₀ := by
    have : z * (z⁻¹ + θ₀) = 1 + z * θ₀ := by rw [mul_add, mul_inv_cancel₀ hz.ne']
    nlinarith
  rw [newtonTestInit_apply]
  linarith [quantumMaxwellian_pos hz zero_lt_one hθz (EuclideanSpace.single 0 1) v,
    quantumMaxwellian_pos hz zero_lt_one hθz (-EuclideanSpace.single 0 1) v]

/-- Pointwise non-negativity of `newtonTestInit z θ₀` for $z > 0$ and $-1 < z \theta_0$. -/
theorem newtonTestInit_nonneg {z θ₀ : ℝ} (hz : 0 < z) (hdom : -1 < z * θ₀)
    (v : EuclideanSpace ℝ (Fin 3)) : 0 ≤ newtonTestInit z θ₀ v :=
  (newtonTestInit_pos hz hdom v).le

/-- Strict pointwise positivity of `newtonTestInit z θ₀` off $\{\pm e_0\}$ at the critical
Bose–Einstein parameter $z \theta_0 = -1$ ($z > 0$). -/
theorem newtonTestInit_pos_of_bose_critical {z θ₀ : ℝ} (hz : 0 < z) (hcrit : z * θ₀ = -1)
    {v : EuclideanSpace ℝ (Fin 3)} (hv1 : v ≠ EuclideanSpace.single 0 1)
    (hv2 : v ≠ -EuclideanSpace.single 0 1) : 0 < newtonTestInit z θ₀ v := by
  rw [newtonTestInit_apply]
  linarith [quantumMaxwellian_pos_of_bose_critical hz zero_lt_one hcrit
      (EuclideanSpace.single 0 1) hv1,
    quantumMaxwellian_pos_of_bose_critical hz zero_lt_one hcrit
      (-EuclideanSpace.single 0 1) hv2]

/-- Fermi–Dirac Pauli exclusion bound `IsPauliBounded θ₀ (newtonTestInit z θ₀)` for every
$\theta_0 > 0$ and $z > 0$. -/
theorem isPauliBounded_newtonTestInit {z θ₀ : ℝ} (hθ : 0 < θ₀) (hz : 0 < z) :
    IsPauliBounded θ₀ (newtonTestInit z θ₀) := by
  rw [isPauliBounded_iff]; intro v
  have h1 := isPauliBounded_iff.mp
    (isPauliBounded_quantumMaxwellian hθ hz zero_lt_one (EuclideanSpace.single 0 1)) v
  have h2 := isPauliBounded_iff.mp
    (isPauliBounded_quantumMaxwellian hθ hz zero_lt_one (-EuclideanSpace.single 0 1)) v
  rw [newtonTestInit_apply]; exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

private lemma integrable_quantumMaxwellian_unit_temp {z θ₀ : ℝ} (hz : 0 < z)
    (hdom : -1 ≤ z * θ₀) (u : EuclideanSpace ℝ (Fin 3)) :
    Integrable (quantumMaxwellian z u 1 θ₀) volume := by
  rcases lt_or_eq_of_le hdom with hlt | heq
  · have : z * (z⁻¹ + θ₀) = 1 + z * θ₀ := by rw [mul_add, mul_inv_cancel₀ hz.ne']
    exact integrable_quantumMaxwellian hz zero_lt_one (by nlinarith) u
  · have h0 : Integrable (quantumMaxwellian z (0 : EuclideanSpace ℝ (Fin 3)) 1 θ₀) volume := by
      simpa [velocityMonomial_zero] using
        integrable_quantumMaxwellian_mul_velocityMonomial_of_bose_critical (D := 3) (α := 0)
          hz zero_lt_one heq.symm (by simp)
    refine (h0.comp_sub_right u).congr (Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [quantumMaxwellian_def, quantumMaxwellian_def, sub_zero]

/-- Bochner integrability of `newtonTestInit z θ₀` across the full physical regime $z > 0$,
$-1 \le z \theta_0$. -/
theorem integrable_newtonTestInit {z θ₀ : ℝ} (hz : 0 < z) (hdom : -1 ≤ z * θ₀) :
    Integrable (newtonTestInit z θ₀) volume := by
  rw [show newtonTestInit z θ₀ = fun v ↦ (1 / 2 : ℝ) * (quantumMaxwellian z
    (EuclideanSpace.single 0 1) 1 θ₀ v + quantumMaxwellian z (-EuclideanSpace.single 0 1) 1 θ₀ v)
    from funext (newtonTestInit_apply z θ₀)]
  exact ((integrable_quantumMaxwellian_unit_temp hz hdom (EuclideanSpace.single 0 1)).add
    (integrable_quantumMaxwellian_unit_temp hz hdom (-EuclideanSpace.single 0 1))).const_mul _

/-- Exact macroscopic density of `newtonTestInit z θ₀` for $z > 0$, $\theta_0 \ne 0$, and
$-1 \le z \theta_0$ in terms of `Real.boseEinsteinIntegral (3 / 2) (-z * θ₀)`. -/
theorem macroDensity_newtonTestInit_eq_polylog {z θ₀ : ℝ} (hz : 0 < z) (hθ : θ₀ ≠ 0)
    (hdom : -1 ≤ z * θ₀) :
    macroDensity (newtonTestInit z θ₀) =
      -(1 / θ₀) * (2 * Real.pi) ^ (3 / 2 : ℝ) *
        Real.boseEinsteinIntegral (3 / 2) (-z * θ₀) := by
  have h1 := integrable_quantumMaxwellian_unit_temp hz hdom (EuclideanSpace.single 0 1)
  have h2 := integrable_quantumMaxwellian_unit_temp hz hdom (-EuclideanSpace.single 0 1)
  have hdom3 : (-1 < z * θ₀ ∧ 0 < 3) ∨ (z * θ₀ = -1 ∧ 3 ≤ 3) :=
    (lt_or_eq_of_le hdom).elim (fun h ↦ Or.inl ⟨h, by norm_num⟩) fun h ↦ Or.inr ⟨h.symm, le_rfl⟩
  have hd1 := macroDensity_quantumMaxwellian_eq_polylog (D := 3)
    (EuclideanSpace.single 0 1) hz zero_lt_one hθ hdom3
  have hd2 := macroDensity_quantumMaxwellian_eq_polylog (D := 3)
    (-EuclideanSpace.single 0 1) hz zero_lt_one hθ hdom3
  rw [macroDensity_def, show newtonTestInit z θ₀ = fun v ↦ (1 / 2 : ℝ) * (quantumMaxwellian z
      (EuclideanSpace.single 0 1) 1 θ₀ v + quantumMaxwellian z (-EuclideanSpace.single 0 1) 1 θ₀ v)
      from funext (newtonTestInit_apply z θ₀), integral_const_mul, integral_add h1 h2,
    ← macroDensity_def, ← macroDensity_def, hd1, hd2]
  simp only [Nat.cast_ofNat, Real.one_rpow, mul_one]; ring

/-- Classical limit ($\theta_0 = 0$) macroscopic density of `newtonTestInit z 0` for $z > 0$. -/
theorem macroDensity_newtonTestInit_zero_theta {z : ℝ} (hz : 0 < z) :
    macroDensity (newtonTestInit z 0) = z * (2 * Real.pi) ^ (3 / 2 : ℝ) := by
  have hdom : -1 ≤ z * (0 : ℝ) := by rw [mul_zero]; norm_num
  have h1 := integrable_quantumMaxwellian_unit_temp hz hdom (EuclideanSpace.single 0 1)
  have h2 := integrable_quantumMaxwellian_unit_temp hz hdom (-EuclideanSpace.single 0 1)
  have hshift : ∀ u : EuclideanSpace ℝ (Fin 3),
      (∫ v, quantumMaxwellian z u 1 0 v) = maxwellianMonomialMoment z 0 1 0 (0 : Fin 3 → ℕ) :=
    fun u ↦ by
      rw [maxwellianMonomialMoment_def]
      simp_rw [velocityMonomial_zero, mul_one, quantumMaxwellian_def, sub_zero]
      exact integral_sub_right_eq_self
        (fun w : EuclideanSpace ℝ (Fin 3) ↦ (z⁻¹ * Real.exp (‖w‖ ^ 2 / (2 * 1)) + 0)⁻¹) u
  set ρ := z * (2 * Real.pi) ^ (3 / 2 : ℝ)
  have hρ : 0 < ρ := mul_pos hz (Real.rpow_pos_of_pos (by positivity) _)
  have hz_eq : z = ρ * (2 * Real.pi * 1) ^ (-(3 : ℝ) / 2) := by
    dsimp [ρ]; rw [mul_one, mul_assoc, ← Real.rpow_add (by positivity : 0 < 2 * Real.pi)]; norm_num
  have hm0 : maxwellianMonomialMoment z 0 1 0 (0 : Fin 3 → ℕ) = ρ := by
    rw [hz_eq, show (-(3 : ℝ) / 2) = -((3 : ℕ) : ℝ) / 2 by norm_num,
      maxwellianMonomialMoment_zero_theta (D := 3) (α := (0 : Fin 3 → ℕ)) hρ zero_lt_one
        (fun _ ↦ Even.zero), multiHalfGamma_zero]
    simp only [Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero, zero_add, mul_one]
    rw [← mul_assoc, ← Real.mul_rpow Real.pi_pos.le zero_le_two, mul_comm Real.pi 2]
    dsimp [ρ]
    rw [show (2 * Real.pi) ^ (3 / 2 : ℝ) * (z * (2 * Real.pi) ^ (3 / 2 : ℝ)) *
        (2 * Real.pi) ^ (-(3 : ℝ) / 2) = z * (2 * Real.pi) ^ (3 / 2 : ℝ) *
        ((2 * Real.pi) ^ (3 / 2 : ℝ) * (2 * Real.pi) ^ (-(3 : ℝ) / 2)) by ring,
      ← Real.rpow_add (by positivity : 0 < 2 * Real.pi)]; norm_num
  rw [macroDensity_def, show newtonTestInit z 0 = fun v ↦ (1 / 2 : ℝ) * (quantumMaxwellian z
      (EuclideanSpace.single 0 1) 1 0 v + quantumMaxwellian z (-EuclideanSpace.single 0 1) 1 0 v)
      from funext (newtonTestInit_apply z 0), integral_const_mul, integral_add h1 h2,
    hshift _, hshift _, hm0]
  ring

private lemma integrable_smul_quantumMaxwellian_general {z T θ₀ : ℝ}
    (hz : 0 < z) (hT : 0 < T) (hθz : 0 < z⁻¹ + θ₀) (u : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ quantumMaxwellian z u T θ₀ v • v) volume := by
  have hdom : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      ‖v - u‖ ^ 1 * quantumMaxwellian z u T θ₀ v + ‖u‖ * quantumMaxwellian z u T θ₀ v) volume :=
    (integrable_norm_sub_pow_mul_quantumMaxwellian hz hT hθz u 1).add
      ((integrable_quantumMaxwellian hz hT hθz u).const_mul ‖u‖)
  refine hdom.mono'
    (((continuous_quantumMaxwellian hz hT hθz u).smul continuous_id).aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ ?_)
  have hMq := (quantumMaxwellian_pos hz hT hθz u v).le
  rw [norm_smul, Real.norm_of_nonneg hMq]
  nlinarith [norm_le_norm_sub_add v u, pow_one ‖v - u‖]

/-- Bochner integrability of the momentum integrand $v \mapsto \mathrm{newtonTestInit}\, z\,
\theta_0\, v \cdot v$ for $z > 0$ and $z^{-1} + \theta_0 > 0$. -/
theorem integrable_smul_newtonTestInit {z θ₀ : ℝ} (hz : 0 < z) (hθz : 0 < z⁻¹ + θ₀) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ newtonTestInit z θ₀ v • v) volume := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  rw [show (fun v : EuclideanSpace ℝ (Fin 3) ↦ newtonTestInit z θ₀ v • v) = fun v ↦ (1 / 2 : ℝ) •
      (quantumMaxwellian z e₀ 1 θ₀ v • v + quantumMaxwellian z (-e₀) 1 θ₀ v • v) from
    funext fun v ↦ by rw [newtonTestInit_apply, mul_smul, add_smul]]
  exact ((integrable_smul_quantumMaxwellian_general hz zero_lt_one hθz e₀).add
    (integrable_smul_quantumMaxwellian_general hz zero_lt_one hθz (-e₀))).smul (1 / 2 : ℝ)

/-- Vanishing macroscopic bulk velocity `macroVelocity (newtonTestInit z θ₀) = 0` for $z > 0$
and $z^{-1} + \theta_0 > 0$, proved via the velocity reflection $v \mapsto -v$. -/
theorem macroVelocity_newtonTestInit_eq_zero {z θ₀ : ℝ} (hz : 0 < z) (hθz : 0 < z⁻¹ + θ₀) :
    macroVelocity (newtonTestInit z θ₀) = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hint := integrable_smul_newtonTestInit hz hθz
  have heven : ∀ v : EuclideanSpace ℝ (Fin 3),
      newtonTestInit z θ₀ (-v) = newtonTestInit z θ₀ v := fun v ↦ by
    have hn1 : ‖-v - e₀‖ = ‖v - (-e₀)‖ := by rw [show -v - e₀ = -(v - (-e₀)) by abel, norm_neg]
    have hn2 : ‖-v - (-e₀)‖ = ‖v - e₀‖ := by rw [show -v - (-e₀) = -(v - e₀) by abel, norm_neg]
    rw [newtonTestInit_apply, newtonTestInit_apply, quantumMaxwellian_def, quantumMaxwellian_def,
      quantumMaxwellian_def, quantumMaxwellian_def, hn1, hn2, add_comm]
  have h2 : (2 : ℝ) • (∫ v : EuclideanSpace ℝ (Fin 3), newtonTestInit z θ₀ v • v) = 0 := by
    calc (2 : ℝ) • (∫ v : EuclideanSpace ℝ (Fin 3), newtonTestInit z θ₀ v • v)
        = (∫ v : EuclideanSpace ℝ (Fin 3), newtonTestInit z θ₀ v • v) +
            ∫ v : EuclideanSpace ℝ (Fin 3), newtonTestInit z θ₀ v • v := two_smul _ _
      _ = (∫ v : EuclideanSpace ℝ (Fin 3), newtonTestInit z θ₀ v • v) +
            ∫ v : EuclideanSpace ℝ (Fin 3), -(newtonTestInit z θ₀ v • v) := by
          nth_rw 2 [← integral_neg_eq_self]; congr 1
          exact integral_congr_ae
            (Eventually.of_forall fun v ↦ by dsimp only; rw [heven v, smul_neg])
      _ = ∫ v : EuclideanSpace ℝ (Fin 3),
            (newtonTestInit z θ₀ v • v + -(newtonTestInit z θ₀ v • v)) :=
          (integral_add hint hint.neg).symm
      _ = 0 := by simp
  rw [macroVelocity_def, show (∫ v : EuclideanSpace ℝ (Fin 3), newtonTestInit z θ₀ v • v) = 0 by
    simpa [smul_eq_zero] using h2, smul_zero]

/-- Unique normalizing fugacity $z > 0$ satisfying `macroDensity (newtonTestInit z θ₀) = 1` in
the Fermi–Dirac regime ($\theta_0 > 0$). -/
theorem existsUnique_newtonTestInit_fugacity_fermi {θ₀ : ℝ} (hθ : 0 < θ₀) :
    ∃! z : ℝ, 0 < z ∧ macroDensity (newtonTestInit z θ₀) = 1 := by
  obtain ⟨z₀, ⟨hz₀, hsol₀⟩, huniq⟩ :=
    existsUnique_fermi_fugacity_fixed_temp hθ zero_lt_one zero_lt_one
  refine ⟨z₀, ⟨hz₀, ?_⟩, fun z ⟨hz, hdens⟩ ↦ ?_⟩
  · rw [macroDensity_newtonTestInit_eq_polylog hz₀ hθ.ne' (by nlinarith)]; simpa using hsol₀
  · rw [macroDensity_newtonTestInit_eq_polylog hz hθ.ne' (by nlinarith)] at hdens
    exact huniq z ⟨hz, by simpa using hdens⟩

/-- Unique normalizing fugacity $z \in (0, -\theta_0^{-1}]$ satisfying
`macroDensity (newtonTestInit z θ₀) = 1` in the Bose–Einstein regime ($\theta_0 < 0$) below the
critical density bound. -/
theorem existsUnique_newtonTestInit_fugacity_bose {θ₀ : ℝ} (hθ : θ₀ < 0)
    (hbound : 1 ≤ -(1 / θ₀) * (2 * Real.pi) ^ (3 / 2 : ℝ) *
      Real.boseEinsteinIntegral (3 / 2) 1) :
    ∃! z : ℝ, z ∈ Set.Ioc 0 (-θ₀⁻¹) ∧ macroDensity (newtonTestInit z θ₀) = 1 := by
  obtain ⟨z₀, ⟨hz₀_mem, hsol₀⟩, huniq⟩ := existsUnique_bose_fugacity_fixed_temp hθ zero_lt_one
    zero_lt_one (by simpa using hbound)
  have h1 : (-θ₀⁻¹) * (-θ₀) = 1 := by field_simp [hθ.ne]
  have hz₀_dom : -1 ≤ z₀ * θ₀ := by
    have := mul_le_mul_of_nonneg_right hz₀_mem.2 (neg_nonneg.mpr hθ.le); linarith
  refine ⟨z₀, ⟨hz₀_mem, ?_⟩, fun z ⟨hz_mem, hdens⟩ ↦ ?_⟩
  · rw [macroDensity_newtonTestInit_eq_polylog hz₀_mem.1 hθ.ne hz₀_dom]; simpa using hsol₀
  · have hz_dom : -1 ≤ z * θ₀ := by
      have := mul_le_mul_of_nonneg_right hz_mem.2 (neg_nonneg.mpr hθ.le); linarith
    rw [macroDensity_newtonTestInit_eq_polylog hz_mem.1 hθ.ne hz_dom] at hdens
    exact huniq z ⟨hz_mem, by simpa using hdens⟩

/-- Parameter verification for the two-stream mixture initialization: each of
$\theta_0 \in \{0.01, 9, -0.01, -9\}$ admits a unique normalizing fugacity $z > 0$ with
$\rho(0) = \mathrm{macroDensity}(\mathrm{newtonTestInit}\, z\, \theta_0) = 1$. -/
theorem existsUnique_newtonTestInit_fugacity_paper_cases :
    (∃! z : ℝ, 0 < z ∧ macroDensity (newtonTestInit z 0.01) = 1) ∧
      (∃! z : ℝ, 0 < z ∧ macroDensity (newtonTestInit z 9) = 1) ∧
      (∃! z : ℝ, z ∈ Set.Ioc 0 (-((-0.01 : ℝ)⁻¹)) ∧
        macroDensity (newtonTestInit z (-0.01)) = 1) ∧
      (∃! z : ℝ, z ∈ Set.Ioc 0 (-((-9 : ℝ)⁻¹)) ∧
        macroDensity (newtonTestInit z (-9)) = 1) := by
  have hb9 : 1 ≤ -(1 / (-9 : ℝ)) * (2 * Real.pi) ^ (3 / 2 : ℝ) *
      Real.boseEinsteinIntegral (3 / 2) 1 := by
    have h := one_lt_bose_nine_critical_density (T := 1) (by norm_num)
    simp only [Real.one_rpow, mul_one] at h; exact h.le
  have hb001 : 1 ≤ -(1 / (-0.01 : ℝ)) * (2 * Real.pi) ^ (3 / 2 : ℝ) *
      Real.boseEinsteinIntegral (3 / 2) 1 := by
    have hpos : 0 ≤ (2 * Real.pi) ^ (3 / 2 : ℝ) * Real.boseEinsteinIntegral (3 / 2) 1 :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.boseEinsteinIntegral_one_right_pos (s := 3 / 2) (by norm_num)).le
    have hcoeff : -(1 / (-9 : ℝ)) ≤ -(1 / (-0.01 : ℝ)) := by norm_num
    nlinarith
  exact ⟨existsUnique_newtonTestInit_fugacity_fermi (by norm_num),
    existsUnique_newtonTestInit_fugacity_fermi (by norm_num),
    existsUnique_newtonTestInit_fugacity_bose (by norm_num) hb001,
    existsUnique_newtonTestInit_fugacity_bose (by norm_num) hb9⟩

/-- Spatially homogeneous quantum BGK ODE `\eqref{eq:exp_Newton}`:
$\partial_t f(t, v) = (\mathcal{M}_q[f](t, v) - f(t, v)) + \mathcal{S}(t, v)$ on $\mathbb{R}^3$
with Maxwellian parameters $(z(t), u(t), T(t))$ matching the moments of $f(t)$. -/
def SatisfiesHomogeneousSourceODE (θ₀ : ℝ) (ρr Tr : ℝ → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (z T : ℝ → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t : ℝ, 0 < z t ∧ 0 < T t ∧ 0 < (z t)⁻¹ + θ₀ ∧
    MatchesMacroMoments (quantumMaxwellian (z t) (u t) (T t) θ₀) (f t) ∧
    ∀ v : EuclideanSpace ℝ (Fin 3), HasDerivAt (fun s ↦ f s v)
      (quantumBGKOp (quantumMaxwellian (z t) (u t) (T t) θ₀) (f t) v +
        newtonTestSource (ρr t) (Tr t) v) t

/-- Definitional unfolding of `SatisfiesHomogeneousSourceODE`. -/
theorem satisfiesHomogeneousSourceODE_def (θ₀ : ℝ) (ρr Tr : ℝ → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (z T : ℝ → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesHomogeneousSourceODE θ₀ ρr Tr f z T u ↔
      ∀ t : ℝ, 0 < z t ∧ 0 < T t ∧ 0 < (z t)⁻¹ + θ₀ ∧
        MatchesMacroMoments (quantumMaxwellian (z t) (u t) (T t) θ₀) (f t) ∧
        ∀ v : EuclideanSpace ℝ (Fin 3), HasDerivAt (fun s ↦ f s v)
          (quantumBGKOp (quantumMaxwellian (z t) (u t) (T t) θ₀) (f t) v +
            newtonTestSource (ρr t) (Tr t) v) t := Iff.rfl

@[simp, grind =]
lemma satisfiesHomogeneousSourceODE_iff (θ₀ : ℝ) (ρr Tr : ℝ → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (z T : ℝ → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesHomogeneousSourceODE θ₀ ρr Tr f z T u ↔
      ∀ t : ℝ, 0 < z t ∧ 0 < T t ∧ 0 < (z t)⁻¹ + θ₀ ∧
        MatchesMacroMoments (quantumMaxwellian (z t) (u t) (T t) θ₀) (f t) ∧
        ∀ v : EuclideanSpace ℝ (Fin 3), HasDerivAt (fun s ↦ f s v)
          (quantumBGKOp (quantumMaxwellian (z t) (u t) (T t) θ₀) (f t) v +
            newtonTestSource (ρr t) (Tr t) v) t := Iff.rfl

/-- Steady-state quantum Maxwellian solution of `SatisfiesHomogeneousSourceODE` under vanishing
source strength $\rho_r = 0$. -/
theorem satisfiesHomogeneousSourceODE_const_zero_source {z₀ T₀ θ₀ : ℝ}
    (hz : 0 < z₀) (hT : 0 < T₀) (hθz : 0 < z₀⁻¹ + θ₀)
    (u₀ : EuclideanSpace ℝ (Fin 3)) (Tr : ℝ → ℝ) :
    SatisfiesHomogeneousSourceODE θ₀ (fun _ ↦ 0) Tr
      (fun _ ↦ quantumMaxwellian z₀ u₀ T₀ θ₀)
      (fun _ ↦ z₀) (fun _ ↦ T₀) (fun _ ↦ u₀) := by
  intro t
  refine ⟨hz, hT, hθz, (matchesMacroMoments_iff).mpr ⟨rfl, rfl, rfl⟩, fun v ↦ ?_⟩
  simpa [quantumBGKOp_apply, newtonTestSource_apply, globalMaxwellian_apply] using
    hasDerivAt_const t (quantumMaxwellian z₀ u₀ T₀ θ₀ v)

/-- Explicit non-trivial global classical-limit ($\theta_0 = 0$) solution
$f(t, v) = M_{\exp(t), 0, 1}(v)$ to `SatisfiesHomogeneousSourceODE` driven by the strictly
positive source `newtonTestSource (Real.exp t) 1`. -/
theorem satisfiesHomogeneousSourceODE_exp_growth_classical :
    SatisfiesHomogeneousSourceODE 0 Real.exp (fun _ ↦ 1)
      (fun t ↦ globalMaxwellian (Real.exp t) 0 1)
      (fun t ↦ Real.exp t * (2 * Real.pi) ^ (-(3 : ℝ) / 2))
      (fun _ ↦ 1) (fun _ ↦ 0) ∧
      ∀ t v, 0 < newtonTestSource (Real.exp t) 1 v := by
  refine ⟨fun t ↦ ?_, fun t v ↦ newtonTestSource_pos (Real.exp_pos t) zero_lt_one v⟩
  have hz : 0 < Real.exp t * (2 * Real.pi) ^ (-(3 : ℝ) / 2) :=
    mul_pos (Real.exp_pos t) (Real.rpow_pos_of_pos (by positivity) _)
  have hMq : quantumMaxwellian (Real.exp t * (2 * Real.pi) ^ (-(3 : ℝ) / 2))
      (0 : EuclideanSpace ℝ (Fin 3)) 1 0 = globalMaxwellian (Real.exp t) 0 1 := by
    ext v; simpa [mul_one] using
      quantumMaxwellian_zero_eq_globalMaxwellian (D := 3) (Real.exp t) 0 1 v
  refine ⟨hz, zero_lt_one, by rw [add_zero, inv_pos]; exact hz,
    by rw [hMq, matchesMacroMoments_iff]; exact ⟨rfl, rfl, rfl⟩, fun v ↦ ?_⟩
  have hrhs : quantumBGKOp
      (quantumMaxwellian (Real.exp t * (2 * Real.pi) ^ (-(3 : ℝ) / 2)) 0 1 0)
      (globalMaxwellian (Real.exp t) 0 1) v + newtonTestSource (Real.exp t) 1 v =
      globalMaxwellian (Real.exp t) 0 1 v := by
    rw [hMq, quantumBGKOp_apply, sub_self, zero_add, newtonTestSource_apply]
  rw [hrhs, globalMaxwellian_apply]
  simpa [globalMaxwellian_apply, mul_assoc] using (Real.hasDerivAt_exp t).mul_const
    ((2 * Real.pi * 1) ^ (-((3 : ℕ) : ℝ) / 2) *
      Real.exp (-‖v - (0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 / (2 * 1)))

private lemma integrable_norm_sq_mul_quantumMaxwellian {z T θ₀ : ℝ}
    (hz : 0 < z) (hT : 0 < T) (hθz : 0 < z⁻¹ + θ₀) (u : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      quantumMaxwellian z u T θ₀ v * ‖v‖ ^ 2) volume := by
  have hdom : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      2 * (‖v - u‖ ^ 2 * quantumMaxwellian z u T θ₀ v) +
        (2 * ‖u‖ ^ 2) * quantumMaxwellian z u T θ₀ v) volume :=
    ((integrable_norm_sub_pow_mul_quantumMaxwellian hz hT hθz u 2).const_mul 2).add
      ((integrable_quantumMaxwellian hz hT hθz u).const_mul (2 * ‖u‖ ^ 2))
  refine hdom.mono'
    (((continuous_quantumMaxwellian hz hT hθz u).mul
      (continuous_norm.pow 2)).aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ ?_)
  have hMq := (quantumMaxwellian_pos hz hT hθz u v).le
  have hnorm_sq : ‖v‖ ^ 2 ≤ 2 * ‖v - u‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg v) (norm_le_norm_sub_add v u) 2
    nlinarith [sq_nonneg (‖v - u‖ - ‖u‖)]
  rw [Real.norm_of_nonneg (mul_nonneg hMq (sq_nonneg ‖v‖))]
  nlinarith

private lemma integrable_smul_of_integrable_norm_sq {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf : Integrable f volume)
    (hf2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v) volume) :
    Integrable (fun v ↦ f v • v) volume := by
  refine (hf.norm.add hf2.norm).mono' (hf_meas.smul continuous_id.aestronglyMeasurable)
    (Eventually.of_forall fun v ↦ ?_)
  have h1 : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1 / 2)]
  dsimp only [Pi.add_apply]
  rw [norm_smul, norm_mul, Real.norm_of_nonneg (sq_nonneg ‖v‖)]
  calc ‖f v‖ * ‖v‖ ≤ ‖f v‖ * (1 + ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg (f v))
    _ = ‖f v‖ + ‖v‖ ^ 2 * ‖f v‖ := by ring

private lemma integrable_smul_newtonTestSource {ρr Tr : ℝ} (hρr : 0 < ρr) (hTr : 0 < Tr) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ newtonTestSource ρr Tr v • v) volume := by
  have hz : 0 < ρr * (2 * Real.pi * Tr) ^ (-(3 : ℝ) / 2) :=
    mul_pos hρr (Real.rpow_pos_of_pos (by positivity) _)
  rw [newtonTestSource_eq_quantumMaxwellian]
  exact integrable_smul_quantumMaxwellian_general hz hTr (by positivity) 0

private lemma integral_smul_newtonTestSource {ρr Tr : ℝ} (hρr : 0 < ρr) (hTr : 0 < Tr) :
    (∫ v : EuclideanSpace ℝ (Fin 3), newtonTestSource ρr Tr v • v) = 0 := by
  have hvel : (macroDensity (newtonTestSource ρr Tr))⁻¹ •
      ∫ v : EuclideanSpace ℝ (Fin 3), newtonTestSource ρr Tr v • v = 0 := by
    rw [← macroVelocity_def, macroVelocity_newtonTestSource hρr hTr]
  have hρ_ne : macroDensity (newtonTestSource ρr Tr) ≠ 0 := by
    rw [macroDensity_newtonTestSource hρr hTr]; exact hρr.ne'
  exact (smul_eq_zero.mp hvel).resolve_left (inv_ne_zero hρ_ne)

private lemma integrable_norm_sq_newtonTestSource {ρr Tr : ℝ} (hρr : 0 < ρr) (hTr : 0 < Tr) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      ‖v‖ ^ 2 * newtonTestSource ρr Tr v) volume := by
  have hz : 0 < ρr * (2 * Real.pi * Tr) ^ (-(3 : ℝ) / 2) :=
    mul_pos hρr (Real.rpow_pos_of_pos (by positivity) _)
  rw [newtonTestSource_eq_quantumMaxwellian]
  exact (integrable_norm_sq_mul_quantumMaxwellian hz hTr (by positivity) 0).congr
    (Eventually.of_forall fun _ ↦ mul_comm _ _)

private lemma half_integral_norm_sq_newtonTestSource {ρr Tr : ℝ} (hρr : 0 < ρr) (hTr : 0 < Tr) :
    (1 / 2 : ℝ) * ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 * newtonTestSource ρr Tr v =
      (3 / 2 : ℝ) * ρr * Tr := by
  have hE := macroInternalEnergy_newtonTestSource hρr hTr
  rw [macroInternalEnergy_def, macroDensity_newtonTestSource hρr hTr,
    macroVelocity_newtonTestSource hρr hTr] at hE
  simp_rw [sub_zero] at hE
  have hmul := congrArg (ρr * ·) hE
  have hleft : ρr * ((2 * ρr)⁻¹ *
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 * newtonTestSource ρr Tr v) =
      (1 / 2 : ℝ) * ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 * newtonTestSource ρr Tr v := by
    field_simp [hρr.ne']
  rw [hleft] at hmul; linarith

/-- Macroscopic mass balance $\frac{\mathrm{d}}{\mathrm{d}t}\rho(f(t)) = \rho_r(t)$ along a
solution of `SatisfiesHomogeneousSourceODE` under Leibniz dominated differentiation. -/
theorem macroDensity_hasDerivAt_of_satisfiesHomogeneousSourceODE {θ₀ : ℝ} {ρr Tr : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {z T : ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hode : SatisfiesHomogeneousSourceODE θ₀ ρr Tr f z T u)
    {t : ℝ} {I_t : Set ℝ} (hI : I_t ∈ 𝓝 t) (hρr : 0 < ρr t) (hTr : 0 < Tr t)
    (hf_meas : ∀ s ∈ I_t, AEStronglyMeasurable (f s) volume)
    (hf_int : Integrable (f t) volume) {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg_int : Integrable g volume)
    (hg_bound : ∀ᵐ v ∂volume, ∀ s ∈ I_t,
      |quantumBGKOp (quantumMaxwellian (z s) (u s) (T s) θ₀) (f s) v +
        newtonTestSource (ρr s) (Tr s) v| ≤ g v) :
    HasDerivAt (fun s ↦ macroDensity (f s)) (ρr t) t := by
  let F' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun s v ↦
    quantumBGKOp (quantumMaxwellian (z s) (u s) (T s) θ₀) (f s) v +
      newtonTestSource (ρr s) (Tr s) v
  have ht := hode t
  let M_t := quantumMaxwellian (z t) (u t) (T t) θ₀
  have hMq_int : Integrable M_t volume :=
    integrable_quantumMaxwellian ht.1 ht.2.1 ht.2.2.1 (u t)
  have hS_int : Integrable (newtonTestSource (ρr t) (Tr t)) volume :=
    integrable_newtonTestSource hρr hTr
  have hbgk_int : Integrable (fun v ↦ quantumBGKOp M_t (f t) v) volume :=
    (hMq_int.sub hf_int).congr (Eventually.of_forall fun v ↦ by simp [quantumBGKOp_apply])
  have hF'_int : Integrable (F' t) volume := hbgk_int.add hS_int
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hI
    (Eventually.mono hI fun s hs ↦ hf_meas s hs) hf_int hF'_int.aestronglyMeasurable
    (hg_bound.mono fun v hv s hs ↦ by simpa [F', Real.norm_eq_abs] using hv s hs)
    hg_int (Eventually.of_forall fun v s _ ↦ (hode s).2.2.2.2 v)).2
  have heq : F' t = fun v ↦ quantumBGKOp M_t (f t) v + newtonTestSource (ρr t) (Tr t) v := rfl
  have heval : (∫ v : EuclideanSpace ℝ (Fin 3), F' t v) = ρr t := by
    rw [heq, integral_add hbgk_int hS_int,
      integral_quantumBGKOp_eq_zero ht.2.2.2.1 hMq_int hf_int, zero_add,
      ← macroDensity_def, macroDensity_newtonTestSource hρr hTr]
  rw [heval] at hd; simpa [macroDensity_def] using hd

/-- Macroscopic momentum balance $\frac{\mathrm{d}}{\mathrm{d}t}\int_{\mathbb{R}^3} v f(t, v)\,
\mathrm{d}v = 0$ along a solution of `SatisfiesHomogeneousSourceODE` under Leibniz dominated
differentiation. -/
theorem momentum_hasDerivAt_of_satisfiesHomogeneousSourceODE {θ₀ : ℝ} {ρr Tr : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {z T : ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hode : SatisfiesHomogeneousSourceODE θ₀ ρr Tr f z T u)
    {t : ℝ} {I_t : Set ℝ} (hI : I_t ∈ 𝓝 t) (hρr : 0 < ρr t) (hTr : 0 < Tr t)
    (hf_meas : ∀ s ∈ I_t, AEStronglyMeasurable (f s) volume)
    (hfv_int : Integrable (fun v ↦ f t v • v) volume) {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg_int : Integrable (fun v ↦ ‖v‖ * g v) volume)
    (hg_bound : ∀ᵐ v ∂volume, ∀ s ∈ I_t,
      |quantumBGKOp (quantumMaxwellian (z s) (u s) (T s) θ₀) (f s) v +
        newtonTestSource (ρr s) (Tr s) v| ≤ g v) :
    HasDerivAt (fun s ↦ ∫ v, f s v • v) 0 t := by
  let F' : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s v ↦
    (quantumBGKOp (quantumMaxwellian (z s) (u s) (T s) θ₀) (f s) v +
      newtonTestSource (ρr s) (Tr s) v) • v
  have ht := hode t
  let M_t := quantumMaxwellian (z t) (u t) (T t) θ₀
  have hMq_v : Integrable (fun v ↦ M_t v • v) volume :=
    integrable_smul_quantumMaxwellian_general ht.1 ht.2.1 ht.2.2.1 (u t)
  have hS_v := integrable_smul_newtonTestSource hρr hTr
  have hbgk_v : Integrable (fun v ↦ quantumBGKOp M_t (f t) v • v) volume :=
    (hMq_v.sub hfv_int).congr
      (Eventually.of_forall fun v ↦ by simp [quantumBGKOp_apply, sub_smul])
  have hF'_int : Integrable (F' t) volume :=
    (hbgk_v.add hS_v).congr (Eventually.of_forall fun v ↦ (add_smul _ _ v).symm)
  have h_bound : ∀ᵐ v ∂volume, ∀ s ∈ I_t, ‖F' s v‖ ≤ ‖v‖ * g v :=
    hg_bound.mono fun v hv s hs ↦ by
      dsimp only [F']; rw [norm_smul, Real.norm_eq_abs, mul_comm ‖v‖ (g v)]
      exact mul_le_mul_of_nonneg_right (hv s hs) (norm_nonneg v)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hI
    (Eventually.mono hI fun s hs ↦ (hf_meas s hs).smul continuous_id.aestronglyMeasurable)
    hfv_int hF'_int.aestronglyMeasurable h_bound hg_int
    (Eventually.of_forall fun v s _ ↦ ((hode s).2.2.2.2 v).smul_const v)).2
  have heq : F' t = fun v ↦
      quantumBGKOp M_t (f t) v • v + newtonTestSource (ρr t) (Tr t) v • v :=
    funext fun v ↦ add_smul _ _ v
  have heval : (∫ v : EuclideanSpace ℝ (Fin 3), F' t v) = 0 := by
    rw [heq, integral_add hbgk_v hS_v,
      integral_quantumBGKOp_smul_eq_zero ht.2.2.2.1 hMq_v hfv_int,
      integral_smul_newtonTestSource hρr hTr, zero_add]
  rw [heval] at hd; exact hd

/-- Macroscopic kinetic energy balance
$\frac{\mathrm{d}}{\mathrm{d}t}\big(\frac{1}{2} \int_{\mathbb{R}^3} \lVert v \rVert^2 f(t, v)\,
\mathrm{d}v\big) = \frac{3}{2} \rho_r(t) T_r(t)$ along a solution of
`SatisfiesHomogeneousSourceODE` under Leibniz dominated differentiation. -/
theorem kineticEnergy_hasDerivAt_of_satisfiesHomogeneousSourceODE {θ₀ : ℝ} {ρr Tr : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {z T : ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hode : SatisfiesHomogeneousSourceODE θ₀ ρr Tr f z T u)
    {t : ℝ} {I_t : Set ℝ} (hI : I_t ∈ 𝓝 t) (hρr : 0 < ρr t) (hTr : 0 < Tr t)
    (hf_meas : ∀ s ∈ I_t, AEStronglyMeasurable (f s) volume)
    (hf_int : Integrable (f t) volume)
    (hf2_int : Integrable (fun v ↦ ‖v‖ ^ 2 * f t v) volume)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg2_int : Integrable (fun v ↦ ‖v‖ ^ 2 * g v) volume)
    (hg_bound : ∀ᵐ v ∂volume, ∀ s ∈ I_t,
      |quantumBGKOp (quantumMaxwellian (z s) (u s) (T s) θ₀) (f s) v +
        newtonTestSource (ρr s) (Tr s) v| ≤ g v) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∫ v, ‖v‖ ^ 2 * f s v) ((3 / 2 : ℝ) * ρr t * Tr t) t := by
  let F' : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun s v ↦
    ‖v‖ ^ 2 * (quantumBGKOp (quantumMaxwellian (z s) (u s) (T s) θ₀) (f s) v +
      newtonTestSource (ρr s) (Tr s) v)
  have ht := hode t
  let M_t := quantumMaxwellian (z t) (u t) (T t) θ₀
  have hMq_int : Integrable M_t volume :=
    integrable_quantumMaxwellian ht.1 ht.2.1 ht.2.2.1 (u t)
  have hMq_v : Integrable (fun v ↦ M_t v • v) volume :=
    integrable_smul_quantumMaxwellian_general ht.1 ht.2.1 ht.2.2.1 (u t)
  have hMq_2 : Integrable (fun v ↦ M_t v * ‖v‖ ^ 2) volume :=
    integrable_norm_sq_mul_quantumMaxwellian ht.1 ht.2.1 ht.2.2.1 (u t)
  have hf_v := integrable_smul_of_integrable_norm_sq (hf_meas t (mem_of_mem_nhds hI))
    hf_int hf2_int
  have hf_2' : Integrable (fun v ↦ f t v * ‖v‖ ^ 2) volume :=
    hf2_int.congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hS_2 := integrable_norm_sq_newtonTestSource hρr hTr
  have hbgk_2 : Integrable (fun v ↦ quantumBGKOp M_t (f t) v * ‖v‖ ^ 2) volume :=
    (hMq_2.sub hf_2').congr (Eventually.of_forall fun v ↦ by simp [quantumBGKOp_apply, sub_mul])
  have hF'_int : Integrable (F' t) volume := (hbgk_2.add hS_2).congr
    (Eventually.of_forall fun v ↦ by dsimp only [Pi.add_apply, F', M_t]; ring)
  have h_bound : ∀ᵐ v ∂volume, ∀ s ∈ I_t, ‖F' s v‖ ≤ ‖v‖ ^ 2 * g v :=
    hg_bound.mono fun v hv s hs ↦ by
      dsimp only [F']; rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖v‖), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hv s hs) (sq_nonneg ‖v‖)
  have hd := ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hI
    (Eventually.mono hI fun s hs ↦
      ((continuous_norm.pow 2).aestronglyMeasurable).mul (hf_meas s hs))
    hf2_int hF'_int.aestronglyMeasurable h_bound hg2_int
    (Eventually.of_forall fun v s _ ↦ ((hode s).2.2.2.2 v).const_mul (‖v‖ ^ 2))).2).const_mul
      (1 / 2 : ℝ)
  have heq : F' t = fun v ↦
      quantumBGKOp M_t (f t) v * ‖v‖ ^ 2 + ‖v‖ ^ 2 * newtonTestSource (ρr t) (Tr t) v :=
    funext fun v ↦ by dsimp only [F', M_t]; ring
  have heval : (1 / 2 : ℝ) * ∫ v : EuclideanSpace ℝ (Fin 3), F' t v =
      (3 / 2 : ℝ) * ρr t * Tr t := by
    rw [heq, integral_add hbgk_2 hS_2,
      integral_quantumBGKOp_mul_norm_sq_eq_zero ht.2.2.2.1 hMq_int hf_int hMq_v hf_v hMq_2 hf_2',
      zero_add, half_integral_norm_sq_newtonTestSource hρr hTr]
  rw [heval] at hd; exact hd

/-- Joint Appendix B non-vacuity witness at $\theta_0 = 9$ and $\rho_r = 1, T_r = 1 \in
[0.2, 1.8]$: using the normalizing fugacity $z_0 > 0$ for $f_0 = \mathrm{newtonTestInit}\, z_0\, 9$,
there exists a unique matching equilibrium
$\mathcal{M}_q = \mathrm{quantumMaxwellian}\, z_{\mathrm{eq}}\, 0\, T_{\mathrm{eq}}\, 9$ with
$\mathcal{M}_q \ne f_0$ (genuine non-equilibrium), and the instantaneous ODE right-hand side
$\mathcal{Q}_{\mathrm{qBGK}}[f_0] + \mathcal{S}_{1, 1}$ has mass integral $1$, momentum integral
$0$, and half-kinetic-energy integral $3 / 2$. -/
theorem newtonTestInit_newtonTestSource_ode_rhs_nonvacuous :
    ∃ z₀ zEq T_eq : ℝ,
      0 < z₀ ∧ macroDensity (newtonTestInit z₀ 9) = 1 ∧
      0 < zEq ∧ 0 < T_eq ∧
      (1 : ℝ) ∈ Set.Icc (0.2 : ℝ) 1.8 ∧
      let f₀ := newtonTestInit z₀ 9
      let M_q := quantumMaxwellian zEq (0 : EuclideanSpace ℝ (Fin 3)) T_eq 9
      let rhs := fun v ↦ quantumBGKOp M_q f₀ v + newtonTestSource 1 1 v
      MatchesMacroMoments M_q f₀ ∧ M_q ≠ f₀ ∧
        (∫ v, rhs v) = 1 ∧
        (∫ v, rhs v • v) = 0 ∧
        (1 / 2 : ℝ) * (∫ v, ‖v‖ ^ 2 * rhs v) = (3 / 2 : ℝ) * 1 * 1 := by
  obtain ⟨z₀, ⟨hz₀, hdens₀⟩, _⟩ := existsUnique_newtonTestInit_fugacity_paper_cases.2.1
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let f₀ := newtonTestInit z₀ 9
  have hθz₀ : 0 < z₀⁻¹ + (9 : ℝ) := by positivity
  have hf₀_cont : Continuous f₀ := by
    have heq : f₀ = fun v ↦ (1 / 2 : ℝ) *
        (quantumMaxwellian z₀ e₀ 1 9 v + quantumMaxwellian z₀ (-e₀) 1 9 v) :=
      funext (newtonTestInit_apply z₀ 9)
    rw [heq]; exact continuous_const.mul
      ((continuous_quantumMaxwellian hz₀ zero_lt_one hθz₀ e₀).add
        (continuous_quantumMaxwellian hz₀ zero_lt_one hθz₀ (-e₀)))
  have hf₀_pauli : IsPauliBounded 9 f₀ := isPauliBounded_newtonTestInit (by norm_num) hz₀
  have hf₀_int : Integrable f₀ volume := integrable_newtonTestInit hz₀ (by nlinarith)
  have hu₀ : macroVelocity f₀ = 0 := macroVelocity_newtonTestInit_eq_zero hz₀ hθz₀
  have hf₀_2 : Integrable (fun v ↦ ‖v - macroVelocity f₀‖ ^ 2 * f₀ v) volume := by
    rw [hu₀, show (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v - 0‖ ^ 2 * f₀ v) = fun v ↦
        (1 / 2 : ℝ) * (quantumMaxwellian z₀ e₀ 1 9 v * ‖v‖ ^ 2 +
          quantumMaxwellian z₀ (-e₀) 1 9 v * ‖v‖ ^ 2) by
      ext v; dsimp [f₀]; rw [newtonTestInit_apply, sub_zero]; ring]
    exact ((integrable_norm_sq_mul_quantumMaxwellian hz₀ zero_lt_one hθz₀ e₀).add
      (integrable_norm_sq_mul_quantumMaxwellian hz₀ zero_lt_one hθz₀ (-e₀))).const_mul _
  obtain ⟨⟨zEq, T_eq⟩, ⟨hzEq, hT_eq, hmom, _⟩, _⟩ :=
    existsUnique_fermi_quantumMaxwellian_of_continuous (by norm_num : (0 : ℝ) < 9)
      hf₀_cont hf₀_pauli hf₀_int hf₀_2 (by rw [hdens₀]; exact zero_lt_one)
  rw [hu₀] at hmom
  refine ⟨z₀, zEq, T_eq, hz₀, hdens₀, hzEq, hT_eq, ⟨by norm_num, by norm_num⟩, ?_⟩
  let M_q := quantumMaxwellian zEq (0 : EuclideanSpace ℝ (Fin 3)) T_eq 9
  let rhs := fun v ↦ quantumBGKOp M_q f₀ v + newtonTestSource 1 1 v
  have hne : M_q ≠ f₀ := by
    intro heq
    let c : ℝ := max 1 (9 * z₀ + 1)
    have hc1 : 1 ≤ c := le_max_left _ _
    have hc_gt : 9 * z₀ < c := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let r : ℝ := 1 + Real.sqrt (2 * Real.log c + 4)
    have hsqrt_ge : 2 ≤ Real.sqrt (2 * Real.log c + 4) :=
      Real.le_sqrt_of_sq_le (by linarith [Real.log_nonneg hc1])
    have hr_ge : 3 ≤ r := by dsimp [r]; linarith
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
    have hM_eq : M_q (r • e₀) = M_q (r • e₁) := by
      have hn : ‖r • e₀ - (0 : EuclideanSpace ℝ (Fin 3))‖ =
          ‖r • e₁ - (0 : EuclideanSpace ℝ (Fin 3))‖ := by
        rw [sub_zero, sub_zero, norm_smul, norm_smul, he₀_norm, he₁_norm]
      simp only [M_q, quantumMaxwellian_def, hn]
    have hnorm0 : ‖r • e₀ - e₀‖ ^ 2 = (r - 1) ^ 2 := by
      rw [show r • e₀ - e₀ = (r - 1) • e₀ by module, norm_smul,
        Real.norm_of_nonneg (by linarith), he₀_norm, mul_one]
    have hnorm1_sub : ‖r • e₁ - e₀‖ ^ 2 = r ^ 2 + 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [e₀, e₁, EuclideanSpace.single]; ring
    have hnorm1_add : ‖r • e₁ - (-e₀)‖ ^ 2 = r ^ 2 + 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [e₀, e₁, EuclideanSpace.single]; ring
    have hr_sq : (r - 1) ^ 2 = 2 * Real.log c + 4 := by
      dsimp [r]; rw [add_sub_cancel_left, Real.sq_sqrt (by linarith [Real.log_nonneg hc1])]
    have hexp_ge_c : c < Real.exp ((r - 1) ^ 2 / 2) := by
      rw [hr_sq, show (2 * Real.log c + 4) / 2 = Real.log c + 2 by ring, Real.exp_add,
        Real.exp_log (by linarith)]
      nlinarith [Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)]
    have hterm_gt9 : 9 < z₀⁻¹ * Real.exp ((r - 1) ^ 2 / 2) :=
      ((lt_inv_mul_iff₀ hz₀).mpr (by linarith)).trans
        (mul_lt_mul_of_pos_left hexp_ge_c (inv_pos.mpr hz₀))
    have hexp_split : Real.exp ((r ^ 2 + 1) / 2) =
        Real.exp ((r - 1) ^ 2 / 2) * Real.exp r := by rw [← Real.exp_add]; congr 1; ring
    have hden_lt : 2 * (z₀⁻¹ * Real.exp ((r - 1) ^ 2 / 2) + 9) <
        z₀⁻¹ * Real.exp ((r ^ 2 + 1) / 2) + 9 := by
      rw [hexp_split]
      have hmul4 : 4 * (z₀⁻¹ * Real.exp ((r - 1) ^ 2 / 2)) ≤
          z₀⁻¹ * (Real.exp ((r - 1) ^ 2 / 2) * Real.exp r) := by
        calc 4 * (z₀⁻¹ * Real.exp ((r - 1) ^ 2 / 2))
            ≤ Real.exp r * (z₀⁻¹ * Real.exp ((r - 1) ^ 2 / 2)) :=
              mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp r]) (by positivity)
          _ = z₀⁻¹ * (Real.exp ((r - 1) ^ 2 / 2) * Real.exp r) := by ring
      linarith
    have hinv_lt : (z₀⁻¹ * Real.exp ((r ^ 2 + 1) / 2) + 9)⁻¹ <
        (1 / 2 : ℝ) * (z₀⁻¹ * Real.exp ((r - 1) ^ 2 / 2) + 9)⁻¹ := by
      have hinv := inv_strictAnti₀ (by positivity : 0 < 2 * (z₀⁻¹ * Real.exp ((r - 1) ^ 2 / 2) + 9))
        hden_lt
      rwa [mul_inv, show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num] at hinv
    have hf1_eq : f₀ (r • e₁) = (z₀⁻¹ * Real.exp ((r ^ 2 + 1) / 2) + 9)⁻¹ := by
      dsimp [f₀]; rw [newtonTestInit_apply, quantumMaxwellian_def, quantumMaxwellian_def,
        hnorm1_sub, hnorm1_add]; simp only [mul_one]; ring
    have hpos_other := quantumMaxwellian_pos hz₀ zero_lt_one hθz₀ (-e₀) (r • e₀)
    have hf0_gt : f₀ (r • e₁) < f₀ (r • e₀) := by
      rw [hf1_eq]; dsimp [f₀]; rw [newtonTestInit_apply, quantumMaxwellian_def, hnorm0, mul_one]
      linarith
    have hfeq : f₀ (r • e₀) = f₀ (r • e₁) := by rw [← heq, hM_eq]
    linarith
  have hθzEq : 0 < zEq⁻¹ + (9 : ℝ) := by positivity
  have hMq_int : Integrable M_q volume :=
    integrable_quantumMaxwellian hzEq hT_eq hθzEq (0 : EuclideanSpace ℝ (Fin 3))
  have hMq_v : Integrable (fun v ↦ M_q v • v) volume :=
    integrable_smul_quantumMaxwellian_general hzEq hT_eq hθzEq 0
  have hMq_2 : Integrable (fun v ↦ M_q v * ‖v‖ ^ 2) volume :=
    integrable_norm_sq_mul_quantumMaxwellian hzEq hT_eq hθzEq 0
  have hf₀_v : Integrable (fun v ↦ f₀ v • v) volume := integrable_smul_newtonTestInit hz₀ hθz₀
  have hf₀_2' : Integrable (fun v ↦ f₀ v * ‖v‖ ^ 2) volume := by
    rw [hu₀] at hf₀_2
    exact hf₀_2.congr (Eventually.of_forall fun _ ↦ by dsimp only; rw [sub_zero, mul_comm])
  have hS_int := integrable_newtonTestSource zero_lt_one zero_lt_one
  have hS_v := integrable_smul_newtonTestSource zero_lt_one zero_lt_one
  have hS_2 := integrable_norm_sq_newtonTestSource zero_lt_one zero_lt_one
  have hbgk_int : Integrable (fun v ↦ quantumBGKOp M_q f₀ v) volume :=
    (hMq_int.sub hf₀_int).congr (Eventually.of_forall fun v ↦ by simp [quantumBGKOp_apply])
  have hbgk_v : Integrable (fun v ↦ quantumBGKOp M_q f₀ v • v) volume :=
    (hMq_v.sub hf₀_v).congr (Eventually.of_forall fun v ↦ by simp [quantumBGKOp_apply, sub_smul])
  have hbgk_2 : Integrable (fun v ↦ quantumBGKOp M_q f₀ v * ‖v‖ ^ 2) volume :=
    (hMq_2.sub hf₀_2').congr (Eventually.of_forall fun v ↦ by simp [quantumBGKOp_apply, sub_mul])
  refine ⟨hmom, hne, ?_, ?_, ?_⟩
  · change (∫ v, quantumBGKOp M_q f₀ v + newtonTestSource 1 1 v) = 1
    rw [integral_add hbgk_int hS_int, integral_quantumBGKOp_eq_zero hmom hMq_int hf₀_int, zero_add,
      ← macroDensity_def, macroDensity_newtonTestSource zero_lt_one zero_lt_one]
  · change (∫ v, (quantumBGKOp M_q f₀ v + newtonTestSource 1 1 v) • v) = 0
    rw [show (fun v ↦ (quantumBGKOp M_q f₀ v + newtonTestSource 1 1 v) • v) =
        fun v ↦ quantumBGKOp M_q f₀ v • v + newtonTestSource 1 1 v • v from
      funext fun v ↦ add_smul _ _ v, integral_add hbgk_v hS_v,
      integral_quantumBGKOp_smul_eq_zero hmom hMq_v hf₀_v,
      integral_smul_newtonTestSource zero_lt_one zero_lt_one, zero_add]
  · change (1 / 2 : ℝ) * ∫ v, ‖v‖ ^ 2 * (quantumBGKOp M_q f₀ v + newtonTestSource 1 1 v) =
      (3 / 2 : ℝ) * 1 * 1
    rw [show (fun v ↦ ‖v‖ ^ 2 * (quantumBGKOp M_q f₀ v + newtonTestSource 1 1 v)) =
        fun v ↦ quantumBGKOp M_q f₀ v * ‖v‖ ^ 2 + ‖v‖ ^ 2 * newtonTestSource 1 1 v from
      funext fun v ↦ by ring, integral_add hbgk_2 hS_2,
      integral_quantumBGKOp_mul_norm_sq_eq_zero hmom hMq_int hf₀_int hMq_v hf₀_v hMq_2 hf₀_2',
      zero_add, half_integral_norm_sq_newtonTestSource zero_lt_one zero_lt_one]

end Papers.arxiv_2312_16585
