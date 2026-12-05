module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Melnykova, Patricia Reynaud-Bouret,
   Adeline Samson, "Non-asymptotic statistical test of the diffusion coefficient of stochastic
   differential equations", arXiv:2307.10888 (v1), https://arxiv.org/abs/2307.10888. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_10888.Defs
public import Papers.arxiv_2307_10888.OneDimNoncentered
public import Papers.arxiv_2307_10888.OneDimCentered
public import Papers.arxiv_2307_10888.OneDimUnknownDrift
public import Papers.arxiv_2307_10888.TwoDimKnownDrift
public import Papers.arxiv_2307_10888.TwoDimUnknownDriftPower
public import Papers.arxiv_2307_10888.MultipleTesting

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Probability.Distributions.NoncentralChiSquared.Quantile
import TauCeti.Probability.Distributions.NoncentralChiSquared.StochasticOrder
import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.PathwiseFlow

/-!
# Separation-Rate Display, Strict-Conservativeness Witness, and Intended-Domain Witnesses

Section 3.2 separation-rate expansion (`main_arxiv.tex` `L711`), an explicit genuine 2D SDE
counterexample showing `thm:2d_test` (`L660`) has Type I error strictly less than `α` (not equal
to `α`), and joint non-vacuity witnesses on concrete Brownian-motion SDE carriers for Sections
2.1–2.4, 3.2, 3.3, and 4, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2307.10888».cond_2d_power_firstOrder_eq` and `cond_2d_power_approx_bounds`:
  Section 3.2 first-order `1 / √n` separation-rate expansion (`main_arxiv.tex` `L711`) and
  two-sided comparison with condition `(eq:cond_2d_power)`.
* `Papers.«arxiv-2307.10888».exists_testCentered2DReject_typeI_lt_alpha`: concrete 2D SDE with
  non-zero sinusoidal drift satisfying all hypotheses of `thm:2d_test` whose Type I error is
  strictly below `α`.
* `Papers.«arxiv-2307.10888».witness_1d_time_drift_tests`: joint witness on a standard Brownian
  motion for `prop_separability_typeI`/`typeII` (plus Marcum Q representation),
  `prop_centeredstat_driftknown_typeI`/`typeII`, and
  `prop_centeredstat_driftunknown_typeI`/`typeII`.
* `Papers.«arxiv-2307.10888».witness_1d_state_dependent_drift_test`: joint witness on the
  nonlinear autonomous SDE `dX_t = sin(X_t) dt + σ dW_t` (`ProbabilityTheory.pathwiseFlow`) with
  Euler–Maruyama approximation satisfying `(A1)` and `prop_process_dependent_drift_typeI`/`typeII`.
* `Papers.«arxiv-2307.10888».witness_2d_known_drift_test`: joint witness on a 2D standard Brownian
  motion (`n = 200`, sinusoidal drift) for `thm:2d_test` Type I and Type II bounds.
* `Papers.«arxiv-2307.10888».witness_2d_unknown_drift_typeII`: intended-domain witness on a 2D
  standard Brownian motion (`n = 405`, `nₑ = 4`, sinusoidal basis `f(s) = (sin s, cos s)`) for
  `thm:2d_test_unknown drift` Type II error control (`measureReal_not_testEst2DReject_le_beta`).
* `Papers.«arxiv-2307.10888».witness_3d_bonferroni_multiple_testing`: joint witness on a 3D
  standard Brownian motion (`d = 3`) for Section 4 Bonferroni family-wise Type I control.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2307.10888v1`): Sections 2.1–2.4, 3.2
  (`L650–714`), 3.3 (`L801–824`), and 4 (`L829–858`).

## Formalization notes

* `exists_testCentered2DReject_typeI_lt_alpha` witnesses that the conservative Chebyshev threshold
  in `thm:2d_test` (`L660`) gives Type I error `≤ α` rather than exact equality `= α`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2307_10888

/-! ### Section 3.2 separation-rate display (`main_arxiv.tex` `L711`) -/

/-- Exact algebraic identity matching the Section 3.2 separation-rate display (`L711`):
expanding `(√(10 / (n α)) + 1) * (1 + 2 √(-(6 / n) log β))` yields
`1 + (1 / √n) (√(10 / α) + 2 √(-6 log β)) + (4 / n) √(-15 log β / α)`. -/
theorem cond_2d_power_firstOrder_eq {n : ℕ} (hn : 1 ≤ n) {α β : ℝ}
    (hα : 0 < α) (hβ : β ∈ Ioo (0 : ℝ) 1) :
    (√(10 / ((n : ℝ) * α)) + 1) * (1 + 2 * √(-(6 / (n : ℝ)) * Real.log β)) =
      1 + (1 / √(n : ℝ)) * (√(10 / α) + 2 * √(-6 * Real.log β)) +
        (4 / (n : ℝ)) * √(-15 * Real.log β / α) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_neg : Real.log β < 0 := Real.log_neg hβ.1 hβ.2
  have h10α_nn : 0 ≤ 10 / α := div_nonneg (by norm_num) hα.le
  have h6β_nn : 0 ≤ -6 * Real.log β := by linarith
  have hterm1 : √(10 / ((n : ℝ) * α)) = (1 / √(n : ℝ)) * √(10 / α) := by
    rw [show 10 / ((n : ℝ) * α) = (10 / α) / (n : ℝ) by ring,
      Real.sqrt_div h10α_nn, one_div_mul_eq_div]
  have hterm2 : √(-(6 / (n : ℝ)) * Real.log β) = (1 / √(n : ℝ)) * √(-6 * Real.log β) := by
    rw [show -(6 / (n : ℝ)) * Real.log β = (-6 * Real.log β) / (n : ℝ) by ring,
      Real.sqrt_div h6β_nn, one_div_mul_eq_div]
  have hprod :
      2 * √(10 / ((n : ℝ) * α)) * √(-(6 / (n : ℝ)) * Real.log β) =
        (4 / (n : ℝ)) * √(-15 * Real.log β / α) := by
    rw [hterm1, hterm2]
    have hsqn : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hmul_sqrt : √(10 / α) * √(-6 * Real.log β) = 2 * √(-15 * Real.log β / α) := by
      rw [← Real.sqrt_mul h10α_nn,
        show (10 / α) * (-6 * Real.log β) = (2 : ℝ) ^ 2 * (-15 * Real.log β / α) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    calc 2 * ((1 / √(n : ℝ)) * √(10 / α)) * ((1 / √(n : ℝ)) * √(-6 * Real.log β))
        = (2 / (√(n : ℝ) * √(n : ℝ))) * (√(10 / α) * √(-6 * Real.log β)) := by ring
      _ = (2 / (n : ℝ)) * (2 * √(-15 * Real.log β / α)) := by rw [hsqn, hmul_sqrt]
      _ = (4 / (n : ℝ)) * √(-15 * Real.log β / α) := by ring
  calc (√(10 / ((n : ℝ) * α)) + 1) * (1 + 2 * √(-(6 / (n : ℝ)) * Real.log β))
      = 1 + (√(10 / ((n : ℝ) * α)) + 2 * √(-(6 / (n : ℝ)) * Real.log β)) +
          2 * √(10 / ((n : ℝ) * α)) * √(-(6 / (n : ℝ)) * Real.log β) := by ring
    _ = 1 + (1 / √(n : ℝ)) * (√(10 / α) + 2 * √(-6 * Real.log β)) +
          (4 / (n : ℝ)) * √(-15 * Real.log β / α) := by
        rw [hprod, hterm1, hterm2]; ring

/-- Two-sided approximation bounds comparing condition `(eq:cond_2d_power)` (`L664`) to its
Section 3.2 `1 / √n` separation-rate expansion (`L711`): for `n > 24 (-log β)` the exact
threshold dominates the `L711` first-order expansion, and for `n ≥ 96 (-log β)` it is bounded
above with at most a factor-of-2 increase in the `log β` term. -/
theorem cond_2d_power_approx_bounds {n : ℕ} (hn : 1 ≤ n) {σ₁₀ σ₂₀ α β : ℝ}
    (hα : 0 < α) (hβ : β ∈ Ioo (0 : ℝ) 1) (hnβ : (n : ℝ) > 24 * (-Real.log β)) :
    σ₁₀ ^ 2 * σ₂₀ ^ 2 *
        (1 + (1 / √(n : ℝ)) * (√(10 / α) + 2 * √(-6 * Real.log β)) +
          (4 / (n : ℝ)) * √(-15 * Real.log β / α)) ≤
      σ₁₀ ^ 2 * σ₂₀ ^ 2 * (√(10 / ((n : ℝ) * α)) + 1) /
        (1 - 2 * √(-(6 / (n : ℝ)) * Real.log β)) ∧
    ((n : ℝ) ≥ 96 * (-Real.log β) →
      σ₁₀ ^ 2 * σ₂₀ ^ 2 * (√(10 / ((n : ℝ) * α)) + 1) /
          (1 - 2 * √(-(6 / (n : ℝ)) * Real.log β)) ≤
        σ₁₀ ^ 2 * σ₂₀ ^ 2 * (√(10 / ((n : ℝ) * α)) + 1) *
          (1 + 4 * √(-(6 / (n : ℝ)) * Real.log β))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_neg : Real.log β < 0 := Real.log_neg hβ.1 hβ.2
  have harg_nn : 0 ≤ -(6 / (n : ℝ)) * Real.log β := by
    rw [neg_mul, ← mul_neg]
    exact mul_nonneg (div_nonneg (by norm_num) hn_pos.le) (by linarith)
  let u : ℝ := 2 * √(-(6 / (n : ℝ)) * Real.log β)
  have hu_nn : 0 ≤ u := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hu_sq_eq : u ^ 2 = 24 * (-Real.log β) / (n : ℝ) := by
    simp only [u, mul_pow, Real.sq_sqrt harg_nn]
    ring
  have hu_lt : u < 1 := by
    have hsq : u ^ 2 < 1 := by
      rw [hu_sq_eq, div_lt_one hn_pos]
      exact hnβ
    nlinarith
  have hden_pos : 0 < 1 - u := sub_pos.mpr hu_lt
  have hpref_nn : 0 ≤ σ₁₀ ^ 2 * σ₂₀ ^ 2 * (√(10 / ((n : ℝ) * α)) + 1) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
  constructor
  · rw [← cond_2d_power_firstOrder_eq hn hα hβ, ← mul_assoc]
    change σ₁₀ ^ 2 * σ₂₀ ^ 2 * (√(10 / ((n : ℝ) * α)) + 1) * (1 + u) ≤
      σ₁₀ ^ 2 * σ₂₀ ^ 2 * (√(10 / ((n : ℝ) * α)) + 1) / (1 - u)
    rw [le_div_iff₀ hden_pos, mul_assoc]
    have hmul1 : (1 + u) * (1 - u) ≤ 1 := by nlinarith [sq_nonneg u]
    simpa [mul_one] using mul_le_mul_of_nonneg_left hmul1 hpref_nn
  · intro hn96
    have hrhs_eq : (1 + 4 * √(-(6 / (n : ℝ)) * Real.log β)) = 1 + 2 * u := by
      simp only [u]; ring
    rw [hrhs_eq]
    change σ₁₀ ^ 2 * σ₂₀ ^ 2 * (√(10 / ((n : ℝ) * α)) + 1) / (1 - u) ≤
      σ₁₀ ^ 2 * σ₂₀ ^ 2 * (√(10 / ((n : ℝ) * α)) + 1) * (1 + 2 * u)
    have hu_half : u ≤ 1 / 2 := by
      have hsq : u ^ 2 ≤ (1 / 2) ^ 2 := by
        rw [hu_sq_eq, div_le_iff₀ hn_pos]
        linarith
      nlinarith
    rw [div_le_iff₀ hden_pos]
    have hmul2 : 1 ≤ (1 + 2 * u) * (1 - u) := by nlinarith
    nlinarith

/-! ### Strict conservativeness counterexample to literal `= α` in `thm:2d_test` (`L660`) -/

/-- **Counterexample to literal Type I equality in `thm:2d_test` (`L660`)**: on a genuine 2D
time-drift SDE with non-zero sinusoidal drift `b(s) = (sin s, cos s)`, `n = 2` (`Even 2`),
`Δ = 1`, `σ₁ = σ₂ = σ₁₀ = σ₂₀ = 1`, and `α = 1 / 2 ∈ (0, 1)`, all hypotheses of `thm:2d_test`
hold while `P.real {ω | testCentered2DReject b 2 1 1 1 (1 / 2) X ω} < 1 / 2`. -/
theorem exists_testCentered2DReject_typeI_lt_alpha :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
      (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
      (b : ℝ → EuclideanSpace ℝ (Fin 2)),
      IsStandardBrownianVec W P ∧
      (∀ s, b s 0 = Real.sin s ∧ b s 1 = Real.cos s) ∧
      IsTimeDriftSDE2D X 0 b 1 1 W ∧
      P.real {ω | testCentered2DReject b 2 (1 : ℝ≥0) 1 1 (1 / 2) X ω} < 1 / 2 := by
  obtain ⟨Ω, mΩ, P, W, hW⟩ := exists_isStandardBrownianVec 2
  let b : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ WithLp.toLp 2 ![Real.sin s, Real.cos s]
  let X : ℝ → Ω → EuclideanSpace ℝ (Fin 2) :=
    fun t ω ↦ WithLp.toLp 2
      ![(∫ s in (0 : ℝ)..t, Real.sin s) + W t ω 0,
        (∫ s in (0 : ℝ)..t, Real.cos s) + W t ω 1]
  have hX : IsTimeDriftSDE2D X 0 b 1 1 W := by
    rw [isTimeDriftSDE2D_iff]
    refine ⟨fun l a c _ _ ↦ ?_, fun t _ ω ↦ ?_⟩
    · fin_cases l <;> simp [b]
    · simp [X, b]
  refine ⟨Ω, mΩ, P, W, X, b, hW, fun s ↦ ⟨rfl, rfl⟩, hX, ?_⟩
  have hprobP : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hcdf4 := measureReal_pairDetSq2D_le hX hW (Δ := (1 : ℝ≥0)) zero_lt_one
    one_ne_zero one_ne_zero 0 (x := 4) (by norm_num)
  have hthresh : (4 : ℝ) < thresholdCentered2D 2 1 1 (1 / 2) := by
    rw [thresholdCentered2D_def]
    have hsqrt10 : (3 : ℝ) < √(10 / (((2 : ℕ) : ℝ) * (1 / 2))) := by
      have h10 : 10 / (((2 : ℕ) : ℝ) * (1 / 2)) = 10 := by norm_num
      rw [h10]
      have : √((3 : ℝ) ^ 2) < √(10 : ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at this
    linarith
  have hsub : {ω | testCentered2DReject b 2 (1 : ℝ≥0) 1 1 (1 / 2) X ω} ⊆
      {ω | pairDetSq2D X b (1 : ℝ≥0) 0 ω ≤ 4}ᶜ := by
    intro ω hω
    simp only [mem_compl_iff, mem_ofPred_eq, not_le]
    simp only [mem_ofPred_eq, testCentered2DReject_iff, statCentered2D_apply] at hω
    have hstat : (1 / (((2 : ℕ) : ℝ) / 2)) * ∑ i : Fin (2 / 2), pairDetSq2D X b (1 : ℝ≥0) i ω =
        pairDetSq2D X b (1 : ℝ≥0) 0 ω := by
      simp
    rw [hstat] at hω
    exact hthresh.trans_le hω
  have hmeas4 : MeasurableSet {ω | pairDetSq2D X b (1 : ℝ≥0) 0 ω ≤ 4} := by
    have hmeas_X : ∀ (t : ℝ) (l : Fin 2), Measurable (fun ω ↦ X t ω l) := fun t l ↦ by
      have hmW : Measurable (fun ω ↦ W t ω l) :=
        (PiLp.continuous_apply 2 _ l).measurable.comp (hW.measurable_eval t)
      fin_cases l
      · exact measurable_const.add hmW
      · exact measurable_const.add hmW
    have hmeas_incr : ∀ j l : Fin 2, Measurable (fun ω ↦ centeredIncr2D X b (1 : ℝ≥0) 0 j ω l) :=
      fun j l ↦ by
        have heq : (fun ω ↦ centeredIncr2D X b (1 : ℝ≥0) 0 j ω l) =
            fun ω ↦ (X (((2 * 0 + (j : ℕ) + 1 : ℕ) : ℝ) * (1 : ℝ≥0)) ω l -
              X (((2 * 0 + (j : ℕ) : ℕ) : ℝ) * (1 : ℝ≥0)) ω l -
              ∫ s in (((2 * 0 + (j : ℕ) : ℕ) : ℝ) * (1 : ℝ≥0))..
                (((2 * 0 + (j : ℕ) + 1 : ℕ) : ℝ) * (1 : ℝ≥0)), b s l) / √((1 : ℝ≥0) : ℝ) := by
          ext ω; simp [centeredIncr2D_apply, centeredIncr1D_apply]
        rw [heq]
        exact (((hmeas_X _ l).sub (hmeas_X _ l)).sub measurable_const).div_const _
    have hmeas_det : Measurable (pairDetSq2D X b (1 : ℝ≥0) 0) := by
      have heq : pairDetSq2D X b (1 : ℝ≥0) 0 = fun ω ↦
          (centeredIncr2D X b (1 : ℝ≥0) 0 0 ω 0 * centeredIncr2D X b (1 : ℝ≥0) 0 1 ω 1 -
            centeredIncr2D X b (1 : ℝ≥0) 0 0 ω 1 * centeredIncr2D X b (1 : ℝ≥0) 0 1 ω 0) ^ 2 := by
        ext ω; exact pairDetSq2D_apply X b (1 : ℝ≥0) 0 ω
      rw [heq]
      exact (((hmeas_incr 0 0).mul (hmeas_incr 1 1)).sub
        ((hmeas_incr 0 1).mul (hmeas_incr 1 0))).pow_const 2
    exact measurableSet_le hmeas_det measurable_const
  have hexp_lt : Real.exp (-2) < 1 / 2 := by
    rw [Real.exp_neg]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hexp_pos : 0 < Real.exp 2 := Real.exp_pos 2
    rw [inv_lt_iff_one_lt_mul₀ hexp_pos]
    linarith
  have hsqrt4 : √((4 : ℝ) / (1 ^ 2 * 1 ^ 2)) = 2 := by
    rw [show (4 : ℝ) / (1 ^ 2 * 1 ^ 2) = (2 : ℝ) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  calc P.real {ω | testCentered2DReject b 2 (1 : ℝ≥0) 1 1 (1 / 2) X ω}
      ≤ P.real {ω | pairDetSq2D X b (1 : ℝ≥0) 0 ω ≤ 4}ᶜ := measureReal_mono hsub
    _ = 1 - P.real {ω | pairDetSq2D X b (1 : ℝ≥0) 0 ω ≤ 4} := by
        rw [measureReal_compl hmeas4, probReal_univ]
    _ = Real.exp (-2) := by rw [hcdf4, hsqrt4]; ring
    _ < 1 / 2 := hexp_lt

/-! ### Private helpers for intended-domain witnesses -/

private lemma integral_cos_zero_half_pos :
    0 < ∫ s in (0 : ℝ)..(1 / 2 : ℝ), Real.cos s := by
  rw [integral_cos, Real.sin_zero, sub_zero]
  exact Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

private lemma integral_sin_zero_half_pos :
    0 < ∫ s in (0 : ℝ)..(1 / 2 : ℝ), Real.sin s := by
  rw [integral_sin, Real.cos_zero]
  have hsin_pos : 0 < Real.sin (1 / 2 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hsq : Real.sin (1 / 2 : ℝ) ^ 2 + Real.cos (1 / 2 : ℝ) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (1 / 2 : ℝ)
  have hcos_lt : Real.cos (1 / 2 : ℝ) < 1 := by
    nlinarith [sq_pos_of_pos hsin_pos, Real.cos_le_one (1 / 2 : ℝ)]
  linarith

private lemma driftBasisVec_sin_ne_zero :
    driftBasisVec Real.sin 10 (1 / 2 : ℝ) ≠ 0 := by
  intro h0
  have hval : driftBasisVec Real.sin 10 (1 / 2 : ℝ) 0 = 0 := by rw [h0]; simp
  rw [driftBasisVec_apply] at hval
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul] at hval
  have hpos : 0 < (∫ s in (0 : ℝ)..(1 / 2 : ℝ), Real.sin s) / √(1 / 2 : ℝ) :=
    div_pos integral_sin_zero_half_pos (Real.sqrt_pos.mpr (by norm_num))
  linarith

private lemma driftBasisVec_cos_ne_zero :
    driftBasisVec Real.cos 10 (1 / 2 : ℝ) ≠ 0 := by
  intro h0
  have hval : driftBasisVec Real.cos 10 (1 / 2 : ℝ) 0 = 0 := by rw [h0]; simp
  rw [driftBasisVec_apply] at hval
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul] at hval
  have hpos : 0 < (∫ s in (0 : ℝ)..(1 / 2 : ℝ), Real.cos s) / √(1 / 2 : ℝ) :=
    div_pos integral_cos_zero_half_pos (Real.sqrt_pos.mpr (by norm_num))
  linarith

private lemma driftBasisVec_const_one_ne_zero :
    driftBasisVec (fun _ : ℝ ↦ (1 : ℝ)) 10 (1 / 2 : ℝ) ≠ 0 := by
  intro h0
  have hval : driftBasisVec (fun _ : ℝ ↦ (1 : ℝ)) 10 (1 / 2 : ℝ) 0 = 0 := by rw [h0]; simp
  rw [driftBasisVec_apply] at hval
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hval
  have hpos : 0 < (1 / 2 : ℝ) / √(1 / 2 : ℝ) :=
    div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  linarith

/-! ### Intended-domain non-vacuity witnesses -/

/-- **Joint intended-domain witness for Sections 2.1, 2.2.1, and 2.3**: on a standard 1D Brownian
motion with `n = 10` (`2 * 5`, `2 ≤ 10`), `Δ = 1 / 2`, `α = 1 / 20`, `β = 1 / 10`, non-constant
sinusoidal drift `b(s) = 1 * sin s`, null parameter `σ₀ = 1`, and an explicit alternative
`σ₁ > 1`, all three 1D time-drift tests (`testNoncentered1DReject`, `testCentered1DReject`,
`testEst1DReject`) simultaneously achieve exact Type I error `1 / 20` under `H₀` and Type II error
at most `1 / 10` under `H₁`, and the Marcum Q-function formula holds at the non-centered critical
threshold. -/
theorem witness_1d_time_drift_tests :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
      (X₀ X₁ : ℝ → Ω → ℝ) (σ₁ : ℝ) (C : Matrix (Fin 10) (Fin 9) ℝ),
      IsPreBrownianReal W P ∧
      1 < σ₁ ∧
      Cᵀ * C = 1 ∧
      C * Cᵀ = 1 - estProjMatrix1D Real.sin 10 (1 / 2) ∧
      IsTimeDriftSDE1D X₀ 0 (fun s ↦ 1 * Real.sin s) 1 W ∧
      IsTimeDriftSDE1D X₁ 0 (fun s ↦ 1 * Real.sin s) σ₁ W ∧
      P.real {ω | testNoncentered1DReject (fun s ↦ 1 * Real.sin s) 10 (1 / 2) 1 (1 / 20) X₀ ω} =
        1 / 20 ∧
      P.real {ω | ¬ testNoncentered1DReject (fun s ↦ 1 * Real.sin s) 10 (1 / 2) 1 (1 / 20) X₁ ω} ≤
        1 / 10 ∧
      (let b := fun s : ℝ ↦ (1 : ℝ) * Real.sin s
       let t := thresholdNoncentered1D b 10 (1 / 2) 1 (1 / 20)
       P.real {ω | statNoncentered1D X₀ (2 * 5) (1 / 2) ω ≤ t} =
        1 - Real.exp (-(noncentrality1D b (2 * 5) (1 / 2) 1 +
            ((2 * 5 : ℕ) : ℝ) * t / 1 ^ 2) / 2) *
          ∑' r : ℕ, (√(noncentrality1D b (2 * 5) (1 / 2) 1) /
              √(((2 * 5 : ℕ) : ℝ) * t / 1 ^ 2)) ^ ((r : ℤ) + 1 - 5) *
            Real.besselI (((r : ℤ) + 1 - 5 : ℤ) : ℝ)
              (√(noncentrality1D b (2 * 5) (1 / 2) 1) *
                √(((2 * 5 : ℕ) : ℝ) * t / 1 ^ 2))) ∧
      P.real {ω | testCentered1DReject (fun s ↦ 1 * Real.sin s) 10 (1 / 2) 1 (1 / 20) X₀ ω} =
        1 / 20 ∧
      P.real {ω | ¬ testCentered1DReject (fun s ↦ 1 * Real.sin s) 10 (1 / 2) 1 (1 / 20) X₁ ω} ≤
        1 / 10 ∧
      P.real {ω | testEst1DReject C Real.sin (1 / 2) 1 (1 / 20) X₀ ω} = 1 / 20 ∧
      P.real {ω | ¬ testEst1DReject C Real.sin (1 / 2) 1 (1 / 20) X₁ ω} ≤ 1 / 10 := by
  obtain ⟨Ω, mΩ, P, Wv, hWv⟩ := exists_isStandardBrownianVec 1
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ Wv t ω 0
  have hW : IsPreBrownianReal W P := hWv.coord_preBrownian 0
  let b : ℝ → ℝ := fun s ↦ 1 * Real.sin s
  have hZ : driftBasisVec Real.sin 10 (1 / 2 : ℝ) ≠ 0 := driftBasisVec_sin_ne_zero
  obtain ⟨C, hCtC, hCCt⟩ :=
    exists_orthonormal_factor_one_sub_estProjMatrix1D Real.sin (by norm_num : 1 ≤ 10) (1 / 2) hZ
  have hα : (1 / 20 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hβ : (1 / 10 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hΔ : (0 : ℝ) < 1 / 2 := by norm_num
  let ν_nc0 := TauCeti.Probability.noncentralChiSquaredMeasure (10 : ℝ)
    (Real.toNNReal (noncentrality1D b 10 (1 / 2) 1))
  let ν_c10 := TauCeti.Probability.chiSquaredMeasure (10 : ℝ)
  let ν_c9 := TauCeti.Probability.chiSquaredMeasure ((10 : ℝ) - 1)
  let M₁ : ℝ := ν_nc0.quantile (1 - 1 / 20) /
    (TauCeti.Probability.noncentralChiSquaredMeasure (10 : ℝ) 0).quantile (1 / 10)
  let M₂ : ℝ := ν_c10.quantile (1 - 1 / 20) / ν_c10.quantile (1 / 10)
  let M₃ : ℝ := ν_c9.quantile (1 - 1 / 20) / ν_c9.quantile (1 / 10)
  let S : ℝ := max 2 (max M₁ (max M₂ M₃))
  have hS_ge2 : (2 : ℝ) ≤ S := le_max_left _ _
  let σ₁ : ℝ := √S
  have hσ₁_sq : σ₁ ^ 2 = S := Real.sq_sqrt (by linarith)
  have hσ₁_gt1 : 1 < σ₁ := by
    have : √(1 : ℝ) < √S := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    simpa using this
  have hσ₁_ne : σ₁ ≠ 0 := by linarith
  let X₀ : ℝ → Ω → ℝ := fun t ω ↦ (∫ s in (0 : ℝ)..t, b s) + 1 * W t.toNNReal ω
  let X₁ : ℝ → Ω → ℝ := fun t ω ↦ (∫ s in (0 : ℝ)..t, b s) + σ₁ * W t.toNNReal ω
  have hX₀ : IsTimeDriftSDE1D X₀ 0 b 1 W :=
    isTimeDriftSDE1D_iff.mpr ⟨fun a c _ _ ↦ by simp [b], fun t _ ω ↦ by simp [X₀]⟩
  have hX₁ : IsTimeDriftSDE1D X₁ 0 b σ₁ W :=
    isTimeDriftSDE1D_iff.mpr ⟨fun a c _ _ ↦ by simp [b], fun t _ ω ↦ by simp [X₁]⟩
  have hlam0_pos : 0 < noncentrality1D b (2 * 5) (1 / 2) 1 := by
    rw [noncentrality1D_def]
    refine div_pos ?_ (by norm_num)
    let term : Fin 10 → ℝ := fun i ↦
      (∫ s in ((i : ℝ) * (1 / 2))..(((i : ℕ) + 1 : ℝ) * (1 / 2)), b s) ^ 2
    have h0_pos : 0 < term 0 := by
      have hint : (∫ s in (((0 : Fin 10) : ℝ) * (1 / 2))..
          ((((0 : Fin 10) : ℕ) + 1 : ℝ) * (1 / 2)), b s) =
          ∫ s in (0 : ℝ)..(1 / 2), Real.sin s := by simp [b]
      dsimp only [term]
      rw [hint]
      exact sq_pos_of_pos integral_sin_zero_half_pos
    exact lt_of_lt_of_le h0_pos
      (Finset.single_le_sum (f := term) (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 10)))
  have hthresh_pos : 0 < thresholdNoncentered1D b 10 (1 / 2) 1 (1 / 20) := by
    rw [thresholdNoncentered1D_def]
    refine mul_pos (by norm_num) ?_
    exact TauCeti.Probability.quantile_noncentralChiSquaredMeasure_pos (by norm_num)
      ⟨by norm_num, by norm_num⟩ (by norm_num)
  refine ⟨Ω, mΩ, P, W, X₀, X₁, σ₁, C, hW, hσ₁_gt1, hCtC, hCCt, hX₀, hX₁,
    prop_separability_typeI hX₀ hW hΔ one_ne_zero (by norm_num) hα, ?_,
    measureReal_statNoncentered1D_le_marcumQ hX₀ hW hΔ one_ne_zero (m := 5) (by norm_num)
      hlam0_pos hthresh_pos,
    prop_centeredstat_driftknown_typeI hX₀ hW hΔ one_ne_zero (by norm_num) hα, ?_,
    prop_centeredstat_driftunknown_typeI hX₀ hW hΔ one_ne_zero (by norm_num) hZ hCtC hCCt hα, ?_⟩
  · rw [prop_separability_typeII hX₁ hW hΔ one_ne_zero hσ₁_ne (by norm_num) hα hβ]
    have hq0_pos : 0 <
        (TauCeti.Probability.noncentralChiSquaredMeasure (10 : ℝ) 0).quantile (1 / 10) :=
      TauCeti.Probability.quantile_noncentralChiSquaredMeasure_pos (by norm_num) hβ
        (by norm_num)
    have hq_mono :
        (TauCeti.Probability.noncentralChiSquaredMeasure (10 : ℝ) 0).quantile (1 / 10) ≤
          (TauCeti.Probability.noncentralChiSquaredMeasure (10 : ℝ)
            (Real.toNNReal (noncentrality1D b 10 (1 / 2) σ₁))).quantile (1 / 10) :=
      TauCeti.Probability.quantile_noncentralChiSquaredMeasure_le (by norm_num) le_rfl
        (NNReal.zero_le_coe) hβ
    have hq1_nn : 0 ≤ ν_nc0.quantile (1 - 1 / 20) :=
      (TauCeti.Probability.quantile_noncentralChiSquaredMeasure_pos (by norm_num)
        ⟨by norm_num, by norm_num⟩ (by norm_num)).le
    have hdiv_le :
        1 ^ 2 * (ν_nc0.quantile (1 - 1 / 20) /
          (TauCeti.Probability.noncentralChiSquaredMeasure (10 : ℝ)
            (Real.toNNReal (noncentrality1D b 10 (1 / 2) σ₁))).quantile (1 / 10)) ≤ M₁ := by
      rw [one_pow, one_mul]
      exact div_le_div_of_nonneg_left hq1_nn hq0_pos hq_mono
    have hM₁_le : M₁ ≤ S := le_trans (le_max_left _ _) (le_max_right _ _)
    change 1 ^ 2 * (ν_nc0.quantile (1 - 1 / 20) /
      (TauCeti.Probability.noncentralChiSquaredMeasure ((10 : ℕ) : ℝ)
        (Real.toNNReal (noncentrality1D b 10 (1 / 2) σ₁))).quantile (1 / 10)) ≤ σ₁ ^ 2
    norm_num at hdiv_le ⊢
    linarith [hσ₁_sq]
  · rw [prop_centeredstat_driftknown_typeII hX₁ hW hΔ one_ne_zero hσ₁_ne (by norm_num) hα hβ]
    have hM₂_le : M₂ ≤ S :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
    change M₂ * 1 ^ 2 ≤ σ₁ ^ 2
    linarith [hσ₁_sq]
  · rw [prop_centeredstat_driftunknown_typeII hX₁ hW hΔ one_ne_zero hσ₁_ne (by norm_num)
      hZ hCtC hCCt hα hβ]
    have hM₃_le : M₃ ≤ S :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
    change 1 ^ 2 * M₃ ≤ σ₁ ^ 2
    linarith [hσ₁_sq]

/-- **Joint intended-domain witness for Section 2.2.2 (`prop:process_dependent_drift`)**: on a
standard Brownian motion, the genuine nonlinear autonomous SDE `dX_t = sin(X_t) dt + σ dW_t`
constructed via `ProbabilityTheory.pathwiseFlow` satisfies `IsStateDriftSDE1D` and `(A1)`
(`ApproxDriftErrorBound`) with Euler–Maruyama scheme `A(x, y) = Δ sin x` and `K = 2`, achieving
simultaneous Type I (`≤ 1 / 20`) and Type II (`≤ 1 / 10`) guarantees. -/
theorem witness_1d_state_dependent_drift_test :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
      (X₀ X₁ : ℝ → Ω → ℝ) (σ₁ : ℝ),
      IsPreBrownianReal W P ∧
      1 < σ₁ ∧
      IsStateDriftSDE1D X₀ 0 Real.sin 1 W ∧
      IsStateDriftSDE1D X₁ 0 Real.sin σ₁ W ∧
      ApproxDriftErrorBound P X₀ Real.sin (fun x _ ↦ (1 / 100 : ℝ) * Real.sin x) 10 (1 / 100) 2 ∧
      ApproxDriftErrorBound P X₁ Real.sin (fun x _ ↦ (1 / 100 : ℝ) * Real.sin x) 10 (1 / 100) 2 ∧
      P.real {ω | testApprox1DReject (fun x _ ↦ (1 / 100 : ℝ) * Real.sin x) 10 (1 / 100) 1
        (1 / 20) (1 / 2) 2 X₀ ω} ≤ 1 / 20 ∧
      P.real {ω | ¬ testApprox1DReject (fun x _ ↦ (1 / 100 : ℝ) * Real.sin x) 10 (1 / 100) 1
        (1 / 20) (1 / 2) 2 X₁ ω} ≤ 1 / 10 := by
  obtain ⟨Ω, mΩ, P, Wv, hWv⟩ := exists_isStandardBrownianVec 1
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ Wv t ω 0
  have hW : IsPreBrownianReal W P := hWv.coord_preBrownian 0
  have hw_cont : ∀ (σ : ℝ) (ω : Ω), Continuous (fun t : ℝ ↦ σ * W t.toNNReal ω) := fun σ ω ↦ by
    rw [show (fun t : ℝ ↦ σ * W t.toNNReal ω) = fun t : ℝ ↦ σ * Wv (max t 0) ω 0 by
      ext t; simp [W, Real.coe_toNNReal']]
    exact continuous_const.mul
      (((PiLp.continuous_apply 2 _ 0).comp (hWv.continuous_path ω)).comp
        (continuous_id.max continuous_const))
  have hw_zero : ∀ (σ : ℝ) (ω : Ω), σ * W 0 ω = 0 := fun σ ω ↦ by
    simp [W, hWv.init_zero ω]
  let mkX : ℝ → ℝ → Ω → ℝ :=
    fun σ t ω ↦ pathwiseFlow Real.sin (fun s ↦ σ * W s.toNNReal ω) 0 t
  have hSDE : ∀ σ : ℝ, IsStateDriftSDE1D (mkX σ) 0 Real.sin σ W := fun σ ↦ by
    rw [isStateDriftSDE1D_iff]
    refine ⟨fun t ω _ ↦ ?_, fun t _ ω ↦ ?_⟩
    · have hc : Continuous (fun s ↦ Real.sin (mkX σ s ω)) :=
        Real.continuous_sin.comp (continuous_pathwiseFlow Real.sin (hw_cont σ ω) 0)
      exact hc.intervalIntegrable 0 t
    · have heq := pathwiseFlow_eq_integral Real.lipschitzWith_sin (hw_cont σ ω) 0 t
      simpa [mkX, hw_zero σ ω] using heq
  have hApprox : ∀ σ : ℝ,
      ApproxDriftErrorBound P (mkX σ) Real.sin
        (fun x _ ↦ (1 / 100 : ℝ) * Real.sin x) 10 (1 / 100) 2 := fun σ ↦ by
    rw [approxDriftErrorBound_iff]
    refine Filter.Eventually.of_forall fun ω t _ ↦ ?_
    have hint_le : |∫ s in t..(t + 1 / 100), Real.sin (mkX σ s ω)| ≤ 1 / 100 := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun s ↦ Real.sin (mkX σ s ω)) (a := t) (b := t + 1 / 100) (C := 1)
        fun s _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one (mkX σ s ω)
      rw [Real.norm_eq_abs, one_mul,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ t + 1 / 100 - t)] at hnorm
      linarith
    have hterm_le : |(1 / 100 : ℝ) * Real.sin (mkX σ t ω)| ≤ 1 / 100 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
      nlinarith [Real.abs_sin_le_one (mkX σ t ω)]
    calc |(∫ s in t..(t + 1 / 100), Real.sin (mkX σ s ω)) -
            (1 / 100 : ℝ) * Real.sin (mkX σ t ω)|
        ≤ |∫ s in t..(t + 1 / 100), Real.sin (mkX σ s ω)| +
            |(1 / 100 : ℝ) * Real.sin (mkX σ t ω)| := abs_sub _ _
      _ ≤ (1 / 100 : ℝ) * 2 := by linarith
  let ν := TauCeti.Probability.chiSquaredMeasure ((10 : ℕ) : ℝ)
  let B : ℝ := ((1 + (1 / 2 : ℝ)) / (1 - 1 / 2)) *
      (ν.quantile (1 - 1 / 20) / ν.quantile (1 / 10)) * 1 ^ 2 +
    (2 / ((1 / 2 : ℝ) * (1 - 1 / 2))) *
      (((10 : ℕ) : ℝ) * (1 / 100) * 2 ^ 2 / ν.quantile (1 / 10))
  let S : ℝ := max 2 B
  let σ₁ : ℝ := √S
  have hS_ge2 : (2 : ℝ) ≤ S := le_max_left _ _
  have hσ₁_sq : σ₁ ^ 2 = S := Real.sq_sqrt (by linarith)
  have hσ₁_gt1 : 1 < σ₁ := by
    have : √(1 : ℝ) < √S := Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    simpa using this
  have hsep : B ≤ σ₁ ^ 2 := by linarith [hσ₁_sq, le_max_right (2 : ℝ) B]
  refine ⟨Ω, mΩ, P, W, mkX 1, mkX σ₁, σ₁, hW, hσ₁_gt1, hSDE 1, hSDE σ₁, hApprox 1, hApprox σ₁,
    prop_process_dependent_drift_typeI (hSDE 1) hW (hApprox 1) (by norm_num) one_ne_zero
      (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩,
    prop_process_dependent_drift_typeII (hSDE σ₁) hW (hApprox σ₁) (by norm_num) (by linarith)
      (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hsep⟩

/-- **Joint intended-domain witness for Section 3.2 (`thm:2d_test`)**: on a standard 2D Brownian
motion with `n = 200` (`Even 200` and `200 > 24 * (-log (1 / 10))`), `Δ = 1 / 2`, `α = 1 / 20`,
`β = 1 / 10`, non-zero drift `b(s) = (sin s, cos s)`, null scales `(σ₁₀, σ₂₀) = (1, 2)`, and an
explicit alternative `(σ₁, σ₂)` satisfying `(eq:cond_2d_power)`, both Type I (`≤ 1 / 20`) and
Type II (`≤ 1 / 10`) guarantees hold simultaneously. -/
theorem witness_2d_known_drift_test :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W X₀ X₁ : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
      (b : ℝ → EuclideanSpace ℝ (Fin 2)) (σ₁ σ₂ : ℝ),
      IsStandardBrownianVec W P ∧
      (∀ s, b s 0 = Real.sin s ∧ b s 1 = Real.cos s) ∧
      (200 : ℝ) > 24 * (-Real.log (1 / 10)) ∧
      1 ^ 2 * 2 ^ 2 < σ₁ ^ 2 * σ₂ ^ 2 ∧
      IsTimeDriftSDE2D X₀ 0 b 1 2 W ∧
      IsTimeDriftSDE2D X₁ 0 b σ₁ σ₂ W ∧
      P.real {ω | testCentered2DReject b 200 (1 / 2 : ℝ≥0) 1 2 (1 / 20) X₀ ω} ≤ 1 / 20 ∧
      P.real {ω | ¬ testCentered2DReject b 200 (1 / 2 : ℝ≥0) 1 2 (1 / 20) X₁ ω} ≤
        1 / 10 := by
  obtain ⟨Ω, mΩ, P, W, hW⟩ := exists_isStandardBrownianVec 2
  let b : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ WithLp.toLp 2 ![Real.sin s, Real.cos s]
  have hnβ : ((200 : ℕ) : ℝ) > 24 * (-Real.log (1 / 10)) := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp4 : (10 : ℝ) < Real.exp 4 := by
      have hpow4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hexp1 4
      have hpow_eq : (Real.exp 1) ^ 4 = Real.exp 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hlog10 : Real.log 10 < 4 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp4
    have hneg_log : -Real.log (1 / 10 : ℝ) = Real.log 10 := by
      rw [one_div, Real.log_inv, neg_neg]
    norm_num [hneg_log]
    linarith
  let R : ℝ := 1 ^ 2 * 2 ^ 2 * (√(10 / (((200 : ℕ) : ℝ) * (1 / 20))) + 1) /
    (1 - 2 * √(-(6 / ((200 : ℕ) : ℝ)) * Real.log (1 / 10)))
  have hlog_neg : Real.log (1 / 10 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have harg_nn : 0 ≤ -(6 / ((200 : ℕ) : ℝ)) * Real.log (1 / 10) := by
    norm_num at hlog_neg ⊢; linarith
  have hden_pos : 0 < 1 - 2 * √(-(6 / ((200 : ℕ) : ℝ)) * Real.log (1 / 10)) := by
    have hsq : (2 * √(-(6 / ((200 : ℕ) : ℝ)) * Real.log (1 / 10))) ^ 2 < 1 := by
      rw [mul_pow, Real.sq_sqrt harg_nn]
      norm_num at hnβ ⊢
      linarith
    nlinarith [Real.sqrt_nonneg (-(6 / ((200 : ℕ) : ℝ)) * Real.log (1 / 10))]
  have hden_le1 : 1 - 2 * √(-(6 / ((200 : ℕ) : ℝ)) * Real.log (1 / 10)) ≤ 1 := by
    linarith [Real.sqrt_nonneg (-(6 / ((200 : ℕ) : ℝ)) * Real.log (1 / 10))]
  have hR_gt4 : 4 < R := by
    have hnum_gt4 : 4 < 1 ^ 2 * 2 ^ 2 * (√(10 / (((200 : ℕ) : ℝ) * (1 / 20))) + 1) := by
      have : 0 < √(10 / (((200 : ℕ) : ℝ) * (1 / 20))) := by positivity
      linarith
    have hge : 1 ^ 2 * 2 ^ 2 * (√(10 / (((200 : ℕ) : ℝ) * (1 / 20))) + 1) ≤ R := by
      dsimp only [R]
      rw [le_div_iff₀ hden_pos]
      nlinarith
    linarith
  let σ₁ : ℝ := √R
  let σ₂ : ℝ := 1
  have hprod_eq : σ₁ ^ 2 * σ₂ ^ 2 = R := by
    simp [σ₁, σ₂, Real.sq_sqrt (by linarith : 0 ≤ R)]
  let mkX : ℝ → ℝ → ℝ → Ω → EuclideanSpace ℝ (Fin 2) := fun s₁ s₂ t ω ↦
    WithLp.toLp 2
      ![(∫ s in (0 : ℝ)..t, Real.sin s) + s₁ * W t ω 0,
        (∫ s in (0 : ℝ)..t, Real.cos s) + s₂ * W t ω 1]
  have hSDE : ∀ s₁ s₂ : ℝ, IsTimeDriftSDE2D (mkX s₁ s₂) 0 b s₁ s₂ W := fun s₁ s₂ ↦ by
    rw [isTimeDriftSDE2D_iff]
    refine ⟨fun l a c _ _ ↦ ?_, fun t _ ω ↦ ?_⟩
    · fin_cases l <;> simp [b]
    · simp [mkX, b]
  have hΔ : (0 : ℝ≥0) < (1 / 2 : ℝ≥0) := by norm_num
  have hnβ' : (200 : ℝ) > 24 * (-Real.log (1 / 10)) := by exact_mod_cast hnβ
  refine ⟨Ω, mΩ, P, W, mkX 1 2, mkX σ₁ σ₂, b, σ₁, σ₂, hW, fun s ↦ ⟨rfl, rfl⟩, hnβ',
    by linarith [hprod_eq, hR_gt4], hSDE 1 2, hSDE σ₁ σ₂,
    measureReal_testCentered2DReject_le_alpha one_ne_zero two_ne_zero rfl
      ⟨by norm_num, by norm_num⟩ (hSDE 1 2) hW (by norm_num) (by decide) hΔ,
    measureReal_not_testCentered2DReject_le_beta one_ne_zero two_ne_zero
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by decide) hnβ
      (le_of_eq hprod_eq.symm) (hSDE σ₁ σ₂) hW hΔ⟩

/-- **Intended-domain witness for Section 3.3 (`thm:2d_test_unknown drift` Type II error)**: on a
standard 2D Brownian motion with `n = 405`, `nₑ = 4` (`2 ≤ n - nₑ - 1 = 400`, `Even 400`, and
`n - nₑ = 401 > 48 * (-log (1 / 10))`), `Δ = 1 / 2`, `α = 1 / 20`, `β = 1 / 10`, non-degenerate
basis `f(s) = (sin s, cos s)` with strictly positive first-subsample OLS denominators, drift vector
`θ = ![1, -1]`, null scales `(σ₁₀, σ₂₀) = (1, 2)`, and an explicit alternative `(σ₁, σ₂)`
satisfying `(eq:cond_2d_power_driftunknown)`, the Type II error is at most `1 / 10`. -/
theorem witness_2d_unknown_drift_typeII :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W X₁ : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
      (f : ℝ → EuclideanSpace ℝ (Fin 2)) (σ₁ σ₂ : ℝ),
      IsStandardBrownianVec W P ∧
      (∀ s, f s 0 = Real.sin s ∧ f s 1 = Real.cos s) ∧
      (∀ l : Fin 2, 0 < ∑ k : Fin 4,
        (∫ s in ((k.1 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ))..
          (((k.1 + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ≥0) : ℝ)), f s l) ^ 2) ∧
      ((405 : ℝ) - (4 : ℝ) > 48 * (-Real.log (1 / 10))) ∧
      1 ^ 2 * 2 ^ 2 < σ₁ ^ 2 * σ₂ ^ 2 ∧
      IsTimeDriftSDE2D X₁ 0 (fun s ↦ WithLp.toLp 2 fun l ↦ (![1, -1] l) * f s l) σ₁ σ₂ W ∧
      P.real {ω | ¬ testEst2DReject f 405 4 (1 / 2 : ℝ≥0) 1 2 (1 / 20) X₁ ω} ≤
        1 / 10 := by
  obtain ⟨Ω, mΩ, P, W, hW⟩ := exists_isStandardBrownianVec 2
  let f : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ WithLp.toLp 2 ![Real.sin s, Real.cos s]
  let θ : Fin 2 → ℝ := ![1, -1]
  have hnβ : ((405 : ℕ) : ℝ) - ((4 : ℕ) : ℝ) > 48 * (-Real.log (1 / 10)) := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp4 : (10 : ℝ) < Real.exp 4 := by
      have hpow4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hexp1 4
      have hpow_eq : (Real.exp 1) ^ 4 = Real.exp 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hlog10 : Real.log 10 < 4 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp4
    have hneg_log : -Real.log (1 / 10 : ℝ) = Real.log 10 := by
      rw [one_div, Real.log_inv, neg_neg]
    norm_num [hneg_log]
    linarith
  let nt : ℝ := ((405 : ℕ) : ℝ) - ((4 : ℕ) : ℝ)
  let R : ℝ := 1 ^ 2 * 2 ^ 2 * (√(10 / (nt * (1 / 20))) + 1) /
    (1 - 4 * √(-(3 / nt) * Real.log (1 / 10)))
  have hlog_neg : Real.log (1 / 10 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have harg_nn : 0 ≤ -(3 / nt) * Real.log (1 / 10) := by
    dsimp [nt]; norm_num at hlog_neg ⊢; linarith
  have hden_pos : 0 < 1 - 4 * √(-(3 / nt) * Real.log (1 / 10)) := by
    have hsq : (4 * √(-(3 / nt) * Real.log (1 / 10))) ^ 2 < 1 := by
      rw [mul_pow, Real.sq_sqrt harg_nn]
      dsimp [nt]; norm_num at hnβ ⊢
      linarith
    nlinarith [Real.sqrt_nonneg (-(3 / nt) * Real.log (1 / 10))]
  have hden_le1 : 1 - 4 * √(-(3 / nt) * Real.log (1 / 10)) ≤ 1 := by
    linarith [Real.sqrt_nonneg (-(3 / nt) * Real.log (1 / 10))]
  have hR_gt4 : 4 < R := by
    have hnum_gt4 : 4 < 1 ^ 2 * 2 ^ 2 * (√(10 / (nt * (1 / 20))) + 1) := by
      have : 0 < √(10 / (nt * (1 / 20))) := by dsimp [nt]; positivity
      linarith
    have hge : 1 ^ 2 * 2 ^ 2 * (√(10 / (nt * (1 / 20))) + 1) ≤ R := by
      dsimp only [R]
      rw [le_div_iff₀ hden_pos]
      nlinarith
    linarith
  let σ₁ : ℝ := √R
  let σ₂ : ℝ := 1
  have hprod_eq : σ₁ ^ 2 * σ₂ ^ 2 = R := by
    simp [σ₁, σ₂, Real.sq_sqrt (by linarith : 0 ≤ R)]
  let b : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ WithLp.toLp 2 fun l ↦ θ l * f s l
  let X₁ : ℝ → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦
    WithLp.toLp 2
      ![(∫ s in (0 : ℝ)..t, b s 0) + σ₁ * W t ω 0,
        (∫ s in (0 : ℝ)..t, b s 1) + σ₂ * W t ω 1]
  have hX₁ : IsTimeDriftSDE2D X₁ 0 b σ₁ σ₂ W := by
    rw [isTimeDriftSDE2D_iff]
    refine ⟨fun l a c _ _ ↦ ?_, fun t _ ω ↦ ?_⟩
    · fin_cases l
      · simp [b, f, θ]
      · have hc : Continuous (fun s : ℝ ↦ -Real.cos s) := continuous_neg.comp Real.continuous_cos
        simpa [b, f, θ] using hc.intervalIntegrable a c
    · simp [X₁]
  have hD_pos : ∀ l : Fin 2, 0 < ∑ k : Fin 4,
      (∫ s in ((k.1 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ))..
        (((k.1 + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ≥0) : ℝ)), f s l) ^ 2 := fun l ↦ by
    let term : Fin 4 → ℝ := fun k ↦
      (∫ s in ((k.1 : ℝ) * ((1 / 2 : ℝ≥0) : ℝ))..
        (((k.1 + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ≥0) : ℝ)), f s l) ^ 2
    have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    have h0_pos : 0 < term 0 := by
      dsimp only [term]
      rw [hcoe]
      fin_cases l <;> dsimp
      · simpa [f] using sq_pos_of_pos integral_sin_zero_half_pos
      · simpa [f] using sq_pos_of_pos integral_cos_zero_half_pos
    exact lt_of_lt_of_le h0_pos
      (Finset.single_le_sum (f := term) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 4)))
  have hΔ : (0 : ℝ≥0) < (1 / 2 : ℝ≥0) := by norm_num
  have hnβ' : (405 : ℝ) - (4 : ℝ) > 48 * (-Real.log (1 / 10)) := by exact_mod_cast hnβ
  refine ⟨Ω, mΩ, P, W, X₁, f, σ₁, σ₂, hW, fun s ↦ ⟨rfl, rfl⟩, hD_pos, hnβ',
    by linarith [hprod_eq, hR_gt4], hX₁,
    measureReal_not_testEst2DReject_le_beta one_ne_zero two_ne_zero
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by decide) hnβ
      (le_of_eq hprod_eq.symm) hX₁ hW hΔ⟩

/-- **Joint intended-domain witness for Section 4 (`d = 3` Bonferroni multiple testing)**: on a
3-dimensional standard Brownian motion with `n = 10`, `Δ = 1 / 2`, `α = 1 / 20`, null diffusion
vector `σ₀ = ![1, 2, 3]`, basis functions `f(s) = (sin s, cos s, 1)`, and drift parameters
`θ = ![1, -1, 2]`, each coordinate test has exact size `1 / 60` and both the known-drift and
unknown-linear-drift Bonferroni procedures achieve global Type I error at most `1 / 20`. -/
theorem witness_3d_bonferroni_multiple_testing :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W X : ℝ → Ω → EuclideanSpace ℝ (Fin 3))
      (f : ℝ → EuclideanSpace ℝ (Fin 3))
      (C : Fin 3 → Matrix (Fin 10) (Fin 9) ℝ),
      IsStandardBrownianVec W P ∧
      IsTimeDriftSDED X 0 (fun s ↦ WithLp.toLp 2 fun j ↦ (![1, -1, 2] j) * f s j) ![1, 2, 3] W ∧
      (∀ j : Fin 3, driftBasisVec (fun s ↦ f s j) 10 (1 / 2 : ℝ≥0) ≠ 0) ∧
      (∀ j : Fin 3, C j * (C j)ᵀ = 1 - estProjMatrix1D (fun s ↦ f s j) 10 (1 / 2 : ℝ≥0) ∧
        (C j)ᵀ * C j = 1) ∧
      P.real (⋃ j : Fin 3,
        {ω | testCentered1DReject (fun s ↦ (![1, -1, 2] j) * f s j) 10 (1 / 2 : ℝ≥0)
          (![1, 2, 3] j) ((1 / 20) / (3 : ℝ)) (fun t ω ↦ X t ω j) ω}) ≤ 1 / 20 ∧
      P.real (⋃ j : Fin 3,
        {ω | testEst1DReject (C j) (fun s ↦ f s j) (1 / 2 : ℝ≥0)
          (![1, 2, 3] j) ((1 / 20) / (3 : ℝ)) (fun t ω ↦ X t ω j) ω}) ≤ 1 / 20 := by
  obtain ⟨Ω, mΩ, P, W, hW⟩ := exists_isStandardBrownianVec 3
  let f : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ WithLp.toLp 2 ![Real.sin s, Real.cos s, 1]
  let θ : Fin 3 → ℝ := ![1, -1, 2]
  let σ₀ : Fin 3 → ℝ := ![1, 2, 3]
  let b : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ WithLp.toLp 2 fun j ↦ θ j * f s j
  let X : ℝ → Ω → EuclideanSpace ℝ (Fin 3) :=
    fun t ω ↦ WithLp.toLp 2 fun j ↦ (∫ s in (0 : ℝ)..t, b s j) + σ₀ j * W t ω j
  have hX : IsTimeDriftSDED X 0 b σ₀ W := by
    rw [isTimeDriftSDED_iff]
    refine ⟨fun j a c _ _ ↦ ?_, fun t _ ω j ↦ ?_⟩
    · fin_cases j
      · simp [b, f, θ]
      · have hc : Continuous (fun s : ℝ ↦ -Real.cos s) := continuous_neg.comp Real.continuous_cos
        simpa [b, f, θ] using hc.intervalIntegrable a c
      · simp [b, f, θ]
    · simp [X]
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hZ : ∀ j : Fin 3, driftBasisVec (fun s ↦ f s j) 10 (1 / 2 : ℝ≥0) ≠ 0 := fun j ↦ by
    rw [hcoe]
    fin_cases j
    · simpa [f] using driftBasisVec_sin_ne_zero
    · simpa [f] using driftBasisVec_cos_ne_zero
    · simpa [f] using driftBasisVec_const_one_ne_zero
  choose C hCtC hCCt using fun j : Fin 3 ↦
    exists_orthonormal_factor_one_sub_estProjMatrix1D (fun s ↦ f s j) (by norm_num : 1 ≤ 10)
      (1 / 2 : ℝ≥0) (hZ j)
  have hσ₀ : ∀ j : Fin 3, σ₀ j ≠ 0 := fun j ↦ by fin_cases j <;> norm_num [σ₀]
  have hΔ : (0 : ℝ≥0) < (1 / 2 : ℝ≥0) := by norm_num
  have hα : (1 / 20 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨Ω, mΩ, P, W, X, f, C, hW, hX, hZ, fun j ↦ ⟨hCCt j, hCtC j⟩,
    measureReal_iUnion_testCentered1DReject_le_alpha (by norm_num) hX hW (by norm_num) hΔ hα
      hσ₀ (fun _ ↦ rfl),
    measureReal_iUnion_testEst1DReject_le_alpha (by norm_num) hX hW (by norm_num) hΔ hα
      hσ₀ (fun _ ↦ rfl) hZ C hCCt hCtC⟩

end Papers.arxiv_2307_10888
