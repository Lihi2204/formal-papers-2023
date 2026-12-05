module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianyi Zeng, "An Explicit Fourth-Order
   Hybrid-Variable Method for Euler Equations with A Residual-Consistent Viscosity",
   arXiv:2308.10357, https://arxiv.org/abs/2308.10357v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10357.SymbolStability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simple-Wave Solutions, Asymptotic Bounds, and Periodic Uniqueness (`arXiv:2308.10357v1`, §3)

Exact simple-wave semi-discrete ODE solutions (`eq:anal_adv_ode_sol`), modal amplitude ODEs and
explicit formulas (`eq:anal_adv_amp_mat`, `eq:anal_adv_amp_sol`), fourth-order simple-wave
amplitude estimates, linear-in-wavenumber modal amplitude bounds (`eq:anal_esc_a`), cell-average
Fourier mode bounds and periodicity, and discrete `L²` energy uniqueness for `N`-periodic
solutions of the semi-discrete hybrid-variable (HV) linear advection system (`eq:anal_adv_ode`)
from Section 3 of Xianyi Zeng, *An Explicit Fourth-Order Hybrid-Variable Method for Euler
Equations with A Residual-Consistent Viscosity* (`arXiv:2308.10357v1`), proved under standard
Lean axioms.

## Main declarations

* `simpleWaveCellAmp`, `simpleWaveNodeAmp`, `hasDerivAt_simpleWaveCellAmp`,
  `hasDerivAt_simpleWaveNodeAmp`: simple-wave modal amplitudes `Ā(t)` and `A(t)` solving
  `eq:anal_adv_amp_mat` with `Ā(0) = A(0) = 1` (`eq:anal_adv_amp_sol`).
* `simpleWaveNodeSol`, `simpleWaveCellSol`, `isSemiDiscreteAdvectionSol_simpleWave`: exact
  simple-wave nodal and cell-average solutions (`eq:anal_adv_ode_sol`) solving the semi-discrete
  1D linear advection HV ODE system (`eq:anal_adv_ode`).
* `exists_fourth_order_simpleWaveAmp_bound`, `exists_linear_mode_simpleWaveAmp_bound`:
  uniform `O(h⁴)` simple-wave amplitude estimates and linear-in-mode amplitude bounds
  (`eq:anal_esc_a`).
* `norm_exactCellAverage_exp_le_one`, `simpleWaveNodeSol_periodic`, `simpleWaveCellSol_periodic`,
  `eq_of_isSemiDiscreteAdvectionSol_periodic`: unit bound for cell-averaged Fourier modes,
  `N`-periodicity of simple-wave solutions for `κ = 2 m π / L` and `h = L / N`, and uniqueness of
  `N`-periodic semi-discrete HV solutions on `[0, T]`.

## Source correspondence

* `section_anal.tex`:
  - `eq:anal_adv_ode` (L10–16): `eq_of_isSemiDiscreteAdvectionSol_periodic`.
  - `eq:anal_adv_ode_sol`–`eq:anal_adv_amp_sol` & L101–141: `simpleWaveCellAmp`,
    `simpleWaveNodeAmp`, `hasDerivAt_simpleWaveCellAmp`, `hasDerivAt_simpleWaveNodeAmp`,
    `simpleWaveNodeSol`, `simpleWaveCellSol`, `isSemiDiscreteAdvectionSol_simpleWave`,
    `exists_fourth_order_simpleWaveAmp_bound`, `norm_exactCellAverage_exp_le_one`,
    `simpleWaveNodeSol_periodic`, `simpleWaveCellSol_periodic`.
  - `eq:anal_esc_a` (L212–225): `exists_linear_mode_simpleWaveAmp_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10357

private lemma norm_three_sum_le (a b c : ℂ) : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  linarith [norm_add_le (a + b) c, norm_add_le a b]

private lemma norm_three_sub_le (a b c : ℂ) : ‖a - b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  linarith [norm_sub_le (a - b) c, norm_sub_le a b]

private lemma hasDerivAt_ofReal_complex (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
  Complex.ofRealCLM.hasDerivAt

private lemma hasDerivAt_cexp_rate (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * s)) (c * Complex.exp (c * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
    simpa using (hasDerivAt_ofReal_complex t).const_mul c
  exact ((Complex.hasDerivAt_exp (c * (t : ℂ))).comp t h1).congr_deriv (mul_comm _ _)

private lemma advectionRoot_sub_ne_zero (θ : ℝ) : advectionRoot2 θ - advectionRoot1 θ ≠ 0 := by
  intro h0
  have hsep := norm_sub_roots_charPoly_ge_three θ (isAdvectionCharRoots_advectionRoot θ)
  have h0' : advectionRoot1 θ - advectionRoot2 θ = 0 := by linear_combination -h0
  rw [h0', norm_zero] at hsep
  linarith

/-! ### Simple-Wave Exact ODE Solutions and Amplitude Bounds
(`eq:anal_adv_ode_sol`–`eq:anal_esc_a`) -/

section SimpleWave

/-- Cell-average simple-wave modal amplitude `Ā(t)` solving `eq:anal_adv_amp_mat` with
`Ā(0) = 1` (`eq:anal_adv_amp_sol`). -/
noncomputable def simpleWaveCellAmp (lam h κ t : ℝ) : ℂ :=
  let θ := κ * h
  if θ = 0 then 1
  else
    let μ₁ := advectionRoot1 θ
    let μ₂ := advectionRoot2 θ
    ((μ₂ - Complex.I * θ) / (μ₂ - μ₁)) * Complex.exp (-(lam / h : ℝ) * μ₁ * t) +
      ((Complex.I * θ - μ₁) / (μ₂ - μ₁)) * Complex.exp (-(lam / h : ℝ) * μ₂ * t)

/-- Nodal simple-wave modal amplitude `A(t)` solving `eq:anal_adv_amp_mat` with `A(0) = 1`
(`eq:anal_adv_amp_sol`). -/
noncomputable def simpleWaveNodeAmp (lam h κ t : ℝ) : ℂ :=
  let θ := κ * h
  if θ = 0 then 1
  else
    let μ₁ := advectionRoot1 θ
    let μ₂ := advectionRoot2 θ
    (μ₁ * (μ₂ - Complex.I * θ) / (Complex.I * θ * (μ₂ - μ₁))) *
        Complex.exp (-(lam / h : ℝ) * μ₁ * t) +
      (μ₂ * (Complex.I * θ - μ₁) / (Complex.I * θ * (μ₂ - μ₁))) *
        Complex.exp (-(lam / h : ℝ) * μ₂ * t)

theorem simpleWaveCellAmp_def (lam h κ t : ℝ) :
    simpleWaveCellAmp lam h κ t =
      let θ := κ * h
      if θ = 0 then 1
      else
        let μ₁ := advectionRoot1 θ
        let μ₂ := advectionRoot2 θ
        ((μ₂ - Complex.I * θ) / (μ₂ - μ₁)) * Complex.exp (-(lam / h : ℝ) * μ₁ * t) +
          ((Complex.I * θ - μ₁) / (μ₂ - μ₁)) * Complex.exp (-(lam / h : ℝ) * μ₂ * t) := by rfl

theorem simpleWaveNodeAmp_def (lam h κ t : ℝ) :
    simpleWaveNodeAmp lam h κ t =
      let θ := κ * h
      if θ = 0 then 1
      else
        let μ₁ := advectionRoot1 θ
        let μ₂ := advectionRoot2 θ
        (μ₁ * (μ₂ - Complex.I * θ) / (Complex.I * θ * (μ₂ - μ₁))) *
            Complex.exp (-(lam / h : ℝ) * μ₁ * t) +
          (μ₂ * (Complex.I * θ - μ₁) / (Complex.I * θ * (μ₂ - μ₁))) *
            Complex.exp (-(lam / h : ℝ) * μ₂ * t) := by rfl

@[simp]
theorem simpleWaveCellAmp_zero (lam h κ : ℝ) : simpleWaveCellAmp lam h κ 0 = 1 := by
  rw [simpleWaveCellAmp_def]
  dsimp only
  split_ifs with hθ
  · rfl
  · have hdiff := advectionRoot_sub_ne_zero (κ * h)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    field_simp [hdiff]
    ring

@[simp]
theorem simpleWaveNodeAmp_zero (lam h κ : ℝ) : simpleWaveNodeAmp lam h κ 0 = 1 := by
  rw [simpleWaveNodeAmp_def]
  dsimp only
  split_ifs with hθ
  · rfl
  · have hθc : ((κ * h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
    have hdiff := advectionRoot_sub_ne_zero (κ * h)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    field_simp [hθc, hdiff, Complex.I_ne_zero]
    ring

/-- Time derivative of `simpleWaveCellAmp` satisfying the first component of
`eq:anal_adv_amp_mat`. -/
theorem hasDerivAt_simpleWaveCellAmp (lam h κ t : ℝ) :
    HasDerivAt (simpleWaveCellAmp lam h κ)
      (-(lam / h : ℝ) * (Complex.I * ((κ * h : ℝ) : ℂ) * simpleWaveNodeAmp lam h κ t)) t := by
  by_cases hθ : κ * h = 0
  · have hfn : simpleWaveCellAmp lam h κ = fun _ ↦ (1 : ℂ) := by
      ext s; rw [simpleWaveCellAmp_def]; dsimp only
      exact ite_eq_left_iff.mpr fun h0 ↦ absurd hθ h0
    rw [hfn, hθ]; simpa using hasDerivAt_const t (1 : ℂ)
  · set θ := κ * h
    set μ₁ := advectionRoot1 θ
    set μ₂ := advectionRoot2 θ
    have hfn1 : simpleWaveCellAmp lam h κ = fun s : ℝ ↦
        ((μ₂ - Complex.I * θ) / (μ₂ - μ₁)) * Complex.exp (-(lam / h : ℝ) * μ₁ * s) +
          ((Complex.I * θ - μ₁) / (μ₂ - μ₁)) * Complex.exp (-(lam / h : ℝ) * μ₂ * s) := by
      ext s; rw [simpleWaveCellAmp_def]; dsimp only
      exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hθ
    rw [hfn1, simpleWaveNodeAmp_def]; dsimp only
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hθ]
    have hd1 := (hasDerivAt_cexp_rate (-(lam / h : ℝ) * μ₁) t).const_mul
      ((μ₂ - Complex.I * θ) / (μ₂ - μ₁))
    have hd2 := (hasDerivAt_cexp_rate (-(lam / h : ℝ) * μ₂) t).const_mul
      ((Complex.I * θ - μ₁) / (μ₂ - μ₁))
    convert hd1.add hd2 using 1
    dsimp only [μ₁, μ₂, θ]
    have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (left_ne_zero_of_mul hθ)
    have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul hθ)
    have hdiff := advectionRoot_sub_ne_zero (κ * h)
    rw [Complex.ofReal_mul κ h, Complex.ofReal_div lam h]
    field_simp [Complex.I_ne_zero, hdiff, hκc, hhc]; ring

/-- Time derivative of `simpleWaveNodeAmp` satisfying the second component of
`eq:anal_adv_amp_mat`. -/
theorem hasDerivAt_simpleWaveNodeAmp (lam h κ t : ℝ) :
    HasDerivAt (simpleWaveNodeAmp lam h κ)
      (-(lam / h : ℝ) *
        (advectionSymbolA (κ * h) * simpleWaveCellAmp lam h κ t +
          advectionSymbolB (κ * h) * simpleWaveNodeAmp lam h κ t)) t := by
  by_cases hθ : κ * h = 0
  · have hfn : simpleWaveNodeAmp lam h κ = fun _ ↦ (1 : ℂ) := by
      ext s; rw [simpleWaveNodeAmp_def]; dsimp only
      exact ite_eq_left_iff.mpr fun h0 ↦ absurd hθ h0
    rw [hfn, simpleWaveCellAmp_def]; dsimp only
    rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hθ h0, hθ, advectionSymbolA_zero,
      advectionSymbolB_zero]
    convert hasDerivAt_const t (1 : ℂ) using 1; ring
  · set θ := κ * h
    set μ₁ := advectionRoot1 θ
    set μ₂ := advectionRoot2 θ
    have hfn2 : simpleWaveNodeAmp lam h κ = fun s : ℝ ↦
        (μ₁ * (μ₂ - Complex.I * θ) / (Complex.I * θ * (μ₂ - μ₁))) *
            Complex.exp (-(lam / h : ℝ) * μ₁ * s) +
          (μ₂ * (Complex.I * θ - μ₁) / (Complex.I * θ * (μ₂ - μ₁))) *
            Complex.exp (-(lam / h : ℝ) * μ₂ * s) := by
      ext s; rw [simpleWaveNodeAmp_def]; dsimp only
      exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hθ
    rw [hfn2, simpleWaveCellAmp_def]; dsimp only
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hθ]
    have hd1 := (hasDerivAt_cexp_rate (-(lam / h : ℝ) * μ₁) t).const_mul
      (μ₁ * (μ₂ - Complex.I * θ) / (Complex.I * θ * (μ₂ - μ₁)))
    have hd2 := (hasDerivAt_cexp_rate (-(lam / h : ℝ) * μ₂) t).const_mul
      (μ₂ * (Complex.I * θ - μ₁) / (Complex.I * θ * (μ₂ - μ₁)))
    convert hd1.add hd2 using 1
    dsimp only [μ₁, μ₂, θ]
    have hroot_sq : ∀ {μ : ℂ}, charPolyAdvection (κ * h) μ = 0 →
        μ ^ 2 = advectionSymbolB (κ * h) * μ +
          Complex.I * ((κ * h : ℝ) : ℂ) * advectionSymbolA (κ * h) := fun h0 ↦ by
      rw [charPolyAdvection_eq_symbol] at h0; linear_combination h0
    have hr1 := hroot_sq (charPolyAdvection_eq_zero_of_isAdvectionCharRoots_left
      (isAdvectionCharRoots_advectionRoot (κ * h)))
    have hr2 := hroot_sq (charPolyAdvection_eq_zero_of_isAdvectionCharRoots_right
      (isAdvectionCharRoots_advectionRoot (κ * h)))
    have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (left_ne_zero_of_mul hθ)
    have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (right_ne_zero_of_mul hθ)
    have hdiff := advectionRoot_sub_ne_zero (κ * h)
    set E₁ := Complex.exp (-(lam / h : ℝ) * advectionRoot1 (κ * h) * t)
    set E₂ := Complex.exp (-(lam / h : ℝ) * advectionRoot2 (κ * h) * t)
    rw [Complex.ofReal_mul κ h] at hr1 hr2 ⊢
    rw [Complex.ofReal_div lam h]
    field_simp [Complex.I_ne_zero, hdiff, hκc, hhc]
    linear_combination
      (lam : ℂ) * (advectionRoot2 (κ * h) - Complex.I * ((κ : ℂ) * (h : ℂ))) * E₁ * hr1 +
        (lam : ℂ) * (Complex.I * ((κ : ℂ) * (h : ℂ)) - advectionRoot1 (κ * h)) * E₂ * hr2

/-- Exact nodal simple-wave semi-discrete solution `w_j(t) = A(t) e^{i κ x_j}`
(`eq:anal_adv_ode_sol`). -/
noncomputable def simpleWaveNodeSol (lam h κ : ℝ) (j : ℤ) (t : ℝ) : ℂ :=
  simpleWaveNodeAmp lam h κ t * Complex.exp (Complex.I * κ * gridNode h j)

theorem simpleWaveNodeSol_def (lam h κ : ℝ) (j : ℤ) (t : ℝ) :
    simpleWaveNodeSol lam h κ j t =
      simpleWaveNodeAmp lam h κ t * Complex.exp (Complex.I * κ * gridNode h j) := by rfl

@[simp]
theorem simpleWaveNodeSol_apply (lam h κ : ℝ) (j : ℤ) (t : ℝ) :
    simpleWaveNodeSol lam h κ j t =
      simpleWaveNodeAmp lam h κ t * Complex.exp (Complex.I * κ * gridNode h j) := by rfl

/-- Exact cell-average simple-wave semi-discrete solution
`w̄_{j+1/2}(t) = Ā(t) ((1 / h) ∫_{x_j}^{x_{j+1}} e^{i κ x} dx)` (`eq:anal_adv_ode_sol`). -/
noncomputable def simpleWaveCellSol (lam h κ : ℝ) (j : ℤ) (t : ℝ) : ℂ :=
  simpleWaveCellAmp lam h κ t *
    exactCellAverage h (fun x : ℝ ↦ Complex.exp (Complex.I * κ * x)) j

theorem simpleWaveCellSol_def (lam h κ : ℝ) (j : ℤ) (t : ℝ) :
    simpleWaveCellSol lam h κ j t =
      simpleWaveCellAmp lam h κ t *
        exactCellAverage h (fun x : ℝ ↦ Complex.exp (Complex.I * κ * x)) j := by rfl

@[simp]
theorem simpleWaveCellSol_apply (lam h κ : ℝ) (j : ℤ) (t : ℝ) :
    simpleWaveCellSol lam h κ j t =
      simpleWaveCellAmp lam h κ t *
        exactCellAverage h (fun x : ℝ ↦ Complex.exp (Complex.I * κ * x)) j := by rfl

private lemma exactCellAverage_exp_I_mul {h : ℝ} (hh : h ≠ 0) (κ : ℝ) (j : ℤ) :
    exactCellAverage h (fun x : ℝ ↦ Complex.exp (Complex.I * κ * x)) j =
      if κ = 0 then 1
      else (Complex.exp (Complex.I * κ * gridNode h (j + 1)) -
        Complex.exp (Complex.I * κ * gridNode h j)) / (Complex.I * κ * h) := by
  rw [exactCellAverage_apply, Complex.real_smul, Complex.ofReal_inv]
  by_cases hκ : κ = 0
  · subst hκ
    rw [ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, gridNode_add_one, add_sub_cancel_left]
    rw [Complex.real_smul, mul_one, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hh)]
  · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hκ]
    have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    have hIκ : Complex.I * (κ : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hκ)
    have hderiv : ∀ x ∈ Set.uIcc (gridNode h j) (gridNode h (j + 1)),
        HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * κ * y) / (Complex.I * κ))
          (Complex.exp (Complex.I * κ * x)) x := fun x _ ↦
      ((hasDerivAt_cexp_rate (Complex.I * κ) x).div_const (Complex.I * κ)).congr_deriv
        (by field_simp [hIκ, Complex.ofReal_ne_zero.mpr hκ])
    have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (Complex.I * κ * x))
        MeasureTheory.volume (gridNode h j) (gridNode h (j + 1)) :=
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (Complex.I * κ * x)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; field_simp [hhc, hIκ]

private lemma exp_gridNode_step (h κ : ℝ) (j : ℤ) :
    Complex.exp (Complex.I * κ * gridNode h (j + 1)) =
        Complex.exp (Complex.I * ((κ * h : ℝ) : ℂ)) * Complex.exp (Complex.I * κ * gridNode h j) ∧
      Complex.exp (Complex.I * κ * gridNode h (j - 1)) =
        Complex.exp (-Complex.I * ((κ * h : ℝ) : ℂ)) *
          Complex.exp (Complex.I * κ * gridNode h j) := by
  have h1 : Complex.I * (κ : ℂ) * (gridNode h (j + 1) : ℂ) =
      Complex.I * ((κ * h : ℝ) : ℂ) + Complex.I * (κ : ℂ) * (gridNode h j : ℂ) := by
    rw [gridNode_add_one]; push_cast; ring
  have h2 : Complex.I * (κ : ℂ) * (gridNode h (j - 1) : ℂ) =
      -Complex.I * ((κ * h : ℝ) : ℂ) + Complex.I * (κ : ℂ) * (gridNode h j : ℂ) := by
    rw [gridNode_apply, gridNode_apply]; push_cast; ring
  exact ⟨by rw [h1, Complex.exp_add], by rw [h2, Complex.exp_add]⟩

private lemma exactCellAverage_exp_step {h : ℝ} (hh : h ≠ 0) (κ : ℝ) (j : ℤ) :
    exactCellAverage h (fun x : ℝ ↦ Complex.exp (Complex.I * κ * x)) (j - 1) =
      Complex.exp (-Complex.I * ((κ * h : ℝ) : ℂ)) *
        exactCellAverage h (fun x : ℝ ↦ Complex.exp (Complex.I * κ * x)) j := by
  rw [exactCellAverage_exp_I_mul hh κ (j - 1), exactCellAverage_exp_I_mul hh κ j]
  by_cases hκ : κ = 0
  · subst hκ; simp
  · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hκ, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hκ]
    have hexp_inv : Complex.exp (-Complex.I * ((κ * h : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((κ * h : ℝ) : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
    rw [sub_add_cancel j 1, (exp_gridNode_step h κ j).1, (exp_gridNode_step h κ j).2]
    field_simp [Complex.ofReal_ne_zero.mpr hh, Complex.ofReal_ne_zero.mpr hκ, Complex.I_ne_zero]
    simp only [neg_mul] at hexp_inv; linear_combination -hexp_inv

/-- The simple-wave ansatz `simpleWaveNodeSol`, `simpleWaveCellSol` solves the semi-discrete 1D
linear advection HV ODE system (`eq:anal_adv_ode_sol`). -/
theorem isSemiDiscreteAdvectionSol_simpleWave {lam h : ℝ} (hh : h ≠ 0) (κ : ℝ) :
    IsSemiDiscreteAdvectionSol lam h (simpleWaveNodeSol lam h κ) (simpleWaveCellSol lam h κ) := by
  rw [isSemiDiscreteAdvectionSol_def]
  intro j t
  have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hstep_node := exp_gridNode_step h κ j
  have hdiff_node : Complex.exp (Complex.I * κ * gridNode h (j + 1)) -
        Complex.exp (Complex.I * κ * gridNode h j) =
      Complex.I * ((κ * h : ℝ) : ℂ) *
        exactCellAverage h (fun x : ℝ ↦ Complex.exp (Complex.I * κ * x)) j := by
    rw [exactCellAverage_exp_I_mul hh κ j]
    by_cases hκ : κ = 0
    · subst hκ; simp
    · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hκ]
      have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
      field_simp [mul_ne_zero (mul_ne_zero Complex.I_ne_zero hκc) hhc, hκc, hhc]
      push_cast; ring
  have hcell_to_node :
      (-(7 / 2 : ℂ) * Complex.exp (-Complex.I * ((κ * h : ℝ) : ℂ)) + (1 / 2 : ℂ)) *
          exactCellAverage h (fun x : ℝ ↦ Complex.exp (Complex.I * κ * x)) j =
        advectionSymbolA (κ * h) * Complex.exp (Complex.I * κ * gridNode h j) := by
    rw [exactCellAverage_exp_I_mul hh κ j]
    by_cases hκ : κ = 0
    · subst hκ; simp [advectionSymbolA_zero]; norm_num
    · have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
      rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hκ,
        advectionSymbolA_of_ne_zero (mul_ne_zero hκ hh), hstep_node.1]
      have hexp_inv : Complex.exp (-Complex.I * (κ : ℂ) * (h : ℂ)) *
          Complex.exp (Complex.I * (κ : ℂ) * (h : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
      push_cast; field_simp [Complex.I_ne_zero, hκc, hhc]
      rw [show -(Complex.I * (κ : ℂ) * (h : ℂ)) = -Complex.I * (κ : ℂ) * (h : ℂ) by ring]
      linear_combination -7 * hexp_inv
  have hddo_id :
      ddoLeftComplex h (fun k ↦ simpleWaveNodeSol lam h κ k t)
          (fun k ↦ simpleWaveCellSol lam h κ k t) j =
        ((advectionSymbolA (κ * h) * simpleWaveCellAmp lam h κ t +
          advectionSymbolB (κ * h) * simpleWaveNodeAmp lam h κ t) / (h : ℂ)) *
          Complex.exp (Complex.I * κ * gridNode h j) := by
    rw [ddoLeftComplex_def]; simp only [simpleWaveNodeSol_def, simpleWaveCellSol_def]
    rw [hstep_node.2, exactCellAverage_exp_step hh κ j, advectionSymbolB_def]
    linear_combination (simpleWaveCellAmp lam h κ t / (h : ℂ)) * hcell_to_node
  refine ⟨((hasDerivAt_simpleWaveCellAmp lam h κ t).mul_const
      (exactCellAverage h (fun x : ℝ ↦ Complex.exp (Complex.I * κ * x)) j)).congr_deriv
      (by simp only [simpleWaveNodeSol_def]; rw [← mul_sub, hdiff_node]; push_cast; ring),
    ((hasDerivAt_simpleWaveNodeAmp lam h κ t).mul_const
      (Complex.exp (Complex.I * κ * gridNode h j))).congr_deriv
      (by rw [hddo_id]; simp only [Complex.ofReal_div]; ring)⟩

private lemma norm_cexp_sub_one_le (z : ℂ) : ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ ↦ Complex.exp (z * (u : ℂ))) (z * Complex.exp (z * (s : ℂ)))
        (Set.uIcc 0 1) s := fun s _ ↦ (hasDerivAt_cexp_rate z s).hasDerivWithinAt
  have hbound :
      ∀ s ∈ Set.uIcc (0 : ℝ) 1, ‖z * Complex.exp (z * (s : ℂ))‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg z)
    calc (z * (s : ℂ)).re ≤ ‖z * (s : ℂ)‖ := Complex.re_le_norm _
      _ = ‖z‖ * s := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
      _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hs.2 (norm_nonneg z)
      _ = ‖z‖ := mul_one _
  simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_uIcc 0 1)
    Set.left_mem_uIcc Set.right_mem_uIcc

private lemma norm_cexp_decay_le_one {lam h T : ℝ} (hlam : 0 < lam) (hh : 0 < h) (hT : 0 ≤ T)
    {μ : ℂ} (hμ : 0 ≤ μ.re) : ‖Complex.exp (-(lam / h : ℝ) * μ * T)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have hre : (-(lam / h : ℝ) * μ * (T : ℂ)).re = -(lam / h) * T * μ.re := by
    simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    ring
  rw [hre]
  have : 0 ≤ (lam / h) * T * μ.re := by positivity
  linarith

private lemma three_le_norm_advectionRoot2_sub_root1 (θ : ℝ) :
    3 ≤ ‖advectionRoot2 θ - advectionRoot1 θ‖ := by
  have hsep := norm_sub_roots_charPoly_ge_three θ (isAdvectionCharRoots_advectionRoot θ)
  rw [show advectionRoot1 θ - advectionRoot2 θ = -(advectionRoot2 θ - advectionRoot1 θ) by ring,
    norm_neg] at hsep
  exact hsep

private lemma norm_cexp_advectionRoot1_le_one {lam h t : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (ht : 0 ≤ t) (κ : ℝ) : ‖Complex.exp (-(lam / h : ℝ) * advectionRoot1 (κ * h) * t)‖ ≤ 1 :=
  norm_cexp_decay_le_one hlam hh ht (re_root_charPoly_nonneg (κ * h)
    (charPolyAdvection_eq_zero_of_isAdvectionCharRoots_left
      (isAdvectionCharRoots_advectionRoot (κ * h))))

private lemma norm_cexp_advectionRoot2_le_one {lam h t : ℝ} (hlam : 0 < lam) (hh : 0 < h)
    (ht : 0 ≤ t) (κ : ℝ) : ‖Complex.exp (-(lam / h : ℝ) * advectionRoot2 (κ * h) * t)‖ ≤ 1 :=
  norm_cexp_decay_le_one hlam hh ht (re_root_charPoly_nonneg (κ * h)
    (charPolyAdvection_eq_zero_of_isAdvectionCharRoots_right
      (isAdvectionCharRoots_advectionRoot (κ * h))))

/-- **Fourth-order simple-wave amplitude estimates (`section_anal.tex` L107–141)**: for `0 < lam`,
`0 ≤ T`, and `0 < L`, there exists `C > 0` independent of `h ∈ (0, L]` such that both
`‖Ā(T) - e^{-i λ κ T}‖ ≤ C h⁴` and `‖A(T) - e^{-i λ κ T}‖ ≤ C h⁴`. -/
theorem exists_fourth_order_simpleWaveAmp_bound {lam T L κ : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T)
    (hL : 0 < L) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → h ≤ L →
      ‖simpleWaveCellAmp lam h κ T - Complex.exp (-Complex.I * lam * κ * T)‖ ≤ C * h ^ 4 ∧
        ‖simpleWaveNodeAmp lam h κ T - Complex.exp (-Complex.I * lam * κ * T)‖ ≤ C * h ^ 4 := by
  by_cases hκ : κ = 0
  · subst hκ; refine ⟨1, by norm_num, fun {h} hh _ ↦ ?_⟩
    rw [simpleWaveCellAmp_def, simpleWaveNodeAmp_def]; dsimp only
    rw [ite_eq_left_iff.mpr fun h0 ↦ absurd (zero_mul h) h0,
      ite_eq_left_iff.mpr fun h0 ↦ absurd (zero_mul h) h0]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sub_self, norm_zero,
      one_mul]
    exact ⟨by positivity, by positivity⟩
  · set Mz : ℝ := 8 * lam * |κ| ^ 5 * T * L ^ 4
    set K1 : ℝ := 8 * lam * |κ| ^ 5 * T * Real.exp Mz
    set K2 : ℝ := 16 * |κ| ^ 5 * L / 3
    set Ka : ℝ := 8 * |κ| ^ 4 + 8 * |κ| ^ 5 * L / 3 + 64 * |κ| ^ 9 * L ^ 5 / 3
    refine ⟨max 1 (K1 + K2 + 2 * Ka), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun {h} hh hL' ↦ ?_⟩
    have hθ : κ * h ≠ 0 := mul_ne_zero hκ hh.ne'
    set θ := κ * h; set μ₁ := advectionRoot1 θ; set μ₂ := advectionRoot2 θ
    set Δμ := μ₂ - μ₁; set c₂ := advectionRootRemC2 θ
    set E₀ := Complex.exp (-Complex.I * lam * κ * T)
    set E₁ := Complex.exp (-(lam / h : ℝ) * μ₁ * T)
    set E₂ := Complex.exp (-(lam / h : ℝ) * μ₂ * T)
    have hΔμ_ge : 3 ≤ ‖Δμ‖ := three_le_norm_advectionRoot2_sub_root1 θ
    have hΔμ_ne : Δμ ≠ 0 := advectionRoot_sub_ne_zero θ
    have hE₀_norm : ‖E₀‖ = 1 := by
      dsimp [E₀]
      rw [show -Complex.I * (lam : ℂ) * (κ : ℂ) * (T : ℂ) =
          ((-lam * κ * T : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hE₁_norm : ‖E₁‖ ≤ 1 := norm_cexp_advectionRoot1_le_one hlam hh hT κ
    have hE₂_norm : ‖E₂‖ ≤ 1 := norm_cexp_advectionRoot2_le_one hlam hh hT κ
    have hc₂_norm : ‖c₂‖ ≤ 16 := norm_advectionRootRemC2_le θ
    have hθ_abs : |θ| = |κ| * h := by dsimp [θ]; rw [abs_mul, abs_of_pos hh]
    have hμ₁_exp : μ₁ = Complex.I * θ - (1 / 2 : ℂ) * c₂ * (θ : ℂ) ^ 5 := advectionRoot1_eq θ
    set z : ℂ := (1 / 2 : ℂ) * (lam : ℂ) * c₂ * (κ : ℂ) * (θ : ℂ) ^ 4 * (T : ℂ)
    have hE₁_eq : E₁ = E₀ * Complex.exp z := by
      have hexp : -(lam / h : ℝ) * μ₁ * (T : ℂ) =
          -Complex.I * (lam : ℂ) * (κ : ℂ) * (T : ℂ) + z := by
        rw [hμ₁_exp]; dsimp [z, θ]; push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hh.ne']; ring
      dsimp [E₁, E₀]; rw [hexp, Complex.exp_add]
    have hz_norm : ‖z‖ ≤ 8 * lam * |κ| ^ 5 * T * h ^ 4 := by
      dsimp [z]
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam,
        abs_of_nonneg hT, hθ_abs, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      calc 1 / 2 * lam * ‖c₂‖ * |κ| * (|κ| * h) ^ 4 * T ≤
            1 / 2 * lam * 16 * |κ| * (|κ| * h) ^ 4 * T := by gcongr
        _ = 8 * lam * |κ| ^ 5 * T * h ^ 4 := by ring
    have hE₁_diff : ‖E₁ - E₀‖ ≤ K1 * h ^ 4 := by
      rw [show E₁ - E₀ = E₀ * (Complex.exp z - 1) by rw [hE₁_eq]; ring, norm_mul, hE₀_norm,
        one_mul]
      have hz_le_Mz : ‖z‖ ≤ Mz := le_trans hz_norm (by dsimp [Mz]; gcongr)
      calc ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := norm_cexp_sub_one_le z
        _ ≤ (8 * lam * |κ| ^ 5 * T * h ^ 4) * Real.exp Mz :=
          mul_le_mul hz_norm (Real.exp_le_exp.mpr hz_le_Mz) (Real.exp_pos _).le (by positivity)
        _ = K1 * h ^ 4 := by dsimp [K1]; ring
    have hrem5_bound :
        ‖((1 / 2 : ℂ) * c₂ * (θ : ℂ) ^ 5) / Δμ‖ ≤ (8 * |κ| ^ 5 * L / 3) * h ^ 4 := by
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hθ_abs,
        show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have hp5 : (|κ| * h) ^ 5 ≤ |κ| ^ 5 * (h ^ 4 * L) := by
        rw [show (|κ| * h) ^ 5 = |κ| ^ 5 * (h ^ 4 * h) by ring]; gcongr
      calc (1 / 2 : ℝ) * ‖c₂‖ * (|κ| * h) ^ 5 / ‖Δμ‖ ≤
            (1 / 2 : ℝ) * 16 * (|κ| ^ 5 * (h ^ 4 * L)) / 3 := by gcongr
        _ = (8 * |κ| ^ 5 * L / 3) * h ^ 4 := by ring
    have hcell_bound : ‖simpleWaveCellAmp lam h κ T - E₀‖ ≤ (K1 + K2) * h ^ 4 := by
      have hdecomp : simpleWaveCellAmp lam h κ T - E₀ =
          (E₁ - E₀) - (((1 / 2 : ℂ) * c₂ * (θ : ℂ) ^ 5) / Δμ) * E₁ +
            (((1 / 2 : ℂ) * c₂ * (θ : ℂ) ^ 5) / Δμ) * E₂ := by
        rw [simpleWaveCellAmp_def]; dsimp only; rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hθ]
        change ((μ₂ - Complex.I * θ) / Δμ) * E₁ + ((Complex.I * θ - μ₁) / Δμ) * E₂ - E₀ = _
        rw [show μ₂ - Complex.I * θ = Δμ - (1 / 2 : ℂ) * c₂ * (θ : ℂ) ^ 5 by
            dsimp [Δμ]; linear_combination hμ₁_exp,
          show Complex.I * θ - μ₁ = (1 / 2 : ℂ) * c₂ * (θ : ℂ) ^ 5 by linear_combination -hμ₁_exp]
        field_simp [hΔμ_ne]; ring
      rw [hdecomp]
      refine le_trans (norm_add_le _ _) ?_
      have hsub1 : ‖(E₁ - E₀) - (((1 / 2 : ℂ) * c₂ * (θ : ℂ) ^ 5) / Δμ) * E₁‖ ≤
          ‖E₁ - E₀‖ + (8 * |κ| ^ 5 * L / 3) * h ^ 4 * 1 := by
        refine le_trans (norm_sub_le _ _) ?_; rw [norm_mul]; gcongr
      have hsub2 : ‖(((1 / 2 : ℂ) * c₂ * (θ : ℂ) ^ 5) / Δμ) * E₂‖ ≤
          (8 * |κ| ^ 5 * L / 3) * h ^ 4 * 1 := by
        rw [norm_mul]; gcongr
      dsimp only [K2]; linarith
    set δ := (1 / 2 : ℂ) * Complex.I * c₂ * (θ : ℂ) ^ 4 -
      ((1 / 2 : ℂ) * c₂ * (θ : ℂ) ^ 5) / Δμ -
      ((1 / 4 : ℂ) * Complex.I * c₂ ^ 2 * (θ : ℂ) ^ 9) / Δμ
    have hcoeff_err : ‖δ‖ ≤ Ka * h ^ 4 := by
      have ht1 : ‖(1 / 2 : ℂ) * Complex.I * c₂ * (θ : ℂ) ^ 4‖ ≤ 8 * |κ| ^ 4 * h ^ 4 := by
        simp only [norm_mul, norm_pow, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
          hθ_abs, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        calc (1 / 2 : ℝ) * 1 * ‖c₂‖ * (|κ| * h) ^ 4 ≤
              (1 / 2 : ℝ) * 1 * 16 * (|κ| * h) ^ 4 := by gcongr
          _ = 8 * |κ| ^ 4 * h ^ 4 := by ring
      have ht3 : ‖((1 / 4 : ℂ) * Complex.I * c₂ ^ 2 * (θ : ℂ) ^ 9) / Δμ‖ ≤
          (64 * |κ| ^ 9 * L ^ 5 / 3) * h ^ 4 := by
        simp only [norm_div, norm_mul, norm_pow, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, hθ_abs, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
        have hp9 : (|κ| * h) ^ 9 ≤ |κ| ^ 9 * (h ^ 4 * L ^ 5) := by
          rw [show (|κ| * h) ^ 9 = |κ| ^ 9 * (h ^ 4 * h ^ 5) by ring]; gcongr
        calc (1 / 4 : ℝ) * 1 * ‖c₂‖ ^ 2 * (|κ| * h) ^ 9 / ‖Δμ‖ ≤
              (1 / 4 : ℝ) * 1 * 16 ^ 2 * (|κ| ^ 9 * (h ^ 4 * L ^ 5)) / 3 := by gcongr
          _ = (64 * |κ| ^ 9 * L ^ 5 / 3) * h ^ 4 := by ring
      have htri := norm_three_sub_le ((1 / 2 : ℂ) * Complex.I * c₂ * (θ : ℂ) ^ 4)
        (((1 / 2 : ℂ) * c₂ * (θ : ℂ) ^ 5) / Δμ)
        (((1 / 4 : ℂ) * Complex.I * c₂ ^ 2 * (θ : ℂ) ^ 9) / Δμ)
      dsimp only [δ, Ka]; linarith
    have hnode_bound : ‖simpleWaveNodeAmp lam h κ T - E₀‖ ≤ (K1 + 2 * Ka) * h ^ 4 := by
      have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
      have hc1_id : μ₁ * (μ₂ - Complex.I * θ) / (Complex.I * θ * Δμ) = 1 + δ := by
        rw [show μ₂ = Δμ + μ₁ by dsimp [Δμ]; ring, hμ₁_exp]; dsimp [δ]
        field_simp [hθc, hΔμ_ne, Complex.I_ne_zero]; ring_nf; simp only [Complex.I_sq]; ring
      have hc2_id : μ₂ * (Complex.I * θ - μ₁) / (Complex.I * θ * Δμ) = -δ := by
        rw [show μ₂ = Δμ + μ₁ by dsimp [Δμ]; ring, hμ₁_exp]; dsimp [δ]
        field_simp [hθc, hΔμ_ne, Complex.I_ne_zero]; ring_nf; simp only [Complex.I_sq]; ring
      have hdecomp : simpleWaveNodeAmp lam h κ T - E₀ = (E₁ - E₀) + δ * E₁ + (-δ) * E₂ := by
        rw [simpleWaveNodeAmp_def]; dsimp only; rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hθ]
        change (μ₁ * (μ₂ - Complex.I * θ) / (Complex.I * θ * Δμ)) * E₁ +
            (μ₂ * (Complex.I * θ - μ₁) / (Complex.I * θ * Δμ)) * E₂ - E₀ = _
        rw [hc1_id, hc2_id]; ring
      rw [hdecomp]
      have htri := norm_three_sum_le (E₁ - E₀) (δ * E₁) ((-δ) * E₂)
      rw [norm_mul, norm_mul, norm_neg] at htri
      have h1 : ‖δ‖ * ‖E₁‖ ≤ Ka * h ^ 4 * 1 := by gcongr
      have h2 : ‖δ‖ * ‖E₂‖ ≤ Ka * h ^ 4 * 1 := by gcongr
      linarith
    have h01 : 0 ≤ K1 := by dsimp [K1]; positivity
    have h02 : 0 ≤ K2 := by dsimp [K2]; positivity
    have h0a : 0 ≤ Ka := by dsimp [Ka]; positivity
    exact ⟨le_trans hcell_bound (mul_le_mul_of_nonneg_right
        (le_trans (by linarith) (le_max_right 1 (K1 + K2 + 2 * Ka))) (by positivity)),
      le_trans hnode_bound (mul_le_mul_of_nonneg_right
        (le_trans (by linarith) (le_max_right 1 (K1 + K2 + 2 * Ka))) (by positivity))⟩

/-- **Linear-in-wavenumber simple-wave amplitude bounds (`eq:anal_esc_a`)**: for `0 < lam` and
`0 < L`, there exist `C₃, C₄ > 0` independent of `m : ℤ`, `t ≥ 0`, and `h > 0` such that
`‖Ā_m(t)‖, ‖A_m(t)‖ ≤ C₃ + C₄ |m| h` for `κ = 2 m π / L`. -/
theorem exists_linear_mode_simpleWaveAmp_bound {lam L : ℝ} (hlam : 0 < lam) (hL : 0 < L) :
    ∃ C₃ > 0, ∃ C₄ > 0, ∀ (m : ℤ) {t h : ℝ}, 0 ≤ t → 0 < h →
      let κ : ℝ := 2 * (m : ℝ) * Real.pi / L
      ‖simpleWaveCellAmp lam h κ t‖ ≤ C₃ + C₄ * |(m : ℝ)| * h ∧
        ‖simpleWaveNodeAmp lam h κ t‖ ≤ C₃ + C₄ * |(m : ℝ)| * h := by
  refine ⟨95 / 3, by norm_num, 6 * Real.pi / L, by positivity, fun m {t h} ht hh ↦ ?_⟩
  intro κ
  have hθ_abs : |κ * h| = (2 * Real.pi / L) * |(m : ℝ)| * h := by
    dsimp [κ]
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
      abs_of_pos hL, abs_of_pos hh]
    ring
  by_cases hθ : κ * h = 0
  · rw [simpleWaveCellAmp_def, simpleWaveNodeAmp_def]; dsimp only
    rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hθ h0, ite_eq_left_iff.mpr fun h0 ↦ absurd hθ h0,
      norm_one]
    have hnonneg : 0 ≤ (6 * Real.pi / L) * |(m : ℝ)| * h := by positivity
    constructor <;> linarith
  · set θ := κ * h; set μ₁ := advectionRoot1 θ; set μ₂ := advectionRoot2 θ; set Δμ := μ₂ - μ₁
    set E₁ := Complex.exp (-(lam / h : ℝ) * μ₁ * t)
    set E₂ := Complex.exp (-(lam / h : ℝ) * μ₂ * t)
    have hΔμ_ge : 3 ≤ ‖Δμ‖ := three_le_norm_advectionRoot2_sub_root1 θ
    have hE₁_norm : ‖E₁‖ ≤ 1 := norm_cexp_advectionRoot1_le_one hlam hh ht κ
    have hE₂_norm : ‖E₂‖ ≤ 1 := norm_cexp_advectionRoot2_le_one hlam hh ht κ
    have hμ₁_b : ‖μ₁‖ ≤ 5 := norm_advectionRoot1_le θ
    have hμ₂_b : ‖μ₂‖ ≤ 5 := norm_advectionRoot2_le θ
    have hμ₁_lin : ‖μ₁‖ ≤ 9 * |θ| := norm_advectionRoot1_le_nine_mul_abs θ
    have hθ_pos : 0 < |θ| := abs_pos.mpr hθ
    have hIθ : ‖Complex.I * (θ : ℂ)‖ = |θ| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hb1 : ‖μ₂ - Complex.I * θ‖ ≤ 5 + |θ| := by linarith [norm_sub_le μ₂ (Complex.I * θ)]
    have hb2_5 : ‖Complex.I * θ - μ₁‖ ≤ |θ| + 5 := by linarith [norm_sub_le (Complex.I * θ) μ₁]
    have hb2_lin : ‖Complex.I * θ - μ₁‖ ≤ |θ| + 9 * |θ| := by
      linarith [norm_sub_le (Complex.I * θ) μ₁]
    have hcell : ‖simpleWaveCellAmp lam h κ t‖ ≤ 95 / 3 + 3 * |θ| := by
      rw [simpleWaveCellAmp_def]; dsimp only; rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hθ]
      change ‖((μ₂ - Complex.I * θ) / Δμ) * E₁ + ((Complex.I * θ - μ₁) / Δμ) * E₂‖ ≤ _
      refine le_trans (norm_add_le _ _) ?_; rw [norm_mul, norm_div, norm_mul, norm_div]
      have h1 : (‖μ₂ - Complex.I * θ‖ / ‖Δμ‖) * ‖E₁‖ ≤ ((5 + |θ|) / 3) * 1 := by gcongr
      have h2 : (‖Complex.I * θ - μ₁‖ / ‖Δμ‖) * ‖E₂‖ ≤ ((|θ| + 5) / 3) * 1 := by gcongr
      linarith
    have hnode : ‖simpleWaveNodeAmp lam h κ t‖ ≤ 95 / 3 + 3 * |θ| := by
      rw [simpleWaveNodeAmp_def]; dsimp only; rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hθ]
      change ‖(μ₁ * (μ₂ - Complex.I * θ) / (Complex.I * θ * Δμ)) * E₁ +
          (μ₂ * (Complex.I * θ - μ₁) / (Complex.I * θ * Δμ)) * E₂‖ ≤ _
      refine le_trans (norm_add_le _ _) ?_; simp only [norm_mul, norm_div, hIθ]
      have h1 : (‖μ₁‖ * ‖μ₂ - Complex.I * θ‖ / (|θ| * ‖Δμ‖)) * ‖E₁‖ ≤
          (9 * |θ| * (5 + |θ|) / (|θ| * 3)) * 1 := by gcongr
      have h2 : (‖μ₂‖ * ‖Complex.I * θ - μ₁‖ / (|θ| * ‖Δμ‖)) * ‖E₂‖ ≤
          (5 * (|θ| + 9 * |θ|) / (|θ| * 3)) * 1 := by gcongr
      have hid : (9 * |θ| * (5 + |θ|) / (|θ| * 3)) * 1 +
          (5 * (|θ| + 9 * |θ|) / (|θ| * 3)) * 1 = 95 / 3 + 3 * |θ| := by
        field_simp [hθ_pos.ne']; ring
      linarith
    rw [show 95 / 3 + 3 * |θ| = 95 / 3 + (6 * Real.pi / L) * |(m : ℝ)| * h by
      dsimp [θ]; rw [hθ_abs]; ring] at hcell hnode
    exact ⟨hcell, hnode⟩

end SimpleWave

/-! ### Periodicity Helpers and Uniqueness of Periodic Semi-Discrete HV Solutions -/

section PeriodicUniqueness

/-- Unit norm bound `‖(1 / h) ∫_{x_j}^{x_{j+1}} e^{i κ x} dx‖ ≤ 1` (`section_anal.tex` L138,
L245). -/
theorem norm_exactCellAverage_exp_le_one {h : ℝ} (hh : 0 < h) (κ : ℝ) (j : ℤ) :
    ‖exactCellAverage h (fun x : ℝ ↦ Complex.exp (Complex.I * κ * x)) j‖ ≤ 1 := by
  rw [exactCellAverage_apply, Complex.real_smul, Complex.ofReal_inv, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x : ℝ ↦ Complex.exp (Complex.I * κ * x))
    (a := gridNode h j) (b := gridNode h (j + 1)) (C := (1 : ℝ)) fun x _ ↦ by
      rw [show Complex.I * (κ : ℂ) * (x : ℂ) = ((κ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  rw [gridNode_add_one, add_sub_cancel_left, abs_of_pos hh, one_mul] at hint
  rw [gridNode_add_one]
  calc h⁻¹ * ‖∫ x in gridNode h j..gridNode h j + h, Complex.exp (Complex.I * κ * x)‖
      ≤ h⁻¹ * h := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 1 := inv_mul_cancel₀ hh.ne'

private lemma exp_two_pi_mode_periodic {L : ℝ} (hL : 0 < L) (m : ℤ) (x : ℝ) :
    Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * ((x + L : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * (x : ℂ)) := by
  have harg : Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * ((x + L : ℝ) : ℂ) =
      Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * (x : ℂ) +
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hL.ne']
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma gridNode_add_nat_div {L : ℝ} {N : ℕ} (hN : 0 < N) (j : ℤ) :
    gridNode (L / (N : ℝ)) (j + (N : ℤ)) = gridNode (L / (N : ℝ)) j + L := by
  simp only [gridNode_apply]; push_cast; field_simp [Nat.cast_ne_zero.mpr hN.ne']

/-- The nodal simple-wave mode `j ↦ simpleWaveNodeSol lam (L / N) (2 m π / L) j t` is
`N`-periodic in `j : ℤ`. -/
theorem simpleWaveNodeSol_periodic {L lam : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (m : ℤ)
    (t : ℝ) :
    Function.Periodic
      (fun j ↦ simpleWaveNodeSol lam (L / (N : ℝ)) (2 * (m : ℝ) * Real.pi / L) j t)
      (N : ℤ) := fun j ↦ by
  simp only [simpleWaveNodeSol_apply, gridNode_add_nat_div hN j]
  congr 1; exact exp_two_pi_mode_periodic hL m (gridNode (L / (N : ℝ)) j)

/-- The cell-average simple-wave mode `j ↦ simpleWaveCellSol lam (L / N) (2 m π / L) j t` is
`N`-periodic in `j : ℤ`. -/
theorem simpleWaveCellSol_periodic {L lam : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (m : ℤ)
    (t : ℝ) :
    Function.Periodic
      (fun j ↦ simpleWaveCellSol lam (L / (N : ℝ)) (2 * (m : ℝ) * Real.pi / L) j t)
      (N : ℤ) := fun j ↦ by
  simp only [simpleWaveCellSol_apply, exactCellAverage_apply]
  congr 2
  rw [gridNode_add_nat_div hN j,
    show gridNode (L / (N : ℝ)) ((j + (N : ℤ)) + 1) = gridNode (L / (N : ℝ)) (j + 1) + L by
      rw [show (j + (N : ℤ)) + 1 = (j + 1) + (N : ℤ) by ring]; exact gridNode_add_nat_div hN _,
    ← intervalIntegral.integral_comp_add_right
      (fun x : ℝ ↦
        Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * (x : ℂ))) L]
  exact intervalIntegral.integral_congr fun x _ ↦ exp_two_pi_mode_periodic hL m x

private def cNormSq (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

private lemma cNormSq_apply (z : ℂ) : cNormSq z = z.re ^ 2 + z.im ^ 2 := by rfl

private lemma cNormSq_nonneg (z : ℂ) : 0 ≤ cNormSq z := by rw [cNormSq_apply]; positivity

private lemma ddoLeftComplex_sub (h : ℝ) (u₁ c₁ u₂ c₂ : ℤ → ℂ) (j : ℤ) :
    ddoLeftComplex h u₁ c₁ j - ddoLeftComplex h u₂ c₂ j =
      ddoLeftComplex h (fun k ↦ u₁ k - u₂ k) (fun k ↦ c₁ k - c₂ k) j := by
  simp only [ddoLeftComplex_def]; ring

private lemma hasDerivAt_cNormSq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ cNormSq (f s)) (2 * (f t).re * f'.re + 2 * (f t).im * f'.im) t := by
  simp only [cNormSq_apply]
  have hre : HasDerivAt (fun s ↦ (f s).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun s ↦ (f s).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  exact ((hre.pow 2).add (him.pow 2)).congr_deriv (by ring)

private lemma two_mul_inner_neg_real_mul_le (c : ℝ) (z w : ℂ) :
    2 * z.re * ((((-c : ℝ) : ℂ) * w).re) + 2 * z.im * ((((-c : ℝ) : ℂ) * w).im) ≤
      |c| * (cNormSq z + cNormSq w) := by
  simp only [cNormSq_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  rcases le_or_gt 0 c with hc | hc
  · rw [abs_of_nonneg hc]; nlinarith [sq_nonneg (z.re + w.re), sq_nonneg (z.im + w.im)]
  · rw [abs_of_neg hc]; nlinarith [sq_nonneg (z.re - w.re), sq_nonneg (z.im - w.im)]

private lemma cNormSq_sub_le (a b : ℂ) :
    cNormSq (a - b) ≤ 2 * (cNormSq a + cNormSq b) := by
  simp only [cNormSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg (a.re + b.re), sq_nonneg (a.im + b.im)]

private lemma real_lin_four_sq_le (x₁ x₂ x₃ x₄ : ℝ) :
    (x₁ - (7 / 2 : ℝ) * x₂ + 2 * x₃ + (1 / 2 : ℝ) * x₄) ^ 2 ≤
      49 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) := by
  nlinarith [sq_nonneg (x₁ - (-7 / 2) * x₂), sq_nonneg (x₁ - 2 * x₃),
    sq_nonneg (x₁ - (1 / 2) * x₄), sq_nonneg ((-7 / 2) * x₂ - 2 * x₃),
    sq_nonneg ((-7 / 2) * x₂ - (1 / 2) * x₄), sq_nonneg (2 * x₃ - (1 / 2) * x₄),
    sq_nonneg x₁, sq_nonneg x₂, sq_nonneg x₃, sq_nonneg x₄]

private lemma cNormSq_ddoLeft_num_le (u₁ u₂ u₃ u₄ : ℂ) :
    cNormSq (u₁ - (7 / 2 : ℂ) * u₂ + 2 * u₃ + (1 / 2 : ℂ) * u₄) ≤
      49 * (cNormSq u₁ + cNormSq u₂ + cNormSq u₃ + cNormSq u₄) := by
  set w := u₁ - (7 / 2 : ℂ) * u₂ + 2 * u₃ + (1 / 2 : ℂ) * u₄
  have hre : w.re = u₁.re - (7 / 2 : ℝ) * u₂.re + 2 * u₃.re + (1 / 2 : ℝ) * u₄.re := by
    dsimp [w]; simp
  have him : w.im = u₁.im - (7 / 2 : ℝ) * u₂.im + 2 * u₃.im + (1 / 2 : ℝ) * u₄.im := by
    dsimp [w]; simp
  simp only [cNormSq_apply] at *
  change w.re ^ 2 + w.im ^ 2 ≤ _
  rw [hre, him]
  linarith [real_lin_four_sq_le u₁.re u₂.re u₃.re u₄.re,
    real_lin_four_sq_le u₁.im u₂.im u₃.im u₄.im]

private lemma sum_range_shift_add_one {N : ℕ} {f : ℤ → ℝ} (hf : Function.Periodic f (N : ℤ)) :
    ∑ j ∈ Finset.range N, f ((j : ℤ) + 1) = ∑ j ∈ Finset.range N, f (j : ℤ) := by
  have htel : ∑ j ∈ Finset.range N, (f ((j : ℤ) + 1) - f (j : ℤ)) = f (N : ℤ) - f 0 := by
    simpa using Finset.sum_range_sub (fun n : ℕ ↦ f (n : ℤ)) N
  have h0 : f (N : ℤ) = f 0 := by simpa using hf 0
  rw [h0, sub_self, Finset.sum_sub_distrib, sub_eq_zero] at htel
  exact htel

private lemma sum_range_shift_sub_one {N : ℕ} {f : ℤ → ℝ} (hf : Function.Periodic f (N : ℤ)) :
    ∑ j ∈ Finset.range N, f ((j : ℤ) - 1) = ∑ j ∈ Finset.range N, f (j : ℤ) := by
  have htel :
      ∑ j ∈ Finset.range N, (f (j : ℤ) - f ((j : ℤ) - 1)) = f ((N : ℤ) - 1) - f (-1) := by
    simpa [sub_add_cancel] using Finset.sum_range_sub (fun n : ℕ ↦ f ((n : ℤ) - 1)) N
  have h0 : f ((N : ℤ) - 1) = f (-1) := by
    rw [show (N : ℤ) - 1 = -1 + (N : ℤ) by ring]; exact hf (-1)
  rw [h0, sub_self, Finset.sum_sub_distrib, sub_eq_zero] at htel
  exact htel.symm

private lemma periodic_int_eval {α : Type*} {f : ℤ → α} {N : ℕ} (hN : 0 < N)
    (hf : Function.Periodic f (N : ℤ)) (j : ℤ) :
    f j = f ((j % (N : ℤ)).toNat : ℤ) := by
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  rw [Int.toNat_of_nonneg (Int.emod_nonneg j hNpos.ne')]
  have hq := hf.int_mul (j / (N : ℤ)) (j % (N : ℤ))
  simp only [Int.cast_id] at hq
  rw [← hq, mul_comm, Int.emod_add_mul_ediv]

private lemma eq_zero_of_cNormSq_add_eq_zero {a b : ℂ} (h : cNormSq a + cNormSq b = 0) :
    a = 0 ∧ b = 0 := by
  rw [cNormSq_apply, cNormSq_apply] at h
  have hsq : ∀ {x : ℝ}, x ^ 2 ≤ 0 → x = 0 :=
    fun hx ↦ sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg _))
  exact ⟨Complex.ext (hsq (by linarith [sq_nonneg a.im, sq_nonneg b.re, sq_nonneg b.im]))
    (hsq (by linarith [sq_nonneg a.re, sq_nonneg b.re, sq_nonneg b.im])),
    Complex.ext (hsq (by linarith [sq_nonneg a.re, sq_nonneg a.im, sq_nonneg b.im]))
      (hsq (by linarith [sq_nonneg a.re, sq_nonneg a.im, sq_nonneg b.re]))⟩

/-- Uniqueness of `N`-periodic solutions to the semi-discrete 1D linear advection HV ODE system
(`eq:anal_adv_ode`) on `[0, T]` (`section_anal.tex` L10–16), proved by discrete `L²` energy
decay. -/
theorem eq_of_isSemiDiscreteAdvectionSol_periodic {lam h T : ℝ} {N : ℕ} (hN : 0 < N)
    {wNode₁ wCell₁ wNode₂ wCell₂ : ℤ → ℝ → ℂ}
    (hper₁ : ∀ t ∈ Set.Icc 0 T,
      Function.Periodic (fun j ↦ wNode₁ j t) (N : ℤ) ∧
        Function.Periodic (fun j ↦ wCell₁ j t) (N : ℤ))
    (hper₂ : ∀ t ∈ Set.Icc 0 T,
      Function.Periodic (fun j ↦ wNode₂ j t) (N : ℤ) ∧
        Function.Periodic (fun j ↦ wCell₂ j t) (N : ℤ))
    (hcont₁ : ∀ j : ℤ, ContinuousOn (wNode₁ j) (Set.Icc 0 T) ∧
      ContinuousOn (wCell₁ j) (Set.Icc 0 T))
    (hcont₂ : ∀ j : ℤ, ContinuousOn (wNode₂ j) (Set.Icc 0 T) ∧
      ContinuousOn (wCell₂ j) (Set.Icc 0 T))
    (hode₁ : ∀ j : ℤ, ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (wCell₁ j) (-(lam / h) * (wNode₁ (j + 1) t - wNode₁ j t)) t ∧
        HasDerivAt (wNode₁ j)
          (-lam * ddoLeftComplex h (fun k ↦ wNode₁ k t) (fun k ↦ wCell₁ k t) j) t)
    (hode₂ : ∀ j : ℤ, ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (wCell₂ j) (-(lam / h) * (wNode₂ (j + 1) t - wNode₂ j t)) t ∧
        HasDerivAt (wNode₂ j)
          (-lam * ddoLeftComplex h (fun k ↦ wNode₂ k t) (fun k ↦ wCell₂ k t) j) t)
    (hic : ∀ j : ℤ, wNode₁ j 0 = wNode₂ j 0 ∧ wCell₁ j 0 = wCell₂ j 0) :
    ∀ t ∈ Set.Icc 0 T, ∀ j : ℤ, wNode₁ j t = wNode₂ j t ∧ wCell₁ j t = wCell₂ j t := by
  let dNode : ℤ → ℝ → ℂ := fun j t ↦ wNode₁ j t - wNode₂ j t
  let dCell : ℤ → ℝ → ℂ := fun j t ↦ wCell₁ j t - wCell₂ j t
  let E : ℝ → ℝ := fun t ↦
    ∑ j ∈ Finset.range N, (cNormSq (dCell (j : ℤ) t) + cNormSq (dNode (j : ℤ) t))
  let M : ℝ := 103 * |lam / h|
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-M * t) * E t
  have hdper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun j ↦ dNode j t) (N : ℤ) ∧
      Function.Periodic (fun j ↦ dCell j t) (N : ℤ) := fun t ht ↦
    ⟨fun j ↦ congrArg₂ (· - ·) ((hper₁ t ht).1 j) ((hper₂ t ht).1 j),
      fun j ↦ congrArg₂ (· - ·) ((hper₁ t ht).2 j) ((hper₂ t ht).2 j)⟩
  have hE_cont : ContinuousOn E (Set.Icc 0 T) := by
    suffices ∀ k : ℕ, ContinuousOn (fun t ↦
        ∑ j ∈ Finset.range k, (cNormSq (dCell (j : ℤ) t) + cNormSq (dNode (j : ℤ) t)))
        (Set.Icc 0 T) from this N
    intro k; induction k with
    | zero => simp [continuousOn_const]
    | succ k ih =>
      simp_rw [Finset.sum_range_succ]; refine ih.add ?_
      simp only [cNormSq_apply]
      have hc := (hcont₁ (k : ℤ)).2.sub (hcont₂ (k : ℤ)).2
      have hn := (hcont₁ (k : ℤ)).1.sub (hcont₂ (k : ℤ)).1
      exact ((Complex.continuous_re.comp_continuousOn hc).pow 2 |>.add
        ((Complex.continuous_im.comp_continuousOn hc).pow 2)).add
        ((Complex.continuous_re.comp_continuousOn hn).pow 2 |>.add
          ((Complex.continuous_im.comp_continuousOn hn).pow 2))
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hE_cont
  have hφ_deriv : ∀ t ∈ interior (Set.Icc 0 T), ∃ φ', HasDerivAt φ φ' t ∧ φ' ≤ 0 := by
    intro t ht_int
    rw [interior_Icc] at ht_int
    have ht_icc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht_int
    have hd_ode : ∀ j : ℤ,
        HasDerivAt (dCell j) (-(lam / h : ℝ) * (dNode (j + 1) t - dNode j t)) t ∧
          HasDerivAt (dNode j)
            (-lam * ddoLeftComplex h (fun k ↦ dNode k t) (fun k ↦ dCell k t) j) t := fun j ↦
      ⟨((hode₁ j t ht_int).1.sub (hode₂ j t ht_int).1).congr_deriv
          (by dsimp [dNode]; push_cast; ring),
        ((hode₁ j t ht_int).2.sub (hode₂ j t ht_int).2).congr_deriv
          (by dsimp [dNode, dCell]; rw [← mul_sub, ddoLeftComplex_sub])⟩
    let derivTerm : ℕ → ℝ := fun j ↦
      let dc' : ℂ := -(lam / h : ℝ) * (dNode ((j : ℤ) + 1) t - dNode (j : ℤ) t)
      let dn' : ℂ := -lam * ddoLeftComplex h (fun k ↦ dNode k t) (fun k ↦ dCell k t) (j : ℤ)
      (2 * (dCell (j : ℤ) t).re * dc'.re + 2 * (dCell (j : ℤ) t).im * dc'.im) +
        (2 * (dNode (j : ℤ) t).re * dn'.re + 2 * (dNode (j : ℤ) t).im * dn'.im)
    have hE_deriv : HasDerivAt E (∑ j ∈ Finset.range N, derivTerm j) t :=
      HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_cNormSq (hd_ode (j : ℤ)).1).add (hasDerivAt_cNormSq (hd_ode (j : ℤ)).2)
    have hexp_deriv : HasDerivAt (fun s ↦ Real.exp (-M * s)) (-M * Real.exp (-M * t)) t :=
      (((hasDerivAt_id t).const_mul (-M)).exp).congr_deriv (by simp; ring)
    have hφ_hasDeriv :
        HasDerivAt φ (Real.exp (-M * t) * ((∑ j ∈ Finset.range N, derivTerm j) - M * E t)) t :=
      (hexp_deriv.mul hE_deriv).congr_deriv (by ring)
    refine ⟨_, hφ_hasDeriv, mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_⟩
    let SC : ℝ := ∑ j ∈ Finset.range N, cNormSq (dCell (j : ℤ) t)
    let SN : ℝ := ∑ j ∈ Finset.range N, cNormSq (dNode (j : ℤ) t)
    have hE_eq : E t = SC + SN := Finset.sum_add_distrib
    have hterm_le : ∀ j : ℕ, derivTerm j ≤
        |lam / h| * (cNormSq (dCell (j : ℤ) t) +
          2 * (cNormSq (dNode ((j : ℤ) + 1) t) + cNormSq (dNode (j : ℤ) t))) +
        |lam / h| * (cNormSq (dNode (j : ℤ) t) +
          49 * (cNormSq (dNode ((j : ℤ) - 1) t) + cNormSq (dCell ((j : ℤ) - 1) t) +
            cNormSq (dNode (j : ℤ) t) + cNormSq (dCell (j : ℤ) t))) := by
      intro j; dsimp only [derivTerm]
      set dc := dNode ((j : ℤ) + 1) t - dNode (j : ℤ) t
      set dn := dNode ((j : ℤ) - 1) t - (7 / 2 : ℂ) * dCell ((j : ℤ) - 1) t +
        2 * dNode (j : ℤ) t + (1 / 2 : ℂ) * dCell (j : ℤ) t
      have hc_eq : -((lam / h : ℝ) : ℂ) * dc = (((-(lam / h) : ℝ) : ℂ)) * dc := by
        push_cast; ring
      have hn_eq : -(lam : ℂ) * ddoLeftComplex h (fun k ↦ dNode k t) (fun k ↦ dCell k t) (j : ℤ) =
          (((-(lam / h) : ℝ) : ℂ)) * dn := by
        rw [ddoLeftComplex_def]; dsimp [dn]; push_cast; ring
      have h1 := two_mul_inner_neg_real_mul_le (lam / h) (dCell (j : ℤ) t) dc
      have h2 := two_mul_inner_neg_real_mul_le (lam / h) (dNode (j : ℤ) t) dn
      rw [← hc_eq] at h1; rw [← hn_eq] at h2
      have h1' : cNormSq dc ≤
          2 * (cNormSq (dNode ((j : ℤ) + 1) t) + cNormSq (dNode (j : ℤ) t)) :=
        cNormSq_sub_le _ _
      have h2' : cNormSq dn ≤ 49 * (cNormSq (dNode ((j : ℤ) - 1) t) +
          cNormSq (dCell ((j : ℤ) - 1) t) + cNormSq (dNode (j : ℤ) t) +
          cNormSq (dCell (j : ℤ) t)) := cNormSq_ddoLeft_num_le _ _ _ _
      exact add_le_add
        (le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)))
        (le_trans h2 (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)))
    have hshift_n_add : ∑ j ∈ Finset.range N, cNormSq (dNode ((j : ℤ) + 1) t) = SN :=
      sum_range_shift_add_one (f := fun k : ℤ ↦ cNormSq (dNode k t)) fun j ↦ by
        dsimp only; exact congrArg cNormSq ((hdper t ht_icc).1 j)
    have hshift_n_sub : ∑ j ∈ Finset.range N, cNormSq (dNode ((j : ℤ) - 1) t) = SN :=
      sum_range_shift_sub_one (f := fun k : ℤ ↦ cNormSq (dNode k t)) fun j ↦ by
        dsimp only; exact congrArg cNormSq ((hdper t ht_icc).1 j)
    have hshift_c_sub : ∑ j ∈ Finset.range N, cNormSq (dCell ((j : ℤ) - 1) t) = SC :=
      sum_range_shift_sub_one (f := fun k : ℤ ↦ cNormSq (dCell k t)) fun j ↦ by
        dsimp only; exact congrArg cNormSq ((hdper t ht_icc).2 j)
    have hsum_le : ∑ j ∈ Finset.range N, derivTerm j ≤ |lam / h| * (99 * SC + 103 * SN) := by
      refine le_trans (Finset.sum_le_sum fun j _ ↦ hterm_le j) ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hshift_n_add, hshift_n_sub,
        hshift_c_sub]
      change |lam / h| * (SC + 2 * (SN + SN)) +
        |lam / h| * (SN + 49 * (SN + SC + SN + SC)) ≤ _
      exact le_of_eq (by ring)
    have hSC : 0 ≤ SC := Finset.sum_nonneg fun _ _ ↦ cNormSq_nonneg _
    have hSN : 0 ≤ SN := Finset.sum_nonneg fun _ _ ↦ cNormSq_nonneg _
    rw [hE_eq]; dsimp only [M]; nlinarith [abs_nonneg (lam / h)]
  have hanti : AntitoneOn φ (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hφ_cont
      (fun x hx ↦ (hφ_deriv x hx).choose_spec.1.differentiableAt.differentiableWithinAt)
      fun x hx ↦ by rcases hφ_deriv x hx with ⟨φ', hφ', hle⟩; rwa [hφ'.deriv]
  have hE0 : E 0 = 0 := Finset.sum_eq_zero fun j _ ↦ by
    have hj0 := hic (j : ℤ)
    simp [cNormSq_apply, dCell, dNode, hj0.1, hj0.2]
  intro t ht j
  have hφ_le : φ t ≤ 0 := by
    have := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
    simpa [φ, hE0] using this
  have hE_zero : E t = 0 := le_antisymm
    (by have := Real.exp_pos (-M * t); dsimp [φ] at hφ_le; nlinarith)
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (cNormSq_nonneg _) (cNormSq_nonneg _))
  have hterm_zero : ∀ k ∈ Finset.range N,
      cNormSq (dCell (k : ℤ) t) + cNormSq (dNode (k : ℤ) t) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      add_nonneg (cNormSq_nonneg _) (cNormSq_nonneg _)).mp hE_zero
  have hNpos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  have hk_lt : (j % (N : ℤ)).toNat < N := by
    zify; rw [Int.toNat_of_nonneg (Int.emod_nonneg j hNpos.ne')]
    exact Int.emod_lt_of_pos j hNpos
  have ⟨hdc_k, hdn_k⟩ := eq_zero_of_cNormSq_add_eq_zero
    (hterm_zero _ (Finset.mem_range.mpr hk_lt))
  exact ⟨sub_eq_zero.mp ((periodic_int_eval hN (hdper t ht).1 j).trans hdn_k),
    sub_eq_zero.mp ((periodic_int_eval hN (hdper t ht).2 j).trans hdc_k)⟩

end PeriodicUniqueness

end Papers.arxiv_2308_10357
