module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Ning and Taylor McDonnell,
   "Automating Steady and Unsteady Adjoints: Efficiently Utilizing Implicit and Algorithmic
   Differentiation", arXiv:2306.15243 (v1), https://arxiv.org/abs/2306.15243. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15243.ExplicitUnsteadyAdjoint
public import Papers.arxiv_2306_15243.HeatPlateModel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Implicit Euler and Explicit Tsitouras 5/4 Unsteady Adjoints for the 2D Heat Plate

This module formalizes Sections 3.2 and 3.3 (lines 520–585) of Ning and McDonnell,
*Automating Steady and Unsteady Adjoints: Efficiently Utilizing Implicit and Algorithmic
Differentiation* (`arXiv:2306.15243`), instantiating both the implicit unsteady adjoint framework
(`UnsteadyAdjoint.lean`) and the stepwise explicit reverse-mode adjoint framework
(`ExplicitUnsteadyAdjoint.lean`) on the 2D thin-plate convective-radiative heat-transfer benchmark
(`HeatPlateModel.lean`).

## Main declarations

* `implicitEulerPlateStepRes`, `hasMarkovOrder_one_implicitEulerPlateStepRes`,
  `stepStateJac_implicitEulerPlateStepRes_zero`, `stepStateJac_implicitEulerPlateStepRes_succ`,
  `posDef_stepStateJac_implicitEulerPlateStepRes_diag`,
  `isUnit_stateJac_trajResidual_implicitEulerPlate`, `reverseSubst_implicitEulerPlate_lt`:
  1-step Markov implicit Euler step residuals for the 2D heat plate, symmetric positive
  definiteness and invertibility of every step Jacobian `I - dt • (∂F/∂y_m)` and of the full
  stacked trajectory Jacobian at non-negative temperatures for all `3 ≤ n` and `0 < dt`, and the
  backward implicit Euler adjoint recurrence.
* `explicitRKStep`, `rkStage`, `rkStage_eq`, `contDiff_explicitRKStep`, `tsit5Stages`, `tsit5A`,
  `tsit5B`, `tsit5B_sum_eq_one`, `tsit5A_last_row_eq_tsit5B`, `explicitRKPlateStep`,
  `isCausalExplicitStep_explicitRKPlateStep`, `hasExplicitMarkovOrder_one_explicitRKPlateStep`,
  `coordGrad_upperLeftTemp_explicitRK_eq_explicitReverseGradAccum`: general `s`-stage explicit
  Runge-Kutta time stepping, the 7-stage FSAL Tsitouras 5/4 Butcher tableau (`Tsitouras2011`),
  and exact equality between the stepwise reverse-mode adjoint accumulation and the coordinate
  gradient of the terminal upper-left plate temperature.
* `upperLeftTempOutput`, `upperLeftTempSeed`, `exists_heatPlateUnsteadyWitness_n3`: upper-left
  interior temperature objective and concrete `3 × 3` benchmark instantiation under the paper's
  physical constants.

## Source correspondence

Corresponds to `implicitad.tex`, Sections 3.2–3.3 (lines 520–585):
* Implicit Euler discretization and terminal upper-left temperature objective (lines 520–549):
  `implicitEulerPlateStepRes`, `isUnit_stateJac_trajResidual_implicitEulerPlate`,
  `reverseSubst_implicitEulerPlate_lt`, `upperLeftTempOutput`.
* Explicit Tsitouras 5/4 Runge-Kutta time stepping and stepwise reverse AD (lines 551–585):
  `explicitRKStep`, `tsit5Stages`, `tsit5A`, `tsit5B`, `explicitRKPlateStep`,
  `coordGrad_upperLeftTemp_explicitRK_eq_explicitReverseGradAccum`.

## Formalization Notes

None (see `HeatPlateModel.lean` and `README.md#formalization-notes` for Eq. (516)).
-/

@[expose] public section

namespace Papers.arxiv_2306_15243

open AdjointSensitivity Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Implicit Euler Unsteady Adjoint for the 2D Thin Plate (Section 3.2) -/

section ImplicitEulerPlate

/-- Implicit Euler step residual for the 2D thin-plate ODEs (Section 3.2, line 523):
`r_0(u, y) = y_0 - yInit`, and for `m > 0`,
`r_m(u, y) = y_m - y_{m-1} - dt • F(u_m, y_m)`. -/
def implicitEulerPlateStepRes (n n_t : ℕ) (condCoeff beta gamma Ta dt : ℝ)
    (yInit : PlateInterior n → ℝ) (m : Fin (n_t + 1))
    (uFlat : Fin (n_t + 1) × Fin n → ℝ)
    (y : Fin (n_t + 1) → PlateInterior n → ℝ) : PlateInterior n → ℝ :=
  if hm : m.1 = 0 then
    y m - yInit
  else
    y m - y ⟨m.1 - 1, by omega⟩ -
      dt • heatPlateRhs n condCoeff beta gamma Ta (packTraj.symm uFlat m) (y m)

/-- `implicitEulerPlateStepRes` is a 1-step Markov scheme (`HasMarkovOrder 1`), hence causal. -/
theorem hasMarkovOrder_one_implicitEulerPlateStepRes (n n_t : ℕ)
    (condCoeff beta gamma Ta dt : ℝ) (yInit : PlateInterior n → ℝ) :
    HasMarkovOrder 1 (implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit) := by
  intro m uFlat y₁ y₂ hEq
  simp only [implicitEulerPlateStepRes]
  split_ifs with hm
  · rw [hEq m le_rfl (Nat.le_add_right _ _)]
  · have hm1 : (⟨m.1 - 1, by omega⟩ : Fin (n_t + 1)) ≤ m := by
      simp only [Fin.le_def]; omega
    rw [hEq m le_rfl (Nat.le_add_right _ _), hEq ⟨m.1 - 1, by omega⟩ hm1 (by dsimp; omega)]

/-- Differentiability of each `implicitEulerPlateStepRes` step in `(uFlat, y)`. -/
theorem differentiableAt_implicitEulerPlateStepRes (n n_t : ℕ)
    (condCoeff beta gamma Ta dt : ℝ) (yInit : PlateInterior n → ℝ)
    (m : Fin (n_t + 1))
    (p : (Fin (n_t + 1) × Fin n → ℝ) × (Fin (n_t + 1) → PlateInterior n → ℝ)) :
    DifferentiableAt ℝ
      (Function.uncurry
        (implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit m)) p := by
  change DifferentiableAt ℝ
    (fun q : (Fin (n_t + 1) × Fin n → ℝ) × (Fin (n_t + 1) → PlateInterior n → ℝ) ↦
      implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit m q.1 q.2) p
  simp only [implicitEulerPlateStepRes]
  split_ifs with hm
  · have hy_m : DifferentiableAt ℝ
        (fun q : (Fin (n_t + 1) × Fin n → ℝ) × (Fin (n_t + 1) → PlateInterior n → ℝ) ↦ q.2 m) p :=
      differentiableAt_pi.mp differentiableAt_snd m
    exact hy_m.sub (differentiableAt_const yInit)
  · have hy_m : DifferentiableAt ℝ
        (fun q : (Fin (n_t + 1) × Fin n → ℝ) × (Fin (n_t + 1) → PlateInterior n → ℝ) ↦ q.2 m) p :=
      differentiableAt_pi.mp differentiableAt_snd m
    have hy_prev : DifferentiableAt ℝ
        (fun q : (Fin (n_t + 1) × Fin n → ℝ) × (Fin (n_t + 1) → PlateInterior n → ℝ) ↦
          q.2 ⟨m.1 - 1, by omega⟩) p :=
      differentiableAt_pi.mp differentiableAt_snd (⟨m.1 - 1, by omega⟩ : Fin (n_t + 1))
    have hu_m : DifferentiableAt ℝ
        (fun q : (Fin (n_t + 1) × Fin n → ℝ) × (Fin (n_t + 1) → PlateInterior n → ℝ) ↦
          packTraj.symm q.1 m) p := by
      rw [differentiableAt_pi]
      intro c
      exact differentiableAt_pi.mp differentiableAt_fst (m, c)
    have hrhs := ((contDiff_uncurry_heatPlateRhs n condCoeff beta gamma Ta).differentiable
      (by simp)).differentiableAt.comp p (hu_m.prodMk hy_m)
    exact (hy_m.sub hy_prev).sub (hrhs.const_smul dt)

/-- At `m = 0`, the diagonal state Jacobian of `implicitEulerPlateStepRes` is the identity `1`. -/
theorem stepStateJac_implicitEulerPlateStepRes_zero (n n_t : ℕ)
    (condCoeff beta gamma Ta dt : ℝ) (yInit : PlateInterior n → ℝ)
    (uFlat : Fin (n_t + 1) × Fin n → ℝ) (y : Fin (n_t + 1) → PlateInterior n → ℝ) :
    stepStateJac (implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit)
      uFlat y 0 0 = 1 := by
  ext p q
  have hfun : (fun w : PlateInterior n → ℝ ↦
      implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit 0 uFlat
        (Function.update y 0 w) p) = fun w ↦ w p - yInit p := by
    ext w
    simp [implicitEulerPlateStepRes]
  have hp : HasFDerivAt (fun w : PlateInterior n → ℝ ↦ w p)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PlateInterior n ↦ ℝ) p) (y 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PlateInterior n ↦ ℝ) p).hasFDerivAt
  rw [stepStateJac_apply, hfun, (hp.sub_const (yInit p)).fderiv]
  simp [Matrix.one_apply, Pi.single_apply]

/-- For `0 < m.1`, the diagonal state Jacobian of `implicitEulerPlateStepRes` equals
`1 - dt • ∂F/∂y_m`. -/
theorem stepStateJac_implicitEulerPlateStepRes_succ (n n_t : ℕ)
    (condCoeff beta gamma Ta dt : ℝ) (yInit : PlateInterior n → ℝ)
    (uFlat : Fin (n_t + 1) × Fin n → ℝ) (y : Fin (n_t + 1) → PlateInterior n → ℝ)
    {m : Fin (n_t + 1)} (hm : 0 < m.1) :
    stepStateJac (implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit)
      uFlat y m m =
      1 - dt • stateJac (heatPlateRhs n condCoeff beta gamma Ta)
        (packTraj.symm uFlat m) (y m) := by
  have hm0 : m ≠ 0 := by intro h; rw [h] at hm; simp at hm
  have hmprev : (⟨m.1 - 1, by omega⟩ : Fin (n_t + 1)) ≠ m := by
    simp only [ne_eq, Fin.ext_iff]; omega
  ext p q
  have hfun : (fun w : PlateInterior n → ℝ ↦
      implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit m uFlat
        (Function.update y m w) p) =
      fun w ↦ w p - y ⟨m.1 - 1, by omega⟩ p -
        dt * heatPlateRhs n condCoeff beta gamma Ta (packTraj.symm uFlat m) w p := by
    ext w
    simp [implicitEulerPlateStepRes, hm0, Function.update_of_ne hmprev]
  have hp : HasFDerivAt (fun w : PlateInterior n → ℝ ↦ w p)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PlateInterior n ↦ ℝ) p) (y m) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PlateInterior n ↦ ℝ) p).hasFDerivAt
  have hrhs_diff : DifferentiableAt ℝ
      (fun w : PlateInterior n → ℝ ↦
        heatPlateRhs n condCoeff beta gamma Ta (packTraj.symm uFlat m) w p) (y m) := by
    have hrhs_all : DifferentiableAt ℝ
        (fun w : PlateInterior n → ℝ ↦
          heatPlateRhs n condCoeff beta gamma Ta (packTraj.symm uFlat m) w) (y m) := by
      change DifferentiableAt ℝ
        (fun w ↦ Function.uncurry (heatPlateRhs n condCoeff beta gamma Ta)
          (packTraj.symm uFlat m, w)) (y m)
      exact ((contDiff_uncurry_heatPlateRhs n condCoeff beta gamma Ta).differentiable
        (by simp)).differentiableAt.comp (y m)
          ((differentiableAt_const _).prodMk differentiableAt_id)
    exact differentiableAt_pi.mp hrhs_all p
  have hd := (hp.sub_const (y ⟨m.1 - 1, by omega⟩ p)).sub
    (hrhs_diff.hasFDerivAt.const_mul dt)
  rw [stepStateJac_apply, hfun]
  change fderiv ℝ ((fun w ↦ w p - y ⟨m.1 - 1, by omega⟩ p) -
    fun w ↦ dt * heatPlateRhs n condCoeff beta gamma Ta (packTraj.symm uFlat m) w p)
    (y m) (Pi.single q 1) = _
  rw [hd.fderiv]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.proj_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, stateJac_apply, Pi.single_apply, smul_eq_mul]

/-- For `0 < m.1`, the subdiagonal state Jacobian `∂r_m/∂y_{m-1}` equals `-1`. -/
theorem stepStateJac_implicitEulerPlateStepRes_subdiag (n n_t : ℕ)
    (condCoeff beta gamma Ta dt : ℝ) (yInit : PlateInterior n → ℝ)
    (uFlat : Fin (n_t + 1) × Fin n → ℝ) (y : Fin (n_t + 1) → PlateInterior n → ℝ)
    {m : Fin (n_t + 1)} (hm : 0 < m.1) :
    stepStateJac (implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit)
      uFlat y m ⟨m.1 - 1, by omega⟩ = -1 := by
  have hm0 : ¬ (m.1 = 0) := by omega
  have hmprev : (⟨m.1 - 1, by omega⟩ : Fin (n_t + 1)) ≠ m := by
    simp only [ne_eq, Fin.ext_iff]; omega
  ext p q
  have hfun : (fun w : PlateInterior n → ℝ ↦
      implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit m uFlat
        (Function.update y ⟨m.1 - 1, by omega⟩ w) p) =
      fun w ↦ (y m p -
        dt * heatPlateRhs n condCoeff beta gamma Ta (packTraj.symm uFlat m) (y m) p) - w p := by
    ext w
    simp only [implicitEulerPlateStepRes, dite_eq_right hm0, Function.update_of_ne hmprev.symm,
      Function.update_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hp : HasFDerivAt (fun w : PlateInterior n → ℝ ↦ w p)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PlateInterior n ↦ ℝ) p)
      (y ⟨m.1 - 1, by omega⟩) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : PlateInterior n ↦ ℝ) p).hasFDerivAt
  rw [stepStateJac_apply, hfun, (hp.const_sub _).fderiv]
  simp [Matrix.one_apply, Pi.single_apply]

/-- For `3 ≤ n`, `0 < dt`, `0 ≤ condCoeff`, `0 < beta`, `0 ≤ gamma`, and any non-negative
temperature trajectory `0 ≤ y m p`, every diagonal implicit Euler step Jacobian is symmetric
positive definite (`PosDef`). -/
theorem posDef_stepStateJac_implicitEulerPlateStepRes_diag {n : ℕ} (hn : 3 ≤ n) (n_t : ℕ)
    {condCoeff beta gamma Ta dt : ℝ} (hdt : 0 < dt) (hc : 0 ≤ condCoeff) (hb : 0 < beta)
    (hg : 0 ≤ gamma) (yInit : PlateInterior n → ℝ) (uFlat : Fin (n_t + 1) × Fin n → ℝ)
    {y : Fin (n_t + 1) → PlateInterior n → ℝ} (hy : ∀ m p, 0 ≤ y m p) (m : Fin (n_t + 1)) :
    (stepStateJac (implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit)
      uFlat y m m).PosDef := by
  have : Nonempty (PlateInterior n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  by_cases hm : m.1 = 0
  · have hm0 : m = 0 := Fin.ext hm
    subst hm0
    rw [stepStateJac_implicitEulerPlateStepRes_zero]
    exact Matrix.PosDef.one
  · have hm_pos : 0 < m.1 := Nat.pos_of_ne_zero hm
    rw [stepStateJac_implicitEulerPlateStepRes_succ n n_t condCoeff beta gamma Ta dt yInit
      uFlat y hm_pos, sub_eq_add_neg, ← smul_neg]
    exact Matrix.PosDef.one.add
      ((posDef_neg_stateJac_heatPlateRhs hc hb hg _ (hy m)).smul hdt)

/-- For `3 ≤ n`, `0 < dt`, `0 ≤ condCoeff`, `0 < beta`, `0 ≤ gamma`, and any non-negative
temperature trajectory `0 ≤ y m p`, the full stacked implicit Euler trajectory Jacobian is
invertible (`IsUnit`) for all step counts `n_t`. -/
theorem isUnit_stateJac_trajResidual_implicitEulerPlate {n : ℕ} (hn : 3 ≤ n) (n_t : ℕ)
    {condCoeff beta gamma Ta dt : ℝ} (hdt : 0 < dt) (hc : 0 ≤ condCoeff) (hb : 0 < beta)
    (hg : 0 ≤ gamma) (yInit : PlateInterior n → ℝ) (uFlat : Fin (n_t + 1) × Fin n → ℝ)
    {y : Fin (n_t + 1) → PlateInterior n → ℝ} (hy : ∀ m p, 0 ≤ y m p) :
    IsUnit (stateJac
      (trajResidual (implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit))
      uFlat (packTraj y)) := by
  refine (isUnit_stateJac_trajResidual_iff
    (hasMarkovOrder_one_implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt
      yInit).isCausalStep
    fun m ↦ ?_).mpr fun m ↦
      (posDef_stepStateJac_implicitEulerPlateStepRes_diag hn n_t hdt hc hb hg yInit
        uFlat hy m).isUnit
  have hslice : DifferentiableAt ℝ
      (fun y' ↦ implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit m uFlat y') y := by
    change DifferentiableAt ℝ
      (fun y' ↦ Function.uncurry
        (implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit m) (uFlat, y')) y
    exact (differentiableAt_implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit m
      (uFlat, y)).comp y ((differentiableAt_const uFlat).prodMk differentiableAt_id)
  exact hslice.comp (packTraj y) (packTraj (n := n_t) (S := PlateInterior n)).symm.differentiableAt

/-- Backward implicit Euler adjoint recurrence (Section 3.2, line 523):
for `m < n_t`, `(∂r_m/∂y_m)ᵀ λ_m = ȳ_m + λ_{m+1}`. -/
theorem reverseSubst_implicitEulerPlate_lt {n : ℕ} (hn : 3 ≤ n) (n_t : ℕ)
    {condCoeff beta gamma Ta dt : ℝ} (hdt : 0 < dt) (hc : 0 ≤ condCoeff) (hb : 0 < beta)
    (hg : 0 ≤ gamma) (yInit : PlateInterior n → ℝ) (uFlat : Fin (n_t + 1) × Fin n → ℝ)
    {y : Fin (n_t + 1) → PlateInterior n → ℝ} (hy : ∀ m p, 0 ≤ y m p)
    (ybar : Fin (n_t + 1) → PlateInterior n → ℝ) {m : Fin (n_t + 1)} (hm : m.1 < n_t) :
    (stepStateJac (implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit)
        uFlat y m m)ᵀ *ᵥ
      reverseSubst (implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit)
        uFlat y ybar m =
      ybar m +
        reverseSubst (implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit)
          uFlat y ybar ⟨m.1 + 1, by omega⟩ := by
  have hunit := (posDef_stepStateJac_implicitEulerPlateStepRes_diag (Ta := Ta) hn n_t hdt hc hb hg
    yInit uFlat hy m).isUnit
  have hrev := reverseSubst_eq_sub_sum (x := uFlat) (y := y) (ybar := ybar) hunit
  let k₁ : Fin (n_t + 1) := ⟨m.1 + 1, by omega⟩
  have hsub : {k₁} ⊆ Finset.Ioi m := by
    intro k hk
    simp only [Finset.mem_singleton] at hk
    subst hk
    simp only [Finset.mem_Ioi, Fin.lt_def, k₁]; omega
  have hsum : ∑ k ∈ Finset.Ioi m,
      (stepStateJac (implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit)
        uFlat y k m)ᵀ *ᵥ
        reverseSubst (implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit)
          uFlat y ybar k =
      (stepStateJac (implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit)
        uFlat y k₁ m)ᵀ *ᵥ
        reverseSubst (implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit)
          uFlat y ybar k₁ := by
    rw [← Finset.sum_subset hsub, Finset.sum_singleton]
    intro k hk hnot
    have hgt : m.1 + 1 < k.1 := by
      simp only [Finset.mem_Ioi, Fin.lt_def] at hk
      simp only [Finset.mem_singleton, Fin.ext_iff, k₁] at hnot; omega
    have hzero := stepStateJac_eq_zero_of_markov
      (hasMarkovOrder_one_implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit)
      uFlat y (i := k) (j := m) (Or.inr hgt)
    simp [hzero]
  have hsubdiag : stepStateJac (implicitEulerPlateStepRes n n_t condCoeff beta gamma Ta dt yInit)
      uFlat y k₁ m = -1 := by
    have heq : (⟨k₁.1 - 1, by omega⟩ : Fin (n_t + 1)) = m := by ext; dsimp [k₁]
    have h := stepStateJac_implicitEulerPlateStepRes_subdiag n n_t condCoeff beta gamma Ta dt
      yInit uFlat y (m := k₁) (by dsimp [k₁]; omega)
    rwa [heq] at h
  rw [hrev, hsum, hsubdiag, Matrix.transpose_neg, Matrix.transpose_one,
    Matrix.neg_mulVec, Matrix.one_mulVec, sub_neg_eq_add]

end ImplicitEulerPlate

/-! ### 2. Explicit Runge-Kutta & Tsitouras 5/4 Unsteady Adjoint (Section 3.3) -/

section ExplicitRKPlate

/-- Auxiliary well-founded recursion on `k < s` defining explicit Runge-Kutta stages. -/
noncomputable def rkStageAux {s : ℕ} {U Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (A : Matrix (Fin s) (Fin s) ℝ) (dt : ℝ) (f : U → Y → Y) (u : U) (yPrev : Y)
    (k : ℕ) (hk : k < s) : Y :=
  yPrev + dt • ∑ j ∈ (Finset.Iio (⟨k, hk⟩ : Fin s)).attach,
    A ⟨k, hk⟩ j.1 • f u (rkStageAux A dt f u yPrev j.1.1
      ((Fin.lt_def.mp (Finset.mem_Iio.mp j.2)).trans hk))
termination_by k
decreasing_by
  exact Fin.lt_def.mp (Finset.mem_Iio.mp j.2)

/-- Unfolding equation for `rkStageAux`. -/
lemma rkStageAux_eq {s : ℕ} {U Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (A : Matrix (Fin s) (Fin s) ℝ) (dt : ℝ) (f : U → Y → Y) (u : U) (yPrev : Y)
    (k : ℕ) (hk : k < s) :
    rkStageAux A dt f u yPrev k hk =
      yPrev + dt • ∑ j ∈ (Finset.Iio (⟨k, hk⟩ : Fin s)).attach,
        A ⟨k, hk⟩ j.1 • f u (rkStageAux A dt f u yPrev j.1.1
          ((Fin.lt_def.mp (Finset.mem_Iio.mp j.2)).trans hk)) := by
  rw [rkStageAux]

/-- Stage `k` of an `s`-stage explicit Runge-Kutta step with Butcher matrix `A`. -/
noncomputable def rkStage {s : ℕ} {U Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (A : Matrix (Fin s) (Fin s) ℝ) (dt : ℝ) (f : U → Y → Y) (u : U) (yPrev : Y)
    (k : Fin s) : Y :=
  rkStageAux A dt f u yPrev k.1 k.isLt

/-- Stage recurrence `Y_k = yPrev + dt • ∑_{j < k} A_{k,j} • f(u, Y_j)`. -/
theorem rkStage_eq {s : ℕ} {U Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (A : Matrix (Fin s) (Fin s) ℝ) (dt : ℝ) (f : U → Y → Y) (u : U) (yPrev : Y)
    (k : Fin s) :
    rkStage A dt f u yPrev k =
      yPrev + dt • ∑ j ∈ Finset.Iio k, A k j • f u (rkStage A dt f u yPrev j) := by
  change rkStageAux A dt f u yPrev k.1 k.isLt = _
  rw [rkStageAux_eq]
  congr 2
  exact Finset.sum_attach (Finset.Iio k) fun j ↦ A k j • f u (rkStageAux A dt f u yPrev j.1 j.isLt)

/-- One step of an `s`-stage explicit Runge-Kutta method `y_next = yPrev + dt • ∑_k b_k f(u, Y_k)`
(Section 3.3, line 555). -/
noncomputable def explicitRKStep {s : ℕ} {U Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ) (dt : ℝ) (f : U → Y → Y)
    (u : U) (yPrev : Y) : Y :=
  yPrev + dt • ∑ k : Fin s, b k • f u (rkStage A dt f u yPrev k)

/-- Smoothness (`ContDiff ℝ ⊤`) of `rkStage` in `(u, yPrev)` whenever `Function.uncurry f` is
smooth. -/
theorem contDiff_rkStage {s : ℕ} {U Y : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Matrix (Fin s) (Fin s) ℝ) (dt : ℝ) {f : U → Y → Y}
    (hf : ContDiff ℝ ⊤ (Function.uncurry f)) (k : Fin s) :
    ContDiff ℝ ⊤ (fun q : U × Y ↦ rkStage A dt f q.1 q.2 k) := by
  have hind : ∀ m : ℕ, ∀ hm : m < s,
      ContDiff ℝ ⊤ (fun q : U × Y ↦ rkStage A dt f q.1 q.2 ⟨m, hm⟩) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have heq : (fun q : U × Y ↦ rkStage A dt f q.1 q.2 ⟨m, hm⟩) =
          fun q : U × Y ↦ q.2 + dt • ∑ j ∈ Finset.Iio (⟨m, hm⟩ : Fin s),
            A ⟨m, hm⟩ j • f q.1 (rkStage A dt f q.1 q.2 j) := by
        ext q; exact rkStage_eq A dt f q.1 q.2 ⟨m, hm⟩
      rw [heq]
      refine contDiff_snd.add (ContDiff.const_smul dt ?_)
      refine ContDiff.sum fun j hj ↦ ?_
      have hjlt : j.1 < m := Fin.lt_def.mp (Finset.mem_Iio.mp hj)
      refine ContDiff.const_smul (A ⟨m, hm⟩ j) ?_
      exact hf.comp (contDiff_fst.prodMk (ih j.1 hjlt j.isLt))
  exact hind k.1 k.isLt

/-- Smoothness (`ContDiff ℝ ⊤`) of `explicitRKStep` in `(u, yPrev)` whenever `Function.uncurry f`
is smooth. -/
theorem contDiff_explicitRKStep {s : ℕ} {U Y : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ) (dt : ℝ) {f : U → Y → Y}
    (hf : ContDiff ℝ ⊤ (Function.uncurry f)) :
    ContDiff ℝ ⊤ (Function.uncurry (explicitRKStep A b dt f)) := by
  change ContDiff ℝ ⊤ (fun q : U × Y ↦ explicitRKStep A b dt f q.1 q.2)
  refine contDiff_snd.add (ContDiff.const_smul dt ?_)
  refine ContDiff.sum fun k _ ↦ ?_
  exact ContDiff.const_smul (b k) (hf.comp (contDiff_fst.prodMk (contDiff_rkStage A dt hf k)))

/-- Number of stages (`s = 7`) in the explicit Tsitouras 5/4 Runge-Kutta method (`Tsitouras2011`,
Section 3.3, line 555). -/
def tsit5Stages : ℕ := 7

/-- Quadrature weights `b_1, ..., b_7` of the 7-stage Tsitouras 5/4 Runge-Kutta pair
(`Tsitouras2011`, Table 1). -/
noncomputable def tsit5B : Fin 7 → ℝ
  | 0 => 9646076681806523 / 100000000000000000
  | 1 => 1 / 100
  | 2 => 4798896504144996 / 10000000000000000
  | 3 => 1379008574103742 / 1000000000000000
  | 4 => -329006951543608083 / 100000000000000000
  | 5 => 2324710524099774 / 1000000000000000
  | 6 => 0

/-- First-order consistency of the Tsitouras 5/4 quadrature weights: `∑ k, tsit5B k = 1`. -/
theorem tsit5B_sum_eq_one : ∑ k : Fin 7, tsit5B k = 1 := by
  rw [Fin.sum_univ_seven]
  simp only [tsit5B]
  norm_num

/-- Strictly lower-triangular 7-stage FSAL Butcher matrix `A` of the Tsitouras 5/4 Runge-Kutta
method (`Tsitouras2011`, Table 1). -/
noncomputable def tsit5A : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 161 / 1000
    | 2, 0 => -8480655492356989 / 1000000000000000000
    | 2, 1 => 335480655492357 / 1000000000000000
    | 3, 0 => 28971530571054935 / 10000000000000000
    | 3, 1 => -6359448489975075 / 1000000000000000
    | 3, 2 => 43622954328695815 / 10000000000000000
    | 4, 0 => 5325864828439257 / 1000000000000000
    | 4, 1 => -11748883564062828 / 1000000000000000
    | 4, 2 => 74955393428898365 / 10000000000000000
    | 4, 3 => -9249506636175525 / 100000000000000000
    | 5, 0 => 586145544294642 / 100000000000000
    | 5, 1 => -1292096931784711 / 100000000000000
    | 5, 2 => 8159367898576159 / 1000000000000000
    | 5, 3 => -71584973281401 / 1000000000000000
    | 5, 4 => -28269050394068383 / 1000000000000000000
    | 6, k => if hk : k < 7 then tsit5B ⟨k, hk⟩ else 0
    | _, _ => 0

/-- First-same-as-last (FSAL) property of the Tsitouras 5/4 tableau: row 6 equals `tsit5B`. -/
theorem tsit5A_last_row_eq_tsit5B (j : Fin 7) : tsit5A 6 j = tsit5B j := by
  fin_cases j <;> simp [tsit5A, tsit5B]

/-- Explicit Runge-Kutta time-stepping family for the 2D thin-plate ODEs (Section 3.3, line 555):
`f_0(u, y) = yInit`, and for `m > 0`, `f_m(u, y) = explicitRKStep A b dt F(u_m, y_{m-1})`. -/
noncomputable def explicitRKPlateStep {s : ℕ} (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ)
    (n n_t : ℕ) (condCoeff beta gamma Ta dt : ℝ) (yInit : PlateInterior n → ℝ)
    (m : Fin (n_t + 1)) (uFlat : Fin (n_t + 1) × Fin n → ℝ)
    (y : Fin (n_t + 1) → PlateInterior n → ℝ) : PlateInterior n → ℝ :=
  if hm : m.1 = 0 then
    yInit
  else
    explicitRKStep A b dt (heatPlateRhs n condCoeff beta gamma Ta)
      (packTraj.symm uFlat m) (y ⟨m.1 - 1, by omega⟩)

/-- `explicitRKPlateStep` has explicit Markov order `1` (hence is strictly causal). -/
theorem hasExplicitMarkovOrder_one_explicitRKPlateStep {s : ℕ}
    (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ) (n n_t : ℕ)
    (condCoeff beta gamma Ta dt : ℝ) (yInit : PlateInterior n → ℝ) :
    HasExplicitMarkovOrder 1
      (explicitRKPlateStep A b n n_t condCoeff beta gamma Ta dt yInit) := by
  intro m uFlat y₁ y₂ hEq
  simp only [explicitRKPlateStep]
  split_ifs with hm
  · rfl
  · have hlt : (⟨m.1 - 1, by omega⟩ : Fin (n_t + 1)) < m := by
      simp only [Fin.lt_def]; omega
    rw [hEq ⟨m.1 - 1, by omega⟩ hlt (by dsimp; omega)]

/-- Strict explicit causality of `explicitRKPlateStep`. -/
theorem isCausalExplicitStep_explicitRKPlateStep {s : ℕ}
    (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ) (n n_t : ℕ)
    (condCoeff beta gamma Ta dt : ℝ) (yInit : PlateInterior n → ℝ) :
    IsCausalExplicitStep
      (explicitRKPlateStep A b n n_t condCoeff beta gamma Ta dt yInit) :=
  (hasExplicitMarkovOrder_one_explicitRKPlateStep A b n n_t condCoeff beta gamma Ta dt
    yInit).isCausalExplicitStep

/-- Each explicit Runge-Kutta plate step is $C^\infty$-smooth in `(uFlat, y)`. -/
theorem contDiff_explicitRKPlateStep {s : ℕ}
    (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ) (n n_t : ℕ)
    (condCoeff beta gamma Ta dt : ℝ) (yInit : PlateInterior n → ℝ) (m : Fin (n_t + 1)) :
    ContDiff ℝ ⊤
      (Function.uncurry (explicitRKPlateStep A b n n_t condCoeff beta gamma Ta dt yInit m)) := by
  change ContDiff ℝ ⊤
    (fun q : (Fin (n_t + 1) × Fin n → ℝ) × (Fin (n_t + 1) → PlateInterior n → ℝ) ↦
      explicitRKPlateStep A b n n_t condCoeff beta gamma Ta dt yInit m q.1 q.2)
  simp only [explicitRKPlateStep]
  split_ifs with hm
  · exact contDiff_const
  · have hu : ContDiff ℝ ⊤
        (fun q : (Fin (n_t + 1) × Fin n → ℝ) × (Fin (n_t + 1) → PlateInterior n → ℝ) ↦
          packTraj.symm q.1 m) := by
      rw [contDiff_pi]
      intro c
      exact contDiff_pi.mp (contDiff_fst (𝕜 := ℝ)
        (E := (Fin (n_t + 1) × Fin n → ℝ)) (F := (Fin (n_t + 1) → PlateInterior n → ℝ))) (m, c)
    have hy : ContDiff ℝ ⊤
        (fun q : (Fin (n_t + 1) × Fin n → ℝ) × (Fin (n_t + 1) → PlateInterior n → ℝ) ↦
          q.2 ⟨m.1 - 1, by omega⟩) :=
      contDiff_pi.mp (contDiff_snd (𝕜 := ℝ)
        (E := (Fin (n_t + 1) × Fin n → ℝ)) (F := (Fin (n_t + 1) → PlateInterior n → ℝ)))
        ⟨m.1 - 1, by omega⟩
    exact (contDiff_explicitRKStep A b dt
      (contDiff_uncurry_heatPlateRhs n condCoeff beta gamma Ta)).comp (hu.prodMk hy)

/-- Smoothness (`ContDiff ℝ ⊤`) of the entire explicit Runge-Kutta plate rollout in `uFlat`. -/
theorem contDiff_explicitRollout_explicitRKPlateStep {s : ℕ}
    (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ) (n n_t : ℕ)
    (condCoeff beta gamma Ta dt : ℝ) (yInit : PlateInterior n → ℝ) :
    ContDiff ℝ ⊤
      (explicitRollout (explicitRKPlateStep A b n n_t condCoeff beta gamma Ta dt yInit)) := by
  rw [contDiff_pi]
  intro m
  have hind : ∀ k : ℕ, ∀ hk : k < n_t + 1,
      ContDiff ℝ ⊤ (fun uFlat : Fin (n_t + 1) × Fin n → ℝ ↦
        explicitRollout (explicitRKPlateStep A b n n_t condCoeff beta gamma Ta dt yInit)
          uFlat ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let idx : Fin (n_t + 1) := ⟨k, hk⟩
      have heq : (fun uFlat : Fin (n_t + 1) × Fin n → ℝ ↦
          explicitRollout (explicitRKPlateStep A b n n_t condCoeff beta gamma Ta dt yInit)
            uFlat idx) =
          fun uFlat ↦ explicitRKPlateStep A b n n_t condCoeff beta gamma Ta dt yInit idx uFlat
            (explicitRollout (explicitRKPlateStep A b n n_t condCoeff beta gamma Ta dt yInit)
              uFlat) := by
        ext uFlat p
        exact congr_fun (explicitRollout_eq_step
          (isCausalExplicitStep_explicitRKPlateStep A b n n_t condCoeff beta gamma Ta dt yInit)
          uFlat idx) p
      rw [heq]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [explicitRKPlateStep, idx, ↓reduceDIte]
        exact contDiff_const
      · have hprev : ContDiff ℝ ⊤ (fun uFlat : Fin (n_t + 1) × Fin n → ℝ ↦
            explicitRollout (explicitRKPlateStep A b n n_t condCoeff beta gamma Ta dt yInit)
              uFlat ⟨k - 1, by omega⟩) :=
          ih (k - 1) (by omega) (by omega)
        have hstep : (fun uFlat : Fin (n_t + 1) × Fin n → ℝ ↦
            explicitRKPlateStep A b n n_t condCoeff beta gamma Ta dt yInit idx uFlat
              (explicitRollout (explicitRKPlateStep A b n n_t condCoeff beta gamma Ta dt yInit)
                uFlat)) =
            fun uFlat ↦ explicitRKStep A b dt (heatPlateRhs n condCoeff beta gamma Ta)
              (packTraj.symm uFlat idx)
              (explicitRollout (explicitRKPlateStep A b n n_t condCoeff beta gamma Ta dt yInit)
                uFlat ⟨k - 1, by omega⟩) := by
          ext uFlat
          simp [explicitRKPlateStep, idx, hk0]
        rw [hstep]
        have hu : ContDiff ℝ ⊤ (fun uFlat : Fin (n_t + 1) × Fin n → ℝ ↦
            packTraj.symm uFlat idx) := by
          rw [contDiff_pi]
          intro c
          exact contDiff_pi.mp (contDiff_id (𝕜 := ℝ) (E := (Fin (n_t + 1) × Fin n → ℝ))) (idx, c)
        exact (contDiff_explicitRKStep A b dt
          (contDiff_uncurry_heatPlateRhs n condCoeff beta gamma Ta)).comp (hu.prodMk hprev)
  exact hind m.1 m.isLt

end ExplicitRKPlate

/-! ### 3. Upper-Left Corner Output Objective and Concrete `n = 3` Plate Witness -/

section PlateObjectiveAndWitness

/-- Upper-left interior corner temperature `T_{1,1}(t_{n_t})` at the final time step
(Section 3.2, line 523; returns `0` when `n < 3`). -/
def upperLeftTempOutput {n n_t : ℕ} (y : Fin (n_t + 1) → PlateInterior n → ℝ) : ℝ :=
  if hn : 3 ≤ n then
    y (Fin.last n_t) (⟨0, by omega⟩, ⟨0, by omega⟩)
  else 0

/-- Terminal adjoint seed `ȳ` corresponding to `upperLeftTempOutput`. -/
def upperLeftTempSeed (n n_t : ℕ) (m : Fin (n_t + 1)) (p : PlateInterior n) : ℝ :=
  if hn : 3 ≤ n then
    if m = Fin.last n_t ∧ p = (⟨0, by omega⟩, ⟨0, by omega⟩) then 1 else 0
  else 0

/-- Dot-product representation of `upperLeftTempOutput` against `upperLeftTempSeed`. -/
theorem upperLeftTempOutput_eq_sum_dotProduct {n : ℕ} (hn : 3 ≤ n) (n_t : ℕ)
    (y : Fin (n_t + 1) → PlateInterior n → ℝ) :
    upperLeftTempOutput y = ∑ m : Fin (n_t + 1), y m ⬝ᵥ upperLeftTempSeed n n_t m := by
  simp only [upperLeftTempOutput, dite_eq_left hn, upperLeftTempSeed, dotProduct]
  rw [Finset.sum_eq_single (Fin.last n_t)]
  · rw [Finset.sum_eq_single (⟨0, by omega⟩, ⟨0, by omega⟩)]
    · simp
    · intro p _ hp
      simp [hp]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro m _ hm
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    simp [hm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- **Explicit Runge-Kutta / Tsitouras 5/4 Upper-Left Temperature Adjoint Theorem**
(Section 3.3, lines 551–585): for any `s`-stage explicit Runge-Kutta method (in particular
`tsit5A`, `tsit5B`), the coordinate gradient of the terminal upper-left plate temperature
`upperLeftTempOutput (explicitRollout ... uFlat)` equals the stepwise reverse-mode adjoint
accumulation `explicitReverseGradAccum`. -/
theorem coordGrad_upperLeftTemp_explicitRK_eq_explicitReverseGradAccum {s : ℕ}
    (A : Matrix (Fin s) (Fin s) ℝ) (b : Fin s → ℝ) {n : ℕ} (hn : 3 ≤ n) (n_t : ℕ)
    (condCoeff beta gamma Ta dt : ℝ) (yInit : PlateInterior n → ℝ)
    (uFlat : Fin (n_t + 1) × Fin n → ℝ) :
    let f := explicitRKPlateStep A b n n_t condCoeff beta gamma Ta dt yInit
    coordGrad (fun u' ↦ upperLeftTempOutput (explicitRollout f u')) uFlat =
      explicitReverseGradAccum f uFlat (explicitRollout f uFlat)
        (explicitReverseSubst f uFlat (explicitRollout f uFlat) (upperLeftTempSeed n n_t)) := by
  intro f
  have hobj : (fun u' ↦ upperLeftTempOutput (explicitRollout f u')) =
      fun u' ↦ ∑ m : Fin (n_t + 1), explicitRollout f u' m ⬝ᵥ upperLeftTempSeed n n_t m := by
    ext u'; exact upperLeftTempOutput_eq_sum_dotProduct hn n_t _
  rw [hobj]
  exact coordGrad_explicitRollout_objective_eq_explicitReverseGradAccum
    (isCausalExplicitStep_explicitRKPlateStep A b n n_t condCoeff beta gamma Ta dt yInit)
    (fun m ↦ ((contDiff_explicitRKPlateStep A b n n_t condCoeff beta gamma Ta dt yInit
      m).differentiable (by simp)).differentiableAt)
    ((contDiff_explicitRollout_explicitRKPlateStep A b n n_t condCoeff beta gamma Ta dt
      yInit).differentiable (by simp)).differentiableAt
    (upperLeftTempSeed n n_t)

/-- Concrete `3 × 3` (`1 × 1` interior state, `3` bottom controls, `n_t = 1` step) non-vacuity
witness instantiating both the implicit Euler unsteady adjoint and the explicit Tsitouras 5/4
unsteady adjoint under the paper's physical constants (`paperPlateAlpha`, `paperPlateBeta`,
`paperPlateGamma`, `paperPlateTa`, `paperBottomProfile 3`). -/
theorem exists_heatPlateUnsteadyWitness_n3 :
    let uFlat : Fin 2 × Fin 3 → ℝ := packTraj fun _ j ↦ paperBottomProfile 3 j
    let yInit : PlateInterior 3 → ℝ := fun _ ↦ paperPlateTa
    IsUnit (stateJac
      (trajResidual (implicitEulerPlateStepRes 3 1 paperPlateAlpha paperPlateBeta
        paperPlateGamma paperPlateTa 50 yInit))
      uFlat (packTraj fun _ _ ↦ paperPlateTa)) ∧
    coordGrad
      (fun u' ↦ upperLeftTempOutput (explicitRollout
        (explicitRKPlateStep tsit5A tsit5B 3 1 paperPlateAlpha paperPlateBeta
          paperPlateGamma paperPlateTa 5 yInit) u'))
      uFlat =
      explicitReverseGradAccum
        (explicitRKPlateStep tsit5A tsit5B 3 1 paperPlateAlpha paperPlateBeta
          paperPlateGamma paperPlateTa 5 yInit)
        uFlat
        (explicitRollout
          (explicitRKPlateStep tsit5A tsit5B 3 1 paperPlateAlpha paperPlateBeta
            paperPlateGamma paperPlateTa 5 yInit) uFlat)
        (explicitReverseSubst
          (explicitRKPlateStep tsit5A tsit5B 3 1 paperPlateAlpha paperPlateBeta
            paperPlateGamma paperPlateTa 5 yInit)
          uFlat
          (explicitRollout
            (explicitRKPlateStep tsit5A tsit5B 3 1 paperPlateAlpha paperPlateBeta
              paperPlateGamma paperPlateTa 5 yInit) uFlat)
          (upperLeftTempSeed 3 1)) := by
  intro uFlat yInit
  refine ⟨?_, ?_⟩
  · exact isUnit_stateJac_trajResidual_implicitEulerPlate (by decide : 3 ≤ 3) 1
      (by norm_num) (by norm_num [paperPlateAlpha_def]) (by norm_num [paperPlateBeta_def])
      (by norm_num [paperPlateGamma_def]) yInit uFlat
      (fun _ _ ↦ by norm_num [paperPlateTa_def])
  · exact coordGrad_upperLeftTemp_explicitRK_eq_explicitReverseGradAccum tsit5A tsit5B
      (by decide : 3 ≤ 3) 1 paperPlateAlpha paperPlateBeta paperPlateGamma paperPlateTa 5
      yInit uFlat

end PlateObjectiveAndWitness

end Papers.arxiv_2306_15243
