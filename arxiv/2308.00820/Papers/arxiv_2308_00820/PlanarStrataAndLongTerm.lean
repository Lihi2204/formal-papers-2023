module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Blanco, F. Jiménez Alburquerque, J. de
   Lucas, C. Sardón, "Geometry preserving numerical methods for physical systems with
   finite-dimensional Lie algebras", arXiv:2308.00820, https://arxiv.org/abs/2308.00820, DOI:
   https://doi.org/10.1007/s00332-023-10000-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.LieSystem
public import PaperLib.Geometry.Lie.Magnus
public import PaperLib.NumericalAnalysis.TimeIntegration.LieGroupIntegrators
public import PaperLib.NumericalAnalysis.TimeIntegration.RKMK
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Stratified Lie Systems and Long-Term Geometric Integration

This module formalizes Section 2.2.1 (lines 575--658) and Section 6 (`\S\ref{Sec:IniLongNum}`,
lines 1508--1583) of L. Blanco, F. Jiménez Alburquerque, J. de Lucas, and C. Sardón,
*Geometry preserving numerical methods for physical systems with finite-dimensional Lie algebras*
(`arXiv:2308.00820v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Positive diagonal matrix group `G₂ = {diag(a, b) : a, b > 0} ≤ GL(2, ℝ)`**: closed subgroup
  structure, commuting diagonal generators `M₁ = diag(1, 0)` and `M₂ = diag(0, 1)`, exponential
  surjectivity `exp(λ₁ M₁ + λ₂ M₂) = diag(exp λ₁, exp λ₂)`, explicit solution of the diagonal
  automorphic ODE `diag(a, b)' = diag(b₁, b₂) diag(a, b)`, and repaired abelian Lie algebra ODE
  `Λ' = diag(b₁, b₂)`.
* **Section 2.2.1 planar power system (`dx/dt = b₁(t) x`, `dy/dt = b₂(t) y^k`, `k` odd)**:
  commuting Vessiot--Guldberg vector fields `[X₁, X₂] = 0`, exact generator flows `Φ₁, Φ₂` with
  sign-preserving odd roots for all `y ∈ ℝ`, repaired local action `φ`, and exact invariance of all
  9 strata of the generalized distribution `𝒟`.
* **Section 6 nonlinear planar Lie system (`\eqref{eq:BadRung2}`)**: commuting Vessiot--Guldberg
  vector fields `X₁ = (y, -x)` and `X₂ = ((x^2 + y^2 - 1) x, (x^2 + y^2 - 1) y)`, partition of
  `ℝ²` into 4 integrable strata (`{(0, 0)}`, unit circle `{x^2 + y^2 = 1}`, punctured open unit
  disk `{0 < x^2 + y^2 < 1}`, and exterior `{x^2 + y^2 > 1}`), exact generator flows `Φ₁, Φ₂`,
  local action `φ`, positivity and finite-time blowup criterion for
  `D(x, y, b) = x^2 + y^2 - (x^2 + y^2 - 1) b^2`, exact stratum invariance under `φ` and under
  Magnus 2, Magnus 4, and RKMK4, contrasted with explicit Euler and classical RK4 escaping the
  unit circle `x^2 + y^2 = 1`.
-/

public section

noncomputable section

open Filter Manifold MeasureTheory Metric Nat Set TauCeti TauCeti.Lie Topology
open scoped BigOperators ContDiff Interval LieAlgebra LieGroup Manifold Matrix.Norms.Operator
  NNReal Topology

namespace Papers.arxiv_2308_00820

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-! ### 1. Positive Diagonal Group `G₂ ≤ GL(2, ℝ)` and Commuting Generators -/

section PositiveDiagonalGroup

open Matrix

/-- First diagonal Lie algebra generator `M₁ = diag(1, 0)`. -/
def diagM1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]

/-- Second diagonal Lie algebra generator `M₂ = diag(0, 1)`. -/
def diagM2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]

/-- The diagonal generators `M₁` and `M₂` commute (`[M₁, M₂] = 0`). -/
theorem commute_diagM1_diagM2 : Commute diagM1 diagM2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagM1, diagM2, Matrix.mul_apply]

/-- Positive diagonal matrix Lie group `G₂ = {diag(a, b) : a, b > 0} ≤ GL(2, ℝ)`. -/
def posDiagSubgroup : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ) where
  carrier := {g : Matrix.GeneralLinearGroup (Fin 2) ℝ |
    (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧
    (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ∧
    0 < (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ∧
    0 < (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1}
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, hb.1]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ha.2.1, hb.2.1]
    · have h00 : ((a * b : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
          (a : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (b : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, hb.2.1]
      rw [h00]
      exact mul_pos ha.2.2.1 hb.2.2.1
    · have h11 : ((a * b : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
          (a : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * (b : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, ha.2.1, hb.1]
      rw [h11]
      exact mul_pos ha.2.2.2 hb.2.2.2
  one_mem' := by simp
  inv_mem' {a} ha := by
    have hmul : (a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) * a = 1 := inv_mul_cancel a
    have h00 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℝ ↦
      (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) hmul
    have h01 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℝ ↦
      (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) hmul
    have h10 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℝ ↦
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0) hmul
    have h11 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) ℝ ↦
      (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1) hmul
    simp only [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_one, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.one_apply, ha.1, ha.2.1, mul_zero, add_zero, zero_add]
      at h00 h01 h10 h11
    norm_num at h00 h01 h10 h11
    have hi01 : ((a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
      rw [Matrix.GeneralLinearGroup.coe_inv]
      exact h01.resolve_right ha.2.2.2.ne'
    have hi10 : ((a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
      rw [Matrix.GeneralLinearGroup.coe_inv]
      exact h10.resolve_right ha.2.2.1.ne'
    have hi00 : 0 < ((a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
      by_contra hle
      push Not at hle
      have : ((a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (a : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle ha.2.2.1.le
      rw [Matrix.GeneralLinearGroup.coe_inv] at this
      linarith
    have hi11 : 0 < ((a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
      by_contra hle
      push Not at hle
      have : ((a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) 1 1 * (a : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle ha.2.2.2.le
      rw [Matrix.GeneralLinearGroup.coe_inv] at this
      linarith
    exact ⟨hi01, hi10, hi00, hi11⟩

/-- `G₂` is closed in `GL(2, ℝ)` because invertible diagonal matrices with `a, b ≥ 0` have
`a * b = det g ≠ 0`, forcing `a, b > 0`. -/
theorem isClosed_posDiagSubgroup :
    IsClosed (posDiagSubgroup : Set (Matrix.GeneralLinearGroup (Fin 2) ℝ)) := by
  have heq : (posDiagSubgroup : Set (Matrix.GeneralLinearGroup (Fin 2) ℝ)) =
      {g : Matrix.GeneralLinearGroup (Fin 2) ℝ |
        (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧
        (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ∧
        0 ≤ (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ∧
        0 ≤ (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1} := by
    ext g
    refine ⟨fun hg ↦ ⟨hg.1, hg.2.1, hg.2.2.1.le, hg.2.2.2.le⟩, fun hg ↦ ?_⟩
    have hdet := g.det_ne_zero
    rw [Matrix.det_fin_two, hg.1, zero_mul, sub_zero] at hdet
    have h00 : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 := left_ne_zero_of_mul hdet
    have h11 : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ≠ 0 := right_ne_zero_of_mul hdet
    exact ⟨hg.1, hg.2.1, lt_of_le_of_ne hg.2.2.1 h00.symm, lt_of_le_of_ne hg.2.2.2 h11.symm⟩
  rw [heq]
  have hval : Continuous (fun g : Matrix.GeneralLinearGroup (Fin 2) ℝ ↦
      (g : Matrix (Fin 2) (Fin 2) ℝ)) :=
    Units.isOpenEmbedding_val.continuous
  have hentry : ∀ i j : Fin 2, Continuous (fun g : Matrix.GeneralLinearGroup (Fin 2) ℝ ↦
      (g : Matrix (Fin 2) (Fin 2) ℝ) i j) := fun i j ↦
    (continuous_apply j).comp ((continuous_apply i).comp hval)
  exact (isClosed_eq (hentry 0 1) continuous_const).inter
    ((isClosed_eq (hentry 1 0) continuous_const).inter
      ((isClosed_le continuous_const (hentry 0 0)).inter
        (isClosed_le continuous_const (hentry 1 1))))

/-- Constructor for `diag(a, b) ∈ GL(2, ℝ)` when `a > 0` and `b > 0`. -/
def posDiagUnit (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Matrix.GeneralLinearGroup (Fin 2) ℝ where
  val := Matrix.diagonal ![a, b]
  inv := Matrix.diagonal ![a⁻¹, b⁻¹]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ha.ne', hb.ne']
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, ha.ne', hb.ne']

/-- Every `posDiagUnit a b ha hb` belongs to `posDiagSubgroup`. -/
theorem posDiagUnit_mem_posDiagSubgroup {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    posDiagUnit a b ha hb ∈ posDiagSubgroup := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [posDiagUnit, ha, hb]

/-- Matrix exponential of `λ₁ M₁ + λ₂ M₂` is `diag(exp λ₁, exp λ₂)`. -/
theorem exp_diag_combo (lam₁ lam₂ : ℝ) :
    NormedSpace.exp (lam₁ • diagM1 + lam₂ • diagM2) =
      Matrix.diagonal ![Real.exp lam₁, Real.exp lam₂] := by
  have hdiag : lam₁ • diagM1 + lam₂ • diagM2 = Matrix.diagonal ![lam₁, lam₂] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagM1, diagM2]
  rw [hdiag]
  let _ : CompleteSpace (Matrix (Fin 2) (Fin 2) ℝ) := FiniteDimensional.completeSpace ℝ _
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (Matrix.diagonal ![lam₁, lam₂])
  have hentry : ∀ i j : Fin 2, HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹ •
      (Matrix.diagonal ![lam₁, lam₂]) ^ n) i j)
      ((NormedSpace.exp (Matrix.diagonal ![lam₁, lam₂])) i j) := by
    intro i j
    let evalIJ : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact evalIJ.hasSum hsum
  have h00 : HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹ •
      (Matrix.diagonal ![lam₁, lam₂]) ^ n) 0 0) (Real.exp lam₁) := by
    have hs := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) lam₁)
    rw [← Real.exp_eq_exp_ℝ] at hs
    refine hs.congr_fun fun n ↦ ?_
    rw [Matrix.diagonal_pow]
    simp [div_eq_inv_mul]
  have h11 : HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹ •
      (Matrix.diagonal ![lam₁, lam₂]) ^ n) 1 1) (Real.exp lam₂) := by
    have hs := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) lam₂)
    rw [← Real.exp_eq_exp_ℝ] at hs
    refine hs.congr_fun fun n ↦ ?_
    rw [Matrix.diagonal_pow]
    simp [div_eq_inv_mul]
  have h01 : HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹ •
      (Matrix.diagonal ![lam₁, lam₂]) ^ n) 0 1) 0 := by
    have hz : (fun n : ℕ ↦ ((n ! : ℝ)⁻¹ •
        (Matrix.diagonal ![lam₁, lam₂]) ^ n) 0 1) = fun _ ↦ 0 := funext fun n ↦ by
      rw [Matrix.diagonal_pow]
      simp
    rw [hz]
    exact hasSum_zero
  have h10 : HasSum (fun n : ℕ ↦ ((n ! : ℝ)⁻¹ •
      (Matrix.diagonal ![lam₁, lam₂]) ^ n) 1 0) 0 := by
    have hz : (fun n : ℕ ↦ ((n ! : ℝ)⁻¹ •
        (Matrix.diagonal ![lam₁, lam₂]) ^ n) 1 0) = fun _ ↦ 0 := funext fun n ↦ by
      rw [Matrix.diagonal_pow]
      simp
    rw [hz]
    exact hasSum_zero
  ext i j
  fin_cases i <;> fin_cases j
  · exact (hentry 0 0).unique h00
  · exact (hentry 0 1).unique h01
  · exact (hentry 1 0).unique h10
  · exact (hentry 1 1).unique h11

/-- Every `expUnit (λ₁ M₁ + λ₂ M₂)` lies in `posDiagSubgroup` and equals
`posDiagUnit (exp λ₁) (exp λ₂)`. -/
theorem expUnit_diag_combo_eq (lam₁ lam₂ : ℝ) :
    (TauCeti.expUnit (lam₁ • diagM1 + lam₂ • diagM2) : Matrix.GeneralLinearGroup (Fin 2) ℝ) =
      posDiagUnit (Real.exp lam₁) (Real.exp lam₂) (Real.exp_pos _) (Real.exp_pos _) := by
  ext i j
  rw [TauCeti.expUnit_coe, exp_diag_combo]
  rfl

/-- `G₂` is generated by `expUnit (λ₁ M₁ + λ₂ M₂)` via `λ₁ = log a` and `λ₂ = log b`. -/
theorem posDiagSubgroup_surj_expUnit {g : Matrix.GeneralLinearGroup (Fin 2) ℝ}
    (hg : g ∈ posDiagSubgroup) :
    ∃ lam₁ lam₂ : ℝ,
      (TauCeti.expUnit (lam₁ • diagM1 + lam₂ • diagM2) :
        Matrix.GeneralLinearGroup (Fin 2) ℝ) = g := by
  refine ⟨Real.log ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0),
    Real.log ((g : Matrix (Fin 2) (Fin 2) ℝ) 1 1), ?_⟩
  rw [expUnit_diag_combo_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [posDiagUnit, Real.exp_log hg.2.2.1, Real.exp_log hg.2.2.2, hg.1, hg.2.1]

/-- **Repaired automorphic ODE and abelian Lie algebra ODE**:
for continuous `b₁, b₂ : ℝ → ℝ`, `g(t) = diag(exp(∫₀ᵗ b₁), exp(∫₀ᵗ b₂)) ∈ G₂` solves the
automorphic system `g'(t) = diag(b₁ t, b₂ t) g(t)` with `g(0) = I`, and the induced Lie algebra
coordinate `Λ(t) = diag(∫₀ᵗ b₁, ∫₀ᵗ b₂)` solves the repaired abelian Lie algebra ODE
`Λ'(t) = diag(b₁ t, b₂ t)` (`Λ(0) = 0`) with `exp(Λ(t)) = g(t)`. -/
theorem diagonal_automorphic_ode_and_lieAlgebra {b₁ b₂ : ℝ → ℝ}
    (hb₁ : Continuous b₁) (hb₂ : Continuous b₂) :
    let lam₁ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, b₁ s
    let lam₂ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, b₂ s
    let Λ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ lam₁ t • diagM1 + lam₂ t • diagM2
    let g : ℝ → Matrix.GeneralLinearGroup (Fin 2) ℝ := fun t ↦
      posDiagUnit (Real.exp (lam₁ t)) (Real.exp (lam₂ t)) (Real.exp_pos _) (Real.exp_pos _)
    Λ 0 = 0 ∧
    (∀ t : ℝ, HasDerivAt Λ (b₁ t • diagM1 + b₂ t • diagM2) t) ∧
    g 0 = 1 ∧
    (∀ t : ℝ, g t ∈ posDiagSubgroup) ∧
    (∀ t : ℝ, (g t : Matrix (Fin 2) (Fin 2) ℝ) = NormedSpace.exp (Λ t)) ∧
    (∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ (g u : Matrix (Fin 2) (Fin 2) ℝ))
      ((b₁ t • diagM1 + b₂ t • diagM2) * (g t : Matrix (Fin 2) (Fin 2) ℝ)) t) := by
  intro lam₁ lam₂ Λ g
  have hd₁ : ∀ t : ℝ, HasDerivAt lam₁ (b₁ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hb₁.intervalIntegrable 0 t)
      (hb₁.stronglyMeasurableAtFilter _ _) hb₁.continuousAt
  have hd₂ : ∀ t : ℝ, HasDerivAt lam₂ (b₂ t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hb₂.intervalIntegrable 0 t)
      (hb₂.stronglyMeasurableAtFilter _ _) hb₂.continuousAt
  let diagL : ℝ × ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ Matrix.diagonal ![v.1, v.2]
      map_add' := fun a b ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_smul' := fun c a ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp }
  refine ⟨by simp [Λ, lam₁, lam₂],
    fun t ↦ ((hd₁ t).smul_const diagM1).add ((hd₂ t).smul_const diagM2),
    ?_, fun t ↦ posDiagUnit_mem_posDiagSubgroup _ _, fun t ↦ (exp_diag_combo _ _).symm, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [g, posDiagUnit, lam₁, lam₂]
  · intro t
    have hexp₁ : HasDerivAt (fun u : ℝ ↦ Real.exp (lam₁ u)) (Real.exp (lam₁ t) * b₁ t) t :=
      (Real.hasDerivAt_exp (lam₁ t)).comp t (hd₁ t)
    have hexp₂ : HasDerivAt (fun u : ℝ ↦ Real.exp (lam₂ u)) (Real.exp (lam₂ t) * b₂ t) t :=
      (Real.hasDerivAt_exp (lam₂ t)).comp t (hd₂ t)
    refine (diagL.hasFDerivAt.comp_hasDerivAt t (hexp₁.prodMk hexp₂)).congr_deriv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagL, g, posDiagUnit, diagM1, diagM2, Matrix.mul_apply, mul_comm]

end PositiveDiagonalGroup

/-! ### 2. §2.2.1 Planar Power System (`dx/dt = b₁ x`, `dy/dt = b₂ y^k`, `k` odd) -/

section PlanarPowerSystem

/-- First generator vector field `X₁(x, y) = (x, 0)` of §2.2.1. -/
def planarPowerVF1 (p : ℝ × ℝ) : ℝ × ℝ := (p.1, 0)

/-- Second generator vector field `X₂(x, y) = (0, y^k)` of §2.2.1. -/
def planarPowerVF2 (k : ℕ) (p : ℝ × ℝ) : ℝ × ℝ := (0, p.2 ^ k)

/-- Smoothness of `planarPowerVF1` and `planarPowerVF2 k`. -/
theorem contDiff_planarPowerVF (k : ℕ) :
    ContDiff ℝ ∞ planarPowerVF1 ∧ ContDiff ℝ ∞ (planarPowerVF2 k) := by
  refine ⟨(contDiff_fst.prodMk contDiff_const), contDiff_const.prodMk (contDiff_snd.pow k)⟩

/-- Commutativity `[X₁, X₂] = 0` of the planar power vector fields on `ℝ × ℝ`. -/
theorem planarPowerVF_commute (k : ℕ) (p : ℝ × ℝ) :
    fderiv ℝ (planarPowerVF2 k) p (planarPowerVF1 p) -
      fderiv ℝ planarPowerVF1 p (planarPowerVF2 k p) = 0 := by
  have hd1 : HasFDerivAt planarPowerVF1
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ)) p :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk (hasFDerivAt_const (0 : ℝ) p)
  have hd2 : HasFDerivAt (planarPowerVF2 k)
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod
        (((k : ℝ) * p.2 ^ (k - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (hasFDerivAt_const (0 : ℝ) p).prodMk
      ((hasDerivAt_pow k p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  rw [hd1.fderiv, hd2.fderiv]
  ext <;> simp [planarPowerVF1, planarPowerVF2]

private def tangentSectionOfContDiff (V : ℝ × ℝ → ℝ × ℝ) (hV : ContDiff ℝ ∞ V) :
    (LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).Sections :=
  (LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv.symm
    ⟨V, by
      have hpair : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (fun x : ℝ × ℝ ↦ (x, V x)) :=
        contMDiff_id.prodMk hV.contMDiff
      rw [chartedSpaceSelf_prod] at hpair
      exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hpair⟩

/-- Smooth tangent-bundle section for `planarPowerVF1`. -/
def planarPowerSection1 : (LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).Sections :=
  tangentSectionOfContDiff planarPowerVF1 (contDiff_planarPowerVF 1).1

/-- Smooth tangent-bundle section for `planarPowerVF2 k`. -/
def planarPowerSection2 (k : ℕ) : (LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).Sections :=
  tangentSectionOfContDiff (planarPowerVF2 k) (contDiff_planarPowerVF k).2

/-- `planarPowerSection1` and `planarPowerSection2 k` span an abelian 2D Vessiot--Guldberg Lie
algebra on `ℝ × ℝ`, making `b₁(t) X₁ + b₂(t) X₂` a Lie system. -/
theorem isLieSystem_planarPower (k : ℕ) (b₁ b₂ : ℝ → ℝ) :
    ⁅planarPowerSection1, planarPowerSection2 k⁆ = 0 ∧
    ∃ V : LieSubalgebra ℝ (LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).Sections,
      LieSystem.IsVGLieAlgebra
        (fun t ↦ b₁ t • planarPowerSection1 + b₂ t • planarPowerSection2 k) V ∧
      LieSystem.IsLieSystem
        (fun t ↦ b₁ t • planarPowerSection1 + b₂ t • planarPowerSection2 k) := by
  have hbr : ⁅planarPowerSection1, planarPowerSection2 k⁆ = 0 := by
    apply (LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv.injective
    ext p
    rw [LieAlgebroid.sectionsEquiv_lie, LieAlgebroid.tangent_bracket_apply]
    simp only [planarPowerSection1, planarPowerSection2, tangentSectionOfContDiff,
      LinearEquiv.apply_symm_apply, map_zero, ContMDiffSection.coe_zero, Pi.zero_apply]
    let V₁ : ∀ q : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q := fun q ↦ planarPowerVF1 q
    let V₂ : ∀ q : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q := fun q ↦ planarPowerVF2 k q
    change VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) V₁ V₂ p = 0
    rw [VectorField.mlieBracket_eq_lieBracket]
    change fderiv ℝ (planarPowerVF2 k) p (planarPowerVF1 p) -
      fderiv ℝ planarPowerVF1 p (planarPowerVF2 k p) = 0
    exact planarPowerVF_commute k p
  let V : LieSubalgebra ℝ (LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).Sections :=
    { toSubmodule := Submodule.span ℝ ({planarPowerSection1, planarPowerSection2 k} : Set _)
      lie_mem' := by
        intro u v hu hv
        change u ∈ Submodule.span ℝ {planarPowerSection1, planarPowerSection2 k} at hu
        change v ∈ Submodule.span ℝ {planarPowerSection1, planarPowerSection2 k} at hv
        rw [Submodule.mem_span_pair] at hu hv
        rcases hu with ⟨a₁, a₂, rfl⟩
        rcases hv with ⟨c₁, c₂, rfl⟩
        have hbr' : ⁅planarPowerSection2 k, planarPowerSection1⁆ = 0 := by
          rw [← lie_skew, hbr, neg_zero]
        simp [add_lie, lie_add, smul_lie, lie_smul, hbr, hbr'] }
  have hmem : ∀ t : ℝ, b₁ t • planarPowerSection1 + b₂ t • planarPowerSection2 k ∈ V := fun t ↦
    V.add_mem (V.smul_mem _ (Submodule.subset_span (by simp)))
      (V.smul_mem _ (Submodule.subset_span (by simp)))
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  exact ⟨hbr, V, ⟨hmem, hfin⟩, ⟨V, hmem, hfin⟩⟩

private def realSign (y : ℝ) : ℝ :=
  if 0 < y then 1 else if y < 0 then -1 else 0

private lemma realSign_of_pos {y : ℝ} (hy : 0 < y) : realSign y = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hy h

private lemma realSign_of_neg {y : ℝ} (hy : y < 0) : realSign y = -1 := by
  simp [realSign, not_lt.mpr hy.le, hy]

private lemma realSign_mul_abs (y : ℝ) : realSign y * |y| = y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [realSign_of_neg hy, abs_of_neg hy, neg_one_mul, neg_neg]
  · simp [realSign]
  · rw [realSign_of_pos hy, abs_of_pos hy, one_mul]

private lemma realSign_mul_rpow_odd {k : ℕ} (hk : Odd k) (y w : ℝ) :
    (realSign y * w) ^ k = realSign y * w ^ k := by
  rw [mul_pow]
  congr 1
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [realSign_of_neg hy]
    exact hk.neg_one_pow
  · simp [realSign, hk.pos.ne']
  · rw [realSign_of_pos hy, one_pow]

/-- Exact flow `Φ₁(t, (x, y)) = (x exp t, y)` of `X₁(x, y) = (x, 0)`. -/
def planarPowerFlow1 (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 * Real.exp t, p.2)

/-- Repaired exact flow `Φ₂(t, (x, y))` of `X₂(x, y) = (0, y^k)` for odd `k`, using the
sign-preserving odd root so it is defined for both `y > 0` and `y < 0`. -/
def planarPowerFlow2 (k : ℕ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if k = 1 then (p.1, p.2 * Real.exp t)
  else if p.2 = 0 then (p.1, 0)
  else (p.1, realSign p.2 *
    (|p.2| ^ (1 - (k : ℝ)) + (1 - (k : ℝ)) * t) ^ (1 / (1 - (k : ℝ))))

/-- Positivity domain for `planarPowerFlow2 k t p`. -/
def planarPowerFlow2Domain (k : ℕ) (t : ℝ) (p : ℝ × ℝ) : Prop :=
  k = 1 ∨ p.2 = 0 ∨ 0 < |p.2| ^ (1 - (k : ℝ)) + (1 - (k : ℝ)) * t

/-- `planarPowerFlow1` solves `d/dt Φ₁(t, p) = X₁(Φ₁(t, p))` with `Φ₁(0, p) = p`. -/
theorem hasDerivAt_planarPowerFlow1 (p : ℝ × ℝ) (t : ℝ) :
    planarPowerFlow1 0 p = p ∧
    HasDerivAt (fun s ↦ planarPowerFlow1 s p) (planarPowerVF1 (planarPowerFlow1 t p)) t := by
  refine ⟨by simp [planarPowerFlow1], ?_⟩
  have h1 : HasDerivAt (fun s : ℝ ↦ p.1 * Real.exp s) (p.1 * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul p.1
  simpa [planarPowerFlow1, planarPowerVF1] using h1.prodMk (hasDerivAt_const t p.2)

/-- `planarPowerFlow2 k` solves `d/dt Φ₂(t, p) = X₂(Φ₂(t, p))` for every odd `k` on its
positivity domain `planarPowerFlow2Domain k t p`, with `Φ₂(0, p) = p`. -/
theorem hasDerivAt_planarPowerFlow2 {k : ℕ} (hk : Odd k) (p : ℝ × ℝ) {t : ℝ}
    (hdom : planarPowerFlow2Domain k t p) :
    planarPowerFlow2 k 0 p = p ∧
    HasDerivAt (fun s ↦ planarPowerFlow2 k s p) (planarPowerVF2 k (planarPowerFlow2 k t p)) t := by
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨by simp [planarPowerFlow2], ?_⟩
    have h2 : HasDerivAt (fun s : ℝ ↦ p.2 * Real.exp s) (p.2 * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul p.2
    simpa [planarPowerFlow2, planarPowerVF2] using (hasDerivAt_const t p.1).prodMk h2
  · by_cases hy0 : p.2 = 0
    · refine ⟨?_, ?_⟩
      · simp only [planarPowerFlow2, hk1, ↓reduceIte, hy0]
        exact Prod.ext rfl hy0.symm
      · have hfun : (fun s ↦ planarPowerFlow2 k s p) = fun _ ↦ (p.1, (0 : ℝ)) :=
          funext fun s ↦ by simp only [planarPowerFlow2, hk1, ↓reduceIte, hy0]
        rw [hfun]
        have hvf : planarPowerVF2 k (planarPowerFlow2 k t p) = (0, 0) := by
          simp [planarPowerFlow2, hk1, hy0, planarPowerVF2, hk.pos.ne']
        rw [hvf]
        exact (hasDerivAt_const t p.1).prodMk (hasDerivAt_const t (0 : ℝ))
    · have hpos : 0 < |p.2| ^ (1 - (k : ℝ)) + (1 - (k : ℝ)) * t := by
        rcases hdom with h1 | h2 | h3
        · exact absurd h1 hk1
        · exact absurd h2 hy0
        · exact h3
      have hp_ne : 1 - (k : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (Nat.cast_ne_one.mpr hk1))
      have hy_abs_pos : 0 < |p.2| := abs_pos.mpr hy0
      refine ⟨?_, ?_⟩
      · simp only [planarPowerFlow2, hk1, ↓reduceIte, hy0, mul_zero, add_zero]
        rw [← Real.rpow_mul hy_abs_pos.le, mul_one_div_cancel hp_ne, Real.rpow_one,
          realSign_mul_abs]
      · let u : ℝ → ℝ := fun s ↦ |p.2| ^ (1 - (k : ℝ)) + (1 - (k : ℝ)) * s
        have hu_deriv : HasDerivAt u (1 - (k : ℝ)) t := by
          have h1 := ((hasDerivAt_id t).const_mul (1 - (k : ℝ))).const_add (|p.2| ^ (1 - (k : ℝ)))
          simpa [u] using h1
        have hw_deriv : HasDerivAt (fun s ↦ u s ^ (1 / (1 - (k : ℝ))))
            ((1 / (1 - (k : ℝ))) * u t ^ (1 / (1 - (k : ℝ)) - 1) * (1 - (k : ℝ))) t := by
          simpa [Function.comp_def] using
            (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp t hu_deriv
        have hcoeff : (1 / (1 - (k : ℝ))) * u t ^ (1 / (1 - (k : ℝ)) - 1) * (1 - (k : ℝ)) =
            (u t ^ (1 / (1 - (k : ℝ)))) ^ k := by
          rw [mul_right_comm, one_div_mul_cancel hp_ne, one_mul,
            ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
          congr 1
          field_simp [hp_ne]
          ring
        have h2 : HasDerivAt (fun s ↦ realSign p.2 * u s ^ (1 / (1 - (k : ℝ))))
            ((realSign p.2 * u t ^ (1 / (1 - (k : ℝ)))) ^ k) t := by
          rw [realSign_mul_rpow_odd hk, ← hcoeff]
          exact hw_deriv.const_mul (realSign p.2)
        have hfun : (fun s ↦ planarPowerFlow2 k s p) =
            fun s ↦ (p.1, realSign p.2 * u s ^ (1 / (1 - (k : ℝ)))) :=
          funext fun s ↦ by simp only [planarPowerFlow2, hk1, ↓reduceIte, hy0, u]
        rw [hfun]
        have hvf : planarPowerVF2 k (planarPowerFlow2 k t p) =
            (0, (realSign p.2 * u t ^ (1 / (1 - (k : ℝ)))) ^ k) := by
          simp only [planarPowerFlow2, planarPowerVF2, hk1, ↓reduceIte, hy0, u]
        rw [hvf]
        exact (hasDerivAt_const t p.1).prodMk h2

/-- Repaired local Lie group action `φ(diag(a, b), (x, y))` (`\eqref{eq:LieGroupAct}` and
`\eqref{eq:LieGroupAct2}`) with second-kind coordinates `λ₁ = log a` and `λ₂ = log b`. -/
def planarPowerAction (k : ℕ) (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  planarPowerFlow1 (Real.log a) (planarPowerFlow2 k (Real.log b) p)

/-- Positivity domain of `planarPowerAction k a b p` for `a, b > 0`. -/
def planarPowerActionDomain (k : ℕ) (b : ℝ) (p : ℝ × ℝ) : Prop :=
  planarPowerFlow2Domain k (Real.log b) p

/-- Identity action `φ(diag(1, 1), p) = p`. -/
theorem planarPowerAction_one (k : ℕ) (p : ℝ × ℝ) :
    planarPowerAction k 1 1 p = p := by
  by_cases hk1 : k = 1
  · simp [planarPowerAction, planarPowerFlow1, planarPowerFlow2, hk1]
  · by_cases hy0 : p.2 = 0
    · simp only [planarPowerAction, planarPowerFlow1, planarPowerFlow2, Real.log_one, Real.exp_zero,
        mul_one, hk1, ↓reduceIte, hy0]
      exact Prod.ext rfl hy0.symm
    · have hy_abs_pos : 0 < |p.2| := abs_pos.mpr hy0
      have hp_ne : 1 - (k : ℝ) ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (Nat.cast_ne_one.mpr hk1))
      simp only [planarPowerAction, planarPowerFlow1, planarPowerFlow2, Real.log_one, Real.exp_zero,
        mul_one, hk1, ↓reduceIte, hy0, mul_zero, add_zero]
      ext
      · rfl
      · dsimp only
        rw [← Real.rpow_mul hy_abs_pos.le, mul_one_div_cancel hp_ne, Real.rpow_one,
          realSign_mul_abs]

/-- The 9 strata of the integrable generalized distribution `𝒟` in §2.2.1:
`0`: `{(0,0)}`, `1`: `{x=0, y>0}`, `2`: `{x=0, y<0}`, `3`: `{y=0, x>0}`, `4`: `{y=0, x<0}`,
`5`: `{x>0, y>0}`, `6`: `{x>0, y<0}`, `7`: `{x<0, y>0}`, `8`: `{x<0, y<0}`. -/
def planarPowerStrata : Fin 9 → Set (ℝ × ℝ)
  | 0 => {(0, 0)}
  | 1 => {p | p.1 = 0 ∧ 0 < p.2}
  | 2 => {p | p.1 = 0 ∧ p.2 < 0}
  | 3 => {p | p.2 = 0 ∧ 0 < p.1}
  | 4 => {p | p.2 = 0 ∧ p.1 < 0}
  | 5 => {p | 0 < p.1 ∧ 0 < p.2}
  | 6 => {p | 0 < p.1 ∧ p.2 < 0}
  | 7 => {p | p.1 < 0 ∧ 0 < p.2}
  | 8 => {p | p.1 < 0 ∧ p.2 < 0}

/-- The 9 strata cover `ℝ × ℝ` and are pairwise disjoint. -/
theorem planarPowerStrata_partition :
    (⋃ i : Fin 9, planarPowerStrata i) = Set.univ ∧
    Pairwise (fun i j : Fin 9 ↦ Disjoint (planarPowerStrata i) (planarPowerStrata j)) := by
  refine ⟨Set.eq_univ_of_forall fun p ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [Set.mem_iUnion]
    rcases lt_trichotomy p.1 0 with hx | hx0 | hx <;>
      rcases lt_trichotomy p.2 0 with hy | hy0 | hy
    · exact ⟨8, hx, hy⟩
    · exact ⟨4, hy0, hx⟩
    · exact ⟨7, hx, hy⟩
    · exact ⟨2, hx0, hy⟩
    · exact ⟨0, Prod.ext hx0 hy0⟩
    · exact ⟨1, hx0, hy⟩
    · exact ⟨6, hx, hy⟩
    · exact ⟨3, hy0, hx⟩
    · exact ⟨5, hx, hy⟩
  · change Disjoint (planarPowerStrata i) (planarPowerStrata j)
    rw [Set.disjoint_left]
    intro p hpi hpj
    fin_cases i <;> fin_cases j <;> simp_all [planarPowerStrata] <;> linarith

/-- **Exact 9-stratum invariance (§2.2.1)**: whenever `a, b > 0` and `planarPowerActionDomain k b p`
holds, `φ(diag(a, b), ·)` maps every one of the 9 strata of `𝒟` into itself. -/
theorem planarPowerAction_mem_stratum (k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {p : ℝ × ℝ} (hdom : planarPowerActionDomain k b p) (i : Fin 9)
    (hp : p ∈ planarPowerStrata i) :
    planarPowerAction k a b p ∈ planarPowerStrata i := by
  have hx_eq : (planarPowerAction k a b p).1 = p.1 * a := by
    simp only [planarPowerAction, planarPowerFlow1, planarPowerFlow2, Real.exp_log ha]
    split_ifs <;> rfl
  have hy_sign :
      (p.2 = 0 → (planarPowerAction k a b p).2 = 0) ∧
      (0 < p.2 → 0 < (planarPowerAction k a b p).2) ∧
      (p.2 < 0 → (planarPowerAction k a b p).2 < 0) := by
    by_cases hk1 : k = 1
    · refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · simp [planarPowerAction, planarPowerFlow1, planarPowerFlow2, hk1, h]
      · simp only [planarPowerAction, planarPowerFlow1, planarPowerFlow2, hk1, ↓reduceIte,
          Real.exp_log hb]
        exact mul_pos h hb
      · simp only [planarPowerAction, planarPowerFlow1, planarPowerFlow2, hk1, ↓reduceIte,
          Real.exp_log hb]
        exact mul_neg_of_neg_of_pos h hb
    · by_cases hy0 : p.2 = 0
      · refine ⟨fun _ ↦ ?_, fun h ↦ absurd hy0 h.ne', fun h ↦ absurd hy0 h.ne⟩
        simp [planarPowerAction, planarPowerFlow1, planarPowerFlow2, hk1, hy0]
      · have hpos : 0 < |p.2| ^ (1 - (k : ℝ)) + (1 - (k : ℝ)) * Real.log b := by
          rcases hdom with h1 | h2 | h3
          · exact absurd h1 hk1
          · exact absurd h2 hy0
          · exact h3
        have hw : 0 < (|p.2| ^ (1 - (k : ℝ)) + (1 - (k : ℝ)) * Real.log b) ^ (1 / (1 - (k : ℝ))) :=
          Real.rpow_pos_of_pos hpos _
        have hy_val : (planarPowerAction k a b p).2 =
            realSign p.2 *
              (|p.2| ^ (1 - (k : ℝ)) + (1 - (k : ℝ)) * Real.log b) ^ (1 / (1 - (k : ℝ))) := by
          simp [planarPowerAction, planarPowerFlow1, planarPowerFlow2, hk1, hy0]
        refine ⟨fun h ↦ absurd h hy0, fun h ↦ ?_, fun h ↦ ?_⟩
        · rw [hy_val, realSign_of_pos h, one_mul]
          exact hw
        · rw [hy_val, realSign_of_neg h, neg_one_mul]
          exact neg_lt_zero.mpr hw
  fin_cases i
  · simp only [planarPowerStrata, Set.mem_singleton_iff] at hp ⊢
    rcases Prod.mk.inj hp with ⟨hx0, hy0⟩
    exact Prod.ext (by rw [hx_eq, hx0, zero_mul]) (hy_sign.1 hy0)
  · simp only [planarPowerStrata, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨by rw [hx_eq, hp.1, zero_mul], hy_sign.2.1 hp.2⟩
  · simp only [planarPowerStrata, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨by rw [hx_eq, hp.1, zero_mul], hy_sign.2.2 hp.2⟩
  · simp only [planarPowerStrata, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨hy_sign.1 hp.1, by rw [hx_eq]; exact mul_pos hp.2 ha⟩
  · simp only [planarPowerStrata, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨hy_sign.1 hp.1, by rw [hx_eq]; exact mul_neg_of_neg_of_pos hp.2 ha⟩
  · simp only [planarPowerStrata, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨by rw [hx_eq]; exact mul_pos hp.1 ha, hy_sign.2.1 hp.2⟩
  · simp only [planarPowerStrata, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨by rw [hx_eq]; exact mul_pos hp.1 ha, hy_sign.2.2 hp.2⟩
  · simp only [planarPowerStrata, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨by rw [hx_eq]; exact mul_neg_of_neg_of_pos hp.1 ha, hy_sign.2.1 hp.2⟩
  · simp only [planarPowerStrata, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨by rw [hx_eq]; exact mul_neg_of_neg_of_pos hp.1 ha, hy_sign.2.2 hp.2⟩

end PlanarPowerSystem

/-! ### 3. §6 Nonlinear Planar Lie System (`\eqref{eq:BadRung2}`), Strata, and Numerical Methods -/

section NonlinearPlanarSection6

/-- Rotation generator `X₁(x, y) = (y, -x)` of `\eqref{eq:BadRung2}`. -/
def badRungVF1 (p : ℝ × ℝ) : ℝ × ℝ := (p.2, -p.1)

/-- Radial-quartic generator `X₂(x, y) = ((x^2 + y^2 - 1) x, (x^2 + y^2 - 1) y)` of
`\eqref{eq:BadRung2}`. -/
def badRungVF2 (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 ^ 2 + p.2 ^ 2 - 1) * p.1, (p.1 ^ 2 + p.2 ^ 2 - 1) * p.2)

/-- Time-dependent vector field `X(t, (x, y)) = b₁(t) X₁(x, y) + b₂(t) X₂(x, y)` of
`\eqref{eq:BadRung2}`. -/
def badRungField (b₁ b₂ : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  b₁ t • badRungVF1 p + b₂ t • badRungVF2 p

/-- Componentwise expansion of `badRungField` matching `\eqref{eq:BadRung2}`. -/
theorem badRungField_apply (b₁ b₂ : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    badRungField b₁ b₂ t p =
      (b₁ t * p.2 + b₂ t * (p.1 ^ 2 + p.2 ^ 2 - 1) * p.1,
       -b₁ t * p.1 + b₂ t * (p.1 ^ 2 + p.2 ^ 2 - 1) * p.2) := by
  ext <;> simp [badRungField, badRungVF1, badRungVF2] <;> ring

/-- Smoothness of `badRungVF1` and `badRungVF2`. -/
theorem contDiff_badRungVF :
    ContDiff ℝ ∞ badRungVF1 ∧ ContDiff ℝ ∞ badRungVF2 := by
  have hr : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 - 1) :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).sub contDiff_const
  exact ⟨contDiff_snd.prodMk contDiff_fst.neg, (hr.mul contDiff_fst).prodMk (hr.mul contDiff_snd)⟩

/-- Commutativity `[X₁, X₂] = 0` of the §6 planar vector fields on `ℝ × ℝ`. -/
theorem badRungVF_commute (p : ℝ × ℝ) :
    fderiv ℝ badRungVF2 p (badRungVF1 p) - fderiv ℝ badRungVF1 p (badRungVF2 p) = 0 := by
  have hd1 : HasFDerivAt badRungVF1
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).prodMk (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).neg
  have hdr : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2 - 1)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
        ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      ((hasDerivAt_pow 2 p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 ^ 2)
        ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      ((hasDerivAt_pow 2 p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)
    exact (h1.add h2).sub_const 1
  have hd2 : HasFDerivAt badRungVF2
      (((p.1 ^ 2 + p.2 ^ 2 - 1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          p.1 • ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
        ((p.1 ^ 2 + p.2 ^ 2 - 1) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          p.2 • ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    ((hdr.mul (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)).prodMk
      ((hdr.mul (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp))
  rw [hd1.fderiv, hd2.fderiv]
  ext <;> simp [badRungVF1, badRungVF2] <;> ring

/-- Smooth tangent-bundle section for `badRungVF1`. -/
def badRungSection1 : (LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).Sections :=
  tangentSectionOfContDiff badRungVF1 contDiff_badRungVF.1

/-- Smooth tangent-bundle section for `badRungVF2`. -/
def badRungSection2 : (LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).Sections :=
  tangentSectionOfContDiff badRungVF2 contDiff_badRungVF.2

/-- `badRungSection1` and `badRungSection2` span an abelian 2D Vessiot--Guldberg Lie algebra
on `ℝ × ℝ`, making `\eqref{eq:BadRung2}` a Lie system. -/
theorem isLieSystem_badRung (b₁ b₂ : ℝ → ℝ) :
    ⁅badRungSection1, badRungSection2⁆ = 0 ∧
    ∃ V : LieSubalgebra ℝ (LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).Sections,
      LieSystem.IsVGLieAlgebra
        (fun t ↦ b₁ t • badRungSection1 + b₂ t • badRungSection2) V ∧
      LieSystem.IsLieSystem
        (fun t ↦ b₁ t • badRungSection1 + b₂ t • badRungSection2) := by
  have hbr : ⁅badRungSection1, badRungSection2⁆ = 0 := by
    apply (LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).sectionsEquiv.injective
    ext p
    rw [LieAlgebroid.sectionsEquiv_lie, LieAlgebroid.tangent_bracket_apply]
    simp only [badRungSection1, badRungSection2, tangentSectionOfContDiff,
      LinearEquiv.apply_symm_apply, map_zero, ContMDiffSection.coe_zero, Pi.zero_apply]
    let V₁ : ∀ q : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q := fun q ↦ badRungVF1 q
    let V₂ : ∀ q : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q := fun q ↦ badRungVF2 q
    change VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) V₁ V₂ p = 0
    rw [VectorField.mlieBracket_eq_lieBracket]
    change fderiv ℝ badRungVF2 p (badRungVF1 p) - fderiv ℝ badRungVF1 p (badRungVF2 p) = 0
    exact badRungVF_commute p
  let V : LieSubalgebra ℝ (LieAlgebroid.tangent 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)).Sections :=
    { toSubmodule := Submodule.span ℝ ({badRungSection1, badRungSection2} : Set _)
      lie_mem' := by
        intro u v hu hv
        change u ∈ Submodule.span ℝ {badRungSection1, badRungSection2} at hu
        change v ∈ Submodule.span ℝ {badRungSection1, badRungSection2} at hv
        rw [Submodule.mem_span_pair] at hu hv
        rcases hu with ⟨a₁, a₂, rfl⟩
        rcases hv with ⟨c₁, c₂, rfl⟩
        have hbr' : ⁅badRungSection2, badRungSection1⁆ = 0 := by
          rw [← lie_skew, hbr, neg_zero]
        simp [add_lie, lie_add, smul_lie, lie_smul, hbr, hbr'] }
  have hmem : ∀ t : ℝ, b₁ t • badRungSection1 + b₂ t • badRungSection2 ∈ V := fun t ↦
    V.add_mem (V.smul_mem _ (Submodule.subset_span (by simp)))
      (V.smul_mem _ (Submodule.subset_span (by simp)))
  have hfin : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.toFinite _)
  exact ⟨hbr, V, ⟨hmem, hfin⟩, ⟨V, hmem, hfin⟩⟩

/-- Stratum 1 of `𝒟` in §6: the origin `{(0, 0)}` (`dim 𝒟 = 0`). -/
def badRungStratumOrigin : Set (ℝ × ℝ) := {(0, 0)}

/-- Stratum 2 of `𝒟` in §6: the unit circle `{(x, y) | x^2 + y^2 = 1}` (`dim 𝒟 = 1`). -/
def badRungStratumCircle : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 1}

/-- Stratum 3 of `𝒟` in §6: the punctured open unit disk `{0 < x^2 + y^2 < 1}` (`dim 𝒟 = 2`). -/
def badRungStratumOpenDisk : Set (ℝ × ℝ) := {p | 0 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}

/-- Stratum 4 of `𝒟` in §6: the exterior `{1 < x^2 + y^2}` (`dim 𝒟 = 2`). -/
def badRungStratumExterior : Set (ℝ × ℝ) := {p | 1 < p.1 ^ 2 + p.2 ^ 2}

/-- The 4 strata partition `ℝ × ℝ` and realize the distribution ranks `0, 1, 2, 2`. -/
theorem badRungStrata_partition_and_ranks :
    (badRungStratumOrigin ∪ badRungStratumCircle ∪
      badRungStratumOpenDisk ∪ badRungStratumExterior = Set.univ) ∧
    (Disjoint badRungStratumOrigin badRungStratumCircle ∧
     Disjoint badRungStratumOrigin badRungStratumOpenDisk ∧
     Disjoint badRungStratumOrigin badRungStratumExterior ∧
     Disjoint badRungStratumCircle badRungStratumOpenDisk ∧
     Disjoint badRungStratumCircle badRungStratumExterior ∧
     Disjoint badRungStratumOpenDisk badRungStratumExterior) ∧
    (∀ p ∈ badRungStratumOrigin, badRungVF1 p = 0 ∧ badRungVF2 p = 0) ∧
    (∀ p ∈ badRungStratumCircle, badRungVF2 p = 0 ∧ badRungVF1 p ≠ 0) ∧
    (∀ p ∈ badRungStratumOpenDisk ∪ badRungStratumExterior,
      (badRungVF1 p).1 * (badRungVF2 p).2 - (badRungVF1 p).2 * (badRungVF2 p).1 ≠ 0) := by
  refine ⟨Set.eq_univ_of_forall fun p ↦ ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have hnn : 0 ≤ p.1 ^ 2 + p.2 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    rcases hnn.eq_or_lt with h0 | hpos
    · have hx : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have hy : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      exact Or.inl (Or.inl (Or.inl (Prod.ext hx hy)))
    · rcases lt_trichotomy (p.1 ^ 2 + p.2 ^ 2) 1 with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hpos, hlt⟩)
      · exact Or.inl (Or.inl (Or.inr heq))
      · exact Or.inr hgt
  · rw [Set.disjoint_left]; rintro p rfl h; norm_num [badRungStratumCircle] at h
  · rw [Set.disjoint_left]; rintro p rfl h; norm_num [badRungStratumOpenDisk] at h
  · rw [Set.disjoint_left]; rintro p rfl h; norm_num [badRungStratumExterior] at h
  · rw [Set.disjoint_left]; rintro p h1 h2; linarith [show p.1 ^ 2 + p.2 ^ 2 = 1 from h1, h2.2]
  · rw [Set.disjoint_left]; rintro p h1 h2
    linarith [show p.1 ^ 2 + p.2 ^ 2 = 1 from h1, show 1 < p.1 ^ 2 + p.2 ^ 2 from h2]
  · rw [Set.disjoint_left]; rintro p h1 h2; linarith [h1.2, show 1 < p.1 ^ 2 + p.2 ^ 2 from h2]
  · rintro p rfl; simp [badRungVF1, badRungVF2]
  · intro p hp
    have hr : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
    refine ⟨by ext <;> simp [badRungVF2, hr], fun h0 ↦ ?_⟩
    have hx := congrArg Prod.fst h0
    have hy := congrArg Prod.snd h0
    simp [badRungVF1] at hx hy
    nlinarith
  · intro p hp
    have hdet : (badRungVF1 p).1 * (badRungVF2 p).2 - (badRungVF1 p).2 * (badRungVF2 p).1 =
        (p.1 ^ 2 + p.2 ^ 2) * (p.1 ^ 2 + p.2 ^ 2 - 1) := by
      simp [badRungVF1, badRungVF2]; ring
    rw [hdet]
    rcases hp with ⟨h0, h1⟩ | h1
    · exact mul_ne_zero h0.ne' (by linarith)
    · have hgt : 1 < p.1 ^ 2 + p.2 ^ 2 := h1
      exact mul_ne_zero (by linarith) (by linarith)

/-- Denominator `D(x, y, b) = x^2 + y^2 - (x^2 + y^2 - 1) b^2` of `\eqref{eq:LieGroupAct3}`. -/
def badRungDenom (p : ℝ × ℝ) (b : ℝ) : ℝ :=
  p.1 ^ 2 + p.2 ^ 2 - (p.1 ^ 2 + p.2 ^ 2 - 1) * b ^ 2

/-- Exact clockwise rotation flow `Φ₁(t, (x, y)) = (x cos t + y sin t, -x sin t + y cos t)`. -/
def badRungFlow1 (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos t + p.2 * Real.sin t, -p.1 * Real.sin t + p.2 * Real.cos t)

/-- Exact radial flow `Φ₂(t, (x, y)) = (x, y) / √(x^2 + y^2 - (x^2 + y^2 - 1) exp(2t))`
(`\eqref{eq:1544}`). -/
def badRungFlow2 (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / Real.sqrt (badRungDenom p (Real.exp t)),
   p.2 / Real.sqrt (badRungDenom p (Real.exp t)))

/-- `badRungFlow1` solves `d/dt Φ₁(t, p) = X₁(Φ₁(t, p))` with `Φ₁(0, p) = p`. -/
theorem hasDerivAt_badRungFlow1 (p : ℝ × ℝ) (t : ℝ) :
    badRungFlow1 0 p = p ∧
    HasDerivAt (fun s ↦ badRungFlow1 s p) (badRungVF1 (badRungFlow1 t p)) t := by
  refine ⟨by simp [badRungFlow1], ?_⟩
  have h1 : HasDerivAt (fun s : ℝ ↦ p.1 * Real.cos s + p.2 * Real.sin s)
      (p.1 * (-Real.sin t) + p.2 * Real.cos t) t :=
    ((Real.hasDerivAt_cos t).const_mul p.1).add ((Real.hasDerivAt_sin t).const_mul p.2)
  have h2 : HasDerivAt (fun s : ℝ ↦ -p.1 * Real.sin s + p.2 * Real.cos s)
      (-p.1 * Real.cos t + p.2 * (-Real.sin t)) t :=
    ((Real.hasDerivAt_sin t).const_mul (-p.1)).add ((Real.hasDerivAt_cos t).const_mul p.2)
  refine (HasDerivAt.prodMk h1 h2).congr_deriv ?_
  ext
  · simp [badRungFlow1, badRungVF1]
  · simp [badRungFlow1, badRungVF1]; ring

/-- `badRungFlow2` solves `d/dt Φ₂(t, p) = X₂(Φ₂(t, p))` wherever `badRungDenom p (exp t) > 0`,
with `Φ₂(0, p) = p`. -/
theorem hasDerivAt_badRungFlow2 (p : ℝ × ℝ) {t : ℝ}
    (hpos : 0 < badRungDenom p (Real.exp t)) :
    badRungFlow2 0 p = p ∧
    HasDerivAt (fun s ↦ badRungFlow2 s p) (badRungVF2 (badRungFlow2 t p)) t := by
  let r₂ : ℝ := p.1 ^ 2 + p.2 ^ 2
  refine ⟨by simp [badRungFlow2, badRungDenom], ?_⟩
  let D : ℝ → ℝ := fun s ↦ badRungDenom p (Real.exp s)
  have hD_deriv : HasDerivAt D (2 * (D t - r₂)) t := by
    have he2 : HasDerivAt (fun s : ℝ ↦ (Real.exp s) ^ 2) (2 * (Real.exp t) ^ 2) t :=
      ((hasDerivAt_pow 2 (Real.exp t)).comp t (Real.hasDerivAt_exp t)).congr_deriv (by ring)
    have hD1 : HasDerivAt D (0 - (r₂ - 1) * (2 * (Real.exp t) ^ 2)) t :=
      (hasDerivAt_const t r₂).sub (he2.const_mul (r₂ - 1))
    refine hD1.congr_deriv ?_
    dsimp [D, badRungDenom, r₂]
    ring
  have hsq_rpow : (fun s ↦ Real.sqrt (D s)) = fun s ↦ (D s) ^ (1 / 2 : ℝ) :=
    funext fun s ↦ Real.sqrt_eq_rpow (D s)
  have hsq_deriv : HasDerivAt (fun s ↦ Real.sqrt (D s))
      ((2 * (D t - r₂)) / (2 * Real.sqrt (D t))) t := by
    rw [hsq_rpow]
    refine ((Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp t hD_deriv).congr_deriv ?_
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le,
      ← Real.sqrt_eq_rpow]
    dsimp [D]
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
  have hsq_ne : Real.sqrt (D t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hD_ne : D t ≠ 0 := hpos.ne'
  have hsq_sq : (Real.sqrt (D t)) ^ 2 = D t := Real.sq_sqrt hpos.le
  have hcoord : ∀ c : ℝ,
      HasDerivAt (fun s ↦ c / Real.sqrt (D s))
        (((p.1 / Real.sqrt (D t)) ^ 2 + (p.2 / Real.sqrt (D t)) ^ 2 - 1) *
          (c / Real.sqrt (D t))) t := fun c ↦ by
    refine ((hasDerivAt_const t c).div hsq_deriv hsq_ne).congr_deriv ?_
    simp only [zero_mul, zero_sub]
    rw [div_pow, div_pow, hsq_sq]
    field_simp [hsq_ne, hD_ne]
    dsimp [r₂]
    ring
  exact (HasDerivAt.prodMk (hcoord p.1) (hcoord p.2)).congr_deriv (by
    ext <;> simp [badRungFlow2, badRungVF2, D])

/-- Local Lie group action `φ(diag(a, b), (x, y))` (`\eqref{eq:LieGroupAct3}`) of §6. -/
def badRungAction (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  badRungFlow1 (Real.log a) (badRungFlow2 (Real.log b) p)

/-- Explicit formula `\eqref{eq:LieGroupAct3}` for `badRungAction a b p` when `b > 0`. -/
theorem badRungAction_eq_formula {a b : ℝ} (hb : 0 < b) (p : ℝ × ℝ) :
    badRungAction a b p =
      ((p.1 * Real.cos (Real.log a) + p.2 * Real.sin (Real.log a)) /
          Real.sqrt (badRungDenom p b),
       (-p.1 * Real.sin (Real.log a) + p.2 * Real.cos (Real.log a)) /
          Real.sqrt (badRungDenom p b)) := by
  ext <;> simp [badRungAction, badRungFlow1, badRungFlow2, Real.exp_log hb] <;> ring

/-- Squared radius under `badRungAction a b p` when `b > 0` and `badRungDenom p b > 0`. -/
theorem badRungAction_norm_sq {a b : ℝ} (hb : 0 < b) {p : ℝ × ℝ}
    (hD : 0 < badRungDenom p b) :
    (badRungAction a b p).1 ^ 2 + (badRungAction a b p).2 ^ 2 =
      (p.1 ^ 2 + p.2 ^ 2) / badRungDenom p b := by
  rw [badRungAction_eq_formula hb p]
  have hsq : (Real.sqrt (badRungDenom p b)) ^ 2 = badRungDenom p b := Real.sq_sqrt hD.le
  rw [div_pow, div_pow, hsq, ← add_div]
  congr 1
  have hcs : Real.cos (Real.log a) ^ 2 + Real.sin (Real.log a) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  calc
    (p.1 * Real.cos (Real.log a) + p.2 * Real.sin (Real.log a)) ^ 2 +
        (-p.1 * Real.sin (Real.log a) + p.2 * Real.cos (Real.log a)) ^ 2
        = (p.1 ^ 2 + p.2 ^ 2) * (Real.cos (Real.log a) ^ 2 + Real.sin (Real.log a) ^ 2) := by ring
    _ = p.1 ^ 2 + p.2 ^ 2 := by rw [hcs, mul_one]

/-- **Global existence vs finite-time blowup criterion (§6)**:
on the origin, unit circle, and punctured open disk, `D(x, y, b) > 0` for EVERY `b > 0`;
on the exterior `x^2 + y^2 > 1`, `D(x, y, b) > 0 ↔ b^2 < (x^2 + y^2)/(x^2 + y^2 - 1)` and the
radius squared blows up to `+∞` as `b → √((x^2 + y^2)/(x^2 + y^2 - 1))⁻`. -/
theorem badRungDenom_pos_and_blowup :
    (∀ p ∈ badRungStratumOrigin, ∀ {b : ℝ}, 0 < b → 0 < badRungDenom p b) ∧
    (∀ p ∈ badRungStratumCircle, ∀ (b : ℝ), badRungDenom p b = 1) ∧
    (∀ p ∈ badRungStratumOpenDisk, ∀ (b : ℝ), 0 < badRungDenom p b) ∧
    (∀ p ∈ badRungStratumExterior, ∀ (b : ℝ),
      0 < badRungDenom p b ↔ b ^ 2 < (p.1 ^ 2 + p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2 - 1)) ∧
    (∀ p ∈ badRungStratumExterior, ∀ {a : ℝ}, 0 < a →
      Tendsto (fun b : ℝ ↦ (badRungAction a b p).1 ^ 2 + (badRungAction a b p).2 ^ 2)
        (𝓝[<] Real.sqrt ((p.1 ^ 2 + p.2 ^ 2) / (p.1 ^ 2 + p.2 ^ 2 - 1))) atTop) := by
  refine ⟨?_, ?_, ?_, ?_, fun p hp a _ ↦ ?_⟩
  · rintro p rfl b hb
    dsimp [badRungDenom]
    norm_num
    positivity
  · intro p hp b
    have hr : p.1 ^ 2 + p.2 ^ 2 = 1 := hp
    simp [badRungDenom, hr]
  · intro p hp b
    have h1 : 0 < 1 - (p.1 ^ 2 + p.2 ^ 2) := by linarith [hp.2]
    have h2 : 0 ≤ (1 - (p.1 ^ 2 + p.2 ^ 2)) * b ^ 2 := mul_nonneg h1.le (sq_nonneg b)
    dsimp [badRungDenom]
    linarith [hp.1]
  · intro p hp b
    have hr1 : 0 < p.1 ^ 2 + p.2 ^ 2 - 1 := by linarith [show 1 < p.1 ^ 2 + p.2 ^ 2 from hp]
    dsimp [badRungDenom]
    rw [lt_div_iff₀ hr1]
    constructor <;> intro h <;> linarith
  · let r₂ : ℝ := p.1 ^ 2 + p.2 ^ 2
    have hr2_pos : 0 < r₂ := by linarith [show 1 < r₂ from hp]
    have hr1_pos : 0 < r₂ - 1 := by linarith [show 1 < r₂ from hp]
    let bCrit : ℝ := Real.sqrt (r₂ / (r₂ - 1))
    have hbCrit_pos : 0 < bCrit := Real.sqrt_pos.mpr (div_pos hr2_pos hr1_pos)
    have hbCrit_sq : bCrit ^ 2 = r₂ / (r₂ - 1) := Real.sq_sqrt (div_nonneg hr2_pos.le hr1_pos.le)
    have hD_lim : Tendsto (fun b : ℝ ↦ badRungDenom p b) (𝓝[<] bCrit) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun b : ℝ ↦ badRungDenom p b) := by
          dsimp [badRungDenom]; fun_prop
        have hzero : badRungDenom p bCrit = 0 := by
          dsimp [badRungDenom]
          change r₂ - (r₂ - 1) * bCrit ^ 2 = 0
          rw [hbCrit_sq, mul_div_cancel₀ _ hr1_pos.ne', sub_self]
        rw [← hzero]
        exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT hbCrit_pos] with b hb
        have hsq_lt : b ^ 2 < bCrit ^ 2 := sq_lt_sq.mpr (by
          rw [abs_of_pos hb.1, abs_of_pos hbCrit_pos]; exact hb.2)
        rw [hbCrit_sq] at hsq_lt
        dsimp [badRungDenom]
        change 0 < r₂ - (r₂ - 1) * b ^ 2
        rw [lt_div_iff₀ hr1_pos] at hsq_lt
        linarith
    have hquot : Tendsto (fun b : ℝ ↦ r₂ / badRungDenom p b) (𝓝[<] bCrit) atTop :=
      Filter.Tendsto.const_mul_atTop hr2_pos (tendsto_inv_nhdsGT_zero.comp hD_lim)
    refine hquot.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hbCrit_pos] with b hb
    have hD_pos : 0 < badRungDenom p b := by
      have hsq_lt : b ^ 2 < bCrit ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_pos hb.1, abs_of_pos hbCrit_pos]; exact hb.2)
      rw [hbCrit_sq] at hsq_lt
      dsimp [badRungDenom]
      change 0 < r₂ - (r₂ - 1) * b ^ 2
      rw [lt_div_iff₀ hr1_pos] at hsq_lt
      linarith
    exact (badRungAction_norm_sq hb.1 hD_pos).symm

/-- **Exact 4-stratum invariance (§6)**: for `b > 0`, `φ(diag(a, b), ·)` preserves all 4 strata
of `𝒟` (globally on the origin, unit circle, and punctured open disk, and on `D(x, y, b) > 0` on
the exterior). -/
theorem badRungAction_preserves_strata {a b : ℝ} (hb : 0 < b) (p : ℝ × ℝ) :
    (p ∈ badRungStratumOrigin → badRungAction a b p ∈ badRungStratumOrigin) ∧
    (p ∈ badRungStratumCircle → badRungAction a b p ∈ badRungStratumCircle) ∧
    (p ∈ badRungStratumOpenDisk → badRungAction a b p ∈ badRungStratumOpenDisk) ∧
    (p ∈ badRungStratumExterior → 0 < badRungDenom p b →
      badRungAction a b p ∈ badRungStratumExterior) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl
    have hD : 0 < badRungDenom (0, 0) b := by simp [badRungDenom, hb]
    have hnorm := badRungAction_norm_sq (a := a) hb hD
    simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_div] at hnorm
    have hx : (badRungAction a b (0, 0)).1 = 0 := by
      nlinarith [sq_nonneg (badRungAction a b (0, 0)).1, sq_nonneg (badRungAction a b (0, 0)).2]
    have hy : (badRungAction a b (0, 0)).2 = 0 := by
      nlinarith [sq_nonneg (badRungAction a b (0, 0)).1, sq_nonneg (badRungAction a b (0, 0)).2]
    exact Prod.ext hx hy
  · intro hp
    have hD : badRungDenom p b = 1 := badRungDenom_pos_and_blowup.2.1 p hp b
    have hnorm := badRungAction_norm_sq (a := a) hb (hD.symm ▸ zero_lt_one)
    change (badRungAction a b p).1 ^ 2 + (badRungAction a b p).2 ^ 2 = 1
    rw [hnorm, hD, show p.1 ^ 2 + p.2 ^ 2 = 1 from hp, div_one]
  · intro hp
    have hD : 0 < badRungDenom p b := badRungDenom_pos_and_blowup.2.2.1 p hp b
    have hnorm := badRungAction_norm_sq (a := a) hb hD
    change 0 < (badRungAction a b p).1 ^ 2 + (badRungAction a b p).2 ^ 2 ∧
      (badRungAction a b p).1 ^ 2 + (badRungAction a b p).2 ^ 2 < 1
    rw [hnorm]
    refine ⟨div_pos hp.1 hD, ?_⟩
    rw [div_lt_one hD]
    have h1 : 0 < 1 - (p.1 ^ 2 + p.2 ^ 2) := by linarith [hp.2]
    have h2 : 0 < (1 - (p.1 ^ 2 + p.2 ^ 2)) * b ^ 2 := mul_pos h1 (sq_pos_of_pos hb)
    dsimp [badRungDenom]
    linarith
  · intro hp hD
    have hnorm := badRungAction_norm_sq (a := a) hb hD
    change 1 < (badRungAction a b p).1 ^ 2 + (badRungAction a b p).2 ^ 2
    rw [hnorm, one_lt_div hD]
    have h1 : 0 < (p.1 ^ 2 + p.2 ^ 2 - 1) * b ^ 2 :=
      mul_pos (by linarith [show 1 < p.1 ^ 2 + p.2 ^ 2 from hp]) (sq_pos_of_pos hb)
    dsimp [badRungDenom]
    linarith

/-- Diagonal coefficient matrix `A(t) = diag(b₁(t), b₂(t))` of the automorphic Lie system. -/
def badRungDiagMatrix (b₁ b₂ : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![b₁ t, b₂ t]

/-- State-space Lie-group rollout `x_k = φ(Y_k, x₀)` induced by `lieGroupExpRollout Ω t₀ h 1 k`. -/
def badRungLieGroupRollout (Ω : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t₀ h : ℝ)
    (x₀ : ℝ × ℝ) (k : ℕ) : ℝ × ℝ :=
  let Yk : Matrix (Fin 2) (Fin 2) ℝ :=
    (NumericalAnalysis.lieGroupExpRollout Ω t₀ h 1 k : Matrix.GeneralLinearGroup (Fin 2) ℝ)
  badRungAction (Yk 0 0) (Yk 1 1) x₀

/-- Any diagonal Lie-algebra increment `Ω` produces `Y_k ∈ posDiagSubgroup` at every step `k`. -/
theorem lieGroupExpRollout_diag_mem_posDiagSubgroup
    {Ω : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ} (t₀ h : ℝ)
    (hdiag : ∀ m : ℕ, (Ω (t₀ + m * h) h) 0 1 = 0 ∧ (Ω (t₀ + m * h) h) 1 0 = 0) :
    ∀ k : ℕ, NumericalAnalysis.lieGroupExpRollout Ω t₀ h 1 k ∈ posDiagSubgroup := by
  intro k
  induction k with
  | zero => exact posDiagSubgroup.one_mem
  | succ m ih =>
    rw [NumericalAnalysis.lieGroupExpRollout_succ]
    refine posDiagSubgroup.mul_mem ?_ ih
    have hΩ_eq : Ω (t₀ + m * h) h =
        (Ω (t₀ + m * h) h 0 0) • diagM1 + (Ω (t₀ + m * h) h 1 1) • diagM2 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagM1, diagM2, (hdiag m).1, (hdiag m).2]
    rw [hΩ_eq, expUnit_diag_combo_eq]
    exact posDiagUnit_mem_posDiagSubgroup _ _

private lemma dexpInvTrunc_three_offdiag_zero {X Y : Matrix (Fin 2) (Fin 2) ℝ}
    (hX01 : X 0 1 = 0) (hX10 : X 1 0 = 0) (hY01 : Y 0 1 = 0) (hY10 : Y 1 0 = 0) :
    (NumericalAnalysis.dexpInvTrunc 3 X Y) 0 1 = 0 ∧
      (NumericalAnalysis.dexpInvTrunc 3 X Y) 1 0 = 0 := by
  rw [NumericalAnalysis.dexpInvTrunc_three_order]
  refine ⟨?_, ?_⟩ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hX01, hX10, hY01, hY10]

/-- **Exact stratum preservation for Magnus 2, Magnus 4, and RKMK4 (§6)**:
for any smooth coefficients `b₁, b₂`, initial time `t₀`, step size `h`, and step index `k`, all
three Lie-group integrators keep `x_k` inside the initial stratum of `𝒟` (globally in `k` and `h`
on the origin, unit circle, and punctured open disk, and while `D(x₀, b_k) > 0` on the exterior). -/
theorem badRung_geometric_integrators_preserve_strata
    (b₁ b₁' b₁'' b₂ b₂' b₂'' : ℝ → ℝ) (t₀ h : ℝ) (x₀ : ℝ × ℝ) (k : ℕ) :
    let A := badRungDiagMatrix b₁ b₂
    let A' := badRungDiagMatrix b₁' b₂'
    let A'' := badRungDiagMatrix b₁'' b₂''
    ∀ Ω ∈ ({NumericalAnalysis.magnus2Gen A,
            NumericalAnalysis.magnus4Gen A A' A'',
            NumericalAnalysis.classicalRK4Tableau.rkmkExplicitInc 3 A} :
            Set (ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)),
      let xk := badRungLieGroupRollout Ω t₀ h x₀ k
      let bk := ((NumericalAnalysis.lieGroupExpRollout Ω t₀ h 1 k :
        Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1
      (x₀ ∈ badRungStratumOrigin → xk ∈ badRungStratumOrigin) ∧
      (x₀ ∈ badRungStratumCircle → xk ∈ badRungStratumCircle) ∧
      (x₀ ∈ badRungStratumOpenDisk → xk ∈ badRungStratumOpenDisk) ∧
      (x₀ ∈ badRungStratumExterior → 0 < badRungDenom x₀ bk → xk ∈ badRungStratumExterior) := by
  intro A A' A'' Ω hΩ
  have hAdiag : ∀ s : ℝ, (A s) 0 1 = 0 ∧ (A s) 1 0 = 0 := fun s ↦ by
    simp [A, badRungDiagMatrix]
  have hdiag : ∀ m : ℕ, (Ω (t₀ + m * h) h) 0 1 = 0 ∧ (Ω (t₀ + m * h) h) 1 0 = 0 := by
    intro m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hΩ
    rcases hΩ with rfl | rfl | rfl
    · simp [A, badRungDiagMatrix, NumericalAnalysis.magnus2Gen_apply]
    · simp [A, A', A'', badRungDiagMatrix, NumericalAnalysis.magnus4Gen_def]
    · let tm := t₀ + (m : ℝ) * h
      let F0 : Matrix (Fin 2) (Fin 2) ℝ := A tm
      let F1 : Matrix (Fin 2) (Fin 2) ℝ :=
        NumericalAnalysis.dexpInvTrunc 3 ((h / 2) • F0) (A (tm + h / 2))
      let F2 : Matrix (Fin 2) (Fin 2) ℝ :=
        NumericalAnalysis.dexpInvTrunc 3 ((h / 2) • F1) (A (tm + h / 2))
      let F3 : Matrix (Fin 2) (Fin 2) ℝ :=
        NumericalAnalysis.dexpInvTrunc 3 (h • F2) (A (tm + h))
      have hrc := NumericalAnalysis.rkmkExplicitInc_classicalRK4_three A tm h
      dsimp only at hrc
      rw [hrc]
      have hF0 : F0 0 1 = 0 ∧ F0 1 0 = 0 := hAdiag tm
      have hF1 : F1 0 1 = 0 ∧ F1 1 0 = 0 := dexpInvTrunc_three_offdiag_zero
        (by simp [F0, hF0.1]) (by simp [F0, hF0.2])
        (hAdiag (tm + h / 2)).1 (hAdiag (tm + h / 2)).2
      have hF2 : F2 0 1 = 0 ∧ F2 1 0 = 0 := dexpInvTrunc_three_offdiag_zero
        (by simp [F1, hF1.1]) (by simp [F1, hF1.2])
        (hAdiag (tm + h / 2)).1 (hAdiag (tm + h / 2)).2
      have hF3 : F3 0 1 = 0 ∧ F3 1 0 = 0 := dexpInvTrunc_three_offdiag_zero
        (by simp [F2, hF2.1]) (by simp [F2, hF2.2])
        (hAdiag (tm + h)).1 (hAdiag (tm + h)).2
      refine ⟨?_, ?_⟩ <;>
        simp [F0, F1, F2, F3, hF0.1, hF0.2, hF1.1, hF1.2, hF2.1, hF2.2, hF3.1, hF3.2]
  have hYk : NumericalAnalysis.lieGroupExpRollout Ω t₀ h 1 k ∈ posDiagSubgroup :=
    lieGroupExpRollout_diag_mem_posDiagSubgroup t₀ h hdiag k
  exact badRungAction_preserves_strata hYk.2.2.2 x₀

/-- One-step explicit Euler map on `ℝ × ℝ` for `\eqref{eq:BadRung2}`. -/
def badRungExplicitEulerStep (b₁ b₂ : ℝ → ℝ) (t h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  p + h • badRungField b₁ b₂ t p

/-- One-step classical 4-stage Runge--Kutta (`RK4`) map on `ℝ × ℝ` for `\eqref{eq:BadRung2}`. -/
def badRungClassicalRK4Step (b₁ b₂ : ℝ → ℝ) (t h : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  NumericalAnalysis.classicalRK4Tableau.explicitStepNonauto (badRungField b₁ b₂) t h p

private lemma badRungClassicalRK4Step_zero_one_expand (b₁ b₂ : ℝ → ℝ) (h : ℝ) :
    let k₀ : ℝ × ℝ := (b₁ 0, 0)
    let p₁ : ℝ × ℝ := ((h / 2) * b₁ 0, 1)
    let k₁ : ℝ × ℝ := badRungField b₁ b₂ (h / 2) p₁
    let p₂ : ℝ × ℝ := ((h / 2) * k₁.1, 1 + (h / 2) * k₁.2)
    let k₂ : ℝ × ℝ := badRungField b₁ b₂ (h / 2) p₂
    let p₃ : ℝ × ℝ := (h * k₂.1, 1 + h * k₂.2)
    let k₃ : ℝ × ℝ := badRungField b₁ b₂ h p₃
    badRungClassicalRK4Step b₁ b₂ 0 h (0, 1) =
      ((h / 6) * (k₀.1 + 2 * k₁.1 + 2 * k₂.1 + k₃.1),
       1 + (h / 6) * (k₀.2 + 2 * k₁.2 + 2 * k₂.2 + k₃.2)) := by
  intro k₀ p₁ k₁ p₂ k₂ p₃ k₃
  have hs0 : NumericalAnalysis.classicalRK4Tableau.explicitStagesNonauto
      (badRungField b₁ b₂) 0 h (0, 1) 0 = (0, 1) :=
    NumericalAnalysis.classicalRK4Tableau.explicitStagesNonauto_zero _ _ _ _
  have hs1 : NumericalAnalysis.classicalRK4Tableau.explicitStagesNonauto
      (badRungField b₁ b₂) 0 h (0, 1) 1 = p₁ := by
    rw [ButcherTableau.explicitStagesNonauto_apply, Fin.sum_univ_four]
    change (0, 1) + h • ((1 / 2 : ℝ) • badRungField b₁ b₂ (0 + h * 0) _ + 0 + 0 + 0) = p₁
    rw [hs0, mul_zero, add_zero, add_zero, add_zero, add_zero]
    ext
    · simp [p₁, badRungField_apply]; ring
    · simp [p₁, badRungField_apply]
  have hs2 : NumericalAnalysis.classicalRK4Tableau.explicitStagesNonauto
      (badRungField b₁ b₂) 0 h (0, 1) 2 = p₂ := by
    rw [ButcherTableau.explicitStagesNonauto_apply, Fin.sum_univ_four]
    change (0, 1) + h • ((0 : ℝ) • badRungField b₁ b₂ (0 + h * 0) _ +
      (1 / 2 : ℝ) • badRungField b₁ b₂ (0 + h * (1 / 2 : ℝ)) _ + 0 + 0) = p₂
    rw [hs1, zero_smul, zero_add, add_zero, add_zero, zero_add, mul_one_div]
    ext
    · simp [p₂, k₁]; ring
    · simp [p₂, k₁]; ring
  have hs3 : NumericalAnalysis.classicalRK4Tableau.explicitStagesNonauto
      (badRungField b₁ b₂) 0 h (0, 1) 3 = p₃ := by
    rw [ButcherTableau.explicitStagesNonauto_apply, Fin.sum_univ_four]
    change (0, 1) + h • ((0 : ℝ) • _ + (0 : ℝ) • _ +
      (1 : ℝ) • badRungField b₁ b₂ (0 + h * (1 / 2 : ℝ)) _ + 0) = p₃
    rw [hs2, zero_smul, zero_smul, zero_add, zero_add, add_zero, one_smul, zero_add, mul_one_div]
    ext
    · simp [p₃, k₂]
    · simp [p₃, k₂]
  rw [badRungClassicalRK4Step, ButcherTableau.explicitStepNonauto_apply,
    ButcherTableau.stageOutNonauto_apply, Fin.sum_univ_four]
  change (0, 1) + h • ((1 / 6 : ℝ) • badRungField b₁ b₂ (0 + h * 0) _ +
    (1 / 3 : ℝ) • badRungField b₁ b₂ (0 + h * (1 / 2 : ℝ)) _ +
    (1 / 3 : ℝ) • badRungField b₁ b₂ (0 + h * (1 / 2 : ℝ)) _ +
    (1 / 6 : ℝ) • badRungField b₁ b₂ (0 + h * (1 : ℝ)) _) = _
  rw [hs0, hs1, hs2, hs3, mul_zero, zero_add, mul_one_div, mul_one]
  ext
  · simp [k₀, k₁, k₂, k₃, badRungField_apply]; ring
  · simp [k₀, k₁, k₂, k₃, badRungField_apply]; ring

private lemma badRung_benchmark_rk4_one_not_circle :
    badRungClassicalRK4Step (fun t ↦ 1 + t ^ 2) Real.exp 0 1 (0, 1) ∉
      badRungStratumCircle := by
  intro hmem
  let b₁ : ℝ → ℝ := fun t ↦ 1 + t ^ 2
  let b₂ : ℝ → ℝ := Real.exp
  set e₁ : ℝ := Real.exp (1 / 2 : ℝ)
  set e₂ : ℝ := Real.exp 1
  have he1_lo : (1648 / 1000 : ℝ) ≤ e₁ := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one,
      Nat.cast_one, div_one, Nat.cast_ofNat] at h
    have h3 : (3 : ℕ)! = 6 := by decide
    have h4 : (4 : ℕ)! = 24 := by decide
    rw [h3, h4] at h; push_cast at h; linarith
  have he1_hi : e₁ ≤ (1650 / 1000 : ℝ) := by
    have h := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 5) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, pow_zero, pow_one,
      Nat.cast_one, div_one, Nat.cast_ofNat] at h
    have h3 : (3 : ℕ)! = 6 := by decide
    have h4 : (4 : ℕ)! = 24 := by decide
    have h5 : (5 : ℕ)! = 120 := by decide
    rw [h3, h4, h5] at h; push_cast at h; norm_num at h
    linarith [(abs_le.mp h).2]
  have he2_lo : (2718 / 1000 : ℝ) ≤ e₂ := by linarith [Real.exp_one_gt_d9]
  have he2_hi : e₂ ≤ (2719 / 1000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  let k₁x := (5 / 4 : ℝ) + e₁ / 8
  let k₁y := -(5 / 8 : ℝ) + e₁ / 4
  have hk1_eq : badRungField b₁ b₂ (1 / 2) ((1 / 2 : ℝ) * b₁ 0, 1) = (k₁x, k₁y) := by
    ext
    · simp only [b₁, b₂, e₁, k₁x, badRungField_apply]; ring
    · simp only [b₁, b₂, e₁, k₁y, badRungField_apply]; ring
  let p₂x := k₁x / 2
  let p₂y := 1 + k₁y / 2
  let r₂ := p₂x ^ 2 + p₂y ^ 2 - 1
  let k₂x := (5 / 4 : ℝ) * p₂y + e₁ * r₂ * p₂x
  let k₂y := -(5 / 4 : ℝ) * p₂x + e₁ * r₂ * p₂y
  have hk2_eq : badRungField b₁ b₂ (1 / 2) ((1 / 2 : ℝ) * k₁x, 1 + (1 / 2 : ℝ) * k₁y) =
      (k₂x, k₂y) := by
    ext
    · simp only [b₁, b₂, e₁, k₂x, r₂, p₂x, p₂y, badRungField_apply]; ring
    · simp only [b₁, b₂, e₁, k₂y, r₂, p₂x, p₂y, badRungField_apply]; ring
  let p₃x := k₂x
  let p₃y := 1 + k₂y
  let r₃ := p₃x ^ 2 + p₃y ^ 2 - 1
  let k₃x := 2 * p₃y + e₂ * r₃ * p₃x
  let k₃y := -2 * p₃x + e₂ * r₃ * p₃y
  have hk3_eq : badRungField b₁ b₂ 1 (1 * k₂x, 1 + 1 * k₂y) = (k₃x, k₃y) := by
    ext
    · simp only [b₁, b₂, e₂, k₃x, r₃, p₃x, p₃y, badRungField_apply]; ring
    · simp only [b₁, b₂, e₂, k₃y, r₃, p₃x, p₃y, badRungField_apply]; ring
  have hexp := badRungClassicalRK4Step_zero_one_expand b₁ b₂ 1
  dsimp only at hexp
  rw [hk1_eq, hk2_eq, hk3_eq] at hexp
  have hrad : (badRungClassicalRK4Step b₁ b₂ 0 1 (0, 1)).1 ^ 2 +
      (badRungClassicalRK4Step b₁ b₂ 0 1 (0, 1)).2 ^ 2 = 1 := hmem
  rw [hexp] at hrad
  dsimp only at hrad
  have hb0 : b₁ 0 = 1 := by simp [b₁]
  rw [hb0] at hrad
  have hk1x_lo : (1456 / 1000 : ℝ) ≤ k₁x := by dsimp [k₁x]; linarith
  have hk1x_hi : k₁x ≤ (1457 / 1000 : ℝ) := by dsimp [k₁x]; linarith
  have hk1y_lo : -(213 / 1000 : ℝ) ≤ k₁y := by dsimp [k₁y]; linarith
  have hk1y_hi : k₁y ≤ -(212 / 1000 : ℝ) := by dsimp [k₁y]; linarith
  have hp2x_lo : (728 / 1000 : ℝ) ≤ p₂x := by dsimp [p₂x]; linarith
  have hp2x_hi : p₂x ≤ (729 / 1000 : ℝ) := by dsimp [p₂x]; linarith
  have hp2y_lo : (893 / 1000 : ℝ) ≤ p₂y := by dsimp [p₂y]; linarith
  have hp2y_hi : p₂y ≤ (894 / 1000 : ℝ) := by dsimp [p₂y]; linarith
  have hr2_def : r₂ = p₂x ^ 2 + p₂y ^ 2 - 1 := rfl
  have hk2x_def : k₂x = (5 / 4 : ℝ) * p₂y + e₁ * r₂ * p₂x := rfl
  have hk2y_def : k₂y = -(5 / 4 : ℝ) * p₂x + e₁ * r₂ * p₂y := rfl
  have hp3y_def : p₃y = 1 + k₂y := rfl
  have hr3_def : r₃ = k₂x ^ 2 + p₃y ^ 2 - 1 := rfl
  have hk3x_def : k₃x = 2 * p₃y + e₂ * r₃ * k₂x := rfl
  clear_value e₁ e₂ k₁x k₁y p₂x p₂y r₂ k₂x k₂y p₃x p₃y r₃ k₃x k₃y
  have hr2_lo : (327 / 1000 : ℝ) ≤ r₂ := by
    nlinarith only [hp2x_lo, hp2x_hi, hp2y_lo, hp2y_hi, hr2_def]
  have hr2_hi : r₂ ≤ (331 / 1000 : ℝ) := by
    nlinarith only [hp2x_lo, hp2x_hi, hp2y_lo, hp2y_hi, hr2_def]
  have her2_lo : (1648 / 1000 : ℝ) * (327 / 1000 : ℝ) ≤ e₁ * r₂ := by
    nlinarith only [he1_lo, he1_hi, hr2_lo, hr2_hi]
  have her2_hi : e₁ * r₂ ≤ (1650 / 1000 : ℝ) * (331 / 1000 : ℝ) := by
    nlinarith only [he1_lo, he1_hi, hr2_lo, hr2_hi]
  have hk2x_lo : (1508 / 1000 : ℝ) ≤ k₂x := by
    nlinarith only [hp2x_lo, hp2x_hi, hp2y_lo, her2_lo, her2_hi, hk2x_def]
  have hk2x_hi : k₂x ≤ (1516 / 1000 : ℝ) := by
    nlinarith only [hp2x_lo, hp2x_hi, hp2y_hi, her2_lo, her2_hi, hk2x_def]
  have hk2y_lo : -(431 / 1000 : ℝ) ≤ k₂y := by
    nlinarith only [hp2x_hi, hp2y_lo, hp2y_hi, her2_lo, her2_hi, hk2y_def]
  have hk2y_hi : k₂y ≤ -(421 / 1000 : ℝ) := by
    nlinarith only [hp2x_lo, hp2y_lo, hp2y_hi, her2_lo, her2_hi, hk2y_def]
  have hp3y_lo : (569 / 1000 : ℝ) ≤ p₃y := by linarith only [hp3y_def, hk2y_lo]
  have hp3y_hi : p₃y ≤ (579 / 1000 : ℝ) := by linarith only [hp3y_def, hk2y_hi]
  have hr3_lo : (1597 / 1000 : ℝ) ≤ r₃ := by
    nlinarith only [hk2x_lo, hk2x_hi, hp3y_lo, hp3y_hi, hr3_def]
  have hr3_hi : r₃ ≤ (1634 / 1000 : ℝ) := by
    nlinarith only [hk2x_lo, hk2x_hi, hp3y_lo, hp3y_hi, hr3_def]
  have her3_lo : (2718 / 1000 : ℝ) * (1597 / 1000 : ℝ) ≤ e₂ * r₃ := by
    nlinarith only [he2_lo, he2_hi, hr3_lo, hr3_hi]
  have her3_hi : e₂ * r₃ ≤ (2719 / 1000 : ℝ) * (1634 / 1000 : ℝ) := by
    nlinarith only [he2_lo, he2_hi, hr3_lo, hr3_hi]
  have hk3x_lo : (7683 / 1000 : ℝ) ≤ k₃x := by
    nlinarith only [hk2x_lo, hk2x_hi, hp3y_lo, her3_lo, her3_hi, hk3x_def]
  have hxout_lo : (2400 / 1000 : ℝ) ≤ (1 / 6 : ℝ) * (1 + 2 * k₁x + 2 * k₂x + k₃x) := by
    linarith only [hk1x_lo, hk2x_lo, hk3x_lo]
  nlinarith only [hxout_lo, hrad,
    sq_nonneg (1 + (1 / 6 : ℝ) * (0 + 2 * k₁y + 2 * k₂y + k₃y))]

/-- **Section 6 Benchmark (`b₁(t) = 1 + t^2`, `b₂(t) = exp t`, `x₀ = (0, 1)`)**:
1. Magnus 2, Magnus 4, and RKMK4 stay on the unit circle `x^2 + y^2 = 1` for EVERY `h : ℝ` and
   EVERY step `k : ℕ`.
2. Explicit Euler escapes the unit circle on the very first step (`x₁.1^2 + x₁.2^2 = 1 + h^2 > 1`)
   for EVERY `h ≠ 0`.
3. Classical 4-stage RK4 escapes the unit circle on the very first step (`x₁ ∉ {x^2 + y^2 = 1}`)
   at `h = 1`. -/
theorem badRung_benchmark_unit_circle_contrast :
    let b₁ : ℝ → ℝ := fun t ↦ 1 + t ^ 2
    let b₁' : ℝ → ℝ := fun t ↦ 2 * t
    let b₁'' : ℝ → ℝ := fun _ ↦ 2
    let b₂ : ℝ → ℝ := Real.exp
    let A := badRungDiagMatrix b₁ b₂
    let A' := badRungDiagMatrix b₁' b₂
    let A'' := badRungDiagMatrix b₁'' b₂
    (∀ (h : ℝ) (k : ℕ),
      badRungLieGroupRollout (NumericalAnalysis.magnus2Gen A) 0 h (0, 1) k ∈
        badRungStratumCircle ∧
      badRungLieGroupRollout (NumericalAnalysis.magnus4Gen A A' A'') 0 h (0, 1) k ∈
        badRungStratumCircle ∧
      badRungLieGroupRollout
        (NumericalAnalysis.classicalRK4Tableau.rkmkExplicitInc 3 A) 0 h (0, 1) k ∈
        badRungStratumCircle) ∧
    (∀ h : ℝ, h ≠ 0 →
      (badRungExplicitEulerStep b₁ b₂ 0 h (0, 1)).1 ^ 2 +
        (badRungExplicitEulerStep b₁ b₂ 0 h (0, 1)).2 ^ 2 = 1 + h ^ 2 ∧
      badRungExplicitEulerStep b₁ b₂ 0 h (0, 1) ∉ badRungStratumCircle) ∧
    badRungClassicalRK4Step b₁ b₂ 0 1 (0, 1) ∉ badRungStratumCircle := by
  intro b₁ b₁' b₁'' b₂ A A' A''
  have h01 : (0, 1) ∈ badRungStratumCircle := by simp [badRungStratumCircle]
  refine ⟨fun h k ↦ ?_, fun h hh ↦ ?_, badRung_benchmark_rk4_one_not_circle⟩
  · have hall := badRung_geometric_integrators_preserve_strata b₁ b₁' b₁'' b₂ b₂ b₂ 0 h (0, 1) k
    exact ⟨(hall _ (Or.inl rfl)).2.1 h01,
      (hall _ (Or.inr (Or.inl rfl))).2.1 h01,
      (hall _ (Or.inr (Or.inr rfl))).2.1 h01⟩
  · have hrad : (badRungExplicitEulerStep b₁ b₂ 0 h (0, 1)).1 ^ 2 +
        (badRungExplicitEulerStep b₁ b₂ 0 h (0, 1)).2 ^ 2 = 1 + h ^ 2 := by
      simp [badRungExplicitEulerStep, badRungField_apply, b₁, b₂]
      ring
    refine ⟨hrad, fun hmem ↦ ?_⟩
    have h1 : (badRungExplicitEulerStep b₁ b₂ 0 h (0, 1)).1 ^ 2 +
        (badRungExplicitEulerStep b₁ b₂ 0 h (0, 1)).2 ^ 2 = 1 := hmem
    have hh2 : h ^ 2 = 0 := by linarith
    exact hh (sq_eq_zero_iff.mp hh2)

end NonlinearPlanarSection6

end Papers.arxiv_2308_00820

end
