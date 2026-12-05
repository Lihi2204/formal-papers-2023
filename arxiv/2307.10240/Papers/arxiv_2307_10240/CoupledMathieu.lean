module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Thurnher, George Haller, Shobhit
   Jain, "Nonautonomous Spectral Submanifolds for Model Reduction of Nonlinear Mechanical
   Systems under Parametric Resonance", arXiv:2307.10240v1, https://arxiv.org/abs/2307.10240.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2307_10240.FirstOrderSetup
public import Papers.arxiv_2307_10240.MultiIndex
public import Papers.arxiv_2307_10240.SecondOrderAutonomous
public import Papers.arxiv_2307_10240.SecondOrderNonautonomous

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scalar and Coupled Two-Degree-of-Freedom Nonlinear Mathieu Systems

Formalizes Section V.B.1 of Thomas Thurnher, George Haller, and
Shobhit Jain, *Nonautonomous Spectral Submanifolds for Model Reduction of Nonlinear Mechanical
Systems under Parametric Resonance* (`arXiv:2307.10240v1`), under standard Lean axioms.

## Main declarations

* `scalarMathieuResidual`, `scalarMathieuParam`, `scalarMathieu_iff_firstOrder`.
* `coupledMathieuM`, `coupledMathieuC`, `coupledMathieuK`, `coupledMathieuQ`, `coupledMathieuForce`,
  `coupledMathieuParam`, `coupledMathieu_zero_equilibrium`, `coupledMathieu_symmetric_eigenmode`,
  `coupledMathieu_antisymmetric_eigenmode`.
* `coupledMathieuForceSeries`, `coupledMathieuParamSeries`, `coupledMathieuMasterDisp`,
  `coupledMathieuCubicRed`, `coupledMathieu_antisym_master_all`,
  `coupledMathieu_benchmark_ssm_instantiation`.

## Source correspondence

* `\label{sec:ExamplesSD_Mathieu}`, `\label{eq:MathieuEquation}`: `scalarMathieuResidual`,
  `scalarMathieuParam`, `scalarMathieu_iff_firstOrder`.
* `\label{eq:ndMathieu}`: `coupledMathieuM`, `coupledMathieuC`, `coupledMathieuK`,
  `coupledMathieuQ`, `coupledMathieuForce`, `coupledMathieuParam`,
  `coupledMathieu_zero_equilibrium`, `coupledMathieu_symmetric_eigenmode`,
  `coupledMathieu_antisymmetric_eigenmode`, `coupledMathieuForceSeries`,
  `coupledMathieuParamSeries`, `coupledMathieuMasterDisp`, `coupledMathieuCubicRed`,
  `coupledMathieu_antisym_master_all`, `coupledMathieu_benchmark_ssm_instantiation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_10240

open scoped BigOperators
open Matrix MvPowerSeries

/-- Left-hand side residual `m * ddy + c * dy + omega₀ ^ 2 * (1 + eps * cos(Omega * t)) * y`. -/
noncomputable def scalarMathieuResidual (m c omega₀ eps Omega y dy ddy t : ℝ) : ℝ :=
  m * ddy + c * dy + omega₀ ^ 2 * (1 + eps * Real.cos (Omega * t)) * y

theorem scalarMathieuResidual_def (m c omega₀ eps Omega y dy ddy t : ℝ) :
    scalarMathieuResidual m c omega₀ eps Omega y dy ddy t =
      m * ddy + c * dy + omega₀ ^ 2 * (1 + eps * Real.cos (Omega * t)) * y := rfl

/-- Pure parametric 1-DOF excitation `(phi, q, dq) ↦ ![-omega₀ ^ 2 * cos(phi 0) * q 0]`. -/
noncomputable def scalarMathieuParam (omega₀ : ℝ) (phi : Fin 1 → ℝ) (q : Fin 1 → ℝ) :
    (Fin 1 → ℝ) → Fin 1 → ℝ := fun _ ↦ ![-omega₀ ^ 2 * Real.cos (phi 0) * q 0]

theorem scalarMathieuParam_def (omega₀ : ℝ) (phi : Fin 1 → ℝ) (q dq : Fin 1 → ℝ) :
    scalarMathieuParam omega₀ phi q dq = ![-omega₀ ^ 2 * Real.cos (phi 0) * q 0] := rfl

@[simp] theorem scalarMathieuParam_zero (omega₀ : ℝ) (phi : Fin 1 → ℝ) (q dq : Fin 1 → ℝ) :
    scalarMathieuParam omega₀ phi q dq 0 = -omega₀ ^ 2 * Real.cos (phi 0) * q 0 := rfl

/-- For `m ≠ 0`, the scalar Mathieu ODE is equivalent to the `n = 1` first-order system. -/
theorem scalarMathieu_iff_firstOrder {m : ℝ} (hm : m ≠ 0) (c omega₀ eps Omega t : ℝ)
    {y dy : ℝ → ℝ} {dy_dot ddy : ℝ} (hy : HasDerivAt y dy_dot t) (hdy : HasDerivAt dy ddy t) :
    (dy_dot = dy t ∧ scalarMathieuResidual m c omega₀ eps Omega (y t) (dy t) ddy t = 0) ↔
      ∃ dz : Fin 1 ⊕ Fin 1 → ℝ, HasDerivAt (fun τ ↦ Sum.elim ![y τ] ![dy τ]) dz t ∧
        firstOrderMatrixB (Matrix.of ![![m]]) (Matrix.of ![![c]]) *ᵥ dz =
          firstOrderMatrixA (Matrix.of ![![m]]) (Matrix.of ![![omega₀ ^ 2]]) *ᵥ
              Sum.elim ![y t] ![dy t] + firstOrderNonlinearity 0 (Sum.elim ![y t] ![dy t]) +
            eps • firstOrderExcitation (totalExcitation 0 (scalarMathieuParam omega₀))
              (t • ![Omega]) (Sum.elim ![y t] ![dy t]) := by
  have hM : IsUnit (Matrix.of ![![m]]).det := by rw [det_fin_one]; exact hm.isUnit
  have hyv : HasDerivAt (fun τ ↦ (![y τ] : Fin 1 → ℝ)) ![dy_dot] t :=
    hasDerivAt_pi.mpr fun i ↦ by fin_cases i; simpa using hy
  have hdyv : HasDerivAt (fun τ ↦ (![dy τ] : Fin 1 → ℝ)) ![ddy] t :=
    hasDerivAt_pi.mpr fun i ↦ by fin_cases i; simpa using hdy
  rw [secondOrder_ode_iff_firstOrder (Matrix.of ![![c]]) (Matrix.of ![![omega₀ ^ 2]]) hM 0
    (totalExcitation 0 (scalarMathieuParam omega₀)) ![Omega] eps t hyv hdyv]
  refine and_congr ⟨fun h ↦ by simp [h], fun h ↦ congr_fun h 0⟩ ?_
  simp only [scalarMathieuResidual_def, funext_iff, Fin.forall_fin_one, mulVec, dotProduct,
    Fin.sum_univ_one, of_apply, cons_val_zero, Pi.add_apply, Pi.zero_apply, Pi.smul_apply,
    totalExcitation_apply, zero_add, scalarMathieuParam_zero, smul_eq_mul, mul_comm t Omega]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Diagonal mass matrix `![![m₁, 0], ![0, m₂]]` of the coupled 2-DOF Mathieu system. -/
def coupledMathieuM {R : Type*} [Zero R] (m₁ m₂ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![m₁, 0], ![0, m₂]]

theorem coupledMathieuM_def {R : Type*} [Zero R] (m₁ m₂ : R) :
    coupledMathieuM m₁ m₂ = Matrix.of ![![m₁, 0], ![0, m₂]] := rfl

/-- Viscous damping matrix `![![2 * c, -c], ![-c, 2 * c]]` of the coupled 2-DOF Mathieu system. -/
def coupledMathieuC {R : Type*} [Ring R] (c : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![2 * c, -c], ![-c, 2 * c]]

theorem coupledMathieuC_def {R : Type*} [Ring R] (c : R) :
    coupledMathieuC c = Matrix.of ![![2 * c, -c], ![-c, 2 * c]] := rfl

/-- Linear stiffness matrix `![![2 * k, -k], ![-k, 2 * k]]` of the coupled 2-DOF Mathieu system. -/
def coupledMathieuK {R : Type*} [Ring R] (k : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![2 * k, -k], ![-k, 2 * k]]

theorem coupledMathieuK_def {R : Type*} [Ring R] (k : R) :
    coupledMathieuK k = Matrix.of ![![2 * k, -k], ![-k, 2 * k]] := rfl

/-- Parametric coupling matrix `![![k, -k], ![-k, k]]` of the coupled 2-DOF Mathieu system. -/
def coupledMathieuQ {R : Type*} [Ring R] (k : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![k, -k], ![-k, k]]

theorem coupledMathieuQ_def {R : Type*} [Ring R] (k : R) :
    coupledMathieuQ k = Matrix.of ![![k, -k], ![-k, k]] := rfl

/-- Cubic spring nonlinearity `![kappa * (-y₀³ - (y₀ - y₁)³), kappa * (-y₁³ + (y₀ - y₁)³)]`. -/
def coupledMathieuForce {R : Type*} [Ring R] (kappa : R) (y : Fin 2 → R) : Fin 2 → R :=
  ![kappa * (-(y 0 ^ 3) - (y 0 - y 1) ^ 3), kappa * (-(y 1 ^ 3) + (y 0 - y 1) ^ 3)]

theorem coupledMathieuForce_def {R : Type*} [Ring R] (kappa : R) (y : Fin 2 → R) :
    coupledMathieuForce kappa y =
      ![kappa * (-(y 0 ^ 3) - (y 0 - y 1) ^ 3), kappa * (-(y 1 ^ 3) + (y 0 - y 1) ^ 3)] := rfl

@[simp] theorem coupledMathieuForce_zero_coord {R : Type*} [Ring R] (kappa : R) (y : Fin 2 → R) :
    coupledMathieuForce kappa y 0 = kappa * (-(y 0 ^ 3) - (y 0 - y 1) ^ 3) := rfl

@[simp] theorem coupledMathieuForce_one_coord {R : Type*} [Ring R] (kappa : R) (y : Fin 2 → R) :
    coupledMathieuForce kappa y 1 = kappa * (-(y 1 ^ 3) + (y 0 - y 1) ^ 3) := rfl

/-- Odd cubic symmetry `coupledMathieuForce kappa (-y) = -coupledMathieuForce kappa y`. -/
@[simp] theorem coupledMathieuForce_neg {R : Type*} [CommRing R] (kappa : R) (y : Fin 2 → R) :
    coupledMathieuForce kappa (-y) = -coupledMathieuForce kappa y := by
  ext i; fin_cases i <;> simp [coupledMathieuForce_def] <;> ring

@[simp] theorem coupledMathieuForce_zero {R : Type*} [CommRing R] (kappa : R) :
    coupledMathieuForce kappa (0 : Fin 2 → R) = 0 := by ext i; fin_cases i <;> simp

/-- Pure parametric excitation `(phi, y, dy) ↦ -cos(phi 0) • (coupledMathieuQ k *ᵥ y)`. -/
noncomputable def coupledMathieuParam (k : ℝ) (phi : Fin 1 → ℝ) (y : Fin 2 → ℝ) :
    (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ ↦ -Real.cos (phi 0) • (coupledMathieuQ k *ᵥ y)

theorem coupledMathieuParam_def (k : ℝ) (phi : Fin 1 → ℝ) (y dy : Fin 2 → ℝ) :
    coupledMathieuParam k phi y dy = -Real.cos (phi 0) • (coupledMathieuQ k *ᵥ y) := rfl

/-- Pure parametric zero equilibrium of the coupled 2-DOF Mathieu system for all `eps` and `phi`. -/
theorem coupledMathieu_zero_equilibrium (m₁ m₂ c k kappa eps : ℝ) (phi : Fin 1 → ℝ) :
    firstOrderMatrixB (coupledMathieuM m₁ m₂) (coupledMathieuC c) *ᵥ 0 =
      firstOrderMatrixA (coupledMathieuM m₁ m₂) (coupledMathieuK k) *ᵥ 0 +
        firstOrderNonlinearity (fun y _ ↦ coupledMathieuForce kappa y) 0 +
        eps • firstOrderExcitation (totalExcitation 0 (coupledMathieuParam k)) phi 0 :=
  firstOrder_zero_equilibrium_of_pureParametric (coupledMathieuM m₁ m₂) (coupledMathieuC c)
    (coupledMathieuK k) (fun y _ ↦ coupledMathieuForce kappa y) (coupledMathieuParam k)
    (coupledMathieuForce_zero kappa) (fun _ ↦ by simp [coupledMathieuParam_def]) eps phi

/-- For `m₁ = m₂ = 1`, `![1, 1]` solves `quadraticPencil = 0` iff `lam ^ 2 + c * lam + k = 0`. -/
theorem coupledMathieu_symmetric_eigenmode {R : Type*} [CommRing R] (c k lam : R) :
    quadraticPencil (coupledMathieuM 1 1) (coupledMathieuC c) (coupledMathieuK k)
      lam *ᵥ ![1, 1] = 0 ↔ lam ^ 2 + c * lam + k = 0 := by
  have hval : quadraticPencil (coupledMathieuM 1 1) (coupledMathieuC c) (coupledMathieuK k) lam *ᵥ
      ![1, 1] = ![lam ^ 2 + c * lam + k, lam ^ 2 + c * lam + k] := by
    ext i; fin_cases i <;> simp [coupledMathieuM_def, coupledMathieuC_def, coupledMathieuK_def,
      mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [hval, funext_iff, Fin.forall_fin_two]; simp

/-- For `m₁ = m₂ = 1`, `![1, -1]` solves `quadraticPencil = 0` iff
`lam ^ 2 + 3 * c * lam + 3 * k = 0`. -/
theorem coupledMathieu_antisymmetric_eigenmode {R : Type*} [CommRing R] (c k lam : R) :
    quadraticPencil (coupledMathieuM 1 1) (coupledMathieuC c) (coupledMathieuK k)
      lam *ᵥ ![1, -1] = 0 ↔ lam ^ 2 + 3 * c * lam + 3 * k = 0 := by
  have hval : quadraticPencil (coupledMathieuM 1 1) (coupledMathieuC c) (coupledMathieuK k) lam *ᵥ
      ![1, -1] = ![lam ^ 2 + 3 * c * lam + 3 * k, -(lam ^ 2 + 3 * c * lam + 3 * k)] := by
    ext i; fin_cases i <;> simp [coupledMathieuM_def, coupledMathieuC_def, coupledMathieuK_def,
      mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [hval, funext_iff, Fin.forall_fin_two]
  simp only [cons_val_zero, cons_val_one, Pi.zero_apply, neg_eq_zero, and_self]

/-- Formal multivariate power series of `coupledMathieuForce kappa` on `Fin 2 ⊕ Fin 2`. -/
noncomputable def coupledMathieuForceSeries (kappa : ℂ) :
    Fin 2 → MvPowerSeries (Fin 2 ⊕ Fin 2) ℂ :=
  let y₀ : MvPowerSeries (Fin 2 ⊕ Fin 2) ℂ := MvPowerSeries.X (Sum.inl 0)
  let y₁ : MvPowerSeries (Fin 2 ⊕ Fin 2) ℂ := MvPowerSeries.X (Sum.inl 1)
  ![MvPowerSeries.C kappa * (-(y₀ ^ 3) - (y₀ - y₁) ^ 3),
    MvPowerSeries.C kappa * (-(y₁ ^ 3) + (y₀ - y₁) ^ 3)]

theorem coupledMathieuForceSeries_def (kappa : ℂ) : coupledMathieuForceSeries kappa =
    let y₀ : MvPowerSeries (Fin 2 ⊕ Fin 2) ℂ := MvPowerSeries.X (Sum.inl 0)
    let y₁ : MvPowerSeries (Fin 2 ⊕ Fin 2) ℂ := MvPowerSeries.X (Sum.inl 1)
    ![MvPowerSeries.C kappa * (-(y₀ ^ 3) - (y₀ - y₁) ^ 3),
      MvPowerSeries.C kappa * (-(y₁ ^ 3) + (y₀ - y₁) ^ 3)] := rfl

/-- Formal multivariate power series of coupling-spring harmonic excitation `c_p • Q *ᵥ y`. -/
noncomputable def coupledMathieuParamSeries (c_p : ℂ) :
    Fin 2 → MvPowerSeries (Fin 2 ⊕ Fin 2) ℂ :=
  ![MvPowerSeries.C c_p * (MvPowerSeries.X (Sum.inl 0) - MvPowerSeries.X (Sum.inl 1)),
    MvPowerSeries.C c_p * (-MvPowerSeries.X (Sum.inl 0) + MvPowerSeries.X (Sum.inl 1))]

theorem coupledMathieuParamSeries_def (c_p : ℂ) : coupledMathieuParamSeries c_p =
    ![MvPowerSeries.C c_p * (MvPowerSeries.X (Sum.inl 0) - MvPowerSeries.X (Sum.inl 1)),
      MvPowerSeries.C c_p * (-MvPowerSeries.X (Sum.inl 0) + MvPowerSeries.X (Sum.inl 1))] := rfl

/-- Linear displacement SSM parametrization along the out-of-phase master mode `![1, -1]`. -/
noncomputable def coupledMathieuMasterDisp : Fin 2 → MvPowerSeries (Fin 2) ℂ :=
  fun i ↦ MvPowerSeries.C ((![1, -1] : Fin 2 → ℂ) i) * (MvPowerSeries.X 0 + MvPowerSeries.X 1)

theorem coupledMathieuMasterDisp_def : coupledMathieuMasterDisp =
    fun i ↦ MvPowerSeries.C ((![1, -1] : Fin 2 → ℂ) i) * (MvPowerSeries.X 0 + MvPowerSeries.X 1) :=
  rfl

/-- Autonomous cubic normal-form reduced vector field series with `(2, 1)` coefficient `r₂₁`. -/
noncomputable def coupledMathieuCubicRed (lam : Fin 2 → ℂ) (r₂₁ : ℂ) :
    Fin 2 → MvPowerSeries (Fin 2) ℂ :=
  ![MvPowerSeries.C (lam 0) * MvPowerSeries.X 0 +
      MvPowerSeries.C r₂₁ * MvPowerSeries.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1,
    MvPowerSeries.C (lam 1) * MvPowerSeries.X 1]

theorem coupledMathieuCubicRed_def (lam : Fin 2 → ℂ) (r₂₁ : ℂ) : coupledMathieuCubicRed lam r₂₁ =
    ![MvPowerSeries.C (lam 0) * MvPowerSeries.X 0 +
        MvPowerSeries.C r₂₁ * MvPowerSeries.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1,
      MvPowerSeries.C (lam 1) * MvPowerSeries.X 1] := rfl

/-- Multi-index coefficients of the first component of `coupledMathieuCubicRed`. -/
theorem coeff_coupledMathieuCubicRed_zero (lam : Fin 2 → ℂ) (r₂₁ : ℂ) (m : Fin 2 →₀ ℕ) :
    coeff m (coupledMathieuCubicRed lam r₂₁ 0) = (if m = Finsupp.single 0 1 then lam 0 else 0) +
      if m = Finsupp.single 0 2 + Finsupp.single 1 1 then r₂₁ else 0 := by
  simp [coupledMathieuCubicRed_def, coeff_X, coeff_monomial]

/-- Multi-index coefficients of the second component of `coupledMathieuCubicRed`. -/
theorem coeff_coupledMathieuCubicRed_one (lam : Fin 2 → ℂ) (r₂₁ : ℂ) (m : Fin 2 →₀ ℕ) :
    coeff m (coupledMathieuCubicRed lam r₂₁ 1) = if m = Finsupp.single 1 1 then lam 1 else 0 := by
  simp [coupledMathieuCubicRed_def, coeff_X]

private lemma coeff_X_pow_three_eq_zero {σ : Type*} (a : MvPowerSeries σ ℂ)
    (ha : ∀ d : σ →₀ ℕ, d.degree ≠ 1 → coeff d a = 0) {d : σ →₀ ℕ} (hd : d.degree ≠ 3) :
    coeff d (a * a * a) = 0 := by
  classical
  rw [coeff_mul]; refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  have hpq_deg : pq.1.degree + pq.2.degree = d.degree := by
    simpa [map_add] using congr_arg Finsupp.degree (Finset.mem_antidiagonal.mp hpq)
  by_cases h2 : pq.2.degree = 1
  · rw [coeff_mul, Finset.sum_eq_zero fun rs hrs ↦ ?_, zero_mul]
    have hrs_deg : rs.1.degree + rs.2.degree = pq.1.degree := by
      simpa [map_add] using congr_arg Finsupp.degree (Finset.mem_antidiagonal.mp hrs)
    by_cases hr1 : rs.1.degree = 1 <;> [simp [ha rs.2 (by omega)]; simp [ha rs.1 hr1]]
  · simp [ha pq.2 h2]

/-- Every multi-index of total degree `≠ 3` has zero coefficient in `coupledMathieuForceSeries`. -/
theorem coeff_coupledMathieuForceSeries_of_degree_ne_three (kappa : ℂ) (i : Fin 2)
    {ab : (Fin 2 ⊕ Fin 2) →₀ ℕ} (hab : ab.degree ≠ 3) :
    coeff ab (coupledMathieuForceSeries kappa i) = 0 := by
  let y₀ : MvPowerSeries (Fin 2 ⊕ Fin 2) ℂ := MvPowerSeries.X (Sum.inl 0)
  let y₁ : MvPowerSeries (Fin 2 ⊕ Fin 2) ℂ := MvPowerSeries.X (Sum.inl 1)
  have hy (l : Fin 2) (d : (Fin 2 ⊕ Fin 2) →₀ ℕ) (hd : d.degree ≠ 1) :
      coeff d (MvPowerSeries.X (Sum.inl l) : MvPowerSeries (Fin 2 ⊕ Fin 2) ℂ) = 0 := by
    rw [coeff_X, ite_eq_right_iff]; rintro rfl; simp at hd
  have hc₀ : coeff ab (y₀ ^ 3) = 0 := by
    rw [show y₀ ^ 3 = y₀ * y₀ * y₀ by ring]; exact coeff_X_pow_three_eq_zero y₀ (hy 0) hab
  have hc₁ : coeff ab (y₁ ^ 3) = 0 := by
    rw [show y₁ ^ 3 = y₁ * y₁ * y₁ by ring]; exact coeff_X_pow_three_eq_zero y₁ (hy 1) hab
  have hdiff (d : (Fin 2 ⊕ Fin 2) →₀ ℕ) (hd : d.degree ≠ 1) : coeff d (y₀ - y₁) = 0 := by
    simp [y₀, y₁, hy 0 d hd, hy 1 d hd]
  have hcd : coeff ab ((y₀ - y₁) ^ 3) = 0 := by
    rw [show (y₀ - y₁) ^ 3 = (y₀ - y₁) * (y₀ - y₁) * (y₀ - y₁) by ring]
    exact coeff_X_pow_three_eq_zero (y₀ - y₁) hdiff hab
  fin_cases i <;> simp [coupledMathieuForceSeries_def, y₀, y₁, hc₀, hc₁, hcd]

private lemma coeff_two_one_add_X_cubed :
    coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1)
      ((MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ) ^ 3) = 3 := by
  let m₂₁ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  have hmon (a b : ℕ) : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℂ) ^ a *
      (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ) ^ b =
      MvPowerSeries.monomial (Finsupp.single 0 a + Finsupp.single 1 b) (1 : ℂ) := by
    rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, mul_one]
  have hexp : (MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ) ^ 3 =
      MvPowerSeries.X 0 ^ 3 * MvPowerSeries.X 1 ^ 0 +
      MvPowerSeries.C 3 * (MvPowerSeries.X 0 ^ 2 * MvPowerSeries.X 1 ^ 1) +
      MvPowerSeries.C 3 * (MvPowerSeries.X 0 ^ 1 * MvPowerSeries.X 1 ^ 2) +
      MvPowerSeries.X 0 ^ 0 * MvPowerSeries.X 1 ^ 3 := by simp only [map_ofNat]; ring
  change coeff m₂₁ ((MvPowerSeries.X 0 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℂ) ^ 3) = 3
  rw [hexp, hmon 3 0, hmon 2 1, hmon 1 2, hmon 0 3]
  simp only [map_add, coeff_C_mul, coeff_monomial]
  have hne (a b : ℕ) (ha : a ≠ 2) : m₂₁ ≠ Finsupp.single 0 a + Finsupp.single 1 b := fun h ↦ by
    have := congr_arg (· 0) h; simp [m₂₁, ha.symm] at this
  have h0 : m₂₁ = Finsupp.single 0 2 + Finsupp.single 1 1 := rfl
  simp only [hne 3 0 (by decide), hne 1 2 (by decide), hne 0 3 (by decide), ← h0, ↓reduceIte]; ring

private lemma subst_coupledMathieuForceSeries_antisym (kappa : ℂ)
    {dw : Fin 2 → MvPowerSeries (Fin 2) ℂ}
    (ha : HasSubst (Sum.elim coupledMathieuMasterDisp dw)) (i : Fin 2) :
    coeff (Finsupp.single 0 2 + Finsupp.single 1 1)
      (MvPowerSeries.subst (Sum.elim coupledMathieuMasterDisp dw)
        (coupledMathieuForceSeries kappa i)) = (-27 * kappa) * (![1, -1] : Fin 2 → ℂ) i := by
  let P : MvPowerSeries (Fin 2) ℂ := MvPowerSeries.X 0 + MvPowerSeries.X 1
  have hC (c : ℂ) : substAlgHom (R := ℂ) ha (MvPowerSeries.C c) = MvPowerSeries.C c := by
    rw [substAlgHom_apply, subst_C]
  have hX (l : Fin 2) : substAlgHom (R := ℂ) ha (MvPowerSeries.X (Sum.inl l)) =
      coupledMathieuMasterDisp l := by rw [substAlgHom_apply, subst_X ha]; rfl
  have hsub : substAlgHom (R := ℂ) ha (coupledMathieuForceSeries kappa i) =
      MvPowerSeries.C ((-9 * kappa) * (![1, -1] : Fin 2 → ℂ) i) * P ^ 3 := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, coupledMathieuForceSeries_def,
      cons_val_zero, cons_val_one, map_mul, map_sub, map_add, map_neg, map_pow, map_one,
      map_ofNat] <;> rw [hC, hX 0, hX 1] <;>
      simp only [coupledMathieuMasterDisp_def, P, cons_val_zero, cons_val_one, map_one, map_neg] <;>
      ring
  rw [← substAlgHom_apply (R := ℂ) ha, hsub, coeff_C_mul, coeff_two_one_add_X_cubed]; ring

private lemma subst_paramCoupling_antisym (c_p : ℂ) {dw : Fin 2 → MvPowerSeries (Fin 2) ℂ}
    (ha : HasSubst (Sum.elim coupledMathieuMasterDisp dw)) (i : Fin 2) :
    coeff (Finsupp.single 1 1)
      (MvPowerSeries.subst (Sum.elim coupledMathieuMasterDisp dw)
        (coupledMathieuParamSeries c_p i)) = (2 * c_p) * (![1, -1] : Fin 2 → ℂ) i := by
  let P : MvPowerSeries (Fin 2) ℂ := MvPowerSeries.X 0 + MvPowerSeries.X 1
  have hC (c : ℂ) : substAlgHom (R := ℂ) ha (MvPowerSeries.C c) = MvPowerSeries.C c := by
    rw [substAlgHom_apply, subst_C]
  have hX (l : Fin 2) : substAlgHom (R := ℂ) ha (MvPowerSeries.X (Sum.inl l)) =
      coupledMathieuMasterDisp l := by rw [substAlgHom_apply, subst_X ha]; rfl
  have hsub : substAlgHom (R := ℂ) ha (coupledMathieuParamSeries c_p i) =
      MvPowerSeries.C ((2 * c_p) * (![1, -1] : Fin 2 → ℂ) i) * P := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, coupledMathieuParamSeries_def,
      cons_val_zero, cons_val_one, map_mul, map_sub, map_add, map_neg, map_one, map_ofNat] <;>
      rw [hC, hX 0, hX 1] <;>
      simp only [coupledMathieuMasterDisp_def, P, cons_val_zero, cons_val_one, map_one, map_neg] <;>
      ring
  rw [← substAlgHom_apply (R := ℂ) ha, hsub, coeff_C_mul, show coeff (Finsupp.single 1 1) P = 1 by
    simp [P, coeff_X, Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)]]; ring

/-- Closed-form autonomous and resonant parametric second-order SSM solution along the out-of-phase
master mode `![1, -1]` of the equal-mass (`m₁ = m₂ = 1`) coupled 2-DOF Mathieu system. -/
theorem coupledMathieu_antisym_master_all {c k ω : ℝ} (hω : ω ≠ 0)
    (hroot : (-(3 * (c : ℂ)) / 2 + Complex.I * (ω : ℂ)) ^ 2 +
      3 * (c : ℂ) * (-(3 * (c : ℂ)) / 2 + Complex.I * (ω : ℂ)) + 3 * (k : ℂ) = 0)
    (Omega : Fin 1 → ℝ) (kappa_vec : Fin 1 → ℤ) (kappa c_p : ℂ)
    (hres : shiftedSpectralSum ![-(3 * (c : ℂ)) / 2 + Complex.I * (ω : ℂ),
        star (-(3 * (c : ℂ)) / 2 + Complex.I * (ω : ℂ))] Omega (Finsupp.single 1 1) kappa_vec =
      -(3 * (c : ℂ)) / 2 + Complex.I * (ω : ℂ)) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := coupledMathieuM 1 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := coupledMathieuC (c : ℂ)
    let K_mat : Matrix (Fin 2) (Fin 2) ℂ := coupledMathieuK (k : ℂ)
    let lam₀ : ℂ := -(3 * (c : ℂ)) / 2 + Complex.I * (ω : ℂ)
    let lam : Fin 2 → ℂ := ![lam₀, star lam₀]; let v₀ : Fin 2 → ℂ := ![1, -1]
    let a_norm : ℂ := Complex.I / (4 * (ω : ℂ))
    let theta : Fin 2 → Fin 2 → ℂ := ![a_norm • v₀, star a_norm • v₀]
    let r₂₁ : ℂ := (27 * kappa) / (-(3 * (c : ℂ)) + 2 * Complex.I * (ω : ℂ))
    let s_val : ℂ := -(c_p * Complex.I) / (ω : ℂ)
    let w := coupledMathieuMasterDisp; let R := coupledMathieuCubicRed lam r₂₁
    let dw : Fin 2 → MvPowerSeries (Fin 2) ℂ := fun i ↦ formalDirDeriv w R i
    let f_ps := coupledMathieuForceSeries kappa; let g_k := coupledMathieuParamSeries c_p
    let S_k : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![MvPowerSeries.C s_val * MvPowerSeries.X 1, 0]
    let dx_k : Fin 2 → MvPowerSeries (Fin 2) ℂ := fun i ↦ formalDirDeriv w S_k i
    IsUnit M.det ∧ M.map star = M ∧ C.map star = C ∧ K_mat.map star = K_mat ∧
      (∀ j, quadraticPencil M C K_mat (lam j) *ᵥ v₀ = 0) ∧
      (∀ j, vecMul (star (theta j)) (quadraticPencil M C K_mat (lam j)) = 0) ∧
      (∀ i j, dotProduct (star (leftModalLift (theta i) (lam i)))
        (firstOrderMatrixB M C *ᵥ rightModalLift v₀ (lam j)) = if i = j then 1 else 0) ∧
      (∀ i, constantCoeff (w i) = 0 ∧ constantCoeff (dw i) = 0) ∧ (∀ j, constantCoeff (R j) = 0) ∧
      (∀ j, (fun i ↦ coeff (Finsupp.single j 1) (w i)) = v₀) ∧
      (∀ j, (fun i ↦ coeff (Finsupp.single j 1) (dw i)) = lam j • v₀) ∧
      (∀ j i, coeff (Finsupp.single i 1) (R j) = if j = i then lam j else 0) ∧
      (∀ j, secondOrderAutBlockInvarianceAt M C K_mat f_ps w dw R (Finsupp.single j 1)) ∧
      (∀ m : Fin 2 →₀ ℕ, m.degree = 2 →
        (∀ i, coeff m (w i) = 0 ∧ coeff m (dw i) = 0) ∧ (∀ j, coeff m (R j) = 0) ∧
          secondOrderAutBlockInvarianceAt M C K_mat f_ps w dw R m) ∧
      secondOrderAutBlockInvarianceAt M C K_mat f_ps w dw R
        (Finsupp.single 0 2 + Finsupp.single 1 1) ∧
      secondOrderNonautBlockInvarianceAt M C K_mat f_ps g_k w dw R 0 dx_k S_k Omega 0 kappa_vec ∧
      secondOrderNonautBlockInvarianceAt M C K_mat f_ps g_k w dw R 0 dx_k S_k Omega
        (Finsupp.single 1 1) kappa_vec := by
  intro M C K_mat lam₀ lam v₀ a_norm theta r₂₁ s_val w R dw f_ps g_k S_k dx_k
  let m₂₁ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  let phi : Fin 2 → Fin 2 → ℂ := fun _ ↦ v₀
  have hω_c : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hM : IsUnit M.det := by simp [M, coupledMathieuM_def, det_fin_two]
  have hrealM : M.map star = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, coupledMathieuM_def]
  have hrealC : C.map star = C := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, coupledMathieuC_def, map_ofNat]
  have hrealK : K_mat.map star = K_mat := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K_mat, coupledMathieuK_def, map_ofNat]
  have hqR₀ : quadraticPencil M C K_mat (lam 0) *ᵥ v₀ = 0 :=
    (coupledMathieu_antisymmetric_eigenmode (c : ℂ) (k : ℂ) lam₀).mpr hroot
  have hstar_v₀ : star v₀ = v₀ := by ext r; fin_cases r <;> simp [v₀]
  have hqR (j : Fin 2) : quadraticPencil M C K_mat (lam j) *ᵥ v₀ = 0 := by
    fin_cases j <;> [exact hqR₀;
      simpa [lam, hstar_v₀] using quadratic_rightEigenvalue_conj hrealM hrealC hrealK hqR₀]
  have hqL (j : Fin 2) : vecMul (star (theta j)) (quadraticPencil M C K_mat (lam j)) = 0 := by
    have htr (z : ℂ) : (quadraticPencil M C K_mat z)ᵀ = quadraticPencil M C K_mat z := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [M, C, K_mat, coupledMathieuM_def, coupledMathieuC_def, coupledMathieuK_def]
    rw [← mulVec_transpose, htr]; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      [rw [show star (theta 0) = star a_norm • v₀ by simp [theta, star_smul, hstar_v₀],
         mulVec_smul, hqR 0, smul_zero];
       rw [show star (theta 1) = a_norm • v₀ by simp [theta, star_smul, hstar_v₀],
         mulVec_smul, hqR 1, smul_zero]]
  have hstar_lam₀ : star lam₀ = -(3 * (c : ℂ)) / 2 - Complex.I * (ω : ℂ) := by simp [lam₀]; ring
  have hnorm (i j : Fin 2) : dotProduct (star (leftModalLift (theta i) (lam i)))
      (firstOrderMatrixB M C *ᵥ rightModalLift v₀ (lam j)) = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte]
    · rw [dotProduct_firstOrderMatrixB_modalLift, show star (theta 0) = (-Complex.I /
        (4 * (ω : ℂ))) • v₀ by simp [theta, a_norm, star_smul, hstar_v₀]]
      simp only [M, C, coupledMathieuM_def, coupledMathieuC_def, v₀, lam, lam₀, cons_val_zero,
        mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val_one, Pi.smul_apply, smul_eq_mul]
      field_simp [hω_c, Complex.I_ne_zero]; ring_nf; simp only [Complex.I_sq]; ring
    · refine biorthogonal_of_ne_eigenvalue
        ((leftEigenvalue_firstOrder_iff_quadratic M C K_mat (theta 0) (lam 0)).mpr (hqL 0))
        ((rightEigenvalue_firstOrder_iff_quadratic M C K_mat v₀ (lam 1)).mpr (hqR 1)) fun h ↦ hω ?_
      have := congr_arg Complex.im h; simp [lam, lam₀] at this; linarith
    · refine biorthogonal_of_ne_eigenvalue
        ((leftEigenvalue_firstOrder_iff_quadratic M C K_mat (theta 1) (lam 1)).mpr (hqL 1))
        ((rightEigenvalue_firstOrder_iff_quadratic M C K_mat v₀ (lam 0)).mpr (hqR 0)) fun h ↦ hω ?_
      have := congr_arg Complex.im h; simp [lam, lam₀] at this; linarith
    · rw [dotProduct_firstOrderMatrixB_modalLift, show star (theta 1) = a_norm • v₀ by
        simp [theta, star_smul, hstar_v₀]]
      simp only [M, C, coupledMathieuM_def, coupledMathieuC_def, v₀, lam, a_norm, hstar_lam₀,
        cons_val_one, cons_val_zero, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
        Pi.smul_apply, smul_eq_mul]
      field_simp [hω_c, Complex.I_ne_zero]; ring_nf; simp only [Complex.I_sq]; ring
  have hf3 (i : Fin 2) (ab : (Fin 2 ⊕ Fin 2) →₀ ℕ) (hab : ab.degree ≠ 3) : coeff ab (f_ps i) = 0 :=
    coeff_coupledMathieuForceSeries_of_degree_ne_three kappa i hab
  have hw0 (i : Fin 2) : constantCoeff (w i) = 0 := by simp [w, coupledMathieuMasterDisp_def]
  have hR0 (j : Fin 2) : constantCoeff (R j) = 0 := by
    have h0_ne (l : Fin 2) : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single l 1 := fun h ↦ by
      have := congr_arg (· l) h; simp at this
    have hm0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 + Finsupp.single 1 1 := fun h ↦ by
      have := congr_arg (· 0) h; simp at this
    fin_cases j <;> simp [R, ← coeff_zero_eq_constantCoeff, coeff_coupledMathieuCubicRed_zero,
      coeff_coupledMathieuCubicRed_one, h0_ne, hm0]
  have hw1 (j : Fin 2) : (fun i ↦ coeff (Finsupp.single j 1) (w i)) = phi j := by
    ext i; fin_cases j <;> simp [w, coupledMathieuMasterDisp_def, phi, v₀, coeff_X,
      Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)]
  have hR1 (j i : Fin 2) : coeff (Finsupp.single i 1) (R j) = if j = i then lam j else 0 := by
    have hne (l : Fin 2) : Finsupp.single l 1 ≠ Finsupp.single 0 2 + Finsupp.single 1 1 := fun h ↦
      by have := congr_arg Finsupp.degree h; simp [map_add] at this
    fin_cases j <;> fin_cases i <;> simp [R, coeff_coupledMathieuCubicRed_zero,
      coeff_coupledMathieuCubicRed_one, hne, Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)]
  have hdw0 (i : Fin 2) : constantCoeff (dw i) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, show dw i = formalDirDeriv w R i from rfl,
      coeff_formalDirDeriv_nonaut_left w R phi i (fun j ↦ congr_fun (hw1 j) i) 0]; simp [hR0]
  have hW0 (i : Fin 2) : constantCoeff (w i) = 0 ∧ constantCoeff (dw i) = 0 := ⟨hw0 i, hdw0 i⟩
  have hw0_sum (idx : Fin 2 ⊕ Fin 2) : constantCoeff (Sum.elim w dw idx) = 0 := by
    rcases idx with l | l <;> simp [hw0, hdw0]
  have hdw1 (j : Fin 2) : (fun i ↦ coeff (Finsupp.single j 1) (dw i)) = lam j • phi j := by
    ext i; rw [show dw i = formalDirDeriv w R i from rfl,
      coeff_formalDirDeriv_nonaut_left w R phi i (fun k ↦ congr_fun (hw1 k) i) (Finsupp.single j 1)]
    have hrem : (∑ l : Fin 2, ∑ uk ∈ (Finset.antidiagonal (Finsupp.single j 1 + Finsupp.single l 1)
        ).filter (fun uk ↦ uk.2.degree < (Finsupp.single j 1).degree),
        coeff uk.1 (w i) * (uk.1 l : ℂ) * coeff uk.2 (R l)) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun uk huk ↦ by
        have hk0 : uk.2 = 0 := (Finsupp.degree_eq_zero_iff _).mp
          (by have := (Finset.mem_filter.mp huk).2; simp at this; omega)
        simpa [hk0] using Or.inr (hR0 l)
    rw [hrem, add_zero]; simp [hR1, mul_comm]
  have hlead : ∀ j, secondOrderAutBlockInvarianceAt M C K_mat f_ps w dw R (Finsupp.single j 1) :=
    (secondOrderAutBlockInvarianceAt_leading_modal_iff C K_mat phi lam hM hW0 hR0
      (fun i ab hab ↦ hf3 i ab (by omega)) hw1 hR1).mpr fun j ↦ ⟨hdw1 j, hqR j⟩
  have hw_deg_ge2 (m : Fin 2 →₀ ℕ) (hm : 2 ≤ m.degree) (i : Fin 2) : coeff m (w i) = 0 := by
    have h0 : m ≠ Finsupp.single 0 1 := fun h ↦ by subst h; simp at hm
    have h1 : m ≠ Finsupp.single 1 1 := fun h ↦ by subst h; simp at hm
    simp [w, coupledMathieuMasterDisp_def, coeff_X, h0, h1]
  have hV_eq0 (m : Fin 2 →₀ ℕ) (hm : m.degree ≤ 3) : secondOrderAutV w R m = 0 := by
    ext i; rw [secondOrderAutV_apply]; refine Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun uk huk ↦ ?_
    have hlt := (Finset.mem_filter.mp huk).2; simp [hw_deg_ge2 uk.1 (by omega) i]
  have hquad (m : Fin 2 →₀ ℕ) (hm : m.degree = 2) :
      (∀ i, coeff m (w i) = 0 ∧ coeff m (dw i) = 0) ∧ (∀ j, coeff m (R j) = 0) ∧
        secondOrderAutBlockInvarianceAt M C K_mat f_ps w dw R m := by
    have hwm : ∀ i, coeff m (w i) = 0 := hw_deg_ge2 m (by omega)
    have hRm (j : Fin 2) : coeff m (R j) = 0 := by
      have hm1 (l : Fin 2) : m ≠ Finsupp.single l 1 := fun h ↦ by subst h; simp at hm
      have hm3 : m ≠ Finsupp.single 0 2 + Finsupp.single 1 1 := fun h ↦ by
        subst h; simp [map_add] at hm
      fin_cases j <;> simp [R, coeff_coupledMathieuCubicRed_zero, coeff_coupledMathieuCubicRed_one,
        hm1, hm3]
    have hdwm_vec : (fun i ↦ coeff m (dw i)) = 0 := by
      rw [show (fun i ↦ coeff m (dw i)) = fun i ↦ coeff m (formalDirDeriv w R i) from rfl,
        formalDirDeriv_displacement_eq_relation_aut w R phi lam hR0 hw1 hR1 (by omega),
        hV_eq0 m (by omega)]; ext i; simp [hwm, hRm]
    have hY0 : secondOrderAutY M C f_ps w dw R m = 0 := by
      rw [secondOrderAutY_def, hV_eq0 m (by omega), mulVec_zero, add_zero]
      have hconv : (∑ j : Fin 2, ∑ uk ∈ (Finset.antidiagonal (m + Finsupp.single j 1)).filter
          (fun uk ↦ 1 < uk.1.degree ∧ uk.1.degree < m.degree),
          (((uk.1 : Fin 2 →₀ ℕ) j : ℂ) * coeff uk.2 (R j)) • (M *ᵥ fun i ↦ coeff uk.1 (dw i))) =
          0 := Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun uk huk ↦ by
            have := (Finset.mem_filter.mp huk).2; omega
      have hforce : (fun i ↦ ∑ᶠ ab, coeff ab (f_ps i) * vecCompCoeff (Sum.elim w dw) ab m) = 0 :=
        funext fun i ↦ finsum_eq_zero_of_forall_eq_zero fun ab ↦ by
          by_cases hab3 : ab.degree = 3 <;>
            [rw [vecCompCoeff_eq_zero_of_degree_lt hw0_sum (by omega), mul_zero];
             rw [hf3 i ab hab3, zero_mul]]
      rw [hconv, hforce, add_zero]
    refine ⟨fun i ↦ ⟨hwm i, congr_fun hdwm_vec i⟩, hRm,
      (secondOrderAutBlockInvarianceAt_iff C K_mat f_ps w dw R phi lam hM hW0 hR0 hw1 hdw1 hR1
        (by omega)).mpr ⟨?_, ?_⟩⟩
    · rw [show (fun i ↦ coeff m (w i)) = 0 from funext hwm,
        show (fun j ↦ coeff m (R j)) = 0 from funext hRm, secondOrderAutRHS_def,
        hV_eq0 m (by omega), hY0]; simp
    · rw [hdwm_vec, show (fun i ↦ coeff m (w i)) = 0 from funext hwm, hV_eq0 m (by omega)]
      simp [hRm]
  have hm₂₁_deg : m₂₁.degree = 3 := by simp [m₂₁, map_add]
  have hcub : secondOrderAutBlockInvarianceAt M C K_mat f_ps w dw R m₂₁ := by
    rw [secondOrderAutBlockInvarianceAt_iff C K_mat f_ps w dw R phi lam hM hW0 hR0 hw1 hdw1 hR1
      (by omega)]
    have hwm : (fun i ↦ coeff m₂₁ (w i)) = 0 := funext (hw_deg_ge2 m₂₁ (by omega))
    have hRm : (fun j ↦ coeff m₂₁ (R j)) = ![r₂₁, 0] := by
      have hm1 (l : Fin 2) : m₂₁ ≠ Finsupp.single l 1 := fun h ↦ by
        have := congr_arg Finsupp.degree h; simp [hm₂₁_deg] at this
      have hm0 : m₂₁ = Finsupp.single 0 2 + Finsupp.single 1 1 := rfl
      ext j; fin_cases j <;> simp [R, coeff_coupledMathieuCubicRed_zero,
        coeff_coupledMathieuCubicRed_one, hm1, ← hm0]
    refine ⟨?_, formalDirDeriv_displacement_eq_relation_aut w R phi lam hR0 hw1 hR1 (by omega)⟩
    have hY_cub : secondOrderAutY M C f_ps w dw R m₂₁ = (-27 * kappa) • v₀ := by
      rw [secondOrderAutY_def, hV_eq0 m₂₁ (by omega), mulVec_zero, add_zero]
      have hconv0 : (∑ j : Fin 2, ∑ uk ∈ (Finset.antidiagonal (m₂₁ + Finsupp.single j 1)).filter
          (fun uk ↦ 1 < uk.1.degree ∧ uk.1.degree < m₂₁.degree),
          (((uk.1 : Fin 2 →₀ ℕ) j : ℂ) * coeff uk.2 (R j)) • (M *ᵥ fun i ↦ coeff uk.1 (dw i))) =
          0 := Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun uk huk ↦ by
            have hlt := (Finset.mem_filter.mp huk).2
            have hdw_uk : (fun i ↦ coeff uk.1 (dw i)) = 0 :=
              funext fun i ↦ ((hquad uk.1 (by omega)).1 i).2
            simp [hdw_uk]
      rw [hconv0, zero_add]; ext i
      rw [← coeff_subst_eq_finsum_vecCompCoeff hw0_sum (f_ps i) m₂₁,
        subst_coupledMathieuForceSeries_antisym kappa (hasSubst_of_constantCoeff_zero hw0_sum) i]
      rfl
    have hden : -(3 * (c : ℂ)) + 2 * Complex.I * (ω : ℂ) ≠ 0 := fun h ↦ hω (by
      have := congr_arg Complex.im h; simp at this; linarith)
    have hspec : spectralSum lam m₂₁ + lam 0 = -(6 * (c : ℂ)) + 2 * Complex.I * (ω : ℂ) := by
      rw [show m₂₁ = Finsupp.single 0 2 + Finsupp.single 1 (2 - 1) from rfl,
        spectralSum_conjugatePair_nearResonance (by simp [lam]) (by decide)]
      simp [lam, lam₀]; ring
    rw [hwm, hRm, mulVec_zero, secondOrderAutMatrixD_mulVec, Fin.sum_univ_two, cons_val_zero,
      cons_val_one, cons_val_zero, zero_smul, add_zero, secondOrderAutRHS_def,
      hV_eq0 m₂₁ (by omega), mulVec_zero, smul_zero, zero_sub, hY_cub, ← neg_smul, hspec]
    ext i; dsimp only [M, C, phi, v₀, r₂₁]; fin_cases i <;>
      simp [coupledMathieuM_def, coupledMathieuC_def] <;> field_simp [hden] <;> ring
  have hg0 (i : Fin 2) : constantCoeff (g_k i) = 0 := by
    dsimp only [g_k]; fin_cases i <;> simp [coupledMathieuParamSeries_def]
  have hS0 (j : Fin 2) : constantCoeff (S_k j) = 0 := by
    have h0_ne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
      have := congr_arg (· 1) h; simp at this
    fin_cases j <;> [simp [S_k, ← coeff_zero_eq_constantCoeff, coeff_X, h0_ne]; simp [S_k]]
  have hdx0 (i : Fin 2) : constantCoeff (dx_k i) = 0 := by
    rw [← coeff_zero_eq_constantCoeff, show dx_k i = formalDirDeriv w S_k i from rfl,
      coeff_formalDirDeriv_nonaut_left w S_k phi i (fun j ↦ congr_fun (hw1 j) i) 0]; simp [hS0]
  have hnonaut0 : secondOrderNonautBlockInvarianceAt M C K_mat f_ps g_k w dw R 0 dx_k S_k Omega
      0 kappa_vec := by
    rw [secondOrderNonautBlockInvarianceAt_zero_iff C K_mat f_ps g_k w dw R 0 dx_k S_k phi lam Omega
      kappa_vec hM hW0 hR0 (fun i ab hab ↦ hf3 i ab (by omega)) hw1 hdw1 hR1,
      show (fun i ↦ constantCoeff ((0 : Fin 2 → MvPowerSeries (Fin 2) ℂ) i)) = 0 from rfl,
      show (fun j ↦ constantCoeff (S_k j)) = 0 from funext hS0,
      show (fun i ↦ constantCoeff (dx_k i)) = 0 from funext hdx0,
      show (fun i ↦ constantCoeff (g_k i)) = 0 from funext hg0]; simp [hS0]
  have hnonaut_e₂ : secondOrderNonautBlockInvarianceAt M C K_mat f_ps g_k w dw R 0 dx_k S_k Omega
      (Finsupp.single 1 1) kappa_vec := by
    let e₂ : Fin 2 →₀ ℕ := Finsupp.single 1 1
    rw [secondOrderNonautBlockInvarianceAt_iff C K_mat f_ps g_k w dw R 0 dx_k S_k phi lam Omega e₂
      kappa_vec hM hW0 hR0 hw1 hdw1 hR1]
    have hV0 : secondOrderNonautV w R 0 S_k e₂ = 0 := by
      ext i; rw [secondOrderNonautV_apply]; refine Finset.sum_eq_zero fun j _ ↦
        Finset.sum_eq_zero fun uk huk ↦ ?_
      have hk0 : uk.2 = 0 := (Finsupp.degree_eq_zero_iff _).mp
        (by have := (Finset.mem_filter.mp huk).2; simp [e₂] at this; omega)
      simp [hk0, hS0 j]
    have hVdw0 : secondOrderNonautV dw R dx_k S_k e₂ = 0 := by
      ext i; rw [secondOrderNonautV_apply]; refine Finset.sum_eq_zero fun j _ ↦
        Finset.sum_eq_zero fun uk huk ↦ ?_
      have hk0 : uk.2 = 0 := (Finsupp.degree_eq_zero_iff _).mp
        (by have := (Finset.mem_filter.mp huk).2; simp [e₂] at this; omega)
      simp [hk0, hS0 j, hdx0 i]
    refine ⟨?_, ?_⟩
    · have hY_e₂ : secondOrderNonautY M C f_ps g_k w dw R 0 dx_k S_k e₂ = (-(2 * c_p)) • v₀ := by
        rw [secondOrderNonautY_def, hVdw0, hV0, mulVec_zero, mulVec_zero, add_zero, zero_add]
        have hf0 : (fun i ↦ ∑ᶠ ab, coeff ab (f_ps i) * ∑ idx, (ab idx : ℂ) *
            ∑ uh ∈ Finset.antidiagonal e₂, vecCompCoeff (Sum.elim w dw) (ab - Finsupp.single idx 1)
              uh.2 * coeff uh.1 (Sum.elim (0 : Fin 2 → MvPowerSeries (Fin 2) ℂ) dx_k idx)) = 0 :=
          funext fun i ↦ finsum_eq_zero_of_forall_eq_zero fun ab ↦ by
            by_cases hab3 : ab.degree = 3
            · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun idx _ ↦ ?_)
              by_cases h0 : ab idx = 0; · simp [h0]
              · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun uh huh ↦ ?_)
                have hle : Finsupp.single idx 1 ≤ ab := fun l ↦ by
                  by_cases hl : l = idx <;> [subst hl; skip] <;> simp_all [Nat.one_le_iff_ne_zero]
                have hdeg_ab : (ab - Finsupp.single idx 1).degree = 2 := by
                  have := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle)
                  simp [map_add, hab3] at this; omega
                have huh_deg : uh.1.degree + uh.2.degree = 1 := by
                  simpa [map_add, e₂] using
                    congr_arg Finsupp.degree (Finset.mem_antidiagonal.mp huh)
                rw [vecCompCoeff_eq_zero_of_degree_lt hw0_sum (by omega), zero_mul]
            · rw [hf3 i ab hab3, zero_mul]
        rw [hf0, zero_sub]; ext i
        rw [Pi.neg_apply, ← coeff_subst_eq_finsum_vecCompCoeff hw0_sum (g_k i) e₂,
          subst_paramCoupling_antisym c_p (hasSubst_of_constantCoeff_zero hw0_sum) i]; simp [v₀]
      have hSe₂ : (fun j ↦ coeff e₂ (S_k j)) = ![s_val, 0] := by
        ext j; fin_cases j <;> simp [S_k, e₂, coeff_X]
      rw [show (fun i ↦ coeff e₂ ((0 : Fin 2 → MvPowerSeries (Fin 2) ℂ) i)) = 0 from rfl,
        mulVec_zero, hSe₂, secondOrderNonautMatrixD_mulVec, Fin.sum_univ_two, cons_val_zero,
        cons_val_one, cons_val_zero, zero_smul, add_zero, secondOrderNonautRHS_def, hV0,
        mulVec_zero, smul_zero, zero_sub, hY_e₂, neg_smul, neg_neg, show shiftedSpectralSum lam
          Omega e₂ kappa_vec = lam 0 from hres]
      ext i; dsimp only [M, C, phi, v₀, lam, lam₀, s_val]; fin_cases i <;>
        simp [coupledMathieuM_def, coupledMathieuC_def] <;> field_simp [hω_c] <;>
        ring_nf <;> simp only [Complex.I_sq] <;> ring
    · have hrel := nonaut_vel_dirDeriv_eq_relation w R 0 S_k phi lam Omega e₂ kappa_vec hR0 hw1 hR1
      have hf0 (i : Fin 2) : formalDirDeriv (0 : Fin 2 → MvPowerSeries (Fin 2) ℂ) R i = 0 := by
        simp [formalDirDeriv_def]
      simpa [dx_k, hV0, hf0] using hrel
  exact ⟨hM, hrealM, hrealC, hrealK, hqR, hqL, hnorm, hW0, hR0, hw1, hdw1, hR1, hlead, hquad, hcub,
    hnonaut0, hnonaut_e₂⟩

/-- Instantiation of the autonomous and non-autonomous second-order SSM equations on the benchmark
2-DOF (`N = 4` phase-space) coupled Mathieu system at `m₁ = m₂ = 1`, `k = 1`, `c = 1 / 20`, and
`kappa = 1 / 10`. -/
theorem coupledMathieu_benchmark_ssm_instantiation :
    let M : Matrix (Fin 2) (Fin 2) ℂ := coupledMathieuM 1 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := coupledMathieuC (1 / 20 : ℂ)
    let K_mat : Matrix (Fin 2) (Fin 2) ℂ := coupledMathieuK 1
    let s₁ : ℝ := Real.sqrt (1 - (1 / 40 : ℝ) ^ 2); let s₂ : ℝ := Real.sqrt (3 - (3 / 40 : ℝ) ^ 2)
    let lam₁ : ℂ := -(1 / 40 : ℂ) + Complex.I * (s₁ : ℂ)
    let lam₂ : ℂ := -(3 / 40 : ℂ) + Complex.I * (s₂ : ℂ)
    let lam : Fin 2 → ℂ := ![lam₂, star lam₂]; let v₀ : Fin 2 → ℂ := ![1, -1]
    let phi : Fin 2 → Fin 2 → ℂ := fun _ ↦ v₀; let a_norm : ℂ := Complex.I / (4 * (s₂ : ℂ))
    let theta : Fin 2 → Fin 2 → ℂ := ![a_norm • v₀, star a_norm • v₀]
    let kappa : ℂ := 1 / 10; let f_ps := coupledMathieuForceSeries kappa
    let m₂₁ : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
    let r₂₁ : ℂ := (27 * kappa) / (-(3 / 20 : ℂ) + 2 * Complex.I * (s₂ : ℂ))
    let w := coupledMathieuMasterDisp; let R := coupledMathieuCubicRed lam r₂₁
    let dw : Fin 2 → MvPowerSeries (Fin 2) ℂ := fun i ↦ formalDirDeriv w R i
    let g₁ := coupledMathieuParamSeries (-(1 / 2 : ℂ)); let Omega : Fin 1 → ℝ := ![2 * s₂]
    let s_param : ℂ := Complex.I / (2 * (s₂ : ℂ))
    let S₁ : Fin 2 → MvPowerSeries (Fin 2) ℂ := ![MvPowerSeries.C s_param * MvPowerSeries.X 1, 0]
    let dx₁ : Fin 2 → MvPowerSeries (Fin 2) ℂ := fun i ↦ formalDirDeriv w S₁ i
    IsUnit M.det ∧ lam₁.re < 0 ∧ 0 < lam₁.im ∧ lam₂.re < 0 ∧ 0 < lam₂.im ∧
      quadraticPencil M C K_mat lam₁ *ᵥ ![1, 1] = 0 ∧
      (∀ j, quadraticPencil M C K_mat (lam j) *ᵥ phi j = 0) ∧
      (∀ j, vecMul (star (theta j)) (quadraticPencil M C K_mat (lam j)) = 0) ∧
      (∀ i j, dotProduct (star (leftModalLift (theta i) (lam i)))
        (firstOrderMatrixB M C *ᵥ rightModalLift (phi j) (lam j)) = if i = j then 1 else 0) ∧
      (∀ j, secondOrderAutBlockInvarianceAt M C K_mat f_ps w dw R (Finsupp.single j 1)) ∧
      (∀ m : Fin 2 →₀ ℕ, m.degree = 2 →
        (∀ i, coeff m (w i) = 0 ∧ coeff m (dw i) = 0) ∧ (∀ j, coeff m (R j) = 0) ∧
          secondOrderAutBlockInvarianceAt M C K_mat f_ps w dw R m) ∧
      r₂₁ ≠ 0 ∧ secondOrderAutBlockInvarianceAt M C K_mat f_ps w dw R m₂₁ ∧
      shiftedSpectralSum lam Omega (Finsupp.single 1 1) ![1] = lam 0 ∧ s_param ≠ 0 ∧
      secondOrderNonautBlockInvarianceAt M C K_mat f_ps g₁ w dw R 0 dx₁ S₁ Omega 0 ![1] ∧
      secondOrderNonautBlockInvarianceAt M C K_mat f_ps g₁ w dw R 0 dx₁ S₁ Omega
        (Finsupp.single 1 1) ![1] := by
  intro M C K_mat s₁ s₂ lam₁ lam₂ lam v₀ phi a_norm theta kappa f_ps m₂₁ r₂₁ w R dw g₁ Omega
    s_param S₁ dx₁
  have hs₁_pos : 0 < s₁ := Real.sqrt_pos.mpr (by norm_num)
  have hs₂_pos : 0 < s₂ := Real.sqrt_pos.mpr (by norm_num)
  have hs₂_ne : (s₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs₂_pos.ne'
  have hs₁_sq : (s₁ : ℂ) ^ 2 = 1 - (1 / 40 : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs₂_sq : (s₂ : ℂ) ^ 2 = 3 - (3 / 40 : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hlam₁_root : lam₁ ^ 2 + (1 / 20 : ℂ) * lam₁ + 1 = 0 := by
    dsimp [lam₁]; linear_combination -hs₁_sq + (s₁ : ℂ) ^ 2 * Complex.I_sq
  have hres_param : shiftedSpectralSum lam Omega (Finsupp.single 1 1) ![1] = lam 0 :=
    (shiftedSpectralSum_principalParametricResonance (by simp [lam]) Omega).2.2.mpr
      (by simp [Omega, lam, lam₂])
  have hlam₂_eq : -(3 * ((1 / 20 : ℝ) : ℂ)) / 2 + Complex.I * (s₂ : ℂ) = lam₂ := by
    push_cast; dsimp [lam₂]; ring
  have hall := coupledMathieu_antisym_master_all (c := 1 / 20) (k := 1) (ω := s₂) hs₂_pos.ne'
    (by push_cast; linear_combination -hs₂_sq + (s₂ : ℂ) ^ 2 * Complex.I_sq) Omega ![1] kappa
    (-(1 / 2 : ℂ)) (by rw [hlam₂_eq]; exact hres_param)
  dsimp only at hall
  rw [show ((1 / 20 : ℝ) : ℂ) = 1 / 20 by norm_num, show ((1 : ℝ) : ℂ) = 1 by norm_num,
    show -(3 * (1 / 20 : ℂ)) / 2 = -(3 / 40 : ℂ) by norm_num,
    show -(3 * (1 / 20 : ℂ)) = -(3 / 20 : ℂ) by norm_num,
    show -(-(1 / 2 : ℂ) * Complex.I) / (s₂ : ℂ) = s_param by dsimp [s_param]; ring] at hall
  rcases hall with ⟨hM, _, _, _, hqR, hqL, hnorm, _, _, _, _, _, hlead, hquad, hcub, hnonaut0,
    hnonaut1⟩
  have hden_ne : -(3 / 20 : ℂ) + 2 * Complex.I * (s₂ : ℂ) ≠ 0 := fun h ↦ by
    have him := congr_arg Complex.im h; simp at him; linarith
  exact ⟨hM, by simp [lam₁], by simpa [lam₁] using hs₁_pos, by simp [lam₂],
    by simpa [lam₂] using hs₂_pos,
    (coupledMathieu_symmetric_eigenmode (1 / 20 : ℂ) 1 lam₁).mpr hlam₁_root,
    hqR, hqL, hnorm, hlead, hquad, div_ne_zero (by norm_num [kappa]) hden_ne, hcub, hres_param,
    div_ne_zero Complex.I_ne_zero (mul_ne_zero (by norm_num) hs₂_ne), hnonaut0, hnonaut1⟩

end Papers.arxiv_2307_10240
