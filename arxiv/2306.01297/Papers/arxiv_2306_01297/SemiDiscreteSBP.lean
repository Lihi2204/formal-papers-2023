module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nordström, "Nonlinear Boundary
   Conditions for Initial Boundary Value Problems with Applications in Computational Fluid
   Dynamics", arXiv:2306.01297, https://arxiv.org/abs/2306.01297, DOI:
   https://doi.org/10.1016/j.jcp.2023.112685. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01297.NonlinearBoundaryTheory
public import PaperLib.NumericalAnalysis.SummationByParts.Operator
public import PaperLib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Semi-Discrete Summation-by-Parts Nonlinear Stability

Formalizes Section 5 (`numerics`) of Jan Nordström, "Nonlinear Boundary Conditions for Initial
Boundary Value Problems with Applications in Computational Fluid Dynamics" (`arXiv:2306.01297v2`,
`BC_CFD_NEW_VISC_V10.tex`):

1. **System SBP and Kronecker block injection**: discrete energy norm `‖U‖_{P ⊗ P_Ω}^2`,
   block-diagonal nodal matrix injection `blockDiagInject` commuting with `I_n ⊗ P_Ω`, nodal
   boundary restriction `IsNodalRestriction` (bridging to `NumericalAnalysis.SummationByParts`),
   and the multi-component SBP identity (`multi_sbp_identity`). For nonlinear state-dependent fluxes
   `A_i(U)`, decomposing `E (A_i(U) U)` into nodal boundary flux matrices `A_i((E U)_b) (E U)_b`
   makes explicit the nodal restriction property `IsNodalRestriction E`.
2. **Kronecker lifting operator**: `discreteDCMat = (I_n ⊗ Eᵀ) P_ermᵀ (P_∂Ω ⊗ I_n)` built on
   `Matrix.kroneckerComm`, lifting operator `discreteLiftingOp`, and the exact discrete pairing
   identity (`discrete_lifting_pairing_identity`).
3. **Semi-discrete energy rate and nonlinear stability**: `SolvesSemiDiscreteScheme`, the
   semi-discrete energy rate identity (`semiDiscrete_energy_rate_identity`), homogeneous and
   strong inhomogeneous nonlinear stability (`semiDiscrete_nonlinear_stable`,
   `semiDiscrete_strongly_nonlinear_stable`, matching Proposition 5.1 and Eq. (5.11)), and a
   concrete 2-node trapezoidal FSBP non-vacuity witness (`trapezoidalAdvectionSemiDiscreteWitness`).
4. **1D scalar SBP-SAT eigenvalue localization (Subsection 2.3)**: operator reduction from the
   weakly-enforced scheme (`scalar1D_sbp_sat_operator_eq`, Eqs. 2.14–2.15), boundary identity
   `Q + Qᵀ + 2E = diag(1, 0, ..., 0, 1)`, conjugate-transpose energy identity (Eqs. 2.16–2.17),
   nonnegativity of `Re(λ)` for every complex eigenvalue `λ` of `P⁻¹((Q + E)A + A(Q + E))`
   (`scalar1D_sbp_sat_eigenvalue_re_nonneg`, `scalar1D_sbp_sat_hasEigenvalue_re_nonneg`), and a
   complex eigenvector witness (`trapezoidalScalar1DEigenvalueWitness`).

## Source correspondence

* `arXiv:2306.01297v2` (`BC_CFD_NEW_VISC_V10.tex`): Subsection 2.3 (`numerics_il`,
  Eqs. (2.14)–(2.17)), Section 5 (`numerics`), Proposition 5.1 (`lemma:Matrixrelation_discrete`),
  and Eq. (5.11) (`1Dprimalstab_strong_disc`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01297

open Filter Matrix MeasureTheory NumericalAnalysis.SummationByParts Set Topology
open scoped Interval Kronecker

private lemma inv_diagonal_eq {m : ℕ} {w : Fin m → ℝ} (hw : ∀ j, w j ≠ 0) :
    (Matrix.diagonal w)⁻¹ = Matrix.diagonal (fun j ↦ (w j)⁻¹) :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases h : i = j
    · subst h; simp [mul_inv_cancel₀ (hw i)]
    · simp [h]

private lemma diagonal_mul_inv_diagonal {m : ℕ} {w : Fin m → ℝ} (hw : ∀ j, w j ≠ 0) :
    Matrix.diagonal w * (Matrix.diagonal w)⁻¹ = 1 := by
  rw [inv_diagonal_eq hw, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases h : i = j
  · subst h; simp [mul_inv_cancel₀ (hw i)]
  · simp [h]

private lemma inv_diagonal_mul_diagonal {m : ℕ} {w : Fin m → ℝ} (hw : ∀ j, w j ≠ 0) :
    (Matrix.diagonal w)⁻¹ * Matrix.diagonal w = 1 := by
  rw [inv_diagonal_eq hw, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases h : i = j
  · subst h; simp [inv_mul_cancel₀ (hw i)]
  · simp [h]

private lemma dotProduct_mulVec_comm_left {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (v : β → ℝ) (u : α → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_comm, mul_left_comm]

private lemma kronecker_one_one (n M : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ) = 1 := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hab : a = b <;> by_cases hij : i = j <;> simp [hab, hij]

/-! ### 1. Discrete Norm, Nodal Block Injection, and Vector SBP Identity -/

section DiscreteSBP

/-- Discrete system energy norm squared `U(t)ᵀ (P ⊗ P_Ω) U(t)` with `P_Ω = diag(wΩ)`. -/
@[expose] def discreteEnergyNormSq {n M : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (wΩ : Fin M → ℝ)
    (U : ℝ → Fin n × Fin M → ℝ) (t : ℝ) : ℝ :=
  U t ⬝ᵥ ((P ⊗ₖ Matrix.diagonal wΩ) *ᵥ U t)

theorem discreteEnergyNormSq_def {n M : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (wΩ : Fin M → ℝ)
    (U : ℝ → Fin n × Fin M → ℝ) (t : ℝ) :
    discreteEnergyNormSq P wΩ U t = U t ⬝ᵥ ((P ⊗ₖ Matrix.diagonal wΩ) *ᵥ U t) := rfl

/-- Nodal `n`-vector extraction `(a ↦ u (a, m))` at volume grid node `m : Fin M`. -/
@[expose] def nodalState {n M : ℕ} (u : Fin n × Fin M → ℝ) (m : Fin M) : Fin n → ℝ :=
  fun a ↦ u (a, m)

@[simp, grind =]
theorem nodalState_apply {n M : ℕ} (u : Fin n × Fin M → ℝ) (m : Fin M) (a : Fin n) :
    nodalState u m a = u (a, m) := rfl

/-- Boundary `n`-vector extraction `((I_n ⊗ E) u)_b` at boundary node `b : Fin N`. -/
@[expose] def boundaryNodeExtract {n M N : ℕ} (E : Matrix (Fin N) (Fin M) ℝ)
    (u : Fin n × Fin M → ℝ) (b : Fin N) : Fin n → ℝ :=
  fun a ↦ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ E) *ᵥ u) (a, b)

@[simp, grind =]
theorem boundaryNodeExtract_apply {n M N : ℕ} (E : Matrix (Fin N) (Fin M) ℝ)
    (u : Fin n × Fin M → ℝ) (b : Fin N) (a : Fin n) :
    boundaryNodeExtract E u b a = (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ E) *ᵥ u) (a, b) := rfl

/-- Block-diagonal nodal matrix injection into `(Fin n × Fin M) × (Fin n × Fin M)` placing
entry `M_m(a, b)` at `((a, m), (b, m))`. -/
@[expose] def blockDiagInject {n M : ℕ} (A : Fin M → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n × Fin M) (Fin n × Fin M) ℝ :=
  Matrix.of fun p q ↦ if p.2 = q.2 then A p.2 p.1 q.1 else 0

theorem blockDiagInject_def {n M : ℕ} (A : Fin M → Matrix (Fin n) (Fin n) ℝ) :
    blockDiagInject A = Matrix.of fun p q ↦ if p.2 = q.2 then A p.2 p.1 q.1 else 0 := rfl

@[simp, grind =]
theorem blockDiagInject_apply {n M : ℕ} (A : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (p q : Fin n × Fin M) :
    blockDiagInject A p q = if p.2 = q.2 then A p.2 p.1 q.1 else 0 := rfl

/-- Action of `blockDiagInject A` on `u` applies `A m` to `nodalState u m` at each node `m`. -/
theorem blockDiagInject_mulVec {n M : ℕ} (A : Fin M → Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n × Fin M → ℝ) (a : Fin n) (m : Fin M) :
    (blockDiagInject A *ᵥ u) (a, m) = (A m *ᵥ nodalState u m) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagInject_apply,
    nodalState_apply]
  trans ∑ b : Fin n, A m a b * u (b, m)
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  · rfl

/-- Transpose of `blockDiagInject A` is `blockDiagInject (fun m ↦ (A m)ᵀ)`. -/
theorem blockDiagInject_transpose {n M : ℕ} (A : Fin M → Matrix (Fin n) (Fin n) ℝ) :
    (blockDiagInject A)ᵀ = blockDiagInject (fun m ↦ (A m)ᵀ) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.transpose_apply, blockDiagInject_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Commutativity `(I_n ⊗ P_Ω) * blockDiagInject A = blockDiagInject A * (I_n ⊗ P_Ω)` with
diagonal volume quadrature `P_Ω = diag(wΩ)`. -/
theorem blockDiagInject_comm_kronecker_diagonal {n M : ℕ} (wΩ : Fin M → ℝ)
    (A : Fin M → Matrix (Fin n) (Fin n) ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) * blockDiagInject A =
      blockDiagInject A * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.diagonal_apply, blockDiagInject_apply]
  by_cases hij : i = j
  · subst hij
    have hL : (∑ x : Fin n, ∑ y : Fin M,
        (if a = x then (1 : ℝ) else 0) * (if i = y then wΩ i else 0) *
          (if y = i then A y x b else 0)) = wΩ i * A i a b := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro y _ hy; simp [hy]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        simp [hx.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hR : (∑ x : Fin n, ∑ y : Fin M,
        (if i = y then A i a x else 0) *
          ((if x = b then (1 : ℝ) else 0) * (if y = i then wΩ y else 0))) = A i a b * wΩ i := by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro y _ hy; simp [hy.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro x _ hx
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        simp [hx]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hL, hR, mul_comm]
  · have hL : (∑ x : Fin n, ∑ y : Fin M,
        (if a = x then (1 : ℝ) else 0) * (if i = y then wΩ i else 0) *
          (if y = j then A y x b else 0)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : i = y
      · subst hy; simp [hij]
      · simp [hy]
    have hR : (∑ x : Fin n, ∑ y : Fin M,
        (if i = y then A i a x else 0) *
          ((if x = b then (1 : ℝ) else 0) * (if y = j then wΩ y else 0))) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : i = y
      · subst hy; simp [hij]
      · simp [hy]
    rw [hL, hR]

/-- Nodal boundary restriction predicate: each row `b` of `E : Matrix (Fin N) (Fin M) ℝ` extracts
a single volume node `m_b : Fin M`. -/
@[expose] def IsNodalRestriction {N M : ℕ} (E : Matrix (Fin N) (Fin M) ℝ) : Prop :=
  ∀ b : Fin N, ∃ m : Fin M, ∀ j : Fin M, E b j = if j = m then 1 else 0

theorem isNodalRestriction_iff {N M : ℕ} (E : Matrix (Fin N) (Fin M) ℝ) :
    IsNodalRestriction E ↔
      ∀ b : Fin N, ∃ m : Fin M, ∀ j : Fin M, E b j = if j = m then 1 else 0 := Iff.rfl

/-- `NumericalAnalysis.SummationByParts.boundaryRestriction M` is a nodal boundary restriction for
every `0 < M`. -/
theorem isNodalRestriction_boundaryRestriction {M : ℕ} (hM : 0 < M) :
    IsNodalRestriction (boundaryRestriction M) := fun b ↦ by
  fin_cases b
  · refine ⟨⟨0, hM⟩, fun j ↦ ?_⟩
    simp only [boundaryRestriction_apply, ↓reduceIte, Fin.ext_iff, Fin.val_zero]
  · refine ⟨⟨M - 1, by omega⟩, fun j ↦ ?_⟩
    simp [boundaryRestriction_apply, Fin.ext_iff]

/-- On a nodal boundary restriction `E`, `(I_n ⊗ E) u` at `b` equals `nodalState u m_b` and
intertwines `blockDiagInject`. -/
theorem boundaryNodeExtract_blockDiagInject {n M N : ℕ}
    {E : Matrix (Fin N) (Fin M) ℝ} (hE : IsNodalRestriction E)
    (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (u : Fin n × Fin M → ℝ) (b : Fin N) :
    boundaryNodeExtract E (blockDiagInject (fun m ↦ A (nodalState u m)) *ᵥ u) b =
      A (boundaryNodeExtract E u b) *ᵥ boundaryNodeExtract E u b := by
  obtain ⟨m, hm⟩ := hE b
  have hextr : ∀ v : Fin n × Fin M → ℝ, boundaryNodeExtract E v b = nodalState v m := fun v ↦ by
    ext a
    simp only [boundaryNodeExtract_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kronecker_apply, Matrix.one_apply, hm, nodalState_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hj; simp [hj]
      · intro hmem; exact absurd (Finset.mem_univ m) hmem
    · intro x _ hx
      refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [hx.symm]
    · intro hmem; exact absurd (Finset.mem_univ a) hmem
  rw [hextr, hextr]
  ext a
  exact blockDiagInject_mulVec (fun r ↦ A (nodalState u r)) u a m

/-- Multi-dimensional discrete SBP operator bundle: positive volume weights `wΩ`, nonnegative
boundary weights `wbdy`, differentiation matrices `D_i = P_Ω⁻¹ Q_i`, and SBP matrix identity
`Q_i + Q_iᵀ = Eᵀ P_∂Ω N_i E`. -/
@[expose]
def IsDiscreteSBPOperator {k M N : ℕ} (wΩ : Fin M → ℝ) (D Q : Fin k → Matrix (Fin M) (Fin M) ℝ)
    (E : Matrix (Fin N) (Fin M) ℝ) (wbdy : Fin N → ℝ) (nVec : Fin k → Fin N → ℝ) : Prop :=
  (∀ j, 0 < wΩ j) ∧ (∀ b, 0 ≤ wbdy b) ∧
    (∀ i, D i = (Matrix.diagonal wΩ)⁻¹ * Q i) ∧
    (∀ i, Q i + (Q i)ᵀ = Eᵀ * (Matrix.diagonal wbdy * Matrix.diagonal (nVec i) * E))

theorem isDiscreteSBPOperator_iff {k M N : ℕ} (wΩ : Fin M → ℝ)
    (D Q : Fin k → Matrix (Fin M) (Fin M) ℝ) (E : Matrix (Fin N) (Fin M) ℝ)
    (wbdy : Fin N → ℝ) (nVec : Fin k → Fin N → ℝ) :
    IsDiscreteSBPOperator wΩ D Q E wbdy nVec ↔
      (∀ j, 0 < wΩ j) ∧ (∀ b, 0 ≤ wbdy b) ∧
        (∀ i, D i = (Matrix.diagonal wΩ)⁻¹ * Q i) ∧
        (∀ i, Q i + (Q i)ᵀ = Eᵀ * (Matrix.diagonal wbdy * Matrix.diagonal (nVec i) * E)) :=
  Iff.rfl

/-- Bridge from `IsFSBPOperator` in `PaperLib.NumericalAnalysis.SummationByParts.Operator` to a
1D `IsDiscreteSBPOperator` with `E = boundaryRestriction M`, `wbdy = ![1, 1]`, `nVec 0 = ![-1, 1]`.
-/
theorem isDiscreteSBPOperator_of_isFSBPOperator {M : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {x wΩ : Fin M → ℝ} {D₀ : Matrix (Fin M) (Fin M) ℝ}
    (h : IsFSBPOperator F x wΩ D₀) :
    IsDiscreteSBPOperator wΩ ![D₀] ![stiffnessMatrix wΩ D₀]
      (boundaryRestriction M) ![1, 1] ![ ![-1, 1] ] := by
  refine ⟨h.weight_pos, fun b ↦ by fin_cases b <;> norm_num, fun i ↦ ?_, fun i ↦ ?_⟩
  · rcases Fin.eq_zero i with rfl
    rw [inv_diagonal_eq fun j ↦ (h.weight_pos j).ne']
    exact h.eq_inv_diagonal_mul_stiffness
  · rcases Fin.eq_zero i with rfl
    have hdiag : Matrix.diagonal ![(1 : ℝ), 1] * Matrix.diagonal ![-1, 1] = boundaryMatrix := by
      rw [Matrix.diagonal_mul_diagonal, boundaryMatrix_def]
      congr 1; ext b; fin_cases b <;> simp
    simp only [Matrix.cons_val_fin_one]
    rw [hdiag, ← Matrix.mul_assoc, ← sbpBoundaryOp_def]; exact h.sbp_eq

/-- Multi-component vector SBP identity:
`uᵀ (I_n ⊗ P_Ω) (I_n ⊗ D) v = -((I_n ⊗ D) u)ᵀ (I_n ⊗ P_Ω) v +`
`((I_n ⊗ E) u)ᵀ (I_n ⊗ P_∂Ω N) (I_n ⊗ E) v`. -/
theorem multi_sbp_identity {n M N : ℕ}
    {wΩ : Fin M → ℝ} (hwΩ : ∀ j, 0 < wΩ j)
    (D Q : Matrix (Fin M) (Fin M) ℝ) (E : Matrix (Fin N) (Fin M) ℝ)
    (wbdy nVec : Fin N → ℝ)
    (hD : D = (Matrix.diagonal wΩ)⁻¹ * Q)
    (hSBP : Q + Qᵀ = Eᵀ * (Matrix.diagonal wbdy * Matrix.diagonal nVec * E))
    (u v : Fin n × Fin M → ℝ) :
    let In : Matrix (Fin n) (Fin n) ℝ := 1
    let PΩ := Matrix.diagonal wΩ
    let B := Matrix.diagonal wbdy * Matrix.diagonal nVec
    u ⬝ᵥ (((In ⊗ₖ PΩ) * (In ⊗ₖ D)) *ᵥ v) =
      -(((In ⊗ₖ D) *ᵥ u) ⬝ᵥ ((In ⊗ₖ PΩ) *ᵥ v)) +
        ((In ⊗ₖ E) *ᵥ u) ⬝ᵥ ((In ⊗ₖ B) *ᵥ ((In ⊗ₖ E) *ᵥ v)) := by
  intro In PΩ B
  have hwne : ∀ j, wΩ j ≠ 0 := fun j ↦ (hwΩ j).ne'
  have hL : (In ⊗ₖ PΩ) * (In ⊗ₖ D) = In ⊗ₖ Q := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hD, ← Matrix.mul_assoc,
      diagonal_mul_inv_diagonal hwne, Matrix.one_mul]
  have hR1 : ((In ⊗ₖ D) *ᵥ u) ⬝ᵥ ((In ⊗ₖ PΩ) *ᵥ v) = u ⬝ᵥ ((In ⊗ₖ Qᵀ) *ᵥ v) := by
    calc
      ((In ⊗ₖ D) *ᵥ u) ⬝ᵥ ((In ⊗ₖ PΩ) *ᵥ v)
          = ((In ⊗ₖ PΩ)ᵀ *ᵥ ((In ⊗ₖ D) *ᵥ u)) ⬝ᵥ v :=
            dotProduct_mulVec_comm_left (In ⊗ₖ PΩ) v ((In ⊗ₖ D) *ᵥ u)
      _ = v ⬝ᵥ ((In ⊗ₖ PΩ)ᵀ *ᵥ ((In ⊗ₖ D) *ᵥ u)) := dotProduct_comm _ _
      _ = (((In ⊗ₖ D)ᵀ * (In ⊗ₖ PΩ)ᵀᵀ) *ᵥ v) ⬝ᵥ u := by
            rw [Matrix.mulVec_mulVec, dotProduct_mulVec_comm_left _ _ v, Matrix.transpose_mul]
      _ = u ⬝ᵥ (((In ⊗ₖ D)ᵀ * (In ⊗ₖ PΩ)) *ᵥ v) := by
            rw [Matrix.transpose_transpose, dotProduct_comm _ u]
      _ = u ⬝ᵥ ((In ⊗ₖ Qᵀ) *ᵥ v) := by
            rw [Matrix.transpose_kronecker, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
              Matrix.one_mul, hD, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
              Matrix.diagonal_transpose, Matrix.mul_assoc, inv_diagonal_mul_diagonal hwne,
              Matrix.mul_one]
  have hR2 : ((In ⊗ₖ E) *ᵥ u) ⬝ᵥ ((In ⊗ₖ B) *ᵥ ((In ⊗ₖ E) *ᵥ v)) =
      u ⬝ᵥ ((In ⊗ₖ (Eᵀ * (B * E))) *ᵥ v) := by
    calc
      ((In ⊗ₖ E) *ᵥ u) ⬝ᵥ ((In ⊗ₖ B) *ᵥ ((In ⊗ₖ E) *ᵥ v))
          = ((In ⊗ₖ E)ᵀ *ᵥ ((In ⊗ₖ B) *ᵥ ((In ⊗ₖ E) *ᵥ v))) ⬝ᵥ u := by
            rw [dotProduct_comm, dotProduct_mulVec_comm_left (In ⊗ₖ E)]
      _ = u ⬝ᵥ (((In ⊗ₖ E)ᵀ * ((In ⊗ₖ B) * (In ⊗ₖ E))) *ᵥ v) := by
            rw [dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = u ⬝ᵥ ((In ⊗ₖ (Eᵀ * (B * E))) *ᵥ v) := by
            rw [Matrix.transpose_kronecker, Matrix.transpose_one, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul]
  rw [hL, hR1, hR2, eq_neg_add_iff_add_eq, ← dotProduct_add, ← Matrix.add_mulVec,
    ← Matrix.kronecker_add, add_comm Qᵀ Q, hSBP, Matrix.mul_assoc]

end DiscreteSBP

/-! ### 2. Kronecker Lifting Operator and Boundary Pairing Identity -/

section DiscreteLifting

/-- Kronecker lifting matrix `DC = (I_n ⊗ Eᵀ) P_ermᵀ (P_∂Ω ⊗ I_n)` mapping boundary-node-major
`n`-vectors `(Fin N × Fin n → ℝ)` to volume-variable-major vectors `(Fin n × Fin M → ℝ)`. -/
@[expose] def discreteDCMat (n : ℕ) {M N : ℕ} (E : Matrix (Fin N) (Fin M) ℝ) (wbdy : Fin N → ℝ) :
    Matrix (Fin n × Fin M) (Fin N × Fin n) ℝ :=
  ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Eᵀ) * (Matrix.kroneckerComm ℝ (Fin N) (Fin n))ᵀ *
    (Matrix.diagonal wbdy ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))

theorem discreteDCMat_def (n : ℕ) {M N : ℕ} (E : Matrix (Fin N) (Fin M) ℝ) (wbdy : Fin N → ℝ) :
    discreteDCMat n E wbdy =
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Eᵀ) * (Matrix.kroneckerComm ℝ (Fin N) (Fin n))ᵀ *
        (Matrix.diagonal wbdy ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) := rfl

/-- Discrete SAT lifting operator `L_D = (I_n ⊗ P_Ω⁻¹) (DC *ᵥ L_C)`. -/
@[expose] def discreteLiftingOp {n M N : ℕ} (wΩ : Fin M → ℝ) (E : Matrix (Fin N) (Fin M) ℝ)
    (wbdy : Fin N → ℝ) (LC : Fin N → Fin n → ℝ) : Fin n × Fin M → ℝ :=
  ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (Matrix.diagonal wΩ)⁻¹) *ᵥ
    (discreteDCMat n E wbdy *ᵥ fun p : Fin N × Fin n ↦ LC p.1 p.2)

theorem discreteLiftingOp_def {n M N : ℕ} (wΩ : Fin M → ℝ) (E : Matrix (Fin N) (Fin M) ℝ)
    (wbdy : Fin N → ℝ) (LC : Fin N → Fin n → ℝ) :
    discreteLiftingOp wΩ E wbdy LC =
      ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ (Matrix.diagonal wΩ)⁻¹) *ᵥ
        (discreteDCMat n E wbdy *ᵥ fun p : Fin N × Fin n ↦ LC p.1 p.2) := rfl

/-- Exact discrete lifting pairing identity:
`uᵀ (I_n ⊗ P_Ω) L_D = ∑_{b=1}^N wbdy_b * ((E u)_b ⬝ᵥ L_C b)`. -/
theorem discrete_lifting_pairing_identity {n M N : ℕ}
    {wΩ : Fin M → ℝ} (hwΩ : ∀ j, 0 < wΩ j)
    (E : Matrix (Fin N) (Fin M) ℝ) (wbdy : Fin N → ℝ) (LC : Fin N → Fin n → ℝ)
    (u : Fin n × Fin M → ℝ) :
    u ⬝ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) *ᵥ
        discreteLiftingOp wΩ E wbdy LC) =
      ∑ b : Fin N, wbdy b * (boundaryNodeExtract E u b ⬝ᵥ LC b) := by
  have hwne : ∀ j, wΩ j ≠ 0 := fun j ↦ (hwΩ j).ne'
  rw [discreteLiftingOp_def, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    diagonal_mul_inv_diagonal hwne, kronecker_one_one, Matrix.one_mulVec,
    discreteDCMat_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec_comm_left,
    Matrix.transpose_kronecker, Matrix.transpose_one, Matrix.transpose_transpose,
    ← Matrix.mulVec_mulVec, dotProduct_mulVec_comm_left _ _ ((_ ⊗ₖ E) *ᵥ u),
    Matrix.transpose_transpose, Matrix.mulVec_kroneckerComm]
  simp only [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hdiag : ∀ a : Fin n,
      ((Matrix.diagonal wbdy ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ
        fun p : Fin N × Fin n ↦ LC p.1 p.2) (b, a) = wbdy b * LC b a := fun a ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ ↦ ?_; simp [hx.symm]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  simp_rw [Function.comp_apply, Prod.swap_prod_mk, hdiag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change boundaryNodeExtract E u b a * (wbdy b * LC b a) =
    wbdy b * (boundaryNodeExtract E u b a * LC b a)
  ring

/-- Boundary-node lifting vector `2 (J⁻ T⁻¹)ᵀ Σ (√|Λ⁻| w⁻ - R √Λ⁺ w⁺ - S g)`. -/
def boundaryNodeLiftingTerm {n mPos mNeg p : ℕ}
    (JNeg : Matrix (Fin mNeg) (Fin n) ℝ) (Tinv : Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Matrix (Fin mNeg) (Fin mNeg) ℝ)
    (lamPos : Fin mPos → ℝ) (lamNeg : Fin mNeg → ℝ)
    (R : Matrix (Fin mNeg) (Fin mPos) ℝ) (S : Matrix (Fin mNeg) (Fin p) ℝ)
    (wPos : Fin mPos → ℝ) (wNeg : Fin mNeg → ℝ) (g : Fin p → ℝ) : Fin n → ℝ :=
  (2 : ℝ) • ((JNeg * Tinv)ᵀ *ᵥ (Sigma *ᵥ
    (sqrtDiagMat (-lamNeg) *ᵥ wNeg - R *ᵥ (sqrtDiagMat lamPos *ᵥ wPos) - S *ᵥ g)))

/-- Pairing `(E u)_b` with `boundaryNodeLiftingTerm` when `w⁻ = (J⁻ T⁻¹) (E u)_b`. -/
theorem dotProduct_boundaryNodeLiftingTerm {n mPos mNeg p : ℕ}
    (JNeg : Matrix (Fin mNeg) (Fin n) ℝ) (Tinv : Matrix (Fin n) (Fin n) ℝ)
    (Sigma : Matrix (Fin mNeg) (Fin mNeg) ℝ)
    (lamPos : Fin mPos → ℝ) (lamNeg : Fin mNeg → ℝ)
    (R : Matrix (Fin mNeg) (Fin mPos) ℝ) (S : Matrix (Fin mNeg) (Fin p) ℝ)
    (u : Fin n → ℝ) (wPos : Fin mPos → ℝ) (wNeg : Fin mNeg → ℝ) (g : Fin p → ℝ)
    (hwNeg : wNeg = (JNeg * Tinv) *ᵥ u) :
    u ⬝ᵥ boundaryNodeLiftingTerm JNeg Tinv Sigma lamPos lamNeg R S wPos wNeg g =
      2 * (wNeg ⬝ᵥ (Sigma *ᵥ
        (sqrtDiagMat (-lamNeg) *ᵥ wNeg - R *ᵥ (sqrtDiagMat lamPos *ᵥ wPos) - S *ᵥ g))) := by
  rw [boundaryNodeLiftingTerm, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_comm_left,
    Matrix.transpose_transpose, hwNeg]

/-- Specialization of `dotProduct_boundaryNodeLiftingTerm` to `Σ = √|Λ⁻|` recovers `weakBCPenalty`.
-/
theorem dotProduct_boundaryNodeLiftingTerm_eq_weakBCPenalty {n mPos mNeg p : ℕ}
    (JNeg : Matrix (Fin mNeg) (Fin n) ℝ) (Tinv : Matrix (Fin n) (Fin n) ℝ)
    (lamPos : Fin mPos → ℝ) (lamNeg : Fin mNeg → ℝ)
    (R : Matrix (Fin mNeg) (Fin mPos) ℝ) (S : Matrix (Fin mNeg) (Fin p) ℝ)
    (u : Fin n → ℝ) (wPos : Fin mPos → ℝ) (wNeg : Fin mNeg → ℝ) (g : Fin p → ℝ)
    (hwNeg : wNeg = (JNeg * Tinv) *ᵥ u) :
    u ⬝ᵥ boundaryNodeLiftingTerm JNeg Tinv (sqrtDiagMat (-lamNeg))
        lamPos lamNeg R S wPos wNeg g =
      weakBCPenalty lamPos lamNeg R S wPos wNeg g := by
  rw [dotProduct_boundaryNodeLiftingTerm JNeg Tinv (sqrtDiagMat (-lamNeg))
    lamPos lamNeg R S u wPos wNeg g hwNeg, weakBCPenalty_def]

end DiscreteLifting

/-! ### 3. Semi-Discrete Scheme, Energy Rate Identity, and Nonlinear Stability -/

section SemiDiscreteStability

/-- Semi-discrete skew-symmetric SBP-SAT scheme:
`(P ⊗ I_M) U_t + ∑_i ((I_n ⊗ D_i) (A_i U) + A_iᵀ (I_n ⊗ D_i) U) + C U + L_D = 0`, `U(0) = F`. -/
@[expose] def SolvesSemiDiscreteScheme {k n M : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin k → Matrix (Fin M) (Fin M) ℝ)
    (L_D U : ℝ → Fin n × Fin M → ℝ) (F : Fin n × Fin M → ℝ) : Prop :=
  U 0 = F ∧ ∀ t ≥ (0 : ℝ),
    ((P ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)) *ᵥ deriv U t) +
      (∑ i : Fin k,
        (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ D i) *ᵥ
            (blockDiagInject (fun m ↦ A i (nodalState (U t) m)) *ᵥ U t) +
          (blockDiagInject (fun m ↦ A i (nodalState (U t) m)))ᵀ *ᵥ
            (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ D i) *ᵥ U t))) +
      blockDiagInject (fun m ↦ C (nodalState (U t) m)) *ᵥ U t + L_D t = 0

theorem solvesSemiDiscreteScheme_iff {k n M : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin k → Matrix (Fin M) (Fin M) ℝ)
    (L_D U : ℝ → Fin n × Fin M → ℝ) (F : Fin n × Fin M → ℝ) :
    SolvesSemiDiscreteScheme P A C D L_D U F ↔
      U 0 = F ∧ ∀ t ≥ (0 : ℝ),
        ((P ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)) *ᵥ deriv U t) +
          (∑ i : Fin k,
            (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ D i) *ᵥ
                (blockDiagInject (fun m ↦ A i (nodalState (U t) m)) *ᵥ U t) +
              (blockDiagInject (fun m ↦ A i (nodalState (U t) m)))ᵀ *ᵥ
                (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ D i) *ᵥ U t))) +
          blockDiagInject (fun m ↦ C (nodalState (U t) m)) *ᵥ U t + L_D t = 0 := Iff.rfl

private lemma hasDerivAt_half_discreteEnergyNormSq {n M : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) (wΩ : Fin M → ℝ)
    {U : ℝ → Fin n × Fin M → ℝ} (hU : Differentiable ℝ U) (t : ℝ) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * discreteEnergyNormSq P wΩ U s)
      (U t ⬝ᵥ ((P ⊗ₖ Matrix.diagonal wΩ) *ᵥ deriv U t)) t := by
  let M_mat : Matrix (Fin n × Fin M) (Fin n × Fin M) ℝ := P ⊗ₖ Matrix.diagonal wΩ
  have hMsym : M_mat.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_kronecker, hP.eq, Matrix.diagonal_transpose]
  have hd : HasDerivAt U (deriv U t) t := (hU t).hasDerivAt
  have hMul : HasDerivAt (fun s ↦ M_mat *ᵥ U s) (M_mat *ᵥ deriv U t) t :=
    M_mat.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
  have hQuad : HasDerivAt (fun s ↦ U s ⬝ᵥ (M_mat *ᵥ U s))
      (deriv U t ⬝ᵥ (M_mat *ᵥ U t) + U t ⬝ᵥ (M_mat *ᵥ deriv U t)) t := by
    have hcomp : ∀ p : Fin n × Fin M, HasDerivAt (fun s ↦ U s p * (M_mat *ᵥ U s) p)
        (deriv U t p * (M_mat *ᵥ U t) p + U t p * (M_mat *ᵥ deriv U t) p) t := fun p ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin M ↦ ℝ)
        p).hasFDerivAt.comp_hasDerivAt t hd).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n × Fin M ↦ ℝ)
          p).hasFDerivAt.comp_hasDerivAt t hMul)
    have heq : (∑ p : Fin n × Fin M, fun s ↦ U s p * (M_mat *ᵥ U s) p) =
        fun s ↦ U s ⬝ᵥ (M_mat *ᵥ U s) := by
      ext s; simp [dotProduct]
    have hsum := HasDerivAt.sum fun p (_ : p ∈ Finset.univ) ↦ hcomp p
    rw [heq] at hsum
    exact hsum.congr_deriv (by simp [dotProduct, Finset.sum_add_distrib])
  have hsym_term : deriv U t ⬝ᵥ (M_mat *ᵥ U t) = U t ⬝ᵥ (M_mat *ᵥ deriv U t) := by
    rw [dotProduct_mulVec_comm_left, hMsym.eq, dotProduct_comm]
  have hhalf := hQuad.const_mul (1 / 2 : ℝ)
  refine hhalf.congr_deriv ?_
  rw [hsym_term]; ring

private lemma dotProduct_kronecker_diag_mulVec {n M N : ℕ} (d : Fin N → ℝ)
    (E : Matrix (Fin N) (Fin M) ℝ) (u v : Fin n × Fin M → ℝ) :
    (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ E) *ᵥ u) ⬝ᵥ
        (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal d) *ᵥ
          (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ E) *ᵥ v)) =
      ∑ b : Fin N, d b * (boundaryNodeExtract E u b ⬝ᵥ boundaryNodeExtract E v b) := by
  have hdiag : ∀ (w : Fin n × Fin N → ℝ) (a : Fin n) (b : Fin N),
      (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal d) *ᵥ w) (a, b) = d b * w (a, b) := by
    intro w a b
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.one_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ ↦ ?_; simp [hx.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp only [dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hdiag _ a b, boundaryNodeExtract_apply, boundaryNodeExtract_apply]
  ring

private lemma skew_C_block_dotProduct_zero {n M : ℕ} (wΩ : Fin M → ℝ)
    {C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hC : ∀ v, C v + (C v)ᵀ = 0)
    (u : Fin n × Fin M → ℝ) :
    u ⬝ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) *ᵥ
      (blockDiagInject (fun m ↦ C (nodalState u m)) *ᵥ u)) = 0 := by
  have hquad : ∀ v w : Fin n → ℝ, w ⬝ᵥ (C v *ᵥ w) = 0 := fun v w ↦ by
    have h0 := congrArg (fun M ↦ w ⬝ᵥ (M *ᵥ w)) (hC v)
    simp only [Matrix.add_mulVec, dotProduct_add, Matrix.zero_mulVec, dotProduct_zero,
      dotProduct_mulVec_comm_left (C v)ᵀ w w, Matrix.transpose_transpose] at h0
    rw [dotProduct_comm _ w] at h0
    linarith
  have hdiag : ∀ (v : Fin n × Fin M → ℝ) (a : Fin n) (m : Fin M),
      (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) *ᵥ v) (a, m) =
        wΩ m * v (a, m) := by
    intro v a m
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.one_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single m]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ ↦ ?_; simp [hx.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  simp only [dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hsum : (∑ a : Fin n, u (a, m) *
      (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) *ᵥ
        (blockDiagInject (fun r ↦ C (nodalState u r)) *ᵥ u)) (a, m)) =
      wΩ m * (nodalState u m ⬝ᵥ (C (nodalState u m) *ᵥ nodalState u m)) := by
    dsimp only [dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hdiag _ a m, blockDiagInject_mulVec, nodalState_apply]
    ring
  rw [hsum, hquad, mul_zero]

/-- Semi-discrete energy rate identity matching boundary flux and lifting pairing:
`1/2 d/dt ‖U‖_{P ⊗ P_Ω}^2 = -∑_b wbdy_b ((EU)_bᵀ (∑_i n_{i,b} A_i((EU)_b)) (EU)_b + (EU)_bᵀ L_C,b)`.
-/
theorem semiDiscrete_energy_rate_identity {k n M N : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    {A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hC : ∀ v, C v + (C v)ᵀ = 0)
    {wΩ : Fin M → ℝ} {D Q : Fin k → Matrix (Fin M) (Fin M) ℝ}
    {E : Matrix (Fin N) (Fin M) ℝ} {wbdy : Fin N → ℝ} {nVec : Fin k → Fin N → ℝ}
    (hSBP : IsDiscreteSBPOperator wΩ D Q E wbdy nVec) (hE : IsNodalRestriction E)
    {LC : ℝ → Fin N → Fin n → ℝ} {U : ℝ → Fin n × Fin M → ℝ} {F : Fin n × Fin M → ℝ}
    (hU : Differentiable ℝ U)
    (hsol : SolvesSemiDiscreteScheme P A C D
      (fun t ↦ discreteLiftingOp wΩ E wbdy (LC t)) U F)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * discreteEnergyNormSq P wΩ U s)
      (-(∑ b : Fin N, wbdy b *
        (boundaryNodeExtract E (U t) b ⬝ᵥ
            ((∑ i : Fin k, nVec i b • A i (boundaryNodeExtract E (U t) b)) *ᵥ
              boundaryNodeExtract E (U t) b) +
          boundaryNodeExtract E (U t) b ⬝ᵥ LC t b))) t := by
  have hPΩ_sym : ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_kronecker, Matrix.transpose_one, Matrix.diagonal_transpose]
  have hscheme := congrArg (fun v ↦
    U t ⬝ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) *ᵥ v)) (hsol.2 t ht)
  simp only [Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_sum, dotProduct_sum] at hscheme
  have htime : U t ⬝ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) *ᵥ
      ((P ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)) *ᵥ deriv U t)) =
      U t ⬝ᵥ ((P ⊗ₖ Matrix.diagonal wΩ) *ᵥ deriv U t) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hflux : (∑ i : Fin k,
      (U t ⬝ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) *ᵥ
          ((((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ D i) *ᵥ
            (blockDiagInject (fun m ↦ A i (nodalState (U t) m)) *ᵥ U t))) +
        (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) *ᵥ
          ((blockDiagInject (fun m ↦ A i (nodalState (U t) m)))ᵀ *ᵥ
            ((((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ D i) *ᵥ U t))))))) =
      ∑ b : Fin N, wbdy b *
        (boundaryNodeExtract E (U t) b ⬝ᵥ
          ((∑ i : Fin k, nVec i b • A i (boundaryNodeExtract E (U t) b)) *ᵥ
            boundaryNodeExtract E (U t) b)) := by
    have hterm : ∀ i : Fin k,
        (U t ⬝ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) *ᵥ
            ((((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ D i) *ᵥ
              (blockDiagInject (fun m ↦ A i (nodalState (U t) m)) *ᵥ U t))) +
          (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) *ᵥ
            ((blockDiagInject (fun m ↦ A i (nodalState (U t) m)))ᵀ *ᵥ
              ((((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ D i) *ᵥ U t)))))) =
          ∑ b : Fin N, wbdy b * (boundaryNodeExtract E (U t) b ⬝ᵥ
            ((nVec i b • A i (boundaryNodeExtract E (U t) b)) *ᵥ
              boundaryNodeExtract E (U t) b)) := fun i ↦ by
      let AM := blockDiagInject (fun m ↦ A i (nodalState (U t) m))
      have hcomm := blockDiagInject_comm_kronecker_diagonal wΩ
        (fun m ↦ (A i (nodalState (U t) m))ᵀ)
      rw [← blockDiagInject_transpose] at hcomm
      have hsecond : U t ⬝ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) *ᵥ
            (AMᵀ *ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ D i) *ᵥ U t))) =
          (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ D i) *ᵥ U t) ⬝ᵥ
            (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) *ᵥ (AM *ᵥ U t)) := by
        calc
          U t ⬝ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) *ᵥ
              (AMᵀ *ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ D i) *ᵥ U t)))
              = U t ⬝ᵥ ((((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) * AMᵀ) *ᵥ
                  (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ D i) *ᵥ U t)) := by
                rw [Matrix.mulVec_mulVec]
          _ = U t ⬝ᵥ ((AMᵀ * ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ)) *ᵥ
                  (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ D i) *ᵥ U t)) := by
                rw [hcomm]
          _ = U t ⬝ᵥ (AMᵀ *ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) *ᵥ
                  (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ D i) *ᵥ U t))) := by
                rw [← Matrix.mulVec_mulVec]
          _ = (AM *ᵥ U t) ⬝ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) *ᵥ
                  (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ D i) *ᵥ U t)) := by
                rw [dotProduct_mulVec_comm_left AMᵀ, Matrix.transpose_transpose]
          _ = ((((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ)ᵀ *ᵥ (AM *ᵥ U t))) ⬝ᵥ
                  (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ D i) *ᵥ U t) := by
                rw [dotProduct_mulVec_comm_left ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ
                  Matrix.diagonal wΩ)]
          _ = (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) *ᵥ (AM *ᵥ U t)) ⬝ᵥ
                  (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ D i) *ᵥ U t) := by
                rw [hPΩ_sym.eq]
          _ = (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ D i) *ᵥ U t) ⬝ᵥ
                  (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) *ᵥ (AM *ᵥ U t)) :=
                dotProduct_comm _ _
      rw [dotProduct_add, hsecond, Matrix.mulVec_mulVec]
      dsimp only [AM]
      rw [multi_sbp_identity hSBP.1 (D i) (Q i) E wbdy (nVec i) (hSBP.2.2.1 i) (hSBP.2.2.2 i),
        add_right_comm (-_), neg_add_cancel, zero_add]
      have hdiag_mul : Matrix.diagonal wbdy * Matrix.diagonal (nVec i) =
          Matrix.diagonal (fun b ↦ wbdy b * nVec i b) := by
        rw [Matrix.diagonal_mul_diagonal]
      rw [hdiag_mul, dotProduct_kronecker_diag_mulVec]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [boundaryNodeExtract_blockDiagInject hE, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.mul_sum, ← dotProduct_sum, ← Matrix.sum_mulVec]
  have hC0 : U t ⬝ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.diagonal wΩ) *ᵥ
      (blockDiagInject (fun m ↦ C (nodalState (U t) m)) *ᵥ U t)) = 0 :=
    skew_C_block_dotProduct_zero wΩ hC (U t)
  have hlift := discrete_lifting_pairing_identity hSBP.1 E wbdy (LC t) (U t)
  simp_rw [← dotProduct_add] at hscheme
  rw [htime, hflux, hC0, add_zero, hlift] at hscheme
  have hsum :
      (∑ b : Fin N, wbdy b * (boundaryNodeExtract E (U t) b ⬝ᵥ
          ((∑ i : Fin k, nVec i b • A i (boundaryNodeExtract E (U t) b)) *ᵥ
            boundaryNodeExtract E (U t) b))) +
        ∑ b : Fin N, wbdy b * (boundaryNodeExtract E (U t) b ⬝ᵥ LC t b) =
      ∑ b : Fin N, wbdy b *
        (boundaryNodeExtract E (U t) b ⬝ᵥ
            ((∑ i : Fin k, nVec i b • A i (boundaryNodeExtract E (U t) b)) *ᵥ
              boundaryNodeExtract E (U t) b) +
          boundaryNodeExtract E (U t) b ⬝ᵥ LC t b) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [add_assoc, hsum, Matrix.mulVec_zero, dotProduct_zero] at hscheme
  exact (hasDerivAt_half_discreteEnergyNormSq hP wΩ hU t).congr_deriv (by linarith)

/-- Split-variable semi-discrete energy rate identity under characteristic boundary splitting and
SAT penalty `Σ = √|Λ⁻|`. -/
theorem semiDiscrete_energy_rate_identity_split {k n M N mPos mNeg p : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    {A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hC : ∀ v, C v + (C v)ᵀ = 0)
    {wΩ : Fin M → ℝ} {D Q : Fin k → Matrix (Fin M) (Fin M) ℝ}
    {E : Matrix (Fin N) (Fin M) ℝ} {wbdy : Fin N → ℝ} {nVec : Fin k → Fin N → ℝ}
    (hSBP : IsDiscreteSBPOperator wΩ D Q E wbdy nVec) (hE : IsNodalRestriction E)
    (JNeg : ℝ → Fin N → Matrix (Fin mNeg) (Fin n) ℝ) (Tinv : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ)
    (lamPos : ℝ → Fin N → Fin mPos → ℝ) (lamNeg : ℝ → Fin N → Fin mNeg → ℝ)
    (wPos : ℝ → Fin N → Fin mPos → ℝ) (wNeg : ℝ → Fin N → Fin mNeg → ℝ)
    (R : ℝ → Fin N → Matrix (Fin mNeg) (Fin mPos) ℝ)
    (S : ℝ → Fin N → Matrix (Fin mNeg) (Fin p) ℝ)
    (G : ℝ → Fin N → Fin p → ℝ)
    {U : ℝ → Fin n × Fin M → ℝ} {F : Fin n × Fin M → ℝ}
    (hU : Differentiable ℝ U)
    (hwNeg : ∀ t ≥ (0 : ℝ), ∀ b,
      wNeg t b = (JNeg t b * Tinv t b) *ᵥ boundaryNodeExtract E (U t) b)
    (hsplit : ∀ t ≥ (0 : ℝ), ∀ b,
      boundaryNodeExtract E (U t) b ⬝ᵥ
          ((∑ i : Fin k, nVec i b • A i (boundaryNodeExtract E (U t) b)) *ᵥ
            boundaryNodeExtract E (U t) b) =
        wPos t b ⬝ᵥ (Matrix.diagonal (lamPos t b) *ᵥ wPos t b) +
          wNeg t b ⬝ᵥ (Matrix.diagonal (lamNeg t b) *ᵥ wNeg t b))
    (hsol : SolvesSemiDiscreteScheme P A C D
      (fun t ↦ discreteLiftingOp wΩ E wbdy fun b ↦
        boundaryNodeLiftingTerm (JNeg t b) (Tinv t b) (sqrtDiagMat (-lamNeg t b))
          (lamPos t b) (lamNeg t b) (R t b) (S t b) (wPos t b) (wNeg t b) (G t b)) U F)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * discreteEnergyNormSq P wΩ U s)
      (-(∑ b : Fin N, wbdy b *
        ((wPos t b ⬝ᵥ (Matrix.diagonal (lamPos t b) *ᵥ wPos t b) +
            wNeg t b ⬝ᵥ (Matrix.diagonal (lamNeg t b) *ᵥ wNeg t b)) +
          weakBCPenalty (lamPos t b) (lamNeg t b) (R t b) (S t b)
            (wPos t b) (wNeg t b) (G t b)))) t := by
  refine (semiDiscrete_energy_rate_identity hP hC hSBP hE hU hsol ht).congr_deriv ?_
  congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hsplit t ht b, dotProduct_boundaryNodeLiftingTerm_eq_weakBCPenalty _ _ _ _ _ _ _ _ _ _
    (hwNeg t ht b)]

/-- **Homogeneous semi-discrete nonlinear stability**: for `G = 0`, `WeakRCondition (R t b)`,
and `Σ = √|Λ⁻|`, `‖U(t)‖_{P ⊗ P_Ω}^2 ≤ ‖F‖_{P ⊗ P_Ω}^2` for all `t ≥ 0`. -/
theorem semiDiscrete_nonlinear_stable {k n M N mPos mNeg : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    {A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hC : ∀ v, C v + (C v)ᵀ = 0)
    {wΩ : Fin M → ℝ} {D Q : Fin k → Matrix (Fin M) (Fin M) ℝ}
    {E : Matrix (Fin N) (Fin M) ℝ} {wbdy : Fin N → ℝ} {nVec : Fin k → Fin N → ℝ}
    (hSBP : IsDiscreteSBPOperator wΩ D Q E wbdy nVec) (hE : IsNodalRestriction E)
    (JNeg : ℝ → Fin N → Matrix (Fin mNeg) (Fin n) ℝ) (Tinv : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ)
    (lamPos : ℝ → Fin N → Fin mPos → ℝ) (lamNeg : ℝ → Fin N → Fin mNeg → ℝ)
    (wPos : ℝ → Fin N → Fin mPos → ℝ) (wNeg : ℝ → Fin N → Fin mNeg → ℝ)
    (R : ℝ → Fin N → Matrix (Fin mNeg) (Fin mPos) ℝ)
    {U : ℝ → Fin n × Fin M → ℝ} {F : Fin n × Fin M → ℝ}
    (hU : Differentiable ℝ U)
    (hPos : ∀ t ≥ (0 : ℝ), ∀ b i, 0 ≤ lamPos t b i)
    (hNeg : ∀ t ≥ (0 : ℝ), ∀ b j, lamNeg t b j ≤ 0)
    (hR : ∀ t ≥ (0 : ℝ), ∀ b, WeakRCondition (R t b))
    (hwNeg : ∀ t ≥ (0 : ℝ), ∀ b,
      wNeg t b = (JNeg t b * Tinv t b) *ᵥ boundaryNodeExtract E (U t) b)
    (hsplit : ∀ t ≥ (0 : ℝ), ∀ b,
      boundaryNodeExtract E (U t) b ⬝ᵥ
          ((∑ i : Fin k, nVec i b • A i (boundaryNodeExtract E (U t) b)) *ᵥ
            boundaryNodeExtract E (U t) b) =
        wPos t b ⬝ᵥ (Matrix.diagonal (lamPos t b) *ᵥ wPos t b) +
          wNeg t b ⬝ᵥ (Matrix.diagonal (lamNeg t b) *ᵥ wNeg t b))
    (hsol : SolvesSemiDiscreteScheme P A C D
      (fun t ↦ discreteLiftingOp wΩ E wbdy fun b ↦
        boundaryNodeLiftingTerm (JNeg t b) (Tinv t b) (sqrtDiagMat (-lamNeg t b))
          (lamPos t b) (lamNeg t b) (R t b) (0 : Matrix (Fin mNeg) (Fin 0) ℝ)
          (wPos t b) (wNeg t b) 0) U F)
    {t : ℝ} (ht : 0 ≤ t) :
    discreteEnergyNormSq P wΩ U t ≤ discreteEnergyNormSq P wΩ (fun _ ↦ F) 0 := by
  let dE : ℝ → ℝ := fun τ ↦
    -(∑ b : Fin N, wbdy b *
      ((wPos τ b ⬝ᵥ (Matrix.diagonal (lamPos τ b) *ᵥ wPos τ b) +
          wNeg τ b ⬝ᵥ (Matrix.diagonal (lamNeg τ b) *ᵥ wNeg τ b)) +
        weakBCPenalty (lamPos τ b) (lamNeg τ b) (R τ b) (0 : Matrix (Fin mNeg) (Fin 0) ℝ)
          (wPos τ b) (wNeg τ b) 0))
  let E_fun : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * discreteEnergyNormSq P wΩ U s
  have hd : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt E_fun (dE τ) τ := fun τ hτ ↦
    semiDiscrete_energy_rate_identity_split hP hC hSBP hE JNeg Tinv lamPos lamNeg
      wPos wNeg R (fun _ _ ↦ 0) (fun _ _ ↦ 0) hU hwNeg hsplit hsol hτ.1
  have hd_nonpos : ∀ τ ∈ interior (Icc (0 : ℝ) t), dE τ ≤ 0 := fun τ hτ ↦ by
    have hτ' : τ ∈ Icc (0 : ℝ) t := interior_subset hτ
    dsimp only [dE]; rw [neg_nonpos]
    refine Finset.sum_nonneg fun b _ ↦ mul_nonneg (hSBP.2.1 b) ?_
    simp only [weakBCPenalty_def, Matrix.zero_mulVec, sub_zero]
    exact genBC_weak_homogeneous (hPos τ hτ'.1 b) (hNeg τ hτ'.1 b) (hR τ hτ'.1 b)
      (wPos τ b) (wNeg τ b)
  have hle := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
    (fun τ hτ ↦ (hd τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hd τ (interior_subset hτ)).hasDerivWithinAt)
    hd_nonpos (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have h0 : discreteEnergyNormSq P wΩ U 0 = discreteEnergyNormSq P wΩ (fun _ ↦ F) 0 := by
    simp [discreteEnergyNormSq_def, hsol.1]
  dsimp only [E_fun] at hle; linarith

/-- **Strong inhomogeneous semi-discrete nonlinear stability**: under `StrongRCondition`,
`SCondition`, `Σ = √|Λ⁻|`, and continuous `G`,
`‖U(t)‖_{P ⊗ P_Ω}^2 ≤ ‖F‖_{P ⊗ P_Ω}^2 + 2 ∫_0^t ∑_b wbdy_b G_bᵀ G_b`. -/
theorem semiDiscrete_strongly_nonlinear_stable {k n M N mPos mNeg p : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    {A : Fin k → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {C : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hC : ∀ v, C v + (C v)ᵀ = 0)
    {wΩ : Fin M → ℝ} {D Q : Fin k → Matrix (Fin M) (Fin M) ℝ}
    {E : Matrix (Fin N) (Fin M) ℝ} {wbdy : Fin N → ℝ} {nVec : Fin k → Fin N → ℝ}
    (hSBP : IsDiscreteSBPOperator wΩ D Q E wbdy nVec) (hE : IsNodalRestriction E)
    (JNeg : ℝ → Fin N → Matrix (Fin mNeg) (Fin n) ℝ) (Tinv : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ)
    (lamPos : ℝ → Fin N → Fin mPos → ℝ) (lamNeg : ℝ → Fin N → Fin mNeg → ℝ)
    (wPos : ℝ → Fin N → Fin mPos → ℝ) (wNeg : ℝ → Fin N → Fin mNeg → ℝ)
    (R : ℝ → Fin N → Matrix (Fin mNeg) (Fin mPos) ℝ)
    (S : ℝ → Fin N → Matrix (Fin mNeg) (Fin p) ℝ)
    (G : ℝ → Fin N → Fin p → ℝ)
    {U : ℝ → Fin n × Fin M → ℝ} {F : Fin n × Fin M → ℝ}
    (hU : Differentiable ℝ U) (hG : Continuous G)
    (hPos : ∀ t ≥ (0 : ℝ), ∀ b i, 0 ≤ lamPos t b i)
    (hNeg : ∀ t ≥ (0 : ℝ), ∀ b j, lamNeg t b j ≤ 0)
    (hR : ∀ t ≥ (0 : ℝ), ∀ b, StrongRCondition (R t b))
    (hS : ∀ t ≥ (0 : ℝ), ∀ b, SCondition (R t b) (S t b))
    (hwNeg : ∀ t ≥ (0 : ℝ), ∀ b,
      wNeg t b = (JNeg t b * Tinv t b) *ᵥ boundaryNodeExtract E (U t) b)
    (hsplit : ∀ t ≥ (0 : ℝ), ∀ b,
      boundaryNodeExtract E (U t) b ⬝ᵥ
          ((∑ i : Fin k, nVec i b • A i (boundaryNodeExtract E (U t) b)) *ᵥ
            boundaryNodeExtract E (U t) b) =
        wPos t b ⬝ᵥ (Matrix.diagonal (lamPos t b) *ᵥ wPos t b) +
          wNeg t b ⬝ᵥ (Matrix.diagonal (lamNeg t b) *ᵥ wNeg t b))
    (hsol : SolvesSemiDiscreteScheme P A C D
      (fun t ↦ discreteLiftingOp wΩ E wbdy fun b ↦
        boundaryNodeLiftingTerm (JNeg t b) (Tinv t b) (sqrtDiagMat (-lamNeg t b))
          (lamPos t b) (lamNeg t b) (R t b) (S t b) (wPos t b) (wNeg t b) (G t b)) U F)
    {t : ℝ} (ht : 0 ≤ t) :
    discreteEnergyNormSq P wΩ U t ≤
      discreteEnergyNormSq P wΩ (fun _ ↦ F) 0 +
        2 * ∫ τ in (0 : ℝ)..t, ∑ b : Fin N, wbdy b * (G τ b ⬝ᵥ G τ b) := by
  let gNorm : ℝ → ℝ := fun τ ↦ ∑ b : Fin N, wbdy b * (G τ b ⬝ᵥ G τ b)
  have hgNorm_cont : Continuous gNorm :=
    continuous_finsetSum _ fun b _ ↦
      continuous_const.mul
        (((continuous_apply b).comp hG).dotProduct ((continuous_apply b).comp hG))
  let dE : ℝ → ℝ := fun τ ↦
    -(∑ b : Fin N, wbdy b *
      ((wPos τ b ⬝ᵥ (Matrix.diagonal (lamPos τ b) *ᵥ wPos τ b) +
          wNeg τ b ⬝ᵥ (Matrix.diagonal (lamNeg τ b) *ᵥ wNeg τ b)) +
        weakBCPenalty (lamPos τ b) (lamNeg τ b) (R τ b) (S τ b)
          (wPos τ b) (wNeg τ b) (G τ b) + (G τ b ⬝ᵥ G τ b)))
  let E_fun : ℝ → ℝ := fun s ↦
    (1 / 2 : ℝ) * discreteEnergyNormSq P wΩ U s - ∫ τ in (0 : ℝ)..s, gNorm τ
  have hd : ∀ τ ∈ Icc (0 : ℝ) t, HasDerivAt E_fun (dE τ) τ := fun τ hτ ↦ by
    have hder1 := semiDiscrete_energy_rate_identity_split hP hC hSBP hE JNeg Tinv lamPos lamNeg
      wPos wNeg R S G hU hwNeg hsplit hsol hτ.1
    have hder2 : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, gNorm τ) (gNorm τ) τ :=
      intervalIntegral.integral_hasDerivAt_right (hgNorm_cont.intervalIntegrable 0 τ)
        (hgNorm_cont.stronglyMeasurableAtFilter _ _) hgNorm_cont.continuousAt
    refine (hder1.sub hder2).congr_deriv ?_
    dsimp only [dE, gNorm]
    rw [← neg_add', ← Finset.sum_add_distrib]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun b _ ↦ by ring)
  have hd_nonpos : ∀ τ ∈ interior (Icc (0 : ℝ) t), dE τ ≤ 0 := fun τ hτ ↦ by
    have hτ' : τ ∈ Icc (0 : ℝ) t := interior_subset hτ
    dsimp only [dE]; rw [neg_nonpos]
    refine Finset.sum_nonneg fun b _ ↦ mul_nonneg (hSBP.2.1 b) ?_
    have hgen := genBC_weak_inhomogeneous (hPos τ hτ'.1 b) (hNeg τ hτ'.1 b)
      (hR τ hτ'.1 b) (hS τ hτ'.1 b) (wPos τ b) (wNeg τ b) (G τ b)
    rw [weakBCPenalty_def]; linarith
  have hle := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
    (fun τ hτ ↦ (hd τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hd τ (interior_subset hτ)).hasDerivWithinAt)
    hd_nonpos (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have h0 : discreteEnergyNormSq P wΩ U 0 = discreteEnergyNormSq P wΩ (fun _ ↦ F) 0 := by
    simp [discreteEnergyNormSq_def, hsol.1]
  simp only [E_fun, intervalIntegral.integral_same, sub_zero, h0] at hle
  linarith

end SemiDiscreteStability

/-! ### 4. Trapezoidal FSBP Non-Vacuity Witness -/

section TrapezoidalWitness

/-- Concrete 2-node trapezoidal FSBP advection non-vacuity witness: on `trapezoidalGrid`,
`trapezoidalWeights = ![1/2, 1/2]`, and `trapezoidalDiff = !![-1, 1; -1, 1]`, the stationary state
`U(t) = (1, 1)` with nonzero external inflow data `G(t) = ![![√(1/2)], ![0]]` satisfies all
hypotheses of `semiDiscrete_strongly_nonlinear_stable`, with strictly positive initial energy `1`.
-/
theorem trapezoidalAdvectionSemiDiscreteWitness :
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A : Fin 1 → (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ !![(1 / 2 : ℝ)]
    let C : (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let wΩ : Fin 2 → ℝ := trapezoidalWeights
    let D : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := ![trapezoidalDiff]
    let Q : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![stiffnessMatrix trapezoidalWeights trapezoidalDiff]
    let E : Matrix (Fin 2) (Fin 2) ℝ := boundaryRestriction 2
    let wbdy : Fin 2 → ℝ := ![1, 1]
    let nVec : Fin 1 → Fin 2 → ℝ := ![ ![-1, 1] ]
    let JNeg : ℝ → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ b ↦ if b = 0 then 1 else 0
    let Tinv : ℝ → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    let lamPos : ℝ → Fin 2 → Fin 1 → ℝ := fun _ b ↦ if b = 0 then ![0] else ![1 / 2]
    let lamNeg : ℝ → Fin 2 → Fin 1 → ℝ := fun _ b ↦ if b = 0 then ![-1 / 2] else ![0]
    let U : ℝ → Fin 1 × Fin 2 → ℝ := fun _ _ ↦ 1
    let F : Fin 1 × Fin 2 → ℝ := fun _ ↦ 1
    let wPos : ℝ → Fin 2 → Fin 1 → ℝ :=
      fun t b ↦ if b = 0 then 0 else boundaryNodeExtract E (U t) b
    let wNeg : ℝ → Fin 2 → Fin 1 → ℝ :=
      fun t b ↦ if b = 0 then boundaryNodeExtract E (U t) b else 0
    let R : ℝ → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
    let S : ℝ → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ b ↦ if b = 0 then !![1] else 0
    let G : ℝ → Fin 2 → Fin 1 → ℝ := fun _ b ↦ if b = 0 then ![Real.sqrt (1 / 2)] else 0
    IsDiscreteSBPOperator wΩ D Q E wbdy nVec ∧ IsNodalRestriction E ∧
      P.IsSymm ∧ (∀ v, C v + (C v)ᵀ = 0) ∧
      (∀ t ≥ (0 : ℝ), ∀ b i, 0 ≤ lamPos t b i) ∧
      (∀ t ≥ (0 : ℝ), ∀ b j, lamNeg t b j ≤ 0) ∧
      (∀ t ≥ (0 : ℝ), ∀ b, StrongRCondition (R t b)) ∧
      (∀ t ≥ (0 : ℝ), ∀ b, SCondition (R t b) (S t b)) ∧
      SolvesSemiDiscreteScheme P A C D
        (fun t ↦ discreteLiftingOp wΩ E wbdy fun b ↦
          boundaryNodeLiftingTerm (JNeg t b) (Tinv t b) (sqrtDiagMat (-lamNeg t b))
            (lamPos t b) (lamNeg t b) (R t b) (S t b) (wPos t b) (wNeg t b) (G t b)) U F ∧
      (∀ t ≥ (0 : ℝ), discreteEnergyNormSq P wΩ U t ≤
        discreteEnergyNormSq P wΩ (fun _ ↦ F) 0 +
          2 * ∫ τ in (0 : ℝ)..t, ∑ b : Fin 2, wbdy b * (G τ b ⬝ᵥ G τ b)) ∧
      0 < discreteEnergyNormSq P wΩ U 0 ∧ G 0 0 ≠ 0 := by
  intro P A C wΩ D Q E wbdy nVec JNeg Tinv lamPos lamNeg U F wPos wNeg R S G
  have hSBP : IsDiscreteSBPOperator wΩ D Q E wbdy nVec :=
    isDiscreteSBPOperator_of_isFSBPOperator isFSBPOperator_trapezoidal
  have hE : IsNodalRestriction E := isNodalRestriction_boundaryRestriction (M := 2) (by omega)
  have hP : P.IsSymm := Matrix.isSymm_one
  have hC : ∀ v, C v + (C v)ᵀ = 0 := fun _ ↦ by simp [C]
  have hPos : ∀ t ≥ (0 : ℝ), ∀ b i, 0 ≤ lamPos t b i := fun _ _ b i ↦ by
    fin_cases b <;> fin_cases i <;> norm_num [lamPos]
  have hNeg : ∀ t ≥ (0 : ℝ), ∀ b j, lamNeg t b j ≤ 0 := fun _ _ b j ↦ by
    fin_cases b <;> fin_cases j <;> norm_num [lamNeg]
  have hR : ∀ t ≥ (0 : ℝ), ∀ b, StrongRCondition (R t b) := fun _ _ _ ↦ by
    rw [strongRCondition_iff]
    simpa [R] using (Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef)
  have hS : ∀ t ≥ (0 : ℝ), ∀ b, SCondition (R t b) (S t b) := fun t ht b ↦ by
    rw [sCondition_iff_inv (hR t ht b)]
    rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
    · have h0 : 1 - (S t 0)ᵀ * S t 0 - ((R t 0)ᵀ * S t 0)ᵀ * (1 - (R t 0)ᵀ * R t 0)⁻¹ *
          ((R t 0)ᵀ * S t 0) = 0 := by
        ext i j; fin_cases i; fin_cases j
        simp [R, S, Matrix.mul_apply]
      rw [h0]; exact Matrix.PosSemidef.zero
    · simpa [R, S] using (Matrix.PosSemidef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef)
  have hU : Differentiable ℝ U := differentiable_const _
  have hG : Continuous G := continuous_const
  have hExtrU : ∀ t b, boundaryNodeExtract E (U t) b = fun _ ↦ (1 : ℝ) := fun t b ↦ by
    ext a; fin_cases a; fin_cases b <;>
      simp [boundaryNodeExtract_apply, E, boundaryRestriction_apply, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_two, U]
  have hwNeg : ∀ t ≥ (0 : ℝ), ∀ b,
      wNeg t b = (JNeg t b * Tinv t b) *ᵥ boundaryNodeExtract E (U t) b := fun t _ b ↦ by
    ext a; fin_cases a; fin_cases b
    · simp [wNeg, JNeg, Tinv]
    · simp [wNeg, JNeg, Tinv]
  have hsplit : ∀ t ≥ (0 : ℝ), ∀ b,
      boundaryNodeExtract E (U t) b ⬝ᵥ
          ((∑ i : Fin 1, nVec i b • A i (boundaryNodeExtract E (U t) b)) *ᵥ
            boundaryNodeExtract E (U t) b) =
        wPos t b ⬝ᵥ (Matrix.diagonal (lamPos t b) *ᵥ wPos t b) +
          wNeg t b ⬝ᵥ (Matrix.diagonal (lamNeg t b) *ᵥ wNeg t b) := fun t _ b ↦ by
    dsimp only [wPos, wNeg]; rw [hExtrU t b]
    fin_cases b <;> dsimp only <;>
      simp [lamPos, lamNeg, nVec, A, dotProduct, Matrix.mulVec]; norm_num
  have hsol : SolvesSemiDiscreteScheme P A C D
      (fun t ↦ discreteLiftingOp wΩ E wbdy fun b ↦
        boundaryNodeLiftingTerm (JNeg t b) (Tinv t b) (sqrtDiagMat (-lamNeg t b))
          (lamPos t b) (lamNeg t b) (R t b) (S t b) (wPos t b) (wNeg t b) (G t b)) U F := by
    refine ⟨rfl, fun t _ ↦ ?_⟩
    have hdt : deriv U t = 0 := by
      change deriv (fun _ : ℝ ↦ F) t = 0
      exact deriv_const t F
    have hDAU : ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ D 0) *ᵥ
        (blockDiagInject (fun m ↦ A 0 (nodalState (U t) m)) *ᵥ U t) = 0 := by
      ext ⟨a, m⟩; fin_cases a
      have hvec : blockDiagInject (fun m ↦ A 0 (nodalState (U t) m)) *ᵥ U t =
          fun _ ↦ (1 / 2 : ℝ) := by
        ext ⟨a', m'⟩; fin_cases a'
        rw [blockDiagInject_mulVec]; fin_cases m' <;> simp [A, U, Matrix.mulVec, dotProduct]
      rw [hvec]
      fin_cases m <;>
        simp [D, trapezoidalDiff_def, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          Fin.sum_univ_two]
    have hDU : ((1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ D 0) *ᵥ U t = 0 := by
      ext ⟨a, m⟩; fin_cases a; fin_cases m <;>
        simp [D, trapezoidalDiff_def, U, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
          Fin.sum_univ_two]
    have hLC0 : (fun b ↦ boundaryNodeLiftingTerm (JNeg t b) (Tinv t b) (sqrtDiagMat (-lamNeg t b))
        (lamPos t b) (lamNeg t b) (R t b) (S t b) (wPos t b) (wNeg t b) (G t b)) = 0 := by
      ext b a; fin_cases a; fin_cases b
      · have hsq : Real.sqrt (-(-1 / 2 : ℝ)) = Real.sqrt (1 / 2) := by norm_num
        simp [boundaryNodeLiftingTerm, sqrtDiagMat_def, lamNeg, wNeg, hExtrU, R, S, G,
          Matrix.mulVec, dotProduct, hsq]
      · simp [boundaryNodeLiftingTerm, JNeg]
    have hC0 : blockDiagInject (fun m ↦ C (nodalState (U t) m)) *ᵥ U t = 0 := by
      ext ⟨a, m⟩; rw [blockDiagInject_mulVec]; simp [C]
    have hLD0 : discreteLiftingOp wΩ E wbdy (fun b ↦
        boundaryNodeLiftingTerm (JNeg t b) (Tinv t b) (sqrtDiagMat (-lamNeg t b))
          (lamPos t b) (lamNeg t b) (R t b) (S t b) (wPos t b) (wNeg t b) (G t b)) = 0 := by
      rw [discreteLiftingOp_def]
      have hLC0' : (fun p : Fin 2 × Fin 1 ↦
          boundaryNodeLiftingTerm (JNeg t p.1) (Tinv t p.1) (sqrtDiagMat (-lamNeg t p.1))
            (lamPos t p.1) (lamNeg t p.1) (R t p.1) (S t p.1) (wPos t p.1) (wNeg t p.1)
            (G t p.1) p.2) = 0 := by
        ext ⟨b, a⟩
        exact congr_fun (congr_fun hLC0 b) a
      rw [hLC0', Matrix.mulVec_zero, Matrix.mulVec_zero]
    dsimp only
    rw [hdt, Matrix.mulVec_zero, zero_add, Fin.sum_univ_one, hDAU, hDU, Matrix.mulVec_zero,
      add_zero, hC0, zero_add, hLD0, add_zero]
  have hstab : ∀ t ≥ (0 : ℝ), discreteEnergyNormSq P wΩ U t ≤
      discreteEnergyNormSq P wΩ (fun _ ↦ F) 0 +
        2 * ∫ τ in (0 : ℝ)..t, ∑ b : Fin 2, wbdy b * (G τ b ⬝ᵥ G τ b) :=
    fun t ht ↦ semiDiscrete_strongly_nonlinear_stable hP hC hSBP hE JNeg Tinv lamPos
      lamNeg wPos wNeg R S G hU hG hPos hNeg hR hS hwNeg hsplit hsol ht
  have he0 : 0 < discreteEnergyNormSq P wΩ U 0 := by
    simp [discreteEnergyNormSq_def, wΩ, trapezoidalWeights_def, U, P, dotProduct,
      Fintype.sum_prod_type, Matrix.mulVec, Fin.sum_univ_two]
  have hGne : G 0 0 ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    simp only [G, ↓reduceIte, Pi.zero_apply, Matrix.cons_val_zero] at h0
    have hpos : (0 : ℝ) < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
    linarith
  exact ⟨hSBP, hE, hP, hC, hPos, hNeg, hR, hS, hsol, hstab, he0, hGne⟩

end TrapezoidalWitness

/-! ### 5. 1D Scalar SBP-SAT Eigenvalue Localization (Subsection 2.3) -/

section Scalar1DEigenvalueLocalization

/-- Left-boundary projection matrix `E = diag(1, 0, ..., 0)` on `Fin M`. -/
@[expose] def leftBdyProj (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal (fun i : Fin M ↦ if i.1 = 0 then 1 else 0)

theorem leftBdyProj_def (M : ℕ) :
    leftBdyProj M = Matrix.diagonal (fun i : Fin M ↦ if i.1 = 0 then 1 else 0) := rfl

private theorem leftBdyProj_isSymm (M : ℕ) : (leftBdyProj M).IsSymm :=
  Matrix.isSymm_diagonal _

/-- 1D scalar SBP-SAT spatial operator `P⁻¹ ((Q + E) A + A (Q + E))` (Eq. (2.15)). -/
@[expose] def scalar1DSatOp {M : ℕ} (p a : Fin M → ℝ) (Q : Matrix (Fin M) (Fin M) ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  (Matrix.diagonal p)⁻¹ *
    ((Q + leftBdyProj M) * Matrix.diagonal a + Matrix.diagonal a * (Q + leftBdyProj M))

theorem scalar1DSatOp_def {M : ℕ} (p a : Fin M → ℝ) (Q : Matrix (Fin M) (Fin M) ℝ) :
    scalar1DSatOp p a Q = (Matrix.diagonal p)⁻¹ *
      ((Q + leftBdyProj M) * Matrix.diagonal a + Matrix.diagonal a * (Q + leftBdyProj M)) := rfl

/-- Reduction of the weakly-enforced 1D scalar SBP-SAT operator with `b = √a u`, `σ = √a`, and
`G = 0` (Eq. (2.14) to Eq. (2.15)): using `D = P⁻¹ Q` and commutativity of diagonal matrices
`P⁻¹`, `√A`, `A`, and `E`, the spatial operator equals `P⁻¹ ((Q + E) A + A (Q + E))`. -/
theorem scalar1D_sbp_sat_operator_eq {M : ℕ} {p a : Fin M → ℝ}
    (hp : ∀ i, 0 < p i) (ha : ∀ i, 0 ≤ a i) (Q : Matrix (Fin M) (Fin M) ℝ) :
    let Pinv := (Matrix.diagonal p)⁻¹
    let D := Pinv * Q
    let A := Matrix.diagonal a
    let E := leftBdyProj M
    D * A + A * D + Pinv * ((2 : ℝ) • (sqrtDiagMat a * E * sqrtDiagMat a)) =
      scalar1DSatOp p a Q := by
  intro Pinv D A E
  have hPinv : Pinv = Matrix.diagonal (fun i ↦ (p i)⁻¹) :=
    inv_diagonal_eq (fun i ↦ (hp i).ne')
  have hcomm_AP : A * Pinv = Pinv * A := by
    rw [hPinv]; dsimp only [A]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; ring
  have hsqrt_E : sqrtDiagMat a * E * sqrtDiagMat a = E * A := by
    dsimp only [E, A]; rw [leftBdyProj_def, sqrtDiagMat_def]
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    calc Real.sqrt (a i) * (if i.1 = 0 then (1 : ℝ) else 0) * Real.sqrt (a i)
        = (if i.1 = 0 then (1 : ℝ) else 0) * (Real.sqrt (a i) * Real.sqrt (a i)) := by ring
      _ = (if i.1 = 0 then (1 : ℝ) else 0) * a i := by rw [Real.mul_self_sqrt (ha i)]
  have hcomm_EA : E * A = A * E := by
    dsimp only [E, A]
    rw [leftBdyProj_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; ring
  calc D * A + A * D + Pinv * ((2 : ℝ) • (sqrtDiagMat a * E * sqrtDiagMat a))
      = Pinv * (Q * A) + (A * Pinv) * Q + Pinv * ((2 : ℝ) • (E * A)) := by
        simp only [D, Matrix.mul_assoc, hsqrt_E]
    _ = Pinv * (Q * A) + Pinv * (A * Q) + Pinv * (E * A + A * E) := by
        rw [hcomm_AP, Matrix.mul_assoc, two_smul]
        nth_rw 2 [hcomm_EA]
    _ = Pinv * ((Q + E) * A + A * (Q + E)) := by
        simp only [Matrix.add_mul, Matrix.mul_add]
        abel
    _ = scalar1DSatOp p a Q := rfl

/-- Boundary matrix cancellation `B + 2 E = diag(1, 0, ..., 0, 1)` for `2 ≤ M`. -/
theorem sbpBoundaryOp_add_two_leftBdyProj {M : ℕ} (hM : 2 ≤ M) :
    sbpBoundaryOp M + (2 : ℝ) • leftBdyProj M =
      Matrix.diagonal (fun i : Fin M ↦ if i.1 = 0 ∨ i.1 = M - 1 then 1 else 0) := by
  rw [sbpBoundaryOp_eq_diagonal hM, leftBdyProj_def]
  ext i j; by_cases hij : i = j
  · subst hij
    by_cases hi0 : i.1 = 0
    · have hiN : i.1 ≠ M - 1 := by omega
      simp [hi0]; norm_num
    · by_cases hiN : i.1 = M - 1
      · have hM0 : M - 1 ≠ 0 := by omega
        simp [hiN, hM0]
      · simp [hi0, hiN]
  · simp [hij]

private lemma star_dotProduct_diagonal_ofReal {M : ℕ} (d : Fin M → ℝ) (x : Fin M → ℂ) :
    star x ⬝ᵥ ((Matrix.diagonal d).map Complex.ofReal *ᵥ x) =
      ((∑ i : Fin M, d i * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.diagonal_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp only [↓reduceIte, Pi.star_apply, Complex.star_def]
  have hmul : (starRingEnd ℂ) (x i) * ((d i : ℂ) * x i) =
      (d i : ℂ) * ((starRingEnd ℂ) (x i) * x i) := by
    ring
  rw [hmul, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]

private lemma star_dotProduct_add_transpose_ofReal {M : ℕ}
    (B : Matrix (Fin M) (Fin M) ℝ) (x : Fin M → ℂ) :
    star x ⬝ᵥ ((B + Bᵀ).map Complex.ofReal *ᵥ x) =
      (star x ⬝ᵥ (B.map Complex.ofReal *ᵥ x)) +
        star (star x ⬝ᵥ (B.map Complex.ofReal *ᵥ x)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Matrix.add_apply, Matrix.transpose_apply,
    Pi.star_apply, Complex.star_def, Complex.ofReal_add]
  have h1 : (∑ i : Fin M, (starRingEnd ℂ) (x i) *
        ∑ j : Fin M, ((B i j : ℂ) + (B j i : ℂ)) * x j) =
      (∑ i : Fin M, (starRingEnd ℂ) (x i) * ∑ j : Fin M, (B i j : ℂ) * x j) +
        (∑ i : Fin M, (starRingEnd ℂ) (x i) * ∑ j : Fin M, (B j i : ℂ) * x j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1]; congr 1
  simp only [map_sum, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
    RingHom.id_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Energy-norm eigenvalue relation (Eq. (2.16)):
`P⁻¹ ((Q + E) A + A (Q + E)) x = λ x` implies
`x* ((Q + E) A + A (Q + E)) x = λ (x* P x)`. -/
theorem scalar1D_sbp_sat_eigenvalue_mul_eq {M : ℕ} {p a : Fin M → ℝ}
    (hp : ∀ i, 0 < p i) (Q : Matrix (Fin M) (Fin M) ℝ) {lam : ℂ} {x : Fin M → ℂ}
    (heig : (scalar1DSatOp p a Q).map Complex.ofReal *ᵥ x = lam • x) :
    star x ⬝ᵥ (((Q + leftBdyProj M) * Matrix.diagonal a +
          Matrix.diagonal a * (Q + leftBdyProj M)).map Complex.ofReal *ᵥ x) =
      lam * (star x ⬝ᵥ ((Matrix.diagonal p).map Complex.ofReal *ᵥ x)) := by
  let S := (Q + leftBdyProj M) * Matrix.diagonal a + Matrix.diagonal a * (Q + leftBdyProj M)
  have hPS : Matrix.diagonal p * scalar1DSatOp p a Q = S := by
    rw [scalar1DSatOp_def, ← Matrix.mul_assoc, diagonal_mul_inv_diagonal (fun i ↦ (hp i).ne'),
      Matrix.one_mul]
  have hPS_map : (Matrix.diagonal p).map Complex.ofReal *
      (scalar1DSatOp p a Q).map Complex.ofReal = S.map Complex.ofReal := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply, ← hPS]
    push_cast; rfl
  have hmul : S.map Complex.ofReal *ᵥ x = lam • ((Matrix.diagonal p).map Complex.ofReal *ᵥ x) := by
    rw [← hPS_map, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]
  rw [hmul, dotProduct_smul, smul_eq_mul]

/-- Conjugate-transpose identity for the 1D scalar SBP-SAT eigenvalue equation (Eq. (2.17)):
`x* ((Q + Qᵀ + 2 E) A + A (Q + Qᵀ + 2 E)) x = 2 Re(λ) ‖x‖_P^2`, which equals
`2 (a₀ |x₀|² + a_{M-1} |x_{M-1}|²)` when `2 ≤ M` and `Q + Qᵀ = sbpBoundaryOp M`. -/
theorem scalar1D_sbp_sat_eigenvalue_re_identity {M : ℕ} (hM : 2 ≤ M) {p a : Fin M → ℝ}
    (hp : ∀ i, 0 < p i) {Q : Matrix (Fin M) (Fin M) ℝ} (hQ : Q + Qᵀ = sbpBoundaryOp M)
    {lam : ℂ} {x : Fin M → ℂ}
    (heig : (scalar1DSatOp p a Q).map Complex.ofReal *ᵥ x = lam • x) :
    star x ⬝ᵥ (((Q + Qᵀ + (2 : ℝ) • leftBdyProj M) * Matrix.diagonal a +
          Matrix.diagonal a * (Q + Qᵀ + (2 : ℝ) • leftBdyProj M)).map Complex.ofReal *ᵥ x) =
        ((2 * lam.re * (∑ i : Fin M, p i * ‖x i‖ ^ 2) : ℝ) : ℂ) ∧
      2 * (a ⟨0, by omega⟩ * ‖x ⟨0, by omega⟩‖ ^ 2 +
          a ⟨M - 1, by omega⟩ * ‖x ⟨M - 1, by omega⟩‖ ^ 2) =
        2 * lam.re * (∑ i : Fin M, p i * ‖x i‖ ^ 2) := by
  let B := (Q + leftBdyProj M) * Matrix.diagonal a + Matrix.diagonal a * (Q + leftBdyProj M)
  have hBT : B + Bᵀ = (Q + Qᵀ + (2 : ℝ) • leftBdyProj M) * Matrix.diagonal a +
      Matrix.diagonal a * (Q + Qᵀ + (2 : ℝ) • leftBdyProj M) := by
    dsimp only [B]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, (Matrix.isSymm_diagonal a).eq,
      (leftBdyProj_isSymm M).eq]
    simp only [Matrix.add_mul, Matrix.mul_add, two_smul]
    abel_nf
  have hadd := star_dotProduct_add_transpose_ofReal B x
  rw [hBT] at hadd
  have hmul := scalar1D_sbp_sat_eigenvalue_mul_eq hp Q heig
  have hnorm : star x ⬝ᵥ ((Matrix.diagonal p).map Complex.ofReal *ᵥ x) =
      ((∑ i : Fin M, p i * ‖x i‖ ^ 2 : ℝ) : ℂ) :=
    star_dotProduct_diagonal_ofReal p x
  have hnorm_re : ((∑ i : Fin M, p i * ‖x i‖ ^ 2 : ℝ) : ℂ) =
      ↑(∑ i : Fin M, p i * ‖x i‖ ^ 2) := rfl
  have hrhs : (star x ⬝ᵥ (B.map Complex.ofReal *ᵥ x)) +
      star (star x ⬝ᵥ (B.map Complex.ofReal *ᵥ x)) =
      ((2 * lam.re * (∑ i : Fin M, p i * ‖x i‖ ^ 2) : ℝ) : ℂ) := by
    rw [hmul, hnorm]
    have hconj : star (lam * (↑(∑ i : Fin M, p i * ‖x i‖ ^ 2) : ℂ)) =
        (starRingEnd ℂ) lam * ↑(∑ i : Fin M, p i * ‖x i‖ ^ 2) := by
      rw [Complex.star_def, map_mul, Complex.conj_ofReal]
    rw [hconj, ← add_mul, Complex.add_conj]
    push_cast; ring
  have hid1 : star x ⬝ᵥ (((Q + Qᵀ + (2 : ℝ) • leftBdyProj M) * Matrix.diagonal a +
        Matrix.diagonal a * (Q + Qᵀ + (2 : ℝ) • leftBdyProj M)).map Complex.ofReal *ᵥ x) =
      ((2 * lam.re * (∑ i : Fin M, p i * ‖x i‖ ^ 2) : ℝ) : ℂ) :=
    hadd.trans hrhs
  have hmat : (Q + Qᵀ + (2 : ℝ) • leftBdyProj M) * Matrix.diagonal a +
      Matrix.diagonal a * (Q + Qᵀ + (2 : ℝ) • leftBdyProj M) =
      Matrix.diagonal (fun i : Fin M ↦
        if i.1 = 0 ∨ i.1 = M - 1 then 2 * a i else 0) := by
    rw [hQ, sbpBoundaryOp_add_two_leftBdyProj hM, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij]
    split_ifs <;> ring
  have hlhs_real : star x ⬝ᵥ (((Q + Qᵀ + (2 : ℝ) • leftBdyProj M) * Matrix.diagonal a +
        Matrix.diagonal a * (Q + Qᵀ + (2 : ℝ) • leftBdyProj M)).map Complex.ofReal *ᵥ x) =
      ((2 * (a ⟨0, by omega⟩ * ‖x ⟨0, by omega⟩‖ ^ 2 +
          a ⟨M - 1, by omega⟩ * ‖x ⟨M - 1, by omega⟩‖ ^ 2) : ℝ) : ℂ) := by
    rw [hmat, star_dotProduct_diagonal_ofReal]
    congr 1
    have hne : (⟨0, by omega⟩ : Fin M) ≠ ⟨M - 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    have hsum : (∑ i : Fin M, (if i.1 = 0 ∨ i.1 = M - 1 then 2 * a i else 0) * ‖x i‖ ^ 2) =
        (∑ i ∈ ({⟨0, by omega⟩, ⟨M - 1, by omega⟩} : Finset (Fin M)),
          (if i.1 = 0 ∨ i.1 = M - 1 then 2 * a i else 0) * ‖x i‖ ^ 2) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hi0 : i.1 ≠ 0 := fun h ↦ hi (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
      have hiN : i.1 ≠ M - 1 := fun h ↦
        hi (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
      simp [hi0, hiN]
    rw [hsum, Finset.sum_pair hne]
    simp only [true_or, ↓reduceIte, or_true]
    ring
  have hid2 : 2 * (a ⟨0, by omega⟩ * ‖x ⟨0, by omega⟩‖ ^ 2 +
      a ⟨M - 1, by omega⟩ * ‖x ⟨M - 1, by omega⟩‖ ^ 2) =
      2 * lam.re * (∑ i : Fin M, p i * ‖x i‖ ^ 2) := by
    exact Complex.ofReal_injective (hlhs_real.symm.trans hid1)
  exact ⟨hid1, hid2⟩

/-- **1D scalar SBP-SAT eigenvalue localization (Subsection 2.3)**: for `2 ≤ M`, positive diagonal
quadrature `p`, SBP stiffness matrix `Q + Qᵀ = sbpBoundaryOp M`, and nonnegative wave speeds `a`,
every complex eigenvalue `λ` with nonzero eigenvector `x` of `P⁻¹ ((Q + E) A + A (Q + E))`
satisfies `0 ≤ λ.re`. -/
theorem scalar1D_sbp_sat_eigenvalue_re_nonneg {M : ℕ} (hM : 2 ≤ M) {p a : Fin M → ℝ}
    (hp : ∀ i, 0 < p i) (ha : ∀ i, 0 ≤ a i) {Q : Matrix (Fin M) (Fin M) ℝ}
    (hQ : Q + Qᵀ = sbpBoundaryOp M) {lam : ℂ} {x : Fin M → ℂ} (hx : x ≠ 0)
    (heig : (scalar1DSatOp p a Q).map Complex.ofReal *ᵥ x = lam • x) :
    0 ≤ lam.re := by
  have hnorm_pos : 0 < ∑ i : Fin M, p i * ‖x i‖ ^ 2 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin M, x i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hp i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ _, ?_⟩
    exact mul_pos (hp i₀) (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
  have hid := (scalar1D_sbp_sat_eigenvalue_re_identity hM hp hQ heig).2
  have hlhs_nonneg : 0 ≤ 2 * (a ⟨0, by omega⟩ * ‖x ⟨0, by omega⟩‖ ^ 2 +
      a ⟨M - 1, by omega⟩ * ‖x ⟨M - 1, by omega⟩‖ ^ 2) := by
    refine mul_nonneg (by norm_num) (add_nonneg ?_ ?_)
    · exact mul_nonneg (ha _) (sq_nonneg _)
    · exact mul_nonneg (ha _) (sq_nonneg _)
  have hprod : 0 ≤ lam.re * (∑ i : Fin M, p i * ‖x i‖ ^ 2) := by linarith
  exact (mul_nonneg_iff_of_pos_right hnorm_pos).mp hprod

/-- `Module.End.HasEigenvalue` formulation of `scalar1D_sbp_sat_eigenvalue_re_nonneg`:
every complex eigenvalue `λ` of `P⁻¹ ((Q + E) A + A (Q + E))` has `0 ≤ λ.re`. -/
theorem scalar1D_sbp_sat_hasEigenvalue_re_nonneg {M : ℕ} (hM : 2 ≤ M) {p a : Fin M → ℝ}
    (hp : ∀ i, 0 < p i) (ha : ∀ i, 0 ≤ a i) {Q : Matrix (Fin M) (Fin M) ℝ}
    (hQ : Q + Qᵀ = sbpBoundaryOp M) {lam : ℂ}
    (hlam : Module.End.HasEigenvalue
      (Matrix.toLin' ((scalar1DSatOp p a Q).map Complex.ofReal)) lam) :
    0 ≤ lam.re := by
  obtain ⟨x, hx_mem, hx_ne⟩ := hlam.exists_hasEigenvector
  have heig : (scalar1DSatOp p a Q).map Complex.ofReal *ᵥ x = lam • x := by
    simpa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] using hx_mem
  exact scalar1D_sbp_sat_eigenvalue_re_nonneg hM hp ha hQ hx_ne heig

/-- Concrete complex eigenvalue non-vacuity witness on the 2-node trapezoidal SBP operator:
for `p = trapezoidalWeights`, `Q = stiffnessMatrix trapezoidalWeights trapezoidalDiff`, and
`a = ![1, 1]`, `λ = 2 + 2i` is an eigenvalue with eigenvector `x = ![1, i]` and `Re(λ) = 2 ≥ 0`. -/
theorem trapezoidalScalar1DEigenvalueWitness :
    let p : Fin 2 → ℝ := trapezoidalWeights
    let Q : Matrix (Fin 2) (Fin 2) ℝ := stiffnessMatrix trapezoidalWeights trapezoidalDiff
    let a : Fin 2 → ℝ := ![1, 1]
    let lam : ℂ := 2 + 2 * Complex.I
    let x : Fin 2 → ℂ := ![1, Complex.I]
    (∀ i, 0 < p i) ∧ (∀ i, 0 ≤ a i) ∧ Q + Qᵀ = sbpBoundaryOp 2 ∧
      x ≠ 0 ∧ (scalar1DSatOp p a Q).map Complex.ofReal *ᵥ x = lam • x ∧
      0 ≤ lam.re ∧ lam.re = 2 := by
  intro p Q a lam x
  have hSBP := isFSBPOperator_trapezoidal
  have hp : ∀ i, 0 < p i := hSBP.weight_pos
  have ha : ∀ i, 0 ≤ a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hQ : Q + Qᵀ = sbpBoundaryOp 2 := hSBP.sbp_eq
  have hx : x ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    simp [x] at h0
  have hmat : scalar1DSatOp p a Q = Matrix.of ![![2, 2], ![-2, 2] ] := by
    have hPinv : (Matrix.diagonal p)⁻¹ = Matrix.diagonal ![2, 2] := by
      rw [inv_diagonal_eq (fun i ↦ (hp i).ne')]
      congr 1; ext i; fin_cases i <;> norm_num [p, trapezoidalWeights_def]
    rw [scalar1DSatOp_def, hPinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, a, leftBdyProj_def, stiffnessMatrix_def, trapezoidalWeights_def,
        trapezoidalDiff_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have heig : (scalar1DSatOp p a Q).map Complex.ofReal *ᵥ x = lam • x := by
    rw [hmat]
    ext i; fin_cases i
    · simp [x, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · apply Complex.ext <;> simp [x, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hre : lam.re = 2 := by simp [lam]
  exact ⟨hp, ha, hQ, hx, heig, scalar1D_sbp_sat_eigenvalue_re_nonneg (by omega) hp ha hQ hx heig,
    hre⟩

end Scalar1DEigenvalueLocalization

end Papers.arxiv_2306_01297

