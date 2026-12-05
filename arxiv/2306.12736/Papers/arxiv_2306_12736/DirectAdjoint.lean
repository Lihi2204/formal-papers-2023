module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Bünger, Roland Herzog, Andreas
   Naumann, and Martin Stoll, "Uncertainty Propagation of Initial Conditions in Thermal Models",
   arXiv:2306.12736 (v1), https://arxiv.org/abs/2306.12736. Original paper copyright (c) 2023
   Alexandra Bünger, Roland Herzog, Andreas Naumann, and Martin Stoll, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2306_12736.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Direct Adjoint Sensitivity Analysis and Implicit-Euler Discretization

This module formalizes Section 4.1 (*Direct Approximation*) of `arXiv:2306.12736v1` (*Uncertainty
Propagation of Initial Conditions in Thermal Models* by Alexandra Bünger, Roland Herzog, Andreas
Naumann, and Martin Stoll), establishing the continuous and discrete adjoint representations of the
linearized parameter-to-observable map $F$:

1. **Continuous matrix-valued adjoint final value problem (FVP)**: time differentiability, ODE
   satisfaction $\mathcal{M}^{\mathsf{T}} \dot{S}(t) = \mathcal{K} S(t)$, terminal condition
   $\mathcal{M}^{\mathsf{T}} S(T) = -C^{\mathsf{T}}$, and global uniqueness of
   `Papers.«arxiv-2306.12736».adjointSensitivityMatrix`.
2. **Continuous output sensitivities and stacked linearized map**: the exact adjoint-to-forward
   duality identity $-S(T - t)^{\mathsf{T}} \mathcal{M} = C \exp(-t \mathcal{M}^{-1}\mathcal{K})$
   for symmetric $\mathcal{K}$, the Fréchet derivative of $x_0 \mapsto C x(t_s; x_0)$, and both
   block-row and Kronecker-sum representations of `Papers.«arxiv-2306.12736».linearParamToObs`.
3. **Implicit-Euler discrete adjoint FVP**: symmetric positive definiteness of
   $\mathcal{M}^{\mathsf{T}} + \tau \mathcal{K}$, explicit backward-stepping operator
   `Papers.«arxiv-2306.12736».discreteAdjoint`, existence and uniqueness for the repaired
   implicit-Euler adjoint FVP, stacked discrete operator
   `Papers.«arxiv-2306.12736».stackedDiscreteAdjoint`, and exact block duality with the forward
   implicit-Euler transition powers $C ((\tau \mathcal{K} + \mathcal{M})^{-1} \mathcal{M})^s$,
   together with specializations to `Papers.«arxiv-2306.12736».ThermalGalerkin` and concrete
   counterexamples for the unamended display.

## Main declarations

* `Papers.«arxiv-2306.12736».hasDerivAt_adjointSensitivityMatrix`,
  `Papers.«arxiv-2306.12736».transpose_mul_deriv_adjointSensitivityMatrix`,
  `Papers.«arxiv-2306.12736».transpose_mul_adjointSensitivityMatrix_terminal`,
  `Papers.«arxiv-2306.12736».eq_adjointSensitivityMatrix_of_fvp`,
  `Papers.«arxiv-2306.12736».adjointSensitivityMatrix_fvp_iff`: existence and uniqueness of the
  continuous adjoint sensitivity matrix FVP.
* `Papers.«arxiv-2306.12736».neg_transpose_adjointSensitivityMatrix_mul`,
  `Papers.«arxiv-2306.12736».hasFDerivAt_output_initial`,
  `Papers.«arxiv-2306.12736».linearParamToObs_eq_neg_adjoint`,
  `Papers.«arxiv-2306.12736».linearParamToObs_eq_neg_sum_kronecker`,
  `Papers.«arxiv-2306.12736».hasFDerivAt_paramToObsMap_eq_neg_adjoint`: continuous output Jacobian
  and stacked Kronecker-sum sensitivity formulas.
* `Papers.«arxiv-2306.12736».posDef_transpose_add_smul`,
  `Papers.«arxiv-2306.12736».isUnit_det_transpose_add_smul`,
  `Papers.«arxiv-2306.12736».discreteAdjoint`,
  `Papers.«arxiv-2306.12736».discreteAdjoint_iff_repaired_euler`,
  `Papers.«arxiv-2306.12736».stackedDiscreteAdjoint`,
  `Papers.«arxiv-2306.12736».stackedDiscreteAdjoint_eq_neg_sum_kronecker`,
  `Papers.«arxiv-2306.12736».stackedDiscreteAdjoint_block_eq`,
  `Papers.«arxiv-2306.12736».repaired_euler_block_eq`: repaired implicit-Euler discrete adjoint FVP
  and exact discrete adjoint-to-forward block duality.
* `Papers.«arxiv-2306.12736».ThermalGalerkin.linearParamToObs_eq_neg_adjoint`,
  `Papers.«arxiv-2306.12736».ThermalGalerkin.discreteAdjoint_iff_repaired_euler`,
  `Papers.«arxiv-2306.12736».ThermalGalerkin.stackedDiscreteAdjoint_block_eq`: specializations to
  general multi-component coupled thermal Galerkin discretizations.
* `Papers.«arxiv-2306.12736».not_exists_unamended_discreteAdjoint_of_eq`,
  `Papers.«arxiv-2306.12736».not_exists_unamended_discreteAdjoint_one`,
  `Papers.«arxiv-2306.12736».unamended_terminal_ne_forward_zero`,
  `Papers.«arxiv-2306.12736».unamended_terminal_counterexample_spd`,
  `Papers.«arxiv-2306.12736».unamended_step_counterexample_spd`,
  `Papers.«arxiv-2306.12736».exists_unamended_step_solution_spd`,
  `Papers.«arxiv-2306.12736».adjointTestComponent`,
  `Papers.«arxiv-2306.12736».adjointTestGalerkin`: counterexamples witnessing the sign and
  terminal-condition statement discrepancies in the unamended discrete adjoint display, both at the
  matrix level and on inhabited `ThermalGalerkin` models.

## Source correspondence

Corresponds to Section 4.1 (`\label{sub:direct_approximation}`, lines 620–705) of
`main.tex` (`arXiv:2306.12736v1`):
* `\label{eq:sensitivity}`, `\label{eq:sensitivity:factors}` (lines 647–663):
  `hasDerivAt_adjointSensitivityMatrix`, `transpose_mul_deriv_adjointSensitivityMatrix`,
  `transpose_mul_adjointSensitivityMatrix_terminal`, `eq_adjointSensitivityMatrix_of_fvp`,
  `adjointSensitivityMatrix_fvp_iff`.
* `\label{eq:sensitivity:initial}` (lines 664–673): `neg_transpose_adjointSensitivityMatrix_mul`,
  `hasFDerivAt_output_initial`, `fderiv_output_initial`.
* `\label{eq:derivative:continous}` (lines 674–691): `linearParamToObs_eq_neg_adjoint`,
  `linearParamToObs_eq_neg_sum_kronecker`, `hasFDerivAt_paramToObsMap_eq_neg_adjoint`.
* `\label{eq:fully_discrete_adjoint_problem}` (lines 692–705): `posDef_transpose_add_smul`,
  `discreteAdjoint`, `discreteAdjoint_iff_repaired_euler`, `stackedDiscreteAdjoint`,
  `stackedDiscreteAdjoint_eq_neg_sum_kronecker`, `stackedDiscreteAdjoint_block_eq`,
  `repaired_euler_block_eq`, and the Section 4.1 discrepancy counterexamples.
-/

public section

open Matrix
open scoped Kronecker

namespace Papers.arxiv_2306_12736

attribute [local instance] ThermalComponent.instNormedH ThermalComponent.instInnerH
  ThermalComponent.instAddCommGroupV ThermalComponent.instModuleV
  ThermalComponent.instNormedGEnv ThermalComponent.instInnerGEnv
  ThermalInterface.instNormedG ThermalInterface.instInnerG

/-! ### Private Entrywise TVS Calculus Helpers for Arbitrary Index Types -/

section MatrixCalculusHelpers

private lemma hasDerivAt_matrix_iff {l m : Type*} {F : ℝ → Matrix l m ℝ} {F' : Matrix l m ℝ}
    {t : ℝ} :
    HasDerivAt F F' t ↔ ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' i j) t :=
  (hasDerivAt_iff_hasFDerivAt.trans hasFDerivAt_iff_isLittleOTVS).trans <|
    (Asymptotics.isLittleOTVS_pi (E := fun _ : l ↦ m → ℝ)
      (f := fun s i j ↦ F s i j - F t i j - (s - t) * F' i j) (g := fun s ↦ s - t)).trans <|
      forall_congr' fun i ↦
        (Asymptotics.isLittleOTVS_pi (E := fun _ : m ↦ ℝ)
          (f := fun s j ↦ F s i j - F t i j - (s - t) * F' i j) (g := fun s ↦ s - t)).trans <|
          forall_congr' fun _ ↦
            (hasDerivAt_iff_hasFDerivAt.trans hasFDerivAt_iff_isLittleOTVS).symm

private lemma deriv_matrix_apply {l m : Type*} {F : ℝ → Matrix l m ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F t) (i : l) (j : m) :
    deriv F t i j = deriv (fun s ↦ F s i j) t := by
  obtain ⟨L, hL⟩ := hF
  have h1 : HasDerivAt F (L 1) t := hL.hasDerivAt
  have hij : HasDerivAt (fun s ↦ F s i j) (L 1 i j) t := (hasDerivAt_matrix_iff.mp h1) i j
  have hF_deriv : deriv F t = L 1 := by
    change fderiv ℝ F t 1 = L 1
    rw [hL.fderiv]
  rw [hF_deriv, hij.deriv]

private lemma hasDerivAt_of_differentiableAt_matrix {l m : Type*} {F : ℝ → Matrix l m ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F t) :
    HasDerivAt F (deriv F t) t := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  have hF' := hF
  obtain ⟨L, hL⟩ := hF'
  have hij : HasDerivAt (fun s ↦ F s i j) (L 1 i j) t :=
    (hasDerivAt_matrix_iff.mp hL.hasDerivAt) i j
  rw [deriv_matrix_apply hF i j]
  exact hij.differentiableAt.hasDerivAt

private lemma deriv_eq_of_hasDerivAt_matrix {l m : Type*} {F : ℝ → Matrix l m ℝ}
    {F' : Matrix l m ℝ} {t : ℝ} (hF : HasDerivAt F F' t) :
    deriv F t = F' := by
  have hDiff : DifferentiableAt ℝ F t := ⟨_, hF.hasFDerivAt⟩
  ext i j
  rw [deriv_matrix_apply hDiff i j, ((hasDerivAt_matrix_iff.mp hF) i j).deriv]

private lemma hasDerivAt_matrix_mul {l m n : Type*} [Fintype m]
    {F : ℝ → Matrix l m ℝ} {G : ℝ → Matrix m n ℝ} {F' : Matrix l m ℝ} {G' : Matrix m n ℝ}
    {t : ℝ} (hF : HasDerivAt F F' t) (hG : HasDerivAt G G' t) :
    HasDerivAt (fun s ↦ F s * G s) (F' * G t + F t * G') t := by
  rw [hasDerivAt_matrix_iff] at hF hG ⊢
  intro i j
  have hsum : HasDerivAt (fun s ↦ ∑ k : m, F s i k * G s k j)
      (∑ k : m, (F' i k * G t k j + F t i k * G' k j)) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hF i k).mul (hG k j)
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

private lemma hasDerivAt_matrix_mul_const {l m n : Type*} [Fintype m]
    {F : ℝ → Matrix l m ℝ} {F' : Matrix l m ℝ} (Q : Matrix m n ℝ) {t : ℝ}
    (hF : HasDerivAt F F' t) :
    HasDerivAt (fun s ↦ F s * Q) (F' * Q) t := by
  have hQ : HasDerivAt (fun _ : ℝ ↦ Q) 0 t := by
    rw [hasDerivAt_matrix_iff]
    exact fun _ _ ↦ hasDerivAt_const t _
  simpa only [Matrix.mul_zero, add_zero] using hasDerivAt_matrix_mul hF hQ

private lemma hasDerivAt_matrix_neg {m n : Type*}
    {F : ℝ → Matrix m n ℝ} {F' : Matrix m n ℝ} {t : ℝ} (hF : HasDerivAt F F' t) :
    HasDerivAt (fun s ↦ -F s) (-F') t := by
  rw [hasDerivAt_matrix_iff] at hF ⊢
  exact fun i j ↦ (hF i j).neg

private lemma hasDerivAt_matrix_transpose {m n : Type*}
    {F : ℝ → Matrix m n ℝ} {F' : Matrix m n ℝ} {t : ℝ} (hF : HasDerivAt F F' t) :
    HasDerivAt (fun s ↦ (F s)ᵀ) F'ᵀ t := by
  rw [hasDerivAt_matrix_iff] at hF ⊢
  exact fun i j ↦ hF j i

private lemma matrix_const_of_hasDerivAt_zero {m n : Type*} {G : ℝ → Matrix m n ℝ}
    (hG : ∀ t, HasDerivAt G 0 t) (a b : ℝ) :
    G a = G b := by
  ext i j
  have hij : ∀ t, HasDerivAt (fun s ↦ G s i j) 0 t := fun t ↦
    (hasDerivAt_matrix_iff.mp (hG t)) i j
  exact is_const_of_deriv_eq_zero (fun t ↦ (hij t).differentiableAt) (fun t ↦ (hij t).deriv) a b

private lemma hasDerivAt_exp_smul_right_tvs {nx : Type*} [Fintype nx] [DecidableEq nx]
    (A : Matrix nx nx ℝ) (g : ℝ → ℝ) {g' t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (g s • A))
      (g' • (NormedSpace.exp (g t • A) * A)) t := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  open scoped Matrix.Norms.Elementwise in
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (g s • A))
      (g' • (NormedSpace.exp (g t • A) * A)) t := by
    open scoped Matrix.Norms.Operator in
    exact (hasDerivAt_exp_smul_const A (g t)).scomp t hg
  open scoped Matrix.Norms.Elementwise in
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hexp i)) j

private lemma hasDerivAt_exp_smul_left_tvs {nx : Type*} [Fintype nx] [DecidableEq nx]
    (A : Matrix nx nx ℝ) (g : ℝ → ℝ) {g' t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (g s • A))
      (g' • (A * NormedSpace.exp (g t • A))) t := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  open scoped Matrix.Norms.Elementwise in
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (g s • A))
      (g' • (A * NormedSpace.exp (g t • A))) t := by
    open scoped Matrix.Norms.Operator in
    exact (hasDerivAt_exp_smul_const' A (g t)).scomp t hg
  open scoped Matrix.Norms.Elementwise in
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp hexp i)) j

private lemma hasDerivAt_forwardStateHomog_aux {nx : Type*} [Fintype nx] [DecidableEq nx]
    (ℳ 𝒦 : Matrix nx nx ℝ) (t : ℝ) :
    HasDerivAt (forwardStateHomog ℳ 𝒦) (-((ℳ⁻¹ * 𝒦) * forwardStateHomog ℳ 𝒦 t)) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ -τ) (-1 : ℝ) t := (hasDerivAt_id' t).neg
  have hexp := hasDerivAt_exp_smul_left_tvs (ℳ⁻¹ * 𝒦) (fun τ ↦ -τ) hlin
  rw [neg_one_smul] at hexp
  have hfun : (fun s : ℝ ↦ NormedSpace.exp ((-s) • (ℳ⁻¹ * 𝒦))) = forwardStateHomog ℳ 𝒦 := by
    funext s; rw [forwardStateHomog_def]
  rwa [hfun, ← forwardStateHomog_def] at hexp

private lemma hasFDerivAt_clm_add_const {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (L : E →L[ℝ] F) (c : F) (x0 : E) :
    HasFDerivAt (fun x ↦ L x + c) L x0 :=
  HasFDerivAt.of_isLittleOTVS <|
    (Asymptotics.IsLittleOTVS.zero _ _).congr_left fun x ↦ by
      simp only [add_sub_add_right_eq_sub, ← L.map_sub, sub_self, map_zero, Pi.zero_apply]

end MatrixCalculusHelpers

/-! ### 1. Continuous Adjoint Sensitivity Matrix Final Value Problem -/

section ContinuousAdjointFVP

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx]

/-- Time derivative of `adjointSensitivityMatrix`: for any matrices `ℳ 𝒦 : Matrix nx nx ℝ`,
`C : Matrix ny nx ℝ`, and `T t : ℝ`, $S(t)$ has derivative
$((\mathcal{M}^{\mathsf{T}})^{-1} \mathcal{K}) S(t)$ at $t$. -/
theorem hasDerivAt_adjointSensitivityMatrix (ℳ 𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (T t : ℝ) :
    HasDerivAt (adjointSensitivityMatrix ℳ 𝒦 C T)
      (((ℳᵀ)⁻¹ * 𝒦) * adjointSensitivityMatrix ℳ 𝒦 C T t) t := by
  let A : Matrix nx nx ℝ := (ℳᵀ)⁻¹ * 𝒦
  have hshift : HasDerivAt (fun s : ℝ ↦ s - T) 1 t := (hasDerivAt_id' t).sub_const T
  have hcomp := hasDerivAt_exp_smul_left_tvs A (fun s ↦ s - T) hshift
  rw [one_smul] at hcomp
  have hmul₁ := hasDerivAt_matrix_mul_const (ℳᵀ)⁻¹ hcomp
  have hmul₂ := hasDerivAt_matrix_neg (hasDerivAt_matrix_mul_const Cᵀ hmul₁)
  have hfun : (fun s ↦ -(NormedSpace.exp ((s - T) • A) * (ℳᵀ)⁻¹ * Cᵀ)) =
      adjointSensitivityMatrix ℳ 𝒦 C T := by
    funext s; rw [adjointSensitivityMatrix_def]
  rw [hfun] at hmul₂
  have hderiv : -(A * NormedSpace.exp ((t - T) • A) * (ℳᵀ)⁻¹ * Cᵀ) =
      ((ℳᵀ)⁻¹ * 𝒦) * adjointSensitivityMatrix ℳ 𝒦 C T t := by
    rw [adjointSensitivityMatrix_def]
    simp only [A, Matrix.mul_assoc, Matrix.mul_neg]
  rwa [hderiv] at hmul₂

/-- Differentiability of `adjointSensitivityMatrix` at any time `t : ℝ`. -/
theorem differentiableAt_adjointSensitivityMatrix (ℳ 𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (T t : ℝ) :
    DifferentiableAt ℝ (adjointSensitivityMatrix ℳ 𝒦 C T) t :=
  ⟨_, (hasDerivAt_adjointSensitivityMatrix ℳ 𝒦 C T t).hasFDerivAt⟩

/-- Global differentiability of `adjointSensitivityMatrix` on `ℝ`. -/
theorem differentiable_adjointSensitivityMatrix (ℳ 𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (T : ℝ) :
    Differentiable ℝ (adjointSensitivityMatrix ℳ 𝒦 C T) :=
  fun t ↦ differentiableAt_adjointSensitivityMatrix ℳ 𝒦 C T t

/-- Explicit `deriv` formula for `adjointSensitivityMatrix`. -/
theorem deriv_adjointSensitivityMatrix (ℳ 𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (T t : ℝ) :
    deriv (adjointSensitivityMatrix ℳ 𝒦 C T) t =
      ((ℳᵀ)⁻¹ * 𝒦) * adjointSensitivityMatrix ℳ 𝒦 C T t :=
  deriv_eq_of_hasDerivAt_matrix (hasDerivAt_adjointSensitivityMatrix ℳ 𝒦 C T t)

/-- Continuous adjoint ODE $\mathcal{M}^{\mathsf{T}} \dot{S}(t) = \mathcal{K} S(t)$ satisfied by
`adjointSensitivityMatrix` whenever `IsUnit ℳ.det`. -/
theorem transpose_mul_deriv_adjointSensitivityMatrix {ℳ : Matrix nx nx ℝ} (hℳ : IsUnit ℳ.det)
    (𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (T t : ℝ) :
    ℳᵀ * deriv (adjointSensitivityMatrix ℳ 𝒦 C T) t =
      𝒦 * adjointSensitivityMatrix ℳ 𝒦 C T t := by
  have hℳt : IsUnit ℳᵀ.det := by rwa [Matrix.det_transpose]
  rw [deriv_adjointSensitivityMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hℳt, Matrix.one_mul]

/-- Continuous adjoint terminal condition $\mathcal{M}^{\mathsf{T}} S(T) = -C^{\mathsf{T}}$
satisfied by `adjointSensitivityMatrix` whenever `IsUnit ℳ.det`. -/
theorem transpose_mul_adjointSensitivityMatrix_terminal {ℳ : Matrix nx nx ℝ} (hℳ : IsUnit ℳ.det)
    (𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (T : ℝ) :
    ℳᵀ * adjointSensitivityMatrix ℳ 𝒦 C T T = -Cᵀ := by
  have hℳt : IsUnit ℳᵀ.det := by rwa [Matrix.det_transpose]
  rw [adjointSensitivityMatrix_terminal, Matrix.mul_neg, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hℳt, Matrix.one_mul]

/-- Global uniqueness of the continuous matrix-valued adjoint final value problem: if `IsUnit ℳ.det`
and `S : ℝ → Matrix nx ny ℝ` is everywhere differentiable with
$\mathcal{M}^{\mathsf{T}} \dot{S}(t) = \mathcal{K} S(t)$ and
$\mathcal{M}^{\mathsf{T}} S(T) = -C^{\mathsf{T}}$, then `S = adjointSensitivityMatrix ℳ 𝒦 C T`. -/
theorem eq_adjointSensitivityMatrix_of_fvp {ℳ 𝒦 : Matrix nx nx ℝ} {C : Matrix ny nx ℝ} {T : ℝ}
    (hℳ : IsUnit ℳ.det) {S : ℝ → Matrix nx ny ℝ}
    (hDiff : ∀ t, DifferentiableAt ℝ S t)
    (hODE : ∀ t, ℳᵀ * deriv S t = 𝒦 * S t)
    (hTerm : ℳᵀ * S T = -Cᵀ) :
    S = adjointSensitivityMatrix ℳ 𝒦 C T := by
  have hℳt : IsUnit ℳᵀ.det := by rwa [Matrix.det_transpose]
  let A : Matrix nx nx ℝ := (ℳᵀ)⁻¹ * 𝒦
  let G : ℝ → Matrix nx ny ℝ := fun t ↦ NormedSpace.exp ((-(t - T)) • A) * S t
  have hG_deriv : ∀ t, HasDerivAt G 0 t := by
    intro t
    have hS : HasDerivAt S (A * S t) t := by
      have hd : deriv S t = A * S t := by
        calc
          deriv S t = ((ℳᵀ)⁻¹ * ℳᵀ) * deriv S t := by
            rw [Matrix.nonsing_inv_mul _ hℳt, Matrix.one_mul]
          _ = (ℳᵀ)⁻¹ * (ℳᵀ * deriv S t) := by rw [Matrix.mul_assoc]
          _ = A * S t := by rw [hODE t, ← Matrix.mul_assoc]
      exact hd ▸ hasDerivAt_of_differentiableAt_matrix (hDiff t)
    have hlin : HasDerivAt (fun s : ℝ ↦ -(s - T)) (-1 : ℝ) t :=
      ((hasDerivAt_id' t).sub_const T).neg
    have hexp := hasDerivAt_exp_smul_right_tvs A (fun s ↦ -(s - T)) hlin
    rw [neg_one_smul] at hexp
    have hprod := hasDerivAt_matrix_mul hexp hS
    have hcancel : -(NormedSpace.exp ((-(t - T)) • A) * A) * S t +
        NormedSpace.exp ((-(t - T)) • A) * (A * S t) = 0 := by
      simp only [Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
    rwa [hcancel] at hprod
  have hG_const : ∀ t, G t = G T := fun t ↦ matrix_const_of_hasDerivAt_zero hG_deriv t T
  have hST : S T = -((ℳᵀ)⁻¹ * Cᵀ) := by
    calc
      S T = ((ℳᵀ)⁻¹ * ℳᵀ) * S T := by rw [Matrix.nonsing_inv_mul _ hℳt, Matrix.one_mul]
      _ = (ℳᵀ)⁻¹ * (ℳᵀ * S T) := by rw [Matrix.mul_assoc]
      _ = -((ℳᵀ)⁻¹ * Cᵀ) := by rw [hTerm, Matrix.mul_neg]
  funext t
  have ht := hG_const t
  simp only [G, sub_self, neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul, hST] at ht
  have hc : Commute ((t - T) • A) (-((t - T) • A)) := (Commute.refl ((t - T) • A)).neg_right
  have hexp_cancel :
      NormedSpace.exp ((t - T) • A) * NormedSpace.exp ((-(t - T)) • A) = 1 := by
    rw [neg_smul, ← Matrix.exp_add_of_commute _ _ hc, add_neg_cancel, NormedSpace.exp_zero]
  calc
    S t = (NormedSpace.exp ((t - T) • A) * NormedSpace.exp ((-(t - T)) • A)) * S t := by
      rw [hexp_cancel, Matrix.one_mul]
    _ = NormedSpace.exp ((t - T) • A) * (NormedSpace.exp ((-(t - T)) • A) * S t) := by
      rw [Matrix.mul_assoc]
    _ = adjointSensitivityMatrix ℳ 𝒦 C T t := by
      rw [ht, Matrix.mul_neg, ← Matrix.mul_assoc, adjointSensitivityMatrix_def]

/-- Combined existence-and-uniqueness characterization of the continuous adjoint FVP when
`IsUnit ℳ.det`. -/
theorem adjointSensitivityMatrix_fvp_iff {ℳ 𝒦 : Matrix nx nx ℝ} {C : Matrix ny nx ℝ} {T : ℝ}
    (hℳ : IsUnit ℳ.det) {S : ℝ → Matrix nx ny ℝ} :
    ((∀ t, DifferentiableAt ℝ S t) ∧
      (∀ t, ℳᵀ * deriv S t = 𝒦 * S t) ∧
      ℳᵀ * S T = -Cᵀ) ↔
      S = adjointSensitivityMatrix ℳ 𝒦 C T := by
  refine ⟨fun ⟨hD, hO, hT⟩ ↦ eq_adjointSensitivityMatrix_of_fvp hℳ hD hO hT, ?_⟩
  rintro rfl
  exact ⟨differentiableAt_adjointSensitivityMatrix ℳ 𝒦 C T,
    transpose_mul_deriv_adjointSensitivityMatrix hℳ 𝒦 C T,
    transpose_mul_adjointSensitivityMatrix_terminal hℳ 𝒦 C T⟩

end ContinuousAdjointFVP

/-! ### 2. Continuous Output Sensitivities and Stacked Linearized Map -/

section ContinuousOutputSensitivity

variable {nx ny nu : Type*} [Fintype nx] [DecidableEq nx]

/-- Continuous adjoint-to-forward duality identity: when `IsUnit ℳ.det` and `𝒦.IsSymm`, for all
`T t : ℝ`, $-S(T - t)^{\mathsf{T}} \mathcal{M} = C \exp(-t \mathcal{M}^{-1}\mathcal{K})$. -/
theorem neg_transpose_adjointSensitivityMatrix_mul {ℳ 𝒦 : Matrix nx nx ℝ}
    (hℳ : IsUnit ℳ.det) (h𝒦 : 𝒦.IsSymm) (C : Matrix ny nx ℝ) (T t : ℝ) :
    -(adjointSensitivityMatrix ℳ 𝒦 C T (T - t))ᵀ * ℳ =
      C * forwardStateHomog ℳ 𝒦 t := by
  let H : ℝ → Matrix ny nx ℝ := fun τ ↦
    ((adjointSensitivityMatrix ℳ 𝒦 C T (T - t + τ))ᵀ * ℳ) * forwardStateHomog ℳ 𝒦 τ
  have hH_deriv : ∀ τ, HasDerivAt H 0 τ := by
    intro τ
    have hshift : HasDerivAt (fun r : ℝ ↦ T - t + r) 1 τ := (hasDerivAt_id' τ).const_add (T - t)
    have hS : HasDerivAt (fun r : ℝ ↦ adjointSensitivityMatrix ℳ 𝒦 C T (T - t + r))
        (((ℳᵀ)⁻¹ * 𝒦) * adjointSensitivityMatrix ℳ 𝒦 C T (T - t + τ)) τ := by
      rw [hasDerivAt_matrix_iff]
      intro k i
      have hki := (hasDerivAt_matrix_iff.mp
        (hasDerivAt_adjointSensitivityMatrix ℳ 𝒦 C T (T - t + τ))) k i
      simpa only [Function.comp_def, one_smul] using hki.scomp τ hshift
    have hStM : HasDerivAt (fun r : ℝ ↦ (adjointSensitivityMatrix ℳ 𝒦 C T (T - t + r))ᵀ * ℳ)
        ((adjointSensitivityMatrix ℳ 𝒦 C T (T - t + τ))ᵀ * 𝒦) τ := by
      have hmul := hasDerivAt_matrix_mul_const ℳ (hasDerivAt_matrix_transpose hS)
      have heq : (((ℳᵀ)⁻¹ * 𝒦) * adjointSensitivityMatrix ℳ 𝒦 C T (T - t + τ))ᵀ * ℳ =
          (adjointSensitivityMatrix ℳ 𝒦 C T (T - t + τ))ᵀ * 𝒦 := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, h𝒦.eq, Matrix.transpose_nonsing_inv,
          Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hℳ, Matrix.mul_one]
      rwa [heq] at hmul
    have hprod := hasDerivAt_matrix_mul hStM (hasDerivAt_forwardStateHomog_aux ℳ 𝒦 τ)
    have hcancel :
        ((adjointSensitivityMatrix ℳ 𝒦 C T (T - t + τ))ᵀ * 𝒦) * forwardStateHomog ℳ 𝒦 τ +
          ((adjointSensitivityMatrix ℳ 𝒦 C T (T - t + τ))ᵀ * ℳ) *
            (-((ℳ⁻¹ * 𝒦) * forwardStateHomog ℳ 𝒦 τ)) = 0 := by
      have hrhs :
          ((adjointSensitivityMatrix ℳ 𝒦 C T (T - t + τ))ᵀ * ℳ) *
            (-((ℳ⁻¹ * 𝒦) * forwardStateHomog ℳ 𝒦 τ)) =
          -(((adjointSensitivityMatrix ℳ 𝒦 C T (T - t + τ))ᵀ * 𝒦) * forwardStateHomog ℳ 𝒦 τ) := by
        rw [Matrix.mul_neg]
        congr 1
        calc
          ((adjointSensitivityMatrix ℳ 𝒦 C T (T - t + τ))ᵀ * ℳ) *
              ((ℳ⁻¹ * 𝒦) * forwardStateHomog ℳ 𝒦 τ)
            = (adjointSensitivityMatrix ℳ 𝒦 C T (T - t + τ))ᵀ * (ℳ * ℳ⁻¹) *
                𝒦 * forwardStateHomog ℳ 𝒦 τ := by simp only [Matrix.mul_assoc]
          _ = ((adjointSensitivityMatrix ℳ 𝒦 C T (T - t + τ))ᵀ * 𝒦) * forwardStateHomog ℳ 𝒦 τ := by
            rw [Matrix.mul_nonsing_inv _ hℳ, Matrix.mul_one]
      rw [hrhs, add_neg_cancel]
    rwa [hcancel] at hprod
  have hH_eq : H 0 = H t := matrix_const_of_hasDerivAt_zero hH_deriv 0 t
  have hH0 : H 0 = (adjointSensitivityMatrix ℳ 𝒦 C T (T - t))ᵀ * ℳ := by
    simp only [H, add_zero, forwardStateHomog_zero, Matrix.mul_one]
  have hHt : H t = -(C * forwardStateHomog ℳ 𝒦 t) := by
    have hsub : T - t + t = T := sub_add_cancel T t
    simp only [H, hsub, adjointSensitivityMatrix_terminal, Matrix.transpose_neg,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_nonsing_inv,
      Matrix.neg_mul]
    rw [Matrix.mul_assoc C ℳ⁻¹ ℳ, Matrix.nonsing_inv_mul _ hℳ, Matrix.mul_one]
  calc
    -(adjointSensitivityMatrix ℳ 𝒦 C T (T - t))ᵀ * ℳ
      = -H 0 := by rw [hH0, Matrix.neg_mul]
    _ = -H t := by rw [hH_eq]
    _ = C * forwardStateHomog ℳ 𝒦 t := by rw [hHt, neg_neg]

/-- Fréchet derivative of the continuous output map $x_0 \mapsto C x(t_s; x_0)$ with respect to the
initial state $x_0$: when `IsUnit ℳ.det` and `𝒦.IsSymm`, the Jacobian is represented by
$-S(T - t_s)^{\mathsf{T}} \mathcal{M}$. -/
theorem hasFDerivAt_output_initial [Fintype nu] {ℳ 𝒦 : Matrix nx nx ℝ}
    (hℳ : IsUnit ℳ.det) (h𝒦 : 𝒦.IsSymm) (N : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (u : ℝ → nu → ℝ) (T t_s : ℝ) (x0 : nx → ℝ) :
    HasFDerivAt (fun x ↦ C *ᵥ forwardTrajectory ℳ 𝒦 N u x t_s)
      ((Matrix.toLin' (-(adjointSensitivityMatrix ℳ 𝒦 C T (T - t_s))ᵀ * ℳ)).toContinuousLinearMap)
      x0 := by
  let L :=
    (Matrix.toLin' (-(adjointSensitivityMatrix ℳ 𝒦 C T (T - t_s))ᵀ * ℳ)).toContinuousLinearMap
  let c : ny → ℝ :=
    C *ᵥ ∫ s in (0 : ℝ)..t_s, forwardStateHomog ℳ 𝒦 (t_s - s) *ᵥ (ℳ⁻¹ *ᵥ (N *ᵥ u s))
  have hfun : (fun x ↦ C *ᵥ forwardTrajectory ℳ 𝒦 N u x t_s) = fun x ↦ L x + c := by
    funext x
    rw [forwardTrajectory_def, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← neg_transpose_adjointSensitivityMatrix_mul hℳ h𝒦 C T t_s]
    rfl
  rw [hfun]
  exact hasFDerivAt_clm_add_const L c x0

/-- Explicit `fderiv` identity for $x_0 \mapsto C x(t_s; x_0)$ in terms of
$-S(T - t_s)^{\mathsf{T}} \mathcal{M}$. -/
theorem fderiv_output_initial [Fintype nu] {ℳ 𝒦 : Matrix nx nx ℝ}
    (hℳ : IsUnit ℳ.det) (h𝒦 : 𝒦.IsSymm) (N : Matrix nx nu ℝ) (C : Matrix ny nx ℝ)
    (u : ℝ → nu → ℝ) (T t_s : ℝ) (x0 : nx → ℝ) :
    fderiv ℝ (fun x ↦ C *ᵥ forwardTrajectory ℳ 𝒦 N u x t_s) x0 =
      (Matrix.toLin'
        (-(adjointSensitivityMatrix ℳ 𝒦 C T (T - t_s))ᵀ * ℳ)).toContinuousLinearMap :=
  (hasFDerivAt_output_initial hℳ h𝒦 N C u T t_s x0).fderiv

/-- Stacked continuous linearized parameter-to-observable map identity: when `IsUnit ℳ.det` and
`𝒦.IsSymm`, block row `s` of `linearParamToObs ℳ 𝒦 C tGrid` equals
$-S(T - t_s)^{\mathsf{T}} \mathcal{M}$. -/
theorem linearParamToObs_eq_neg_adjoint {nt : ℕ} {ℳ 𝒦 : Matrix nx nx ℝ}
    (hℳ : IsUnit ℳ.det) (h𝒦 : 𝒦.IsSymm) (C : Matrix ny nx ℝ) (T : ℝ)
    (tGrid : Fin (nt + 1) → ℝ) :
    linearParamToObs ℳ 𝒦 C tGrid =
      Matrix.of fun p j ↦
        (-(adjointSensitivityMatrix ℳ 𝒦 C T (T - tGrid p.1))ᵀ * ℳ) p.2 j := by
  ext ⟨s, i⟩ j
  rw [linearParamToObs_apply, Matrix.of_apply,
    neg_transpose_adjointSensitivityMatrix_mul hℳ h𝒦 C T (tGrid s)]

/-- Entrywise form of `linearParamToObs_eq_neg_adjoint`. -/
theorem linearParamToObs_apply_eq_neg_adjoint {nt : ℕ} {ℳ 𝒦 : Matrix nx nx ℝ}
    (hℳ : IsUnit ℳ.det) (h𝒦 : 𝒦.IsSymm) (C : Matrix ny nx ℝ) (T : ℝ)
    (tGrid : Fin (nt + 1) → ℝ) (s : Fin (nt + 1)) (i : ny) (j : nx) :
    linearParamToObs ℳ 𝒦 C tGrid (s, i) j =
      (-(adjointSensitivityMatrix ℳ 𝒦 C T (T - tGrid s))ᵀ * ℳ) i j := by
  rw [linearParamToObs_eq_neg_adjoint hℳ h𝒦 C T tGrid, Matrix.of_apply]

/-- Kronecker-sum representation of the stacked continuous linearized parameter-to-observable map:
$F = -\sum_{s = 0}^{n_t} e_s \otimes [S(T - t_s)^{\mathsf{T}} \mathcal{M}]$, where $e_s$ is the
$s$-th standard unit column vector in $\mathbb{R}^{(n_t + 1) \times 1}$. -/
theorem linearParamToObs_eq_neg_sum_kronecker {nt : ℕ} {ℳ 𝒦 : Matrix nx nx ℝ}
    (hℳ : IsUnit ℳ.det) (h𝒦 : 𝒦.IsSymm) (C : Matrix ny nx ℝ) (T : ℝ)
    (tGrid : Fin (nt + 1) → ℝ) :
    linearParamToObs ℳ 𝒦 C tGrid =
      Matrix.reindex (Equiv.refl (Fin (nt + 1) × ny)) (Equiv.punitProd nx)
        (-∑ s : Fin (nt + 1),
          Matrix.replicateCol Unit (Pi.single s (1 : ℝ)) ⊗ₖ
            ((adjointSensitivityMatrix ℳ 𝒦 C T (T - tGrid s))ᵀ * ℳ)) := by
  rw [linearParamToObs_eq_neg_adjoint hℳ h𝒦 C T tGrid]
  ext ⟨r, i⟩ j
  simp only [Matrix.of_apply, Matrix.neg_mul, Matrix.neg_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.punitProd_symm_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.replicateCol_apply]
  congr 1
  rw [Finset.sum_eq_single r]
  · simp
  · exact fun s _ hsr ↦ by simp [Pi.single_eq_of_ne (Ne.symm hsr)]
  · exact fun hr ↦ absurd (Finset.mem_univ r) hr

/-- Fréchet derivative of the full stacked continuous parameter-to-observable map `paramToObsMap`
expressed directly through the stacked adjoint sensitivity blocks. -/
theorem hasFDerivAt_paramToObsMap_eq_neg_adjoint {nt : ℕ} [Fintype nu]
    {ℳ 𝒦 : Matrix nx nx ℝ} (hℳ : IsUnit ℳ.det) (h𝒦 : 𝒦.IsSymm) (N : Matrix nx nu ℝ)
    (C : Matrix ny nx ℝ) (u : ℝ → nu → ℝ) (T : ℝ) (tGrid : Fin (nt + 1) → ℝ) (x0 : nx → ℝ) :
    HasFDerivAt (paramToObsMap ℳ 𝒦 N C u tGrid)
      ((Matrix.toLin'
        (Matrix.of fun (p : Fin (nt + 1) × ny) j ↦
          (-(adjointSensitivityMatrix ℳ 𝒦 C T (T - tGrid p.1))ᵀ * ℳ) p.2 j)).toContinuousLinearMap)
      x0 := by
  let F_adj : Matrix (Fin (nt + 1) × ny) nx ℝ :=
    Matrix.of fun p j ↦ (-(adjointSensitivityMatrix ℳ 𝒦 C T (T - tGrid p.1))ᵀ * ℳ) p.2 j
  let L := (Matrix.toLin' F_adj).toContinuousLinearMap
  have hfun : paramToObsMap ℳ 𝒦 N C u tGrid =
      fun x ↦ L x + forcedObsOffset ℳ 𝒦 N C u tGrid := by
    funext x
    rw [paramToObsMap_eq_linearParamToObs_mulVec_add_forcedObsOffset,
      linearParamToObs_eq_neg_adjoint hℳ h𝒦 C T tGrid]
    rfl
  rw [hfun]
  exact hasFDerivAt_clm_add_const L (forcedObsOffset ℳ 𝒦 N C u tGrid) x0

end ContinuousOutputSensitivity

/-! ### 3. Implicit-Euler Discrete Adjoint Final Value Problem -/

section DiscreteImplicitEulerAdjoint

section PosDefStepMatrix

variable {nx : Type*}

/-- Symmetric positive definiteness of the implicit-Euler adjoint step matrix
$\mathcal{M}^{\mathsf{T}} + \tau \mathcal{K}$ whenever `ℳ.PosDef`, `𝒦.PosSemidef`, and `0 ≤ τ`. -/
theorem posDef_transpose_add_smul {ℳ 𝒦 : Matrix nx nx ℝ} (hℳ : ℳ.PosDef) (h𝒦 : 𝒦.PosSemidef)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (ℳᵀ + τ • 𝒦).PosDef := by
  have hℳt : ℳᵀ = ℳ := hℳ.isHermitian.isSymm.eq
  rw [hℳt]
  exact hℳ.add_posSemidef (h𝒦.smul hτ)

/-- Nonsingularity (`IsUnit det`) of the implicit-Euler adjoint step matrix
$\mathcal{M}^{\mathsf{T}} + \tau \mathcal{K}$ whenever `ℳ.PosDef`, `𝒦.PosSemidef`, and `0 ≤ τ`. -/
theorem isUnit_det_transpose_add_smul [Fintype nx] [DecidableEq nx] {ℳ 𝒦 : Matrix nx nx ℝ}
    (hℳ : ℳ.PosDef) (h𝒦 : 𝒦.PosSemidef) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsUnit (ℳᵀ + τ • 𝒦).det :=
  isUnit_iff_ne_zero.mpr (posDef_transpose_add_smul hℳ h𝒦 hτ).det_pos.ne'

end PosDefStepMatrix

section DiscreteAdjointOperators

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx]

/-- Explicit solution $S_s = ((\mathcal{M}^{\mathsf{T}} + \tau \mathcal{K})^{-1}
\mathcal{M}^{\mathsf{T}})^{n_t - s} (-(\mathcal{M}^{\mathsf{T}})^{-1} C^{\mathsf{T}})$ of the
repaired backwards implicit-Euler adjoint final value problem on `Fin (nt + 1)`. -/
noncomputable def discreteAdjoint (ℳ 𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (nt : ℕ) (τ : ℝ) (s : Fin (nt + 1)) : Matrix nx ny ℝ :=
  (((ℳᵀ + τ • 𝒦)⁻¹ * ℳᵀ) ^ (nt - s.1)) * (-((ℳᵀ)⁻¹ * Cᵀ))

/-- Definitional unfolding of `discreteAdjoint`. -/
theorem discreteAdjoint_def (ℳ 𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (nt : ℕ) (τ : ℝ) (s : Fin (nt + 1)) :
    discreteAdjoint ℳ 𝒦 C nt τ s =
      (((ℳᵀ + τ • 𝒦)⁻¹ * ℳᵀ) ^ (nt - s.1)) * (-((ℳᵀ)⁻¹ * Cᵀ)) := by rfl

@[simp, grind =]
theorem discreteAdjoint_last (ℳ 𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (nt : ℕ) (τ : ℝ) :
    discreteAdjoint ℳ 𝒦 C nt τ (Fin.last nt) = -((ℳᵀ)⁻¹ * Cᵀ) := by
  simp [discreteAdjoint_def]

/-- One-step backward recurrence of `discreteAdjoint` from `s.succ` to `s.castSucc`. -/
theorem discreteAdjoint_castSucc (ℳ 𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (nt : ℕ) (τ : ℝ)
    (s : Fin nt) :
    discreteAdjoint ℳ 𝒦 C nt τ s.castSucc =
      ((ℳᵀ + τ • 𝒦)⁻¹ * ℳᵀ) * discreteAdjoint ℳ 𝒦 C nt τ s.succ := by
  have hexp : nt - (s.castSucc).1 = (nt - (s.succ).1) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  rw [discreteAdjoint_def, discreteAdjoint_def, hexp, pow_succ', Matrix.mul_assoc]

/-- Terminal condition $\mathcal{M}^{\mathsf{T}} S_{n_t} = -C^{\mathsf{T}}$ satisfied by
`discreteAdjoint` whenever `IsUnit ℳ.det`. -/
theorem transpose_mul_discreteAdjoint_last {ℳ : Matrix nx nx ℝ} (hℳ : IsUnit ℳ.det)
    (𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ) (nt : ℕ) (τ : ℝ) :
    ℳᵀ * discreteAdjoint ℳ 𝒦 C nt τ (Fin.last nt) = -Cᵀ := by
  have hℳt : IsUnit ℳᵀ.det := by rwa [Matrix.det_transpose]
  rw [discreteAdjoint_last, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hℳt,
    Matrix.one_mul]

/-- Repaired implicit-Euler backward difference equation satisfied by `discreteAdjoint` whenever
`IsUnit (ℳᵀ + τ • 𝒦).det` and `τ ≠ 0`. -/
theorem repaired_euler_step_discreteAdjoint {ℳ 𝒦 : Matrix nx nx ℝ} {τ : ℝ}
    (hA : IsUnit (ℳᵀ + τ • 𝒦).det) (hτ : τ ≠ 0) (C : Matrix ny nx ℝ) (nt : ℕ) (s : Fin nt) :
    (1 / τ) • (ℳᵀ * discreteAdjoint ℳ 𝒦 C nt τ s.succ -
        ℳᵀ * discreteAdjoint ℳ 𝒦 C nt τ s.castSucc) =
      𝒦 * discreteAdjoint ℳ 𝒦 C nt τ s.castSucc := by
  have hmul : (ℳᵀ + τ • 𝒦) * discreteAdjoint ℳ 𝒦 C nt τ s.castSucc =
      ℳᵀ * discreteAdjoint ℳ 𝒦 C nt τ s.succ := by
    rw [discreteAdjoint_castSucc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hA, Matrix.one_mul]
  rw [Matrix.add_mul, Matrix.smul_mul] at hmul
  have hsub : ℳᵀ * discreteAdjoint ℳ 𝒦 C nt τ s.succ -
      ℳᵀ * discreteAdjoint ℳ 𝒦 C nt τ s.castSucc =
      τ • (𝒦 * discreteAdjoint ℳ 𝒦 C nt τ s.castSucc) := by
    rw [← hmul, add_sub_cancel_left]
  rw [hsub, smul_smul, one_div_mul_cancel hτ, one_smul]

/-- Existence and uniqueness of the repaired backwards implicit-Euler adjoint final value problem:
when `IsUnit ℳ.det`, `IsUnit (ℳᵀ + τ • 𝒦).det`, and `τ ≠ 0`, a discrete family
`S : Fin (nt + 1) → Matrix nx ny ℝ` satisfies $\mathcal{M}^{\mathsf{T}} S_{n_t} = -C^{\mathsf{T}}$
and $(\mathcal{M}^{\mathsf{T}} S_{s+1} - \mathcal{M}^{\mathsf{T}} S_s) / \tau = \mathcal{K} S_s$ for
all `s : Fin nt` if and only if `S = discreteAdjoint ℳ 𝒦 C nt τ`. -/
theorem discreteAdjoint_iff_repaired_euler {ℳ 𝒦 : Matrix nx nx ℝ} {C : Matrix ny nx ℝ}
    {nt : ℕ} {τ : ℝ} (hℳ : IsUnit ℳ.det) (hA : IsUnit (ℳᵀ + τ • 𝒦).det) (hτ : τ ≠ 0)
    {S : Fin (nt + 1) → Matrix nx ny ℝ} :
    (ℳᵀ * S (Fin.last nt) = -Cᵀ ∧
      ∀ s : Fin nt,
        (1 / τ) • (ℳᵀ * S s.succ - ℳᵀ * S s.castSucc) = 𝒦 * S s.castSucc) ↔
      S = discreteAdjoint ℳ 𝒦 C nt τ := by
  refine ⟨fun ⟨hTerm, hStep⟩ ↦ ?_, ?_⟩
  · have hℳt : IsUnit ℳᵀ.det := by rwa [Matrix.det_transpose]
    have hlast : S (Fin.last nt) = discreteAdjoint ℳ 𝒦 C nt τ (Fin.last nt) := by
      rw [discreteAdjoint_last]
      calc
        S (Fin.last nt) = ((ℳᵀ)⁻¹ * ℳᵀ) * S (Fin.last nt) := by
          rw [Matrix.nonsing_inv_mul _ hℳt, Matrix.one_mul]
        _ = (ℳᵀ)⁻¹ * (ℳᵀ * S (Fin.last nt)) := by rw [Matrix.mul_assoc]
        _ = -((ℳᵀ)⁻¹ * Cᵀ) := by rw [hTerm, Matrix.mul_neg]
    have hrec : ∀ s : Fin nt, S s.castSucc = ((ℳᵀ + τ • 𝒦)⁻¹ * ℳᵀ) * S s.succ := by
      intro s
      have hs := congrArg (fun X ↦ τ • X) (hStep s)
      simp only [smul_smul, mul_one_div_cancel hτ, one_smul] at hs
      have hsum : (ℳᵀ + τ • 𝒦) * S s.castSucc = ℳᵀ * S s.succ := by
        rw [Matrix.add_mul, Matrix.smul_mul, ← hs, add_sub_cancel]
      calc
        S s.castSucc = ((ℳᵀ + τ • 𝒦)⁻¹ * (ℳᵀ + τ • 𝒦)) * S s.castSucc := by
          rw [Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]
        _ = (ℳᵀ + τ • 𝒦)⁻¹ * ((ℳᵀ + τ • 𝒦) * S s.castSucc) := by rw [Matrix.mul_assoc]
        _ = ((ℳᵀ + τ • 𝒦)⁻¹ * ℳᵀ) * S s.succ := by rw [hsum, ← Matrix.mul_assoc]
    suffices hall : ∀ d (k : Fin (nt + 1)), nt - k.1 = d → S k = discreteAdjoint ℳ 𝒦 C nt τ k by
      funext k
      exact hall (nt - k.1) k rfl
    intro d
    induction d with
    | zero =>
      intro k hk
      have hklast : k = Fin.last nt := by
        ext
        simp only [Fin.val_last]
        omega
      rw [hklast, hlast]
    | succ d ih =>
      intro k hk
      let s : Fin nt := ⟨k.1, by omega⟩
      have hks : s.castSucc = k := by ext; rfl
      have hsucc : nt - (s.succ).1 = d := by
        simp only [Fin.val_succ, s]
        omega
      rw [← hks, hrec s, ih s.succ hsucc, discreteAdjoint_castSucc]
  · rintro rfl
    exact ⟨transpose_mul_discreteAdjoint_last hℳ 𝒦 C nt τ,
      repaired_euler_step_discreteAdjoint hA hτ C nt⟩

/-- Stacked discrete adjoint sensitivity matrix in $\mathbb{R}^{((n_t + 1) \times n_y) \times n_x}$,
whose $s$-th block row is $-S_{n_t - s}^{\mathsf{T}} \mathcal{M}$ (`s.rev` on `Fin (nt + 1)`). -/
noncomputable def stackedDiscreteAdjoint (ℳ 𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (nt : ℕ) (τ : ℝ) : Matrix (Fin (nt + 1) × ny) nx ℝ :=
  Matrix.of fun p j ↦ (-(discreteAdjoint ℳ 𝒦 C nt τ p.1.rev)ᵀ * ℳ) p.2 j

/-- Definitional unfolding of `stackedDiscreteAdjoint`. -/
theorem stackedDiscreteAdjoint_def (ℳ 𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (nt : ℕ) (τ : ℝ) :
    stackedDiscreteAdjoint ℳ 𝒦 C nt τ =
      Matrix.of fun p j ↦ (-(discreteAdjoint ℳ 𝒦 C nt τ p.1.rev)ᵀ * ℳ) p.2 j := by rfl

@[simp, grind =]
theorem stackedDiscreteAdjoint_apply (ℳ 𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (nt : ℕ) (τ : ℝ) (s : Fin (nt + 1)) (i : ny) (j : nx) :
    stackedDiscreteAdjoint ℳ 𝒦 C nt τ (s, i) j =
      (-(discreteAdjoint ℳ 𝒦 C nt τ s.rev)ᵀ * ℳ) i j := by rfl

/-- Kronecker-sum representation of `stackedDiscreteAdjoint`:
$-\sum_{s = 0}^{n_t} e_s \otimes [S_{n_t - s}^{\mathsf{T}} \mathcal{M}]$. -/
theorem stackedDiscreteAdjoint_eq_neg_sum_kronecker (ℳ 𝒦 : Matrix nx nx ℝ) (C : Matrix ny nx ℝ)
    (nt : ℕ) (τ : ℝ) :
    stackedDiscreteAdjoint ℳ 𝒦 C nt τ =
      Matrix.reindex (Equiv.refl (Fin (nt + 1) × ny)) (Equiv.punitProd nx)
        (-∑ s : Fin (nt + 1),
          Matrix.replicateCol Unit (Pi.single s (1 : ℝ)) ⊗ₖ
            ((discreteAdjoint ℳ 𝒦 C nt τ s.rev)ᵀ * ℳ)) := by
  ext ⟨r, i⟩ j
  simp only [stackedDiscreteAdjoint_apply, Matrix.neg_mul, Matrix.neg_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.punitProd_symm_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, Matrix.replicateCol_apply]
  congr 1
  rw [Finset.sum_eq_single r]
  · simp
  · exact fun s _ hsr ↦ by simp [Pi.single_eq_of_ne (Ne.symm hsr)]
  · exact fun hr ↦ absurd (Finset.mem_univ r) hr

private lemma inv_mul_pow_conj {ℳ B : Matrix nx nx ℝ} (hℳ : IsUnit ℳ.det) (k : ℕ) :
    ℳ⁻¹ * ((ℳ * B) ^ k) * ℳ = (B * ℳ) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.nonsing_inv_mul _ hℳ]
  | succ k ih =>
    calc
      ℳ⁻¹ * ((ℳ * B) ^ (k + 1)) * ℳ
        = (ℳ⁻¹ * ℳ) * B * ((ℳ * B) ^ k) * ℳ := by
          rw [pow_succ']
          simp only [Matrix.mul_assoc]
      _ = B * ((ℳ * B) ^ k) * ℳ := by
          rw [Matrix.nonsing_inv_mul _ hℳ, Matrix.one_mul]
      _ = B * (ℳ * ℳ⁻¹) * ((ℳ * B) ^ k) * ℳ := by
          rw [Matrix.mul_nonsing_inv _ hℳ, Matrix.mul_one]
      _ = (B * ℳ) * (ℳ⁻¹ * ((ℳ * B) ^ k) * ℳ) := by simp only [Matrix.mul_assoc]
      _ = (B * ℳ) ^ (k + 1) := by rw [ih, ← pow_succ']

/-- Exact discrete adjoint-to-forward block duality: when `IsUnit ℳ.det`, `ℳ.IsSymm`, and
`𝒦.IsSymm`, block `s` of `stackedDiscreteAdjoint` equals the $s$-step forward implicit-Euler
sensitivity matrix $C ((\tau \mathcal{K} + \mathcal{M})^{-1} \mathcal{M})^s$. -/
theorem stackedDiscreteAdjoint_block_eq_of_isSymm {ℳ 𝒦 : Matrix nx nx ℝ} (hℳ : IsUnit ℳ.det)
    (hℳ_symm : ℳ.IsSymm) (h𝒦_symm : 𝒦.IsSymm) (C : Matrix ny nx ℝ)
    (nt : ℕ) (τ : ℝ) (s : Fin (nt + 1)) :
    -(discreteAdjoint ℳ 𝒦 C nt τ s.rev)ᵀ * ℳ =
      C * (((τ • 𝒦 + ℳ)⁻¹ * ℳ) ^ s.1) := by
  let Q : Matrix nx nx ℝ := τ • 𝒦 + ℳ
  have hQ_symm : Q.IsSymm := (h𝒦_symm.smul τ).add hℳ_symm
  have hrev : nt - (s.rev).1 = s.1 := by
    simp only [Fin.val_rev]
    omega
  have hstep : ℳᵀ + τ • 𝒦 = Q := by
    rw [hℳ_symm.eq, add_comm]
  rw [discreteAdjoint_def, hrev, hstep, hℳ_symm.eq, Matrix.mul_neg, Matrix.transpose_neg, neg_neg,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hℳ_symm.eq, Matrix.transpose_pow, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, hQ_symm.eq, hℳ_symm.eq]
  calc
    (C * ℳ⁻¹) * ((ℳ * Q⁻¹) ^ s.1) * ℳ
      = C * (ℳ⁻¹ * ((ℳ * Q⁻¹) ^ s.1) * ℳ) := by simp only [Matrix.mul_assoc]
    _ = C * ((Q⁻¹ * ℳ) ^ s.1) := by rw [inv_mul_pow_conj hℳ s.1]

/-- Exact discrete adjoint-to-forward block duality when the forward implicit-Euler step matrix
$\tau \mathcal{K} + \mathcal{M}$ is nonsingular (`IsUnit (τ • 𝒦 + ℳ).det`). -/
theorem stackedDiscreteAdjoint_block_eq {ℳ 𝒦 : Matrix nx nx ℝ} {τ : ℝ} (hℳ : IsUnit ℳ.det)
    (hℳ_symm : ℳ.IsSymm) (h𝒦_symm : 𝒦.IsSymm) (hA : IsUnit (τ • 𝒦 + ℳ).det)
    (C : Matrix ny nx ℝ) (nt : ℕ) (s : Fin (nt + 1)) :
    -(discreteAdjoint ℳ 𝒦 C nt τ s.rev)ᵀ * ℳ =
      C * (((τ • 𝒦 + ℳ)⁻¹ * ℳ) ^ s.1) := by
  let Q : Matrix nx nx ℝ := τ • 𝒦 + ℳ
  have hAt : IsUnit (ℳᵀ + τ • 𝒦).det := by rwa [hℳ_symm.eq, add_comm]
  have hQ_symm : Q.IsSymm := (h𝒦_symm.smul τ).add hℳ_symm
  have hrev : nt - (s.rev).1 = s.1 := by
    simp only [Fin.val_rev]
    omega
  have hstep_inv : (ℳᵀ + τ • 𝒦)⁻¹ = Q⁻¹ := by
    calc
      (ℳᵀ + τ • 𝒦)⁻¹ = (ℳᵀ + τ • 𝒦)⁻¹ * (Q * Q⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hA, Matrix.mul_one]
      _ = ((ℳᵀ + τ • 𝒦)⁻¹ * (ℳᵀ + τ • 𝒦)) * Q⁻¹ := by
        simp only [Q, hℳ_symm.eq, add_comm, Matrix.mul_assoc]
      _ = Q⁻¹ := by rw [Matrix.nonsing_inv_mul _ hAt, Matrix.one_mul]
  rw [discreteAdjoint_def, hrev, hstep_inv, hℳ_symm.eq, Matrix.mul_neg, Matrix.transpose_neg,
    neg_neg, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hℳ_symm.eq, Matrix.transpose_pow, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, hQ_symm.eq, hℳ_symm.eq]
  calc
    (C * ℳ⁻¹) * ((ℳ * Q⁻¹) ^ s.1) * ℳ
      = C * (ℳ⁻¹ * ((ℳ * Q⁻¹) ^ s.1) * ℳ) := by simp only [Matrix.mul_assoc]
    _ = C * ((Q⁻¹ * ℳ) ^ s.1) := by rw [inv_mul_pow_conj hℳ s.1]

/-- Any solution `S` of the repaired backwards implicit-Euler adjoint FVP recovers the exact
forward implicit-Euler sensitivity blocks $C ((\tau \mathcal{K} + \mathcal{M})^{-1} \mathcal{M})^s$
whenever `IsUnit ℳ.det`, `ℳ.IsSymm`, `𝒦.IsSymm`, `IsUnit (τ • 𝒦 + ℳ).det`, and `τ ≠ 0`. -/
theorem repaired_euler_block_eq {ℳ 𝒦 : Matrix nx nx ℝ} {C : Matrix ny nx ℝ}
    {nt : ℕ} {τ : ℝ} (hℳ : IsUnit ℳ.det) (hℳ_symm : ℳ.IsSymm) (h𝒦_symm : 𝒦.IsSymm)
    (hA : IsUnit (τ • 𝒦 + ℳ).det) (hτ : τ ≠ 0) {S : Fin (nt + 1) → Matrix nx ny ℝ}
    (hTerm : ℳᵀ * S (Fin.last nt) = -Cᵀ)
    (hStep : ∀ r : Fin nt, (1 / τ) • (ℳᵀ * S r.succ - ℳᵀ * S r.castSucc) = 𝒦 * S r.castSucc)
    (s : Fin (nt + 1)) :
    -(S s.rev)ᵀ * ℳ = C * (((τ • 𝒦 + ℳ)⁻¹ * ℳ) ^ s.1) := by
  have hAt : IsUnit (ℳᵀ + τ • 𝒦).det := by rwa [hℳ_symm.eq, add_comm]
  have hS : S = discreteAdjoint ℳ 𝒦 C nt τ :=
    (discreteAdjoint_iff_repaired_euler hℳ hAt hτ).mp ⟨hTerm, hStep⟩
  rw [hS, stackedDiscreteAdjoint_block_eq hℳ hℳ_symm h𝒦_symm hA C nt s]

end DiscreteAdjointOperators

end DiscreteImplicitEulerAdjoint

/-! ### 4. Specializations to Multi-Component Coupled Thermal Galerkin Models -/

section ThermalGalerkinSpecializations

namespace ThermalGalerkin

variable (g : ThermalGalerkin) {ny nu : Type*}

/-- Continuous adjoint ODE $\mathcal{M}^{\mathsf{T}} \dot{S}(t) = \mathcal{K} S(t)$ for the
assembled physical mass and stiffness matrices of a `ThermalGalerkin` model. -/
theorem transpose_mul_deriv_adjointSensitivityMatrix
    (C : Matrix ny g.Dof ℝ) (T t : ℝ) :
    g.physMassMatrixᵀ * deriv (adjointSensitivityMatrix g.physMassMatrix g.stiffnessMatrix C T) t =
      g.stiffnessMatrix * adjointSensitivityMatrix g.physMassMatrix g.stiffnessMatrix C T t :=
  Papers.arxiv_2306_12736.transpose_mul_deriv_adjointSensitivityMatrix
    (isUnit_iff_ne_zero.mpr g.posDef_physMassMatrix.det_pos.ne') g.stiffnessMatrix C T t

/-- Continuous adjoint terminal condition $\mathcal{M}^{\mathsf{T}} S(T) = -C^{\mathsf{T}}$ for a
`ThermalGalerkin` model. -/
theorem transpose_mul_adjointSensitivityMatrix_terminal (C : Matrix ny g.Dof ℝ) (T : ℝ) :
    g.physMassMatrixᵀ * adjointSensitivityMatrix g.physMassMatrix g.stiffnessMatrix C T T = -Cᵀ :=
  Papers.arxiv_2306_12736.transpose_mul_adjointSensitivityMatrix_terminal
    (isUnit_iff_ne_zero.mpr g.posDef_physMassMatrix.det_pos.ne') g.stiffnessMatrix C T

/-- Global uniqueness of the continuous adjoint FVP on any `ThermalGalerkin` model. -/
theorem eq_adjointSensitivityMatrix_of_fvp {C : Matrix ny g.Dof ℝ} {T : ℝ}
    {S : ℝ → Matrix g.Dof ny ℝ}
    (hDiff : ∀ t, DifferentiableAt ℝ S t)
    (hODE : ∀ t, g.physMassMatrixᵀ * deriv S t = g.stiffnessMatrix * S t)
    (hTerm : g.physMassMatrixᵀ * S T = -Cᵀ) :
    S = adjointSensitivityMatrix g.physMassMatrix g.stiffnessMatrix C T :=
  Papers.arxiv_2306_12736.eq_adjointSensitivityMatrix_of_fvp
    (isUnit_iff_ne_zero.mpr g.posDef_physMassMatrix.det_pos.ne') hDiff hODE hTerm

/-- Continuous adjoint-to-forward duality identity for any `ThermalGalerkin` model. -/
theorem neg_transpose_adjointSensitivityMatrix_mul (C : Matrix ny g.Dof ℝ) (T t : ℝ) :
    -(adjointSensitivityMatrix g.physMassMatrix g.stiffnessMatrix C T (T - t))ᵀ *
        g.physMassMatrix =
      C * forwardStateHomog g.physMassMatrix g.stiffnessMatrix t :=
  Papers.arxiv_2306_12736.neg_transpose_adjointSensitivityMatrix_mul
    (isUnit_iff_ne_zero.mpr g.posDef_physMassMatrix.det_pos.ne')
    g.isSymm_stiffnessMatrix C T t

/-- Fréchet derivative of $x_0 \mapsto C x(t_s; x_0)$ on any `ThermalGalerkin` model. -/
theorem hasFDerivAt_output_initial [Fintype nu] (N : Matrix g.Dof nu ℝ)
    (C : Matrix ny g.Dof ℝ) (u : ℝ → nu → ℝ) (T t_s : ℝ) (x0 : g.Dof → ℝ) :
    HasFDerivAt (fun x ↦ C *ᵥ forwardTrajectory g.physMassMatrix g.stiffnessMatrix N u x t_s)
      ((Matrix.toLin'
        (-(adjointSensitivityMatrix g.physMassMatrix g.stiffnessMatrix C T (T - t_s))ᵀ *
          g.physMassMatrix)).toContinuousLinearMap)
      x0 :=
  Papers.arxiv_2306_12736.hasFDerivAt_output_initial
    (isUnit_iff_ne_zero.mpr g.posDef_physMassMatrix.det_pos.ne')
    g.isSymm_stiffnessMatrix N C u T t_s x0

/-- Stacked continuous linearized map representation via `adjointSensitivityMatrix` on any
`ThermalGalerkin` model. -/
theorem linearParamToObs_eq_neg_adjoint {nt : ℕ} (C : Matrix ny g.Dof ℝ) (T : ℝ)
    (tGrid : Fin (nt + 1) → ℝ) :
    linearParamToObs g.physMassMatrix g.stiffnessMatrix C tGrid =
      Matrix.of fun p j ↦
        (-(adjointSensitivityMatrix g.physMassMatrix g.stiffnessMatrix C T (T - tGrid p.1))ᵀ *
          g.physMassMatrix) p.2 j :=
  Papers.arxiv_2306_12736.linearParamToObs_eq_neg_adjoint
    (isUnit_iff_ne_zero.mpr g.posDef_physMassMatrix.det_pos.ne')
    g.isSymm_stiffnessMatrix C T tGrid

/-- Symmetric positive definiteness of $\mathcal{M}^{\mathsf{T}} + \tau \mathcal{K}$ on any
`ThermalGalerkin` model for `0 ≤ τ`. -/
theorem posDef_transpose_physMassMatrix_add_smul_stiffnessMatrix {τ : ℝ} (hτ : 0 ≤ τ) :
    (g.physMassMatrixᵀ + τ • g.stiffnessMatrix).PosDef :=
  posDef_transpose_add_smul g.posDef_physMassMatrix g.posSemidef_stiffnessMatrix hτ

/-- Existence and uniqueness of the repaired backwards implicit-Euler adjoint FVP on any
`ThermalGalerkin` model for any positive step size `0 < τ`. -/
theorem discreteAdjoint_iff_repaired_euler {C : Matrix ny g.Dof ℝ} {nt : ℕ} {τ : ℝ}
    (hτ : 0 < τ) {S : Fin (nt + 1) → Matrix g.Dof ny ℝ} :
    (g.physMassMatrixᵀ * S (Fin.last nt) = -Cᵀ ∧
      ∀ s : Fin nt,
        (1 / τ) • (g.physMassMatrixᵀ * S s.succ - g.physMassMatrixᵀ * S s.castSucc) =
          g.stiffnessMatrix * S s.castSucc) ↔
      S = discreteAdjoint g.physMassMatrix g.stiffnessMatrix C nt τ :=
  Papers.arxiv_2306_12736.discreteAdjoint_iff_repaired_euler
    (isUnit_iff_ne_zero.mpr g.posDef_physMassMatrix.det_pos.ne')
    (isUnit_det_transpose_add_smul g.posDef_physMassMatrix g.posSemidef_stiffnessMatrix hτ.le)
    hτ.ne'

/-- Exact discrete adjoint-to-forward block duality on any `ThermalGalerkin` model for `0 ≤ τ`. -/
theorem stackedDiscreteAdjoint_block_eq (C : Matrix ny g.Dof ℝ) (nt : ℕ) {τ : ℝ} (hτ : 0 ≤ τ)
    (s : Fin (nt + 1)) :
    -(discreteAdjoint g.physMassMatrix g.stiffnessMatrix C nt τ s.rev)ᵀ * g.physMassMatrix =
      C * (((τ • g.stiffnessMatrix + g.physMassMatrix)⁻¹ * g.physMassMatrix) ^ s.1) := by
  have hA : IsUnit (τ • g.stiffnessMatrix + g.physMassMatrix).det := by
    rw [add_comm, ← g.isSymm_physMassMatrix.eq]
    exact isUnit_det_transpose_add_smul g.posDef_physMassMatrix g.posSemidef_stiffnessMatrix hτ
  exact Papers.arxiv_2306_12736.stackedDiscreteAdjoint_block_eq
    (isUnit_iff_ne_zero.mpr g.posDef_physMassMatrix.det_pos.ne')
    g.isSymm_physMassMatrix g.isSymm_stiffnessMatrix hA C nt s

end ThermalGalerkin

end ThermalGalerkinSpecializations

/-! ### 5. Discrepancy Counterexamples for the Unamended Discrete Adjoint Display -/

section DiscrepancyCounterexamples

section UnsolvabilityGeneral

variable {nx ny : Type*} [Fintype nx]

/-- Unsolvability of the unamended $-\mathcal{K}$ backward-Euler adjoint step whenever
$\mathcal{M}^{\mathsf{T}} = \tau \mathcal{K}$ and $C \neq 0$: no discrete trajectory
`S : Fin 2 → Matrix nx ny ℝ` satisfies both $\mathcal{M}^{\mathsf{T}} S_1 = -C^{\mathsf{T}}$ and
$(\mathcal{M}^{\mathsf{T}} S_1 - \mathcal{M}^{\mathsf{T}} S_0) / \tau = -\mathcal{K} S_0$. -/
theorem not_exists_unamended_discreteAdjoint_of_transpose_eq {ℳ 𝒦 : Matrix nx nx ℝ}
    {C : Matrix ny nx ℝ} {τ : ℝ} (hℳ : ℳᵀ = τ • 𝒦) (hC : C ≠ 0) :
    ¬ ∃ S : Fin 2 → Matrix nx ny ℝ,
      ℳᵀ * S 1 = -Cᵀ ∧ (1 / τ) • (ℳᵀ * S 1 - ℳᵀ * S 0) = -𝒦 * S 0 := by
  rintro ⟨S, hTerm, hStep⟩
  rcases eq_or_ne τ 0 with rfl | hτ
  · rw [zero_smul] at hℳ
    rw [hℳ, Matrix.zero_mul, zero_eq_neg] at hTerm
    exact hC (by rw [← Matrix.transpose_transpose C, hTerm, Matrix.transpose_zero])
  · have hs := congrArg (fun X ↦ τ • X) hStep
    simp only [smul_smul, mul_one_div_cancel hτ, one_smul] at hs
    rw [Matrix.neg_mul, smul_neg, ← Matrix.smul_mul, ← hℳ] at hs
    have hzero : ℳᵀ * S 1 = 0 := by
      have hadd := congrArg (fun X ↦ X + ℳᵀ * S 0) hs
      simpa only [sub_add_cancel, neg_add_cancel] using hadd
    rw [hzero, zero_eq_neg] at hTerm
    exact hC (by rw [← Matrix.transpose_transpose C, hTerm, Matrix.transpose_zero])

/-- Unsolvability of the unamended $-\mathcal{K}$ backward-Euler adjoint step under the standing
symmetry assumption `𝒦.IsSymm` whenever `ℳ = τ • 𝒦` and `C ≠ 0`. -/
theorem not_exists_unamended_discreteAdjoint_of_eq {ℳ 𝒦 : Matrix nx nx ℝ}
    {C : Matrix ny nx ℝ} {τ : ℝ} (h𝒦 : 𝒦.IsSymm) (hℳ : ℳ = τ • 𝒦) (hC : C ≠ 0) :
    ¬ ∃ S : Fin 2 → Matrix nx ny ℝ,
      ℳᵀ * S 1 = -Cᵀ ∧ (1 / τ) • (ℳᵀ * S 1 - ℳᵀ * S 0) = -𝒦 * S 0 := by
  have hℳt : ℳᵀ = τ • 𝒦 := by rw [hℳ, Matrix.transpose_smul, h𝒦.eq]
  exact not_exists_unamended_discreteAdjoint_of_transpose_eq hℳt hC

end UnsolvabilityGeneral

section MatrixCounterexamples

variable {nx ny : Type*} [Fintype nx] [DecidableEq nx]

/-- Concrete symmetric positive definite witness (`ℳ = 1`, `𝒦 = 1`, `C = 1`, `τ = 1` on any
`[Nonempty nx]`) for which both `ℳ.PosDef` and `𝒦.PosDef` hold, yet the unamended $-\mathcal{K}$
discrete adjoint equation admits no solution. -/
theorem not_exists_unamended_discreteAdjoint_one [Nonempty nx] :
    (1 : Matrix nx nx ℝ).PosDef ∧
      (0 : ℝ) < 1 ∧
      ¬ ∃ S : Fin 2 → Matrix nx nx ℝ,
        (1 : Matrix nx nx ℝ)ᵀ * S 1 = -(1 : Matrix nx nx ℝ)ᵀ ∧
          (1 / (1 : ℝ)) • ((1 : Matrix nx nx ℝ)ᵀ * S 1 - (1 : Matrix nx nx ℝ)ᵀ * S 0) =
            -(1 : Matrix nx nx ℝ) * S 0 := by
  refine ⟨Matrix.PosDef.one, zero_lt_one, ?_⟩
  have hone_ne : (1 : Matrix nx nx ℝ) ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty nx›
    intro h
    have hi := congrArg (fun M : Matrix nx nx ℝ ↦ M i₀ i₀) h
    simp at hi
  exact not_exists_unamended_discreteAdjoint_of_eq Matrix.isSymm_one (one_smul ℝ _).symm hone_ne

/-- Terminal-condition discrepancy: for any `ℳ 𝒦 : Matrix nx nx ℝ`, `C : Matrix ny nx ℝ`, and
`τ : ℝ` with `C * ℳ ≠ C`, setting $S_T = -C^{\mathsf{T}}$ yields
$-S_T^{\mathsf{T}} \mathcal{M} = C \mathcal{M} \neq C = C ((\tau \mathcal{K} + \mathcal{M})^{-1}
\mathcal{M})^0$. -/
theorem unamended_terminal_ne_forward_zero {ℳ : Matrix nx nx ℝ} (𝒦 : Matrix nx nx ℝ)
    {C : Matrix ny nx ℝ} (τ : ℝ) (hC : C * ℳ ≠ C) {S_T : Matrix nx ny ℝ} (hST : S_T = -Cᵀ) :
    -(S_T)ᵀ * ℳ = C * ℳ ∧
      C * (((τ • 𝒦 + ℳ)⁻¹ * ℳ) ^ 0) = C ∧
      -(S_T)ᵀ * ℳ ≠ C * (((τ • 𝒦 + ℳ)⁻¹ * ℳ) ^ 0) := by
  have h1 : -(S_T)ᵀ * ℳ = C * ℳ := by
    rw [hST, Matrix.transpose_neg, neg_neg, Matrix.transpose_transpose]
  have h2 : C * (((τ • 𝒦 + ℳ)⁻¹ * ℳ) ^ 0) = C := by
    rw [pow_zero, Matrix.mul_one]
  exact ⟨h1, h2, by rwa [h1, h2]⟩

/-- Concrete symmetric positive definite witness (`ℳ = (2 : ℝ) • 1`, `𝒦 = 1`, `C = 1`, `τ = 1` on
`[Nonempty nx]`) showing that the unamended terminal condition $S_T = -C^{\mathsf{T}}$ disagrees
with the $s = 0$ forward sensitivity block $C$. -/
theorem unamended_terminal_counterexample_spd [Nonempty nx] :
    let ℳ : Matrix nx nx ℝ := (2 : ℝ) • 1
    let 𝒦 : Matrix nx nx ℝ := 1
    let C : Matrix nx nx ℝ := 1
    let τ : ℝ := 1
    let S_T : Matrix nx nx ℝ := -Cᵀ
    ℳ.PosDef ∧ 𝒦.PosDef ∧
      -(S_T)ᵀ * ℳ = (2 : ℝ) • 1 ∧
      C * (((τ • 𝒦 + ℳ)⁻¹ * ℳ) ^ 0) = 1 ∧
      -(S_T)ᵀ * ℳ ≠ C * (((τ • 𝒦 + ℳ)⁻¹ * ℳ) ^ 0) := by
  dsimp only
  have hne : (1 : Matrix nx nx ℝ) * ((2 : ℝ) • (1 : Matrix nx nx ℝ)) ≠ 1 := by
    rw [Matrix.one_mul]
    obtain ⟨i₀⟩ := ‹Nonempty nx›
    intro h
    have hi := congrArg (fun M : Matrix nx nx ℝ ↦ M i₀ i₀) h
    norm_num at hi
  obtain ⟨h1, h2, h3⟩ := unamended_terminal_ne_forward_zero (1 : Matrix nx nx ℝ) (1 : ℝ) hne rfl
  rw [Matrix.one_mul] at h1
  exact ⟨Matrix.PosDef.one.smul two_pos, Matrix.PosDef.one, h1, h2, h3⟩

private lemma inv_smul_one_eq (c : ℝ) (hc : c ≠ 0) :
    (c • (1 : Matrix nx nx ℝ))⁻¹ = c⁻¹ • (1 : Matrix nx nx ℝ) := by
  have hmul : (c • (1 : Matrix nx nx ℝ)) * (c⁻¹ • (1 : Matrix nx nx ℝ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hdet : IsUnit (c • (1 : Matrix nx nx ℝ)).det := by
    have hdet_mul := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet_mul
    exact IsUnit.of_mul_eq_one _ hdet_mul
  calc
    (c • (1 : Matrix nx nx ℝ))⁻¹
      = (c • (1 : Matrix nx nx ℝ))⁻¹ * ((c • (1 : Matrix nx nx ℝ)) * (c⁻¹ • 1)) := by
        rw [hmul, Matrix.mul_one]
    _ = ((c • (1 : Matrix nx nx ℝ))⁻¹ * (c • 1)) * (c⁻¹ • 1) := by rw [Matrix.mul_assoc]
    _ = c⁻¹ • 1 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Concrete symmetric positive definite witness (`ℳ = (2 : ℝ) • 1`, `𝒦 = 1`, `C = 1`, `τ = 1` on
`[Nonempty nx]`) for which $\mathcal{M}^{\mathsf{T}} - \tau \mathcal{K} = 1$ is also symmetric
positive definite, yet solving $\mathcal{M}^{\mathsf{T}} S_1 = -C^{\mathsf{T}}$ and the unamended
step $(\mathcal{M}^{\mathsf{T}} S_1 - \mathcal{M}^{\mathsf{T}} S_0) / \tau = -\mathcal{K} S_0$
produces $-S_0^{\mathsf{T}} \mathcal{M} = 2 I \neq \frac{2}{3} I =
C ((\tau \mathcal{K} + \mathcal{M})^{-1} \mathcal{M})$. -/
theorem unamended_step_counterexample_spd [Nonempty nx] :
    let ℳ : Matrix nx nx ℝ := (2 : ℝ) • 1
    let 𝒦 : Matrix nx nx ℝ := 1
    let C : Matrix nx nx ℝ := 1
    let τ : ℝ := 1
    ℳ.PosDef ∧ 𝒦.PosDef ∧ (ℳᵀ - τ • 𝒦).PosDef ∧
      ∀ S : Fin 2 → Matrix nx nx ℝ,
        ℳᵀ * S 1 = -Cᵀ →
        (1 / τ) • (ℳᵀ * S 1 - ℳᵀ * S 0) = -𝒦 * S 0 →
        -(S 0)ᵀ * ℳ = (2 : ℝ) • 1 ∧
          C * ((τ • 𝒦 + ℳ)⁻¹ * ℳ) = (2 / 3 : ℝ) • 1 ∧
          -(S 0)ᵀ * ℳ ≠ C * ((τ • 𝒦 + ℳ)⁻¹ * ℳ) := by
  dsimp only
  have hsub_pd : (((2 : ℝ) • (1 : Matrix nx nx ℝ))ᵀ - (1 : ℝ) • (1 : Matrix nx nx ℝ)).PosDef := by
    have heq : ((2 : ℝ) • (1 : Matrix nx nx ℝ))ᵀ - (1 : ℝ) • (1 : Matrix nx nx ℝ) = 1 := by
      rw [Matrix.transpose_smul, Matrix.transpose_one, ← sub_smul]
      norm_num
    rw [heq]
    exact Matrix.PosDef.one
  refine ⟨Matrix.PosDef.one.smul two_pos, Matrix.PosDef.one, hsub_pd, ?_⟩
  intro S hTerm hStep
  have hS0 : S 0 = -1 := by
    rw [hTerm, div_one, one_smul, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.one_mul] at hStep
    have hadd := congrArg (fun X : Matrix nx nx ℝ ↦ X + (2 : ℝ) • S 0) hStep
    rw [sub_add_cancel] at hadd
    have hrhs : -S 0 + (2 : ℝ) • S 0 = S 0 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hrhs] at hadd
    exact hadd.symm
  have hlhs : -(S 0)ᵀ * ((2 : ℝ) • (1 : Matrix nx nx ℝ)) = (2 : ℝ) • 1 := by
    rw [hS0, Matrix.transpose_neg, Matrix.transpose_one, neg_neg, Matrix.one_mul]
  have hrhs : (1 : Matrix nx nx ℝ) *
      ((((1 : ℝ) • (1 : Matrix nx nx ℝ) + (2 : ℝ) • 1)⁻¹) * ((2 : ℝ) • 1)) = (2 / 3 : ℝ) • 1 := by
    have h3 : (1 : ℝ) • (1 : Matrix nx nx ℝ) + (2 : ℝ) • 1 = (3 : ℝ) • 1 := by
      rw [← add_smul]
      norm_num
    rw [Matrix.one_mul, h3, inv_smul_one_eq 3 (by norm_num), Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul]
    congr 1
    norm_num
  have hne : (2 : ℝ) • (1 : Matrix nx nx ℝ) ≠ (2 / 3 : ℝ) • 1 := by
    obtain ⟨i₀⟩ := ‹Nonempty nx›
    intro h
    have hi := congrArg (fun M : Matrix nx nx ℝ ↦ M i₀ i₀) h
    norm_num at hi
  exact ⟨hlhs, hrhs, by rwa [hlhs, hrhs]⟩

/-- Non-vacuity witness for `unamended_step_counterexample_spd`: explicit trajectory
`S : Fin 2 → Matrix nx nx ℝ` solving $\mathcal{M}^{\mathsf{T}} S_1 = -C^{\mathsf{T}}$ and the
unamended $-\mathcal{K}$ step for `ℳ = (2 : ℝ) • 1`, `𝒦 = 1`, `C = 1`, `τ = 1`. -/
theorem exists_unamended_step_solution_spd :
    let ℳ : Matrix nx nx ℝ := (2 : ℝ) • 1
    let 𝒦 : Matrix nx nx ℝ := 1
    let C : Matrix nx nx ℝ := 1
    let τ : ℝ := 1
    ∃ S : Fin 2 → Matrix nx nx ℝ,
      ℳᵀ * S 1 = -Cᵀ ∧ (1 / τ) • (ℳᵀ * S 1 - ℳᵀ * S 0) = -𝒦 * S 0 := by
  dsimp only
  refine ⟨![(-1 : ℝ) • (1 : Matrix nx nx ℝ), (-1 / 2 : ℝ) • (1 : Matrix nx nx ℝ)], ?_, ?_⟩
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    rw [← neg_one_smul ℝ (1 : Matrix nx nx ℝ)]
    congr 1
    norm_num
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [div_one, one_smul, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, ← sub_smul, Matrix.neg_mul, Matrix.one_mul, ← neg_smul]
    congr 1
    norm_num

end MatrixCounterexamples

/-! #### Inhabited `ThermalGalerkin` Counterexample Models -/

section ThermalGalerkinCounterexamples

/-- Concrete one-degree-of-freedom `ThermalComponent` on `ℝ` with density `ρ > 0`, unit heat
capacity `cp = 1`, interior diffusion coefficient `κ ≥ 0`, and insulated boundary (`αEnv = 0`). -/
noncomputable def adjointTestComponent (ρ : ℝ) (hρ : 0 < ρ) (κ : ℝ) (hκ : 0 ≤ κ) :
    ThermalComponent where
  H := ℝ
  V := ℝ
  ιL2 := LinearMap.id
  dof := 1
  Φ := fun _ ↦ 1
  basisLI := Fintype.linearIndependent_iff.mpr fun _ hc i ↦ by
    rw [Subsingleton.elim i 0]
    simpa using hc
  injOnSpan := fun _ _ h ↦ Subtype.ext h
  ρ := ρ
  cp := 1
  ρ_pos := hρ
  cp_pos := zero_lt_one
  diffForm := κ • LinearMap.mul ℝ ℝ
  diffForm_symm := fun u v ↦ by simp [mul_comm]
  diffForm_nonneg := fun u ↦ mul_nonneg hκ (mul_self_nonneg u)
  GEnv := ℝ
  traceEnv := 0
  αEnv := 0
  αEnv_nonneg := le_refl 0

/-- Definitional unfolding of `adjointTestComponent`. -/
theorem adjointTestComponent_def (ρ : ℝ) (hρ : 0 < ρ) (κ : ℝ) (hκ : 0 ≤ κ) :
    adjointTestComponent ρ hρ κ hκ =
      { H := ℝ
        V := ℝ
        ιL2 := LinearMap.id
        dof := 1
        Φ := fun _ ↦ 1
        basisLI := Fintype.linearIndependent_iff.mpr fun _ hc i ↦ by
          rw [Subsingleton.elim i 0]
          simpa using hc
        injOnSpan := fun _ _ h ↦ Subtype.ext h
        ρ := ρ
        cp := 1
        ρ_pos := hρ
        cp_pos := zero_lt_one
        diffForm := κ • LinearMap.mul ℝ ℝ
        diffForm_symm := fun u v ↦ by simp [mul_comm]
        diffForm_nonneg := fun u ↦ mul_nonneg hκ (mul_self_nonneg u)
        GEnv := ℝ
        traceEnv := 0
        αEnv := 0
        αEnv_nonneg := le_refl 0 } := by rfl

/-- Concrete single-component `ThermalGalerkin` model built from `adjointTestComponent ρ hρ κ hκ`,
satisfying all standing physical mass and stiffness assumptions of `ThermalGalerkin`. -/
noncomputable def adjointTestGalerkin (ρ : ℝ) (hρ : 0 < ρ) (κ : ℝ) (hκ : 0 ≤ κ) :
    ThermalGalerkin where
  nComp := 1
  nIface := 0
  comp := fun _ ↦ adjointTestComponent ρ hρ κ hκ
  iface := Fin.elim0

/-- Definitional unfolding of `adjointTestGalerkin`. -/
theorem adjointTestGalerkin_def (ρ : ℝ) (hρ : 0 < ρ) (κ : ℝ) (hκ : 0 ≤ κ) :
    adjointTestGalerkin ρ hρ κ hκ =
      { nComp := 1
        nIface := 0
        comp := fun _ ↦ adjointTestComponent ρ hρ κ hκ
        iface := Fin.elim0 } := by rfl

@[simp, grind =]
theorem adjointTestGalerkin_physMassMatrix (ρ : ℝ) (hρ : 0 < ρ) (κ : ℝ) (hκ : 0 ≤ κ) :
    (adjointTestGalerkin ρ hρ κ hκ).physMassMatrix =
      ρ • (1 : Matrix (adjointTestGalerkin ρ hρ κ hκ).Dof
        (adjointTestGalerkin ρ hρ κ hκ).Dof ℝ) := by
  ext ⟨⟨i, hi⟩, ⟨k, hk⟩⟩ ⟨⟨j, hj⟩, ⟨l, hl⟩⟩
  obtain rfl : i = 0 := by change i < 1 at hi; omega
  obtain rfl : j = 0 := by change j < 1 at hj; omega
  obtain rfl : k = 0 := by change k < 1 at hk; omega
  obtain rfl : l = 0 := by change l < 1 at hl; omega
  simp only [ThermalGalerkin.physMassMatrix_apply_same, ThermalComponent.physMassMatrix_apply,
    ThermalComponent.massMatrix_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one]
  change (adjointTestComponent ρ hρ κ hκ).ρ * (adjointTestComponent ρ hρ κ hκ).cp *
      inner ℝ (1 : ℝ) (1 : ℝ) = ρ
  simp [adjointTestComponent_def]

@[simp, grind =]
theorem adjointTestGalerkin_stiffnessMatrix (ρ : ℝ) (hρ : 0 < ρ) (κ : ℝ) (hκ : 0 ≤ κ) :
    (adjointTestGalerkin ρ hρ κ hκ).stiffnessMatrix =
      κ • (1 : Matrix (adjointTestGalerkin ρ hρ κ hκ).Dof
        (adjointTestGalerkin ρ hρ κ hκ).Dof ℝ) := by
  ext ⟨⟨i, hi⟩, ⟨k, hk⟩⟩ ⟨⟨j, hj⟩, ⟨l, hl⟩⟩
  obtain rfl : i = 0 := by change i < 1 at hi; omega
  obtain rfl : j = 0 := by change j < 1 at hj; omega
  obtain rfl : k = 0 := by change k < 1 at hk; omega
  obtain rfl : l = 0 := by change l < 1 at hl; omega
  rw [ThermalGalerkin.stiffnessMatrix_apply, ThermalGalerkin.coupledForm_def]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  let g := adjointTestGalerkin ρ hρ κ hκ
  let idx0 : Fin g.nComp := ⟨0, hi⟩
  have huniv : (Finset.univ : Finset (Fin g.nComp)) = {idx0} := by
    ext ⟨m, hm⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Fin.ext_iff, idx0, true_iff]
    change m < 1 at hm
    omega
  have hsum2 : ∑ e : Fin g.nIface,
      (g.iface e).αCoupling *
        inner ℝ
          ((g.iface e).traceLeft (g.globalBasis ⟨idx0, ⟨0, hl⟩⟩ (g.iface e).left) -
            (g.iface e).traceRight (g.globalBasis ⟨idx0, ⟨0, hl⟩⟩ (g.iface e).right))
          ((g.iface e).traceLeft (g.globalBasis ⟨idx0, ⟨0, hk⟩⟩ (g.iface e).left) -
            (g.iface e).traceRight (g.globalBasis ⟨idx0, ⟨0, hk⟩⟩ (g.iface e).right)) = 0 :=
    Finset.sum_eq_zero fun ⟨e, he⟩ _ ↦ by change e < 0 at he; omega
  change (∑ m : Fin g.nComp,
      ((g.comp m).diffForm (g.globalBasis ⟨idx0, ⟨0, hl⟩⟩ m) (g.globalBasis ⟨idx0, ⟨0, hk⟩⟩ m) +
        (g.comp m).αEnv *
          inner ℝ ((g.comp m).traceEnv (g.globalBasis ⟨idx0, ⟨0, hl⟩⟩ m))
            ((g.comp m).traceEnv (g.globalBasis ⟨idx0, ⟨0, hk⟩⟩ m)))) +
      ∑ e : Fin g.nIface,
        (g.iface e).αCoupling *
          inner ℝ
            ((g.iface e).traceLeft (g.globalBasis ⟨idx0, ⟨0, hl⟩⟩ (g.iface e).left) -
              (g.iface e).traceRight (g.globalBasis ⟨idx0, ⟨0, hl⟩⟩ (g.iface e).right))
            ((g.iface e).traceLeft (g.globalBasis ⟨idx0, ⟨0, hk⟩⟩ (g.iface e).left) -
              (g.iface e).traceRight (g.globalBasis ⟨idx0, ⟨0, hk⟩⟩ (g.iface e).right)) = κ
  rw [hsum2, add_zero, huniv, Finset.sum_singleton, ThermalGalerkin.globalBasis_apply_same]
  change κ * (1 * 1) + 0 * inner ℝ (0 : ℝ) (0 : ℝ) = κ
  simp

/-- Nonemptiness of the spatial degree-of-freedom type of `adjointTestGalerkin`. -/
instance instNonemptyAdjointTestGalerkinDof (ρ : ℝ) (hρ : 0 < ρ) (κ : ℝ) (hκ : 0 ≤ κ) :
    Nonempty (adjointTestGalerkin ρ hρ κ hκ).Dof :=
  ⟨⟨⟨0, Nat.zero_lt_one⟩, ⟨0, Nat.zero_lt_one⟩⟩⟩

/-- Symmetric positive definiteness of `stiffnessMatrix` on `adjointTestGalerkin` when `0 < κ`. -/
theorem posDef_stiffnessMatrix_adjointTestGalerkin (ρ : ℝ) (hρ : 0 < ρ) {κ : ℝ} (hκ : 0 < κ) :
    (adjointTestGalerkin ρ hρ κ hκ.le).stiffnessMatrix.PosDef := by
  rw [adjointTestGalerkin_stiffnessMatrix]
  exact Matrix.PosDef.one.smul hκ

/-- On the inhabited `ThermalGalerkin` model `adjointTestGalerkin 1 zero_lt_one 1 zero_le_one`
with positive definite `physMassMatrix` and `stiffnessMatrix`, step size `τ = 1`, and identity
sensor matrix `C = 1`, the unamended $-\mathcal{K}$ discrete adjoint equation has no solution. -/
theorem not_exists_unamended_adjointTestGalerkin :
    let g := adjointTestGalerkin 1 zero_lt_one 1 zero_le_one
    g.physMassMatrix.PosDef ∧ g.stiffnessMatrix.PosDef ∧
      ¬ ∃ S : Fin 2 → Matrix g.Dof g.Dof ℝ,
        g.physMassMatrixᵀ * S 1 = -(1 : Matrix g.Dof g.Dof ℝ)ᵀ ∧
          (1 / (1 : ℝ)) • (g.physMassMatrixᵀ * S 1 - g.physMassMatrixᵀ * S 0) =
            -g.stiffnessMatrix * S 0 := by
  dsimp only
  let g := adjointTestGalerkin 1 zero_lt_one 1 zero_le_one
  refine ⟨g.posDef_physMassMatrix,
    posDef_stiffnessMatrix_adjointTestGalerkin 1 zero_lt_one zero_lt_one, ?_⟩
  rw [adjointTestGalerkin_physMassMatrix, adjointTestGalerkin_stiffnessMatrix, one_smul]
  exact not_exists_unamended_discreteAdjoint_one.2.2

/-- On the inhabited `ThermalGalerkin` model `adjointTestGalerkin 2 two_pos 1 zero_le_one` with
positive definite `physMassMatrix`, `stiffnessMatrix`, and
`physMassMatrixᵀ - (1 : ℝ) • stiffnessMatrix`, both the unamended terminal condition
$S_T = -C^{\mathsf{T}}$ at $s = 0$ and the unamended $-\mathcal{K}$ step at $s = 1$ disagree with
the forward implicit-Euler sensitivity blocks. -/
theorem unamended_disagreement_adjointTestGalerkin :
    let g := adjointTestGalerkin 2 two_pos 1 zero_le_one
    let C : Matrix g.Dof g.Dof ℝ := 1
    let τ : ℝ := 1
    g.physMassMatrix.PosDef ∧ g.stiffnessMatrix.PosDef ∧
      (g.physMassMatrixᵀ - τ • g.stiffnessMatrix).PosDef ∧
      (-(-Cᵀ)ᵀ * g.physMassMatrix ≠
        C * (((τ • g.stiffnessMatrix + g.physMassMatrix)⁻¹ * g.physMassMatrix) ^ 0)) ∧
      (∀ S : Fin 2 → Matrix g.Dof g.Dof ℝ,
        g.physMassMatrixᵀ * S 1 = -Cᵀ →
        (1 / τ) • (g.physMassMatrixᵀ * S 1 - g.physMassMatrixᵀ * S 0) =
          -g.stiffnessMatrix * S 0 →
        -(S 0)ᵀ * g.physMassMatrix ≠
          C * ((τ • g.stiffnessMatrix + g.physMassMatrix)⁻¹ * g.physMassMatrix)) := by
  dsimp only
  have hM : (adjointTestGalerkin 2 two_pos 1 zero_le_one).physMassMatrix =
      (2 : ℝ) • (1 : Matrix (adjointTestGalerkin 2 two_pos 1 zero_le_one).Dof
        (adjointTestGalerkin 2 two_pos 1 zero_le_one).Dof ℝ) :=
    adjointTestGalerkin_physMassMatrix 2 two_pos 1 zero_le_one
  have hK : (adjointTestGalerkin 2 two_pos 1 zero_le_one).stiffnessMatrix =
      (1 : Matrix (adjointTestGalerkin 2 two_pos 1 zero_le_one).Dof
        (adjointTestGalerkin 2 two_pos 1 zero_le_one).Dof ℝ) := by
    rw [adjointTestGalerkin_stiffnessMatrix, one_smul]
  obtain ⟨_, _, _, _, hterm_ne⟩ :=
    unamended_terminal_counterexample_spd (nx := (adjointTestGalerkin 2 two_pos 1 zero_le_one).Dof)
  obtain ⟨_, _, hsub_pd, hstep⟩ :=
    unamended_step_counterexample_spd (nx := (adjointTestGalerkin 2 two_pos 1 zero_le_one).Dof)
  refine ⟨(adjointTestGalerkin 2 two_pos 1 zero_le_one).posDef_physMassMatrix,
    posDef_stiffnessMatrix_adjointTestGalerkin 2 two_pos zero_lt_one, ?_, ?_, ?_⟩
  · rwa [hM, hK]
  · rwa [hM, hK]
  · intro S hTerm hStep
    rw [hM] at hTerm hStep ⊢
    rw [hK] at hStep ⊢
    exact (hstep S hTerm hStep).2.2

end ThermalGalerkinCounterexamples

end DiscrepancyCounterexamples

end Papers.arxiv_2306_12736
