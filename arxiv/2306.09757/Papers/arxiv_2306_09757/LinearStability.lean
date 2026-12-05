module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Piccini, Elias August, Sigurdur
   Hafstein, Stefania Andersen, "Sufficient Stability Conditions for a Class of Switched Systems
   with Multiple Steady States", arXiv:2306.09757 (v1), https://arxiv.org/abs/2306.09757, DOI:
   https://doi.org/10.1109/LCSYS.2023.3288735. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09757.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Asymptotic Stability for Linear Switched Systems (Section III)

Formalization of Section III (*Asymptotic Stability for Linear Systems*) of `arXiv:2306.09757v1`
(*Sufficient Stability Conditions for a Class of Switched Systems with Multiple Steady States*):

1. **Linear switched systems and homogeneity of solutions (lines 220–228)**:
   `linearVecField`, `linearSwitchedField`, `linearVecFieldCLM`, and the homogeneity property
   `IsSwitchedSolution.const_smul` ($\phi_\sigma(t, c x_0) = c \phi_\sigma(t, x_0)$) and
   `isSwitchedSolution_const_smul_iff`.
2. **Matrix exponential solutions and interiority of the origin in absorbing sets**:
   `linearExpTrajectory`, `isODESolution_linearExpTrajectory`, `linearExpTrajectory_neg_cancel`,
   and `zero_mem_interior_of_isAbsorbingSet_linear` showing that every absorbing set $\mathcal{B}$
   of a linear switched system contains an open neighborhood of the origin.
3. **Theorem 4 (`\label{thm1}`, lines 219–241)**:
   `IsSwitchedLyapunovStableOrigin`, `IsSwitchedGloballyAttractiveOrigin`,
   `IsSwitchedGloballyAsymptoticallyStable`, proved in full generality for bounded absorbing sets
   (`isSwitchedLyapunovStableOrigin_of_isBounded_isAbsorbingSet`,
   `isSwitchedGloballyAttractiveOrigin_of_isBounded_isAbsorbingSet`,
   `isSwitchedGloballyAsymptoticallyStable_of_isBounded_isAbsorbingSet`,
   `tendsto_linearExpTrajectory_zero_of_isBounded_isAbsorbingSet`), together with the compact
   absorbing set corollaries (`..._of_isAbsorbingSet`) and
   `isSwitchedGloballyAsymptoticallyStable_of_isUltimatelyBounded`.
4. **Corollary 1 (`\label{cor1}`, lines 244–248)**:
   `IsPeriodicTrajectory`, `IsNontrivialPeriodicTrajectory`, proved for bounded absorbing sets
   (`eq_zero_of_isPeriodicTrajectory_of_isBounded_isAbsorbingSet`,
   `not_isNontrivialPeriodicTrajectory_of_isBounded_isAbsorbingSet`) and specialized to compact
   absorbing sets (`eq_zero_of_isPeriodicTrajectory_of_isAbsorbingSet`,
   `not_isNontrivialPeriodicTrajectory_of_isAbsorbingSet`).
5. **Concrete joint non-vacuity verification in dimension $n = 2, N = 2$**:
   `concreteLinearMatrices`, `concreteAbsorbingBall`, `isAbsorbingSet_concreteAbsorbingBall`,
   `isSwitchedGloballyAsymptoticallyStable_concreteLinearMatrices`, and
   `not_isNontrivialPeriodicTrajectory_concreteLinearMatrices`.

## Main declarations

- `Papers.«arxiv-2306.09757».linearVecField`
- `Papers.«arxiv-2306.09757».linearSwitchedField`
- `Papers.«arxiv-2306.09757».linearVecFieldCLM`
- `Papers.«arxiv-2306.09757».IsSwitchedSolution.const_smul`
- `Papers.«arxiv-2306.09757».linearExpTrajectory`
- `Papers.«arxiv-2306.09757».isODESolution_linearExpTrajectory`
- `Papers.«arxiv-2306.09757».zero_mem_interior_of_isAbsorbingSet_linear`
- `Papers.«arxiv-2306.09757».IsSwitchedLyapunovStableOrigin`
- `Papers.«arxiv-2306.09757».IsSwitchedGloballyAttractiveOrigin`
- `Papers.«arxiv-2306.09757».IsSwitchedGloballyAsymptoticallyStable`
- `Papers.«arxiv-2306.09757».isSwitchedGloballyAsymptoticallyStable_of_isBounded_isAbsorbingSet`
- `Papers.«arxiv-2306.09757».isSwitchedGloballyAsymptoticallyStable_of_isAbsorbingSet`
- `Papers.«arxiv-2306.09757».isSwitchedGloballyAsymptoticallyStable_of_isUltimatelyBounded`
- `Papers.«arxiv-2306.09757».IsPeriodicTrajectory`
- `Papers.«arxiv-2306.09757».IsNontrivialPeriodicTrajectory`
- `Papers.«arxiv-2306.09757».eq_zero_of_isPeriodicTrajectory_of_isBounded_isAbsorbingSet`
- `Papers.«arxiv-2306.09757».eq_zero_of_isPeriodicTrajectory_of_isAbsorbingSet`
- `Papers.«arxiv-2306.09757».not_isNontrivialPeriodicTrajectory_of_isBounded_isAbsorbingSet`
- `Papers.«arxiv-2306.09757».not_isNontrivialPeriodicTrajectory_of_isAbsorbingSet`
- `Papers.«arxiv-2306.09757».isAbsorbingSet_concreteAbsorbingBall`
- `Papers.«arxiv-2306.09757».isSwitchedGloballyAsymptoticallyStable_concreteLinearMatrices`

## Source correspondence

- Section III, Theorem 4 `\label{thm1}`
  (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:219-241`, `arXiv:2306.09757v1`):
  `linearVecField`, `linearSwitchedField`, `IsSwitchedSolution.const_smul`,
  `IsSwitchedLyapunovStableOrigin`, `IsSwitchedGloballyAttractiveOrigin`,
  `IsSwitchedGloballyAsymptoticallyStable`,
  `isSwitchedLyapunovStableOrigin_of_isBounded_isAbsorbingSet`,
  `isSwitchedLyapunovStableOrigin_of_isAbsorbingSet`,
  `isSwitchedGloballyAttractiveOrigin_of_isBounded_isAbsorbingSet`,
  `isSwitchedGloballyAttractiveOrigin_of_isAbsorbingSet`,
  `isSwitchedGloballyAsymptoticallyStable_of_isBounded_isAbsorbingSet`,
  `isSwitchedGloballyAsymptoticallyStable_of_isAbsorbingSet`,
  `isSwitchedGloballyAsymptoticallyStable_of_isUltimatelyBounded`.
- Section III, Corollary 1 `\label{cor1}`
  (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:244-248`, `arXiv:2306.09757v1`):
  `IsPeriodicTrajectory`, `IsNontrivialPeriodicTrajectory`,
  `eq_zero_of_isPeriodicTrajectory_of_isBounded_isAbsorbingSet`,
  `eq_zero_of_isPeriodicTrajectory_of_isAbsorbingSet`,
  `not_isNontrivialPeriodicTrajectory_of_isBounded_isAbsorbingSet`,
  `not_isNontrivialPeriodicTrajectory_of_isAbsorbingSet`.
-/

public section

namespace Papers.arxiv_2306_09757

open Filter Topology Set Matrix
open scoped InnerProductSpace

/-! ### 1. Linear Switched Systems and Homogeneity of Solutions (Section III, lines 220–228) -/

/-- The linear vector field $x \mapsto A x$ on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`)
associated with a matrix $A \in \mathbb{R}^{n \times n}$
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:221`). -/
def linearVecField {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A *ᵥ x.ofLp)

lemma linearVecField_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    linearVecField A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by rfl

@[simp, grind =]
lemma linearVecField_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    linearVecField A x j = (A *ᵥ x.ofLp) j := by rfl

/-- The origin $0 \in \mathbb{R}^n$ is a common equilibrium point for every linear subsystem
$\dot{x} = A x$. -/
@[simp, grind =]
lemma linearVecField_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    linearVecField A 0 = 0 := by
  ext j
  simp [linearVecField_apply]

/-- Homogeneity of the linear vector field $x \mapsto A x$: $A(c x) = c (A x)$. -/
@[simp, grind =]
lemma linearVecField_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linearVecField A (c • x) = c • linearVecField A x := by
  ext j
  simp [linearVecField_apply, mulVec_smul]

/-- Additivity of the linear vector field $x \mapsto A x$: $A(x + y) = A x + A y$. -/
@[simp, grind =]
lemma linearVecField_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    linearVecField A (x + y) = linearVecField A x + linearVecField A y := by
  ext j
  simp [linearVecField_apply, mulVec_add]

@[simp, grind =]
lemma linearVecField_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    linearVecField A (-x) = -linearVecField A x := by
  ext j
  simp [linearVecField_apply, mulVec_neg]

@[simp, grind =]
lemma linearVecField_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    linearVecField A (x - y) = linearVecField A x - linearVecField A y := by
  ext j
  simp [linearVecField_apply, sub_eq_add_neg]

/-- The family of linear subsystem vector fields $i \mapsto (x \mapsto A_i x)$ of the linear
switched system $\dot{x} = A_{\sigma(t)} x$
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:220-222`). -/
def linearSwitchedField {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun i ↦ linearVecField (A i)

lemma linearSwitchedField_def {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    linearSwitchedField A = fun i ↦ linearVecField (A i) := by rfl

@[simp, grind =]
lemma linearSwitchedField_apply {n N : ℕ} (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin n)) :
    linearSwitchedField A i x = linearVecField (A i) x := by rfl

/-- The $\mathbb{R}$-linear map $x \mapsto A x$ on `EuclideanSpace ℝ (Fin n)`. -/
def linearVecFieldLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := linearVecField A
  map_add' := linearVecField_add A
  map_smul' := fun c x ↦ by simp

lemma linearVecFieldLM_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (linearVecFieldLM A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
      linearVecField A := by rfl

@[simp, grind =]
lemma linearVecFieldLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    linearVecFieldLM A x = linearVecField A x := by rfl

/-- The continuous linear endomorphism $x \mapsto A x$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def linearVecFieldCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (linearVecFieldLM A).toContinuousLinearMap

lemma linearVecFieldCLM_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    linearVecFieldCLM A = (linearVecFieldLM A).toContinuousLinearMap := by rfl

@[simp, grind =]
lemma linearVecFieldCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    linearVecFieldCLM A x = linearVecField A x := by rfl

/-- Homogeneity of single-mode linear ODE solutions: if $\phi(t)$ solves $\dot{x} = A x$, then
$t \mapsto c \phi(t)$ solves $\dot{x} = A x$. -/
theorem IsODESolution.const_smul {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : IsODESolution (linearVecField A) φ) (c : ℝ) :
    IsODESolution (linearVecField A) (fun t ↦ c • φ t) := by
  rw [isODESolution_iff] at hφ ⊢
  intro t
  have h1 : HasDerivAt (fun s ↦ c • φ s) (c • linearVecField A (φ t)) t :=
    (hφ t).const_smul c
  rwa [← linearVecField_smul] at h1

/-- Homogeneity property of linear switched solutions
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:225-227`):
if $\phi(t)$ is a solution to the linear switched system $\dot{x} = A_{\sigma(t)} x$ with initial
condition $\phi(0) = x_0$, then for any constant $c \in \mathbb{R}$, $t \mapsto c \phi(t)$ is a
solution with initial condition $c x_0$, i.e. $\phi_\sigma(t, c x_0) = c \phi_\sigma(t, x_0)$. -/
theorem IsSwitchedSolution.const_smul {n N : ℕ}
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {σ : ℝ → Fin N}
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : IsSwitchedSolution (linearSwitchedField A) σ x₀ φ) (c : ℝ) :
    IsSwitchedSolution (linearSwitchedField A) σ (c • x₀) (fun t ↦ c • φ t) := by
  rw [isSwitchedSolution_iff] at hφ ⊢
  rcases hφ with ⟨h0, hcont, hderiv⟩
  refine ⟨by simp [h0], hcont.const_smul c, ?_⟩
  intro T hT
  rcases hderiv T hT with ⟨S, hS⟩
  refine ⟨S, fun t ht ↦ ?_⟩
  have hd : HasDerivAt (fun s ↦ c • φ s) (c • linearSwitchedField A (σ t) (φ t)) t :=
    (hS t ht).const_smul c
  simpa [linearSwitchedField_apply, linearVecField_smul] using hd

/-- For any nonzero constant $c \neq 0$, $t \mapsto c \phi(t)$ is a switched solution starting at
$c x_0$ if and only if $\phi$ is a switched solution starting at $x_0$. -/
theorem isSwitchedSolution_const_smul_iff {n N : ℕ}
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ} {σ : ℝ → Fin N}
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    {c : ℝ} (hc : c ≠ 0) :
    IsSwitchedSolution (linearSwitchedField A) σ (c • x₀) (fun t ↦ c • φ t) ↔
      IsSwitchedSolution (linearSwitchedField A) σ x₀ φ := by
  constructor
  · intro h
    have h' := h.const_smul c⁻¹
    simpa [inv_smul_smul₀ hc] using h'
  · intro h
    exact h.const_smul c

/-! ### 2. Matrix Exponential Trajectories and Origin Interiority (`0 ∈ interior B`) -/

/-- The fundamental matrix exponential trajectory $t \mapsto \exp(t A) x_0$ of the autonomous
linear subsystem $\dot{x} = A x$ starting at $x_0 \in \mathbb{R}^n$. -/
noncomputable def linearExpTrajectory {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  NormedSpace.exp (t • linearVecFieldCLM A) x₀

lemma linearExpTrajectory_def {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    linearExpTrajectory A x₀ t = NormedSpace.exp (t • linearVecFieldCLM A) x₀ := by rfl

@[simp, grind =]
lemma linearExpTrajectory_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    linearExpTrajectory A x₀ 0 = x₀ := by
  simp [linearExpTrajectory_def, NormedSpace.exp_zero]

@[simp, grind =]
lemma linearExpTrajectory_origin {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    linearExpTrajectory A 0 t = 0 := by
  simp [linearExpTrajectory_def]

/-- Flow property of the matrix exponential trajectory:
$\exp(t A)(\exp(s A) x_0) = \exp((t + s) A) x_0$. -/
theorem linearExpTrajectory_add {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t s : ℝ) :
    linearExpTrajectory A (linearExpTrajectory A x₀ s) t =
      linearExpTrajectory A x₀ (t + s) := by
  simp only [linearExpTrajectory_def]
  let _ : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have hcomm : Commute (t • linearVecFieldCLM A) (s • linearVecFieldCLM A) :=
    ((Commute.refl (linearVecFieldCLM A)).smul_left t).smul_right s
  have hexp :
      NormedSpace.exp ((t + s) • linearVecFieldCLM A) =
        NormedSpace.exp (t • linearVecFieldCLM A) *
          NormedSpace.exp (s • linearVecFieldCLM A) := by
    rw [add_smul, NormedSpace.exp_add_of_commute hcomm]
  rw [hexp]
  rfl

/-- Time-reversal cancellation of the matrix exponential flow:
$\exp(t A)(\exp(-t A) y) = y$. -/
@[simp, grind =]
theorem linearExpTrajectory_neg_cancel {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    linearExpTrajectory A (linearExpTrajectory A y (-t)) t = y := by
  rw [linearExpTrajectory_add, add_neg_cancel, linearExpTrajectory_zero]

/-- Time derivative of the matrix exponential trajectory:
$\frac{d}{dt} \exp(t A) x_0 = A (\exp(t A) x_0)$. -/
theorem hasDerivAt_linearExpTrajectory {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (linearExpTrajectory A x₀)
      (linearVecField A (linearExpTrajectory A x₀ t)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • linearVecFieldCLM A))
      (linearVecFieldCLM A * NormedSpace.exp (t • linearVecFieldCLM A)) t :=
    hasDerivAt_exp_smul_const' (linearVecFieldCLM A) t
  let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) x₀
  have hcomp := ev.hasFDerivAt.comp_hasDerivAt t hexp
  have heq : (ev ∘ fun s : ℝ ↦ NormedSpace.exp (s • linearVecFieldCLM A)) =
      linearExpTrajectory A x₀ := by
    funext s
    rfl
  rw [heq] at hcomp
  have hval : ev (linearVecFieldCLM A * NormedSpace.exp (t • linearVecFieldCLM A)) =
      linearVecField A (linearExpTrajectory A x₀ t) := rfl
  rwa [hval] at hcomp

/-- The matrix exponential trajectory $t \mapsto \exp(t A) x_0$ is a global ODE solution of
$\dot{x} = A x$. -/
theorem isODESolution_linearExpTrajectory {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsODESolution (linearVecField A) (linearExpTrajectory A x₀) :=
  isODESolution_iff.mpr fun t ↦ hasDerivAt_linearExpTrajectory A x₀ t

/-- For any subsystem index $i \in \{0, \ldots, N - 1\}$, $t \mapsto \exp(t A_i) x_0$ is a
switched solution of $\dot{x} = A_{\sigma(t)} x$ under the constant switching signal
$\sigma(t) \equiv i$. -/
theorem isSwitchedSolution_linearExpTrajectory {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (i : Fin N)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsSwitchedSolution (linearSwitchedField A) (fun _ ↦ i) x₀
      (linearExpTrajectory (A i) x₀) := by
  have h := (isODESolution_linearExpTrajectory (A i) x₀).isSwitchedSolution_const
    (f := linearSwitchedField A) i
  rwa [linearExpTrajectory_zero] at h

/-- Every absorbing set $\mathcal{B}$ of a linear switched system $\dot{x} = A_{\sigma(t)} x$
(with $N \ge 1$ modes) contains an open neighborhood of the origin
($0 \in \mathrm{int}(\mathcal{B})$), justifying the choice of $\delta > 0$ with
$\mathcal{B}_{c\delta} \subset \mathcal{B}$ in line 231 of the proof of Theorem 4
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:231`). -/
theorem zero_mem_interior_of_isAbsorbingSet_linear {n N : ℕ} [NeZero N]
    {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsAbsorbingSet (linearSwitchedField A) B) :
    0 ∈ interior B := by
  rw [mem_interior_iff_mem_nhds]
  rcases (isAbsorbingSet_iff.mp hB).2 (Metric.closedBall 0 1) (isCompact_closedBall 0 1) with
    ⟨t_C, ht_C_nonneg, habs⟩
  let i₀ : Fin N := 0
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    NormedSpace.exp ((-t_C) • linearVecFieldCLM (A i₀))
  have hL0 : L 0 = 0 := map_zero L
  have hball_nhds : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∈ 𝓝 (L 0) := by
    rw [hL0]
    exact Metric.closedBall_mem_nhds 0 zero_lt_one
  have hpre_nhds : L ⁻¹' Metric.closedBall 0 1 ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
    L.continuous.continuousAt.preimage_mem_nhds hball_nhds
  refine Filter.mem_of_superset hpre_nhds ?_
  intro y hy
  have hx₀_mem : linearExpTrajectory (A i₀) y (-t_C) ∈ Metric.closedBall 0 1 := hy
  have hsol := isSwitchedSolution_linearExpTrajectory A i₀
    (linearExpTrajectory (A i₀) y (-t_C))
  have hmem := habs (fun _ ↦ i₀) (isSwitchingSignal_const i₀)
    (linearExpTrajectory (A i₀) y (-t_C))
    (linearExpTrajectory (A i₀) (linearExpTrajectory (A i₀) y (-t_C)))
    hsol hx₀_mem t_C (le_refl t_C)
  rwa [linearExpTrajectory_neg_cancel] at hmem

/-! ### 3. Stability Definitions and Theorem 4 (`\label{thm1}`, lines 219–241) -/

/-- Lyapunov stability of the origin under arbitrary switching
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:230-236`):
for every $\varepsilon > 0$, there exists $\delta > 0$ such that for every switching signal
$\sigma$ and every switched solution $\phi$ with $\|\phi(0)\| < \delta$,
$\|\phi(t)\| < \varepsilon$ for all $t \ge 0$. -/
def IsSwitchedLyapunovStableOrigin {n N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ ε > 0, ∃ δ > 0,
    ∀ (σ : ℝ → Fin N), IsSwitchingSignal σ →
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)),
        IsSwitchedSolution f σ x₀ φ → ‖x₀‖ < δ → ∀ t ≥ 0, ‖φ t‖ < ε

lemma isSwitchedLyapunovStableOrigin_def {n N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsSwitchedLyapunovStableOrigin f =
      ∀ ε > 0, ∃ δ > 0,
        ∀ (σ : ℝ → Fin N), IsSwitchingSignal σ →
          ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)),
            IsSwitchedSolution f σ x₀ φ → ‖x₀‖ < δ → ∀ t ≥ 0, ‖φ t‖ < ε := by rfl

@[simp, grind =]
lemma isSwitchedLyapunovStableOrigin_iff {n N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsSwitchedLyapunovStableOrigin f ↔
      ∀ ε > 0, ∃ δ > 0,
        ∀ (σ : ℝ → Fin N), IsSwitchingSignal σ →
          ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)),
            IsSwitchedSolution f σ x₀ φ → ‖x₀‖ < δ → ∀ t ≥ 0, ‖φ t‖ < ε := by rfl

/-- Global attractiveness of the origin under arbitrary switching
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:239`):
for every switching signal $\sigma$, every initial state $x_0 \in \mathbb{R}^n$, and every
switched solution $\phi$ starting at $x_0$, $\lim_{t \to \infty} \phi(t) = 0$. -/
def IsSwitchedGloballyAttractiveOrigin {n N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ (σ : ℝ → Fin N), IsSwitchingSignal σ →
    ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)),
      IsSwitchedSolution f σ x₀ φ → Tendsto φ atTop (𝓝 0)

lemma isSwitchedGloballyAttractiveOrigin_def {n N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsSwitchedGloballyAttractiveOrigin f =
      ∀ (σ : ℝ → Fin N), IsSwitchingSignal σ →
        ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)),
          IsSwitchedSolution f σ x₀ φ → Tendsto φ atTop (𝓝 0) := by rfl

@[simp, grind =]
lemma isSwitchedGloballyAttractiveOrigin_iff {n N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsSwitchedGloballyAttractiveOrigin f ↔
      ∀ (σ : ℝ → Fin N), IsSwitchingSignal σ →
        ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (φ : ℝ → EuclideanSpace ℝ (Fin n)),
          IsSwitchedSolution f σ x₀ φ → Tendsto φ atTop (𝓝 0) := by rfl

/-- Global asymptotic stability of the origin under arbitrary switching
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:219-241`):
the origin is both Lyapunov stable under arbitrary switching and globally attractive under
arbitrary switching. -/
def IsSwitchedGloballyAsymptoticallyStable {n N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsSwitchedLyapunovStableOrigin f ∧ IsSwitchedGloballyAttractiveOrigin f

lemma isSwitchedGloballyAsymptoticallyStable_def {n N : ℕ}
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsSwitchedGloballyAsymptoticallyStable f =
      (IsSwitchedLyapunovStableOrigin f ∧ IsSwitchedGloballyAttractiveOrigin f) := by rfl

@[simp, grind =]
lemma isSwitchedGloballyAsymptoticallyStable_iff {n N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsSwitchedGloballyAsymptoticallyStable f ↔
      IsSwitchedLyapunovStableOrigin f ∧ IsSwitchedGloballyAttractiveOrigin f := by rfl

private lemma exists_pos_subset_ball_mul {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB_bounded : Bornology.IsBounded B) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, B ⊆ Metric.ball 0 (c * ε) := by
  rcases hB_bounded.subset_ball 0 with ⟨R, hB_sub_R⟩
  refine ⟨max R 1 / ε + 1, by positivity, Subset.trans hB_sub_R (Metric.ball_subset_ball ?_)⟩
  have h1 : max R 1 < (max R 1 / ε + 1) * ε := by
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hε)]
    linarith
  exact le_trans (le_max_left R 1) (le_of_lt h1)

/-- First part of Theorem 4 (`\label{thm1}`), bounded form:
if a linear switched system $\dot{x} = A_{\sigma(t)} x$ possesses a bounded absorbing set
$\mathcal{B}$, then the origin is Lyapunov stable under arbitrary switching: given
$\varepsilon > 0$, choosing $c > 0$ so large that $\mathcal{B} \subset \mathcal{B}_{c\varepsilon}$
and $\delta > 0$ so small that $\mathcal{B}_{c\delta} \subset \mathcal{B}$ yields
$\phi_\sigma([0, \infty), \mathcal{B}_\delta) \subset \mathcal{B}_\varepsilon$ by homogeneity. -/
theorem isSwitchedLyapunovStableOrigin_of_isBounded_isAbsorbingSet {n N : ℕ} [NeZero N]
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB_bounded : Bornology.IsBounded B)
    (hB : IsAbsorbingSet (linearSwitchedField A) B) :
    IsSwitchedLyapunovStableOrigin (linearSwitchedField A) := by
  intro ε hε
  rcases exists_pos_subset_ball_mul hB_bounded hε with ⟨c, hc_pos, hB_sub_cε⟩
  have h0_int : 0 ∈ interior B := zero_mem_interior_of_isAbsorbingSet_linear hB
  rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int) with ⟨r, hr_pos, hr_sub⟩
  refine ⟨r / c, div_pos hr_pos hc_pos, ?_⟩
  intro σ hσ x₀ φ hφ hx₀ t ht
  have hcx₀ : c • x₀ ∈ B := by
    apply hr_sub
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (le_of_lt hc_pos)]
    exact (lt_div_iff₀' hc_pos).mp hx₀
  have hmem_B : c • φ t ∈ B :=
    (isSwitchedPositivelyInvariant_iff.mp (isAbsorbingSet_iff.mp hB).1) σ hσ
      (c • x₀) (fun s ↦ c • φ s) (hφ.const_smul c) hcx₀ t ht
  have hmem_cε : c • φ t ∈ Metric.ball 0 (c * ε) := hB_sub_cε hmem_B
  rw [Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (le_of_lt hc_pos)] at hmem_cε
  exact lt_of_mul_lt_mul_left hmem_cε (le_of_lt hc_pos)

/-- First part of Theorem 4 (`\label{thm1}`), compact absorbing set form. -/
theorem isSwitchedLyapunovStableOrigin_of_isAbsorbingSet {n N : ℕ} [NeZero N]
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB_compact : IsCompact B)
    (hB : IsAbsorbingSet (linearSwitchedField A) B) :
    IsSwitchedLyapunovStableOrigin (linearSwitchedField A) :=
  isSwitchedLyapunovStableOrigin_of_isBounded_isAbsorbingSet A hB_compact.isBounded hB

/-- Second part of Theorem 4 (`\label{thm1}`), bounded form:
if a linear switched system $\dot{x} = A_{\sigma(t)} x$ possesses a bounded absorbing set
$\mathcal{B}$, then for every switching signal $\sigma$ and every initial state
$x_0 \in \mathbb{R}^n$, $\lim_{t \to \infty} \phi_\sigma(t, x_0) = 0$. -/
theorem isSwitchedGloballyAttractiveOrigin_of_isBounded_isAbsorbingSet {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB_bounded : Bornology.IsBounded B)
    (hB : IsAbsorbingSet (linearSwitchedField A) B) :
    IsSwitchedGloballyAttractiveOrigin (linearSwitchedField A) := by
  intro σ hσ x₀ φ hφ
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases exists_pos_subset_ball_mul hB_bounded hε with ⟨c, hc_pos, hB_sub_cε⟩
  let C : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 (max (c * ε) ‖c • x₀‖)
  rcases (isAbsorbingSet_iff.mp hB).2 C (isCompact_closedBall 0 _) with ⟨t_C, _, habs⟩
  refine ⟨t_C, fun t ht ↦ ?_⟩
  have hcx₀_C : c • x₀ ∈ C := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_max_right (c * ε) ‖c • x₀‖
  have hmem_B : c • φ t ∈ B :=
    habs σ hσ (c • x₀) (fun s ↦ c • φ s) (hφ.const_smul c) hcx₀_C t ht
  have hmem_cε : c • φ t ∈ Metric.ball 0 (c * ε) := hB_sub_cε hmem_B
  rw [Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (le_of_lt hc_pos)] at hmem_cε
  rw [dist_zero_right]
  exact lt_of_mul_lt_mul_left hmem_cε (le_of_lt hc_pos)

/-- Second part of Theorem 4 (`\label{thm1}`), compact absorbing set form. -/
theorem isSwitchedGloballyAttractiveOrigin_of_isAbsorbingSet {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB_compact : IsCompact B)
    (hB : IsAbsorbingSet (linearSwitchedField A) B) :
    IsSwitchedGloballyAttractiveOrigin (linearSwitchedField A) :=
  isSwitchedGloballyAttractiveOrigin_of_isBounded_isAbsorbingSet A hB_compact.isBounded hB

/-- Theorem 4 (`\label{thm1}`), bounded form:
a linear switched system $\dot{x} = A_{\sigma(t)} x$ (whose subsystems share the origin as a
common equilibrium point) is globally asymptotically stable under arbitrary switching if it
possesses a bounded absorbing set $\mathcal{B}$. -/
theorem isSwitchedGloballyAsymptoticallyStable_of_isBounded_isAbsorbingSet {n N : ℕ} [NeZero N]
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB_bounded : Bornology.IsBounded B)
    (hB : IsAbsorbingSet (linearSwitchedField A) B) :
    IsSwitchedGloballyAsymptoticallyStable (linearSwitchedField A) :=
  ⟨isSwitchedLyapunovStableOrigin_of_isBounded_isAbsorbingSet A hB_bounded hB,
    isSwitchedGloballyAttractiveOrigin_of_isBounded_isAbsorbingSet A hB_bounded hB⟩

/-- Theorem 4 (`\label{thm1}`), compact absorbing set form:
a linear switched system $\dot{x} = A_{\sigma(t)} x$ is globally asymptotically stable under
arbitrary switching if it possesses a compact absorbing set $\mathcal{B}$. -/
theorem isSwitchedGloballyAsymptoticallyStable_of_isAbsorbingSet {n N : ℕ} [NeZero N]
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB_compact : IsCompact B)
    (hB : IsAbsorbingSet (linearSwitchedField A) B) :
    IsSwitchedGloballyAsymptoticallyStable (linearSwitchedField A) :=
  isSwitchedGloballyAsymptoticallyStable_of_isBounded_isAbsorbingSet A hB_compact.isBounded hB

/-- Reformulation of Theorem 4 (`\label{thm1}`) in terms of `IsUltimatelyBounded`:
an ultimately bounded linear switched system $\dot{x} = A_{\sigma(t)} x$ is globally
asymptotically stable under arbitrary switching. -/
theorem isSwitchedGloballyAsymptoticallyStable_of_isUltimatelyBounded {n N : ℕ} [NeZero N]
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (hub : IsUltimatelyBounded (linearSwitchedField A)) :
    IsSwitchedGloballyAsymptoticallyStable (linearSwitchedField A) := by
  rcases isUltimatelyBounded_iff.mp hub with ⟨B, hB_compact, hB⟩
  exact isSwitchedGloballyAsymptoticallyStable_of_isAbsorbingSet A hB_compact hB

/-- If a linear switched system $\dot{x} = A_{\sigma(t)} x$ possesses a bounded absorbing set
$\mathcal{B}$, then every individual subsystem $\dot{x} = A_i x$ is globally asymptotically
stable: $\lim_{t \to \infty} \exp(t A_i) x_0 = 0$ for every $i$ and $x_0$. -/
theorem tendsto_linearExpTrajectory_zero_of_isBounded_isAbsorbingSet {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB_bounded : Bornology.IsBounded B)
    (hB : IsAbsorbingSet (linearSwitchedField A) B)
    (i : Fin N) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (linearExpTrajectory (A i) x₀) atTop (𝓝 0) :=
  isSwitchedGloballyAttractiveOrigin_of_isBounded_isAbsorbingSet A hB_bounded hB
    (fun _ ↦ i) (isSwitchingSignal_const i) x₀ (linearExpTrajectory (A i) x₀)
    (isSwitchedSolution_linearExpTrajectory A i x₀)

/-- Compact absorbing set specialization of
`tendsto_linearExpTrajectory_zero_of_isBounded_isAbsorbingSet`. -/
theorem tendsto_linearExpTrajectory_zero_of_isAbsorbingSet {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB_compact : IsCompact B)
    (hB : IsAbsorbingSet (linearSwitchedField A) B)
    (i : Fin N) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (linearExpTrajectory (A i) x₀) atTop (𝓝 0) :=
  tendsto_linearExpTrajectory_zero_of_isBounded_isAbsorbingSet A hB_compact.isBounded hB i x₀

/-! ### 4. Corollary 1 (`\label{cor1}`, lines 244–248): Non-Existence of Periodic Solutions -/

/-- A trajectory $\phi : \mathbb{R} \to \mathbb{R}^n$ is periodic on $[0, \infty)$ if there exists
a positive period $T > 0$ such that $\phi(t + T) = \phi(t)$ for all $t \ge 0$. -/
def IsPeriodicTrajectory {n : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ T > 0, ∀ t ≥ 0, φ (t + T) = φ t

lemma isPeriodicTrajectory_def {n : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsPeriodicTrajectory φ = (∃ T > 0, ∀ t ≥ 0, φ (t + T) = φ t) := by rfl

@[simp, grind =]
lemma isPeriodicTrajectory_iff {n : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsPeriodicTrajectory φ ↔ ∃ T > 0, ∀ t ≥ 0, φ (t + T) = φ t := by rfl

/-- A trajectory $\phi : \mathbb{R} \to \mathbb{R}^n$ is a nontrivial (non-equilibrium) periodic
trajectory on $[0, \infty)$ if it is periodic with some positive period $T > 0$ and is not
identically zero on $[0, \infty)$. -/
def IsNontrivialPeriodicTrajectory {n : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∃ t ≥ 0, φ t ≠ 0) ∧ IsPeriodicTrajectory φ

lemma isNontrivialPeriodicTrajectory_def {n : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsNontrivialPeriodicTrajectory φ =
      ((∃ t ≥ 0, φ t ≠ 0) ∧ IsPeriodicTrajectory φ) := by rfl

@[simp, grind =]
lemma isNontrivialPeriodicTrajectory_iff {n : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsNontrivialPeriodicTrajectory φ ↔
      (∃ t ≥ 0, φ t ≠ 0) ∧ IsPeriodicTrajectory φ := by rfl

private lemma periodic_add_nat_mul {n : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    {T : ℝ} (hT : 0 < T) (hper : ∀ t ≥ 0, φ (t + T) = φ t)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    φ (t + (k : ℝ) * T) = φ t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htk : 0 ≤ t + (k : ℝ) * T := by positivity
    have hstep : t + ((k + 1 : ℕ) : ℝ) * T = (t + (k : ℝ) * T) + T := by
      push_cast
      ring
    rw [hstep, hper (t + (k : ℝ) * T) htk, ih]

/-- Any periodic trajectory $\phi$ on $[0, \infty)$ converging to $0$ as $t \to \infty$ must be
identically zero on $[0, \infty)$. -/
theorem eq_zero_of_isPeriodicTrajectory_of_tendsto_zero {n : ℕ}
    {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hper : IsPeriodicTrajectory φ)
    (htend : Tendsto φ atTop (𝓝 0)) :
    ∀ t ≥ 0, φ t = 0 := by
  rcases hper with ⟨T, hT_pos, hT_eq⟩
  intro t ht
  have hseq_atTop : Tendsto (fun k : ℕ ↦ t + (k : ℝ) * T) atTop atTop :=
    tendsto_atTop_add_const_left atTop t
      (Tendsto.atTop_mul_const hT_pos tendsto_natCast_atTop_atTop)
  have hcomp : Tendsto (fun k : ℕ ↦ φ (t + (k : ℝ) * T)) atTop (𝓝 0) :=
    htend.comp hseq_atTop
  have hconst_fun : (fun k : ℕ ↦ φ (t + (k : ℝ) * T)) = fun _ : ℕ ↦ φ t := by
    funext k
    exact periodic_add_nat_mul hT_pos hT_eq ht k
  rw [hconst_fun] at hcomp
  exact tendsto_nhds_unique tendsto_const_nhds hcomp

/-- Corollary 1 (`\label{cor1}`), bounded trajectory form:
if a linear switched system $\dot{x} = A_{\sigma(t)} x$ possesses a bounded absorbing set
$\mathcal{B}$, then any periodic switched solution $\phi$ under any switching signal $\sigma$ is
identically at the origin ($\phi(t) = 0$ for all $t \ge 0$). -/
theorem eq_zero_of_isPeriodicTrajectory_of_isBounded_isAbsorbingSet {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB_bounded : Bornology.IsBounded B)
    (hB : IsAbsorbingSet (linearSwitchedField A) B)
    {σ : ℝ → Fin N} (hσ : IsSwitchingSignal σ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : IsSwitchedSolution (linearSwitchedField A) σ x₀ φ)
    (hper : IsPeriodicTrajectory φ) :
    ∀ t ≥ 0, φ t = 0 :=
  eq_zero_of_isPeriodicTrajectory_of_tendsto_zero hper
    (isSwitchedGloballyAttractiveOrigin_of_isBounded_isAbsorbingSet A hB_bounded hB σ hσ x₀ φ hφ)

/-- Corollary 1 (`\label{cor1}`), compact trajectory form:
if a linear switched system $\dot{x} = A_{\sigma(t)} x$ possesses a compact absorbing set
$\mathcal{B}$, then any periodic switched solution $\phi$ is identically zero on $[0, \infty)$. -/
theorem eq_zero_of_isPeriodicTrajectory_of_isAbsorbingSet {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB_compact : IsCompact B)
    (hB : IsAbsorbingSet (linearSwitchedField A) B)
    {σ : ℝ → Fin N} (hσ : IsSwitchingSignal σ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : IsSwitchedSolution (linearSwitchedField A) σ x₀ φ)
    (hper : IsPeriodicTrajectory φ) :
    ∀ t ≥ 0, φ t = 0 :=
  eq_zero_of_isPeriodicTrajectory_of_isBounded_isAbsorbingSet A hB_compact.isBounded hB hσ hφ hper

/-- Corollary 1 (`\label{cor1}`), bounded form:
solutions of linear switched systems $\dot{x} = A_{\sigma(t)} x$ cannot have a nontrivial periodic
solution for any switching signal $\sigma$ if the switched system possesses a bounded absorbing
set $\mathcal{B}$. -/
theorem not_isNontrivialPeriodicTrajectory_of_isBounded_isAbsorbingSet {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB_bounded : Bornology.IsBounded B)
    (hB : IsAbsorbingSet (linearSwitchedField A) B)
    {σ : ℝ → Fin N} (hσ : IsSwitchingSignal σ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : IsSwitchedSolution (linearSwitchedField A) σ x₀ φ) :
    ¬ IsNontrivialPeriodicTrajectory φ := by
  rintro ⟨⟨t, ht, hne⟩, hper⟩
  exact hne
    (eq_zero_of_isPeriodicTrajectory_of_isBounded_isAbsorbingSet A hB_bounded hB hσ hφ hper t ht)

/-- Corollary 1 (`\label{cor1}`), compact absorbing set form:
solutions of linear switched systems $\dot{x} = A_{\sigma(t)} x$ cannot have a nontrivial periodic
solution for any switching signal $\sigma$ if the switched system possesses a compact absorbing
set $\mathcal{B}$. -/
theorem not_isNontrivialPeriodicTrajectory_of_isAbsorbingSet {n N : ℕ}
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ)
    {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB_compact : IsCompact B)
    (hB : IsAbsorbingSet (linearSwitchedField A) B)
    {σ : ℝ → Fin N} (hσ : IsSwitchingSignal σ)
    {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hφ : IsSwitchedSolution (linearSwitchedField A) σ x₀ φ) :
    ¬ IsNontrivialPeriodicTrajectory φ :=
  not_isNontrivialPeriodicTrajectory_of_isBounded_isAbsorbingSet A hB_compact.isBounded hB hσ hφ

/-! ### 5. Concrete Joint Non-Vacuity Verification in Dimension $n = 2, N = 2$ -/

/-- A concrete 2-mode, 2-dimensional linear switched system with distinct non-scalar Hurwitz
subsystem matrices
$A_0 = \begin{pmatrix} -1 & 0 \\ 0 & -2 \end{pmatrix}$ and
$A_1 = \begin{pmatrix} -2 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def concreteLinearMatrices : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | ⟨0, _⟩ => !![(-1 : ℝ), 0; 0, -2]
  | ⟨1, _⟩ => !![(-2 : ℝ), 0; 0, -1]

/-- The concrete closed unit ball $\mathcal{B} = \overline{\mathcal{B}_1(0)} \subset \mathbb{R}^2$
serving as a compact absorbing set for `concreteLinearMatrices`. -/
noncomputable def concreteAbsorbingBall : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 1

lemma concreteAbsorbingBall_def :
    concreteAbsorbingBall = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by rfl

theorem isCompact_concreteAbsorbingBall : IsCompact concreteAbsorbingBall :=
  isCompact_closedBall 0 1

private lemma inner_concreteLinearMatrices_le (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, linearSwitchedField concreteLinearMatrices i x⟫_ℝ ≤ -‖x‖ ^ 2 := by
  rw [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  fin_cases i
  · dsimp only
    have h0 : linearSwitchedField concreteLinearMatrices 0 x 0 = -x 0 := by
      simp [linearSwitchedField, linearVecField, concreteLinearMatrices, dotProduct,
        Fin.sum_univ_two]
    have h1 : linearSwitchedField concreteLinearMatrices 0 x 1 = -2 * x 1 := by
      simp [linearSwitchedField, linearVecField, concreteLinearMatrices, dotProduct,
        Fin.sum_univ_two]
    change linearSwitchedField concreteLinearMatrices 0 x 0 * x 0 +
      linearSwitchedField concreteLinearMatrices 0 x 1 * x 1 ≤ -(x 0 ^ 2 + x 1 ^ 2)
    rw [h0, h1]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  · dsimp only
    have h0 : linearSwitchedField concreteLinearMatrices 1 x 0 = -2 * x 0 := by
      simp [linearSwitchedField, linearVecField, concreteLinearMatrices, dotProduct,
        Fin.sum_univ_two]
    have h1 : linearSwitchedField concreteLinearMatrices 1 x 1 = -x 1 := by
      simp [linearSwitchedField, linearVecField, concreteLinearMatrices, dotProduct,
        Fin.sum_univ_two]
    change linearSwitchedField concreteLinearMatrices 1 x 0 * x 0 +
      linearSwitchedField concreteLinearMatrices 1 x 1 * x 1 ≤ -(x 0 ^ 2 + x 1 ^ 2)
    rw [h0, h1]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma norm_sq_mul_exp_le_of_isSwitchedSolution_concrete
    {σ : ℝ → Fin 2} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ : IsSwitchedSolution (linearSwitchedField concreteLinearMatrices) σ x₀ φ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖φ t‖ ^ 2 * Real.exp t ≤ ‖x₀‖ ^ 2 := by
  rw [isSwitchedSolution_iff] at hφ
  rcases lt_or_eq_of_le ht with ht_pos | rfl
  · rcases hφ with ⟨h0, hcont, hderiv⟩
    rcases hderiv t ht_pos with ⟨S, hS⟩
    let g : ℝ → ℝ := fun s ↦ ‖φ s‖ ^ 2 * Real.exp s
    let g' : ℝ → ℝ := fun s ↦
      (2 * ⟪φ s, linearSwitchedField concreteLinearMatrices (σ s) (φ s)⟫_ℝ +
        ‖φ s‖ ^ 2) * Real.exp s
    have hg_cont : ContinuousOn g (Icc 0 t) := by
      have hφ_Icc : ContinuousOn φ (Icc 0 t) := hcont.mono Icc_subset_Ici_self
      exact (hφ_Icc.norm.pow 2).mul Real.continuous_exp.continuousOn
    have hg_deriv : ∀ s ∈ Ioo 0 t \ (S : Set ℝ), HasDerivAt g (g' s) s := by
      intro s hs
      have hdφ : HasDerivAt φ (linearSwitchedField concreteLinearMatrices (σ s) (φ s)) s :=
        hS s hs
      have hnorm : HasDerivAt (fun u ↦ ‖φ u‖ ^ 2)
          (2 * ⟪φ s, linearSwitchedField concreteLinearMatrices (σ s) (φ s)⟫_ℝ) s := by
        have hi := hdφ.inner ℝ hdφ
        have hfun : (fun u ↦ ⟪φ u, φ u⟫_ℝ) = (fun u ↦ ‖φ u‖ ^ 2) := by
          funext u
          rw [real_inner_self_eq_norm_sq]
        rw [hfun] at hi
        convert hi using 1
        rw [real_inner_comm (linearSwitchedField concreteLinearMatrices (σ s) (φ s)) (φ s)]
        ring
      have hmul := hnorm.mul (Real.hasDerivAt_exp s)
      convert hmul using 1
      dsimp [g']
      ring
    have hg_nonpos : ∀ s ∈ Ioo 0 t \ (S : Set ℝ), g' s ≤ 0 := by
      intro s _
      have hinner := inner_concreteLinearMatrices_le (σ s) (φ s)
      have hfactor :
          2 * ⟪φ s, linearSwitchedField concreteLinearMatrices (σ s) (φ s)⟫_ℝ +
            ‖φ s‖ ^ 2 ≤ 0 := by
        linarith [sq_nonneg ‖φ s‖]
      exact mul_nonpos_of_nonpos_of_nonneg hfactor (le_of_lt (Real.exp_pos s))
    have hle := antitone_Icc_of_hasDerivAt_nonpos_except_finset (le_of_lt ht_pos)
      hg_cont hg_deriv hg_nonpos
    simpa [g, h0] using hle
  · simp [hφ.1]

/-- Joint non-vacuity witness: the closed unit ball `concreteAbsorbingBall` is a compact absorbing
set for the 2-mode, 2D linear switched system `concreteLinearMatrices`. -/
theorem isAbsorbingSet_concreteAbsorbingBall :
    IsAbsorbingSet (linearSwitchedField concreteLinearMatrices) concreteAbsorbingBall := by
  rw [isAbsorbingSet_iff, isSwitchedPositivelyInvariant_iff]
  constructor
  · intro σ _ x₀ φ hφ hx₀ t ht
    rw [concreteAbsorbingBall_def, Metric.mem_closedBall, dist_zero_right] at hx₀ ⊢
    have hdec := norm_sq_mul_exp_le_of_isSwitchedSolution_concrete hφ ht
    have hexp_ge : 1 ≤ Real.exp t := Real.one_le_exp ht
    have hsq_le : ‖φ t‖ ^ 2 ≤ 1 := by
      have hx₀_sq : ‖x₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x₀]
      nlinarith [sq_nonneg ‖φ t‖]
    nlinarith [norm_nonneg (φ t)]
  · intro C hC_compact
    rcases hC_compact.isBounded.subset_ball 0 with ⟨R, hC_sub_R⟩
    let M : ℝ := max R 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    let t_C : ℝ := 2 * Real.log M
    have ht_C_nonneg : 0 ≤ t_C := by
      dsimp [t_C]
      have hlog : 0 ≤ Real.log M := Real.log_nonneg (le_max_right R 1)
      linarith
    refine ⟨t_C, ht_C_nonneg, fun σ _ x₀ φ hφ hx₀ t ht ↦ ?_⟩
    rw [concreteAbsorbingBall_def, Metric.mem_closedBall, dist_zero_right]
    have ht_nonneg : 0 ≤ t := le_trans ht_C_nonneg ht
    have hdec := norm_sq_mul_exp_le_of_isSwitchedSolution_concrete hφ ht_nonneg
    have hx₀_le_M : ‖x₀‖ ≤ M := by
      have hx₀_R : ‖x₀‖ < R := by
        simpa [Metric.mem_ball, dist_zero_right] using hC_sub_R hx₀
      exact le_trans (le_of_lt hx₀_R) (le_max_left R 1)
    have hM_sq_eq : M ^ 2 = Real.exp t_C := by
      dsimp [t_C]
      rw [mul_comm (2 : ℝ), Real.exp_mul, Real.exp_log hM_pos, Real.rpow_two]
    have hexp_ge : M ^ 2 ≤ Real.exp t := by
      rw [hM_sq_eq]
      exact Real.exp_le_exp.mpr ht
    have hx₀_sq_le : ‖x₀‖ ^ 2 ≤ M ^ 2 := by
      nlinarith [norm_nonneg x₀]
    have hprod_le : ‖φ t‖ ^ 2 * M ^ 2 ≤ M ^ 2 := by
      have h1 : ‖φ t‖ ^ 2 * M ^ 2 ≤ ‖φ t‖ ^ 2 * Real.exp t :=
        mul_le_mul_of_nonneg_left hexp_ge (sq_nonneg ‖φ t‖)
      linarith
    have hsq_le : ‖φ t‖ ^ 2 ≤ 1 := by
      have hM_sq_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
      exact le_of_mul_le_mul_right (by linarith) hM_sq_pos
    nlinarith [norm_nonneg (φ t)]

/-- Concrete verification of Theorem 4 (`\label{thm1}`): the 2-mode, 2D linear switched system
`concreteLinearMatrices` is globally asymptotically stable under arbitrary switching. -/
theorem isSwitchedGloballyAsymptoticallyStable_concreteLinearMatrices :
    IsSwitchedGloballyAsymptoticallyStable (linearSwitchedField concreteLinearMatrices) :=
  isSwitchedGloballyAsymptoticallyStable_of_isAbsorbingSet concreteLinearMatrices
    isCompact_concreteAbsorbingBall isAbsorbingSet_concreteAbsorbingBall

/-- Concrete verification of Corollary 1 (`\label{cor1}`): the 2-mode, 2D linear switched system
`concreteLinearMatrices` admits no nontrivial periodic switched trajectory under any switching
signal. -/
theorem not_isNontrivialPeriodicTrajectory_concreteLinearMatrices
    {σ : ℝ → Fin 2} (hσ : IsSwitchingSignal σ)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {φ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ : IsSwitchedSolution (linearSwitchedField concreteLinearMatrices) σ x₀ φ) :
    ¬ IsNontrivialPeriodicTrajectory φ :=
  not_isNontrivialPeriodicTrajectory_of_isAbsorbingSet concreteLinearMatrices
    isCompact_concreteAbsorbingBall isAbsorbingSet_concreteAbsorbingBall hσ hφ

end Papers.arxiv_2306_09757
