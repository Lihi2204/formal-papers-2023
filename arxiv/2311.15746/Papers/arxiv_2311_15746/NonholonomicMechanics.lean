module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Basalaev, Sergei Agapov, "Dynamics
   in the Kepler problem on the Heisenberg group", arXiv:2311.15746,
   https://arxiv.org/abs/2311.15746, DOI: https://doi.org/10.1007/s13324-024-00921-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15746.NoncanonicalPoisson
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Nonholonomic Mechanics: Constraints, Frames, Momentum, and d'Alembert Principle

Coordinate-based formalization of linear nonholonomic velocity constraints, adapted frame vector
fields, annihilating 1-forms, momentum 1-form, energy identity, and Lagrange--d'Alembert equations
on $\mathbb{R}^n$ (`Fin n → ℝ`) and $\mathbb{R}^{m+k}$ (`Fin (m + k) → ℝ`).

## Main declarations

- **Constraints, frame fields, and annihilating 1-forms**:
  `IsConstrainedVelocityGeneral`, `IsConstrainedVelocity`, `solvedConstraintCoeff`,
  `isConstrainedVelocity_iff_general`, `frameVector`, `constraintForm`, `nonholonomicDist`,
  `distVelocity`, `frameDeriv`, `linearIndependent_frameVector`,
  `isConstrainedVelocity_iff_forall_constraintForm_eq_zero`,
  `isConstrainedVelocity_iff_eq_sum_frameVector`,
  `isConstrainedVelocity_iff_mem_nonholonomicDist`, `nonholonomicDist_eq_iInf_ker`.
- **Momentum 1-form, energy, and Lagrange--d'Alembert equations**:
  `momentumForm`, `lagrangianEnergy`, `IsLagrangeDalembertCurveOn`,
  `IsLagrangeDalembertSolvedOn`, `hasDerivAt_lagrangianEnergy_of_lagrangeDalembert`,
  `lagrangianEnergy_const_of_autonomous`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`,
Section `\label{SecToHamilton}`):
- `\eqref{EqConstraintsGeneral}`: `IsConstrainedVelocityGeneral`.
- `\eqref{EqConstraints}`: `IsConstrainedVelocity`, `isConstrainedVelocity_iff_general`.
- `\eqref{EqDalembertPrinciple}`: `IsLagrangeDalembertCurveOn`, `IsLagrangeDalembertSolvedOn`.
- `\eqref{EqVectorFields}`: `frameVector`, `isConstrainedVelocity_iff_eq_sum_frameVector`,
  `nonholonomicDist`.
- `\eqref{EqMomentumForm}`: `momentumForm`.
- `\eqref{EqConstraintsForms}`: `constraintForm`, `constraintForm_frameVector`,
  `constraintForm_single_natAdd`, `nonholonomicDist_eq_iInf_ker`.
- Energy identity (`\label{SecToHamilton}`, $dE/dt = -\partial L/\partial t$):
  `lagrangianEnergy`, `hasDerivAt_lagrangianEnergy_of_lagrangeDalembert`,
  `lagrangianEnergy_const_of_autonomous`.

## Formalization Notes

None (see `NonholonomicEulerLagrange` and `NonholonomicHamiltonian` for the omitted
velocity-independence condition in `\eqref{EqEulerLagrange}` and `\label{PropHamiltonian}`).
-/

@[expose] public section

namespace Papers.arxiv_2311_15746

namespace Nonholonomic

open scoped Matrix Topology

private lemma castAdd_ne_natAdd {m k : ℕ} (i : Fin m) (j : Fin k) :
    Fin.castAdd k i ≠ Fin.natAdd m j := fun h ↦ by
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega

private lemma partialDeriv_eq_deriv_single {n : ℕ} {g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g x) (r : Fin n) :
    Dynamics.partialDeriv r g x =
      deriv (fun τ : ℝ ↦ g (x + τ • (Pi.single r (1 : ℝ) : Fin n → ℝ))) 0 := by
  let e : Fin n → ℝ := Pi.single r (1 : ℝ)
  have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hg' : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • e) := by simpa using hg.hasFDerivAt
  have hc : HasDerivAt (fun τ : ℝ ↦ g (x + τ • e)) (fderiv ℝ g x e) 0 :=
    hg'.comp_hasDerivAt 0 hline
  rw [Dynamics.partialDeriv_apply, ← hc.deriv]

/-! ### Constraints, frame vector fields, and annihilating 1-forms -/

section ConstraintsAndFrames

/-- General linear velocity constraint $\sum_{i=1}^n a^j_i(q) v^i = 0$ for $j = 1, \dots, k$. -/
def IsConstrainedVelocityGeneral {n k : ℕ} (a : (Fin n → ℝ) → Fin k → Fin n → ℝ)
    (q v : Fin n → ℝ) : Prop := ∀ j : Fin k, ∑ i : Fin n, a q j i * v i = 0

theorem isConstrainedVelocityGeneral_def {n k : ℕ} (a : (Fin n → ℝ) → Fin k → Fin n → ℝ)
    (q v : Fin n → ℝ) :
    IsConstrainedVelocityGeneral a q v = (∀ j : Fin k, ∑ i : Fin n, a q j i * v i = 0) := rfl

@[simp, grind =] theorem isConstrainedVelocityGeneral_iff {n k : ℕ}
    (a : (Fin n → ℝ) → Fin k → Fin n → ℝ) (q v : Fin n → ℝ) :
    IsConstrainedVelocityGeneral a q v ↔ ∀ j : Fin k, ∑ i : Fin n, a q j i * v i = 0 := Iff.rfl

/-- Solved linear velocity constraint $v^{m+j} = \sum_{i=1}^m f^j_i(q) v^i$. -/
def IsConstrainedVelocity {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (q v : Fin (m + k) → ℝ) : Prop :=
  ∀ j : Fin k, v (Fin.natAdd m j) = ∑ i : Fin m, f q j i * v (Fin.castAdd k i)

theorem isConstrainedVelocity_def {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (q v : Fin (m + k) → ℝ) : IsConstrainedVelocity f q v =
      (∀ j : Fin k, v (Fin.natAdd m j) = ∑ i : Fin m, f q j i * v (Fin.castAdd k i)) := rfl

@[simp, grind =] theorem isConstrainedVelocity_iff {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q v : Fin (m + k) → ℝ) :
    IsConstrainedVelocity f q v ↔
      ∀ j : Fin k, v (Fin.natAdd m j) = ∑ i : Fin m, f q j i * v (Fin.castAdd k i) := Iff.rfl

/-- Coefficient vector in `Fin (m + k)` representing $\tau^j(q) = dq^{m+j} - \sum_i f^j_i dq^i$. -/
def solvedConstraintCoeff {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (q : Fin (m + k) → ℝ) (j : Fin k) : Fin (m + k) → ℝ :=
  Fin.addCases (fun i ↦ -f q j i) (fun l ↦ if j = l then 1 else 0)

theorem solvedConstraintCoeff_def {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (q : Fin (m + k) → ℝ) (j : Fin k) : solvedConstraintCoeff f q j =
      Fin.addCases (fun i ↦ -f q j i) (fun l ↦ if j = l then 1 else 0) := rfl

@[simp, grind =] theorem solvedConstraintCoeff_apply {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q : Fin (m + k) → ℝ) (j : Fin k)
    (r : Fin (m + k)) : solvedConstraintCoeff f q j r =
      Fin.addCases (motive := fun _ ↦ ℝ) (fun i ↦ -f q j i) (fun l ↦ if j = l then 1 else 0) r :=
  rfl

theorem solvedConstraintCoeff_castAdd {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (q : Fin (m + k) → ℝ) (j : Fin k) (i : Fin m) :
    solvedConstraintCoeff f q j (Fin.castAdd k i) = -f q j i := by simp

theorem solvedConstraintCoeff_natAdd {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (q : Fin (m + k) → ℝ) (j l : Fin k) :
    solvedConstraintCoeff f q j (Fin.natAdd m l) = if j = l then 1 else 0 := by simp

/-- Solved constraints coincide with `IsConstrainedVelocityGeneral (solvedConstraintCoeff f)`. -/
theorem isConstrainedVelocity_iff_general {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (q v : Fin (m + k) → ℝ) :
    IsConstrainedVelocity f q v ↔ IsConstrainedVelocityGeneral (solvedConstraintCoeff f) q v := by
  simp only [isConstrainedVelocity_iff, isConstrainedVelocityGeneral_iff, Fin.sum_univ_add,
    solvedConstraintCoeff_castAdd, solvedConstraintCoeff_natAdd, neg_mul, Finset.sum_neg_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine forall_congr' fun j ↦ ?_; constructor <;> intro h <;> linarith

/-- Frame vector field $X_i(q) = \partial q_i + \sum_{j=1}^k f^j_i(q) \partial q_{m+j}$. -/
def frameVector {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (i : Fin m)
    (q : Fin (m + k) → ℝ) : Fin (m + k) → ℝ :=
  Fin.addCases (fun i' ↦ if i = i' then 1 else 0) (fun j ↦ f q j i)

theorem frameVector_def {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (i : Fin m)
    (q : Fin (m + k) → ℝ) :
    frameVector f i q = Fin.addCases (fun i' ↦ if i = i' then 1 else 0) (fun j ↦ f q j i) := rfl

@[simp, grind =] theorem frameVector_apply {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (i : Fin m) (q : Fin (m + k) → ℝ) (r : Fin (m + k)) : frameVector f i q r =
      Fin.addCases (motive := fun _ ↦ ℝ) (fun i' ↦ if i = i' then 1 else 0) (fun j ↦ f q j i) r :=
  rfl

theorem frameVector_castAdd {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (i i' : Fin m) (q : Fin (m + k) → ℝ) :
    frameVector f i q (Fin.castAdd k i') = if i = i' then 1 else 0 := by simp

theorem frameVector_natAdd {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (i : Fin m) (j : Fin k) (q : Fin (m + k) → ℝ) :
    frameVector f i q (Fin.natAdd m j) = f q j i := by simp

/-- Expansion $X_i(q) = \partial q_i + \sum_{j=1}^k f^j_i(q) \partial q_{m+j}$. -/
theorem frameVector_eq_single_add_sum {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (i : Fin m) (q : Fin (m + k) → ℝ) : frameVector f i q =
      Pi.single (Fin.castAdd k i) 1 + ∑ j : Fin k, f q j i • Pi.single (Fin.natAdd m j) 1 := by
  ext r; refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) r
  · simp [Pi.single_apply, Fin.castAdd_inj, castAdd_ne_natAdd, eq_comm]
  · simp [Pi.single_apply, (castAdd_ne_natAdd _ _).symm, Fin.natAdd_inj]

/-- The frame vector fields $X_1(q), \dots, X_m(q)$ are linearly independent at every point `q`. -/
theorem linearIndependent_frameVector {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (q : Fin (m + k) → ℝ) : LinearIndependent ℝ (fun i : Fin m ↦ frameVector f i q) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  simpa [Finset.sum_apply, frameVector_castAdd, eq_comm] using congrFun hc (Fin.castAdd k i)

/-- Annihilating constraint 1-form $\tau^j(q) = dq^{m+j} - \sum_{i=1}^m f^j_i(q) dq^i$. -/
noncomputable def constraintForm {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (j : Fin k) (q : Fin (m + k) → ℝ) : (Fin (m + k) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd m j) -
    ∑ i : Fin m, f q j i • ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd k i)

theorem constraintForm_def {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (j : Fin k) (q : Fin (m + k) → ℝ) : constraintForm f j q =
      ContinuousLinearMap.proj (R := ℝ) (Fin.natAdd m j) -
        ∑ i : Fin m, f q j i • ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd k i) := rfl

@[simp, grind =] theorem constraintForm_apply {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (j : Fin k) (q v : Fin (m + k) → ℝ) :
    constraintForm f j q v = v (Fin.natAdd m j) - ∑ i : Fin m, f q j i * v (Fin.castAdd k i) := by
  simp [constraintForm_def, sum_apply, smul_eq_mul]

/-- Duality $\tau^j\langle X_i \rangle = 0$. -/
theorem constraintForm_frameVector {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (j : Fin k) (i : Fin m) (q : Fin (m + k) → ℝ) :
    constraintForm f j q (frameVector f i q) = 0 := by simp

/-- Duality $\tau^j\langle \partial q_{m+l} \rangle = \delta^j_l$. -/
theorem constraintForm_single_natAdd {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (j l : Fin k) (q : Fin (m + k) → ℝ) :
    constraintForm f j q (Pi.single (Fin.natAdd m l) 1) = if j = l then 1 else 0 := by
  simp [Pi.single_apply, Fin.natAdd_inj, (castAdd_ne_natAdd _ _).symm]

/-- Evaluation $\tau^j\langle \partial q_i \rangle = -f^j_i(q)$. -/
theorem constraintForm_single_castAdd {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (j : Fin k) (i : Fin m) (q : Fin (m + k) → ℝ) :
    constraintForm f j q (Pi.single (Fin.castAdd k i) 1) = -f q j i := by
  simp [Pi.single_apply, castAdd_ne_natAdd, Fin.castAdd_inj, eq_comm]

/-- Pairing with `solvedConstraintCoeff f q j` computes `constraintForm f j q`. -/
theorem constraintForm_eq_dotProduct_solvedConstraintCoeff {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (j : Fin k) (q v : Fin (m + k) → ℝ) :
    constraintForm f j q v = dotProduct (solvedConstraintCoeff f q j) v := by
  simp only [constraintForm_apply, dotProduct, Fin.sum_univ_add, solvedConstraintCoeff_castAdd,
    solvedConstraintCoeff_natAdd, neg_mul, Finset.sum_neg_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]; ring

/-- Nonholonomic velocity distribution $\mathcal{D}_q = \mathrm{span}\{X_1(q), \dots, X_m(q)\}$. -/
def nonholonomicDist {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (q : Fin (m + k) → ℝ) : Submodule ℝ (Fin (m + k) → ℝ) :=
  Submodule.span ℝ (Set.range fun i : Fin m ↦ frameVector f i q)

theorem nonholonomicDist_def {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (q : Fin (m + k) → ℝ) :
    nonholonomicDist f q = Submodule.span ℝ (Set.range fun i : Fin m ↦ frameVector f i q) := rfl

/-- Each frame vector $X_i(q)$ lies in $\mathcal{D}_q$. -/
theorem frameVector_mem_nonholonomicDist {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (i : Fin m) (q : Fin (m + k) → ℝ) : frameVector f i q ∈ nonholonomicDist f q :=
  Submodule.subset_span ⟨i, rfl⟩

/-- Expansion of any vector $w$ in the adapted basis
$\{X_1(q), \dots, X_m(q), \partial q_{m+1}, \dots, \partial q_{m+k}\}$. -/
theorem vec_eq_sum_frameVector_add_constraintForm {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q w : Fin (m + k) → ℝ) :
    w = (∑ i : Fin m, w (Fin.castAdd k i) • frameVector f i q) +
      ∑ j : Fin k, constraintForm f j q w • Pi.single (Fin.natAdd m j) 1 := by
  ext r; refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) r
  · simp [Finset.sum_apply, (castAdd_ne_natAdd _ _).symm, eq_comm]
  · simp [Finset.sum_apply, Pi.single_apply, Fin.natAdd_inj, mul_comm]

/-- Decomposition $\partial q_i = X_i(q) - \sum_{j=1}^k f^j_i(q) \partial q_{m+j}$. -/
theorem single_castAdd_eq_frameVector_sub_sum {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (i : Fin m) (q : Fin (m + k) → ℝ) :
    Pi.single (Fin.castAdd k i) (1 : ℝ) =
      frameVector f i q - ∑ j : Fin k, f q j i • Pi.single (Fin.natAdd m j) 1 := by
  rw [frameVector_eq_single_add_sum, add_sub_cancel_right]

/-- Velocity constraint holds iff every constraint 1-form annihilates `v`. -/
theorem isConstrainedVelocity_iff_forall_constraintForm_eq_zero {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q v : Fin (m + k) → ℝ) :
    IsConstrainedVelocity f q v ↔ ∀ j : Fin k, constraintForm f j q v = 0 := by
  simp only [isConstrainedVelocity_iff, constraintForm_apply, sub_eq_zero]

/-- Velocity constraint holds iff $v = \sum_{i=1}^m v^i X_i(q)$. -/
theorem isConstrainedVelocity_iff_eq_sum_frameVector {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q v : Fin (m + k) → ℝ) :
    IsConstrainedVelocity f q v ↔ v = ∑ i : Fin m, v (Fin.castAdd k i) • frameVector f i q := by
  constructor
  · intro hv; have hform := (isConstrainedVelocity_iff_forall_constraintForm_eq_zero f q v).mp hv
    conv_lhs => rw [vec_eq_sum_frameVector_add_constraintForm f q v]
    simp [hform]
  · intro hv j
    simpa [Finset.sum_apply, frameVector_natAdd, mul_comm] using congrFun hv (Fin.natAdd m j)

/-- Velocity constraint holds iff $v \in \mathcal{D}_q$. -/
theorem isConstrainedVelocity_iff_mem_nonholonomicDist {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q v : Fin (m + k) → ℝ) :
    IsConstrainedVelocity f q v ↔ v ∈ nonholonomicDist f q := by
  constructor
  · intro hv; rw [(isConstrainedVelocity_iff_eq_sum_frameVector f q v).mp hv]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (frameVector_mem_nonholonomicDist f i q)
  · intro hv; rw [nonholonomicDist_def, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, rfl⟩ := hv; rw [isConstrainedVelocity_iff]; intro j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, frameVector_natAdd,
      frameVector_castAdd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The distribution $\mathcal{D}_q$ equals the joint kernel of the annihilating 1-forms
$\tau^1(q), \dots, \tau^k(q)$. -/
theorem nonholonomicDist_eq_iInf_ker {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (q : Fin (m + k) → ℝ) : nonholonomicDist f q =
      ⨅ j : Fin k, LinearMap.ker (constraintForm f j q : (Fin (m + k) → ℝ) →ₗ[ℝ] ℝ) := by
  ext v
  rw [← isConstrainedVelocity_iff_mem_nonholonomicDist,
    isConstrainedVelocity_iff_forall_constraintForm_eq_zero, Submodule.mem_iInf]
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]

/-- Admissible velocity in $\mathcal{D}_q$ parametrized by independent components
$v_{\mathcal{D}} : \mathrm{Fin}\; m \to \mathbb{R}$ via $\sum_{i=1}^m v_{\mathcal{D}}^i X_i(q)$. -/
def distVelocity {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (q : Fin (m + k) → ℝ) (vD : Fin m → ℝ) : Fin (m + k) → ℝ :=
  ∑ i : Fin m, vD i • frameVector f i q

theorem distVelocity_def {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (q : Fin (m + k) → ℝ) (vD : Fin m → ℝ) :
    distVelocity f q vD = ∑ i : Fin m, vD i • frameVector f i q := rfl

@[simp, grind =] theorem distVelocity_apply {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q : Fin (m + k) → ℝ) (vD : Fin m → ℝ)
    (r : Fin (m + k)) : distVelocity f q vD r = ∑ i : Fin m, vD i * frameVector f i q r := by
  simp [distVelocity_def, Finset.sum_apply]

theorem distVelocity_castAdd {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (q : Fin (m + k) → ℝ) (vD : Fin m → ℝ) (i : Fin m) :
    distVelocity f q vD (Fin.castAdd k i) = vD i := by simp [eq_comm]

theorem distVelocity_natAdd {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (q : Fin (m + k) → ℝ) (vD : Fin m → ℝ) (j : Fin k) :
    distVelocity f q vD (Fin.natAdd m j) = ∑ i : Fin m, f q j i * vD i := by
  simp only [distVelocity_apply, frameVector_natAdd]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Every `distVelocity f q vD` satisfies the solved constraints. -/
theorem isConstrainedVelocity_distVelocity {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q : Fin (m + k) → ℝ) (vD : Fin m → ℝ) :
    IsConstrainedVelocity f q (distVelocity f q vD) := fun j ↦ by
  simp only [distVelocity_natAdd, distVelocity_castAdd]

/-- A constrained velocity `v` equals `distVelocity f q` applied to its first `m` components. -/
theorem distVelocity_eq_self_of_isConstrainedVelocity {m k : ℕ}
    {f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ} {q v : Fin (m + k) → ℝ}
    (hv : IsConstrainedVelocity f q v) :
    distVelocity f q (fun i ↦ v (Fin.castAdd k i)) = v :=
  ((isConstrainedVelocity_iff_eq_sum_frameVector f q v).mp hv).symm

/-- Directional derivative $X_i g(q) = dg(q)\langle X_i(q) \rangle$. -/
noncomputable def frameDeriv {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (g : (Fin (m + k) → ℝ) → ℝ) (q : Fin (m + k) → ℝ) (i : Fin m) : ℝ :=
  fderiv ℝ g q (frameVector f i q)

theorem frameDeriv_def {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (g : (Fin (m + k) → ℝ) → ℝ) (q : Fin (m + k) → ℝ) (i : Fin m) :
    frameDeriv f g q i = fderiv ℝ g q (frameVector f i q) := rfl

@[simp, grind =] theorem frameDeriv_apply {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (g : (Fin (m + k) → ℝ) → ℝ)
    (q : Fin (m + k) → ℝ) (i : Fin m) :
    frameDeriv f g q i = fderiv ℝ g q (frameVector f i q) := rfl

/-- Coordinate formula $X_i g(q) = \frac{\partial g}{\partial q^i} +
\sum_{j=1}^k f^j_i(q) \frac{\partial g}{\partial q^{m+j}}$. -/
theorem frameDeriv_eq_partialDeriv_add_sum {m k : ℕ}
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (g : (Fin (m + k) → ℝ) → ℝ)
    (q : Fin (m + k) → ℝ) (i : Fin m) : frameDeriv f g q i =
      Dynamics.partialDeriv (Fin.castAdd k i) g q +
        ∑ j : Fin k, f q j i * Dynamics.partialDeriv (Fin.natAdd m j) g q := by
  rw [frameDeriv_apply, frameVector_eq_single_add_sum, map_add, map_sum]
  simp only [map_smul, smul_eq_mul, Dynamics.partialDeriv_apply]

/-- Adapted differential formula $dg(q)\langle w \rangle = \sum_{i=1}^m (X_i g)(q) w^i +
\sum_{j=1}^k \frac{\partial g}{\partial q^{m+j}}(q) \tau^j(q)\langle w \rangle$. -/
theorem fderiv_eq_sum_frameDeriv_add {m k : ℕ} (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ)
    (g : (Fin (m + k) → ℝ) → ℝ) (q w : Fin (m + k) → ℝ) : fderiv ℝ g q w =
      (∑ i : Fin m, w (Fin.castAdd k i) * frameDeriv f g q i) +
        ∑ j : Fin k, constraintForm f j q w * Dynamics.partialDeriv (Fin.natAdd m j) g q := by
  conv_lhs => rw [vec_eq_sum_frameVector_add_constraintForm f q w]
  simp only [map_add, map_sum, map_smul, smul_eq_mul, frameDeriv_apply, Dynamics.partialDeriv_apply]

end ConstraintsAndFrames

/-! ### Momentum 1-form, energy, and Lagrange--d'Alembert equations -/

section MomentumAndDalembert

/-- Momentum 1-form
$P(q, v, t) = \sum_{i=1}^n \frac{\partial L}{\partial \dot{q}^i}(q, v, t) \, dq^i$. -/
noncomputable def momentumForm {n : ℕ} (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, Dynamics.partialDeriv i (fun u ↦ L q u t) v •
    ContinuousLinearMap.proj (R := ℝ) i

theorem momentumForm_def {n : ℕ} (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) : momentumForm L q v t =
      ∑ i : Fin n, Dynamics.partialDeriv i (fun u ↦ L q u t) v •
        ContinuousLinearMap.proj (R := ℝ) i := rfl

@[simp, grind =] theorem momentumForm_apply {n : ℕ} (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) (w : Fin n → ℝ) :
    momentumForm L q v t w = ∑ i : Fin n, Dynamics.partialDeriv i (fun u ↦ L q u t) v * w i := by
  simp [momentumForm_def, sum_apply, smul_eq_mul]

/-- The momentum 1-form equals the velocity Fréchet derivative of `L q · t` at `v`. -/
theorem momentumForm_eq_fderiv {n : ℕ} (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) : momentumForm L q v t = fderiv ℝ (fun u ↦ L q u t) v := by
  ext w; rw [momentumForm_apply, Dynamics.fderiv_apply_eq_dotProduct_grad]; rfl

/-- Coordinate pairing $P\langle \partial q_i \rangle = \frac{\partial L}{\partial \dot{q}^i}$. -/
theorem momentumForm_single {n : ℕ} (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    momentumForm L q v t (Pi.single i 1) = Dynamics.partialDeriv i (fun u ↦ L q u t) v := by
  simp [Pi.single_apply, eq_comm]

/-- Frame pairing $P\langle X_i \rangle = \frac{\partial L}{\partial \dot{q}^i} +
\sum_{j=1}^k f^j_i(q) \frac{\partial L}{\partial \dot{q}^{m+j}}$. -/
theorem momentumForm_frameVector {m k : ℕ}
    (L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ)
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (q v : Fin (m + k) → ℝ) (t : ℝ) (i : Fin m) :
    momentumForm L q v t (frameVector f i q) =
      Dynamics.partialDeriv (Fin.castAdd k i) (fun u ↦ L q u t) v +
        ∑ j : Fin k, f q j i * Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L q u t) v := by
  rw [frameVector_eq_single_add_sum, map_add, map_sum]
  simp only [map_smul, smul_eq_mul, momentumForm_single]

/-- Lagrangian energy $E(q, v, t) = P(q, v, t)\langle v \rangle - L(q, v, t)$. -/
noncomputable def lagrangianEnergy {n : ℕ} (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) : ℝ := momentumForm L q v t v - L q v t

theorem lagrangianEnergy_def {n : ℕ} (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (q v : Fin n → ℝ) (t : ℝ) : lagrangianEnergy L q v t = momentumForm L q v t v - L q v t := rfl

@[simp, grind =] theorem lagrangianEnergy_apply {n : ℕ}
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (q v : Fin n → ℝ) (t : ℝ) : lagrangianEnergy L q v t =
      (∑ i : Fin n, Dynamics.partialDeriv i (fun u ↦ L q u t) v * v i) - L q v t := by
  simp [lagrangianEnergy_def]

/-- Lagrange--d'Alembert equations of motion on `s : Set ℝ` for constraints
`IsConstrainedVelocityGeneral a`. -/
def IsLagrangeDalembertCurveOn {n k : ℕ} (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (a : (Fin n → ℝ) → Fin k → Fin n → ℝ) (lam : ℝ → Fin k → ℝ)
    (q : ℝ → Fin n → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, DifferentiableAt ℝ q t ∧ IsConstrainedVelocityGeneral a (q t) (deriv q t) ∧
    ∀ r : Fin n, HasDerivAt (fun τ ↦ Dynamics.partialDeriv r (fun u ↦ L (q τ) u τ) (deriv q τ))
      (Dynamics.partialDeriv r (fun x ↦ L x (deriv q t) t) (q t) +
        ∑ j : Fin k, lam t j * a (q t) j r) t

theorem isLagrangeDalembertCurveOn_def {n k : ℕ} (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ)
    (a : (Fin n → ℝ) → Fin k → Fin n → ℝ) (lam : ℝ → Fin k → ℝ)
    (q : ℝ → Fin n → ℝ) (s : Set ℝ) : IsLagrangeDalembertCurveOn L a lam q s =
      (∀ t ∈ s, DifferentiableAt ℝ q t ∧ IsConstrainedVelocityGeneral a (q t) (deriv q t) ∧
        ∀ r : Fin n, HasDerivAt (fun τ ↦ Dynamics.partialDeriv r (fun u ↦ L (q τ) u τ) (deriv q τ))
          (Dynamics.partialDeriv r (fun x ↦ L x (deriv q t) t) (q t) +
            ∑ j : Fin k, lam t j * a (q t) j r) t) := rfl

@[simp, grind =] theorem isLagrangeDalembertCurveOn_iff {n k : ℕ}
    (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) (a : (Fin n → ℝ) → Fin k → Fin n → ℝ)
    (lam : ℝ → Fin k → ℝ) (q : ℝ → Fin n → ℝ) (s : Set ℝ) :
    IsLagrangeDalembertCurveOn L a lam q s ↔
      ∀ t ∈ s, DifferentiableAt ℝ q t ∧ IsConstrainedVelocityGeneral a (q t) (deriv q t) ∧
        ∀ r : Fin n, HasDerivAt (fun τ ↦ Dynamics.partialDeriv r (fun u ↦ L (q τ) u τ) (deriv q τ))
          (Dynamics.partialDeriv r (fun x ↦ L x (deriv q t) t) (q t) +
            ∑ j : Fin k, lam t j * a (q t) j r) t := Iff.rfl

/-- Solved-constraint Lagrange--d'Alembert equations of motion on `s : Set ℝ`. -/
def IsLagrangeDalembertSolvedOn {m k : ℕ}
    (L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ)
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (lam : ℝ → Fin k → ℝ)
    (q : ℝ → Fin (m + k) → ℝ) (s : Set ℝ) : Prop :=
  IsLagrangeDalembertCurveOn L (solvedConstraintCoeff f) lam q s

theorem isLagrangeDalembertSolvedOn_def {m k : ℕ}
    (L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ)
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (lam : ℝ → Fin k → ℝ)
    (q : ℝ → Fin (m + k) → ℝ) (s : Set ℝ) :
    IsLagrangeDalembertSolvedOn L f lam q s =
      IsLagrangeDalembertCurveOn L (solvedConstraintCoeff f) lam q s := rfl

/-- Coordinate characterization of `IsLagrangeDalembertSolvedOn`. -/
theorem isLagrangeDalembertSolvedOn_iff {m k : ℕ}
    (L : (Fin (m + k) → ℝ) → (Fin (m + k) → ℝ) → ℝ → ℝ)
    (f : (Fin (m + k) → ℝ) → Fin k → Fin m → ℝ) (lam : ℝ → Fin k → ℝ)
    (q : ℝ → Fin (m + k) → ℝ) (s : Set ℝ) :
    IsLagrangeDalembertSolvedOn L f lam q s ↔
      ∀ t ∈ s, DifferentiableAt ℝ q t ∧ IsConstrainedVelocity f (q t) (deriv q t) ∧
        (∀ i : Fin m, HasDerivAt
          (fun τ ↦ Dynamics.partialDeriv (Fin.castAdd k i) (fun u ↦ L (q τ) u τ) (deriv q τ))
          (Dynamics.partialDeriv (Fin.castAdd k i) (fun x ↦ L x (deriv q t) t) (q t) -
            ∑ j : Fin k, lam t j * f (q t) j i) t) ∧
        (∀ j : Fin k, HasDerivAt
          (fun τ ↦ Dynamics.partialDeriv (Fin.natAdd m j) (fun u ↦ L (q τ) u τ) (deriv q τ))
          (Dynamics.partialDeriv (Fin.natAdd m j) (fun x ↦ L x (deriv q t) t) (q t) +
            lam t j) t) := by
  simp only [isLagrangeDalembertSolvedOn_def, isLagrangeDalembertCurveOn_iff,
    isConstrainedVelocity_iff_general, Fin.forall_fin_add]
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun j ↦ ?_)
  · simp [sub_eq_add_neg, Finset.sum_neg_distrib]
  · simp

private lemma hasDerivAt_comp_three {n : ℕ} {L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ}
    {q v : ℝ → Fin n → ℝ} {t : ℝ}
    (hL : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2)
      (q t, v t, t))
    (hq : DifferentiableAt ℝ q t) (hv : DifferentiableAt ℝ v t) :
    HasDerivAt (fun τ ↦ L (q τ) (v τ) τ)
      ((∑ r : Fin n, Dynamics.partialDeriv r (fun x ↦ L x (v t) t) (q t) * deriv q t r) +
        (∑ r : Fin n, Dynamics.partialDeriv r (fun u ↦ L (q t) u t) (v t) * deriv v t r) +
        deriv (fun τ ↦ L (q t) (v t) τ) t) t := by
  let L3 : (Fin n → ℝ) × (Fin n → ℝ) × ℝ → ℝ := fun p ↦ L p.1 p.2.1 p.2.2
  have hcomp : HasDerivAt (fun τ ↦ L (q τ) (v τ) τ)
      (fderiv ℝ L3 (q t, v t, t) (deriv q t, deriv v t, 1)) t := by
    change HasDerivAt (L3 ∘ fun τ ↦ (q τ, v τ, τ)) _ t
    exact hL.hasFDerivAt.comp_hasDerivAt t
      (hq.hasDerivAt.prodMk (hv.hasDerivAt.prodMk (hasDerivAt_id t)))
  have hsplit : (deriv q t, deriv v t, (1 : ℝ)) =
      (deriv q t, 0, 0) + ((0, deriv v t, 0) + (0, 0, (1 : ℝ))) := by ext <;> simp
  have h1 : fderiv ℝ (fun x ↦ L x (v t) t) (q t) (deriv q t) =
      ∑ r : Fin n, Dynamics.partialDeriv r (fun x ↦ L x (v t) t) (q t) * deriv q t r := by
    rw [Dynamics.fderiv_apply_eq_dotProduct_grad]; rfl
  have h2 : fderiv ℝ (fun u ↦ L (q t) u t) (v t) (deriv v t) =
      ∑ r : Fin n, Dynamics.partialDeriv r (fun u ↦ L (q t) u t) (v t) * deriv v t r := by
    rw [Dynamics.fderiv_apply_eq_dotProduct_grad]; rfl
  have hqmap : HasFDerivAt (fun x : Fin n → ℝ ↦ (x, v t, t))
      ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (0 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) × ℝ))
      (q t) := (hasFDerivAt_id (q t)).prodMk (hasFDerivAt_const (v t, t) (q t))
  have hvmap : HasFDerivAt (fun u : Fin n → ℝ ↦ (q t, u, t))
      ((0 : (Fin n → ℝ) →L[ℝ] Fin n → ℝ).prod
        ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod (0 : (Fin n → ℝ) →L[ℝ] ℝ))) (v t) :=
    (hasFDerivAt_const (q t) (v t)).prodMk
      ((hasFDerivAt_id (v t)).prodMk (hasFDerivAt_const t (v t)))
  have htmap : HasDerivAt (fun τ : ℝ ↦ (q t, v t, τ)) (0, 0, (1 : ℝ)) t :=
    (hasDerivAt_const t (q t)).prodMk ((hasDerivAt_const t (v t)).prodMk (hasDerivAt_id t))
  have hfq := (hL.hasFDerivAt.comp (q t) hqmap).fderiv
  have hfv := (hL.hasFDerivAt.comp (v t) hvmap).fderiv
  have hft := (hL.hasFDerivAt.comp_hasDerivAt t htmap).deriv
  change fderiv ℝ (fun x ↦ L x (v t) t) (q t) = _ at hfq
  change fderiv ℝ (fun u ↦ L (q t) u t) (v t) = _ at hfv
  change deriv (fun τ ↦ L (q t) (v t) τ) t = _ at hft
  have hx1 : fderiv ℝ L3 (q t, v t, t) (deriv q t, 0, 0) =
      fderiv ℝ (fun x ↦ L x (v t) t) (q t) (deriv q t) := by rw [hfq]; rfl
  have hx2 : fderiv ℝ L3 (q t, v t, t) (0, deriv v t, 0) =
      fderiv ℝ (fun u ↦ L (q t) u t) (v t) (deriv v t) := by rw [hfv]; rfl
  have heval : fderiv ℝ L3 (q t, v t, t) (deriv q t, deriv v t, 1) =
      (∑ r : Fin n, Dynamics.partialDeriv r (fun x ↦ L x (v t) t) (q t) * deriv q t r) +
        (∑ r : Fin n, Dynamics.partialDeriv r (fun u ↦ L (q t) u t) (v t) * deriv v t r) +
        deriv (fun τ ↦ L (q t) (v t) τ) t := by
    rw [hsplit, map_add, map_add, hx1, hx2, ← h1, ← h2, ← hft]; simp [add_assoc]
  rwa [heval] at hcomp

/-- Energy identity $\frac{d}{dt} E = -\frac{\partial L}{\partial t}$ along Lagrange--d'Alembert
trajectories. -/
theorem hasDerivAt_lagrangianEnergy_of_lagrangeDalembert {n k : ℕ}
    {L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ} {a : (Fin n → ℝ) → Fin k → Fin n → ℝ}
    {lam : ℝ → Fin k → ℝ} {q : ℝ → Fin n → ℝ} {s : Set ℝ} {t : ℝ}
    (hq : IsLagrangeDalembertCurveOn L a lam q s) (ht : t ∈ s)
    (hv : DifferentiableAt ℝ (deriv q) t)
    (hL : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L p.1 p.2.1 p.2.2)
      (q t, deriv q t, t)) :
    HasDerivAt (fun τ ↦ lagrangianEnergy L (q τ) (deriv q τ) τ)
      (-deriv (fun τ ↦ L (q t) (deriv q t) τ) t) t := by
  obtain ⟨hqt, hcon, heq⟩ := hq t ht
  have hsum := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) ↦
    (heq r).fun_mul ((hasDerivAt_pi.mp hv.hasDerivAt) r)
  have hvanish : (∑ r : Fin n, (∑ j : Fin k, lam t j * a (q t) j r) * deriv q t r) = 0 := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    calc ∑ r : Fin n, lam t j * a (q t) j r * deriv q t r
        = lam t j * ∑ r : Fin n, a (q t) j r * deriv q t r := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      _ = 0 := by rw [hcon j, mul_zero]
  have hdiff := hsum.fun_sub (hasDerivAt_comp_three hL hqt hv)
  have heq_fn : (fun τ ↦ (∑ r : Fin n,
      Dynamics.partialDeriv r (fun u ↦ L (q τ) u τ) (deriv q τ) * deriv q τ r) -
        L (q τ) (deriv q τ) τ) =
      fun τ ↦ lagrangianEnergy L (q τ) (deriv q τ) τ := funext fun τ ↦ by
    simp [lagrangianEnergy_apply]
  have hrhs : (∑ r : Fin n,
      ((Dynamics.partialDeriv r (fun x ↦ L x (deriv q t) t) (q t) +
          ∑ j : Fin k, lam t j * a (q t) j r) * deriv q t r +
        Dynamics.partialDeriv r (fun u ↦ L (q t) u t) (deriv q t) * deriv (deriv q) t r)) -
      ((∑ r : Fin n, Dynamics.partialDeriv r (fun x ↦ L x (deriv q t) t) (q t) * deriv q t r) +
        (∑ r : Fin n,
          Dynamics.partialDeriv r (fun u ↦ L (q t) u t) (deriv q t) * deriv (deriv q) t r) +
        deriv (fun τ ↦ L (q t) (deriv q t) τ) t) =
      -deriv (fun τ ↦ L (q t) (deriv q t) τ) t := by
    simp_rw [add_mul, Finset.sum_add_distrib, hvanish, add_zero]; ring
  rwa [heq_fn, hrhs] at hdiff

/-- Along an autonomous Lagrange--d'Alembert trajectory on a convex time set, energy is constant. -/
theorem lagrangianEnergy_const_of_autonomous {n k : ℕ}
    {L₀ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin k → Fin n → ℝ}
    {lam : ℝ → Fin k → ℝ} {q : ℝ → Fin n → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hq : IsLagrangeDalembertCurveOn (fun x v _ ↦ L₀ x v) a lam q s)
    (hv : ∀ t ∈ s, DifferentiableAt ℝ (deriv q) t)
    (hL : ∀ t ∈ s, DifferentiableAt ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ L₀ p.1 p.2)
      (q t, deriv q t))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    lagrangianEnergy (fun x v _ ↦ L₀ x v) (q t₁) (deriv q t₁) t₁ =
      lagrangianEnergy (fun x v _ ↦ L₀ x v) (q t₂) (deriv q t₂) t₂ := by
  have hzero : ∀ t ∈ s, HasDerivWithinAt
      (fun τ ↦ lagrangianEnergy (fun x v _ ↦ L₀ x v) (q τ) (deriv q τ) τ) 0 s t := fun t ht ↦ by
    have hL3 : DifferentiableAt ℝ (fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ L₀ p.1 p.2.1)
        (q t, deriv q t, t) := by
      change DifferentiableAt ℝ ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ L₀ p.1 p.2) ∘
        fun p : (Fin n → ℝ) × (Fin n → ℝ) × ℝ ↦ (p.1, p.2.1)) (q t, deriv q t, t)
      exact (hL t ht).comp (q t, deriv q t, t)
        (differentiableAt_fst.prodMk differentiableAt_snd.fst)
    have hd := hasDerivAt_lagrangianEnergy_of_lagrangeDalembert hq ht (hv t ht) hL3
    rw [deriv_const t (L₀ (q t) (deriv q t)), neg_zero] at hd; exact hd.hasDerivWithinAt
  have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ ↦ lagrangianEnergy (fun x v _ ↦ L₀ x v) (q τ) (deriv q τ) τ)
    (f' := fun _ ↦ (0 : ℝ)) (C := 0) hzero (fun _ _ ↦ norm_zero.le) hs ht₁ ht₂
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle; exact hle.symm

end MomentumAndDalembert

end Nonholonomic

end Papers.arxiv_2311_15746
