module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jodin Morey, "Relative Equilibria of
   Dumbbells Orbiting in a Planar Newtonian Gravitational System", arXiv:2307.01935v1,
   https://arxiv.org/abs/2307.01935. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Amended Potential Reduction, Energetic Stability, and the Newtonian Two-Body Problem

Formalization of Chapters 2 and 3 of Jodin Morey, *Relative Equilibria of Dumbbells Orbiting in a
Planar Newtonian Gravitational System* (`arXiv:2307.01935v1`), proved under standard Lean axioms.

## Main declarations

- **Cyclic reduction & Smale–Dirichlet–Lagrange**: `CyclicLagrangian`,
  `dirichlet_lagrange_stability`, `CyclicLagrangian.smale_energetic_stability`,
  `CyclicLagrangian.IsRelativeEquilibrium`, `CyclicLagrangian.hamiltonian_eq_reducedEnergy`.
- **Hessian tests & Sylvester criteria**: `coordHessian`, `coordHessian_isSymm`,
  `coordHessian_eq_iterated_partial`, `coordHessian_diag_eq_deriv_deriv`,
  `isStrictLocalMinOn_of_fderiv_fderiv_pos`, `isStrictLocalMinOn_of_posDef_hessianMatrix`,
  `isStrictLocalMinOn_of_posDef_coordHessian`, `isStrictLocalMinOn_of_deriv_deriv_pos`,
  `posDef_fin2_iff`, `posDef_fin3_blockDiag_iff`.
- **Planarity, Kepler & 2BP**: `vecAngularMomentum`, `central_force_planar`,
  `keplerCyclicLagrangian`, `keplerLagrangian`, `keplerAmendedPotential`,
  `kepler_eulerLagrange_radial`, `kepler_reduced_radial_accel`, `keplerEquilibriumRadius`,
  `keplerEquilibriumSpeed`, `bijOn_keplerEquilibriumRadius`, `kepler_energetic_stability`,
  `kepler_paper_formula_counterexample`, `reducedMass`, `twoBody_reducedMass_accel`,
  `twoBody_centerOfMass_positions`.

Anchored to `Dumbbell_RE_Thesis.tex` (`arXiv:2307.01935v1`,
lines 306–389). Section 3.2 contains sign and mass-exponent discrepancies when $M_1 \ne M_2$
(lines 349, 362, 376, 378, 383); repaired statements and `kepler_paper_formula_counterexample` are
proved below.
-/

@[expose] public section

namespace Papers.arxiv_2307_01935

open Filter Set Matrix
open scoped Topology BigOperators

/-! ### 1. Calculus & Convexity Helpers -/

private lemma hasDerivAt_pi_iff {ι : Type*} [Finite ι] {f : ℝ → ι → ℝ} {f' : ι → ℝ} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t := by
  cases nonempty_fintype ι
  have hclm : ContinuousLinearMap.toSpanSingleton ℝ f' =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' i) := by ext x; simp
  rw [hasDerivAt_iff_hasFDerivAt, hclm, hasFDerivAt_pi]
  exact forall_congr' fun _ ↦ hasDerivAt_iff_hasFDerivAt.symm

private lemma eq_of_hasDerivAt_zero_on_convex {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ}
    (hf : ∀ t ∈ J, HasDerivAt f 0 t) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) : f t = f t₀ := by
  let γ : ℝ → ℝ := fun s ↦ (1 - s) * t₀ + s * t
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u ↦ f (γ u)) 0 s := fun s hs ↦ by
    have hγ : HasDerivAt γ (t - t₀) s :=
      ((((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)).mul_const t₀).fun_add
        ((hasDerivAt_id' s).mul_const t)).congr_deriv (by ring)
    have hmem : γ s ∈ J := by
      simpa [γ, smul_eq_mul] using hJ ht₀ ht (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
    exact ((hf (γ s) hmem).comp s hγ).congr_deriv (by ring)
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun u ↦ f (γ u)) (fun _ ↦ (0 : ℝ))
    zero_lt_one (fun s hs ↦ (hg s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hg s (Ioo_subset_Icc_self hs))
  simp only [γ, sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero, div_one] at hslope
  linarith

private lemma hasDerivAt_update {n : ℕ} (q : Fin n → ℝ) (i : Fin n) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Function.update q i s) (Pi.single i (1 : ℝ)) s₀ := by
  rw [hasDerivAt_pi_iff]; intro k; by_cases hki : k = i
  · subst hki; simpa using hasDerivAt_id' s₀
  · simp only [Function.update_of_ne hki, Pi.single_eq_of_ne hki]; exact hasDerivAt_const s₀ (q k)

private lemma hasDerivAt_comp_update {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (Fin n → ℝ) → F} {f' : (Fin n → ℝ) →L[ℝ] F} {q : Fin n → ℝ}
    (hf : HasFDerivAt f f' q) (i : Fin n) :
    HasDerivAt (fun s ↦ f (Function.update q i s)) (f' (Pi.single i 1)) (q i) :=
  ((Function.update_eq_self i q).symm ▸ hf).comp_hasDerivAt (q i) (hasDerivAt_update q i (q i))

private lemma sum_smul_pi_single {n : ℕ} (v : Fin n → ℝ) :
    ∑ i : Fin n, v i • Pi.single i (1 : ℝ) = v := by ext j; simp [Pi.single_apply]

/-! ### 2. Cyclic Lagrangian Reduction & Smale Relative Equilibria -/

/-- A mechanical Lagrangian in coordinates `q : Fin n → ℝ` with cyclic angle `φ : ℝ`:
`(1 / 2) * (dq ⬝ᵥ (massMat q *ᵥ dq)) + (gyroVec q ⬝ᵥ dq) * dφ +
  (1 / 2) * rotInertia q * dφ ^ 2 - potential q`. -/
@[ext] structure CyclicLagrangian (n : ℕ) where
  /-- Configuration-dependent mass matrix for the non-cyclic velocity `dq`. -/
  massMat : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Gyroscopic coupling vector between `dq` and the cyclic angular velocity `dφ`. -/
  gyroVec : (Fin n → ℝ) → Fin n → ℝ
  /-- Rotational moment of inertia associated with the cyclic angle `φ`. -/
  rotInertia : (Fin n → ℝ) → ℝ
  /-- Potential energy depending only on the non-cyclic coordinates `q`. -/
  potential : (Fin n → ℝ) → ℝ

namespace CyclicLagrangian
variable {n : ℕ} (Λ : CyclicLagrangian n)

/-- Unreduced Lagrangian `L = K - U` independent of the cyclic angle `φ`. -/
noncomputable def lagrangian (q dq : Fin n → ℝ) (dφ : ℝ) : ℝ :=
  (1 / 2) * (dq ⬝ᵥ (Λ.massMat q *ᵥ dq)) + (Λ.gyroVec q ⬝ᵥ dq) * dφ +
    (1 / 2) * Λ.rotInertia q * dφ ^ 2 - Λ.potential q
/-- Unfolding equation for `CyclicLagrangian.lagrangian`. -/
theorem lagrangian_def (q dq : Fin n → ℝ) (dφ : ℝ) :
    Λ.lagrangian q dq dφ = (1 / 2) * (dq ⬝ᵥ (Λ.massMat q *ᵥ dq)) +
      (Λ.gyroVec q ⬝ᵥ dq) * dφ + (1 / 2) * Λ.rotInertia q * dφ ^ 2 - Λ.potential q := rfl
/-- Total mechanical energy (Hamiltonian) `H = K + U` of the unreduced system. -/
noncomputable def hamiltonian (q dq : Fin n → ℝ) (dφ : ℝ) : ℝ :=
  (1 / 2) * (dq ⬝ᵥ (Λ.massMat q *ᵥ dq)) + (Λ.gyroVec q ⬝ᵥ dq) * dφ +
    (1 / 2) * Λ.rotInertia q * dφ ^ 2 + Λ.potential q
/-- Unfolding equation for `CyclicLagrangian.hamiltonian`. -/
theorem hamiltonian_def (q dq : Fin n → ℝ) (dφ : ℝ) :
    Λ.hamiltonian q dq dφ = (1 / 2) * (dq ⬝ᵥ (Λ.massMat q *ᵥ dq)) +
      (Λ.gyroVec q ⬝ᵥ dq) * dφ + (1 / 2) * Λ.rotInertia q * dφ ^ 2 + Λ.potential q := rfl
/-- Conserved Noether conjugate angular momentum `∂L / ∂dφ`. -/
def angularMomentum (q dq : Fin n → ℝ) (dφ : ℝ) : ℝ := Λ.gyroVec q ⬝ᵥ dq + Λ.rotInertia q * dφ
/-- Unfolding equation for `CyclicLagrangian.angularMomentum`. -/
theorem angularMomentum_def (q dq : Fin n → ℝ) (dφ : ℝ) :
    Λ.angularMomentum q dq dφ = Λ.gyroVec q ⬝ᵥ dq + Λ.rotInertia q * dφ := rfl
/-- Cyclic rotation speed `dφ = (L - gyroVec q ⬝ᵥ dq) / rotInertia q` at angular momentum `L`. -/
noncomputable def rotationSpeed (L : ℝ) (q dq : Fin n → ℝ) : ℝ :=
  (L - Λ.gyroVec q ⬝ᵥ dq) / Λ.rotInertia q
/-- Unfolding equation for `CyclicLagrangian.rotationSpeed`. -/
theorem rotationSpeed_def (L : ℝ) (q dq : Fin n → ℝ) :
    Λ.rotationSpeed L q dq = (L - Λ.gyroVec q ⬝ᵥ dq) / Λ.rotInertia q := rfl
/-- Smale's amended (effective) potential `V_L(q) = L ^ 2 / (2 * rotInertia q) + potential q`. -/
noncomputable def amendedPotential (L : ℝ) (q : Fin n → ℝ) : ℝ :=
  L ^ 2 / (2 * Λ.rotInertia q) + Λ.potential q
/-- Unfolding equation for `CyclicLagrangian.amendedPotential`. -/
theorem amendedPotential_def (L : ℝ) (q : Fin n → ℝ) :
    Λ.amendedPotential L q = L ^ 2 / (2 * Λ.rotInertia q) + Λ.potential q := rfl
/-- Reduced kinetic energy `K_red(q, dq)` obtained after eliminating `dφ`. -/
noncomputable def reducedKinetic (q dq : Fin n → ℝ) : ℝ :=
  (1 / 2) * (dq ⬝ᵥ (Λ.massMat q *ᵥ dq)) - (Λ.gyroVec q ⬝ᵥ dq) ^ 2 / (2 * Λ.rotInertia q)
/-- Unfolding equation for `CyclicLagrangian.reducedKinetic`. -/
theorem reducedKinetic_def (q dq : Fin n → ℝ) :
    Λ.reducedKinetic q dq = (1 / 2) * (dq ⬝ᵥ (Λ.massMat q *ᵥ dq)) -
      (Λ.gyroVec q ⬝ᵥ dq) ^ 2 / (2 * Λ.rotInertia q) := rfl
/-- Reduced Routhian Lagrangian on the fixed angular-momentum slice `L`. -/
noncomputable def reducedLagrangian (L : ℝ) (q dq : Fin n → ℝ) : ℝ :=
  Λ.reducedKinetic q dq + (L / Λ.rotInertia q) * (Λ.gyroVec q ⬝ᵥ dq) - Λ.amendedPotential L q
/-- Unfolding equation for `CyclicLagrangian.reducedLagrangian`. -/
theorem reducedLagrangian_def (L : ℝ) (q dq : Fin n → ℝ) :
    Λ.reducedLagrangian L q dq = Λ.reducedKinetic q dq +
      (L / Λ.rotInertia q) * (Λ.gyroVec q ⬝ᵥ dq) - Λ.amendedPotential L q := rfl
/-- Conserved reduced mechanical energy `E_L(q, dq) = K_red(q, dq) + V_L(q)` at fixed `L`. -/
noncomputable def reducedEnergy (L : ℝ) (q dq : Fin n → ℝ) : ℝ :=
  Λ.reducedKinetic q dq + Λ.amendedPotential L q
/-- Unfolding equation for `CyclicLagrangian.reducedEnergy`. -/
theorem reducedEnergy_def (L : ℝ) (q dq : Fin n → ℝ) :
    Λ.reducedEnergy L q dq = Λ.reducedKinetic q dq + Λ.amendedPotential L q := rfl
/-- Evaluation of `lagrangian` at `dq = 0`. -/
@[simp, grind =] theorem lagrangian_zero_vel (q : Fin n → ℝ) (dφ : ℝ) :
    Λ.lagrangian q 0 dφ = (1 / 2) * Λ.rotInertia q * dφ ^ 2 - Λ.potential q := by simp [lagrangian]
/-- Evaluation of `hamiltonian` at `dq = 0`. -/
@[simp, grind =] theorem hamiltonian_zero_vel (q : Fin n → ℝ) (dφ : ℝ) :
    Λ.hamiltonian q 0 dφ = (1 / 2) * Λ.rotInertia q * dφ ^ 2 + Λ.potential q := by
  simp [hamiltonian]
/-- Evaluation of `angularMomentum` at `dq = 0`. -/
@[simp, grind =] theorem angularMomentum_zero_vel (q : Fin n → ℝ) (dφ : ℝ) :
    Λ.angularMomentum q 0 dφ = Λ.rotInertia q * dφ := by simp [angularMomentum]
/-- Evaluation of `rotationSpeed` at `dq = 0`. -/
@[simp, grind =] theorem rotationSpeed_zero_vel (L : ℝ) (q : Fin n → ℝ) :
    Λ.rotationSpeed L q 0 = L / Λ.rotInertia q := by simp [rotationSpeed]
/-- Evaluation of `reducedKinetic` at `dq = 0`. -/
@[simp, grind =] theorem reducedKinetic_zero (q : Fin n → ℝ) :
    Λ.reducedKinetic q 0 = 0 := by simp [reducedKinetic]
/-- Evaluation of `reducedEnergy` at `dq = 0`. -/
@[simp, grind =] theorem reducedEnergy_zero (L : ℝ) (q : Fin n → ℝ) :
    Λ.reducedEnergy L q 0 = Λ.amendedPotential L q := by simp [reducedEnergy]
/-- Noether momentum identity: `∂L / ∂dφ` equals `Λ.angularMomentum q dq dφ`. -/
theorem hasDerivAt_lagrangian_dφ (q dq : Fin n → ℝ) (dφ : ℝ) :
    HasDerivAt (fun ω ↦ Λ.lagrangian q dq ω) (Λ.angularMomentum q dq dφ) dφ := by
  have h1 : HasDerivAt (fun ω : ℝ ↦ (Λ.gyroVec q ⬝ᵥ dq) * ω) (Λ.gyroVec q ⬝ᵥ dq) dφ := by
    simpa using (hasDerivAt_id' dφ).const_mul (Λ.gyroVec q ⬝ᵥ dq)
  have h2 : HasDerivAt (fun ω : ℝ ↦ (1 / 2) * Λ.rotInertia q * ω ^ 2) (Λ.rotInertia q * dφ) dφ := by
    simpa [mul_assoc] using
      ((hasDerivAt_pow 2 dφ).const_mul ((1 / 2) * Λ.rotInertia q)).congr_deriv (by ring)
  exact ((((hasDerivAt_const dφ ((1 / 2) * (dq ⬝ᵥ (Λ.massMat q *ᵥ dq)))).fun_add h1).fun_add
    h2).sub_const (Λ.potential q)).congr_deriv (by simp [angularMomentum])
/-- Coordinate derivative `∂L / ∂dφ` equals `Λ.angularMomentum q dq dφ`. -/
@[simp, grind =] theorem deriv_lagrangian_dφ (q dq : Fin n → ℝ) (dφ : ℝ) :
    deriv (fun ω ↦ Λ.lagrangian q dq ω) dφ = Λ.angularMomentum q dq dφ :=
  (Λ.hasDerivAt_lagrangian_dφ q dq dφ).deriv
/-- Explicit elimination of the cyclic velocity `dφ` when `Λ.rotInertia q ≠ 0`. -/
theorem angularMomentum_eq_iff_rotationSpeed {L : ℝ} {q dq : Fin n → ℝ} {dφ : ℝ}
    (hI : Λ.rotInertia q ≠ 0) : Λ.angularMomentum q dq dφ = L ↔ dφ = Λ.rotationSpeed L q dq := by
  rw [angularMomentum_def, rotationSpeed_def]
  exact ⟨fun h ↦ (eq_div_iff hI).2 (by linarith), fun h ↦ by rw [h, mul_div_cancel₀ _ hI]; ring⟩
/-- Routh reduction identity relating `reducedLagrangian` to the Legendre transform in `dφ`. -/
theorem reducedLagrangian_eq_routhian {L : ℝ} {q dq : Fin n → ℝ} {dφ : ℝ}
    (hI : Λ.rotInertia q ≠ 0) (hL : Λ.angularMomentum q dq dφ = L) :
    Λ.reducedLagrangian L q dq = Λ.lagrangian q dq dφ - L * dφ := by
  rw [reducedLagrangian_def, reducedKinetic_def, amendedPotential_def, lagrangian_def,
    (Λ.angularMomentum_eq_iff_rotationSpeed hI).1 hL, rotationSpeed_def]; field_simp [hI]; ring
/-- Energy reduction identity: on `angularMomentum = L`, `hamiltonian = reducedEnergy L q dq`. -/
theorem hamiltonian_eq_reducedEnergy {L : ℝ} {q dq : Fin n → ℝ} {dφ : ℝ}
    (hI : Λ.rotInertia q ≠ 0) (hL : Λ.angularMomentum q dq dφ = L) :
    Λ.hamiltonian q dq dφ = Λ.reducedEnergy L q dq := by
  rw [hamiltonian_def, reducedEnergy_def, reducedKinetic_def, amendedPotential_def,
    (Λ.angularMomentum_eq_iff_rotationSpeed hI).1 hL, rotationSpeed_def]; field_simp [hI]; ring
/-- Noether conservation of angular momentum along any trajectory on a convex interval `J`
satisfying the cyclic Euler–Lagrange equation `d/dt (angularMomentum) = 0`. -/
theorem angularMomentum_eq_const_of_eulerLagrange {J : Set ℝ} (hJ : Convex ℝ J)
    {q dq : ℝ → Fin n → ℝ} {dφ : ℝ → ℝ}
    (hEL : ∀ t ∈ J, HasDerivAt (fun s ↦ Λ.angularMomentum (q s) (dq s) (dφ s)) 0 t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    Λ.angularMomentum (q t) (dq t) (dφ t) = Λ.angularMomentum (q t₀) (dq t₀) (dφ t₀) :=
  eq_of_hasDerivAt_zero_on_convex hJ hEL ht₀ ht
/-- A configuration `q₀ ∈ Ω` rotating at speed `ω` is a relative equilibrium at angular momentum
`L` if `ω = L / rotInertia q₀` and every coordinate partial of `lagrangian` vanishes at
`(q₀, 0, ω)`. -/
def IsRelativeEquilibrium (Ω : Set (Fin n → ℝ)) (L : ℝ) (q₀ : Fin n → ℝ) (ω : ℝ) : Prop :=
  q₀ ∈ Ω ∧ ω = L / Λ.rotInertia q₀ ∧
    ∀ i : Fin n, deriv (fun s ↦ Λ.lagrangian (Function.update q₀ i s) 0 ω) (q₀ i) = 0
/-- Unfolding equation for `CyclicLagrangian.IsRelativeEquilibrium`. -/
theorem isRelativeEquilibrium_def (Ω : Set (Fin n → ℝ)) (L : ℝ) (q₀ : Fin n → ℝ) (ω : ℝ) :
    Λ.IsRelativeEquilibrium Ω L q₀ ω = (q₀ ∈ Ω ∧ ω = L / Λ.rotInertia q₀ ∧
      ∀ i : Fin n, deriv (fun s ↦ Λ.lagrangian (Function.update q₀ i s) 0 ω) (q₀ i) = 0) := rfl
/-- Characterization of `CyclicLagrangian.IsRelativeEquilibrium`. -/
@[simp, grind =] theorem isRelativeEquilibrium_iff (Ω : Set (Fin n → ℝ)) (L : ℝ)
    (q₀ : Fin n → ℝ) (ω : ℝ) :
    Λ.IsRelativeEquilibrium Ω L q₀ ω ↔ q₀ ∈ Ω ∧ ω = L / Λ.rotInertia q₀ ∧
      ∀ i : Fin n, deriv (fun s ↦ Λ.lagrangian (Function.update q₀ i s) 0 ω) (q₀ i) = 0 := Iff.rfl
/-- Fréchet derivative formula for `amendedPotential L` at `q₀`. -/
theorem hasFDerivAt_amendedPotential (L : ℝ) {q₀ : Fin n → ℝ}
    (hI : DifferentiableAt ℝ Λ.rotInertia q₀) (hU : DifferentiableAt ℝ Λ.potential q₀)
    (hI0 : Λ.rotInertia q₀ ≠ 0) :
    HasFDerivAt (Λ.amendedPotential L)
      (-(L ^ 2 / (2 * Λ.rotInertia q₀ ^ 2)) • fderiv ℝ Λ.rotInertia q₀ +
        fderiv ℝ Λ.potential q₀) q₀ := by
  have hinv : HasFDerivAt (fun q ↦ (Λ.rotInertia q)⁻¹)
      (-(Λ.rotInertia q₀ ^ 2)⁻¹ • fderiv ℝ Λ.rotInertia q₀) q₀ :=
    ((hasDerivAt_inv hI0).hasFDerivAt.comp q₀ hI.hasFDerivAt).congr_fderiv
      (by ext v; simp [mul_comm])
  exact (((hinv.const_mul (L ^ 2 / 2)).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by
    dsimp; ring)).congr_fderiv (by ext v; simp only [smul_apply, smul_eq_mul]; ring)).fun_add
    hU.hasFDerivAt
/-- Partial-derivative anti-equality between stationary `lagrangian` and `amendedPotential L`. -/
theorem deriv_lagrangian_zero_eq_neg_deriv_amendedPotential (L : ℝ) {q₀ : Fin n → ℝ}
    (hI : DifferentiableAt ℝ Λ.rotInertia q₀) (hU : DifferentiableAt ℝ Λ.potential q₀)
    (hI0 : Λ.rotInertia q₀ ≠ 0) (i : Fin n) :
    deriv (fun s ↦ Λ.lagrangian (Function.update q₀ i s) 0 (L / Λ.rotInertia q₀)) (q₀ i) =
      -deriv (fun s ↦ Λ.amendedPotential L (Function.update q₀ i s)) (q₀ i) := by
  let ω := L / Λ.rotInertia q₀
  have hLag : HasDerivAt (fun s ↦ Λ.lagrangian (Function.update q₀ i s) 0 ω)
      ((1 / 2) * ω ^ 2 * fderiv ℝ Λ.rotInertia q₀ (Pi.single i 1) -
        fderiv ℝ Λ.potential q₀ (Pi.single i 1)) (q₀ i) :=
    (((((hasDerivAt_comp_update hI.hasFDerivAt i).const_mul (1 / 2)).mul_const (ω ^ 2)).fun_sub
      (hasDerivAt_comp_update hU.hasFDerivAt i)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [lagrangian_zero_vel])).congr_deriv (by ring)
  rw [hLag.deriv, (hasDerivAt_comp_update (Λ.hasFDerivAt_amendedPotential L hI hU hI0) i).deriv]
  simp only [add_apply, smul_apply, smul_eq_mul, ω]; field_simp [hI0]; ring
/-- Smale's relative equilibrium criterion in coordinate partial derivatives. -/
theorem isRelativeEquilibrium_iff_deriv_amendedPotential_eq_zero {Ω : Set (Fin n → ℝ)} (L : ℝ)
    {q₀ : Fin n → ℝ} {ω : ℝ} (hI : DifferentiableAt ℝ Λ.rotInertia q₀)
    (hU : DifferentiableAt ℝ Λ.potential q₀) (hI0 : Λ.rotInertia q₀ ≠ 0) :
    Λ.IsRelativeEquilibrium Ω L q₀ ω ↔
      q₀ ∈ Ω ∧ ω = L / Λ.rotInertia q₀ ∧
        ∀ i : Fin n, deriv (fun s ↦ Λ.amendedPotential L (Function.update q₀ i s)) (q₀ i) = 0 := by
  rw [isRelativeEquilibrium_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hω ↦ ?_; subst hω
  exact forall_congr' fun i ↦ by
    rw [Λ.deriv_lagrangian_zero_eq_neg_deriv_amendedPotential L hI hU hI0 i, neg_eq_zero]
/-- Smale's relative equilibrium criterion in Fréchet form. -/
theorem isRelativeEquilibrium_iff_fderiv_amendedPotential_eq_zero {Ω : Set (Fin n → ℝ)} (L : ℝ)
    {q₀ : Fin n → ℝ} {ω : ℝ} (hI : DifferentiableAt ℝ Λ.rotInertia q₀)
    (hU : DifferentiableAt ℝ Λ.potential q₀) (hI0 : Λ.rotInertia q₀ ≠ 0) :
    Λ.IsRelativeEquilibrium Ω L q₀ ω ↔
      q₀ ∈ Ω ∧ ω = L / Λ.rotInertia q₀ ∧ fderiv ℝ (Λ.amendedPotential L) q₀ = 0 := by
  rw [Λ.isRelativeEquilibrium_iff_deriv_amendedPotential_eq_zero L hI hU hI0]
  have hdf := (Λ.hasFDerivAt_amendedPotential L hI hU hI0).differentiableAt
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp_rw [fun i ↦ (hasDerivAt_comp_update hdf.hasFDerivAt i).deriv]
  exact ⟨fun hall ↦ by ext v; rw [← sum_smul_pi_single v, map_sum]; simp [hall],
    fun h0 i ↦ by simp [h0]⟩
/-- Smale's strict minimum lift from `amendedPotential L` to `reducedEnergy L`. -/
theorem isStrictLocalMinOn_reducedEnergy_of_amendedPotential {Ω : Set (Fin n → ℝ)} {L : ℝ}
    {q₀ : Fin n → ℝ} (hmin : Optimization.IsStrictLocalMinOn (Λ.amendedPotential L) Ω q₀)
    (hkin : ∀ q ∈ Ω, ∀ dq : Fin n → ℝ, dq ≠ 0 → 0 < Λ.reducedKinetic q dq) :
    Optimization.IsStrictLocalMinOn
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ Λ.reducedEnergy L p.1 p.2) (Ω ×ˢ Set.univ) (q₀, 0) := by
  have hpair := (Optimization.isStrictLocalMinOn_iff _ _ _).1 hmin
  refine (Optimization.isStrictLocalMinOn_iff _ _ _).2 ⟨⟨hpair.1, trivial⟩, ?_⟩
  filter_upwards [continuousAt_fst.eventually hpair.2] with p hp hpΩ hpne
  rw [reducedEnergy_zero, reducedEnergy_def]; by_cases hp2 : p.2 = 0
  · rw [hp2, reducedKinetic_zero, zero_add]; exact hp hpΩ.1 fun h1 ↦ hpne (Prod.ext h1 hp2)
  · have hpos := hkin p.1 hpΩ.1 p.2 hp2
    by_cases hp1 : p.1 = q₀
    · rw [hp1] at hpos ⊢; linarith
    · linarith [hp hpΩ.1 hp1]
/-- Continuity of `reducedEnergy L` on `Ω ×ˢ Set.univ` from continuity of the Lagrangian fields. -/
theorem continuousOn_reducedEnergy {Ω : Set (Fin n → ℝ)} (L : ℝ)
    (hM : ContinuousOn Λ.massMat Ω) (hb : ContinuousOn Λ.gyroVec Ω)
    (hI : ContinuousOn Λ.rotInertia Ω) (hU : ContinuousOn Λ.potential Ω)
    (hI0 : ∀ q ∈ Ω, Λ.rotInertia q ≠ 0) :
    ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ Λ.reducedEnergy L p.1 p.2)
      (Ω ×ˢ Set.univ) := by
  have hfst : MapsTo Prod.fst (Ω ×ˢ (Set.univ : Set (Fin n → ℝ))) Ω := fun _ hp ↦ hp.1
  have hMp := hM.comp continuousOn_fst hfst; have hbp := hb.comp continuousOn_fst hfst
  have hIp := hI.comp continuousOn_fst hfst; have hUp := hU.comp continuousOn_fst hfst
  have h2I : ∀ p ∈ Ω ×ˢ (Set.univ : Set (Fin n → ℝ)), 2 * Λ.rotInertia p.1 ≠ 0 :=
    fun p hp ↦ mul_ne_zero two_ne_zero (hI0 p.1 hp.1)
  have hsum : ∀ {f : Fin n → ((Fin n → ℝ) × (Fin n → ℝ)) → ℝ},
      (∀ i, ContinuousOn (f i) (Ω ×ˢ Set.univ)) →
      ContinuousOn (fun p ↦ ∑ i : Fin n, f i p) (Ω ×ˢ Set.univ) := fun {f} hf ↦ by
    have : ∀ s : Finset (Fin n), ContinuousOn (fun p ↦ ∑ i ∈ s, f i p) (Ω ×ˢ Set.univ) := fun s ↦
      Finset.induction_on s (by simpa using continuousOn_const) fun a s ha ih ↦ by
        simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
    exact this Finset.univ
  have hquad : ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.2 ⬝ᵥ (Λ.massMat p.1 *ᵥ p.2))
      (Ω ×ˢ Set.univ) := hsum fun i ↦ (continuousOn_pi.1 continuousOn_snd i).mul
    (hsum fun j ↦ (continuousOn_pi.1 (continuousOn_pi.1 hMp i) j).mul
      (continuousOn_pi.1 continuousOn_snd j))
  have hdot : ContinuousOn (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ Λ.gyroVec p.1 ⬝ᵥ p.2)
      (Ω ×ˢ Set.univ) :=
    hsum fun i ↦ (continuousOn_pi.1 hbp i).mul (continuousOn_pi.1 continuousOn_snd i)
  exact ((continuousOn_const.mul hquad).sub ((hdot.pow 2).div (continuousOn_const.mul hIp)
    h2I)).add ((continuousOn_const.div (continuousOn_const.mul hIp) h2I).add hUp)
end CyclicLagrangian

/-! ### 3. Dirichlet–Lagrange Lyapunov Stability Theorem -/

/-- Dirichlet–Lagrange Lyapunov stability theorem on a finite-dimensional real normed space: if `H`
is continuous on an open set `S` and has a strict local minimum at `x₀`, then trajectories in `S` on
preconnected time sets along which `H` is nonincreasing stay arbitrarily close to `x₀`. -/
theorem dirichlet_lagrange_stability {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (hS : IsOpen S) {H : E → ℝ} (hH : ContinuousOn H S)
    {x₀ : E} (hmin : Optimization.IsStrictLocalMinOn H S x₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, Metric.ball x₀ δ ⊆ S ∧
      ∀ (J : Set ℝ), IsPreconnected J → ∀ t₀ ∈ J, ∀ γ : ℝ → E,
        ContinuousOn γ J → γ '' J ⊆ S → (∀ t ∈ J, H (γ t) ≤ H (γ t₀)) →
        ‖γ t₀ - x₀‖ < δ → ∀ t ∈ J, ‖γ t - x₀‖ < ε := by
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hS x₀ hmin.mem
  obtain ⟨r₂, hr₂, hstrict⟩ :=
    Metric.eventually_nhds_iff.1 ((Optimization.isStrictLocalMinOn_iff H S x₀).1 hmin).2
  let r : ℝ := min (ε / 2) (min (r₁ / 2) (r₂ / 2))
  have hr : 0 < r := lt_min (half_pos hε) (lt_min (half_pos hr₁) (half_pos hr₂))
  have hr_ε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hr_r₁ : r < r₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₁)
  have hr_r₂ : r < r₂ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₂)
  have hcb_S : Metric.closedBall x₀ r ⊆ S := (Metric.closedBall_subset_ball hr_r₁).trans hball₁
  rcases subsingleton_or_nontrivial E with _ | _
  · exact ⟨r, hr, Metric.ball_subset_closedBall.trans hcb_S, fun _ _ _ _ γ _ _ _ _ t _ ↦ by
      rw [Subsingleton.elim (γ t) x₀, sub_self, norm_zero]; exact hε⟩
  · have hsp_sub : Metric.sphere x₀ r ⊆ S := Metric.sphere_subset_closedBall.trans hcb_S
    obtain ⟨yMin, hyMin_sp, hyMin_le⟩ :=
      (isCompact_sphere x₀ r).exists_isMinOn (NormedSpace.sphere_nonempty.2 hr.le) (hH.mono hsp_sub)
    have hyMin_dist : dist yMin x₀ = r := Metric.mem_sphere.1 hyMin_sp
    have hlt_min : H x₀ < H yMin := hstrict (by rw [hyMin_dist]; exact hr_r₂) (hsp_sub hyMin_sp)
      fun h ↦ by simp [h] at hyMin_dist; linarith
    obtain ⟨δ₀, hδ₀, hlt_δ₀⟩ := Metric.eventually_nhds_iff.1
      ((hH.continuousAt (hS.mem_nhds hmin.mem)).eventually (Iio_mem_nhds hlt_min))
    refine ⟨min r δ₀, lt_min hr hδ₀, (Metric.ball_subset_ball (min_le_left r δ₀)).trans
      (Metric.ball_subset_closedBall.trans hcb_S),
      fun J hJ t₀ ht₀ γ hγ_cont _ hH_le hinit t₁ ht₁ ↦ ?_⟩
    by_contra hnot
    obtain ⟨tStar, htStarJ, htStar_eq⟩ := hJ.intermediate_value ht₀ ht₁
      (continuous_norm.comp_continuousOn (hγ_cont.sub continuousOn_const))
      ⟨(hinit.trans_le (min_le_left r δ₀)).le, hr_ε.le.trans (not_lt.1 hnot)⟩
    have h0 : H (γ t₀) < H yMin :=
      hlt_δ₀ (by rw [dist_eq_norm]; exact hinit.trans_le (min_le_right r δ₀))
    have h1 : H yMin ≤ H (γ tStar) :=
      hyMin_le (by rw [Metric.mem_sphere, dist_eq_norm]; exact htStar_eq)
    linarith [hH_le tStar htStarJ]
/-- Combined Smale and Dirichlet–Lagrange energetic stability theorem for constant-`L` trajectories
near a strict local minimum `q₀` of `amendedPotential L`. -/
theorem CyclicLagrangian.smale_energetic_stability {n : ℕ} (Λ : CyclicLagrangian n)
    {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) {L : ℝ} (hM : ContinuousOn Λ.massMat Ω)
    (hb : ContinuousOn Λ.gyroVec Ω) (hI : ContinuousOn Λ.rotInertia Ω)
    (hU : ContinuousOn Λ.potential Ω) (hI0 : ∀ q ∈ Ω, Λ.rotInertia q ≠ 0)
    {q₀ : Fin n → ℝ} (hmin : Optimization.IsStrictLocalMinOn (Λ.amendedPotential L) Ω q₀)
    (hkin : ∀ q ∈ Ω, ∀ dq : Fin n → ℝ, dq ≠ 0 → 0 < Λ.reducedKinetic q dq)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, Metric.ball (q₀, (0 : Fin n → ℝ)) δ ⊆ Ω ×ˢ Set.univ ∧
      ∀ (J : Set ℝ), IsPreconnected J → ∀ t₀ ∈ J,
        ∀ (q dq : ℝ → Fin n → ℝ) (dφ : ℝ → ℝ),
          ContinuousOn q J → ContinuousOn dq J → (∀ t ∈ J, q t ∈ Ω) →
          (∀ t ∈ J, Λ.angularMomentum (q t) (dq t) (dφ t) = L) →
          (∀ t ∈ J, Λ.hamiltonian (q t) (dq t) (dφ t) ≤
            Λ.hamiltonian (q t₀) (dq t₀) (dφ t₀)) →
          ‖(q t₀, dq t₀) - (q₀, 0)‖ < δ → ∀ t ∈ J, ‖(q t, dq t) - (q₀, 0)‖ < ε := by
  obtain ⟨δ, hδ, hball, hstab⟩ := dirichlet_lagrange_stability (hΩ.prod isOpen_univ)
    (Λ.continuousOn_reducedEnergy L hM hb hI hU hI0)
    (Λ.isStrictLocalMinOn_reducedEnergy_of_amendedPotential hmin hkin) hε
  refine ⟨δ, hδ, hball, fun J hJ t₀ ht₀ q dq dφ hq hdq hqΩ hmom hham hinit t ht ↦
    hstab J hJ t₀ ht₀ (fun s ↦ (q s, dq s)) (hq.prodMk hdq)
      (fun _ ⟨s, hs, hr⟩ ↦ hr ▸ ⟨hqΩ s hs, trivial⟩) (fun s hs ↦ ?_) hinit t ht⟩
  linarith [Λ.hamiltonian_eq_reducedEnergy (hI0 (q s) (hqΩ s hs)) (hmom s hs),
    Λ.hamiltonian_eq_reducedEnergy (hI0 (q t₀) (hqΩ t₀ ht₀)) (hmom t₀ ht₀), hham s hs]

/-! ### 4. Second-Derivative Hessian Tests & Sylvester Criteria -/

/-- Unconstrained second-derivative strict local minimum test on a finite-dimensional real normed
space. -/
theorem isStrictLocalMinOn_of_fderiv_fderiv_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : E → ℝ} {Ω : Set E} {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (hV : ContDiffAt ℝ 2 V x₀) (hcrit : fderiv ℝ V x₀ = 0)
    (hpos : ∀ p : E, p ≠ 0 → 0 < fderiv ℝ (fderiv ℝ V) x₀ p p) :
    Optimization.IsStrictLocalMinOn V Ω x₀ := by
  let P : Optimization.NonlinearProgram E Empty Empty := ⟨V, Empty.elim, Empty.elim⟩
  have hkkt : P.IsKKTPoint x₀ Empty.elim Empty.elim := (P.isKKTPoint_iff _ _ _).2
    ⟨(P.isFeasible_iff x₀).2 ⟨Empty.rec, Empty.rec⟩, Empty.rec, Empty.rec, by simp [P, hcrit]⟩
  have hssosc : P.HasSSOSC x₀ Empty.elim Empty.elim := (P.hasSSOSC_iff _ _ _).2 fun p _ hpne ↦ by
    have hsub := P.lagrangianSecondDeriv_eq_sub (x := x₀) Empty.elim Empty.elim hV
      Empty.rec Empty.rec
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hsub
    rw [hsub]; exact hpos p hpne
  have huniv := (Optimization.isStrictLocalMinOn_iff _ _ _).1 <| P.isStrictLocalMinOn_of_ssosc hV
    Empty.rec Empty.rec hkkt ((P.hasStrictComplementarity_iff _ _).2 Empty.rec) hssosc
  exact (Optimization.isStrictLocalMinOn_iff _ _ _).2 ⟨hx₀, huniv.2.mono fun _ hy _ hyne ↦
    hy ((P.mem_feasibleSet_iff).2 ((P.isFeasible_iff _).2 ⟨Empty.rec, Empty.rec⟩)) hyne⟩
/-- Positive-definite Euclidean Hessian test for strict local minima on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isStrictLocalMinOn_of_posDef_hessianMatrix {n : ℕ} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω)
    (hV : ContDiffAt ℝ 2 V x₀) (hcrit : fderiv ℝ V x₀ = 0)
    (hpd : (Optimization.hessianMatrix V x₀).PosDef) :
    Optimization.IsStrictLocalMinOn V Ω x₀ :=
  isStrictLocalMinOn_of_fderiv_fderiv_pos hx₀ hV hcrit fun p hp ↦ by
    rw [Optimization.fderiv_fderiv_eq_dotProduct_mulVec]
    exact (Matrix.posDef_iff_dotProduct_mulVec.1 hpd).2 fun h0 ↦ hp (by ext i; exact congr_fun h0 i)
/-- Coordinate Hessian matrix of `V : (Fin n → ℝ) → ℝ` at `q₀` in the standard basis `Pi.single`. -/
noncomputable def coordHessian {n : ℕ} (V : (Fin n → ℝ) → ℝ) (q₀ : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ V) q₀ (Pi.single i 1) (Pi.single j 1)
/-- Unfolding equation for `coordHessian`. -/
theorem coordHessian_def {n : ℕ} (V : (Fin n → ℝ) → ℝ) (q₀ : Fin n → ℝ) :
    coordHessian V q₀ =
      Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ V) q₀ (Pi.single i 1) (Pi.single j 1) := rfl
/-- Entry evaluation of `coordHessian`. -/
@[simp, grind =] theorem coordHessian_apply {n : ℕ} (V : (Fin n → ℝ) → ℝ) (q₀ : Fin n → ℝ)
    (i j : Fin n) :
    coordHessian V q₀ i j = fderiv ℝ (fderiv ℝ V) q₀ (Pi.single i 1) (Pi.single j 1) := rfl
/-- Bilinear evaluation identity `fderiv (fderiv V) q₀ u v = u ⬝ᵥ (coordHessian V q₀ *ᵥ v)`. -/
theorem fderiv_fderiv_pi_eq_dotProduct_mulVec {n : ℕ} (V : (Fin n → ℝ) → ℝ) (q₀ u v : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ V) q₀ u v = u ⬝ᵥ (coordHessian V q₀ *ᵥ v) := by
  conv_lhs => rw [← sum_smul_pi_single u]
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
  simp only [map_smul, smul_apply, smul_eq_mul, dotProduct, mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  conv_lhs => rw [← sum_smul_pi_single v]
  simp [map_sum, map_smul, coordHessian_apply, mul_comm]
/-- Symmetry of `coordHessian V q₀` for `C^2` functions (Schwarz's theorem). -/
theorem coordHessian_isSymm {n : ℕ} {V : (Fin n → ℝ) → ℝ} {q₀ : Fin n → ℝ}
    (hV : ContDiffAt ℝ 2 V q₀) : (coordHessian V q₀).IsSymm := by
  ext i j; exact hV.isSymmSndFDerivAt (by norm_num) (Pi.single j 1) (Pi.single i 1)
/-- Iterated coordinate partial-derivative formula for `coordHessian V q₀ i j`. -/
theorem coordHessian_eq_iterated_partial {n : ℕ} {V : (Fin n → ℝ) → ℝ} {q₀ : Fin n → ℝ}
    (hV : ContDiffAt ℝ 2 V q₀) (i j : Fin n) :
    coordHessian V q₀ i j = deriv (fun s ↦
      deriv (fun u ↦ V (Function.update (Function.update q₀ i s) j u))
        (Function.update q₀ i s j)) (q₀ i) := by
  have heq : (fun s ↦ deriv (fun u ↦ V (Function.update (Function.update q₀ i s) j u))
      (Function.update q₀ i s j)) =ᶠ[𝓝 (q₀ i)]
      fun s ↦ fderiv ℝ V (Function.update q₀ i s) (Pi.single j 1) := by
    filter_upwards [(hasDerivAt_update q₀ i (q₀ i)).continuousAt.eventually
      (Function.update_eq_self i q₀ ▸ ((hV.eventually (by norm_num)).mono fun _ hq ↦
        hq.differentiableAt (by norm_num)))] with s hs
    exact (hasDerivAt_comp_update hs.hasFDerivAt j).deriv
  rw [heq.deriv_eq]
  have hd2 := (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (hasDerivAt_comp_update ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).hasFDerivAt.comp
    q₀ hd2.hasFDerivAt) i).deriv.symm
/-- Diagonal entries of `coordHessian V q₀` equal second univariate coordinate derivatives. -/
theorem coordHessian_diag_eq_deriv_deriv {n : ℕ} {V : (Fin n → ℝ) → ℝ} {q₀ : Fin n → ℝ}
    (hV : ContDiffAt ℝ 2 V q₀) (i : Fin n) :
    coordHessian V q₀ i i = deriv (deriv (fun u ↦ V (Function.update q₀ i u))) (q₀ i) := by
  rw [coordHessian_eq_iterated_partial hV i i]; congr 1; ext s
  simp [Function.update_idem, Function.update_self]
/-- Positive-definite coordinate Hessian test for strict local minima on `Fin n → ℝ`. -/
theorem isStrictLocalMinOn_of_posDef_coordHessian {n : ℕ} {V : (Fin n → ℝ) → ℝ}
    {Ω : Set (Fin n → ℝ)} {q₀ : Fin n → ℝ} (hq₀ : q₀ ∈ Ω) (hV : ContDiffAt ℝ 2 V q₀)
    (hcrit : fderiv ℝ V q₀ = 0) (hpd : (coordHessian V q₀).PosDef) :
    Optimization.IsStrictLocalMinOn V Ω q₀ :=
  isStrictLocalMinOn_of_fderiv_fderiv_pos hq₀ hV hcrit fun p hp ↦ by
    rw [fderiv_fderiv_pi_eq_dotProduct_mulVec]
    exact (Matrix.posDef_iff_dotProduct_mulVec.1 hpd).2 hp
/-- Univariate second-derivative test for strict local minima on `ℝ`. -/
theorem isStrictLocalMinOn_of_deriv_deriv_pos {V : ℝ → ℝ} {Ω : Set ℝ} {r₀ : ℝ} (hr₀ : r₀ ∈ Ω)
    (hV : ContDiffAt ℝ 2 V r₀) (hcrit : deriv V r₀ = 0) (hpos : 0 < deriv (deriv V) r₀) :
    Optimization.IsStrictLocalMinOn V Ω r₀ := by
  let W : (Fin 1 → ℝ) → ℝ := fun q ↦ V (q 0); let q₀ : Fin 1 → ℝ := fun _ ↦ r₀
  have hW : ContDiffAt ℝ 2 W q₀ := hV.comp q₀ (contDiffAt_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0 q₀)
  have hupd0 : (fun u ↦ W (Function.update q₀ 0 u)) = V := by ext u; simp [W]
  have hWcrit : fderiv ℝ W q₀ = 0 := by
    ext v
    have hd0 := (hasDerivAt_comp_update (hW.differentiableAt (by norm_num)).hasFDerivAt 0).deriv
    rw [hupd0, hcrit] at hd0; rw [← sum_smul_pi_single v, map_sum]; simp [← hd0]
  have hWpd : (coordHessian W q₀).PosDef := by
    have hH00 : coordHessian W q₀ 0 0 = deriv (deriv V) r₀ := by
      simpa [q₀, hupd0] using coordHessian_diag_eq_deriv_deriv hW 0
    refine Matrix.posDef_iff_dotProduct_mulVec.2
      ⟨Matrix.isHermitian_iff_isSymm.2 (coordHessian_isSymm hW), fun x hx ↦ ?_⟩
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
    simp only [Fin.sum_univ_one, dotProduct, mulVec, star_trivial, hH00]
    nlinarith [sq_pos_of_ne_zero hx0]
  have hminW := (Optimization.isStrictLocalMinOn_iff _ _ _).1
    (isStrictLocalMinOn_of_posDef_coordHessian (mem_univ q₀) hW hWcrit hWpd)
  exact (Optimization.isStrictLocalMinOn_iff _ _ _).2 ⟨hr₀,
    ((continuous_pi fun _ : Fin 1 ↦ continuous_id).continuousAt.eventually hminW.2).mono
      fun r hr _ hrne ↦ hr trivial fun hq ↦ hrne (congr_fun hq 0)⟩
/-- Sylvester's criterion for symmetric real `2 × 2` matrices. -/
theorem posDef_fin2_iff {H : Matrix (Fin 2) (Fin 2) ℝ} (hSymm : H.IsSymm) :
    H.PosDef ↔ 0 < H 0 0 ∧ 0 < H.det := by
  have hHerm : H.IsHermitian := by rwa [Matrix.isHermitian_iff_isSymm]
  have h10 : H 1 0 = H 0 1 := congr_fun (congr_fun hSymm 0) 1
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hq⟩ ↦ ⟨?_, (Matrix.posDef_iff_dotProduct_mulVec.2 ⟨hHerm, hq⟩).det_pos⟩,
    fun ⟨h00, hdet⟩ ↦ ⟨hHerm, fun x hx ↦ ?_⟩⟩
  · simpa [Fin.sum_univ_two, dotProduct, mulVec] using
      hq (x := ![1, 0]) (by intro hc; have := congr_fun hc 0; norm_num at this)
  · rw [Matrix.det_fin_two, h10] at hdet
    have hcomp : H 0 0 * (star x ⬝ᵥ (H *ᵥ x)) =
        (H 0 0 * x 0 + H 0 1 * x 1) ^ 2 + (H 0 0 * H 1 1 - H 0 1 ^ 2) * x 1 ^ 2 := by
      simp [Fin.sum_univ_two, dotProduct, mulVec, h10]; ring
    refine (mul_pos_iff_of_pos_left h00).1 (hcomp ▸ ?_); by_cases h1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, h1])
      rw [h1]; linarith [sq_pos_of_ne_zero (mul_ne_zero h00.ne' hx0)]
    · nlinarith [mul_pos (by nlinarith : 0 < H 0 0 * H 1 1 - H 0 1 ^ 2) (sq_pos_of_ne_zero h1),
        sq_nonneg (H 0 0 * x 0 + H 0 1 * x 1)]
/-- Positive-definiteness criterion for `1 ⊕ 2` block-diagonal real `3 × 3` matrices. -/
theorem posDef_fin3_blockDiag_iff {H : Matrix (Fin 3) (Fin 3) ℝ}
    (h01 : H 0 1 = 0) (h02 : H 0 2 = 0) (h10 : H 1 0 = 0) (h20 : H 2 0 = 0) :
    H.PosDef ↔ 0 < H 0 0 ∧ (H.submatrix Fin.succ Fin.succ).PosDef := by
  refine ⟨fun hpd ↦ ⟨?_, hpd.submatrix (Fin.succ_injective 2)⟩, fun ⟨h00, hsub⟩ ↦ ?_⟩
  · simpa [Fin.sum_univ_three, dotProduct, mulVec] using
      (Matrix.posDef_iff_dotProduct_mulVec.1 hpd).2 (x := ![1, 0, 0])
        (by intro hc; have := congr_fun hc 0; norm_num at this)
  · obtain ⟨hsubHerm, hsubPos⟩ := Matrix.posDef_iff_dotProduct_mulVec.1 hsub
    have h21 : H 2 1 = H 1 2 :=
      congr_fun (congr_fun (Matrix.isHermitian_iff_isSymm.1 hsubHerm) 0) 1
    refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨Matrix.isHermitian_iff_isSymm.2 (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h02, h10, h20, h21]), fun x hx ↦ ?_⟩
    let y : Fin 2 → ℝ := x ∘ Fin.succ
    have hsplit : star x ⬝ᵥ (H *ᵥ x) =
        H 0 0 * x 0 ^ 2 + star y ⬝ᵥ ((H.submatrix Fin.succ Fin.succ) *ᵥ y) := by
      simp [y, Fin.sum_univ_three, Fin.sum_univ_two, dotProduct, mulVec, h01, h02, h10, h20]; ring
    rw [hsplit]; by_cases hy : y = 0
    · have hy1 : x 1 = 0 := congr_fun hy 0; have hy2 : x 2 = 0 := congr_fun hy 1
      have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hy1, hy2])
      simp [hy, mul_pos h00 (sq_pos_of_ne_zero hx0)]
    · linarith [mul_nonneg h00.le (sq_nonneg (x 0)), hsubPos hy]

/-! ### 5. Central Force Motion is Planar -/

/-- Three-dimensional orbital angular momentum vector `L = r × (M₁ • v)`. -/
def vecAngularMomentum (M₁ : ℝ) (r v : Fin 3 → ℝ) : Fin 3 → ℝ := crossProduct r (M₁ • v)
/-- Unfolding equation for `vecAngularMomentum`. -/
theorem vecAngularMomentum_def (M₁ : ℝ) (r v : Fin 3 → ℝ) :
    vecAngularMomentum M₁ r v = crossProduct r (M₁ • v) := rfl
/-- Position `r` is orthogonal to `vecAngularMomentum M₁ r v`. -/
@[simp, grind =] theorem dotProduct_left_vecAngularMomentum (M₁ : ℝ) (r v : Fin 3 → ℝ) :
    r ⬝ᵥ vecAngularMomentum M₁ r v = 0 := dot_self_cross r (M₁ • v)
/-- Velocity `v` is orthogonal to `vecAngularMomentum M₁ r v`. -/
@[simp, grind =] theorem dotProduct_right_vecAngularMomentum (M₁ : ℝ) (r v : Fin 3 → ℝ) :
    v ⬝ᵥ vecAngularMomentum M₁ r v = 0 := by
  rw [vecAngularMomentum_def, map_smul, dotProduct_smul, dot_cross_self, smul_zero]
private lemma hasDerivAt_crossProduct {r w : ℝ → Fin 3 → ℝ} {dr dw : Fin 3 → ℝ} {t : ℝ}
    (hr : HasDerivAt r dr t) (hw : HasDerivAt w dw t) :
    HasDerivAt (fun s ↦ crossProduct (r s) (w s))
      (crossProduct dr (w t) + crossProduct (r t) dw) t := by
  rw [hasDerivAt_pi_iff] at hr hw ⊢; intro i; fin_cases i <;>
    exact (((hr _).fun_mul (hw _)).fun_sub ((hr _).fun_mul (hw _))).congr_deriv
      (by simp [cross_apply]; ring)
/-- Time derivative of `vecAngularMomentum` equals the net torque `r(t) × F(t)`. -/
theorem hasDerivAt_vecAngularMomentum_eq_torque {M₁ : ℝ} (hM₁ : M₁ ≠ 0)
    {r v F : ℝ → Fin 3 → ℝ} {t : ℝ} (hr : HasDerivAt r (v t) t)
    (hv : HasDerivAt v (M₁⁻¹ • F t) t) :
    HasDerivAt (fun s ↦ vecAngularMomentum M₁ (r s) (v s)) (crossProduct (r t) (F t)) t := by
  have hMv : HasDerivAt (fun s ↦ M₁ • v s) (F t) t := hasDerivAt_pi_iff.2 fun i ↦ by
    simpa [Pi.smul_apply, mul_inv_cancel_left₀ hM₁] using ((hasDerivAt_pi_iff.1 hv) i).const_mul M₁
  exact (hasDerivAt_crossProduct hr hMv).congr_deriv
    (by rw [map_smul, cross_self, smul_zero, zero_add])
/-- Conservation of `vecAngularMomentum` on any convex time interval under a central force. -/
theorem vecAngularMomentum_const_of_central {J : Set ℝ} (hJ : Convex ℝ J) {M₁ : ℝ} (hM₁ : M₁ ≠ 0)
    {r v F : ℝ → Fin 3 → ℝ} (hr : ∀ t ∈ J, HasDerivAt r (v t) t)
    (hv : ∀ t ∈ J, HasDerivAt v (M₁⁻¹ • F t) t)
    (hcent : ∀ t ∈ J, ∃ c : ℝ, F t = c • r t) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    vecAngularMomentum M₁ (r t) (v t) = vecAngularMomentum M₁ (r t₀) (v t₀) := by
  ext i
  refine eq_of_hasDerivAt_zero_on_convex (f := fun s ↦ vecAngularMomentum M₁ (r s) (v s) i) hJ
    (fun s hs ↦ ?_) ht₀ ht
  obtain ⟨c, hF⟩ := hcent s hs
  exact (hasDerivAt_pi_iff.1 ((hasDerivAt_vecAngularMomentum_eq_torque hM₁ (hr s hs)
    (hv s hs)).congr_deriv (by rw [hF, map_smul, cross_self, smul_zero]))) i
/-- Central force motion is planar: `r(t)` and `v(t)` remain orthogonal to the constant initial
angular momentum `vecAngularMomentum M₁ (r t₀) (v t₀)`. -/
theorem central_force_planar {J : Set ℝ} (hJ : Convex ℝ J) {M₁ : ℝ} (hM₁ : M₁ ≠ 0)
    {r v F : ℝ → Fin 3 → ℝ} (hr : ∀ t ∈ J, HasDerivAt r (v t) t)
    (hv : ∀ t ∈ J, HasDerivAt v (M₁⁻¹ • F t) t)
    (hcent : ∀ t ∈ J, ∃ c : ℝ, F t = c • r t) {t₀ t : ℝ} (ht₀ : t₀ ∈ J) (ht : t ∈ J) :
    r t ∈ {x : Fin 3 → ℝ | x ⬝ᵥ vecAngularMomentum M₁ (r t₀) (v t₀) = 0} ∧
      v t ∈ {x : Fin 3 → ℝ | x ⬝ᵥ vecAngularMomentum M₁ (r t₀) (v t₀) = 0} := by
  have hconst := vecAngularMomentum_const_of_central hJ hM₁ hr hv hcent ht₀ ht
  exact ⟨by simpa [hconst] using dotProduct_left_vecAngularMomentum M₁ (r t) (v t),
    by simpa [hconst] using dotProduct_right_vecAngularMomentum M₁ (r t) (v t)⟩

/-! ### 6. Planar Kepler Problem: Equations of Motion, Relative Equilibria & Stability -/

/-- Planar Kepler problem packaged as a `CyclicLagrangian 1` in the radial coordinate `q 0 = r`. -/
noncomputable def keplerCyclicLagrangian (G M₁ M₂ : ℝ) : CyclicLagrangian 1 :=
  ⟨fun _ ↦ Matrix.of fun _ _ ↦ M₁, fun _ ↦ 0, fun q ↦ M₁ * (q 0) ^ 2, fun q ↦ -(G * M₁ * M₂ / q 0)⟩
/-- Planar polar Kepler Lagrangian `(1 / 2) * M₁ * (dr^2 + r^2 * dφ^2) + G * M₁ * M₂ / r`. -/
noncomputable def keplerLagrangian (G M₁ M₂ r dr dφ : ℝ) : ℝ :=
  (1 / 2) * M₁ * (dr ^ 2 + r ^ 2 * dφ ^ 2) + G * M₁ * M₂ / r
/-- Unfolding equation for `keplerLagrangian`. -/
theorem keplerLagrangian_def (G M₁ M₂ r dr dφ : ℝ) :
    keplerLagrangian G M₁ M₂ r dr dφ =
      (1 / 2) * M₁ * (dr ^ 2 + r ^ 2 * dφ ^ 2) + G * M₁ * M₂ / r := rfl
/-- Kepler amended potential `V(r) = L^2 / (2 * M₁ * r^2) - G * M₁ * M₂ / r`. -/
noncomputable def keplerAmendedPotential (G M₁ M₂ L r : ℝ) : ℝ :=
  L ^ 2 / (2 * M₁ * r ^ 2) - G * M₁ * M₂ / r
/-- Unfolding equation for `keplerAmendedPotential`. -/
theorem keplerAmendedPotential_def (G M₁ M₂ L r : ℝ) :
    keplerAmendedPotential G M₁ M₂ L r = L ^ 2 / (2 * M₁ * r ^ 2) - G * M₁ * M₂ / r := rfl
/-- Evaluation of `keplerCyclicLagrangian` as `keplerLagrangian`. -/
@[simp, grind =] theorem keplerCyclicLagrangian_lagrangian (G M₁ M₂ : ℝ) (q dq : Fin 1 → ℝ)
    (dφ : ℝ) : (keplerCyclicLagrangian G M₁ M₂).lagrangian q dq dφ =
      keplerLagrangian G M₁ M₂ (q 0) (dq 0) dφ := by
  simp [keplerCyclicLagrangian, CyclicLagrangian.lagrangian, keplerLagrangian, dotProduct, mulVec]
  ring
/-- Evaluation of `keplerCyclicLagrangian`'s amended potential as `keplerAmendedPotential`. -/
@[simp, grind =] theorem keplerCyclicLagrangian_amendedPotential (G M₁ M₂ L : ℝ) (q : Fin 1 → ℝ) :
    (keplerCyclicLagrangian G M₁ M₂).amendedPotential L q =
      keplerAmendedPotential G M₁ M₂ L (q 0) := by
  simp [keplerCyclicLagrangian, CyclicLagrangian.amendedPotential, keplerAmendedPotential]; ring
/-- Angular momentum of `keplerCyclicLagrangian` equals `M₁ * (q 0)^2 * dφ`. -/
@[simp, grind =] theorem keplerCyclicLagrangian_angularMomentum (G M₁ M₂ : ℝ) (q dq : Fin 1 → ℝ)
    (dφ : ℝ) : (keplerCyclicLagrangian G M₁ M₂).angularMomentum q dq dφ = M₁ * (q 0) ^ 2 * dφ := by
  simp [keplerCyclicLagrangian, CyclicLagrangian.angularMomentum]
/-- Rotation speed of `keplerCyclicLagrangian` equals `L / (M₁ * (q 0)^2)`. -/
@[simp, grind =] theorem keplerCyclicLagrangian_rotationSpeed (G M₁ M₂ L : ℝ) (q dq : Fin 1 → ℝ) :
    (keplerCyclicLagrangian G M₁ M₂).rotationSpeed L q dq = L / (M₁ * (q 0) ^ 2) := by
  simp [keplerCyclicLagrangian, CyclicLagrangian.rotationSpeed]
/-- Radial Euler–Lagrange expression `d/dt (∂L/∂dr) - ∂L/∂r` for `keplerLagrangian`. -/
theorem kepler_eulerLagrange_radial (G M₁ M₂ : ℝ) {r dr ddr dφ : ℝ → ℝ} {t : ℝ}
    (hdr : HasDerivAt dr (ddr t) t) (hr0 : r t ≠ 0) :
    HasDerivAt (fun s ↦ deriv (fun v ↦ keplerLagrangian G M₁ M₂ (r s) v (dφ s)) (dr s))
      (M₁ * ddr t) t ∧
      M₁ * ddr t - deriv (fun q ↦ keplerLagrangian G M₁ M₂ q (dr t) (dφ t)) (r t) =
        M₁ * ddr t - M₁ * r t * (dφ t) ^ 2 + G * M₁ * M₂ / (r t) ^ 2 := by
  have h_dr : ∀ s, deriv (fun v ↦ keplerLagrangian G M₁ M₂ (r s) v (dφ s)) (dr s) = M₁ * dr s :=
    fun s ↦ (((((hasDerivAt_pow 2 (dr s)).add_const ((r s) ^ 2 * (dφ s) ^ 2)).const_mul
      ((1 / 2) * M₁)).add_const (G * M₁ * M₂ / r s)).congr_deriv (by ring)).deriv
  have h_r : HasDerivAt (fun q ↦ keplerLagrangian G M₁ M₂ q (dr t) (dφ t))
      (M₁ * r t * (dφ t) ^ 2 - G * M₁ * M₂ / (r t) ^ 2) (r t) :=
    (((((hasDerivAt_pow 2 (r t)).mul_const ((dφ t) ^ 2)).const_add ((dr t) ^ 2)).const_mul
      ((1 / 2) * M₁)).fun_add (((hasDerivAt_inv hr0).const_mul (G * M₁ * M₂)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm))).congr_deriv (by ring)
  exact ⟨by simp_rw [h_dr]; exact hdr.const_mul M₁, by rw [h_r.deriv]; ring⟩
/-- First derivative of `keplerAmendedPotential` for `r ≠ 0` and `M₁ ≠ 0`. -/
theorem hasDerivAt_keplerAmendedPotential (G M₁ M₂ L : ℝ) {r : ℝ} (hr : r ≠ 0) (hM₁ : M₁ ≠ 0) :
    HasDerivAt (keplerAmendedPotential G M₁ M₂ L)
      (-L ^ 2 / (M₁ * r ^ 3) + G * M₁ * M₂ / r ^ 2) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ L ^ 2 / (2 * M₁ * s ^ 2)) (-L ^ 2 / (M₁ * r ^ 3)) r :=
    ((((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul
      (L ^ 2 / (2 * M₁))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv (by field_simp [hr, hM₁]; ring)
  exact (h1.fun_sub (((hasDerivAt_inv hr).const_mul (G * M₁ * M₂)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm))).congr_deriv (by ring)
/-- Derivative formula for `keplerAmendedPotential` at `r ≠ 0`, `M₁ ≠ 0`. -/
theorem deriv_keplerAmendedPotential (G M₁ M₂ L : ℝ) {r : ℝ} (hr : r ≠ 0) (hM₁ : M₁ ≠ 0) :
    deriv (keplerAmendedPotential G M₁ M₂ L) r = -L ^ 2 / (M₁ * r ^ 3) + G * M₁ * M₂ / r ^ 2 :=
  (hasDerivAt_keplerAmendedPotential G M₁ M₂ L hr hM₁).deriv
/-- Repaired Kepler reduced radial equation of motion on `M₁ * r^2 * dφ = L`. -/
theorem kepler_reduced_radial_accel {G M₁ M₂ L r ddr dφ : ℝ} (hr : 0 < r) (hM₁ : 0 < M₁)
    (hL : M₁ * r ^ 2 * dφ = L) :
    (M₁ * ddr - M₁ * r * dφ ^ 2 + G * M₁ * M₂ / r ^ 2 = 0 ↔
      ddr = -deriv (keplerAmendedPotential G M₁ M₂ L) r / M₁) ∧
      -deriv (keplerAmendedPotential G M₁ M₂ L) r / M₁ =
        L ^ 2 / (M₁ ^ 2 * r ^ 3) - G * M₂ / r ^ 2 := by
  have hdφ : dφ = L / (M₁ * r ^ 2) :=
    (eq_div_iff (mul_ne_zero hM₁.ne' (pow_ne_zero 2 hr.ne'))).2 (by linarith)
  rw [deriv_keplerAmendedPotential G M₁ M₂ L hr.ne' hM₁.ne']
  have hrhs : -(-L ^ 2 / (M₁ * r ^ 3) + G * M₁ * M₂ / r ^ 2) / M₁ =
      L ^ 2 / (M₁ ^ 2 * r ^ 3) - G * M₂ / r ^ 2 := by field_simp [hr.ne', hM₁.ne']; ring
  refine ⟨?_, hrhs⟩; rw [hrhs, hdφ]
  refine ⟨fun h ↦ mul_left_cancel₀ hM₁.ne' ?_,
    fun h ↦ by rw [h]; field_simp [hr.ne', hM₁.ne']; ring⟩
  have : M₁ * r * (L / (M₁ * r ^ 2)) ^ 2 - G * M₁ * M₂ / r ^ 2 =
      M₁ * (L ^ 2 / (M₁ ^ 2 * r ^ 3) - G * M₂ / r ^ 2) := by field_simp [hr.ne', hM₁.ne']
  linarith
/-- True Kepler relative equilibrium radius `r_RE = L^2 / (G * M₁^2 * M₂)`. -/
noncomputable def keplerEquilibriumRadius (G M₁ M₂ L : ℝ) : ℝ := L ^ 2 / (G * M₁ ^ 2 * M₂)
/-- Unfolding equation for `keplerEquilibriumRadius`. -/
theorem keplerEquilibriumRadius_def (G M₁ M₂ L : ℝ) :
    keplerEquilibriumRadius G M₁ M₂ L = L ^ 2 / (G * M₁ ^ 2 * M₂) := rfl
/-- True Kepler relative equilibrium orbital speed `ω_RE = G^2 * M₁^3 * M₂^2 / L^3`. -/
noncomputable def keplerEquilibriumSpeed (G M₁ M₂ L : ℝ) : ℝ := G ^ 2 * M₁ ^ 3 * M₂ ^ 2 / L ^ 3
/-- Unfolding equation for `keplerEquilibriumSpeed`. -/
theorem keplerEquilibriumSpeed_def (G M₁ M₂ L : ℝ) :
    keplerEquilibriumSpeed G M₁ M₂ L = G ^ 2 * M₁ ^ 3 * M₂ ^ 2 / L ^ 3 := rfl
/-- Unique critical point of `keplerAmendedPotential` on `(0, ∞)`: `V'(r) = 0 ↔ r = r_RE`. -/
theorem deriv_keplerAmendedPotential_eq_zero_iff {G M₁ M₂ L r : ℝ} (hG : 0 < G) (hM₁ : 0 < M₁)
    (hM₂ : 0 < M₂) (hr : 0 < r) :
    deriv (keplerAmendedPotential G M₁ M₂ L) r = 0 ↔ r = keplerEquilibriumRadius G M₁ M₂ L := by
  rw [deriv_keplerAmendedPotential G M₁ M₂ L hr.ne' hM₁.ne', keplerEquilibriumRadius_def]
  refine ⟨fun h ↦ (eq_div_iff (by positivity)).2 ?_, fun h ↦ by
    rw [h]; field_simp [hG.ne', hM₁.ne', hM₂.ne', hr.ne']; ring⟩
  have : G * M₁ ^ 2 * M₂ * r - L ^ 2 =
      (-L ^ 2 / (M₁ * r ^ 3) + G * M₁ * M₂ / r ^ 2) * (M₁ * r ^ 3) := by
    field_simp [hr.ne', hM₁.ne']; ring
  linarith [show (-L ^ 2 / (M₁ * r ^ 3) + G * M₁ * M₂ / r ^ 2) * (M₁ * r ^ 3) = 0 by rw [h]; ring]
/-- Bijection between `L ∈ (0, ∞)` and `r ∈ (0, ∞)` via `keplerEquilibriumRadius`. -/
theorem bijOn_keplerEquilibriumRadius {G M₁ M₂ : ℝ} (hG : 0 < G) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    Set.BijOn (keplerEquilibriumRadius G M₁ M₂) (Set.Ioi 0) (Set.Ioi 0) := by
  have hc : 0 < G * M₁ ^ 2 * M₂ := by positivity
  refine ⟨fun _ hL ↦ by rw [mem_Ioi, keplerEquilibriumRadius_def]; have := mem_Ioi.1 hL; positivity,
    fun _ hL₁ _ hL₂ heq ↦ by
      simp only [keplerEquilibriumRadius_def, div_left_inj₀ hc.ne'] at heq
      nlinarith [mem_Ioi.1 hL₁, mem_Ioi.1 hL₂],
    fun r hr ↦ ⟨Real.sqrt (G * M₁ ^ 2 * M₂ * r), Real.sqrt_pos.2 (mul_pos hc hr), by
      rw [keplerEquilibriumRadius_def, Real.sq_sqrt (mul_pos hc hr).le,
        mul_div_cancel_left₀ _ hc.ne']⟩⟩
/-- Kepler third-law speed identities `ω_RE = L / (M₁ * r_RE^2) = √(G * M₂ / r_RE^3)`. -/
theorem keplerEquilibriumSpeed_eq_rotation_and_sqrt {G M₁ M₂ L : ℝ} (hG : 0 < G) (hM₁ : 0 < M₁)
    (hM₂ : 0 < M₂) (hL : 0 < L) :
    let r := keplerEquilibriumRadius G M₁ M₂ L
    keplerEquilibriumSpeed G M₁ M₂ L = L / (M₁ * r ^ 2) ∧
      keplerEquilibriumSpeed G M₁ M₂ L = Real.sqrt (G * M₂ / r ^ 3) := by
  intro r
  have hsq : G * M₂ / r ^ 3 = (keplerEquilibriumSpeed G M₁ M₂ L) ^ 2 := by
    dsimp [r]; rw [keplerEquilibriumRadius_def, keplerEquilibriumSpeed_def]
    field_simp [hG.ne', hM₁.ne', hM₂.ne', hL.ne']
  refine ⟨?_, by rw [hsq, Real.sqrt_sq (by rw [keplerEquilibriumSpeed_def]; positivity)]⟩
  dsimp [r]; rw [keplerEquilibriumRadius_def, keplerEquilibriumSpeed_def]
  field_simp [hG.ne', hM₁.ne', hM₂.ne', hL.ne']
/-- Second derivative of `keplerAmendedPotential` at any `r ≠ 0` (`M₁ ≠ 0`). -/
theorem deriv_deriv_keplerAmendedPotential (G M₁ M₂ L : ℝ) {r : ℝ} (hr : r ≠ 0) (hM₁ : M₁ ≠ 0) :
    deriv (deriv (keplerAmendedPotential G M₁ M₂ L)) r =
      3 * L ^ 2 / (M₁ * r ^ 4) - 2 * G * M₁ * M₂ / r ^ 3 := by
  have heq : deriv (keplerAmendedPotential G M₁ M₂ L) =ᶠ[𝓝 r]
      fun s ↦ -L ^ 2 / (M₁ * s ^ 3) + G * M₁ * M₂ / s ^ 2 :=
    (eventually_ne_nhds hr).mono fun _ hs ↦ deriv_keplerAmendedPotential G M₁ M₂ L hs hM₁
  rw [heq.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ ↦ -L ^ 2 / (M₁ * s ^ 3)) (3 * L ^ 2 / (M₁ * r ^ 4)) r :=
    ((((hasDerivAt_pow 3 r).inv (pow_ne_zero 3 hr)).const_mul (-L ^ 2 / M₁)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv (by field_simp [hr, hM₁]; ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ G * M₁ * M₂ / s ^ 2) (-2 * G * M₁ * M₂ / r ^ 3) r :=
    ((((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul (G * M₁ * M₂)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp; ring)).congr_deriv (by field_simp [hr]; ring)
  exact ((h1.fun_add h2).congr_deriv (by ring)).deriv
/-- Repaired second derivative of `keplerAmendedPotential` at `keplerEquilibriumRadius`:
`V''(r_RE) = G^4 * M₁^7 * M₂^4 / L^6 > 0`. -/
theorem deriv_deriv_keplerAmendedPotential_at_equilibrium {G M₁ M₂ L : ℝ} (hG : 0 < G)
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hL : 0 < L) :
    deriv (deriv (keplerAmendedPotential G M₁ M₂ L)) (keplerEquilibriumRadius G M₁ M₂ L) =
      G ^ 4 * M₁ ^ 7 * M₂ ^ 4 / L ^ 6 ∧
    0 < deriv (deriv (keplerAmendedPotential G M₁ M₂ L)) (keplerEquilibriumRadius G M₁ M₂ L) := by
  have hr : 0 < keplerEquilibriumRadius G M₁ M₂ L := by rw [keplerEquilibriumRadius_def]; positivity
  have hval : deriv (deriv (keplerAmendedPotential G M₁ M₂ L))
      (keplerEquilibriumRadius G M₁ M₂ L) = G ^ 4 * M₁ ^ 7 * M₂ ^ 4 / L ^ 6 := by
    rw [deriv_deriv_keplerAmendedPotential G M₁ M₂ L hr.ne' hM₁.ne', keplerEquilibriumRadius_def]
    field_simp [hG.ne', hM₁.ne', hM₂.ne', hL.ne']; ring
  exact ⟨hval, by rw [hval]; positivity⟩
/-- The circular orbit radius `keplerEquilibriumRadius G M₁ M₂ L` is a strict local minimizer of
`keplerAmendedPotential G M₁ M₂ L` on `(0, ∞)`. -/
theorem isStrictLocalMinOn_keplerAmendedPotential {G M₁ M₂ L : ℝ} (hG : 0 < G) (hM₁ : 0 < M₁)
    (hM₂ : 0 < M₂) (hL : 0 < L) :
    Optimization.IsStrictLocalMinOn (keplerAmendedPotential G M₁ M₂ L) (Set.Ioi 0)
      (keplerEquilibriumRadius G M₁ M₂ L) := by
  have hr : 0 < keplerEquilibriumRadius G M₁ M₂ L := by rw [keplerEquilibriumRadius_def]; positivity
  have h1 : ContDiffAt ℝ 2 (fun s : ℝ ↦ L ^ 2 / (2 * M₁ * s ^ 2))
      (keplerEquilibriumRadius G M₁ M₂ L) :=
    contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_id.pow 2)) (by positivity)
  have h2 : ContDiffAt ℝ 2 (fun s : ℝ ↦ G * M₁ * M₂ / s) (keplerEquilibriumRadius G M₁ M₂ L) :=
    contDiffAt_const.div contDiffAt_id hr.ne'
  exact isStrictLocalMinOn_of_deriv_deriv_pos hr (h1.sub h2)
    ((deriv_keplerAmendedPotential_eq_zero_iff hG hM₁ hM₂ hr).2 rfl)
    (deriv_deriv_keplerAmendedPotential_at_equilibrium hG hM₁ hM₂ hL).2
/-- Energetic (Lyapunov) stability of Kepler circular relative equilibria via Smale reduction and
Dirichlet–Lagrange stability. -/
theorem kepler_energetic_stability {G M₁ M₂ L : ℝ} (hG : 0 < G) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hL : 0 < L) {ε : ℝ} (hε : 0 < ε) :
    let r₀ := keplerEquilibriumRadius G M₁ M₂ L
    ∃ δ > 0, ∀ (J : Set ℝ), IsPreconnected J → ∀ t₀ ∈ J,
      ∀ r dr dφ : ℝ → ℝ, ContinuousOn r J → ContinuousOn dr J → (∀ t ∈ J, 0 < r t) →
        (∀ t ∈ J, M₁ * (r t) ^ 2 * dφ t = L) →
        (∀ t ∈ J, (1 / 2) * M₁ * ((dr t) ^ 2 + (r t) ^ 2 * (dφ t) ^ 2) - G * M₁ * M₂ / r t ≤
          (1 / 2) * M₁ * ((dr t₀) ^ 2 + (r t₀) ^ 2 * (dφ t₀) ^ 2) - G * M₁ * M₂ / r t₀) →
        ‖(r t₀, dr t₀) - (r₀, 0)‖ < δ → ∀ t ∈ J, ‖(r t, dr t) - (r₀, 0)‖ < ε := by
  intro r₀; let Ω : Set (Fin 1 → ℝ) := {q | 0 < q 0}
  obtain ⟨rBall, hrBall, hStrictBall⟩ := Metric.eventually_nhds_iff.1
    ((Optimization.isStrictLocalMinOn_iff _ _ _).1
      (isStrictLocalMinOn_keplerAmendedPotential hG hM₁ hM₂ hL)).2
  have hminΛ : Optimization.IsStrictLocalMinOn
      ((keplerCyclicLagrangian G M₁ M₂).amendedPotential L) Ω (fun _ ↦ r₀) := by
    refine (Optimization.isStrictLocalMinOn_iff _ _ _).2
      ⟨by dsimp [Ω, r₀, keplerEquilibriumRadius]; positivity,
        Metric.eventually_nhds_iff.2 ⟨rBall, hrBall, fun q hq hqΩ hqne ↦ ?_⟩⟩
    have hdist : dist (q 0) r₀ < rBall := by
      rw [dist_eq_norm] at hq ⊢; exact (norm_le_pi_norm (q - fun _ ↦ r₀) 0).trans_lt hq
    simpa [r₀] using hStrictBall hdist hqΩ fun h0 ↦ hqne (by ext i; fin_cases i; exact h0)
  have hkin : ∀ q ∈ Ω, ∀ dq : Fin 1 → ℝ, dq ≠ 0 →
      0 < (keplerCyclicLagrangian G M₁ M₂).reducedKinetic q dq := fun q _ dq hdq ↦ by
    have hdq0 : dq 0 ≠ 0 := fun h0 ↦ hdq (by ext i; fin_cases i; exact h0)
    have : (keplerCyclicLagrangian G M₁ M₂).reducedKinetic q dq = (1 / 2) * M₁ * (dq 0) ^ 2 := by
      simp [keplerCyclicLagrangian, CyclicLagrangian.reducedKinetic, dotProduct, mulVec]; ring
    rw [this]; positivity
  obtain ⟨δ, hδ, _, hstab⟩ := (keplerCyclicLagrangian G M₁ M₂).smale_energetic_stability
    (isOpen_lt continuous_const (continuous_apply 0)) continuousOn_const continuousOn_const
    (continuousOn_const.mul ((continuousOn_pi.1 continuousOn_id 0).pow 2))
    ((continuousOn_const.div (continuousOn_pi.1 continuousOn_id 0) fun _ hq ↦ ne_of_gt hq).neg)
    (fun _ hq ↦ mul_ne_zero hM₁.ne' (pow_ne_zero 2 (ne_of_gt hq))) hminΛ hkin hε
  refine ⟨δ, hδ, fun J hJ t₀ ht₀ r dr dφ hr hdr hrpos hmom hham hinit t ht ↦ ?_⟩
  have hnorm : ∀ s, ‖((fun _ : Fin 1 ↦ r s), (fun _ : Fin 1 ↦ dr s)) -
      ((fun _ : Fin 1 ↦ r₀), (0 : Fin 1 → ℝ))‖ = ‖(r s, dr s) - (r₀, 0)‖ :=
    fun s ↦ by simp [Prod.norm_def, Pi.sub_def]
  rw [← hnorm t]
  refine hstab J hJ t₀ ht₀ (fun s _ ↦ r s) (fun s _ ↦ dr s) dφ
    (continuousOn_pi.2 fun _ ↦ hr) (continuousOn_pi.2 fun _ ↦ hdr) hrpos
    (fun s hs ↦ by simpa using hmom s hs) (fun s hs ↦ ?_) (by rwa [hnorm t₀]) t ht
  have heq : ∀ u, (keplerCyclicLagrangian G M₁ M₂).hamiltonian (fun _ ↦ r u) (fun _ ↦ dr u) (dφ u) =
      (1 / 2) * M₁ * ((dr u) ^ 2 + (r u) ^ 2 * (dφ u) ^ 2) - G * M₁ * M₂ / r u := fun u ↦ by
    simp [keplerCyclicLagrangian, CyclicLagrangian.hamiltonian, dotProduct, mulVec]; ring
  rw [heq s, heq t₀]; exact hham s hs
/-- Concrete counterexample on genuine positive parameters `(G, M₁, M₂, L) = (1, 1, 2, 1)` showing
that the source text's printed radius `L^2 / (G * M₁ * M₂^2) = 1 / 4` satisfies `V'(1 / 4) = -32`
and that the printed speed and curvature formulas differ from the true values when `M₁ ≠ M₂`. -/
theorem kepler_paper_formula_counterexample :
    deriv (keplerAmendedPotential 1 1 2 1) ((1 : ℝ) ^ 2 / (1 * 1 * 2 ^ 2)) = -32 ∧
      deriv (keplerAmendedPotential 1 1 2 1) ((1 : ℝ) ^ 2 / (1 * 1 * 2 ^ 2)) ≠ 0 ∧
      keplerEquilibriumRadius 1 1 2 1 ≠ (1 : ℝ) ^ 2 / (1 * 1 * 2 ^ 2) ∧
      keplerEquilibriumSpeed 1 1 2 1 ≠ (1 : ℝ) * 1 * 2 / 1 ∧
      deriv (deriv (keplerAmendedPotential 1 1 2 1)) (keplerEquilibriumRadius 1 1 2 1) ≠
        (1 : ℝ) ^ 4 * 2 ^ 7 * 1 ^ 4 / 1 ^ 6 := by
  have hd : deriv (keplerAmendedPotential 1 1 2 1) ((1 : ℝ) ^ 2 / (1 * 1 * 2 ^ 2)) = -32 := by
    rw [deriv_keplerAmendedPotential 1 1 2 1 (by norm_num) (by norm_num)]; norm_num
  have hd2 := (deriv_deriv_keplerAmendedPotential_at_equilibrium (G := 1) (M₁ := 1) (M₂ := 2)
    (L := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  refine ⟨hd, by rw [hd]; norm_num, by rw [keplerEquilibriumRadius_def]; norm_num,
    by rw [keplerEquilibriumSpeed_def]; norm_num, by rw [hd2]; norm_num⟩

/-! ### 7. Unrestricted Two-Body Problem Reduction to Kepler -/

/-- Reduced mass `M = M₁ * M₂ / (M₁ + M₂)` of a two-body problem. -/
noncomputable def reducedMass (M₁ M₂ : ℝ) : ℝ := M₁ * M₂ / (M₁ + M₂)
/-- Unfolding equation for `reducedMass`. -/
theorem reducedMass_def (M₁ M₂ : ℝ) : reducedMass M₁ M₂ = M₁ * M₂ / (M₁ + M₂) := rfl
/-- Newton's second and third laws `M₁ • a₁ = -F₂₁` and `M₂ • a₂ = F₂₁` reduce the relative
acceleration `a₂ - a₁` to `reducedMass M₁ M₂ • (a₂ - a₁) = F₂₁`. -/
theorem twoBody_reducedMass_accel {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) {a₁ a₂ F₂₁ : ℝ → E} {t : ℝ}
    (h₁ : M₁ • a₁ t = -F₂₁ t) (h₂ : M₂ • a₂ t = F₂₁ t) :
    reducedMass M₁ M₂ • (a₂ t - a₁ t) = F₂₁ t := by
  have ha₁ : a₁ t = -(M₁⁻¹ • F₂₁ t) := by rw [← inv_smul_smul₀ hM₁.ne' (a₁ t), h₁, smul_neg]
  have ha₂ : a₂ t = M₂⁻¹ • F₂₁ t := by rw [← inv_smul_smul₀ hM₂.ne' (a₂ t), h₂]
  have hmul : reducedMass M₁ M₂ * (M₂⁻¹ + M₁⁻¹) = 1 := by
    rw [reducedMass_def]; field_simp [hM₁.ne', hM₂.ne', (add_pos hM₁ hM₂).ne']
  rw [ha₁, ha₂, sub_neg_eq_add, ← add_smul, smul_smul, hmul, one_smul]
/-- Center-of-mass position formulas for `r₁` and `r₂` in terms of `r = r₂ - r₁`. -/
theorem twoBody_centerOfMass_positions {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) {r₁ r₂ : ℝ → E} {t : ℝ}
    (hcom : M₁ • r₁ t + M₂ • r₂ t = 0) :
    r₁ t = -(M₂ / (M₁ + M₂)) • (r₂ t - r₁ t) ∧ r₂ t = (M₁ / (M₁ + M₂)) • (r₂ t - r₁ t) ∧
      (M₁ / (M₁ + M₂)) • r₁ t + (M₂ / (M₁ + M₂)) • r₂ t = 0 := by
  have hsum : 0 < M₁ + M₂ := add_pos hM₁ hM₂
  have hr₁ : (M₁ + M₂) • r₁ t = -(M₂ • (r₂ t - r₁ t)) := by
    rw [add_smul, smul_sub, ← zero_sub, ← hcom]; abel
  have hr₂ : (M₁ + M₂) • r₂ t = M₁ • (r₂ t - r₁ t) := by
    rw [add_smul, smul_sub, ← zero_add (M₁ • r₂ t - M₁ • r₁ t), ← hcom]; abel
  refine ⟨?_, ?_, ?_⟩
  · calc r₁ t = (M₁ + M₂)⁻¹ • ((M₁ + M₂) • r₁ t) := (inv_smul_smul₀ hsum.ne' (r₁ t)).symm
      _ = -(M₂ / (M₁ + M₂)) • (r₂ t - r₁ t) := by
        rw [hr₁, smul_neg, smul_smul, neg_smul]; congr 2; ring
  · calc r₂ t = (M₁ + M₂)⁻¹ • ((M₁ + M₂) • r₂ t) := (inv_smul_smul₀ hsum.ne' (r₂ t)).symm
      _ = (M₁ / (M₁ + M₂)) • (r₂ t - r₁ t) := by rw [hr₂, smul_smul]; congr 1; ring
  · have hc : (M₁ + M₂)⁻¹ • (M₁ • r₁ t + M₂ • r₂ t) = 0 := by rw [hcom, smul_zero]
    rw [smul_add, smul_smul, smul_smul] at hc; simpa [div_eq_inv_mul, mul_comm] using hc

end Papers.arxiv_2307_01935
