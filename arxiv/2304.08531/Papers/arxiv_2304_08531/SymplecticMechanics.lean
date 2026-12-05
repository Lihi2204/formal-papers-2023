module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Trevyn Larson, Sarah Jones,
   Ray W. Simmonds, András Gyenis, Andrew Lucas, "Symplectic geometry and circuit quantization",
   arXiv:2304.08531 (v1), https://arxiv.org/abs/2304.08531, DOI:
   https://doi.org/10.1103/PRXQuantum.5.020309. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.SymplecticTransport
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classical Symplectic Mechanics and Incidence-Matrix Circuit Lagrangians

This module formalizes the classical Hamiltonian and Lagrangian foundations of non-dissipative
superconducting circuits from Osborne, Larson, Jones, Simmonds, Gyenis, and Lucas
(`arXiv:2304.08531v1`), proved under standard Lean axioms.

## Main declarations

* Circuit element energies and constitutive relations:
  `Papers.«arxiv-2304.08531».linearCapEnergy`,
  `Papers.«arxiv-2304.08531».hasDerivAt_linearCapEnergy`,
  `Papers.«arxiv-2304.08531».qpsEnergy`,
  `Papers.«arxiv-2304.08531».hasDerivAt_qpsEnergy`,
  `Papers.«arxiv-2304.08531».linearIndEnergy`,
  `Papers.«arxiv-2304.08531».hasDerivAt_linearIndEnergy`,
  `Papers.«arxiv-2304.08531».jjEnergy`,
  `Papers.«arxiv-2304.08531».hasDerivAt_jjEnergy`.
* Non-canonical first-order Hamiltonian mechanics and symplectic forms:
  `Papers.«arxiv-2304.08531».firstOrderLagrangian`,
  `Papers.«arxiv-2304.08531».IsEulerLagrangeAt`,
  `Papers.«arxiv-2304.08531».eulerLagrange_firstOrderLagrangian_iff`,
  `Papers.«arxiv-2304.08531».noncanonicalSymplecticMatrix`,
  `Papers.«arxiv-2304.08531».noncanonicalSymplecticForm`,
  `Papers.«arxiv-2304.08531».noncanonicalSymplecticForm_eq_transpose_matrix`,
  `Papers.«arxiv-2304.08531».noncanonicalSymplecticMatrix_poisson_sign_erratum`,
  `Papers.«arxiv-2304.08531».hamiltonianVectorField_noncanonicalSymplecticForm`,
  `Papers.«arxiv-2304.08531».poissonBracket_noncanonicalSymplecticForm`,
  `Papers.«arxiv-2304.08531».hasDerivAt_along_noncanonicalHamiltonian`,
  `Papers.«arxiv-2304.08531».poissonBracket_coord_noncanonical`,
  `Papers.«arxiv-2304.08531».isSymplectomorphism_canonicalTransform`.
* General incidence-matrix circuit Lagrangians, null-vector constraints, and nodal-flux reduction:
  `Papers.«arxiv-2304.08531».totalCircuitEnergy`,
  `Papers.«arxiv-2304.08531».circuitLagrangian`,
  `Papers.«arxiv-2304.08531».circuitEulerLagrange_iff`,
  `Papers.«arxiv-2304.08531».left_null_constraint`,
  `Papers.«arxiv-2304.08531».right_null_constraint`,
  `Papers.«arxiv-2304.08531».capacitanceMatrix`,
  `Papers.«arxiv-2304.08531».isSymm_capacitanceMatrix`,
  `Papers.«arxiv-2304.08531».posSemidef_capacitanceMatrix`,
  `Papers.«arxiv-2304.08531».nodalFluxLagrangian_of_linearCap`.

## Source correspondence

* Section 2.1, Eqs. (2.3)–(2.7): `linearCapEnergy`, `qpsEnergy`, `linearIndEnergy`, `jjEnergy`,
  and their derivative formulas.
* Section 2.2, Eqs. (2.12)–(2.19): `totalCircuitEnergy`, `circuitLagrangian`, and
  `circuitEulerLagrange_iff`.
* Section 2.3 (`\label{sec:geom}`), Eqs. (2.20)–(2.31): `firstOrderLagrangian`,
  `eulerLagrange_firstOrderLagrangian_iff`, `noncanonicalSymplecticMatrix`,
  `noncanonicalSymplecticForm`, `hamiltonianVectorField_noncanonicalSymplecticForm`,
  `poissonBracket_noncanonicalSymplecticForm`, `hasDerivAt_along_noncanonicalHamiltonian`,
  `poissonBracket_coord_noncanonical`, and `isSymplectomorphism_canonicalTransform`.
* Section 2.4 (`\label{sec:symplectic_geometry}`), Eqs. (2.32)–(2.37): `left_null_constraint`,
  `right_null_constraint`, and `right_null_indicator_of_island`.
* Section 4.7, Eqs. (4.51)–(4.54): `capacitanceMatrix`, `isSymm_capacitanceMatrix`,
  `posSemidef_capacitanceMatrix`, and `nodalFluxLagrangian_of_linearCap`.
-/

public section

namespace Papers.arxiv_2304_08531

open scoped Matrix

/-! ### Circuit Element Energies and Constitutive Derivatives -/

/-- Electrostatic energy stored in a linear capacitor of capacitance `C` at branch charge `q`. -/
@[expose] noncomputable def linearCapEnergy (C q : ℝ) : ℝ :=
  q ^ 2 / (2 * C)

/-- Defining formula for `linearCapEnergy`. -/
theorem linearCapEnergy_def (C q : ℝ) : linearCapEnergy C q = q ^ 2 / (2 * C) := rfl

/-- Voltage across a linear capacitor as the charge derivative of `linearCapEnergy`. -/
theorem hasDerivAt_linearCapEnergy {C : ℝ} (hC : C ≠ 0) (q : ℝ) :
    HasDerivAt (linearCapEnergy C) (q / C) q := by
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * C)) ((↑(2 : ℕ) * q ^ (2 - 1)) / (2 * C)) q :=
    (hasDerivAt_pow 2 q).div_const (2 * C)
  have hfun : linearCapEnergy C = fun x : ℝ ↦ x ^ 2 / (2 * C) := rfl
  rw [hfun]
  convert hd using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp

/-- Electrostatic energy of a quantum phase slip element with energy scale `E_Q`, electron charge
`e_charge`, and branch charge `q`. -/
@[expose] noncomputable def qpsEnergy (E_Q e_charge q : ℝ) : ℝ :=
  -E_Q * Real.cos (2 * Real.pi * q / (2 * e_charge))

/-- Defining formula for `qpsEnergy`. -/
theorem qpsEnergy_def (E_Q e_charge q : ℝ) :
    qpsEnergy E_Q e_charge q = -E_Q * Real.cos (2 * Real.pi * q / (2 * e_charge)) := rfl

/-- Voltage across a quantum phase slip element as the charge derivative of `qpsEnergy`. -/
theorem hasDerivAt_qpsEnergy (E_Q e_charge q : ℝ) :
    HasDerivAt (qpsEnergy E_Q e_charge)
      (E_Q * (2 * Real.pi / (2 * e_charge)) *
        Real.sin (2 * Real.pi * q / (2 * e_charge))) q := by
  have harg : (fun x : ℝ ↦ 2 * Real.pi * x / (2 * e_charge)) =
      fun x : ℝ ↦ (2 * Real.pi / (2 * e_charge)) * x := by
    funext x
    ring
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x / (2 * e_charge))
      (2 * Real.pi / (2 * e_charge)) q := by
    rw [harg]
    simpa using (hasDerivAt_id q).const_mul (2 * Real.pi / (2 * e_charge))
  have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * Real.pi * x / (2 * e_charge)))
      (-Real.sin (2 * Real.pi * q / (2 * e_charge)) * (2 * Real.pi / (2 * e_charge))) q :=
    (Real.hasDerivAt_cos _).comp q hlin
  have hfun : qpsEnergy E_Q e_charge =
      fun x : ℝ ↦ -E_Q * Real.cos (2 * Real.pi * x / (2 * e_charge)) := rfl
  rw [hfun]
  convert hcos.const_mul (-E_Q) using 1
  ring

/-- Constitutive voltage law of a quantum phase slip element in terms of its critical voltage
amplitude `V_Q`. -/
theorem hasDerivAt_qpsEnergy_of_eq {E_Q e_charge V_Q : ℝ} (he : e_charge ≠ 0)
    (hE : E_Q = 2 * e_charge * V_Q / (2 * Real.pi)) (q : ℝ) :
    HasDerivAt (qpsEnergy E_Q e_charge)
      (V_Q * Real.sin (2 * Real.pi * q / (2 * e_charge))) q := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  convert hasDerivAt_qpsEnergy E_Q e_charge q using 1
  rw [hE]
  field_simp

/-- Magnetic energy stored in a linear inductor of inductance `L` at branch flux `φ`. -/
@[expose] noncomputable def linearIndEnergy (L φ : ℝ) : ℝ :=
  φ ^ 2 / (2 * L)

/-- Defining formula for `linearIndEnergy`. -/
theorem linearIndEnergy_def (L φ : ℝ) : linearIndEnergy L φ = φ ^ 2 / (2 * L) := rfl

/-- Current through a linear inductor as the flux derivative of `linearIndEnergy`. -/
theorem hasDerivAt_linearIndEnergy {L : ℝ} (hL : L ≠ 0) (φ : ℝ) :
    HasDerivAt (linearIndEnergy L) (φ / L) φ := by
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * L)) ((↑(2 : ℕ) * φ ^ (2 - 1)) / (2 * L)) φ :=
    (hasDerivAt_pow 2 φ).div_const (2 * L)
  have hfun : linearIndEnergy L = fun x : ℝ ↦ x ^ 2 / (2 * L) := rfl
  rw [hfun]
  convert hd using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp

/-- Josephson energy of a Josephson junction with energy scale `E_J`, superconducting flux
quantum `φ₀`, and branch flux `φ`. -/
@[expose] noncomputable def jjEnergy (E_J φ₀ φ : ℝ) : ℝ :=
  -E_J * Real.cos (2 * Real.pi * φ / φ₀)

/-- Defining formula for `jjEnergy`. -/
theorem jjEnergy_def (E_J φ₀ φ : ℝ) :
    jjEnergy E_J φ₀ φ = -E_J * Real.cos (2 * Real.pi * φ / φ₀) := rfl

/-- Current through a Josephson junction as the flux derivative of `jjEnergy`. -/
theorem hasDerivAt_jjEnergy (E_J φ₀ φ : ℝ) :
    HasDerivAt (jjEnergy E_J φ₀)
      (E_J * (2 * Real.pi / φ₀) * Real.sin (2 * Real.pi * φ / φ₀)) φ := by
  have harg : (fun x : ℝ ↦ 2 * Real.pi * x / φ₀) = fun x : ℝ ↦ (2 * Real.pi / φ₀) * x := by
    funext x
    ring
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x / φ₀) (2 * Real.pi / φ₀) φ := by
    rw [harg]
    simpa using (hasDerivAt_id φ).const_mul (2 * Real.pi / φ₀)
  have hcos : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * Real.pi * x / φ₀))
      (-Real.sin (2 * Real.pi * φ / φ₀) * (2 * Real.pi / φ₀)) φ :=
    (Real.hasDerivAt_cos _).comp φ hlin
  have hfun : jjEnergy E_J φ₀ = fun x : ℝ ↦ -E_J * Real.cos (2 * Real.pi * x / φ₀) := rfl
  rw [hfun]
  convert hcos.const_mul (-E_J) using 1
  ring

/-- Constitutive current-phase relation of a Josephson junction in terms of its critical current
`I_C`. -/
theorem hasDerivAt_jjEnergy_of_eq {E_J φ₀ I_C : ℝ} (hφ₀ : φ₀ ≠ 0)
    (hE : E_J = φ₀ * I_C / (2 * Real.pi)) (φ : ℝ) :
    HasDerivAt (jjEnergy E_J φ₀) (I_C * Real.sin (2 * Real.pi * φ / φ₀)) φ := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  convert hasDerivAt_jjEnergy E_J φ₀ φ using 1
  rw [hE]
  field_simp

/-! ### First-Order Non-Canonical Hamiltonian Mechanics and Symplectic Form -/

section NoncanonicalMechanics

/-- First-order phase-space Lagrangian `-H(x, p) + p ⬝ᵥ (M *ᵥ ẋ)` associated with a coupling
matrix `M` and Hamiltonian `H`. -/
@[expose] def firstOrderLagrangian {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (H : (ι → ℝ) × (ι → ℝ) → ℝ)
    (z v : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  -H z + z.2 ⬝ᵥ (M *ᵥ v.1)

/-- Defining formula for `firstOrderLagrangian`. -/
theorem firstOrderLagrangian_def {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (H : (ι → ℝ) × (ι → ℝ) → ℝ)
    (z v : (ι → ℝ) × (ι → ℝ)) :
    firstOrderLagrangian M H z v = -H z + z.2 ⬝ᵥ (M *ᵥ v.1) := rfl

/-- First-order Euler–Lagrange stationarity condition at time `t` for a Lagrangian `L(q, q̇)` on a
normed space `Q`: for every virtual displacement `w`, the time derivative of `(∂L/∂q̇)(γ(s), γ'(s))`
at `t` equals `(∂L/∂q)(γ(t), γ'(t))` evaluated on `w`. -/
@[expose] def IsEulerLagrangeAt {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (L : Q → Q → ℝ) (γ : ℝ → Q) (t : ℝ) : Prop :=
  ∀ w : Q, HasDerivAt
    (fun s ↦ fderiv ℝ (fun v ↦ L (γ s) v) (deriv γ s) w)
    (fderiv ℝ (fun z ↦ L z (deriv γ t)) (γ t) w) t

/-- Unfolding lemma for `IsEulerLagrangeAt`. -/
theorem isEulerLagrangeAt_def {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (L : Q → Q → ℝ) (γ : ℝ → Q) (t : ℝ) :
    IsEulerLagrangeAt L γ t ↔ ∀ w : Q, HasDerivAt
      (fun s ↦ fderiv ℝ (fun v ↦ L (γ s) v) (deriv γ s) w)
      (fderiv ℝ (fun z ↦ L z (deriv γ t)) (γ t) w) t := Iff.rfl

private def coordFstCLM {ι : Type*} (i : ι) : (ι → ℝ) × (ι → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ))

private def coordSndCLM {ι : Type*} (i : ι) : (ι → ℝ) × (ι → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))

@[simp]
private lemma coordFstCLM_apply {ι : Type*} (i : ι) (w : (ι → ℝ) × (ι → ℝ)) :
    coordFstCLM i w = w.1 i := rfl

@[simp]
private lemma coordSndCLM_apply {ι : Type*} (i : ι) (w : (ι → ℝ) × (ι → ℝ)) :
    coordSndCLM i w = w.2 i := rfl

private lemma hasFDerivAt_coordFst {ι : Type*} (i : ι) (z : (ι → ℝ) × (ι → ℝ)) :
    HasFDerivAt (fun w : (ι → ℝ) × (ι → ℝ) ↦ w.1 i) (coordFstCLM i) z :=
  (coordFstCLM i).hasFDerivAt

private lemma hasFDerivAt_coordSnd {ι : Type*} (i : ι) (z : (ι → ℝ) × (ι → ℝ)) :
    HasFDerivAt (fun w : (ι → ℝ) × (ι → ℝ) ↦ w.2 i) (coordSndCLM i) z :=
  (coordSndCLM i).hasFDerivAt

private lemma fderiv_firstOrderLagrangian_vel {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (H : (ι → ℝ) × (ι → ℝ) → ℝ)
    (z v₀ w : (ι → ℝ) × (ι → ℝ)) :
    fderiv ℝ (fun v ↦ firstOrderLagrangian M H z v) v₀ w =
      ∑ i : ι, (Mᵀ *ᵥ z.2) i * w.1 i := by
  let Lvel : (ι → ℝ) × (ι → ℝ) →L[ℝ] ℝ := ∑ i : ι, (Mᵀ *ᵥ z.2) i • coordFstCLM i
  have hfun : (fun v ↦ firstOrderLagrangian M H z v) = fun v ↦ -H z + Lvel v := by
    funext v
    simp only [firstOrderLagrangian_def, Lvel, sum_apply, smul_apply, coordFstCLM_apply,
      smul_eq_mul, add_right_inj]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    simp [dotProduct, mul_comm]
  have hd : HasFDerivAt (fun v ↦ firstOrderLagrangian M H z v) Lvel v₀ := by
    rw [hfun]
    convert (hasFDerivAt_const (-H z) v₀).add Lvel.hasFDerivAt using 1
    simp
  rw [hd.fderiv]
  simp [Lvel]

private lemma fderiv_firstOrderLagrangian_state {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) {H : (ι → ℝ) × (ι → ℝ) → ℝ}
    {dH : (ι → ℝ) × (ι → ℝ) →L[ℝ] ℝ} {x₀ p₀ gradX gradP : ι → ℝ}
    (hH : HasFDerivAt H dH (x₀, p₀))
    (hgradX : ∀ δx, dH (δx, 0) = gradX ⬝ᵥ δx)
    (hgradP : ∀ δp, dH (0, δp) = gradP ⬝ᵥ δp)
    (v₀ w : (ι → ℝ) × (ι → ℝ)) :
    fderiv ℝ (fun z ↦ firstOrderLagrangian M H z v₀) (x₀, p₀) w =
      (∑ i : ι, (-gradX i) * w.1 i) + (∑ i : ι, (-gradP + M *ᵥ v₀.1) i * w.2 i) := by
  let Lmom : (ι → ℝ) × (ι → ℝ) →L[ℝ] ℝ := ∑ i : ι, (M *ᵥ v₀.1) i • coordSndCLM i
  have hlin (z : (ι → ℝ) × (ι → ℝ)) : z.2 ⬝ᵥ (M *ᵥ v₀.1) = Lmom z := by
    simp [Lmom, dotProduct, mul_comm]
  have hd : HasFDerivAt (fun z ↦ firstOrderLagrangian M H z v₀) (-dH + Lmom) (x₀, p₀) := by
    have hfun : (fun z ↦ firstOrderLagrangian M H z v₀) = fun z ↦ -H z + Lmom z := by
      funext z
      rw [firstOrderLagrangian_def, hlin z]
    rw [hfun]
    exact hH.neg.add Lmom.hasFDerivAt
  rw [hd.fderiv]
  have hw : w = (w.1, 0) + (0, w.2) := by ext <;> simp
  have hdH : dH w = gradX ⬝ᵥ w.1 + gradP ⬝ᵥ w.2 := by
    conv_lhs => rw [hw]
    rw [map_add, hgradX, hgradP]
  simp only [add_apply, neg_apply, hdH, Lmom, sum_apply, smul_apply, coordSndCLM_apply,
    smul_eq_mul, dotProduct, Pi.add_apply, Pi.neg_apply]
  rw [neg_add, add_assoc, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
    (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Equivalence between the abstract Euler–Lagrange equations for `firstOrderLagrangian M H` and
their explicit coordinate form. -/
theorem isEulerLagrangeAt_firstOrderLagrangian_iff {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {H : (ι → ℝ) × (ι → ℝ) → ℝ}
    {dH : (ι → ℝ) × (ι → ℝ) →L[ℝ] ℝ} {x p : ℝ → ι → ℝ} {dx dp gradX gradP : ι → ℝ} {t : ℝ}
    (hH : HasFDerivAt H dH (x t, p t))
    (hgradX : ∀ δx, dH (δx, 0) = gradX ⬝ᵥ δx)
    (hgradP : ∀ δp, dH (0, δp) = gradP ⬝ᵥ δp)
    (hx : HasDerivAt x dx t) (hp : HasDerivAt p dp t) :
    IsEulerLagrangeAt (firstOrderLagrangian M H) (fun s ↦ (x s, p s)) t ↔
      ((∀ i, HasDerivAt (fun s ↦ (Mᵀ *ᵥ p s) i) (-gradX i) t) ∧
        (∀ i, (-gradP + M *ᵥ dx) i = 0)) := by
  classical
  have hγ : deriv (fun s ↦ (x s, p s)) t = (dx, dp) := (hx.prodMk hp).deriv
  have hvel : ∀ s w, fderiv ℝ (fun v ↦ firstOrderLagrangian M H (x s, p s) v)
      (deriv (fun r ↦ (x r, p r)) s) w = ∑ i : ι, (Mᵀ *ᵥ p s) i * w.1 i :=
    fun s w ↦ fderiv_firstOrderLagrangian_vel M H (x s, p s) _ w
  have hstate : ∀ w, fderiv ℝ (fun z ↦ firstOrderLagrangian M H z
      (deriv (fun r ↦ (x r, p r)) t)) (x t, p t) w =
      (∑ i : ι, (-gradX i) * w.1 i) + (∑ i : ι, (-gradP + M *ᵥ dx) i * w.2 i) := by
    intro w
    rw [hγ]
    exact fderiv_firstOrderLagrangian_state M hH hgradX hgradP (dx, dp) w
  simp_rw [isEulerLagrangeAt_def, hvel, hstate]
  constructor
  · intro hel
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi := hel (Pi.single i 1, 0)
      simpa [Pi.single_apply] using hi
    · have hi := hel (0, Pi.single i 1)
      have hi' : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) ((-gradP + M *ᵥ dx) i) t := by
        simpa [Pi.single_apply] using hi
      exact hi'.unique (hasDerivAt_const t (0 : ℝ))
  · rintro ⟨helX, helP⟩ w
    have hsum : HasDerivAt (fun s ↦ ∑ i : ι, (Mᵀ *ᵥ p s) i * w.1 i)
        (∑ i : ι, (-gradX i) * w.1 i) t :=
      HasDerivAt.fun_sum fun i _ ↦ (helX i).mul_const (w.1 i)
    convert hsum using 1
    simp [helP]

/-- Equivalence between the Euler–Lagrange equations for `firstOrderLagrangian M H` and the
non-canonical Hamilton equations `dx = M⁻¹ *ᵥ gradP` and `dp = -(M⁻¹)ᵀ *ᵥ gradX`. -/
theorem eulerLagrange_firstOrderLagrangian_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} [Invertible M] {H : (ι → ℝ) × (ι → ℝ) → ℝ}
    {dH : (ι → ℝ) × (ι → ℝ) →L[ℝ] ℝ} {x p : ℝ → ι → ℝ} {dx dp gradX gradP : ι → ℝ} {t : ℝ}
    (hH : HasFDerivAt H dH (x t, p t))
    (hgradX : ∀ δx, dH (δx, 0) = gradX ⬝ᵥ δx)
    (hgradP : ∀ δp, dH (0, δp) = gradP ⬝ᵥ δp)
    (hx : HasDerivAt x dx t) (hp : HasDerivAt p dp t) :
    IsEulerLagrangeAt (firstOrderLagrangian M H) (fun s ↦ (x s, p s)) t ↔
      (dx = M⁻¹ *ᵥ gradP ∧ dp = -(M⁻¹)ᵀ *ᵥ gradX) := by
  rw [isEulerLagrangeAt_firstOrderLagrangian_iff hH hgradX hgradP hx hp]
  have hp_i : ∀ i, HasDerivAt (fun s ↦ p s i) (dp i) t := fun i ↦ hasDerivAt_pi.mp hp i
  have hMp : ∀ i, HasDerivAt (fun s ↦ (Mᵀ *ᵥ p s) i) ((Mᵀ *ᵥ dp) i) t := by
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun j _ ↦ (hp_i j).const_mul (Mᵀ i j)
  constructor
  · rintro ⟨helX, helP⟩
    constructor
    · have hMx : M *ᵥ dx = gradP := by
        ext i
        have hi := helP i
        simp only [Pi.add_apply, Pi.neg_apply] at hi
        linarith
      calc dx = (M⁻¹ * M) *ᵥ dx := by simp [Matrix.inv_mul_of_invertible]
        _ = M⁻¹ *ᵥ (M *ᵥ dx) := (Matrix.mulVec_mulVec dx M⁻¹ M).symm
        _ = M⁻¹ *ᵥ gradP := by rw [hMx]
    · have hMdp : Mᵀ *ᵥ dp = -gradX := by
        ext i
        exact (hMp i).unique (helX i)
      calc dp = (M * M⁻¹)ᵀ *ᵥ dp := by simp [Matrix.mul_inv_of_invertible]
        _ = ((M⁻¹)ᵀ * Mᵀ) *ᵥ dp := by rw [Matrix.transpose_mul]
        _ = (M⁻¹)ᵀ *ᵥ (Mᵀ *ᵥ dp) := (Matrix.mulVec_mulVec dp (M⁻¹)ᵀ Mᵀ).symm
        _ = -(M⁻¹)ᵀ *ᵥ gradX := by rw [hMdp, Matrix.mulVec_neg, Matrix.neg_mulVec]
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · convert hMp i using 1
      have hvec : Mᵀ *ᵥ (-(M⁻¹)ᵀ *ᵥ gradX) = -gradX := by
        calc Mᵀ *ᵥ (-(M⁻¹)ᵀ *ᵥ gradX)
          _ = -(Mᵀ *ᵥ ((M⁻¹)ᵀ *ᵥ gradX)) := by rw [Matrix.neg_mulVec, Matrix.mulVec_neg]
          _ = -((Mᵀ * (M⁻¹)ᵀ) *ᵥ gradX) := by rw [Matrix.mulVec_mulVec]
          _ = -((M⁻¹ * M)ᵀ *ᵥ gradX) := by rw [← Matrix.transpose_mul]
          _ = -gradX := by simp [Matrix.inv_mul_of_invertible]
      exact (congrFun hvec i).symm
    · have hvec : M *ᵥ (M⁻¹ *ᵥ gradP) = gradP := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
      rw [hvec]
      simp

/-- Block symplectic matrix `[[0, M], [-Mᵀ, 0]]` on `ι ⊕ ι` associated with `M`. -/
@[expose] def noncanonicalSymplecticMatrix {ι : Type*} (M : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks 0 M (-Mᵀ) 0

/-- Defining block form of `noncanonicalSymplecticMatrix`. -/
theorem noncanonicalSymplecticMatrix_def {ι : Type*} (M : Matrix ι ι ℝ) :
    noncanonicalSymplecticMatrix M = Matrix.fromBlocks 0 M (-Mᵀ) 0 := rfl

/-- Skew-symmetry of `noncanonicalSymplecticMatrix M`. -/
theorem transpose_noncanonicalSymplecticMatrix {ι : Type*} (M : Matrix ι ι ℝ) :
    (noncanonicalSymplecticMatrix M)ᵀ = -noncanonicalSymplecticMatrix M := by
  simp [noncanonicalSymplecticMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

/-- Right inverse identity for `noncanonicalSymplecticMatrix M` when `M` is invertible. -/
theorem noncanonicalSymplecticMatrix_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) [Invertible M] :
    noncanonicalSymplecticMatrix M * Matrix.fromBlocks 0 (-(M⁻¹)ᵀ) M⁻¹ 0 = 1 := by
  rw [noncanonicalSymplecticMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_inv_of_invertible,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero]
  have htr : Mᵀ * (M⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.inv_mul_of_invertible, Matrix.transpose_one]
  rw [htr, ← Matrix.fromBlocks_one]

/-- Left inverse identity for `noncanonicalSymplecticMatrix M` when `M` is invertible. -/
theorem inv_mul_noncanonicalSymplecticMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) [Invertible M] :
    Matrix.fromBlocks 0 (-(M⁻¹)ᵀ) M⁻¹ 0 * noncanonicalSymplecticMatrix M = 1 := by
  rw [noncanonicalSymplecticMatrix_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.inv_mul_of_invertible,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero]
  have htr : (M⁻¹)ᵀ * Mᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_inv_of_invertible, Matrix.transpose_one]
  rw [htr, ← Matrix.fromBlocks_one]

/-- Invertibility witness for `noncanonicalSymplecticMatrix M` from `Invertible M`. -/
@[expose, instance_reducible]
noncomputable def invertibleNoncanonicalSymplecticMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) [Invertible M] :
    Invertible (noncanonicalSymplecticMatrix M) where
  invOf := Matrix.fromBlocks 0 (-(M⁻¹)ᵀ) M⁻¹ 0
  invOf_mul_self := inv_mul_noncanonicalSymplecticMatrix M
  mul_invOf_self := noncanonicalSymplecticMatrix_mul_inv M

/-- Non-canonical symplectic form `ω((x₁, p₁), (x₂, p₂)) = p₂ ⬝ᵥ (M *ᵥ x₁) - p₁ ⬝ᵥ (M *ᵥ x₂)` on
`(ι → ℝ) × (ι → ℝ)` induced by an invertible matrix `M`. -/
@[expose] noncomputable def noncanonicalSymplecticForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) [Invertible M] :
    TauCeti.SymplecticForm ((ι → ℝ) × (ι → ℝ)) where
  toBilinForm := LinearMap.mk₂ ℝ
    (fun u v : (ι → ℝ) × (ι → ℝ) ↦ v.2 ⬝ᵥ (M *ᵥ u.1) - u.2 ⬝ᵥ (M *ᵥ v.1))
    (fun u₁ u₂ v ↦ by simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct]; ring)
    (fun c u v ↦ by simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]; ring)
    (fun u v₁ v₂ ↦ by simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct]; ring)
    (fun c u v ↦ by simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]; ring)
  isAlt u := by simp
  nondegenerate := by
    have halt : (LinearMap.mk₂ ℝ
        (fun u v : (ι → ℝ) × (ι → ℝ) ↦ v.2 ⬝ᵥ (M *ᵥ u.1) - u.2 ⬝ᵥ (M *ᵥ v.1))
        (fun u₁ u₂ v ↦ by simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct]; ring)
        (fun c u v ↦ by simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]; ring)
        (fun u v₁ v₂ ↦ by simp [Matrix.mulVec_add, dotProduct_add, add_dotProduct]; ring)
        (fun c u v ↦ by simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]; ring)).IsAlt :=
      fun u ↦ by simp
    refine (LinearMap.IsAlt.isRefl halt).nondegenerate_iff_separatingLeft.mpr ?_
    intro u hu
    have h1 : (M *ᵥ u.1) ⬝ᵥ (M *ᵥ u.1) = 0 := by
      simpa using hu (0, M *ᵥ u.1)
    have hu1 : u.1 = 0 := by
      have hM : M *ᵥ u.1 = 0 := dotProduct_self_eq_zero.mp h1
      calc u.1 = (M⁻¹ * M) *ᵥ u.1 := by simp [Matrix.inv_mul_of_invertible]
        _ = M⁻¹ *ᵥ (M *ᵥ u.1) := (Matrix.mulVec_mulVec u.1 M⁻¹ M).symm
        _ = 0 := by rw [hM, Matrix.mulVec_zero]
    have h2 : u.2 ⬝ᵥ u.2 = 0 := by
      have hM : M *ᵥ (M⁻¹ *ᵥ u.2) = u.2 := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
      have hraw := hu (M⁻¹ *ᵥ u.2, 0)
      simp only [LinearMap.mk₂_apply, zero_dotProduct, hM, zero_sub, neg_eq_zero] at hraw
      exact hraw
    exact Prod.ext hu1 (dotProduct_self_eq_zero.mp h2)

/-- Pointwise evaluation formula for `noncanonicalSymplecticForm`. -/
@[simp]
theorem noncanonicalSymplecticForm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) [Invertible M] (u v : (ι → ℝ) × (ι → ℝ)) :
    noncanonicalSymplecticForm M u v = v.2 ⬝ᵥ (M *ᵥ u.1) - u.2 ⬝ᵥ (M *ᵥ v.1) := rfl

/-- Hamiltonian vector field of `H` with respect to `noncanonicalSymplecticForm M` in terms of
its partial gradients `gradX` and `gradP`. -/
theorem hamiltonianVectorField_noncanonicalSymplecticForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) [Invertible M] {H : (ι → ℝ) × (ι → ℝ) → ℝ}
    {dH : (ι → ℝ) × (ι → ℝ) →L[ℝ] ℝ} {x p gradX gradP : ι → ℝ}
    (hH : HasFDerivAt H dH (x, p))
    (hgradX : ∀ δx, dH (δx, 0) = gradX ⬝ᵥ δx)
    (hgradP : ∀ δp, dH (0, δp) = gradP ⬝ᵥ δp) :
    (noncanonicalSymplecticForm M).hamiltonianVectorField H (x, p) =
      (M⁻¹ *ᵥ gradP, -(M⁻¹)ᵀ *ᵥ gradX) := by
  rw [eq_comm, TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff, hH.fderiv]
  intro v
  have hv : v = (v.1, 0) + (0, v.2) := by ext <;> simp
  have hdH : dH v = gradX ⬝ᵥ v.1 + gradP ⬝ᵥ v.2 := by
    conv_lhs => rw [hv]
    rw [map_add, hgradX, hgradP]
  have h1 : v.2 ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ gradP)) = gradP ⬝ᵥ v.2 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec, dotProduct_comm]
  have h2 : (-(M⁻¹)ᵀ *ᵥ gradX) ⬝ᵥ (M *ᵥ v.1) = -(gradX ⬝ᵥ v.1) := by
    rw [Matrix.neg_mulVec, neg_dotProduct, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.inv_mul_of_invertible,
      Matrix.transpose_one, Matrix.one_mulVec, dotProduct_comm]
  simp only [noncanonicalSymplecticForm_apply, hdH, h1, h2]
  ring

/-- Poisson bracket `{f, g}` induced by `noncanonicalSymplecticForm M` in terms of partial
gradients. -/
theorem poissonBracket_noncanonicalSymplecticForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) [Invertible M] {f g : (ι → ℝ) × (ι → ℝ) → ℝ}
    {df dg : (ι → ℝ) × (ι → ℝ) →L[ℝ] ℝ} {x p gradXf gradPf gradXg gradPg : ι → ℝ}
    (hf : HasFDerivAt f df (x, p))
    (hgradXf : ∀ δx, df (δx, 0) = gradXf ⬝ᵥ δx)
    (hgradPf : ∀ δp, df (0, δp) = gradPf ⬝ᵥ δp)
    (hg : HasFDerivAt g dg (x, p))
    (hgradXg : ∀ δx, dg (δx, 0) = gradXg ⬝ᵥ δx)
    (hgradPg : ∀ δp, dg (0, δp) = gradPg ⬝ᵥ δp) :
    (noncanonicalSymplecticForm M).poissonBracket f g (x, p) =
      ∑ i, ∑ j, M⁻¹ i j * (gradXf i * gradPg j - gradXg i * gradPf j) := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv,
    hamiltonianVectorField_noncanonicalSymplecticForm M hg hgradXg hgradPg, hf.fderiv]
  set u := (M⁻¹ *ᵥ gradPg, -(M⁻¹)ᵀ *ᵥ gradXg)
  have hu : u = (u.1, 0) + (0, u.2) := by ext <;> simp
  have hdf : df u = gradXf ⬝ᵥ u.1 + gradPf ⬝ᵥ u.2 := by
    conv_lhs => rw [hu]
    rw [map_add, hgradXf, hgradPf]
  rw [hdf]
  have h1 : gradXf ⬝ᵥ (M⁻¹ *ᵥ gradPg) = ∑ i, ∑ j, gradXf i * (M⁻¹ i j * gradPg j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have h2 : gradPf ⬝ᵥ (-(M⁻¹)ᵀ *ᵥ gradXg) = -(∑ i, ∑ j, gradPf j * (M⁻¹ i j * gradXg i)) := by
    rw [Matrix.neg_mulVec, dotProduct_neg, neg_inj]
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  change gradXf ⬝ᵥ (M⁻¹ *ᵥ gradPg) + gradPf ⬝ᵥ (-(M⁻¹)ᵀ *ᵥ gradXg) = _
  rw [h1, h2, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Time evolution of an observable `f` along an integral curve of the Hamiltonian vector field of
`H` under `noncanonicalSymplecticForm M`. -/
theorem hasDerivAt_along_noncanonicalHamiltonian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) [Invertible M] {f H : (ι → ℝ) × (ι → ℝ) → ℝ}
    {γ : ℝ → (ι → ℝ) × (ι → ℝ)} {t : ℝ}
    (hf : DifferentiableAt ℝ f (γ t))
    (hγ : HasDerivAt γ ((noncanonicalSymplecticForm M).hamiltonianVectorField H (γ t)) t) :
    HasDerivAt (f ∘ γ) ((noncanonicalSymplecticForm M).poissonBracket f H (γ t)) t := by
  rw [TauCeti.SymplecticForm.poissonBracket_eq_fderiv]
  exact hf.hasFDerivAt.comp_hasDerivAt t hγ

/-- Fundamental mixed coordinate Poisson bracket `{x_i, p_j} = (M⁻¹)_{ij}` under
`noncanonicalSymplecticForm M`. -/
theorem poissonBracket_fst_snd_noncanonical {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) [Invertible M] (i j : ι) (z : (ι → ℝ) × (ι → ℝ)) :
    (noncanonicalSymplecticForm M).poissonBracket (fun w ↦ w.1 i) (fun w ↦ w.2 j) z =
      M⁻¹ i j := by
  have hx : HasFDerivAt (fun w : (ι → ℝ) × (ι → ℝ) ↦ w.1 i) (coordFstCLM i) (z.1, z.2) :=
    hasFDerivAt_coordFst i (z.1, z.2)
  have hp : HasFDerivAt (fun w : (ι → ℝ) × (ι → ℝ) ↦ w.2 j) (coordSndCLM j) (z.1, z.2) :=
    hasFDerivAt_coordSnd j (z.1, z.2)
  have h := poissonBracket_noncanonicalSymplecticForm M (x := z.1) (p := z.2)
    (gradXf := Pi.single i 1) (gradPf := 0) (gradXg := 0) (gradPg := Pi.single j 1)
    hx (fun δx ↦ by simp [dotProduct, Pi.single_apply])
    (fun δp ↦ by simp)
    hp (fun δx ↦ by simp)
    (fun δp ↦ by simp [dotProduct, Pi.single_apply])
  simpa [Pi.single_apply] using h

/-- Vanishing of position-position coordinate Poisson brackets `{x_i, x_j} = 0` under
`noncanonicalSymplecticForm M`. -/
theorem poissonBracket_fst_fst_noncanonical {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) [Invertible M] (i j : ι) (z : (ι → ℝ) × (ι → ℝ)) :
    (noncanonicalSymplecticForm M).poissonBracket (fun w ↦ w.1 i) (fun w ↦ w.1 j) z = 0 := by
  have hxi : HasFDerivAt (fun w : (ι → ℝ) × (ι → ℝ) ↦ w.1 i) (coordFstCLM i) (z.1, z.2) :=
    hasFDerivAt_coordFst i (z.1, z.2)
  have hxj : HasFDerivAt (fun w : (ι → ℝ) × (ι → ℝ) ↦ w.1 j) (coordFstCLM j) (z.1, z.2) :=
    hasFDerivAt_coordFst j (z.1, z.2)
  have h := poissonBracket_noncanonicalSymplecticForm M (x := z.1) (p := z.2)
    (gradXf := Pi.single i 1) (gradPf := 0) (gradXg := Pi.single j 1) (gradPg := 0)
    hxi (fun δx ↦ by simp [dotProduct, Pi.single_apply])
    (fun δp ↦ by simp)
    hxj (fun δx ↦ by simp [dotProduct, Pi.single_apply])
    (fun δp ↦ by simp)
  simpa using h

/-- Vanishing of momentum-momentum coordinate Poisson brackets `{p_i, p_j} = 0` under
`noncanonicalSymplecticForm M`. -/
theorem poissonBracket_snd_snd_noncanonical {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) [Invertible M] (i j : ι) (z : (ι → ℝ) × (ι → ℝ)) :
    (noncanonicalSymplecticForm M).poissonBracket (fun w ↦ w.2 i) (fun w ↦ w.2 j) z = 0 := by
  have hpi : HasFDerivAt (fun w : (ι → ℝ) × (ι → ℝ) ↦ w.2 i) (coordSndCLM i) (z.1, z.2) :=
    hasFDerivAt_coordSnd i (z.1, z.2)
  have hpj : HasFDerivAt (fun w : (ι → ℝ) × (ι → ℝ) ↦ w.2 j) (coordSndCLM j) (z.1, z.2) :=
    hasFDerivAt_coordSnd j (z.1, z.2)
  have h := poissonBracket_noncanonicalSymplecticForm M (x := z.1) (p := z.2)
    (gradXf := 0) (gradPf := Pi.single i 1) (gradXg := 0) (gradPg := Pi.single j 1)
    hpi (fun δx ↦ by simp)
    (fun δp ↦ by simp [dotProduct, Pi.single_apply])
    hpj (fun δx ↦ by simp)
    (fun δp ↦ by simp [dotProduct, Pi.single_apply])
  simpa using h

/-- Complete coordinate Poisson bracket relations `{x_i, p_j} = (M⁻¹)_{ij}`, `{x_i, x_j} = 0`, and
`{p_i, p_j} = 0` for `noncanonicalSymplecticForm M`. -/
theorem poissonBracket_coord_noncanonical {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) [Invertible M] (i j : ι) (z : (ι → ℝ) × (ι → ℝ)) :
    (noncanonicalSymplecticForm M).poissonBracket (fun w ↦ w.1 i) (fun w ↦ w.2 j) z = M⁻¹ i j ∧
    (noncanonicalSymplecticForm M).poissonBracket (fun w ↦ w.1 i) (fun w ↦ w.1 j) z = 0 ∧
    (noncanonicalSymplecticForm M).poissonBracket (fun w ↦ w.2 i) (fun w ↦ w.2 j) z = 0 :=
  ⟨poissonBracket_fst_snd_noncanonical M i j z,
    poissonBracket_fst_fst_noncanonical M i j z,
    poissonBracket_snd_snd_noncanonical M i j z⟩

/-- Block-matrix representation of `noncanonicalSymplecticForm M`: under `Sum.elim u.1 u.2` on
`ι ⊕ ι`, `noncanonicalSymplecticForm M u v` is represented by `noncanonicalSymplecticMatrix (Mᵀ)`
$= \begin{pmatrix} 0 & M^{\mathrm{T}} \\ -M & 0 \end{pmatrix}$ (the negative transpose of the
block convention $\begin{pmatrix} 0 & M \\ -M^{\mathrm{T}} & 0 \end{pmatrix}$), whose inverse
$\begin{pmatrix} 0 & M^{-1} \\ -(M^{-1})^{\mathrm{T}} & 0 \end{pmatrix}$ yields
$\{x_i, p_j\} = (M^{-1})_{ij}$. -/
theorem noncanonicalSymplecticForm_eq_transpose_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) [Invertible M] (u v : (ι → ℝ) × (ι → ℝ)) :
    noncanonicalSymplecticForm M u v =
      (Sum.elim u.1 u.2) ⬝ᵥ (noncanonicalSymplecticMatrix Mᵀ *ᵥ Sum.elim v.1 v.2) := by
  rw [noncanonicalSymplecticForm_apply, noncanonicalSymplecticMatrix_def,
    Matrix.transpose_transpose]
  simp only [Fintype.sum_sum_type, dotProduct, Matrix.mulVec, Matrix.neg_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.transpose_apply, Sum.elim_inl,
    Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  have h1 : ∑ x, u.1 x * ∑ y, M y x * v.2 y = ∑ y, v.2 y * ∑ x, M y x * u.1 x := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  have h2 : ∑ x, u.2 x * ∑ y, -M x y * v.1 y = -∑ x, u.2 x * ∑ y, M x y * v.1 y := by
    simp only [neg_mul, Finset.sum_neg_distrib, mul_neg]
  rw [h1, h2]
  ring

/-- Sign and transpose discrepancy between the inverse of `noncanonicalSymplecticMatrix M`
and `{x_i, p_j} = (M⁻¹)_{ij}`: for any invertible `M`, contracting `(x_i, p_j)` with
`ω⁻¹ = [[0, -(M⁻¹)ᵀ], [M⁻¹, 0]]` produces `-(M⁻¹)_{ji}`, which differs in both sign and
transpose from `(noncanonicalSymplecticForm M).poissonBracket (fun w ↦ w.1 i) (fun w ↦ w.2 j)` on
the non-symmetric invertible `2 × 2` matrix $\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. -/
theorem noncanonicalSymplecticMatrix_poisson_sign_erratum :
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) [Invertible M] (i j : ι),
      let ωInv : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.fromBlocks 0 (-(M⁻¹)ᵀ) M⁻¹ 0
      noncanonicalSymplecticMatrix M * ωInv = 1 ∧
        (Sum.elim (Pi.single i (1 : ℝ)) 0) ⬝ᵥ (ωInv *ᵥ Sum.elim 0 (Pi.single j 1)) =
          -(M⁻¹ j i)) ∧
    (∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (_ : Invertible M),
      let ωInv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
        Matrix.fromBlocks 0 (-(M⁻¹)ᵀ) M⁻¹ 0
      (noncanonicalSymplecticForm M).poissonBracket (fun w ↦ w.1 0) (fun w ↦ w.2 0) 0 = 1 ∧
      (Sum.elim (Pi.single (0 : Fin 2) (1 : ℝ)) 0) ⬝ᵥ
          (ωInv *ᵥ Sum.elim 0 (Pi.single (0 : Fin 2) 1)) = -1 ∧
      (noncanonicalSymplecticForm M).poissonBracket (fun w ↦ w.1 0) (fun w ↦ w.2 1) 0 = -1 ∧
      (Sum.elim (Pi.single (0 : Fin 2) (1 : ℝ)) 0) ⬝ᵥ
          (ωInv *ᵥ Sum.elim 0 (Pi.single (1 : Fin 2) 1)) = 0 ∧
      M⁻¹ 1 0 ≠ M⁻¹ 0 1) := by
  refine ⟨fun {ι} _ _ M _ i j ↦ ⟨noncanonicalSymplecticMatrix_mul_inv M, ?_⟩, ?_⟩
  · simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  · let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = 0 ∨ b = 1 then 1 else 0
    let MInv : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun a b ↦ if a = b then 1 else if a = 0 then -1 else 0
    have hmul1 : MInv * M = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [M, MInv, Matrix.mul_apply, Fin.sum_univ_two]
    have hmul2 : M * MInv = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [M, MInv, Matrix.mul_apply, Fin.sum_univ_two]
    let : Invertible M := ⟨MInv, hmul1, hmul2⟩
    have hMinv : M⁻¹ = MInv := by
      rw [← Matrix.invOf_eq_nonsing_inv]
      rfl
    refine ⟨M, inferInstance, ?_⟩
    dsimp only
    rw [poissonBracket_fst_snd_noncanonical, poissonBracket_fst_snd_noncanonical, hMinv]
    refine ⟨by norm_num [MInv], ?_, by norm_num [MInv], ?_, by norm_num [MInv]⟩
    · simp [MInv, dotProduct, Matrix.mulVec, Pi.single_apply, Function.swap]
    · simp [MInv, dotProduct, Matrix.mulVec, Pi.single_apply, Function.swap]

/-- Linear phase-space transformation `(x, p) ↦ (Σ⁻¹ *ᵥ x, Σᵀ *ᵥ p)` induced by an invertible
matrix `Σ`. -/
@[expose] noncomputable def canonicalTransformEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) [Invertible S] :
    ((ι → ℝ) × (ι → ℝ)) ≃ₗ[ℝ] ((ι → ℝ) × (ι → ℝ)) where
  toFun z := (S⁻¹ *ᵥ z.1, Sᵀ *ᵥ z.2)
  invFun w := (S *ᵥ w.1, (S⁻¹)ᵀ *ᵥ w.2)
  map_add' z₁ z₂ := by
    ext i <;> simp [Matrix.mulVec_add]
  map_smul' c z := by
    ext i <;> simp [Matrix.mulVec_smul]
  left_inv z := by
    ext i
    · simp [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible]
    · simp [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
  right_inv w := by
    ext i
    · simp [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible]
    · simp [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]

@[simp]
theorem canonicalTransformEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) [Invertible S] (z : (ι → ℝ) × (ι → ℝ)) :
    canonicalTransformEquiv S z = (S⁻¹ *ᵥ z.1, Sᵀ *ᵥ z.2) := rfl

@[simp]
theorem canonicalTransformEquiv_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) [Invertible S] (w : (ι → ℝ) × (ι → ℝ)) :
    (canonicalTransformEquiv S).symm w = (S *ᵥ w.1, (S⁻¹)ᵀ *ᵥ w.2) := rfl

/-- Invertibility witness for `S * M * S⁻¹` when `S` and `M` are invertible. -/
@[expose, instance_reducible]
noncomputable def invertibleConj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S M : Matrix ι ι ℝ) [Invertible S] [Invertible M] :
    Invertible (S * M * S⁻¹) where
  invOf := S * M⁻¹ * S⁻¹
  invOf_mul_self := by
    calc (S * M⁻¹ * S⁻¹) * (S * M * S⁻¹)
      _ = S * M⁻¹ * (S⁻¹ * S) * M * S⁻¹ := by simp [Matrix.mul_assoc]
      _ = 1 := by simp [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible]
  mul_invOf_self := by
    calc (S * M * S⁻¹) * (S * M⁻¹ * S⁻¹)
      _ = S * M * (S⁻¹ * S) * M⁻¹ * S⁻¹ := by simp [Matrix.mul_assoc]
      _ = 1 := by simp [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible]

/-- Invertibility witness for `Sᵀ * M * S` when `S` and `M` are invertible. -/
@[expose, instance_reducible]
noncomputable def invertibleCongruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S M : Matrix ι ι ℝ) [Invertible S] [Invertible M] :
    Invertible (Sᵀ * M * S) where
  invOf := S⁻¹ * M⁻¹ * (S⁻¹)ᵀ
  invOf_mul_self := by
    have htr : (S⁻¹)ᵀ * Sᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_inv_of_invertible, Matrix.transpose_one]
    calc (S⁻¹ * M⁻¹ * (S⁻¹)ᵀ) * (Sᵀ * M * S)
      _ = S⁻¹ * M⁻¹ * ((S⁻¹)ᵀ * Sᵀ) * M * S := by simp [Matrix.mul_assoc]
      _ = 1 := by simp [htr, Matrix.inv_mul_of_invertible]
  mul_invOf_self := by
    have htr : Sᵀ * (S⁻¹)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, Matrix.inv_mul_of_invertible, Matrix.transpose_one]
    calc (Sᵀ * M * S) * (S⁻¹ * M⁻¹ * (S⁻¹)ᵀ)
      _ = Sᵀ * M * (S * S⁻¹) * M⁻¹ * (S⁻¹)ᵀ := by simp [Matrix.mul_assoc]
      _ = 1 := by simp [htr, Matrix.mul_inv_of_invertible]

/-- The transformation `(x, p) ↦ (Σ⁻¹ *ᵥ x, Σᵀ *ᵥ p)` intertwines `noncanonicalSymplecticForm M`
with `noncanonicalSymplecticForm (Σ * M * Σ⁻¹)`. -/
theorem isSymplectomorphism_canonicalTransform_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S M : Matrix ι ι ℝ) [Invertible S] [Invertible M] :
    (@noncanonicalSymplecticForm ι _ _ (S * M * S⁻¹) (invertibleConj S M)).IsSymplectomorphism
      (noncanonicalSymplecticForm M) (canonicalTransformEquiv S) := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
  intro u v
  have hterm : ∀ a b : ι → ℝ,
      (Sᵀ *ᵥ b) ⬝ᵥ (M *ᵥ (S⁻¹ *ᵥ a)) = b ⬝ᵥ ((S * M * S⁻¹) *ᵥ a) := by
    intro a b
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  simp only [canonicalTransformEquiv_apply, noncanonicalSymplecticForm_apply, hterm]

/-- The transformation `(x, p) ↦ (Σ⁻¹ *ᵥ x, Σᵀ *ᵥ p)` is a linear symplectomorphism for the
standard canonical symplectic form `noncanonicalSymplecticForm 1`. -/
theorem isSymplectomorphism_canonicalTransform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) [Invertible S] :
    (@noncanonicalSymplecticForm ι _ _ 1 invertibleOne).IsSymplectomorphism
      (@noncanonicalSymplecticForm ι _ _ 1 invertibleOne) (canonicalTransformEquiv S) := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
  intro u v
  have h := (@isSymplectomorphism_canonicalTransform_conj ι _ _ S 1 _ invertibleOne).apply u v
  have h1 : S * (1 : Matrix ι ι ℝ) * S⁻¹ = 1 := by simp [Matrix.mul_inv_of_invertible]
  simpa [noncanonicalSymplecticForm_apply, h1] using h

/-- Linear congruence transformation `(x, p) ↦ (Σ *ᵥ x, Σ *ᵥ p)` induced by an invertible
matrix `Σ`. -/
@[expose] noncomputable def congruenceTransformEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) [Invertible S] :
    ((ι → ℝ) × (ι → ℝ)) ≃ₗ[ℝ] ((ι → ℝ) × (ι → ℝ)) where
  toFun z := (S *ᵥ z.1, S *ᵥ z.2)
  invFun w := (S⁻¹ *ᵥ w.1, S⁻¹ *ᵥ w.2)
  map_add' z₁ z₂ := by
    ext i <;> simp [Matrix.mulVec_add]
  map_smul' c z := by
    ext i <;> simp [Matrix.mulVec_smul]
  left_inv z := by
    ext i <;> simp [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible]
  right_inv w := by
    ext i <;> simp [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible]

@[simp]
theorem congruenceTransformEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) [Invertible S] (z : (ι → ℝ) × (ι → ℝ)) :
    congruenceTransformEquiv S z = (S *ᵥ z.1, S *ᵥ z.2) := rfl

/-- The congruence transformation `(x, p) ↦ (Σ *ᵥ x, Σ *ᵥ p)` intertwines
`noncanonicalSymplecticForm (Σᵀ * M * Σ)` with `noncanonicalSymplecticForm M`. -/
theorem isSymplectomorphism_congruenceTransform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S M : Matrix ι ι ℝ) [Invertible S] [Invertible M] :
    (@noncanonicalSymplecticForm ι _ _ (Sᵀ * M * S) (invertibleCongruence S M)).IsSymplectomorphism
      (noncanonicalSymplecticForm M) (congruenceTransformEquiv S) := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
  intro u v
  have hterm : ∀ a b : ι → ℝ,
      (S *ᵥ b) ⬝ᵥ (M *ᵥ (S *ᵥ a)) = b ⬝ᵥ ((Sᵀ * M * S) *ᵥ a) := by
    intro a b
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  simp only [congruenceTransformEquiv_apply, noncanonicalSymplecticForm_apply, hterm]

end NoncanonicalMechanics

/-! ### Incidence-Matrix Circuit Lagrangian, Constraints, and Nodal-Flux Reduction -/

section CircuitLagrangian

/-- Total capacitive and inductive energy `E_tot(q, φ)` of a circuit with incidence matrix `A`,
inductive branch map `indIdx`, and element energy functions `E_C` and `E_I`. -/
@[expose] def totalCircuitEnergy {V E C I : Type*} [Fintype V] [Fintype C] [Fintype I]
    (A : Matrix E V ℝ) (indIdx : I → E)
    (E_C : C → ℝ → ℝ) (E_I : I → ℝ → ℝ) (q : C → ℝ) (φ : V → ℝ) : ℝ :=
  (∑ e : C, E_C e (q e)) + (∑ e : I, E_I e ((A *ᵥ φ) (indIdx e)))

/-- Defining formula for `totalCircuitEnergy`. -/
theorem totalCircuitEnergy_def {V E C I : Type*} [Fintype V] [Fintype C] [Fintype I]
    (A : Matrix E V ℝ) (indIdx : I → E)
    (E_C : C → ℝ → ℝ) (E_I : I → ℝ → ℝ) (q : C → ℝ) (φ : V → ℝ) :
    totalCircuitEnergy A indIdx E_C E_I q φ =
      (∑ e : C, E_C e (q e)) + (∑ e : I, E_I e ((A *ᵥ φ) (indIdx e))) := rfl

/-- First-order circuit Lagrangian `L(q, φ, φ̇) = -E_tot(q, φ) + q ⬝ᵥ (Ω *ᵥ φ̇)` where
`Ω = A.submatrix capIdx id` is the capacitive sub-incidence matrix. -/
@[expose] def circuitLagrangian {V E C I : Type*} [Fintype V] [Fintype C] [Fintype I]
    (A : Matrix E V ℝ) (capIdx : C → E) (indIdx : I → E)
    (E_C : C → ℝ → ℝ) (E_I : I → ℝ → ℝ) (q : C → ℝ) (φ φ_dot : V → ℝ) : ℝ :=
  -totalCircuitEnergy A indIdx E_C E_I q φ + q ⬝ᵥ (A.submatrix capIdx id *ᵥ φ_dot)

/-- Defining formula for `circuitLagrangian`. -/
theorem circuitLagrangian_def {V E C I : Type*} [Fintype V] [Fintype C] [Fintype I]
    (A : Matrix E V ℝ) (capIdx : C → E) (indIdx : I → E)
    (E_C : C → ℝ → ℝ) (E_I : I → ℝ → ℝ) (q : C → ℝ) (φ φ_dot : V → ℝ) :
    circuitLagrangian A capIdx indIdx E_C E_I q φ φ_dot =
      -totalCircuitEnergy A indIdx E_C E_I q φ +
        q ⬝ᵥ (A.submatrix capIdx id *ᵥ φ_dot) := rfl

private def circuitFstCLM {V C : Type*} (e : C) : (C → ℝ) × (V → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj e).comp (ContinuousLinearMap.fst ℝ (C → ℝ) (V → ℝ))

private def circuitSndCLM {V C : Type*} (v : V) : (C → ℝ) × (V → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj v).comp (ContinuousLinearMap.snd ℝ (C → ℝ) (V → ℝ))

@[simp]
private lemma circuitFstCLM_apply {V C : Type*} (e : C) (w : (C → ℝ) × (V → ℝ)) :
    circuitFstCLM e w = w.1 e := rfl

@[simp]
private lemma circuitSndCLM_apply {V C : Type*} (v : V) (w : (C → ℝ) × (V → ℝ)) :
    circuitSndCLM v w = w.2 v := rfl

private lemma fderiv_circuitLagrangian_vel {V E C I : Type*} [Fintype V] [Fintype C] [Fintype I]
    (A : Matrix E V ℝ) (capIdx : C → E) (indIdx : I → E)
    (E_C : C → ℝ → ℝ) (E_I : I → ℝ → ℝ) (q : C → ℝ) (φ : V → ℝ) (v₀ w : (C → ℝ) × (V → ℝ)) :
    fderiv ℝ (fun v : (C → ℝ) × (V → ℝ) ↦ circuitLagrangian A capIdx indIdx E_C E_I q φ v.2)
      v₀ w = ∑ v : V, (∑ e : C, q e * A (capIdx e) v) * w.2 v := by
  let Lvel : (C → ℝ) × (V → ℝ) →L[ℝ] ℝ :=
    ∑ v : V, (∑ e : C, q e * A (capIdx e) v) • circuitSndCLM v
  have hfun : (fun v : (C → ℝ) × (V → ℝ) ↦
      circuitLagrangian A capIdx indIdx E_C E_I q φ v.2) =
      fun v ↦ -totalCircuitEnergy A indIdx E_C E_I q φ + Lvel v := by
    funext v
    simp only [circuitLagrangian_def, Lvel, sum_apply, smul_apply, circuitSndCLM_apply,
      smul_eq_mul, add_right_inj, dotProduct, Matrix.mulVec, Matrix.submatrix_apply, id_eq,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v' _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  have hd : HasFDerivAt
      (fun v : (C → ℝ) × (V → ℝ) ↦ circuitLagrangian A capIdx indIdx E_C E_I q φ v.2) Lvel v₀ := by
    rw [hfun]
    convert (hasFDerivAt_const (-totalCircuitEnergy A indIdx E_C E_I q φ) v₀).add
      Lvel.hasFDerivAt using 1
    simp
  rw [hd.fderiv]
  simp [Lvel]

private lemma fderiv_circuitLagrangian_state {V E C I : Type*} [Fintype V] [Fintype C] [Fintype I]
    (A : Matrix E V ℝ) (capIdx : C → E) (indIdx : I → E)
    {E_C : C → ℝ → ℝ} {E_I : I → ℝ → ℝ} {q₀ : C → ℝ} {φ₀ dφ : V → ℝ}
    {dE_C : C → ℝ} {dE_I : I → ℝ}
    (hEC : ∀ e : C, HasDerivAt (E_C e) (dE_C e) (q₀ e))
    (hEI : ∀ e : I, HasDerivAt (E_I e) (dE_I e) ((A *ᵥ φ₀) (indIdx e)))
    (w : (C → ℝ) × (V → ℝ)) :
    fderiv ℝ (fun z : (C → ℝ) × (V → ℝ) ↦ circuitLagrangian A capIdx indIdx E_C E_I z.1 z.2 dφ)
      (q₀, φ₀) w =
      (∑ e : C, ((A.submatrix capIdx id *ᵥ dφ) e - dE_C e) * w.1 e) -
        (∑ v : V, (∑ e : I, A (indIdx e) v * dE_I e) * w.2 v) := by
  let D_C : (C → ℝ) × (V → ℝ) →L[ℝ] ℝ := ∑ e : C, dE_C e • circuitFstCLM e
  let D_I : (C → ℝ) × (V → ℝ) →L[ℝ] ℝ :=
    ∑ e : I, dE_I e • (∑ v : V, A (indIdx e) v • circuitSndCLM v)
  let D_kin : (C → ℝ) × (V → ℝ) →L[ℝ] ℝ :=
    ∑ e : C, (A.submatrix capIdx id *ᵥ dφ) e • circuitFstCLM e
  have hdC : HasFDerivAt (fun z : (C → ℝ) × (V → ℝ) ↦ ∑ e : C, E_C e (z.1 e)) D_C (q₀, φ₀) := by
    refine HasFDerivAt.fun_sum fun e _ ↦ ?_
    exact (hEC e).comp_hasFDerivAt (q₀, φ₀) (circuitFstCLM e).hasFDerivAt
  have hdI : HasFDerivAt (fun z : (C → ℝ) × (V → ℝ) ↦ ∑ e : I, E_I e ((A *ᵥ z.2) (indIdx e)))
      D_I (q₀, φ₀) := by
    refine HasFDerivAt.fun_sum fun e _ ↦ ?_
    let L_e : (C → ℝ) × (V → ℝ) →L[ℝ] ℝ := ∑ v : V, A (indIdx e) v • circuitSndCLM v
    have hL_e (z : (C → ℝ) × (V → ℝ)) : (A *ᵥ z.2) (indIdx e) = L_e z := by
      simp [L_e, Matrix.mulVec, dotProduct]
    have hEI' : HasDerivAt (E_I e) (dE_I e) (L_e (q₀, φ₀)) := by
      rw [← hL_e (q₀, φ₀)]
      exact hEI e
    have hfun : (fun z : (C → ℝ) × (V → ℝ) ↦ E_I e ((A *ᵥ z.2) (indIdx e))) =
        fun z ↦ E_I e (L_e z) := by
      funext z
      rw [hL_e z]
    rw [hfun]
    exact hEI'.comp_hasFDerivAt (q₀, φ₀) L_e.hasFDerivAt
  have hkin (z : (C → ℝ) × (V → ℝ)) : z.1 ⬝ᵥ (A.submatrix capIdx id *ᵥ dφ) = D_kin z := by
    simp [D_kin, dotProduct, mul_comm]
  have hd : HasFDerivAt
      (fun z : (C → ℝ) × (V → ℝ) ↦ circuitLagrangian A capIdx indIdx E_C E_I z.1 z.2 dφ)
      (-(D_C + D_I) + D_kin) (q₀, φ₀) := by
    have hfun : (fun z : (C → ℝ) × (V → ℝ) ↦
        circuitLagrangian A capIdx indIdx E_C E_I z.1 z.2 dφ) =
        fun z ↦ -((∑ e : C, E_C e (z.1 e)) +
          (∑ e : I, E_I e ((A *ᵥ z.2) (indIdx e)))) + D_kin z := by
      funext z
      rw [circuitLagrangian_def, totalCircuitEnergy_def, hkin z]
    rw [hfun]
    exact (hdC.add hdI).neg.add D_kin.hasFDerivAt
  rw [hd.fderiv]
  simp only [add_apply, neg_apply, D_C, D_I, D_kin, sum_apply, smul_apply,
    circuitFstCLM_apply, circuitSndCLM_apply, smul_eq_mul, Finset.mul_sum]
  have hswap : (∑ e : I, ∑ v : V, dE_I e * (A (indIdx e) v * w.2 v)) =
      ∑ v : V, (∑ e : I, A (indIdx e) v * dE_I e) * w.2 v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  rw [hswap]
  have hcap : -(∑ e : C, dE_C e * w.1 e) + ∑ e : C, (A.submatrix capIdx id *ᵥ dφ) e * w.1 e =
      ∑ e : C, ((A.submatrix capIdx id *ᵥ dφ) e - dE_C e) * w.1 e := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  linear_combination hcap

/-- Equivalence between the capacitive and inductive circuit equations of motion and the
Euler–Lagrange stationarity conditions for `circuitLagrangian`. -/
theorem circuitEulerLagrange_iff {V E C I : Type*} [Fintype V] [Fintype C] [Fintype I]
    {A : Matrix E V ℝ} {capIdx : C → E} {indIdx : I → E}
    {E_C : C → ℝ → ℝ} {E_I : I → ℝ → ℝ}
    {q : ℝ → C → ℝ} {φ : ℝ → V → ℝ} {dq : C → ℝ} {dφ : V → ℝ}
    {dE_C : C → ℝ} {dE_I : I → ℝ} {t : ℝ}
    (hq : HasDerivAt q dq t) (hφ : HasDerivAt φ dφ t)
    (hEC : ∀ e : C, HasDerivAt (E_C e) (dE_C e) (q t e))
    (hEI : ∀ e : I, HasDerivAt (E_I e) (dE_I e) ((A *ᵥ φ t) (indIdx e))) :
    ((∀ e : C, (A.submatrix capIdx id *ᵥ dφ) e - dE_C e = 0) ∧
      (∀ v : V, ∑ e : I, A (indIdx e) v * dE_I e + ∑ e : C, A (capIdx e) v * dq e = 0)) ↔
    IsEulerLagrangeAt
      (fun (z w : (C → ℝ) × (V → ℝ)) ↦ circuitLagrangian A capIdx indIdx E_C E_I z.1 z.2 w.2)
      (fun s ↦ (q s, φ s)) t := by
  classical
  have hγ : deriv (fun s ↦ (q s, φ s)) t = (dq, dφ) := (hq.prodMk hφ).deriv
  have hvel : ∀ s w, fderiv ℝ (fun v : (C → ℝ) × (V → ℝ) ↦
      circuitLagrangian A capIdx indIdx E_C E_I (q s) (φ s) v.2)
      (deriv (fun r ↦ (q r, φ r)) s) w = ∑ v : V, (∑ e : C, q s e * A (capIdx e) v) * w.2 v :=
    fun s w ↦ fderiv_circuitLagrangian_vel A capIdx indIdx E_C E_I (q s) (φ s) _ w
  have hstate : ∀ w, fderiv ℝ (fun z : (C → ℝ) × (V → ℝ) ↦
      circuitLagrangian A capIdx indIdx E_C E_I z.1 z.2 (deriv (fun r ↦ (q r, φ r)) t).2)
      (q t, φ t) w =
      (∑ e : C, ((A.submatrix capIdx id *ᵥ dφ) e - dE_C e) * w.1 e) -
        (∑ v : V, (∑ e : I, A (indIdx e) v * dE_I e) * w.2 v) := by
    intro w
    rw [hγ]
    exact fderiv_circuitLagrangian_state A capIdx indIdx hEC hEI w
  have hq_e : ∀ e : C, HasDerivAt (fun s ↦ q s e) (dq e) t := fun e ↦ hasDerivAt_pi.mp hq e
  have hvel_deriv : ∀ w : (C → ℝ) × (V → ℝ),
      HasDerivAt (fun s ↦ ∑ v : V, (∑ e : C, q s e * A (capIdx e) v) * w.2 v)
        (∑ v : V, (∑ e : C, A (capIdx e) v * dq e) * w.2 v) t := by
    intro w
    refine HasDerivAt.fun_sum fun v _ ↦ ?_
    have hv : HasDerivAt (fun s ↦ ∑ e : C, q s e * A (capIdx e) v)
        (∑ e : C, A (capIdx e) v * dq e) t := by
      convert HasDerivAt.fun_sum fun e _ ↦ (hq_e e).mul_const (A (capIdx e) v) using 2
      ring
    exact hv.mul_const (w.2 v)
  simp_rw [isEulerLagrangeAt_def, hvel, hstate]
  constructor
  · rintro ⟨hcap, hind⟩ w
    convert hvel_deriv w using 1
    simp only [hcap, zero_mul, Finset.sum_const_zero, zero_sub]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hv := hind v
    have hneg : -(∑ e : I, A (indIdx e) v * dE_I e) = ∑ e : C, A (capIdx e) v * dq e := by
      linarith
    rw [← neg_mul, hneg]
  · intro hel
    refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
    · have he := (hvel_deriv (Pi.single e 1, 0)).unique (hel (Pi.single e 1, 0))
      simpa [Pi.single_apply] using he.symm
    · have hv := (hvel_deriv (0, Pi.single v 1)).unique (hel (0, Pi.single v 1))
      simp only [Pi.single_apply, Pi.zero_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const_zero, zero_sub] at hv
      linarith

/-- Capacitive-loop voltage constraint: any left null vector `l` of the capacitive incidence
matrix `A.submatrix capIdx id` enforces vanishing weighted sum of capacitive branch voltages. -/
theorem left_null_constraint {V E C : Type*} [Fintype V] [Fintype C]
    {A : Matrix E V ℝ} {capIdx : C → E} {l : C → ℝ}
    {dφ : V → ℝ} {dE_C : C → ℝ}
    (hl : l ᵥ* (A.submatrix capIdx id) = 0)
    (heom : ∀ e : C, (A.submatrix capIdx id *ᵥ dφ) e = dE_C e) :
    ∑ e : C, l e * dE_C e = 0 := by
  have hd : dE_C = A.submatrix capIdx id *ᵥ dφ := funext fun e ↦ (heom e).symm
  change l ⬝ᵥ dE_C = 0
  rw [hd, Matrix.dotProduct_mulVec, hl, zero_dotProduct]

/-- Inductively-shunted-island current constraint: any right null vector `r` of the capacitive
incidence matrix `A.submatrix capIdx id` enforces vanishing weighted sum of inductive node
currents. -/
theorem right_null_constraint {V E C I : Type*} [Fintype V] [Fintype C] [Fintype I]
    {A : Matrix E V ℝ} {capIdx : C → E} {indIdx : I → E}
    {r : V → ℝ} {dq : C → ℝ} {dE_I : I → ℝ}
    (hr : (A.submatrix capIdx id) *ᵥ r = 0)
    (heom : ∀ v : V, ∑ e : I, A (indIdx e) v * dE_I e + ∑ e : C, A (capIdx e) v * dq e = 0) :
    ∑ v : V, r v * (∑ e : I, A (indIdx e) v * dE_I e) = 0 := by
  have h1 : ∀ v : V, r v * (∑ e : I, A (indIdx e) v * dE_I e) =
      -(r v * (∑ e : C, A (capIdx e) v * dq e)) := by
    intro v
    have hv := heom v
    linear_combination r v * hv
  simp_rw [h1, Finset.sum_neg_distrib, neg_eq_zero]
  have hswap : (∑ v : V, r v * (∑ e : C, A (capIdx e) v * dq e)) =
      ∑ e : C, dq e * ((A.submatrix capIdx id *ᵥ r) e) := by
    simp only [Finset.mul_sum, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  rw [hswap]
  simp [hr]

/-- An indicator vector `r_v = 1_{v ∈ J}` of a vertex subset `J` whose capacitive incident weights
sum to zero on every capacitive branch is a right null vector of `A.submatrix capIdx id`. -/
theorem right_null_indicator_of_island {V E C : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix E V ℝ} {capIdx : C → E} (J : Finset V)
    (hJ : ∀ e : C, ∑ v ∈ J, A (capIdx e) v = 0) :
    (A.submatrix capIdx id) *ᵥ (fun v : V ↦ if v ∈ J then (1 : ℝ) else 0) = 0 := by
  ext e
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Pi.zero_apply]
  exact hJ e

/-- Nodal capacitance matrix `C_{uv} = ∑_e C_e Ω_{eu} Ω_{ev}` associated with a capacitive
incidence matrix `Ω` and branch capacitances `capVal`. -/
@[expose] def capacitanceMatrix {V C : Type*} [Fintype C]
    (Ω : Matrix C V ℝ) (capVal : C → ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ ∑ e : C, capVal e * Ω e u * Ω e v

/-- Entrywise formula for `capacitanceMatrix`. -/
@[simp]
theorem capacitanceMatrix_apply {V C : Type*} [Fintype C]
    (Ω : Matrix C V ℝ) (capVal : C → ℝ) (u v : V) :
    capacitanceMatrix Ω capVal u v = ∑ e : C, capVal e * Ω e u * Ω e v := rfl

/-- Symmetry of the nodal capacitance matrix. -/
theorem isSymm_capacitanceMatrix {V C : Type*} [Fintype C]
    (Ω : Matrix C V ℝ) (capVal : C → ℝ) :
    (capacitanceMatrix Ω capVal).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, capacitanceMatrix_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  ring

/-- Quadratic form nonnegativity of `capacitanceMatrix` for nonnegative branch capacitances. -/
theorem posSemidef_capacitanceMatrix {V C : Type*} [Fintype V] [Fintype C]
    (Ω : Matrix C V ℝ) {capVal : C → ℝ}
    (hcap : ∀ e : C, 0 ≤ capVal e) (v : V → ℝ) :
    0 ≤ v ⬝ᵥ (capacitanceMatrix Ω capVal *ᵥ v) := by
  have hquad : v ⬝ᵥ (capacitanceMatrix Ω capVal *ᵥ v) =
      ∑ e : C, capVal e * (∑ u : V, Ω e u * v u) ^ 2 := by
    symm
    simp only [sq, Finset.sum_mul, Finset.mul_sum, dotProduct, Matrix.mulVec,
      capacitanceMatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  rw [hquad]
  exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hcap e) (sq_nonneg _)

/-- Positive semidefiniteness of `capacitanceMatrix` in `Matrix.PosSemidef`. -/
theorem matrixPosSemidef_capacitanceMatrix {V C : Type*} [Finite V] [Fintype C]
    (Ω : Matrix C V ℝ) {capVal : C → ℝ}
    (hcap : ∀ e : C, 0 ≤ capVal e) :
    (capacitanceMatrix Ω capVal).PosSemidef := by
  classical
  obtain ⟨hfinV⟩ := nonempty_fintype V
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_capacitanceMatrix Ω capVal), fun x ↦ ?_⟩
  have h := @posSemidef_capacitanceMatrix V C hfinV _ Ω capVal hcap (fun v ↦ x v)
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum] at h
  convert h using 1
  simp only [Finsupp.sum, star_trivial]
  rw [← Finset.sum_subset (Finset.subset_univ x.support)]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ x.support)]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      ring
    · intro w _ hw
      simp [Finsupp.notMem_support_iff.mp hw]
  · intro u _ hu
    simp [Finsupp.notMem_support_iff.mp hu]

/-- Stationarity equivalence for a linear capacitor branch: `Ω *ᵥ φ̇ = q / C` holds iff
`q = C * (Ω *ᵥ φ̇)`. -/
theorem linearCap_stationarity_iff {V C : Type*} [Fintype V]
    {Ω : Matrix C V ℝ} {capVal : C → ℝ}
    (hcap : ∀ e : C, capVal e ≠ 0) (q : C → ℝ) (φ_dot : V → ℝ) :
    (∀ e : C, (Ω *ᵥ φ_dot) e - q e / capVal e = 0) ↔
      q = fun e ↦ capVal e * (Ω *ᵥ φ_dot) e := by
  constructor
  · intro h
    funext e
    have he := h e
    have hce := hcap e
    field_simp at he
    linarith
  · rintro rfl e
    have hce := hcap e
    field_simp
    ring

/-- Recovery of the standard nodal-flux Lagrangian from `circuitLagrangian` upon eliminating
linear capacitor branch charges `q_star e = capVal e * (Ω *ᵥ φ_dot) e`. -/
theorem nodalFluxLagrangian_of_linearCap {V E C I : Type*} [Fintype V] [Fintype C] [Fintype I]
    {A : Matrix E V ℝ} {capIdx : C → E} {indIdx : I → E}
    {E_C : C → ℝ → ℝ} {E_I : I → ℝ → ℝ} {capVal : C → ℝ}
    (hcap : ∀ e : C, capVal e ≠ 0)
    (hEC : ∀ e : C, ∀ q_e : ℝ, E_C e q_e = q_e ^ 2 / (2 * capVal e))
    (φ φ_dot : V → ℝ) :
    circuitLagrangian A capIdx indIdx E_C E_I
        (fun e ↦ capVal e * (A.submatrix capIdx id *ᵥ φ_dot) e) φ φ_dot =
      (1 / 2) * (φ_dot ⬝ᵥ (capacitanceMatrix (A.submatrix capIdx id) capVal *ᵥ φ_dot)) -
        ∑ e : I, E_I e ((A *ᵥ φ) (indIdx e)) := by
  have hquad : φ_dot ⬝ᵥ (capacitanceMatrix (A.submatrix capIdx id) capVal *ᵥ φ_dot) =
      ∑ e : C, capVal e * ((A.submatrix capIdx id *ᵥ φ_dot) e) ^ 2 := by
    symm
    simp only [sq, Finset.sum_mul, Finset.mul_sum, dotProduct, Matrix.mulVec,
      capacitanceMatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  rw [circuitLagrangian_def, totalCircuitEnergy_def, hquad]
  simp only [hEC, dotProduct, Finset.mul_sum]
  have hcap_sum :
      (∑ e : C, (capVal e * (A.submatrix capIdx id *ᵥ φ_dot) e *
        (A.submatrix capIdx id *ᵥ φ_dot) e -
        (capVal e * (A.submatrix capIdx id *ᵥ φ_dot) e) ^ 2 / (2 * capVal e))) =
      ∑ e : C, (1 / 2) * (capVal e * ((A.submatrix capIdx id *ᵥ φ_dot) e) ^ 2) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hce := hcap e
    field_simp
    ring
  rw [Finset.sum_sub_distrib] at hcap_sum
  linear_combination hcap_sum

end CircuitLagrangian

end Papers.arxiv_2304_08531
