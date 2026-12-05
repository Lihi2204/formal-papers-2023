module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Chao Yin, Andrew Lucas,
   "Locality bounds for quantum dynamics at low energy", arXiv:2310.02856,
   https://arxiv.org/abs/2310.02856, DOI: https://doi.org/10.1103/PhysRevB.109.094310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02856.LatticeInfrastructure

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Many-Body Lattice Kinematics, Tensor-Product Embedding, and Velocity Commutators

This module develops the `N`-particle one-dimensional lattice operators on the configuration
Hilbert space `ℓ²(Fin N → ℤ) = lp (fun _ : Fin N → ℤ ↦ ℂ) 2` in Lean under standard Lean axioms,
including the tensor-product embedding `manyBodyProductKet`, bounded kinetic and arbitrary
nonnegative potential Hamiltonians (with no upper bound on `V`), the modified discrete CCR
`[x_i, ∇_j] = δ_{ij} (i I - ∇_i)`, the repaired many-body velocity commutator
`-i [x_i, H] = v_i`, the bounded-potential Ehrenfest theorem, and the counterexample refuting the
missing factor of `i` in `main.tex` line 572 (`arXiv:2310.02856v1`).

## Main declarations

* **Many-body lattice kinematics and tensor-product embedding**:
  `manyBodyShiftEquiv`, `manyBodyDeriv`, `manyBodyLaplacian`, `manyBodyPos`,
  `manyBodyHoppingWeight`, `manyBodyProductKet`, `norm_manyBodyProductKet`,
  `manyBodyProductKet_lpKet`, `manyBodyDeriv_productKet`, `manyBodyHoppingWeight_productKet`.
* **Many-body Hamiltonians with arbitrary nonnegative potentials**:
  `manyBodyKinetic`, `manyBodyHamiltonianOp`, `manyBodyHamiltonian`,
  `isSelfAdjoint_manyBodyHamiltonianOp`, `isNonnegative_manyBodyHamiltonianOp`,
  `isSelfAdjoint_manyBodyHamiltonian`, `isNonnegative_manyBodyHamiltonian`,
  `lowEnergyProj_eq_self_of_norm_apply_le`.
* **Velocity operator, modified CCR, commutator, and Ehrenfest dynamics**:
  `manyBodyVelocity`, `manyBodyPos_manyBodyDeriv_comm`, `manyBodyPos_manyBodyKinetic_comm`,
  `hasDerivAt_manyBodyPos_boundedOp`, `hasDerivAt_manyBodyPos_boundedDiag`,
  `erratum_manyBody_commutator_missing_I_counterexample`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (lines 516–578):
* Tensor-factor operators `\nabla_i`, `x_i`, and `F_i` (lines 520–534).
* Many-body Hamiltonian `H = \sum_i (\nabla_i^\dagger)^\alpha F_i \nabla_i^\alpha + V` with
  `V \ge 0` and `[V, x_i] = 0` (lines 536–544).
* Velocity operator `v_i = \alpha (\nabla_i^\dagger)^{\alpha - 1} (\nabla_i^\dagger F_i +
  F_i \nabla_i) \nabla_i^{\alpha - 1}` and repaired commutator `-i [x_i, H] = v_i` (lines 571–576).

## Formalization Notes

* **Missing factor of `i` in the many-body position commutator** (`main.tex` line 572): the
  compiled display `[x_i, H] = \alpha (\nabla_i^\dagger)^{\alpha - 1}(\nabla_i^\dagger F_i +
  F_i \nabla_i) \nabla_i^{\alpha - 1}` omits the imaginary unit `i` (`[x_i, H] = i v_i`, i.e.,
  `-i [x_i, H] = v_i`). Refuted on `ℓ²(Fin 2 → ℤ)` by
  `erratum_manyBody_commutator_missing_I_counterexample`.
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal LinearPMap

namespace Papers.arxiv_2310_02856

/-! ### 1. Many-Body Lattice Kinematics and Tensor-Product Factor Embedding -/

section ManyBodyKinematics

private lemma ennreal_two_toReal_mb : (2 : ℝ≥0∞).toReal = 2 := by norm_num

private lemma ennreal_two_toReal_pos_mb : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private lemma memℓp_two_iff_summable_norm_sq_mb {ι : Type*} {f : ι → ℂ} :
    Memℓp f 2 ↔ Summable fun n : ι ↦ ‖f n‖ ^ 2 := by
  rw [memℓp_gen_iff ennreal_two_toReal_pos_mb]
  exact summable_congr fun n ↦ by rw [ennreal_two_toReal_mb, Real.rpow_two]

private lemma lp_norm_sq_eq_tsum_mb {ι : Type*} (ψ : lp (fun _ : ι ↦ ℂ) 2) :
    ‖ψ‖ ^ 2 = ∑' n : ι, ‖ψ n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum ennreal_two_toReal_pos_mb ψ
  rw [ennreal_two_toReal_mb, Real.rpow_two] at h
  exact h.trans (tsum_congr fun n ↦ by rw [Real.rpow_two])

/-- Coordinate shift equivalence on `N`-particle lattice configurations `Fin N → ℤ` incrementing
particle `i`'s site coordinate by `+1` (with inverse incrementing by `-1`). -/
def manyBodyShiftEquiv (N : ℕ) (i : Fin N) : (Fin N → ℤ) ≃ (Fin N → ℤ) where
  toFun n := Function.update n i (n i + 1)
  invFun n := Function.update n i (n i - 1)
  left_inv n := by
    simp only [Function.update_self, add_sub_cancel_right, Function.update_idem,
      Function.update_eq_self]
  right_inv n := by
    simp only [Function.update_self, sub_add_cancel, Function.update_idem,
      Function.update_eq_self]

/-- Forward action of `manyBodyShiftEquiv N i` on a configuration `n : Fin N → ℤ`. -/
@[simp]
theorem manyBodyShiftEquiv_apply (N : ℕ) (i : Fin N) (n : Fin N → ℤ) :
    manyBodyShiftEquiv N i n = Function.update n i (n i + 1) := (rfl)

/-- Inverse action of `manyBodyShiftEquiv N i` on a configuration `n : Fin N → ℤ`. -/
@[simp]
theorem manyBodyShiftEquiv_symm_apply (N : ℕ) (i : Fin N) (n : Fin N → ℤ) :
    (manyBodyShiftEquiv N i).symm n = Function.update n i (n i - 1) := (rfl)

/-- Bounded discrete forward derivative `∇_i = -i (S_i - I)` acting on particle `i` in the
many-body Hilbert space `ℓ²(Fin N → ℤ)`. -/
def manyBodyDeriv (N : ℕ) (i : Fin N) :
    lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2 :=
  (-Complex.I) •
    (lpShiftEquiv (manyBodyShiftEquiv N i) -
      ContinuousLinearMap.id ℂ (lp (fun _ : Fin N → ℤ ↦ ℂ) 2))

/-- Definitional unfolding of `manyBodyDeriv`. -/
theorem manyBodyDeriv_def (N : ℕ) (i : Fin N) :
    manyBodyDeriv N i =
      (-Complex.I) •
        (lpShiftEquiv (manyBodyShiftEquiv N i) -
          ContinuousLinearMap.id ℂ (lp (fun _ : Fin N → ℤ ↦ ℂ) 2)) := (rfl)

/-- Pointwise coordinate formula `(∇_i ψ)(n) = -i * (ψ (update n i (n i + 1)) - ψ n)`. -/
@[simp]
theorem manyBodyDeriv_apply (N : ℕ) (i : Fin N) (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2)
    (n : Fin N → ℤ) :
    manyBodyDeriv N i ψ n = (-Complex.I) * (ψ (Function.update n i (n i + 1)) - ψ n) := by
  change ((-Complex.I) • (lpShiftEquiv (manyBodyShiftEquiv N i) ψ - ψ)) n = _
  simp only [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sub, Pi.sub_apply, smul_eq_mul,
    lpShiftEquiv_apply, manyBodyShiftEquiv_apply]

/-- Action of `manyBodyDeriv N i` on a configuration ket `lpKet (Fin N → ℤ) n`. -/
theorem manyBodyDeriv_lpKet (N : ℕ) (i : Fin N) (n : Fin N → ℤ) :
    manyBodyDeriv N i (lpKet (Fin N → ℤ) n) =
      (-Complex.I) • (lpKet (Fin N → ℤ) (Function.update n i (n i - 1)) -
        lpKet (Fin N → ℤ) n) := by
  rw [manyBodyDeriv_def, smul_apply, sub_apply,
    lpShiftEquiv_lpKet, ContinuousLinearMap.id_apply, manyBodyShiftEquiv_symm_apply]

/-- Explicit Hilbert-space adjoint formula `∇_i† = i • (S_i⁻¹ - I)`. -/
theorem adjoint_manyBodyDeriv (N : ℕ) (i : Fin N) :
    ContinuousLinearMap.adjoint (manyBodyDeriv N i) =
      Complex.I •
        (lpShiftEquiv (manyBodyShiftEquiv N i).symm -
          ContinuousLinearMap.id ℂ (lp (fun _ : Fin N → ℤ ↦ ℂ) 2)) := by
  rw [manyBodyDeriv_def, map_smulₛₗ, map_sub, adjoint_lpShiftEquiv,
    ContinuousLinearMap.adjoint_id]
  simp

/-- Pointwise coordinate formula `(∇_i† ψ)(n) = i * (ψ (update n i (n i - 1)) - ψ n)`. -/
@[simp]
theorem adjoint_manyBodyDeriv_apply (N : ℕ) (i : Fin N) (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2)
    (n : Fin N → ℤ) :
    ContinuousLinearMap.adjoint (manyBodyDeriv N i) ψ n =
      Complex.I * (ψ (Function.update n i (n i - 1)) - ψ n) := by
  rw [adjoint_manyBodyDeriv]
  change (Complex.I • (lpShiftEquiv (manyBodyShiftEquiv N i).symm ψ - ψ)) n = _
  simp only [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sub, Pi.sub_apply, smul_eq_mul,
    lpShiftEquiv_apply, manyBodyShiftEquiv_symm_apply]

/-- Action of `adjoint (manyBodyDeriv N i)` on a configuration ket `lpKet (Fin N → ℤ) n`. -/
theorem adjoint_manyBodyDeriv_lpKet (N : ℕ) (i : Fin N) (n : Fin N → ℤ) :
    ContinuousLinearMap.adjoint (manyBodyDeriv N i) (lpKet (Fin N → ℤ) n) =
      Complex.I • (lpKet (Fin N → ℤ) (Function.update n i (n i + 1)) -
        lpKet (Fin N → ℤ) n) := by
  rw [adjoint_manyBodyDeriv, smul_apply, sub_apply,
    lpShiftEquiv_lpKet, ContinuousLinearMap.id_apply, Equiv.symm_symm, manyBodyShiftEquiv_apply]

/-- Operator-norm bound `‖manyBodyDeriv N i‖ ≤ 2`. -/
theorem norm_manyBodyDeriv_le (N : ℕ) (i : Fin N) :
    ‖manyBodyDeriv N i‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ ?_
  rw [manyBodyDeriv_def, smul_apply, norm_smul, norm_neg, Complex.norm_I,
    one_mul, sub_apply]
  calc ‖lpShiftEquiv (manyBodyShiftEquiv N i) ψ - ψ‖
      ≤ ‖lpShiftEquiv (manyBodyShiftEquiv N i) ψ‖ + ‖ψ‖ := norm_sub_le _ _
    _ = 2 * ‖ψ‖ := by rw [norm_lpShiftEquiv_apply, two_mul]

/-- `manyBodyDeriv N i` is a normal operator: `Commute (∇_i†) ∇_i`. -/
theorem commute_adjoint_manyBodyDeriv (N : ℕ) (i : Fin N) :
    Commute (ContinuousLinearMap.adjoint (manyBodyDeriv N i)) (manyBodyDeriv N i) := by
  change (ContinuousLinearMap.adjoint (manyBodyDeriv N i)).comp (manyBodyDeriv N i) =
    (manyBodyDeriv N i).comp (ContinuousLinearMap.adjoint (manyBodyDeriv N i))
  rw [adjoint_manyBodyDeriv, manyBodyDeriv_def]
  ext ψ n
  simp only [ContinuousLinearMap.comp_apply, smul_apply, sub_apply, lpShiftEquiv_apply,
    ContinuousLinearMap.id_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sub, Pi.sub_apply,
    smul_eq_mul]
  have h1 : (manyBodyShiftEquiv N i).symm (manyBodyShiftEquiv N i n) = n :=
    (manyBodyShiftEquiv N i).symm_apply_apply n
  have h2 : manyBodyShiftEquiv N i ((manyBodyShiftEquiv N i).symm n) = n :=
    (manyBodyShiftEquiv N i).apply_symm_apply n
  rw [h1, h2]
  ring

/-- Single-particle discrete derivatives on `ℓ²(Fin N → ℤ)` commute across all particle indices
`i, j : Fin N`. -/
theorem commute_manyBodyDeriv (N : ℕ) (i j : Fin N) :
    Commute (manyBodyDeriv N i) (manyBodyDeriv N j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · change (manyBodyDeriv N i).comp (manyBodyDeriv N j) =
      (manyBodyDeriv N j).comp (manyBodyDeriv N i)
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun n ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, manyBodyDeriv_apply]
    rw [Function.update_of_ne (Ne.symm hij), Function.update_of_ne hij,
      Function.update_comm hij (n i + 1) (n j + 1) n]
    ring

/-- Single-particle discrete Laplacian `Δ_i = ∇_i† ∇_i` acting on particle `i` in
`ℓ²(Fin N → ℤ)`. -/
def manyBodyLaplacian (N : ℕ) (i : Fin N) :
    lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2 :=
  (ContinuousLinearMap.adjoint (manyBodyDeriv N i)).comp (manyBodyDeriv N i)

/-- Definitional unfolding of `manyBodyLaplacian`. -/
theorem manyBodyLaplacian_def (N : ℕ) (i : Fin N) :
    manyBodyLaplacian N i =
      (ContinuousLinearMap.adjoint (manyBodyDeriv N i)).comp (manyBodyDeriv N i) := (rfl)

/-- Action of `manyBodyLaplacian N i` on a configuration ket `lpKet (Fin N → ℤ) n`:
`Δ_i |n⟩ = 2 |n⟩ - |update n i (n i + 1)⟩ - |update n i (n i - 1)⟩`. -/
theorem manyBodyLaplacian_lpKet (N : ℕ) (i : Fin N) (n : Fin N → ℤ) :
    manyBodyLaplacian N i (lpKet (Fin N → ℤ) n) =
      (2 : ℂ) • lpKet (Fin N → ℤ) n -
        lpKet (Fin N → ℤ) (Function.update n i (n i + 1)) -
        lpKet (Fin N → ℤ) (Function.update n i (n i - 1)) := by
  rw [manyBodyLaplacian_def, ContinuousLinearMap.comp_apply, manyBodyDeriv_lpKet, map_smul,
    map_sub, adjoint_manyBodyDeriv_lpKet, adjoint_manyBodyDeriv_lpKet]
  have h1 : Function.update (Function.update n i (n i - 1)) i
      (Function.update n i (n i - 1) i + 1) = n := by
    simp only [Function.update_self, sub_add_cancel, Function.update_idem, Function.update_eq_self]
  have hI : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [h1, smul_sub, smul_smul, smul_smul, hI, one_smul, one_smul]
  module

/-- Quadratic form of `(manyBodyLaplacian N i) ^ m`:
`Re ⟪ψ, (Δ_i ^ m) ψ⟫ = ‖(∇_i ^ m) ψ‖ ^ 2`. -/
theorem re_inner_manyBodyLaplacian_pow (N : ℕ) (i : Fin N) (m : ℕ)
    (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    (⟪ψ, ((manyBodyLaplacian N i) ^ m) ψ⟫_ℂ).re = ‖((manyBodyDeriv N i) ^ m) ψ‖ ^ 2 := by
  rw [manyBodyLaplacian_def, ← ContinuousLinearMap.mul_def,
    (commute_adjoint_manyBodyDeriv N i).mul_pow m, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply]
  have hadj : ContinuousLinearMap.adjoint ((manyBodyDeriv N i) ^ m) =
      (ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ m := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
  rw [← hadj, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Unbounded self-adjoint position operator `x_i` of particle `i` on `ℓ²(Fin N → ℤ)`, defined as
`lpRealDiag (fun n ↦ (n i : ℝ))` on its maximal domain. -/
@[expose] def manyBodyPos (N : ℕ) (i : Fin N) :
    lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2 :=
  lpRealDiag (fun n : Fin N → ℤ ↦ (n i : ℝ))

/-- Definitional unfolding of `manyBodyPos`. -/
theorem manyBodyPos_def (N : ℕ) (i : Fin N) :
    manyBodyPos N i = lpRealDiag (fun n : Fin N → ℤ ↦ (n i : ℝ)) := (rfl)

/-- Every `manyBodyPos N i` is densely defined and self-adjoint on `ℓ²(Fin N → ℤ)`. -/
@[simp]
theorem isSelfAdjoint_manyBodyPos (N : ℕ) (i : Fin N) :
    IsSelfAdjoint (manyBodyPos N i) :=
  isSelfAdjoint_lpRealDiag _

/-- Pointwise coordinate formula `(x_i ψ)(n) = (n i : ℂ) * ψ n` on `(manyBodyPos N i).domain`. -/
@[simp]
theorem manyBodyPos_apply (N : ℕ) (i : Fin N) (ψ : (manyBodyPos N i).domain) (n : Fin N → ℤ) :
    manyBodyPos N i ψ n = (n i : ℂ) * (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) n := by
  simpa only [manyBodyPos, Complex.ofReal_intCast] using
    lpRealDiag_apply (fun m : Fin N → ℤ ↦ (m i : ℝ)) ψ n

/-- Bounded single-particle hopping-weight multiplier `F_i` on `ℓ²(Fin N → ℤ)` multiplying
configuration `n` by `f i (n i)` for `0 ≤ a ≤ f i k ≤ b`. -/
def manyBodyHoppingWeight (N : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (i : Fin N) :
    lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2 :=
  lpBoundedDiag (fun n : Fin N → ℤ ↦ f i (n i)) ha (fun n ↦ hfa i (n i)) (fun n ↦ hfb i (n i))

/-- Definitional unfolding of `manyBodyHoppingWeight`. -/
theorem manyBodyHoppingWeight_def (N : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (i : Fin N) :
    manyBodyHoppingWeight N f ha hfa hfb i =
      lpBoundedDiag (fun n : Fin N → ℤ ↦ f i (n i)) ha
        (fun n ↦ hfa i (n i)) (fun n ↦ hfb i (n i)) := (rfl)

/-- Pointwise coordinate evaluation of `manyBodyHoppingWeight`. -/
@[simp]
theorem manyBodyHoppingWeight_apply (N : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (i : Fin N)
    (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) (n : Fin N → ℤ) :
    manyBodyHoppingWeight N f ha hfa hfb i ψ n = (f i (n i) : ℂ) * ψ n :=
  lpBoundedDiag_apply (fun m : Fin N → ℤ ↦ f i (m i)) ha
    (fun m ↦ hfa i (m i)) (fun m ↦ hfb i (m i)) ψ n

/-- `manyBodyHoppingWeight` is self-adjoint. -/
@[simp]
theorem isSelfAdjoint_manyBodyHoppingWeight (N : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (i : Fin N) :
    IsSelfAdjoint (manyBodyHoppingWeight N f ha hfa hfb i) :=
  isSelfAdjoint_lpBoundedDiag ..

/-- Operator-norm bound `‖manyBodyHoppingWeight ... i‖ ≤ max b 0`. -/
theorem norm_manyBodyHoppingWeight_le (N : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (i : Fin N) :
    ‖manyBodyHoppingWeight N f ha hfa hfb i‖ ≤ max b 0 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right b 0) fun ψ ↦ ?_
  calc ‖manyBodyHoppingWeight N f ha hfa hfb i ψ‖
      ≤ ‖((max b 0 : ℝ) : ℂ) • ψ‖ := by
        refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun n ↦ ?_
        have hfn0 : 0 ≤ f i (n i) := ha.trans (hfa i (n i))
        have hfnb : f i (n i) ≤ max b 0 := (hfb i (n i)).trans (le_max_left b 0)
        simp only [manyBodyHoppingWeight_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hfn0,
          Real.norm_of_nonneg (le_max_right b 0)]
        exact mul_le_mul_of_nonneg_right hfnb (norm_nonneg _)
    _ = max b 0 * ‖ψ‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_max_right b 0)]

private lemma summable_and_tsum_prod_fin :
    ∀ {N : ℕ} (g : Fin N → ℤ → ℝ), (∀ i k, 0 ≤ g i k) → (∀ i, Summable (g i)) →
      Summable (fun n : Fin N → ℤ ↦ ∏ i : Fin N, g i (n i)) ∧
        ∑' n : Fin N → ℤ, ∏ i : Fin N, g i (n i) = ∏ i : Fin N, ∑' k : ℤ, g i k
  | 0, g, _, _ => by
      have h0 : ∀ n : Fin 0 → ℤ, n ≠ 0 → (∏ i : Fin 0, g i (n i)) = 0 :=
        fun n hn ↦ False.elim (hn (Subsingleton.elim n 0))
      exact ⟨(hasSum_single 0 h0).summable, by rw [tsum_eq_single 0 h0]; simp⟩
  | N + 1, g, hg0, hsum => by
      have ih := summable_and_tsum_prod_fin (fun j : Fin N ↦ g j.succ)
        (fun j k ↦ hg0 j.succ k) (fun j ↦ hsum j.succ)
      let e : (ℤ × (Fin N → ℤ)) ≃ (Fin (N + 1) → ℤ) := Fin.consEquiv (fun _ ↦ ℤ)
      have hprod_sum :
          Summable (fun p : ℤ × (Fin N → ℤ) ↦ g 0 p.1 * ∏ j : Fin N, g j.succ (p.2 j)) :=
        (hsum 0).mul_of_nonneg ih.1 (fun k ↦ hg0 0 k)
          (fun tail ↦ Finset.prod_nonneg fun j _ ↦ hg0 j.succ (tail j))
      have hcomp :
          (fun p : ℤ × (Fin N → ℤ) ↦ ∏ i : Fin (N + 1), g i (e p i)) =
            fun p : ℤ × (Fin N → ℤ) ↦ g 0 p.1 * ∏ j : Fin N, g j.succ (p.2 j) := by
        funext p
        rw [Fin.prod_univ_succ]
        simp [e, Fin.consEquiv_apply]
      have hsumm : Summable (fun n : Fin (N + 1) → ℤ ↦ ∏ i : Fin (N + 1), g i (n i)) := by
        rw [← e.summable_iff]
        change Summable (fun p : ℤ × (Fin N → ℤ) ↦ ∏ i : Fin (N + 1), g i (e p i))
        rwa [hcomp]
      refine ⟨hsumm, ?_⟩
      rw [← e.tsum_eq, hcomp, ← (hsum 0).tsum_mul_tsum ih.1 hprod_sum, ih.2, Fin.prod_univ_succ]

/-- Tensor-product embedding `⨂_{i : Fin N} ψ_i` of `N` single-particle states in `ℓ²(ℤ)` into the
many-body Hilbert space `ℓ²(Fin N → ℤ)`, sending configuration `n` to `∏ i, ψ i (n i)`. -/
def manyBodyProductKet {N : ℕ} (ψ : Fin N → lp (fun _ : ℤ ↦ ℂ) 2) :
    lp (fun _ : Fin N → ℤ ↦ ℂ) 2 :=
  ⟨fun n : Fin N → ℤ ↦ ∏ i : Fin N, ψ i (n i), by
    change Memℓp (E := fun _ : Fin N → ℤ ↦ ℂ) (fun n : Fin N → ℤ ↦ ∏ i : Fin N, ψ i (n i)) 2
    rw [memℓp_two_iff_summable_norm_sq_mb]
    have hprod := summable_and_tsum_prod_fin (fun i k ↦ ‖ψ i k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (fun i ↦ memℓp_two_iff_summable_norm_sq_mb.mp (lp.memℓp (ψ i)))
    exact hprod.1.congr fun n ↦ by rw [norm_prod, Finset.prod_pow]⟩

/-- Coordinate evaluation of the tensor-product state `manyBodyProductKet ψ`. -/
@[simp]
theorem manyBodyProductKet_apply {N : ℕ} (ψ : Fin N → lp (fun _ : ℤ ↦ ℂ) 2) (n : Fin N → ℤ) :
    manyBodyProductKet ψ n = ∏ i : Fin N, ψ i (n i) := (rfl)

/-- Norm multiplicativity `‖⨂_i ψ_i‖ = ∏_i ‖ψ_i‖` for tensor-product states in `ℓ²(Fin N → ℤ)`. -/
theorem norm_manyBodyProductKet {N : ℕ} (ψ : Fin N → lp (fun _ : ℤ ↦ ℂ) 2) :
    ‖manyBodyProductKet ψ‖ = ∏ i : Fin N, ‖ψ i‖ := by
  have hprod := summable_and_tsum_prod_fin (fun i k ↦ ‖ψ i k‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (fun i ↦ memℓp_two_iff_summable_norm_sq_mb.mp (lp.memℓp (ψ i)))
  refine (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)).mp ?_
  have hlhs : ‖manyBodyProductKet ψ‖ ^ 2 = ∑' n : Fin N → ℤ, ∏ i : Fin N, ‖ψ i (n i)‖ ^ 2 := by
    refine (lp_norm_sq_eq_tsum_mb (manyBodyProductKet ψ)).trans (tsum_congr fun n ↦ ?_)
    rw [manyBodyProductKet_apply, norm_prod, Finset.prod_pow]
  rw [hlhs, hprod.2, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ ↦ (lp_norm_sq_eq_tsum_mb (ψ i)).symm

/-- Inner-product multiplicativity `⟪⨂_i ψ_i, ⨂_i φ_i⟫ = ∏_i ⟪ψ_i, φ_i⟫` for tensor-product
states. -/
theorem inner_manyBodyProductKet {N : ℕ} (ψ φ : Fin N → lp (fun _ : ℤ ↦ ℂ) 2) :
    ⟪manyBodyProductKet ψ, manyBodyProductKet φ⟫_ℂ = ∏ i : Fin N, ⟪ψ i, φ i⟫_ℂ := by
  induction N with
  | zero =>
      rw [lp.inner_eq_tsum, tsum_eq_single (0 : Fin 0 → ℤ)
        (fun n hn ↦ False.elim (hn (Subsingleton.elim n 0)))]
      simp
  | succ N ih =>
      let e : (ℤ × (Fin N → ℤ)) ≃ (Fin (N + 1) → ℤ) := Fin.consEquiv (fun _ ↦ ℤ)
      rw [lp.inner_eq_tsum, ← e.tsum_eq]
      have hterm :
          (fun p : ℤ × (Fin N → ℤ) ↦
              ⟪manyBodyProductKet ψ (e p), manyBodyProductKet φ (e p)⟫_ℂ) =
            fun p : ℤ × (Fin N → ℤ) ↦
              ⟪ψ 0 p.1, φ 0 p.1⟫_ℂ *
                ⟪manyBodyProductKet (fun j : Fin N ↦ ψ j.succ) p.2,
                  manyBodyProductKet (fun j : Fin N ↦ φ j.succ) p.2⟫_ℂ := by
        funext p
        simp only [manyBodyProductKet_apply, RCLike.inner_apply, Fin.prod_univ_succ,
          map_mul, map_prod, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
        ring
      have hs0 : Summable (fun k : ℤ ↦ ‖⟪ψ 0 k, φ 0 k⟫_ℂ‖) := by
        have h := lp.summable_inner (𝕜 := ℂ) (ψ 0) (φ 0)
        exact h.norm
      have hs_tail :
          Summable (fun tail : Fin N → ℤ ↦
            ‖⟪manyBodyProductKet (fun j : Fin N ↦ ψ j.succ) tail,
              manyBodyProductKet (fun j : Fin N ↦ φ j.succ) tail⟫_ℂ‖) :=
        (lp.summable_inner (𝕜 := ℂ)
          (manyBodyProductKet (fun j : Fin N ↦ ψ j.succ))
          (manyBodyProductKet (fun j : Fin N ↦ φ j.succ))).norm
      rw [hterm, ← tsum_mul_tsum_of_summable_norm hs0 hs_tail, ← lp.inner_eq_tsum,
        ← lp.inner_eq_tsum, ih (fun j ↦ ψ j.succ) (fun j ↦ φ j.succ), Fin.prod_univ_succ]

/-- Basis compatibility: the tensor product of single-site kets `|n_i⟩` is the configuration ket
`|n⟩ = lpKet (Fin N → ℤ) n`. -/
theorem manyBodyProductKet_lpKet {N : ℕ} (n : Fin N → ℤ) :
    manyBodyProductKet (fun i : Fin N ↦ lpKet ℤ (n i)) = lpKet (Fin N → ℤ) n := by
  ext m
  simp only [manyBodyProductKet_apply, lpKet_apply]
  by_cases hmn : m = n
  · subst hmn
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hmn h))]
    have hex : ∃ i : Fin N, m i ≠ n i := by
      by_contra hall
      push Not at hall
      exact hmn (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Single-particle discrete derivative on `ℓ²(ℤ)` used to state tensor-factor compatibility of
`manyBodyDeriv N i`. -/
def singleParticleDeriv :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  (-Complex.I) • (lpShiftEquiv (Equiv.addRight (1 : ℤ)) -
    ContinuousLinearMap.id ℂ (lp (fun _ : ℤ ↦ ℂ) 2))

/-- Pointwise coordinate formula for `singleParticleDeriv`. -/
@[simp]
theorem singleParticleDeriv_apply (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (k : ℤ) :
    singleParticleDeriv ψ k = (-Complex.I) * (ψ (k + 1) - ψ k) := by
  change ((-Complex.I) • (lpShiftEquiv (Equiv.addRight (1 : ℤ)) ψ - ψ)) k = _
  simp only [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sub, Pi.sub_apply, smul_eq_mul,
    lpShiftEquiv_apply, Equiv.coe_addRight]

/-- Tensor-factor action of `manyBodyDeriv N i`: it acts solely on tensor factor `i` as
`singleParticleDeriv`, leaving all other factors unchanged (`I^{⊗(i-1)} ⊗ ∇ ⊗ I^{⊗(N-i)}`). -/
theorem manyBodyDeriv_productKet {N : ℕ} (i : Fin N) (ψ : Fin N → lp (fun _ : ℤ ↦ ℂ) 2) :
    manyBodyDeriv N i (manyBodyProductKet ψ) =
      manyBodyProductKet (Function.update ψ i (singleParticleDeriv (ψ i))) := by
  ext n
  simp only [manyBodyDeriv_apply, manyBodyProductKet_apply]
  have hsplit (u : Fin N → lp (fun _ : ℤ ↦ ℂ) 2) (m : Fin N → ℤ) :
      ∏ j : Fin N, u j (m j) =
        u i (m i) * ∏ j ∈ Finset.univ.erase i, u j (m j) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ u j (m j)) (Finset.mem_univ i)).symm
  rw [hsplit ψ (Function.update n i (n i + 1)), hsplit ψ n,
    hsplit (Function.update ψ i (singleParticleDeriv (ψ i))) n]
  have hprod_n :
      ∏ j ∈ Finset.univ.erase i, ψ j (Function.update n i (n i + 1) j) =
        ∏ j ∈ Finset.univ.erase i, ψ j (n j) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hprod_ψ :
      ∏ j ∈ Finset.univ.erase i, Function.update ψ i (singleParticleDeriv (ψ i)) j (n j) =
        ∏ j ∈ Finset.univ.erase i, ψ j (n j) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Function.update_self, Function.update_self, hprod_n, hprod_ψ, singleParticleDeriv_apply]
  ring

/-- Tensor-factor action of `manyBodyHoppingWeight`: `F_i` acts solely on tensor factor `i` as the
single-particle diagonal operator `lpBoundedDiag (f i)`, matching `\label{eqn:fmanybod}`. -/
theorem manyBodyHoppingWeight_productKet {N : ℕ} (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (i : Fin N)
    (ψ : Fin N → lp (fun _ : ℤ ↦ ℂ) 2) :
    manyBodyHoppingWeight N f ha hfa hfb i (manyBodyProductKet ψ) =
      manyBodyProductKet
        (Function.update ψ i (lpBoundedDiag (f i) ha (hfa i) (hfb i) (ψ i))) := by
  ext n
  simp only [manyBodyHoppingWeight_apply, manyBodyProductKet_apply]
  have hsplit (u : Fin N → lp (fun _ : ℤ ↦ ℂ) 2) :
      ∏ j : Fin N, u j (n j) =
        u i (n i) * ∏ j ∈ Finset.univ.erase i, u j (n j) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ u j (n j)) (Finset.mem_univ i)).symm
  rw [hsplit ψ, hsplit (Function.update ψ i (lpBoundedDiag (f i) ha (hfa i) (hfb i) (ψ i)))]
  have hprod_ψ :
      ∏ j ∈ Finset.univ.erase i,
          Function.update ψ i (lpBoundedDiag (f i) ha (hfa i) (hfb i) (ψ i)) j (n j) =
        ∏ j ∈ Finset.univ.erase i, ψ j (n j) :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Function.update_self, hprod_ψ, lpBoundedDiag_apply, mul_assoc]

end ManyBodyKinematics

/-! ### 2. Many-Body Hamiltonians with Arbitrary Nonnegative Potentials -/

section ManyBodyHamiltonian

/-- Bounded `N`-particle lattice kinetic operator
`K = ∑_{i : Fin N} (∇_i†)^α F_i ∇_i^α` on `ℓ²(Fin N → ℤ)`. -/
def manyBodyKinetic (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) :
    lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2 :=
  ∑ i : Fin N,
    ((ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ α).comp
      ((manyBodyHoppingWeight N f ha hfa hfb i).comp ((manyBodyDeriv N i) ^ α))

/-- Definitional unfolding of `manyBodyKinetic`. -/
theorem manyBodyKinetic_def (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) :
    manyBodyKinetic N α f ha hfa hfb =
      ∑ i : Fin N,
        ((ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ α).comp
          ((manyBodyHoppingWeight N f ha hfa hfb i).comp ((manyBodyDeriv N i) ^ α)) := (rfl)

/-- `manyBodyKinetic` is self-adjoint on `ℓ²(Fin N → ℤ)`. -/
@[simp]
theorem isSelfAdjoint_manyBodyKinetic (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) :
    IsSelfAdjoint (manyBodyKinetic N α f ha hfa hfb) := by
  rw [manyBodyKinetic_def, IsSelfAdjoint, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hadj_pow : ContinuousLinearMap.adjoint ((manyBodyDeriv N i) ^ α) =
      (ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ α := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
  have hadj_adj :
      ContinuousLinearMap.adjoint ((ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ α) =
        (manyBodyDeriv N i) ^ α := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_adjoint]
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp,
    (isSelfAdjoint_manyBodyHoppingWeight N f ha hfa hfb i).adjoint_eq,
    hadj_pow, hadj_adj, ContinuousLinearMap.comp_assoc]

/-- Quadratic-form decomposition of `manyBodyKinetic` into single-particle kinetic energies. -/
theorem inner_manyBodyKinetic_eq_sum (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    ⟪ψ, manyBodyKinetic N α f ha hfa hfb ψ⟫_ℂ =
      ∑ i : Fin N,
        ⟪((manyBodyDeriv N i) ^ α) ψ,
          manyBodyHoppingWeight N f ha hfa hfb i (((manyBodyDeriv N i) ^ α) ψ)⟫_ℂ := by
  rw [manyBodyKinetic_def, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hadj : ContinuousLinearMap.adjoint ((manyBodyDeriv N i) ^ α) =
      (ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ α := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hadj,
    ContinuousLinearMap.adjoint_inner_right]

/-- Single-particle kinetic energy lower bound:
`∑_i a * Re ⟪ψ, (Δ_i ^ α) ψ⟫ ≤ Re ⟪ψ, manyBodyKinetic ψ⟫`. -/
theorem sum_mul_re_inner_manyBodyLaplacian_le_kinetic (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b)
    (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    ∑ i : Fin N, a * (⟪ψ, ((manyBodyLaplacian N i) ^ α) ψ⟫_ℂ).re ≤
      (⟪ψ, manyBodyKinetic N α f ha hfa hfb ψ⟫_ℂ).re := by
  rw [inner_manyBodyKinetic_eq_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [re_inner_manyBodyLaplacian_pow]
  exact (re_inner_lpBoundedDiag_bounds (fun n : Fin N → ℤ ↦ f i (n i)) ha
    (fun n ↦ hfa i (n i)) (fun n ↦ hfb i (n i)) (((manyBodyDeriv N i) ^ α) ψ)).1

/-- Nonnegativity of the quadratic form of `manyBodyKinetic`. -/
theorem re_inner_manyBodyKinetic_nonneg (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    0 ≤ (⟪ψ, manyBodyKinetic N α f ha hfa hfb ψ⟫_ℂ).re := by
  refine le_trans ?_ (sum_mul_re_inner_manyBodyLaplacian_le_kinetic N α f ha hfa hfb ψ)
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [re_inner_manyBodyLaplacian_pow]
  exact mul_nonneg ha (sq_nonneg _)

private lemma norm_op_pow_le_two_pow {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} (hT : ‖T‖ ≤ 2) (m : ℕ) : ‖T ^ m‖ ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero =>
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ by simp
  | succ m ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hT ih (norm_nonneg _) zero_le_two)

/-- Operator-norm bound `‖manyBodyKinetic N α f ...‖ ≤ N * max b 0 * 4 ^ α`. -/
theorem norm_manyBodyKinetic_le (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) :
    ‖manyBodyKinetic N α f ha hfa hfb‖ ≤ (N : ℝ) * max b 0 * (4 : ℝ) ^ α := by
  rw [manyBodyKinetic_def]
  refine (norm_sum_le Finset.univ _).trans ?_
  have hterm (i : Fin N) :
      ‖((ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ α).comp
          ((manyBodyHoppingWeight N f ha hfa hfb i).comp ((manyBodyDeriv N i) ^ α))‖ ≤
        max b 0 * (4 : ℝ) ^ α := by
    have hD : ‖manyBodyDeriv N i‖ ≤ 2 := norm_manyBodyDeriv_le N i
    have hDadj : ‖ContinuousLinearMap.adjoint (manyBodyDeriv N i)‖ ≤ 2 := by
      rw [← ContinuousLinearMap.star_eq_adjoint, norm_star]
      exact hD
    have hpow : ‖(manyBodyDeriv N i) ^ α‖ ≤ (2 : ℝ) ^ α := norm_op_pow_le_two_pow hD α
    have hpow_adj : ‖(ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ α‖ ≤ (2 : ℝ) ^ α :=
      norm_op_pow_le_two_pow hDadj α
    have hF : ‖manyBodyHoppingWeight N f ha hfa hfb i‖ ≤ max b 0 :=
      norm_manyBodyHoppingWeight_le N f ha hfa hfb i
    calc ‖((ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ α).comp
            ((manyBodyHoppingWeight N f ha hfa hfb i).comp ((manyBodyDeriv N i) ^ α))‖
        ≤ ‖(ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ α‖ *
            ‖(manyBodyHoppingWeight N f ha hfa hfb i).comp ((manyBodyDeriv N i) ^ α)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ α‖ *
            (‖manyBodyHoppingWeight N f ha hfa hfb i‖ * ‖(manyBodyDeriv N i) ^ α‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (2 : ℝ) ^ α * (max b 0 * (2 : ℝ) ^ α) :=
          mul_le_mul hpow_adj
            (mul_le_mul hF hpow (norm_nonneg _) (le_max_right b 0))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = max b 0 * (4 : ℝ) ^ α := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  calc ∑ i : Fin N,
        ‖((ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ α).comp
          ((manyBodyHoppingWeight N f ha hfa hfb i).comp ((manyBodyDeriv N i) ^ α))‖
      ≤ ∑ _ : Fin N, max b 0 * (4 : ℝ) ^ α := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (N : ℝ) * max b 0 * (4 : ℝ) ^ α := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- General many-body lattice Hamiltonian `H = K + V` on `ℓ²(Fin N → ℤ)` for an arbitrary partial
operator `V : ℓ²(Fin N → ℤ) →ₗ.[ℂ] ℓ²(Fin N → ℤ)` (no boundedness assumption on `V`), formed via
`boundedAddUnbounded`. -/
@[expose] def manyBodyHamiltonianOp (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b)
    (V : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2 :=
  boundedAddUnbounded (manyBodyKinetic N α f ha hfa hfb) V

/-- Definitional unfolding of `manyBodyHamiltonianOp`. -/
theorem manyBodyHamiltonianOp_def (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b)
    (V : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    manyBodyHamiltonianOp N α f ha hfa hfb V =
      boundedAddUnbounded (manyBodyKinetic N α f ha hfa hfb) V := (rfl)

/-- Domain of `manyBodyHamiltonianOp` equals `V.domain`. -/
@[simp]
theorem manyBodyHamiltonianOp_domain (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b)
    (V : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    (manyBodyHamiltonianOp N α f ha hfa hfb V).domain = V.domain := (rfl)

/-- Evaluation of `manyBodyHamiltonianOp` on `u : V.domain`. -/
@[simp]
theorem manyBodyHamiltonianOp_apply (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b)
    (V : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2) (u : V.domain) :
    manyBodyHamiltonianOp N α f ha hfa hfb V u =
      manyBodyKinetic N α f ha hfa hfb (u : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) + V u := (rfl)

/-- Self-adjointness of `manyBodyHamiltonianOp` for any densely defined self-adjoint `V`. -/
theorem isSelfAdjoint_manyBodyHamiltonianOp (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b)
    {V : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2}
    (hV_sa : IsSelfAdjoint V) (hV_dense : Dense (V.domain : Set (lp (fun _ : Fin N → ℤ ↦ ℂ) 2))) :
    IsSelfAdjoint (manyBodyHamiltonianOp N α f ha hfa hfb V) :=
  isSelfAdjoint_boundedAddUnbounded (isSelfAdjoint_manyBodyKinetic N α f ha hfa hfb) hV_sa hV_dense

/-- Nonnegativity of `manyBodyHamiltonianOp` for any nonnegative potential operator `V`. -/
theorem isNonnegative_manyBodyHamiltonianOp (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b)
    {V : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2}
    (hV_nn : V.IsNonnegative) :
    (manyBodyHamiltonianOp N α f ha hfa hfb V).IsNonnegative :=
  isNonnegative_boundedAddUnbounded (re_inner_manyBodyKinetic_nonneg N α f ha hfa hfb) hV_nn

/-- Many-body lattice Hamiltonian `H = ∑_i (∇_i†)^α F_i ∇_i^α + V(x_1, …, x_N)` for an arbitrary
real-valued configuration potential `V : (Fin N → ℤ) → ℝ`
(with zero boundedness assumption on `V`). -/
@[expose] def manyBodyHamiltonian (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (V : (Fin N → ℤ) → ℝ) :
    lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2 :=
  manyBodyHamiltonianOp N α f ha hfa hfb (lpRealDiag V)

/-- Definitional unfolding of `manyBodyHamiltonian`. -/
theorem manyBodyHamiltonian_def (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (V : (Fin N → ℤ) → ℝ) :
    manyBodyHamiltonian N α f ha hfa hfb V =
      manyBodyHamiltonianOp N α f ha hfa hfb (lpRealDiag V) := (rfl)

/-- Self-adjointness of `manyBodyHamiltonian` for any real configuration potential `V`. -/
@[simp]
theorem isSelfAdjoint_manyBodyHamiltonian (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (V : (Fin N → ℤ) → ℝ) :
    IsSelfAdjoint (manyBodyHamiltonian N α f ha hfa hfb V) :=
  isSelfAdjoint_manyBodyHamiltonianOp N α f ha hfa hfb (isSelfAdjoint_lpRealDiag V)
    (dense_lpRealDiag_domain V)

/-- Nonnegativity of `manyBodyHamiltonian` for any pointwise nonnegative configuration potential
`V : (Fin N → ℤ) → ℝ`. -/
theorem isNonnegative_manyBodyHamiltonian (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) {V : (Fin N → ℤ) → ℝ}
    (hV : ∀ n, 0 ≤ V n) :
    (manyBodyHamiltonian N α f ha hfa hfb V).IsNonnegative :=
  isNonnegative_manyBodyHamiltonianOp N α f ha hfa hfb (isNonnegative_lpRealDiag hV)

/-- When `V = 0`, `manyBodyHamiltonian` coincides with the everywhere-defined bounded operator
`(manyBodyKinetic ...).toPMap ⊤`. -/
theorem manyBodyHamiltonian_zero_eq_toPMap_top (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) :
    manyBodyHamiltonian N α f ha hfa hfb (fun _ ↦ 0) =
      ((manyBodyKinetic N α f ha hfa hfb :
        lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2).toPMap ⊤) := by
  have hdom : (lpRealDiag (fun _ : Fin N → ℤ ↦ (0 : ℝ))).domain = ⊤ := by
    ext ψ
    simp only [Submodule.mem_top, iff_true, mem_lpRealDiag_domain_iff,
      Complex.ofReal_zero, zero_mul]
    exact zero_memℓp
  refine LinearPMap.ext hdom fun x hx _ ↦ ?_
  ext n
  let u : (lpRealDiag (fun _ : Fin N → ℤ ↦ (0 : ℝ))).domain := ⟨x, hx⟩
  change (manyBodyKinetic N α f ha hfa hfb x + lpRealDiag (fun _ ↦ 0) u) n =
    manyBodyKinetic N α f ha hfa hfb x n
  simp [lpRealDiag_apply]

/-- **Spectral cutoff identity above an operator-norm bound**: if a self-adjoint operator
`H : ℋ →ₗ.[ℂ] ℋ` satisfies `‖H u‖ ≤ M * ‖u‖` for all `u : H.domain` and `M ≤ ε`, then
`lowEnergyProj H hH ε = id`. -/
theorem lowEnergyProj_eq_self_of_norm_apply_le {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] {H : ℋ →ₗ.[ℂ] ℋ} (hH : IsSelfAdjoint H)
    {M ε : ℝ} (hM : 0 ≤ M) (hMε : M ≤ ε)
    (hbound : ∀ u : H.domain, ‖H u‖ ≤ M * ‖(u : ℋ)‖) (ψ : ℋ) :
    lowEnergyProj H hH ε ψ = ψ := by
  set P := H.realSpectralPVM hH
  have hIoi : P.proj (Set.Ioi ε) measurableSet_Ioi = 0 := by
    refine H.realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hH measurableSet_Ioi ?_
    rw [Set.disjoint_left]
    intro μ (hμ : ε < μ) hspec
    have hμM : M < μ := lt_of_le_of_lt hMε hμ
    have hres : (μ : ℂ) ∈ H.resolventSet := by
      refine hH.mem_resolventSet_of_norm_le (c := μ - M) (sub_pos.mpr hμM) fun u ↦ ?_
      have htri : (μ : ℝ) * ‖(u : ℋ)‖ - ‖H u‖ ≤ ‖(μ : ℂ) • (u : ℋ) - H u‖ := by
        have h1 := norm_sub_norm_le ((μ : ℂ) • (u : ℋ)) (H u)
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hM.trans hμM.le)] at h1
        exact h1
      have hbu := hbound u
      nlinarith
    exact (H.mem_spectrum_iff (μ : ℂ)).mp hspec hres
  have hunion : (Set.univ : Set ℝ) = Set.Iic ε ∪ Set.Ioi ε := (Set.Iic_union_Ioi).symm
  have hdisj : Disjoint (Set.Iic ε) (Set.Ioi ε) := Set.Iic_disjoint_Ioi le_rfl
  have hsum := congrArg (fun T : ℋ →L[ℂ] ℋ ↦ T ψ)
    (P.proj_union measurableSet_Iic measurableSet_Ioi hdisj)
  have huniv :
      P.proj (Set.Iic ε ∪ Set.Ioi ε) (measurableSet_Iic.union measurableSet_Ioi) ψ = ψ := by
    rw [P.proj_congr hunion.symm (measurableSet_Iic.union measurableSet_Ioi) MeasurableSet.univ,
      P.proj_univ, ContinuousLinearMap.id_apply]
  rw [huniv, add_apply, hIoi, zero_apply, add_zero, ← lowEnergyProj_def] at hsum
  exact hsum.symm

end ManyBodyHamiltonian

/-! ### 3. Velocity Operator, Modified CCR, Commutator, and Ehrenfest Theorem -/

section VelocityAndEhrenfest

/-- Many-body single-particle velocity operator
`v_i = α (∇_i†)^{α - 1} (∇_i† F_i + F_i ∇_i) ∇_i^{α - 1}` on `ℓ²(Fin N → ℤ)`. -/
def manyBodyVelocity (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (i : Fin N) :
    lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2 :=
  (α : ℂ) •
    (((ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ (α - 1)).comp
      ((((ContinuousLinearMap.adjoint (manyBodyDeriv N i)).comp
          (manyBodyHoppingWeight N f ha hfa hfb i)) +
        ((manyBodyHoppingWeight N f ha hfa hfb i).comp (manyBodyDeriv N i))).comp
        ((manyBodyDeriv N i) ^ (α - 1))))

/-- Definitional unfolding of `manyBodyVelocity`. -/
theorem manyBodyVelocity_def (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (i : Fin N) :
    manyBodyVelocity N α f ha hfa hfb i =
      (α : ℂ) •
        (((ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ (α - 1)).comp
          ((((ContinuousLinearMap.adjoint (manyBodyDeriv N i)).comp
               (manyBodyHoppingWeight N f ha hfa hfb i)) +
            ((manyBodyHoppingWeight N f ha hfa hfb i).comp (manyBodyDeriv N i))).comp
            ((manyBodyDeriv N i) ^ (α - 1)))) := (rfl)

/-- Every `manyBodyVelocity` operator is self-adjoint on `ℓ²(Fin N → ℤ)`. -/
@[simp]
theorem isSelfAdjoint_manyBodyVelocity (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (i : Fin N) :
    IsSelfAdjoint (manyBodyVelocity N α f ha hfa hfb i) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ← ContinuousLinearMap.star_eq_adjoint,
    manyBodyVelocity_def]
  have hα_star : star (α : ℂ) = (α : ℂ) := by simp
  have hadj_pow : ContinuousLinearMap.adjoint ((manyBodyDeriv N i) ^ (α - 1)) =
      (ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ (α - 1) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
  have hadj_adj :
      ContinuousLinearMap.adjoint
          ((ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ (α - 1)) =
        (manyBodyDeriv N i) ^ (α - 1) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_adjoint]
  simp only [star_smul, hα_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, map_add, ContinuousLinearMap.adjoint_adjoint,
    (isSelfAdjoint_manyBodyHoppingWeight N f ha hfa hfb i).adjoint_eq,
    hadj_pow, hadj_adj, ContinuousLinearMap.comp_assoc, add_comm]

/-- Quadratic-form identity for `manyBodyVelocity`:
`⟪ψ, v_i ψ⟫ = α * (⟪∇_i^α ψ, F_i (∇_i^{α - 1} ψ)⟫ + ⟪∇_i^{α - 1} ψ, F_i (∇_i^α ψ)⟫)` for
`1 ≤ α`. -/
theorem inner_manyBodyVelocity_eq (N : ℕ) {α : ℕ} (hα : 1 ≤ α) (f : Fin N → ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (i : Fin N)
    (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    ⟪ψ, manyBodyVelocity N α f ha hfa hfb i ψ⟫_ℂ =
      (α : ℂ) *
        (⟪((manyBodyDeriv N i) ^ α) ψ,
            manyBodyHoppingWeight N f ha hfa hfb i (((manyBodyDeriv N i) ^ (α - 1)) ψ)⟫_ℂ +
          ⟪((manyBodyDeriv N i) ^ (α - 1)) ψ,
            manyBodyHoppingWeight N f ha hfa hfb i (((manyBodyDeriv N i) ^ α) ψ)⟫_ℂ) := by
  have hadj_pow (m : ℕ) :
      ContinuousLinearMap.adjoint ((manyBodyDeriv N i) ^ m) =
        (ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ m := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
  have hpow_succ : (manyBodyDeriv N i) ^ α =
      (manyBodyDeriv N i).comp ((manyBodyDeriv N i) ^ (α - 1)) := by
    conv_lhs => rw [show α = (α - 1) + 1 by omega, pow_succ']
    rfl
  rw [manyBodyVelocity_def, smul_apply, inner_smul_right,
    ContinuousLinearMap.comp_apply, ← hadj_pow (α - 1), ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply, add_apply, inner_add_right,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  congr 2
  · rw [hpow_succ, ContinuousLinearMap.comp_apply]
  · rw [hpow_succ, ContinuousLinearMap.comp_apply]

/-- Domain invariance of `manyBodyPos N i` under every `manyBodyDeriv N j`. -/
theorem manyBodyDeriv_mem_manyBodyPos_domain (N : ℕ) (i j : Fin N)
    {ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2} (hψ : ψ ∈ (manyBodyPos N i).domain) :
    manyBodyDeriv N j ψ ∈ (manyBodyPos N i).domain := by
  rw [manyBodyDeriv_def, smul_apply, sub_apply]
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ hψ)
  refine lpShiftEquiv_mem_lpRealDiag_domain (fun n : Fin N → ℤ ↦ (n i : ℝ))
    (manyBodyShiftEquiv N j) (C := 1) (fun n ↦ ?_) hψ
  by_cases hij : i = j
  · subst hij; simp
  · simp [Function.update_of_ne hij]

/-- Domain invariance of `manyBodyPos N i` under every `adjoint (manyBodyDeriv N j)`. -/
theorem adjoint_manyBodyDeriv_mem_manyBodyPos_domain (N : ℕ) (i j : Fin N)
    {ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2} (hψ : ψ ∈ (manyBodyPos N i).domain) :
    ContinuousLinearMap.adjoint (manyBodyDeriv N j) ψ ∈ (manyBodyPos N i).domain := by
  rw [adjoint_manyBodyDeriv, smul_apply, sub_apply]
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ hψ)
  refine lpShiftEquiv_mem_lpRealDiag_domain (fun n : Fin N → ℤ ↦ (n i : ℝ))
    (manyBodyShiftEquiv N j).symm (C := 1) (fun n ↦ ?_) hψ
  by_cases hij : i = j
  · subst hij; simp
  · simp [Function.update_of_ne hij]

/-- **Many-body modified discrete CCR**: `[x_i, ∇_j] = δ_{ij} (i I - ∇_i)` on
`(manyBodyPos N i).domain`. -/
theorem manyBodyPos_manyBodyDeriv_comm (N : ℕ) (i j : Fin N) (ψ : (manyBodyPos N i).domain) :
    manyBodyPos N i ⟨manyBodyDeriv N j ψ.1, manyBodyDeriv_mem_manyBodyPos_domain N i j ψ.2⟩ -
      manyBodyDeriv N j (manyBodyPos N i ψ) =
      if i = j then Complex.I • ψ.1 - manyBodyDeriv N i ψ.1 else 0 := by
  ext n
  simp only [lp.coeFn_sub, Pi.sub_apply, manyBodyPos_apply, manyBodyDeriv_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, manyBodyDeriv_apply,
      Function.update_self, Int.cast_add, Int.cast_one, smul_eq_mul]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
    simp only [lp.coeFn_zero, Pi.zero_apply, Function.update_of_ne hij]
    ring

/-- Adjoint many-body modified CCR: `[x_i, ∇_j†] = δ_{ij} (i I + ∇_i†)` on
`(manyBodyPos N i).domain`. -/
theorem manyBodyPos_adjoint_manyBodyDeriv_comm (N : ℕ) (i j : Fin N)
    (ψ : (manyBodyPos N i).domain) :
    manyBodyPos N i
        ⟨ContinuousLinearMap.adjoint (manyBodyDeriv N j) ψ.1,
          adjoint_manyBodyDeriv_mem_manyBodyPos_domain N i j ψ.2⟩ -
      ContinuousLinearMap.adjoint (manyBodyDeriv N j) (manyBodyPos N i ψ) =
      if i = j then
        Complex.I • ψ.1 + ContinuousLinearMap.adjoint (manyBodyDeriv N i) ψ.1
      else 0 := by
  ext n
  simp only [lp.coeFn_sub, Pi.sub_apply, manyBodyPos_apply, adjoint_manyBodyDeriv_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
      adjoint_manyBodyDeriv_apply, Function.update_self, Int.cast_sub, Int.cast_one, smul_eq_mul]
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
    simp only [lp.coeFn_zero, Pi.zero_apply, Function.update_of_ne hij]
    ring

private lemma pow_manyBodyDeriv_mem_pos_domain (N : ℕ) (i j : Fin N) (m : ℕ)
    {ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2} (hψ : ψ ∈ (manyBodyPos N i).domain) :
    ((manyBodyDeriv N j) ^ m) ψ ∈ (manyBodyPos N i).domain := by
  induction m with
  | zero => simpa only [pow_zero, one_apply_eq_self] using hψ
  | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact manyBodyDeriv_mem_manyBodyPos_domain N i j ih

private lemma pow_adjoint_manyBodyDeriv_mem_pos_domain (N : ℕ) (i j : Fin N) (m : ℕ)
    {ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2} (hψ : ψ ∈ (manyBodyPos N i).domain) :
    ((ContinuousLinearMap.adjoint (manyBodyDeriv N j)) ^ m) ψ ∈ (manyBodyPos N i).domain := by
  induction m with
  | zero => simpa only [pow_zero, one_apply_eq_self] using hψ
  | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact adjoint_manyBodyDeriv_mem_manyBodyPos_domain N i j ih

private lemma manyBodyPos_pow_manyBodyDeriv_comm (N : ℕ) (i j : Fin N) (m : ℕ)
    (ψ : (manyBodyPos N i).domain) :
    manyBodyPos N i
        ⟨((manyBodyDeriv N j) ^ m) ψ.1, pow_manyBodyDeriv_mem_pos_domain N i j m ψ.2⟩ -
      ((manyBodyDeriv N j) ^ m) (manyBodyPos N i ψ) =
      if i = j then
        (m : ℂ) • (Complex.I • ((manyBodyDeriv N i) ^ (m - 1)) ψ.1 -
          ((manyBodyDeriv N i) ^ m) ψ.1)
      else 0 := by
  have happly (k : ℕ) (v : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
      manyBodyDeriv N j (((manyBodyDeriv N j) ^ k) v) = ((manyBodyDeriv N j) ^ (k + 1)) v := by
    rw [pow_succ', mul_apply_eq_comp]
  induction m with
  | zero =>
      have hsub :
          (⟨((manyBodyDeriv N j) ^ 0) ψ.1, pow_manyBodyDeriv_mem_pos_domain N i j 0 ψ.2⟩ :
            (manyBodyPos N i).domain) = ψ := Subtype.ext (by simp)
      rw [hsub]
      simp
  | succ m ih =>
      let um : (manyBodyPos N i).domain :=
        ⟨((manyBodyDeriv N j) ^ m) ψ.1, pow_manyBodyDeriv_mem_pos_domain N i j m ψ.2⟩
      have hlhs :
          manyBodyPos N i
              ⟨((manyBodyDeriv N j) ^ (m + 1)) ψ.1,
                pow_manyBodyDeriv_mem_pos_domain N i j (m + 1) ψ.2⟩ =
            manyBodyPos N i
              ⟨manyBodyDeriv N j um.1, manyBodyDeriv_mem_manyBodyPos_domain N i j um.2⟩ :=
        congrArg (manyBodyPos N i) (Subtype.ext (happly m ψ.1).symm)
      have hstep :
          manyBodyPos N i
              ⟨((manyBodyDeriv N j) ^ (m + 1)) ψ.1,
                pow_manyBodyDeriv_mem_pos_domain N i j (m + 1) ψ.2⟩ -
            ((manyBodyDeriv N j) ^ (m + 1)) (manyBodyPos N i ψ) =
          (manyBodyPos N i ⟨manyBodyDeriv N j um.1,
              manyBodyDeriv_mem_manyBodyPos_domain N i j um.2⟩ -
            manyBodyDeriv N j (manyBodyPos N i um)) +
          manyBodyDeriv N j
            (manyBodyPos N i um - ((manyBodyDeriv N j) ^ m) (manyBodyPos N i ψ)) := by
        rw [hlhs, ← happly m (manyBodyPos N i ψ), map_sub]
        abel
      rw [hstep, manyBodyPos_manyBodyDeriv_comm N i j um, ih]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
        rcases m with _ | m
        · simp [um]
        · dsimp only [um]
          simp only [Nat.add_sub_cancel, map_smul, map_sub, happly]
          push_cast
          module
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)), map_zero, add_zero]

private lemma manyBodyPos_pow_adjoint_manyBodyDeriv_comm (N : ℕ) (i j : Fin N) (m : ℕ)
    (ψ : (manyBodyPos N i).domain) :
    manyBodyPos N i
        ⟨((ContinuousLinearMap.adjoint (manyBodyDeriv N j)) ^ m) ψ.1,
          pow_adjoint_manyBodyDeriv_mem_pos_domain N i j m ψ.2⟩ -
      ((ContinuousLinearMap.adjoint (manyBodyDeriv N j)) ^ m) (manyBodyPos N i ψ) =
      if i = j then
        (m : ℂ) • (Complex.I • ((ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ (m - 1)) ψ.1 +
          ((ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ m) ψ.1)
      else 0 := by
  let Da := ContinuousLinearMap.adjoint (manyBodyDeriv N j)
  have happly (k : ℕ) (v : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
      Da ((Da ^ k) v) = (Da ^ (k + 1)) v := by
    rw [pow_succ', mul_apply_eq_comp]
  induction m with
  | zero =>
      have hsub :
          (⟨((ContinuousLinearMap.adjoint (manyBodyDeriv N j)) ^ 0) ψ.1,
              pow_adjoint_manyBodyDeriv_mem_pos_domain N i j 0 ψ.2⟩ :
            (manyBodyPos N i).domain) = ψ := Subtype.ext (by simp)
      rw [hsub]
      simp
  | succ m ih =>
      let um : (manyBodyPos N i).domain :=
        ⟨(Da ^ m) ψ.1, pow_adjoint_manyBodyDeriv_mem_pos_domain N i j m ψ.2⟩
      have hlhs :
          manyBodyPos N i
              ⟨((ContinuousLinearMap.adjoint (manyBodyDeriv N j)) ^ (m + 1)) ψ.1,
                pow_adjoint_manyBodyDeriv_mem_pos_domain N i j (m + 1) ψ.2⟩ =
            manyBodyPos N i
              ⟨Da um.1, adjoint_manyBodyDeriv_mem_manyBodyPos_domain N i j um.2⟩ :=
        congrArg (manyBodyPos N i) (Subtype.ext (happly m ψ.1).symm)
      have hstep :
          manyBodyPos N i
              ⟨((ContinuousLinearMap.adjoint (manyBodyDeriv N j)) ^ (m + 1)) ψ.1,
                pow_adjoint_manyBodyDeriv_mem_pos_domain N i j (m + 1) ψ.2⟩ -
            ((ContinuousLinearMap.adjoint (manyBodyDeriv N j)) ^ (m + 1)) (manyBodyPos N i ψ) =
          (manyBodyPos N i ⟨Da um.1, adjoint_manyBodyDeriv_mem_manyBodyPos_domain N i j um.2⟩ -
            Da (manyBodyPos N i um)) +
          Da (manyBodyPos N i um - (Da ^ m) (manyBodyPos N i ψ)) := by
        rw [hlhs, ← happly m (manyBodyPos N i ψ), map_sub]
        abel
      rw [hstep, manyBodyPos_adjoint_manyBodyDeriv_comm N i j um, ih]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
        rcases m with _ | m
        · simp [um, Da]
        · change Complex.I • um.1 + Da um.1 +
              Da (((m + 1 : ℕ) : ℂ) • (Complex.I • (Da ^ m) ψ.1 + (Da ^ (m + 1)) ψ.1)) =
            ((m + 1 + 1 : ℕ) : ℂ) • (Complex.I • (Da ^ (m + 1)) ψ.1 + (Da ^ (m + 1 + 1)) ψ.1)
          dsimp only [um]
          simp only [map_smul, map_add, happly]
          push_cast
          module
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)), map_zero, add_zero]

private lemma manyBodyKineticTerm_mem_pos_domain (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (i j : Fin N)
    {ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2} (hψ : ψ ∈ (manyBodyPos N i).domain) :
    (((ContinuousLinearMap.adjoint (manyBodyDeriv N j)) ^ α).comp
      ((manyBodyHoppingWeight N f ha hfa hfb j).comp ((manyBodyDeriv N j) ^ α))) ψ ∈
      (manyBodyPos N i).domain := by
  refine pow_adjoint_manyBodyDeriv_mem_pos_domain N i j α ?_
  refine lpBoundedDiag_mem_lpRealDiag_domain _ _ ha _ _ ?_
  exact pow_manyBodyDeriv_mem_pos_domain N i j α hψ

/-- `manyBodyKinetic` preserves `(manyBodyPos N i).domain` for every particle index `i`. -/
theorem manyBodyKinetic_mem_manyBodyPos_domain (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (i : Fin N)
    {ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2} (hψ : ψ ∈ (manyBodyPos N i).domain) :
    manyBodyKinetic N α f ha hfa hfb ψ ∈ (manyBodyPos N i).domain := by
  rw [manyBodyKinetic_def, sum_apply]
  exact Submodule.sum_mem _ fun j _ ↦
    manyBodyKineticTerm_mem_pos_domain N α f ha hfa hfb i j hψ

private lemma manyBodyPos_kineticTerm_comm (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (i j : Fin N)
    (ψ : (manyBodyPos N i).domain) :
    manyBodyPos N i
        ⟨(((ContinuousLinearMap.adjoint (manyBodyDeriv N j)) ^ α).comp
          ((manyBodyHoppingWeight N f ha hfa hfb j).comp ((manyBodyDeriv N j) ^ α))) ψ.1,
          manyBodyKineticTerm_mem_pos_domain N α f ha hfa hfb i j ψ.2⟩ -
      (((ContinuousLinearMap.adjoint (manyBodyDeriv N j)) ^ α).comp
        ((manyBodyHoppingWeight N f ha hfa hfb j).comp ((manyBodyDeriv N j) ^ α)))
        (manyBodyPos N i ψ) =
      if i = j then Complex.I • manyBodyVelocity N α f ha hfa hfb i ψ.1 else 0 := by
  let D := manyBodyDeriv N j
  let Da := ContinuousLinearMap.adjoint (manyBodyDeriv N j)
  let F := manyBodyHoppingWeight N f ha hfa hfb j
  let u1 : (manyBodyPos N i).domain := ⟨(D ^ α) ψ.1, pow_manyBodyDeriv_mem_pos_domain N i j α ψ.2⟩
  let u2 : (manyBodyPos N i).domain :=
    ⟨F u1.1, lpBoundedDiag_mem_lpRealDiag_domain _ _ ha _ _ u1.2⟩
  have hFcomm : manyBodyPos N i u2 = F (manyBodyPos N i u1) :=
    lpRealDiag_lpBoundedDiag_eq _ _ ha _ _ u1
  have hsplit :
      manyBodyPos N i
          ⟨(Da ^ α) (F ((D ^ α) ψ.1)),
            manyBodyKineticTerm_mem_pos_domain N α f ha hfa hfb i j ψ.2⟩ -
        (Da ^ α) (F ((D ^ α) (manyBodyPos N i ψ))) =
      (manyBodyPos N i ⟨(Da ^ α) u2.1,
          pow_adjoint_manyBodyDeriv_mem_pos_domain N i j α u2.2⟩ -
        (Da ^ α) (manyBodyPos N i u2)) +
      (Da ^ α) (F (manyBodyPos N i u1 - (D ^ α) (manyBodyPos N i ψ))) := by
    rw [hFcomm, map_sub, map_sub]
    abel
  change manyBodyPos N i ⟨(Da ^ α) (F ((D ^ α) ψ.1)), _⟩ -
      (Da ^ α) (F ((D ^ α) (manyBodyPos N i ψ))) = _
  rw [hsplit, manyBodyPos_pow_adjoint_manyBodyDeriv_comm N i j α u2,
    manyBodyPos_pow_manyBodyDeriv_comm N i j α ψ]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    cases α with
    | zero => simp [manyBodyVelocity_def]
    | succ m =>
        have hDa_pow : (Da ^ (m + 1)) = (Da ^ m).comp Da := by
          rw [pow_succ]; rfl
        have hD_pow : (D ^ (m + 1)) = D.comp (D ^ m) := by
          rw [pow_succ']; rfl
        rw [manyBodyVelocity_def]
        simp only [u2, u1, Nat.add_sub_cancel, map_smul, map_sub, smul_apply,
          ContinuousLinearMap.comp_apply, add_apply, D, Da, F]
        have hleft :
            ((ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ m)
              (manyBodyHoppingWeight N f ha hfa hfb i (((manyBodyDeriv N i) ^ (m + 1)) ψ.1)) =
            ((ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ m)
              (manyBodyHoppingWeight N f ha hfa hfb i
                (manyBodyDeriv N i (((manyBodyDeriv N i) ^ m) ψ.1))) := by
          rw [hD_pow, ContinuousLinearMap.comp_apply]
        have hright :
            ((ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ (m + 1))
              (manyBodyHoppingWeight N f ha hfa hfb i (((manyBodyDeriv N i) ^ m) ψ.1)) =
            ((ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ m)
              (ContinuousLinearMap.adjoint (manyBodyDeriv N i)
                (manyBodyHoppingWeight N f ha hfa hfb i (((manyBodyDeriv N i) ^ m) ψ.1))) := by
          rw [hDa_pow, ContinuousLinearMap.comp_apply]
        rw [hleft, hright, map_add]
        module
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h)), map_zero, map_zero, add_zero]

/-- **Repaired many-body kinetic velocity commutator**: on `(manyBodyPos N i).domain`,
`[x_i, K] = i • v_i`, equivalently `-i • [x_i, K] = v_i` (repairing the missing factor of `i` in
`main.tex` line 572). -/
theorem manyBodyPos_manyBodyKinetic_comm (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (i : Fin N)
    (ψ : (manyBodyPos N i).domain) :
    (-Complex.I) •
      (manyBodyPos N i
          ⟨manyBodyKinetic N α f ha hfa hfb ψ.1,
            manyBodyKinetic_mem_manyBodyPos_domain N α f ha hfa hfb i ψ.2⟩ -
        manyBodyKinetic N α f ha hfa hfb (manyBodyPos N i ψ)) =
      manyBodyVelocity N α f ha hfa hfb i ψ.1 := by
  have hsum_comm :
      manyBodyPos N i
          ⟨manyBodyKinetic N α f ha hfa hfb ψ.1,
            manyBodyKinetic_mem_manyBodyPos_domain N α f ha hfa hfb i ψ.2⟩ -
        manyBodyKinetic N α f ha hfa hfb (manyBodyPos N i ψ) =
      ∑ j : Fin N,
        (manyBodyPos N i
            ⟨(((ContinuousLinearMap.adjoint (manyBodyDeriv N j)) ^ α).comp
              ((manyBodyHoppingWeight N f ha hfa hfb j).comp ((manyBodyDeriv N j) ^ α))) ψ.1,
              manyBodyKineticTerm_mem_pos_domain N α f ha hfa hfb i j ψ.2⟩ -
          (((ContinuousLinearMap.adjoint (manyBodyDeriv N j)) ^ α).comp
            ((manyBodyHoppingWeight N f ha hfa hfb j).comp ((manyBodyDeriv N j) ^ α)))
            (manyBodyPos N i ψ)) := by
    let term : Fin N → (manyBodyPos N i).domain := fun j ↦
      ⟨(((ContinuousLinearMap.adjoint (manyBodyDeriv N j)) ^ α).comp
          ((manyBodyHoppingWeight N f ha hfa hfb j).comp ((manyBodyDeriv N j) ^ α))) ψ.1,
        manyBodyKineticTerm_mem_pos_domain N α f ha hfa hfb i j ψ.2⟩
    have hsub :
        (⟨manyBodyKinetic N α f ha hfa hfb ψ.1,
            manyBodyKinetic_mem_manyBodyPos_domain N α f ha hfa hfb i ψ.2⟩ :
          (manyBodyPos N i).domain) = ∑ j : Fin N, term j := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp [manyBodyKinetic_def, sum_apply, term]
    have hmap :
        manyBodyPos N i (∑ j : Fin N, term j) = ∑ j : Fin N, manyBodyPos N i (term j) :=
      map_sum (manyBodyPos N i).toFun term Finset.univ
    rw [hsub, hmap, manyBodyKinetic_def, sum_apply, Finset.sum_sub_distrib]
  rw [hsum_comm]
  have hsum_eq :
      ∑ j : Fin N,
        (manyBodyPos N i
            ⟨(((ContinuousLinearMap.adjoint (manyBodyDeriv N j)) ^ α).comp
              ((manyBodyHoppingWeight N f ha hfa hfb j).comp ((manyBodyDeriv N j) ^ α))) ψ.1,
              manyBodyKineticTerm_mem_pos_domain N α f ha hfa hfb i j ψ.2⟩ -
          (((ContinuousLinearMap.adjoint (manyBodyDeriv N j)) ^ α).comp
            ((manyBodyHoppingWeight N f ha hfa hfb j).comp ((manyBodyDeriv N j) ^ α)))
            (manyBodyPos N i ψ)) =
      Complex.I • manyBodyVelocity N α f ha hfa hfb i ψ.1 := by
    calc ∑ j : Fin N, _
        = ∑ j : Fin N, if i = j then Complex.I • manyBodyVelocity N α f ha hfa hfb i ψ.1 else 0 :=
          Finset.sum_congr rfl fun j _ ↦ manyBodyPos_kineticTerm_comm N α f ha hfa hfb i j ψ
      _ = Complex.I • manyBodyVelocity N α f ha hfa hfb i ψ.1 := by simp
  rw [hsum_eq, smul_smul]
  simp [Complex.I_mul_I]

/-- **Many-body Ehrenfest theorem for bounded commuting potentials**: if `V_op` is bounded
self-adjoint, preserves `(manyBodyPos N i).domain`, and commutes with `manyBodyPos N i` on its
domain (`[V_op, x_i] = 0`), then for `H = manyBodyKinetic + V_op` and every
`ψ₀ : (manyBodyPos N i).domain`, the expectation value `s ↦ ⟪ψ_s, x_i ψ_s⟫_ℂ` is differentiable at
every `t : ℝ` with derivative `⟪ψ_t, v_i ψ_t⟫_ℂ`. -/
theorem hasDerivAt_manyBodyPos_boundedOp (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (i : Fin N)
    {V_op : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2}
    (hV_sa : IsSelfAdjoint V_op)
    (hV_dom : ∀ ψ ∈ (manyBodyPos N i).domain, V_op ψ ∈ (manyBodyPos N i).domain)
    (hV_comm : ∀ ψ : (manyBodyPos N i).domain,
      manyBodyPos N i ⟨V_op ψ.1, hV_dom _ ψ.2⟩ = V_op (manyBodyPos N i ψ))
    (ψ₀ : (manyBodyPos N i).domain) (t : ℝ) :
    let H := manyBodyKinetic N α f ha hfa hfb + V_op
    have hH : IsSelfAdjoint H :=
      (isSelfAdjoint_manyBodyKinetic N α f ha hfa hfb).add hV_sa
    have hdom : ∀ ψ ∈ (manyBodyPos N i).domain, H ψ ∈ (manyBodyPos N i).domain := fun ψ hψ ↦
      Submodule.add_mem _ (manyBodyKinetic_mem_manyBodyPos_domain N α f ha hfa hfb i hψ)
        (hV_dom ψ hψ)
    have hcomm : ∀ ψ : (manyBodyPos N i).domain,
        (-Complex.I) • (manyBodyPos N i ⟨H ψ.1, hdom _ ψ.2⟩ - H (manyBodyPos N i ψ)) =
          manyBodyVelocity N α f ha hfa hfb i ψ.1 := by
      intro ψ
      have hsplit :
          manyBodyPos N i ⟨H ψ.1, hdom _ ψ.2⟩ - H (manyBodyPos N i ψ) =
          (manyBodyPos N i ⟨manyBodyKinetic N α f ha hfa hfb ψ.1,
              manyBodyKinetic_mem_manyBodyPos_domain N α f ha hfa hfb i ψ.2⟩ -
            manyBodyKinetic N α f ha hfa hfb (manyBodyPos N i ψ)) +
          (manyBodyPos N i ⟨V_op ψ.1, hV_dom _ ψ.2⟩ - V_op (manyBodyPos N i ψ)) := by
        have hsub :
            (⟨H ψ.1, hdom _ ψ.2⟩ : (manyBodyPos N i).domain) =
              ⟨manyBodyKinetic N α f ha hfa hfb ψ.1,
                manyBodyKinetic_mem_manyBodyPos_domain N α f ha hfa hfb i ψ.2⟩ +
              ⟨V_op ψ.1, hV_dom _ ψ.2⟩ := Subtype.ext rfl
        rw [hsub, LinearPMap.map_add, add_apply]
        abel
      rw [hsplit, hV_comm ψ, sub_self, add_zero]
      exact manyBodyPos_manyBodyKinetic_comm N α f ha hfa hfb i ψ
    let H_pmap :=
      (H : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2).toPMap ⊤
    let hH_sa := LinearPMap.isSelfAdjoint_toPMap_top hH
    let ψ_t := timeEvolution H_pmap hH_sa t ψ₀.1
    HasDerivAt
      (fun s : ℝ ↦ ⟪timeEvolution H_pmap hH_sa s ψ₀.1,
        manyBodyPos N i ⟨timeEvolution H_pmap hH_sa s ψ₀.1,
          timeEvolution_mem_lpRealDiag_domain hH hdom hcomm ψ₀ s⟩⟫_ℂ)
      ⟪ψ_t, manyBodyVelocity N α f ha hfa hfb i ψ_t⟫_ℂ t := by
  intro H
  have hH : IsSelfAdjoint H := (isSelfAdjoint_manyBodyKinetic N α f ha hfa hfb).add hV_sa
  have hdom : ∀ ψ ∈ (manyBodyPos N i).domain, H ψ ∈ (manyBodyPos N i).domain := fun ψ hψ ↦
    Submodule.add_mem _ (manyBodyKinetic_mem_manyBodyPos_domain N α f ha hfa hfb i hψ)
      (hV_dom ψ hψ)
  have hcomm : ∀ ψ : (manyBodyPos N i).domain,
      (-Complex.I) • (manyBodyPos N i ⟨H ψ.1, hdom _ ψ.2⟩ - H (manyBodyPos N i ψ)) =
        manyBodyVelocity N α f ha hfa hfb i ψ.1 := by
    intro ψ
    have hsplit :
        manyBodyPos N i ⟨H ψ.1, hdom _ ψ.2⟩ - H (manyBodyPos N i ψ) =
        (manyBodyPos N i ⟨manyBodyKinetic N α f ha hfa hfb ψ.1,
            manyBodyKinetic_mem_manyBodyPos_domain N α f ha hfa hfb i ψ.2⟩ -
          manyBodyKinetic N α f ha hfa hfb (manyBodyPos N i ψ)) +
        (manyBodyPos N i ⟨V_op ψ.1, hV_dom _ ψ.2⟩ - V_op (manyBodyPos N i ψ)) := by
      have hsub :
          (⟨H ψ.1, hdom _ ψ.2⟩ : (manyBodyPos N i).domain) =
            ⟨manyBodyKinetic N α f ha hfa hfb ψ.1,
              manyBodyKinetic_mem_manyBodyPos_domain N α f ha hfa hfb i ψ.2⟩ +
            ⟨V_op ψ.1, hV_dom _ ψ.2⟩ := Subtype.ext rfl
      rw [hsub, LinearPMap.map_add, add_apply]
      abel
    rw [hsplit, hV_comm ψ, sub_self, add_zero]
    exact manyBodyPos_manyBodyKinetic_comm N α f ha hfa hfb i ψ
  exact hasDerivAt_inner_timeEvolution_lpRealDiag hH hdom hcomm ψ₀ t

/-- Specialization of `hasDerivAt_manyBodyPos_boundedOp` to bounded diagonal potentials
`V_op = lpBoundedDiag V`. -/
theorem hasDerivAt_manyBodyPos_boundedDiag (N α : ℕ) (f : Fin N → ℤ → ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hfa : ∀ i k, a ≤ f i k) (hfb : ∀ i k, f i k ≤ b) (i : Fin N)
    (V : (Fin N → ℤ) → ℝ) {b_V : ℝ} (hV0 : ∀ n, 0 ≤ V n) (hVb : ∀ n, V n ≤ b_V)
    (ψ₀ : (manyBodyPos N i).domain) (t : ℝ) :
    let V_op := lpBoundedDiag V le_rfl hV0 hVb
    have hV_dom : ∀ ψ ∈ (manyBodyPos N i).domain, V_op ψ ∈ (manyBodyPos N i).domain :=
      fun _ hψ ↦ lpBoundedDiag_mem_lpRealDiag_domain _ V le_rfl hV0 hVb hψ
    have hV_comm : ∀ ψ : (manyBodyPos N i).domain,
        manyBodyPos N i ⟨V_op ψ.1, hV_dom _ ψ.2⟩ = V_op (manyBodyPos N i ψ) :=
      fun ψ ↦ lpRealDiag_lpBoundedDiag_eq _ V le_rfl hV0 hVb ψ
    let H := manyBodyKinetic N α f ha hfa hfb + V_op
    have hH : IsSelfAdjoint H :=
      (isSelfAdjoint_manyBodyKinetic N α f ha hfa hfb).add
        (isSelfAdjoint_lpBoundedDiag V le_rfl hV0 hVb)
    have hdom : ∀ ψ ∈ (manyBodyPos N i).domain, H ψ ∈ (manyBodyPos N i).domain := fun ψ hψ ↦
      Submodule.add_mem _ (manyBodyKinetic_mem_manyBodyPos_domain N α f ha hfa hfb i hψ)
        (hV_dom ψ hψ)
    have hcomm : ∀ ψ : (manyBodyPos N i).domain,
        (-Complex.I) • (manyBodyPos N i ⟨H ψ.1, hdom _ ψ.2⟩ - H (manyBodyPos N i ψ)) =
          manyBodyVelocity N α f ha hfa hfb i ψ.1 := by
      intro ψ
      have hsplit :
          manyBodyPos N i ⟨H ψ.1, hdom _ ψ.2⟩ - H (manyBodyPos N i ψ) =
          (manyBodyPos N i ⟨manyBodyKinetic N α f ha hfa hfb ψ.1,
              manyBodyKinetic_mem_manyBodyPos_domain N α f ha hfa hfb i ψ.2⟩ -
            manyBodyKinetic N α f ha hfa hfb (manyBodyPos N i ψ)) +
          (manyBodyPos N i ⟨V_op ψ.1, hV_dom _ ψ.2⟩ - V_op (manyBodyPos N i ψ)) := by
        have hsub :
            (⟨H ψ.1, hdom _ ψ.2⟩ : (manyBodyPos N i).domain) =
              ⟨manyBodyKinetic N α f ha hfa hfb ψ.1,
                manyBodyKinetic_mem_manyBodyPos_domain N α f ha hfa hfb i ψ.2⟩ +
              ⟨V_op ψ.1, hV_dom _ ψ.2⟩ := Subtype.ext rfl
        rw [hsub, LinearPMap.map_add, add_apply]
        abel
      rw [hsplit, hV_comm ψ, sub_self, add_zero]
      exact manyBodyPos_manyBodyKinetic_comm N α f ha hfa hfb i ψ
    let H_pmap :=
      (H : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2).toPMap ⊤
    let hH_sa := LinearPMap.isSelfAdjoint_toPMap_top hH
    let ψ_t := timeEvolution H_pmap hH_sa t ψ₀.1
    HasDerivAt
      (fun s : ℝ ↦ ⟪timeEvolution H_pmap hH_sa s ψ₀.1,
        manyBodyPos N i ⟨timeEvolution H_pmap hH_sa s ψ₀.1,
          timeEvolution_mem_lpRealDiag_domain hH hdom hcomm ψ₀ s⟩⟫_ℂ)
      ⟪ψ_t, manyBodyVelocity N α f ha hfa hfb i ψ_t⟫_ℂ t :=
  hasDerivAt_manyBodyPos_boundedOp N α f ha hfa hfb i
    (isSelfAdjoint_lpBoundedDiag V le_rfl hV0 hVb)
    (fun _ hψ ↦ lpBoundedDiag_mem_lpRealDiag_domain _ V le_rfl hV0 hVb hψ)
    (fun ψ ↦ lpRealDiag_lpBoundedDiag_eq _ V le_rfl hV0 hVb ψ) ψ₀ t

/-- **Source erratum counterexample (`main.tex` line 572, missing factor of `i`)**: for `N = 2`,
`α = 1`, `f = 1`, `V = 0`, `i = 0`, and configuration ket `ψ = |0, 0⟩ ∈ (manyBodyPos 2 0).domain`,
the literal commutator `[x_0, H] ψ` does NOT equal `v_0 ψ`; instead `[x_0, H] ψ = i • v_0 ψ` and
`v_0 ψ ≠ 0`. -/
theorem erratum_manyBody_commutator_missing_I_counterexample :
    let f : Fin 2 → ℤ → ℝ := fun _ _ ↦ 1
    let H := manyBodyKinetic 2 1 f zero_le_one (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    let v₀ := manyBodyVelocity 2 1 f zero_le_one (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) 0
    let ψ : (manyBodyPos 2 0).domain :=
      ⟨lpKet (Fin 2 → ℤ) 0, lpKet_mem_lpRealDiag_domain _ 0⟩
    manyBodyPos 2 0 ⟨H ψ.1, manyBodyKinetic_mem_manyBodyPos_domain 2 1 f zero_le_one
        (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) 0 ψ.2⟩ -
      H (manyBodyPos 2 0 ψ) ≠ v₀ ψ.1 ∧
    manyBodyPos 2 0 ⟨H ψ.1, manyBodyKinetic_mem_manyBodyPos_domain 2 1 f zero_le_one
        (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) 0 ψ.2⟩ -
      H (manyBodyPos 2 0 ψ) = Complex.I • v₀ ψ.1 := by
  intro f H v₀ ψ
  have hcomm := manyBodyPos_manyBodyKinetic_comm 2 1 f zero_le_one (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ le_rfl) 0 ψ
  have hEq :
      manyBodyPos 2 0 ⟨H ψ.1, manyBodyKinetic_mem_manyBodyPos_domain 2 1 f zero_le_one
          (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) 0 ψ.2⟩ -
        H (manyBodyPos 2 0 ψ) = Complex.I • v₀ ψ.1 := by
    have h1 := congrArg (fun u ↦ Complex.I • u) hcomm
    simpa [smul_smul, Complex.I_mul_I] using h1
  refine ⟨?_, hEq⟩
  intro hbad
  rw [hEq] at hbad
  have hv0_eval : v₀ ψ.1 ![1, 0] = Complex.I := by
    have hF : manyBodyHoppingWeight 2 f zero_le_one (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) 0 =
        ContinuousLinearMap.id ℂ (lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2) :=
      ContinuousLinearMap.ext fun u ↦ lp.ext <| funext fun n ↦
        (manyBodyHoppingWeight_apply 2 f zero_le_one _ _ 0 u n).trans (by simp [f])
    have hv_simp :
        v₀ = ContinuousLinearMap.adjoint (manyBodyDeriv 2 0) + manyBodyDeriv 2 0 := by
      refine (manyBodyVelocity_def 2 1 f zero_le_one
        (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) 0).trans ?_
      rw [hF]
      simp only [Nat.sub_self, pow_zero, Nat.cast_one, one_smul, ContinuousLinearMap.comp_id,
        ContinuousLinearMap.id_comp]
      rfl
    rw [hv_simp, add_apply, lp.coeFn_add, Pi.add_apply, adjoint_manyBodyDeriv_apply,
      manyBodyDeriv_apply]
    have hup1 : Function.update (![(1 : ℤ), 0]) 0 0 = (0 : Fin 2 → ℤ) := by
      ext k; fin_cases k <;> simp
    have hup2 : Function.update (![(1 : ℤ), 0]) 0 2 ≠ (0 : Fin 2 → ℤ) := by
      intro h; have := congrFun h 0; simp at this
    have hne : ![(1 : ℤ), 0] ≠ (0 : Fin 2 → ℤ) := by
      intro h; have := congrFun h 0; simp at this
    simp [ψ, hup1, hup2, hne]
  have heval := congrArg (fun u : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 ↦ u ![1, 0]) hbad
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hv0_eval, Complex.I_mul_I] at heval
  have him := congrArg Complex.im heval
  norm_num at him

end VelocityAndEhrenfest

end Papers.arxiv_2310_02856
end
