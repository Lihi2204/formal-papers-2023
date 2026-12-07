module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mykola Semenyakin, Yevheniia Cheipesh, and
   Yaroslav Herasymenko, "Classifying fermionic states via many-body correlation measures",
   arXiv:2309.07956v3, https://arxiv.org/abs/2309.07956v3, DOI:
   https://doi.org/10.22331/q-2025-04-15-1705, Quantum 9, 1705 (2025). Original paper copyright
   (c) 2025 Mykola Semenyakin, Yevheniia Cheipesh, and Yaroslav Herasymenko, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of CC BY 4.0 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2309_07956.TwistedPurity
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.Normal

/-!
# Single-Particle Unitary Transformations, Plücker Invariance, and Slater States

This module formalizes single-particle transformations on the $l$-mode fermionic Fock space
$\mathcal{H}$, quadratic fermionic generators and their operator exponentials, the single-particle
unitary invariance of the Plücker operator $\Omega$, its powers $\Omega^k$, the twisted purities
$\omega_k$, and the correlated state classes $\mathcal{G}_k$, and the complete equivalence between
membership in $\mathcal{G}_1$, vanishing single-body purity $\omega_1 = \mathrm{Tr}(\rho_1 -
\rho_1^2) = 0$, and being a Slater determinant state from *Classifying fermionic states via
many-body correlation measures* (`arXiv:2309.07956v3`). All results are proved under standard Lean
axioms.

## Main declarations

* `singleParticleLift`: functorial lift of a single-particle matrix
  $M \in \mathrm{Mat}_{l}(\mathbb{C})$ to $\mathcal{H}$ via `ExteriorAlgebra.map` and
  `fockEquivExteriorAlgebra`, preserving the vacuum (`singleParticleLift_fockVacuum`) and each
  $n$-particle sector (`singleParticleLift_mem_nParticleSubspace`), intertwining creation and
  annihilation operators (`singleParticleLift_comp_create`, `annih_comp_singleParticleLift`,
  `singleParticleLift_comp_annih`), satisfying Hermitian adjointness
  (`fockInner_singleParticleLift_left`), and acting isometrically for $U \in \mathrm{U}(l)$
  (`fockInner_singleParticleLift_unitary`, `fockNormSq_singleParticleLift`).
* `quadraticFermionGen`, `thetaQuadraticGen`, `fockOpExp`, `fockExpQuadratic`: quadratic fermionic
  generators $\sum_{p,q} H_{pq} \psi^\dagger_p \psi_q$ and
  $\sum_{p,q} (\theta_{pq} \psi^\dagger_p \psi_q + \theta_{pq}^* \psi^\dagger_q \psi_p)$, operator
  exponential on $\mathcal{H}$, Lie-group lift identity
  `fockExpQuadratic_eq_singleParticleLift_exp_of_isStarNormal`, and unitary Lie exponential
  characterization (`exp_I_smul_mem_unitaryGroup`,
  `exists_isHermitian_exp_eq_of_mem_unitaryGroup`,
  `exists_theta_fockOpExp_eq_singleParticleLift`).
* `commute_pluckerOp_tensorLiftOp_singleParticleLift`,
  `pluckerOp_pow_comp_tensorLiftOp_singleParticleLift`, `twistedPurity_singleParticleLift`,
  `inCorrelatedClass_singleParticleLift_iff`, `oneRdm_singleParticleLift`: single-particle
  unitary invariance $[\Omega, U \otimes U] = 0$, $[\Omega^k, U \otimes U] = 0$,
  $\omega_k(U\ket{v}) = \omega_k(\ket{v})$, $U\ket{v} \in \mathcal{G}_k \iff \ket{v} \in
  \mathcal{G}_k$, and covariance $\rho_1(U\ket{v}) = U \rho_1(\ket{v}) U^\dagger$.
* `IsSlaterState`, `IsUnitSlaterState`, `IsExpThetaSlaterState`,
  `isUnitSlaterState_iff_isExpThetaSlaterState`, `inCorrelatedClass_one_iff_isSlaterState`,
  `twistedPurity_one_eq_zero_iff_isSlaterState`, `inCorrelatedClass_one_iff_isUnitSlaterState`,
  `inCorrelatedClass_one_iff_isExpThetaSlaterState`: complete characterization of $\mathcal{G}_1$
  as Slater determinant states in both ray and normalized orbital-rotated forms.

## Source correspondence

* Eq. (1) (`\label{eq:Slater_ob_rot}`, lines 112–117): `singleParticleLift`,
  `quadraticFermionGen`, `thetaQuadraticGen`, `fockOpExp`, `fockExpQuadratic`,
  `fockExpQuadratic_I_smul_eq_singleParticleLift`, `exists_theta_fockOpExp_eq_singleParticleLift`,
  `IsSlaterState`, `IsUnitSlaterState`, `IsExpThetaSlaterState`,
  `isUnitSlaterState_iff_isExpThetaSlaterState`.
* Eqs. (2)–(3), (5)–(6) (`\label{eq:Plücker_op}`, lines 118–146, 169):
  `commute_pluckerOp_tensorLiftOp_singleParticleLift`, `inCorrelatedClass_one_iff_isSlaterState`,
  `twistedPurity_one_eq_zero_iff_isSlaterState`, `inCorrelatedClass_one_iff_isUnitSlaterState`,
  `inCorrelatedClass_one_iff_isExpThetaSlaterState`,
  `trace_oneRdm_sub_sq_eq_zero_iff_isUnitSlaterState`.
* Eqs. (7)–(8) (`\label{eq:k_Plücker}`, lines 127–128, 177, 221–222):
  `pluckerOp_pow_comp_tensorLiftOp_singleParticleLift`, `twistedPurity_singleParticleLift`,
  `inCorrelatedClass_singleParticleLift_iff`, `inCorrelatedClass_of_exists_singleParticleLift`.
-/

public section

namespace Papers.arxiv_2309_07956

open scoped BigOperators Matrix

/-! ### 1. Single-particle operator lift to fermionic Fock space -/

section SingleParticleLift

private lemma linearMap_sum_comp {R M₁ M₂ M₃ : Type*} [Semiring R] [AddCommMonoid M₁]
    [AddCommMonoid M₂] [AddCommMonoid M₃] [Module R M₁] [Module R M₂] [Module R M₃]
    {α : Type*} (s : Finset α) (f : α → M₂ →ₗ[R] M₃) (g : M₁ →ₗ[R] M₂) :
    (∑ a ∈ s, f a) ∘ₗ g = ∑ a ∈ s, (f a ∘ₗ g) := by
  ext x; simp [LinearMap.sum_apply]

private lemma linearMap_comp_sum {R M₁ M₂ M₃ : Type*} [Semiring R] [AddCommMonoid M₁]
    [AddCommMonoid M₂] [AddCommMonoid M₃] [Module R M₁] [Module R M₂] [Module R M₃]
    {α : Type*} (f : M₂ →ₗ[R] M₃) (s : Finset α) (g : α → M₁ →ₗ[R] M₂) :
    f ∘ₗ (∑ a ∈ s, g a) = ∑ a ∈ s, (f ∘ₗ g a) := by
  ext x; simp [LinearMap.sum_apply, map_sum]

/-- Lift of a single-particle matrix $M \in \mathrm{Mat}_l(\mathbb{C})$ to a linear operator on
`FockSpace l` via `ExteriorAlgebra.map` and `fockEquivExteriorAlgebra`. -/
noncomputable def singleParticleLift {l : ℕ} (M : Matrix (Fin l) (Fin l) ℂ) :
    FockSpace l →ₗ[ℂ] FockSpace l :=
  (fockEquivExteriorAlgebra l).symm.toLinearMap ∘ₗ
    (ExteriorAlgebra.map (Matrix.toEuclideanLin M)).toLinearMap ∘ₗ
    (fockEquivExteriorAlgebra l).toLinearMap

theorem singleParticleLift_def {l : ℕ} (M : Matrix (Fin l) (Fin l) ℂ) :
    singleParticleLift M =
      (fockEquivExteriorAlgebra l).symm.toLinearMap ∘ₗ
        (ExteriorAlgebra.map (Matrix.toEuclideanLin M)).toLinearMap ∘ₗ
        (fockEquivExteriorAlgebra l).toLinearMap := by rfl

@[simp] theorem fockEquivExteriorAlgebra_singleParticleLift {l : ℕ}
    (M : Matrix (Fin l) (Fin l) ℂ) (v : FockSpace l) :
    fockEquivExteriorAlgebra l (singleParticleLift M v) =
      ExteriorAlgebra.map (Matrix.toEuclideanLin M) (fockEquivExteriorAlgebra l v) := by
  simp [singleParticleLift_def]

@[simp] theorem singleParticleLift_one (l : ℕ) :
    singleParticleLift (1 : Matrix (Fin l) (Fin l) ℂ) = LinearMap.id := by
  refine LinearMap.ext fun v ↦ (fockEquivExteriorAlgebra l).injective ?_
  rw [fockEquivExteriorAlgebra_singleParticleLift, Matrix.toLpLin_one, ExteriorAlgebra.map_id,
    AlgHom.id_apply, LinearMap.id_apply]

theorem singleParticleLift_mul {l : ℕ} (A B : Matrix (Fin l) (Fin l) ℂ) :
    singleParticleLift (A * B) = singleParticleLift A ∘ₗ singleParticleLift B := by
  refine LinearMap.ext fun v ↦ (fockEquivExteriorAlgebra l).injective ?_
  rw [LinearMap.comp_apply, fockEquivExteriorAlgebra_singleParticleLift,
    fockEquivExteriorAlgebra_singleParticleLift, fockEquivExteriorAlgebra_singleParticleLift,
    Matrix.toLpLin_mul_same, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]

/-- Every single-particle lift fixes the Fock vacuum $\ket{\varnothing}$. -/
@[simp] theorem singleParticleLift_fockVacuum {l : ℕ} (M : Matrix (Fin l) (Fin l) ℂ) :
    singleParticleLift M (fockVacuum l) = fockVacuum l := by
  apply (fockEquivExteriorAlgebra l).injective
  rw [fockEquivExteriorAlgebra_singleParticleLift, fockEquivExteriorAlgebra_fockVacuum, map_one]

@[simp] theorem singleParticleLift_fockBasis_empty {l : ℕ} (M : Matrix (Fin l) (Fin l) ℂ) :
    singleParticleLift M (fockBasis ∅) = fockBasis ∅ := by
  rw [← fockVacuum_def, singleParticleLift_fockVacuum]

private lemma toEuclideanLin_basisFun {l : ℕ} (M : Matrix (Fin l) (Fin l) ℂ) (j : Fin l) :
    Matrix.toEuclideanLin M (EuclideanSpace.basisFun (Fin l) ℂ j) =
      ∑ p : Fin l, M p j • EuclideanSpace.basisFun (Fin l) ℂ p := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simpa using Matrix.toLin_self (v₁ := (EuclideanSpace.basisFun (Fin l) ℂ).toBasis)
    (v₂ := (EuclideanSpace.basisFun (Fin l) ℂ).toBasis) M j

private lemma coord_comp_toEuclideanLin {l : ℕ} (M : Matrix (Fin l) (Fin l) ℂ) (j : Fin l) :
    ((EuclideanSpace.basisFun (Fin l) ℂ).toBasis.coord j) ∘ₗ Matrix.toEuclideanLin M =
      ∑ p : Fin l, M j p • (EuclideanSpace.basisFun (Fin l) ℂ).toBasis.coord p := by
  let b := (EuclideanSpace.basisFun (Fin l) ℂ).toBasis
  have hcb : ∀ p q : Fin l, b.coord p (b q) = if q = p then 1 else 0 := fun p q ↦ by
    rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
  refine b.ext fun q ↦ ?_
  have hMq : Matrix.toEuclideanLin M (b q) = ∑ r : Fin l, M r q • b r :=
    toEuclideanLin_basisFun M q
  have hlhs : ((b.coord j) ∘ₗ Matrix.toEuclideanLin M) (b q) = M j q := by
    rw [LinearMap.comp_apply, hMq, map_sum, Finset.sum_eq_single j]
    · rw [map_smul, hcb j j, smul_eq_mul]; simp
    · intro r _ hrj
      rw [map_smul, hcb j r, ite_eq_right_iff.mpr fun h ↦ False.elim (hrj h), smul_eq_mul,
        mul_zero]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hrhs : (∑ p : Fin l, M j p • b.coord p) (b q) = M j q := by
    rw [LinearMap.sum_apply, Finset.sum_eq_single q]
    · rw [LinearMap.smul_apply, hcb q q, smul_eq_mul]; simp
    · intro p _ hpq
      rw [LinearMap.smul_apply, hcb p q,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hpq h.symm), smul_eq_mul, mul_zero]
    · intro hq; exact False.elim (hq (Finset.mem_univ q))
  rw [hlhs, hrhs]

/-- Mode covariance of creation operators under any single-particle lift:
`singleParticleLift M ∘ₗ create j = ∑ p, M p j • (create p ∘ₗ singleParticleLift M)`. -/
theorem singleParticleLift_comp_create {l : ℕ} (M : Matrix (Fin l) (Fin l) ℂ) (j : Fin l) :
    singleParticleLift M ∘ₗ create j =
      ∑ p : Fin l, M p j • (create p ∘ₗ singleParticleLift M) := by
  refine LinearMap.ext fun v ↦ (fockEquivExteriorAlgebra l).injective ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    fockEquivExteriorAlgebra_singleParticleLift, fockEquivExteriorAlgebra_create, map_mul,
    ExteriorAlgebra.map_apply_ι, toEuclideanLin_basisFun, map_sum, map_smul, Finset.sum_mul,
    smul_mul_assoc]

theorem singleParticleLift_create_apply {l : ℕ} (M : Matrix (Fin l) (Fin l) ℂ) (j : Fin l)
    (v : FockSpace l) :
    singleParticleLift M (create j v) =
      ∑ p : Fin l, M p j • create p (singleParticleLift M v) := by
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun (singleParticleLift_comp_create M j) v

/-- Mode covariance of annihilation operators on the left of any single-particle lift:
`annih j ∘ₗ singleParticleLift M = ∑ p, M j p • (singleParticleLift M ∘ₗ annih p)`. -/
theorem annih_comp_singleParticleLift {l : ℕ} (M : Matrix (Fin l) (Fin l) ℂ) (j : Fin l) :
    annih j ∘ₗ singleParticleLift M =
      ∑ p : Fin l, M j p • (singleParticleLift M ∘ₗ annih p) := by
  refine LinearMap.ext fun v ↦ (fockEquivExteriorAlgebra l).injective ?_
  rw [LinearMap.comp_apply, fockEquivExteriorAlgebra_annih,
    fockEquivExteriorAlgebra_singleParticleLift, ExteriorAlgebra.contractLeft_map,
    coord_comp_toEuclideanLin, map_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, LinearMap.comp_apply, map_smul,
    map_smul, fockEquivExteriorAlgebra_singleParticleLift, fockEquivExteriorAlgebra_annih]

theorem annih_singleParticleLift_apply {l : ℕ} (M : Matrix (Fin l) (Fin l) ℂ) (j : Fin l)
    (v : FockSpace l) :
    annih j (singleParticleLift M v) =
      ∑ p : Fin l, M j p • singleParticleLift M (annih p v) := by
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun (annih_comp_singleParticleLift M j) v

private lemma fockBasis_insert_eq_smul_create {l : ℕ} {j : Fin l} {S : Finset (Fin l)}
    (hj : j ∉ S) :
    fockBasis (insert j S) = (shuffleSign S {j} : ℂ) • create j (fockBasis S) := by
  have hunion : S ∪ {j} = insert j S := by
    ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto
  rw [create_fockBasis, ite_eq_right_iff.mpr fun h ↦ False.elim (hj h), hunion, smul_smul,
    ← Int.cast_mul, shuffleSign_mul_self, Int.cast_one, one_smul]

/-- Action of a diagonal single-particle matrix on an occupation basis state:
`singleParticleLift (diagonal d) (fockBasis S) = (∏ p ∈ S, d p) • fockBasis S`. -/
theorem singleParticleLift_diagonal_fockBasis {l : ℕ} (d : Fin l → ℂ) (S : Finset (Fin l)) :
    singleParticleLift (Matrix.diagonal d) (fockBasis S) = (∏ p ∈ S, d p) • fockBasis S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [fockBasis_insert_eq_smul_create hj, map_smul, singleParticleLift_create_apply,
      Finset.sum_eq_single j]
    · rw [Matrix.diagonal_apply_eq, ih, map_smul, Finset.prod_insert hj]
      simp only [smul_smul]; congr 1; ring
    · intro p _ hpj; rw [Matrix.diagonal_apply_ne _ hpj, zero_smul]
    · intro hj'; exact False.elim (hj' (Finset.mem_univ j))

/-- `singleParticleLift M` maps every occupation basis state `fockBasis S` into the `S.card`
sector. -/
theorem singleParticleLift_fockBasis_mem_nParticleSubspace {l : ℕ}
    (M : Matrix (Fin l) (Fin l) ℂ) (S : Finset (Fin l)) :
    singleParticleLift M (fockBasis S) ∈ nParticleSubspace l S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [singleParticleLift_fockBasis_empty, Finset.card_empty, mem_nParticleSubspace_iff]
    exact isNParticleState_fockBasis ∅
  | @insert j S hj ih =>
    rw [Finset.card_insert_of_notMem hj, fockBasis_insert_eq_smul_create hj, map_smul,
      singleParticleLift_create_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_)
    exact create_mem_nParticleSubspace p ih

/-- `singleParticleLift M` preserves `nParticleSubspace l n`. -/
theorem singleParticleLift_mem_nParticleSubspace {l n : ℕ} (M : Matrix (Fin l) (Fin l) ℂ)
    {v : FockSpace l} (hv : v ∈ nParticleSubspace l n) :
    singleParticleLift M v ∈ nParticleSubspace l n := by
  have hv' := (isNParticleState_iff n v).mp (mem_nParticleSubspace_iff.mp hv)
  rw [fockExpand v, map_sum]
  refine Submodule.sum_mem _ fun S _ ↦ ?_
  rw [map_smul]
  by_cases hvS : v S = 0
  · simp [hvS]
  · have hcard : S.card = n := hv' S hvS
    exact Submodule.smul_mem _ _ (hcard ▸ singleParticleLift_fockBasis_mem_nParticleSubspace M S)

/-- `singleParticleLift M` preserves the $n$-particle predicate `IsNParticleState n`. -/
theorem isNParticleState_singleParticleLift {l n : ℕ} (M : Matrix (Fin l) (Fin l) ℂ)
    {v : FockSpace l} (hv : IsNParticleState n v) :
    IsNParticleState n (singleParticleLift M v) :=
  mem_nParticleSubspace_iff.mp
    (singleParticleLift_mem_nParticleSubspace M (mem_nParticleSubspace_iff.mpr hv))

/-- Every single-particle lift commutes with `totalNumberOp l`. -/
theorem singleParticleLift_comp_totalNumberOp {l : ℕ} (M : Matrix (Fin l) (Fin l) ℂ) :
    singleParticleLift M ∘ₗ totalNumberOp l = totalNumberOp l ∘ₗ singleParticleLift M := by
  refine linearMap_ext_of_fockBasis fun S ↦ ?_
  have hmem :=
    mem_nParticleSubspace_iff.mp (singleParticleLift_fockBasis_mem_nParticleSubspace M S)
  simp [LinearMap.comp_apply, totalNumberOp_apply_of_isNParticleState hmem]

@[simp] theorem singleParticleLift_apply_empty {l : ℕ} (M : Matrix (Fin l) (Fin l) ℂ)
    (v : FockSpace l) :
    singleParticleLift M v ∅ = v ∅ := by
  conv_lhs => rw [fockExpand v]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    have hmem := (isNParticleState_iff S.card _).mp
      (mem_nParticleSubspace_iff.mp (singleParticleLift_fockBasis_mem_nParticleSubspace M S))
    have h0 : singleParticleLift M (fockBasis S) ∅ = 0 := by
      by_contra hne
      have hc := hmem ∅ hne
      exact hS (Finset.card_eq_zero.mp hc.symm)
    simp [h0]
  · intro h; exact False.elim (h (Finset.mem_univ ∅))

/-- Hermitian adjointness of `singleParticleLift` with respect to `fockInner`:
$\langle M u | v \rangle = \langle u | M^\dagger v \rangle$. -/
theorem fockInner_singleParticleLift_left {l : ℕ} (M : Matrix (Fin l) (Fin l) ℂ)
    (u v : FockSpace l) :
    fockInner (singleParticleLift M u) v = fockInner u (singleParticleLift Mᴴ v) := by
  suffices hbasis : ∀ (S : Finset (Fin l)) (w : FockSpace l),
      fockInner (singleParticleLift M (fockBasis S)) w =
        fockInner (fockBasis S) (singleParticleLift Mᴴ w) by
    conv_lhs => rw [fockExpand u]
    conv_rhs => rw [fockExpand u]
    simp only [map_sum, map_smul, fockInner_sum_left, fockInner_smul_left, hbasis]
  intro S
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro w
    have hf : ∀ y : FockSpace l, fockInner (fockBasis ∅) y = y ∅ := fun y ↦ by
      rw [fockInner_def, Finset.sum_eq_single ∅]
      · simp
      · intro T _ hT; simp [hT]
      · intro h; exact False.elim (h (Finset.mem_univ ∅))
    rw [singleParticleLift_fockBasis_empty, hf, hf, singleParticleLift_apply_empty]
  | @insert j S hj ih =>
    intro w
    rw [fockBasis_insert_eq_smul_create hj, map_smul, fockInner_smul_left,
      fockInner_smul_left]
    congr 1
    rw [singleParticleLift_create_apply, fockInner_sum_left]
    have hstep :
        (∑ p : Fin l, fockInner (M p j • create p (singleParticleLift M (fockBasis S))) w) =
          fockInner (fockBasis S)
            (∑ p : Fin l, (Mᴴ j p) • singleParticleLift Mᴴ (annih p w)) := by
      rw [fockInner_sum_right]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [fockInner_smul_left, fockInner_create_left, ih (annih p w), fockInner_smul_right,
        Matrix.conjTranspose_apply]
    rw [hstep, ← annih_singleParticleLift_apply Mᴴ j w, ← fockInner_create_left]

theorem fockInner_singleParticleLift_right {l : ℕ} (M : Matrix (Fin l) (Fin l) ℂ)
    (u v : FockSpace l) :
    fockInner u (singleParticleLift M v) = fockInner (singleParticleLift Mᴴ u) v := by
  rw [fockInner_singleParticleLift_left, Matrix.conjTranspose_conjTranspose]

@[simp] theorem singleParticleLift_conjTranspose_comp_unitary {l : ℕ}
    (U : Matrix.unitaryGroup (Fin l) ℂ) :
    singleParticleLift U.1ᴴ ∘ₗ singleParticleLift U.1 = LinearMap.id := by
  rw [← singleParticleLift_mul]
  have hU : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  rw [hU, singleParticleLift_one]

@[simp] theorem singleParticleLift_comp_conjTranspose_unitary {l : ℕ}
    (U : Matrix.unitaryGroup (Fin l) ℂ) :
    singleParticleLift U.1 ∘ₗ singleParticleLift U.1ᴴ = LinearMap.id := by
  rw [← singleParticleLift_mul]
  have hU : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  rw [hU, singleParticleLift_one]

@[simp] theorem singleParticleLift_conjTranspose_apply_unitary {l : ℕ}
    (U : Matrix.unitaryGroup (Fin l) ℂ) (v : FockSpace l) :
    singleParticleLift U.1ᴴ (singleParticleLift U.1 v) = v :=
  LinearMap.congr_fun (singleParticleLift_conjTranspose_comp_unitary U) v

@[simp] theorem singleParticleLift_apply_conjTranspose_unitary {l : ℕ}
    (U : Matrix.unitaryGroup (Fin l) ℂ) (v : FockSpace l) :
    singleParticleLift U.1 (singleParticleLift U.1ᴴ v) = v :=
  LinearMap.congr_fun (singleParticleLift_comp_conjTranspose_unitary U) v

@[simp] theorem singleParticleLift_star_apply_unitary {l : ℕ}
    (U : Matrix.unitaryGroup (Fin l) ℂ) (v : FockSpace l) :
    singleParticleLift (star U.1) (singleParticleLift U.1 v) = v :=
  singleParticleLift_conjTranspose_apply_unitary U v

@[simp] theorem singleParticleLift_apply_star_unitary {l : ℕ}
    (U : Matrix.unitaryGroup (Fin l) ℂ) (v : FockSpace l) :
    singleParticleLift U.1 (singleParticleLift (star U.1) v) = v :=
  singleParticleLift_apply_conjTranspose_unitary U v

theorem singleParticleLift_inv_apply {l : ℕ} (U : Matrix.unitaryGroup (Fin l) ℂ)
    (v : FockSpace l) :
    singleParticleLift (U⁻¹).1 (singleParticleLift U.1 v) = v :=
  singleParticleLift_conjTranspose_apply_unitary U v

theorem singleParticleLift_apply_inv {l : ℕ} (U : Matrix.unitaryGroup (Fin l) ℂ)
    (v : FockSpace l) :
    singleParticleLift U.1 (singleParticleLift (U⁻¹).1 v) = v :=
  singleParticleLift_apply_conjTranspose_unitary U v

/-- Unitary isometry of `singleParticleLift` with respect to `fockInner`. -/
@[simp] theorem fockInner_singleParticleLift_unitary {l : ℕ} (U : Matrix.unitaryGroup (Fin l) ℂ)
    (u v : FockSpace l) :
    fockInner (singleParticleLift U.1 u) (singleParticleLift U.1 v) = fockInner u v := by
  rw [fockInner_singleParticleLift_left, singleParticleLift_conjTranspose_apply_unitary]

/-- Unitary preservation of squared norm `fockNormSq`. -/
@[simp] theorem fockNormSq_singleParticleLift {l : ℕ} (U : Matrix.unitaryGroup (Fin l) ℂ)
    (v : FockSpace l) :
    fockNormSq (singleParticleLift U.1 v) = fockNormSq v := by
  apply Complex.ofReal_injective
  rw [← fockInner_self_eq_fockNormSq, ← fockInner_self_eq_fockNormSq,
    fockInner_singleParticleLift_unitary]

/-- Mode covariance of annihilation operators under a unitary single-particle lift:
`singleParticleLift U.1 ∘ₗ annih j =
  ∑ p, star (U.1 p j) • (annih p ∘ₗ singleParticleLift U.1)`. -/
theorem singleParticleLift_comp_annih {l : ℕ} (U : Matrix.unitaryGroup (Fin l) ℂ) (j : Fin l) :
    singleParticleLift U.1 ∘ₗ annih j =
      ∑ p : Fin l, star (U.1 p j) • (annih p ∘ₗ singleParticleLift U.1) := by
  refine LinearMap.ext fun v ↦ ?_
  calc singleParticleLift U.1 (annih j v)
      = singleParticleLift U.1
          (annih j (singleParticleLift U.1ᴴ (singleParticleLift U.1 v))) := by
        rw [singleParticleLift_conjTranspose_apply_unitary]
    _ = ∑ p : Fin l, star (U.1 p j) • annih p (singleParticleLift U.1 v) := by
        rw [annih_singleParticleLift_apply, map_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [map_smul, singleParticleLift_apply_conjTranspose_unitary, Matrix.conjTranspose_apply]
    _ = (∑ p : Fin l, star (U.1 p j) • (annih p ∘ₗ singleParticleLift U.1)) v := by
        simp [LinearMap.sum_apply]

theorem singleParticleLift_annih_apply {l : ℕ} (U : Matrix.unitaryGroup (Fin l) ℂ) (j : Fin l)
    (v : FockSpace l) :
    singleParticleLift U.1 (annih j v) =
      ∑ p : Fin l, star (U.1 p j) • annih p (singleParticleLift U.1 v) := by
  simpa [LinearMap.sum_apply] using LinearMap.congr_fun (singleParticleLift_comp_annih U j) v

end SingleParticleLift

/-! ### 2. Quadratic fermionic generators and operator exponential lift -/

section QuadraticGeneratorAndExp

/-- Quadratic one-body fermionic operator $\sum_{p, q} H_{pq}\,\psi^\dagger_p \psi_q$. -/
def quadraticFermionGen {l : ℕ} (H : Matrix (Fin l) (Fin l) ℂ) :
    FockSpace l →ₗ[ℂ] FockSpace l :=
  ∑ p : Fin l, ∑ q : Fin l, H p q • (create p ∘ₗ annih q)

theorem quadraticFermionGen_def {l : ℕ} (H : Matrix (Fin l) (Fin l) ℂ) :
    quadraticFermionGen H = ∑ p : Fin l, ∑ q : Fin l, H p q • (create p ∘ₗ annih q) := by rfl

@[simp] theorem quadraticFermionGen_apply {l : ℕ} (H : Matrix (Fin l) (Fin l) ℂ)
    (v : FockSpace l) :
    quadraticFermionGen H v = ∑ p : Fin l, ∑ q : Fin l, H p q • create p (annih q v) := by
  simp [quadraticFermionGen_def, LinearMap.sum_apply]

@[simp] theorem quadraticFermionGen_zero (l : ℕ) :
    quadraticFermionGen (0 : Matrix (Fin l) (Fin l) ℂ) = 0 := by
  simp [quadraticFermionGen_def]

theorem quadraticFermionGen_smul {l : ℕ} (c : ℂ) (H : Matrix (Fin l) (Fin l) ℂ) :
    quadraticFermionGen (c • H) = c • quadraticFermionGen H := by
  simp only [quadraticFermionGen_def, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem quadraticFermionGen_add {l : ℕ} (A B : Matrix (Fin l) (Fin l) ℂ) :
    quadraticFermionGen (A + B) = quadraticFermionGen A + quadraticFermionGen B := by
  simp only [quadraticFermionGen_def, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

/-- Symmetric-Hermitian quadratic generator
$\sum_{p, q} (\theta_{pq}\,\psi^\dagger_p \psi_q + \theta_{pq}^*\,\psi^\dagger_q \psi_p)$
parameterized by an arbitrary complex matrix $\theta$. -/
def thetaQuadraticGen {l : ℕ} (θ : Matrix (Fin l) (Fin l) ℂ) :
    FockSpace l →ₗ[ℂ] FockSpace l :=
  ∑ p : Fin l, ∑ q : Fin l,
    (θ p q • (create p ∘ₗ annih q) + star (θ p q) • (create q ∘ₗ annih p))

theorem thetaQuadraticGen_def {l : ℕ} (θ : Matrix (Fin l) (Fin l) ℂ) :
    thetaQuadraticGen θ =
      ∑ p : Fin l, ∑ q : Fin l,
        (θ p q • (create p ∘ₗ annih q) + star (θ p q) • (create q ∘ₗ annih p)) := by rfl

/-- Identification `thetaQuadraticGen θ = quadraticFermionGen (θ + θᴴ)`. -/
theorem thetaQuadraticGen_eq_quadraticFermionGen {l : ℕ} (θ : Matrix (Fin l) (Fin l) ℂ) :
    thetaQuadraticGen θ = quadraticFermionGen (θ + θᴴ) := by
  rw [thetaQuadraticGen_def, quadraticFermionGen_add, quadraticFermionGen_def,
    quadraticFermionGen_def]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
    rw [Matrix.conjTranspose_apply]

private lemma isHermitian_add_conjTranspose {l : ℕ} (θ : Matrix (Fin l) (Fin l) ℂ) :
    (θ + θᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

/-- Diagonal quadratic generator acts as $\sum_p d_p n_p$, multiplying $\ket{S}$ by
$\sum_{p \in S} d_p$. -/
theorem quadraticFermionGen_diagonal_fockBasis {l : ℕ} (d : Fin l → ℂ) (S : Finset (Fin l)) :
    quadraticFermionGen (Matrix.diagonal d) (fockBasis S) = (∑ p ∈ S, d p) • fockBasis S := by
  rw [quadraticFermionGen_apply]
  have hsum :
      (∑ p : Fin l, ∑ q : Fin l, Matrix.diagonal d p q • create p (annih q (fockBasis S))) =
        ∑ p : Fin l, d p • modeNumberOp p (fockBasis S) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single p]
    · simp [modeNumberOp_def]
    · intro q _ hqp; simp [Matrix.diagonal_apply_ne _ hqp.symm]
    · intro hp; exact False.elim (hp (Finset.mem_univ p))
  rw [hsum]
  simp only [modeNumberOp_fockBasis, smul_ite, smul_zero, ← Finset.sum_filter,
    Finset.filter_univ_mem, Finset.sum_smul]

private lemma sum_four_comm {α β M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β)
    (f : α → α → β → β → M) :
    (∑ p ∈ s, ∑ q ∈ s, ∑ a ∈ t, ∑ b ∈ t, f p q a b) =
      ∑ a ∈ t, ∑ b ∈ t, ∑ p ∈ s, ∑ q ∈ s, f p q a b := by
  have h1 : ∀ p ∈ s, (∑ q ∈ s, ∑ a ∈ t, ∑ b ∈ t, f p q a b) =
      ∑ a ∈ t, ∑ q ∈ s, ∑ b ∈ t, f p q a b := fun p _ ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 : ∀ p ∈ s, (∑ q ∈ s, ∑ b ∈ t, f p q a b) = ∑ b ∈ t, ∑ q ∈ s, f p q a b :=
    fun p _ ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]

/-- Unitary conjugation covariance of `quadraticFermionGen`:
`singleParticleLift U.1 ∘ₗ quadraticFermionGen H ∘ₗ singleParticleLift U.1ᴴ =
  quadraticFermionGen (U.1 * H * U.1ᴴ)`. -/
theorem singleParticleLift_conj_quadraticFermionGen {l : ℕ} (U : Matrix.unitaryGroup (Fin l) ℂ)
    (H : Matrix (Fin l) (Fin l) ℂ) :
    singleParticleLift U.1 ∘ₗ quadraticFermionGen H ∘ₗ singleParticleLift U.1ᴴ =
      quadraticFermionGen (U.1 * H * U.1ᴴ) := by
  refine LinearMap.ext fun v ↦ ?_
  have hterm : ∀ (p q : Fin l) (w : FockSpace l),
      singleParticleLift U.1 (create p (annih q (singleParticleLift U.1ᴴ w))) =
        ∑ a : Fin l, ∑ b : Fin l, (U.1 a p * star (U.1 b q)) • create a (annih b w) := by
    intro p q w
    rw [singleParticleLift_create_apply, singleParticleLift_annih_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_smul, singleParticleLift_apply_conjTranspose_unitary, smul_smul]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, quadraticFermionGen_apply,
    quadraticFermionGen_apply, map_sum]
  have hlhs :
      (∑ p : Fin l, singleParticleLift U.1
        (∑ q : Fin l, H p q • create p (annih q (singleParticleLift U.1ᴴ v)))) =
      ∑ p : Fin l, ∑ q : Fin l, ∑ a : Fin l, ∑ b : Fin l,
        (H p q * (U.1 a p * star (U.1 b q))) • create a (annih b v) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, hterm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ smul_smul _ _ _
  rw [hlhs, sum_four_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hsum :
      (∑ p : Fin l, ∑ q : Fin l,
        (H p q * (U.1 a p * star (U.1 b q))) • create a (annih b v)) =
      (∑ p : Fin l, ∑ q : Fin l, H p q * (U.1 a p * star (U.1 b q))) •
        create a (annih b v) := by
    simp_rw [← Finset.sum_smul]
  rw [hsum]
  congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

/-- Operator exponential $\exp(L)$ on `FockSpace l`, defined via the matrix exponential in the
canonical occupation basis `Pi.basisFun ℂ (Finset (Fin l))`. -/
noncomputable def fockOpExp {l : ℕ} (L : FockSpace l →ₗ[ℂ] FockSpace l) :
    FockSpace l →ₗ[ℂ] FockSpace l :=
  let b := Pi.basisFun ℂ (Finset (Fin l))
  Matrix.toLin b b (NormedSpace.exp (LinearMap.toMatrix b b L))

theorem fockOpExp_def {l : ℕ} (L : FockSpace l →ₗ[ℂ] FockSpace l) :
    fockOpExp L =
      Matrix.toLin (Pi.basisFun ℂ (Finset (Fin l))) (Pi.basisFun ℂ (Finset (Fin l)))
        (NormedSpace.exp
          (LinearMap.toMatrix (Pi.basisFun ℂ (Finset (Fin l)))
            (Pi.basisFun ℂ (Finset (Fin l))) L)) := by rfl

/-- Operator exponential $\exp\bigl(\sum_{p,q} A_{pq}\psi^\dagger_p \psi_q\bigr)$ of a quadratic
fermionic generator. -/
noncomputable def fockExpQuadratic {l : ℕ} (A : Matrix (Fin l) (Fin l) ℂ) :
    FockSpace l →ₗ[ℂ] FockSpace l :=
  fockOpExp (quadraticFermionGen A)

theorem fockExpQuadratic_def {l : ℕ} (A : Matrix (Fin l) (Fin l) ℂ) :
    fockExpQuadratic A = fockOpExp (quadraticFermionGen A) := by rfl

private lemma fockOpExp_conj {l : ℕ} {P Q : FockSpace l →ₗ[ℂ] FockSpace l}
    (hPQ : P ∘ₗ Q = LinearMap.id) (hQP : Q ∘ₗ P = LinearMap.id)
    (L : FockSpace l →ₗ[ℂ] FockSpace l) :
    fockOpExp (P ∘ₗ L ∘ₗ Q) = P ∘ₗ fockOpExp L ∘ₗ Q := by
  let b := Pi.basisFun ℂ (Finset (Fin l))
  apply (LinearMap.toMatrix b b).injective
  let M := LinearMap.toMatrix b b P
  let N := LinearMap.toMatrix b b Q
  have hMN : M * N = 1 := by
    rw [← LinearMap.toMatrix_comp b b b, hPQ, LinearMap.toMatrix_id]
  have hNM : N * M = 1 := by
    rw [← LinearMap.toMatrix_comp b b b, hQP, LinearMap.toMatrix_id]
  let u : (Matrix (Finset (Fin l)) (Finset (Fin l)) ℂ)ˣ := ⟨M, N, hMN, hNM⟩
  have hconj : LinearMap.toMatrix b b (P ∘ₗ L ∘ₗ Q) =
      (u : Matrix _ _ ℂ) * LinearMap.toMatrix b b L * (↑u⁻¹ : Matrix _ _ ℂ) := by
    change LinearMap.toMatrix b b (P ∘ₗ L ∘ₗ Q) = M * LinearMap.toMatrix b b L * N
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b, Matrix.mul_assoc]
  rw [fockOpExp_def, LinearMap.toMatrix_toLin, hconj, Matrix.exp_units_conj,
    LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b, fockOpExp_def,
    LinearMap.toMatrix_toLin, Matrix.mul_assoc]
  rfl

private lemma fockOpExp_of_fockBasis_eigen {l : ℕ} (L : FockSpace l →ₗ[ℂ] FockSpace l)
    (μ : Finset (Fin l) → ℂ) (hL : ∀ S : Finset (Fin l), L (fockBasis S) = μ S • fockBasis S)
    (S : Finset (Fin l)) :
    fockOpExp L (fockBasis S) = Complex.exp (μ S) • fockBasis S := by
  let b := Pi.basisFun ℂ (Finset (Fin l))
  have hb : ∀ T : Finset (Fin l), b T = fockBasis T := fun T ↦ by
    rw [Pi.basisFun_apply, ← fockBasis_def]
  have hmat : LinearMap.toMatrix b b L = Matrix.diagonal μ := by
    ext R T
    rw [LinearMap.toMatrix_apply, hb T, hL T, ← hb T, map_smul, b.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
    by_cases hRT : T = R
    · subst hRT; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hRT h),
        Matrix.diagonal_apply_ne _ (Ne.symm hRT)]
  have hexp : NormedSpace.exp μ = fun T ↦ Complex.exp (μ T) := by
    rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  rw [fockOpExp_def, hmat, Matrix.exp_diagonal, hexp, ← hb S, Matrix.toLin_self]
  rw [Finset.sum_eq_single S]
  · rw [Matrix.diagonal_apply_eq, hb S]
  · intro T _ hTS; rw [Matrix.diagonal_apply_ne _ hTS, zero_smul]
  · intro hS; exact False.elim (hS (Finset.mem_univ S))

/-- Exact lift identity on diagonal matrices:
`fockExpQuadratic (diagonal d) = singleParticleLift (exp (diagonal d))`. -/
theorem fockExpQuadratic_diagonal {l : ℕ} (d : Fin l → ℂ) :
    fockExpQuadratic (Matrix.diagonal d) =
      singleParticleLift (NormedSpace.exp (Matrix.diagonal d)) := by
  refine linearMap_ext_of_fockBasis fun S ↦ ?_
  have hexp : NormedSpace.exp d = fun p ↦ Complex.exp (d p) := by
    rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  rw [fockExpQuadratic_def,
    fockOpExp_of_fockBasis_eigen _ _ (quadraticFermionGen_diagonal_fockBasis d),
    Complex.exp_sum, Matrix.exp_diagonal, hexp, singleParticleLift_diagonal_fockBasis]

/-- For every normal matrix $A \in \mathrm{Mat}_l(\mathbb{C})$, the Fock-space exponential of its
quadratic fermionic generator coincides with `singleParticleLift (NormedSpace.exp A)`. -/
theorem fockExpQuadratic_eq_singleParticleLift_exp_of_isStarNormal {l : ℕ}
    (A : Matrix (Fin l) (Fin l) ℂ) [IsStarNormal A] :
    fockExpQuadratic A = singleParticleLift (NormedSpace.exp A) := by
  obtain ⟨V, hV, d, hd⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  let U : Matrix.unitaryGroup (Fin l) ℂ := ⟨V, hV⟩
  have hVV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hVV' : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hA : A = V * Matrix.diagonal d * Vᴴ := by
    have h1 : V * (star V * A * V) * Vᴴ = V * Matrix.diagonal d * Vᴴ := by rw [hd]
    have hstar : star V = Vᴴ := rfl
    rw [hstar] at h1
    calc A = 1 * A * 1 := by simp
      _ = (V * Vᴴ) * A * (V * Vᴴ) := by rw [hVV]
      _ = V * (Vᴴ * A * V) * Vᴴ := by simp [Matrix.mul_assoc]
      _ = V * Matrix.diagonal d * Vᴴ := h1
  let u : (Matrix (Fin l) (Fin l) ℂ)ˣ := ⟨V, Vᴴ, hVV, hVV'⟩
  have hMexp : NormedSpace.exp A = V * NormedSpace.exp (Matrix.diagonal d) * Vᴴ := by
    rw [hA]
    exact Matrix.exp_units_conj u (Matrix.diagonal d)
  have hFock : quadraticFermionGen A =
      singleParticleLift U.1 ∘ₗ quadraticFermionGen (Matrix.diagonal d) ∘ₗ
        singleParticleLift U.1ᴴ := by
    rw [singleParticleLift_conj_quadraticFermionGen, ← hA]
  rw [fockExpQuadratic_def, hFock,
    fockOpExp_conj (singleParticleLift_comp_conjTranspose_unitary U)
      (singleParticleLift_conjTranspose_comp_unitary U),
    ← fockExpQuadratic_def, fockExpQuadratic_diagonal, hMexp, singleParticleLift_mul,
    singleParticleLift_mul]
  rfl

/-- For every Hermitian matrix $H$, $\exp(i H) \in \mathrm{U}(l)$. -/
theorem exp_I_smul_mem_unitaryGroup {l : ℕ} {H : Matrix (Fin l) (Fin l) ℂ}
    (hH : H.IsHermitian) :
    NormedSpace.exp (Complex.I • H) ∈ Matrix.unitaryGroup (Fin l) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star (NormedSpace.exp (Complex.I • H)) =
      NormedSpace.exp ((-1 : ℂ) • (Complex.I • H)) := by
    change (NormedSpace.exp (Complex.I • H))ᴴ = _
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
      hH.eq, neg_smul, neg_one_smul]
  have hcomm : Commute (Complex.I • H) ((-1 : ℂ) • (Complex.I • H)) :=
    Commute.smul_right (Commute.refl (Complex.I • H)) (-1 : ℂ)
  rw [hstar, ← Matrix.exp_add_of_commute _ _ hcomm, neg_one_smul, add_neg_cancel,
    NormedSpace.exp_zero]

/-- For every Hermitian matrix $H$, the Fock exponential $\exp(i \sum_{p,q} H_{pq} \psi^\dagger_p
\psi_q)$ equals `singleParticleLift (NormedSpace.exp (Complex.I • H))`. -/
theorem fockExpQuadratic_I_smul_eq_singleParticleLift {l : ℕ} {H : Matrix (Fin l) (Fin l) ℂ}
    (hH : H.IsHermitian) :
    fockExpQuadratic (Complex.I • H) =
      singleParticleLift (NormedSpace.exp (Complex.I • H)) := by
  have hskew : (Complex.I • H)ᴴ = -(Complex.I • H) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, hH.eq, neg_smul]
  have hnorm : IsStarNormal (Complex.I • H) :=
    ⟨by change (Complex.I • H)ᴴ * (Complex.I • H) = (Complex.I • H) * (Complex.I • H)ᴴ
        rw [hskew, neg_mul, mul_neg]⟩
  exact fockExpQuadratic_eq_singleParticleLift_exp_of_isStarNormal (Complex.I • H)

/-- Exponential of $i\,\mathrm{thetaQuadraticGen}(\theta)$ equals
`singleParticleLift (NormedSpace.exp (Complex.I • (θ + θᴴ)))`. -/
theorem fockOpExp_I_smul_thetaQuadraticGen {l : ℕ} (θ : Matrix (Fin l) (Fin l) ℂ) :
    fockOpExp (Complex.I • thetaQuadraticGen θ) =
      singleParticleLift (NormedSpace.exp (Complex.I • (θ + θᴴ))) := by
  rw [thetaQuadraticGen_eq_quadraticFermionGen, ← quadraticFermionGen_smul,
    ← fockExpQuadratic_def,
    fockExpQuadratic_I_smul_eq_singleParticleLift (isHermitian_add_conjTranspose θ)]

/-- Every unitary matrix $U \in \mathrm{U}(l)$ can be written as $\exp(i H)$ for a Hermitian
matrix $H$. -/
theorem exists_isHermitian_exp_eq_of_mem_unitaryGroup {l : ℕ}
    (U : Matrix.unitaryGroup (Fin l) ℂ) :
    ∃ H : Matrix (Fin l) (Fin l) ℂ,
      H.IsHermitian ∧ NormedSpace.exp (Complex.I • H) = U.1 := by
  have hU1 : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hU2 : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hnorm : IsStarNormal U.1 := ⟨by change star U.1 * U.1 = U.1 * star U.1; rw [hU2, hU1]⟩
  obtain ⟨V, hV, d, hd⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal U.1
  let UV : Matrix.unitaryGroup (Fin l) ℂ := ⟨V, hV⟩
  have hVV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hVV' : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hd_unit : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin l) ℂ := by
    rw [← hd]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (UV⁻¹).2 U.2) hV
  have hd_norm : ∀ p : Fin l, ‖d p‖ = 1 := fun p ↦ by
    have hdiag := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp hd_unit) p) p
    have hstar : star (Matrix.diagonal d) = Matrix.diagonal (fun q ↦ star (d q)) := by
      ext i j; rcases eq_or_ne i j with rfl | hij <;> [simp; simp [hij, hij.symm]]
    rw [hstar, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
      Complex.star_def, Complex.mul_conj, Complex.ofReal_eq_one,
      Complex.normSq_eq_norm_sq] at hdiag
    nlinarith [norm_nonneg (d p)]
  choose φ hφ using fun p : Fin l ↦ (Complex.norm_eq_one_iff (d p)).mp (hd_norm p)
  let Dφ : Matrix (Fin l) (Fin l) ℂ := Matrix.diagonal (fun p ↦ (φ p : ℂ))
  let H : Matrix (Fin l) (Fin l) ℂ := V * Dφ * Vᴴ
  have hDφ_herm : Dφᴴ = Dφ := by
    ext i j; rcases eq_or_ne i j with rfl | hij <;> [simp [Dφ]; simp [Dφ, hij, hij.symm]]
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp [H, Matrix.conjTranspose_mul, hDφ_herm, Matrix.mul_assoc]
  refine ⟨H, hH, ?_⟩
  let u : (Matrix (Fin l) (Fin l) ℂ)ˣ := ⟨V, Vᴴ, hVV, hVV'⟩
  have hIH : Complex.I • H = V * Matrix.diagonal (fun p ↦ (φ p : ℂ) * Complex.I) * Vᴴ := by
    have hsmulD : Complex.I • Dφ = Matrix.diagonal (fun p ↦ (φ p : ℂ) * Complex.I) := by
      ext i j; by_cases hij : i = j <;> simp [Dφ, hij, mul_comm]
    calc Complex.I • (V * Dφ * Vᴴ)
        = (Complex.I • (V * Dφ)) * Vᴴ := (smul_mul_assoc Complex.I (V * Dφ) Vᴴ).symm
      _ = V * (Complex.I • Dφ) * Vᴴ := by rw [mul_smul_comm]
      _ = V * Matrix.diagonal (fun p ↦ (φ p : ℂ) * Complex.I) * Vᴴ := by rw [hsmulD]
  have hexp_fn : NormedSpace.exp (fun p : Fin l ↦ (φ p : ℂ) * Complex.I) = d := by
    ext p; rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]; exact hφ p
  rw [hIH]
  calc NormedSpace.exp (V * Matrix.diagonal (fun p ↦ (φ p : ℂ) * Complex.I) * Vᴴ)
      = V * NormedSpace.exp (Matrix.diagonal (fun p ↦ (φ p : ℂ) * Complex.I)) * Vᴴ :=
        Matrix.exp_units_conj u _
    _ = V * Matrix.diagonal d * Vᴴ := by rw [Matrix.exp_diagonal, hexp_fn]
    _ = V * (star V * U.1 * V) * Vᴴ := by rw [← hd]
    _ = (V * Vᴴ) * U.1 * (V * Vᴴ) := by
        change V * (Vᴴ * U.1 * V) * Vᴴ = _; simp [Matrix.mul_assoc]
    _ = U.1 := by rw [hVV, Matrix.one_mul, Matrix.mul_one]

/-- Every single-particle unitary lift `singleParticleLift U.1` equals
`fockOpExp (Complex.I • thetaQuadraticGen θ)` for some complex parameter matrix $\theta$. -/
theorem exists_theta_fockOpExp_eq_singleParticleLift {l : ℕ}
    (U : Matrix.unitaryGroup (Fin l) ℂ) :
    ∃ θ : Matrix (Fin l) (Fin l) ℂ,
      NormedSpace.exp (Complex.I • (θ + θᴴ)) = U.1 ∧
        fockOpExp (Complex.I • thetaQuadraticGen θ) = singleParticleLift U.1 := by
  obtain ⟨H, hH, hexp⟩ := exists_isHermitian_exp_eq_of_mem_unitaryGroup U
  have hsum : (1 / 2 : ℂ) • H + ((1 / 2 : ℂ) • H)ᴴ = H := by
    rw [Matrix.conjTranspose_smul, hH.eq, ← add_smul]
    norm_num
  refine ⟨(1 / 2 : ℂ) • H, ?_, ?_⟩
  · rw [hsum, hexp]
  · rw [fockOpExp_I_smul_thetaQuadraticGen, hsum, hexp]

end QuadraticGeneratorAndExp

/-! ### 3. Single-particle unitary invariance of $\Omega$, $\omega_k$, $\rho_1$, and
$\mathcal{G}_k$ -/

section SingleParticleInvariance

private lemma tensorLiftOp_sum_left {l : ℕ} {α : Type*} (s : Finset α)
    (f : α → FockSpace l →ₗ[ℂ] FockSpace l) (g : FockSpace l →ₗ[ℂ] FockSpace l) :
    tensorLiftOp (∑ a ∈ s, f a) g = ∑ a ∈ s, tensorLiftOp (f a) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, tensorLiftOp_add_left, ih, Finset.sum_insert ha]

private lemma tensorLiftOp_sum_right {l : ℕ} {α : Type*} (f : FockSpace l →ₗ[ℂ] FockSpace l)
    (s : Finset α) (g : α → FockSpace l →ₗ[ℂ] FockSpace l) :
    tensorLiftOp f (∑ a ∈ s, g a) = ∑ a ∈ s, tensorLiftOp f (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, tensorLiftOp_add_right, ih, Finset.sum_insert ha]

/-- Single-particle invariance of the Plücker operator: $[\Omega, U \otimes U] = 0$ for every
$U \in \mathrm{U}(l)$. -/
theorem pluckerOp_comp_tensorLiftOp_singleParticleLift {l : ℕ}
    (U : Matrix.unitaryGroup (Fin l) ℂ) :
    pluckerOp l ∘ₗ tensorLiftOp (singleParticleLift U.1) (singleParticleLift U.1) =
      tensorLiftOp (singleParticleLift U.1) (singleParticleLift U.1) ∘ₗ pluckerOp l := by
  let L := singleParticleLift U.1
  have hU : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  rw [pluckerOp_def, linearMap_sum_comp, linearMap_comp_sum]
  have hrhs :
      (∑ r : Fin l, tensorLiftOp L L ∘ₗ tensorLiftOp (annih r) (create r)) =
      ∑ r : Fin l, ∑ p : Fin l, ∑ q : Fin l,
        (star (U.1 p r) * U.1 q r) • tensorLiftOp (annih p ∘ₗ L) (create q ∘ₗ L) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [tensorLiftOp_comp, singleParticleLift_comp_annih, singleParticleLift_comp_create,
      tensorLiftOp_sum_left]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [tensorLiftOp_sum_right]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [tensorLiftOp_smul_left, tensorLiftOp_smul_right, smul_smul]
  rw [hrhs]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ q : Fin l,
      (∑ r : Fin l, (star (U.1 p r) * U.1 q r) • tensorLiftOp (annih p ∘ₗ L) (create q ∘ₗ L)) =
        ((U.1 * U.1ᴴ) q p) • tensorLiftOp (annih p ∘ₗ L) (create q ∘ₗ L) := fun q ↦ by
    rw [← Finset.sum_smul, Matrix.mul_apply]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.conjTranspose_apply, mul_comm]
  have hsumq :
      (∑ q : Fin l, ∑ r : Fin l,
        (star (U.1 p r) * U.1 q r) • tensorLiftOp (annih p ∘ₗ L) (create q ∘ₗ L)) =
      tensorLiftOp (annih p ∘ₗ L) (create p ∘ₗ L) := by
    rw [Finset.sum_congr rfl fun q _ ↦ hinner q, Finset.sum_eq_single p]
    · rw [hU, Matrix.one_apply_eq, one_smul]
    · intro q _ hqp; rw [hU, Matrix.one_apply_ne hqp, zero_smul]
    · intro hp; exact False.elim (hp (Finset.mem_univ p))
  rw [hsumq, tensorLiftOp_comp]

/-- Commutation `Commute (pluckerOp l) (tensorLiftOp (singleParticleLift U.1)
(singleParticleLift U.1))` in the endomorphism algebra of `TwoCopyFock l`. -/
theorem commute_pluckerOp_tensorLiftOp_singleParticleLift {l : ℕ}
    (U : Matrix.unitaryGroup (Fin l) ℂ) :
    Commute (pluckerOp l) (tensorLiftOp (singleParticleLift U.1) (singleParticleLift U.1)) :=
  pluckerOp_comp_tensorLiftOp_singleParticleLift U

/-- Single-particle invariance of $\Omega^k$: $[\Omega^k, U \otimes U] = 0$. -/
theorem pluckerOp_pow_comp_tensorLiftOp_singleParticleLift {l : ℕ} (k : ℕ)
    (U : Matrix.unitaryGroup (Fin l) ℂ) :
    (pluckerOp l ^ k) ∘ₗ tensorLiftOp (singleParticleLift U.1) (singleParticleLift U.1) =
      tensorLiftOp (singleParticleLift U.1) (singleParticleLift U.1) ∘ₗ (pluckerOp l ^ k) :=
  (commute_pluckerOp_tensorLiftOp_singleParticleLift U).pow_left k

theorem pluckerOp_pow_twoCopyState_singleParticleLift {l : ℕ} (k : ℕ)
    (U : Matrix.unitaryGroup (Fin l) ℂ) (v : FockSpace l) :
    (pluckerOp l ^ k) (twoCopyState (singleParticleLift U.1 v) (singleParticleLift U.1 v)) =
      tensorLiftOp (singleParticleLift U.1) (singleParticleLift U.1)
        ((pluckerOp l ^ k) (twoCopyState v v)) := by
  rw [← tensorLiftOp_twoCopyState]
  exact LinearMap.congr_fun (pluckerOp_pow_comp_tensorLiftOp_singleParticleLift k U)
    (twoCopyState v v)

@[simp] theorem twoCopyInner_tensorLiftOp_singleParticleLift {l : ℕ}
    (U : Matrix.unitaryGroup (Fin l) ℂ) (Φ Ψ : TwoCopyFock l) :
    twoCopyInner
        (tensorLiftOp (singleParticleLift U.1) (singleParticleLift U.1) Φ)
        (tensorLiftOp (singleParticleLift U.1) (singleParticleLift U.1) Ψ) =
      twoCopyInner Φ Ψ := by
  rw [twoCopyInner_tensorLiftOp_left (fockInner_singleParticleLift_left U.1)
    (fockInner_singleParticleLift_left U.1), ← LinearMap.comp_apply, tensorLiftOp_comp,
    singleParticleLift_conjTranspose_comp_unitary, tensorLiftOp_id, LinearMap.id_apply]

@[simp] theorem twoCopyNormSq_tensorLiftOp_singleParticleLift {l : ℕ}
    (U : Matrix.unitaryGroup (Fin l) ℂ) (Ψ : TwoCopyFock l) :
    twoCopyNormSq (tensorLiftOp (singleParticleLift U.1) (singleParticleLift U.1) Ψ) =
      twoCopyNormSq Ψ := by
  apply Complex.ofReal_injective
  rw [← twoCopyInner_self_eq_twoCopyNormSq, ← twoCopyInner_self_eq_twoCopyNormSq,
    twoCopyInner_tensorLiftOp_singleParticleLift]

/-- Single-particle unitary invariance of the order-$k$ twisted purity:
$\omega_k(U\ket{v}) = \omega_k(\ket{v})$. -/
@[simp] theorem twistedPurity_singleParticleLift {l : ℕ} (k : ℕ)
    (U : Matrix.unitaryGroup (Fin l) ℂ) (v : FockSpace l) :
    twistedPurity k (singleParticleLift U.1 v) = twistedPurity k v := by
  rw [twistedPurity_def, twistedPurity_def, pluckerOp_pow_twoCopyState_singleParticleLift,
    ← map_smul, twoCopyNormSq_tensorLiftOp_singleParticleLift]

/-- Single-particle unitary invariance of the correlated state classes $\mathcal{G}_k$:
$U\ket{v} \in \mathcal{G}_k \iff \ket{v} \in \mathcal{G}_k$. -/
theorem inCorrelatedClass_singleParticleLift_iff {l : ℕ} (k n : ℕ)
    (U : Matrix.unitaryGroup (Fin l) ℂ) (v : FockSpace l) :
    InCorrelatedClass k n (singleParticleLift U.1 v) ↔ InCorrelatedClass k n v := by
  have hfwd : ∀ (V : Matrix.unitaryGroup (Fin l) ℂ) (w : FockSpace l),
      InCorrelatedClass k n w → InCorrelatedClass k n (singleParticleLift V.1 w) := by
    intro V w hw
    obtain ⟨hw1, hw2⟩ := (inCorrelatedClass_iff k n w).mp hw
    refine (inCorrelatedClass_iff k n _).mpr ⟨isNParticleState_singleParticleLift V.1 hw1, ?_⟩
    rw [pluckerOp_pow_twoCopyState_singleParticleLift, hw2, map_zero]
  refine ⟨fun h ↦ ?_, hfwd U v⟩
  have h' := hfwd U⁻¹ (singleParticleLift U.1 v) h
  rwa [singleParticleLift_inv_apply] at h'

/-- If $\ket{w}$ belongs to $\mathcal{G}_k$ in some single-particle mode basis (so $\ket{v} =
U\ket{w}$), then $\ket{v} \in \mathcal{G}_k$. -/
theorem inCorrelatedClass_of_exists_singleParticleLift {l k n : ℕ} {v : FockSpace l}
    (h : ∃ (U : Matrix.unitaryGroup (Fin l) ℂ) (w : FockSpace l),
      InCorrelatedClass k n w ∧ v = singleParticleLift U.1 w) :
    InCorrelatedClass k n v := by
  rcases h with ⟨U, w, hw, rfl⟩
  exact (inCorrelatedClass_singleParticleLift_iff k n U w).mpr hw

/-- Hermiticity of the single-particle reduced density matrix $\rho_1(\ket{v})$. -/
theorem isHermitian_oneRdm {l : ℕ} (v : FockSpace l) : (oneRdm v).IsHermitian := by
  ext p q
  rw [Matrix.conjTranspose_apply, star_oneRdm_apply]

/-- Unitary covariance of the single-particle 1-RDM:
$\rho_1(U\ket{v}) = U\,\rho_1(\ket{v})\,U^\dagger$. -/
theorem oneRdm_singleParticleLift {l : ℕ} (U : Matrix.unitaryGroup (Fin l) ℂ) (v : FockSpace l) :
    oneRdm (singleParticleLift U.1 v) = U.1 * oneRdm v * U.1ᴴ := by
  ext p q
  rw [oneRdm_eq_fockInner_annih, annih_singleParticleLift_apply, annih_singleParticleLift_apply,
    fockInner_sum_left]
  simp_rw [fockInner_sum_right, fockInner_smul_left, fockInner_smul_right,
    fockInner_singleParticleLift_unitary, ← oneRdm_eq_fockInner_annih]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

end SingleParticleInvariance

/-! ### 4. Complete Slater determinant characterization of $\mathcal{G}_1$ -/

section SlaterCharacterization

/-- An $n$-fermion Slater determinant state (up to scalar multiple / ray), of the form
$c\,U\ket{S_0}$ with $U \in \mathrm{U}(l)$ and $|S_0| = n$. -/
def IsSlaterState {l : ℕ} (n : ℕ) (v : FockSpace l) : Prop :=
  ∃ (U : Matrix.unitaryGroup (Fin l) ℂ) (S₀ : Finset (Fin l)) (c : ℂ),
    S₀.card = n ∧ v = c • singleParticleLift U.1 (fockBasis S₀)

theorem isSlaterState_def {l : ℕ} (n : ℕ) (v : FockSpace l) :
    IsSlaterState n v =
      ∃ (U : Matrix.unitaryGroup (Fin l) ℂ) (S₀ : Finset (Fin l)) (c : ℂ),
        S₀.card = n ∧ v = c • singleParticleLift U.1 (fockBasis S₀) := by rfl

@[simp] theorem isSlaterState_iff {l : ℕ} (n : ℕ) (v : FockSpace l) :
    IsSlaterState n v ↔
      ∃ (U : Matrix.unitaryGroup (Fin l) ℂ) (S₀ : Finset (Fin l)) (c : ℂ),
        S₀.card = n ∧ v = c • singleParticleLift U.1 (fockBasis S₀) := Iff.rfl

/-- Normalized orbital-rotated Slater state $\ket{v} = U\ket{S_0}$ with $U \in \mathrm{U}(l)$ and
$|S_0| = n$. -/
def IsUnitSlaterState {l : ℕ} (n : ℕ) (v : FockSpace l) : Prop :=
  ∃ (U : Matrix.unitaryGroup (Fin l) ℂ) (S₀ : Finset (Fin l)),
    S₀.card = n ∧ v = singleParticleLift U.1 (fockBasis S₀)

theorem isUnitSlaterState_def {l : ℕ} (n : ℕ) (v : FockSpace l) :
    IsUnitSlaterState n v =
      ∃ (U : Matrix.unitaryGroup (Fin l) ℂ) (S₀ : Finset (Fin l)),
        S₀.card = n ∧ v = singleParticleLift U.1 (fockBasis S₀) := by rfl

@[simp] theorem isUnitSlaterState_iff {l : ℕ} (n : ℕ) (v : FockSpace l) :
    IsUnitSlaterState n v ↔
      ∃ (U : Matrix.unitaryGroup (Fin l) ℂ) (S₀ : Finset (Fin l)),
        S₀.card = n ∧ v = singleParticleLift U.1 (fockBasis S₀) := Iff.rfl

/-- Exponential quadratic Slater parameterization
$\ket{v} = \exp\bigl(i\sum_{p,q}(\theta_{pq}\psi^\dagger_p\psi_q +
\theta_{pq}^*\psi^\dagger_q\psi_p)\bigr)\ket{S_0}$ with $|S_0| = n$. -/
def IsExpThetaSlaterState {l : ℕ} (n : ℕ) (v : FockSpace l) : Prop :=
  ∃ (θ : Matrix (Fin l) (Fin l) ℂ) (S₀ : Finset (Fin l)),
    S₀.card = n ∧ v = fockOpExp (Complex.I • thetaQuadraticGen θ) (fockBasis S₀)

theorem isExpThetaSlaterState_def {l : ℕ} (n : ℕ) (v : FockSpace l) :
    IsExpThetaSlaterState n v =
      ∃ (θ : Matrix (Fin l) (Fin l) ℂ) (S₀ : Finset (Fin l)),
        S₀.card = n ∧ v = fockOpExp (Complex.I • thetaQuadraticGen θ) (fockBasis S₀) := by rfl

@[simp] theorem isExpThetaSlaterState_iff {l : ℕ} (n : ℕ) (v : FockSpace l) :
    IsExpThetaSlaterState n v ↔
      ∃ (θ : Matrix (Fin l) (Fin l) ℂ) (S₀ : Finset (Fin l)),
        S₀.card = n ∧ v = fockOpExp (Complex.I • thetaQuadraticGen θ) (fockBasis S₀) := Iff.rfl

/-- Equivalence between unitary orbital-rotated Slater states $U\ket{S_0}$ and quadratic
exponential Slater states $\exp(i\,\mathrm{thetaQuadraticGen}(\theta))\ket{S_0}$. -/
theorem isUnitSlaterState_iff_isExpThetaSlaterState {l n : ℕ} (v : FockSpace l) :
    IsUnitSlaterState n v ↔ IsExpThetaSlaterState n v := by
  refine ⟨?_, ?_⟩
  · rintro ⟨U, S₀, hS₀, rfl⟩
    obtain ⟨θ, _, hθ⟩ := exists_theta_fockOpExp_eq_singleParticleLift U
    exact ⟨θ, S₀, hS₀, by rw [hθ]⟩
  · rintro ⟨θ, S₀, hS₀, rfl⟩
    let U : Matrix.unitaryGroup (Fin l) ℂ :=
      ⟨NormedSpace.exp (Complex.I • (θ + θᴴ)),
        exp_I_smul_mem_unitaryGroup (isHermitian_add_conjTranspose θ)⟩
    exact ⟨U, S₀, hS₀, fockOpExp_I_smul_thetaQuadraticGen θ ▸ rfl⟩

theorem IsUnitSlaterState.isSlaterState {l n : ℕ} {v : FockSpace l}
    (hv : IsUnitSlaterState n v) : IsSlaterState n v := by
  rcases hv with ⟨U, S₀, hS₀, rfl⟩
  exact ⟨U, S₀, 1, hS₀, (one_smul ℂ _).symm⟩

theorem IsUnitSlaterState.fockNormSq_eq_one {l n : ℕ} {v : FockSpace l}
    (hv : IsUnitSlaterState n v) : fockNormSq v = 1 := by
  rcases hv with ⟨U, S₀, _, rfl⟩
  rw [fockNormSq_singleParticleLift]
  apply Complex.ofReal_injective
  rw [← fockInner_self_eq_fockNormSq, fockInner_fockBasis]
  simp

/-- Every Slater state belongs to $\mathcal{G}_1$. -/
theorem IsSlaterState.inCorrelatedClass_one {l n : ℕ} {v : FockSpace l}
    (hv : IsSlaterState n v) : InCorrelatedClass 1 n v := by
  rcases hv with ⟨U, S₀, c, hS₀, rfl⟩
  exact InCorrelatedClass.smul c
    ((inCorrelatedClass_singleParticleLift_iff 1 n U (fockBasis S₀)).mpr
      (inCorrelatedClass_fockBasis (le_refl 1) S₀ hS₀))

theorem IsUnitSlaterState.inCorrelatedClass_one {l n : ℕ} {v : FockSpace l}
    (hv : IsUnitSlaterState n v) : InCorrelatedClass 1 n v :=
  hv.isSlaterState.inCorrelatedClass_one

private lemma oneRdm_diag_eq_sum_normSq_filter {l : ℕ} (w : FockSpace l) (p : Fin l) :
    oneRdm w p p =
      ((∑ S ∈ (Finset.univ : Finset (Finset (Fin l))).filter (p ∈ ·),
        Complex.normSq (w S) : ℝ) : ℂ) := by
  rw [oneRdm_apply, ← LinearMap.comp_apply, ← modeNumberOp_def, fockInner_def,
    Finset.sum_filter, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [modeNumberOp_apply]
  by_cases hpS : p ∈ S
  · simp [hpS, mul_comm, Complex.mul_conj]
  · simp [hpS]

/-- Every normalized state $\ket{v} \in \mathcal{G}_1$ has the form $c\,U\ket{S_0}$ with
$U \in \mathrm{U}(l)$, $|S_0| = n$, and $|c| = 1$. -/
theorem exists_unit_phase_slater_of_inCorrelatedClass_one {l n : ℕ} {v : FockSpace l}
    (hv_norm : fockNormSq v = 1) (hv : InCorrelatedClass 1 n v) :
    ∃ (U : Matrix.unitaryGroup (Fin l) ℂ) (S₀ : Finset (Fin l)) (c : ℂ),
      ‖c‖ = 1 ∧ S₀.card = n ∧ v = c • singleParticleLift U.1 (fockBasis S₀) := by
  have hHerm : (oneRdm v).IsHermitian := isHermitian_oneRdm v
  let U₀ : Matrix.unitaryGroup (Fin l) ℂ := hHerm.eigenvectorUnitary
  let d : Fin l → ℝ := hHerm.eigenvalues
  let w : FockSpace l := singleParticleLift (U₀⁻¹).1 v
  have hw_norm : fockNormSq w = 1 := by
    rw [fockNormSq_singleParticleLift, hv_norm]
  have hw_corr : InCorrelatedClass 1 n w :=
    (inCorrelatedClass_singleParticleLift_iff 1 n U₀⁻¹ v).mpr hv
  have hw_n : IsNParticleState n w := ((inCorrelatedClass_iff 1 n w).mp hw_corr).1
  have hw_pur : twistedPurity 1 w = 0 := (twistedPurity_eq_zero_iff hw_n).mpr hw_corr
  have hw_rdm : oneRdm w = Matrix.diagonal (fun p ↦ (d p : ℂ)) := by
    rw [oneRdm_singleParticleLift]
    have hinv1 : (U₀⁻¹).1 = star U₀.1 := rfl
    have hinv2 : (star U₀.1)ᴴ = U₀.1 := Matrix.conjTranspose_conjTranspose U₀.1
    rw [hinv1, hinv2]
    have hspec := hHerm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at hspec
    change star U₀.1 * oneRdm v * star (star U₀.1) = _ at hspec
    rw [star_star] at hspec
    simpa [d, Function.comp_def, Matrix.mul_assoc] using hspec
  let occ : Fin l → ℝ := fun p ↦
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin l))).filter (p ∈ ·), Complex.normSq (w S)
  have hd_eq : ∀ p : Fin l, d p = occ p := fun p ↦ by
    apply Complex.ofReal_injective
    have hdiag := congr_fun (congr_fun hw_rdm p) p
    rw [Matrix.diagonal_apply_eq, oneRdm_diag_eq_sum_normSq_filter] at hdiag
    exact hdiag.symm
  have hd_bounds : ∀ p : Fin l, 0 ≤ d p ∧ d p ≤ 1 := fun p ↦ by
    rw [hd_eq p]
    refine ⟨Finset.sum_nonneg fun S _ ↦ Complex.normSq_nonneg (w S), ?_⟩
    calc occ p ≤ ∑ S : Finset (Fin l), Complex.normSq (w S) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun S _ _ ↦ Complex.normSq_nonneg (w S)
      _ = fockNormSq w := (fockNormSq_def w).symm
      _ = 1 := hw_norm
  have htr : ∑ p : Fin l, d p * (1 - d p) = 0 := by
    have h1 := twistedPurity_one_eq_trace_sub_sq hw_norm
    rw [hw_pur, Complex.ofReal_zero, hw_rdm, Matrix.diagonal_mul_diagonal, Matrix.trace_sub,
      Matrix.trace_diagonal, Matrix.trace_diagonal, ← Finset.sum_sub_distrib] at h1
    have h2 : (∑ p : Fin l, ((d p : ℂ) - (d p : ℂ) * (d p : ℂ))) =
        ((∑ p : Fin l, d p * (1 - d p) : ℝ) : ℂ) := by
      push_cast; exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [h2] at h1
    exact Complex.ofReal_eq_zero.mp h1.symm
  have hd_idemp : ∀ p : Fin l, d p = 0 ∨ d p = 1 := fun p ↦ by
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
      mul_nonneg (hd_bounds q).1 (sub_nonneg.mpr (hd_bounds q).2)).mp htr p (Finset.mem_univ p)
    rcases mul_eq_zero.mp hzero with hp0 | hp1
    · exact Or.inl hp0
    · exact Or.inr (sub_eq_zero.mp hp1).symm
  classical
  let S₀ : Finset (Fin l) := Finset.univ.filter (fun p ↦ d p = 1)
  have hsupp : ∀ T : Finset (Fin l), w T ≠ 0 → T = S₀ := by
    intro T hwT
    have hpos : 0 < Complex.normSq (w T) := Complex.normSq_pos.mpr hwT
    ext p
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hpT ↦ ?_, fun hdp1 ↦ ?_⟩
    · have hle : Complex.normSq (w T) ≤ occ p :=
        Finset.single_le_sum (fun S _ ↦ Complex.normSq_nonneg (w S))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hpT⟩)
      have hpos_d : 0 < d p := by linarith [hd_eq p]
      exact (hd_idemp p).resolve_left (ne_of_gt hpos_d)
    · by_contra hpT
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Finset (Fin l))) (p ∈ ·) (fun S ↦ Complex.normSq (w S))
      rw [← fockNormSq_def, hw_norm] at hsplit
      have hcomp0 : ∑ S ∈ (Finset.univ : Finset (Finset (Fin l))).filter (fun S ↦ p ∉ S),
          Complex.normSq (w S) = 0 := by linarith [hd_eq p]
      have hle : Complex.normSq (w T) ≤
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin l))).filter (fun S ↦ p ∉ S),
            Complex.normSq (w S) :=
        Finset.single_le_sum (fun S _ ↦ Complex.normSq_nonneg (w S))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hpT⟩)
      linarith
  have hw_eq : w = w S₀ • fockBasis S₀ := by
    ext T
    rw [Pi.smul_apply, smul_eq_mul, fockBasis_apply]
    by_cases hTS : T = S₀
    · subst hTS; simp
    · simp [hTS, Decidable.byContradiction fun hne ↦ hTS (hsupp T hne)]
  have hwS₀_norm : ‖w S₀‖ = 1 := by
    have hns : Complex.normSq (w S₀) = 1 := by
      have h := hw_norm
      rw [fockNormSq_def, Finset.sum_eq_single S₀] at h
      · exact h
      · intro T _ hTS
        have hwT : w T = 0 := Decidable.byContradiction fun hne ↦ hTS (hsupp T hne)
        simp [hwT]
      · intro h0; exact False.elim (h0 (Finset.mem_univ S₀))
    rw [Complex.normSq_eq_norm_sq] at hns
    nlinarith [norm_nonneg (w S₀)]
  have hwS₀_ne : w S₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hwS₀_norm; norm_num at hwS₀_norm
  have hS₀_card : S₀.card = n := ((isNParticleState_iff n w).mp hw_n) S₀ hwS₀_ne
  refine ⟨U₀, S₀, w S₀, hwS₀_norm, hS₀_card, ?_⟩
  have hv_eq : singleParticleLift U₀.1 w = v := singleParticleLift_apply_inv U₀ v
  calc v = singleParticleLift U₀.1 w := hv_eq.symm
    _ = singleParticleLift U₀.1 (w S₀ • fockBasis S₀) := congrArg (singleParticleLift U₀.1) hw_eq
    _ = w S₀ • singleParticleLift U₀.1 (fockBasis S₀) := map_smul _ _ _

/-- Characterization of normalized states in $\mathcal{G}_1$ up to unit global phase across all
mode and particle numbers (including $n = 0$). -/
theorem inCorrelatedClass_one_iff_exists_unit_phase_slater {l n : ℕ} {v : FockSpace l}
    (hv_norm : fockNormSq v = 1) :
    InCorrelatedClass 1 n v ↔
      ∃ (U : Matrix.unitaryGroup (Fin l) ℂ) (S₀ : Finset (Fin l)) (c : ℂ),
        ‖c‖ = 1 ∧ S₀.card = n ∧ v = c • singleParticleLift U.1 (fockBasis S₀) := by
  refine ⟨exists_unit_phase_slater_of_inCorrelatedClass_one hv_norm, ?_⟩
  rintro ⟨U, S₀, c, _, hS₀, rfl⟩
  exact IsSlaterState.inCorrelatedClass_one ⟨U, S₀, c, hS₀, rfl⟩

/-- Complete normalized Slater characterization for $n \ge 1$: a normalized state $\ket{v}$
belongs to $\mathcal{G}_1$ if and only if $\ket{v} = U\ket{S_0}$ for some $U \in \mathrm{U}(l)$
and $|S_0| = n$. -/
theorem inCorrelatedClass_one_iff_isUnitSlaterState {l n : ℕ} {v : FockSpace l}
    (hv_norm : fockNormSq v = 1) (hn : 0 < n) :
    InCorrelatedClass 1 n v ↔ IsUnitSlaterState n v := by
  refine ⟨fun hv ↦ ?_, IsUnitSlaterState.inCorrelatedClass_one⟩
  obtain ⟨U₀, S₀, c, hc, hS₀, rfl⟩ := exists_unit_phase_slater_of_inCorrelatedClass_one hv_norm hv
  obtain ⟨p₀, hp₀⟩ : S₀.Nonempty := Finset.card_pos.mp (hS₀ ▸ hn)
  classical
  let d : Fin l → ℂ := fun p ↦ if p = p₀ then c else 1
  let D : Matrix (Fin l) (Fin l) ℂ := Matrix.diagonal d
  have hD : D ∈ Matrix.unitaryGroup (Fin l) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hstar : star D = Matrix.diagonal (fun p ↦ star (d p)) := by
      ext p q; rcases eq_or_ne p q with rfl | hpq <;> [simp [D]; simp [D, hpq, hpq.symm]]
    rw [hstar, Matrix.diagonal_mul_diagonal]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      dsimp only [d]
      split_ifs with hp
      · rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq,
          hc, one_pow]
      · simp
    · simp [hpq]
  have hprod : (∏ p ∈ S₀, d p) = c := by
    rw [Finset.prod_eq_single p₀]
    · simp [d]
    · intro p _ hpp₀; simp [d, hpp₀]
    · intro hnot; exact False.elim (hnot hp₀)
  have hD_basis : singleParticleLift D (fockBasis S₀) = c • fockBasis S₀ := by
    rw [singleParticleLift_diagonal_fockBasis, hprod]
  let U : Matrix.unitaryGroup (Fin l) ℂ := U₀ * ⟨D, hD⟩
  refine ⟨U, S₀, hS₀, ?_⟩
  change c • singleParticleLift U₀.1 (fockBasis S₀) =
    singleParticleLift (U₀.1 * D) (fockBasis S₀)
  rw [singleParticleLift_mul, LinearMap.comp_apply, hD_basis, map_smul]

/-- Complete normalized Slater characterization in quadratic exponential form for $n \ge 1$:
$\ket{v} \in \mathcal{G}_1 \iff
\ket{v} = \exp(i\,\mathrm{thetaQuadraticGen}(\theta))\ket{S_0}$. -/
theorem inCorrelatedClass_one_iff_isExpThetaSlaterState {l n : ℕ} {v : FockSpace l}
    (hv_norm : fockNormSq v = 1) (hn : 0 < n) :
    InCorrelatedClass 1 n v ↔ IsExpThetaSlaterState n v :=
  (inCorrelatedClass_one_iff_isUnitSlaterState hv_norm hn).trans
    (isUnitSlaterState_iff_isExpThetaSlaterState v)

/-- Any nonzero state belongs to $\mathcal{G}_1$ if and only if it is a Slater state. -/
theorem inCorrelatedClass_one_iff_isSlaterState_of_ne_zero {l n : ℕ} {v : FockSpace l}
    (hv_ne : v ≠ 0) :
    InCorrelatedClass 1 n v ↔ IsSlaterState n v := by
  refine ⟨fun hv ↦ ?_, IsSlaterState.inCorrelatedClass_one⟩
  have hpos : 0 < fockNormSq v :=
    lt_of_le_of_ne (fockNormSq_nonneg v) (Ne.symm ((fockNormSq_eq_zero_iff v).not.mpr hv_ne))
  let r : ℝ := Real.sqrt (fockNormSq v)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
  let v' : FockSpace l := (r : ℂ)⁻¹ • v
  have hv'_norm : fockNormSq v' = 1 := by
    apply Complex.ofReal_injective
    rw [← fockInner_self_eq_fockNormSq, fockInner_smul_left, fockInner_smul_right,
      fockInner_self_eq_fockNormSq, Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal]
    have hsq : r ^ 2 = fockNormSq v := Real.sq_sqrt (le_of_lt hpos)
    rw [← hsq]
    push_cast
    field_simp [hr_ne]
  have hv'_corr : InCorrelatedClass 1 n v' := InCorrelatedClass.smul (r : ℂ)⁻¹ hv
  obtain ⟨U, S₀, c, _, hS₀, hv'_eq⟩ :=
    exists_unit_phase_slater_of_inCorrelatedClass_one hv'_norm hv'_corr
  refine ⟨U, S₀, (r : ℂ) * c, hS₀, ?_⟩
  calc v = (r : ℂ) • v' := by simp [v', smul_smul, hr_ne]
    _ = ((r : ℂ) * c) • singleParticleLift U.1 (fockBasis S₀) := by rw [hv'_eq, smul_smul]

/-- Complete ray-level Slater characterization for $n \le l$: a state $\ket{v} \in
\mathrm{FockSpace}(l)$ belongs to $\mathcal{G}_1$ if and only if it is a Slater state. -/
theorem inCorrelatedClass_one_iff_isSlaterState {l n : ℕ} (hnl : n ≤ l) (v : FockSpace l) :
    InCorrelatedClass 1 n v ↔ IsSlaterState n v := by
  by_cases hv : v = 0
  · subst hv
    refine ⟨fun _ ↦ ?_, IsSlaterState.inCorrelatedClass_one⟩
    have hcard : (Finset.univ : Finset (Fin l)).card = l := Finset.card_fin l
    obtain ⟨S₀, hS₀⟩ := Finset.exists_subset_card_eq (hcard ▸ hnl)
    exact ⟨1, S₀, 0, hS₀.2, (zero_smul ℂ _).symm⟩
  · exact inCorrelatedClass_one_iff_isSlaterState_of_ne_zero hv

/-- Vanishing single-body twisted purity $\omega_1(\ket{v}) = 0$ characterizes Slater states
among all $n$-fermion states ($n \le l$). -/
theorem twistedPurity_one_eq_zero_iff_isSlaterState {l n : ℕ} (hnl : n ≤ l) {v : FockSpace l}
    (hv : IsNParticleState n v) :
    twistedPurity 1 v = 0 ↔ IsSlaterState n v :=
  (twistedPurity_eq_zero_iff hv).trans (inCorrelatedClass_one_iff_isSlaterState hnl v)

/-- Vanishing $\mathrm{Tr}(\rho_1 - \rho_1^2) = 0$ characterizes normalized Slater states for
$n \ge 1$. -/
theorem trace_oneRdm_sub_sq_eq_zero_iff_isUnitSlaterState {l n : ℕ} {v : FockSpace l}
    (hv_norm : fockNormSq v = 1) (hn : 0 < n) (hv : IsNParticleState n v) :
    (oneRdm v - oneRdm v * oneRdm v).trace = 0 ↔ IsUnitSlaterState n v := by
  rw [← twistedPurity_one_eq_trace_sub_sq hv_norm, Complex.ofReal_eq_zero,
    twistedPurity_eq_zero_iff hv, inCorrelatedClass_one_iff_isUnitSlaterState hv_norm hn]

end SlaterCharacterization

end Papers.arxiv_2309_07956
