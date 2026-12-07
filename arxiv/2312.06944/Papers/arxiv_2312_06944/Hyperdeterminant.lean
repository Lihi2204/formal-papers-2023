module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Dobes, Naihuan Jing, "Qubits as
   Hypermatrices and Entanglement", arXiv:2312.06944 (v3), https://arxiv.org/abs/2312.06944,
   DOI: https://doi.org/10.1088/1402-4896/ad3989. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.HigherOrderSVD.Basic
public import PaperLib.LinearAlgebra.NonnegativeTensor.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Cuboid Hypermatrices, Mode Transposes, and Cayley's Combinatorial Hyperdeterminant

This module formalizes the multilinear algebra preliminaries on cuboid hypermatrices under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on
`PaperLib.LinearAlgebra.HigherOrderSVD.Basic` and
`PaperLib.LinearAlgebra.NonnegativeTensor.Basic` inside `namespace Papers.arxiv_2312_06944`.

## Main declarations

* `Papers.arxiv_2312_06944.CuboidHypermatrix`: uniform-dimension order-`N` side-length-`n`
  cuboid hypermatrices `Hypermatrix N (Fin n) R` (`(Fin N → Fin n) → R`).
* `Papers.arxiv_2312_06944.multilinearContract_update_add`,
  `Papers.arxiv_2312_06944.multilinearContract_update_smul`,
  `Papers.arxiv_2312_06944.multilinearContract_sum_smul_outerProd`: mode-wise multilinearity of
  all-mode contraction in the matrix tuple and its interaction with linear combinations of rank-one
  outer products.
* `Papers.arxiv_2312_06944.piTranspose`, `Papers.arxiv_2312_06944.piTranspose_eq_permuteModes`,
  `Papers.arxiv_2312_06944.isHOSVD_piTranspose`: the `π`-transpose of a cuboid hypermatrix, its
  identification with `Matrix.permuteModes R π.symm`, algebraic laws, and HOSVD equivariance.
* `Papers.arxiv_2312_06944.combinatorialHyperdet`,
  `Papers.arxiv_2312_06944.combinatorialHyperdetEven`,
  `Papers.arxiv_2312_06944.combinatorialHyperdet_star`,
  `Papers.arxiv_2312_06944.combinatorialHyperdet_eq_zero_of_even_pred`,
  `Papers.arxiv_2312_06944.combinatorialHyperdet_eq_combinatorialHyperdetEven`: Cayley's first
  (combinatorial) hyperdeterminant, conjugation equivariance, odd-order vanishing (`2 ≤ n`), and
  even-order reduction.
* `Papers.arxiv_2312_06944.combinatorialHyperdet_multilinearContract`,
  `Papers.arxiv_2312_06944.combinatorialHyperdet_multilinearContract_specialLinear`,
  `Papers.arxiv_2312_06944.combinatorialHyperdet_piTranspose`: determinant-product scaling under
  all-mode matrix contraction, special linear invariance (`SL(n)` invariance), and mode-permutation
  invariance.
* `Papers.arxiv_2312_06944.combinatorialHyperdet_fin_two`: explicit `2 × 2` evaluation and
  concrete non-vacuity witnesses.

## Source correspondence

This module corresponds to Section 2 (Preliminaries) of Isaac Dobes and Naihuan
Jing, *Qubits as Hypermatrices and Entanglement* (`arXiv:2312.06944v3`):
* Outer product and multilinear multiplication calculus (eqs. (2.1)–(2.4)):
  `Matrix.outerProd`, `Matrix.multilinearContract`, `Matrix.multilinearContract_add`,
  `Matrix.multilinearContract_smul`, `multilinearContract_update_add`,
  `multilinearContract_update_smul`, `multilinearContract_sum_smul_outerProd`.
* Higher-order singular value decomposition and mode unfoldings:
  `Matrix.IsHOSVD`, `Matrix.exists_isHOSVD`, `Matrix.modeSliceNorm_eq_of_isHOSVD`,
  `Matrix.modeUnfold_eq_of_isHOSVD`.
* Mode permutations and cuboid hypermatrices (eq. (2.11)):
  `CuboidHypermatrix`, `piTranspose`, `piTranspose_eq_permuteModes`, `isHOSVD_piTranspose`.
* Cayley's first / combinatorial hyperdeterminant, odd-order vanishing, and even-order formula
  (eqs. (2.12)–(2.13)):
  `combinatorialHyperdet`, `combinatorialHyperdetEven`,
  `combinatorialHyperdet_eq_zero_of_even_pred`,
  `combinatorialHyperdet_eq_combinatorialHyperdetEven`.
* Proposition 2.1 (eq. (2.14)):
  `combinatorialHyperdet_multilinearContract_specialLinear`.
-/

@[expose] public section

namespace Papers.arxiv_2312_06944

open PaperLib
open scoped Matrix

/-! ### 1. Cuboid hypermatrices and multilinear multiplication calculus -/

section MultilinearCalculus

/-- Cuboid hypermatrix of order `N` and side length `n` over `R`, modeled on the canonical
`Hypermatrix` carrier `Hypermatrix N (Fin n) R` (`(Fin N → Fin n) → R`). -/
abbrev CuboidHypermatrix (N n : ℕ) (R : Type*) : Type _ := Hypermatrix N (Fin n) R

/-- Updating a single mode matrix of `Matrix.multilinearContract` to `0` annihilates the
contraction. -/
@[simp] theorem multilinearContract_update_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ Ω : ι → Type*} [∀ k, Fintype (Θ k)] {R : Type*} [CommSemiring R]
    (U : (k : ι) → Matrix (Ω k) (Θ k) R) (k : ι) (G : ((k : ι) → Θ k) → R) :
    Matrix.multilinearContract (Function.update U k 0) G = 0 := by
  ext ω
  simp only [Matrix.multilinearContract_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun θ _ ↦ ?_
  have hzero : (∏ j : ι, Function.update U k 0 j (ω j) (θ j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  rw [hzero, zero_mul]

/-- Updating a single mode matrix of `Matrix.multilinearContract` is additive in that mode. -/
theorem multilinearContract_update_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ Ω : ι → Type*} [∀ k, Fintype (Θ k)] {R : Type*} [CommSemiring R]
    (U : (k : ι) → Matrix (Ω k) (Θ k) R) (k : ι) (A B : Matrix (Ω k) (Θ k) R)
    (G : ((k : ι) → Θ k) → R) :
    Matrix.multilinearContract (Function.update U k (A + B)) G =
      Matrix.multilinearContract (Function.update U k A) G +
        Matrix.multilinearContract (Function.update U k B) G := by
  ext ω
  simp only [Matrix.multilinearContract_apply, Pi.add_apply]
  have hprod : ∀ θ : (j : ι) → Θ j,
      (∏ j : ι, Function.update U k (A + B) j (ω j) (θ j)) =
        (∏ j : ι, Function.update U k A j (ω j) (θ j)) +
          (∏ j : ι, Function.update U k B j (ω j) (θ j)) := fun θ ↦ by
    have h1 := congr_fun (Matrix.outerProd_update_add
      (fun j : ι ↦ fun θ_j : Θ j ↦ U j (ω j) θ_j) k (A (ω k)) (B (ω k))) θ
    simp only [Matrix.outerProd_apply, Pi.add_apply] at h1
    have hL : (∏ j : ι, Function.update U k (A + B) j (ω j) (θ j)) =
        ∏ j : ι, Function.update (fun j θ_j ↦ U j (ω j) θ_j) k (A (ω k) + B (ω k)) j (θ j) :=
      Finset.prod_congr rfl fun j _ ↦ by
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj]
    have hA : (∏ j : ι, Function.update U k A j (ω j) (θ j)) =
        ∏ j : ι, Function.update (fun j θ_j ↦ U j (ω j) θ_j) k (A (ω k)) j (θ j) :=
      Finset.prod_congr rfl fun j _ ↦ by
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj]
    have hB : (∏ j : ι, Function.update U k B j (ω j) (θ j)) =
        ∏ j : ι, Function.update (fun j θ_j ↦ U j (ω j) θ_j) k (B (ω k)) j (θ j) :=
      Finset.prod_congr rfl fun j _ ↦ by
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj]
    rw [hL, hA, hB, h1]
  simp_rw [hprod, add_mul, Finset.sum_add_distrib]

/-- Updating a single mode matrix of `Matrix.multilinearContract` commutes with scalar
multiplication in that mode. -/
theorem multilinearContract_update_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ Ω : ι → Type*} [∀ k, Fintype (Θ k)] {R : Type*} [CommSemiring R]
    (U : (k : ι) → Matrix (Ω k) (Θ k) R) (k : ι) (c : R) (A : Matrix (Ω k) (Θ k) R)
    (G : ((k : ι) → Θ k) → R) :
    Matrix.multilinearContract (Function.update U k (c • A)) G =
      c • Matrix.multilinearContract (Function.update U k A) G := by
  ext ω
  simp only [Matrix.multilinearContract_apply, Pi.smul_apply, smul_eq_mul]
  have hprod : ∀ θ : (j : ι) → Θ j,
      (∏ j : ι, Function.update U k (c • A) j (ω j) (θ j)) =
        c * (∏ j : ι, Function.update U k A j (ω j) (θ j)) := fun θ ↦ by
    have h1 := congr_fun (Matrix.outerProd_update_smul
      (fun j : ι ↦ fun θ_j : Θ j ↦ U j (ω j) θ_j) k c (A (ω k))) θ
    simp only [Matrix.outerProd_apply, Pi.smul_apply, smul_eq_mul] at h1
    have hL : (∏ j : ι, Function.update U k (c • A) j (ω j) (θ j)) =
        ∏ j : ι, Function.update (fun j θ_j ↦ U j (ω j) θ_j) k (c • A (ω k)) j (θ j) :=
      Finset.prod_congr rfl fun j _ ↦ by
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj]
    have hA : (∏ j : ι, Function.update U k A j (ω j) (θ j)) =
        ∏ j : ι, Function.update (fun j θ_j ↦ U j (ω j) θ_j) k (A (ω k)) j (θ j) :=
      Finset.prod_congr rfl fun j _ ↦ by
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj]
    rw [hL, hA, h1]
  simp_rw [hprod, mul_assoc, ← Finset.mul_sum]

/-- Updating a single mode matrix of `Matrix.multilinearContract` is `R`-linear in that mode. -/
theorem multilinearContract_update_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θ Ω : ι → Type*} [∀ k, Fintype (Θ k)] {R : Type*} [CommSemiring R]
    (U : (k : ι) → Matrix (Ω k) (Θ k) R) (k : ι) (a b : R) (A B : Matrix (Ω k) (Θ k) R)
    (G : ((k : ι) → Θ k) → R) :
    Matrix.multilinearContract (Function.update U k (a • A + b • B)) G =
      a • Matrix.multilinearContract (Function.update U k A) G +
        b • Matrix.multilinearContract (Function.update U k B) G := by
  rw [multilinearContract_update_add, multilinearContract_update_smul,
    multilinearContract_update_smul]

/-- All-mode multilinear contraction distributes over finite linear combinations of rank-one outer
products, mapping each mode vector `v t k` to `(U k) *ᵥ (v t k)`. -/
theorem multilinearContract_sum_smul_outerProd {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {Θ Ω : ι → Type*} [∀ k, Fintype (Θ k)] {R : Type*} [CommSemiring R]
    (s : Finset α) (U : (k : ι) → Matrix (Ω k) (Θ k) R)
    (c : α → R) (v : α → (k : ι) → Θ k → R) :
    Matrix.multilinearContract U (∑ t ∈ s, c t • Matrix.outerProd (v t)) =
      ∑ t ∈ s, c t • Matrix.outerProd (fun k ↦ (U k) *ᵥ (v t k)) := by
  rw [Matrix.multilinearContract_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [Matrix.multilinearContract_smul, Matrix.multilinearContract_outerProd]

end MultilinearCalculus

/-! ### 2. Mode permutations (`piTranspose`) and HOSVD equivariance -/

section PiTranspose

/-- The `π`-transpose of a cuboid hypermatrix `H` of order `N` and side length `n`, obtained by
precomposing multi-indices with `π : Equiv.Perm (Fin N)`. -/
def piTranspose {N n : ℕ} {R : Type*} (π : Equiv.Perm (Fin N))
    (H : CuboidHypermatrix N n R) : CuboidHypermatrix N n R :=
  fun i ↦ H (i ∘ π)

/-- Definitional expansion of `piTranspose`. -/
theorem piTranspose_def {N n : ℕ} {R : Type*} (π : Equiv.Perm (Fin N))
    (H : CuboidHypermatrix N n R) :
    piTranspose π H = fun i ↦ H (i ∘ π) := rfl

/-- Coordinate evaluation of `piTranspose`. -/
@[simp, grind =] theorem piTranspose_apply {N n : ℕ} {R : Type*} (π : Equiv.Perm (Fin N))
    (H : CuboidHypermatrix N n R) (i : Fin N → Fin n) :
    piTranspose π H i = H (i ∘ π) := rfl

/-- Identification of `piTranspose π` with `Matrix.permuteModes R π.symm` on cuboid hypermatrices.
-/
theorem piTranspose_eq_permuteModes {N n : ℕ} {R : Type*} [Semiring R]
    (π : Equiv.Perm (Fin N)) (H : CuboidHypermatrix N n R) :
    piTranspose π H = Matrix.permuteModes R π.symm H := by
  ext i
  rw [piTranspose_apply, Matrix.permuteModes_apply]
  refine congr_arg H (funext fun k ↦ ?_)
  have hk : k = π.symm (π k) := (π.symm_apply_apply k).symm
  conv_rhs => rw [hk]
  exact (Equiv.piCongrLeft_apply_apply (fun _ : Fin N ↦ Fin n) π.symm i (π k)).symm

/-- Applying the identity permutation via `piTranspose` leaves a cuboid hypermatrix unchanged. -/
@[simp] theorem piTranspose_one {N n : ℕ} {R : Type*} (H : CuboidHypermatrix N n R) :
    piTranspose (1 : Equiv.Perm (Fin N)) H = H := rfl

/-- Composition law for `piTranspose`:
`piTranspose (π₁ * π₂) H = piTranspose π₁ (piTranspose π₂ H)`. -/
theorem piTranspose_mul {N n : ℕ} {R : Type*} (π₁ π₂ : Equiv.Perm (Fin N))
    (H : CuboidHypermatrix N n R) :
    piTranspose (π₁ * π₂) H = piTranspose π₁ (piTranspose π₂ H) := rfl

/-- Canceling `piTranspose π.symm` after `piTranspose π`. -/
@[simp] theorem piTranspose_symm_piTranspose {N n : ℕ} {R : Type*} (π : Equiv.Perm (Fin N))
    (H : CuboidHypermatrix N n R) :
    piTranspose π.symm (piTranspose π H) = H := by
  ext i
  exact congr_arg H (funext fun k ↦ by simp)

/-- Canceling `piTranspose π` after `piTranspose π.symm`. -/
@[simp] theorem piTranspose_piTranspose_symm {N n : ℕ} {R : Type*} (π : Equiv.Perm (Fin N))
    (H : CuboidHypermatrix N n R) :
    piTranspose π (piTranspose π.symm H) = H := by
  ext i
  exact congr_arg H (funext fun k ↦ by simp)

/-- `piTranspose` maps the zero hypermatrix to `0`. -/
@[simp] theorem piTranspose_zero {N n : ℕ} {R : Type*} [Zero R] (π : Equiv.Perm (Fin N)) :
    piTranspose π (0 : CuboidHypermatrix N n R) = 0 := rfl

/-- Additivity of `piTranspose` in the hypermatrix argument. -/
theorem piTranspose_add {N n : ℕ} {R : Type*} [Add R] (π : Equiv.Perm (Fin N))
    (H₁ H₂ : CuboidHypermatrix N n R) :
    piTranspose π (H₁ + H₂) = piTranspose π H₁ + piTranspose π H₂ := rfl

/-- Scalar multiplication equivariance of `piTranspose`. -/
theorem piTranspose_smul {N n : ℕ} {S R : Type*} [SMul S R] (π : Equiv.Perm (Fin N)) (c : S)
    (H : CuboidHypermatrix N n R) :
    piTranspose π (c • H) = c • piTranspose π H := rfl

/-- Entrywise negation commutes with `piTranspose`. -/
@[simp] theorem piTranspose_neg {N n : ℕ} {R : Type*} [Neg R] (π : Equiv.Perm (Fin N))
    (H : CuboidHypermatrix N n R) :
    piTranspose π (-H) = -piTranspose π H := rfl

/-- Subtraction commutes with `piTranspose`. -/
theorem piTranspose_sub {N n : ℕ} {R : Type*} [Sub R] (π : Equiv.Perm (Fin N))
    (H₁ H₂ : CuboidHypermatrix N n R) :
    piTranspose π (H₁ - H₂) = piTranspose π H₁ - piTranspose π H₂ := rfl

/-- Entrywise star conjugation commutes with `piTranspose`. -/
theorem piTranspose_star {N n : ℕ} {R : Type*} [Star R] (π : Equiv.Perm (Fin N))
    (H : CuboidHypermatrix N n R) :
    piTranspose π (star H) = star (piTranspose π H) := rfl

/-- All-mode multilinear contraction commutes with `piTranspose` by reindexing mode matrices along
`π.symm`. -/
theorem piTranspose_multilinearContract {N n : ℕ} {R : Type*} [CommSemiring R]
    (π : Equiv.Perm (Fin N)) (U : Fin N → Matrix (Fin n) (Fin n) R)
    (H : CuboidHypermatrix N n R) :
    piTranspose π (Matrix.multilinearContract U H) =
      Matrix.multilinearContract (fun k ↦ U (π.symm k)) (piTranspose π H) := by
  rw [piTranspose_eq_permuteModes, piTranspose_eq_permuteModes]
  exact Matrix.permuteModes_multilinearContract π.symm U H

/-- **Mode-permutation equivariance of HOSVD under `piTranspose`**: if `(V, S)` is an HOSVD of
`H`, then `(fun k ↦ V (π.symm k), piTranspose π S)` is an HOSVD of `piTranspose π H`. -/
theorem isHOSVD_piTranspose {N n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (π : Equiv.Perm (Fin N)) {H : CuboidHypermatrix N n 𝕜}
    {V : Fin N → Matrix.unitaryGroup (Fin n) 𝕜}
    {S : CuboidHypermatrix N n 𝕜}
    (h : Matrix.IsHOSVD H V S) :
    Matrix.IsHOSVD (piTranspose π H) (fun k ↦ V (π.symm k)) (piTranspose π S) := by
  rw [piTranspose_eq_permuteModes π H, piTranspose_eq_permuteModes π S]
  exact Matrix.isHOSVD_permuteModes_cuboid π.symm h

end PiTranspose

/-! ### 3. Cayley's combinatorial hyperdeterminant, odd-order vanishing, and even-order reduction
-/

section CombinatorialHyperdet

/-- Cayley's first (combinatorial) hyperdeterminant of a cuboid hypermatrix `H` of order `N` and
side length `n` over a field `𝕜`. -/
noncomputable def combinatorialHyperdet {N n : ℕ} {𝕜 : Type*} [Field 𝕜]
    (H : CuboidHypermatrix N n 𝕜) : 𝕜 :=
  (n.factorial : 𝕜)⁻¹ *
    ∑ σ : Fin N → Equiv.Perm (Fin n),
      (∏ k : Fin N, (Equiv.Perm.sign (σ k) : 𝕜)) * ∏ j : Fin n, H (fun k ↦ σ k j)

/-- Definitional expansion of `combinatorialHyperdet`. -/
theorem combinatorialHyperdet_def {N n : ℕ} {𝕜 : Type*} [Field 𝕜]
    (H : CuboidHypermatrix N n 𝕜) :
    combinatorialHyperdet H = (n.factorial : 𝕜)⁻¹ *
      ∑ σ : Fin N → Equiv.Perm (Fin n),
        (∏ k : Fin N, (Equiv.Perm.sign (σ k) : 𝕜)) * ∏ j : Fin n, H (fun k ↦ σ k j) := rfl

/-- Entrywise star conjugation commutes with `combinatorialHyperdet`. -/
@[simp] theorem combinatorialHyperdet_star {N n : ℕ} {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    (H : CuboidHypermatrix N n 𝕜) :
    combinatorialHyperdet (star H) = star (combinatorialHyperdet H) := by
  rw [combinatorialHyperdet_def, combinatorialHyperdet_def, star_mul', star_inv₀, star_natCast,
    star_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [star_mul', star_prod, Pi.star_apply, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact (star_intCast (Equiv.Perm.sign (σ k) : ℤ)).symm

/-- Even-order reduced form of the combinatorial hyperdeterminant for a cuboid hypermatrix of
positive order `m + 1` and side length `n`, fixing the first mode coordinate to `j`. -/
def combinatorialHyperdetEven {m n : ℕ} {R : Type*} [CommRing R]
    (H : CuboidHypermatrix (m + 1) n R) : R :=
  ∑ σ : Fin m → Equiv.Perm (Fin n),
    (∏ k : Fin m, (Equiv.Perm.sign (σ k) : R)) * ∏ j : Fin n, H (Fin.cons j (fun k ↦ σ k j))

/-- Definitional expansion of `combinatorialHyperdetEven`. -/
theorem combinatorialHyperdetEven_def {m n : ℕ} {R : Type*} [CommRing R]
    (H : CuboidHypermatrix (m + 1) n R) :
    combinatorialHyperdetEven H =
      ∑ σ : Fin m → Equiv.Perm (Fin n),
        (∏ k : Fin m, (Equiv.Perm.sign (σ k) : R)) *
          ∏ j : Fin n, H (Fin.cons j (fun k ↦ σ k j)) := rfl

private lemma combinatorialHyperdet_succ_eq {m n : ℕ} {𝕜 : Type*} [Field 𝕜]
    (H : CuboidHypermatrix (m + 1) n 𝕜) :
    combinatorialHyperdet H =
      (n.factorial : 𝕜)⁻¹ *
        (∑ σ₀ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ₀ : 𝕜) ^ (m + 1)) *
        combinatorialHyperdetEven H := by
  rw [combinatorialHyperdet_def, combinatorialHyperdetEven_def]
  let splitEquiv :
      (Equiv.Perm (Fin n) × (Fin m → Equiv.Perm (Fin n))) ≃
        (Fin (m + 1) → Equiv.Perm (Fin n)) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun σ ↦ (σ 0, Fin.tail σ)
      left_inv := fun ⟨σ₀, σ'⟩ ↦ by ext <;> simp
      right_inv := fun σ ↦ Fin.cons_self_tail σ }
  have hsplit :
      (∑ σ : Fin (m + 1) → Equiv.Perm (Fin n),
        (∏ k : Fin (m + 1), (Equiv.Perm.sign (σ k) : 𝕜)) * ∏ j : Fin n, H (fun k ↦ σ k j)) =
      ∑ σ₀ : Equiv.Perm (Fin n), ∑ σ' : Fin m → Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ₀ : 𝕜) *
          ((∏ k : Fin m, (Equiv.Perm.sign (σ' k) : 𝕜)) *
            ∏ j : Fin n, H (Fin.cons (σ₀ j) (fun k ↦ σ' k j))) := by
    rw [← Equiv.sum_comp splitEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun σ₀ _ ↦ Finset.sum_congr rfl fun σ' _ ↦ ?_
    let σ : Fin (m + 1) → Equiv.Perm (Fin n) := Fin.cons σ₀ σ'
    have h0 : σ 0 = σ₀ := rfl
    have hsucc : ∀ k : Fin m, σ k.succ = σ' k := fun _ ↦ rfl
    have hsign : (∏ k : Fin (m + 1), (Equiv.Perm.sign (σ k) : 𝕜)) =
        (Equiv.Perm.sign σ₀ : 𝕜) * ∏ k : Fin m, (Equiv.Perm.sign (σ' k) : 𝕜) := by
      rw [Fin.prod_univ_succ (fun k : Fin (m + 1) ↦ (Equiv.Perm.sign (σ k) : 𝕜))]
      simp_rw [h0, hsucc]
    have hentry : ∀ j : Fin n,
        (fun k : Fin (m + 1) ↦ σ k j) = Fin.cons (σ₀ j) (fun k ↦ σ' k j) := fun j ↦ by
      ext k
      cases k using Fin.cases with
      | zero => simp [h0]
      | succ k' => simp [hsucc k']
    change (∏ k : Fin (m + 1), (Equiv.Perm.sign (σ k) : 𝕜)) * ∏ j : Fin n, H (fun k ↦ σ k j) =
      (Equiv.Perm.sign σ₀ : 𝕜) *
        ((∏ k : Fin m, (Equiv.Perm.sign (σ' k) : 𝕜)) *
          ∏ j : Fin n, H (Fin.cons (σ₀ j) (fun k ↦ σ' k j)))
    rw [hsign, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun j _ ↦ congr_arg H (hentry j)
  rw [hsplit]
  have hinner : ∀ σ₀ : Equiv.Perm (Fin n),
      (∑ σ' : Fin m → Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ₀ : 𝕜) *
          ((∏ k : Fin m, (Equiv.Perm.sign (σ' k) : 𝕜)) *
            ∏ j : Fin n, H (Fin.cons (σ₀ j) (fun k ↦ σ' k j)))) =
      (Equiv.Perm.sign σ₀ : 𝕜) ^ (m + 1) *
        ∑ τ : Fin m → Equiv.Perm (Fin n),
          (∏ k : Fin m, (Equiv.Perm.sign (τ k) : 𝕜)) *
            ∏ j : Fin n, H (Fin.cons j (fun k ↦ τ k j)) := fun σ₀ ↦ by
    let shift : (Fin m → Equiv.Perm (Fin n)) ≃ (Fin m → Equiv.Perm (Fin n)) :=
      { toFun := fun τ k ↦ τ k * σ₀
        invFun := fun σ' k ↦ σ' k * σ₀⁻¹
        left_inv := fun τ ↦ funext fun k ↦ mul_inv_cancel_right (τ k) σ₀
        right_inv := fun σ' ↦ funext fun k ↦ inv_mul_cancel_right (σ' k) σ₀ }
    have hshift : ∀ τ k, shift τ k = τ k * σ₀ := fun _ _ ↦ rfl
    rw [← Equiv.sum_comp shift, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp_rw [hshift]
    have hprod :
        (∏ j : Fin n, H (Fin.cons (σ₀ j) (fun k ↦ (τ k * σ₀) j))) =
          ∏ j : Fin n, H (Fin.cons j (fun k ↦ τ k j)) := by
      refine (Equiv.prod_comp (σ₀ : Fin n ≃ Fin n)
        (fun i : Fin n ↦ H (Fin.cons i (fun k ↦ τ k i)))).trans ?_
      exact Finset.prod_congr rfl fun j _ ↦ rfl
    have hsign :
        (∏ k : Fin m, (Equiv.Perm.sign (τ k * σ₀) : 𝕜)) =
          (∏ k : Fin m, (Equiv.Perm.sign (τ k) : 𝕜)) * (Equiv.Perm.sign σ₀ : 𝕜) ^ m := by
      simp only [map_mul, Units.val_mul, Int.cast_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_fin]
    rw [hprod, hsign, pow_succ]
    ring
  simp_rw [hinner, ← Finset.sum_mul, mul_assoc]

/-- **Odd-order vanishing of the combinatorial hyperdeterminant**: if `m` is even (so the order
`m + 1` is odd) and `2 ≤ n`, then `combinatorialHyperdet H = 0`. -/
theorem combinatorialHyperdet_eq_zero_of_even_pred {m n : ℕ} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (hm : Even m) (hn : 2 ≤ n) (H : CuboidHypermatrix (m + 1) n 𝕜) :
    combinatorialHyperdet H = 0 := by
  rw [combinatorialHyperdet_succ_eq]
  have hodd : Odd (m + 1) := hm.add_one
  have hpow : ∀ σ₀ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ₀ : 𝕜) ^ (m + 1) = (Equiv.Perm.sign σ₀ : 𝕜) := fun σ₀ ↦ by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h
    · simp [h]
    · simp [h, hodd.neg_one_pow]
  simp_rw [hpow]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := fun h ↦ by
    have hv : (0 : ℕ) = 1 := Fin.mk.inj h
    omega
  let s : Equiv.Perm (Fin n) := Equiv.swap i₀ i₁
  have hsum : (∑ σ₀ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ₀ : 𝕜)) = 0 := by
    have hneg : (∑ σ₀ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ₀ : 𝕜)) =
        -(∑ σ₀ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ₀ : 𝕜)) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft s)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ₀ _ ↦ ?_
      simp [s, hi]
    have h2 : (2 : 𝕜) * (∑ σ₀ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ₀ : 𝕜)) = 0 := by
      rw [two_mul]
      nth_rw 2 [hneg]
      exact add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hsum, mul_zero, zero_mul]

/-- **Odd-order vanishing for order `2 * m + 1`**: if `2 ≤ n`, then `combinatorialHyperdet`
vanishes on every cuboid hypermatrix of order `2 * m + 1` and side length `n`. -/
theorem combinatorialHyperdet_eq_zero_of_odd {m n : ℕ} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (hn : 2 ≤ n) (H : CuboidHypermatrix (2 * m + 1) n 𝕜) :
    combinatorialHyperdet H = 0 :=
  combinatorialHyperdet_eq_zero_of_even_pred (even_two_mul m) hn H

/-- **Even-order reduction of the combinatorial hyperdeterminant**: if `m` is odd (so the order
`m + 1` is even), then `combinatorialHyperdet H` equals `combinatorialHyperdetEven H`. -/
theorem combinatorialHyperdet_eq_combinatorialHyperdetEven {m n : ℕ} {𝕜 : Type*}
    [Field 𝕜] [CharZero 𝕜] (hm : Odd m) (H : CuboidHypermatrix (m + 1) n 𝕜) :
    combinatorialHyperdet H = combinatorialHyperdetEven H := by
  rw [combinatorialHyperdet_succ_eq]
  have heven : Even (m + 1) := hm.add_one
  have hpow : ∀ σ₀ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ₀ : 𝕜) ^ (m + 1) = 1 := fun σ₀ ↦ by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h
    · simp [h]
    · simp [h, heven.neg_one_pow]
  simp_rw [hpow, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hfac : (n.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [inv_mul_cancel₀ hfac, one_mul]

end CombinatorialHyperdet

/-! ### 4. Special linear invariance (`SL(n)`) and mode-permutation invariance -/

section Invariance

private lemma sum_perm_sign_prod_matrix_apply {n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) (φ : Fin n → Fin n) :
    (∑ π : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign π : ℤ) : R) * ∏ j : Fin n, M (π j) (φ j)) =
      if h : Function.Injective φ then
        ((Equiv.Perm.sign (Equiv.ofBijective φ (Finite.injective_iff_bijective.mp h)) : ℤ) : R) *
          M.det
      else 0 := by
  let N : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ M i (φ j)
  have hN : N.det = ∑ π : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign π : ℤ) : R) * ∏ j : Fin n, M (π j) (φ j) := by
    rw [Matrix.det_apply']
    rfl
  rw [← hN]
  by_cases h : Function.Injective φ
  · rw [dite_eq_left h]
    let τ : Equiv.Perm (Fin n) := Equiv.ofBijective φ (Finite.injective_iff_bijective.mp h)
    have hsub : N = M.submatrix id τ := by
      ext i j
      rfl
    rw [hsub, Matrix.det_permute' τ M]
  · rw [dite_eq_right h]
    obtain ⟨j₁, j₂, hφ, hne⟩ := Function.not_injective_iff.mp h
    exact Matrix.det_zero_of_column_eq hne fun i ↦ congr_arg (M i) hφ

/-- All-mode multilinear contraction scales `combinatorialHyperdet H` by the product of the
determinants of the mode matrices `∏ k : Fin N, (M k).det`. -/
theorem combinatorialHyperdet_multilinearContract {N n : ℕ} {𝕜 : Type*} [Field 𝕜]
    (M : Fin N → Matrix (Fin n) (Fin n) 𝕜) (H : CuboidHypermatrix N n 𝕜) :
    combinatorialHyperdet (Matrix.multilinearContract M H) =
      (∏ k : Fin N, (M k).det) * combinatorialHyperdet H := by
  rw [combinatorialHyperdet_def, combinatorialHyperdet_def]
  have hsum :
      (∑ σ : Fin N → Equiv.Perm (Fin n),
        (∏ k : Fin N, (Equiv.Perm.sign (σ k) : 𝕜)) *
          ∏ j : Fin n, Matrix.multilinearContract M H (fun k ↦ σ k j)) =
      (∏ k : Fin N, (M k).det) *
        ∑ τ : Fin N → Equiv.Perm (Fin n),
          (∏ k : Fin N, (Equiv.Perm.sign (τ k) : 𝕜)) * ∏ j : Fin n, H (fun k ↦ τ k j) := by
    have h1 :
        (∑ σ : Fin N → Equiv.Perm (Fin n),
          (∏ k : Fin N, (Equiv.Perm.sign (σ k) : 𝕜)) *
            ∏ j : Fin n, Matrix.multilinearContract M H (fun k ↦ σ k j)) =
        ∑ σ : Fin N → Equiv.Perm (Fin n),
          (∏ k : Fin N, (Equiv.Perm.sign (σ k) : 𝕜)) *
            ∑ Φ : Fin N → (Fin n → Fin n),
              (∏ j : Fin n, (∏ k : Fin N, M k (σ k j) (Φ k j)) * H (fun k ↦ Φ k j)) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1
      simp only [Matrix.multilinearContract_apply, Fintype.prod_sum]
      exact (Equiv.sum_comp (Equiv.piComm (fun _ : Fin N ↦ fun _ : Fin n ↦ Fin n))
        (fun Θ : Fin n → (Fin N → Fin n) ↦
          ∏ j : Fin n, (∏ k : Fin N, M k (σ k j) (Θ j k)) * H (Θ j))).symm
    have h2 :
        (∑ σ : Fin N → Equiv.Perm (Fin n),
          (∏ k : Fin N, (Equiv.Perm.sign (σ k) : 𝕜)) *
            ∑ Φ : Fin N → (Fin n → Fin n),
              (∏ j : Fin n, (∏ k : Fin N, M k (σ k j) (Φ k j)) * H (fun k ↦ Φ k j))) =
        ∑ Φ : Fin N → (Fin n → Fin n),
          (∏ k : Fin N, ∑ π : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign π : ℤ) : 𝕜) * ∏ j : Fin n, M k (π j) (Φ k j)) *
            ∏ j : Fin n, H (fun k ↦ Φ k j) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Φ _ ↦ ?_
      have hterm : ∀ σ : Fin N → Equiv.Perm (Fin n),
          (∏ k : Fin N, (Equiv.Perm.sign (σ k) : 𝕜)) *
            (∏ j : Fin n, (∏ k : Fin N, M k (σ k j) (Φ k j)) * H (fun k ↦ Φ k j)) =
          (∏ k : Fin N,
            ((Equiv.Perm.sign (σ k) : ℤ) : 𝕜) * ∏ j : Fin n, M k (σ k j) (Φ k j)) *
            ∏ j : Fin n, H (fun k ↦ Φ k j) := fun σ ↦ by
        rw [Finset.prod_mul_distrib, Finset.prod_comm, Finset.prod_mul_distrib, mul_assoc]
      rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, ← Finset.sum_mul,
        ← Fintype.prod_sum (fun (k : Fin N) (π : Equiv.Perm (Fin n)) ↦
          ((Equiv.Perm.sign π : ℤ) : 𝕜) * ∏ j : Fin n, M k (π j) (Φ k j))]
    rw [h1, h2]
    simp_rw [sum_perm_sign_prod_matrix_apply]
    let coePerm : (Fin N → Equiv.Perm (Fin n)) → (Fin N → (Fin n → Fin n)) :=
      fun τ k ↦ (τ k : Fin n → Fin n)
    have hinj : Function.Injective coePerm := fun τ₁ τ₂ h ↦
      funext fun k ↦ Equiv.ext (congr_fun (congr_fun h k))
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image coePerm))]
    · rw [Finset.sum_image (fun a _ b _ h ↦ hinj h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      have hfac :
          (∏ k : Fin N,
            if h : Function.Injective (coePerm τ k) then
              ((Equiv.Perm.sign (Equiv.ofBijective (coePerm τ k)
                (Finite.injective_iff_bijective.mp h)) : ℤ) : 𝕜) * (M k).det
            else 0) =
          (∏ k : Fin N, (Equiv.Perm.sign (τ k) : 𝕜)) * (∏ k : Fin N, (M k).det) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hk : Function.Injective (coePerm τ k) := (τ k).injective
        rw [dite_eq_left hk]
        have heq : Equiv.ofBijective (coePerm τ k) (Finite.injective_iff_bijective.mp hk) = τ k :=
          Equiv.ext fun _ ↦ rfl
        rw [heq]
      rw [hfac]
      ring
    · intro Φ _ hnot
      have hnot_inj : ¬ ∀ k : Fin N, Function.Injective (Φ k) := by
        intro hall
        refine hnot (Finset.mem_image.mpr
          ⟨fun k ↦ Equiv.ofBijective (Φ k) (Finite.injective_iff_bijective.mp (hall k)),
            Finset.mem_univ _, ?_⟩)
        ext k j
        rfl
      obtain ⟨k₀, hk₀⟩ := not_forall.mp hnot_inj
      have hprod0 :
          (∏ k : Fin N,
            if h : Function.Injective (Φ k) then
              ((Equiv.Perm.sign (Equiv.ofBijective (Φ k)
                (Finite.injective_iff_bijective.mp h)) : ℤ) : 𝕜) * (M k).det
            else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) (dite_eq_right hk₀)
      rw [hprod0, zero_mul]
  rw [hsum]
  ring

/-- **Special linear invariance of the combinatorial hyperdeterminant**: contracting all modes of a
cuboid hypermatrix `H` with special linear matrices `A k : Matrix.SpecialLinearGroup (Fin n) 𝕜`
leaves `combinatorialHyperdet H` unchanged. -/
theorem combinatorialHyperdet_multilinearContract_specialLinear {N n : ℕ} {𝕜 : Type*}
    [Field 𝕜]
    (A : Fin N → Matrix.SpecialLinearGroup (Fin n) 𝕜) (H : CuboidHypermatrix N n 𝕜) :
    combinatorialHyperdet
        (Matrix.multilinearContract (fun k ↦ (A k : Matrix (Fin n) (Fin n) 𝕜)) H) =
      combinatorialHyperdet H := by
  rw [combinatorialHyperdet_multilinearContract]
  have hdet : (∏ k : Fin N, (A k : Matrix (Fin n) (Fin n) 𝕜).det) = 1 :=
    Finset.prod_eq_one fun k _ ↦ (A k).2
  rw [hdet, one_mul]

/-- Mode permutation (`piTranspose`) leaves `combinatorialHyperdet` invariant across all orders. -/
theorem combinatorialHyperdet_piTranspose {N n : ℕ} {𝕜 : Type*} [Field 𝕜]
    (π : Equiv.Perm (Fin N)) (H : CuboidHypermatrix N n 𝕜) :
    combinatorialHyperdet (piTranspose π H) = combinatorialHyperdet H := by
  rw [combinatorialHyperdet_def, combinatorialHyperdet_def]
  congr 1
  let e : (Fin N → Equiv.Perm (Fin n)) ≃ (Fin N → Equiv.Perm (Fin n)) :=
    { toFun := fun σ k ↦ σ (π k)
      invFun := fun τ k ↦ τ (π.symm k)
      left_inv := fun σ ↦ funext fun k ↦ by simp
      right_inv := fun τ ↦ funext fun k ↦ by simp }
  rw [← Equiv.sum_comp e (fun τ : Fin N → Equiv.Perm (Fin n) ↦
    (∏ k : Fin N, (Equiv.Perm.sign (τ k) : 𝕜)) * ∏ j : Fin n, H (fun k ↦ τ k j))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  exact (Equiv.prod_comp π (fun k ↦ (Equiv.Perm.sign (σ k) : 𝕜))).symm

/-- Mode permutation (`piTranspose`) leaves `combinatorialHyperdet` invariant on even-order cuboid
hypermatrices of order `2 * m`. -/
theorem combinatorialHyperdet_piTranspose_even {m n : ℕ} {𝕜 : Type*} [Field 𝕜]
    (π : Equiv.Perm (Fin (2 * m))) (H : CuboidHypermatrix (2 * m) n 𝕜) :
    combinatorialHyperdet (piTranspose π H) = combinatorialHyperdet H :=
  combinatorialHyperdet_piTranspose π H

/-- Mode permutation (`piTranspose`) leaves `combinatorialHyperdetEven` invariant for odd `m`
(even order `m + 1`). -/
theorem combinatorialHyperdetEven_piTranspose {m n : ℕ} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (hm : Odd m) (π : Equiv.Perm (Fin (m + 1))) (H : CuboidHypermatrix (m + 1) n 𝕜) :
    combinatorialHyperdetEven (piTranspose π H) = combinatorialHyperdetEven H := by
  rw [← combinatorialHyperdet_eq_combinatorialHyperdetEven hm (piTranspose π H),
    ← combinatorialHyperdet_eq_combinatorialHyperdetEven hm H]
  exact combinatorialHyperdet_piTranspose π H

end Invariance

/-! ### 5. Concrete `2 × 2` evaluation and non-vacuity witnesses -/

section Witnesses

/-- Explicit formula for `combinatorialHyperdet` on `2 × 2` complex cuboid hypermatrices
(`N = 2`, `n = 2`): `combinatorialHyperdet H = H ![0, 0] * H ![1, 1] - H ![0, 1] * H ![1, 0]`. -/
theorem combinatorialHyperdet_fin_two (H : CuboidHypermatrix 2 2 ℂ) :
    combinatorialHyperdet H =
      H ![0, 0] * H ![1, 1] - H ![0, 1] * H ![1, 0] := by
  have hred := combinatorialHyperdet_eq_combinatorialHyperdetEven (m := 1) (n := 2) (𝕜 := ℂ)
    odd_one H
  rw [hred, combinatorialHyperdetEven_def]
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext τ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨a, h0⟩ : ∃ a : Fin 2, τ 0 = a := ⟨τ 0, rfl⟩
    fin_cases a
    · have h1 : τ 1 = 1 := by
        have hne : τ 1 ≠ τ 0 := τ.injective.ne (by decide)
        rw [h0] at hne
        obtain ⟨b, h1'⟩ : ∃ b : Fin 2, τ 1 = b := ⟨τ 1, rfl⟩
        fin_cases b
        · exact absurd h1' hne
        · exact h1'
      left
      ext x
      fin_cases x <;> simp [h0, h1]
    · have h1 : τ 1 = 0 := by
        have hne : τ 1 ≠ τ 0 := τ.injective.ne (by decide)
        rw [h0] at hne
        obtain ⟨b, h1'⟩ : ∃ b : Fin 2, τ 1 = b := ⟨τ 1, rfl⟩
        fin_cases b
        · exact h1'
        · exact absurd h1' hne
      right
      ext x
      fin_cases x <;> simp [h0, h1]
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have h0 := Equiv.congr_fun h 0
    simp at h0
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Equiv.Perm (Fin 2))).symm
    (fun σ : Fin 1 → Equiv.Perm (Fin 2) ↦
      (∏ k : Fin 1, (Equiv.Perm.sign (σ k) : ℂ)) *
        ∏ j : Fin 2, H (Fin.cons j (fun k ↦ σ k j)))]
  change (∑ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 2))),
    (∏ k : Fin 1, (Equiv.Perm.sign τ : ℂ)) *
      ∏ j : Fin 2, H (Fin.cons j (fun _ : Fin 1 ↦ τ j))) =
    H ![0, 0] * H ![1, 1] - H ![0, 1] * H ![1, 0]
  rw [hperm, Finset.sum_pair hne]
  have h00 : Fin.cons (0 : Fin 2) (fun _ : Fin 1 ↦ (1 : Equiv.Perm (Fin 2)) 0) = ![0, 0] := by
    ext k; fin_cases k <;> rfl
  have h11 : Fin.cons (1 : Fin 2) (fun _ : Fin 1 ↦ (1 : Equiv.Perm (Fin 2)) 1) = ![1, 1] := by
    ext k; fin_cases k <;> rfl
  have h01 : Fin.cons (0 : Fin 2) (fun _ : Fin 1 ↦ Equiv.swap (0 : Fin 2) 1 0) = ![0, 1] := by
    ext k; fin_cases k <;> rfl
  have h10 : Fin.cons (1 : Fin 2) (fun _ : Fin 1 ↦ Equiv.swap (0 : Fin 2) 1 1) = ![1, 0] := by
    ext k; fin_cases k <;> rfl
  have hswap : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  simp only [Finset.prod_const, Finset.card_fin, pow_one, Fin.prod_univ_two, Equiv.Perm.sign_one,
    Units.val_one, Int.cast_one, one_mul, h00, h11, hswap, Units.val_neg, Int.cast_neg, h01, h10]
  ring

/-- Concrete non-vacuity witness showing that `combinatorialHyperdet` attains a nonzero value `1`
on the `2 × 2` identity cuboid hypermatrix over `ℂ`, while vanishing on the `3 × 2` identity
cuboid hypermatrix. -/
theorem exists_combinatorialHyperdet_ne_zero_fin_two :
    (∃ H₂ : CuboidHypermatrix 2 2 ℂ, combinatorialHyperdet H₂ = 1 ∧ combinatorialHyperdet H₂ ≠ 0) ∧
      (∀ H₃ : CuboidHypermatrix 3 2 ℂ, combinatorialHyperdet H₃ = 0) := by
  refine ⟨⟨fun i ↦ if i 0 = i 1 then 1 else 0, ?_, ?_⟩, fun H₃ ↦ ?_⟩
  · rw [combinatorialHyperdet_fin_two]
    norm_num
  · rw [combinatorialHyperdet_fin_two]
    norm_num
  · exact combinatorialHyperdet_eq_zero_of_even_pred (m := 2) (n := 2) even_two le_rfl H₃

end Witnesses

end Papers.arxiv_2312_06944
