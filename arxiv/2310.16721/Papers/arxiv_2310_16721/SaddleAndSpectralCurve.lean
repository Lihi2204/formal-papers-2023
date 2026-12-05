module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasia Budzik, "Giant Gravitons and
   non-conformal vacua in twisted holography", arXiv:2310.16721 (v1),
   https://arxiv.org/abs/2310.16721v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Giant Gravitons, Saddle-Point Equations, and Spectral Curves in Twisted Holography

Formalization of Section 2.1, Section 2.2, and Section 2.3.2 of Kasia Budzik,
"Giant Gravitons and non-conformal vacua in twisted holography" (`arXiv:2310.16721v1`).

## Main declarations

* `symplecticBoson`, `detOperator`: the linear combination `Z(u; z) = X(z) + u Y(z)` and
  determinant operator `D(m; u; z) = det (m + Z(u; z))`.
* `effectiveAction`: the large-`N` effective action `S[ρ]` of auxiliary Hubbard-Stratonovich
  variables `ρ`.
* `IsOffDiagSaddlePoint`, `IsMatrixSaddlePoint`, `isOffDiagSaddlePoint_iff_isMatrixSaddlePoint`:
  equivalence between the componentwise off-diagonal saddle-point equations and the matrix
  commutator equation `[ζ, ρ] + [μ, ρ⁻¹] = 0`.
* `hasDerivAt_effectiveAction_diag`, `hasDerivAt_effectiveAction_offDiag`: exact directional
  derivatives of `S[ρ]` with respect to diagonal (`∂S/∂mᵢ = (ρ⁻¹)ᵢᵢ`) and off-diagonal entries.
* `spectralB`, `spectralC`, `spectralD`: the spectral curve matrix pencil `B(a)`, `C(a)`, `D(a)`,
  its mutual commutativity on the saddle locus, the matrix identity `a D(a) - B(a) C(a) = 1`,
  inclusion of simultaneous eigenvalues `(a, b, c, d)` in `SL(2, ℂ)`, and large-`a` asymptotics.
* `concreteSaddle2x2_isSaddlePoint`: an explicit non-diagonal `2 × 2` saddle-point witness.

## Source correspondence

* Section 2.1, Equations `(2.1)`, `(2.3)`, `(2.8)`, `(2.9)`, `(2.10)`: `symplecticBoson`,
  `detOperator`, `effectiveAction`, `IsOffDiagSaddlePoint`, `IsMatrixSaddlePoint`,
  `isOffDiagSaddlePoint_iff_isMatrixSaddlePoint`.
* Section 2.2, Equations `(2.11)`, `(2.12)`, `(2.13)`: `spectralB`,
  `spectralC`, `spectralD`, `commute_spectralB_spectralC`, `commute_spectralB_spectralD`,
  `commute_spectralC_spectralD`, `spectral_sl2_matrix_eq`,
  `ad_sub_bc_eq_one_of_simultaneous_eigenvector`, `simultaneousEigenSL2`,
  `spectralB_div_a_tendsto`, `spectralC_div_a_tendsto`.
* Section 2.3.2, Equation `(2.17)`: `hasDerivAt_effectiveAction_diag`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_16721

open Matrix Filter Bornology Topology

section SymplecticBosonAndDeterminants

/-- Linear combination `Z(u; z) = X + u Y` of adjoint symplectic boson matrices. -/
def symplecticBoson {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) (u : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  X + u • Y

theorem symplecticBoson_def {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) (u : ℂ) :
    symplecticBoson X Y u = X + u • Y :=
  rfl

@[simp]
theorem symplecticBoson_zero {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    symplecticBoson X Y 0 = X := by
  simp [symplecticBoson]

@[simp]
theorem symplecticBoson_one {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    symplecticBoson X Y 1 = X + Y := by
  simp [symplecticBoson]

/-- Conjugation equivariance of `symplecticBoson` under an invertible gauge transformation. -/
theorem symplecticBoson_conj {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (X Y : Matrix (Fin N) (Fin N) ℂ) (u : ℂ) :
    symplecticBoson (g.val * X * g.inv) (g.val * Y * g.inv) u =
      g.val * symplecticBoson X Y u * g.inv := by
  simp only [symplecticBoson, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Determinant operator `D(m; u; z) = det (m + Z(u; z))` associated to `Z(u; z)`. -/
def detOperator {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) (m u : ℂ) : ℂ :=
  (m • (1 : Matrix (Fin N) (Fin N) ℂ) + symplecticBoson X Y u).det

theorem detOperator_def {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) (m u : ℂ) :
    detOperator X Y m u = (m • (1 : Matrix (Fin N) (Fin N) ℂ) + symplecticBoson X Y u).det :=
  rfl

@[simp]
theorem detOperator_zero_matrices {N : ℕ} (m u : ℂ) :
    detOperator (0 : Matrix (Fin N) (Fin N) ℂ) 0 m u = m ^ N := by
  simp [detOperator, symplecticBoson]

/-- Gauge invariance of `detOperator` under `GL(N, ℂ)` conjugation. -/
theorem detOperator_conj {N : ℕ} (g : Matrix.GeneralLinearGroup (Fin N) ℂ)
    (X Y : Matrix (Fin N) (Fin N) ℂ) (m u : ℂ) :
    detOperator (g.val * X * g.inv) (g.val * Y * g.inv) m u = detOperator X Y m u := by
  have hconj :
      m • (1 : Matrix (Fin N) (Fin N) ℂ) +
          symplecticBoson (g.val * X * g.inv) (g.val * Y * g.inv) u =
        g.val * (m • (1 : Matrix (Fin N) (Fin N) ℂ) + symplecticBoson X Y u) * g.inv := by
    rw [symplecticBoson_conj, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one,
      g.val_inv]
  simp only [detOperator, hconj, Matrix.det_mul]
  have hdet : g.val.det * g.inv.det = 1 := by
    rw [← Matrix.det_mul, g.val_inv, Matrix.det_one]
  linear_combination (m • (1 : Matrix (Fin N) (Fin N) ℂ) + symplecticBoson X Y u).det * hdet

end SymplecticBosonAndDeterminants

section SaddlePointEquations

/-- Ring commutator `[A, B] = A * B - B * A`. -/
def commutator {R : Type*} [Ring R] (A B : R) : R :=
  A * B - B * A

theorem commutator_def {R : Type*} [Ring R] (A B : R) :
    commutator A B = A * B - B * A :=
  rfl

@[simp]
theorem commutator_self {R : Type*} [Ring R] (A : R) :
    commutator A A = 0 :=
  sub_self _

theorem commutator_antisymm {R : Type*} [Ring R] (A B : R) :
    commutator A B = -commutator B A := by
  simp [commutator]

theorem commutator_add_left {R : Type*} [Ring R] (A B C : R) :
    commutator (A + B) C = commutator A C + commutator B C := by
  simp only [commutator, add_mul, mul_add]
  abel

theorem commutator_add_right {R : Type*} [Ring R] (A B C : R) :
    commutator A (B + C) = commutator A B + commutator A C := by
  simp only [commutator, add_mul, mul_add]
  abel

theorem commutator_smul_left {S R : Type*} [CommRing S] [Ring R] [Algebra S R]
    (c : S) (A B : R) :
    commutator (c • A) B = c • commutator A B := by
  simp [commutator, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

theorem commutator_smul_right {S R : Type*} [CommRing S] [Ring R] [Algebra S R]
    (c : S) (A B : R) :
    commutator A (c • B) = c • commutator A B := by
  simp [commutator, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]

theorem commutator_diagonal_apply {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (d : n → R) (A : Matrix n n R) (i j : n) :
    commutator (Matrix.diagonal d) A i j = (d i - d j) * A i j := by
  simp only [commutator, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- Large-`N` effective action `S[ρ]` for the Hubbard-Stratonovich matrix `ρ` with
insertion positions `z` and linear-combination parameters `u`. -/
noncomputable def effectiveAction {k : ℕ} (z u : Fin k → ℂ)
    (ρ : Matrix (Fin k) (Fin k) ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑ i : Fin k, ∑ j : Fin k,
    (if i ≠ j then ((z i - z j) / (u i - u j)) * ρ i j * ρ j i else 0) +
    Complex.log ρ.det

theorem effectiveAction_def {k : ℕ} (z u : Fin k → ℂ) (ρ : Matrix (Fin k) (Fin k) ℂ) :
    effectiveAction z u ρ =
      (1 / 2 : ℂ) * ∑ i : Fin k, ∑ j : Fin k,
        (if i ≠ j then ((z i - z j) / (u i - u j)) * ρ i j * ρ j i else 0) +
        Complex.log ρ.det :=
  rfl

/-- Componentwise off-diagonal saddle-point equations
`((zᵢ - zⱼ) / (uᵢ - uⱼ)) ρⁱⱼ + (ρ⁻¹)ⁱⱼ = 0` for `i ≠ j`. -/
def IsOffDiagSaddlePoint {k : ℕ} (z u : Fin k → ℂ) (ρ : Matrix (Fin k) (Fin k) ℂ) : Prop :=
  ∀ i j : Fin k, i ≠ j → ((z i - z j) / (u i - u j)) * ρ i j + ρ⁻¹ i j = 0

theorem isOffDiagSaddlePoint_iff {k : ℕ} (z u : Fin k → ℂ) (ρ : Matrix (Fin k) (Fin k) ℂ) :
    IsOffDiagSaddlePoint z u ρ ↔
      ∀ i j : Fin k, i ≠ j → ((z i - z j) / (u i - u j)) * ρ i j + ρ⁻¹ i j = 0 :=
  Iff.rfl

/-- Matrix commutator form `[ζ, ρ] + [μ, ρ⁻¹] = 0` of the saddle-point equations. -/
def IsMatrixSaddlePoint {k : ℕ} (ζ μ ρ : Matrix (Fin k) (Fin k) ℂ) : Prop :=
  commutator ζ ρ + commutator μ ρ⁻¹ = 0

theorem isMatrixSaddlePoint_iff {k : ℕ} (ζ μ ρ : Matrix (Fin k) (Fin k) ℂ) :
    IsMatrixSaddlePoint ζ μ ρ ↔ commutator ζ ρ + commutator μ ρ⁻¹ = 0 :=
  Iff.rfl

/-- Equivalence between the componentwise off-diagonal saddle-point equations and the
matrix commutator equation `[ζ, ρ] + [μ, ρ⁻¹] = 0` for diagonal `ζ = diag(z)` and
`μ = diag(u)` with pairwise distinct parameters `uᵢ`. -/
theorem isOffDiagSaddlePoint_iff_isMatrixSaddlePoint {k : ℕ} (z u : Fin k → ℂ)
    (hu : Pairwise fun i j ↦ u i ≠ u j) (ρ : Matrix (Fin k) (Fin k) ℂ) :
    IsOffDiagSaddlePoint z u ρ ↔
      IsMatrixSaddlePoint (Matrix.diagonal z) (Matrix.diagonal u) ρ := by
  constructor
  · intro h
    ext i j
    simp only [Matrix.add_apply, Matrix.zero_apply, commutator_diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : u i - u j ≠ 0 := sub_ne_zero.mpr (hu hij)
      have hij' := h i j hij
      calc
        (z i - z j) * ρ i j + (u i - u j) * ρ⁻¹ i j
            = (u i - u j) * (((z i - z j) / (u i - u j)) * ρ i j + ρ⁻¹ i j) := by
              field_simp [hne]
        _ = 0 := by rw [hij', mul_zero]
  · intro h i j hij
    have hmat := congr_fun (congr_fun h i) j
    simp only [Matrix.add_apply, Matrix.zero_apply, commutator_diagonal_apply] at hmat
    have hne : u i - u j ≠ 0 := sub_ne_zero.mpr (hu hij)
    calc
      ((z i - z j) / (u i - u j)) * ρ i j + ρ⁻¹ i j
          = ((z i - z j) * ρ i j + (u i - u j) * ρ⁻¹ i j) / (u i - u j) := by
            field_simp [hne]
      _ = 0 := by rw [hmat, zero_div]

/-- Exact determinant expansion under a rank-1 single-entry perturbation `A + t • Eᵢⱼ`. -/
lemma det_add_smul_single {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (A : Matrix n n R) (i j : n) (t : R) :
    (A + t • Matrix.single i j 1).det = A.det + t * A.adjugate j i := by
  have hrow : A + t • Matrix.single i j 1 = A.updateRow i (A i + t • Pi.single j 1) := by
    ext r c
    by_cases hr : r = i
    · subst hr
      by_cases hc : c = j
      · subst hc
        simp
      · simp [Matrix.updateRow_apply, Ne.symm hc]
    · simp [Matrix.updateRow_ne hr, Ne.symm hr]
  rw [hrow, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self,
    ← Matrix.adjugate_apply]

/-- Directional derivative of `det` at `ρ` along a single entry `Eᵢⱼ` is `(adjugate ρ)ⱼᵢ`. -/
theorem hasDerivAt_det_add_smul_single {k : ℕ} (ρ : Matrix (Fin k) (Fin k) ℂ)
    (i j : Fin k) :
    HasDerivAt (fun t : ℂ ↦ (ρ + t • Matrix.single i j 1).det) (ρ.adjugate j i) 0 := by
  have hfun : (fun t : ℂ ↦ (ρ + t • Matrix.single i j 1).det) =
      fun t : ℂ ↦ ρ.det + t * ρ.adjugate j i := by
    ext t
    exact det_add_smul_single ρ i j t
  rw [hfun]
  simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (ρ.adjugate j i)).const_add ρ.det

/-- Jacobi's formula along a single coordinate `Eᵢⱼ`: the directional derivative of
`t ↦ log det (ρ + t • Eᵢⱼ)` at `t = 0` equals `(ρ⁻¹)ⱼᵢ`. -/
theorem hasDerivAt_log_det_add_smul_single {k : ℕ} (ρ : Matrix (Fin k) (Fin k) ℂ)
    (hρ : ρ.det ∈ Complex.slitPlane) (i j : Fin k) :
    HasDerivAt (fun t : ℂ ↦ Complex.log (ρ + t • Matrix.single i j 1).det) (ρ⁻¹ j i) 0 := by
  have hdet0 : (ρ + (0 : ℂ) • Matrix.single i j 1).det ∈ Complex.slitPlane := by
    simpa using hρ
  have hcomp := HasDerivAt.comp (0 : ℂ) (Complex.hasDerivAt_log hdet0)
    (hasDerivAt_det_add_smul_single ρ i j)
  simp only [zero_smul, add_zero, Function.comp_def] at hcomp
  have hinv : ρ.det⁻¹ * ρ.adjugate j i = ρ⁻¹ j i := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rwa [hinv] at hcomp

/-- Derivative of the effective action `S[ρ]` with respect to a diagonal entry `mᵢ = ρⁱᵢ`
equals `pᵢ = (ρ⁻¹)ⁱᵢ` (Equation `(2.17)`). -/
theorem hasDerivAt_effectiveAction_diag {k : ℕ} (z u : Fin k → ℂ)
    (ρ : Matrix (Fin k) (Fin k) ℂ) (hρ : ρ.det ∈ Complex.slitPlane) (i : Fin k) :
    HasDerivAt (fun t : ℂ ↦ effectiveAction z u (ρ + t • Matrix.single i i 1)) (ρ⁻¹ i i) 0 := by
  let ρt : ℂ → Matrix (Fin k) (Fin k) ℂ := fun t ↦ ρ + t • Matrix.single i i 1
  have hquad : ∀ t : ℂ,
      (1 / 2 : ℂ) * ∑ p : Fin k, ∑ q : Fin k,
        (if p ≠ q then
          ((z p - z q) / (u p - u q)) * (ρt t p q) * (ρt t q p)
        else 0) =
      (1 / 2 : ℂ) * ∑ p : Fin k, ∑ q : Fin k,
        (if p ≠ q then ((z p - z q) / (u p - u q)) * ρ p q * ρ q p else 0) := by
    intro t
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hpq : p = q
    · simp [hpq]
    · by_cases hpi : p = i
      · subst hpi
        simp [ρt, hpq]
      · simp [ρt, hpq, Ne.symm hpi]
  have hfun : (fun t : ℂ ↦ effectiveAction z u (ρt t)) =
      fun t : ℂ ↦
        (1 / 2 : ℂ) * ∑ p : Fin k, ∑ q : Fin k,
          (if p ≠ q then ((z p - z q) / (u p - u q)) * ρ p q * ρ q p else 0) +
          Complex.log (ρt t).det := by
    ext t
    rw [effectiveAction_def, hquad t]
  change HasDerivAt (fun t : ℂ ↦ effectiveAction z u (ρt t)) (ρ⁻¹ i i) 0
  rw [hfun]
  convert (hasDerivAt_log_det_add_smul_single ρ hρ i i).const_add
    ((1 / 2 : ℂ) * ∑ p : Fin k, ∑ q : Fin k,
      if p ≠ q then ((z p - z q) / (u p - u q)) * ρ p q * ρ q p else 0) using 1

private lemma offDiag_quad_term_perturbation {k : ℕ} (z u : Fin k → ℂ)
    (ρ : Matrix (Fin k) (Fin k) ℂ) {i j : Fin k} (hij : i ≠ j) (t : ℂ) (p q : Fin k) :
    (if p ≠ q then
      ((z p - z q) / (u p - u q)) *
        ((ρ + t • Matrix.single j i (1 : ℂ)) p q) *
        ((ρ + t • Matrix.single j i (1 : ℂ)) q p)
    else 0) =
    (if p ≠ q then ((z p - z q) / (u p - u q)) * ρ p q * ρ q p else 0) +
      (if p = j then if q = i then t * (((z j - z i) / (u j - u i)) * ρ i j) else 0 else 0) +
      (if p = i then if q = j then t * (((z i - z j) / (u i - u j)) * ρ i j) else 0 else 0) := by
  by_cases hpq : p = q
  · subst hpq
    by_cases hpj : p = j
    · subst hpj
      simp [hij.symm]
    · by_cases hpi : p = i
      · subst hpi
        simp [hij]
      · simp [hpj, hpi]
  · by_cases hpj : p = j
    · subst hpj
      by_cases hqi : q = i
      · subst hqi
        simp [hij, hij.symm]
        ring
      · simp [hpq, hqi, Ne.symm hqi, hij.symm]
    · by_cases hpi : p = i
      · subst hpi
        by_cases hqj : q = j
        · subst hqj
          simp [hij, hij.symm]
          ring
        · simp [hpq, hpj, hqj, Ne.symm hqj]
      · simp [hpq, hpj, hpi, Ne.symm hpj, Ne.symm hpi]

/-- Directional derivative of `S[ρ]` with respect to an off-diagonal entry `ρʲᵢ` (`i ≠ j`)
equals `((zᵢ - zⱼ) / (uᵢ - uⱼ)) ρⁱⱼ + (ρ⁻¹)ⁱⱼ`, recovering Equation `(2.9)` at stationarity. -/
theorem hasDerivAt_effectiveAction_offDiag {k : ℕ} (z u : Fin k → ℂ)
    (ρ : Matrix (Fin k) (Fin k) ℂ) (hρ : ρ.det ∈ Complex.slitPlane)
    {i j : Fin k} (hij : i ≠ j) :
    HasDerivAt (fun t : ℂ ↦ effectiveAction z u (ρ + t • Matrix.single j i 1))
      (((z i - z j) / (u i - u j)) * ρ i j + ρ⁻¹ i j) 0 := by
  let c : ℂ := ((z i - z j) / (u i - u j)) * ρ i j
  let q₀ : ℂ := (1 / 2 : ℂ) * ∑ p : Fin k, ∑ q : Fin k,
    (if p ≠ q then ((z p - z q) / (u p - u q)) * ρ p q * ρ q p else 0)
  have hquad : ∀ t : ℂ,
      (1 / 2 : ℂ) * ∑ p : Fin k, ∑ q : Fin k,
        (if p ≠ q then
          ((z p - z q) / (u p - u q)) *
            ((ρ + t • Matrix.single j i (1 : ℂ)) p q) *
            ((ρ + t • Matrix.single j i (1 : ℂ)) q p)
        else 0) = q₀ + t * c := by
    intro t
    have hcoeff : (z j - z i) / (u j - u i) = (z i - z j) / (u i - u j) := by
      rw [← neg_sub (z i) (z j), ← neg_sub (u i) (u j), neg_div_neg_eq]
    have hsum1 :
        (∑ p : Fin k, ∑ q : Fin k,
          if p = j then if q = i then t * (((z j - z i) / (u j - u i)) * ρ i j) else 0 else 0) =
        t * (((z j - z i) / (u j - u i)) * ρ i j) := by
      simp
    have hsum2 :
        (∑ p : Fin k, ∑ q : Fin k,
          if p = i then if q = j then t * (((z i - z j) / (u i - u j)) * ρ i j) else 0 else 0) =
        t * (((z i - z j) / (u i - u j)) * ρ i j) := by
      simp
    calc
      (1 / 2 : ℂ) * ∑ p : Fin k, ∑ q : Fin k,
          (if p ≠ q then
            ((z p - z q) / (u p - u q)) *
              ((ρ + t • Matrix.single j i (1 : ℂ)) p q) *
              ((ρ + t • Matrix.single j i (1 : ℂ)) q p)
          else 0)
          = (1 / 2 : ℂ) * ∑ p : Fin k, ∑ q : Fin k,
              ((if p ≠ q then ((z p - z q) / (u p - u q)) * ρ p q * ρ q p else 0) +
                (if p = j then
                  if q = i then t * (((z j - z i) / (u j - u i)) * ρ i j) else 0 else 0) +
                (if p = i then
                  if q = j then t * (((z i - z j) / (u i - u j)) * ρ i j) else 0 else 0)) := by
            congr 1
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
            exact offDiag_quad_term_perturbation z u ρ hij t p q
      _ = q₀ + (1 / 2 : ℂ) * (t * (((z j - z i) / (u j - u i)) * ρ i j) +
            t * (((z i - z j) / (u i - u j)) * ρ i j)) := by
            simp only [q₀, Finset.sum_add_distrib, hsum1, hsum2]
            ring
      _ = q₀ + t * c := by
            rw [hcoeff]
            dsimp [c]
            ring
  have hfun : (fun t : ℂ ↦ effectiveAction z u (ρ + t • Matrix.single j i 1)) =
      fun t : ℂ ↦ q₀ + t * c + Complex.log (ρ + t • Matrix.single j i 1).det := by
    ext t
    rw [effectiveAction_def, hquad t]
  rw [hfun]
  have hlin : HasDerivAt (fun t : ℂ ↦ q₀ + t * c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const c).const_add q₀
  convert hlin.add (hasDerivAt_log_det_add_smul_single ρ hρ j i) using 1

end SaddlePointEquations

section SpectralCurve

/-- First spectral-curve matrix `B(a) = a μ - ρ` (Equation `(2.11)`). -/
def spectralB {k : ℕ} (μ ρ : Matrix (Fin k) (Fin k) ℂ) (a : ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  a • μ - ρ

/-- Second spectral-curve matrix `C(a) = a ζ + ρ⁻¹` (Equation `(2.11)`). -/
noncomputable def spectralC {k : ℕ} (ζ ρ : Matrix (Fin k) (Fin k) ℂ) (a : ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  a • ζ + ρ⁻¹

/-- Third spectral-curve matrix `D(a) = a ζ μ + ρ⁻¹ μ - ζ ρ` (Equation `(2.11)`). -/
noncomputable def spectralD {k : ℕ} (ζ μ ρ : Matrix (Fin k) (Fin k) ℂ) (a : ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  a • (ζ * μ) + ρ⁻¹ * μ - ζ * ρ

theorem spectralB_def {k : ℕ} (μ ρ : Matrix (Fin k) (Fin k) ℂ) (a : ℂ) :
    spectralB μ ρ a = a • μ - ρ :=
  rfl

theorem spectralC_def {k : ℕ} (ζ ρ : Matrix (Fin k) (Fin k) ℂ) (a : ℂ) :
    spectralC ζ ρ a = a • ζ + ρ⁻¹ :=
  rfl

theorem spectralD_def {k : ℕ} (ζ μ ρ : Matrix (Fin k) (Fin k) ℂ) (a : ℂ) :
    spectralD ζ μ ρ a = a • (ζ * μ) + ρ⁻¹ * μ - ζ * ρ :=
  rfl

@[simp]
theorem spectralB_zero {k : ℕ} (μ ρ : Matrix (Fin k) (Fin k) ℂ) :
    spectralB μ ρ 0 = -ρ := by
  simp [spectralB]

@[simp]
theorem spectralC_zero {k : ℕ} (ζ ρ : Matrix (Fin k) (Fin k) ℂ) :
    spectralC ζ ρ 0 = ρ⁻¹ := by
  simp [spectralC]

@[simp]
theorem spectralD_zero {k : ℕ} (ζ μ ρ : Matrix (Fin k) (Fin k) ℂ) :
    spectralD ζ μ ρ 0 = ρ⁻¹ * μ - ζ * ρ := by
  simp [spectralD]

private lemma saddle_commutator_expand {k : ℕ} {ζ μ ρ : Matrix (Fin k) (Fin k) ℂ}
    (hsaddle : IsMatrixSaddlePoint ζ μ ρ) :
    ζ * ρ - ρ * ζ + μ * ρ⁻¹ - ρ⁻¹ * μ = 0 := by
  have h : (ζ * ρ - ρ * ζ) + (μ * ρ⁻¹ - ρ⁻¹ * μ) = 0 := hsaddle
  calc
    ζ * ρ - ρ * ζ + μ * ρ⁻¹ - ρ⁻¹ * μ = (ζ * ρ - ρ * ζ) + (μ * ρ⁻¹ - ρ⁻¹ * μ) := by abel
    _ = 0 := h

/-- `B(a)` and `C(a)` commute whenever `[ζ, μ] = 0` and `[ζ, ρ] + [μ, ρ⁻¹] = 0`. -/
theorem commute_spectralB_spectralC {k : ℕ} {ζ μ ρ : Matrix (Fin k) (Fin k) ℂ}
    (hζμ : Commute ζ μ) (hsaddle : IsMatrixSaddlePoint ζ μ ρ) (a : ℂ) :
    Commute (spectralB μ ρ a) (spectralC ζ ρ a) := by
  have hs := saddle_commutator_expand hsaddle
  have h1 : μ * ζ = ζ * μ := hζμ.symm.eq
  dsimp [Commute, SemiconjBy, spectralB, spectralC]
  rw [← sub_eq_zero]
  have hlin : μ * ρ⁻¹ - ρ * ζ - (ρ⁻¹ * μ - ζ * ρ) = 0 := by
    calc
      μ * ρ⁻¹ - ρ * ζ - (ρ⁻¹ * μ - ζ * ρ) = ζ * ρ - ρ * ζ + μ * ρ⁻¹ - ρ⁻¹ * μ := by abel
      _ = 0 := hs
  have hcomm_inv : ρ⁻¹ * ρ = ρ * ρ⁻¹ := by
    rw [Matrix.inv_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.adjugate_mul, Matrix.mul_adjugate]
  calc
    (a • μ - ρ) * (a • ζ + ρ⁻¹) - (a • ζ + ρ⁻¹) * (a • μ - ρ)
        = (a * a) • (μ * ζ - ζ * μ) +
            a • (μ * ρ⁻¹ - ρ * ζ - (ρ⁻¹ * μ - ζ * ρ)) +
            (ρ⁻¹ * ρ - ρ * ρ⁻¹) := by
          simp only [sub_mul, mul_add, mul_sub, add_mul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, smul_sub]
          abel
    _ = 0 := by
          rw [h1, sub_self, smul_zero, zero_add, hlin, smul_zero, zero_add, hcomm_inv, sub_self]

/-- `B(a)` and `D(a)` commute for invertible `ρ` satisfying `[ζ, μ] = 0` and
`[ζ, ρ] + [μ, ρ⁻¹] = 0`. -/
theorem commute_spectralB_spectralD {k : ℕ} {ζ μ ρ : Matrix (Fin k) (Fin k) ℂ}
    (hρ : IsUnit ρ.det) (hζμ : Commute ζ μ) (hsaddle : IsMatrixSaddlePoint ζ μ ρ) (a : ℂ) :
    Commute (spectralB μ ρ a) (spectralD ζ μ ρ a) := by
  have hs := saddle_commutator_expand hsaddle
  have h1 : μ * ζ = ζ * μ := hζμ.symm.eq
  have hρ_inv : ρ * ρ⁻¹ = 1 := Matrix.mul_nonsing_inv ρ hρ
  have hinv_ρ : ρ⁻¹ * ρ = 1 := Matrix.nonsing_inv_mul ρ hρ
  dsimp [Commute, SemiconjBy, spectralB, spectralD]
  rw [← sub_eq_zero]
  have hquad : μ * (ζ * μ) - ζ * μ * μ = 0 := by
    rw [← Matrix.mul_assoc, h1, sub_self]
  have hlin : μ * (ρ⁻¹ * μ) - μ * (ζ * ρ) - ρ * (ζ * μ) -
      (ρ⁻¹ * μ * μ - ζ * ρ * μ - ζ * μ * ρ) = 0 := by
    calc
      μ * (ρ⁻¹ * μ) - μ * (ζ * ρ) - ρ * (ζ * μ) -
          (ρ⁻¹ * μ * μ - ζ * ρ * μ - ζ * μ * ρ)
          = (ζ * ρ - ρ * ζ + μ * ρ⁻¹ - ρ⁻¹ * μ) * μ + (ζ * μ - μ * ζ) * ρ := by noncomm_ring
      _ = 0 := by rw [hs, zero_mul, zero_add, h1, sub_self, zero_mul]
  have hconst : -(ρ * (ρ⁻¹ * μ) - ρ * (ζ * ρ)) + (ρ⁻¹ * μ - ζ * ρ) * ρ = 0 := by
    calc
      -(ρ * (ρ⁻¹ * μ) - ρ * (ζ * ρ)) + (ρ⁻¹ * μ - ζ * ρ) * ρ
          = -(1 * μ - ρ * (ζ * ρ)) + (ρ⁻¹ * μ * ρ - ζ * ρ * ρ) := by
            rw [← Matrix.mul_assoc ρ ρ⁻¹ μ, hρ_inv, sub_mul]
      _ = -((ζ * ρ - ρ * ζ + μ * ρ⁻¹ - ρ⁻¹ * μ) * ρ) - μ * (1 - ρ⁻¹ * ρ) := by
            rw [one_mul, ← Matrix.mul_assoc ρ ζ ρ, mul_sub]
            noncomm_ring
      _ = 0 := by rw [hs, zero_mul, neg_zero, zero_sub, hinv_ρ, sub_self, mul_zero, neg_zero]
  have hBD :
      (a • μ - ρ) * (a • (ζ * μ) + ρ⁻¹ * μ - ζ * ρ) =
      (a * a) • (μ * (ζ * μ)) +
        a • (μ * (ρ⁻¹ * μ) - μ * (ζ * ρ) - ρ * (ζ * μ)) -
        (ρ * (ρ⁻¹ * μ) - ρ * (ζ * ρ)) := by
    simp only [sub_mul, mul_add, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
    abel
  have hDB :
      (a • (ζ * μ) + ρ⁻¹ * μ - ζ * ρ) * (a • μ - ρ) =
      (a * a) • (ζ * μ * μ) +
        a • (ρ⁻¹ * μ * μ - ζ * ρ * μ - ζ * μ * ρ) -
        (ρ⁻¹ * μ - ζ * ρ) * ρ := by
    simp only [sub_mul, add_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
    abel
  calc
    (a • μ - ρ) * (a • (ζ * μ) + ρ⁻¹ * μ - ζ * ρ) -
        (a • (ζ * μ) + ρ⁻¹ * μ - ζ * ρ) * (a • μ - ρ)
        = (a * a) • (μ * (ζ * μ) - ζ * μ * μ) +
            a • (μ * (ρ⁻¹ * μ) - μ * (ζ * ρ) - ρ * (ζ * μ) -
              (ρ⁻¹ * μ * μ - ζ * ρ * μ - ζ * μ * ρ)) +
            (-(ρ * (ρ⁻¹ * μ) - ρ * (ζ * ρ)) + (ρ⁻¹ * μ - ζ * ρ) * ρ) := by
          rw [hBD, hDB]
          ext r c
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
            smul_eq_mul]
          ring
    _ = 0 := by rw [hquad, smul_zero, zero_add, hlin, smul_zero, zero_add, hconst]

/-- `C(a)` and `D(a)` commute for invertible `ρ` satisfying `[ζ, μ] = 0` and
`[ζ, ρ] + [μ, ρ⁻¹] = 0`. -/
theorem commute_spectralC_spectralD {k : ℕ} {ζ μ ρ : Matrix (Fin k) (Fin k) ℂ}
    (hρ : IsUnit ρ.det) (hζμ : Commute ζ μ) (hsaddle : IsMatrixSaddlePoint ζ μ ρ) (a : ℂ) :
    Commute (spectralC ζ ρ a) (spectralD ζ μ ρ a) := by
  have hs := saddle_commutator_expand hsaddle
  have h1 : ζ * μ = μ * ζ := hζμ.eq
  have hρ_inv : ρ * ρ⁻¹ = 1 := Matrix.mul_nonsing_inv ρ hρ
  have hinv_ρ : ρ⁻¹ * ρ = 1 := Matrix.nonsing_inv_mul ρ hρ
  dsimp [Commute, SemiconjBy, spectralC, spectralD]
  rw [← sub_eq_zero]
  have hquad : ζ * (ζ * μ) - ζ * μ * ζ = 0 := by
    calc
      ζ * (ζ * μ) - ζ * μ * ζ = ζ * (μ * ζ) - ζ * μ * ζ := by rw [h1]
      _ = 0 := by rw [Matrix.mul_assoc, sub_self]
  have hlin : ζ * (ρ⁻¹ * μ) - ζ * (ζ * ρ) + ρ⁻¹ * (ζ * μ) -
      (ζ * μ * ρ⁻¹ + ρ⁻¹ * μ * ζ - ζ * ρ * ζ) = 0 := by
    calc
      ζ * (ρ⁻¹ * μ) - ζ * (ζ * ρ) + ρ⁻¹ * (ζ * μ) -
          (ζ * μ * ρ⁻¹ + ρ⁻¹ * μ * ζ - ζ * ρ * ζ)
          = -ζ * (ζ * ρ - ρ * ζ + μ * ρ⁻¹ - ρ⁻¹ * μ) + ρ⁻¹ * (ζ * μ - μ * ζ) := by
            noncomm_ring
      _ = 0 := by rw [hs, mul_zero, zero_add, h1, sub_self, mul_zero]
  have hconst : ρ⁻¹ * (ρ⁻¹ * μ) - ρ⁻¹ * (ζ * ρ) - (ρ⁻¹ * μ - ζ * ρ) * ρ⁻¹ = 0 := by
    calc
      ρ⁻¹ * (ρ⁻¹ * μ) - ρ⁻¹ * (ζ * ρ) - (ρ⁻¹ * μ - ζ * ρ) * ρ⁻¹
          = -ρ⁻¹ * (ζ * ρ - ρ * ζ + μ * ρ⁻¹ - ρ⁻¹ * μ) - ζ * (1 - ρ⁻¹ * ρ) := by
            rw [sub_mul]
            noncomm_ring
            rw [hρ_inv, ← Matrix.mul_assoc ρ⁻¹ ρ ζ, hinv_ρ, one_mul]
            abel
      _ = 0 := by rw [hs, mul_zero, zero_sub, hinv_ρ, sub_self, mul_zero, neg_zero]
  have hlin_expand :
      a • (ζ * (ρ⁻¹ * μ) - ζ * (ζ * ρ) + ρ⁻¹ * (ζ * μ) -
        (ζ * μ * ρ⁻¹ + ρ⁻¹ * μ * ζ - ζ * ρ * ζ)) =
      a • (ζ * (ρ⁻¹ * μ)) - a • (ζ * (ζ * ρ)) + a • (ρ⁻¹ * (ζ * μ)) -
        a • (ζ * μ * ρ⁻¹) - a • (ρ⁻¹ * μ * ζ) + a • (ζ * ρ * ζ) := by
    simp only [smul_sub, smul_add]
    abel
  calc
    (a • ζ + ρ⁻¹) * (a • (ζ * μ) + ρ⁻¹ * μ - ζ * ρ) -
        (a • (ζ * μ) + ρ⁻¹ * μ - ζ * ρ) * (a • ζ + ρ⁻¹)
        = (a * a) • (ζ * (ζ * μ) - ζ * μ * ζ) +
            a • (ζ * (ρ⁻¹ * μ) - ζ * (ζ * ρ) + ρ⁻¹ * (ζ * μ) -
              (ζ * μ * ρ⁻¹ + ρ⁻¹ * μ * ζ - ζ * ρ * ζ)) +
            (ρ⁻¹ * (ρ⁻¹ * μ) - ρ⁻¹ * (ζ * ρ) - (ρ⁻¹ * μ - ζ * ρ) * ρ⁻¹) := by
          rw [hlin_expand, smul_sub]
          simp only [add_mul, mul_add, mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul]
          abel
    _ = 0 := by rw [hquad, smul_zero, zero_add, hlin, smul_zero, zero_add, hconst]

/-- Fundamental deformed-conifold matrix identity `a D(a) - B(a) C(a) = 1`
(Equation `(2.12)`). -/
theorem spectral_sl2_matrix_eq {k : ℕ} {ζ μ ρ : Matrix (Fin k) (Fin k) ℂ}
    (hρ : IsUnit ρ.det) (hζμ : Commute ζ μ) (hsaddle : IsMatrixSaddlePoint ζ μ ρ) (a : ℂ) :
    a • spectralD ζ μ ρ a - spectralB μ ρ a * spectralC ζ ρ a = 1 := by
  have hs := saddle_commutator_expand hsaddle
  have h1 : ζ * μ = μ * ζ := hζμ.eq
  have hρ_inv : ρ * ρ⁻¹ = 1 := Matrix.mul_nonsing_inv ρ hρ
  dsimp [spectralB, spectralC, spectralD]
  have hlin : ρ⁻¹ * μ - ζ * ρ - (μ * ρ⁻¹ - ρ * ζ) = 0 := by
    calc
      ρ⁻¹ * μ - ζ * ρ - (μ * ρ⁻¹ - ρ * ζ) =
          -(ζ * ρ - ρ * ζ + μ * ρ⁻¹ - ρ⁻¹ * μ) := by noncomm_ring
      _ = 0 := by rw [hs, neg_zero]
  calc
    a • (a • (ζ * μ) + ρ⁻¹ * μ - ζ * ρ) -
        ((a • μ - ρ) * (a • ζ + ρ⁻¹))
        = (a * a) • (ζ * μ - μ * ζ) +
            a • (ρ⁻¹ * μ - ζ * ρ - (μ * ρ⁻¹ - ρ * ζ)) +
            ρ * ρ⁻¹ := by
          simp only [smul_add, smul_sub, sub_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul]
          abel
    _ = 1 := by rw [h1, sub_self, smul_zero, zero_add, hlin, smul_zero, zero_add, hρ_inv]

/-- Predicate asserting that `v ≠ 0` is a simultaneous eigenvector of `B(a)`, `C(a)`, `D(a)`
with eigenvalues `b`, `c`, `d`. -/
def IsSimultaneousEigenvector {k : ℕ} (ζ μ ρ : Matrix (Fin k) (Fin k) ℂ)
    (a b c d : ℂ) (v : Fin k → ℂ) : Prop :=
  v ≠ 0 ∧
    spectralB μ ρ a *ᵥ v = b • v ∧
    spectralC ζ ρ a *ᵥ v = c • v ∧
    spectralD ζ μ ρ a *ᵥ v = d • v

theorem isSimultaneousEigenvector_iff {k : ℕ} (ζ μ ρ : Matrix (Fin k) (Fin k) ℂ)
    (a b c d : ℂ) (v : Fin k → ℂ) :
    IsSimultaneousEigenvector ζ μ ρ a b c d v ↔
      v ≠ 0 ∧
        spectralB μ ρ a *ᵥ v = b • v ∧
        spectralC ζ ρ a *ᵥ v = c • v ∧
        spectralD ζ μ ρ a *ᵥ v = d • v :=
  Iff.rfl

/-- Any point `(a, b, c, d)` of the spectral curve `S_ρ` satisfies the deformed-conifold
equation `a d - b c = 1`. -/
theorem ad_sub_bc_eq_one_of_simultaneous_eigenvector {k : ℕ} {ζ μ ρ : Matrix (Fin k) (Fin k) ℂ}
    (hρ : IsUnit ρ.det) (hζμ : Commute ζ μ) (hsaddle : IsMatrixSaddlePoint ζ μ ρ)
    {a b c d : ℂ} {v : Fin k → ℂ} (hv : IsSimultaneousEigenvector ζ μ ρ a b c d v) :
    a * d - b * c = 1 := by
  rcases hv with ⟨hv0, hB, hC, hD⟩
  have hmat := congr_arg (· *ᵥ v) (spectral_sl2_matrix_eq hρ hζμ hsaddle a)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hC, Matrix.mulVec_smul,
    hB, hD, Matrix.one_mulVec, smul_smul, smul_smul, mul_comm c b, ← sub_smul] at hmat
  have hsub : ((a * d - b * c) - 1) • v = 0 := by
    rw [sub_smul, one_smul, hmat, sub_self]
  rcases smul_eq_zero.mp hsub with hzero | rfl
  · exact sub_eq_zero.mp hzero
  · exact absurd rfl hv0

/-- Explicit element of `SL(2, ℂ)` associated to a simultaneous eigenvalue tuple
`(a, b, c, d)` on the spectral curve `S_ρ`. -/
def simultaneousEigenSL2 {k : ℕ} {ζ μ ρ : Matrix (Fin k) (Fin k) ℂ}
    (hρ : IsUnit ρ.det) (hζμ : Commute ζ μ) (hsaddle : IsMatrixSaddlePoint ζ μ ρ)
    {a b c d : ℂ} {v : Fin k → ℂ} (hv : IsSimultaneousEigenvector ζ μ ρ a b c d v) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => c
      | 1, 1 => d, by
    rw [Matrix.det_fin_two]
    simpa [Matrix.of_apply] using
      ad_sub_bc_eq_one_of_simultaneous_eigenvector hρ hζμ hsaddle hv⟩

/-- Large-`a` asymptotic limit `a⁻¹ • B(a) → μ` as `‖a‖ → ∞` (Equation `(2.13)`). -/
theorem spectralB_div_a_tendsto {k : ℕ} (μ ρ : Matrix (Fin k) (Fin k) ℂ) :
    Tendsto (fun a : ℂ ↦ a⁻¹ • spectralB μ ρ a) (cobounded ℂ) (nhds μ) := by
  have hconst :
      Tendsto (fun a : ℂ ↦ a⁻¹ • ρ) (cobounded ℂ) (nhds (0 : Matrix (Fin k) (Fin k) ℂ)) := by
    simpa using (tendsto_inv₀_cobounded (α := ℂ)).smul_const ρ
  have hsub := tendsto_const_nhds (x := μ) |>.sub hconst
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ne_cobounded (0 : ℂ)] with a ha
  simp [spectralB, smul_sub, smul_smul, inv_mul_cancel₀ ha]

/-- Large-`a` asymptotic limit `a⁻¹ • C(a) → ζ` as `‖a‖ → ∞` (Equation `(2.13)`). -/
theorem spectralC_div_a_tendsto {k : ℕ} (ζ ρ : Matrix (Fin k) (Fin k) ℂ) :
    Tendsto (fun a : ℂ ↦ a⁻¹ • spectralC ζ ρ a) (cobounded ℂ) (nhds ζ) := by
  have hconst :
      Tendsto (fun a : ℂ ↦ a⁻¹ • ρ⁻¹) (cobounded ℂ) (nhds (0 : Matrix (Fin k) (Fin k) ℂ)) := by
    simpa using (tendsto_inv₀_cobounded (α := ℂ)).smul_const ρ⁻¹
  have hadd := tendsto_const_nhds (x := ζ) |>.add hconst
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ne_cobounded (0 : ℂ)] with a ha
  simp [spectralC, smul_add, smul_smul, inv_mul_cancel₀ ha]

/-- Diagonal entries of `B(a)` for diagonal `μ = diag(u)` equal `a uᵢ - mᵢ`
(Equation `(2.13)`). -/
theorem spectralB_diag_apply {k : ℕ} (u : Fin k → ℂ) (ρ : Matrix (Fin k) (Fin k) ℂ)
    (a : ℂ) (i : Fin k) :
    spectralB (Matrix.diagonal u) ρ a i i = a * u i - ρ i i := by
  simp [spectralB]

/-- Diagonal entries of `C(a)` for diagonal `ζ = diag(z)` equal `a zᵢ + pᵢ` with
`pᵢ = (ρ⁻¹)ᵢᵢ` (Equation `(2.13)`). -/
theorem spectralC_diag_apply {k : ℕ} (z : Fin k → ℂ) (ρ : Matrix (Fin k) (Fin k) ℂ)
    (a : ℂ) (i : Fin k) :
    spectralC (Matrix.diagonal z) ρ a i i = a * z i + ρ⁻¹ i i := by
  simp [spectralC]

end SpectralCurve

section ConcreteWitness

/-- Non-diagonal `2 × 2` saddle-point matrix `ρ = ((2, 1), (1, 1))` with `det ρ = 1`. -/
def concreteSaddleMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 2
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 1

/-- Explicit inverse `ρ⁻¹ = ((1, -1), (-1, 2))` of `concreteSaddleMatrix`. -/
def concreteSaddleMatrixInv : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => -1
    | 1, 0 => -1
    | 1, 1 => 2

theorem concreteSaddleMatrix_det : concreteSaddleMatrix.det = 1 := by
  rw [Matrix.det_fin_two]
  norm_num [concreteSaddleMatrix, Matrix.of_apply]

theorem isUnit_concreteSaddleMatrix_det : IsUnit concreteSaddleMatrix.det := by
  rw [concreteSaddleMatrix_det]
  exact isUnit_one

theorem concreteSaddleMatrix_det_mem_slitPlane :
    concreteSaddleMatrix.det ∈ Complex.slitPlane := by
  rw [concreteSaddleMatrix_det]
  exact Complex.one_mem_slitPlane

theorem concreteSaddleMatrix_inv : concreteSaddleMatrix⁻¹ = concreteSaddleMatrixInv := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, concreteSaddleMatrix, concreteSaddleMatrixInv,
      Matrix.of_apply] <;>
    norm_num

/-- Non-vacuity witness: `concreteSaddleMatrix` solves both the componentwise and matrix
saddle-point equations for distinct parameters `z = ![1, -1]` and `u = ![1, -1]`. -/
theorem concreteSaddle2x2_isSaddlePoint :
    IsOffDiagSaddlePoint (![1, -1] : Fin 2 → ℂ) (![1, -1] : Fin 2 → ℂ) concreteSaddleMatrix ∧
      IsMatrixSaddlePoint (Matrix.diagonal (![1, -1] : Fin 2 → ℂ))
        (Matrix.diagonal (![1, -1] : Fin 2 → ℂ)) concreteSaddleMatrix := by
  have hoff :
      IsOffDiagSaddlePoint (![1, -1] : Fin 2 → ℂ) (![1, -1] : Fin 2 → ℂ) concreteSaddleMatrix := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [concreteSaddleMatrix_inv]
      simp [concreteSaddleMatrix, concreteSaddleMatrixInv, Matrix.of_apply]
    · rw [concreteSaddleMatrix_inv]
      simp [concreteSaddleMatrix, concreteSaddleMatrixInv, Matrix.of_apply]
      norm_num
    · exact absurd rfl hij
  have hu : Pairwise fun i j : Fin 2 ↦ (![1, -1] : Fin 2 → ℂ) i ≠ (![1, -1] : Fin 2 → ℂ) j := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · intro h
      norm_num at h
    · intro h
      norm_num at h
    · exact absurd rfl hij
  exact ⟨hoff, (isOffDiagSaddlePoint_iff_isMatrixSaddlePoint _ _ hu _).mp hoff⟩

end ConcreteWitness

end Papers.arxiv_2310_16721

end
