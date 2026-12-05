module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Cheng, Tudor C. Ionescu,
   "Time-Domain Moment Matching for Second-Order Systems [Extended Version]", arXiv:2305.01254
   (v3), https://arxiv.org/abs/2305.01254. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.Matrix.PencilPoleResidue.Basic
public import PaperLib.Optimization.Control.Controllability.Hautus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Preliminaries on First-Order Time-Domain Moment Matching and Second-Order Systems

This module formalizes the foundational spectral, Sylvester-equation, and moment-matching theory
for first-order linear time-invariant (LTI) systems (both SISO and MIMO right tangential
interpolation):

1. **Matrix spectrum and coprimality of characteristic polynomials**:
   `matrixSpectrum` and `realMatrixSpectrum`, equivalences with characteristic-polynomial roots and
   left/right eigenvectors, and equivalence between disjoint spectra and coprimality of
   characteristic polynomials (`isCoprime_charpoly_iff_disjoint_matrixSpectrum`,
   `isCoprime_charpoly_iff_disjoint_realMatrixSpectrum`).
2. **First-order LTI transfer functions, SISO moments, and resolvent derivatives**:
   `firstOrderSISOMoment` and `firstOrderComplexSISOMoment` via canonical `Matrix.pencilTransfer 1`,
   iterated derivatives of matrix resolvents `(s • 1 - A)⁻¹` and `Matrix.pencilTransfer 1`, and the
   exact closed-form resolvent-power identity
   `firstOrderSISOMoment A B C k s₁ = (C * ((s₁ • 1 - A)⁻¹) ^ (k + 1) * B) 0 0`.
3. **First-order Sylvester equations, full-rank solution property, and moment matching**:
   unique solvability of `A * P + B * L = P * S` under disjoint spectra, the de Souza–Bhattacharyya
   full-column-rank theorem (`mulVec_injective_of_sylvester_siso`,
   `rank_eq_card_of_sylvester_siso`), the one-to-one correspondence between moments at `σ(S)` and
   `C * P` (`firstOrderMomentsEqAtSpectrum_iff_mul_eq`), the reduced-order moment-matching
   characterization (`firstOrderMomentsEqAtSpectrum_reduced_iff`), invertibility of `P`, the
   parameterized reduced family `Σ_G` (`F = S - G * L, H = C * P`), and MIMO right tangential
   interpolation (`col_mul_eq_pencilTransfer_mulVec`,
   `pencilTransfer_redMod_mulVec_col`).

## Main declarations

- `Papers.«arxiv-2305.01254».matrixSpectrum`, `Papers.«arxiv-2305.01254».realMatrixSpectrum`,
  `Papers.«arxiv-2305.01254».isCoprime_charpoly_iff_disjoint_matrixSpectrum`,
  `Papers.«arxiv-2305.01254».isCoprime_charpoly_iff_disjoint_realMatrixSpectrum`.
- `Papers.«arxiv-2305.01254».iteratedDeriv_pencilTransfer_one_apply`,
  `Papers.«arxiv-2305.01254».firstOrderSISOMoment`,
  `Papers.«arxiv-2305.01254».firstOrderSISOMoment_eq_resolvent_pow`.
- `Papers.«arxiv-2305.01254».existsUnique_firstOrderSylvester_complex`,
  `Papers.«arxiv-2305.01254».existsUnique_firstOrderSylvester_real`,
  `Papers.«arxiv-2305.01254».mulVec_injective_of_sylvester_siso`,
  `Papers.«arxiv-2305.01254».rank_eq_card_of_sylvester_siso`.
- `Papers.«arxiv-2305.01254».FirstOrderMomentsEqAtSpectrum`,
  `Papers.«arxiv-2305.01254».firstOrderMomentsEqAtSpectrum_iff_mul_eq`,
  `Papers.«arxiv-2305.01254».firstOrderMomentsEqAtSpectrum_reduced_iff`,
  `Papers.«arxiv-2305.01254».isUnit_sylvester_of_controllable`,
  `Papers.«arxiv-2305.01254».firstOrderMomentsEqAtSpectrum_redMod`,
  `Papers.«arxiv-2305.01254».col_mul_eq_pencilTransfer_mulVec`,
  `Papers.«arxiv-2305.01254».pencilTransfer_redMod_mulVec_col`.

## Source correspondence

Corresponds to `main_V05arXiv_ExtendedVersion.tex`
(`arXiv:2305.01254v3`), Section II: Eqs. (3)–(8), Definition 1, de Souza–Bhattacharyya rank
property, Proposition 1, Proposition 2, and the reduced family (7)–(8) (together with MIMO right
tangential interpolation).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_01254

open Polynomial
open scoped Matrix ContDiff Topology

/-! ### 1. Matrix Spectrum and Characteristic-Polynomial Coprimality -/

section MatrixSpectrum

variable {n ν : Type*} [Fintype n] [DecidableEq n] [Fintype ν] [DecidableEq ν]

/-- The eigenvalue spectrum `σ(S) = {s ∈ ℂ | det(s I - S) = 0}` of a complex square matrix `S`. -/
def matrixSpectrum (S : Matrix ν ν ℂ) : Set ℂ :=
  {s : ℂ | (s • (1 : Matrix ν ν ℂ) - S).det = 0}

/-- Definitional unfolding of `matrixSpectrum`. -/
theorem matrixSpectrum_def (S : Matrix ν ν ℂ) :
    matrixSpectrum S = {s : ℂ | (s • (1 : Matrix ν ν ℂ) - S).det = 0} := by rfl

/-- Membership in `matrixSpectrum S` holds iff `det(s • 1 - S) = 0`. -/
@[simp, grind =]
theorem mem_matrixSpectrum_iff {S : Matrix ν ν ℂ} {s : ℂ} :
    s ∈ matrixSpectrum S ↔ (s • (1 : Matrix ν ν ℂ) - S).det = 0 := by rfl

/-- A complex scalar `s` avoids `matrixSpectrum S` iff `s • 1 - S` is invertible. -/
theorem notMem_matrixSpectrum_iff_isUnit {S : Matrix ν ν ℂ} {s : ℂ} :
    s ∉ matrixSpectrum S ↔ IsUnit (s • (1 : Matrix ν ν ℂ) - S) := by
  rw [mem_matrixSpectrum_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Membership in `matrixSpectrum S` is equivalent to `s` being a root of `S.charpoly`. -/
theorem mem_matrixSpectrum_iff_isRoot_charpoly {S : Matrix ν ν ℂ} {s : ℂ} :
    s ∈ matrixSpectrum S ↔ S.charpoly.IsRoot s := by
  rw [mem_matrixSpectrum_iff, Polynomial.IsRoot.def, Matrix.eval_charpoly]
  have h : Matrix.scalar ν s = s • (1 : Matrix ν ν ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [h]

/-- Membership in `matrixSpectrum S` is equivalent to existence of a nonzero right eigenvector
`v : ν → ℂ` with `S *ᵥ v = s • v`. -/
theorem mem_matrixSpectrum_iff_exists_mulVec {S : Matrix ν ν ℂ} {s : ℂ} :
    s ∈ matrixSpectrum S ↔ ∃ v : ν → ℂ, v ≠ 0 ∧ S *ᵥ v = s • v := by
  rw [mem_matrixSpectrum_iff, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

/-- Membership in `matrixSpectrum S` is equivalent to existence of a nonzero left eigenvector
`w : ν → ℂ` with `w ᵥ* S = s • w`. -/
theorem mem_matrixSpectrum_iff_exists_vecMul {S : Matrix ν ν ℂ} {s : ℂ} :
    s ∈ matrixSpectrum S ↔ ∃ w : ν → ℂ, w ≠ 0 ∧ w ᵥ* S = s • w := by
  rw [mem_matrixSpectrum_iff, ← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_transpose,
    sub_eq_zero, eq_comm]

/-- Spectrum of `Sᵀ` coincides with `matrixSpectrum S`. -/
@[simp, grind =]
theorem matrixSpectrum_transpose (S : Matrix ν ν ℂ) :
    matrixSpectrum Sᵀ = matrixSpectrum S := by
  ext s
  have h : (s • (1 : Matrix ν ν ℂ) - S)ᵀ = s • (1 : Matrix ν ν ℂ) - Sᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
  rw [mem_matrixSpectrum_iff, mem_matrixSpectrum_iff, ← h, Matrix.det_transpose]

/-- Spectrum of a diagonal complex matrix `Matrix.diagonal d` is `Set.range d`. -/
@[simp, grind =]
theorem matrixSpectrum_diagonal (d : ν → ℂ) :
    matrixSpectrum (Matrix.diagonal d) = Set.range d := by
  ext s
  have h : s • (1 : Matrix ν ν ℂ) - Matrix.diagonal d = Matrix.diagonal (fun i ↦ s - d i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [mem_matrixSpectrum_iff, h, Matrix.det_diagonal, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

/-- Complex eigenvalue spectrum of a real square matrix `S : Matrix ν ν ℝ`, defined via entrywise
complexification `S.map Complex.ofReal`. -/
def realMatrixSpectrum (S : Matrix ν ν ℝ) : Set ℂ :=
  matrixSpectrum (S.map Complex.ofReal)

/-- Definitional unfolding of `realMatrixSpectrum`. -/
theorem realMatrixSpectrum_def (S : Matrix ν ν ℝ) :
    realMatrixSpectrum S = matrixSpectrum (S.map Complex.ofReal) := by rfl

/-- Membership in `realMatrixSpectrum S` holds iff `s ∈ matrixSpectrum (S.map Complex.ofReal)`. -/
@[simp, grind =]
theorem mem_realMatrixSpectrum_iff {S : Matrix ν ν ℝ} {s : ℂ} :
    s ∈ realMatrixSpectrum S ↔ s ∈ matrixSpectrum (S.map Complex.ofReal) := by rfl

/-- Membership in `realMatrixSpectrum S` is equivalent to `Polynomial.aeval s S.charpoly = 0`. -/
theorem mem_realMatrixSpectrum_iff_aeval_charpoly {S : Matrix ν ν ℝ} {s : ℂ} :
    s ∈ realMatrixSpectrum S ↔ Polynomial.aeval s S.charpoly = 0 := by
  rw [mem_realMatrixSpectrum_iff, mem_matrixSpectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def]
  have hmap : S.map Complex.ofReal = S.map (algebraMap ℝ ℂ) := rfl
  rw [hmap, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]

/-- For a real scalar `r : ℝ`, `(r : ℂ) ∉ realMatrixSpectrum S` iff `r • 1 - S` is invertible over
`ℝ`. -/
theorem ofReal_notMem_realMatrixSpectrum_iff_isUnit {S : Matrix ν ν ℝ} {r : ℝ} :
    (r : ℂ) ∉ realMatrixSpectrum S ↔ IsUnit (r • (1 : Matrix ν ν ℝ) - S) := by
  rw [mem_realMatrixSpectrum_iff, notMem_matrixSpectrum_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  have hmap : (r : ℂ) • (1 : Matrix ν ν ℂ) - S.map Complex.ofReal =
      Complex.ofRealHom.mapMatrix (r • (1 : Matrix ν ν ℝ) - S) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hmap, ← RingHom.map_det, isUnit_iff_ne_zero, isUnit_iff_ne_zero]; simp

private lemma isCoprime_of_no_common_complex_root {p q : ℂ[X]} (hp0 : p ≠ 0)
    (hnoroot : ∀ z : ℂ, p.eval z = 0 → q.eval z = 0 → False) :
    IsCoprime p q := by
  classical
  let g := EuclideanDomain.gcd p q
  have hg0 : g ≠ 0 := fun h0 ↦ hp0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hgu : IsUnit g := by
    by_contra hnu
    obtain ⟨z, hz⟩ := Complex.exists_root (Polynomial.degree_pos_of_ne_zero_of_nonunit hg0 hnu)
    exact hnoroot z
      (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left _ _) hz)
      (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right _ _) hz)
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hgu
  refine ⟨w * EuclideanDomain.gcdA p q, w * EuclideanDomain.gcdB p q, ?_⟩
  calc
    w * EuclideanDomain.gcdA p q * p + w * EuclideanDomain.gcdB p q * q
        = w * (p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q) := by ring
    _ = w * g := by rw [← EuclideanDomain.gcd_eq_gcd_ab p q]
    _ = 1 := by rw [mul_comm, hw]

/-- Two complex square matrices `A` and `S` have coprime characteristic polynomials in `ℂ[X]` if
and only if their eigenvalue spectra are disjoint. -/
theorem isCoprime_charpoly_iff_disjoint_matrixSpectrum (A : Matrix n n ℂ) (S : Matrix ν ν ℂ) :
    IsCoprime A.charpoly S.charpoly ↔ Disjoint (matrixSpectrum A) (matrixSpectrum S) := by
  rw [Set.disjoint_left]
  refine ⟨fun ⟨u, v, huv⟩ s hsA hsS ↦ ?_, fun hdisj ↦
    isCoprime_of_no_common_complex_root A.charpoly_monic.ne_zero fun s hsA hsS ↦
      hdisj (mem_matrixSpectrum_iff_isRoot_charpoly.mpr hsA)
        (mem_matrixSpectrum_iff_isRoot_charpoly.mpr hsS)⟩
  rw [mem_matrixSpectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def] at hsA hsS
  have heval := congrArg (Polynomial.eval s) huv
  simp [hsA, hsS] at heval

/-- Two real square matrices `A` and `S` have coprime characteristic polynomials in `ℝ[X]` if and
only if their complexified spectra `realMatrixSpectrum A` and `realMatrixSpectrum S` are disjoint.
-/
theorem isCoprime_charpoly_iff_disjoint_realMatrixSpectrum (A : Matrix n n ℝ) (S : Matrix ν ν ℝ) :
    IsCoprime A.charpoly S.charpoly ↔ Disjoint (realMatrixSpectrum A) (realMatrixSpectrum S) := by
  rw [realMatrixSpectrum_def, realMatrixSpectrum_def,
    ← isCoprime_charpoly_iff_disjoint_matrixSpectrum]
  have hA : (A.map Complex.ofReal).charpoly = A.charpoly.map (algebraMap ℝ ℂ) :=
    Matrix.charpoly_map A (algebraMap ℝ ℂ)
  have hS : (S.map Complex.ofReal).charpoly = S.charpoly.map (algebraMap ℝ ℂ) :=
    Matrix.charpoly_map S (algebraMap ℝ ℂ)
  rw [hA, hS, Polynomial.isCoprime_map]

end MatrixSpectrum

/-! ### 2. First-Order LTI Systems, Transfer Functions, and Moments -/

section FirstOrderTransfer

section ResolventDerivatives

private lemma hasDerivAt_resolvent_pow_frobenius {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] (A : Matrix n n 𝕜) {s : 𝕜} (hs : IsUnit (s • (1 : Matrix n n 𝕜) - A)) (m : ℕ) :
    open scoped Matrix.Norms.Frobenius in
    HasDerivAt (fun z : 𝕜 ↦ ((z • (1 : Matrix n n 𝕜) - A)⁻¹) ^ (m + 1))
      (-((m + 1 : ℕ) : 𝕜) • ((s • (1 : Matrix n n 𝕜) - A)⁻¹) ^ (m + 2)) s := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨u, hu⟩ := hs
  open scoped Matrix.Norms.Frobenius in
  have hlin : HasDerivAt (fun z : 𝕜 ↦ z • (1 : Matrix n n 𝕜) - A) 1 s := by
    have h1 := ((hasDerivAt_id s).smul_const (1 : Matrix n n 𝕜)).sub_const A
    rwa [one_smul] at h1
  open scoped Matrix.Norms.Frobenius in
  have hinv1 : HasDerivAt (fun z : 𝕜 ↦ (z • (1 : Matrix n n 𝕜) - A)⁻¹)
      (-(((s • (1 : Matrix n n 𝕜) - A)⁻¹) ^ 2)) s := by
    have hcomp := (hasFDerivAt_ringInverse (𝕜 := 𝕜) u).comp_hasDerivAt_of_eq s hlin hu
    have hfun : (Ring.inverse ∘ fun z : 𝕜 ↦ z • (1 : Matrix n n 𝕜) - A) =
        fun z : 𝕜 ↦ (z • (1 : Matrix n n 𝕜) - A)⁻¹ := by
      ext z i j; change Ring.inverse (z • (1 : Matrix n n 𝕜) - A) i j = _
      rw [← Matrix.nonsing_inv_eq_ringInverse]
    have hder : (-(ContinuousLinearMap.mulLeftRight 𝕜 (Matrix n n 𝕜) (↑u⁻¹) (↑u⁻¹))) 1 =
        -(((s • (1 : Matrix n n 𝕜) - A)⁻¹) ^ 2) := by
      rw [neg_apply, ContinuousLinearMap.mulLeftRight_apply, Matrix.mul_one, ← sq]
      have huinv : ((u⁻¹ : (Matrix n n 𝕜)ˣ) : Matrix n n 𝕜) = (s • (1 : Matrix n n 𝕜) - A)⁻¹ := by
        rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
      rw [huinv]
    rw [hfun] at hcomp; exact hcomp.congr_deriv hder
  open scoped Matrix.Norms.Frobenius in
  induction m with
  | zero => simpa only [Nat.zero_add, Nat.cast_one, neg_one_smul, pow_one] using hinv1
  | succ m ih =>
    refine ((ih.mul hinv1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ (pow_succ _ (m + 1)).symm)).congr_deriv ?_
    let R := (s • (1 : Matrix n n 𝕜) - A)⁻¹
    change (-(((m + 1 : ℕ) : 𝕜)) • R ^ (m + 2)) * R + R ^ (m + 1) * (-(R ^ 2)) =
      (-(((m + 1 + 1 : ℕ) : 𝕜)) • R ^ (m + 3))
    rw [Matrix.smul_mul, (pow_succ R (m + 2)).symm, Matrix.mul_neg, ← pow_add,
      ← neg_one_smul 𝕜 (R ^ (m + 3)), ← add_smul]
    congr 1; push_cast; ring

private lemma isOpen_isUnit_resolvent {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (A : Matrix n n 𝕜) :
    IsOpen {z : 𝕜 | IsUnit (z • (1 : Matrix n n 𝕜) - A)} := by
  have hcont : Continuous (fun z : 𝕜 ↦ (z • (1 : Matrix n n 𝕜) - A).det) := by fun_prop
  have heq : {z : 𝕜 | IsUnit (z • (1 : Matrix n n 𝕜) - A)} =
      (fun z : 𝕜 ↦ (z • (1 : Matrix n n 𝕜) - A).det) ⁻¹' {0}ᶜ := by
    ext z; simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [heq]; exact isOpen_compl_singleton.preimage hcont

/-- Entrywise `k`-th iterated derivative of the matrix resolvent `z ↦ (z • 1 - A)⁻¹ i j` at any
regular point `s` (`IsUnit (s • 1 - A)`), over `ℝ` or `ℂ`. -/
theorem iteratedDeriv_resolvent_apply {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (A : Matrix n n 𝕜) (k : ℕ) {s : 𝕜} (hs : IsUnit (s • (1 : Matrix n n 𝕜) - A)) (i j : n) :
    iteratedDeriv k (fun z : 𝕜 ↦ (z • (1 : Matrix n n 𝕜) - A)⁻¹ i j) s =
      ((-1 : 𝕜) ^ k * (k.factorial : 𝕜)) * (((s • (1 : Matrix n n 𝕜) - A)⁻¹) ^ (k + 1)) i j := by
  open scoped Matrix.Norms.Frobenius in
  let ev : Matrix n n 𝕜 →L[𝕜] 𝕜 :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 (fun M ↦ by
        change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul]
        exact Matrix.norm_apply_le_frobenius_norm M i j)
  open scoped Matrix.Norms.Frobenius in
  have hpow_deriv : ∀ (m : ℕ) {z : 𝕜}, IsUnit (z • (1 : Matrix n n 𝕜) - A) →
      HasDerivAt (fun w : 𝕜 ↦ ((w • (1 : Matrix n n 𝕜) - A)⁻¹ ^ (m + 1)) i j)
        ((-((m + 1 : ℕ) : 𝕜)) * (((z • (1 : Matrix n n 𝕜) - A)⁻¹) ^ (m + 2)) i j) z :=
    fun m z hz ↦ ev.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_resolvent_pow_frobenius A hz m)
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : (iteratedDeriv k fun z : 𝕜 ↦ (z • (1 : Matrix n n 𝕜) - A)⁻¹ i j) =ᶠ[𝓝 s]
        fun z : 𝕜 ↦ ((-1 : 𝕜) ^ k * (k.factorial : 𝕜)) *
          (((z • (1 : Matrix n n 𝕜) - A)⁻¹) ^ (k + 1)) i j :=
      Filter.eventually_of_mem ((isOpen_isUnit_resolvent A).mem_nhds hs) fun z hz ↦ ih hz
    have hd := ((hpow_deriv k hs).const_mul
      ((-1 : 𝕜) ^ k * (k.factorial : 𝕜))).congr_of_eventuallyEq hev
    rw [hd.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ]; ring

/-- Entrywise smoothness (`ContDiffAt 𝕜 ⊤`) of the matrix resolvent `z ↦ (z • 1 - A)⁻¹ i j` at any
regular point `s`. -/
theorem contDiffAt_resolvent_apply {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    (A : Matrix n n 𝕜) {s : 𝕜} (hs : IsUnit (s • (1 : Matrix n n 𝕜) - A)) (i j : n) :
    ContDiffAt 𝕜 ⊤ (fun z : 𝕜 ↦ (z • (1 : Matrix n n 𝕜) - A)⁻¹ i j) s := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨u, hu⟩ := hs
  open scoped Matrix.Norms.Frobenius in
  have hlin : ContDiffAt 𝕜 ⊤ (fun z : 𝕜 ↦ z • (1 : Matrix n n 𝕜) - A) s :=
    (contDiffAt_id.smul contDiffAt_const).sub contDiffAt_const
  open scoped Matrix.Norms.Frobenius in
  have hinv : ContDiffAt 𝕜 ⊤ Ring.inverse (s • (1 : Matrix n n 𝕜) - A) := by
    rw [← hu]; exact contDiffAt_ringInverse 𝕜 u
  open scoped Matrix.Norms.Frobenius in
  let ev : Matrix n n 𝕜 →L[𝕜] 𝕜 :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 (fun M ↦ by
        change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul]
        exact Matrix.norm_apply_le_frobenius_norm M i j)
  open scoped Matrix.Norms.Frobenius in
  refine (ev.contDiff.contDiffAt.comp s (hinv.comp s hlin)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ ?_)
  change (z • (1 : Matrix n n 𝕜) - A)⁻¹ i j = Ring.inverse (z • (1 : Matrix n n 𝕜) - A) i j
  rw [← Matrix.nonsing_inv_eq_ringInverse]

/-- Exact `k`-th iterated derivative of `Matrix.pencilTransfer 1 A B C` entrywise at a regular
point `s`. -/
theorem iteratedDeriv_pencilTransfer_one_apply {n p q 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] (A : Matrix n n 𝕜) (B : Matrix n p 𝕜) (C : Matrix q n 𝕜)
    (k : ℕ) {s : 𝕜} (hs : IsUnit (s • (1 : Matrix n n 𝕜) - A)) (r : q) (c : p) :
    iteratedDeriv k (fun z : 𝕜 ↦ Matrix.pencilTransfer 1 A B C z r c) s =
      ((-1 : 𝕜) ^ k * (k.factorial : 𝕜)) *
        (C * ((s • (1 : Matrix n n 𝕜) - A)⁻¹) ^ (k + 1) * B) r c := by
  have hexp : (fun z : 𝕜 ↦ Matrix.pencilTransfer 1 A B C z r c) =
      fun z : 𝕜 ↦ ∑ i : n, ∑ j : n, C r i * ((z • (1 : Matrix n n 𝕜) - A)⁻¹ i j * B j c) := by
    ext z; simp only [Matrix.pencilTransfer_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp]
  have hcd_inner : ∀ i j : n, ContDiffAt 𝕜 k
      (fun z : 𝕜 ↦ C r i * ((z • (1 : Matrix n n 𝕜) - A)⁻¹ i j * B j c)) s := fun i j ↦
    contDiffAt_const.mul
      (((contDiffAt_resolvent_apply A hs i j).of_le le_top).mul contDiffAt_const)
  rw [iteratedDeriv_fun_sum fun i _ ↦ ContDiffAt.sum fun j _ ↦ hcd_inner i j]
  have hsum : (∑ i : n, iteratedDeriv k
      (fun z : 𝕜 ↦ ∑ j : n, C r i * ((z • (1 : Matrix n n 𝕜) - A)⁻¹ i j * B j c)) s) =
      ((-1 : 𝕜) ^ k * (k.factorial : 𝕜)) *
        ∑ i : n, ∑ j : n, C r i * ((((s • (1 : Matrix n n 𝕜) - A)⁻¹) ^ (k + 1)) i j * B j c) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, iteratedDeriv_fun_sum fun j _ ↦ hcd_inner i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_mul_const_field,
      iteratedDeriv_resolvent_apply A k hs i j]; ring
  rw [hsum]; congr 1
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

end ResolventDerivatives

section SISOMoment

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The `k`-th moment of a real SISO first-order LTI system `(A, B, C)` at `s₁ ∈ ℝ`:
`η_k(s₁) = ((-1)^k / k!) * (d^k / ds^k K(s))|_{s = s₁}` (`\label{def_moment}`). -/
noncomputable def firstOrderSISOMoment (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ)
    (C : Matrix (Fin 1) n ℝ) (k : ℕ) (s₁ : ℝ) : ℝ :=
  ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
    iteratedDeriv k (fun s : ℝ ↦ Matrix.pencilTransfer 1 A B C s 0 0) s₁

/-- Definitional unfolding of `firstOrderSISOMoment`. -/
theorem firstOrderSISOMoment_def (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ)
    (C : Matrix (Fin 1) n ℝ) (k : ℕ) (s₁ : ℝ) :
    firstOrderSISOMoment A B C k s₁ =
      ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        iteratedDeriv k (fun s : ℝ ↦ Matrix.pencilTransfer 1 A B C s 0 0) s₁ := by rfl

/-- The `0`-moment of a first-order SISO system at `s₁` equals
`Matrix.pencilTransfer 1 A B C s₁ 0 0`. -/
@[simp, grind =]
theorem firstOrderSISOMoment_zero (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ)
    (C : Matrix (Fin 1) n ℝ) (s₁ : ℝ) :
    firstOrderSISOMoment A B C 0 s₁ = Matrix.pencilTransfer 1 A B C s₁ 0 0 := by
  simp [firstOrderSISOMoment_def]

/-- Closed-form resolvent-power formula for `firstOrderSISOMoment`: at any non-pole `s₁ : ℝ` with
`IsUnit (s₁ • 1 - A)`, the `k`-moment equals `(C * ((s₁ • 1 - A)⁻¹) ^ (k + 1) * B) 0 0`. -/
theorem firstOrderSISOMoment_eq_resolvent_pow (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ)
    (C : Matrix (Fin 1) n ℝ) (k : ℕ) {s₁ : ℝ} (hs₁ : IsUnit (s₁ • (1 : Matrix n n ℝ) - A)) :
    firstOrderSISOMoment A B C k s₁ =
      (C * ((s₁ • (1 : Matrix n n ℝ) - A)⁻¹) ^ (k + 1) * B) 0 0 := by
  rw [firstOrderSISOMoment_def, iteratedDeriv_pencilTransfer_one_apply A B C k hs₁ 0 0]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; simp
  calc
    ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
        (((-1 : ℝ) ^ k * (k.factorial : ℝ)) *
          (C * ((s₁ • (1 : Matrix n n ℝ) - A)⁻¹) ^ (k + 1) * B) 0 0)
        = (((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((k.factorial : ℝ) / (k.factorial : ℝ))) *
            (C * ((s₁ • (1 : Matrix n n ℝ) - A)⁻¹) ^ (k + 1) * B) 0 0 := by ring
    _ = (C * ((s₁ • (1 : Matrix n n ℝ) - A)⁻¹) ^ (k + 1) * B) 0 0 := by
          rw [hsign, div_self hfac, one_mul, one_mul]

/-- The `k`-th moment of a complexified SISO first-order LTI system `(A, B, C)` at `s₁ ∈ ℂ`:
`η_k(s₁) = ((-1)^k / k!) * (d^k / ds^k K(s))|_{s = s₁}`. -/
noncomputable def firstOrderComplexSISOMoment (A : Matrix n n ℂ) (B : Matrix n (Fin 1) ℂ)
    (C : Matrix (Fin 1) n ℂ) (k : ℕ) (s₁ : ℂ) : ℂ :=
  ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
    iteratedDeriv k (fun s : ℂ ↦ Matrix.pencilTransfer 1 A B C s 0 0) s₁

/-- Definitional unfolding of `firstOrderComplexSISOMoment`. -/
theorem firstOrderComplexSISOMoment_def (A : Matrix n n ℂ) (B : Matrix n (Fin 1) ℂ)
    (C : Matrix (Fin 1) n ℂ) (k : ℕ) (s₁ : ℂ) :
    firstOrderComplexSISOMoment A B C k s₁ =
      ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
        iteratedDeriv k (fun s : ℂ ↦ Matrix.pencilTransfer 1 A B C s 0 0) s₁ := by rfl

/-- Closed-form resolvent-power formula for `firstOrderComplexSISOMoment` at any non-pole `s₁ ∈ ℂ`.
-/
theorem firstOrderComplexSISOMoment_eq_resolvent_pow (A : Matrix n n ℂ) (B : Matrix n (Fin 1) ℂ)
    (C : Matrix (Fin 1) n ℂ) (k : ℕ) {s₁ : ℂ} (hs₁ : IsUnit (s₁ • (1 : Matrix n n ℂ) - A)) :
    firstOrderComplexSISOMoment A B C k s₁ =
      (C * ((s₁ • (1 : Matrix n n ℂ) - A)⁻¹) ^ (k + 1) * B) 0 0 := by
  rw [firstOrderComplexSISOMoment_def, iteratedDeriv_pencilTransfer_one_apply A B C k hs₁ 0 0]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_pow]; simp
  calc
    ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
        (((-1 : ℂ) ^ k * (k.factorial : ℂ)) *
          (C * ((s₁ • (1 : Matrix n n ℂ) - A)⁻¹) ^ (k + 1) * B) 0 0)
        = (((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((k.factorial : ℂ) / (k.factorial : ℂ))) *
            (C * ((s₁ • (1 : Matrix n n ℂ) - A)⁻¹) ^ (k + 1) * B) 0 0 := by ring
    _ = (C * ((s₁ • (1 : Matrix n n ℂ) - A)⁻¹) ^ (k + 1) * B) 0 0 := by
          rw [hsign, div_self hfac, one_mul, one_mul]

private lemma map_mul_fieldHom {p q r K L : Type*} [Fintype q] [Field K] [Field L]
    (f : K →+* L) (M₁ : Matrix p q K) (M₂ : Matrix q r K) :
    (M₁ * M₂).map f = M₁.map f * M₂.map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma map_nonsing_inv_fieldHom {p K L : Type*} [Fintype p] [DecidableEq p]
    [Field K] [Field L] (f : K →+* L) (M : Matrix p p K) :
    M⁻¹.map f = (M.map f)⁻¹ := by
  by_cases hM : IsUnit M.det
  · refine (Matrix.inv_eq_right_inv ?_).symm
    calc
      M.map f * M⁻¹.map f = (M * M⁻¹).map f := (map_mul_fieldHom f M M⁻¹).symm
      _ = (1 : Matrix p p K).map f := by rw [Matrix.mul_nonsing_inv M hM]
      _ = 1 := by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · have hM' : ¬ IsUnit (M.map f).det := by
      have hdet : (M.map f).det = f M.det := (RingHom.map_det f M).symm
      rw [hdet]; intro hu
      exact hM (isUnit_iff_ne_zero.2 fun hz ↦ (isUnit_iff_ne_zero.1 hu) (by rw [hz, map_zero]))
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hM, Matrix.nonsing_inv_apply_not_isUnit _ hM']
    ext i j; simp

/-- Real-to-complex compatibility of SISO moments at real non-poles `s₁ ∈ ℝ`: complexifying
`(A, B, C)` preserves all moments. -/
theorem ofReal_firstOrderSISOMoment_eq (A : Matrix n n ℝ) (B : Matrix n (Fin 1) ℝ)
    (C : Matrix (Fin 1) n ℝ) (k : ℕ) {s₁ : ℝ} (hs₁ : IsUnit (s₁ • (1 : Matrix n n ℝ) - A)) :
    (firstOrderSISOMoment A B C k s₁ : ℂ) =
      firstOrderComplexSISOMoment (A.map Complex.ofReal) (B.map Complex.ofReal)
        (C.map Complex.ofReal) k (s₁ : ℂ) := by
  have hs₁C : IsUnit ((s₁ : ℂ) • (1 : Matrix n n ℂ) - A.map Complex.ofReal) := by
    rw [← notMem_matrixSpectrum_iff_isUnit, ← mem_realMatrixSpectrum_iff]
    exact ofReal_notMem_realMatrixSpectrum_iff_isUnit.mpr hs₁
  rw [firstOrderSISOMoment_eq_resolvent_pow A B C k hs₁,
    firstOrderComplexSISOMoment_eq_resolvent_pow _ _ _ k hs₁C]
  have hsub : (s₁ : ℂ) • (1 : Matrix n n ℂ) - A.map Complex.ofReal =
      (s₁ • (1 : Matrix n n ℝ) - A).map Complex.ofRealHom := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hpow : (((s₁ : ℂ) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹) ^ (k + 1) =
      (((s₁ • (1 : Matrix n n ℝ) - A)⁻¹) ^ (k + 1)).map Complex.ofRealHom := by
    rw [hsub, ← map_nonsing_inv_fieldHom]
    exact (map_pow Complex.ofRealHom.mapMatrix _ (k + 1)).symm
  have hC : C.map Complex.ofReal = C.map Complex.ofRealHom := rfl
  have hB : B.map Complex.ofReal = B.map Complex.ofRealHom := rfl
  have hmul : C.map Complex.ofReal *
      (((s₁ : ℂ) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹) ^ (k + 1) *
      B.map Complex.ofReal =
      (C * ((s₁ • (1 : Matrix n n ℝ) - A)⁻¹) ^ (k + 1) * B).map Complex.ofRealHom := by
    rw [hpow, hC, hB, ← map_mul_fieldHom Complex.ofRealHom, ← map_mul_fieldHom Complex.ofRealHom]
  rw [hmul, Matrix.map_apply]; rfl

end SISOMoment

end FirstOrderTransfer

/-! ### 3. First-Order Sylvester Equation, Rank Property, Propositions 1–2, and MIMO Tangential
Interpolation -/

section FirstOrderMomentMatching

section SylvesterExistenceAndIdentity

/-- Unique solvability of the complex first-order Sylvester equation `A * P + B * L = P * S`
(`\eqref{eq_Sylvester_Pi}`) under disjoint spectra `Disjoint (matrixSpectrum A) (matrixSpectrum S)`.
-/
theorem existsUnique_firstOrderSylvester_complex {n p ν : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [Fintype ν] [DecidableEq ν]
    (A : Matrix n n ℂ) (B : Matrix n p ℂ) (S : Matrix ν ν ℂ) (L : Matrix p ν ℂ)
    (hdisj : Disjoint (matrixSpectrum A) (matrixSpectrum S)) :
    ∃! P : Matrix n ν ℂ, A * P + B * L = P * S := by
  have hcop := (isCoprime_charpoly_iff_disjoint_matrixSpectrum A S).mpr hdisj
  have hex := Matrix.existsUnique_sylvester_of_isCoprime_charpoly A S hcop (-(B * L))
  have heq : ∀ P : Matrix n ν ℂ, (A * P - P * S = -(B * L)) ↔ (A * P + B * L = P * S) := fun P ↦
    ⟨fun h ↦ by calc A * P + B * L = (A * P - P * S) + P * S + B * L := by abel
      _ = P * S := by rw [h]; abel,
     fun h ↦ by calc A * P - P * S = (A * P + B * L) - P * S - B * L := by abel
      _ = -(B * L) := by rw [h]; abel⟩
  simpa only [heq] using hex

/-- Unique solvability of the real first-order Sylvester equation `A * P + B * L = P * S`
(`\eqref{eq_Sylvester_Pi}`) under disjoint complexified spectra
`Disjoint (realMatrixSpectrum A) (realMatrixSpectrum S)`. -/
theorem existsUnique_firstOrderSylvester_real {n p ν : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [Fintype ν] [DecidableEq ν]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (S : Matrix ν ν ℝ) (L : Matrix p ν ℝ)
    (hdisj : Disjoint (realMatrixSpectrum A) (realMatrixSpectrum S)) :
    ∃! P : Matrix n ν ℝ, A * P + B * L = P * S := by
  have hcop := (isCoprime_charpoly_iff_disjoint_realMatrixSpectrum A S).mpr hdisj
  have hex := Matrix.existsUnique_sylvester_of_isCoprime_charpoly A S hcop (-(B * L))
  have heq : ∀ P : Matrix n ν ℝ, (A * P - P * S = -(B * L)) ↔ (A * P + B * L = P * S) := fun P ↦
    ⟨fun h ↦ by calc A * P + B * L = (A * P - P * S) + P * S + B * L := by abel
      _ = P * S := by rw [h]; abel,
     fun h ↦ by calc A * P - P * S = (A * P + B * L) - P * S - B * L := by abel
      _ = -(B * L) := by rw [h]; abel⟩
  simpa only [heq] using hex

/-- Fundamental resolvent-splitting identity for a solution `P` of `A * P + B * L = P * S`:
for every scalar `s` where both `s • 1 - A` and `s • 1 - S` are units,
`Matrix.pencilTransfer 1 A B C s * L * (s • 1 - S)⁻¹ =
C * P * (s • 1 - S)⁻¹ - C * (s • 1 - A)⁻¹ * P`. -/
theorem pencilTransfer_one_mul_resolvent_eq {n p q ν 𝕜 : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [Fintype ν] [DecidableEq ν] [CommRing 𝕜]
    {A : Matrix n n 𝕜} {B : Matrix n p 𝕜} (C : Matrix q n 𝕜) {S : Matrix ν ν 𝕜}
    {L : Matrix p ν 𝕜} {P : Matrix n ν 𝕜} (hSylv : A * P + B * L = P * S) {s : 𝕜}
    (hA : IsUnit (s • (1 : Matrix n n 𝕜) - A)) (hS : IsUnit (s • (1 : Matrix ν ν 𝕜) - S)) :
    Matrix.pencilTransfer 1 A B C s * L * (s • (1 : Matrix ν ν 𝕜) - S)⁻¹ =
      C * P * (s • (1 : Matrix ν ν 𝕜) - S)⁻¹ - C * (s • (1 : Matrix n n 𝕜) - A)⁻¹ * P := by
  have hAdet := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hSdet := (Matrix.isUnit_iff_isUnit_det _).mp hS
  have hBL : B * L = (s • (1 : Matrix n n 𝕜) - A) * P - P * (s • (1 : Matrix ν ν 𝕜) - S) := by
    have h1 : (s • (1 : Matrix n n 𝕜) - A) * P - P * (s • (1 : Matrix ν ν 𝕜) - S) =
        P * S - A * P := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]; abel
    rw [h1, ← hSylv]; abel
  calc
    Matrix.pencilTransfer 1 A B C s * L * (s • (1 : Matrix ν ν 𝕜) - S)⁻¹
        = C * (s • (1 : Matrix n n 𝕜) - A)⁻¹ * (B * L) * (s • (1 : Matrix ν ν 𝕜) - S)⁻¹ := by
          simp only [Matrix.pencilTransfer_def, Matrix.mul_assoc]
    _ = C * ((s • (1 : Matrix n n 𝕜) - A)⁻¹ * (s • (1 : Matrix n n 𝕜) - A)) * P *
          (s • (1 : Matrix ν ν 𝕜) - S)⁻¹ -
        C * (s • (1 : Matrix n n 𝕜) - A)⁻¹ * P *
          ((s • (1 : Matrix ν ν 𝕜) - S) * (s • (1 : Matrix ν ν 𝕜) - S)⁻¹) := by
          rw [hBL]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = C * P * (s • (1 : Matrix ν ν 𝕜) - S)⁻¹ - C * (s • (1 : Matrix n n 𝕜) - A)⁻¹ * P := by
          rw [Matrix.nonsing_inv_mul _ hAdet, Matrix.mul_nonsing_inv _ hSdet,
            Matrix.mul_one, Matrix.mul_one]

private lemma resolvent_pow_mul_sylvester_telescope {n p ν K : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [Fintype ν] [DecidableEq ν] [Field K]
    {A : Matrix n n K} {B : Matrix n p K} {S : Matrix ν ν K} {L : Matrix p ν K}
    {P : Matrix n ν K} (hSylv : A * P + B * L = P * S) {s : K}
    (hA : IsUnit (s • (1 : Matrix n n K) - A)) (m : ℕ) :
    ((s • (1 : Matrix n n K) - A)⁻¹) ^ m * P * (s • (1 : Matrix ν ν K) - S) ^ m =
      P - ∑ k ∈ Finset.range m,
        ((s • (1 : Matrix n n K) - A)⁻¹) ^ (k + 1) * B * L *
          (s • (1 : Matrix ν ν K) - S) ^ k := by
  have hAdet := (Matrix.isUnit_iff_isUnit_det _).mp hA
  let RA := s • (1 : Matrix n n K) - A
  let RS := s • (1 : Matrix ν ν K) - S
  have hstep : RA⁻¹ * P * RS = P - RA⁻¹ * B * L := by
    have hBL : P * RS = RA * P - B * L := by
      have h1 : P * RS - (RA * P - B * L) = (A * P + B * L) - P * S := by
        dsimp [RA, RS]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one]; abel
      exact sub_eq_zero.mp (h1.trans (sub_eq_zero.mpr hSylv))
    calc
      RA⁻¹ * P * RS = RA⁻¹ * (RA * P - B * L) := by rw [Matrix.mul_assoc, hBL]
      _ = (RA⁻¹ * RA) * P - RA⁻¹ * B * L := by
            rw [Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = P - RA⁻¹ * B * L := by rw [Matrix.nonsing_inv_mul _ hAdet, Matrix.one_mul]
  change RA⁻¹ ^ m * P * RS ^ m = P - ∑ k ∈ Finset.range m, RA⁻¹ ^ (k + 1) * B * L * RS ^ k
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    calc
      RA⁻¹ ^ (m + 1) * P * RS ^ (m + 1)
          = RA⁻¹ ^ m * (RA⁻¹ * P * RS) * RS ^ m := by
            rw [pow_succ, pow_succ']; simp only [Matrix.mul_assoc]
      _ = RA⁻¹ ^ m * P * RS ^ m - RA⁻¹ ^ (m + 1) * B * L * RS ^ m := by
            rw [hstep, pow_succ]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = P - (∑ k ∈ Finset.range m, RA⁻¹ ^ (k + 1) * B * L * RS ^ k +
            RA⁻¹ ^ (m + 1) * B * L * RS ^ m) := by rw [ih, sub_sub]

end SylvesterExistenceAndIdentity

section DeSouzaBhattacharyya

private lemma aeval_mulVec_zero_of_single_input_controllable {n K : Type*}
    [Fintype n] [DecidableEq n] [Field K] {A : Matrix n n K} {B : Matrix n (Fin 1) K}
    (hctrl : Matrix.IsControllable A B) {p : K[X]} (hdeg : p.natDegree < Fintype.card n)
    (hp : (Polynomial.aeval A p) *ᵥ (fun i ↦ B i 0) = 0) :
    p = 0 := by
  by_contra hp0
  let b : n → K := fun i ↦ B i 0
  have hB : B = Matrix.replicateCol (Fin 1) b := by ext i j; fin_cases j; rfl
  have hrank :
      (Matrix.controllabilityVectorMatrix A b).rank = Fintype.card (Fin (Fintype.card n)) := by
    rw [Fintype.card_fin,
      ← Matrix.controllabilityRank_replicateCol_eq_rank_controllabilityVectorMatrix, ← hB]
    exact (Matrix.controllabilityRank_eq_card_iff_isControllable A B).mpr hctrl
  have hinj := (Matrix.rank_eq_card_iff_mulVec_injective _).mp hrank
  let coeffVec : Fin (Fintype.card n) → K := fun t ↦ p.coeff t.1
  have hsupp : p.support ⊆ Finset.range (Fintype.card n) := fun k hk ↦
    Finset.mem_range.mpr (lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp k hk) hdeg)
  have haeval : (Polynomial.aeval A p) *ᵥ b =
      Matrix.controllabilityVectorMatrix A b *ᵥ coeffVec := by
    have h1 : Polynomial.aeval A p =
        ∑ t : Fin (Fintype.card n), p.coeff t.1 • A ^ (t.1 : ℕ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      have h2 : (∑ k ∈ p.support, p.coeff k • A ^ k) =
          ∑ k ∈ Finset.range (Fintype.card n), p.coeff k • A ^ k :=
        Finset.sum_subset hsupp fun k _ hk ↦ by
          rw [Polynomial.notMem_support_iff.mp hk, zero_smul]
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ p.coeff k • A ^ k)] at h2
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h2
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul]
    ext i; rw [h1]
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, Matrix.controllabilityVectorMatrix_apply, coeffVec]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hzero_vec : coeffVec = 0 := hinj (by rw [← haeval, hp, Matrix.mulVec_zero])
  apply hp0; ext k
  by_cases hk : k < Fintype.card n
  · simpa [coeffVec] using congrFun hzero_vec ⟨k, hk⟩
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (not_lt.mp hk))

private lemma natDegree_adjugate_charmatrix_lt {ν K : Type*}
    [Fintype ν] [DecidableEq ν] [Field K] (S : Matrix ν ν K) (hν : 0 < Fintype.card ν)
    (j k : ν) :
    ((Matrix.charmatrix S).adjugate j k).natDegree < Fintype.card ν := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine lt_of_le_of_lt
    (Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ (n := Fintype.card ν - 1) ?_)
    (Nat.sub_lt hν Nat.one_pos)
  intro σ _
  have hsign : (Equiv.Perm.sign σ • ∏ i : ν,
      (Matrix.charmatrix S).updateRow k (Pi.single j 1) (σ i) i).natDegree =
      (∏ i : ν, (Matrix.charmatrix S).updateRow k (Pi.single j 1) (σ i) i).natDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs, one_smul]
    · rw [hs, Units.neg_smul, one_smul, Polynomial.natDegree_neg]
  rw [hsign]
  let i₀ : ν := σ.symm k
  refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
  have hle : ∀ i : ν, ((Matrix.charmatrix S).updateRow k (Pi.single j 1) (σ i) i).natDegree ≤
      if i = i₀ then 0 else 1 := by
    intro i
    split_ifs with hi
    · subst hi; rw [σ.apply_symm_apply k, Matrix.updateRow_self]
      by_cases hij : i₀ = j <;> simp [hij]
    · have hne : σ i ≠ k := fun h ↦ hi (σ.eq_symm_apply.mpr h)
      rw [Matrix.updateRow_ne hne]
      exact (Matrix.charmatrix_apply_natDegree_le (M := S) (σ i) i).trans (by split_ifs <;> omega)
  calc
    (∑ i : ν, ((Matrix.charmatrix S).updateRow k (Pi.single j 1) (σ i) i).natDegree)
        ≤ ∑ i : ν, if i = i₀ then 0 else 1 := Finset.sum_le_sum fun i _ ↦ hle i
    _ = Fintype.card ν - 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ite_eq_left rfl, zero_add,
            Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.ne_of_mem_erase hx),
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, smul_eq_mul, mul_one]

private lemma charmatrix_mulVec_coeff_succ {m K : Type*} [Fintype m] [DecidableEq m] [Field K]
    (M : Matrix m m K) (u : m → K[X]) (d : ℕ) (i : m) :
    ((Matrix.charmatrix M *ᵥ u) i).coeff (d + 1) =
      (u i).coeff d - (M *ᵥ fun j ↦ (u j).coeff (d + 1)) i := by
  change (∑ j : m, Matrix.charmatrix M i j * u j).coeff (d + 1) = _
  rw [Polynomial.finsetSum_coeff]
  have hsum : (∑ j : m, (Matrix.charmatrix M i j * u j).coeff (d + 1)) =
      ∑ j : m, ((if i = j then (X : K[X]) * u j else 0).coeff (d + 1) -
        (Polynomial.C (M i j) * u j).coeff (d + 1)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      by_cases hij : i = j <;> [subst hij; skip] <;> simp [*, sub_mul]
  rw [hsum, Finset.sum_sub_distrib,
    Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]
  simp [Polynomial.coeff_X_mul, Matrix.mulVec, dotProduct]

/-- **de Souza–Bhattacharyya full-rank theorem (SISO over any field)**: if `(A, B)` is a
controllable single-input pair (`B : Matrix n (Fin 1) K`), `(S, L)` is an observable single-output
pair (`L : Matrix (Fin 1) ν K`), `Fintype.card ν ≤ Fintype.card n`, and `P` solves
`A * P + B * L = P * S`, then `P.mulVec` is injective. -/
theorem mulVec_injective_of_sylvester_siso {n ν K : Type*}
    [Fintype n] [DecidableEq n] [Fintype ν] [DecidableEq ν] [Field K]
    {A : Matrix n n K} {B : Matrix n (Fin 1) K} {S : Matrix ν ν K} {L : Matrix (Fin 1) ν K}
    {P : Matrix n ν K} (hctrl : Matrix.IsControllable A B) (hobs : Matrix.IsObservable S L)
    (hcard : Fintype.card ν ≤ Fintype.card n) (hSylv : A * P + B * L = P * S) :
    Function.Injective P.mulVec := by
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have hPv : P *ᵥ v = 0 := hv
  rcases Nat.eq_zero_or_pos (Fintype.card ν) with hν0 | hνpos
  · have : IsEmpty ν := Fintype.card_eq_zero_iff.mp hν0
    ext j; exact IsEmpty.elim this j
  let Mpoly : Matrix ν ν K[X] := (Matrix.charmatrix S).adjugate
  let wPoly : ν → K[X] := Mpoly *ᵥ fun k ↦ Polynomial.C (v k)
  let p : K[X] := (L.map Polynomial.C *ᵥ wPoly) 0
  let qVec : n → K[X] := P.map Polynomial.C *ᵥ wPoly
  have hSw : Matrix.charmatrix S *ᵥ wPoly = fun k ↦ S.charpoly * Polynomial.C (v k) := by
    dsimp [wPoly, Mpoly]; rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate]
    ext k; simp [Matrix.charpoly, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hPSw : P.map Polynomial.C *ᵥ (Matrix.charmatrix S *ᵥ wPoly) = 0 := by
    rw [hSw]; ext i : 1
    have h0 : ∑ j : ν, P i j * v j = 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun hPv i
    change (∑ j : ν, Polynomial.C (P i j) * (S.charpoly * Polynomial.C (v j))) = 0
    calc
      (∑ j : ν, Polynomial.C (P i j) * (S.charpoly * Polynomial.C (v j)))
          = S.charpoly * ∑ j : ν, Polynomial.C (P i j * v j) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.C_mul]; ring
      _ = S.charpoly * Polynomial.C (∑ j : ν, P i j * v j) := by rw [map_sum]
      _ = 0 := by rw [h0, map_zero, mul_zero]
  have hPolySylv :
      Matrix.charmatrix A * P.map Polynomial.C - P.map Polynomial.C * Matrix.charmatrix S =
        (B * L).map Polynomial.C := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.map_apply]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.charmatrix, Matrix.scalar_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply]
    have h1 : (∑ k : n, (Matrix.diagonal (fun _ : n ↦ (X : K[X])) i k - Polynomial.C (A i k)) *
        Polynomial.C (P k j)) -
        (∑ k : ν, Polynomial.C (P i k) *
          (Matrix.diagonal (fun _ : ν ↦ (X : K[X])) k j - Polynomial.C (S k j))) =
        Polynomial.C ((P * S - A * P) i j) := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Matrix.diagonal_apply, ite_mul,
        zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, ← Polynomial.C_mul, ← map_sum]
      rw [Polynomial.X_mul_C]
      have hexp : Polynomial.C (P i j) * X - Polynomial.C (∑ x : n, A i x * P x j) -
          (Polynomial.C (P i j) * X - Polynomial.C (∑ x : ν, P i x * S x j)) =
          Polynomial.C (∑ x : ν, P i x * S x j) - Polynomial.C (∑ x : n, A i x * P x j) := by ring
      rw [hexp, ← map_sub]; rfl
    have hBL_eq : P * S - A * P = B * L := by rw [← hSylv]; abel
    rw [h1, hBL_eq, Matrix.mul_apply]
  have hAq : Matrix.charmatrix A *ᵥ qVec = fun i ↦ Polynomial.C (B i 0) * p := by
    have hsub := congrArg (· *ᵥ wPoly) hPolySylv
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPSw, sub_zero] at hsub
    dsimp [qVec]; rw [hsub]; ext i : 1
    have hBL_map : (B * L).map Polynomial.C = B.map Polynomial.C * L.map Polynomial.C :=
      Matrix.ext fun r c ↦ by simp [Matrix.mul_apply]
    rw [hBL_map, ← Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct, p]
  let b : n → K := fun i ↦ B i 0
  let coeffQ : ℕ → (n → K) := fun m i ↦ (qVec i).coeff m
  have hrec : ∀ m : ℕ, ∀ i : n,
      (qVec i).coeff m = (A *ᵥ coeffQ (m + 1)) i + p.coeff (m + 1) * b i := by
    intro m i
    have hi := congrArg (fun f : K[X] ↦ f.coeff (m + 1)) (congrFun hAq i)
    rw [charmatrix_mulVec_coeff_succ, Polynomial.coeff_C_mul, mul_comm (B i 0)] at hi
    calc
      (qVec i).coeff m = ((qVec i).coeff m - (A *ᵥ coeffQ (m + 1)) i) + (A *ᵥ coeffQ (m + 1)) i :=
        (sub_add_cancel _ _).symm
      _ = (A *ᵥ coeffQ (m + 1)) i + p.coeff (m + 1) * b i := by rw [hi, add_comm]
  have hrec0 : -(A *ᵥ coeffQ 0) = p.coeff 0 • b := by
    ext i
    have hi := congrArg (fun f : K[X] ↦ f.coeff 0) (congrFun hAq i)
    have hLHS : ((Matrix.charmatrix A *ᵥ qVec) i).coeff 0 = -(A *ᵥ coeffQ 0) i := by
      change (∑ j : n, Matrix.charmatrix A i j * qVec j).coeff 0 = _
      rw [Polynomial.finsetSum_coeff]
      have hsum : (∑ j : n, (Matrix.charmatrix A i j * qVec j).coeff 0) =
          ∑ j : n, -((Polynomial.C (A i j) * qVec j).coeff 0) :=
        Finset.sum_congr rfl fun j _ ↦ by
          by_cases hij : i = j <;> [subst hij; skip] <;> simp [*, sub_mul]
      rw [hsum, Finset.sum_neg_distrib]; simp [Matrix.mulVec, dotProduct, coeffQ]
    rwa [hLHS, Polynomial.coeff_C_mul, mul_comm] at hi
  have hw_deg_ge : ∀ m : ℕ, Fintype.card ν ≤ m → ∀ j : ν, (wPoly j).coeff m = 0 := by
    intro m hm j; change (∑ k : ν, Mpoly j k * Polynomial.C (v k)).coeff m = 0
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [mul_comm, Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_lt_of_le (natDegree_adjugate_charmatrix_lt S hνpos j k) hm), mul_zero]
  have hq_zero_ge : ∀ m : ℕ, Fintype.card ν ≤ m → coeffQ m = 0 := fun m hm ↦ funext fun i ↦ by
    change (∑ j : ν, Polynomial.C (P i j) * wPoly j).coeff m = 0; rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [Polynomial.coeff_C_mul, hw_deg_ge m hm j, mul_zero]
  have hp_deg_le : ∀ m : ℕ, Fintype.card ν ≤ m → p.coeff m = 0 := fun m hm ↦ by
    change (∑ j : ν, Polynomial.C (L 0 j) * wPoly j).coeff m = 0; rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [Polynomial.coeff_C_mul, hw_deg_ge m hm j, mul_zero]
  have htele : ∀ N : ℕ,
      -(A ^ (N + 1) *ᵥ coeffQ N) = ∑ k ∈ Finset.range (N + 1), p.coeff k • (A ^ k *ᵥ b) := by
    intro N; induction N with
    | zero => simpa using hrec0
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      have h1 : A ^ (N + 1) *ᵥ coeffQ N =
          A ^ (N + 2) *ᵥ coeffQ (N + 1) + p.coeff (N + 1) • (A ^ (N + 1) *ᵥ b) := by
        rw [show coeffQ N = A *ᵥ coeffQ (N + 1) + p.coeff (N + 1) • b from funext (hrec N),
          Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ]
      ext i; have hi := congrFun h1 i
      simp only [Pi.neg_apply, Pi.add_apply] at hi ⊢; rw [← sub_eq_zero]
      calc
        -(A ^ (N + 1 + 1) *ᵥ coeffQ (N + 1)) i -
            (-(A ^ (N + 1) *ᵥ coeffQ N) i + (p.coeff (N + 1) • (A ^ (N + 1) *ᵥ b)) i)
            = (A ^ (N + 1) *ᵥ coeffQ N) i - ((A ^ (N + 2) *ᵥ coeffQ (N + 1)) i +
                (p.coeff (N + 1) • (A ^ (N + 1) *ᵥ b)) i) := by abel
        _ = 0 := sub_eq_zero.mpr hi
  have haeval_zero : (Polynomial.aeval A p) *ᵥ b = 0 := by
    have hN := htele (Fintype.card ν)
    rw [hq_zero_ge (Fintype.card ν) le_rfl, Matrix.mulVec_zero, neg_zero] at hN
    have hsupp : p.support ⊆ Finset.range (Fintype.card ν + 1) := fun k hk ↦
      Finset.mem_range.mpr (by
        by_contra hge; exact Polynomial.mem_support_iff.mp hk (hp_deg_le k (by omega)))
    have hpoly : Polynomial.aeval A p =
        ∑ k ∈ Finset.range (Fintype.card ν + 1), p.coeff k • A ^ k := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
        (Finset.sum_subset hsupp fun k _ hk ↦ by
          rw [Polynomial.notMem_support_iff.mp hk, zero_smul])
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul]
    have haeval_sum : (Polynomial.aeval A p) *ᵥ b =
        ∑ k ∈ Finset.range (Fintype.card ν + 1), p.coeff k • (A ^ k *ᵥ b) := by
      ext i; rw [hpoly]
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.sum_apply, Pi.smul_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [haeval_sum, ← hN]
  have hp_deg_lt : p.natDegree < Fintype.card n := by
    by_cases hp0 : p = 0
    · rw [hp0, Polynomial.natDegree_zero]; omega
    · refine lt_of_lt_of_le ?_ hcard; by_contra hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hp0 (hp_deg_le p.natDegree (not_lt.mp hge))
  have hp_zero : p = 0 := aeval_mulVec_zero_of_single_input_controllable hctrl hp_deg_lt haeval_zero
  let wCoeff : ℕ → (ν → K) := fun m j ↦ (wPoly j).coeff m
  have hLw : ∀ m : ℕ, L *ᵥ wCoeff m = 0 := fun m ↦ by
    ext r; fin_cases r
    have hm : (∑ j : ν, Polynomial.C (L 0 j) * wPoly j).coeff m = 0 := by
      change p.coeff m = 0; rw [hp_zero, Polynomial.coeff_zero]
    rw [Polynomial.finsetSum_coeff] at hm; simpa [Matrix.mulVec, dotProduct, wCoeff] using hm
  have hw_rec : ∀ m : ℕ,
      wCoeff m = S *ᵥ wCoeff (m + 1) + S.charpoly.coeff (m + 1) • v := fun m ↦ funext fun j ↦ by
    have hj := congrArg (fun f : K[X] ↦ f.coeff (m + 1)) (congrFun hSw j)
    rw [charmatrix_mulVec_coeff_succ, mul_comm S.charpoly, Polynomial.coeff_C_mul, mul_comm (v j)]
      at hj
    calc
      wCoeff m j = (wCoeff m j - (S *ᵥ wCoeff (m + 1)) j) + (S *ᵥ wCoeff (m + 1)) j :=
        (sub_add_cancel _ _).symm
      _ = (S *ᵥ wCoeff (m + 1)) j + (S.charpoly.coeff (m + 1) • v) j := by rw [hj, add_comm]; rfl
  have hw_top : wCoeff (Fintype.card ν) = 0 := funext (hw_deg_ge (Fintype.card ν) le_rfl)
  have hw_sub_one : wCoeff (Fintype.card ν - 1) = v := by
    have h1 := hw_rec (Fintype.card ν - 1)
    rw [Nat.sub_add_cancel hνpos, hw_top, Matrix.mulVec_zero, zero_add] at h1
    have hmonic : S.charpoly.coeff (Fintype.card ν) = 1 := by
      rw [← Matrix.charpoly_natDegree_eq_dim S]; exact S.charpoly_monic.leadingCoeff
    rwa [hmonic, one_smul] at h1
  have hind : ∀ d : ℕ, d < Fintype.card ν →
      (∀ m : ℕ, d ≤ m → (L * S ^ d) *ᵥ wCoeff m = 0) := by
    intro d; induction d with
    | zero => intro _ m _; simpa using hLw m
    | succ d ih =>
      intro hd m hdm
      have hd' : d < Fintype.card ν := by omega
      obtain ⟨m₀, rfl⟩ : ∃ m₀, m = m₀ + 1 := ⟨m - 1, by omega⟩
      have ih_v : (L * S ^ d) *ᵥ v = 0 := by
        rw [← hw_sub_one]; exact ih hd' (Fintype.card ν - 1) (by omega)
      have hstep := congrArg ((L * S ^ d) *ᵥ ·) (hw_rec m₀)
      rw [ih hd' m₀ (by omega), Matrix.mulVec_add, Matrix.mulVec_smul, ih_v, smul_zero, add_zero,
        Matrix.mulVec_mulVec, Matrix.mul_assoc, ← pow_succ] at hstep
      exact hstep.symm
  refine Matrix.isObservable_iff_forall_fin.mp hobs v fun k ↦ ?_
  rw [← hw_sub_one]; exact hind k.1 k.2 (Fintype.card ν - 1) (Nat.le_sub_one_of_lt k.2)

/-- **de Souza–Bhattacharyya full-rank theorem (rank formulation)**: under the hypotheses of
`mulVec_injective_of_sylvester_siso`, `P.rank = Fintype.card ν`. -/
theorem rank_eq_card_of_sylvester_siso {n ν K : Type*}
    [Fintype n] [DecidableEq n] [Fintype ν] [DecidableEq ν] [Field K]
    {A : Matrix n n K} {B : Matrix n (Fin 1) K} {S : Matrix ν ν K} {L : Matrix (Fin 1) ν K}
    {P : Matrix n ν K} (hctrl : Matrix.IsControllable A B) (hobs : Matrix.IsObservable S L)
    (hcard : Fintype.card ν ≤ Fintype.card n) (hSylv : A * P + B * L = P * S) :
    P.rank = Fintype.card ν :=
  (Matrix.rank_eq_card_iff_mulVec_injective P).mpr
    (mulVec_injective_of_sylvester_siso hctrl hobs hcard hSylv)

/-- When `A` and `S` have the same state dimension `n` (`ν = n`), `(A, B)` is controllable,
`(S, L)` is observable, and `A * P + B * L = P * S`, the square Sylvester solution `P` is a unit
(`IsUnit P`). -/
theorem isUnit_sylvester_of_controllable {n K : Type*}
    [Fintype n] [DecidableEq n] [Field K]
    {A : Matrix n n K} {B : Matrix n (Fin 1) K} {S : Matrix n n K} {L : Matrix (Fin 1) n K}
    {P : Matrix n n K} (hctrl : Matrix.IsControllable A B) (hobs : Matrix.IsObservable S L)
    (hSylv : A * P + B * L = P * S) :
    IsUnit P := by
  have hinj := mulVec_injective_of_sylvester_siso hctrl hobs le_rfl hSylv
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  exact hv_ne (hinj (hv0.trans (Matrix.mulVec_zero P).symm))

end DeSouzaBhattacharyya

section MomentMatchingPropositions

private lemma maxGenEigenspace_eq_ker_pow_rootMultiplicity {ν : Type*} [Fintype ν] [DecidableEq ν]
    (S : Matrix ν ν ℂ) (s : ℂ) :
    Module.End.maxGenEigenspace S.toLin' s =
      LinearMap.ker
        (((s • (1 : Matrix ν ν ℂ) - S) ^ (S.charpoly.rootMultiplicity s)).mulVecLin) := by
  let f : Module.End ℂ (ν → ℂ) := S.toLin'
  let N : Module.End ℂ (ν → ℂ) := (s • (1 : Matrix ν ν ℂ) - S).toLin'
  have hpow_eq : ∀ r : ℕ, LinearMap.ker ((f - s • (1 : Module.End ℂ (ν → ℂ))) ^ r) =
      LinearMap.ker (N ^ r) := by
    intro r; ext v
    have h1 : f - s • (1 : Module.End ℂ (ν → ℂ)) = (-1 : ℂ) • N := by
      ext x i; simp [f, N]
    rw [LinearMap.mem_ker, LinearMap.mem_ker, h1, smul_pow, LinearMap.smul_apply]
    exact ⟨fun h ↦ (smul_eq_zero.mp h).resolve_left (pow_ne_zero r (by norm_num)),
      fun h ↦ by rw [h, smul_zero]⟩
  have hN_eq : ∀ r : ℕ, LinearMap.ker (N ^ r) =
      LinearMap.ker (((s • (1 : Matrix ν ν ℂ) - S) ^ r).mulVecLin) := by
    intro r; dsimp [N]; rw [← Matrix.toLin'_pow]; rfl
  let m := S.charpoly.rootMultiplicity s
  have hm_card : m ≤ Fintype.card ν := by
    rw [← Matrix.charpoly_natDegree_eq_dim S]
    have hdeg := Polynomial.natDegree_le_of_dvd (Polynomial.pow_rootMultiplicity_dvd S.charpoly s)
      S.charpoly_monic.ne_zero
    rwa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hdeg
  have hmax : Module.End.maxGenEigenspace f s = LinearMap.ker (N ^ Fintype.card ν) := by
    rw [f.maxGenEigenspace_eq_genEigenspace_finrank s, Module.finrank_fintype_fun_eq_card,
      Module.End.genEigenspace_nat, hpow_eq (Fintype.card ν)]
  have hdim_max : Module.finrank ℂ (LinearMap.ker (N ^ Fintype.card ν)) = m := by
    rw [← hmax, LinearMap.finrank_maxGenEigenspace_eq f s, Matrix.charpoly_toLin']
  have hstab : ∀ d : ℕ, LinearMap.ker (N ^ d) = LinearMap.ker (N ^ (d + 1)) →
      ∀ t : ℕ, LinearMap.ker (N ^ (d + t)) = LinearMap.ker (N ^ d) := by
    intro d hd t; induction t with
    | zero => simp
    | succ t ih =>
      ext x
      have h1 : (N ^ (d + (t + 1))) x = (N ^ (d + t)) (N x) := by
        rw [← Nat.add_assoc, pow_succ, mul_apply_eq_comp]
      have h2 : (N ^ (d + 1)) x = (N ^ d) (N x) := by rw [pow_succ, mul_apply_eq_comp]
      rw [LinearMap.mem_ker, h1, ← LinearMap.mem_ker, ih, LinearMap.mem_ker, ← h2,
        ← LinearMap.mem_ker, ← hd]
  have hmono : Monotone (fun r : ℕ ↦ LinearMap.ker (N ^ r)) := by
    intro a b hab x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [show b = (b - a) + a from (Nat.sub_add_cancel hab).symm, pow_add, mul_apply_eq_comp, hx,
      map_zero]
  have hker_m : LinearMap.ker (N ^ m) = LinearMap.ker (N ^ Fintype.card ν) := by
    by_contra hne
    have hstrict : ∀ r ≤ m, LinearMap.ker (N ^ r) < LinearMap.ker (N ^ (r + 1)) := by
      intro r hr
      refine lt_of_le_of_ne (hmono (Nat.le_succ r)) fun heq ↦ hne ?_
      have h1 : LinearMap.ker (N ^ Fintype.card ν) = LinearMap.ker (N ^ r) := by
        rw [show Fintype.card ν = r + (Fintype.card ν - r)
          from (Nat.add_sub_of_le (hr.trans hm_card)).symm]
        exact hstab r heq (Fintype.card ν - r)
      exact le_antisymm (hmono hm_card) (h1 ▸ hmono hr)
    have hdim_ge : ∀ r ≤ m, r ≤ Module.finrank ℂ (LinearMap.ker (N ^ r)) := by
      intro r hr; induction r with
      | zero => simp
      | succ r ih =>
        have hlt := Submodule.finrank_lt_finrank_of_lt (hstrict r (Nat.le_of_succ_le hr))
        have ih' := ih (Nat.le_of_succ_le hr)
        omega
    rcases eq_or_lt_of_le hm_card with heq | hmlt
    · exact hne (congrArg (fun k ↦ LinearMap.ker (N ^ k)) heq)
    · have hlt_m := hstrict m le_rfl
      have hdim_m1 : m + 1 ≤ Module.finrank ℂ (LinearMap.ker (N ^ (m + 1))) := by
        have := Submodule.finrank_lt_finrank_of_lt hlt_m
        have := hdim_ge m le_rfl
        omega
      have hle_card : Module.finrank ℂ (LinearMap.ker (N ^ (m + 1))) ≤
          Module.finrank ℂ (LinearMap.ker (N ^ Fintype.card ν)) :=
        Submodule.finrank_mono (hmono hmlt)
      omega
  rw [hmax, ← hker_m, hN_eq m]

private lemma finrank_ker_pow_le_mul {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (N : Module.End ℂ V) (r : ℕ) :
    Module.finrank ℂ (LinearMap.ker (N ^ r)) ≤ r * Module.finrank ℂ (LinearMap.ker N) := by
  induction r with
  | zero =>
    have hker0 : LinearMap.ker (N ^ 0) = ⊥ := by ext x; simp
    rw [hker0, finrank_bot, zero_mul]
  | succ r ih =>
    let Ksucc := LinearMap.ker (N ^ (r + 1))
    let K1 := LinearMap.ker N
    let φ : Ksucc →ₗ[ℂ] K1 :=
      { toFun := fun x ↦ ⟨(N ^ r) x.1, by
          rw [LinearMap.mem_ker, ← mul_apply_eq_comp, ← pow_succ']; exact x.2⟩
        map_add' := fun x y ↦ by ext; simp
        map_smul' := fun c x ↦ by ext; simp }
    have hker_le :
        Module.finrank ℂ (LinearMap.ker φ) ≤ Module.finrank ℂ (LinearMap.ker (N ^ r)) := by
      let ψ : LinearMap.ker φ →ₗ[ℂ] LinearMap.ker (N ^ r) :=
        { toFun := fun x ↦ ⟨x.1.1, congrArg Subtype.val x.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hinj : Function.Injective ψ := fun x y hxy ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker (N ^ r) ↦ z.1) hxy))
      exact LinearMap.finrank_le_finrank_of_injective hinj
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    calc
      Module.finrank ℂ Ksucc =
          Module.finrank ℂ (LinearMap.range φ) + Module.finrank ℂ (LinearMap.ker φ) := hrn.symm
      _ ≤ Module.finrank ℂ K1 + r * Module.finrank ℂ K1 :=
        Nat.add_le_add (Submodule.finrank_le _) (hker_le.trans ih)
      _ = (r + 1) * Module.finrank ℂ K1 := by ring

private lemma exists_jordan_vector_of_isObservable {ν : Type*} [Fintype ν] [DecidableEq ν]
    {S : Matrix ν ν ℂ} {L : Matrix (Fin 1) ν ℂ} (hobs : Matrix.IsObservable S L)
    {s : ℂ} (_hs : s ∈ matrixSpectrum S) {k : ℕ} (hk : k < S.charpoly.rootMultiplicity s) :
    ∃ v : ν → ℂ,
      ((s • (1 : Matrix ν ν ℂ) - S) ^ (k + 1)) *ᵥ v = 0 ∧
      ((L * (s • (1 : Matrix ν ν ℂ) - S) ^ k) *ᵥ v) 0 ≠ 0 := by
  let N : Module.End ℂ (ν → ℂ) := (s • (1 : Matrix ν ν ℂ) - S).toLin'
  have hpow_eq : ∀ r : ℕ, N ^ r = ((s • (1 : Matrix ν ν ℂ) - S) ^ r).mulVecLin := by
    intro r; dsimp [N]; rw [← Matrix.toLin'_pow]; rfl
  have hker1 : Module.finrank ℂ (LinearMap.ker N) ≤ 1 := by
    let φ : LinearMap.ker N →ₗ[ℂ] ℂ :=
      { toFun := fun v ↦ (L *ᵥ v.1) 0
        map_add' := fun u w ↦ by simp [Matrix.mulVec_add]
        map_smul' := fun c u ↦ by simp [Matrix.mulVec_smul] }
    have hinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv; ext j; by_contra hj
      have hv_ne : v.1 ≠ 0 := fun h0 ↦ hj (congrFun h0 j)
      have hSv : S *ᵥ v.1 = s • v.1 := by
        have hker : (s • (1 : Matrix ν ν ℂ) - S) *ᵥ v.1 = 0 := v.2
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker
        exact hker.symm
      have hLv : L *ᵥ v.1 = 0 := by ext r; fin_cases r; exact hv
      exact Matrix.isObservable_iff_pbh.mp hobs s v.1 hv_ne hSv hLv
    simpa [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hinj
  have hne_ker : LinearMap.ker (N ^ k) ≠ LinearMap.ker (N ^ (k + 1)) := by
    intro heq
    have hstab : ∀ d : ℕ, LinearMap.ker (N ^ (k + d)) = LinearMap.ker (N ^ k) := by
      intro d; induction d with
      | zero => simp
      | succ d ih =>
        ext x
        have h1 : (N ^ (k + (d + 1))) x = (N ^ (k + d)) (N x) := by
          rw [← Nat.add_assoc, pow_succ, mul_apply_eq_comp]
        have h2 : (N ^ (k + 1)) x = (N ^ k) (N x) := by rw [pow_succ, mul_apply_eq_comp]
        rw [LinearMap.mem_ker, h1, ← LinearMap.mem_ker, ih, LinearMap.mem_ker, ← h2,
          ← LinearMap.mem_ker, ← heq]
    let m := S.charpoly.rootMultiplicity s
    have hkle : k ≤ m := hk.le
    have hker_m : LinearMap.ker (N ^ m) = LinearMap.ker (N ^ k) := by
      rw [show m = k + (m - k) from (Nat.add_sub_of_le hkle).symm]
      exact hstab (m - k)
    have hdim_m : Module.finrank ℂ (LinearMap.ker (N ^ m)) = m := by
      rw [hpow_eq m, ← maxGenEigenspace_eq_ker_pow_rootMultiplicity S s,
        LinearMap.finrank_maxGenEigenspace_eq S.toLin' s, Matrix.charpoly_toLin']
    have hdim_k : Module.finrank ℂ (LinearMap.ker (N ^ k)) ≤ k :=
      (finrank_ker_pow_le_mul N k).trans ((Nat.mul_le_mul_left k hker1).trans (mul_one k).le)
    rw [hker_m] at hdim_m; omega
  have hle_ker : LinearMap.ker (N ^ k) ≤ LinearMap.ker (N ^ (k + 1)) := fun x hx ↦ by
    rw [LinearMap.mem_ker] at hx ⊢; rw [pow_succ', mul_apply_eq_comp, hx, map_zero]
  have hnot_sub : ¬ (LinearMap.ker (N ^ (k + 1)) ≤ LinearMap.ker (N ^ k)) :=
    fun h ↦ hne_ker (le_antisymm hle_ker h)
  rw [IsConcreteLE.not_le_iff_exists] at hnot_sub
  obtain ⟨v, hv_succ, hv_not⟩ := hnot_sub
  refine ⟨v, ?_, ?_⟩
  · rwa [hpow_eq (k + 1), LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv_succ
  · let w : ν → ℂ := ((s • (1 : Matrix ν ν ℂ) - S) ^ k) *ᵥ v
    have hw_ne : w ≠ 0 := fun hw0 ↦ hv_not (by
      rw [hpow_eq k, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hw0)
    have hNw : (s • (1 : Matrix ν ν ℂ) - S) *ᵥ w = 0 := by
      dsimp [w]; rw [Matrix.mulVec_mulVec, ← pow_succ']
      rwa [hpow_eq (k + 1), LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv_succ
    have hSw : S *ᵥ w = s • w := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hNw
      exact hNw.symm
    have hLw_ne : L *ᵥ w ≠ 0 := Matrix.isObservable_iff_pbh.mp hobs s w hw_ne hSw
    intro h0; apply hLw_ne; ext r; fin_cases r
    rw [← Matrix.mulVec_mulVec] at h0; exact h0

/-- Two SISO first-order systems `(A₁, B₁, C₁)` and `(A₂, B₂, C₂)` match moments at the spectrum of
`S : Matrix ν ν ℝ` (accounting for root multiplicities in `S.charpoly`) if for every eigenvalue
`s ∈ realMatrixSpectrum S` and every order `k < (S.map Complex.ofReal).charpoly.rootMultiplicity s`,
their complexified `k`-moments at `s` agree (`\label{prop_mom_time}`, `\label{prop_FGL}`). -/
def FirstOrderMomentsEqAtSpectrum {n₁ n₂ ν : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype ν] [DecidableEq ν]
    (A₁ : Matrix n₁ n₁ ℝ) (B₁ : Matrix n₁ (Fin 1) ℝ) (C₁ : Matrix (Fin 1) n₁ ℝ)
    (A₂ : Matrix n₂ n₂ ℝ) (B₂ : Matrix n₂ (Fin 1) ℝ) (C₂ : Matrix (Fin 1) n₂ ℝ)
    (S : Matrix ν ν ℝ) : Prop :=
  ∀ s ∈ realMatrixSpectrum S,
    ∀ k < (S.map Complex.ofReal).charpoly.rootMultiplicity s,
      firstOrderComplexSISOMoment (A₁.map Complex.ofReal) (B₁.map Complex.ofReal)
        (C₁.map Complex.ofReal) k s =
      firstOrderComplexSISOMoment (A₂.map Complex.ofReal) (B₂.map Complex.ofReal)
        (C₂.map Complex.ofReal) k s

/-- Definitional unfolding of `FirstOrderMomentsEqAtSpectrum`. -/
theorem firstOrderMomentsEqAtSpectrum_def {n₁ n₂ ν : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype ν] [DecidableEq ν]
    (A₁ : Matrix n₁ n₁ ℝ) (B₁ : Matrix n₁ (Fin 1) ℝ) (C₁ : Matrix (Fin 1) n₁ ℝ)
    (A₂ : Matrix n₂ n₂ ℝ) (B₂ : Matrix n₂ (Fin 1) ℝ) (C₂ : Matrix (Fin 1) n₂ ℝ)
    (S : Matrix ν ν ℝ) :
    FirstOrderMomentsEqAtSpectrum A₁ B₁ C₁ A₂ B₂ C₂ S =
      (∀ s ∈ realMatrixSpectrum S,
        ∀ k < (S.map Complex.ofReal).charpoly.rootMultiplicity s,
          firstOrderComplexSISOMoment (A₁.map Complex.ofReal) (B₁.map Complex.ofReal)
            (C₁.map Complex.ofReal) k s =
          firstOrderComplexSISOMoment (A₂.map Complex.ofReal) (B₂.map Complex.ofReal)
            (C₂.map Complex.ofReal) k s) := by rfl

/-- Characterization of `FirstOrderMomentsEqAtSpectrum`. -/
@[simp, grind =]
theorem firstOrderMomentsEqAtSpectrum_iff {n₁ n₂ ν : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype ν] [DecidableEq ν]
    {A₁ : Matrix n₁ n₁ ℝ} {B₁ : Matrix n₁ (Fin 1) ℝ} {C₁ : Matrix (Fin 1) n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} {B₂ : Matrix n₂ (Fin 1) ℝ} {C₂ : Matrix (Fin 1) n₂ ℝ}
    {S : Matrix ν ν ℝ} :
    FirstOrderMomentsEqAtSpectrum A₁ B₁ C₁ A₂ B₂ C₂ S ↔
      ∀ s ∈ realMatrixSpectrum S,
        ∀ k < (S.map Complex.ofReal).charpoly.rootMultiplicity s,
          firstOrderComplexSISOMoment (A₁.map Complex.ofReal) (B₁.map Complex.ofReal)
            (C₁.map Complex.ofReal) k s =
          firstOrderComplexSISOMoment (A₂.map Complex.ofReal) (B₂.map Complex.ofReal)
            (C₂.map Complex.ofReal) k s := by rfl

/-- Explicit expression of `C * P` on any generalized eigenvector `v ∈ ker ((s • 1 - S) ^ m)` in
terms of the SISO moments of `(A, B, C)` at `s`. -/
theorem mul_sylvester_mulVec_of_pow_eq_zero {n ν : Type*}
    [Fintype n] [DecidableEq n] [Fintype ν] [DecidableEq ν]
    {A : Matrix n n ℂ} {B : Matrix n (Fin 1) ℂ} (C : Matrix (Fin 1) n ℂ)
    {S : Matrix ν ν ℂ} {L : Matrix (Fin 1) ν ℂ} {P : Matrix n ν ℂ}
    (hSylv : A * P + B * L = P * S) {s : ℂ} (hA : IsUnit (s • (1 : Matrix n n ℂ) - A))
    {m : ℕ} {v : ν → ℂ} (hv : ((s • (1 : Matrix ν ν ℂ) - S) ^ m) *ᵥ v = 0) :
    ((C * P) *ᵥ v) 0 =
      ∑ k ∈ Finset.range m,
        firstOrderComplexSISOMoment A B C k s *
          ((L * (s • (1 : Matrix ν ν ℂ) - S) ^ k) *ᵥ v) 0 := by
  have htele := congrArg (fun M ↦ ((C * M) *ᵥ v) 0)
    (resolvent_pow_mul_sylvester_telescope hSylv hA m)
  have hLHS : ((C * (((s • (1 : Matrix n n ℂ) - A)⁻¹) ^ m * P *
      (s • (1 : Matrix ν ν ℂ) - S) ^ m)) *ᵥ v) 0 = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]; rfl
  rw [hLHS, Matrix.mul_sub, Matrix.sub_mulVec, Pi.sub_apply, eq_comm, sub_eq_zero] at htele
  rw [htele, Matrix.mul_sum]
  have hsum_apply : ((∑ k ∈ Finset.range m,
      C * (((s • (1 : Matrix n n ℂ) - A)⁻¹) ^ (k + 1) * B * L *
        (s • (1 : Matrix ν ν ℂ) - S) ^ k)) *ᵥ v) 0 =
      ∑ k ∈ Finset.range m,
        ((C * (((s • (1 : Matrix n n ℂ) - A)⁻¹) ^ (k + 1) * B * L *
          (s • (1 : Matrix ν ν ℂ) - S) ^ k)) *ᵥ v) 0 := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hsum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [firstOrderComplexSISOMoment_eq_resolvent_pow A B C k hA]
  have hassoc : C * (((s • (1 : Matrix n n ℂ) - A)⁻¹) ^ (k + 1) * B * L *
      (s • (1 : Matrix ν ν ℂ) - S) ^ k) =
      (C * ((s • (1 : Matrix n n ℂ) - A)⁻¹) ^ (k + 1) * B) *
        (L * (s • (1 : Matrix ν ν ℂ) - S) ^ k) := by simp only [Matrix.mul_assoc]
  rw [hassoc, ← Matrix.mulVec_mulVec]; simp [Matrix.mulVec, dotProduct]

private lemma map_ofReal_sylvester {n p ν : Type*} [Fintype n] [Fintype p] [Fintype ν]
    {A : Matrix n n ℝ} {B : Matrix n p ℝ} {S : Matrix ν ν ℝ} {L : Matrix p ν ℝ}
    {P : Matrix n ν ℝ} (hSylv : A * P + B * L = P * S) :
    A.map Complex.ofReal * P.map Complex.ofReal + B.map Complex.ofReal * L.map Complex.ofReal =
      P.map Complex.ofReal * S.map Complex.ofReal := by
  ext i j; have hij := congrFun (congrFun hSylv i) j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, ← Complex.ofReal_add]
  exact congrArg Complex.ofReal hij

/-- **One-to-one correspondence between SISO moments at `σ(S)` and `C * P` (Proposition 1)**:
given two real SISO systems `(A₁, B₁, C₁)` and `(A₂, B₂, C₂)`, an observable generator `(S, L)`
whose spectrum is disjoint from both `realMatrixSpectrum A₁` and `realMatrixSpectrum A₂`, and the
solutions `P₁, P₂` of `A₁ * P₁ + B₁ * L = P₁ * S` and `A₂ * P₂ + B₂ * L = P₂ * S`, the moments of
the two systems at `realMatrixSpectrum S` coincide if and only if `C₁ * P₁ = C₂ * P₂`. -/
theorem firstOrderMomentsEqAtSpectrum_iff_mul_eq {n₁ n₂ ν : Type*}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [Fintype ν] [DecidableEq ν]
    {A₁ : Matrix n₁ n₁ ℝ} {B₁ : Matrix n₁ (Fin 1) ℝ} {C₁ : Matrix (Fin 1) n₁ ℝ}
    {A₂ : Matrix n₂ n₂ ℝ} {B₂ : Matrix n₂ (Fin 1) ℝ} {C₂ : Matrix (Fin 1) n₂ ℝ}
    {S : Matrix ν ν ℝ} {L : Matrix (Fin 1) ν ℝ} {P₁ : Matrix n₁ ν ℝ} {P₂ : Matrix n₂ ν ℝ}
    (hobs : Matrix.IsObservable S L)
    (hdisj₁ : Disjoint (realMatrixSpectrum A₁) (realMatrixSpectrum S))
    (hdisj₂ : Disjoint (realMatrixSpectrum A₂) (realMatrixSpectrum S))
    (hSylv₁ : A₁ * P₁ + B₁ * L = P₁ * S) (hSylv₂ : A₂ * P₂ + B₂ * L = P₂ * S) :
    FirstOrderMomentsEqAtSpectrum A₁ B₁ C₁ A₂ B₂ C₂ S ↔ C₁ * P₁ = C₂ * P₂ := by
  let SC := S.map Complex.ofReal
  let LC := L.map Complex.ofReal
  have hSylv₁C := map_ofReal_sylvester hSylv₁
  have hSylv₂C := map_ofReal_sylvester hSylv₂
  have hobsC : Matrix.IsObservable SC LC :=
    (Matrix.isObservable_map_iff (algebraMap ℝ ℂ) S L).mpr hobs
  constructor
  · intro hmom
    let D : Matrix (Fin 1) ν ℂ :=
      C₁.map Complex.ofReal * P₁.map Complex.ofReal -
        C₂.map Complex.ofReal * P₂.map Complex.ofReal
    let fS : Module.End ℂ (ν → ℂ) := SC.toLin'
    have hD_ker : ⊤ ≤ LinearMap.ker D.mulVecLin := by
      rw [← fS.iSup_maxGenEigenspace_eq_top]
      refine iSup_le fun s ↦ ?_
      by_cases hs : s ∈ matrixSpectrum SC
      · rw [maxGenEigenspace_eq_ker_pow_rootMultiplicity SC s]
        intro v hv
        have hsR : s ∈ realMatrixSpectrum S := hs
        have hA₁u := notMem_matrixSpectrum_iff_isUnit.mp (Set.disjoint_right.mp hdisj₁ hsR)
        have hA₂u := notMem_matrixSpectrum_iff_isUnit.mp (Set.disjoint_right.mp hdisj₂ hsR)
        ext r; fin_cases r
        simp only [D, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply,
          sub_eq_zero]
        change ((C₁.map Complex.ofReal * P₁.map Complex.ofReal) *ᵥ v) 0 =
            ((C₂.map Complex.ofReal * P₂.map Complex.ofReal) *ᵥ v) 0
        rw [mul_sylvester_mulVec_of_pow_eq_zero _ hSylv₁C hA₁u hv,
          mul_sylvester_mulVec_of_pow_eq_zero _ hSylv₂C hA₂u hv]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [hmom s hsR k (Finset.mem_range.mp hk)]
      · have hm0 : SC.charpoly.rootMultiplicity s = 0 := by
          by_contra hpos
          have h1 : X - Polynomial.C s ∣ SC.charpoly :=
            (pow_one (X - Polynomial.C s) ▸
              pow_dvd_pow (X - Polynomial.C s) (Nat.pos_iff_ne_zero.mpr hpos)).trans
              (Polynomial.pow_rootMultiplicity_dvd SC.charpoly s)
          exact hs (mem_matrixSpectrum_iff_isRoot_charpoly.mpr (Polynomial.dvd_iff_isRoot.mp h1))
        rw [maxGenEigenspace_eq_ker_pow_rootMultiplicity SC s, hm0, pow_zero]
        intro v hv; have hv0 : v = 0 := by simpa using hv
        rw [hv0]; exact zero_mem _
    ext r j; fin_cases r
    have hDj : (D *ᵥ Pi.single j 1) 0 = 0 :=
      congrFun (hD_ker (Submodule.mem_top : Pi.single j 1 ∈ ⊤)) 0
    have hDj' : (C₁.map Complex.ofReal * P₁.map Complex.ofReal) 0 j =
        (C₂.map Complex.ofReal * P₂.map Complex.ofReal) 0 j := by
      change (D *ᵥ Pi.single j 1) 0 = 0 at hDj
      rw [Matrix.mulVec_single] at hDj
      have hDj0 : D 0 j = 0 := by simpa using hDj
      exact sub_eq_zero.mp hDj0
    simp only [Matrix.mul_apply, Matrix.map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
      at hDj'
    exact Complex.ofReal_injective hDj'
  · intro hCP s hs k hk
    induction k using Nat.strongRecOn with
    | ind k ih =>
      obtain ⟨v, hv_zero, hv_Lne⟩ := exists_jordan_vector_of_isObservable hobsC hs hk
      have hA₁u := notMem_matrixSpectrum_iff_isUnit.mp (Set.disjoint_right.mp hdisj₁ hs)
      have hA₂u := notMem_matrixSpectrum_iff_isUnit.mp (Set.disjoint_right.mp hdisj₂ hs)
      have hCP_C : C₁.map Complex.ofReal * P₁.map Complex.ofReal =
          C₂.map Complex.ofReal * P₂.map Complex.ofReal := by
        ext r j; have hrj := congrFun (congrFun hCP r) j
        simp only [Matrix.mul_apply, Matrix.map_apply, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
        exact congrArg Complex.ofReal hrj
      have heq_sum :
          ∑ j ∈ Finset.range (k + 1),
            firstOrderComplexSISOMoment (A₁.map Complex.ofReal) (B₁.map Complex.ofReal)
              (C₁.map Complex.ofReal) j s * ((LC * (s • 1 - SC) ^ j) *ᵥ v) 0 =
          ∑ j ∈ Finset.range (k + 1),
            firstOrderComplexSISOMoment (A₂.map Complex.ofReal) (B₂.map Complex.ofReal)
              (C₂.map Complex.ofReal) j s * ((LC * (s • 1 - SC) ^ j) *ᵥ v) 0 := by
        rw [← mul_sylvester_mulVec_of_pow_eq_zero _ hSylv₁C hA₁u hv_zero,
          ← mul_sylvester_mulVec_of_pow_eq_zero _ hSylv₂C hA₂u hv_zero, hCP_C]
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at heq_sum
      have hprev :
          ∑ j ∈ Finset.range k,
            firstOrderComplexSISOMoment (A₁.map Complex.ofReal) (B₁.map Complex.ofReal)
              (C₁.map Complex.ofReal) j s * ((LC * (s • 1 - SC) ^ j) *ᵥ v) 0 =
          ∑ j ∈ Finset.range k,
            firstOrderComplexSISOMoment (A₂.map Complex.ofReal) (B₂.map Complex.ofReal)
              (C₂.map Complex.ofReal) j s * ((LC * (s • 1 - SC) ^ j) *ᵥ v) 0 :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hjk := Finset.mem_range.mp hj
          rw [ih j hjk (hjk.trans hk)]
      rw [hprev] at heq_sum
      exact mul_right_cancel₀ hv_Lne (add_left_cancel heq_sum)

/-- **Reduced-order first-order moment matching (Proposition 2)**: for an observable generator
`(S, L)` with spectrum disjoint from both `realMatrixSpectrum A` and `realMatrixSpectrum F`, where
`P` solves `A * P + B * L = P * S`, the reduced system `(F, G, H)` matches the moments of
`(A, B, C)` at `realMatrixSpectrum S` if and only if the unique solution `R` of
`F * R + G * L = R * S` satisfies `H * R = C * P`. -/
theorem firstOrderMomentsEqAtSpectrum_reduced_iff {n ν : Type*}
    [Fintype n] [DecidableEq n] [Fintype ν] [DecidableEq ν]
    {A : Matrix n n ℝ} {B : Matrix n (Fin 1) ℝ} {C : Matrix (Fin 1) n ℝ}
    {F : Matrix ν ν ℝ} {G : Matrix ν (Fin 1) ℝ} {H : Matrix (Fin 1) ν ℝ}
    {S : Matrix ν ν ℝ} {L : Matrix (Fin 1) ν ℝ} {P : Matrix n ν ℝ} {R : Matrix ν ν ℝ}
    (hobs : Matrix.IsObservable S L)
    (hdisjA : Disjoint (realMatrixSpectrum A) (realMatrixSpectrum S))
    (hdisjF : Disjoint (realMatrixSpectrum F) (realMatrixSpectrum S))
    (hSylvP : A * P + B * L = P * S) (hSylvR : F * R + G * L = R * S) :
    FirstOrderMomentsEqAtSpectrum F G H A B C S ↔ H * R = C * P :=
  firstOrderMomentsEqAtSpectrum_iff_mul_eq hobs hdisjF hdisjA hSylvR hSylvP

/-- **Parameterized reduced-order model `Σ_G` (`F = S - G * L, H = C * P`)**: `R = 1` solves
`(S - G * L) * 1 + G * L = 1 * S`, and whenever `Disjoint (realMatrixSpectrum (S - G * L))
(realMatrixSpectrum S)` and `Disjoint (realMatrixSpectrum A) (realMatrixSpectrum S)` with `(S, L)`
observable, `(S - G * L, G, C * P)` matches all moments of `(A, B, C)` at `realMatrixSpectrum S`. -/
theorem firstOrderMomentsEqAtSpectrum_redMod {n ν : Type*}
    [Fintype n] [DecidableEq n] [Fintype ν] [DecidableEq ν]
    {A : Matrix n n ℝ} {B : Matrix n (Fin 1) ℝ} (C : Matrix (Fin 1) n ℝ)
    {S : Matrix ν ν ℝ} {L : Matrix (Fin 1) ν ℝ} (G : Matrix ν (Fin 1) ℝ) {P : Matrix n ν ℝ}
    (hobs : Matrix.IsObservable S L)
    (hdisjA : Disjoint (realMatrixSpectrum A) (realMatrixSpectrum S))
    (hdisjG : Disjoint (realMatrixSpectrum (S - G * L)) (realMatrixSpectrum S))
    (hSylvP : A * P + B * L = P * S) :
    FirstOrderMomentsEqAtSpectrum (S - G * L) G (C * P) A B C S := by
  have hSylv1 : (S - G * L) * (1 : Matrix ν ν ℝ) + G * L = (1 : Matrix ν ν ℝ) * S := by
    rw [Matrix.mul_one, Matrix.one_mul, sub_add_cancel]
  exact (firstOrderMomentsEqAtSpectrum_reduced_iff hobs hdisjA hdisjG hSylvP hSylv1).mpr
    (Matrix.mul_one _)

end MomentMatchingPropositions

section MIMOTangential

/-- **MIMO right tangential interpolation via `C * P` (`\eqref{eq_tangent}`)**: if `P` solves
`A * P + B * L = P * S` over a field `K` and `S` is diagonal (`S = Matrix.diagonal σ`), then at
every `i : ν` where `σ i • 1 - A` is invertible, the `i`-th column of `C * P` equals the right
tangential value `Matrix.pencilTransfer 1 A B C (σ i) *ᵥ (fun r ↦ L r i)`. -/
theorem col_mul_eq_pencilTransfer_mulVec {n p q ν K : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [Fintype ν] [DecidableEq ν] [Field K]
    {A : Matrix n n K} {B : Matrix n p K} (C : Matrix q n K)
    {σ : ν → K} {L : Matrix p ν K} {P : Matrix n ν K}
    (hSylv : A * P + B * L = P * Matrix.diagonal σ) {i : ν}
    (hAi : IsUnit (σ i • (1 : Matrix n n K) - A)) :
    (fun r : q ↦ (C * P) r i) =
      Matrix.pencilTransfer 1 A B C (σ i) *ᵥ (fun c : p ↦ L c i) := by
  let e : ν → K := Pi.single i 1
  have hSe : Matrix.diagonal σ *ᵥ e = σ i • e := by
    ext j; by_cases hij : j = i <;> simp [e, hij]
  have hSylv_e := congrArg (· *ᵥ e) hSylv
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hSe, Matrix.mulVec_smul] at hSylv_e
  have hsub : (σ i • (1 : Matrix n n K) - A) *ᵥ (P *ᵥ e) = B *ᵥ (L *ᵥ e) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add]
    exact hSylv_e.symm.trans (add_comm _ _)
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hAi
  have hPe : P *ᵥ e = (σ i • (1 : Matrix n n K) - A)⁻¹ *ᵥ (B *ᵥ (L *ᵥ e)) := by
    calc
      P *ᵥ e = ((σ i • (1 : Matrix n n K) - A)⁻¹ * (σ i • (1 : Matrix n n K) - A)) *ᵥ (P *ᵥ e) := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (σ i • (1 : Matrix n n K) - A)⁻¹ *ᵥ (B *ᵥ (L *ᵥ e)) := by
        rw [← Matrix.mulVec_mulVec, hsub]
  have hCPe : (C * P) *ᵥ e = Matrix.pencilTransfer 1 A B C (σ i) *ᵥ (L *ᵥ e) := by
    rw [← Matrix.mulVec_mulVec, hPe, Matrix.pencilTransfer_def, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
  ext r
  have hr := congrFun hCPe r
  have hLe : L *ᵥ e = fun c ↦ L c i := by ext c; simp [e]
  rw [hLe] at hr
  simpa [e] using hr

/-- **MIMO reduced-family right tangential interpolation**: for any gain `G : Matrix ν p K` such
that `σ i • 1 - (Matrix.diagonal σ - G * L)` is invertible alongside `σ i • 1 - A`, the reduced
model `(Matrix.diagonal σ - G * L, G, C * P)` matches the right tangential value
`Matrix.pencilTransfer 1 A B C (σ i) *ᵥ (fun c ↦ L c i)` at `σ i`. -/
theorem pencilTransfer_redMod_mulVec_col {n p q ν K : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [Fintype ν] [DecidableEq ν] [Field K]
    {A : Matrix n n K} {B : Matrix n p K} (C : Matrix q n K)
    {σ : ν → K} {L : Matrix p ν K} (G : Matrix ν p K) {P : Matrix n ν K}
    (hSylv : A * P + B * L = P * Matrix.diagonal σ) {i : ν}
    (hAi : IsUnit (σ i • (1 : Matrix n n K) - A))
    (hFi : IsUnit (σ i • (1 : Matrix ν ν K) - (Matrix.diagonal σ - G * L))) :
    Matrix.pencilTransfer 1 (Matrix.diagonal σ - G * L) G (C * P) (σ i) *ᵥ
        (fun c : p ↦ L c i) =
      Matrix.pencilTransfer 1 A B C (σ i) *ᵥ (fun c : p ↦ L c i) := by
  have hSylv1 : (Matrix.diagonal σ - G * L) * (1 : Matrix ν ν K) + G * L =
      (1 : Matrix ν ν K) * Matrix.diagonal σ := by
    rw [Matrix.mul_one, Matrix.one_mul, sub_add_cancel]
  rw [← col_mul_eq_pencilTransfer_mulVec (C * P) hSylv1 hFi, Matrix.mul_one,
    col_mul_eq_pencilTransfer_mulVec C hSylv hAi]

end MIMOTangential

end FirstOrderMomentMatching

end Papers.arxiv_2305_01254
