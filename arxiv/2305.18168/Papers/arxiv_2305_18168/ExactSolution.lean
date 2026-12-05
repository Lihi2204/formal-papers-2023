module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umpon Jairuk, Sikarin Yoo-Kong,
   "One-parameter discrete-time Calogero-Moser system", arXiv:2305.18168 (v1),
   https://arxiv.org/abs/2305.18168v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2305_18168.LaxSystem
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact solution construction and spectral analysis for the discrete Calogero–Moser system

This module formalizes Section 5 of Umpon Jairuk and Sikarin Yoo-Kong,
*One-parameter discrete-time Calogero-Moser system* (`arXiv:2305.18168v1`), including the
exact algebraic commutator identities `\label{OCM82}` and `\label{OCM84}`, the repaired
`p`-shifted matrix equations for `\label{OCM85}`–`\label{OCM86}`, the conjugation recursion
`\label{OCM11}`–`\label{OCM13}`, the `λ → 0` Nijhoff–Pang limit `\label{OCM1311}`, rigid
spectral invariance under conjugation plus scalar shift, and counterexamples to the
unrepaired assumptions along non-rigid trajectories.

## Main declarations

- `diagPosMatrix`, `allOnesMatrix`: the diagonal particle-position matrix `\boldsymbol{X}`
  and all-ones rank-one matrix `\boldsymbol{E}`.
- `ocm82_spatial_commutator`, `ocm84_temporal_commutator`: `\label{OCM82}` and `\label{OCM84}`.
- `repaired_ocm85_eq`, `repaired_ocm86_eq`: exact `p`-shifted relations
  `(L̃_λ - M) * E = p • E` and `E * (L_λ - M) = p • E`.
- `repaired_conjugation_step`, `ocm11_step`, `ocm11_iter`, `ocm13_commuting_iter`,
  `ocm13_shifted_iter`: step-by-step conjugation derivation and closed forms.
- `ocm13_limit_zero`, `tendsto_ocm13_zero`: the `λ → 0` Nijhoff–Pang limit `\label{OCM1311}`.
- `charpoly_rigid_spectrum_of_ocm13`: characteristic polynomial and trace laws for
  `Y = P⁻¹ * Y₀ * P + c • 1`.
- `ocm85_ocm86_nonzero_p_counterexample`, `ocm812_transpose_assumption_false`,
  `ocm13_nonrigid_trajectory_false`: disproofs of `\label{OCM85}`, the
  unproved `U⁻¹ E U_t = U_t⁻¹ E U` claim (`main.tex:745`), and `\label{OCM13}` on valid
  non-rigid trajectories.

## Source correspondence

- `main.tex`, Section 5 (`\label{ES}`, Eqs. `\label{OCM82}`–
  `\label{OCM1311}`).

## Formalization Notes

- Eqs. `\label{OCM85}` and `\label{OCM86}` omit the separation constant `p` (`repaired_ocm85_eq`,
  `repaired_ocm86_eq`, `ocm85_ocm86_nonzero_p_counterexample`).
- The identity `U⁻¹ E U_t = U_t⁻¹ E U` (`main.tex:745`) is false in general and even fails
  for invertible matrices with `U_t U⁻¹ = M` (`ocm812_transpose_assumption_false`).
- Eq. `\label{OCM13}` (`main.tex:780`) fails along valid non-rigid trajectories of
  `oneParamDiscreteCMEq` (`ocm13_nonrigid_trajectory_false`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_18168

section Definitions

/-- Diagonal particle-position matrix `\boldsymbol{X}` (Section 5, `main.tex:699`). -/
def diagPosMatrix {K : Type*} [Zero K] (N : ℕ) (x : Fin N → K) :
    Matrix (Fin N) (Fin N) K :=
  Matrix.diagonal x

theorem diagPosMatrix_def {K : Type*} [Zero K] (N : ℕ) (x : Fin N → K) :
    diagPosMatrix N x = Matrix.diagonal x := by
  rfl

@[simp]
theorem diagPosMatrix_apply {K : Type*} [Zero K] (N : ℕ) (x : Fin N → K) (i j : Fin N) :
    diagPosMatrix N x i j = if i = j then x i else 0 := by
  rw [diagPosMatrix_def, Matrix.diagonal_apply]

/-- Rank-one all-ones matrix `\boldsymbol{E}` (Section 5, `main.tex:699`). -/
def allOnesMatrix {K : Type*} [One K] (N : ℕ) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun _ _ ↦ 1

theorem allOnesMatrix_def {K : Type*} [One K] (N : ℕ) :
    (allOnesMatrix N : Matrix (Fin N) (Fin N) K) = Matrix.of fun _ _ ↦ 1 := by
  rfl

@[simp]
theorem allOnesMatrix_apply {K : Type*} [One K] (N : ℕ) (i j : Fin N) :
    (allOnesMatrix N : Matrix (Fin N) (Fin N) K) i j = 1 := by
  rfl

end Definitions

section LaxMatrixIdentities

variable {K : Type*} [Field K]

/-- Spatial commutator identity `X * L_λ - L_λ * X + λ • L_λ = E` (Eq. `\label{OCM82}`). -/
theorem ocm82_spatial_commutator {N : ℕ} {lam : K} {x : Fin N → K}
    (hx : ∀ i j : Fin N, x i - x j + lam ≠ 0) :
    diagPosMatrix N x * spatialLaxMatrix N lam x -
        spatialLaxMatrix N lam x * diagPosMatrix N x +
        lam • spatialLaxMatrix N lam x = allOnesMatrix N := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    diagPosMatrix_apply, spatialLaxMatrix_apply, allOnesMatrix_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp only [↓reduceIte]
  have hne := hx i j
  field_simp [hne]

/-- Temporal commutator identity `X_t * M - M * X = E` (Eq. `\label{OCM84}`). -/
theorem ocm84_temporal_commutator {N : ℕ} {x xt : Fin N → K}
    (hxt : ∀ i j : Fin N, xt i - x j ≠ 0) :
    diagPosMatrix N xt * temporalLaxMatrix N x xt -
        temporalLaxMatrix N x xt * diagPosMatrix N x = allOnesMatrix N := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, diagPosMatrix_apply,
    temporalLaxMatrix_apply, allOnesMatrix_apply]
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp only [↓reduceIte]
  have hne := hxt i j
  field_simp [hne]

/-- Repaired Eq. `\label{OCM85}`: `(L̃_λ - M) * E = p • E` whenever the backward separation
parameter `backwardSeparationParam N lam x xt` is constant with value `p`. -/
theorem repaired_ocm85_eq {N : ℕ} {lam p : K} {x xt : Fin N → K}
    (hbwd : ∀ i : Fin N, backwardSeparationParam N lam x xt i = p) :
    (spatialLaxMatrix N lam xt - temporalLaxMatrix N x xt) * allOnesMatrix N =
      p • allOnesMatrix N := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, spatialLaxMatrix_apply,
    temporalLaxMatrix_apply, allOnesMatrix_apply, mul_one, smul_eq_mul]
  simpa [backwardSeparationParam_def] using hbwd i

/-- Repaired Eq. `\label{OCM86}`: `E * (L_λ - M) = p • E` whenever the forward separation
parameter `forwardSeparationParam N lam x xt` is constant with value `p`. -/
theorem repaired_ocm86_eq {N : ℕ} {lam p : K} {x xt : Fin N → K}
    (hfwd : ∀ l : Fin N, forwardSeparationParam N lam x xt l = p) :
    allOnesMatrix N * (spatialLaxMatrix N lam x - temporalLaxMatrix N x xt) =
      p • allOnesMatrix N := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, allOnesMatrix_apply,
    spatialLaxMatrix_apply, temporalLaxMatrix_apply, one_mul, smul_eq_mul, mul_one]
  have hj := hfwd j
  rw [forwardSeparationParam_def] at hj
  rw [← hj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : x j - xt k = -(xt k - x j) := by ring
  have h2 : x j - x k - lam = -(x k - x j + lam) := by ring
  rw [h1, h2, inv_neg, inv_neg]
  ring

/-- Unshifted Eq. `\label{OCM85}` when `p = 0`. -/
theorem ocm85_of_zero_param {N : ℕ} {lam : K} {x xt : Fin N → K}
    (hbwd : ∀ i : Fin N, backwardSeparationParam N lam x xt i = 0) :
    (spatialLaxMatrix N lam xt - temporalLaxMatrix N x xt) * allOnesMatrix N = 0 := by
  simpa using repaired_ocm85_eq hbwd

/-- Unshifted Eq. `\label{OCM86}` when `p = 0`. -/
theorem ocm86_of_zero_param {N : ℕ} {lam : K} {x xt : Fin N → K}
    (hfwd : ∀ l : Fin N, forwardSeparationParam N lam x xt l = 0) :
    allOnesMatrix N * (spatialLaxMatrix N lam x - temporalLaxMatrix N x xt) = 0 := by
  simpa using repaired_ocm86_eq hfwd

end LaxMatrixIdentities

section ConjugationAndClosedForm

variable {K : Type*} [Field K]

private lemma mul_inv_of_isUnit {N : ℕ} {A : Matrix (Fin N) (Fin N) K} (hA : IsUnit A) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma inv_mul_of_isUnit {N : ℕ} {A : Matrix (Fin N) (Fin N) K} (hA : IsUnit A) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private lemma inv_one_mat {N : ℕ} :
    (1 : Matrix (Fin N) (Fin N) K)⁻¹ = 1 := by
  simp

private lemma mul_inv_rev_of_isUnit {N : ℕ} {A B : Matrix (Fin N) (Fin N) K}
    (hA : IsUnit A) (hB : IsUnit B) : (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  have hAB : IsUnit (A * B) := hA.mul hB
  have hid : (A * B) * (B⁻¹ * A⁻¹) = 1 := by
    calc (A * B) * (B⁻¹ * A⁻¹)
        = A * (B * B⁻¹) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A * 1 * A⁻¹ := by rw [mul_inv_of_isUnit hB]
      _ = A * A⁻¹ := by rw [Matrix.mul_one]
      _ = 1 := mul_inv_of_isUnit hA
  have hinv := congrArg ((A * B)⁻¹ * ·) hid
  rw [← Matrix.mul_assoc, inv_mul_of_isUnit hAB, Matrix.one_mul, Matrix.mul_one] at hinv
  exact hinv.symm

/-- Conjugated temporal difference relation `Y_t - Y = U_t⁻¹ * E * U` (Eq. `\label{OCM87}`). -/
theorem ocm87_of_ocm84 {N : ℕ} {X X_t M E U U_t : Matrix (Fin N) (Fin N) K}
    (hU : IsUnit U) (hUt : IsUnit U_t) (hM : M = U_t * U⁻¹)
    (h84 : X_t * M - M * X = E) :
    U_t⁻¹ * X_t * U_t - U⁻¹ * X * U = U_t⁻¹ * E * U := by
  have h := congrArg (fun A ↦ U_t⁻¹ * A * U) h84
  rw [hM] at h
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] at h
  have hU_inv : U⁻¹ * U = 1 := inv_mul_of_isUnit hU
  have hUt_inv : U_t⁻¹ * U_t = 1 := inv_mul_of_isUnit hUt
  rw [hU_inv, Matrix.mul_one, ← Matrix.mul_assoc U_t⁻¹ U_t, hUt_inv, Matrix.one_mul] at h
  simpa only [Matrix.mul_assoc] using h

/-- Conjugated spatial commutator relation `Y * Λ - Λ * Y + λ • Λ = U⁻¹ * E * U`
(Eq. `\label{OCM88}`). -/
theorem ocm88_of_ocm82 {N : ℕ} {lam : K} {X L E U Λ : Matrix (Fin N) (Fin N) K}
    (hU : IsUnit U) (hL : L = U * Λ * U⁻¹)
    (h82 : X * L - L * X + lam • L = E) :
    (U⁻¹ * X * U) * Λ - Λ * (U⁻¹ * X * U) + lam • Λ = U⁻¹ * E * U := by
  have h := congrArg (fun A ↦ U⁻¹ * A * U) h82
  rw [hL] at h
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] at h
  have hcancel : ∀ A : Matrix (Fin N) (Fin N) K, U⁻¹ * (U * A) = A := fun A ↦ by
    rw [← Matrix.mul_assoc, inv_mul_of_isUnit hU, Matrix.one_mul]
  rw [inv_mul_of_isUnit hU, Matrix.mul_one, hcancel, hcancel] at h
  simpa only [Matrix.mul_assoc] using h

/-- Repaired `\label{OCM89}` for general `p`: from `(L_t - M) * E = p • E`, deduce
`U⁻¹ * E * U = (Λ - p • 1) * (U_t⁻¹ * E * U)`. -/
theorem repaired_ocm89_of_ocm85 {N : ℕ} {p : K} {L_t M E U U_t Λ : Matrix (Fin N) (Fin N) K}
    (hUt : IsUnit U_t) (hM : M = U_t * U⁻¹) (hLt : L_t = U_t * Λ * U_t⁻¹)
    (h85 : (L_t - M) * E = p • E) :
    U⁻¹ * E * U = (Λ - p • 1) * (U_t⁻¹ * E * U) := by
  have h := congrArg (fun A ↦ U_t⁻¹ * A * U) h85
  rw [hLt, hM] at h
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc] at h
  have hcancel : ∀ A : Matrix (Fin N) (Fin N) K, U_t⁻¹ * (U_t * A) = A := fun A ↦ by
    rw [← Matrix.mul_assoc, inv_mul_of_isUnit hUt, Matrix.one_mul]
  rw [hcancel, hcancel] at h
  have h2 : U⁻¹ * (E * U) = Λ * (U_t⁻¹ * (E * U)) - p • (U_t⁻¹ * (E * U)) := by
    rw [sub_eq_iff_eq_add, add_comm] at h
    exact eq_sub_of_add_eq h.symm
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  simpa only [Matrix.mul_assoc] using h2

/-- Repaired `\label{OCM811}` for general `p`: from `E * (L - M) = p • E`, deduce
`U⁻¹ * E * U_t = U⁻¹ * E * U * (Λ - p • 1)`. -/
theorem repaired_ocm811_of_ocm86 {N : ℕ} {p : K} {L M E U U_t Λ : Matrix (Fin N) (Fin N) K}
    (hU : IsUnit U) (hM : M = U_t * U⁻¹) (hL : L = U * Λ * U⁻¹)
    (h86 : E * (L - M) = p • E) :
    U⁻¹ * E * U_t = U⁻¹ * E * U * (Λ - p • 1) := by
  have h := congrArg (fun A ↦ U⁻¹ * A * U) h86
  rw [hL, hM] at h
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc] at h
  simp only [inv_mul_of_isUnit hU, Matrix.mul_one] at h
  have h2 : U⁻¹ * (E * U_t) = U⁻¹ * (E * (U * Λ)) - p • (U⁻¹ * (E * U)) := by
    rw [sub_eq_iff_eq_add, add_comm] at h
    exact eq_sub_of_add_eq h.symm
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  simpa only [Matrix.mul_assoc] using h2

/-- Repaired `\label{OCM812}` under the symmetry hypothesis `U⁻¹ * E * U_t = U_t⁻¹ * E * U`. -/
theorem repaired_ocm812_of_sym {N : ℕ} {p : K} {L M E U U_t Λ : Matrix (Fin N) (Fin N) K}
    (hU : IsUnit U) (hM : M = U_t * U⁻¹) (hL : L = U * Λ * U⁻¹)
    (h86 : E * (L - M) = p • E) (hsym : U⁻¹ * E * U_t = U_t⁻¹ * E * U) :
    U_t⁻¹ * E * U = U⁻¹ * E * U * (Λ - p • 1) := by
  rw [← hsym]
  exact repaired_ocm811_of_ocm86 hU hM hL h86

/-- Repaired `\label{OCM9}` under the symmetry hypothesis `U⁻¹ * E * U_t = U_t⁻¹ * E * U`:
`Y_t - Y = U⁻¹ * E * U * (Λ - p • 1)`. -/
theorem repaired_ocm9_of_sym {N : ℕ} {p : K} {X X_t L M E U U_t Λ : Matrix (Fin N) (Fin N) K}
    (hU : IsUnit U) (hUt : IsUnit U_t) (hM : M = U_t * U⁻¹) (hL : L = U * Λ * U⁻¹)
    (h84 : X_t * M - M * X = E) (h86 : E * (L - M) = p • E)
    (hsym : U⁻¹ * E * U_t = U_t⁻¹ * E * U) :
    U_t⁻¹ * X_t * U_t - U⁻¹ * X * U = U⁻¹ * E * U * (Λ - p • 1) := by
  rw [ocm87_of_ocm84 hU hUt hM h84]
  exact repaired_ocm812_of_sym hU hM hL h86 hsym

/-- Repaired general-`p` conjugation step (Section 5, Eqs. `\label{OCM87}`–`\label{OCM11}`):
derives `\label{OCM87}`, the `p`-shifted `\label{OCM89}`, and the exact
evolution `Y_t = (Λ - p • 1)⁻¹ * Y * (Λ - p • 1) + lam • ((Λ - p • 1)⁻¹ * Λ)`. -/
theorem repaired_conjugation_step {N : ℕ} {lam p : K}
    {X X_t L L_t M E U U_t Λ : Matrix (Fin N) (Fin N) K}
    (hU : IsUnit U) (hUt : IsUnit U_t) (hpΛ : IsUnit (Λ - p • 1))
    (hM : M = U_t * U⁻¹) (hL : L = U * Λ * U⁻¹) (hLt : L_t = U_t * Λ * U_t⁻¹)
    (h82 : X * L - L * X + lam • L = E) (h84 : X_t * M - M * X = E)
    (h85 : (L_t - M) * E = p • E) :
    let Y := U⁻¹ * X * U
    let Y_t := U_t⁻¹ * X_t * U_t
    Y_t - Y = U_t⁻¹ * E * U ∧
      Y * Λ - Λ * Y + lam • Λ = U⁻¹ * E * U ∧
      U⁻¹ * E * U = (Λ - p • 1) * (U_t⁻¹ * E * U) ∧
      Y_t = (Λ - p • 1)⁻¹ * Y * (Λ - p • 1) + lam • ((Λ - p • 1)⁻¹ * Λ) := by
  dsimp only
  have h87 := ocm87_of_ocm84 hU hUt hM h84
  have h88 := ocm88_of_ocm82 hU hL h82
  have h89 := repaired_ocm89_of_ocm85 hUt hM hLt h85
  refine ⟨h87, h88, h89, ?_⟩
  have hcomb : (U⁻¹ * X * U) * Λ - Λ * (U⁻¹ * X * U) + lam • Λ =
      (Λ - p • 1) * (U_t⁻¹ * X_t * U_t - U⁻¹ * X * U) := by
    rw [h88, h89, h87]
  have hexp : (Λ - p • 1) * (U_t⁻¹ * X_t * U_t) =
      (U⁻¹ * X * U) * (Λ - p • 1) + lam • Λ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul] at hcomb ⊢
    apply sub_eq_zero.mp
    calc (Λ * (U_t⁻¹ * X_t * U_t) - p • (U_t⁻¹ * X_t * U_t)) -
          ((U⁻¹ * X * U) * Λ - p • (U⁻¹ * X * U) + lam • Λ)
        = ((Λ * (U_t⁻¹ * X_t * U_t) - p • (U_t⁻¹ * X_t * U_t)) -
            (Λ * (U⁻¹ * X * U) - p • (U⁻¹ * X * U))) -
          ((U⁻¹ * X * U) * Λ - Λ * (U⁻¹ * X * U) + lam • Λ) := by abel
      _ = 0 := by rw [← hcomb]; abel
  have hmul := congrArg ((Λ - p • 1)⁻¹ * ·) hexp
  rw [← Matrix.mul_assoc, inv_mul_of_isUnit hpΛ, Matrix.one_mul, Matrix.mul_add,
    ← Matrix.mul_assoc, Matrix.mul_smul] at hmul
  exact hmul

/-- Single-step conjugation evolution `Y_t = Λ⁻¹ * Y * Λ + λ • 1` (Eq. `\label{OCM11}`)
obtained from `repaired_conjugation_step` when `p = 0`. -/
theorem ocm11_step {N : ℕ} {lam : K}
    {X X_t L L_t M E U U_t Λ : Matrix (Fin N) (Fin N) K}
    (hU : IsUnit U) (hUt : IsUnit U_t) (hΛ : IsUnit Λ)
    (hM : M = U_t * U⁻¹) (hL : L = U * Λ * U⁻¹) (hLt : L_t = U_t * Λ * U_t⁻¹)
    (h82 : X * L - L * X + lam • L = E) (h84 : X_t * M - M * X = E)
    (h85 : (L_t - M) * E = 0) :
    U_t⁻¹ * X_t * U_t = Λ⁻¹ * (U⁻¹ * X * U) * Λ + lam • 1 := by
  have hpΛ : IsUnit (Λ - (0 : K) • 1) := by simpa using hΛ
  have h85' : (L_t - M) * E = (0 : K) • E := by simpa using h85
  have hstep := (repaired_conjugation_step hU hUt hpΛ hM hL hLt h82 h84 h85').2.2.2
  simp only [zero_smul, sub_zero] at hstep
  rwa [inv_mul_of_isUnit hΛ] at hstep

/-- Iterated `n`-step closed form (Eq. `\label{OCM11}` / `\label{OCM12}`):
`Y n = (Λ ^ n)⁻¹ * Y 0 * (Λ ^ n) + (n : K) • (lam • 1)`. -/
theorem ocm11_iter {N : ℕ} {lam : K} {Λ : Matrix (Fin N) (Fin N) K}
    (hΛ : IsUnit Λ) (Y : ℕ → Matrix (Fin N) (Fin N) K)
    (hstep : ∀ n : ℕ, Y (n + 1) = Λ⁻¹ * Y n * Λ + lam • 1) :
    ∀ n : ℕ, Y n = (Λ ^ n)⁻¹ * Y 0 * (Λ ^ n) + (n : K) • (lam • 1) := by
  intro n
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [hstep n, ih]
    have hpow : IsUnit (Λ ^ n) := hΛ.pow n
    have hmul : (Λ ^ (n + 1))⁻¹ = Λ⁻¹ * (Λ ^ n)⁻¹ := by
      rw [pow_succ]
      exact mul_inv_rev_of_isUnit hpow hΛ
    have hconj : Λ⁻¹ * ((n : K) • (lam • (1 : Matrix (Fin N) (Fin N) K)) * Λ) =
        (n : K) • (lam • 1) := by
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.one_mul, inv_mul_of_isUnit hΛ]
    rw [hmul, pow_succ]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rw [hconj, add_assoc]
    congr 1
    rw [Nat.cast_succ, add_smul, one_smul]

/-- Commuting two-parameter `(n, m)` closed form (generalizing Eq. `\label{OCM13}`):
for commuting invertible `A, B`,
`Y n m = (A ^ n)⁻¹ * (B ^ m)⁻¹ * Y 0 0 * (B ^ m) * (A ^ n) + ((n + m : ℕ) : K) • (lam • 1)`. -/
theorem ocm13_commuting_iter {N : ℕ} {lam : K} {A B : Matrix (Fin N) (Fin N) K}
    (hA : IsUnit A) (hB : IsUnit B) (hcomm : A * B = B * A)
    (Y : ℕ → ℕ → Matrix (Fin N) (Fin N) K)
    (hstep_n : ∀ n m : ℕ, Y (n + 1) m = A⁻¹ * Y n m * A + lam • 1)
    (hstep_m : ∀ n m : ℕ, Y n (m + 1) = B⁻¹ * Y n m * B + lam • 1) :
    ∀ n m : ℕ,
      Y n m =
        (A ^ n)⁻¹ * (B ^ m)⁻¹ * Y 0 0 * (B ^ m) * (A ^ n) +
          ((n + m : ℕ) : K) • (lam • 1) := by
  intro n m
  have hn := ocm11_iter hA (fun k ↦ Y k 0) (fun k ↦ hstep_n k 0) n
  have hm := ocm11_iter hB (fun k ↦ Y n k) (fun k ↦ hstep_m n k) m
  rw [hm, hn]
  have hAn : IsUnit (A ^ n) := hA.pow n
  have hBm : IsUnit (B ^ m) := hB.pow m
  have hcomm_pow : A ^ n * B ^ m = B ^ m * A ^ n := Commute.pow_pow hcomm n m
  have hcomm_inv : (B ^ m)⁻¹ * (A ^ n)⁻¹ = (A ^ n)⁻¹ * (B ^ m)⁻¹ := by
    rw [← mul_inv_rev_of_isUnit hAn hBm, hcomm_pow, mul_inv_rev_of_isUnit hBm hAn]
  have hconj : (B ^ m)⁻¹ * ((n : K) • (lam • (1 : Matrix (Fin N) (Fin N) K)) * (B ^ m)) =
      (n : K) • (lam • 1) := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.one_mul, inv_mul_of_isUnit hBm]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [hconj, add_assoc]
  congr 1
  · calc (B ^ m)⁻¹ * ((A ^ n)⁻¹ * (Y 0 0 * (A ^ n * B ^ m)))
        = ((B ^ m)⁻¹ * (A ^ n)⁻¹) * Y 0 0 * (A ^ n * B ^ m) := by
          simp only [Matrix.mul_assoc]
      _ = ((A ^ n)⁻¹ * (B ^ m)⁻¹) * Y 0 0 * (B ^ m * A ^ n) := by
          rw [hcomm_inv, hcomm_pow]
      _ = (A ^ n)⁻¹ * ((B ^ m)⁻¹ * (Y 0 0 * (B ^ m * A ^ n))) := by
          simp only [Matrix.mul_assoc]
  · rw [Nat.cast_add, add_smul, add_comm]

/-- Specialization of `ocm13_commuting_iter` to `A = p • 1 + Λ` and `B = q • 1 + Λ`
(Eq. `\label{OCM13}`). -/
theorem ocm13_shifted_iter {N : ℕ} {lam p q : K} {Λ : Matrix (Fin N) (Fin N) K}
    (hp : IsUnit (p • 1 + Λ)) (hq : IsUnit (q • 1 + Λ))
    (Y : ℕ → ℕ → Matrix (Fin N) (Fin N) K)
    (hstep_n : ∀ n m : ℕ, Y (n + 1) m = (p • 1 + Λ)⁻¹ * Y n m * (p • 1 + Λ) + lam • 1)
    (hstep_m : ∀ n m : ℕ, Y n (m + 1) = (q • 1 + Λ)⁻¹ * Y n m * (q • 1 + Λ) + lam • 1) :
    ∀ n m : ℕ,
      Y n m =
        ((p • 1 + Λ) ^ n)⁻¹ * ((q • 1 + Λ) ^ m)⁻¹ * Y 0 0 *
            ((q • 1 + Λ) ^ m) * ((p • 1 + Λ) ^ n) +
          ((n + m : ℕ) : K) • (lam • 1) := by
  have hcomm : (p • 1 + Λ) * (q • 1 + Λ) = (q • 1 + Λ) * (p • 1 + Λ) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    simp only [smul_add, smul_smul, mul_comm p q]
    abel
  exact ocm13_commuting_iter hp hq hcomm Y hstep_n hstep_m

/-- Nijhoff–Pang `λ = 0` specialization of Eq. `\label{OCM13}` (Eq. `\label{OCM1311}`). -/
theorem ocm13_limit_zero {N : ℕ} {p q : K} {Λ : Matrix (Fin N) (Fin N) K}
    (hp : IsUnit (p • 1 + Λ)) (hq : IsUnit (q • 1 + Λ))
    (Y : ℕ → ℕ → Matrix (Fin N) (Fin N) K)
    (hstep_n : ∀ n m : ℕ, Y (n + 1) m = (p • 1 + Λ)⁻¹ * Y n m * (p • 1 + Λ))
    (hstep_m : ∀ n m : ℕ, Y n (m + 1) = (q • 1 + Λ)⁻¹ * Y n m * (q • 1 + Λ)) :
    ∀ n m : ℕ,
      Y n m =
        ((p • 1 + Λ) ^ n)⁻¹ * ((q • 1 + Λ) ^ m)⁻¹ * Y 0 0 *
          ((q • 1 + Λ) ^ m) * ((p • 1 + Λ) ^ n) := by
  intro n m
  have h := ocm13_shifted_iter (lam := (0 : K)) hp hq Y
    (fun a b ↦ by simpa using hstep_n a b) (fun a b ↦ by simpa using hstep_m a b) n m
  simpa using h

/-- Continuous `λ → 0` limit of Eq. `\label{OCM13}` entrywise over `ℝ`, recovering
Eq. `\label{OCM1311}`. -/
theorem tendsto_ocm13_zero {N : ℕ} (p q : ℝ) (Λ Y₀ : Matrix (Fin N) (Fin N) ℝ)
    (n m : ℕ) (i j : Fin N) :
    Filter.Tendsto
      (fun lam : ℝ ↦
        (((p • 1 + Λ) ^ n)⁻¹ * ((q • 1 + Λ) ^ m)⁻¹ * Y₀ *
            ((q • 1 + Λ) ^ m) * ((p • 1 + Λ) ^ n) +
          ((n + m : ℕ) : ℝ) • (lam • (1 : Matrix (Fin N) (Fin N) ℝ))) i j)
      (nhds 0)
      (nhds ((((p • 1 + Λ) ^ n)⁻¹ * ((q • 1 + Λ) ^ m)⁻¹ * Y₀ *
          ((q • 1 + Λ) ^ m) * ((p • 1 + Λ) ^ n)) i j)) := by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hlim : Filter.Tendsto
      (fun lam : ℝ ↦ ((n + m : ℕ) : ℝ) * (lam * (1 : Matrix (Fin N) (Fin N) ℝ) i j))
      (nhds 0)
      (nhds (((n + m : ℕ) : ℝ) * ((0 : ℝ) * (1 : Matrix (Fin N) (Fin N) ℝ) i j))) :=
    tendsto_const_nhds.mul (Filter.tendsto_id.mul tendsto_const_nhds)
  simpa using tendsto_const_nhds.add hlim

/-- Rigid spectral shift law for matrices of the form `Y = P⁻¹ * Y₀ * P + c • 1` (`IsUnit P`):
the characteristic polynomial shifts by `-c` (`Y.charpoly = Y₀.charpoly.comp (X - C c)`) and
the trace shifts by `(N : K) * c`. -/
theorem charpoly_rigid_spectrum_of_ocm13 {N : ℕ} {Y Y₀ P : Matrix (Fin N) (Fin N) K} {c : K}
    (hP : IsUnit P) (hY : Y = P⁻¹ * Y₀ * P + c • 1) :
    Y.charpoly = Y₀.charpoly.comp (Polynomial.X - Polynomial.C c) ∧
      Y.trace = Y₀.trace + (N : K) * c := by
  constructor
  · have hsc : c • (1 : Matrix (Fin N) (Fin N) K) = -Matrix.scalar (Fin N) (-c) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    rw [hY, hsc, ← sub_eq_add_neg, Matrix.charpoly_sub_scalar]
    have hconj : (P⁻¹ * Y₀ * P).charpoly = Y₀.charpoly := by
      have hc := Matrix.charpoly_units_conj' hP.unit Y₀
      simpa [IsUnit.unit_spec] using hc
    rw [hconj, Polynomial.C_neg, ← sub_eq_add_neg]
  · rw [hY, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, mul_comm c (N : K)]
    congr 1
    calc (P⁻¹ * Y₀ * P).trace
        = (P * (P⁻¹ * Y₀)).trace := Matrix.trace_mul_comm (P⁻¹ * Y₀) P
      _ = ((P * P⁻¹) * Y₀).trace := by rw [Matrix.mul_assoc]
      _ = Y₀.trace := by rw [mul_inv_of_isUnit hP, Matrix.one_mul]

end ConjugationAndClosedForm

section CounterexamplesAndDisproofs

/-- **Refuted Claim (Unshifted `\label{OCM85}`–`\label{OCM86}` fail when `p ≠ 0`)**:
For the non-rigid `N = 2`, `λ = 3` configuration `x = ![0, 1]`, `xt = ![-2, -3]`,
`M = temporalLaxMatrix 2 x xt` is invertible and both separation parameters equal `17/12 ≠ 0`,
so `(L̃_λ - M) * E ≠ 0` and `E * (L_λ - M) ≠ 0`. -/
theorem ocm85_ocm86_nonzero_p_counterexample :
    let x : Fin 2 → ℝ := ![0, 1]
    let xt : Fin 2 → ℝ := ![-2, -3]
    x 0 ≠ x 1 ∧
      xt 0 ≠ xt 1 ∧
      xt 0 - x 0 ≠ xt 1 - x 1 ∧
      IsUnit (temporalLaxMatrix 2 x xt) ∧
      (∀ i : Fin 2, backwardSeparationParam 2 (3 : ℝ) x xt i = 17 / 12) ∧
      (∀ l : Fin 2, forwardSeparationParam 2 (3 : ℝ) x xt l = 17 / 12) ∧
      (spatialLaxMatrix 2 (3 : ℝ) xt - temporalLaxMatrix 2 x xt) * allOnesMatrix 2 ≠ 0 ∧
      allOnesMatrix 2 * (spatialLaxMatrix 2 (3 : ℝ) x - temporalLaxMatrix 2 x xt) ≠ 0 := by
  dsimp only
  have hbwd : ∀ i : Fin 2, backwardSeparationParam 2 (3 : ℝ) ![0, 1] ![-2, -3] i = 17 / 12 := by
    intro i; fin_cases i <;> simp [backwardSeparationParam_def, Fin.sum_univ_two] <;> norm_num
  have hfwd : ∀ l : Fin 2, forwardSeparationParam 2 (3 : ℝ) ![0, 1] ![-2, -3] l = 17 / 12 := by
    intro l; fin_cases l <;> simp [forwardSeparationParam_def, Fin.sum_univ_two] <;> norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, hbwd, hfwd, ?_, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    simp [temporalLaxMatrix_apply]; norm_num
  · rw [repaired_ocm85_eq hbwd]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [allOnesMatrix_apply] at h00
  · rw [repaired_ocm86_eq hfwd]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [allOnesMatrix_apply] at h00

/-- **Refuted Claim (Unproved symmetry `U⁻¹ E U_t = U_t⁻¹ E U` at `main.tex:745`)**:
1. Explicit invertible `2 × 2` matrices `U = 1` and
   `U_t = Matrix.of (fun i j ↦ if i = 0 ∨ j = 1 then 1 else 0)`
   violate `U⁻¹ * E * U_t = U_t⁻¹ * E * U`.
2. Even for `M = temporalLaxMatrix 2 ![0, 1] ![-2, -3]`, NO invertible `U, U_t` with
   `M = U_t * U⁻¹` can satisfy `U⁻¹ * E * U_t = U_t⁻¹ * E * U`. -/
theorem ocm812_transpose_assumption_false :
    (let U : Matrix (Fin 2) (Fin 2) ℝ := 1
     let U_t : Matrix (Fin 2) (Fin 2) ℝ :=
       Matrix.of fun i j : Fin 2 ↦ if i = 0 ∨ j = 1 then 1 else 0
     IsUnit U ∧ IsUnit U_t ∧
       U⁻¹ * allOnesMatrix 2 * U_t ≠ U_t⁻¹ * allOnesMatrix 2 * U) ∧
    (let M := temporalLaxMatrix 2 (![0, 1] : Fin 2 → ℝ) ![-2, -3]
     IsUnit M ∧
       ∀ U U_t : Matrix (Fin 2) (Fin 2) ℝ, IsUnit U → IsUnit U_t →
         M = U_t * U⁻¹ →
         U⁻¹ * allOnesMatrix 2 * U_t ≠ U_t⁻¹ * allOnesMatrix 2 * U) := by
  refine ⟨?_, ?_⟩
  · intro U U_t
    let U_t_inv : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then -1 else if i = j then 1 else 0
    refine ⟨isUnit_one, ?_, ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
      simp [U_t]
    · have hUt_unit : IsUnit U_t := by
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
        simp [U_t]
      have hmul : U_t * U_t_inv = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [U_t, U_t_inv, Matrix.mul_apply, Fin.sum_univ_two]
      have hUt_inv : U_t⁻¹ = U_t_inv := by
        have hin := congrArg (U_t⁻¹ * ·) hmul
        rw [← Matrix.mul_assoc, inv_mul_of_isUnit hUt_unit, Matrix.one_mul, Matrix.mul_one] at hin
        exact hin.symm
      intro h
      rw [inv_one_mat, hUt_inv] at h
      have h00 := congrFun (congrFun h 0) 0
      simp only [U, U_t, U_t_inv, Matrix.one_mul, Matrix.mul_apply, Fin.sum_univ_two,
        allOnesMatrix_apply, Matrix.of_apply] at h00
      norm_num at h00
  · dsimp only
    let M := temporalLaxMatrix 2 (![0, 1] : Fin 2 → ℝ) ![-2, -3]
    have hM : IsUnit M := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
      simp [M, temporalLaxMatrix_apply]; norm_num
    refine ⟨hM, fun U U_t hU hUt hMU heq ↦ ?_⟩
    have hUt_eq : U_t = M * U := by
      have hm := congrArg (· * U) hMU
      rw [Matrix.mul_assoc, inv_mul_of_isUnit hU, Matrix.mul_one] at hm
      exact hm.symm
    have hUt_inv : U_t⁻¹ = U⁻¹ * M⁻¹ := by
      rw [hUt_eq]
      exact mul_inv_rev_of_isUnit hM hU
    rw [hUt_inv, hUt_eq] at heq
    have hconj := congrArg (fun A ↦ U * A * U⁻¹) heq
    have hL : U * (U⁻¹ * allOnesMatrix 2 * (M * U)) * U⁻¹ = allOnesMatrix 2 * M := by
      simp only [Matrix.mul_assoc]
      rw [mul_inv_of_isUnit hU, Matrix.mul_one, ← Matrix.mul_assoc U U⁻¹ _,
        mul_inv_of_isUnit hU, Matrix.one_mul]
    have hR : U * (U⁻¹ * M⁻¹ * allOnesMatrix 2 * U) * U⁻¹ = M⁻¹ * allOnesMatrix 2 := by
      simp only [Matrix.mul_assoc]
      rw [mul_inv_of_isUnit hU, Matrix.mul_one, ← Matrix.mul_assoc U U⁻¹ _,
        mul_inv_of_isUnit hU, Matrix.one_mul]
    rw [hL, hR] at hconj
    have hMEM : M * allOnesMatrix 2 * M = allOnesMatrix 2 := by
      calc M * allOnesMatrix 2 * M
          = M * (allOnesMatrix 2 * M) := by rw [Matrix.mul_assoc]
        _ = M * (M⁻¹ * allOnesMatrix 2) := by rw [hconj]
        _ = (M * M⁻¹) * allOnesMatrix 2 := by rw [Matrix.mul_assoc]
        _ = allOnesMatrix 2 := by rw [mul_inv_of_isUnit hM, Matrix.one_mul]
    have h00 := congrFun (congrFun hMEM 0) 0
    simp only [M, Matrix.mul_apply, Fin.sum_univ_two, temporalLaxMatrix_apply,
      allOnesMatrix_apply] at h00
    norm_num at h00

/-- **Refuted Claim (`\label{OCM13}` fails on valid non-rigid trajectories of
`oneParamDiscreteCMEq`)**:
Along the valid non-rigid `oneParamDiscreteCMEq 2 3` trajectory `xm = ![-2, 3]`,
`x0 = ![0, 1]`, `x1 = ![-3, 4]` at `lam = 3`:
`(diagPosMatrix 2 x0).trace = 1` and `(diagPosMatrix 2 x1).trace = 1`, whereas any matrix
of the form `P⁻¹ * (U₀⁻¹ * diagPosMatrix 2 x0 * U₀) * P + (3 : ℝ) • 1` has trace
`1 + 2 * 3 = 7 ≠ 1`. Hence NO invertible `U₀, U₁, P` (including `P = (p + Λ)^n (q + Λ)^m`)
can satisfy Eq. `\label{OCM13}`, nor can pure conjugation `P⁻¹ * Y₀ * P` hold (as
`det (diagPosMatrix 2 x1) = -12 ≠ 0 = det (diagPosMatrix 2 x0)`). -/
theorem ocm13_nonrigid_trajectory_false :
    let xm : Fin 2 → ℝ := ![-2, 3]
    let x0 : Fin 2 → ℝ := ![0, 1]
    let x1 : Fin 2 → ℝ := ![-3, 4]
    oneParamDiscreteCMEq 2 (3 : ℝ) x0 x1 xm ∧
      (diagPosMatrix 2 x0).trace = 1 ∧
      (diagPosMatrix 2 x1).trace = 1 ∧
      (∀ U₀ U₁ P : Matrix (Fin 2) (Fin 2) ℝ,
        IsUnit U₀ → IsUnit U₁ → IsUnit P →
        U₁⁻¹ * diagPosMatrix 2 x1 * U₁ ≠
          P⁻¹ * (U₀⁻¹ * diagPosMatrix 2 x0 * U₀) * P + (3 : ℝ) • 1) ∧
      (∀ U₀ U₁ P : Matrix (Fin 2) (Fin 2) ℝ,
        IsUnit U₀ → IsUnit U₁ → IsUnit P →
        U₁⁻¹ * diagPosMatrix 2 x1 * U₁ ≠
          P⁻¹ * (U₀⁻¹ * diagPosMatrix 2 x0 * U₀) * P) := by
  let xm : Fin 2 → ℝ := ![-2, 3]
  let x0 : Fin 2 → ℝ := ![0, 1]
  let x1 : Fin 2 → ℝ := ![-3, 4]
  refine ⟨oneParamDiscreteCM_nonvacuous.1, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.trace, Matrix.diag, diagPosMatrix_apply, Fin.sum_univ_two]
  · simp [Matrix.trace, Matrix.diag, diagPosMatrix_apply, Fin.sum_univ_two]; norm_num
  · intro U₀ U₁ P hU₀ hU₁ hP heq
    have htr := congrArg Matrix.trace heq
    have hL : (U₁⁻¹ * diagPosMatrix 2 x1 * U₁).trace = 1 := by
      calc (U₁⁻¹ * diagPosMatrix 2 x1 * U₁).trace
          = (U₁ * (U₁⁻¹ * diagPosMatrix 2 x1)).trace :=
            Matrix.trace_mul_comm (U₁⁻¹ * diagPosMatrix 2 x1) U₁
        _ = (diagPosMatrix 2 x1).trace := by
            rw [← Matrix.mul_assoc, mul_inv_of_isUnit hU₁, Matrix.one_mul]
        _ = 1 := by
            simp [Matrix.trace, Matrix.diag, diagPosMatrix_apply, Fin.sum_univ_two]
            dsimp only [x1]; norm_num
    have hR0 : (U₀⁻¹ * diagPosMatrix 2 x0 * U₀).trace = 1 := by
      calc (U₀⁻¹ * diagPosMatrix 2 x0 * U₀).trace
          = (U₀ * (U₀⁻¹ * diagPosMatrix 2 x0)).trace :=
            Matrix.trace_mul_comm (U₀⁻¹ * diagPosMatrix 2 x0) U₀
        _ = (diagPosMatrix 2 x0).trace := by
            rw [← Matrix.mul_assoc, mul_inv_of_isUnit hU₀, Matrix.one_mul]
        _ = 1 := by
            simp [Matrix.trace, Matrix.diag, diagPosMatrix_apply, Fin.sum_univ_two]
            dsimp only [x0]; norm_num
    have hR := (charpoly_rigid_spectrum_of_ocm13 hP
      (Y₀ := U₀⁻¹ * diagPosMatrix 2 x0 * U₀) (c := (3 : ℝ)) rfl).2
    rw [hL, hR, hR0] at htr
    norm_num at htr
  · intro U₀ U₁ P hU₀ hU₁ hP heq
    have hdet := congrArg Matrix.det heq
    have hdet_conj : ∀ A U : Matrix (Fin 2) (Fin 2) ℝ, IsUnit U →
        (U⁻¹ * A * U).det = A.det := by
      intro A U hU
      have hmul : U⁻¹.det * U.det = 1 :=
        Matrix.det_nonsing_inv_mul_det U ((Matrix.isUnit_iff_isUnit_det U).mp hU)
      rw [Matrix.det_mul, Matrix.det_mul]
      calc U⁻¹.det * A.det * U.det
          = A.det * (U⁻¹.det * U.det) := by ring
        _ = A.det := by rw [hmul, mul_one]
    rw [hdet_conj _ U₁ hU₁, hdet_conj _ P hP, hdet_conj _ U₀ hU₀] at hdet
    have h1 : (diagPosMatrix 2 x1).det = -12 := by
      rw [Matrix.det_fin_two]; simp [x1, diagPosMatrix_apply]; norm_num
    have h0 : (diagPosMatrix 2 x0).det = 0 := by
      rw [Matrix.det_fin_two]; simp [x0, diagPosMatrix_apply]
    rw [h1, h0] at hdet
    norm_num at hdet

end CounterexamplesAndDisproofs

end Papers.arxiv_2305_18168

end
