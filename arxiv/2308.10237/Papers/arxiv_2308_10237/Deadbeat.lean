module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. Emre Tuna, "Synchronization via impulsive deadbeat coupling", arXiv:2308.10237 (v1),
https://arxiv.org/abs/2308.10237. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import PaperLib.Analysis.Matrix.HenriciPerturbation
import PaperLib.Analysis.Matrix.SchurTriangular
import PaperLib.Optimization.Control.Controllability.Hautus
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Deadbeat Feedback Gain, Schur Nilpotent Perturbation, and Kronecker Propagator Factorization

This module formalizes the single-input deadbeat control theory, Schur nilpotent perturbation
bound, and impulsive Kronecker propagator factorization of S. Emre Tuna,
*"Synchronization via impulsive deadbeat coupling"* (`arXiv:2308.10237v1`):

1. **Square SISO controllability matrix and sampled controllability**: the square controllability
   matrix `sisoControllabilityMatrix`, its invertibility criterion
   `isUnit_sisoControllabilityMatrix_iff_isControllable`, and small-period sampled
   controllability `exists_pos_forall_isControllable_exp_smul`.
2. **Ackermann closed-form deadbeat and normalized deadbeat gains**: closed-form expressions
   `deadbeatGain` and `normalizedDeadbeatGain`, their exponential relation
   `normalizedDeadbeatGain_eq_deadbeatGain_mul_exp_neg`, nilpotency of the closed-loop
   operators (`sub_mul_deadbeatGain_pow_eq_zero`,
   `one_sub_mul_normalizedDeadbeatGain_mul_exp_pow_eq_zero`), and uniqueness of the
   normalized deadbeat gain (`eq_normalizedDeadbeatGain_of_pow_eq_zero`).
3. **Rank-one projection identity under the deadbeat constraint**: `K * B = 1`
   (`mul_eq_one_of_one_sub_mul_exp_pow_eq_zero`) without controllability hypotheses,
   idempotency `(B * K) * (B * K) = B * K` and `(B * K) ^ k = B * K` for `1 ≤ k`
   (`mul_self_eq_of_one_sub_mul_exp_pow_eq_zero`,
   `mul_pow_eq_of_one_sub_mul_exp_pow_eq_zero`), and positivity of the Euclidean `ℓ²`
   operator norm `0 < ‖B * K * exp (T • A)‖`
   (`l2_opNorm_mul_exp_pos_of_one_sub_mul_exp_pow_eq_zero`).
4. **Strict upper-triangular Schur decomposition and eigenvalue perturbation**: unitary similarity
   of `((1 - B * K) * exp (T • A)).map (algebraMap ℝ ℂ)` to a strictly upper-triangular complex
   matrix (`exists_unitary_conj_strictUpperTriangular_of_pow_eq_zero`), isometric invariance
   of the Euclidean `ℓ²` operator norm under complexification (`l2_opNorm_map_ofReal`), and
   the Golub–Van Loan / Henrici unit-disc spectral perturbation implication
   (`norm_lt_one_of_mem_spectrum_perturbation_of_schur_nilpotent`).
5. **Idempotent Kronecker matrix exponential and impulsive propagator factorization**: exact
   exponential formula `exp (s • (Γ ⊗ₖ P)) = 1 + (exp (s • Γ) - 1) ⊗ₖ P` for idempotent `P`
   (`exp_smul_kronecker_of_idempotent`), general idempotent propagator factorization
   (`exp_neg_smul_kronecker_mul_exp_one_kronecker_of_idempotent`), the deadbeat network
   propagator identity (`exp_neg_smul_kronecker_mul_exp_one_kronecker`), and verification on
   the coupled harmonic oscillator benchmark (`harmonicOscillator_deadbeat_pi_div_two`).

## Main declarations

- `sisoControllabilityMatrix`, `isUnit_sisoControllabilityMatrix_iff_isControllable`,
  `exists_pos_forall_isControllable_exp_smul`.
- `deadbeatGain`, `normalizedDeadbeatGain`,
  `normalizedDeadbeatGain_eq_deadbeatGain_mul_exp_neg`,
  `sub_mul_deadbeatGain_pow_eq_zero`,
  `one_sub_mul_normalizedDeadbeatGain_mul_exp_pow_eq_zero`,
  `eq_normalizedDeadbeatGain_of_pow_eq_zero`.
- `mul_eq_one_of_one_sub_mul_exp_pow_eq_zero`,
  `mul_self_eq_of_one_sub_mul_exp_pow_eq_zero`,
  `mul_pow_eq_of_one_sub_mul_exp_pow_eq_zero`,
  `l2_opNorm_mul_exp_pos_of_one_sub_mul_exp_pow_eq_zero`.
- `exists_unitary_conj_strictUpperTriangular_of_pow_eq_zero`,
  `l2_opNorm_map_ofReal`,
  `norm_lt_one_of_mem_spectrum_perturbation_of_schur_nilpotent`.
- `exp_smul_kronecker_of_idempotent`,
  `exp_neg_smul_kronecker_mul_exp_one_kronecker_of_idempotent`,
  `exp_neg_smul_kronecker_mul_exp_one_kronecker`,
  `harmonicOscillator_exp_pi_div_two`,
  `harmonicOscillator_deadbeat_pi_div_two`.

## Source correspondence

Corresponds to `arXiv:2308.10237v1` (`oblique.tex`):
- Sampled controllability of `(exp (T • A), B)` from `(A, B)` (`oblique.tex`, lines 175–177):
  `exists_pos_forall_isControllable_exp_smul`.
- Deadbeat constraint `\eqref{eqn:constraint}` and harmonic oscillator benchmark at `T = π / 2`
  (`oblique.tex`, lines 50–56, 180–191): `harmonicOscillator_deadbeat_pi_div_two`.
- Square controllability matrix and Ackermann closed-form deadbeat and normalized deadbeat gains
  (`oblique.tex`, lines 211–219): `sisoControllabilityMatrix`,
  `isUnit_sisoControllabilityMatrix_iff_isControllable`, `deadbeatGain`,
  `normalizedDeadbeatGain`, `normalizedDeadbeatGain_eq_deadbeatGain_mul_exp_neg`,
  `sub_mul_deadbeatGain_pow_eq_zero`,
  `one_sub_mul_normalizedDeadbeatGain_mul_exp_pow_eq_zero`,
  `eq_normalizedDeadbeatGain_of_pow_eq_zero`.
- `\label{lem:KB}` (`oblique.tex`, lines 222–241, 340–341):
  `mul_eq_one_of_one_sub_mul_exp_pow_eq_zero`,
  `mul_self_eq_of_one_sub_mul_exp_pow_eq_zero`,
  `mul_pow_eq_of_one_sub_mul_exp_pow_eq_zero`,
  `l2_opNorm_mul_exp_pos_of_one_sub_mul_exp_pow_eq_zero`.
- Strict upper-triangular Schur decomposition `\eqref{eqn:schur}` (`oblique.tex`, lines 284–297):
  `exists_unitary_conj_strictUpperTriangular_of_pow_eq_zero`.
- Induced `2`-norm under complexification and Golub–Van Loan perturbation step (`oblique.tex`,
  lines 208–210, 559–567): `l2_opNorm_map_ofReal`,
  `norm_lt_one_of_mem_spectrum_perturbation_of_schur_nilpotent`.
- `\label{lem:workable}` (`oblique.tex`, lines 333–378):
  `exp_smul_kronecker_of_idempotent`,
  `exp_neg_smul_kronecker_mul_exp_one_kronecker_of_idempotent`,
  `exp_neg_smul_kronecker_mul_exp_one_kronecker`.
-/

@[expose] public section

namespace Papers.arxiv_2308_10237

open Matrix

/-! ### 1. Square SISO controllability matrix and sampled controllability -/

section SISOControllability

/-- Square controllability matrix `[B, F B, …, F^(n - 1) B]` of a single-input pair `(F, B)` on
`ℝ^n`. -/
def sisoControllabilityMatrix {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (F ^ (j : ℕ) * B) i 0

/-- Definitional unfolding of `sisoControllabilityMatrix`. -/
theorem sisoControllabilityMatrix_def {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) :
    sisoControllabilityMatrix F B =
      Matrix.of fun i (j : Fin n) ↦ (F ^ (j : ℕ) * B) i 0 :=
  rfl

/-- Entrywise evaluation of `sisoControllabilityMatrix`. -/
@[simp, grind =]
theorem sisoControllabilityMatrix_apply {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (i j : Fin n) :
    sisoControllabilityMatrix F B i j = (F ^ (j : ℕ) * B) i 0 :=
  rfl

/-- The square single-input controllability matrix `sisoControllabilityMatrix F B` is invertible
(`IsUnit`) if and only if `(F, B)` is controllable over `ℝ`. -/
theorem isUnit_sisoControllabilityMatrix_iff_isControllable {n : ℕ}
    (F : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ) :
    IsUnit (sisoControllabilityMatrix F B) ↔ IsControllable F B := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) × Fin 1 :=
    { toFun := fun j ↦ (Fin.cast (Fintype.card_fin n).symm j, 0)
      invFun := fun p ↦ Fin.cast (Fintype.card_fin n) p.1
      left_inv := fun j ↦ by simp
      right_inv := fun p ↦ by
        rcases p with ⟨p₁, p₂⟩
        simp [Fin.eq_zero p₂] }
  have hrange :
      LinearMap.range (sisoControllabilityMatrix F B).mulVecLin = controllabilitySubspace F B := by
    ext v
    rw [LinearMap.mem_range, mem_controllabilitySubspace_iff]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨w ∘ e.symm, ?_⟩
      ext i
      simp only [mulVecLin_apply, mulVec, dotProduct]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [e, controllabilityMatrix_apply, sisoControllabilityMatrix_apply]
    · rintro ⟨u, rfl⟩
      refine ⟨u ∘ e, ?_⟩
      ext i
      simp only [mulVecLin_apply, mulVec, dotProduct]
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [e, controllabilityMatrix_apply, sisoControllabilityMatrix_apply]
  rw [← controllabilityRank_eq_card_iff_isControllable,
    controllabilityRank_eq_card_iff_subspace_eq_top, ← hrange, LinearMap.range_eq_top,
    ← LinearMap.injective_iff_surjective, coe_mulVecLin, mulVec_injective_iff_isUnit]

/-- Small-period sampled controllability: if `(A, B)` is controllable over `ℝ`, then there exists
`T₀ > 0` such that `(exp (T • A), B)` is controllable for every sampling period `T ∈ (0, T₀)`. -/
theorem exists_pos_forall_isControllable_exp_smul {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    (hAB : IsControllable A B) :
    ∃ T₀ > 0, ∀ T : ℝ, 0 < T → T < T₀ → IsControllable (NormedSpace.exp (T • A)) B := by
  have hobs : IsObservable Aᵀ Bᵀ := isControllable_iff_isObservable_transpose_field.mp hAB
  have hobs_neg : IsObservable (-Aᵀ) Bᵀ := by
    rw [isObservable_real_iff_pbh] at hobs ⊢
    intro lam v hv hneg
    have hmap : (-Aᵀ).map (algebraMap ℝ ℂ) = -(Aᵀ.map (algebraMap ℝ ℂ)) := by
      ext i j
      simp
    rw [hmap, neg_mulVec] at hneg
    have heig : (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = (-lam) • v := by
      rw [neg_smul]
      exact neg_eq_iff_eq_neg.mp hneg
    exact hobs (-lam) v hv heig
  obtain ⟨T₀, hT₀_pos, hT₀⟩ := exists_pos_forall_isObservable_exp_neg_smul hobs_neg
  refine ⟨T₀, hT₀_pos, fun T hT_pos hT_lt ↦ ?_⟩
  have hstep := hT₀ T hT_pos hT_lt
  have hsmul : (-T) • (-Aᵀ) = (T • A)ᵀ := by
    ext i j
    simp
  rwa [hsmul, exp_transpose, ← isControllable_iff_isObservable_transpose_field] at hstep

end SISOControllability

/-! ### 2. Ackermann's closed-form deadbeat and normalized deadbeat gains -/

section DeadbeatGain

private lemma exp_smul_mul_exp_neg_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    NormedSpace.exp (T • A) * NormedSpace.exp ((-T) • A) = 1 := by
  rw [← exp_add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

private lemma exp_neg_smul_mul_exp_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    NormedSpace.exp ((-T) • A) * NormedSpace.exp (T • A) = 1 := by
  rw [← exp_add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

/-- Ackermann's closed-form deadbeat feedback gain
`G = e_nᵀ * (sisoControllabilityMatrix (exp (T • A)) B)⁻¹ * (exp (T • A)) ^ n` for the sampled
pair `(exp (T • A), B)`. -/
noncomputable def deadbeatGain {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (T : ℝ) : Matrix (Fin 1) (Fin n) ℝ :=
  (Matrix.of fun (_ : Fin 1) (r : Fin n) ↦ if (r : ℕ) = n - 1 then (1 : ℝ) else 0) *
    (sisoControllabilityMatrix (NormedSpace.exp (T • A)) B)⁻¹ *
    (NormedSpace.exp (T • A)) ^ n

/-- Definitional unfolding of `deadbeatGain`. -/
theorem deadbeatGain_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (T : ℝ) :
    deadbeatGain A B T =
      (Matrix.of fun (_ : Fin 1) (r : Fin n) ↦ if (r : ℕ) = n - 1 then (1 : ℝ) else 0) *
        (sisoControllabilityMatrix (NormedSpace.exp (T • A)) B)⁻¹ *
        (NormedSpace.exp (T • A)) ^ n :=
  rfl

/-- Normalized deadbeat feedback gain
`K = e_nᵀ * (sisoControllabilityMatrix (exp (T • A)) B)⁻¹ * (exp (T • A)) ^ (n - 1)` satisfying
`K = G * exp ((-T) • A)`. -/
noncomputable def normalizedDeadbeatGain {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (T : ℝ) : Matrix (Fin 1) (Fin n) ℝ :=
  (Matrix.of fun (_ : Fin 1) (r : Fin n) ↦ if (r : ℕ) = n - 1 then (1 : ℝ) else 0) *
    (sisoControllabilityMatrix (NormedSpace.exp (T • A)) B)⁻¹ *
    (NormedSpace.exp (T • A)) ^ (n - 1)

/-- Definitional unfolding of `normalizedDeadbeatGain`. -/
theorem normalizedDeadbeatGain_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (T : ℝ) :
    normalizedDeadbeatGain A B T =
      (Matrix.of fun (_ : Fin 1) (r : Fin n) ↦ if (r : ℕ) = n - 1 then (1 : ℝ) else 0) *
        (sisoControllabilityMatrix (NormedSpace.exp (T • A)) B)⁻¹ *
        (NormedSpace.exp (T • A)) ^ (n - 1) :=
  rfl

/-- The normalized deadbeat gain equals `deadbeatGain A B T * exp ((-T) • A)`. -/
theorem normalizedDeadbeatGain_eq_deadbeatGain_mul_exp_neg {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ) (T : ℝ) :
    normalizedDeadbeatGain A B T = deadbeatGain A B T * NormedSpace.exp ((-T) • A) := by
  have hn : n = n - 1 + 1 := by
    have := NeZero.ne n
    omega
  have hpow : (NormedSpace.exp (T • A)) ^ n =
      (NormedSpace.exp (T • A)) ^ (n - 1) * NormedSpace.exp (T • A) :=
    (congrArg (fun k ↦ (NormedSpace.exp (T • A)) ^ k) hn).trans
      (pow_succ (NormedSpace.exp (T • A)) (n - 1))
  rw [deadbeatGain_def, normalizedDeadbeatGain_def, hpow]
  simp only [Matrix.mul_assoc, exp_smul_mul_exp_neg_smul, Matrix.mul_one]

private lemma ackermann_row_mul_pow_mul_apply {n : ℕ}
    {F : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    (hFB : IsControllable F B) {k : ℕ} (hk : k < n) :
    (((Matrix.of fun (_ : Fin 1) (r : Fin n) ↦ if (r : ℕ) = n - 1 then (1 : ℝ) else 0) *
      (sisoControllabilityMatrix F B)⁻¹) * F ^ k * B) 0 0 =
        if k = n - 1 then 1 else 0 := by
  let e : Matrix (Fin 1) (Fin n) ℝ :=
    Matrix.of fun _ r ↦ if (r : ℕ) = n - 1 then (1 : ℝ) else 0
  let C : Matrix (Fin n) (Fin n) ℝ := sisoControllabilityMatrix F B
  have hC_unit : IsUnit C := (isUnit_sisoControllabilityMatrix_iff_isControllable F B).mpr hFB
  have hC_det : IsUnit C.det := (isUnit_iff_isUnit_det C).mp hC_unit
  have hqC : (e * C⁻¹) * C = e := by
    rw [Matrix.mul_assoc, nonsing_inv_mul C hC_det, Matrix.mul_one]
  let j : Fin n := ⟨k, hk⟩
  have hcol : ((e * C⁻¹) * F ^ k * B) 0 0 = ((e * C⁻¹) * C) 0 j := by
    rw [Matrix.mul_assoc (e * C⁻¹) (F ^ k) B, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ ↦ rfl
  rw [hcol, hqC]
  simp [e, j]

private lemma ackermann_row_mul_sub_pow {n : ℕ}
    {F : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    (hFB : IsControllable F B) (G : Matrix (Fin 1) (Fin n) ℝ) :
    ∀ {k : ℕ}, k ≤ n - 1 →
      ((Matrix.of fun (_ : Fin 1) (r : Fin n) ↦ if (r : ℕ) = n - 1 then (1 : ℝ) else 0) *
        (sisoControllabilityMatrix F B)⁻¹) * (F - B * G) ^ k =
      ((Matrix.of fun (_ : Fin 1) (r : Fin n) ↦ if (r : ℕ) = n - 1 then (1 : ℝ) else 0) *
        (sisoControllabilityMatrix F B)⁻¹) * F ^ k := by
  let q : Matrix (Fin 1) (Fin n) ℝ :=
    (Matrix.of fun (_ : Fin 1) (r : Fin n) ↦ if (r : ℕ) = n - 1 then (1 : ℝ) else 0) *
      (sisoControllabilityMatrix F B)⁻¹
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have hk_lt_sub : k < n - 1 := by omega
    have hk_lt : k < n := by omega
    have hqFB : q * F ^ k * B = 0 := by
      ext a b
      fin_cases a
      fin_cases b
      have hval := ackermann_row_mul_pow_mul_apply hFB hk_lt
      simpa [q, hk_lt_sub.ne] using hval
    calc
      q * (F - B * G) ^ (k + 1) = (q * (F - B * G) ^ k) * (F - B * G) := by
        rw [pow_succ, ← Matrix.mul_assoc q ((F - B * G) ^ k) (F - B * G)]
      _ = (q * F ^ k) * (F - B * G) := by rw [ih (by omega)]
      _ = q * F ^ (k + 1) - (q * F ^ k * B) * G := by
        rw [Matrix.mul_sub, Matrix.mul_assoc q (F ^ k) F, ← pow_succ,
          ← Matrix.mul_assoc (q * F ^ k) B G]
      _ = q * F ^ (k + 1) := by rw [hqFB, Matrix.zero_mul, sub_zero]

private lemma ackermann_row_mul_sub_pow_card {n : ℕ} [NeZero n]
    {F : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    (hFB : IsControllable F B) (G : Matrix (Fin 1) (Fin n) ℝ) :
    ((Matrix.of fun (_ : Fin 1) (r : Fin n) ↦ if (r : ℕ) = n - 1 then (1 : ℝ) else 0) *
      (sisoControllabilityMatrix F B)⁻¹) * (F - B * G) ^ n =
    ((Matrix.of fun (_ : Fin 1) (r : Fin n) ↦ if (r : ℕ) = n - 1 then (1 : ℝ) else 0) *
      (sisoControllabilityMatrix F B)⁻¹) * F ^ n - G := by
  let q : Matrix (Fin 1) (Fin n) ℝ :=
    (Matrix.of fun (_ : Fin 1) (r : Fin n) ↦ if (r : ℕ) = n - 1 then (1 : ℝ) else 0) *
      (sisoControllabilityMatrix F B)⁻¹
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn : n = n - 1 + 1 := by omega
  have hsub_lt : n - 1 < n := by omega
  have hpow_sub : (F - B * G) ^ n = (F - B * G) ^ (n - 1) * (F - B * G) :=
    (congrArg (fun k ↦ (F - B * G) ^ k) hn).trans (pow_succ (F - B * G) (n - 1))
  have hpow_F : F ^ n = F ^ (n - 1) * F :=
    (congrArg (fun k ↦ F ^ k) hn).trans (pow_succ F (n - 1))
  have hqFB : q * F ^ (n - 1) * B = 1 := by
    ext a b
    fin_cases a
    fin_cases b
    simpa [q] using ackermann_row_mul_pow_mul_apply hFB hsub_lt
  calc
    q * (F - B * G) ^ n = (q * (F - B * G) ^ (n - 1)) * (F - B * G) := by
      rw [hpow_sub, ← Matrix.mul_assoc q ((F - B * G) ^ (n - 1)) (F - B * G)]
    _ = (q * F ^ (n - 1)) * (F - B * G) := by
      rw [ackermann_row_mul_sub_pow hFB G le_rfl]
    _ = q * F ^ n - (q * F ^ (n - 1) * B) * G := by
      rw [Matrix.mul_sub, Matrix.mul_assoc q (F ^ (n - 1)) F, ← hpow_F,
        ← Matrix.mul_assoc (q * F ^ (n - 1)) B G]
    _ = q * F ^ n - G := by rw [hqFB, Matrix.one_mul]

/-- Ackermann's deadbeat theorem: if `(exp (T • A), B)` is controllable (`n ≥ 1`), then
`exp (T • A) - B * deadbeatGain A B T` is nilpotent of index at most `n`. -/
theorem sub_mul_deadbeatGain_pow_eq_zero {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ} {T : ℝ}
    (hctrl : IsControllable (NormedSpace.exp (T • A)) B) :
    (NormedSpace.exp (T • A) - B * deadbeatGain A B T) ^ n = 0 := by
  let F : Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp (T • A)
  let C : Matrix (Fin n) (Fin n) ℝ := sisoControllabilityMatrix F B
  let q : Matrix (Fin 1) (Fin n) ℝ :=
    (Matrix.of fun (_ : Fin 1) (r : Fin n) ↦ if (r : ℕ) = n - 1 then (1 : ℝ) else 0) * C⁻¹
  let G : Matrix (Fin 1) (Fin n) ℝ := deadbeatGain A B T
  let M : Matrix (Fin n) (Fin n) ℝ := F - B * G
  have hqM : q * M ^ n = 0 := by
    have hcard := ackermann_row_mul_sub_pow_card hctrl G
    change q * M ^ n = q * F ^ n - G at hcard
    rw [hcard, show G = q * F ^ n from rfl, sub_self]
  let W : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i l ↦ (q * F ^ (n - 1 - (i : ℕ))) 0 l
  have hWM : W * M ^ n = 0 := by
    ext i j
    have hrow_eq : W.submatrix (fun _ : Fin 1 ↦ i) id = q * F ^ (n - 1 - (i : ℕ)) := by
      ext a l
      fin_cases a
      rfl
    have hprod : ((q * F ^ (n - 1 - (i : ℕ))) * M ^ n) 0 j = (W * M ^ n) i j := by
      simp [W, Matrix.mul_apply]
    rw [← hprod, ← ackermann_row_mul_sub_pow hctrl G (by omega : n - 1 - (i : ℕ) ≤ n - 1),
      Matrix.mul_assoc, ← pow_add, add_comm, pow_add, ← Matrix.mul_assoc, hqM,
      Matrix.zero_mul, Matrix.zero_apply, Matrix.zero_apply]
  have hWC_unitri : (W * C).IsUpperUnitriangular := by
    rw [isUpperUnitriangular_def]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · change (j : ℕ) < (i : ℕ) at hji
      have hi : (i : ℕ) < n := i.isLt
      have hk_lt_sub : n - 1 - (i : ℕ) + (j : ℕ) < n - 1 := by omega
      have hk_lt : n - 1 - (i : ℕ) + (j : ℕ) < n := by omega
      have hentry : (W * C) i j =
          (q * F ^ (n - 1 - (i : ℕ) + (j : ℕ)) * B) 0 0 := by
        rw [pow_add, ← Matrix.mul_assoc q, Matrix.mul_assoc (q * F ^ (n - 1 - (i : ℕ))),
          Matrix.mul_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun l _ ↦ rfl
      rw [hentry]
      simpa [q, C, hk_lt_sub.ne] using ackermann_row_mul_pow_mul_apply hctrl hk_lt
    · have hi : (i : ℕ) < n := i.isLt
      have hk_eq : n - 1 - (i : ℕ) + (i : ℕ) = n - 1 := by omega
      have hsub_lt : n - 1 < n := by omega
      have hentry : (W * C) i i =
          (q * F ^ (n - 1 - (i : ℕ) + (i : ℕ)) * B) 0 0 := by
        rw [pow_add, ← Matrix.mul_assoc q, Matrix.mul_assoc (q * F ^ (n - 1 - (i : ℕ))),
          Matrix.mul_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun l _ ↦ rfl
      rw [hentry, hk_eq]
      simpa [q, C] using ackermann_row_mul_pow_mul_apply hctrl hsub_lt
  have hWC_det : (W * C).det = 1 := hWC_unitri.det_eq_one
  rw [det_mul] at hWC_det
  have hW_det : IsUnit W.det := IsUnit.of_mul_eq_one C.det hWC_det
  calc
    M ^ n = (W⁻¹ * W) * M ^ n := by rw [nonsing_inv_mul W hW_det, Matrix.one_mul]
    _ = W⁻¹ * (W * M ^ n) := Matrix.mul_assoc _ _ _
    _ = 0 := by rw [hWM, Matrix.mul_zero]

/-- If `(exp (T • A), B)` is controllable (`n ≥ 1`), then `normalizedDeadbeatGain A B T` satisfies
the deadbeat constraint `((1 - B * normalizedDeadbeatGain A B T) * exp (T • A)) ^ n = 0`. -/
theorem one_sub_mul_normalizedDeadbeatGain_mul_exp_pow_eq_zero {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ} {T : ℝ}
    (hctrl : IsControllable (NormedSpace.exp (T • A)) B) :
    ((1 - B * normalizedDeadbeatGain A B T) * NormedSpace.exp (T • A)) ^ n = 0 := by
  have hfactor :
      (1 - B * normalizedDeadbeatGain A B T) * NormedSpace.exp (T • A) =
        NormedSpace.exp (T • A) - B * deadbeatGain A B T := by
    rw [normalizedDeadbeatGain_eq_deadbeatGain_mul_exp_neg, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_assoc (deadbeatGain A B T),
      exp_neg_smul_mul_exp_smul, Matrix.mul_one]
  rw [hfactor]
  exact sub_mul_deadbeatGain_pow_eq_zero hctrl

/-- Uniqueness of the normalized deadbeat gain: if `(exp (T • A), B)` is controllable (`n ≥ 1`) and
`((1 - B * K) * exp (T • A)) ^ n = 0`, then `K = normalizedDeadbeatGain A B T`. -/
theorem eq_normalizedDeadbeatGain_of_pow_eq_zero {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {T : ℝ}
    (hctrl : IsControllable (NormedSpace.exp (T • A)) B)
    (hpow : ((1 - B * K) * NormedSpace.exp (T • A)) ^ n = 0) :
    K = normalizedDeadbeatGain A B T := by
  let F : Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp (T • A)
  have hrewrite : (1 - B * K) * F = F - B * (K * F) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  rw [hrewrite] at hpow
  have hcard := ackermann_row_mul_sub_pow_card hctrl (K * F)
  rw [hpow, Matrix.mul_zero, eq_comm, sub_eq_zero] at hcard
  have hKF : K * F = deadbeatGain A B T := hcard.symm
  calc
    K = K * (F * NormedSpace.exp ((-T) • A)) := by
      rw [exp_smul_mul_exp_neg_smul, Matrix.mul_one]
    _ = (K * F) * NormedSpace.exp ((-T) • A) := (Matrix.mul_assoc _ _ _).symm
    _ = deadbeatGain A B T * NormedSpace.exp ((-T) • A) := by rw [hKF]
    _ = normalizedDeadbeatGain A B T :=
      (normalizedDeadbeatGain_eq_deadbeatGain_mul_exp_neg A B T).symm

end DeadbeatGain

/-! ### 3. Rank-one projection identity (`K * B = 1`) and operator-norm positivity -/

section DeadbeatProjection

/-- Under the deadbeat nilpotency condition `((1 - B * K) * exp (T • A)) ^ n = 0` (`n ≥ 1`), the
product `K * B` equals `1` (without assuming controllability). -/
theorem mul_eq_one_of_one_sub_mul_exp_pow_eq_zero {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {T : ℝ}
    (h : ((1 - B * K) * NormedSpace.exp (T • A)) ^ n = 0) :
    K * B = 1 := by
  let M : Matrix (Fin n) (Fin n) ℝ := (1 - B * K) * NormedSpace.exp (T • A)
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne n))
  have hMdet_pow : M.det ^ n = 0 := by
    rw [← det_pow, h, det_zero]
  have hMdet : M.det = 0 := eq_zero_of_pow_eq_zero hMdet_pow
  rw [det_mul] at hMdet
  have hexp_det : (NormedSpace.exp (T • A)).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp (T • A))).ne_zero
  have h1BK_det : (1 - B * K).det = 0 := (mul_eq_zero.mp hMdet).resolve_right hexp_det
  have h1KB_det : (1 - K * B).det = 0 := by
    rwa [← det_one_sub_mul_comm B K]
  rw [det_fin_one] at h1KB_det
  have h00 : (K * B) 0 0 = 1 := by
    have hsub : 1 - (K * B) 0 0 = 0 := by simpa using h1KB_det
    linarith
  ext i j
  fin_cases i
  fin_cases j
  simpa using h00

/-- Under `((1 - B * K) * exp (T • A)) ^ n = 0` (`n ≥ 1`), `B * K` is idempotent:
`(B * K) * (B * K) = B * K`. -/
theorem mul_self_eq_of_one_sub_mul_exp_pow_eq_zero {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {T : ℝ}
    (h : ((1 - B * K) * NormedSpace.exp (T • A)) ^ n = 0) :
    (B * K) * (B * K) = B * K := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc K B K,
    mul_eq_one_of_one_sub_mul_exp_pow_eq_zero h, Matrix.one_mul]

/-- Under `((1 - B * K) * exp (T • A)) ^ n = 0` (`n ≥ 1`), `(B * K) ^ k = B * K` for every
`k ≥ 1`. -/
theorem mul_pow_eq_of_one_sub_mul_exp_pow_eq_zero {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {T : ℝ}
    (h : ((1 - B * K) * NormedSpace.exp (T • A)) ^ n = 0) {k : ℕ} (hk : 1 ≤ k) :
    (B * K) ^ k = B * K := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_right_comm, pow_succ, ih (Nat.le_add_left 1 m),
      mul_self_eq_of_one_sub_mul_exp_pow_eq_zero h]

open scoped Matrix.Norms.L2Operator in
/-- Under `((1 - B * K) * exp (T • A)) ^ n = 0` (`n ≥ 1`), the Euclidean `ℓ²` operator norm
`‖B * K * exp (T • A)‖` is strictly positive. -/
theorem l2_opNorm_mul_exp_pos_of_one_sub_mul_exp_pow_eq_zero {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {T : ℝ}
    (h : ((1 - B * K) * NormedSpace.exp (T • A)) ^ n = 0) :
    0 < ‖B * K * NormedSpace.exp (T • A)‖ := by
  refine norm_pos_iff.mpr fun hzero ↦ ?_
  have hBK : B * K = 0 := by
    calc
      B * K = (B * K * NormedSpace.exp (T • A)) * NormedSpace.exp ((-T) • A) := by
        rw [Matrix.mul_assoc (B * K), exp_smul_mul_exp_neg_smul, Matrix.mul_one]
      _ = 0 := by rw [hzero, Matrix.zero_mul]
  have hKB : K * B = 1 := mul_eq_one_of_one_sub_mul_exp_pow_eq_zero h
  have hB : B = 0 := by
    calc
      B = B * (K * B) := by rw [hKB, Matrix.mul_one]
      _ = (B * K) * B := (Matrix.mul_assoc B K B).symm
      _ = 0 := by rw [hBK, Matrix.zero_mul]
  rw [hB, Matrix.mul_zero] at hKB
  have h01 : (0 : ℝ) = 1 := congrFun (congrFun hKB 0) 0
  exact zero_ne_one h01

end DeadbeatProjection

/-! ### 4. Strict upper-triangular Schur decomposition and eigenvalue perturbation -/

section SchurAndPerturbation

/-- Complex Schur nilpotent triangularization: if `((1 - B * K) * exp (T • A)) ^ n = 0`, then there
exist a unitary matrix `Q ∈ unitaryGroup (Fin n) ℂ` and a strictly upper-triangular complex matrix
`N` (`∀ i j, j ≤ i → N i j = 0`) such that
`star Q * (((1 - B * K) * exp (T • A)).map (algebraMap ℝ ℂ)) * Q = N`. -/
theorem exists_unitary_conj_strictUpperTriangular_of_pow_eq_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {T : ℝ}
    (h : ((1 - B * K) * NormedSpace.exp (T • A)) ^ n = 0) :
    ∃ Q ∈ unitaryGroup (Fin n) ℂ, ∃ N : Matrix (Fin n) (Fin n) ℂ,
      (∀ i j : Fin n, j ≤ i → N i j = 0) ∧
        star Q * (((1 - B * K) * NormedSpace.exp (T • A)).map (algebraMap ℝ ℂ)) * Q = N := by
  let M : Matrix (Fin n) (Fin n) ℝ := (1 - B * K) * NormedSpace.exp (T • A)
  let Mℂ : Matrix (Fin n) (Fin n) ℂ := M.map (algebraMap ℝ ℂ)
  have hMℂ_pow : Mℂ ^ n = 0 := by
    have hhom : Mℂ ^ n = (M ^ n).map (algebraMap ℝ ℂ) := by
      simpa only [RingHom.mapMatrix_apply] using (map_pow (algebraMap ℝ ℂ).mapMatrix M n).symm
    rw [hhom, h]
    ext i j
    simp
  obtain ⟨Q, hQ, hN_upper⟩ := exists_mem_unitaryGroup_isUpperTriangular Mℂ
  let N : Matrix (Fin n) (Fin n) ℂ := star Q * Mℂ * Q
  have hconj_pow : ∀ k : ℕ, N ^ k = star Q * Mℂ ^ k * Q := fun k ↦ by
    induction k with
    | zero => simp [mem_unitaryGroup_iff'.mp hQ]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [N, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q (star Q), mem_unitaryGroup_iff.mp hQ, Matrix.one_mul]
  refine ⟨Q, hQ, N, fun i j hji ↦ ?_, rfl⟩
  rcases hji.lt_or_eq with hlt | rfl
  · exact hN_upper hlt
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by subst hn0; exact Fin.elim0 j
    have hdiag_pow : (N j j) ^ n = 0 := by
      rw [← pow_apply_diag_of_isUpperTriangular hN_upper n j, hconj_pow n, hMℂ_pow,
        Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
    exact eq_zero_of_pow_eq_zero hdiag_pow

open scoped Matrix.Norms.L2Operator in
/-- Entrywise complexification `M.map (algebraMap ℝ ℂ)` preserves the Euclidean `ℓ²` operator norm
of any rectangular real matrix `M : Matrix m n ℝ`. -/
theorem l2_opNorm_map_ofReal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) :
    ‖M.map (algebraMap ℝ ℂ)‖ = ‖M‖ := by
  let Tℝ : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    (toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap M
  let Tℂ : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m :=
    (toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap
      (M.map (algebraMap ℝ ℂ))
  refine le_antisymm ?_ ?_
  · rw [l2_opNorm_def]
    refine Tℂ.opNorm_le_bound (norm_nonneg M) fun z ↦ ?_
    let u : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ (z.ofLp j).re)
    let v : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ (z.ofLp j).im)
    have huv_norm : ‖u‖ ^ 2 + ‖v‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [u, v, Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]
      ring
    have hTℂ_sq : ‖Tℂ z‖ ^ 2 = ‖Tℝ u‖ ^ 2 + ‖Tℝ v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hre : ((Tℂ z).ofLp i).re = (Tℝ u).ofLp i := by
        change ((M.map (algebraMap ℝ ℂ) *ᵥ z.ofLp) i).re = (M *ᵥ u.ofLp) i
        simp [mulVec, dotProduct, u]
      have him : ((Tℂ z).ofLp i).im = (Tℝ v).ofLp i := by
        change ((M.map (algebraMap ℝ ℂ) *ᵥ z.ofLp) i).im = (M *ᵥ v.ofLp) i
        simp [mulVec, dotProduct, v]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      ring
    have hu_le : ‖Tℝ u‖ ^ 2 ≤ (‖M‖ * ‖u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec u) 2
    have hv_le : ‖Tℝ v‖ ^ 2 ≤ (‖M‖ * ‖v‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec v) 2
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg z))).mp ?_
    calc
      ‖Tℂ z‖ ^ 2 = ‖Tℝ u‖ ^ 2 + ‖Tℝ v‖ ^ 2 := hTℂ_sq
      _ ≤ (‖M‖ * ‖u‖) ^ 2 + (‖M‖ * ‖v‖) ^ 2 := add_le_add hu_le hv_le
      _ = ‖M‖ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring
      _ = (‖M‖ * ‖z‖) ^ 2 := by rw [huv_norm]; ring
  · rw [show ‖M‖ = ‖Tℝ‖ from l2_opNorm_def M]
    refine Tℝ.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
    let z : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j ↦ (x.ofLp j : ℂ))
    have hz_norm : ‖z‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg x)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [z]
    have hTz_norm : ‖Tℂ z‖ = ‖Tℝ x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (Tℂ z).ofLp i = ((Tℝ x).ofLp i : ℂ) := by
        change (M.map (algebraMap ℝ ℂ) *ᵥ z.ofLp) i = ((M *ᵥ x.ofLp) i : ℂ)
        simp [mulVec, dotProduct, z]
      rw [hi, Complex.norm_real]
    rw [← hTz_norm, ← hz_norm]
    exact (M.map (algebraMap ℝ ℂ)).l2_opNorm_mulVec z

open scoped Matrix.Norms.L2Operator in
/-- Golub–Van Loan / Henrici nilpotent perturbation bound into the open unit disc: if `Q` is
unitary, `N` is strictly upper triangular (`∀ i j, j ≤ i → N i j = 0`), `star Q * M₀ * Q = N`,
`φ ∈ spectrum ℂ (M₀ + E)`, and `‖E‖ * ∑ k ∈ Finset.range n, ‖N‖ ^ k < 1`, then `‖φ‖ < 1`. -/
theorem norm_lt_one_of_mem_spectrum_perturbation_of_schur_nilpotent {n : ℕ}
    {M₀ E Q N : Matrix (Fin n) (Fin n) ℂ} {φ : ℂ}
    (hQ : Q ∈ unitaryGroup (Fin n) ℂ)
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0)
    (hSchur : star Q * M₀ * Q = N)
    (hφ : φ ∈ spectrum ℂ (M₀ + E))
    (hbound : ‖E‖ * ∑ k ∈ Finset.range n, ‖N‖ ^ k < 1) :
    ‖φ‖ < 1 := by
  have hSchur0 : star Q * M₀ * Q = 0 + N := by rwa [zero_add]
  obtain ⟨lam, hlam, hmin⟩ :=
    henrici_exists_mem_spectrum_min_pow_le hQ hSchur0 isDiag_zero hN hφ
  have hspec : spectrum ℂ M₀ = Set.range (fun i : Fin n ↦ (0 : Matrix (Fin n) (Fin n) ℂ) i i) :=
    spectrum_eq_range_diag_of_schur hQ hSchur0 isDiag_zero hN
  rw [hspec] at hlam
  obtain ⟨i₀, hi₀⟩ := hlam
  have hlam0 : lam = 0 := hi₀.symm
  rw [hlam0, zero_sub, norm_neg, Fintype.card_fin] at hmin
  have hlt : min ‖φ‖ (‖φ‖ ^ n) < 1 := hmin.trans_lt hbound
  by_contra hge
  push Not at hge
  have hpow : 1 ≤ ‖φ‖ ^ n := one_le_pow₀ hge
  exact hlt.not_ge (le_min hge hpow)

end SchurAndPerturbation

/-! ### 5. Idempotent Kronecker exponential and impulsive propagator factorization -/

section KroneckerPropagator

open scoped Kronecker

/-- Matrix exponential of a Kronecker product with an idempotent matrix `P * P = P`:
`exp (s • (Γ ⊗ₖ P)) = 1 + (exp (s • Γ) - 1) ⊗ₖ P`. -/
theorem exp_smul_kronecker_of_idempotent {q n : ℕ}
    (Γ : Matrix (Fin q) (Fin q) ℝ) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P * P = P) (s : ℝ) :
    NormedSpace.exp (s • (Γ ⊗ₖ P)) = 1 + (NormedSpace.exp (s • Γ) - 1) ⊗ₖ P := by
  have hP_pow : ∀ k : ℕ, P ^ (k + 1) = P := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, hP]
  have hkron_pow : ∀ m : ℕ, ((s • Γ) ⊗ₖ P) ^ m = ((s • Γ) ^ m) ⊗ₖ (P ^ m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, ← mul_kronecker_mul, ← pow_succ, ← pow_succ]
  have hseries_lhs :
      HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • (s • (Γ ⊗ₖ P)) ^ m)
        (NormedSpace.exp (s • (Γ ⊗ₖ P))) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • (Γ ⊗ₖ P))
  have hseries_Γ :
      HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • (s • Γ) ^ m)
        (NormedSpace.exp (s • Γ)) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (s • Γ)
  have htail_lhs :
      HasSum (fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹) • (((s • Γ) ^ (k + 1)) ⊗ₖ P))
        (NormedSpace.exp (s • (Γ ⊗ₖ P)) - 1) := by
    have hshift := (hasSum_nat_add_iff' 1).mpr hseries_lhs
    rw [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
      at hshift
    refine hshift.congr_fun fun k ↦ ?_
    rw [← smul_kronecker s Γ P, hkron_pow (k + 1), hP_pow k]
  have htail_Γ :
      HasSum (fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹) • (s • Γ) ^ (k + 1))
        (NormedSpace.exp (s • Γ) - 1) := by
    have hshift := (hasSum_nat_add_iff' 1).mpr hseries_Γ
    simpa only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
      one_smul] using hshift
  let kronRight : Matrix (Fin q) (Fin q) ℝ →+ Matrix (Fin q × Fin n) (Fin q × Fin n) ℝ :=
    { toFun := fun X ↦ X ⊗ₖ P
      map_zero' := zero_kronecker P
      map_add' := fun X Y ↦ add_kronecker X Y P }
  have hkron_cont : Continuous kronRight := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    change Continuous (fun X : Matrix (Fin q) (Fin q) ℝ ↦ X i.1 j.1 * P i.2 j.2)
    exact (continuous_apply_apply i.1 j.1).mul continuous_const
  have htail_rhs :
      HasSum (fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹) • (((s • Γ) ^ (k + 1)) ⊗ₖ P))
        ((NormedSpace.exp (s • Γ) - 1) ⊗ₖ P) := by
    refine (htail_Γ.map kronRight hkron_cont).congr_fun fun k ↦ ?_
    change _ = (((k + 1).factorial : ℝ)⁻¹ • (s • Γ) ^ (k + 1)) ⊗ₖ P
    rw [smul_kronecker]
  have hsub_eq : NormedSpace.exp (s • (Γ ⊗ₖ P)) - 1 = (NormedSpace.exp (s • Γ) - 1) ⊗ₖ P :=
    htail_lhs.unique htail_rhs
  rw [← hsub_eq, add_sub_cancel]

/-- Impulsive propagator factorization for any idempotent coupling matrix `P * P = P`:
`exp ((-μ) • (Γ ⊗ₖ P)) * exp (T • (1 ⊗ₖ A)) = exp ((-μ) • Γ) ⊗ₖ exp (T • A) +
(1 - exp ((-μ) • Γ)) ⊗ₖ ((1 - P) * exp (T • A))`. -/
theorem exp_neg_smul_kronecker_mul_exp_one_kronecker_of_idempotent {q n : ℕ}
    (Γ : Matrix (Fin q) (Fin q) ℝ) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P * P = P) (A : Matrix (Fin n) (Fin n) ℝ) (μ T : ℝ) :
    NormedSpace.exp ((-μ) • (Γ ⊗ₖ P)) *
        NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) =
      NormedSpace.exp ((-μ) • Γ) ⊗ₖ NormedSpace.exp (T • A) +
        (1 - NormedSpace.exp ((-μ) • Γ)) ⊗ₖ ((1 - P) * NormedSpace.exp (T • A)) := by
  let E : Matrix (Fin q) (Fin q) ℝ := NormedSpace.exp ((-μ) • Γ)
  let F : Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp (T • A)
  have hsplit :
      (1 : Matrix (Fin q × Fin n) (Fin q × Fin n) ℝ) + (E - 1) ⊗ₖ P =
        E ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) +
          ((1 : Matrix (Fin q) (Fin q) ℝ) - E) ⊗ₖ ((1 : Matrix (Fin n) (Fin n) ℝ) - P) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rw [ ← one_kronecker_one (α := ℝ) (m := Fin q) (n := Fin n)]
    simp only [Matrix.add_apply, Matrix.sub_apply, kronecker_apply]
    ring
  have hexpA :
      NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) =
        (1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ F := by
    rw [← kronecker_smul, exp_one_kronecker]
  rw [exp_smul_kronecker_of_idempotent Γ hP (-μ)]
  change (1 + (E - 1) ⊗ₖ P) * NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) =
    E ⊗ₖ F + (1 - E) ⊗ₖ ((1 - P) * F)
  rw [hsplit, hexpA, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

/-- One-period impulsive network propagator decomposition under the deadbeat condition
`((1 - B * K) * exp (T • A)) ^ n = 0` (`n ≥ 1`):
`exp ((-μ) • (Γ ⊗ₖ (B * K))) * exp (T • (1 ⊗ₖ A)) = exp ((-μ) • Γ) ⊗ₖ exp (T • A) +
(1 - exp ((-μ) • Γ)) ⊗ₖ ((1 - B * K) * exp (T • A))`. -/
theorem exp_neg_smul_kronecker_mul_exp_one_kronecker {q n : ℕ} [NeZero n]
    (Γ : Matrix (Fin q) (Fin q) ℝ) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin 1) ℝ} {K : Matrix (Fin 1) (Fin n) ℝ} (μ T : ℝ)
    (h : ((1 - B * K) * NormedSpace.exp (T • A)) ^ n = 0) :
    NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
        NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) =
      NormedSpace.exp ((-μ) • Γ) ⊗ₖ NormedSpace.exp (T • A) +
        (1 - NormedSpace.exp ((-μ) • Γ)) ⊗ₖ ((1 - B * K) * NormedSpace.exp (T • A)) :=
  exp_neg_smul_kronecker_mul_exp_one_kronecker_of_idempotent Γ
    (mul_self_eq_of_one_sub_mul_exp_pow_eq_zero h) A μ T

end KroneckerPropagator

/-! ### 6. Coupled harmonic oscillator benchmark at `T = π / 2` -/

section HarmonicOscillatorBenchmark

private lemma exp_smul_harmonicOscillator (t : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    NormedSpace.exp (t • A) =
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then Real.cos t
        else if i = 0 ∧ j = 1 then -Real.sin t
        else if i = 1 ∧ j = 0 then Real.sin t
        else Real.cos t := by
  intro A
  let φ : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun z ↦
        Matrix.of fun i j ↦
          if i = 0 ∧ j = 0 then z.re
          else if i = 0 ∧ j = 1 then -z.im
          else if i = 1 ∧ j = 0 then z.im
          else z.re
      map_one' := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      map_mul' := fun z w ↦ by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      map_zero' := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      map_add' := fun z w ↦ by
        ext i j
        fin_cases i <;> fin_cases j <;> simp; ring }
  have hφ_smul : ∀ (r : ℝ) (z : ℂ), φ (r • z) = r • φ z := fun r z ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [φ, mul_neg]
  have hφ_cont : Continuous φ := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [φ] using Complex.continuous_re
    · simpa [φ] using Complex.continuous_im.neg
    · simpa [φ] using Complex.continuous_im
    · simpa [φ] using Complex.continuous_re
  have hφ_tI : φ ((t : ℂ) * Complex.I) = t • A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [φ, A]
  have hseries_ℂ :
      HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • ((t : ℂ) * Complex.I) ^ m)
        (NormedSpace.exp ((t : ℂ) * Complex.I)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((t : ℂ) * Complex.I)
  have hseries_φ :
      HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • (t • A) ^ m)
        (φ (NormedSpace.exp ((t : ℂ) * Complex.I))) := by
    refine (hseries_ℂ.map φ.toAddMonoidHom hφ_cont).congr_fun fun m ↦ ?_
    change _ = φ (((m.factorial : ℝ)⁻¹) • ((t : ℂ) * Complex.I) ^ m)
    rw [hφ_smul, map_pow, hφ_tI]
  have hseries_mat :
      HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) • (t • A) ^ m)
        (NormedSpace.exp (t • A)) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)
  have hexp_eq : NormedSpace.exp (t • A) = φ (Complex.exp ((t : ℂ) * Complex.I)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact hseries_mat.unique hseries_φ
  rw [hexp_eq, Complex.exp_mul_I]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [φ, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]

/-- At `t = π / 2`, the harmonic oscillator state transition matrix satisfies
`exp ((π / 2) • A) = A`. -/
theorem harmonicOscillator_exp_pi_div_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    NormedSpace.exp ((Real.pi / 2) • A) = A := by
  intro A
  rw [exp_smul_harmonicOscillator (Real.pi / 2)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Verification of the harmonic oscillator benchmark (`A = [[0, -1], [1, 0]]`, `B = [[1], [0]]`,
`K = [[1, 0]]`) at switching period `T = π / 2`: both `(A, B)` and `(exp ((π / 2) • A), B)` are
controllable, `normalizedDeadbeatGain A B (π / 2) = K`, and
`((1 - B * K) * exp ((π / 2) • A)) ^ 2 = 0`. -/
theorem harmonicOscillator_deadbeat_pi_div_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let K : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    IsControllable A B ∧
      IsControllable (NormedSpace.exp ((Real.pi / 2) • A)) B ∧
      normalizedDeadbeatGain A B (Real.pi / 2) = K ∧
      ((1 - B * K) * NormedSpace.exp ((Real.pi / 2) • A)) ^ 2 = 0 := by
  intro A B K
  have hexp : NormedSpace.exp ((Real.pi / 2) • A) = A := by
    rw [exp_smul_harmonicOscillator (Real.pi / 2)]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hC : sisoControllabilityMatrix A B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply]
  have hctrl : IsControllable A B := by
    rw [← isUnit_sisoControllabilityMatrix_iff_isControllable, hC]
    exact isUnit_one
  have hctrl_exp : IsControllable (NormedSpace.exp ((Real.pi / 2) • A)) B := by
    rwa [hexp]
  have hgain : normalizedDeadbeatGain A B (Real.pi / 2) = K := by
    rw [normalizedDeadbeatGain_def, hexp, hC, inv_one]
    ext i j
    fin_cases i
    fin_cases j <;> simp [A, K, Matrix.mul_apply]
  refine ⟨hctrl, hctrl_exp, hgain, ?_⟩
  rw [← hgain]
  exact one_sub_mul_normalizedDeadbeatGain_mul_exp_pow_eq_zero hctrl_exp

end HarmonicOscillatorBenchmark

end Papers.arxiv_2308_10237
