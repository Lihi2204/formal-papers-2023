module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningshan Wang, Reza Hamrah, Amit K. Sanyal,
   Mark N. Glauser, "Geometric Active Disturbance Rejection Control of Rotorcraft on $SE(3)$
   with Fast Finite-Time Stability", arXiv:2306.08090, https://arxiv.org/abs/2306.08090v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08090.KinematicsAndMorse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Morse Function $\langle K, I - R \rangle$ and Gradient $s_K(R)$ on $\mathrm{SO}(3)$

Under standard Lean axioms, this module formalizes Section IV-C (Lemma 6 and Remark 1) of
Wang, Hamrah, Sanyal, and Glauser (`arXiv:2306.08090v1`), including the trace-inner-product Morse
function $\langle K, I - R \rangle$, its left-trivialized gradient $s_K(R)$ and derivative
$w(R, \Omega)$, the four-point critical set $C \subset \mathrm{SO}(3)$, compactness and sublevel
bounds on $\mathrm{SO}(3)$, the boundary counterexample for $I \notin \mathrm{int}(\mathcal{S})$,
and the sharp neighborhood bound on $\{R \in \mathrm{SO}(3) \mid \mathrm{tr}(R) \ge 0\}$.

## Main declarations

- **Morse function, gradient, and derivatives**: `morsePairing`, `IsMorseWeightVec`,
  `benchmarkMorseWeights`, `morseFunction`, `morseGradVec`, `morseGradDerivVec`,
  `hasDerivAt_morseFunction`, `hasDerivAt_morseGradVec`, `hasDerivAt_morseFunction_attTrackingErr`,
  `hasDerivAt_morseGradVec_attTrackingErr`, `hasDerivAt_morseFunction_attEsoErr`,
  `hasDerivAt_morseGradVec_attEsoErr`.
- **Compactness and positivity on $\mathrm{SO}(3)$**: `sum_sq_row_eq_one_of_mem_orthogonalGroup`,
  `sum_sq_col_eq_one_of_mem_orthogonalGroup`, `adjugate_eq_transpose_of_mem_SO3`,
  `isCompact_specialOrthogonalGroup3`, `morseFunction_nonneg_of_mem_SO3`,
  `morseFunction_eq_zero_iff_of_mem_SO3`, `trace_nonneg_of_morseFunction_le`.
- **Sign set $\mathcal{S}$, boundary witness, and trace neighborhood**: `morseSignSet`,
  `isClosed_morseSignSet`, `morseFunction_le_dotProduct_morseGradVec_of_mem_morseSignSet`,
  `diagAxisRot`, `diagAxisRot_mem_SO3`, `one_not_mem_interior_morseSignSet_so3`,
  `morseTraceNonnegSet`, `isClosed_morseTraceNonnegSet`,
  `one_mem_interior_morseTraceNonnegSet_so3`,
  `morseFunction_le_dotProduct_morseGradVec_of_trace_nonneg`,
  `morseFunction_le_dotProduct_morseGradVec_of_morseFunction_le_three_mul`.
- **Critical points and sublevel gradient bounds**: `morseCriticalSet`,
  `morseCriticalSet_subset_SO3`, `morseGradVec_eq_zero_iff_mem_morseCriticalSet`,
  `morseGradDerivVec_eq_zero_iff_of_mem_morseCriticalSet`,
  `forall_deriv_morseFunction_eq_zero_iff_morseGradVec_eq_zero`,
  `morseFunction_le_two_mul_add_of_mem_SO3`, `eq_one_of_mem_morseCriticalSet_of_lt`,
  `exists_pos_lower_bound_morseGradVec_on_sublevel`,
  `exists_pos_rayleigh_morseGradVec_on_sublevel`.

## Source correspondence

From `IEEE_TCST_FFTSESO.tex`:
- Section IV-C, Lemma 6, plus
  `\label{eqn:ew}` and `\label{eqn:w}`: `morsePairing`, `IsMorseWeightVec`, `morseFunction`,
  `morseGradVec`, `morseGradDerivVec`, `hasDerivAt_morseFunction`, `hasDerivAt_morseGradVec`,
  `morseSignSet`, `morseFunction_le_dotProduct_morseGradVec_of_mem_morseSignSet`,
  `morseTraceNonnegSet`, `morseFunction_le_dotProduct_morseGradVec_of_trace_nonneg`.
- Section IV-C, Remark 1:
  `morseCriticalSet`, `morseGradVec_eq_zero_iff_mem_morseCriticalSet`,
  `morseFunction_eq_zero_iff_of_mem_SO3`, `eq_one_of_mem_morseCriticalSet_of_lt`.

## Formalization Notes

In `arXiv:2306.08090v1`, Section IV-C, Lemma 6 (`\label{lem:sK Definition}`, equation
`\eqref{eqn:S Definition}`), the closed subset
$\mathcal{S} = \{R \in \mathrm{SO}(3) \mid R_{ii} \ge 0,\ R_{ij} R_{ji} \le 0\ (\forall i \ne j)\}$
is described as containing $I$ in its interior. In the subspace topology on $\mathrm{SO}(3)$, $I$
lies on the boundary of $\mathcal{S}$ rather than in its interior: along the smooth curve
$R(\theta) = \exp(\theta u^\times) \in \mathrm{SO}(3)$ with
$u = (1/\sqrt{2}, 1/\sqrt{2}, 0)^\top$, one has $R(0) = I$ while
$R_{12}(\theta) = R_{21}(\theta) = (1 - \cos\theta)/2 > 0$ for all $\theta \in (0, \pi)$
(`one_not_mem_interior_morseSignSet_so3`). The inequality
$s_K(R)^\top s_K(R) \ge \langle K, I - R \rangle$ holds both on $\mathcal{S}$
(`morseFunction_le_dotProduct_morseGradVec_of_mem_morseSignSet`) and on the larger closed
neighborhood $\mathcal{S}_{\mathrm{tr}} = \{R \in \mathrm{SO}(3) \mid \mathrm{tr}(R) \ge 0\}$,
which contains $I$ in its $\mathrm{SO}(3)$-interior (`one_mem_interior_morseTraceNonnegSet_so3`,
`morseFunction_le_dotProduct_morseGradVec_of_trace_nonneg`) and contains
$\{R \in \mathrm{SO}(3) \mid \langle K, I - R \rangle \le 3 K_3\}$.
-/

@[expose] public section

namespace Papers.arxiv_2306_08090

open Matrix
open scoped Matrix Matrix.Norms.Elementwise Topology

/-! ### 1. Morse Function $\langle K, I - R \rangle$ and Gradient $s_K(R)$ on $\mathrm{SO}(3)$ -/

section MorseFunction

/-- Trace inner product $\langle A, B \rangle = \mathrm{tr}(A^\top B)$. -/
def morsePairing (A B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := (Aᵀ * B).trace
theorem morsePairing_def (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    morsePairing A B = (Aᵀ * B).trace := rfl
theorem morsePairing_comm (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    morsePairing A B = morsePairing B A := by
  rw [morsePairing_def, morsePairing_def, ← Matrix.trace_transpose (Aᵀ * B),
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Strict ordering predicate $K_1 > K_2 > K_3 \ge 1$ (indexed as `K 0 > K 1 > K 2 ≥ 1`). -/
def IsMorseWeightVec (K : Fin 3 → ℝ) : Prop := 1 ≤ K 2 ∧ K 2 < K 1 ∧ K 1 < K 0
theorem IsMorseWeightVec_def (K : Fin 3 → ℝ) :
    IsMorseWeightVec K ↔ 1 ≤ K 2 ∧ K 2 < K 1 ∧ K 1 < K 0 := Iff.rfl

theorem IsMorseWeightVec.one_le {K : Fin 3 → ℝ} (hK : IsMorseWeightVec K) (i : Fin 3) :
    1 ≤ K i := by
  fin_cases i <;> dsimp
  · linarith [hK.1, hK.2.1, hK.2.2]
  · linarith [hK.1, hK.2.1]
  · exact hK.1

theorem IsMorseWeightVec.pos {K : Fin 3 → ℝ} (hK : IsMorseWeightVec K) (i : Fin 3) :
    0 < K i := lt_of_lt_of_le zero_lt_one (hK.one_le i)

/-- Explicit benchmark Morse weight vector $K = [4, 3, 2]^\top$ satisfying
$K_1 > K_2 > K_3 \ge 1$. -/
def benchmarkMorseWeights : Fin 3 → ℝ := ![4, 3, 2]
theorem isMorseWeightVec_benchmark : IsMorseWeightVec benchmarkMorseWeights := by
  simp [IsMorseWeightVec, benchmarkMorseWeights]; norm_num

/-- Morse function $\langle K, I - R \rangle = \mathrm{tr}(\mathrm{diag}(K)^\top (I - R))$. -/
def morseFunction (K : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  morsePairing (Matrix.diagonal K) (1 - R)

theorem morseFunction_def (K : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    morseFunction K R = morsePairing (Matrix.diagonal K) (1 - R) := rfl

theorem morseFunction_eq_morsePairing_symm (K : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    morseFunction K R = morsePairing (1 - R) (Matrix.diagonal K) := morsePairing_comm _ _

@[simp, grind =] theorem morseFunction_eq (K : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    morseFunction K R = K 0 * (1 - R 0 0) + K 1 * (1 - R 1 1) + K 2 * (1 - R 2 2) := by
  simp [morseFunction_def, morsePairing_def, Matrix.trace_fin_three, Matrix.mul_apply,
    Fin.sum_univ_three]

@[grind =] theorem morseFunction_one (K : Fin 3 → ℝ) : morseFunction K 1 = 0 := by simp

/-- Left-trivialized Morse gradient vector
$s_K(R) = \sum_{i=1}^3 K_i (R^\top \mathbf{e}_i) \times \mathbf{e}_i \in \mathbb{R}^3$. -/
def morseGradVec (K : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ∑ i : Fin 3, K i • ((Rᵀ *ᵥ stdBasisVec i) ⨯₃ stdBasisVec i)

theorem morseGradVec_def (K : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    morseGradVec K R = ∑ i : Fin 3, K i • ((Rᵀ *ᵥ stdBasisVec i) ⨯₃ stdBasisVec i) := rfl

@[simp, grind =] theorem morseGradVec_zero (K : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    morseGradVec K R 0 = K 2 * R 2 1 - K 1 * R 1 2 := by
  simp [morseGradVec_def, Fin.sum_univ_three, stdBasisVec_def, cross_apply]; ring

@[simp, grind =] theorem morseGradVec_one (K : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    morseGradVec K R 1 = K 0 * R 0 2 - K 2 * R 2 0 := by
  simp [morseGradVec_def, Fin.sum_univ_three, stdBasisVec_def, cross_apply]; ring

@[simp, grind =] theorem morseGradVec_two (K : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) :
    morseGradVec K R 2 = K 1 * R 1 0 - K 0 * R 0 1 := by
  simp [morseGradVec_def, Fin.sum_univ_three, stdBasisVec_def, cross_apply]; ring

@[simp, grind =] theorem morseGradVec_one_mat (K : Fin 3 → ℝ) : morseGradVec K 1 = 0 := by
  ext i; fin_cases i <;> simp

/-- Time-derivative expression
$w(R, \Omega) = \sum_{i=1}^3 K_i\,\mathbf{e}_i \times (\Omega \times R^\top \mathbf{e}_i)$. -/
def morseGradDerivVec (K : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (Ω : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  ∑ i : Fin 3, K i • (stdBasisVec i ⨯₃ (Ω ⨯₃ (Rᵀ *ᵥ stdBasisVec i)))

theorem morseGradDerivVec_def (K : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (Ω : Fin 3 → ℝ) :
    morseGradDerivVec K R Ω =
      ∑ i : Fin 3, K i • (stdBasisVec i ⨯₃ (Ω ⨯₃ (Rᵀ *ᵥ stdBasisVec i))) := rfl

@[simp, grind =] theorem morseGradDerivVec_zero (K : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (Ω : Fin 3 → ℝ) : morseGradDerivVec K R Ω 0 =
      K 2 * (R 2 2 * Ω 0 - R 2 0 * Ω 2) - K 1 * (R 1 0 * Ω 1 - R 1 1 * Ω 0) := by
  simp [morseGradDerivVec_def, Fin.sum_univ_three, stdBasisVec_def, cross_apply]; ring

@[simp, grind =] theorem morseGradDerivVec_one (K : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (Ω : Fin 3 → ℝ) : morseGradDerivVec K R Ω 1 =
      K 0 * (R 0 0 * Ω 1 - R 0 1 * Ω 0) - K 2 * (R 2 1 * Ω 2 - R 2 2 * Ω 1) := by
  simp [morseGradDerivVec_def, Fin.sum_univ_three, stdBasisVec_def, cross_apply]; ring

@[simp, grind =] theorem morseGradDerivVec_two (K : Fin 3 → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (Ω : Fin 3 → ℝ) : morseGradDerivVec K R Ω 2 =
      K 1 * (R 1 1 * Ω 2 - R 1 2 * Ω 1) - K 0 * (R 0 2 * Ω 0 - R 0 0 * Ω 2) := by
  simp [morseGradDerivVec_def, Fin.sum_univ_three, stdBasisVec_def, cross_apply]; ring

/-- Time derivative of the Morse function:
$\frac{\mathrm{d}}{\mathrm{d}t}\langle K, I - R(t) \rangle = \Omega(t)^\top s_K(R(t))$. -/
theorem hasDerivAt_morseFunction (K : Fin 3 → ℝ)
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Ω : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hR : HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ (Ω t)) t) :
    HasDerivAt (fun s ↦ morseFunction K (R s)) (Ω t ⬝ᵥ morseGradVec K (R t)) t := by
  have hRe := hasDerivAt_matrix_iff.mp hR
  have h0 : HasDerivAt (fun s ↦ K 0 * (1 - R s 0 0))
      (K 0 * (0 - (R t * TauCeti.crossProductMatrix ℝ (Ω t)) 0 0)) t :=
    ((hasDerivAt_const t 1).sub (hRe 0 0)).const_mul (K 0)
  have h1 : HasDerivAt (fun s ↦ K 1 * (1 - R s 1 1))
      (K 1 * (0 - (R t * TauCeti.crossProductMatrix ℝ (Ω t)) 1 1)) t :=
    ((hasDerivAt_const t 1).sub (hRe 1 1)).const_mul (K 1)
  have h2 : HasDerivAt (fun s ↦ K 2 * (1 - R s 2 2))
      (K 2 * (0 - (R t * TauCeti.crossProductMatrix ℝ (Ω t)) 2 2)) t :=
    ((hasDerivAt_const t 1).sub (hRe 2 2)).const_mul (K 2)
  have hsum : HasDerivAt (fun s ↦ morseFunction K (R s))
      (K 0 * (0 - (R t * TauCeti.crossProductMatrix ℝ (Ω t)) 0 0) +
        K 1 * (0 - (R t * TauCeti.crossProductMatrix ℝ (Ω t)) 1 1) +
        K 2 * (0 - (R t * TauCeti.crossProductMatrix ℝ (Ω t)) 2 2)) t :=
    ((h0.add h1).add h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ morseFunction_eq K (R s))
  refine hsum.congr_deriv ?_
  simp only [Fin.sum_univ_three, Matrix.mul_apply, TauCeti.crossProductMatrix_apply, dotProduct,
    morseGradVec_zero, morseGradVec_one, morseGradVec_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Time derivative of the Morse gradient vector $s_K(R(t))$ along $\dot{R} = R\Omega^\times$. -/
theorem hasDerivAt_morseGradVec (K : Fin 3 → ℝ)
    {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Ω : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hR : HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ (Ω t)) t) :
    HasDerivAt (fun s ↦ morseGradVec K (R s)) (morseGradDerivVec K (R t) (Ω t)) t := by
  have hRe := hasDerivAt_matrix_iff.mp hR
  refine hasDerivAt_pi.mpr fun k ↦ ?_
  fin_cases k <;> dsimp
  · refine ((((hRe 2 1).const_mul (K 2)).sub ((hRe 1 2).const_mul (K 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ morseGradVec_zero K (R s))).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
      morseGradDerivVec_zero, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  · refine ((((hRe 0 2).const_mul (K 0)).sub ((hRe 2 0).const_mul (K 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ morseGradVec_one K (R s))).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
      morseGradDerivVec_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  · refine ((((hRe 1 0).const_mul (K 1)).sub ((hRe 0 1).const_mul (K 0))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ morseGradVec_two K (R s))).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
      morseGradDerivVec_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring

theorem hasDerivAt_morseFunction_attTrackingErr (K : Fin 3 → ℝ)
    {R_d R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Ω_d Ω : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hR_dSO : R_d t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRSO : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR_d : HasDerivAt R_d (R_d t * TauCeti.crossProductMatrix ℝ (Ω_d t)) t)
    (hR : HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ (Ω t)) t) :
    HasDerivAt (fun s ↦ morseFunction K (attTrackingErr (R_d s) (R s)))
      (angVelTrackingErr (R_d t) (R t) (Ω_d t) (Ω t) ⬝ᵥ
        morseGradVec K (attTrackingErr (R_d t) (R t))) t :=
  hasDerivAt_morseFunction K (R := fun s ↦ attTrackingErr (R_d s) (R s))
    (Ω := fun s ↦ angVelTrackingErr (R_d s) (R s) (Ω_d s) (Ω s))
    (hasDerivAt_attTrackingErr hR_dSO hRSO hR_d hR)

theorem hasDerivAt_morseGradVec_attTrackingErr (K : Fin 3 → ℝ)
    {R_d R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Ω_d Ω : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hR_dSO : R_d t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRSO : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hR_d : HasDerivAt R_d (R_d t * TauCeti.crossProductMatrix ℝ (Ω_d t)) t)
    (hR : HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ (Ω t)) t) :
    HasDerivAt (fun s ↦ morseGradVec K (attTrackingErr (R_d s) (R s)))
      (morseGradDerivVec K (attTrackingErr (R_d t) (R t))
        (angVelTrackingErr (R_d t) (R t) (Ω_d t) (Ω t))) t :=
  hasDerivAt_morseGradVec K (R := fun s ↦ attTrackingErr (R_d s) (R s))
    (Ω := fun s ↦ angVelTrackingErr (R_d s) (R s) (Ω_d s) (Ω s))
    (hasDerivAt_attTrackingErr hR_dSO hRSO hR_d hR)

theorem hasDerivAt_morseFunction_attEsoErr (K : Fin 3 → ℝ)
    {RHat R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ΩHat Ω : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hRHatSO : RHat t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRSO : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRHat : HasDerivAt RHat (RHat t * TauCeti.crossProductMatrix ℝ (ΩHat t)) t)
    (hR : HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ (Ω t)) t) :
    HasDerivAt (fun s ↦ morseFunction K (attEsoErr (RHat s) (R s)))
      (angVelEsoErr (RHat t) (R t) (ΩHat t) (Ω t) ⬝ᵥ
        morseGradVec K (attEsoErr (RHat t) (R t))) t :=
  hasDerivAt_morseFunction K (R := fun s ↦ attEsoErr (RHat s) (R s))
    (Ω := fun s ↦ angVelEsoErr (RHat s) (R s) (ΩHat s) (Ω s))
    (hasDerivAt_attEsoErr hRHatSO hRSO hRHat hR)

theorem hasDerivAt_morseGradVec_attEsoErr (K : Fin 3 → ℝ)
    {RHat R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ΩHat Ω : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hRHatSO : RHat t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRSO : R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hRHat : HasDerivAt RHat (RHat t * TauCeti.crossProductMatrix ℝ (ΩHat t)) t)
    (hR : HasDerivAt R (R t * TauCeti.crossProductMatrix ℝ (Ω t)) t) :
    HasDerivAt (fun s ↦ morseGradVec K (attEsoErr (RHat s) (R s)))
      (morseGradDerivVec K (attEsoErr (RHat t) (R t))
        (angVelEsoErr (RHat t) (R t) (ΩHat t) (Ω t))) t :=
  hasDerivAt_morseGradVec K (R := fun s ↦ attEsoErr (RHat s) (R s))
    (Ω := fun s ↦ angVelEsoErr (RHat s) (R s) (ΩHat s) (Ω s))
    (hasDerivAt_attEsoErr hRHatSO hRSO hRHat hR)

/-! #### Orthogonal and $\mathrm{SO}(3)$ entry, cofactor, and compactness properties -/

theorem sum_sq_row_eq_one_of_mem_orthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (i : Fin 3) :
    R i 0 ^ 2 + R i 1 ^ 2 + R i 2 ^ 2 = 1 := by
  have hii := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).mp hR) i) i
  simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using hii

theorem sum_sq_col_eq_one_of_mem_orthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (j : Fin 3) :
    R 0 j ^ 2 + R 1 j ^ 2 + R 2 j ^ 2 = 1 := by
  have hjj := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).mp hR) j) j
  simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using hjj

private theorem sq_entry_le_one_of_mem_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i j : Fin 3) : R i j ^ 2 ≤ 1 := by
  have hrow := sum_sq_row_eq_one_of_mem_orthogonalGroup hR.1 i
  fin_cases j <;> dsimp <;> nlinarith [sq_nonneg (R i 0), sq_nonneg (R i 1), sq_nonneg (R i 2)]

private theorem abs_entry_le_one_of_mem_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i j : Fin 3) : |R i j| ≤ 1 :=
  abs_le.mpr (abs_le_of_sq_le_sq' (by simpa using sq_entry_le_one_of_mem_SO3 hR i j) zero_le_one)

private theorem one_sub_diag_nonneg_of_mem_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i : Fin 3) : 0 ≤ 1 - R i i := by
  linarith [(abs_le.mp (abs_entry_le_one_of_mem_SO3 hR i i)).2]

private theorem entry_ge_neg_one_of_mem_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i j : Fin 3) : -1 ≤ R i j :=
  (abs_le.mp (abs_entry_le_one_of_mem_SO3 hR i j)).1

theorem adjugate_eq_transpose_of_mem_SO3 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : R.adjugate = Rᵀ := by
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hR.1
  have hdet : R.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).2
  calc R.adjugate
      = 1 * R.adjugate := (Matrix.one_mul _).symm
    _ = (Rᵀ * R) * R.adjugate := by rw [hRtR]
    _ = Rᵀ * (R * R.adjugate) := Matrix.mul_assoc _ _ _
    _ = Rᵀ * 1 := by rw [Matrix.mul_adjugate, hdet, one_smul]
    _ = Rᵀ := Matrix.mul_one _

/-- Compactness of $\mathrm{SO}(3)$ in $\mathbb{R}^{3 \times 3}$. -/
theorem isCompact_specialOrthogonalGroup3 :
    IsCompact (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
  have hbox : IsCompact
      (Set.univ.pi fun _ : Fin 3 ↦ Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcl : IsClosed
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
    have hEq :
        (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) =
          {R | Rᵀ * R = 1} ∩ {R | R.det = 1} := by
      ext R; simp [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
    rw [hEq]
    have hmul : Continuous fun R : Matrix (Fin 3) (Fin 3) ℝ ↦ Rᵀ * R :=
      continuous_id.matrix_transpose.matrix_mul continuous_id
    exact (isClosed_eq hmul continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  refine hbox.of_isClosed_subset hcl fun R hR i _ j _ ↦ ?_
  exact abs_le.mp (abs_entry_le_one_of_mem_SO3 hR i j)

theorem morseFunction_nonneg_of_mem_SO3 {K : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hK : ∀ i, 0 ≤ K i) (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    0 ≤ morseFunction K R := by
  rw [morseFunction_eq]
  exact add_nonneg (add_nonneg (mul_nonneg (hK 0) (one_sub_diag_nonneg_of_mem_SO3 hR 0))
    (mul_nonneg (hK 1) (one_sub_diag_nonneg_of_mem_SO3 hR 1)))
    (mul_nonneg (hK 2) (one_sub_diag_nonneg_of_mem_SO3 hR 2))

theorem morseFunction_eq_zero_iff_of_mem_SO3 {K : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hK : ∀ i, 0 < K i) (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    morseFunction K R = 0 ↔ R = 1 := by
  refine ⟨fun hm ↦ ?_, fun h ↦ by subst h; exact morseFunction_one K⟩
  rw [morseFunction_eq] at hm
  have hd0 := one_sub_diag_nonneg_of_mem_SO3 hR 0
  have hd1 := one_sub_diag_nonneg_of_mem_SO3 hR 1
  have hd2 := one_sub_diag_nonneg_of_mem_SO3 hR 2
  have ht0 := mul_nonneg (hK 0).le hd0
  have ht1 := mul_nonneg (hK 1).le hd1
  have ht2 := mul_nonneg (hK 2).le hd2
  have hR00 : R 0 0 = 1 := by
    have : K 0 * (1 - R 0 0) = 0 := by linarith only [hm, ht0, ht1, ht2]
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 (hK 0).ne'
    · linarith
  have hR11 : R 1 1 = 1 := by
    have : K 1 * (1 - R 1 1) = 0 := by linarith only [hm, ht0, ht1, ht2]
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (hK 1).ne'
    · linarith
  have hR22 : R 2 2 = 1 := by
    have : K 2 * (1 - R 2 2) = 0 := by linarith only [hm, ht0, ht1, ht2]
    rcases mul_eq_zero.mp this with h2 | h2
    · exact absurd h2 (hK 2).ne'
    · linarith
  have hr0 := sum_sq_row_eq_one_of_mem_orthogonalGroup hR.1 0
  have hr1 := sum_sq_row_eq_one_of_mem_orthogonalGroup hR.1 1
  have hr2 := sum_sq_row_eq_one_of_mem_orthogonalGroup hR.1 2
  rw [hR00] at hr0; rw [hR11] at hr1; rw [hR22] at hr2
  ext i j; fin_cases i <;> fin_cases j
  · simpa using hR00
  · simp; nlinarith only [hr0, sq_nonneg (R 0 1), sq_nonneg (R 0 2)]
  · simp; nlinarith only [hr0, sq_nonneg (R 0 1), sq_nonneg (R 0 2)]
  · simp; nlinarith only [hr1, sq_nonneg (R 1 0), sq_nonneg (R 1 2)]
  · simpa using hR11
  · simp; nlinarith only [hr1, sq_nonneg (R 1 0), sq_nonneg (R 1 2)]
  · simp; nlinarith only [hr2, sq_nonneg (R 2 0), sq_nonneg (R 2 1)]
  · simp; nlinarith only [hr2, sq_nonneg (R 2 0), sq_nonneg (R 2 1)]
  · simpa using hR22

theorem morseFunction_pos_of_ne_one {K : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hK : ∀ i, 0 < K i) (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (hne : R ≠ 1) :
    0 < morseFunction K R :=
  lt_of_le_of_ne (morseFunction_nonneg_of_mem_SO3 (fun i ↦ (hK i).le) hR)
    (Ne.symm ((morseFunction_eq_zero_iff_of_mem_SO3 hK hR).not.mpr hne))

/-- If $0 < K_3 \le K_2 \le K_1$ and $R \in \mathrm{SO}(3)$ has $\langle K, I - R \rangle \le
3 K_3$, then $\mathrm{tr}(R) \ge 0$. -/
theorem trace_nonneg_of_morseFunction_le {K : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hK2pos : 0 < K 2) (hK21 : K 2 ≤ K 1) (hK10 : K 1 ≤ K 0)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hm : morseFunction K R ≤ 3 * K 2) : 0 ≤ R.trace := by
  have hd0 := one_sub_diag_nonneg_of_mem_SO3 hR 0
  have hd1 := one_sub_diag_nonneg_of_mem_SO3 hR 1
  have hm0 := mul_le_mul_of_nonneg_right (le_trans hK21 hK10) hd0
  have hm1 := mul_le_mul_of_nonneg_right hK21 hd1
  rw [morseFunction_eq] at hm
  rw [Matrix.trace_fin_three]
  have hle : K 2 * (3 - (R 0 0 + R 1 1 + R 2 2)) ≤ 3 * K 2 := by linarith only [hm, hm0, hm1]
  nlinarith only [hle, hK2pos]

end MorseFunction

/-! ### 2. Sign Set $\mathcal{S}$, Topological Boundary Observation, and Trace Neighborhood -/

section MorseNeighborhoods

/-- Sign-constrained subset $\mathcal{S} = \{R \in \mathrm{SO}(3) \mid R_{ii} \ge 0,\ R_{ij}
R_{ji} \le 0\ (\forall i \ne j)\}$. -/
def morseSignSet : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ |
    (∀ i, 0 ≤ R i i) ∧ ∀ i j, i ≠ j → R i j * R j i ≤ 0}

theorem morseSignSet_def :
    morseSignSet = {R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ |
      (∀ i, 0 ≤ R i i) ∧ ∀ i j, i ≠ j → R i j * R j i ≤ 0} := rfl

@[simp, grind =] theorem mem_morseSignSet_iff {R : Matrix (Fin 3) (Fin 3) ℝ} :
    R ∈ morseSignSet ↔ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      (∀ i, 0 ≤ R i i) ∧ ∀ i j, i ≠ j → R i j * R j i ≤ 0 := Iff.rfl

theorem one_mem_morseSignSet : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ morseSignSet :=
  ⟨Submonoid.one_mem _, fun i ↦ by simp, fun _ _ hij ↦ by simp [Matrix.one_apply_ne hij]⟩

theorem isClosed_morseSignSet : IsClosed morseSignSet := by
  have hEq : morseSignSet =
      (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ)) ∩
        ((⋂ i : Fin 3, {R | 0 ≤ R i i}) ∩
          ⋂ (i : Fin 3) (j : Fin 3) (_ : i ≠ j), {R | R i j * R j i ≤ 0}) := by
    ext R; simp [morseSignSet_def]
  rw [hEq]
  refine isCompact_specialOrthogonalGroup3.isClosed.inter (IsClosed.inter ?_ ?_)
  · exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_id.matrix_elem i i)
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le ((continuous_id.matrix_elem i j).mul (continuous_id.matrix_elem j i))
        continuous_const

/-- Lower bound $s_K(R)^\top s_K(R) \ge \langle K, I - R \rangle$ on $\mathcal{S}$ when
$K_i \ge 1$. -/
theorem morseFunction_le_dotProduct_morseGradVec_of_mem_morseSignSet
    {K : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hK : ∀ i, 1 ≤ K i) (hR : R ∈ morseSignSet) :
    morseFunction K R ≤ morseGradVec K R ⬝ᵥ morseGradVec K R := by
  rcases hR with ⟨hSO, hdiag, hoff⟩
  have hr0 := sum_sq_row_eq_one_of_mem_orthogonalGroup hSO.1 0
  have hr1 := sum_sq_row_eq_one_of_mem_orthogonalGroup hSO.1 1
  have hr2 := sum_sq_row_eq_one_of_mem_orthogonalGroup hSO.1 2
  have hd0 := one_sub_diag_nonneg_of_mem_SO3 hSO 0
  have hd1 := one_sub_diag_nonneg_of_mem_SO3 hSO 1
  have hd2 := one_sub_diag_nonneg_of_mem_SO3 hSO 2
  have hK0sq : K 0 ≤ K 0 ^ 2 := by nlinarith only [hK 0]
  have hK1sq : K 1 ≤ K 1 ^ 2 := by nlinarith only [hK 1]
  have hK2sq : K 2 ≤ K 2 ^ 2 := by nlinarith only [hK 2]
  have hb0 : K 0 * (1 - R 0 0) ≤ K 0 ^ 2 * (R 0 1 ^ 2 + R 0 2 ^ 2) := by
    have h1 : K 0 * (1 - R 0 0) ≤ K 0 ^ 2 * (1 - R 0 0) := mul_le_mul_of_nonneg_right hK0sq hd0
    have h2 : K 0 ^ 2 * (1 - R 0 0) ≤ K 0 ^ 2 * ((1 + R 0 0) * (1 - R 0 0)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hd0 (by linarith only [hdiag 0]))
        (sq_nonneg _)
    have h3 : (1 + R 0 0) * (1 - R 0 0) = R 0 1 ^ 2 + R 0 2 ^ 2 := by linarith only [hr0]
    exact h1.trans (h2.trans_eq (congrArg (K 0 ^ 2 * ·) h3))
  have hb1 : K 1 * (1 - R 1 1) ≤ K 1 ^ 2 * (R 1 0 ^ 2 + R 1 2 ^ 2) := by
    have h1 : K 1 * (1 - R 1 1) ≤ K 1 ^ 2 * (1 - R 1 1) := mul_le_mul_of_nonneg_right hK1sq hd1
    have h2 : K 1 ^ 2 * (1 - R 1 1) ≤ K 1 ^ 2 * ((1 + R 1 1) * (1 - R 1 1)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hd1 (by linarith only [hdiag 1]))
        (sq_nonneg _)
    have h3 : (1 + R 1 1) * (1 - R 1 1) = R 1 0 ^ 2 + R 1 2 ^ 2 := by linarith only [hr1]
    exact h1.trans (h2.trans_eq (congrArg (K 1 ^ 2 * ·) h3))
  have hb2 : K 2 * (1 - R 2 2) ≤ K 2 ^ 2 * (R 2 0 ^ 2 + R 2 1 ^ 2) := by
    have h1 : K 2 * (1 - R 2 2) ≤ K 2 ^ 2 * (1 - R 2 2) := mul_le_mul_of_nonneg_right hK2sq hd2
    have h2 : K 2 ^ 2 * (1 - R 2 2) ≤ K 2 ^ 2 * ((1 + R 2 2) * (1 - R 2 2)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hd2 (by linarith only [hdiag 2]))
        (sq_nonneg _)
    have h3 : (1 + R 2 2) * (1 - R 2 2) = R 2 0 ^ 2 + R 2 1 ^ 2 := by linarith only [hr2]
    exact h1.trans (h2.trans_eq (congrArg (K 2 ^ 2 * ·) h3))
  have hcross12 : 0 ≤ -(2 * (K 2 * K 1) * (R 1 2 * R 2 1)) := by
    have h1 : 0 ≤ 2 * (K 2 * K 1) := by nlinarith only [hK 2, hK 1]
    have h2 : R 1 2 * R 2 1 ≤ 0 := hoff 1 2 (by decide)
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h1 h2)
  have hcross02 : 0 ≤ -(2 * (K 0 * K 2) * (R 0 2 * R 2 0)) := by
    have h1 : 0 ≤ 2 * (K 0 * K 2) := by nlinarith only [hK 0, hK 2]
    have h2 : R 0 2 * R 2 0 ≤ 0 := hoff 0 2 (by decide)
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h1 h2)
  have hcross01 : 0 ≤ -(2 * (K 1 * K 0) * (R 0 1 * R 1 0)) := by
    have h1 : 0 ≤ 2 * (K 1 * K 0) := by nlinarith only [hK 1, hK 0]
    have h2 : R 0 1 * R 1 0 ≤ 0 := hoff 0 1 (by decide)
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h1 h2)
  rw [morseFunction_eq]
  simp only [dotProduct, Fin.sum_univ_three, morseGradVec_zero, morseGradVec_one, morseGradVec_two]
  have hexp :
      K 0 ^ 2 * (R 0 1 ^ 2 + R 0 2 ^ 2) + K 1 ^ 2 * (R 1 0 ^ 2 + R 1 2 ^ 2) +
          K 2 ^ 2 * (R 2 0 ^ 2 + R 2 1 ^ 2) +
          (-(2 * (K 2 * K 1) * (R 1 2 * R 2 1)) + -(2 * (K 0 * K 2) * (R 0 2 * R 2 0)) +
            -(2 * (K 1 * K 0) * (R 0 1 * R 1 0))) =
        (K 2 * R 2 1 - K 1 * R 1 2) * (K 2 * R 2 1 - K 1 * R 1 2) +
          (K 0 * R 0 2 - K 2 * R 2 0) * (K 0 * R 0 2 - K 2 * R 2 0) +
          (K 1 * R 1 0 - K 0 * R 0 1) * (K 1 * R 1 0 - K 0 * R 0 1) := by ring
  linarith only [hb0, hb1, hb2, hcross12, hcross02, hcross01, hexp]

/-- Rodrigues rotation $\exp(\theta u^\times) \in \mathrm{SO}(3)$ around the diagonal axis
$u = (1/\sqrt{2}, 1/\sqrt{2}, 0)^\top$. -/
noncomputable def diagAxisRot (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (1 + Real.cos θ) / 2 | 0, 1 => (1 - Real.cos θ) / 2
    | 0, 2 => Real.sin θ / Real.sqrt 2
    | 1, 0 => (1 - Real.cos θ) / 2 | 1, 1 => (1 + Real.cos θ) / 2
    | 1, 2 => -Real.sin θ / Real.sqrt 2
    | 2, 0 => -Real.sin θ / Real.sqrt 2 | 2, 1 => Real.sin θ / Real.sqrt 2 | 2, 2 => Real.cos θ

@[simp] theorem diagAxisRot_zero : diagAxisRot 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagAxisRot]

theorem continuous_diagAxisRot : Continuous diagAxisRot := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp [diagAxisRot] <;> fun_prop

theorem diagAxisRot_entry_01 (θ : ℝ) : diagAxisRot θ 0 1 = (1 - Real.cos θ) / 2 := rfl
theorem diagAxisRot_entry_10 (θ : ℝ) : diagAxisRot θ 1 0 = (1 - Real.cos θ) / 2 := rfl

theorem diagAxisRot_mem_SO3 (θ : ℝ) :
    diagAxisRot θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, diagAxisRot] <;>
      field_simp <;> nlinarith only [hsq, hsc]
  · rw [Matrix.det_fin_three]; simp [diagAxisRot]; field_simp; nlinarith only [hsq, hsc]

theorem diagAxisRot_not_mem_morseSignSet {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    diagAxisRot θ ∉ morseSignSet := by
  intro hmem
  have hcos : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hπ.le h0
  have hprod : 0 < diagAxisRot θ 0 1 * diagAxisRot θ 1 0 := by
    rw [diagAxisRot_entry_01, diagAxisRot_entry_10]; positivity
  linarith only [hprod, hmem.2.2 0 1 (by decide)]

/-- Topological boundary theorem: $I$ does **not** belong to the $\mathrm{SO}(3)$-subspace
interior of `morseSignSet`. -/
theorem one_not_mem_interior_morseSignSet_so3 :
    (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∉
      interior {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ |
        (R : Matrix (Fin 3) (Fin 3) ℝ) ∈ morseSignSet} := by
  rw [mem_interior_iff_mem_nhds]
  intro hnhds
  let γ : ℝ → Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    fun θ ↦ ⟨diagAxisRot θ, diagAxisRot_mem_SO3 θ⟩
  have hcont : Continuous γ := continuous_diagAxisRot.subtype_mk _
  have hγ0 : γ 0 = 1 := Subtype.ext diagAxisRot_zero
  have hev : ∀ᶠ θ in 𝓝 (0 : ℝ), (γ θ : Matrix (Fin 3) (Fin 3) ℝ) ∈ morseSignSet := by
    have h1 := hcont.continuousAt (x := 0)
    rw [ContinuousAt, hγ0] at h1
    exact h1.eventually hnhds
  rw [Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨ε, hε, hball⟩
  let θ := min (ε / 2) (Real.pi / 2)
  have hθ_pos : 0 < θ := lt_min (half_pos hε) (half_pos Real.pi_pos)
  have hθ_lt_ε : dist θ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hθ_lt_π : θ < Real.pi :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self Real.pi_pos)
  exact diagAxisRot_not_mem_morseSignSet hθ_pos hθ_lt_π (hball hθ_lt_ε)

/-- Closed trace-nonnegative neighborhood
$\mathcal{S}_{\mathrm{tr}} = \{R \in \mathrm{SO}(3) \mid \mathrm{tr}(R) \ge 0\}$. -/
def morseTraceNonnegSet : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ | 0 ≤ R.trace}

theorem morseTraceNonnegSet_def :
    morseTraceNonnegSet = {R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ | 0 ≤ R.trace} := rfl

@[simp, grind =] theorem mem_morseTraceNonnegSet_iff {R : Matrix (Fin 3) (Fin 3) ℝ} :
    R ∈ morseTraceNonnegSet ↔ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧ 0 ≤ R.trace :=
  Iff.rfl

theorem morseSignSet_subset_morseTraceNonnegSet : morseSignSet ⊆ morseTraceNonnegSet := by
  rintro R ⟨hSO, hdiag, _⟩
  exact ⟨hSO, by rw [Matrix.trace_fin_three]; linarith [hdiag 0, hdiag 1, hdiag 2]⟩

theorem isClosed_morseTraceNonnegSet : IsClosed morseTraceNonnegSet :=
  isCompact_specialOrthogonalGroup3.isClosed.inter
    (isClosed_le continuous_const continuous_id.matrix_trace)

/-- The identity matrix $I$ lies in the $\mathrm{SO}(3)$-subspace interior of
`morseTraceNonnegSet`. -/
theorem one_mem_interior_morseTraceNonnegSet_so3 :
    (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∈
      interior {R : Matrix.specialOrthogonalGroup (Fin 3) ℝ |
        (R : Matrix (Fin 3) (Fin 3) ℝ) ∈ morseTraceNonnegSet} := by
  rw [mem_interior]
  refine ⟨{R : Matrix.specialOrthogonalGroup (Fin 3) ℝ |
    0 < (R : Matrix (Fin 3) (Fin 3) ℝ).trace}, fun R hR ↦ ⟨R.2, hR.le⟩,
    isOpen_lt continuous_const continuous_subtype_val.matrix_trace, ?_⟩
  change (0 : ℝ) < (1 : Matrix (Fin 3) (Fin 3) ℝ).trace
  simp

/-- Sharp repaired Morse gradient bound: for $1 \le K_3 \le K_2 \le K_1$ and every
$R \in \mathcal{S}_{\mathrm{tr}} = \{R \in \mathrm{SO}(3) \mid \mathrm{tr}(R) \ge 0\}$,
$s_K(R)^\top s_K(R) \ge \langle K, I - R \rangle$. -/
theorem morseFunction_le_dotProduct_morseGradVec_of_trace_nonneg
    {K : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hK2 : 1 ≤ K 2) (hK21 : K 2 ≤ K 1) (hK10 : K 1 ≤ K 0)
    (hR : R ∈ morseTraceNonnegSet) :
    morseFunction K R ≤ morseGradVec K R ⬝ᵥ morseGradVec K R := by
  rcases hR with ⟨hSO, htr⟩
  rw [Matrix.trace_fin_three] at htr
  have hr0 := sum_sq_row_eq_one_of_mem_orthogonalGroup hSO.1 0
  have hr1 := sum_sq_row_eq_one_of_mem_orthogonalGroup hSO.1 1
  have hr2 := sum_sq_row_eq_one_of_mem_orthogonalGroup hSO.1 2
  have hc0 := sum_sq_col_eq_one_of_mem_orthogonalGroup hSO.1 0
  have hc1 := sum_sq_col_eq_one_of_mem_orthogonalGroup hSO.1 1
  have hc2 := sum_sq_col_eq_one_of_mem_orthogonalGroup hSO.1 2
  have hadj := (adjugate_eq_transpose_of_mem_SO3 hSO).symm.trans (Matrix.adjugate_fin_three R)
  have hcf0 : R 0 0 = R 1 1 * R 2 2 - R 1 2 * R 2 1 := by
    simpa using congrFun (congrFun hadj 0) 0
  have hcf1 : R 1 1 = R 0 0 * R 2 2 - R 0 2 * R 2 0 := by
    simpa using congrFun (congrFun hadj 1) 1
  have hcf2 : R 2 2 = R 0 0 * R 1 1 - R 0 1 * R 1 0 := by
    simpa using congrFun (congrFun hadj 2) 2
  have hskew0 : (R 2 1 - R 1 2) ^ 2 =
      (1 + R 0 0 + R 1 1 + R 2 2) * (1 + R 0 0 - R 1 1 - R 2 2) := by
    linear_combination hr1 + hr2 - hc0 - 2 * hcf0
  have hskew1 : (R 0 2 - R 2 0) ^ 2 =
      (1 + R 0 0 + R 1 1 + R 2 2) * (1 - R 0 0 + R 1 1 - R 2 2) := by
    linear_combination hr0 + hr2 - hc1 - 2 * hcf1
  have hskew2 : (R 1 0 - R 0 1) ^ 2 =
      (1 + R 0 0 + R 1 1 + R 2 2) * (1 - R 0 0 - R 1 1 + R 2 2) := by
    linear_combination hr0 + hr1 - hc2 - 2 * hcf2
  have hdiffA : R 2 1 ^ 2 - R 1 2 ^ 2 = R 1 0 ^ 2 - R 0 1 ^ 2 := by
    linear_combination hc1 - hr1
  have hdiffB : R 1 0 ^ 2 - R 0 1 ^ 2 = R 0 2 ^ 2 - R 2 0 ^ 2 := by
    linear_combination hc0 - hr0
  have hdiff1 : R 2 1 ^ 2 - R 1 2 ^ 2 = R 0 2 ^ 2 - R 2 0 ^ 2 := hdiffA.trans hdiffB
  have hfour :
      4 * (morseGradVec K R ⬝ᵥ morseGradVec K R) =
        (K 1 + K 2) ^ 2 * (R 2 1 - R 1 2) ^ 2 + (K 0 + K 2) ^ 2 * (R 0 2 - R 2 0) ^ 2 +
          (K 0 + K 1) ^ 2 * (R 1 0 - R 0 1) ^ 2 + (K 2 - K 1) ^ 2 * (R 2 1 + R 1 2) ^ 2 +
          (K 0 - K 2) ^ 2 * (R 0 2 + R 2 0) ^ 2 + (K 1 - K 0) ^ 2 * (R 1 0 + R 0 1) ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three, morseGradVec_zero, morseGradVec_one,
      morseGradVec_two]
    linear_combination 2 * (K 2 ^ 2 - K 1 ^ 2) * hdiff1 + 2 * (K 1 ^ 2 - K 0 ^ 2) * hdiffB
  have htr1 : 1 ≤ 1 + R 0 0 + R 1 1 + R 2 2 := by linarith only [htr]
  have htr_pos : 0 < 1 + R 0 0 + R 1 1 + R 2 2 := by linarith only [htr1]
  have hu0 : 0 ≤ 1 + R 0 0 - R 1 1 - R 2 2 := by
    have h := sq_nonneg (R 2 1 - R 1 2); rw [hskew0] at h
    exact nonneg_of_mul_nonneg_right h htr_pos
  have hu1 : 0 ≤ 1 - R 0 0 + R 1 1 - R 2 2 := by
    have h := sq_nonneg (R 0 2 - R 2 0); rw [hskew1] at h
    exact nonneg_of_mul_nonneg_right h htr_pos
  have hu2 : 0 ≤ 1 - R 0 0 - R 1 1 + R 2 2 := by
    have h := sq_nonneg (R 1 0 - R 0 1); rw [hskew2] at h
    exact nonneg_of_mul_nonneg_right h htr_pos
  have hc0' : 2 * (K 1 + K 2) ≤ (K 1 + K 2) ^ 2 * (1 + R 0 0 + R 1 1 + R 2 2) := by
    nlinarith only [hK2, hK21, htr1]
  have hc1' : 2 * (K 0 + K 2) ≤ (K 0 + K 2) ^ 2 * (1 + R 0 0 + R 1 1 + R 2 2) := by
    nlinarith only [hK2, hK21, hK10, htr1]
  have hc2' : 2 * (K 0 + K 1) ≤ (K 0 + K 1) ^ 2 * (1 + R 0 0 + R 1 1 + R 2 2) := by
    nlinarith only [hK2, hK21, hK10, htr1]
  have h1 : 2 * (K 1 + K 2) * (1 + R 0 0 - R 1 1 - R 2 2) ≤
      (K 1 + K 2) ^ 2 * (R 2 1 - R 1 2) ^ 2 := by
    rw [hskew0, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hc0' hu0
  have h2 : 2 * (K 0 + K 2) * (1 - R 0 0 + R 1 1 - R 2 2) ≤
      (K 0 + K 2) ^ 2 * (R 0 2 - R 2 0) ^ 2 := by
    rw [hskew1, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hc1' hu1
  have h3 : 2 * (K 0 + K 1) * (1 - R 0 0 - R 1 1 + R 2 2) ≤
      (K 0 + K 1) ^ 2 * (R 1 0 - R 0 1) ^ 2 := by
    rw [hskew2, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hc2' hu2
  have hmorse4 : 4 * morseFunction K R =
      2 * (K 1 + K 2) * (1 + R 0 0 - R 1 1 - R 2 2) +
        2 * (K 0 + K 2) * (1 - R 0 0 + R 1 1 - R 2 2) +
        2 * (K 0 + K 1) * (1 - R 0 0 - R 1 1 + R 2 2) := by rw [morseFunction_eq]; ring
  linarith only [hmorse4, hfour, h1, h2, h3,
    mul_nonneg (sq_nonneg (K 2 - K 1)) (sq_nonneg (R 2 1 + R 1 2)),
    mul_nonneg (sq_nonneg (K 0 - K 2)) (sq_nonneg (R 0 2 + R 2 0)),
    mul_nonneg (sq_nonneg (K 1 - K 0)) (sq_nonneg (R 1 0 + R 0 1))]

theorem morseFunction_le_dotProduct_morseGradVec_of_morseFunction_le_three_mul
    {K : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hK2 : 1 ≤ K 2) (hK21 : K 2 ≤ K 1) (hK10 : K 1 ≤ K 0)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hm : morseFunction K R ≤ 3 * K 2) :
    morseFunction K R ≤ morseGradVec K R ⬝ᵥ morseGradVec K R :=
  morseFunction_le_dotProduct_morseGradVec_of_trace_nonneg hK2 hK21 hK10
    ⟨hR, trace_nonneg_of_morseFunction_le (lt_of_lt_of_le zero_lt_one hK2) hK21 hK10 hR hm⟩

end MorseNeighborhoods

/-! ### 3. Critical Points, Global Extremes, and Sublevel Positivity on $\mathrm{SO}(3)$ -/

section CriticalPoints

/-- Critical set $C = \{I, \mathrm{diag}(1,-1,-1), \mathrm{diag}(-1,1,-1),
\mathrm{diag}(-1,-1,1)\} \subset \mathrm{SO}(3)$. -/
def morseCriticalSet : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {1, Matrix.diagonal ![1, -1, -1], Matrix.diagonal ![-1, 1, -1], Matrix.diagonal ![-1, -1, 1]}

theorem morseCriticalSet_def :
    morseCriticalSet = {1, Matrix.diagonal ![1, -1, -1], Matrix.diagonal ![-1, 1, -1],
      Matrix.diagonal ![-1, -1, 1]} := rfl

@[simp, grind =] theorem mem_morseCriticalSet_iff {R : Matrix (Fin 3) (Fin 3) ℝ} :
    R ∈ morseCriticalSet ↔ R = 1 ∨ R = Matrix.diagonal ![1, -1, -1] ∨
      R = Matrix.diagonal ![-1, 1, -1] ∨ R = Matrix.diagonal ![-1, -1, 1] := by
  simp [morseCriticalSet_def]

theorem finite_morseCriticalSet : morseCriticalSet.Finite := by
  rw [morseCriticalSet_def]; exact ((Set.finite_singleton _).insert _).insert _ |>.insert _

theorem morseCriticalSet_subset_SO3 :
    morseCriticalSet ⊆ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  intro R hR; rw [mem_morseCriticalSet_iff] at hR
  rcases hR with rfl | rfl | rfl | rfl
  · exact Submonoid.one_mem _
  all_goals
    change _ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, by
      simp [Matrix.det_diagonal, Fin.prod_univ_three]⟩

/-- Critical points of $\langle K, I - R \rangle$ on $\mathrm{SO}(3)$ for
$0 < K_3 < K_2 < K_1$: $s_K(R) = 0 \iff R \in C$. -/
theorem morseGradVec_eq_zero_iff_mem_morseCriticalSet
    {K : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hK2 : 0 < K 2) (hK21 : K 2 < K 1) (hK10 : K 1 < K 0)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    morseGradVec K R = 0 ↔ R ∈ morseCriticalSet := by
  refine ⟨fun hs ↦ ?_, fun hC ↦ ?_⟩
  · have hs0 : K 2 * R 2 1 - K 1 * R 1 2 = 0 := by simpa using congrFun hs 0
    have hs1 : K 0 * R 0 2 - K 2 * R 2 0 = 0 := by simpa using congrFun hs 1
    have hs2 : K 1 * R 1 0 - K 0 * R 0 1 = 0 := by simpa using congrFun hs 2
    have hr0 := sum_sq_row_eq_one_of_mem_orthogonalGroup hR.1 0
    have hr1 := sum_sq_row_eq_one_of_mem_orthogonalGroup hR.1 1
    have hr2 := sum_sq_row_eq_one_of_mem_orthogonalGroup hR.1 2
    have hc0 := sum_sq_col_eq_one_of_mem_orthogonalGroup hR.1 0
    have hc1 := sum_sq_col_eq_one_of_mem_orthogonalGroup hR.1 1
    have hdiffA : R 2 1 ^ 2 - R 1 2 ^ 2 = R 1 0 ^ 2 - R 0 1 ^ 2 := by
      linear_combination hc1 - hr1
    have hdiffB : R 1 0 ^ 2 - R 0 1 ^ 2 = R 0 2 ^ 2 - R 2 0 ^ 2 := by
      linear_combination hc0 - hr0
    have hdiff1 : R 2 1 ^ 2 - R 1 2 ^ 2 = R 0 2 ^ 2 - R 2 0 ^ 2 := hdiffA.trans hdiffB
    have hsq12 : K 2 ^ 2 * R 2 1 ^ 2 = K 1 ^ 2 * R 1 2 ^ 2 := by
      linear_combination (K 2 * R 2 1 + K 1 * R 1 2) * hs0
    have hsq02 : K 2 ^ 2 * R 2 0 ^ 2 = K 0 ^ 2 * R 0 2 ^ 2 := by
      linear_combination -(K 0 * R 0 2 + K 2 * R 2 0) * hs1
    have hsq01 : K 1 ^ 2 * R 1 0 ^ 2 = K 0 ^ 2 * R 0 1 ^ 2 := by
      linear_combination (K 1 * R 1 0 + K 0 * R 0 1) * hs2
    have hcomb : (K 1 ^ 2 - K 2 ^ 2) * R 1 2 ^ 2 + (K 0 ^ 2 - K 2 ^ 2) * R 0 2 ^ 2 = 0 := by
      linear_combination K 2 ^ 2 * hdiff1 - hsq12 - hsq02
    have hK12_pos : 0 < K 1 ^ 2 - K 2 ^ 2 := by nlinarith only [hK2, hK21]
    have hK02_pos : 0 < K 0 ^ 2 - K 2 ^ 2 := by nlinarith only [hK2, hK21, hK10]
    have hK01_pos : 0 < K 0 ^ 2 - K 1 ^ 2 := by nlinarith only [hK2, hK21, hK10]
    have hR12 : R 1 2 = 0 := sq_eq_zero_iff.mp (by
      nlinarith only [hcomb, hK12_pos, hK02_pos, sq_nonneg (R 1 2), sq_nonneg (R 0 2)])
    have hR02 : R 0 2 = 0 := sq_eq_zero_iff.mp (by
      nlinarith only [hcomb, hK12_pos, hK02_pos, sq_nonneg (R 1 2), sq_nonneg (R 0 2)])
    have hR21 : R 2 1 = 0 := by
      rw [hR12, mul_zero, sub_zero] at hs0
      exact (mul_eq_zero.mp hs0).resolve_left hK2.ne'
    have hR20 : R 2 0 = 0 := by
      rw [hR02, mul_zero, zero_sub, neg_eq_zero] at hs1
      exact (mul_eq_zero.mp hs1).resolve_left hK2.ne'
    have hcomb2 : (K 0 ^ 2 - K 1 ^ 2) * R 0 1 ^ 2 = 0 := by
      rw [hR02, hR20] at hdiffB; linear_combination K 1 ^ 2 * hdiffB - hsq01
    have hR01 : R 0 1 = 0 :=
      sq_eq_zero_iff.mp (by nlinarith only [hcomb2, hK01_pos, sq_nonneg (R 0 1)])
    have hR10 : R 1 0 = 0 := by
      rw [hR01, mul_zero, sub_zero] at hs2
      exact (mul_eq_zero.mp hs2).resolve_left (by linarith only [hK2, hK21])
    rw [hR01, hR02] at hr0; rw [hR10, hR12] at hr1; rw [hR20, hR21] at hr2
    have hd0 : R 0 0 = 1 ∨ R 0 0 = -1 := sq_eq_one_iff.mp (by linarith only [hr0])
    have hd1 : R 1 1 = 1 ∨ R 1 1 = -1 := sq_eq_one_iff.mp (by linarith only [hr1])
    have hd2 : R 2 2 = 1 ∨ R 2 2 = -1 := sq_eq_one_iff.mp (by linarith only [hr2])
    have hdet : R 0 0 * R 1 1 * R 2 2 = 1 := by
      have hd := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).2
      rw [Matrix.det_fin_three, hR01, hR02, hR10, hR12, hR20, hR21] at hd
      linarith only [hd]
    rw [mem_morseCriticalSet_iff]
    rcases hd0 with h0 | h0 <;> rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2
    · left; ext i j
      fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, hR01, hR02, hR10, hR12, hR20, hR21]
    · exfalso; rw [h0, h1, h2] at hdet; norm_num at hdet
    · exfalso; rw [h0, h1, h2] at hdet; norm_num at hdet
    · right; left; ext i j
      fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, hR01, hR02, hR10, hR12, hR20, hR21]
    · exfalso; rw [h0, h1, h2] at hdet; norm_num at hdet
    · right; right; left; ext i j
      fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, hR01, hR02, hR10, hR12, hR20, hR21]
    · right; right; right; ext i j
      fin_cases i <;> fin_cases j <;> simp [h0, h1, h2, hR01, hR02, hR10, hR12, hR20, hR21]
    · exfalso; rw [h0, h1, h2] at hdet; norm_num at hdet
  · rw [mem_morseCriticalSet_iff] at hC
    rcases hC with rfl | rfl | rfl | rfl <;> (ext i; fin_cases i <;> simp)

/-- Intrinsic criticality on $\mathrm{SO}(3)$: every $\mathrm{SO}(3)$ curve through $R_0$ has
zero directional derivative of $\langle K, I - \gamma(s) \rangle$ at $s = 0$ iff $s_K(R_0) = 0$. -/
theorem forall_deriv_morseFunction_eq_zero_iff_morseGradVec_eq_zero
    (K : Fin 3 → ℝ) {R₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hR₀ : R₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (∀ (γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (γ' : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ s, γ s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) →
      γ 0 = R₀ → HasDerivAt γ γ' 0 →
      HasDerivAt (fun s ↦ morseFunction K (γ s)) 0 0) ↔ morseGradVec K R₀ = 0 := by
  refine ⟨fun hcrit ↦ ?_, fun hs γ γ' hγSO hγ0 hγ' ↦ ?_⟩
  · ext i
    let Ω : Fin 3 → ℝ := stdBasisVec i
    let γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun s ↦ R₀ * NormedSpace.exp (s • TauCeti.crossProductMatrix ℝ Ω)
    have hγSO : ∀ s, γ s ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun s ↦
      Submonoid.mul_mem _ hR₀ (Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup s Ω)
    have hγ0 : γ 0 = R₀ := by simp [γ]
    have hexp' : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • TauCeti.crossProductMatrix ℝ Ω))
        (TauCeti.crossProductMatrix ℝ Ω) 0 := hasDerivAt_matrix_iff.mpr fun p q ↦ by
      simpa using Dynamics.hasDerivAt_exp_smul_entry (TauCeti.crossProductMatrix ℝ Ω) 0 p q
    have hγ' : HasDerivAt γ (γ 0 * TauCeti.crossProductMatrix ℝ Ω) 0 := by
      simpa [γ, hγ0] using hasDerivAt_matrix_mul (hasDerivAt_const 0 R₀) hexp'
    have heq := (hasDerivAt_morseFunction K (Ω := fun _ ↦ Ω) hγ').unique
      (hcrit γ (γ 0 * TauCeti.crossProductMatrix ℝ Ω) hγSO hγ0 hγ')
    rw [hγ0] at heq
    simpa [Ω, dotProduct, Fin.sum_univ_three] using heq
  · have hR' := Dynamics.eq_mul_crossProductMatrix_bodyAngularVel
      (Filter.Eventually.of_forall fun s ↦ (hγSO s).1) (hasDerivAt_matrix_iff.mp hγ')
    rw [hR'] at hγ'
    have hd := hasDerivAt_morseFunction K (Ω := fun _ ↦ Dynamics.bodyAngularVel (γ 0) γ') hγ'
    rwa [hγ0, hs, dotProduct_zero] at hd

@[grind =] theorem morseFunction_diag_one_neg_neg (K : Fin 3 → ℝ) :
    morseFunction K (Matrix.diagonal ![1, -1, -1]) = 2 * (K 1 + K 2) := by simp; ring

@[grind =] theorem morseFunction_diag_neg_one_neg (K : Fin 3 → ℝ) :
    morseFunction K (Matrix.diagonal ![-1, 1, -1]) = 2 * (K 0 + K 2) := by simp; ring

@[grind =] theorem morseFunction_diag_neg_neg_one (K : Fin 3 → ℝ) :
    morseFunction K (Matrix.diagonal ![-1, -1, 1]) = 2 * (K 0 + K 1) := by simp; ring

/-- Global upper bound on $\mathrm{SO}(3)$: $\langle K, I - R \rangle \le 2(K_1 + K_2)$. -/
theorem morseFunction_le_two_mul_add_of_mem_SO3
    {K : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hK2 : 0 ≤ K 2) (hK21 : K 2 ≤ K 1) (hK10 : K 1 ≤ K 0)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    morseFunction K R ≤ 2 * (K 0 + K 1) := by
  have hr0 := sum_sq_row_eq_one_of_mem_orthogonalGroup hR.1 0
  have hr1 := sum_sq_row_eq_one_of_mem_orthogonalGroup hR.1 1
  have hr2 := sum_sq_row_eq_one_of_mem_orthogonalGroup hR.1 2
  have hc0 := sum_sq_col_eq_one_of_mem_orthogonalGroup hR.1 0
  have hc1 := sum_sq_col_eq_one_of_mem_orthogonalGroup hR.1 1
  have hc2 := sum_sq_col_eq_one_of_mem_orthogonalGroup hR.1 2
  have hadj := (adjugate_eq_transpose_of_mem_SO3 hR).symm.trans (Matrix.adjugate_fin_three R)
  have hcf0 : R 0 0 = R 1 1 * R 2 2 - R 1 2 * R 2 1 := by
    simpa using congrFun (congrFun hadj 0) 0
  have hcf1 : R 1 1 = R 0 0 * R 2 2 - R 0 2 * R 2 0 := by
    simpa using congrFun (congrFun hadj 1) 1
  have hcf2 : R 2 2 = R 0 0 * R 1 1 - R 0 1 * R 1 0 := by
    simpa using congrFun (congrFun hadj 2) 2
  have hsum_skew :
      (R 2 1 - R 1 2) ^ 2 + (R 0 2 - R 2 0) ^ 2 + (R 1 0 - R 0 1) ^ 2 =
        (1 + R 0 0 + R 1 1 + R 2 2) * (3 - (R 0 0 + R 1 1 + R 2 2)) := by
    linear_combination 2 * hr0 + 2 * hr1 + 2 * hr2 - hc0 - hc1 - hc2 -
      2 * hcf0 - 2 * hcf1 - 2 * hcf2
  have hd0 := one_sub_diag_nonneg_of_mem_SO3 hR 0
  have hd1 := one_sub_diag_nonneg_of_mem_SO3 hR 1
  have hd2 := one_sub_diag_nonneg_of_mem_SO3 hR 2
  have hu0 : 1 - R 0 0 ≤ 2 := by linarith only [entry_ge_neg_one_of_mem_SO3 hR 0 0]
  have hu1 : 1 - R 1 1 ≤ 2 := by linarith only [entry_ge_neg_one_of_mem_SO3 hR 1 1]
  rw [morseFunction_eq]
  by_cases htr3 : R 0 0 + R 1 1 + R 2 2 = 3
  · have htr_le : (1 - R 0 0) + (1 - R 1 1) + (1 - R 2 2) = 0 := by linarith only [htr3]
    have hm0 : 1 - R 0 0 = 0 := by linarith only [htr_le, hd0, hd1, hd2]
    have hm1 : 1 - R 1 1 = 0 := by linarith only [htr_le, hd0, hd1, hd2]
    have hm2 : 1 - R 2 2 = 0 := by linarith only [htr_le, hd0, hd1, hd2]
    rw [hm0, hm1, hm2]; nlinarith only [hK2, hK21, hK10]
  · have h3pos : 0 < 3 - (R 0 0 + R 1 1 + R 2 2) := by
      have hle : R 0 0 + R 1 1 + R 2 2 ≤ 3 := by linarith only [hd0, hd1, hd2]
      exact sub_pos.mpr (lt_of_le_of_ne hle htr3)
    have htr_ge : -1 ≤ R 0 0 + R 1 1 + R 2 2 := by
      have hnn : 0 ≤ (1 + R 0 0 + R 1 1 + R 2 2) * (3 - (R 0 0 + R 1 1 + R 2 2)) := by
        rw [← hsum_skew]; positivity
      linarith only [nonneg_of_mul_nonneg_left hnn h3pos]
    have hb0 : (K 0 - K 2) * (1 - R 0 0) ≤ (K 0 - K 2) * 2 :=
      mul_le_mul_of_nonneg_left hu0 (by linarith only [hK21, hK10])
    have hb1 : (K 1 - K 2) * (1 - R 1 1) ≤ (K 1 - K 2) * 2 :=
      mul_le_mul_of_nonneg_left hu1 (by linarith only [hK21])
    have hb2 : K 2 * (3 - (R 0 0 + R 1 1 + R 2 2)) ≤ K 2 * 4 :=
      mul_le_mul_of_nonneg_left (by linarith only [htr_ge]) hK2
    linarith only [hb0, hb1, hb2]

theorem eq_one_of_mem_morseCriticalSet_of_lt
    {K : Fin 3 → ℝ} {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hK21 : K 2 ≤ K 1) (hK10 : K 1 ≤ K 0)
    (hC : R ∈ morseCriticalSet) (hlt : morseFunction K R < 2 * (K 1 + K 2)) : R = 1 := by
  rw [mem_morseCriticalSet_iff] at hC
  rcases hC with rfl | rfl | rfl | rfl
  · rfl
  · simp at hlt; linarith only [hlt]
  · simp at hlt; linarith only [hlt, hK21, hK10]
  · simp at hlt; linarith only [hlt, hK21, hK10]

/-- Uniform positivity of $s_K(R)^\top s_K(R)$ on compact Morse collars $\{a \le \langle K,
I - R \rangle \le c\}$ with $0 < a$ and $c < 2(K_2 + K_3)$. -/
theorem exists_pos_lower_bound_morseGradVec_on_sublevel
    {K : Fin 3 → ℝ} (hK2 : 0 < K 2) (hK21 : K 2 < K 1) (hK10 : K 1 < K 0)
    {a c : ℝ} (ha : 0 < a) (hc : c < 2 * (K 1 + K 2)) :
    ∃ δ > 0, ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      a ≤ morseFunction K R → morseFunction K R ≤ c →
      δ ≤ morseGradVec K R ⬝ᵥ morseGradVec K R := by
  let S : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
    {R | R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      a ≤ morseFunction K R ∧ morseFunction K R ≤ c}
  by_cases hS : S.Nonempty
  · have hcont_morse : Continuous (morseFunction K) := by
      have hEq : morseFunction K = fun R ↦
          K 0 * (1 - R 0 0) + K 1 * (1 - R 1 1) + K 2 * (1 - R 2 2) := funext (morseFunction_eq K)
      rw [hEq]; fun_prop
    have hcont_grad : Continuous fun R ↦ morseGradVec K R ⬝ᵥ morseGradVec K R := by
      have hEq : (fun R ↦ morseGradVec K R ⬝ᵥ morseGradVec K R) = fun R ↦
          (K 2 * R 2 1 - K 1 * R 1 2) ^ 2 + (K 0 * R 0 2 - K 2 * R 2 0) ^ 2 +
            (K 1 * R 1 0 - K 0 * R 0 1) ^ 2 := by
        ext R; simp [dotProduct, Fin.sum_univ_three, sq]
      rw [hEq]; fun_prop
    have hclS : IsClosed S := isCompact_specialOrthogonalGroup3.isClosed.inter
      ((isClosed_le continuous_const hcont_morse).inter (isClosed_le hcont_morse continuous_const))
    have hcomp : IsCompact S :=
      isCompact_specialOrthogonalGroup3.of_isClosed_subset hclS fun _ h ↦ h.1
    obtain ⟨R₀, hR₀S, hmin⟩ := hcomp.exists_isMinOn hS hcont_grad.continuousOn
    have hpos : 0 < morseGradVec K R₀ ⬝ᵥ morseGradVec K R₀ := by
      have hnn : 0 ≤ morseGradVec K R₀ ⬝ᵥ morseGradVec K R₀ := by
        simp only [dotProduct, Fin.sum_univ_three, ← sq]; positivity
      refine lt_of_le_of_ne hnn fun hzero ↦ ?_
      have hs0 : morseGradVec K R₀ = 0 := by
        have hz := hzero.symm
        simp only [dotProduct, Fin.sum_univ_three, ← sq] at hz
        have h0s : morseGradVec K R₀ 0 ^ 2 = 0 := by
          linarith only [hz, sq_nonneg (morseGradVec K R₀ 0), sq_nonneg (morseGradVec K R₀ 1),
            sq_nonneg (morseGradVec K R₀ 2)]
        have h1s : morseGradVec K R₀ 1 ^ 2 = 0 := by
          linarith only [hz, sq_nonneg (morseGradVec K R₀ 0), sq_nonneg (morseGradVec K R₀ 1),
            sq_nonneg (morseGradVec K R₀ 2)]
        have h2s : morseGradVec K R₀ 2 ^ 2 = 0 := by
          linarith only [hz, sq_nonneg (morseGradVec K R₀ 0), sq_nonneg (morseGradVec K R₀ 1),
            sq_nonneg (morseGradVec K R₀ 2)]
        ext i; fin_cases i <;> dsimp
        · exact sq_eq_zero_iff.mp h0s
        · exact sq_eq_zero_iff.mp h1s
        · exact sq_eq_zero_iff.mp h2s
      have hcrit := (morseGradVec_eq_zero_iff_mem_morseCriticalSet hK2 hK21 hK10 hR₀S.1).mp hs0
      have hR₀1 := eq_one_of_mem_morseCriticalSet_of_lt hK21.le hK10.le hcrit
        (lt_of_le_of_lt hR₀S.2.2 hc)
      have hm0 : morseFunction K R₀ = 0 := by rw [hR₀1, morseFunction_one]
      linarith only [ha, hm0, hR₀S.2.1]
    exact ⟨morseGradVec K R₀ ⬝ᵥ morseGradVec K R₀, hpos, fun R hR haR hcR ↦ hmin ⟨hR, haR, hcR⟩⟩
  · exact ⟨1, zero_lt_one, fun R hR haR hcR ↦ False.elim (hS ⟨R, hR, haR, hcR⟩)⟩

/-- Uniform Rayleigh-type lower bound on every sublevel set $\{R \in \mathrm{SO}(3) \mid
\langle K, I - R \rangle \le c\}$ with $c < 2(K_2 + K_3)$. -/
theorem exists_pos_rayleigh_morseGradVec_on_sublevel
    {K : Fin 3 → ℝ} (hK : IsMorseWeightVec K) {c : ℝ} (hc : c < 2 * (K 1 + K 2)) :
    ∃ μ > 0, μ ≤ 1 ∧ ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      morseFunction K R ≤ c → μ * morseFunction K R ≤ morseGradVec K R ⬝ᵥ morseGradVec K R := by
  have h3pos : 0 < 3 * K 2 := by linarith only [hK.1]
  obtain ⟨δ, hδ, hcollar⟩ :=
    exists_pos_lower_bound_morseGradVec_on_sublevel (hK.pos 2) hK.2.1 hK.2.2 h3pos hc
  by_cases hc_pos : 0 < c
  · refine ⟨min 1 (δ / c), lt_min zero_lt_one (div_pos hδ hc_pos), min_le_left _ _,
      fun R hR hm ↦ ?_⟩
    by_cases hlow : morseFunction K R ≤ 3 * K 2
    · have h1 := morseFunction_le_dotProduct_morseGradVec_of_morseFunction_le_three_mul
        hK.1 hK.2.1.le hK.2.2.le hR hlow
      have hnn := morseFunction_nonneg_of_mem_SO3 (fun i ↦ (hK.pos i).le) hR
      have hμ := mul_le_mul_of_nonneg_right (min_le_left 1 (δ / c)) hnn
      linarith only [h1, hμ]
    · push Not at hlow
      have h2 := hcollar R hR hlow.le hm
      have hnn := morseFunction_nonneg_of_mem_SO3 (fun i ↦ (hK.pos i).le) hR
      have hμc : min 1 (δ / c) * morseFunction K R ≤ (δ / c) * c :=
        mul_le_mul (min_le_right _ _) hm hnn (div_pos hδ hc_pos).le
      rw [div_mul_cancel₀ δ hc_pos.ne'] at hμc
      linarith only [h2, hμc]
  · push Not at hc_pos
    refine ⟨1, zero_lt_one, le_rfl, fun R hR hm ↦ ?_⟩
    simpa using morseFunction_le_dotProduct_morseGradVec_of_morseFunction_le_three_mul
      hK.1 hK.2.1.le hK.2.2.le hR (by linarith only [hm, hc_pos, h3pos])

@[simp, grind =] theorem morseGradDerivVec_zero_right (K : Fin 3 → ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) : morseGradDerivVec K R 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Non-degeneracy of $w(R, \Omega)$ at every critical point $R \in C$:
for $0 < K_3 < K_2 < K_1$ and $R \in C$, $w(R, \Omega) = 0 \iff \Omega = 0$. -/
theorem morseGradDerivVec_eq_zero_iff_of_mem_morseCriticalSet
    {K : Fin 3 → ℝ} (hK2 : 0 < K 2) (hK21 : K 2 < K 1) (hK10 : K 1 < K 0)
    {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ morseCriticalSet) (Ω : Fin 3 → ℝ) :
    morseGradDerivVec K R Ω = 0 ↔ Ω = 0 := by
  refine ⟨fun hw ↦ ?_, fun h0 ↦ by rw [h0, morseGradDerivVec_zero_right]⟩
  have hw0 : morseGradDerivVec K R Ω 0 = 0 := congrFun hw 0
  have hw1 : morseGradDerivVec K R Ω 1 = 0 := congrFun hw 1
  have hw2 : morseGradDerivVec K R Ω 2 = 0 := congrFun hw 2
  rw [mem_morseCriticalSet_iff] at hR
  rcases hR with rfl | rfl | rfl | rfl
  all_goals
    simp at hw0 hw1 hw2
    ext i; fin_cases i <;> dsimp
    · nlinarith only [hw0, hK2, hK21, hK10]
    · nlinarith only [hw1, hK2, hK21, hK10]
    · nlinarith only [hw2, hK2, hK21, hK10]

end CriticalPoints

end Papers.arxiv_2306_08090
