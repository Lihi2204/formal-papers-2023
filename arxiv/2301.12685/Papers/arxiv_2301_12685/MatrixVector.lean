module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Distributed Matrix Computations with Low-weight
   Encodings", arXiv:2301.12685 (v1), https://arxiv.org/abs/2301.12685v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2301_12685.CyclicWindow
public import Papers.arxiv_2301_12685.RandomCoefficients

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.Hall.Finite

/-!
# Homogeneous Low-Weight Cyclic Distributed Matrix-Vector Multiplication

This module formalizes Section III-A of Anindya Bijoy Das, Aditya Ramamoorthy, David J. Love,
and Christopher G. Brinton, *"Distributed Matrix Computations with Low-weight Encodings"*
(`arXiv:2301.12685v1`), proved under standard Lean axioms.

## Main declarations

* `matVecWeight`, `matVecWeight_lt_of_lt`, `straggler_fraction_lt_half_of_add_one_lt`,
  `matVecWorkerSupport`, `matVecWorkerSupport_eq_univ_of_le`, `matVecSystemMatrix`,
  `encodedSubmatrixA`, `workerMatVecOutput`, `workerMatVecOutput_eq_matVecSystemMatrix_mulVec`,
  `decodeMatVecBlock`: cyclic encoding weights, straggler fraction bound, worker supports,
  masked system matrix, evaluation, and decoding.
* `workerModIndex`, `half_card_le_card_image_workerModIndex`,
  `card_sub_le_card_image_workerModIndex`, `matvec_hall_condition`, `exists_matvec_matching`,
  `matchingSystemMatrix`, `exists_matvec_systemMatrix_isUnit_det`: residue bounds, Hall's
  condition, perfect matchings, and permutation-specialized nonsingularity.
* `matvec_straggler_resilience_recovery`, `matvec_full_matrix_recovery`,
  `thm_matvec_exists_universal_encoding`, `thm_matvec_exists_grid_encoding`,
  `thm_matvec_ae_straggler_resilience`, `thm_matvec_ae_straggler_resilience_unitInterval`,
  `thm_matvec_unitInterval_witness`, `example1_matvec_n12`: exact recovery, universal and
  finite-grid Schwartz-Zippel encodings, almost-sure straggler resilience under atomless
  product measures on `ℝ`, uniform `[0, 1]` non-vacuity witness, and the `n = 12` case.

## Source correspondence

* `\label{Alg:New_matvec}` (Algorithm 1) -> `matVecWeight`, `matVecWorkerSupport`,
  `hasUniformEncodingWeight_matVecWorkerSupport`, `matVecSystemMatrix`, `encodedSubmatrixA`,
  `workerMatVecOutput`, `workerMatVecOutput_eq_matVecSystemMatrix_mulVec`, `decodeMatVecBlock`.
* `\label{thm:matvec}` (Theorem 1) -> `matVecWorkerSupport_eq_univ_of_le`, `workerModIndex`,
  `half_card_le_card_image_workerModIndex`, `card_sub_le_card_image_workerModIndex`,
  `matvec_hall_condition`, `exists_matvec_matching`, `matchingSystemMatrix`,
  `det_matchingSystemMatrix_submatrix`, `isUnit_det_matchingSystemMatrix_submatrix`,
  `matVecSystemMatrix_matchingSystemMatrix_eq`, `exists_matvec_systemMatrix_isUnit_det`,
  `matvec_straggler_resilience_recovery`, `matvec_full_matrix_recovery`,
  `thm_matvec_exists_universal_encoding`, `thm_matvec_exists_grid_encoding`,
  `thm_matvec_ae_straggler_resilience`, `thm_matvec_ae_straggler_resilience_unitInterval`,
  `thm_matvec_unitInterval_witness`.
* `\label{rem:skA}` (Remark 1) -> `matVecWeight_lt_of_lt`,
  `straggler_fraction_lt_half_of_add_one_lt`.
* `\label{ex:matvec}`, `\label{matvec12}` (Example 1, Figure 1) -> `example1_matvec_n12`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_12685

open MeasureTheory
open scoped BigOperators

/-! ### Section III-A: Algorithm 1 and Remark 1 -/

/-- Cyclic encoding weight `min (s + 1) k_A` for straggler count `s` and partition count `k_A`. -/
def matVecWeight (s k_A : ℕ) : ℕ := min (s + 1) k_A

/-- Definitional expansion of `matVecWeight`. -/
theorem matVecWeight_def (s k_A : ℕ) : matVecWeight s k_A = min (s + 1) k_A := by rfl

/-- The cyclic encoding weight `matVecWeight s k_A` never exceeds `s + 1`. -/
@[simp]
theorem matVecWeight_le_left (s k_A : ℕ) : matVecWeight s k_A ≤ s + 1 := Nat.min_le_left _ _

/-- The cyclic encoding weight `matVecWeight s k_A` never exceeds `k_A`. -/
@[simp]
theorem matVecWeight_le_right (s k_A : ℕ) : matVecWeight s k_A ≤ k_A := Nat.min_le_right _ _

/-- Whenever `k_A` is nonzero, `matVecWeight s k_A` is at least `1`. -/
theorem one_le_matVecWeight (s k_A : ℕ) [NeZero k_A] : 1 ≤ matVecWeight s k_A := by
  have := NeZero.pos k_A; rw [matVecWeight_def]; omega

/-- When `s < k_A`, the cyclic encoding weight equals `s + 1`. -/
theorem matVecWeight_eq_add_one {s k_A : ℕ} (h : s < k_A) : matVecWeight s k_A = s + 1 :=
  Nat.min_eq_left h

/-- When `k_A ≤ s`, the cyclic encoding weight saturates at `k_A`. -/
theorem matVecWeight_eq_right {s k_A : ℕ} (h : k_A ≤ s) : matVecWeight s k_A = k_A := by
  rw [matVecWeight_def]; omega

/-- When `s + 1 < k_A`, `matVecWeight s k_A` is strictly less than the dense weight `k_A`. -/
theorem matVecWeight_lt_of_lt {s k_A : ℕ} (h : s + 1 < k_A) : matVecWeight s k_A < k_A := by
  rw [matVecWeight_def]; omega

/-- When `s + 1 < k_A` (Remark 1), the straggler fraction `s / (k_A + s)` is
strictly less than `1 / 2`. -/
theorem straggler_fraction_lt_half_of_add_one_lt {s k_A : ℕ} (h : s + 1 < k_A) :
    (s : ℚ) / ((k_A + s : ℕ) : ℚ) < 1 / 2 := by
  have hs_lt : (s : ℚ) < (k_A : ℚ) := by exact_mod_cast (by omega : s < k_A)
  have hpos : (0 : ℚ) < ((k_A + s : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < k_A + s)
  rw [div_lt_div_iff₀ hpos (by norm_num)]; push_cast; linarith

/-- Cyclic block-column support `{i, i + 1, ..., i + ω_A - 1} mod k_A` of worker `i`. -/
def matVecWorkerSupport (k_A s : ℕ) [NeZero k_A] (i : Fin (k_A + s)) : Finset (Fin k_A) :=
  cyclicWindow k_A (matVecWeight s k_A) i.val

/-- Definitional expansion of `matVecWorkerSupport`. -/
theorem matVecWorkerSupport_def (k_A s : ℕ) [NeZero k_A] (i : Fin (k_A + s)) :
    matVecWorkerSupport k_A s i = cyclicWindow k_A (matVecWeight s k_A) i.val := by rfl

private lemma matVecWorkerSupport_eq_image (k_A s : ℕ) [NeZero k_A] (i : Fin (k_A + s)) :
    matVecWorkerSupport k_A s i = (Finset.range (matVecWeight s k_A)).image
      (fun u ↦ ⟨(i.val + u) % k_A, Nat.mod_lt _ (NeZero.pos k_A)⟩) := by
  rw [matVecWorkerSupport_def, cyclicWindow_def]

/-- Every worker node `i : Fin (k_A + s)` has support cardinality `matVecWeight s k_A`. -/
@[simp, grind =]
theorem card_matVecWorkerSupport (k_A s : ℕ) [NeZero k_A] (i : Fin (k_A + s)) :
    (matVecWorkerSupport k_A s i).card = matVecWeight s k_A := by
  rw [matVecWorkerSupport_def, card_cyclicWindow, Nat.min_eq_left (matVecWeight_le_right s k_A)]

/-- When `k_A ≤ s` (Theorem 1 Case 2), every worker support equals `Finset.univ`. -/
theorem matVecWorkerSupport_eq_univ_of_le {k_A s : ℕ} [NeZero k_A] (h : k_A ≤ s)
    (i : Fin (k_A + s)) : matVecWorkerSupport k_A s i = Finset.univ :=
  Finset.eq_univ_of_card _
    (by rw [card_matVecWorkerSupport, matVecWeight_eq_right h, Fintype.card_fin])

/-- The cyclic block-column support assignment has uniform encoding weight
`matVecWeight s k_A`. -/
theorem hasUniformEncodingWeight_matVecWorkerSupport (k_A s : ℕ) [NeZero k_A] :
    HasUniformEncodingWeight (matVecWorkerSupport k_A s) (matVecWeight s k_A) :=
  hasUniformEncodingWeight_iff.mpr (card_matVecWorkerSupport k_A s)

/-- Masked `(k_A + s) × k_A` system matrix retaining entries on `matVecWorkerSupport k_A s i` in
row `i` and zeroing entries outside the support. -/
def matVecSystemMatrix {R : Type*} [Zero R] (k_A s : ℕ) [NeZero k_A]
    (R_mat : Matrix (Fin (k_A + s)) (Fin k_A) R) : Matrix (Fin (k_A + s)) (Fin k_A) R :=
  Matrix.of fun i q ↦ if q ∈ matVecWorkerSupport k_A s i then R_mat i q else 0

/-- Definitional expansion of `matVecSystemMatrix`. -/
theorem matVecSystemMatrix_def {R : Type*} [Zero R] (k_A s : ℕ) [NeZero k_A]
    (R_mat : Matrix (Fin (k_A + s)) (Fin k_A) R) : matVecSystemMatrix k_A s R_mat =
      Matrix.of fun i q ↦ if q ∈ matVecWorkerSupport k_A s i then R_mat i q else 0 := by rfl

/-- Entrywise evaluation of `matVecSystemMatrix`. -/
@[simp, grind =]
theorem matVecSystemMatrix_apply {R : Type*} [Zero R] (k_A s : ℕ) [NeZero k_A]
    (R_mat : Matrix (Fin (k_A + s)) (Fin k_A) R) (i : Fin (k_A + s)) (q : Fin k_A) :
    matVecSystemMatrix k_A s R_mat i q =
      if q ∈ matVecWorkerSupport k_A s i then R_mat i q else 0 := by rfl

/-- Outside `matVecWorkerSupport k_A s i`, entry `(i, q)` of `matVecSystemMatrix` vanishes. -/
theorem matVecSystemMatrix_eq_zero_of_notMem {R : Type*} [Zero R] (k_A s : ℕ) [NeZero k_A]
    (R_mat : Matrix (Fin (k_A + s)) (Fin k_A) R) (i : Fin (k_A + s)) (q : Fin k_A)
    (hq : q ∉ matVecWorkerSupport k_A s i) : matVecSystemMatrix k_A s R_mat i q = 0 := by
  simp [hq]

/-- When `R_mat` vanishes outside `matVecWorkerSupport k_A s`, `matVecSystemMatrix` fixes it. -/
theorem matVecSystemMatrix_eq_self {R : Type*} [Zero R] {k_A s : ℕ} [NeZero k_A]
    {R_mat : Matrix (Fin (k_A + s)) (Fin k_A) R}
    (hsupp : ∀ i q, q ∉ matVecWorkerSupport k_A s i → R_mat i q = 0) :
    matVecSystemMatrix k_A s R_mat = R_mat := by
  ext i q; by_cases hq : q ∈ matVecWorkerSupport k_A s i <;> simp [hq, hsupp i q]

/-- Encoded submatrix `∑_{q ∈ T_i} R_{i, q} A_q` assigned to worker node `i : Fin (k_A + s)`. -/
def encodedSubmatrixA {R : Type*} [CommRing R] {t r_A k_A s : ℕ} [NeZero k_A]
    (A : Fin k_A → Matrix (Fin t) (Fin r_A) R) (R_mat : Matrix (Fin (k_A + s)) (Fin k_A) R)
    (i : Fin (k_A + s)) : Matrix (Fin t) (Fin r_A) R :=
  ∑ q ∈ matVecWorkerSupport k_A s i, R_mat i q • A q

/-- Definitional expansion of `encodedSubmatrixA`. -/
theorem encodedSubmatrixA_def {R : Type*} [CommRing R] {t r_A k_A s : ℕ} [NeZero k_A]
    (A : Fin k_A → Matrix (Fin t) (Fin r_A) R) (R_mat : Matrix (Fin (k_A + s)) (Fin k_A) R)
    (i : Fin (k_A + s)) :
    encodedSubmatrixA A R_mat i = ∑ q ∈ matVecWorkerSupport k_A s i, R_mat i q • A q := by rfl

/-- Local matrix-vector product `(encodedSubmatrixA A R_mat i)^T x` computed by worker `i`. -/
def workerMatVecOutput {R : Type*} [CommRing R] {t r_A k_A s : ℕ} [NeZero k_A]
    (A : Fin k_A → Matrix (Fin t) (Fin r_A) R) (x : Fin t → R)
    (R_mat : Matrix (Fin (k_A + s)) (Fin k_A) R) (i : Fin (k_A + s)) : Fin r_A → R :=
  (encodedSubmatrixA A R_mat i).transpose.mulVec x

/-- Definitional expansion of `workerMatVecOutput`. -/
theorem workerMatVecOutput_def {R : Type*} [CommRing R] {t r_A k_A s : ℕ} [NeZero k_A]
    (A : Fin k_A → Matrix (Fin t) (Fin r_A) R) (x : Fin t → R)
    (R_mat : Matrix (Fin (k_A + s)) (Fin k_A) R) (i : Fin (k_A + s)) :
    workerMatVecOutput A x R_mat i = (encodedSubmatrixA A R_mat i).transpose.mulVec x := by rfl

/-- Expansion of worker `i`'s output at `col` over `q ∈ matVecWorkerSupport k_A s i`. -/
theorem workerMatVecOutput_eq_sum_support {R : Type*} [CommRing R] {t r_A k_A s : ℕ} [NeZero k_A]
    (A : Fin k_A → Matrix (Fin t) (Fin r_A) R) (x : Fin t → R)
    (R_mat : Matrix (Fin (k_A + s)) (Fin k_A) R) (i : Fin (k_A + s)) (col : Fin r_A) :
    workerMatVecOutput A x R_mat i col =
      ∑ q ∈ matVecWorkerSupport k_A s i, R_mat i q * (A q).transpose.mulVec x col := by
  simp only [workerMatVecOutput_def, encodedSubmatrixA_def, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ by simp_rw [mul_assoc]; rw [← Finset.mul_sum]

private lemma workerMatVecOutput_matVecSystemMatrix {R : Type*} [CommRing R] {t r_A k_A s : ℕ}
    [NeZero k_A] (A : Fin k_A → Matrix (Fin t) (Fin r_A) R) (x : Fin t → R)
    (R_mat : Matrix (Fin (k_A + s)) (Fin k_A) R) (i : Fin (k_A + s)) :
    workerMatVecOutput A x (matVecSystemMatrix k_A s R_mat) i =
      workerMatVecOutput A x R_mat i := by
  ext col; simp [workerMatVecOutput_eq_sum_support]

/-- Worker `i`'s output at `col` equals entry `i` of `matVecSystemMatrix k_A s R_mat` applied to
the vector `fun q ↦ (A q)^T x col` of uncoded block-vector products. -/
theorem workerMatVecOutput_eq_matVecSystemMatrix_mulVec {R : Type*} [CommRing R] {t r_A k_A s : ℕ}
    [NeZero k_A] (A : Fin k_A → Matrix (Fin t) (Fin r_A) R) (x : Fin t → R)
    (R_mat : Matrix (Fin (k_A + s)) (Fin k_A) R) (i : Fin (k_A + s)) (col : Fin r_A) :
    workerMatVecOutput A x R_mat i col =
      ((matVecSystemMatrix k_A s R_mat).mulVec (fun q ↦ (A q).transpose.mulVec x col)) i := by
  rw [workerMatVecOutput_eq_sum_support]
  simp [Matrix.mulVec, dotProduct, ite_mul, Finset.sum_ite_mem]

/-- Central-node linear decoding operator recovering the `q`-th block-vector product from outputs
`y` of `k_A` surviving workers `e : Fin k_A ↪ Fin (k_A + s)` via `(M.submatrix e id)⁻¹`. -/
noncomputable def decodeMatVecBlock {R : Type*} [CommRing R] {r_A k_A s : ℕ}
    (M : Matrix (Fin (k_A + s)) (Fin k_A) R) (e : Fin k_A ↪ Fin (k_A + s))
    (y : Fin k_A → Fin r_A → R) (q : Fin k_A) : Fin r_A → R :=
  fun col ↦ ((M.submatrix e id)⁻¹.mulVec (fun a ↦ y a col)) q

/-- Definitional expansion of `decodeMatVecBlock`. -/
theorem decodeMatVecBlock_def {R : Type*} [CommRing R] {r_A k_A s : ℕ}
    (M : Matrix (Fin (k_A + s)) (Fin k_A) R) (e : Fin k_A ↪ Fin (k_A + s))
    (y : Fin k_A → Fin r_A → R) (q : Fin k_A) :
    decodeMatVecBlock M e y q = fun col ↦ ((M.submatrix e id)⁻¹.mulVec (fun a ↦ y a col)) q := by
  rfl

/-! ### Section III-A: Theorem 1 — Hall's Condition and Resilience -/

/-- Residue `i mod k_A` of worker node `i : Fin (k_A + s)` in `Fin k_A`. -/
def workerModIndex (k_A s : ℕ) [NeZero k_A] (i : Fin (k_A + s)) : Fin k_A :=
  ⟨i.val % k_A, Nat.mod_lt _ (NeZero.pos k_A)⟩

/-- Definitional expansion of `workerModIndex`. -/
theorem workerModIndex_def (k_A s : ℕ) [NeZero k_A] (i : Fin (k_A + s)) :
    workerModIndex k_A s i = ⟨i.val % k_A, Nat.mod_lt _ (NeZero.pos k_A)⟩ := by rfl

/-- Underlying natural-number residue of `workerModIndex k_A s i`. -/
@[simp, grind =]
theorem val_workerModIndex (k_A s : ℕ) [NeZero k_A] (i : Fin (k_A + s)) :
    (workerModIndex k_A s i).val = i.val % k_A := by rfl

private lemma card_filter_lt_le_card_image_workerModIndex (k_A s : ℕ) [NeZero k_A]
    (C : Finset (Fin (k_A + s))) :
    (C.filter (fun i : Fin (k_A + s) ↦ i.val < k_A)).card ≤
      (C.image (workerModIndex k_A s)).card := by
  refine Finset.card_le_card_of_injOn (workerModIndex k_A s)
    (fun _ hi ↦ Finset.mem_image_of_mem _ (Finset.mem_of_mem_filter _ hi))
    fun i₁ h₁ i₂ h₂ h ↦ Fin.ext ?_
  rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
  simpa [val_workerModIndex, Nat.mod_eq_of_lt h₁.2, Nat.mod_eq_of_lt h₂.2] using
    congr_arg Fin.val h

/-- Any subset `C` of worker nodes spans at least `C.card - s` distinct residues modulo `k_A`. -/
theorem card_sub_le_card_image_workerModIndex (k_A s : ℕ) [NeZero k_A]
    (C : Finset (Fin (k_A + s))) :
    C.card - s ≤ (C.image (workerModIndex k_A s)).card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := C)
    (p := fun i : Fin (k_A + s) ↦ i.val < k_A)
  have h1 := card_filter_lt_le_card_image_workerModIndex k_A s C
  have h2 : (C.filter (fun i : Fin (k_A + s) ↦ ¬i.val < k_A)).card ≤ s := by
    conv_rhs => rw [← Finset.card_range s]
    refine Finset.card_le_card_of_injOn (fun i : Fin (k_A + s) ↦ i.val - k_A)
      (fun i hi ↦ ?_) (fun i₁ h₁ i₂ h₂ h ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter] at hi; dsimp only
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
    · rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂; dsimp only at h; exact Fin.ext (by omega)
  omega

/-- When `s ≤ k_A`, any subset `C` of worker nodes spans at least `(C.card + 1) / 2` distinct
starting residues modulo `k_A`. -/
theorem half_card_le_card_image_workerModIndex {k_A s : ℕ} [NeZero k_A] (hsk : s ≤ k_A)
    (C : Finset (Fin (k_A + s))) :
    (C.card + 1) / 2 ≤ (C.image (workerModIndex k_A s)).card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := C)
    (p := fun i : Fin (k_A + s) ↦ i.val < k_A)
  have h1 := card_filter_lt_le_card_image_workerModIndex k_A s C
  have h2 : (C.filter (fun i : Fin (k_A + s) ↦ ¬i.val < k_A)).card ≤
      (C.image (workerModIndex k_A s)).card := by
    refine Finset.card_le_card_of_injOn (workerModIndex k_A s)
      (fun _ hi ↦ Finset.mem_image_of_mem _ (Finset.mem_of_mem_filter _ hi))
      fun i₁ h₁ i₂ h₂ h ↦ ?_
    rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    have hval : i₁.val % k_A = i₂.val % k_A := congr_arg Fin.val h
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval
    exact Fin.ext (by omega)
  omega

/-- Hall's marriage condition for cyclic matrix-vector supports: for any subset `C` of at most
`k_A` worker nodes, the union of their assigned supports has cardinality at least `C.card`. -/
theorem matvec_hall_condition {k_A s : ℕ} [NeZero k_A] {C : Finset (Fin (k_A + s))}
    (hC : C.card ≤ k_A) :
    C.card ≤ (C.biUnion (matVecWorkerSupport k_A s)).card := by
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp
  · have hbi : C.biUnion (matVecWorkerSupport k_A s) = (C.image (workerModIndex k_A s)).biUnion
        (fun r ↦ cyclicWindow k_A (matVecWeight s k_A) r.val) := by
      ext x; simp [matVecWorkerSupport_def, val_workerModIndex]
    rw [hbi]
    have hSne : (C.image (workerModIndex k_A s)).Nonempty := hCne.image _
    have hS_pos : 1 ≤ (C.image (workerModIndex k_A s)).card := Finset.card_pos.mpr hSne
    have hcyc := card_biUnion_cyclicWindow_ge (k := k_A) (one_le_matVecWeight s k_A) hSne
    rcases lt_or_ge s k_A with hs | hs
    · have hω_eq := matVecWeight_eq_add_one hs
      rcases le_or_gt C.card (2 * s) with hm | hm
      · have := half_card_le_card_image_workerModIndex (le_of_lt hs) C; omega
      · have := card_sub_le_card_image_workerModIndex k_A s C; omega
    · have hω_eq := matVecWeight_eq_right hs; omega

/-- Perfect matching existence: for any `k_A` surviving workers `e : Fin k_A ↪ Fin (k_A + s)`,
there exists `σ : Equiv.Perm (Fin k_A)` with `σ a ∈ matVecWorkerSupport k_A s (e a)` for all
`a`. -/
theorem exists_matvec_matching {k_A s : ℕ} [NeZero k_A] (e : Fin k_A ↪ Fin (k_A + s)) :
    ∃ σ : Equiv.Perm (Fin k_A), ∀ a : Fin k_A, σ a ∈ matVecWorkerSupport k_A s (e a) := by
  let t : Fin k_A → Finset (Fin k_A) := fun a ↦ matVecWorkerSupport k_A s (e a)
  have hHall : ∀ A : Finset (Fin k_A), A.card ≤ (A.biUnion t).card := fun A ↦ by
    have hcard : (A.map e).card ≤ k_A := by
      rw [Finset.card_map]; simpa using Finset.card_le_univ A
    have hbi : (A.map e).biUnion (matVecWorkerSupport k_A s) = A.biUnion t := by ext x; simp [t]
    simpa [Finset.card_map, hbi] using matvec_hall_condition hcard
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), hfmem⟩

/-- Permutation-specialized encoding matrix for surviving workers `e` and matching `σ`, placing
`1` at `(e a, σ a)` and `0` elsewhere. -/
def matchingSystemMatrix (R : Type*) [CommRing R] {k_A s : ℕ} (e : Fin k_A ↪ Fin (k_A + s))
    (σ : Equiv.Perm (Fin k_A)) : Matrix (Fin (k_A + s)) (Fin k_A) R :=
  Matrix.of fun i q ↦ if ∃ a : Fin k_A, e a = i ∧ σ a = q then 1 else 0

/-- Definitional expansion of `matchingSystemMatrix`. -/
theorem matchingSystemMatrix_def (R : Type*) [CommRing R] {k_A s : ℕ}
    (e : Fin k_A ↪ Fin (k_A + s)) (σ : Equiv.Perm (Fin k_A)) :
    matchingSystemMatrix R e σ =
      Matrix.of fun i q ↦ if ∃ a : Fin k_A, e a = i ∧ σ a = q then 1 else 0 := by rfl

/-- Determinant of the `k_A × k_A` surviving-worker submatrix of `matchingSystemMatrix R e σ`. -/
theorem det_matchingSystemMatrix_submatrix (R : Type*) [CommRing R] {k_A s : ℕ}
    (e : Fin k_A ↪ Fin (k_A + s)) (σ : Equiv.Perm (Fin k_A)) :
    ((matchingSystemMatrix R e σ).submatrix e id).det = (Equiv.Perm.sign σ : R) := by
  have hsub : (matchingSystemMatrix R e σ).submatrix e id =
      (1 : Matrix (Fin k_A) (Fin k_A) R).submatrix σ id := by
    ext a q; simp [matchingSystemMatrix_def, e.injective.eq_iff, Matrix.one_apply]
  rw [hsub, Matrix.det_permute, Matrix.det_one, mul_one]

private lemma det_matchingSystemMatrix_eq_one_or_neg_one (R : Type*) [CommRing R] {k_A s : ℕ}
    (e : Fin k_A ↪ Fin (k_A + s)) (σ : Equiv.Perm (Fin k_A)) :
    ((matchingSystemMatrix R e σ).submatrix e id).det = 1 ∨
      ((matchingSystemMatrix R e σ).submatrix e id).det = -1 := by
  rw [det_matchingSystemMatrix_submatrix]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- The surviving-worker submatrix of `matchingSystemMatrix R e σ` has unit determinant. -/
theorem isUnit_det_matchingSystemMatrix_submatrix (R : Type*) [CommRing R] {k_A s : ℕ}
    (e : Fin k_A ↪ Fin (k_A + s)) (σ : Equiv.Perm (Fin k_A)) :
    IsUnit ((matchingSystemMatrix R e σ).submatrix e id).det := by
  rcases det_matchingSystemMatrix_eq_one_or_neg_one R e σ with h | h <;> simp [h]

private lemma matchingSystemMatrix_eq_zero_of_notMem (R : Type*) [CommRing R] {k_A s : ℕ}
    [NeZero k_A] {e : Fin k_A ↪ Fin (k_A + s)} {σ : Equiv.Perm (Fin k_A)}
    (hσ : ∀ a : Fin k_A, σ a ∈ matVecWorkerSupport k_A s (e a))
    (i : Fin (k_A + s)) (q : Fin k_A) (hq : q ∉ matVecWorkerSupport k_A s i) :
    matchingSystemMatrix R e σ i q = 0 := by
  rw [matchingSystemMatrix_def, Matrix.of_apply, ite_eq_right_iff]
  rintro ⟨a, rfl, rfl⟩; exact False.elim (hq (hσ a))

/-- When `σ` matches each `e a` into `matVecWorkerSupport k_A s (e a)`, `matVecSystemMatrix`
leaves `matchingSystemMatrix R e σ` unchanged. -/
theorem matVecSystemMatrix_matchingSystemMatrix_eq (R : Type*) [CommRing R] {k_A s : ℕ}
    [NeZero k_A] {e : Fin k_A ↪ Fin (k_A + s)} {σ : Equiv.Perm (Fin k_A)}
    (hσ : ∀ a : Fin k_A, σ a ∈ matVecWorkerSupport k_A s (e a)) :
    matVecSystemMatrix k_A s (matchingSystemMatrix R e σ) = matchingSystemMatrix R e σ :=
  matVecSystemMatrix_eq_self (matchingSystemMatrix_eq_zero_of_notMem R hσ)

/-- For any commutative ring `R` and surviving workers `e`, there exists a matrix supported on
`matVecWorkerSupport k_A s` whose `e`-submatrix has determinant `±1` (hence a unit). -/
theorem exists_matvec_systemMatrix_isUnit_det (R : Type*) [CommRing R] {k_A s : ℕ} [NeZero k_A]
    (e : Fin k_A ↪ Fin (k_A + s)) :
    ∃ M : Matrix (Fin (k_A + s)) (Fin k_A) R,
      (∀ i q, q ∉ matVecWorkerSupport k_A s i → M i q = 0) ∧
      ((M.submatrix e id).det = 1 ∨ (M.submatrix e id).det = -1) ∧
      IsUnit (M.submatrix e id).det := by
  obtain ⟨σ, hσ⟩ := exists_matvec_matching e
  exact ⟨matchingSystemMatrix R e σ, matchingSystemMatrix_eq_zero_of_notMem R hσ,
    det_matchingSystemMatrix_eq_one_or_neg_one R e σ,
    isUnit_det_matchingSystemMatrix_submatrix R e σ⟩

private lemma decodeMatVecBlock_matVecSystemMatrix {R : Type*} [CommRing R] {t r_A k_A s : ℕ}
    [NeZero k_A] (A : Fin k_A → Matrix (Fin t) (Fin r_A) R) (x : Fin t → R)
    (R_mat : Matrix (Fin (k_A + s)) (Fin k_A) R) (e : Fin k_A ↪ Fin (k_A + s))
    (hdet : IsUnit ((matVecSystemMatrix k_A s R_mat).submatrix e id).det) (q : Fin k_A) :
    decodeMatVecBlock (matVecSystemMatrix k_A s R_mat) e
      (fun a ↦ workerMatVecOutput A x R_mat (e a)) q = (A q).transpose.mulVec x := by
  ext col; rw [decodeMatVecBlock_def]
  have hvec : (fun a : Fin k_A ↦ workerMatVecOutput A x R_mat (e a) col) =
      ((matVecSystemMatrix k_A s R_mat).submatrix e id).mulVec
        (fun q' : Fin k_A ↦ (A q').transpose.mulVec x col) := by
    ext a; exact workerMatVecOutput_eq_matVecSystemMatrix_mulVec A x R_mat (e a) col
  dsimp only
  rw [hvec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Exact block decoding: if `M` is supported on `matVecWorkerSupport k_A s` and
`M.submatrix e id` has unit determinant, `decodeMatVecBlock` recovers every `(A q)^T x`. -/
theorem matvec_straggler_resilience_recovery {R : Type*} [CommRing R] {t r_A k_A s : ℕ}
    [NeZero k_A] (A : Fin k_A → Matrix (Fin t) (Fin r_A) R) (x : Fin t → R)
    {M : Matrix (Fin (k_A + s)) (Fin k_A) R}
    (hsupp : ∀ i q, q ∉ matVecWorkerSupport k_A s i → M i q = 0)
    (e : Fin k_A ↪ Fin (k_A + s)) (hdet : IsUnit (M.submatrix e id).det) (q : Fin k_A) :
    decodeMatVecBlock M e (fun a ↦ workerMatVecOutput A x M (e a)) q =
      (A q).transpose.mulVec x := by
  have hM : matVecSystemMatrix k_A s M = M := matVecSystemMatrix_eq_self hsupp
  simpa only [hM] using decodeMatVecBlock_matVecSystemMatrix A x M e (hM.symm ▸ hdet) q

/-- Full matrix-vector recovery: whenever `(matVecSystemMatrix k_A s R_mat).submatrix e id` has
unit determinant, reindexing the decoded blocks recovers `(assembleBlockCols A)^T x`. -/
theorem matvec_full_matrix_recovery {R : Type*} [CommRing R] {t r_A k_A s : ℕ} [NeZero k_A]
    (A : Fin k_A → Matrix (Fin t) (Fin r_A) R) (x : Fin t → R)
    (R_mat : Matrix (Fin (k_A + s)) (Fin k_A) R) (e : Fin k_A ↪ Fin (k_A + s))
    (hdet : IsUnit ((matVecSystemMatrix k_A s R_mat).submatrix e id).det) :
    (fun p : Fin k_A × Fin r_A ↦
      decodeMatVecBlock (matVecSystemMatrix k_A s R_mat) e
        (fun a ↦ workerMatVecOutput A x R_mat (e a)) p.1 p.2) =
      (assembleBlockCols A).transpose.mulVec x := by
  ext ⟨q, col⟩; rw [assembleBlockCols_transpose_mulVec]
  exact congr_fun (decodeMatVecBlock_matVecSystemMatrix A x R_mat e hdet q) col

private noncomputable def matVecSymbolicSubmatrix (R : Type*) [CommRing R] (k_A s : ℕ)
    [NeZero k_A] (e : Fin k_A ↪ Fin (k_A + s)) :
    Matrix (Fin k_A) (Fin k_A) (MvPolynomial (Fin (k_A + s) × Fin k_A) R) :=
  Matrix.of fun a q ↦ if q ∈ matVecWorkerSupport k_A s (e a) then MvPolynomial.X (e a, q) else 0

private lemma eval_mapMatrix_matVecSymbolicSubmatrix {R : Type*} [CommRing R]
    (k_A s : ℕ) [NeZero k_A] (r : Fin (k_A + s) × Fin k_A → R) (e : Fin k_A ↪ Fin (k_A + s)) :
    (MvPolynomial.eval r).mapMatrix (matVecSymbolicSubmatrix R k_A s e) =
      (matVecSystemMatrix k_A s (Matrix.of fun i q ↦ r (i, q))).submatrix e id := by
  ext a q; simp only [matVecSymbolicSubmatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.of_apply, matVecSystemMatrix_apply, Matrix.submatrix_apply, id_eq]; split_ifs <;> simp

private lemma exists_eval_det_matVecSymbolicSubmatrix_ne_zero (R : Type*) [CommRing R]
    [Nontrivial R] (k_A s : ℕ) [NeZero k_A] (e : Fin k_A ↪ Fin (k_A + s)) :
    ∃ x₀ : Fin (k_A + s) × Fin k_A → R,
      ((MvPolynomial.eval x₀).mapMatrix (matVecSymbolicSubmatrix R k_A s e)).det ≠ 0 := by
  obtain ⟨σ, hσ⟩ := exists_matvec_matching e
  refine ⟨fun p ↦ matchingSystemMatrix R e σ p.1 p.2, ?_⟩
  have hmat : (Matrix.of fun i q ↦ matchingSystemMatrix R e σ i q) = matchingSystemMatrix R e σ :=
    Matrix.ext fun _ _ ↦ rfl
  rw [eval_mapMatrix_matVecSymbolicSubmatrix, hmat,
    matVecSystemMatrix_matchingSystemMatrix_eq R hσ]
  exact (isUnit_det_matchingSystemMatrix_submatrix R e σ).ne_zero

private lemma matVecSymbolic_family_ne_zero (K : Type*) [Field K] (k_A s : ℕ) [NeZero k_A] :
    ∀ e : (Fin k_A ↪ Fin (k_A + s)) ⊕ (Fin (k_A + s) × Fin k_A),
      Sum.elim (fun emb ↦ (matVecSymbolicSubmatrix K k_A s emb).det) MvPolynomial.X e ≠ 0 := by
  rintro (e | iq)
  · exact det_ne_zero_of_exists_eval_det_ne_zero
      (exists_eval_det_matVecSymbolicSubmatrix_ne_zero K k_A s e)
  · intro h0; simpa using congr_arg (MvPolynomial.eval (fun _ ↦ (1 : K))) h0

private lemma matVec_isUnit_det_of_eval_ne_zero {K : Type*} [Field K] {k_A s : ℕ} [NeZero k_A]
    {r : Fin (k_A + s) × Fin k_A → K} {e : Fin k_A ↪ Fin (k_A + s)}
    (he : MvPolynomial.eval r (matVecSymbolicSubmatrix K k_A s e).det ≠ 0) :
    IsUnit ((matVecSystemMatrix k_A s (Matrix.of fun i q ↦ r (i, q))).submatrix e id).det := by
  rw [RingHom.map_det (MvPolynomial.eval r), eval_mapMatrix_matVecSymbolicSubmatrix] at he
  exact isUnit_iff_ne_zero.mpr he

/-- Universal single-matrix encoding existence over any infinite field: one low-weight matrix
`R_mat` with exact support `matVecWorkerSupport k_A s` simultaneously makes every `k_A × k_A`
surviving-worker submatrix nonsingular, decodes all `(A q)^T x` and full
`(assembleBlockCols A)^T x`, and achieves least worst-case recovery threshold `k_A`. -/
theorem thm_matvec_exists_universal_encoding (K : Type*) [Field K] [Infinite K]
    (k_A s : ℕ) [NeZero k_A] :
    ∃ R_mat : Matrix (Fin (k_A + s)) (Fin k_A) K,
      (∀ i q, R_mat i q ≠ 0 ↔ q ∈ matVecWorkerSupport k_A s i) ∧
      (∀ e : Fin k_A ↪ Fin (k_A + s),
        IsUnit ((matVecSystemMatrix k_A s R_mat).submatrix e id).det ∧
        (∀ {t r_A : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) K) (x : Fin t → K)
          (q : Fin k_A), decodeMatVecBlock (matVecSystemMatrix k_A s R_mat) e
            (fun a ↦ workerMatVecOutput A x R_mat (e a)) q = (A q).transpose.mulVec x) ∧
        (∀ {t r_A : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) K) (x : Fin t → K),
          (fun p : Fin k_A × Fin r_A ↦
            decodeMatVecBlock (matVecSystemMatrix k_A s R_mat) e
              (fun a ↦ workerMatVecOutput A x R_mat (e a)) p.1 p.2) =
            (assembleBlockCols A).transpose.mulVec x)) ∧
      IsLeast {q : ℕ | GuaranteesTaskRecovery (matVecSystemMatrix k_A s R_mat) q} k_A := by
  obtain ⟨r, hr⟩ := exists_eval_forall_ne_zero (matVecSymbolic_family_ne_zero K k_A s)
  let R_mat := matVecSystemMatrix k_A s (Matrix.of fun i q ↦ r (i, q))
  have hnot := matVecSystemMatrix_eq_zero_of_notMem k_A s (Matrix.of fun i q ↦ r (i, q))
  have hsupp : ∀ i q, R_mat i q ≠ 0 ↔ q ∈ matVecWorkerSupport k_A s i := fun i q ↦
    ⟨fun hne ↦ by_contra fun hmem ↦ hne (hnot i q hmem),
      fun hmem ↦ by simpa [R_mat, hmem] using hr (Sum.inr (i, q))⟩
  have hidem : matVecSystemMatrix k_A s R_mat = R_mat := matVecSystemMatrix_eq_self hnot
  have hdet : ∀ e : Fin k_A ↪ Fin (k_A + s),
      IsUnit ((matVecSystemMatrix k_A s R_mat).submatrix e id).det := fun e ↦
    hidem.symm ▸ matVec_isUnit_det_of_eval_ne_zero (hr (Sum.inl e))
  exact ⟨R_mat, hsupp, fun e ↦ ⟨hdet e,
    fun A x q ↦ decodeMatVecBlock_matVecSystemMatrix A x R_mat e (hdet e) q,
    fun A x ↦ matvec_full_matrix_recovery A x R_mat e (hdet e)⟩,
    by simpa using isLeast_guaranteesTaskRecovery (by simp) hdet⟩

private lemma totalDegree_det_matVecSymbolicSubmatrix_le (R : Type*) [CommRing R]
    (k_A s : ℕ) [NeZero k_A] (e : Fin k_A ↪ Fin (k_A + s)) :
    (matVecSymbolicSubmatrix R k_A s e).det.totalDegree ≤ k_A := by
  rcases subsingleton_or_nontrivial R with _ | _
  · simp [Subsingleton.elim (matVecSymbolicSubmatrix R k_A s e).det 0]
  · rw [Matrix.det_apply]
    refine MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦
      (MvPolynomial.totalDegree_smul_le _ _).trans
        ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
    have hsum : ∑ a : Fin k_A, (matVecSymbolicSubmatrix R k_A s e (σ a) a).totalDegree ≤
        ∑ _a : Fin k_A, 1 := Finset.sum_le_sum fun a _ ↦ by
      simp only [matVecSymbolicSubmatrix, Matrix.of_apply]; split_ifs <;> simp
    simpa using hsum

/-- Finite-grid Schwartz-Zippel encoding existence over any field `K`: for any finite subset
`S : Finset K` avoiding `0` with `Fintype.card (Fin k_A ↪ Fin (k_A + s)) * k_A < S.card`, there
exists an encoding matrix `R_mat` whose support entries lie in `S` (with exact support
`matVecWorkerSupport k_A s`), guaranteeing nonsingularity, full `(assembleBlockCols A)^T x`
recovery, and least threshold `k_A`. -/
theorem thm_matvec_exists_grid_encoding {K : Type*} [Field K] (k_A s : ℕ) [NeZero k_A]
    {S : Finset K} (hS_nz : (0 : K) ∉ S)
    (hS : Fintype.card (Fin k_A ↪ Fin (k_A + s)) * k_A < S.card) :
    ∃ R_mat : Matrix (Fin (k_A + s)) (Fin k_A) K,
      (∀ i q, q ∈ matVecWorkerSupport k_A s i → R_mat i q ∈ S) ∧
      (∀ i q, R_mat i q ≠ 0 ↔ q ∈ matVecWorkerSupport k_A s i) ∧
      (∀ e : Fin k_A ↪ Fin (k_A + s),
        IsUnit ((matVecSystemMatrix k_A s R_mat).submatrix e id).det ∧
        (∀ {t r_A : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) K) (x : Fin t → K)
          (q : Fin k_A), decodeMatVecBlock (matVecSystemMatrix k_A s R_mat) e
            (fun a ↦ workerMatVecOutput A x R_mat (e a)) q = (A q).transpose.mulVec x) ∧
        (∀ {t r_A : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) K) (x : Fin t → K),
          (fun p : Fin k_A × Fin r_A ↦ decodeMatVecBlock (matVecSystemMatrix k_A s R_mat) e
            (fun a ↦ workerMatVecOutput A x R_mat (e a)) p.1 p.2) =
            (assembleBlockCols A).transpose.mulVec x)) ∧
      IsLeast {q : ℕ | GuaranteesTaskRecovery (matVecSystemMatrix k_A s R_mat) q} k_A := by
  let P : (Fin k_A ↪ Fin (k_A + s)) → MvPolynomial (Fin (k_A + s) × Fin k_A) K :=
    fun e ↦ (matVecSymbolicSubmatrix K k_A s e).det
  have hP : ∀ e : Fin k_A ↪ Fin (k_A + s), P e ≠ 0 := fun e ↦
    det_ne_zero_of_exists_eval_det_ne_zero
      (exists_eval_det_matVecSymbolicSubmatrix_ne_zero K k_A s e)
  have hdeg : (∑ e : Fin k_A ↪ Fin (k_A + s), (P e).totalDegree) < S.card := lt_of_le_of_lt
    (Finset.sum_le_sum fun e _ ↦ totalDegree_det_matVecSymbolicSubmatrix_le K k_A s e)
    (by simpa using hS)
  obtain ⟨r, hrS, hr⟩ := schwartz_zippel_exists_forall_ne_zero_fintype hP hdeg
  let R_mat := matVecSystemMatrix k_A s (Matrix.of fun i q ↦ r (i, q))
  have hnot := matVecSystemMatrix_eq_zero_of_notMem k_A s (Matrix.of fun i q ↦ r (i, q))
  have hmemS : ∀ i q, q ∈ matVecWorkerSupport k_A s i → R_mat i q ∈ S := fun i q hq ↦ by
    simpa [R_mat, hq] using hrS (i, q)
  have hsupp : ∀ i q, R_mat i q ≠ 0 ↔ q ∈ matVecWorkerSupport k_A s i := fun i q ↦
    ⟨fun hne ↦ by_contra fun hmem ↦ hne (hnot i q hmem),
      fun hmem h0 ↦ hS_nz (h0 ▸ hmemS i q hmem)⟩
  have hidem : matVecSystemMatrix k_A s R_mat = R_mat := matVecSystemMatrix_eq_self hnot
  have hdet : ∀ e : Fin k_A ↪ Fin (k_A + s),
      IsUnit ((matVecSystemMatrix k_A s R_mat).submatrix e id).det := fun e ↦
    hidem.symm ▸ matVec_isUnit_det_of_eval_ne_zero (hr e)
  exact ⟨R_mat, hmemS, hsupp, fun e ↦ ⟨hdet e,
    fun A x q ↦ decodeMatVecBlock_matVecSystemMatrix A x R_mat e (hdet e) q,
    fun A x ↦ matvec_full_matrix_recovery A x R_mat e (hdet e)⟩,
    by simpa using isLeast_guaranteesTaskRecovery (by simp) hdet⟩

/-- Almost-sure simultaneous straggler resilience over `ℝ`: under independent atomless probability
distributions on the entries of `R_mat`, almost every draw yields a masked system matrix `M` whose
`k_A × k_A` submatrices are all nonsingular, decoding all `(A q)^T x` and
`(assembleBlockCols A)^T x` with least threshold `k_A` and exact support
`matVecWorkerSupport k_A s`. -/
theorem thm_matvec_ae_straggler_resilience (k_A s : ℕ) [NeZero k_A]
    (μ : Fin (k_A + s) × Fin k_A → MeasureTheory.Measure ℝ)
    [∀ p, MeasureTheory.IsProbabilityMeasure (μ p)]
    [∀ p, MeasureTheory.NullSingletonClass (μ p)] :
    ∀ᵐ r ∂(MeasureTheory.Measure.pi μ),
      let R_mat := Matrix.of fun i q ↦ r (i, q)
      let M := matVecSystemMatrix k_A s R_mat
      (∀ e : Fin k_A ↪ Fin (k_A + s),
        IsUnit (M.submatrix e id).det ∧
        (∀ {t r_A : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) ℝ) (x : Fin t → ℝ)
          (q : Fin k_A), decodeMatVecBlock M e (fun a ↦ workerMatVecOutput A x R_mat (e a)) q =
            (A q).transpose.mulVec x) ∧
        (∀ {t r_A : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) ℝ) (x : Fin t → ℝ),
          (fun p : Fin k_A × Fin r_A ↦ decodeMatVecBlock M e
            (fun a ↦ workerMatVecOutput A x R_mat (e a)) p.1 p.2) =
            (assembleBlockCols A).transpose.mulVec x)) ∧
      IsLeast {q : ℕ | GuaranteesTaskRecovery M q} k_A ∧
      (∀ i q, M i q ≠ 0 ↔ q ∈ matVecWorkerSupport k_A s i) := by
  filter_upwards [ae_forall_eval_ne_zero (matVecSymbolic_family_ne_zero ℝ k_A s) μ] with r hr
  dsimp only
  let R_mat : Matrix (Fin (k_A + s)) (Fin k_A) ℝ := Matrix.of fun i q ↦ r (i, q)
  let M := matVecSystemMatrix k_A s R_mat
  have hdet : ∀ e : Fin k_A ↪ Fin (k_A + s), IsUnit (M.submatrix e id).det := fun e ↦
    matVec_isUnit_det_of_eval_ne_zero (hr (Sum.inl e))
  have hsupp : ∀ i q, M i q ≠ 0 ↔ q ∈ matVecWorkerSupport k_A s i := fun i q ↦
    ⟨fun hne ↦ by_contra fun hmem ↦
        hne (matVecSystemMatrix_eq_zero_of_notMem k_A s R_mat i q hmem),
      fun hmem ↦ by simpa [M, R_mat, hmem] using hr (Sum.inr (i, q))⟩
  exact ⟨fun e ↦ ⟨hdet e,
    fun A x q ↦ decodeMatVecBlock_matVecSystemMatrix A x R_mat e (hdet e) q,
    fun A x ↦ matvec_full_matrix_recovery A x R_mat e (hdet e)⟩,
    by simpa using isLeast_guaranteesTaskRecovery (by simp) hdet, hsupp⟩

/-- Almost-sure simultaneous straggler resilience under i.i.d. uniform `[0, 1]` draws on the
entries of `R_mat`, jointly with all entries lying in `[0, 1]`. -/
theorem thm_matvec_ae_straggler_resilience_unitInterval (k_A s : ℕ) [NeZero k_A] :
    ∀ᵐ r ∂(Measure.pi fun _ : Fin (k_A + s) × Fin k_A ↦ ProbabilityTheory.unitUniformMeasure),
      let R_mat := Matrix.of fun i q ↦ r (i, q)
      let M := matVecSystemMatrix k_A s R_mat
      (∀ p, r p ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ e : Fin k_A ↪ Fin (k_A + s),
        IsUnit (M.submatrix e id).det ∧
        (∀ {t r_A : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) ℝ) (x : Fin t → ℝ)
          (q : Fin k_A), decodeMatVecBlock M e (fun a ↦ workerMatVecOutput A x R_mat (e a)) q =
            (A q).transpose.mulVec x) ∧
        (∀ {t r_A : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) ℝ) (x : Fin t → ℝ),
          (fun p : Fin k_A × Fin r_A ↦ decodeMatVecBlock M e
            (fun a ↦ workerMatVecOutput A x R_mat (e a)) p.1 p.2) =
            (assembleBlockCols A).transpose.mulVec x)) ∧
      IsLeast {q : ℕ | GuaranteesTaskRecovery M q} k_A ∧
      (∀ i q, M i q ≠ 0 ↔ q ∈ matVecWorkerSupport k_A s i) :=
  (ae_pi_mem_Icc_unitUniformMeasure _).and (thm_matvec_ae_straggler_resilience k_A s _)

/-- Explicit `[0, 1]` witness extracted from `thm_matvec_ae_straggler_resilience_unitInterval`,
demonstrating joint non-vacuity of the probabilistic straggler resilience hypotheses. -/
theorem thm_matvec_unitInterval_witness (k_A s : ℕ) [NeZero k_A] :
    ∃ r : Fin (k_A + s) × Fin k_A → ℝ,
      let M := matVecSystemMatrix k_A s (Matrix.of fun i q ↦ r (i, q))
      (∀ p, r p ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ e : Fin k_A ↪ Fin (k_A + s),
        IsUnit (M.submatrix e id).det ∧
        (∀ {t r_A : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) ℝ) (x : Fin t → ℝ)
          (q : Fin k_A), decodeMatVecBlock M e (fun a ↦ workerMatVecOutput A x M (e a)) q =
            (A q).transpose.mulVec x) ∧
        (∀ {t r_A : ℕ} (A : Fin k_A → Matrix (Fin t) (Fin r_A) ℝ) (x : Fin t → ℝ),
          (fun p : Fin k_A × Fin r_A ↦ decodeMatVecBlock M e
            (fun a ↦ workerMatVecOutput A x M (e a)) p.1 p.2) =
            (assembleBlockCols A).transpose.mulVec x)) ∧
      IsLeast {q : ℕ | GuaranteesTaskRecovery M q} k_A ∧
      (∀ i q, M i q ≠ 0 ↔ q ∈ matVecWorkerSupport k_A s i) := by
  obtain ⟨r, hr_mem, hrec, hleast, hsupp⟩ :=
    (thm_matvec_ae_straggler_resilience_unitInterval k_A s).exists
  refine ⟨r, hr_mem, fun e ↦ ⟨(hrec e).1, fun A x q ↦ ?_, fun A x ↦ ?_⟩, hleast, hsupp⟩
  · simpa [workerMatVecOutput_matVecSystemMatrix] using (hrec e).2.1 A x q
  · simpa [workerMatVecOutput_matVecSystemMatrix] using (hrec e).2.2 A x

/-! ### Section III-A: Example 1 and Figure 1 -/

/-- Concrete verification of the homogeneous `12`-worker scheme (`k_A = 10`, `s = 2`): weight
`3 < 10`, uniform encoding weight `3`, straggler fraction `2 / 12 < 1 / 2`, all `12` cyclic worker
supports `0..11`, perfect matching existence for every `10`-worker subset, and universal encoding
matrix existence with exact support, full `(assembleBlockCols A)^T x` recovery, and least
threshold `10`. -/
theorem example1_matvec_n12 :
    matVecWeight 2 10 = 3 ∧ matVecWeight 2 10 < 10 ∧
      HasUniformEncodingWeight (matVecWorkerSupport 10 2) 3 ∧ (2 : ℚ) / (12 : ℚ) < 1 / 2 ∧
      matVecWorkerSupport 10 2 0 = {0, 1, 2} ∧ matVecWorkerSupport 10 2 1 = {1, 2, 3} ∧
      matVecWorkerSupport 10 2 2 = {2, 3, 4} ∧ matVecWorkerSupport 10 2 3 = {3, 4, 5} ∧
      matVecWorkerSupport 10 2 4 = {4, 5, 6} ∧ matVecWorkerSupport 10 2 5 = {5, 6, 7} ∧
      matVecWorkerSupport 10 2 6 = {6, 7, 8} ∧ matVecWorkerSupport 10 2 7 = {7, 8, 9} ∧
      matVecWorkerSupport 10 2 8 = {8, 9, 0} ∧ matVecWorkerSupport 10 2 9 = {9, 0, 1} ∧
      matVecWorkerSupport 10 2 10 = {0, 1, 2} ∧ matVecWorkerSupport 10 2 11 = {1, 2, 3} ∧
      (∀ e : Fin 10 ↪ Fin (10 + 2),
        ∃ σ : Equiv.Perm (Fin 10), ∀ a : Fin 10, σ a ∈ matVecWorkerSupport 10 2 (e a)) ∧
      ∃ R_mat : Matrix (Fin (10 + 2)) (Fin 10) ℝ,
        (∀ i q, R_mat i q ≠ 0 ↔ q ∈ matVecWorkerSupport 10 2 i) ∧
        (∀ e : Fin 10 ↪ Fin (10 + 2),
          IsUnit ((matVecSystemMatrix 10 2 R_mat).submatrix e id).det ∧
          (∀ {t r_A : ℕ} (A : Fin 10 → Matrix (Fin t) (Fin r_A) ℝ) (x : Fin t → ℝ)
            (q : Fin 10), decodeMatVecBlock (matVecSystemMatrix 10 2 R_mat) e
              (fun a ↦ workerMatVecOutput A x R_mat (e a)) q = (A q).transpose.mulVec x) ∧
          (∀ {t r_A : ℕ} (A : Fin 10 → Matrix (Fin t) (Fin r_A) ℝ) (x : Fin t → ℝ),
            (fun p : Fin 10 × Fin r_A ↦ decodeMatVecBlock (matVecSystemMatrix 10 2 R_mat) e
              (fun a ↦ workerMatVecOutput A x R_mat (e a)) p.1 p.2) =
              (assembleBlockCols A).transpose.mulVec x)) ∧
        IsLeast {q : ℕ | GuaranteesTaskRecovery (matVecSystemMatrix 10 2 R_mat) q} 10 := by
  have h3 : matVecWeight 2 10 = 3 := by rw [matVecWeight_def]; decide
  refine ⟨h3, by rw [h3]; decide, h3 ▸ hasUniformEncodingWeight_matVecWorkerSupport 10 2,
    by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, exists_matvec_matching,
    thm_matvec_exists_universal_encoding ℝ 10 2⟩ <;> (rw [matVecWorkerSupport_eq_image]; decide)

end Papers.arxiv_2301_12685
