module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Bijoy Das, Aditya Ramamoorthy,
   David J. Love, Christopher G. Brinton, "Preserving Sparsity and Privacy in
   Straggler-Resilient Distributed Matrix Computations", arXiv:2308.04331 (v1),
   https://arxiv.org/abs/2308.04331. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2308_04331.PrivacyLeakage
public import Papers.arxiv_2308_04331.SparseScheme
public import Papers.arxiv_2308_04331.WeightBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Private Straggler-Resilient Sparse Matrix-Vector Multiplication

Formalization under standard Lean axioms of the private straggler-resilient sparse
matrix-vector multiplication scheme, its straggler resilience guarantee, the unit-mask existence
theorem, the information-theoretic privacy and entrywise sparsity-privacy bridge, and the
worst-case decoding condition number from Das, Ramamoorthy, Love, and Brinton
(`arXiv:2308.04331v1`).

## Main declarations

* `Papers.«arxiv-2308.04331».privateEncodedSubmatrix`,
  `Papers.«arxiv-2308.04331».mulVec_transpose_privateEncodedSubmatrix`,
  `Papers.«arxiv-2308.04331».IsPrivateStragglerResilient`,
  `Papers.«arxiv-2308.04331».augMatrix`,
  `Papers.«arxiv-2308.04331».isPrivateStragglerResilient_of_aug_submatrix_inv`: private additive
  submatrix encoding $\bar{\mathbf{A}}_w = \tilde{\mathbf{A}}_w + r_w \mathbf{S}$, resilience to
  $s$ stragglers, the $n \times (k_A + 1)$ augmented coding matrix $[\mathbf{C} \mid \mathbf{r}]$,
  and decoding from invertible $(k_A + 1)$-row submatrices.
* `Papers.«arxiv-2308.04331».alg2BaseSupport`, `Papers.«arxiv-2308.04331».card_alg2BaseSupport`,
  `Papers.«arxiv-2308.04331».alg2BaseSupport_hall_condition`,
  `Papers.«arxiv-2308.04331».alg2AugSupport`,
  `Papers.«arxiv-2308.04331».alg2AugSupport_hall_condition`: base and augmented worker support
  assignments and Hall's marriage condition for up to $k_A + 1$ workers.
* `Papers.«arxiv-2308.04331».alg2CodingMatrix`, `Papers.«arxiv-2308.04331».alg2MaskVec`,
  `Papers.«arxiv-2308.04331».alg2_ae_isPrivateStragglerResilient`,
  `Papers.«arxiv-2308.04331».alg2_schwartzZippel_failure_bound`,
  `Papers.«arxiv-2308.04331».exists_alg2_isPrivateStragglerResilient`,
  `Papers.«arxiv-2308.04331».exists_alg2_isPrivateStragglerResilient_const_one`: almost-everywhere
  resilience to $n - (k_A + 1)$ stragglers with optimal weight $\hat{\omega}_A$, finite-grid
  Schwartz–Zippel failure bound, and deterministic existence over infinite fields both for general
  nonzero masks and for the constant unit mask $r_w = 1$.
* `Papers.«arxiv-2308.04331».privateEncodedSubmatrix_condEntropyRVReal`,
  `Papers.«arxiv-2308.04331».privateEncodedSubmatrix_mutualInfo_eq_sub`,
  `Papers.«arxiv-2308.04331».privateEncodedSubmatrix_perfect_privacy`,
  `Papers.«arxiv-2308.04331».privateEncodedSubmatrix_entry_prob_ne_zero_le`: conditional entropy,
  mutual information, perfect privacy for uniform masks, and the entrywise union sparsity bound.
* `Papers.«arxiv-2308.04331».matrixCondNum`, `Papers.«arxiv-2308.04331».worstCaseCondNum`,
  `Papers.«arxiv-2308.04331».worstCaseCondNum_nonneg`,
  `Papers.«arxiv-2308.04331».matrixCondNum_le_worstCaseCondNum`: Frobenius-norm matrix condition
  number and worst-case condition number across all $k_A$-row decoding submatrices.

## Source correspondence

* `arXiv:2308.04331v1` (`Submission.tex`):
  * Section IV-A2 (`\label{sec:trialtime}`): `matrixCondNum`, `worstCaseCondNum`,
    `worstCaseCondNum_nonneg`, `matrixCondNum_le_worstCaseCondNum`.
  * Section IV-B (`\label{sec:private}`), Algorithm 2 (`\label{Alg:sec_matvec}`):
    `privateEncodedSubmatrix`, `IsPrivateStragglerResilient`, `augMatrix`,
    `isPrivateStragglerResilient_of_aug_submatrix_inv`, `alg2BaseSupport`, `alg2AugSupport`,
    `alg2CodingMatrix`, `alg2MaskVec`.
  * Section IV-B, Corollary 2 (`\label{cor:private}`): `alg2AugSupport_hall_condition`,
    `alg2_ae_isPrivateStragglerResilient`, `alg2_schwartzZippel_failure_bound`,
    `exists_alg2_isPrivateStragglerResilient`, `exists_alg2_isPrivateStragglerResilient_const_one`.
  * Section IV-B, Eq. `\eqref{eq:sec}` and privacy analysis:
    `privateEncodedSubmatrix_condEntropyRVReal`, `privateEncodedSubmatrix_mutualInfo_eq_sub`,
    `privateEncodedSubmatrix_perfect_privacy`, `privateEncodedSubmatrix_entry_prob_ne_zero_le`.

-/

@[expose] public section

open Finset InformationTheory MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2308_04331

/-! ### Private submatrix encoding, augmented matrix, and straggler resilience -/

/-- Private encoded submatrix assigned to worker `w`, obtained by adding the scaled random mask
`r w • S` to `encodedSubmatrix C A w`. -/
def privateEncodedSubmatrix {F : Type*} [CommSemiring F] {t c k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (A : Matrix (Fin t) (Fin (k_A * c)) F)
    (S : Matrix (Fin t) (Fin c) F) (r : Fin n → F) (w : Fin n) : Matrix (Fin t) (Fin c) F :=
  encodedSubmatrix C A w + r w • S

/-- Defining equation for `privateEncodedSubmatrix`. -/
theorem privateEncodedSubmatrix_def {F : Type*} [CommSemiring F] {t c k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (A : Matrix (Fin t) (Fin (k_A * c)) F)
    (S : Matrix (Fin t) (Fin c) F) (r : Fin n → F) (w : Fin n) :
    privateEncodedSubmatrix C A S r w = encodedSubmatrix C A w + r w • S := rfl

/-- Entrywise evaluation of `privateEncodedSubmatrix`. -/
@[simp, grind =]
theorem privateEncodedSubmatrix_apply {F : Type*} [CommSemiring F] {t c k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (A : Matrix (Fin t) (Fin (k_A * c)) F)
    (S : Matrix (Fin t) (Fin c) F) (r : Fin n → F) (w : Fin n) (i : Fin t) (j : Fin c) :
    privateEncodedSubmatrix C A S r w i j =
      (∑ q : Fin k_A, C w q * A i (finProdFinEquiv (q, j))) + r w * S i j := by
  simp [privateEncodedSubmatrix]

/-- Coordinatewise formula for the transpose matrix-vector product of `privateEncodedSubmatrix`. -/
@[simp, grind =]
theorem mulVec_transpose_privateEncodedSubmatrix_apply {F : Type*} [CommSemiring F]
    {t c k_A n : ℕ} (C : Matrix (Fin n) (Fin k_A) F) (A : Matrix (Fin t) (Fin (k_A * c)) F)
    (S : Matrix (Fin t) (Fin c) F) (r : Fin n → F) (w : Fin n) (x : Fin t → F) (j : Fin c) :
    ((privateEncodedSubmatrix C A S r w)ᵀ *ᵥ x) j =
      (∑ q : Fin k_A, C w q * ((blockCol A q)ᵀ *ᵥ x) j) + r w * (Sᵀ *ᵥ x) j := by
  rw [privateEncodedSubmatrix_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mulVec_transpose_encodedSubmatrix_apply]

/-- Linearity of `(privateEncodedSubmatrix C A S r w)ᵀ *ᵥ x` in the `k_A + 1` block-column and mask
products. -/
theorem mulVec_transpose_privateEncodedSubmatrix {F : Type*} [CommSemiring F] {t c k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (A : Matrix (Fin t) (Fin (k_A * c)) F)
    (S : Matrix (Fin t) (Fin c) F) (r : Fin n → F) (w : Fin n) (x : Fin t → F) :
    (privateEncodedSubmatrix C A S r w)ᵀ *ᵥ x =
      (∑ q : Fin k_A, C w q • ((blockCol A q)ᵀ *ᵥ x)) + r w • (Sᵀ *ᵥ x) := by
  ext j
  simp

/-- Private straggler resilience up to `s` stragglers: for every straggler subset `W` of size at
most `s`, there exists a decoder recovering `Aᵀ *ᵥ x` from the surviving workers' masked outputs
for every input matrix `A`, mask matrix `S`, and vector `x`. -/
def IsPrivateStragglerResilient (F : Type*) [CommSemiring F] (t c k_A n : ℕ)
    (C : Matrix (Fin n) (Fin k_A) F) (r : Fin n → F) (s : ℕ) : Prop :=
  ∀ W : Finset (Fin n), #W ≤ s →
    ∃ dec : ({w : Fin n // w ∉ W} → (Fin c → F)) → (Fin (k_A * c) → F),
      ∀ (A : Matrix (Fin t) (Fin (k_A * c)) F) (S : Matrix (Fin t) (Fin c) F) (x : Fin t → F),
        dec (fun w ↦ (privateEncodedSubmatrix C A S r w.1)ᵀ *ᵥ x) = Aᵀ *ᵥ x

/-- Defining equation for `IsPrivateStragglerResilient`. -/
theorem isPrivateStragglerResilient_def (F : Type*) [CommSemiring F] (t c k_A n : ℕ)
    (C : Matrix (Fin n) (Fin k_A) F) (r : Fin n → F) (s : ℕ) :
    IsPrivateStragglerResilient F t c k_A n C r s ↔
      ∀ W : Finset (Fin n), #W ≤ s →
        ∃ dec : ({w : Fin n // w ∉ W} → (Fin c → F)) → (Fin (k_A * c) → F),
          ∀ (A : Matrix (Fin t) (Fin (k_A * c)) F) (S : Matrix (Fin t) (Fin c) F)
            (x : Fin t → F),
            dec (fun w ↦ (privateEncodedSubmatrix C A S r w.1)ᵀ *ᵥ x) = Aᵀ *ᵥ x :=
  Iff.rfl

/-- Characterization of `IsPrivateStragglerResilient`. -/
@[simp, grind =]
theorem isPrivateStragglerResilient_iff (F : Type*) [CommSemiring F] (t c k_A n : ℕ)
    (C : Matrix (Fin n) (Fin k_A) F) (r : Fin n → F) (s : ℕ) :
    IsPrivateStragglerResilient F t c k_A n C r s ↔
      ∀ W : Finset (Fin n), #W ≤ s →
        ∃ dec : ({w : Fin n // w ∉ W} → (Fin c → F)) → (Fin (k_A * c) → F),
          ∀ (A : Matrix (Fin t) (Fin (k_A * c)) F) (S : Matrix (Fin t) (Fin c) F)
            (x : Fin t → F),
            dec (fun w ↦ (privateEncodedSubmatrix C A S r w.1)ᵀ *ᵥ x) = Aᵀ *ᵥ x :=
  Iff.rfl

/-- Augmented `n × (k_A + 1)` coding matrix `[C | r]` obtained by appending the mask vector `r` as
column `Fin.last k_A` to `C`. -/
def augMatrix {F : Type*} {k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (r : Fin n → F) : Matrix (Fin n) (Fin (k_A + 1)) F :=
  Matrix.of fun w ↦ Fin.lastCases (r w) (C w)

/-- Defining equation for `augMatrix`. -/
theorem augMatrix_def {F : Type*} {k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (r : Fin n → F) :
    augMatrix C r = Matrix.of fun w ↦ Fin.lastCases (r w) (C w) := rfl

/-- Evaluation of `augMatrix C r` on the first `k_A` columns `Fin.castSucc q`. -/
@[simp, grind =]
theorem augMatrix_apply_castSucc {F : Type*} {k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (r : Fin n → F) (w : Fin n) (q : Fin k_A) :
    augMatrix C r w (Fin.castSucc q) = C w q := by
  simp [augMatrix]

/-- Evaluation of `augMatrix C r` on the appended mask column `Fin.last k_A`. -/
@[simp, grind =]
theorem augMatrix_apply_last {F : Type*} {k_A n : ℕ}
    (C : Matrix (Fin n) (Fin k_A) F) (r : Fin n → F) (w : Fin n) :
    augMatrix C r w (Fin.last k_A) = r w := by
  simp [augMatrix]

/-- Square or rectangular row-submatrix of `M : Matrix (Fin n) (Fin m) F` selecting the `k` rows in
`I` ordered by `(Fintype.equivFin I).symm`. -/
noncomputable def rowSubmatrix {F : Type*} {n m k : ℕ}
    (M : Matrix (Fin n) (Fin m) F) (I : Finset (Fin n)) (hI : #I = k) :
    Matrix (Fin k) (Fin m) F :=
  M.submatrix (fun r : Fin k ↦ ((Fintype.equivFin I).symm ⟨r.1, by simp [hI]⟩).1) id

/-- Defining equation for `rowSubmatrix`. -/
theorem rowSubmatrix_def {F : Type*} {n m k : ℕ}
    (M : Matrix (Fin n) (Fin m) F) (I : Finset (Fin n)) (hI : #I = k) :
    rowSubmatrix M I hI =
      M.submatrix (fun r : Fin k ↦ ((Fintype.equivFin I).symm ⟨r.1, by simp [hI]⟩).1) id := rfl

/-- Entrywise evaluation of `rowSubmatrix`. -/
@[simp, grind =]
theorem rowSubmatrix_apply {F : Type*} {n m k : ℕ}
    (M : Matrix (Fin n) (Fin m) F) (I : Finset (Fin n)) (hI : #I = k)
    (r : Fin k) (c : Fin m) :
    rowSubmatrix M I hI r c = M ((Fintype.equivFin I).symm ⟨r.1, by simp [hI]⟩).1 c := rfl

/-- If every `(k_A + 1)`-row submatrix of `augMatrix C r` has a left inverse, then `(C, r)` is
privately resilient to `n - (k_A + 1)` stragglers. -/
theorem isPrivateStragglerResilient_of_aug_submatrix_inv
    {F : Type*} [CommRing F] {t c k_A n : ℕ}
    (hk : k_A + 1 ≤ n) (C : Matrix (Fin n) (Fin k_A) F) (r : Fin n → F)
    (hinv : ∀ I : Finset (Fin n), #I = k_A + 1 →
      ∃ D : Matrix (Fin (k_A + 1)) I F,
        (D * (augMatrix C r).submatrix Subtype.val id :
          Matrix (Fin (k_A + 1)) (Fin (k_A + 1)) F) = 1) :
    IsPrivateStragglerResilient F t c k_A n C r (n - (k_A + 1)) := by
  intro W hW
  have hcard : k_A + 1 ≤ #(Finset.univ \ W) := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨I, hIU, hIcard⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨D, hD⟩ := hinv I hIcard
  let ι : I → {w : Fin n // w ∉ W} := fun w ↦ ⟨w.1, (Finset.mem_sdiff.mp (hIU w.2)).2⟩
  refine ⟨fun y idx ↦
    let p := finProdFinEquiv.symm idx
    ∑ w : I, D (Fin.castSucc p.1) w * y (ι w) p.2, fun A S x ↦ ?_⟩
  ext idx
  set q := (finProdFinEquiv.symm idx).1
  set j := (finProdFinEquiv.symm idx).2
  have hidx_eq : finProdFinEquiv (q, j) = idx := finProdFinEquiv.apply_symm_apply idx
  let u : Fin (k_A + 1) → F :=
    Fin.lastCases ((Sᵀ *ᵥ x) j) (fun q' ↦ ((blockCol A q')ᵀ *ᵥ x) j)
  have hy_eq : ∀ w : I,
      ((privateEncodedSubmatrix C A S r (ι w).1)ᵀ *ᵥ x) j =
        ∑ m : Fin (k_A + 1), augMatrix C r w.1 m * u m := fun w ↦ by
    dsimp only [ι]
    rw [Fin.sum_univ_castSucc]
    simp [u, mulVec_transpose_privateEncodedSubmatrix_apply]
  calc
    ∑ w : I, D (Fin.castSucc q) w * ((privateEncodedSubmatrix C A S r (ι w).1)ᵀ *ᵥ x) j
      = ∑ w : I, D (Fin.castSucc q) w * ∑ m : Fin (k_A + 1), augMatrix C r w.1 m * u m :=
        Finset.sum_congr rfl fun w _ ↦ by rw [hy_eq w]
    _ = ∑ w : I, ∑ m : Fin (k_A + 1),
          (D (Fin.castSucc q) w * augMatrix C r w.1 m) * u m :=
        Finset.sum_congr rfl fun w _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = ∑ m : Fin (k_A + 1),
          (∑ w : I, D (Fin.castSucc q) w * augMatrix C r w.1 m) * u m := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.sum_mul]
    _ = ∑ m : Fin (k_A + 1),
          (1 : Matrix (Fin (k_A + 1)) (Fin (k_A + 1)) F) (Fin.castSucc q) m * u m :=
        Finset.sum_congr rfl fun m _ ↦ by
          have hentry : ∑ w : I, D (Fin.castSucc q) w * augMatrix C r w.1 m =
              (D * (augMatrix C r).submatrix Subtype.val id :
                Matrix (Fin (k_A + 1)) (Fin (k_A + 1)) F) (Fin.castSucc q) m := by
            simp [Matrix.mul_apply]
          rw [hentry, hD]
    _ = u (Fin.castSucc q) := by simp [Matrix.one_apply]
    _ = ((blockCol A q)ᵀ *ᵥ x) j := by simp [u]
    _ = (Aᵀ *ᵥ x) idx := by simp [Matrix.mulVec, dotProduct, hidx_eq]

/-- Over a field `F`, if every `(k_A + 1)`-row submatrix of `augMatrix C r` has nonzero
determinant, then `(C, r)` is privately resilient to `n - (k_A + 1)` stragglers. -/
theorem isPrivateStragglerResilient_of_aug_submatrix_det_ne_zero
    {F : Type*} [Field F] {t c k_A n : ℕ} (hk : k_A + 1 ≤ n)
    (C : Matrix (Fin n) (Fin k_A) F) (r : Fin n → F)
    (hdet : ∀ (I : Finset (Fin n)) (hI : #I = k_A + 1),
      (rowSubmatrix (augMatrix C r) I hI).det ≠ 0) :
    IsPrivateStragglerResilient F t c k_A n C r (n - (k_A + 1)) := by
  refine isPrivateStragglerResilient_of_aug_submatrix_inv hk C r fun I hI ↦ ?_
  let M : Matrix (Fin (k_A + 1)) (Fin (k_A + 1)) F := rowSubmatrix (augMatrix C r) I hI
  have hunit : IsUnit M.det := Ne.isUnit (hdet I hI)
  let e : Fin (k_A + 1) ≃ I := (finCongr (by simp [hI])).trans (Fintype.equivFin I).symm
  let D : Matrix (Fin (k_A + 1)) I F := Matrix.of fun a w ↦ M⁻¹ a (e.symm w)
  refine ⟨D, ?_⟩
  ext a b
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  have hsum : (∑ w : I, D a w * augMatrix C r w.1 b) = (M⁻¹ * M) a b := by
    rw [Matrix.mul_apply]
    refine (Fintype.sum_equiv e (fun r' ↦ M⁻¹ a r' * M r' b)
      (fun w ↦ D a w * augMatrix C r w.1 b) fun r' ↦ ?_).symm
    dsimp only [D, M]
    rw [Matrix.of_apply, e.symm_apply_apply, rowSubmatrix_apply]
    rfl
  rw [hsum, Matrix.nonsing_inv_mul M hunit]

/-! ### Worker supports and Hall's condition for `k_A + 1` workers -/

/-- Base block-column support assigned to worker `w : Fin n` in the private scheme, wrapping
`alg1Support k_A (n - k_A)` when `k_A ≤ n`. -/
def alg2BaseSupport (k_A n : ℕ) (w : Fin n) : Finset (Fin k_A) :=
  if h : k_A ≤ n then
    alg1Support k_A (n - k_A) ⟨w.1, by omega⟩
  else
    ∅

/-- Defining equation for `alg2BaseSupport`. -/
theorem alg2BaseSupport_def (k_A n : ℕ) (w : Fin n) :
    alg2BaseSupport k_A n w =
      if h : k_A ≤ n then
        alg1Support k_A (n - k_A) ⟨w.1, by omega⟩
      else
        ∅ := rfl

/-- Simplification of `alg2BaseSupport` when `k_A ≤ n`. -/
@[simp, grind =]
theorem alg2BaseSupport_of_le {k_A n : ℕ} (hkn : k_A ≤ n) (w : Fin n) :
    alg2BaseSupport k_A n w = alg1Support k_A (n - k_A) ⟨w.1, by omega⟩ :=
  dite_eq_left_of_eq_true (eq_true hkn)

/-- Every worker in `alg2BaseSupport` is assigned `optWeight k_A (n - k_A)` block-columns when
`1 ≤ k_A ≤ n`. -/
theorem card_alg2BaseSupport {k_A n : ℕ} (hk : 1 ≤ k_A) (hkn : k_A ≤ n) (w : Fin n) :
    #(alg2BaseSupport k_A n w) = optWeight k_A (n - k_A) := by
  rw [alg2BaseSupport_of_le hkn, card_alg1Support hk (n - k_A)]

/-- Hall's marriage condition for `alg2BaseSupport`: every subset `U` of at most `k_A` workers
covers at least `#U` distinct block-columns. -/
theorem alg2BaseSupport_hall_condition {k_A n : ℕ} (hk : 1 ≤ k_A) (hkn : k_A ≤ n)
    (U : Finset (Fin n)) (hU : #U ≤ k_A) :
    #U ≤ #(U.biUnion (alg2BaseSupport k_A n)) := by
  let e : Fin n ≃ Fin (k_A + (n - k_A)) := finCongr (by omega)
  let U' : Finset (Fin (k_A + (n - k_A))) := U.map e.toEmbedding
  have hU'_card : #U' ≤ k_A := by simpa [U'] using hU
  have hhall := alg1_hall_condition hk (n - k_A) U' hU'_card
  have hbi : U'.biUnion (alg1Support k_A (n - k_A)) = U.biUnion (alg2BaseSupport k_A n) := by
    ext q
    dsimp only [U']
    simp only [Finset.mem_biUnion, Finset.mem_map, Equiv.toEmbedding_apply,
      exists_exists_and_eq_and]
    refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
    have hew : e w = ⟨w.1, by omega⟩ := Fin.ext rfl
    rw [hew, alg2BaseSupport_of_le hkn]
  rw [Finset.card_map, hbi] at hhall
  exact hhall

/-- Augmented support of worker `w` in `Fin (k_A + 1)`, adjoining the mask column `Fin.last k_A`
to the embedded base support `(alg2BaseSupport k_A n w).image Fin.castSucc`. -/
def alg2AugSupport (k_A n : ℕ) (w : Fin n) : Finset (Fin (k_A + 1)) :=
  (alg2BaseSupport k_A n w).image Fin.castSucc ∪ {Fin.last k_A}

/-- Defining equation for `alg2AugSupport`. -/
theorem alg2AugSupport_def (k_A n : ℕ) (w : Fin n) :
    alg2AugSupport k_A n w =
      (alg2BaseSupport k_A n w).image Fin.castSucc ∪ {Fin.last k_A} := rfl

/-- The mask column `Fin.last k_A` belongs to `alg2AugSupport k_A n w` for every worker `w`. -/
@[simp]
theorem mem_alg2AugSupport_last (k_A n : ℕ) (w : Fin n) :
    Fin.last k_A ∈ alg2AugSupport k_A n w :=
  Finset.mem_union_right _ (Finset.mem_singleton_self _)

/-- Membership of `Fin.castSucc q` in `alg2AugSupport k_A n w` reduces to membership of `q` in
`alg2BaseSupport k_A n w`. -/
@[simp, grind =]
theorem mem_alg2AugSupport_castSucc_iff (k_A n : ℕ) (w : Fin n) (q : Fin k_A) :
    Fin.castSucc q ∈ alg2AugSupport k_A n w ↔ q ∈ alg2BaseSupport k_A n w := by
  rw [alg2AugSupport_def, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
  simp [Fin.castSucc_inj, Fin.castSucc_ne_last]

/-- Every worker in `alg2AugSupport` has support size `optWeight k_A (n - k_A) + 1` when
`1 ≤ k_A ≤ n`. -/
theorem card_alg2AugSupport {k_A n : ℕ} (hk : 1 ≤ k_A) (hkn : k_A ≤ n) (w : Fin n) :
    #(alg2AugSupport k_A n w) = optWeight k_A (n - k_A) + 1 := by
  have hnot : Fin.last k_A ∉ (alg2BaseSupport k_A n w).image Fin.castSucc := by
    intro hmem
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hmem
    exact Fin.castSucc_ne_last q hq
  rw [alg2AugSupport_def, Finset.union_singleton, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (Fin.castSucc_injective k_A),
    card_alg2BaseSupport hk hkn w]

/-- Hall's marriage condition for `alg2AugSupport`: for `1 ≤ k_A < n`, every subset `J` of at
most `k_A + 1` workers covers at least `#J` columns in `Fin (k_A + 1)`. -/
theorem alg2AugSupport_hall_condition {k_A n : ℕ} (hk : 1 ≤ k_A) (hkn : k_A < n)
    (J : Finset (Fin n)) (hJ : #J ≤ k_A + 1) :
    #J ≤ #(J.biUnion (alg2AugSupport k_A n)) := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · simp
  · let J' : Finset (Fin n) := J.erase w₀
    have hJ'_card : #J' = #J - 1 := Finset.card_erase_of_mem hw₀
    have hJ'_le : #J' ≤ k_A := by omega
    have hbase := alg2BaseSupport_hall_condition hk hkn.le J' hJ'_le
    let B₀ : Finset (Fin k_A) := J'.biUnion (alg2BaseSupport k_A n)
    have himg_card : #(B₀.image Fin.castSucc) = #B₀ :=
      Finset.card_image_of_injective B₀ (Fin.castSucc_injective k_A)
    have himg_sub : B₀.image Fin.castSucc ⊆ J.biUnion (alg2AugSupport k_A n) := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w, hw, hqw⟩ := Finset.mem_biUnion.mp hq
      exact Finset.mem_biUnion.mpr
        ⟨w, Finset.erase_subset w₀ J hw, (mem_alg2AugSupport_castSucc_iff k_A n w q).mpr hqw⟩
    have hlast_mem : Fin.last k_A ∈ J.biUnion (alg2AugSupport k_A n) :=
      Finset.mem_biUnion.mpr ⟨w₀, hw₀, mem_alg2AugSupport_last k_A n w₀⟩
    have hlast_not : Fin.last k_A ∉ B₀.image Fin.castSucc := by
      intro hmem
      obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hmem
      exact Fin.castSucc_ne_last q hq
    have hsub : insert (Fin.last k_A) (B₀.image Fin.castSucc) ⊆
        J.biUnion (alg2AugSupport k_A n) :=
      Finset.insert_subset hlast_mem himg_sub
    have hcard_ins : #(insert (Fin.last k_A) (B₀.image Fin.castSucc)) = #B₀ + 1 := by
      rw [Finset.card_insert_of_notMem hlast_not, himg_card]
    have hJ_pos : 1 ≤ #J := Finset.card_pos.mpr ⟨w₀, hw₀⟩
    calc #J = #J' + 1 := by omega
      _ ≤ #B₀ + 1 := Nat.add_le_add_right hbase 1
      _ = #(insert (Fin.last k_A) (B₀.image Fin.castSucc)) := hcard_ins.symm
      _ ≤ #(J.biUnion (alg2AugSupport k_A n)) := Finset.card_le_card hsub

/-! ### Augmented support extraction, probabilistic resilience, and unit-mask existence -/

/-- Coding matrix `C : Matrix (Fin n) (Fin k_A) F` extracted from the first `k_A` columns of an
edge assignment `x : SupportEdge (alg2AugSupport k_A n) → F`. -/
def alg2CodingMatrix {F : Type*} [Zero F] {k_A n : ℕ}
    (x : SupportEdge (alg2AugSupport k_A n) → F) : Matrix (Fin n) (Fin k_A) F :=
  Matrix.of fun w q ↦
    if h : Fin.castSucc q ∈ alg2AugSupport k_A n w then x ⟨w, ⟨Fin.castSucc q, h⟩⟩ else 0

/-- Defining equation for `alg2CodingMatrix`. -/
theorem alg2CodingMatrix_def {F : Type*} [Zero F] {k_A n : ℕ}
    (x : SupportEdge (alg2AugSupport k_A n) → F) :
    alg2CodingMatrix x = Matrix.of fun w q ↦
      if h : Fin.castSucc q ∈ alg2AugSupport k_A n w then x ⟨w, ⟨Fin.castSucc q, h⟩⟩ else 0 := rfl

/-- Mask coefficient vector `r : Fin n → F` extracted from the last column `Fin.last k_A` of an
edge assignment `x : SupportEdge (alg2AugSupport k_A n) → F`. -/
def alg2MaskVec {F : Type*} {k_A n : ℕ}
    (x : SupportEdge (alg2AugSupport k_A n) → F) : Fin n → F :=
  fun w ↦ x ⟨w, ⟨Fin.last k_A, mem_alg2AugSupport_last k_A n w⟩⟩

/-- Defining equation for `alg2MaskVec`. -/
theorem alg2MaskVec_def {F : Type*} {k_A n : ℕ}
    (x : SupportEdge (alg2AugSupport k_A n) → F) :
    alg2MaskVec x = fun w ↦ x ⟨w, ⟨Fin.last k_A, mem_alg2AugSupport_last k_A n w⟩⟩ := rfl

/-- Augmenting `alg2CodingMatrix x` with `alg2MaskVec x` recovers `matrixOfSupport` on
`alg2AugSupport k_A n`. -/
@[simp, grind =]
theorem augMatrix_alg2CodingMatrix_alg2MaskVec {F : Type*} [Zero F] {k_A n : ℕ}
    (x : SupportEdge (alg2AugSupport k_A n) → F) :
    augMatrix (alg2CodingMatrix x) (alg2MaskVec x) =
      matrixOfSupport (alg2AugSupport k_A n) x := by
  ext w j
  induction j using Fin.lastCases with
  | last => simp [alg2MaskVec, mem_alg2AugSupport_last]
  | cast q => simp [alg2CodingMatrix]

/-- When every active coordinate of `x` is nonzero, the nonzero support of `alg2CodingMatrix x` at
worker `w` equals `alg2BaseSupport k_A n w`. -/
theorem workerSupport_alg2CodingMatrix_eq {F : Type*} [Zero F] {k_A n : ℕ}
    {x : SupportEdge (alg2AugSupport k_A n) → F}
    (hx : ∀ e : SupportEdge (alg2AugSupport k_A n), x e ≠ 0) (w : Fin n) :
    workerSupport (alg2CodingMatrix x) w = alg2BaseSupport k_A n w := by
  ext q
  rw [mem_workerSupport_iff, alg2CodingMatrix_def, Matrix.of_apply,
    ← mem_alg2AugSupport_castSucc_iff]
  split_ifs with h
  · simp [hx ⟨w, ⟨Fin.castSucc q, h⟩⟩, h]
  · simp [h]

/-- When every active coordinate of `x` is nonzero and `1 ≤ k_A ≤ n`, `alg2CodingMatrix x` has
homogeneous weight `optWeight k_A (n - k_A)`. -/
theorem hasHomogeneousWeight_alg2CodingMatrix {F : Type*} [Zero F] {k_A n : ℕ}
    (hk : 1 ≤ k_A) (hkn : k_A ≤ n) {x : SupportEdge (alg2AugSupport k_A n) → F}
    (hx : ∀ e : SupportEdge (alg2AugSupport k_A n), x e ≠ 0) :
    HasHomogeneousWeight (alg2CodingMatrix x) (optWeight k_A (n - k_A)) := by
  rw [hasHomogeneousWeight_iff]
  intro w
  rw [workerSupport_alg2CodingMatrix_eq hx w, card_alg2BaseSupport hk hkn w]

private lemma alg2AugSupport_hall_of_card_eq {k_A n : ℕ} (hk : 1 ≤ k_A) (hkn : k_A < n)
    (J : Finset (Fin n)) (hJ : #J = k_A + 1) :
    ∀ U ⊆ J, #U ≤ #(U.biUnion (alg2AugSupport k_A n)) :=
  fun U hUJ ↦ alg2AugSupport_hall_condition hk hkn U ((Finset.card_le_card hUJ).trans_eq hJ)

private lemma rowSubmatrix_augMatrix_alg2_eq {F : Type*} [Zero F] {k_A n : ℕ}
    (x : SupportEdge (alg2AugSupport k_A n) → F) (J : Finset (Fin n)) (hJ : #J = k_A + 1) :
    rowSubmatrix (augMatrix (alg2CodingMatrix x) (alg2MaskVec x)) J hJ =
      submatrixOfSupport (alg2AugSupport k_A n) x J hJ := by
  ext r col
  rw [rowSubmatrix_apply, submatrixOfSupport_apply, augMatrix_alg2CodingMatrix_alg2MaskVec]

private lemma isPrivateStragglerResilient_alg2_of_det_ne_zero
    {F : Type*} [Field F] {t c k_A n : ℕ} (hkn : k_A < n)
    (x : SupportEdge (alg2AugSupport k_A n) → F)
    (hdet : ∀ (J : Finset (Fin n)) (hJ : #J = k_A + 1),
      (submatrixOfSupport (alg2AugSupport k_A n) x J hJ).det ≠ 0) :
    IsPrivateStragglerResilient F t c k_A n
      (alg2CodingMatrix x) (alg2MaskVec x) (n - (k_A + 1)) := by
  refine isPrivateStragglerResilient_of_aug_submatrix_det_ne_zero (t := t) (c := c) hkn
    (alg2CodingMatrix x) (alg2MaskVec x) fun J hJ ↦ ?_
  rw [rowSubmatrix_augMatrix_alg2_eq]
  exact hdet J hJ

/-- Almost-everywhere private straggler resilience and optimal sparsity: under any product of
`SigmaFinite` atomless measures on `SupportEdge (alg2AugSupport k_A n)`, the extracted coding
matrix and mask vector almost surely achieve homogeneous weight `optWeight k_A (n - k_A)`,
nowhere-zero mask coefficients, and private resilience to `n - (k_A + 1)` stragglers. -/
theorem alg2_ae_isPrivateStragglerResilient
    {t c k_A n : ℕ} (hk : 1 ≤ k_A) (hkn : k_A < n)
    (μ : SupportEdge (alg2AugSupport k_A n) → Measure ℝ)
    [∀ e, SigmaFinite (μ e)] [∀ e, NullSingletonClass (μ e)] :
    ∀ᵐ x ∂(Measure.pi μ),
      HasHomogeneousWeight (alg2CodingMatrix x) (optWeight k_A (n - k_A)) ∧
      (∀ w, alg2MaskVec x w ≠ 0) ∧
      IsPrivateStragglerResilient ℝ t c k_A n
        (alg2CodingMatrix x) (alg2MaskVec x) (n - (k_A + 1)) := by
  have hae_nonzero : ∀ e : SupportEdge (alg2AugSupport k_A n),
      ∀ᵐ x ∂(Measure.pi μ), x e ≠ 0 := fun e ↦ by
    rw [ae_iff]
    have hset : {x : SupportEdge (alg2AugSupport k_A n) → ℝ | ¬ x e ≠ 0} =
        {x : SupportEdge (alg2AugSupport k_A n) → ℝ |
          MvPolynomial.eval x (MvPolynomial.X e) = 0} := by
      ext x
      simp
    rw [hset]
    exact MvPolynomial.measure_pi_setOfPred_eval_eq_zero μ (MvPolynomial.X e)
      (MvPolynomial.X_ne_zero e)
  have hae_all_nonzero := ae_all_iff.mpr hae_nonzero
  have hae_det : ∀ᵐ x ∂(Measure.pi μ),
      ∀ (J : Finset (Fin n)) (hJ : #J = k_A + 1),
        (submatrixOfSupport (alg2AugSupport k_A n) x J hJ).det ≠ 0 := by
    rw [ae_iff]
    have hset : {x : SupportEdge (alg2AugSupport k_A n) → ℝ |
        ¬ ∀ (J : Finset (Fin n)) (hJ : #J = k_A + 1),
          (submatrixOfSupport (alg2AugSupport k_A n) x J hJ).det ≠ 0} =
        {x : SupportEdge (alg2AugSupport k_A n) → ℝ |
          ∃ (J : Finset (Fin n)) (hJ : #J = k_A + 1),
            (submatrixOfSupport (alg2AugSupport k_A n) x J hJ).det = 0} := by
      ext x
      simp
    rw [hset]
    exact measure_pi_exists_submatrix_det_eq_zero (alg2AugSupport k_A n)
      (alg2AugSupport_hall_of_card_eq hk hkn) μ
  filter_upwards [hae_all_nonzero, hae_det] with x hx hdet
  exact ⟨hasHomogeneousWeight_alg2CodingMatrix hk hkn.le hx,
    fun w ↦ hx ⟨w, ⟨Fin.last k_A, mem_alg2AugSupport_last k_A n w⟩⟩,
    isPrivateStragglerResilient_alg2_of_det_ne_zero hkn x hdet⟩

/-- Schwartz–Zippel finite-grid failure bound for the private scheme: over any field `F` and
nonempty finite grid `S : Finset F`, the number of grid assignments failing private resilience to
`n - (k_A + 1)` stragglers is at most `Nat.choose n (k_A + 1) * (k_A + 1) * (#S) ^ (N - 1)`,
where `N = Fintype.card (SupportEdge (alg2AugSupport k_A n))`. -/
theorem alg2_schwartzZippel_failure_bound
    {F : Type*} [Field F] {t c k_A n : ℕ} (hk : 1 ≤ k_A) (hkn : k_A < n)
    (S : Finset F) (hS : S.Nonempty) :
    (have := Classical.decPred
      (fun x : SupportEdge (alg2AugSupport k_A n) → F ↦
        ¬ IsPrivateStragglerResilient F t c k_A n
          (alg2CodingMatrix x) (alg2MaskVec x) (n - (k_A + 1)))
    #{x ∈ Fintype.piFinset (fun _ : SupportEdge (alg2AugSupport k_A n) ↦ S) |
        ¬ IsPrivateStragglerResilient F t c k_A n
          (alg2CodingMatrix x) (alg2MaskVec x) (n - (k_A + 1))}) ≤
      Nat.choose n (k_A + 1) * (k_A + 1) *
        (#S) ^ (Fintype.card (SupportEdge (alg2AugSupport k_A n)) - 1) := by
  classical
  have hsub :
      (Fintype.piFinset (fun _ : SupportEdge (alg2AugSupport k_A n) ↦ S)).filter
        (fun x ↦ ¬ IsPrivateStragglerResilient F t c k_A n
          (alg2CodingMatrix x) (alg2MaskVec x) (n - (k_A + 1))) ⊆
      (Fintype.piFinset (fun _ : SupportEdge (alg2AugSupport k_A n) ↦ S)).filter
        (fun x ↦ ∃ (J : Finset (Fin n)) (hJ : #J = k_A + 1),
          (submatrixOfSupport (alg2AugSupport k_A n) x J hJ).det = 0) := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    by_contra hno
    push Not at hno
    exact hx.2 (isPrivateStragglerResilient_alg2_of_det_ne_zero hkn x hno)
  have hsz := card_filter_submatrix_det_eq_zero_le (alg2AugSupport k_A n)
    (alg2AugSupport_hall_of_card_eq hk hkn) S hS
  refine le_trans ?_ hsz
  convert Finset.card_le_card hsub

/-- Deterministic existence over any infinite field `F`: for `1 ≤ k_A < n`, there exist a coding
matrix `C` realizing `alg2BaseSupport k_A n` with homogeneous weight `optWeight k_A (n - k_A)` and
a nowhere-zero mask vector `r` achieving private resilience to `n - (k_A + 1)` stragglers. -/
theorem exists_alg2_isPrivateStragglerResilient
    {F : Type*} [Field F] [Infinite F] (t c : ℕ) {k_A n : ℕ} (hk : 1 ≤ k_A) (hkn : k_A < n) :
    ∃ (C : Matrix (Fin n) (Fin k_A) F) (r : Fin n → F),
      (∀ w, workerSupport C w = alg2BaseSupport k_A n w) ∧
      HasHomogeneousWeight C (optWeight k_A (n - k_A)) ∧
      (∀ w, r w ≠ 0) ∧
      IsPrivateStragglerResilient F t c k_A n C r (n - (k_A + 1)) := by
  obtain ⟨x, hx, hdet⟩ := exists_matrixOfSupport_submatrix_det_ne_zero F
    (alg2AugSupport k_A n) (alg2AugSupport_hall_of_card_eq hk hkn)
  exact ⟨alg2CodingMatrix x, alg2MaskVec x, workerSupport_alg2CodingMatrix_eq hx,
    hasHomogeneousWeight_alg2CodingMatrix hk hkn.le hx,
    fun w ↦ hx ⟨w, ⟨Fin.last k_A, mem_alg2AugSupport_last k_A n w⟩⟩,
    isPrivateStragglerResilient_alg2_of_det_ne_zero hkn x hdet⟩

/-- Multivariate determinant polynomial of the `(k_A + 1) × (k_A + 1)` submatrix of
`[matrixOfSupport (alg2BaseSupport k_A n) X | 1]` indexed by `J`. -/
noncomputable def detPolyOfAugUnit (F : Type*) [CommRing F] {k_A n : ℕ}
    (J : Finset (Fin n)) (hJ : #J = k_A + 1) :
    MvPolynomial (SupportEdge (alg2BaseSupport k_A n)) F :=
  (rowSubmatrix
    (augMatrix (matrixOfSupport (alg2BaseSupport k_A n) MvPolynomial.X) (fun _ ↦ 1)) J hJ).det

/-- Defining equation for `detPolyOfAugUnit`. -/
theorem detPolyOfAugUnit_def (F : Type*) [CommRing F] {k_A n : ℕ}
    (J : Finset (Fin n)) (hJ : #J = k_A + 1) :
    detPolyOfAugUnit F J hJ =
      (rowSubmatrix
        (augMatrix (matrixOfSupport (alg2BaseSupport k_A n) MvPolynomial.X) (fun _ ↦ 1))
        J hJ).det := rfl

/-- Evaluating `detPolyOfAugUnit` at `x` yields the determinant of the `(k_A + 1)`-row submatrix of
`augMatrix (matrixOfSupport (alg2BaseSupport k_A n) x) (fun _ ↦ 1)`. -/
theorem eval_detPolyOfAugUnit {F : Type*} [CommRing F] {k_A n : ℕ}
    (J : Finset (Fin n)) (hJ : #J = k_A + 1)
    (x : SupportEdge (alg2BaseSupport k_A n) → F) :
    MvPolynomial.eval x (detPolyOfAugUnit F J hJ) =
      (rowSubmatrix
        (augMatrix (matrixOfSupport (alg2BaseSupport k_A n) x) (fun _ ↦ 1)) J hJ).det := by
  rw [detPolyOfAugUnit_def, RingHom.map_det]
  congr 1
  ext r col
  induction col using Fin.lastCases with
  | last => simp [rowSubmatrix]
  | cast q =>
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, rowSubmatrix_apply,
      augMatrix_apply_castSucc, matrixOfSupport_apply]
    split_ifs
    · exact MvPolynomial.eval_X _
    · exact map_zero (MvPolynomial.eval x)

/-- Total degree of `detPolyOfAugUnit` is at most `k_A + 1`. -/
theorem totalDegree_detPolyOfAugUnit_le (F : Type*) [CommRing F] {k_A n : ℕ}
    (J : Finset (Fin n)) (hJ : #J = k_A + 1) :
    (detPolyOfAugUnit F J hJ).totalDegree ≤ k_A + 1 := by
  rw [detPolyOfAugUnit_def, Matrix.det_apply']
  refine MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦ ?_
  have hcast : (((Equiv.Perm.sign σ : ℤ) :
      MvPolynomial (SupportEdge (alg2BaseSupport k_A n)) F)) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : F) := by simp
  rw [hcast]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ col : Fin (k_A + 1),
        (rowSubmatrix
          (augMatrix (matrixOfSupport (alg2BaseSupport k_A n) MvPolynomial.X) (fun _ ↦ 1))
          J hJ (σ col) col).totalDegree
      ≤ ∑ _col : Fin (k_A + 1), 1 := by
        refine Finset.sum_le_sum fun col _ ↦ ?_
        induction col using Fin.lastCases with
        | last => simp [rowSubmatrix]
        | cast q =>
          simp only [rowSubmatrix_apply, augMatrix_apply_castSucc, matrixOfSupport_apply]
          split_ifs
          · rw [MvPolynomial.X]
            exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
          · rw [MvPolynomial.totalDegree_zero]
            exact zero_le_one
    _ = k_A + 1 := by simp

/-- For `1 ≤ k_A < n` and any `(k_A + 1)`-subset `J`, `detPolyOfAugUnit F J hJ` is nonzero over
any nontrivial commutative ring `F`. -/
theorem detPolyOfAugUnit_ne_zero (F : Type*) [CommRing F] [Nontrivial F] {k_A n : ℕ}
    (hk : 1 ≤ k_A) (hkn : k_A < n) (J : Finset (Fin n)) (hJ : #J = k_A + 1) :
    detPolyOfAugUnit F J hJ ≠ 0 := by
  classical
  have hJ_pos : 0 < #J := by omega
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hJ_pos
  let J' : Finset (Fin n) := J.erase w₀
  have hJ'_card : #J' = k_A := by
    rw [Finset.card_erase_of_mem hw₀, hJ]
    omega
  have hhall_sub :
      ∀ U' : Finset J', #U' ≤ #(U'.biUnion fun i : J' ↦ alg2BaseSupport k_A n i.1) := by
    intro U'
    have hcard : #U' = #(U'.image Subtype.val) :=
      (Finset.card_image_of_injective U' Subtype.val_injective).symm
    have hsub : U'.image Subtype.val ⊆ J' := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact i.2
    have hU_le : #(U'.image Subtype.val) ≤ k_A := (Finset.card_le_card hsub).trans_eq hJ'_card
    have hbi : (U'.image Subtype.val).biUnion (alg2BaseSupport k_A n) =
        U'.biUnion fun i : J' ↦ alg2BaseSupport k_A n i.1 := by
      ext q
      simp
    rw [hcard, ← hbi]
    exact alg2BaseSupport_hall_condition hk hkn.le _ hU_le
  obtain ⟨g, hg_inj, hg_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      fun i : J' ↦ alg2BaseSupport k_A n i.1).mp hhall_sub
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).2 ⟨hg_inj, by simp [hJ'_card]⟩
  let gEquiv : J' ≃ Fin k_A := Equiv.ofBijective g hg_bij
  let x₀ : SupportEdge (alg2BaseSupport k_A n) → F := fun edge ↦
    if h : edge.1 ∈ J' then if edge.2.1 = g ⟨edge.1, h⟩ then 1 else 0 else 0
  let C₀ : Matrix (Fin n) (Fin k_A) F := matrixOfSupport (alg2BaseSupport k_A n) x₀
  let M₀ : Matrix (Fin (k_A + 1)) (Fin (k_A + 1)) F :=
    rowSubmatrix (augMatrix C₀ (fun _ ↦ 1)) J hJ
  let eJ : Fin (k_A + 1) ≃ J := (finCongr (by simp [hJ])).trans (Fintype.equivFin J).symm
  let r₀ : Fin (k_A + 1) := eJ.symm ⟨w₀, hw₀⟩
  have heJ_row : ∀ w : J,
      ((Fintype.equivFin J).symm
        ⟨(eJ.symm w).1, by simpa [hJ] using Nat.lt_succ_iff.mp (eJ.symm w).isLt⟩) = w := by
    intro w
    apply (Fintype.equivFin J).injective
    ext
    simp [eJ]
  let φ : Fin (k_A + 1) → Fin (k_A + 1) :=
    Fin.lastCases r₀
      (fun q ↦ eJ.symm ⟨(gEquiv.symm q).1, Finset.erase_subset w₀ J (gEquiv.symm q).2⟩)
  have hφ_inj : Function.Injective φ := by
    intro c₁ c₂ h
    dsimp only [φ] at h
    induction c₁ using Fin.lastCases with
    | last =>
      induction c₂ using Fin.lastCases with
      | last => rfl
      | cast q₂ =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        have hw_eq : w₀ = (gEquiv.symm q₂).1 :=
          congrArg (Subtype.val : J → Fin n) (eJ.symm.injective h)
        have hmem : (gEquiv.symm q₂).1 ∈ J' := (gEquiv.symm q₂).2
        rw [← hw_eq] at hmem
        exact absurd hmem (Finset.notMem_erase w₀ J)
    | cast q₁ =>
      induction c₂ using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        have hw_eq : (gEquiv.symm q₁).1 = w₀ :=
          congrArg (Subtype.val : J → Fin n) (eJ.symm.injective h)
        have hmem : (gEquiv.symm q₁).1 ∈ J' := (gEquiv.symm q₁).2
        rw [hw_eq] at hmem
        exact absurd hmem (Finset.notMem_erase w₀ J)
      | cast q₂ =>
        simp only [Fin.lastCases_castSucc] at h
        have hw_eq : (gEquiv.symm q₁).1 = (gEquiv.symm q₂).1 :=
          congrArg (Subtype.val : J → Fin n) (eJ.symm.injective h)
        rw [gEquiv.symm.injective (Subtype.ext hw_eq)]
  let τ : Equiv.Perm (Fin (k_A + 1)) :=
    Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).2 ⟨hφ_inj, rfl⟩)
  have hτ_last : τ (Fin.last k_A) = r₀ := by simp [τ, φ]
  have hτ_cast : ∀ q : Fin k_A,
      τ (Fin.castSucc q) =
        eJ.symm ⟨(gEquiv.symm q).1, Finset.erase_subset w₀ J (gEquiv.symm q).2⟩ := fun q ↦ by
    simp [τ, φ]
  have hM₀_diag : ∀ col : Fin (k_A + 1), M₀ (τ col) col = 1 := by
    intro col
    induction col using Fin.lastCases with
    | last =>
      rw [hτ_last]
      dsimp only [M₀, r₀]
      rw [rowSubmatrix_apply, heJ_row, augMatrix_apply_last]
    | cast q =>
      rw [hτ_cast q]
      let w' : J' := gEquiv.symm q
      let wJ : J := ⟨w'.1, Finset.erase_subset w₀ J w'.2⟩
      change M₀ (eJ.symm wJ) (Fin.castSucc q) = 1
      dsimp only [M₀, C₀]
      rw [rowSubmatrix_apply, heJ_row wJ, augMatrix_apply_castSucc, matrixOfSupport_apply]
      have hq_eq : g w' = q := gEquiv.apply_symm_apply q
      have hq_mem : q ∈ alg2BaseSupport k_A n w'.1 := hq_eq ▸ hg_mem w'
      rw [dite_eq_left_of_eq_true (eq_true hq_mem)]
      dsimp only [x₀]
      rw [dite_eq_left_of_eq_true (eq_true w'.2)]
      have hq_eq' : q = g ⟨w'.1, w'.2⟩ := hq_eq.symm
      split_ifs with h
      · rfl
      · exact absurd hq_eq' h
  have hM₀_zero : ∀ σ : Equiv.Perm (Fin (k_A + 1)),
      σ ≠ τ → (∏ col : Fin (k_A + 1), M₀ (σ col) col) = 0 := by
    intro σ hne
    by_cases hcast : ∀ q : Fin k_A, σ (Fin.castSucc q) = τ (Fin.castSucc q)
    · have hlast_eq : σ (Fin.last k_A) = τ (Fin.last k_A) := by
        obtain ⟨col, hcol⟩ := σ.surjective r₀
        induction col using Fin.lastCases with
        | last => exact hcol.trans hτ_last.symm
        | cast q =>
          have h1 : τ (Fin.castSucc q) = τ (Fin.last k_A) :=
            (hcast q).symm.trans (hcol.trans hτ_last.symm)
          exact absurd (τ.injective h1) (Fin.castSucc_ne_last q)
      exfalso
      apply hne
      ext col
      induction col using Fin.lastCases with
      | last => exact congrArg Fin.val hlast_eq
      | cast q => exact congrArg Fin.val (hcast q)
    · push Not at hcast
      obtain ⟨q, hq⟩ := hcast
      refine Finset.prod_eq_zero (Finset.mem_univ (Fin.castSucc q)) ?_
      dsimp only [M₀, C₀]
      rw [rowSubmatrix_apply, augMatrix_apply_castSucc, matrixOfSupport_apply]
      let w := eJ (σ (Fin.castSucc q))
      change (if hsupp : q ∈ alg2BaseSupport k_A n w.1 then x₀ ⟨w.1, ⟨q, hsupp⟩⟩ else 0) = 0
      split_ifs with hsupp
      · dsimp only [x₀]
        split_ifs with hwJ' hqg
        · exfalso
          apply hq
          have hqg' : g ⟨w.1, hwJ'⟩ = q := hqg.symm
          have hJ'_eq : (⟨w.1, hwJ'⟩ : J') = gEquiv.symm q :=
            gEquiv.injective (hqg'.trans (gEquiv.apply_symm_apply q).symm)
          have hw_val : w.1 = (gEquiv.symm q).1 := congrArg (Subtype.val : J' → Fin n) hJ'_eq
          have hJ_eq : w =
              ⟨(gEquiv.symm q).1, Finset.erase_subset w₀ J (gEquiv.symm q).2⟩ :=
            Subtype.ext hw_val
          have hσ_eq : σ (Fin.castSucc q) = eJ.symm w := (eJ.symm_apply_apply _).symm
          rw [hσ_eq, hJ_eq, hτ_cast q]
        · rfl
        · rfl
      · rfl
  have hdet_ne : M₀.det ≠ 0 := by
    rw [Matrix.det_apply]
    have hprod1 : (∏ col : Fin (k_A + 1), M₀ (τ col) col) = 1 :=
      Finset.prod_eq_one fun col _ ↦ hM₀_diag col
    have hsum : (∑ σ : Equiv.Perm (Fin (k_A + 1)),
        Equiv.Perm.sign σ • ∏ col : Fin (k_A + 1), M₀ (σ col) col) =
        Equiv.Perm.sign τ • (1 : F) := by
      rw [← hprod1]
      refine Finset.sum_eq_single τ (fun σ _ hne ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)
      rw [hM₀_zero σ hne, smul_zero]
    rw [hsum, Units.smul_def, zsmul_eq_mul, mul_one]
    have hunit : IsUnit (((Equiv.Perm.sign τ : ℤ) : F)) :=
      (Equiv.Perm.sign τ).isUnit.map (Int.castRingHom F)
    exact hunit.ne_zero
  intro hzero
  have heval : MvPolynomial.eval x₀ (detPolyOfAugUnit F J hJ) = 0 := by rw [hzero, map_zero]
  rw [eval_detPolyOfAugUnit] at heval
  exact hdet_ne heval

private lemma card_filter_eval_eq_zero_le
    {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι F) (hP : P ≠ 0) {d : ℕ} (hdeg : P.totalDegree ≤ d)
    (hN : 0 < Fintype.card ι) (S : Finset F) (hS : S.Nonempty) :
    (have := Classical.decPred (fun x : ι → F ↦ MvPolynomial.eval x P = 0)
    #{x ∈ Fintype.piFinset (fun _ : ι ↦ S) | MvPolynomial.eval x P = 0}) ≤
      d * (#S) ^ (Fintype.card ι - 1) := by
  classical
  set N := Fintype.card ι
  let e : ι ≃ Fin N := Fintype.equivFin ι
  let Q : MvPolynomial (Fin N) F := MvPolynomial.rename e P
  have hQ_ne : Q ≠ 0 := by
    intro h
    apply hP
    apply MvPolynomial.rename_injective e e.injective
    rw [show MvPolynomial.rename e P = Q from rfl, h, map_zero]
  have hQdeg : Q.totalDegree ≤ d := (MvPolynomial.totalDegree_rename_le e P).trans hdeg
  have hcard_eq :
      #{x ∈ Fintype.piFinset (fun _ : ι ↦ S) | MvPolynomial.eval x P = 0} =
        #{y ∈ Fintype.piFinset (fun _ : Fin N ↦ S) | MvPolynomial.eval y Q = 0} := by
    refine Finset.card_bij (fun x _ k ↦ x (e.symm k)) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ heq ↦ ?_) (fun y hy ↦ ?_)
    · rw [Finset.mem_filter, Fintype.mem_piFinset] at hx ⊢
      refine ⟨fun k ↦ hx.1 (e.symm k), ?_⟩
      rw [MvPolynomial.eval_rename]
      change MvPolynomial.eval (fun a ↦ x (e.symm (e a))) P = 0
      have hfun : (fun a ↦ x (e.symm (e a))) = x := funext fun a ↦ by simp
      rw [hfun, hx.2]
    · ext a
      simpa using congrFun heq (e a)
    · rw [Finset.mem_filter, Fintype.mem_piFinset] at hy
      refine ⟨fun a ↦ y (e a),
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun a ↦ hy.1 (e a), ?_⟩,
        funext fun k ↦ by simp⟩
      have hy_eq : MvPolynomial.eval (fun a ↦ y (e a)) P = MvPolynomial.eval y Q := by
        rw [MvPolynomial.eval_rename]
        rfl
      rw [hy_eq, hy.2]
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hQ_ne S
  have hS_pos : 0 < #S := hS.card_pos
  have hpow_eq : (#S : ℚ≥0) ^ N = (#S : ℚ≥0) ^ (N - 1) * (#S : ℚ≥0) := by
    have hN1 : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
    nth_rw 1 [hN1]
    rw [pow_succ]
  have hS_ne : (#S : ℚ≥0) ≠ 0 := by positivity
  have hmul_le :
      (#{y ∈ Fintype.piFinset (fun _ : Fin N ↦ S) | MvPolynomial.eval y Q = 0} : ℚ≥0) ≤
        (Q.totalDegree : ℚ≥0) * (#S : ℚ≥0) ^ (N - 1) := by
    calc (#{y ∈ Fintype.piFinset (fun _ : Fin N ↦ S) | MvPolynomial.eval y Q = 0} : ℚ≥0)
        = (#{y ∈ Fintype.piFinset (fun _ : Fin N ↦ S) | MvPolynomial.eval y Q = 0} : ℚ≥0) /
            (#S : ℚ≥0) ^ N * (#S : ℚ≥0) ^ N := by rw [div_mul_cancel₀ _ (by positivity)]
      _ ≤ ((Q.totalDegree : ℚ≥0) / (#S : ℚ≥0)) * (#S : ℚ≥0) ^ N :=
          mul_le_mul_of_nonneg_right hsz (by positivity)
      _ = (Q.totalDegree : ℚ≥0) * (#S : ℚ≥0) ^ (N - 1) := by
          rw [hpow_eq, mul_comm ((#S : ℚ≥0) ^ (N - 1)) (#S : ℚ≥0), ← mul_assoc,
            div_mul_cancel₀ _ hS_ne]
  have hnat_le : #{y ∈ Fintype.piFinset (fun _ : Fin N ↦ S) | MvPolynomial.eval y Q = 0} ≤
      Q.totalDegree * (#S) ^ (N - 1) := by exact_mod_cast hmul_le
  exact hcard_eq ▸ hnat_le.trans (Nat.mul_le_mul_right _ hQdeg)

/-- Deterministic existence over any infinite field `F` with constant unit mask coefficients
`r = fun _ ↦ 1`: for `1 ≤ k_A < n`, there exists `C : Matrix (Fin n) (Fin k_A) F` realizing
`alg2BaseSupport k_A n`, achieving homogeneous weight `optWeight k_A (n - k_A)`, and providing
private resilience to `n - (k_A + 1)` stragglers. -/
theorem exists_alg2_isPrivateStragglerResilient_const_one
    {F : Type*} [Field F] [Infinite F] (t c : ℕ) {k_A n : ℕ} (hk : 1 ≤ k_A) (hkn : k_A < n) :
    ∃ C : Matrix (Fin n) (Fin k_A) F,
      (∀ w, workerSupport C w = alg2BaseSupport k_A n w) ∧
      HasHomogeneousWeight C (optWeight k_A (n - k_A)) ∧
      IsPrivateStragglerResilient F t c k_A n C (fun _ ↦ 1) (n - (k_A + 1)) := by
  classical
  let supp := alg2BaseSupport k_A n
  set N := Fintype.card (SupportEdge supp)
  have hN_pos : 0 < N := by
    let w₀ : Fin n := ⟨0, by omega⟩
    have hcard_pos : 0 < #(supp w₀) := by
      rw [card_alg2BaseSupport hk hkn.le w₀]
      exact one_le_optWeight hk (n - k_A)
    obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp hcard_pos
    exact Fintype.card_pos_iff.mpr ⟨⟨w₀, ⟨q₀, hq₀⟩⟩⟩
  set M := Nat.choose n (k_A + 1) * (k_A + 1)
  obtain ⟨S', hS'⟩ := Infinite.exists_subset_card_eq F (M + 2)
  let S : Finset F := S'.erase 0
  have hS_card : M + 1 ≤ #S := by
    have h1 := Finset.pred_card_le_card_erase (s := S') (a := (0 : F))
    change M + 1 ≤ #(S'.erase 0)
    rw [hS'] at h1
    exact h1
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let G := Fintype.piFinset (fun _ : SupportEdge supp ↦ S)
  let ℱ : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard (k_A + 1)
  let badOn : Finset (Fin n) → Finset (SupportEdge supp → F) := fun J ↦
    if hJ : #J = k_A + 1 then
      G.filter (fun x ↦
        (rowSubmatrix (augMatrix (matrixOfSupport supp x) (fun _ ↦ 1)) J hJ).det = 0)
    else
      ∅
  let bad := G.filter (fun x ↦
    ∃ (J : Finset (Fin n)) (hJ : #J = k_A + 1),
      (rowSubmatrix (augMatrix (matrixOfSupport supp x) (fun _ ↦ 1)) J hJ).det = 0)
  have hsub : bad ⊆ ℱ.biUnion badOn := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxG, J, hJ, hdet⟩ := hx
    rw [Finset.mem_biUnion]
    refine ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJ⟩, ?_⟩
    dsimp only [badOn]
    split_ifs
    exact Finset.mem_filter.mpr ⟨hxG, hdet⟩
  have hterm : ∀ J ∈ ℱ, #(badOn J) ≤ (k_A + 1) * (#S) ^ (N - 1) := by
    intro J hJ_mem
    have hJ : #J = k_A + 1 := (Finset.mem_powersetCard.mp hJ_mem).2
    dsimp only [badOn, supp]
    split_ifs
    have hfilter :
        (Fintype.piFinset (fun _ : SupportEdge (alg2BaseSupport k_A n) ↦ S)).filter
          (fun x ↦ (rowSubmatrix
            (augMatrix (matrixOfSupport (alg2BaseSupport k_A n) x) (fun _ ↦ 1)) J hJ).det = 0) =
        (Fintype.piFinset (fun _ : SupportEdge (alg2BaseSupport k_A n) ↦ S)).filter
          (fun x ↦ MvPolynomial.eval x (detPolyOfAugUnit F J hJ) = 0) := by
      ext x
      simp [eval_detPolyOfAugUnit]
    rw [hfilter]
    convert card_filter_eval_eq_zero_le (detPolyOfAugUnit F J hJ)
      (detPolyOfAugUnit_ne_zero F hk hkn J hJ) (totalDegree_detPolyOfAugUnit_le F J hJ)
      hN_pos S hS_ne
  have hbad_le : #bad ≤ M * (#S) ^ (N - 1) := by
    calc #bad ≤ #(ℱ.biUnion badOn) := Finset.card_le_card hsub
      _ ≤ ∑ J ∈ ℱ, #(badOn J) := Finset.card_biUnion_le
      _ ≤ #ℱ • ((k_A + 1) * (#S) ^ (N - 1)) :=
          Finset.sum_le_card_nsmul ℱ (fun J ↦ #(badOn J)) _ hterm
      _ = M * (#S) ^ (N - 1) := by
          rw [smul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            ← mul_assoc]
  have hbad_lt_G : #bad < #G := by
    have hG_card : #G = (#S) ^ N := by simp [G, N]
    have hpow_pos : 0 < (#S) ^ (N - 1) := pow_pos hS_ne.card_pos _
    have hpow_eq : (#S) ^ N = #S * (#S) ^ (N - 1) := by
      have h1 : N = 1 + (N - 1) := by omega
      nth_rw 1 [h1]
      rw [pow_add, pow_one]
    rw [hG_card, hpow_eq]
    exact lt_of_le_of_lt hbad_le (Nat.mul_lt_mul_of_pos_right (by omega) hpow_pos)
  have hdiff_ne : (G \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact absurd (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      (Nat.not_le.mpr hbad_lt_G)
  obtain ⟨x, hx_diff⟩ := hdiff_ne
  rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at hx_diff
  obtain ⟨hxG, hx_not_bad⟩ := hx_diff
  have hx_nz : ∀ e : SupportEdge supp, x e ≠ 0 :=
    fun e ↦ Finset.ne_of_mem_erase (Fintype.mem_piFinset.mp hxG e)
  refine ⟨matrixOfSupport supp x, fun w ↦ workerSupport_matrixOfSupport_eq supp hx_nz w, ?_, ?_⟩
  · rw [hasHomogeneousWeight_iff]
    intro w
    rw [workerSupport_matrixOfSupport_eq supp hx_nz w, card_alg2BaseSupport hk hkn.le w]
  · refine isPrivateStragglerResilient_of_aug_submatrix_det_ne_zero (t := t) (c := c) hkn
      (matrixOfSupport supp x) (fun _ ↦ 1) fun J hJ hdet ↦ hx_not_bad hxG ⟨J, hJ, hdet⟩

/-! ### Information-theoretic privacy and entrywise sparsity-privacy bridge -/

private lemma measurableSingletonClass_matrix_priv (t m : ℕ) (F : Type*)
    [MeasurableSpace F] [MeasurableSingletonClass F] :
    MeasurableSingletonClass (Matrix (Fin t) (Fin m) F) :=
  ⟨fun M ↦ by
    have hpre : ((Matrix.ofMeasurableEquiv (Fin t) (Fin m) F).symm ⁻¹'
        ({Matrix.of.symm M} : Set (Fin t → Fin m → F))) = {M} := by
      ext A
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ (Matrix.ofMeasurableEquiv (Fin t) (Fin m) F).symm.injective h,
        fun h ↦ h ▸ rfl⟩
    rw [← hpre]
    exact (measurableSet_singleton _).preimage
      (Matrix.ofMeasurableEquiv (Fin t) (Fin m) F).symm.measurable⟩

/-- Conditional Shannon entropy of worker `w`'s privately masked submatrix given `A` equals the
Shannon entropy of the random mask `S` whenever `S` is independent of `A` and `r w ≠ 0`. -/
theorem privateEncodedSubmatrix_condEntropyRVReal
    {Ω F : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {t c k_A n : ℕ} (C : Matrix (Fin n) (Fin k_A) F)
    {A : Ω → Matrix (Fin t) (Fin (k_A * c)) F} {S : Ω → Matrix (Fin t) (Fin c) F}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hAS : IndepFun A S μ)
    (r : Fin n → F) (w : Fin n) (hr : r w ≠ 0) :
    condEntropyRVReal (fun ω ↦ privateEncodedSubmatrix C (A ω) (S ω) r w) A μ =
      shannonEntropyRVReal S μ := by
  have h1 := measurableSingletonClass_matrix_priv t (k_A * c) F
  have h2 := measurableSingletonClass_matrix_priv t c F
  simp [privateEncodedSubmatrix_def,
    condEntropyRVReal_maskedMatrix hAS (fun M ↦ encodedSubmatrix C M w) hr]

/-- Mutual information between worker `w`'s privately masked submatrix and `A` equals
`H(privateEncodedSubmatrix C A S r w) - H(S)` whenever `S` is independent of `A` and `r w ≠ 0`. -/
theorem privateEncodedSubmatrix_mutualInfo_eq_sub
    {Ω F : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {t c k_A n : ℕ} (C : Matrix (Fin n) (Fin k_A) F)
    {A : Ω → Matrix (Fin t) (Fin (k_A * c)) F} {S : Ω → Matrix (Fin t) (Fin c) F}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hAS : IndepFun A S μ)
    (r : Fin n → F) (w : Fin n) (hr : r w ≠ 0) :
    (mutualInfoRV (fun ω ↦ privateEncodedSubmatrix C (A ω) (S ω) r w) A μ).toReal =
      shannonEntropyRVReal (fun ω ↦ privateEncodedSubmatrix C (A ω) (S ω) r w) μ -
        shannonEntropyRVReal S μ := by
  have h1 := measurableSingletonClass_matrix_priv t (k_A * c) F
  have h2 := measurableSingletonClass_matrix_priv t c F
  simp [privateEncodedSubmatrix_def,
    mutualInfo_maskedMatrix_eq_sub hAS (fun M ↦ encodedSubmatrix C M w) hr]

/-- Perfect information-theoretic privacy: when `S` is uniformly distributed on
`Matrix (Fin t) (Fin c) F` and independent of `A`, and `r w ≠ 0`, worker `w`'s privately masked
submatrix has zero mutual information with `A`. -/
theorem privateEncodedSubmatrix_perfect_privacy
    {Ω F : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {t c k_A n : ℕ} (C : Matrix (Fin n) (Fin k_A) F)
    {A : Ω → Matrix (Fin t) (Fin (k_A * c)) F} {S : Ω → Matrix (Fin t) (Fin c) F}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hAS : IndepFun A S μ)
    (r : Fin n → F) (w : Fin n) (hr : r w ≠ 0)
    (hunif : ∀ M : Matrix (Fin t) (Fin c) F,
      μ.real (S ⁻¹' {M}) = (Fintype.card (Matrix (Fin t) (Fin c) F) : ℝ)⁻¹) :
    mutualInfoRV (fun ω ↦ privateEncodedSubmatrix C (A ω) (S ω) r w) A μ = 0 := by
  have h1 := measurableSingletonClass_matrix_priv t (k_A * c) F
  have h2 := measurableSingletonClass_matrix_priv t c F
  simp [privateEncodedSubmatrix_def,
    mutualInfo_maskedMatrix_eq_zero_of_uniform hAS (fun M ↦ encodedSubmatrix C M w) hr hunif]

/-- Entrywise union sparsity bound: for independent entrywise supports of `encodedSubmatrix C A w`
(nonzero probability `p_A`) and `r w • S` (`r w ≠ 0`, nonzero probability `μ_S`), the entrywise
nonzero probability of `privateEncodedSubmatrix C A S r w` is at most `p_A + μ_S - p_A * μ_S`. -/
theorem privateEncodedSubmatrix_entry_prob_ne_zero_le
    {Ω F : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Field F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {t c k_A n : ℕ} (C : Matrix (Fin n) (Fin k_A) F)
    {A : Ω → Matrix (Fin t) (Fin (k_A * c)) F} {S : Ω → Matrix (Fin t) (Fin c) F}
    {μ : Measure Ω} [IsFiniteMeasure μ] (r : Fin n → F) (w : Fin n) (hr : r w ≠ 0)
    (u : Fin t) (v : Fin c)
    (hindep : IndepFun (fun ω ↦ encodedSubmatrix C (A ω) w u v)
      (fun ω ↦ (r w • S ω) u v) μ)
    {p_A μ_S : ℝ}
    (hpA : μ.real {ω | encodedSubmatrix C (A ω) w u v ≠ 0} = p_A)
    (hμS : μ.real {ω | S ω u v ≠ 0} = μ_S) :
    μ.real {ω | privateEncodedSubmatrix C (A ω) (S ω) r w u v ≠ 0} ≤
      p_A + μ_S - p_A * μ_S := by
  have hsub : {ω | privateEncodedSubmatrix C (A ω) (S ω) r w u v ≠ 0} ⊆
      {ω | encodedSubmatrix C (A ω) w u v ≠ 0} ∪ {ω | (r w • S ω) u v ≠ 0} := by
    intro ω hω
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    rw [Set.mem_ofPred_eq, privateEncodedSubmatrix_def, Matrix.add_apply] at hω
    by_contra hboth
    push Not at hboth
    exact hω (by rw [hboth.1, hboth.2, add_zero])
  have hmono : μ.real {ω | privateEncodedSubmatrix C (A ω) (S ω) r w u v ≠ 0} ≤
      μ.real ({ω | encodedSubmatrix C (A ω) w u v ≠ 0} ∪ {ω | (r w • S ω) u v ≠ 0}) :=
    measureReal_mono hsub
  have hunion := probReal_union_ne_zero_of_indepFun hindep
  have hS_eq : {ω | (r w • S ω) u v ≠ 0} = {ω | S ω u v ≠ 0} := by
    ext ω
    simp [hr]
  rw [hS_eq] at hmono hunion
  rw [hpA, hμS] at hunion
  exact hmono.trans_eq hunion

/-- Bridge from entrywise nonzero probability to `approxJointSparsity`: when `p_A ≤ ω_A * η`,
the entrywise nonzero probability of `privateEncodedSubmatrix C A S r w` is at most
`approxJointSparsity ω_A η μ_S`. -/
theorem privateEncodedSubmatrix_entry_prob_ne_zero_le_approxJointSparsity
    {Ω F : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Field F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {t c k_A n : ℕ} (C : Matrix (Fin n) (Fin k_A) F)
    {A : Ω → Matrix (Fin t) (Fin (k_A * c)) F} {S : Ω → Matrix (Fin t) (Fin c) F}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (r : Fin n → F) (w : Fin n) (hr : r w ≠ 0)
    (u : Fin t) (v : Fin c)
    (hindep : IndepFun (fun ω ↦ encodedSubmatrix C (A ω) w u v)
      (fun ω ↦ (r w • S ω) u v) μ)
    {ω_A : ℕ} {η p_A μ_S : ℝ}
    (hpA : μ.real {ω | encodedSubmatrix C (A ω) w u v ≠ 0} = p_A)
    (hμS : μ.real {ω | S ω u v ≠ 0} = μ_S)
    (hpA_le : p_A ≤ ω_A * η) :
    μ.real {ω | privateEncodedSubmatrix C (A ω) (S ω) r w u v ≠ 0} ≤
      approxJointSparsity ω_A η μ_S := by
  have hle := privateEncodedSubmatrix_entry_prob_ne_zero_le C r w hr u v hindep hpA hμS
  have hμS_le : μ_S ≤ 1 := by
    rw [← hμS]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hmul : p_A * (1 - μ_S) ≤ (ω_A * η) * (1 - μ_S) :=
    mul_le_mul_of_nonneg_right hpA_le (sub_nonneg.mpr hμS_le)
  rw [approxJointSparsity_def]
  linarith

/-! ### Worst-case condition number of decoding submatrices -/

section ConditionNumber

open scoped Matrix.Norms.Frobenius

/-- Frobenius-norm condition number `‖M‖ * ‖M⁻¹‖` of a square real matrix `M`. -/
noncomputable def matrixCondNum {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ‖M‖ * ‖M⁻¹‖

/-- Defining equation for `matrixCondNum`. -/
theorem matrixCondNum_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    matrixCondNum M = ‖M‖ * ‖M⁻¹‖ := rfl

/-- Nonnegativity of `matrixCondNum`. -/
theorem matrixCondNum_nonneg {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    0 ≤ matrixCondNum M :=
  mul_nonneg (norm_nonneg M) (norm_nonneg M⁻¹)

/-- Explicit Frobenius square-root formula for `matrixCondNum`. -/
theorem matrixCondNum_eq_frobenius {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    matrixCondNum M =
      (∑ i : Fin m, ∑ j : Fin m, (M i j) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∑ i : Fin m, ∑ j : Fin m, (M⁻¹ i j) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [matrixCondNum_def, Matrix.frobenius_norm_def M, Matrix.frobenius_norm_def M⁻¹]
  simp [Real.norm_eq_abs]

/-- For a nonempty invertible real matrix (`1 ≤ m`, `IsUnit M.det`), `1 ≤ matrixCondNum M`. -/
theorem one_le_matrixCondNum_of_isUnit {m : ℕ} (hm : 1 ≤ m)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsUnit M.det) :
    1 ≤ matrixCondNum M := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hone : (1 : ℝ) ≤ ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ := by
    have hnn : (‖(1 : Matrix (Fin m) (Fin m) ℝ)‖₊ : ℝ) =
        NNReal.sqrt m * (‖(1 : ℝ)‖₊ : ℝ) := by
      simpa using congrArg NNReal.toReal (Matrix.frobenius_nnNorm_one (n := Fin m) (α := ℝ))
    change (1 : ℝ) ≤ (‖(1 : Matrix (Fin m) (Fin m) ℝ)‖₊ : ℝ)
    rw [hnn, nnNorm_one, NNReal.coe_one, mul_one, NNReal.sqrt_eq_rpow, NNReal.coe_rpow,
      NNReal.coe_natCast, ← Real.sqrt_eq_rpow]
    exact Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have hmul : ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ ≤ matrixCondNum M := by
    rw [← Matrix.mul_nonsing_inv M hM]
    exact Matrix.frobenius_norm_mul M M⁻¹
  exact hone.trans hmul

/-- Worst-case condition number across all `k_A`-row decoding submatrices of `C` when `k_A ≤ n`. -/
noncomputable def worstCaseCondNum {k_A n : ℕ} (C : Matrix (Fin n) (Fin k_A) ℝ) : ℝ :=
  if hkn : k_A ≤ n then
    ((Finset.univ : Finset (Fin n)).powersetCard k_A).sup'
      (Finset.powersetCard_nonempty.mpr (by simpa using hkn))
      (fun I ↦ if hI : #I = k_A then matrixCondNum (rowSubmatrix C I hI) else 0)
  else
    0

/-- Defining equation for `worstCaseCondNum` when `k_A ≤ n`. -/
theorem worstCaseCondNum_def {k_A n : ℕ} (hkn : k_A ≤ n) (C : Matrix (Fin n) (Fin k_A) ℝ) :
    worstCaseCondNum C =
      ((Finset.univ : Finset (Fin n)).powersetCard k_A).sup'
        (Finset.powersetCard_nonempty.mpr (by simpa using hkn))
        (fun I ↦ if hI : #I = k_A then matrixCondNum (rowSubmatrix C I hI) else 0) :=
  dite_eq_left_of_eq_true (eq_true hkn)

/-- Nonnegativity of `worstCaseCondNum`. -/
theorem worstCaseCondNum_nonneg {k_A n : ℕ} (C : Matrix (Fin n) (Fin k_A) ℝ) :
    0 ≤ worstCaseCondNum C := by
  by_cases hkn : k_A ≤ n
  · rw [worstCaseCondNum_def hkn C]
    have hne : ((Finset.univ : Finset (Fin n)).powersetCard k_A).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by simpa using hkn)
    obtain ⟨I₀, hI₀_mem⟩ := hne
    have hI₀ : #I₀ = k_A := (Finset.mem_powersetCard.mp hI₀_mem).2
    have hle := Finset.le_sup'
      (fun I ↦ if hI : #I = k_A then matrixCondNum (rowSubmatrix C I hI) else 0) hI₀_mem
    rw [dite_eq_left_of_eq_true (eq_true hI₀)] at hle
    exact (matrixCondNum_nonneg (rowSubmatrix C I₀ hI₀)).trans hle
  · simp [worstCaseCondNum, hkn]

/-- Every `k_A`-row submatrix of `C` has condition number bounded above by `worstCaseCondNum C`. -/
theorem matrixCondNum_le_worstCaseCondNum {k_A n : ℕ} (C : Matrix (Fin n) (Fin k_A) ℝ)
    (I : Finset (Fin n)) (hI : #I = k_A) :
    matrixCondNum (rowSubmatrix C I hI) ≤ worstCaseCondNum C := by
  have hkn : k_A ≤ n := by
    have hle := I.card_le_univ
    simp only [Fintype.card_fin] at hle
    omega
  rw [worstCaseCondNum_def hkn C]
  have hmem : I ∈ (Finset.univ : Finset (Fin n)).powersetCard k_A :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩
  have hle := Finset.le_sup'
    (fun J ↦ if hJ : #J = k_A then matrixCondNum (rowSubmatrix C J hJ) else 0) hmem
  rwa [dite_eq_left_of_eq_true (eq_true hI)] at hle

/-- Upper-bound characterization for `worstCaseCondNum` when `k_A ≤ n`. -/
theorem worstCaseCondNum_le_iff {k_A n : ℕ} (hkn : k_A ≤ n) (C : Matrix (Fin n) (Fin k_A) ℝ)
    {B : ℝ} :
    worstCaseCondNum C ≤ B ↔
      ∀ (I : Finset (Fin n)) (hI : #I = k_A), matrixCondNum (rowSubmatrix C I hI) ≤ B := by
  rw [worstCaseCondNum_def hkn C, Finset.sup'_le_iff]
  constructor
  · intro h I hI
    have hmem : I ∈ (Finset.univ : Finset (Fin n)).powersetCard k_A :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hI⟩
    have h1 := h I hmem
    rwa [dite_eq_left_of_eq_true (eq_true hI)] at h1
  · intro h I hmem
    have hI : #I = k_A := (Finset.mem_powersetCard.mp hmem).2
    rw [dite_eq_left_of_eq_true (eq_true hI)]
    exact h I hI

end ConditionNumber

end Papers.arxiv_2308_04331

end
