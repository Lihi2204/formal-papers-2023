module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Loskot, "A Pulse-Shape Binary
   Multiplex Modulation", arXiv:2301.01492 (v1), https://arxiv.org/abs/2301.01492. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2301_01492.PulseAndFourier
public import Papers.arxiv_2301_01492.RademacherAndDPSK

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
import Papers.arxiv_2301_01492.SequenceDesigns

/-!
# Vector-Matrix Fading Model, Cholesky Whitening, and ML Detection

Formalization of Section 5 of Pavel Loskot, "A Pulse-Shape Binary Multiplex Modulation"
(`arXiv:2301.01492v1`), establishing positive definiteness and the explicit lower-triangular
Cholesky factorization of the tridiagonal intersymbol interference (ISI) covariance matrix,
equivalence between the continuous-time matched-filter slow-fading channel and the vector-matrix
channel representation, Cholesky noise covariance and whitening, maximum-likelihood (ML) sequence
detection uniqueness, spectral efficiency comparisons against Nyquist signaling, a concrete 4-symbol
QPSK differentially encoded PSBM witness, and formal counterexamples documenting the statement
discrepancies across Section 4.

## Main declarations

- `Papers.«arxiv-2301.01492».isiMatrix`, `Papers.«arxiv-2301.01492».isiMatrix_isSymm`,
  `Papers.«arxiv-2301.01492».isiMatrix_quadForm_eq`,
  `Papers.«arxiv-2301.01492».isiMatrix_posDef`: symmetric tridiagonal ISI covariance matrix,
  telescoping sum-of-squares decomposition, and positive definiteness for all `N : ℕ`.
- `Papers.«arxiv-2301.01492».isiCholeskyFactor`,
  `Papers.«arxiv-2301.01492».isiMatrix_eq_cholesky`,
  `Papers.«arxiv-2301.01492».isiCholeskyFactor_isUnit_det`,
  `Papers.«arxiv-2301.01492».isiCholeskyFactor_transpose_isUnit_det`: explicit lower-triangular
  Cholesky factor `A₀` satisfying `A = A₀ * A₀ᵀ` with invertible determinant.
- `Papers.«arxiv-2301.01492».isiMatrixC`, `Papers.«arxiv-2301.01492».isiCholeskyFactorC`,
  `Papers.«arxiv-2301.01492».isiMatrixC_eq_cholesky`,
  `Papers.«arxiv-2301.01492».isiCholeskyFactorC_transpose_isUnit_det`,
  `Papers.«arxiv-2301.01492».isiCholeskyFactorC_transpose_mul_inv`,
  `Papers.«arxiv-2301.01492».isiCholeskyFactorC_transpose_inv_mul`: complex embedding of the
  ISI matrix and Cholesky whitening inverse identities.
- `Papers.«arxiv-2301.01492».fadingVectorModel_entry`,
  `Papers.«arxiv-2301.01492».whitenedSignal_eq`,
  `Papers.«arxiv-2301.01492».cholesky_noise_covariance`,
  `Papers.«arxiv-2301.01492».whitened_noise_covariance`,
  `Papers.«arxiv-2301.01492».mlDetectorObjective`,
  `Papers.«arxiv-2301.01492».mlDetectorObjective_nonneg`,
  `Papers.«arxiv-2301.01492».mlDetectorObjective_eq_zero_of_noiseless`,
  `Papers.«arxiv-2301.01492».mlDetectorObjective_unique_minimizer`: entrywise equivalence with
  `fadingPsbmSample`, noise-whitened vector model, Cholesky noise covariance and whitening
  covariance identities, and unique noiseless ML minimizer theorem.
- `Papers.«arxiv-2301.01492».spectralEfficiency_psbm_gt_nyquist`,
  `Papers.«arxiv-2301.01492».spectralEfficiency_psbm_ge_nyquist`: spectral efficiency bounds
  comparing PSBM (`2`) with Nyquist signaling (`2 / (1 + α)`).
- `Papers.«arxiv-2301.01492».psbm_intended_domain_inhabitation`: concrete 4-symbol QPSK
  differentially encoded PSBM transmission over a 4-tap complex slow-fading channel linking the
  continuous-time matched filter, matrix channel model, and unique ML detection.
- `Papers.«arxiv-2301.01492».erratum_lemma1_n5_sign_discrepancy`,
  `Papers.«arxiv-2301.01492».erratum_orthogonality_prob_discrepancy`,
  `Papers.«arxiv-2301.01492».erratum_alternating_pilot_sum_discrepancy`,
  `Papers.«arxiv-2301.01492».erratum_spreading_correlator_discrepancy`: formal counterexample
  witnesses for the four statement discrepancies in `arXiv:2301.01492v1`.

## Source correspondence

From `main3.tex` (`arXiv:2301.01492v1`):

- Section 5, unnumbered vector channel and Cholesky displays (lines 648–662): `isiMatrix`,
  `isiMatrix_isSymm`, `isiMatrix_quadForm_eq`, `isiMatrix_posDef`, `isiCholeskyFactor`,
  `isiMatrix_eq_cholesky`, `fadingVectorModel_entry`, `whitenedSignal_eq`,
  `cholesky_noise_covariance`, `whitened_noise_covariance`.
- Section 5, Eq. (38) (`main3.tex:663–669`): `mlDetectorObjective`,
  `mlDetectorObjective_nonneg`, `mlDetectorObjective_eq_zero_of_noiseless`,
  `mlDetectorObjective_unique_minimizer`.
- Section 5, spectral efficiency comparison (`main3.tex:675–677`):
  `spectralEfficiency_psbm_gt_nyquist`, `spectralEfficiency_psbm_ge_nyquist`.

## Source statement notes

1. **Section 4, Lemma 1 / Eq. (17) (`main3.tex:338–350`)**: At `n = 5`, the quarter-symbol overlap
   integral evaluates to `-8 / (105 * π) < 0`, whereas the unsigned formula
   `8 / (π * (n - 2) * n * (n + 2))` yields `+8 / (105 * π) > 0`
   (`erratum_lemma1_n5_sign_discrepancy`).
2. **Section 4.3, Eqs. (34)–(35) (`main3.tex:582–598`)**: In Eq. (34), for odd length
   `N = 3`, the exact Rademacher orthogonality probability is `0`, whereas
   `\binom{3}{\lfloor 3/2 \rfloor} 2^{-3} = 3 / 8`. In Eq. (35), for `N = 4` and `M = 1`, the
   central near-orthogonality probability is `3 / 8`, whereas summing `\binom{4}{n} 2^{-4}` over
   `-1 ≤ n ≤ 1` yields `5 / 16` (`erratum_orthogonality_prob_discrepancy`).
3. **Section 4.2, alternating pilot-data combining (`main3.tex:508–516`)**: Summing only the first
   `N = 2` pilot samples of the 5-symbol frame with `p = 1`, `h = 1`, and `d = [2, -4]` yields
   `0 ≠ 2 * 1 * 1` (while `d = [2, 4]` yields `4 ≠ 2 * 1 * 1`), whereas summing all `N + 1 = 3`
   pilot samples cancels all data symbols and recovers `3 * 1 * 1`
   (`erratum_alternating_pilot_sum_discrepancy`).
4. **Section 4.3, orthogonal spreading correlator (`main3.tex:562–572`)**: For length-2 Walsh codes
   `c₁ = [1, 1]` and `c₂ = [1, -1]`, both sequences have energy `2` and zero-lag inner product
   `0`, yet transmitting `(d₁, d₂) = (1, 2)` yields stream-1 correlator output `3` instead of
   `2 * 1` or `1` due to non-zero unit-shift cross-correlation
   (`erratum_spreading_correlator_discrepancy`).
-/

public section

namespace Papers.arxiv_2301_01492

open Real
open scoped Matrix

section RealISIMatrix

/-- Symmetric tridiagonal intersymbol interference covariance matrix of size `N × N` with `1`
on the main diagonal and `1 / 2` on the first super- and subdiagonals. -/
noncomputable def isiMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun (i j : Fin N) ↦
    if i = j then 1 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 / 2 else 0

/-- Definitional equation for `isiMatrix`. -/
theorem isiMatrix_def (N : ℕ) :
    isiMatrix N = Matrix.of fun (i j : Fin N) ↦
      if i = j then 1 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 / 2 else 0 := by
  rfl

/-- Entrywise evaluation of `isiMatrix N`. -/
@[simp, grind =]
theorem isiMatrix_apply (N : ℕ) (i j : Fin N) :
    isiMatrix N i j =
      if i = j then 1 else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 / 2 else 0 := by
  rfl

/-- Symmetry of the tridiagonal intersymbol interference matrix `isiMatrix N`. -/
theorem isiMatrix_isSymm (N : ℕ) : (isiMatrix N).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, isiMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hji : j ≠ i := Ne.symm hij
    by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
    · have hadj' : (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j := hadj.symm
      simp [hij, hji, hadj, hadj']
    · have hadj' : ¬((j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j) := fun h ↦ hadj h.symm
      simp [hij, hji, hadj, hadj']

private lemma isiMatrix_quadForm_succ (M : ℕ) (x : Fin (M + 1) → ℝ) :
    star x ⬝ᵥ (isiMatrix (M + 1) *ᵥ x) =
      (1 / 2 : ℝ) * x ⟨0, Nat.succ_pos M⟩ ^ 2 +
        (1 / 2 : ℝ) *
          (∑ k : Fin M, (x ⟨k, by omega⟩ + x ⟨k + 1, by omega⟩) ^ 2) +
        (1 / 2 : ℝ) * x ⟨M, Nat.lt_succ_self M⟩ ^ 2 := by
  induction M with
  | zero =>
    have h0 : (⟨0, Nat.succ_pos 0⟩ : Fin 1) = 0 := rfl
    rw [h0, Finset.univ_eq_empty, Finset.sum_empty]
    simp [dotProduct, Matrix.mulVec]
    ring
  | succ m ih =>
    let y : Fin (m + 1) → ℝ := fun i ↦ x i.castSucc
    have hih := ih y
    have hcast_eq : ∀ (a b : Fin (m + 1)),
        isiMatrix (m + 2) a.castSucc b.castSucc = isiMatrix (m + 1) a b := by
      intro a b
      simp only [isiMatrix_apply, Fin.castSucc_inj, Fin.val_castSucc]
    have hlast_diag : isiMatrix (m + 2) (Fin.last (m + 1)) (Fin.last (m + 1)) = 1 := by
      simp
    have hcast_last : ∀ a : Fin (m + 1),
        isiMatrix (m + 2) a.castSucc (Fin.last (m + 1)) =
          if a = Fin.last m then 1 / 2 else 0 := by
      intro a
      have hne : a.castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last a).ne
      rw [isiMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      have hdisj : ((a.castSucc : ℕ) + 1 = (Fin.last (m + 1) : ℕ) ∨
          (Fin.last (m + 1) : ℕ) + 1 = (a.castSucc : ℕ)) ↔ a = Fin.last m := by
        simp only [Fin.val_castSucc, Fin.val_last, Fin.ext_iff]
        omega
      by_cases ha : a = Fin.last m
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hdisj.mpr ha) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hdisj.mp h) ha),
          ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
    have hlast_cast : ∀ b : Fin (m + 1),
        isiMatrix (m + 2) (Fin.last (m + 1)) b.castSucc =
          if b = Fin.last m then 1 / 2 else 0 := by
      intro b
      have hsym := congrArg (fun M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ ↦
        M (Fin.last (m + 1)) b.castSucc) (isiMatrix_isSymm (m + 2)).eq
      simpa only [Matrix.transpose_apply] using hsym.symm.trans (hcast_last b)
    have hlhs :
        star x ⬝ᵥ (isiMatrix (m + 2) *ᵥ x) =
          star y ⬝ᵥ (isiMatrix (m + 1) *ᵥ y) +
            x (Fin.last m).castSucc * x (Fin.last (m + 1)) +
            x (Fin.last (m + 1)) ^ 2 := by
      have hexpand :
          star x ⬝ᵥ (isiMatrix (m + 2) *ᵥ x) =
            (∑ i : Fin (m + 1), x i.castSucc *
              ((∑ j : Fin (m + 1), isiMatrix (m + 2) i.castSucc j.castSucc * x j.castSucc) +
                isiMatrix (m + 2) i.castSucc (Fin.last (m + 1)) * x (Fin.last (m + 1)))) +
            x (Fin.last (m + 1)) *
              ((∑ j : Fin (m + 1),
                  isiMatrix (m + 2) (Fin.last (m + 1)) j.castSucc * x j.castSucc) +
                isiMatrix (m + 2) (Fin.last (m + 1)) (Fin.last (m + 1)) *
                  x (Fin.last (m + 1))) := by
        simp only [dotProduct, Matrix.mulVec, star_trivial]
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fin.sum_univ_castSucc]
        · rw [Fin.sum_univ_castSucc]
      have hsub :
          (∑ i : Fin (m + 1), x i.castSucc *
            ((∑ j : Fin (m + 1), isiMatrix (m + 2) i.castSucc j.castSucc * x j.castSucc) +
              isiMatrix (m + 2) i.castSucc (Fin.last (m + 1)) * x (Fin.last (m + 1)))) =
            star y ⬝ᵥ (isiMatrix (m + 1) *ᵥ y) +
              (1 / 2 : ℝ) * x (Fin.last m).castSucc * x (Fin.last (m + 1)) := by
        have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
            x i.castSucc *
              ((∑ j : Fin (m + 1), isiMatrix (m + 2) i.castSucc j.castSucc * x j.castSucc) +
                isiMatrix (m + 2) i.castSucc (Fin.last (m + 1)) * x (Fin.last (m + 1))) =
              y i * (∑ j : Fin (m + 1), isiMatrix (m + 1) i j * y j) +
                (if i = Fin.last m then
                  (1 / 2 : ℝ) * x (Fin.last m).castSucc * x (Fin.last (m + 1)) else 0) := by
          intro i _
          simp_rw [hcast_eq i]
          rw [hcast_last i]
          by_cases hi : i = Fin.last m
          · subst hi
            simp [y]
            ring
          · simp [hi, y]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        simp [dotProduct, Matrix.mulVec, star_trivial]
      have hlast_row :
          x (Fin.last (m + 1)) *
            ((∑ j : Fin (m + 1),
                isiMatrix (m + 2) (Fin.last (m + 1)) j.castSucc * x j.castSucc) +
              isiMatrix (m + 2) (Fin.last (m + 1)) (Fin.last (m + 1)) *
                x (Fin.last (m + 1))) =
            (1 / 2 : ℝ) * x (Fin.last m).castSucc * x (Fin.last (m + 1)) +
              x (Fin.last (m + 1)) ^ 2 := by
        have hrow_sum :
            (∑ j : Fin (m + 1),
                isiMatrix (m + 2) (Fin.last (m + 1)) j.castSucc * x j.castSucc) =
              (1 / 2 : ℝ) * x (Fin.last m).castSucc := by
          have ht : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))),
              isiMatrix (m + 2) (Fin.last (m + 1)) j.castSucc * x j.castSucc =
                if j = Fin.last m then (1 / 2 : ℝ) * x (Fin.last m).castSucc else 0 := by
            intro j _
            rw [hlast_cast j]
            by_cases hj : j = Fin.last m
            · subst hj
              simp
            · simp [hj]
          rw [Finset.sum_congr rfl ht]
          simp
        rw [hrow_sum, hlast_diag]
        ring
      rw [hexpand, hsub, hlast_row]
      ring
    have hrhs_sum :
        (∑ k : Fin (m + 1), (x ⟨k, by omega⟩ + x ⟨k + 1, by omega⟩) ^ 2) =
          (∑ k : Fin m, (y ⟨k, by omega⟩ + y ⟨k + 1, by omega⟩) ^ 2) +
            (x (Fin.last m).castSucc + x (Fin.last (m + 1))) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      have hcongr :
          (∑ k : Fin m, (x ⟨k.castSucc, by omega⟩ + x ⟨k.castSucc + 1, by omega⟩) ^ 2) =
            ∑ k : Fin m, (y ⟨k, by omega⟩ + y ⟨k + 1, by omega⟩) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h1 : (⟨k.castSucc, by omega⟩ : Fin (m + 2)) =
            (⟨k, by omega⟩ : Fin (m + 1)).castSucc := by
          ext; rfl
        have h2 : (⟨k.castSucc + 1, by omega⟩ : Fin (m + 2)) =
            (⟨k + 1, by omega⟩ : Fin (m + 1)).castSucc := by
          ext; rfl
        rw [h1, h2]
      have hm1 : (⟨Fin.last m, by omega⟩ : Fin (m + 2)) = (Fin.last m).castSucc := by
        ext; simp
      have hm2 : (⟨Fin.last m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := by
        ext; simp
      rw [hcongr, hm1, hm2]
    have h0_eq : x ⟨0, Nat.succ_pos (m + 1)⟩ = y ⟨0, Nat.succ_pos m⟩ := by
      have h0 : (⟨0, Nat.succ_pos (m + 1)⟩ : Fin (m + 2)) =
          (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)).castSucc := by
        ext; rfl
      rw [h0]
    have hlast_y : y ⟨m, Nat.lt_succ_self m⟩ = x (Fin.last m).castSucc := by
      have hm : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := by
        ext; simp
      rw [hm]
    have hlast_x : (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)) = Fin.last (m + 1) := by
      ext; simp
    rw [hlhs, hih, h0_eq, hrhs_sum, hlast_y, hlast_x]
    ring

/-- Sum-of-squares decomposition of the quadratic form associated with `isiMatrix N` for
`1 ≤ N`. -/
theorem isiMatrix_quadForm_eq (N : ℕ) (hN : 1 ≤ N) (x : Fin N → ℝ) :
    star x ⬝ᵥ (isiMatrix N *ᵥ x) =
      (1 / 2 : ℝ) * x ⟨0, hN⟩ ^ 2 +
        (1 / 2 : ℝ) *
          (∑ k : Fin (N - 1), (x ⟨k, by omega⟩ + x ⟨k + 1, by omega⟩) ^ 2) +
        (1 / 2 : ℝ) * x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ^ 2 := by
  rcases N with _ | M
  · omega
  · simp only [Nat.add_sub_cancel]
    have h0 : (⟨0, hN⟩ : Fin (M + 1)) = ⟨0, Nat.succ_pos M⟩ := by ext; rfl
    have hlast : (⟨M, Nat.sub_lt hN Nat.one_pos⟩ : Fin (M + 1)) =
        ⟨M, Nat.lt_succ_self M⟩ := by
      ext; rfl
    rw [h0, hlast, isiMatrix_quadForm_succ M x]
    rfl

/-- Positive definiteness of the tridiagonal intersymbol interference matrix `isiMatrix N` for
every `N : ℕ`. -/
theorem isiMatrix_posDef (N : ℕ) : (isiMatrix N).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isiMatrix_isSymm N) fun x hx ↦ ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact absurd (Subsingleton.elim x 0) hx
  · rw [isiMatrix_quadForm_eq N hN x]
    set S := ∑ k : Fin (N - 1), (x ⟨k, by omega⟩ + x ⟨k + 1, by omega⟩) ^ 2
    have h1 : 0 ≤ (1 / 2 : ℝ) * x ⟨0, hN⟩ ^ 2 := by positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * S :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    have h3 : 0 ≤ (1 / 2 : ℝ) * x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ^ 2 := by positivity
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * x ⟨0, hN⟩ ^ 2 + (1 / 2 : ℝ) * S +
        (1 / 2 : ℝ) * x ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ^ 2 := by
      linarith
    refine lt_of_le_of_ne hnonneg fun hzero ↦ hx ?_
    have h1z : (1 / 2 : ℝ) * x ⟨0, hN⟩ ^ 2 = 0 := by linarith
    have h2z : (1 / 2 : ℝ) * S = 0 := by linarith
    have hx0 : x ⟨0, hN⟩ = 0 := by nlinarith
    have hSz : S = 0 := by linarith
    have hadj : ∀ k : Fin (N - 1), (x ⟨k, by omega⟩ + x ⟨k + 1, by omega⟩) ^ 2 = 0 :=
      fun k ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hSz k (Finset.mem_univ k)
    have hall : ∀ i : ℕ, ∀ hi : i < N, x ⟨i, hi⟩ = 0 := by
      intro i
      induction i with
      | zero =>
        intro hi
        exact hx0
      | succ k ihk =>
        intro hi
        have hsq := hadj ⟨k, by omega⟩
        have hsum : x ⟨k, by omega⟩ + x ⟨k + 1, hi⟩ = 0 := sq_eq_zero_iff.mp hsq
        have hprev := ihk (by omega)
        linarith
    funext i
    exact hall i.1 i.2

/-- Explicit lower-triangular Cholesky factor of `isiMatrix N`. -/
noncomputable def isiCholeskyFactor (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun (i j : Fin N) ↦
    if i = j then Real.sqrt (((i : ℝ) + 2) / (2 * ((i : ℝ) + 1)))
    else if (i : ℕ) = (j : ℕ) + 1 then Real.sqrt (((j : ℝ) + 1) / (2 * ((j : ℝ) + 2)))
    else 0

/-- Definitional equation for `isiCholeskyFactor`. -/
theorem isiCholeskyFactor_def (N : ℕ) :
    isiCholeskyFactor N = Matrix.of fun (i j : Fin N) ↦
      if i = j then Real.sqrt (((i : ℝ) + 2) / (2 * ((i : ℝ) + 1)))
      else if (i : ℕ) = (j : ℕ) + 1 then Real.sqrt (((j : ℝ) + 1) / (2 * ((j : ℝ) + 2)))
      else 0 := by
  rfl

/-- Entrywise evaluation of `isiCholeskyFactor N`. -/
@[simp, grind =]
theorem isiCholeskyFactor_apply (N : ℕ) (i j : Fin N) :
    isiCholeskyFactor N i j =
      if i = j then Real.sqrt (((i : ℝ) + 2) / (2 * ((i : ℝ) + 1)))
      else if (i : ℕ) = (j : ℕ) + 1 then Real.sqrt (((j : ℝ) + 1) / (2 * ((j : ℝ) + 2)))
      else 0 := by
  rfl

private lemma sqrt_diag_mul_self (m : ℕ) :
    Real.sqrt (((m : ℝ) + 2) / (2 * ((m : ℝ) + 1))) *
      Real.sqrt (((m : ℝ) + 2) / (2 * ((m : ℝ) + 1))) =
      ((m : ℝ) + 2) / (2 * ((m : ℝ) + 1)) :=
  Real.mul_self_sqrt (by positivity)

private lemma sqrt_subdiag_mul_self (m : ℕ) :
    Real.sqrt (((m : ℝ) + 1) / (2 * ((m : ℝ) + 2))) *
      Real.sqrt (((m : ℝ) + 1) / (2 * ((m : ℝ) + 2))) =
      ((m : ℝ) + 1) / (2 * ((m : ℝ) + 2)) :=
  Real.mul_self_sqrt (by positivity)

private lemma sqrt_subdiag_mul_diag (m : ℕ) :
    Real.sqrt (((m : ℝ) + 1) / (2 * ((m : ℝ) + 2))) *
      Real.sqrt (((m : ℝ) + 2) / (2 * ((m : ℝ) + 1))) =
      1 / 2 := by
  rw [← Real.sqrt_mul (by positivity)]
  have hprod :
      (((m : ℝ) + 1) / (2 * ((m : ℝ) + 2))) * (((m : ℝ) + 2) / (2 * ((m : ℝ) + 1))) =
        (1 / 2 : ℝ) ^ 2 := by
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp
  rw [hprod, Real.sqrt_sq (by norm_num)]

private lemma isiCholeskyFactor_mul_transpose_diag (N : ℕ) (i : Fin N) :
    (isiCholeskyFactor N * (isiCholeskyFactor N)ᵀ) i i = 1 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · rw [Finset.sum_eq_single i]
    · simp [hi0]
    · intro k _ hki
      have hne : (i : ℕ) ≠ (k : ℕ) + 1 := by omega
      rw [isiCholeskyFactor_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hki.symm),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (i : ℕ) = m + 1 := ⟨(i : ℕ) - 1, by omega⟩
    let iPrev : Fin N := ⟨m, by omega⟩
    have hne_prev : iPrev ≠ i := by
      intro h
      have : (iPrev : ℕ) = (i : ℕ) := congrArg Fin.val h
      dsimp [iPrev] at this
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hiPrev_mem : iPrev ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hne_prev, Finset.mem_univ iPrev⟩
    rw [← Finset.add_sum_erase _ _ hiPrev_mem]
    have hrest :
        (∑ k ∈ (Finset.univ.erase i).erase iPrev,
          isiCholeskyFactor N i k * isiCholeskyFactor N i k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      have hki : i ≠ k := hk.2.1.symm
      have hkp : (i : ℕ) ≠ (k : ℕ) + 1 := by
        intro h
        apply hk.1
        ext
        dsimp [iPrev]
        omega
      rw [isiCholeskyFactor_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hki),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hkp), zero_mul]
    have hterm1 : isiCholeskyFactor N i i * isiCholeskyFactor N i i =
        ((m : ℝ) + 3) / (2 * ((m : ℝ) + 2)) := by
      rw [isiCholeskyFactor_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hm]
      push_cast
      have hsq := sqrt_diag_mul_self (m + 1)
      push_cast at hsq
      convert hsq using 2 <;> ring
    have hterm2 : isiCholeskyFactor N i iPrev * isiCholeskyFactor N i iPrev =
        ((m : ℝ) + 1) / (2 * ((m : ℝ) + 2)) := by
      have hsub : (i : ℕ) = (iPrev : ℕ) + 1 := by simp [iPrev, hm]
      rw [isiCholeskyFactor_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_prev.symm),
        ite_eq_left_iff.mpr (fun h ↦ absurd hsub h)]
      simpa [iPrev] using sqrt_subdiag_mul_self m
    rw [hrest, add_zero, hterm1, hterm2]
    have hden : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

private lemma isiCholeskyFactor_mul_transpose_subdiag (N : ℕ) (i j : Fin N)
    (hij : (i : ℕ) = (j : ℕ) + 1) :
    (isiCholeskyFactor N * (isiCholeskyFactor N)ᵀ) i j = 1 / 2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have hne : i ≠ j := by
    intro h
    have : (i : ℕ) = (j : ℕ) := congrArg Fin.val h
    omega
  rw [Finset.sum_eq_single j]
  · rw [isiCholeskyFactor_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_left_iff.mpr (fun h ↦ absurd hij h), isiCholeskyFactor_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact sqrt_subdiag_mul_diag (j : ℕ)
  · intro k _ hkj
    by_cases hki : i = k
    · subst hki
      have h1 : j ≠ i := hkj.symm
      have h2 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
      rw [isiCholeskyFactor_apply N j i, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_zero]
    · have hsub : (i : ℕ) ≠ (k : ℕ) + 1 := by
        intro h
        apply hkj
        ext
        omega
      rw [isiCholeskyFactor_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hki),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hsub), zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Exact Cholesky factorization `isiMatrix N = isiCholeskyFactor N * (isiCholeskyFactor N)ᵀ`. -/
theorem isiMatrix_eq_cholesky (N : ℕ) :
    isiMatrix N = isiCholeskyFactor N * (isiCholeskyFactor N)ᵀ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [isiMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      isiCholeskyFactor_mul_transpose_diag]
  · by_cases hsub : (i : ℕ) = (j : ℕ) + 1
    · have hadj : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := Or.inr hsub.symm
      rw [isiMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
        ite_eq_left_iff.mpr (fun h ↦ absurd hadj h),
        isiCholeskyFactor_mul_transpose_subdiag N i j hsub]
    · by_cases hsup : (j : ℕ) = (i : ℕ) + 1
      · have hadj : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := Or.inl hsup.symm
        rw [isiMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
          ite_eq_left_iff.mpr (fun h ↦ absurd hadj h)]
        have hsym : (isiCholeskyFactor N * (isiCholeskyFactor N)ᵀ) i j =
            (isiCholeskyFactor N * (isiCholeskyFactor N)ᵀ) j i := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
        rw [hsym, isiCholeskyFactor_mul_transpose_subdiag N j i hsup]
      · have hnadj : ¬((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := by omega
        rw [isiMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnadj)]
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hik : isiCholeskyFactor N i k = 0
        · rw [hik, zero_mul]
        · have hik_cond : i = k ∨ (i : ℕ) = (k : ℕ) + 1 := by
            by_contra hcon
            push Not at hcon
            apply hik
            rw [isiCholeskyFactor_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hcon.1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hcon.2)]
          have hjk : isiCholeskyFactor N j k = 0 := by
            have h1 : j ≠ k := by
              rintro rfl
              rcases hik_cond with rfl | h
              · exact hij rfl
              · exact hsub h
            have h2 : (j : ℕ) ≠ (k : ℕ) + 1 := by
              intro h
              rcases hik_cond with rfl | h'
              · exact hsup h
              · apply hij
                ext
                omega
            rw [isiCholeskyFactor_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
          rw [hjk, mul_zero]

private lemma isiCholeskyFactor_isLowerTriangular (N : ℕ) :
    (isiCholeskyFactor N).IsLowerTriangular := by
  intro i j hij
  have hne : i ≠ j := ne_of_lt hij
  have hnot : (i : ℕ) ≠ (j : ℕ) + 1 := by
    have hlt : (i : ℕ) < (j : ℕ) := hij
    omega
  rw [isiCholeskyFactor_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]

/-- Invertibility of the determinant of `isiCholeskyFactor N`. -/
theorem isiCholeskyFactor_isUnit_det (N : ℕ) : IsUnit (isiCholeskyFactor N).det := by
  rw [Matrix.det_of_isLowerTriangular (isiCholeskyFactor N) (isiCholeskyFactor_isLowerTriangular N)]
  refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
  rw [isiCholeskyFactor_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  exact (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Invertibility of the determinant of `(isiCholeskyFactor N)ᵀ`. -/
theorem isiCholeskyFactor_transpose_isUnit_det (N : ℕ) : IsUnit ((isiCholeskyFactor N)ᵀ).det :=
  Matrix.isUnit_det_transpose _ (isiCholeskyFactor_isUnit_det N)

end RealISIMatrix

section ComplexChannelAndML

/-- Complex embedding of the `N × N` tridiagonal ISI matrix. -/
noncomputable def isiMatrixC (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (isiMatrix N).map Complex.ofReal

/-- Definitional equation for `isiMatrixC`. -/
theorem isiMatrixC_def (N : ℕ) :
    isiMatrixC N = (isiMatrix N).map Complex.ofReal := by
  rfl

/-- Entrywise evaluation of `isiMatrixC N`. -/
@[simp, grind =]
theorem isiMatrixC_apply (N : ℕ) (i j : Fin N) :
    isiMatrixC N i j = (isiMatrix N i j : ℂ) := by
  rfl

/-- Complex embedding of the lower-triangular Cholesky factor `isiCholeskyFactor N`. -/
noncomputable def isiCholeskyFactorC (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (isiCholeskyFactor N).map Complex.ofReal

/-- Definitional equation for `isiCholeskyFactorC`. -/
theorem isiCholeskyFactorC_def (N : ℕ) :
    isiCholeskyFactorC N = (isiCholeskyFactor N).map Complex.ofReal := by
  rfl

/-- Entrywise evaluation of `isiCholeskyFactorC N`. -/
@[simp, grind =]
theorem isiCholeskyFactorC_apply (N : ℕ) (i j : Fin N) :
    isiCholeskyFactorC N i j = (isiCholeskyFactor N i j : ℂ) := by
  rfl

/-- Complex Cholesky factorization
`isiMatrixC N = isiCholeskyFactorC N * (isiCholeskyFactorC N)ᵀ`. -/
theorem isiMatrixC_eq_cholesky (N : ℕ) :
    isiMatrixC N = isiCholeskyFactorC N * (isiCholeskyFactorC N)ᵀ := by
  ext i j
  have hreal := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i j) (isiMatrix_eq_cholesky N)
  simp only [isiMatrixC_apply, Matrix.mul_apply, Matrix.transpose_apply, isiCholeskyFactorC_apply]
    at hreal ⊢
  rw [hreal]
  push_cast
  rfl

/-- Invertibility of the determinant of `(isiCholeskyFactorC N)ᵀ`. -/
theorem isiCholeskyFactorC_transpose_isUnit_det (N : ℕ) :
    IsUnit ((isiCholeskyFactorC N)ᵀ).det := by
  have hupper : ((isiCholeskyFactorC N)ᵀ).IsUpperTriangular := by
    intro i j hij
    simp only [Matrix.transpose_apply, isiCholeskyFactorC_apply]
    have h0 : isiCholeskyFactor N j i = 0 := isiCholeskyFactor_isLowerTriangular N hij
    rw [h0, Complex.ofReal_zero]
  rw [Matrix.det_of_isUpperTriangular hupper]
  refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
  simp only [Matrix.transpose_apply, isiCholeskyFactorC_apply, isiCholeskyFactor_apply, ↓reduceIte,
    Complex.ofReal_ne_zero]
  exact (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Right inverse identity `(isiCholeskyFactorC N)ᵀ * ((isiCholeskyFactorC N)ᵀ)⁻¹ = 1`. -/
@[simp]
theorem isiCholeskyFactorC_transpose_mul_inv (N : ℕ) :
    (isiCholeskyFactorC N)ᵀ * ((isiCholeskyFactorC N)ᵀ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isiCholeskyFactorC_transpose_isUnit_det N)

/-- Left inverse identity `((isiCholeskyFactorC N)ᵀ)⁻¹ * (isiCholeskyFactorC N)ᵀ = 1`. -/
@[simp]
theorem isiCholeskyFactorC_transpose_inv_mul (N : ℕ) :
    ((isiCholeskyFactorC N)ᵀ)⁻¹ * (isiCholeskyFactorC N)ᵀ = 1 :=
  Matrix.nonsing_inv_mul _ (isiCholeskyFactorC_transpose_isUnit_det N)

private lemma isiMatrixC_entry_split (N : ℕ) (i j : Fin N) :
    isiMatrixC N i j =
      (if i = j then (1 : ℂ) else 0) +
      (if (i : ℕ) + 1 = j then (1 / 2 : ℂ) else 0) +
      (if (j : ℕ) + 1 = i then (1 / 2 : ℂ) else 0) := by
  rw [isiMatrixC_apply, isiMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · have hnot1 : (i : ℕ) + 1 = (j : ℕ) → ¬((j : ℕ) + 1 = (i : ℕ)) := fun h1 h2 ↦ by omega
    by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
    · have h2 := hnot1 h1
      simp [hij, h1, h2]
    · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
      · simp [hij, h1, h2]
      · simp [hij, h1, h2]

/-- Entrywise equivalence between the complex vector-matrix slow-fading PSBM channel model and
the discrete sample operator `fadingPsbmSample`. -/
theorem fadingVectorModel_entry (N : ℕ) (s h w : Fin N → ℂ) (j : Fin N) :
    let sExt : ℤ → ℂ := fun k ↦ if hk : 0 ≤ k ∧ k < N then s ⟨k.toNat, by omega⟩ else 0
    let nVec : Fin N → ℂ := Matrix.vecMul w (isiCholeskyFactorC N)ᵀ
    (Matrix.vecMul s (isiMatrixC N * Matrix.diagonal h) + nVec) j =
      fadingPsbmSample (h j) sExt
        (fun k ↦ if hk : 0 ≤ k ∧ k < N then nVec ⟨k.toNat, by omega⟩ else 0) j := by
  intro sExt nVec
  have hnoise :
      (if hk : 0 ≤ (j : ℤ) ∧ (j : ℤ) < N then nVec ⟨(j : ℤ).toNat, by omega⟩ else 0) =
        nVec j := by
    have hcond : 0 ≤ (j : ℤ) ∧ (j : ℤ) < N := ⟨Int.natCast_nonneg j.1, Int.ofNat_lt.mpr j.2⟩
    split_ifs
    congr 1
  have hdiag :
      (∑ i : Fin N, s i * (isiMatrixC N * Matrix.diagonal h) i j) =
        h j * ∑ i : Fin N, isiMatrixC N i j * s i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.diagonal_apply_eq]
      ring
    · intro k _ hkj
      rw [Matrix.diagonal_apply_ne _ hkj, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hsum_split :
      (∑ i : Fin N, isiMatrixC N i j * s i) =
        (1 / 2 : ℂ) * sExt ((j : ℤ) - 1) + sExt (j : ℤ) + (1 / 2 : ℂ) * sExt ((j : ℤ) + 1) := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        isiMatrixC N i j * s i =
          (if i = j then s j else 0) +
          (if (i : ℕ) + 1 = j then (1 / 2 : ℂ) * s i else 0) +
          (if (j : ℕ) + 1 = i then (1 / 2 : ℂ) * s i else 0) := by
      intro i _
      rw [isiMatrixC_entry_split N i j, add_mul, add_mul]
      simp only [ite_mul, one_mul, zero_mul]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hmid : (∑ i : Fin N, if i = j then s j else 0) = sExt (j : ℤ) := by
      have hcond : 0 ≤ (j : ℤ) ∧ (j : ℤ) < N := ⟨Int.natCast_nonneg j.1, Int.ofNat_lt.mpr j.2⟩
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sExt]
      split_ifs
      congr 1
    have hleft :
        (∑ i : Fin N, if (i : ℕ) + 1 = j then (1 / 2 : ℂ) * s i else 0) =
          (1 / 2 : ℂ) * sExt ((j : ℤ) - 1) := by
      rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
      · have hzero : ∀ i : Fin N,
            (if (i : ℕ) + 1 = (j : ℕ) then (1 / 2 : ℂ) * s i else 0) = 0 := by
          intro i
          rw [hj0, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero i.1))]
        have hneg : ¬(0 ≤ (j : ℤ) - 1 ∧ (j : ℤ) - 1 < N) := by omega
        rw [Finset.sum_congr rfl (fun i _ ↦ hzero i), Finset.sum_const_zero]
        simp only [sExt]
        split_ifs
        ring
      · let jPrev : Fin N := ⟨(j : ℕ) - 1, by omega⟩
        have heq : ∀ i : Fin N, ((i : ℕ) + 1 = (j : ℕ)) ↔ i = jPrev := by
          intro i
          simp only [Fin.ext_iff, jPrev]
          omega
        have hcond : 0 ≤ (j : ℤ) - 1 ∧ (j : ℤ) - 1 < N := by omega
        simp_rw [heq]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, sExt]
        split_ifs
        congr 2
        ext
        simp only [jPrev]
        omega
    have hright :
        (∑ i : Fin N, if (j : ℕ) + 1 = i then (1 / 2 : ℂ) * s i else 0) =
          (1 / 2 : ℂ) * sExt ((j : ℤ) + 1) := by
      by_cases hjtop : (j : ℕ) + 1 < N
      · let jNext : Fin N := ⟨(j : ℕ) + 1, hjtop⟩
        have heq : ∀ i : Fin N, ((j : ℕ) + 1 = (i : ℕ)) ↔ i = jNext := by
          intro i
          simp only [Fin.ext_iff, jNext]
          omega
        have hcond : 0 ≤ (j : ℤ) + 1 ∧ (j : ℤ) + 1 < N := by omega
        simp_rw [heq]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, sExt]
        split_ifs
        congr 2
      · have hzero : ∀ i : Fin N,
            (if (j : ℕ) + 1 = (i : ℕ) then (1 / 2 : ℂ) * s i else 0) = 0 := by
          intro i
          have hne : (j : ℕ) + 1 ≠ (i : ℕ) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        have hout : ¬(0 ≤ (j : ℤ) + 1 ∧ (j : ℤ) + 1 < N) := by omega
        rw [Finset.sum_congr rfl (fun i _ ↦ hzero i), Finset.sum_const_zero]
        simp only [sExt]
        split_ifs
        ring
    rw [hmid, hleft, hright]
    ring
  have hvec_entry :
      (Matrix.vecMul s (isiMatrixC N * Matrix.diagonal h) + nVec) j =
        (∑ i : Fin N, s i * (isiMatrixC N * Matrix.diagonal h) i j) + nVec j := by
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct]
  rw [hvec_entry, hdiag, hsum_split, fadingPsbmSample_apply, psbmNoiselessSample_apply, hnoise]

/-- Noise-whitening transformation of the received vector `r` by `((isiCholeskyFactorC N)ᵀ)⁻¹`. -/
theorem whitenedSignal_eq (N : ℕ) (r s h w : Fin N → ℂ)
    (hr : r = Matrix.vecMul s (isiMatrixC N * Matrix.diagonal h) +
      Matrix.vecMul w (isiCholeskyFactorC N)ᵀ) :
    Matrix.vecMul r ((isiCholeskyFactorC N)ᵀ)⁻¹ =
      Matrix.vecMul s (isiMatrixC N * Matrix.diagonal h * ((isiCholeskyFactorC N)ᵀ)⁻¹) + w := by
  rw [hr, Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
    isiCholeskyFactorC_transpose_mul_inv, Matrix.vecMul_one]

/-- Covariance identity `𝔼[n nᴴ] = σ_w² A` for correlated noise `n = u · A₀ᵀ` driven by
uncorrelated complex noise `u` with per-component variance `σ_w²`. -/
theorem cholesky_noise_covariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (N : ℕ) (u : Fin N → Ω → ℂ) (σw : ℝ)
    (hu_int : ∀ k l : Fin N, MeasureTheory.Integrable (fun ω ↦ u k ω * star (u l ω)) μ)
    (hu_orth : ∀ k l : Fin N, (∫ ω, u k ω * star (u l ω) ∂μ) =
      if k = l then ((σw ^ 2 : ℝ) : ℂ) else 0)
    (i j : Fin N) :
    let n : Ω → Fin N → ℂ :=
      fun ω ↦ Matrix.vecMul (fun k ↦ u k ω) (isiCholeskyFactorC N)ᵀ
    (∫ ω, n ω i * star (n ω j) ∂μ) = isiMatrixC N i j * ((σw ^ 2 : ℝ) : ℂ) := by
  intro n
  let L := isiCholeskyFactorC N
  have hstar_L : ∀ a b : Fin N, star (L a b) = L a b := by
    intro a b
    simp only [L, isiCholeskyFactorC_apply, Complex.star_def, Complex.conj_ofReal]
  have hexpand :
      (fun ω ↦ n ω i * star (n ω j)) =
        fun ω ↦ ∑ k : Fin N, ∑ l : Fin N, (L i k * L j l) * (u k ω * star (u l ω)) := by
    ext ω
    have hni : n ω i = ∑ k : Fin N, u k ω * L i k := by
      simp only [n, L, Matrix.vecMul, dotProduct, Matrix.transpose_apply]
    have hnj : star (n ω j) = ∑ l : Fin N, star (u l ω) * L j l := by
      have hnj0 : n ω j = ∑ l : Fin N, u l ω * L j l := by
        simp only [n, L, Matrix.vecMul, dotProduct, Matrix.transpose_apply]
      rw [hnj0, star_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [star_mul', hstar_L j l]
    rw [hni, hnj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hexpand, MeasureTheory.integral_finsetSum]
  · have hinner :
        (∑ k : Fin N, ∫ ω, ∑ l : Fin N, (L i k * L j l) * (u k ω * star (u l ω)) ∂μ) =
          ∑ k : Fin N, (L i k * L j k) * ((σw ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum]
      · have hterm :
            (∑ l : Fin N, ∫ ω, (L i k * L j l) * (u k ω * star (u l ω)) ∂μ) =
              ∑ l : Fin N,
                (L i k * L j l) * (if k = l then ((σw ^ 2 : ℝ) : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [MeasureTheory.integral_const_mul, hu_orth k l]
        rw [hterm, Finset.sum_eq_single k]
        · simp
        · intro l _ hlk
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hlk), mul_zero]
        · intro hk
          exact absurd (Finset.mem_univ k) hk
      · intro l _
        exact (hu_int k l).const_mul _
    rw [hinner, ← Finset.sum_mul]
    congr 1
    have hchol := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) (isiMatrixC_eq_cholesky N)
    simpa only [L, Matrix.mul_apply, Matrix.transpose_apply] using hchol.symm
  · intro k _
    exact MeasureTheory.integrable_finsetSum _ fun l _ ↦ (hu_int k l).const_mul _

/-- Noise whitening identity showing that `wWhite = n · (A₀ᵀ)⁻¹` recovers the uncorrelated noise
vector `u` and has diagonal covariance `𝔼[wWhite wWhiteᴴ] = σ_w² I_N`. -/
theorem whitened_noise_covariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (N : ℕ) (u : Fin N → Ω → ℂ) (σw : ℝ)
    (hu_orth : ∀ k l : Fin N, (∫ ω, u k ω * star (u l ω) ∂μ) =
      if k = l then ((σw ^ 2 : ℝ) : ℂ) else 0)
    (i j : Fin N) :
    let n : Ω → Fin N → ℂ :=
      fun ω ↦ Matrix.vecMul (fun k ↦ u k ω) (isiCholeskyFactorC N)ᵀ
    let wWhite : Ω → Fin N → ℂ :=
      fun ω ↦ Matrix.vecMul (n ω) ((isiCholeskyFactorC N)ᵀ)⁻¹
    (∀ ω, wWhite ω = fun k ↦ u k ω) ∧
    (∫ ω, wWhite ω i * star (wWhite ω j) ∂μ) =
      if i = j then ((σw ^ 2 : ℝ) : ℂ) else 0 := by
  intro n wWhite
  have hw : ∀ ω, wWhite ω = fun k ↦ u k ω := by
    intro ω
    simp only [wWhite, n, Matrix.vecMul_vecMul, isiCholeskyFactorC_transpose_mul_inv,
      Matrix.vecMul_one]
  refine ⟨hw, ?_⟩
  simp_rw [hw]
  exact hu_orth i j

/-- Maximum-likelihood (ML) sequence detection objective after Cholesky noise whitening. -/
noncomputable def mlDetectorObjective (N : ℕ) (r sHat hHat : Fin N → ℂ) : ℝ :=
  ∑ j : Fin N,
    ‖Matrix.vecMul r ((isiCholeskyFactorC N)ᵀ)⁻¹ j -
      Matrix.vecMul sHat (isiMatrixC N * Matrix.diagonal hHat * ((isiCholeskyFactorC N)ᵀ)⁻¹) j‖ ^ 2

/-- Definitional equation for `mlDetectorObjective`. -/
theorem mlDetectorObjective_def (N : ℕ) (r sHat hHat : Fin N → ℂ) :
    mlDetectorObjective N r sHat hHat =
      ∑ j : Fin N,
        ‖Matrix.vecMul r ((isiCholeskyFactorC N)ᵀ)⁻¹ j -
          Matrix.vecMul sHat
            (isiMatrixC N * Matrix.diagonal hHat * ((isiCholeskyFactorC N)ᵀ)⁻¹) j‖ ^ 2 := by
  rfl

/-- Unfolding equation for `mlDetectorObjective`. -/
@[simp, grind =]
theorem mlDetectorObjective_apply (N : ℕ) (r sHat hHat : Fin N → ℂ) :
    mlDetectorObjective N r sHat hHat =
      ∑ j : Fin N,
        ‖Matrix.vecMul r ((isiCholeskyFactorC N)ᵀ)⁻¹ j -
          Matrix.vecMul sHat
            (isiMatrixC N * Matrix.diagonal hHat * ((isiCholeskyFactorC N)ᵀ)⁻¹) j‖ ^ 2 := by
  rfl

/-- Nonnegativity of the ML detector objective. -/
theorem mlDetectorObjective_nonneg (N : ℕ) (r sHat hHat : Fin N → ℂ) :
    0 ≤ mlDetectorObjective N r sHat hHat :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Exact vanishing of the ML detector objective at the true transmitted vector `s` in the
noiseless regime with exact channel state information `h`. -/
theorem mlDetectorObjective_eq_zero_of_noiseless (N : ℕ) (s h : Fin N → ℂ) :
    mlDetectorObjective N (Matrix.vecMul s (isiMatrixC N * Matrix.diagonal h)) s h = 0 := by
  rw [mlDetectorObjective_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Matrix.vecMul_vecMul, sub_self, norm_zero, sq, mul_zero]

private lemma isiCholeskyFactorC_isUnit_det (N : ℕ) :
    IsUnit (isiCholeskyFactorC N).det := by
  rw [← Matrix.det_transpose]
  exact isiCholeskyFactorC_transpose_isUnit_det N

/-- Unique minimizer theorem for ML sequence detection: under nonzero fading gains `∀ j, h j ≠ 0`,
the noiseless whitened ML objective vanishes if and only if `sHat = s`. -/
theorem mlDetectorObjective_unique_minimizer (N : ℕ) (s sHat h : Fin N → ℂ)
    (hh : ∀ j : Fin N, h j ≠ 0) :
    mlDetectorObjective N (Matrix.vecMul s (isiMatrixC N * Matrix.diagonal h)) sHat h = 0 ↔
      sHat = s := by
  constructor
  · intro hobj
    let M : Matrix (Fin N) (Fin N) ℂ :=
      isiMatrixC N * Matrix.diagonal h * ((isiCholeskyFactorC N)ᵀ)⁻¹
    have hdiff :
        mlDetectorObjective N (Matrix.vecMul s (isiMatrixC N * Matrix.diagonal h)) sHat h =
          ∑ j : Fin N, ‖Matrix.vecMul (s - sHat) M j‖ ^ 2 := by
      rw [mlDetectorObjective_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.vecMul_vecMul, Matrix.sub_vecMul, Pi.sub_apply]
    rw [hdiff, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hobj
    have hvec : Matrix.vecMul (s - sHat) M = 0 := by
      ext j
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hobj j (Finset.mem_univ j)))
    let L := isiCholeskyFactorC N
    have hLinv : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L (isiCholeskyFactorC_isUnit_det N)
    have hDinv : Matrix.diagonal h * Matrix.diagonal (fun j ↦ (h j)⁻¹) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [mul_inv_cancel₀ (hh i)]
      · simp [hij]
    let R : Matrix (Fin N) (Fin N) ℂ :=
      Lᵀ * Matrix.diagonal (fun j ↦ (h j)⁻¹) * ((Lᵀ)⁻¹ * L⁻¹)
    have hMR : M * R = 1 := by
      calc
        M * R
          = (isiMatrixC N * Matrix.diagonal h * (Lᵀ)⁻¹) *
              (Lᵀ * Matrix.diagonal (fun j ↦ (h j)⁻¹) * ((Lᵀ)⁻¹ * L⁻¹)) := rfl
        _ = isiMatrixC N * Matrix.diagonal h * ((Lᵀ)⁻¹ * Lᵀ) *
              Matrix.diagonal (fun j ↦ (h j)⁻¹) * ((Lᵀ)⁻¹ * L⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = isiMatrixC N * (Matrix.diagonal h * Matrix.diagonal (fun j ↦ (h j)⁻¹)) *
              ((Lᵀ)⁻¹ * L⁻¹) := by
            rw [isiCholeskyFactorC_transpose_inv_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = (L * Lᵀ) * ((Lᵀ)⁻¹ * L⁻¹) := by
            rw [hDinv, Matrix.mul_one, isiMatrixC_eq_cholesky N]
        _ = L * (Lᵀ * (Lᵀ)⁻¹) * L⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [isiCholeskyFactorC_transpose_mul_inv, Matrix.mul_one, hLinv]
    have hsub : s - sHat = 0 := by
      calc
        s - sHat = Matrix.vecMul (s - sHat) 1 := (Matrix.vecMul_one _).symm
        _ = Matrix.vecMul (s - sHat) (M * R) := by rw [hMR]
        _ = Matrix.vecMul (Matrix.vecMul (s - sHat) M) R := (Matrix.vecMul_vecMul _ M R).symm
        _ = Matrix.vecMul 0 R := by rw [hvec]
        _ = 0 := Matrix.zero_vecMul R
    exact (sub_eq_zero.mp hsub).symm
  · intro heq
    subst heq
    exact mlDetectorObjective_eq_zero_of_noiseless N sHat h

/-- Strict spectral efficiency advantage of PSBM (`2`) over Nyquist signaling (`2 / (1 + α)`)
for positive roll-off factor `0 < α`. -/
theorem spectralEfficiency_psbm_gt_nyquist {α : ℝ} (hα : 0 < α) :
    2 / (1 + α) < 2 :=
  (div_lt_iff₀ (by linarith)).mpr (by linarith)

/-- Non-strict spectral efficiency bound `2 / (1 + α) ≤ 2` for nonnegative roll-off `0 ≤ α`. -/
theorem spectralEfficiency_psbm_ge_nyquist {α : ℝ} (hα : 0 ≤ α) :
    2 / (1 + α) ≤ 2 :=
  (div_le_iff₀ (by linarith)).mpr (by linarith)

end ComplexChannelAndML

section InhabitationAndErrata

/-- Concrete intended-domain witness: a 4-symbol QPSK differentially encoded PSBM transmission
over a non-zero 4-tap complex slow-fading channel with `Ts = 1 / 2`, simultaneously witnessing
positive definiteness and Cholesky factorization of `isiMatrix 4`, unit-modulus differential PSK
encoding and decoding at indices `2` and `3`, agreement between continuous-time matched-filter
integration of `psbmFinSignal 0 3` and the complex matrix channel, and unique noiseless ML
sequence recovery. -/
theorem psbm_intended_domain_inhabitation :
    let h : Fin 4 → ℂ := ![1 + Complex.I, 2 - Complex.I, 1 / 2 + Complex.I, 1 - 2 * Complex.I]
    let c : ℕ → ℂ := fun k ↦
      if k % 4 = 0 then 1 else if k % 4 = 1 then Complex.I else if k % 4 = 2 then -1 else -Complex.I
    let s : Fin 4 → ℂ := fun k ↦ diffEncodedSymbol c k
    let sExt : ℤ → ℂ := fun k ↦ if hk : 0 ≤ k ∧ k < 4 then s ⟨k.toNat, by omega⟩ else 0
    let r : Fin 4 → ℂ := Matrix.vecMul s (isiMatrixC 4 * Matrix.diagonal h)
    (isiMatrix 4).PosDef ∧
    isiMatrix 4 = isiCholeskyFactor 4 * (isiCholeskyFactor 4)ᵀ ∧
    (∀ k : ℕ, ‖c k‖ = 1) ∧
    ((2 * diffEncodedSymbol c 2 - ∏ k ∈ Finset.range 1, c k - 2 * ∏ k ∈ Finset.range 2, c k) *
      (∏ k ∈ Finset.range 2, star (c k)) = c 2 ∧
     (2 * diffEncodedSymbol c 3 - ∏ k ∈ Finset.range 2, c k - 2 * ∏ k ∈ Finset.range 3, c k) *
      (∏ k ∈ Finset.range 3, star (c k)) = c 3) ∧
    (∀ j : Fin 4,
      h j * (∫ t : ℝ, psbmFinSignal 0 3 sExt (1 / 2) t *
        (unitEnergyPulse rrc1Pulse (2 * (1 / 2 : ℝ)) (t - (j : ℤ) * (1 / 2 : ℝ)) : ℂ)) =
        r j) ∧
    (∀ sHat : Fin 4 → ℂ, mlDetectorObjective 4 r sHat h = 0 ↔ sHat = s) := by
  intro h c s sExt r
  have hc_unit : ∀ k : ℕ, ‖c k‖ = 1 := by
    intro k
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hmod with hm | hm | hm | hm
    · simp [c, hm]
    · simp [c, hm]
    · simp [c, hm]
    · simp [c, hm]
  have hh_ne : ∀ j : Fin 4, h j ≠ 0 := by
    intro j
    fin_cases j
    · intro H
      have Hre := congrArg Complex.re H
      norm_num [h] at Hre
    · intro H
      have Hre := congrArg Complex.re H
      norm_num [h] at Hre
    · intro H
      have Hre := congrArg Complex.re H
      norm_num [h] at Hre
    · intro H
      have Hre := congrArg Complex.re H
      norm_num [h] at Hre
  have hsupp : ∀ k : ℤ, k ∉ Finset.Icc (0 : ℤ) 3 → sExt k = 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hnot : ¬(0 ≤ k ∧ k < 4) := by omega
    exact dite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
  refine ⟨isiMatrix_posDef 4, isiMatrix_eq_cholesky 4, hc_unit, ?_, ?_, ?_⟩
  · exact ⟨(diffDecodedSymbol_eq c (by omega) (fun k _ ↦ hc_unit k)).1,
      (diffDecodedSymbol_eq c (by omega) (fun k _ ↦ hc_unit k)).1⟩
  · intro j
    have hmf := psbm_matched_filter_sum 0 3 sExt hsupp (1 / 2) (by norm_num) (j : ℤ)
    have hfvm := fadingVectorModel_entry 4 s h 0 j
    dsimp only at hfvm
    rw [Matrix.zero_vecMul, add_zero] at hfvm
    have hzero_noise :
        (fun k : ℤ ↦ if hk : 0 ≤ k ∧ k < (4 : ℕ) then (0 : Fin 4 → ℂ) ⟨k.toNat, by omega⟩ else 0) =
          (0 : ℤ → ℂ) := by
      ext k
      split_ifs <;> simp
    rw [hzero_noise, fadingPsbmSample_apply, Pi.zero_apply, add_zero] at hfvm
    rw [hmf, ← psbmNoiselessSample_apply]
    exact hfvm.symm
  · intro sHat
    exact mlDetectorObjective_unique_minimizer 4 s sHat h hh_ne

/-- Counterexample witness for the quarter-symbol overlap integral sign discrepancy at `n = 5`:
the true overlap integral equals `-8 / (105 * π) < 0`, whereas the unsigned formula yields
`8 / (π * (5 - 2) * 5 * (5 + 2)) > 0`. -/
theorem erratum_lemma1_n5_sign_discrepancy :
    (∫ t : ℝ, rrc1Pulse t * rrc1Pulse (t - 5 / 4)) = -8 / (105 * π) ∧
    (∫ t : ℝ, rrc1Pulse t * rrc1Pulse (t - 5 / 4)) < 0 ∧
    0 < 8 / (π * ((5 : ℝ) - 2) * 5 * (5 + 2)) := by
  have hpi : 0 < π := Real.pi_pos
  have hint : (∫ t : ℝ, rrc1Pulse t * rrc1Pulse (t - 5 / 4)) = -8 / (105 * π) :=
    integral_rrc1Pulse_quarter_five
  refine ⟨hint, ?_, ?_⟩
  · rw [hint]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  · have h5 : (0 : ℝ) < (5 : ℝ) - 2 := by norm_num
    positivity

/-- Counterexample witness for the Rademacher exact and near-orthogonality probability
discrepancies: at `N = 4` and `M = 1` the central near-orthogonality probability is `3 / 8`
whereas the lower-tail sum gives `5 / 16`, and at odd length `N = 3` the exact orthogonality
probability is `0` whereas `\binom{3}{\lfloor 3/2 \rfloor} 2^{-3} = 3 / 8`. -/
theorem erratum_orthogonality_prob_discrepancy :
    (rademacherPairPMF 4).toMeasure.real
      {ω | -(1 : ℤ) ≤ rademacherInner 4 ω ∧ rademacherInner 4 ω ≤ 1} = 3 / 8 ∧
    (∑ n ∈ Finset.Icc (-1 : ℤ) 1,
      (if 0 ≤ n then (Nat.choose 4 n.toNat : ℝ) else 0) * (2 : ℝ) ^ (-(4 : ℤ))) = 5 / 16 ∧
    (3 / 8 : ℝ) ≠ 5 / 16 ∧
    (rademacherPairPMF 3).toMeasure.real {ω | rademacherInner 3 ω = 0} = 0 ∧
    (Nat.choose 3 (3 / 2) : ℝ) * (2 : ℝ) ^ (-(3 : ℤ)) = 3 / 8 := by
  refine ⟨?_, ?_, by norm_num, ?_, ?_⟩
  · have hprob := rademacher_near_orthogonality_prob 4 1
    rw [Nat.cast_one] at hprob
    rw [hprob]
    have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
    have hfilt :
        ({-1, 0, 1} : Finset ℤ).filter
            (fun n ↦ -((4 : ℕ) : ℤ) ≤ n ∧ n ≤ (4 : ℕ) ∧ Even (((4 : ℕ) : ℤ) + n)) = {0} := by
      decide
    rw [hIcc, hfilt, Finset.sum_singleton]
    norm_num [Nat.choose]
  · have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
    rw [hIcc]
    norm_num [Nat.choose]
  · rw [rademacher_exact_orthogonality_prob 3]
    have hnot : ¬ Even 3 := by decide
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  · norm_num [Nat.choose]

/-- Counterexample witness for the alternating pilot-data combining discrepancy: for `N = 2`,
`p = 1`, `h = 1`, and data `d 0 = 2, d 1 = -4`, summing only the first `2` pilot samples leaves
uncanceled data interference yielding `0 ≠ 2 * 1 * 1`, whereas summing all `3` pilot samples
cancels all data symbols and recovers `3 * 1 * 1`. -/
theorem erratum_alternating_pilot_sum_discrepancy :
    let d : ℕ → ℂ := fun n ↦ if n = 0 then 2 else if n = 1 then -4 else 0
    (∑ n ∈ Finset.range 2,
      (-1 : ℂ) ^ (n + 1) * fadingPsbmSample 1 (alternatingPilotDataSeq 2 1 d) 0 (2 * n)) = 0 ∧
    (0 : ℂ) ≠ (2 : ℂ) * 1 * 1 ∧
    (∑ n ∈ Finset.range 3,
      (-1 : ℂ) ^ (n + 1) * fadingPsbmSample 1 (alternatingPilotDataSeq 2 1 d) 0 (2 * n)) =
      (3 : ℂ) * 1 * 1 := by
  intro d
  refine ⟨?_, by norm_num, ?_⟩
  · have htrunc := alternatingPilotData_pilot_sum_truncated 2 (by omega) 1 1 d 0
    rw [htrunc]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    have hd1 : d 1 = -4 := by norm_num [d]
    rw [hd1]
    norm_num
  · have hfull := alternatingPilotData_pilot_sum 2 1 1 d 0
    rw [show (2 + 1 : ℕ) = 3 from rfl] at hfull
    rw [hfull]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    norm_num

/-- Companion witness for the alternating pilot-data combining discrepancy with positive data
`d 0 = 2, d 1 = 4`, where summing only the first `2` pilot samples yields `4 ≠ 2 * 1 * 1` while
summing all `3` pilot samples recovers `3 * 1 * 1`. -/
theorem erratum_alternating_pilot_sum_pos_discrepancy :
    let d : ℕ → ℂ := fun n ↦ if n = 0 then 2 else if n = 1 then 4 else 0
    (∑ n ∈ Finset.range 2,
      (-1 : ℂ) ^ (n + 1) * fadingPsbmSample 1 (alternatingPilotDataSeq 2 1 d) 0 (2 * n)) = 4 ∧
    (4 : ℂ) ≠ (2 : ℂ) * 1 * 1 ∧
    (∑ n ∈ Finset.range 3,
      (-1 : ℂ) ^ (n + 1) * fadingPsbmSample 1 (alternatingPilotDataSeq 2 1 d) 0 (2 * n)) =
      (3 : ℂ) * 1 * 1 := by
  intro d
  refine ⟨?_, by norm_num, ?_⟩
  · have htrunc := alternatingPilotData_pilot_sum_truncated 2 (by omega) 1 1 d 0
    rw [htrunc]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    have hd1 : d 1 = 4 := by norm_num [d]
    rw [hd1]
    norm_num
  · have hfull := alternatingPilotData_pilot_sum 2 1 1 d 0
    rw [show (2 + 1 : ℕ) = 3 from rfl] at hfull
    rw [hfull]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    norm_num

/-- Counterexample witness for the orthogonal spreading correlator discrepancy: for length-2
Walsh sequences `c₁ = [1, 1]` and `c₂ = [1, -1]` of energy `2` with zero-lag cross-correlation
`0`, transmitting `(d₁, d₂) = (1, 2)` yields stream-1 correlator output `3` instead of `1` or
`2`. -/
theorem erratum_spreading_correlator_discrepancy :
    let c₁ : ℕ → ℂ := fun n ↦ if n = 0 then 1 else if n = 1 then 1 else 0
    let c₂ : ℕ → ℂ := fun n ↦ if n = 0 then 1 else if n = 1 then -1 else 0
    (∑ n ∈ Finset.range 2, c₁ n * star (c₁ n)) = 2 ∧
    (∑ n ∈ Finset.range 2, c₂ n * star (c₂ n)) = 2 ∧
    (∑ n ∈ Finset.range 2, c₁ n * star (c₂ n)) = 0 ∧
    (∑ n ∈ Finset.range 2,
      psbmSample (interleavedSpreadingSeq 2 (fun n ↦ 1 * c₁ n) (fun n ↦ 2 * c₂ n)) 0 (2 * n) *
        star (c₁ n)) = 3 ∧
    (3 : ℂ) ≠ 1 ∧
    (3 : ℂ) ≠ 2 := by
  intro c₁ c₂
  have hnorm1 : (∑ n ∈ Finset.range 2, c₁ n * star (c₁ n)) = 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [c₁]
    norm_num
  have hnorm2 : (∑ n ∈ Finset.range 2, c₂ n * star (c₂ n)) = 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [c₂]
    norm_num
  have hlag0 : (∑ n ∈ Finset.range 2, c₁ n * star (c₂ n)) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [c₁, c₂]
  refine ⟨hnorm1, hnorm2, hlag0, ?_, by norm_num, by norm_num⟩
  rw [spreading_correlator_stream1 2 1 2 c₁ c₂ 0, hnorm1]
  have hlag0' : (∑ n ∈ Finset.range 2, c₂ n * star (c₁ n)) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [c₁, c₂]
  have hlag1' : (∑ n ∈ Finset.range (2 - 1), c₂ n * star (c₁ (n + 1))) = 1 := by
    simp [c₁, c₂]
  rw [hlag0', hlag1']
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  norm_num

end InhabitationAndErrata

end Papers.arxiv_2301_01492

end
