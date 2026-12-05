module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Ayanzadeh, Ahmad Mousavi, Amirhossein
   Basareh, Narges Alavisamani, Kazem Taram, "Enigma: Application-Layer Privacy for Quantum
   Optimization on Untrusted Computers", arXiv:2311.13546, https://arxiv.org/abs/2311.13546.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13546.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Equivalence Between Ising Hamiltonians and QUBO Matrices (arXiv:2311.13546, Section 5)

Formalizes the bidirectional affine conversion between the Ising model on spin variables
`z ∈ {-1, +1}ⁿ` and the Quadratic Unconstrained Binary Optimization (QUBO) matrix form `xᵀ A x`
on binary variables `x ∈ {0, 1}ⁿ` (`main.tex:737-771`, `sec:qubo_to_ising`, `main.tex:921-925`).

## Main definitions

* `isingToQuboMatrix`, `isingToQuboOffset`: symmetric QUBO matrix `A` and constant offset
  representing an Ising Hamiltonian `H` under `z = 2x - 1`.
* `quboToIsing`: canonical Ising Hamiltonian representing a QUBO matrix `A` and offset `c`
  under `x = (z + 1) / 2`.

## Main results

* `isingToQuboMatrix_isSymm`: `isingToQuboMatrix H` is symmetric.
* `eval_ising_eq_quboEval`, `eval_quboToIsing`: exact energy identities on binary/spin vectors.
* `isGlobalMin_ising_iff_qubo`, `isQuboGlobalMin_iff_quboToIsing`: bijective correspondence
  between Ising and QUBO global minimizers.
* `quboToIsing_isingToQubo`, `isingToQuboMatrix_quboToIsing`, `isingToQuboOffset_quboToIsing`:
  exact mutual inverses between canonical Ising Hamiltonians and symmetric QUBO matrices.
* `problemGraph_eq_matrixSupportGraph_isingToQubo`, `problemGraph_quboToIsing`: exact
  preservation of the interaction graph.
-/

public section

namespace Papers.arxiv_2311_13546

open Finset Matrix

/-! ### Double-sum splitting helpers -/

/-- Split a double sum over `Fin n × Fin n` into diagonal, upper triangle (`i < j`), and lower
triangle (`j < i`). -/
private theorem sum_fin_sq_split {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) =
      (∑ i : Fin n, f i i) +
      (∑ i : Fin n, ∑ j : Fin n with i < j, f i j) +
      (∑ i : Fin n, ∑ j : Fin n with j < i, f i j) := by
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, f i j) =
        f i i + (∑ j : Fin n with i < j, f i j) + (∑ j : Fin n with j < i, f i j) := by
    intro i
    have hsplit₁ :
        (∑ j : Fin n, f i j) =
          (∑ j : Fin n with j = i, f i j) + (∑ j : Fin n with ¬ j = i, f i j) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ j = i) (f i)).symm
    have hdiag : (∑ j : Fin n with j = i, f i j) = f i i := by
      rw [Finset.filter_eq' Finset.univ i]
      simp
    have hne_split :
        (∑ j : Fin n with ¬ j = i, f i j) =
          (∑ j : Fin n with i < j, f i j) + (∑ j : Fin n with j < i, f i j) := by
      rw [← Finset.sum_union]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hne
          exact lt_or_gt_of_ne (Ne.symm hne)
        · rintro (h | h)
          · exact ne_of_gt h
          · exact ne_of_lt h
      · rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        exact lt_asymm (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
    rw [hsplit₁, hdiag, hne_split, add_assoc]
  simp_rw [hrow, Finset.sum_add_distrib]

/-- Swap indices in the lower-triangular sum `∑ i, ∑ j < i, f i j = ∑ i, ∑ j > i, f j i`. -/
private theorem sum_fin_lower_eq_upper {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n with j < i, f i j) =
      ∑ i : Fin n, ∑ j : Fin n with i < j, f j i := by
  have h1 :
      (∑ i : Fin n, ∑ j : Fin n with j < i, f i j) =
        ∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
  have h2 :
      (∑ i : Fin n, ∑ j : Fin n with i < j, f j i) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then f j i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
  rw [h1, h2, Finset.sum_comm]

/-- Decomposition of `quboEval A x` on a binary vector `x ∈ {0, 1}ⁿ` into diagonal linear terms
and upper-triangular quadratic terms. -/
public theorem quboEval_binary_split {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {x : Fin n → ℝ} (hx : IsBinaryVec x) :
    quboEval A x =
      (∑ i : Fin n, A i i * x i) +
        (∑ i : Fin n, ∑ j : Fin n with i < j, (A i j + A j i) * x i * x j) := by
  rw [quboEval_eq]
  have hdot : x ⬝ᵥ (A *ᵥ x) = ∑ i : Fin n, ∑ j : Fin n, A i j * (x i * x j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdot, sum_fin_sq_split, sum_fin_lower_eq_upper]
  have hdiag : (∑ i : Fin n, A i i * (x i * x i)) = ∑ i : Fin n, A i i * x i := by
    refine Finset.sum_congr rfl fun i _ ↦ by rw [hx.mul_self i]
  rw [hdiag, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### Ising-to-QUBO and QUBO-to-Ising conversions -/

/-- Symmetric QUBO coefficient matrix `A` associated to an Ising Hamiltonian `H` under
`zᵢ = 2 xᵢ - 1` (`main.tex:761-771`). -/
def isingToQuboMatrix {n : ℕ} (H : IsingHamiltonian n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      2 * H.h i - 2 * (∑ k : Fin n with i < k, H.J i k) -
        2 * (∑ k : Fin n with k < i, H.J k i)
    else if i < j then
      2 * H.J i j
    else
      2 * H.J j i

/-- Constant offset relating `H.eval (spinOfBinary x)` and `quboEval (isingToQuboMatrix H) x`. -/
def isingToQuboOffset {n : ℕ} (H : IsingHamiltonian n) : ℝ :=
  H.offset - (∑ i : Fin n, H.h i) + (∑ i : Fin n, ∑ j : Fin n with i < j, H.J i j)

/-- Canonical Ising Hamiltonian representing a QUBO matrix `A` and constant offset `c` under
`xᵢ = (zᵢ + 1) / 2` (`sec:qubo_to_ising`, `main.tex:921-925`). -/
noncomputable def quboToIsing {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    IsingHamiltonian n where
  h := fun i ↦
    A i i / 2 +
      (∑ j : Fin n with i < j, (A i j + A j i) / 4) +
      (∑ j : Fin n with j < i, (A j i + A i j) / 4)
  J := fun i j ↦ if i < j then (A i j + A j i) / 4 else 0
  offset :=
    c + (∑ i : Fin n, A i i / 2) +
      (∑ i : Fin n, ∑ j : Fin n with i < j, (A i j + A j i) / 4)

/-- `isingToQuboMatrix H` is symmetric. -/
theorem isingToQuboMatrix_isSymm {n : ℕ} (H : IsingHamiltonian n) :
    (isingToQuboMatrix H).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, isingToQuboMatrix, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne1 : j ≠ i := ne_of_gt hij
    have hne2 : i ≠ j := ne_of_lt hij
    have hnot : ¬ j < i := not_lt_of_gt hij
    simp [hne1, hne2, hij, hnot]
  · simp
  · have hne1 : j ≠ i := ne_of_lt hji
    have hne2 : i ≠ j := ne_of_gt hji
    have hnot : ¬ i < j := not_lt_of_gt hji
    simp [hne1, hne2, hji, hnot]

/-- Diagonal entry formula for `isingToQuboMatrix`. -/
theorem isingToQuboMatrix_diag {n : ℕ} (H : IsingHamiltonian n) (i : Fin n) :
    isingToQuboMatrix H i i =
      2 * H.h i - 2 * (∑ k : Fin n with i < k, H.J i k) -
        2 * (∑ k : Fin n with k < i, H.J k i) := by
  simp [isingToQuboMatrix]

/-- Upper-triangular entry formula for `isingToQuboMatrix`. -/
theorem isingToQuboMatrix_of_lt {n : ℕ} (H : IsingHamiltonian n) {i j : Fin n} (hij : i < j) :
    isingToQuboMatrix H i j = 2 * H.J i j := by
  have hne : i ≠ j := ne_of_lt hij
  simp [isingToQuboMatrix, hne, hij]

/-- Lower-triangular entry formula for `isingToQuboMatrix`. -/
theorem isingToQuboMatrix_of_gt {n : ℕ} (H : IsingHamiltonian n) {i j : Fin n} (hji : j < i) :
    isingToQuboMatrix H i j = 2 * H.J j i := by
  have hne : i ≠ j := ne_of_gt hji
  have hnot : ¬ i < j := not_lt_of_gt hji
  simp [isingToQuboMatrix, hne, hnot]

/-- `quboToIsing A c` is always in canonical strictly-upper-triangular form. -/
theorem isCanonical_quboToIsing {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    (quboToIsing A c).IsCanonical := by
  rw [IsingHamiltonian.isCanonical_iff]
  intro i j hji
  simp [quboToIsing, not_lt.mpr hji]

/-! ### Exact evaluation identities and global-minimum correspondence -/

/-- Exact Ising-to-QUBO evaluation identity (`main.tex:763-770`): for any binary vector
`x ∈ {0, 1}ⁿ`, `H.eval (spinOfBinary x) = quboEval (isingToQuboMatrix H) x + isingToQuboOffset H`.
-/
theorem eval_ising_eq_quboEval {n : ℕ} (H : IsingHamiltonian n) {x : Fin n → ℝ}
    (hx : IsBinaryVec x) :
    H.eval (spinOfBinary x) =
      quboEval (isingToQuboMatrix H) x + isingToQuboOffset H := by
  rw [IsingHamiltonian.eval_eq, quboEval_binary_split (isingToQuboMatrix H) hx, isingToQuboOffset]
  have hlin :
      (∑ i : Fin n, H.h i * spinOfBinary x i) =
        2 * (∑ i : Fin n, H.h i * x i) - ∑ i : Fin n, H.h i := by
    simp only [spinOfBinary_apply, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hquad :
      (∑ i : Fin n, ∑ j : Fin n with i < j,
          H.J i j * spinOfBinary x i * spinOfBinary x j) =
        (∑ i : Fin n, ∑ j : Fin n with i < j, 4 * H.J i j * x i * x j) -
        2 * (∑ i : Fin n, ∑ j : Fin n with i < j, H.J i j * x i) -
        2 * (∑ i : Fin n, ∑ j : Fin n with i < j, H.J i j * x j) +
        (∑ i : Fin n, ∑ j : Fin n with i < j, H.J i j) := by
    have hterm : ∀ i j : Fin n,
        H.J i j * (2 * x i - 1) * (2 * x j - 1) =
          4 * H.J i j * x i * x j - 2 * (H.J i j * x i) - 2 * (H.J i j * x j) + H.J i j := by
      intro i j; ring
    simp only [spinOfBinary_apply, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
  have hdiag :
      (∑ i : Fin n, isingToQuboMatrix H i i * x i) =
        2 * (∑ i : Fin n, H.h i * x i) -
        2 * (∑ i : Fin n, ∑ j : Fin n with i < j, H.J i j * x i) -
        2 * (∑ i : Fin n, ∑ j : Fin n with i < j, H.J i j * x j) := by
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n with j < i, H.J j i * x i) =
          ∑ i : Fin n, ∑ j : Fin n with i < j, H.J i j * x j :=
      sum_fin_lower_eq_upper (fun i j ↦ H.J j i * x i)
    calc
      (∑ i : Fin n, isingToQuboMatrix H i i * x i)
          = ∑ i : Fin n,
              (2 * H.h i * x i -
                2 * (∑ k : Fin n with i < k, H.J i k * x i) -
                2 * (∑ k : Fin n with k < i, H.J k i * x i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [isingToQuboMatrix_diag]
            have h1 : (2 * ∑ k : Fin n with i < k, H.J i k) * x i =
                2 * ∑ k : Fin n with i < k, H.J i k * x i := by
              rw [mul_assoc, Finset.sum_mul]
            have h2 : (2 * ∑ k : Fin n with k < i, H.J k i) * x i =
                2 * ∑ k : Fin n with k < i, H.J k i * x i := by
              rw [mul_assoc, Finset.sum_mul]
            rw [sub_mul, sub_mul, h1, h2]
      _ = 2 * (∑ i : Fin n, H.h i * x i) -
            2 * (∑ i : Fin n, ∑ k : Fin n with i < k, H.J i k * x i) -
            2 * (∑ i : Fin n, ∑ k : Fin n with k < i, H.J k i * x i) := by
            simp only [Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1; congr 1
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 2 * (∑ i : Fin n, H.h i * x i) -
            2 * (∑ i : Fin n, ∑ j : Fin n with i < j, H.J i j * x i) -
            2 * (∑ i : Fin n, ∑ j : Fin n with i < j, H.J i j * x j) := by
            rw [hswap]
  have hoff :
      (∑ i : Fin n, ∑ j : Fin n with i < j,
          (isingToQuboMatrix H i j + isingToQuboMatrix H j i) * x i * x j) =
        ∑ i : Fin n, ∑ j : Fin n with i < j, 4 * H.J i j * x i * x j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    rw [isingToQuboMatrix_of_lt H hij, isingToQuboMatrix_of_gt H hij]
    ring
  rw [hlin, hquad, hdiag, hoff]
  ring

/-- Exact QUBO-to-Ising evaluation identity (`sec:qubo_to_ising`, `main.tex:921-925`): for any spin
vector `z ∈ {-1, +1}ⁿ`, `(quboToIsing A c).eval z = quboEval A (binaryOfSpin z) + c`. -/
theorem eval_quboToIsing {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) {z : Fin n → ℝ}
    (hz : IsSpinVec z) :
    (quboToIsing A c).eval z = quboEval A (binaryOfSpin z) + c := by
  have hx : IsBinaryVec (binaryOfSpin z) := isBinaryVec_binaryOfSpin hz
  rw [IsingHamiltonian.eval_eq, quboEval_binary_split A hx]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n with j < i, (A j i + A i j) / 4 * z i) =
        ∑ i : Fin n, ∑ j : Fin n with i < j, (A i j + A j i) / 4 * z j :=
    sum_fin_lower_eq_upper (fun i j ↦ (A j i + A i j) / 4 * z i)
  have hlin :
      (∑ i : Fin n, (quboToIsing A c).h i * z i) =
        (∑ i : Fin n, A i i / 2 * z i) +
        (∑ i : Fin n, ∑ j : Fin n with i < j, (A i j + A j i) / 4 * z i) +
        (∑ i : Fin n, ∑ j : Fin n with i < j, (A i j + A j i) / 4 * z j) := by
    calc
      (∑ i : Fin n, (quboToIsing A c).h i * z i)
          = ∑ i : Fin n,
              (A i i / 2 * z i +
                (∑ j : Fin n with i < j, (A i j + A j i) / 4 * z i) +
                (∑ j : Fin n with j < i, (A j i + A i j) / 4 * z i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [quboToIsing, add_mul, Finset.sum_mul]
      _ = (∑ i : Fin n, A i i / 2 * z i) +
            (∑ i : Fin n, ∑ j : Fin n with i < j, (A i j + A j i) / 4 * z i) +
            (∑ i : Fin n, ∑ j : Fin n with j < i, (A j i + A i j) / 4 * z i) := by
            simp only [Finset.sum_add_distrib]
      _ = _ := by rw [hswap]
  have hquad :
      (∑ i : Fin n, ∑ j : Fin n with i < j, (quboToIsing A c).J i j * z i * z j) =
        ∑ i : Fin n, ∑ j : Fin n with i < j, (A i j + A j i) / 4 * z i * z j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i < j := (Finset.mem_filter.mp hj).2
    simp [quboToIsing, hij]
  have hq_diag :
      (∑ i : Fin n, A i i * binaryOfSpin z i) =
        (∑ i : Fin n, A i i / 2 * z i) + ∑ i : Fin n, A i i / 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [binaryOfSpin_apply]
    ring
  have hq_off :
      (∑ i : Fin n, ∑ j : Fin n with i < j,
          (A i j + A j i) * binaryOfSpin z i * binaryOfSpin z j) =
        (∑ i : Fin n, ∑ j : Fin n with i < j, (A i j + A j i) / 4 * z i * z j) +
        (∑ i : Fin n, ∑ j : Fin n with i < j, (A i j + A j i) / 4 * z i) +
        (∑ i : Fin n, ∑ j : Fin n with i < j, (A i j + A j i) / 4 * z j) +
        (∑ i : Fin n, ∑ j : Fin n with i < j, (A i j + A j i) / 4) := by
    have hterm : ∀ i j : Fin n,
        (A i j + A j i) * ((z i + 1) / 2) * ((z j + 1) / 2) =
          (A i j + A j i) / 4 * z i * z j +
          (A i j + A j i) / 4 * z i +
          (A i j + A j i) / 4 * z j +
          (A i j + A j i) / 4 := by
      intro i j; ring
    simp only [binaryOfSpin_apply, hterm, Finset.sum_add_distrib]
  have hoff : (quboToIsing A c).offset =
      c + (∑ i : Fin n, A i i / 2) +
        (∑ i : Fin n, ∑ j : Fin n with i < j, (A i j + A j i) / 4) := rfl
  rw [hlin, hquad, hoff, hq_diag, hq_off]
  ring

/-- Global minimizers of an Ising Hamiltonian correspond bijectively to global minimizers of its
QUBO matrix (`main.tex:763-770`). -/
theorem isGlobalMin_ising_iff_qubo {n : ℕ} (H : IsingHamiltonian n) (z : Fin n → ℝ) :
    H.IsGlobalMin z ↔ IsQuboGlobalMin (isingToQuboMatrix H) (binaryOfSpin z) := by
  rw [IsingHamiltonian.isGlobalMin_iff, isQuboGlobalMin_iff]
  constructor
  · rintro ⟨hz, hmin⟩
    refine ⟨isBinaryVec_binaryOfSpin hz, fun w hw ↦ ?_⟩
    have h1 := hmin (spinOfBinary w) (isSpinVec_spinOfBinary hw)
    have hz' : spinOfBinary (binaryOfSpin z) = z := spinOfBinary_binaryOfSpin z
    rw [← hz', eval_ising_eq_quboEval H (isBinaryVec_binaryOfSpin hz),
      eval_ising_eq_quboEval H hw] at h1
    linarith
  · rintro ⟨hx, hmin⟩
    have hz : IsSpinVec z := by
      rw [← spinOfBinary_binaryOfSpin z]
      exact isSpinVec_spinOfBinary hx
    refine ⟨hz, fun w hw ↦ ?_⟩
    have h1 := hmin (binaryOfSpin w) (isBinaryVec_binaryOfSpin hw)
    rw [← spinOfBinary_binaryOfSpin z, ← spinOfBinary_binaryOfSpin w,
      eval_ising_eq_quboEval H hx, eval_ising_eq_quboEval H (isBinaryVec_binaryOfSpin hw)]
    linarith

/-- Global minimizers of a QUBO matrix `A` correspond bijectively to global minimizers of
`quboToIsing A c` (`sec:qubo_to_ising`, `main.tex:921-925`). -/
theorem isQuboGlobalMin_iff_quboToIsing {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : Fin n → ℝ) :
    IsQuboGlobalMin A x ↔ (quboToIsing A c).IsGlobalMin (spinOfBinary x) := by
  rw [isQuboGlobalMin_iff, IsingHamiltonian.isGlobalMin_iff]
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨isSpinVec_spinOfBinary hx, fun w hw ↦ ?_⟩
    rw [eval_quboToIsing A c (isSpinVec_spinOfBinary hx), eval_quboToIsing A c hw,
      binaryOfSpin_spinOfBinary]
    linarith [hmin (binaryOfSpin w) (isBinaryVec_binaryOfSpin hw)]
  · rintro ⟨hz, hmin⟩
    have hx : IsBinaryVec x := by
      rw [← binaryOfSpin_spinOfBinary x]
      exact isBinaryVec_binaryOfSpin hz
    refine ⟨hx, fun w hw ↦ ?_⟩
    have h1 := hmin (spinOfBinary w) (isSpinVec_spinOfBinary hw)
    rw [eval_quboToIsing A c hz, eval_quboToIsing A c (isSpinVec_spinOfBinary hw),
      binaryOfSpin_spinOfBinary, binaryOfSpin_spinOfBinary] at h1
    linarith

/-! ### Round-trip and problem-graph preservation -/

/-- Round-trip identity: `quboToIsing (isingToQuboMatrix H) (isingToQuboOffset H) = H` for every
canonical Ising Hamiltonian `H`. -/
theorem quboToIsing_isingToQubo {n : ℕ} {H : IsingHamiltonian n} (hcan : H.IsCanonical) :
    quboToIsing (isingToQuboMatrix H) (isingToQuboOffset H) = H := by
  ext i j
  · simp only [quboToIsing, isingToQuboMatrix_diag]
    have h1 :
        (∑ k : Fin n with i < k,
            (isingToQuboMatrix H i k + isingToQuboMatrix H k i) / 4) =
          ∑ k : Fin n with i < k, H.J i k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hik : i < k := (Finset.mem_filter.mp hk).2
      rw [isingToQuboMatrix_of_lt H hik, isingToQuboMatrix_of_gt H hik]
      ring
    have h2 :
        (∑ k : Fin n with k < i,
            (isingToQuboMatrix H k i + isingToQuboMatrix H i k) / 4) =
          ∑ k : Fin n with k < i, H.J k i := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k < i := (Finset.mem_filter.mp hk).2
      rw [isingToQuboMatrix_of_lt H hki, isingToQuboMatrix_of_gt H hki]
      ring
    rw [h1, h2]
    ring
  · simp only [quboToIsing]
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, isingToQuboMatrix_of_lt H hij, isingToQuboMatrix_of_gt H hij]
      ring
    · simp only [hij, ↓reduceIte]
      exact ((IsingHamiltonian.isCanonical_iff.1 hcan) i j (le_of_not_gt hij)).symm
  · simp only [quboToIsing, isingToQuboOffset, isingToQuboMatrix_diag]
    have hswap :
        (∑ i : Fin n, ∑ k : Fin n with k < i, H.J k i) =
          ∑ i : Fin n, ∑ k : Fin n with i < k, H.J i k :=
      sum_fin_lower_eq_upper (fun i k ↦ H.J k i)
    have h1 :
        (∑ i : Fin n,
            (2 * H.h i - 2 * (∑ k : Fin n with i < k, H.J i k) -
              2 * (∑ k : Fin n with k < i, H.J k i)) / 2) =
          (∑ i : Fin n, H.h i) -
            (∑ i : Fin n, ∑ k : Fin n with i < k, H.J i k) -
            (∑ i : Fin n, ∑ k : Fin n with k < i, H.J k i) := by
      simp only [sub_div, Finset.sum_sub_distrib]
      refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_
      · refine Finset.sum_congr rfl fun i _ ↦ by ring
      · refine Finset.sum_congr rfl fun i _ ↦ by ring
      · refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 :
        (∑ i : Fin n, ∑ j : Fin n with i < j,
            (isingToQuboMatrix H i j + isingToQuboMatrix H j i) / 4) =
          ∑ i : Fin n, ∑ j : Fin n with i < j, H.J i j := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i < j := (Finset.mem_filter.mp hj).2
      rw [isingToQuboMatrix_of_lt H hij, isingToQuboMatrix_of_gt H hij]
      ring
    rw [h1, h2, hswap]
    ring

/-- Round-trip matrix identity: `isingToQuboMatrix (quboToIsing A c) = A` for every symmetric
matrix `A`. -/
theorem isingToQuboMatrix_quboToIsing {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (c : ℝ) :
    isingToQuboMatrix (quboToIsing A c) = A := by
  have hsym : ∀ i j : Fin n, A j i = A i j := fun i j ↦ by
    have := congr_fun (congr_fun hA i) j
    simpa [Matrix.transpose_apply] using this
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [isingToQuboMatrix_of_lt _ hij]
    simp only [quboToIsing, hij, ↓reduceIte, hsym i j]
    ring
  · rw [isingToQuboMatrix_diag]
    simp only [quboToIsing]
    have h1 :
        (∑ k : Fin n with i < k, if i < k then (A i k + A k i) / 4 else 0) =
          ∑ k : Fin n with i < k, (A i k + A k i) / 4 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [(Finset.mem_filter.mp hk).2]
    have h2 :
        (∑ k : Fin n with k < i, if k < i then (A k i + A i k) / 4 else 0) =
          ∑ k : Fin n with k < i, (A k i + A i k) / 4 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [(Finset.mem_filter.mp hk).2]
    rw [h1, h2]
    ring
  · rw [isingToQuboMatrix_of_gt _ hji]
    simp only [quboToIsing, hji, ↓reduceIte, hsym j i]
    ring

/-- Round-trip offset identity: `isingToQuboOffset (quboToIsing A c) = c` for every matrix `A`. -/
theorem isingToQuboOffset_quboToIsing {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    isingToQuboOffset (quboToIsing A c) = c := by
  simp only [isingToQuboOffset, quboToIsing]
  have h1 :
      (∑ i : Fin n, ∑ j : Fin n with i < j,
          if i < j then (A i j + A j i) / 4 else 0) =
        ∑ i : Fin n, ∑ j : Fin n with i < j, (A i j + A j i) / 4 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    simp [(Finset.mem_filter.mp hj).2]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n with j < i, (A j i + A i j) / 4) =
        ∑ i : Fin n, ∑ j : Fin n with i < j, (A i j + A j i) / 4 :=
    sum_fin_lower_eq_upper (fun i j ↦ (A j i + A i j) / 4)
  rw [h1]
  simp only [Finset.sum_add_distrib, hswap]
  ring

/-- Ising-to-QUBO preserves the interaction graph identically. -/
theorem problemGraph_eq_matrixSupportGraph_isingToQubo {n : ℕ} (H : IsingHamiltonian n) :
    H.problemGraph = matrixSupportGraph (isingToQuboMatrix H) := by
  ext i j
  rw [IsingHamiltonian.problemGraph_adj_iff,
    matrixSupportGraph_adj_of_isSymm (isingToQuboMatrix_isSymm H)]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [isingToQuboMatrix_of_lt H hij]
    have hne : i ≠ j := ne_of_lt hij
    have hnot : ¬ j < i := not_lt_of_gt hij
    simp [hij, hne, hnot]
  · simp
  · rw [isingToQuboMatrix_of_gt H hji]
    have hne : i ≠ j := ne_of_gt hji
    have hnot : ¬ i < j := not_lt_of_gt hji
    simp [hji, hne, hnot]

/-- For a symmetric matrix `A`, QUBO-to-Ising preserves the interaction graph identically. -/
theorem problemGraph_quboToIsing {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (c : ℝ) :
    (quboToIsing A c).problemGraph = matrixSupportGraph A := by
  rw [problemGraph_eq_matrixSupportGraph_isingToQubo, isingToQuboMatrix_quboToIsing hA c]

end Papers.arxiv_2311_13546
