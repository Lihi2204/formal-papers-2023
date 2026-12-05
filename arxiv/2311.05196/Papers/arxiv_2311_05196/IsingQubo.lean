module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ting Kao, Jia-Le Liao, Hsiu-Chuan Hsu,
   "Solving Combinatorial Optimization Problems on Fujitsu Digital Annealer", arXiv:2311.05196,
   https://arxiv.org/abs/2311.05196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantum Ising Model and QUBO Conversion (`arXiv:2311.05196`, Section II.A)

This module formalizes Section II.A (Equation (1) and the Ising-to-QUBO variable transformation)
of Yu-Ting Kao, Jia-Le Liao, and Hsiu-Chuan Hsu, *Solving Combinatorial Optimization Problems on
Fujitsu Digital Annealer* (`arXiv:2311.05196`), proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2311_05196.isingEnergy`: Ising Hamiltonian
  $E(S) = -\sum_{i,j} w_{i,j} s_i s_j - \sum_i h_i s_i$ (Equation (1)).
* `Papers.arxiv_2311_05196.quboEnergy`: quadratic unconstrained binary optimization (QUBO)
  objective $X^T Q X = \sum_{i,j} Q_{ij} x_i x_j$.
* `Papers.arxiv_2311_05196.IsSpinVector`, `Papers.arxiv_2311_05196.IsBinaryVector`:
  spin configurations $s_i \in \{-1, 1\}$ and binary configurations $b_i \in \{0, 1\}$.
* `Papers.arxiv_2311_05196.spinToBinary`, `Papers.arxiv_2311_05196.binaryToSpin`:
  affine conversion $b_i = (s_i + 1) / 2$ and inverse $s_i = 2 b_i - 1$.
* `Papers.arxiv_2311_05196.isingToQuboMatrix`, `Papers.arxiv_2311_05196.isingToQuboConst`:
  exact QUBO matrix and constant offset representing an Ising Hamiltonian.
* `Papers.arxiv_2311_05196.quboToIsingWeight`, `Papers.arxiv_2311_05196.quboToIsingField`,
  `Papers.arxiv_2311_05196.quboToIsingConst`: exact converse QUBO-to-Ising parameters.

## Main results

* `Papers.arxiv_2311_05196.isingEnergy_binaryToSpin`:
  exact algebraic identity $E(2b - 1) = b^T Q b + C_0$ for every binary vector $b$.
* `Papers.arxiv_2311_05196.isingEnergy_eq_quboEnergy_spinToBinary`:
  exact algebraic identity $E(s) = ((s + 1)/2)^T Q ((s + 1)/2) + C_0$ for every spin vector $s$.
* `Papers.arxiv_2311_05196.isSymm_isingToQuboMatrix`:
  symmetry preservation under the Ising-to-QUBO transformation.
* `Papers.arxiv_2311_05196.ising_min_iff_qubo_min`:
  exact equivalence between Ising ground states on $\{-1, 1\}^\iota$ and QUBO minimizers on
  $\{0, 1\}^\iota$.
* `Papers.arxiv_2311_05196.quboEnergy_spinToBinary`:
  converse exact representation of any QUBO objective as an Ising Hamiltonian plus constant.
* `Papers.arxiv_2311_05196.exists_qubo_minimizer`,
  `Papers.arxiv_2311_05196.exists_ising_minimizer`:
  finite existence of global QUBO and Ising ground states.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2311_05196

/-! ### 1. Spin and Binary Configurations -/

section Configs

variable {ι R : Type*}

/-- A spin configuration `s : ι → R` takes values in `{-1, 1}` at every site. -/
def IsSpinVector [Ring R] (s : ι → R) : Prop :=
  ∀ i : ι, s i = -1 ∨ s i = 1

/-- Coordinate projection for `IsSpinVector`. -/
theorem IsSpinVector.eq_neg_one_or_one [Ring R] {s : ι → R} (hs : IsSpinVector s) (i : ι) :
    s i = -1 ∨ s i = 1 :=
  hs i

/-- Constructor for `IsSpinVector` from pointwise `{-1, 1}` membership. -/
theorem IsSpinVector.of_forall [Ring R] {s : ι → R} (h : ∀ i : ι, s i = -1 ∨ s i = 1) :
    IsSpinVector s :=
  h

/-- A binary configuration `x : ι → R` takes values in `{0, 1}` at every site. -/
def IsBinaryVector [Zero R] [One R] (x : ι → R) : Prop :=
  ∀ i : ι, x i = 0 ∨ x i = 1

/-- Coordinate projection for `IsBinaryVector`. -/
theorem IsBinaryVector.eq_zero_or_one [Zero R] [One R] {x : ι → R} (hx : IsBinaryVector x)
    (i : ι) :
    x i = 0 ∨ x i = 1 :=
  hx i

/-- Constructor for `IsBinaryVector` from pointwise `{0, 1}` membership. -/
theorem IsBinaryVector.of_forall [Zero R] [One R] {x : ι → R} (h : ∀ i : ι, x i = 0 ∨ x i = 1) :
    IsBinaryVector x :=
  h

/-- Idempotency `x i * x i = x i` of every coordinate of a binary vector. -/
theorem IsBinaryVector.mul_self [MulZeroOneClass R] {x : ι → R} (hx : IsBinaryVector x) (i : ι) :
    x i * x i = x i := by
  rcases hx i with h | h <;> simp [h]

/-- Square idempotency `(x i) ^ 2 = x i` of every coordinate of a binary vector. -/
theorem IsBinaryVector.sq [MonoidWithZero R] {x : ι → R} (hx : IsBinaryVector x) (i : ι) :
    x i ^ 2 = x i := by
  rw [_root_.sq]
  exact hx.mul_self i

/-- Unit-square identity `(s i) ^ 2 = 1` of every coordinate of a spin vector. -/
theorem IsSpinVector.sq [Ring R] {s : ι → R} (hs : IsSpinVector s) (i : ι) :
    s i ^ 2 = 1 := by
  rcases hs i with h | h <;> simp [h]

/-- Complement `x ↦ 1 - x` of a binary vector. -/
def complBinary [Ring R] (x : ι → R) (i : ι) : R :=
  1 - x i

/-- Coordinate evaluation of `complBinary`. -/
theorem complBinary_apply [Ring R] (x : ι → R) (i : ι) :
    complBinary x i = 1 - x i := by
  rw [complBinary]

/-- The complement of a binary vector is binary. -/
theorem IsBinaryVector.compl [Ring R] {x : ι → R} (hx : IsBinaryVector x) :
    IsBinaryVector (complBinary x) := by
  intro i
  rcases hx i with h0 | h1
  · right; simp [complBinary_apply, h0]
  · left; simp [complBinary_apply, h1]

/-- Taking the binary complement twice returns the original vector. -/
@[simp]
theorem complBinary_involutive [Ring R] (x : ι → R) :
    complBinary (complBinary x) = x := by
  funext i
  simp [complBinary]

/-- Canonical binary vector `0/1` associated to a Boolean assignment `b : ι → Bool`. -/
def boolToBinary [Zero R] [One R] (b : ι → Bool) (i : ι) : R :=
  if b i then 1 else 0

/-- Evaluation of `boolToBinary` at `true`. -/
@[simp]
theorem boolToBinary_true [Zero R] [One R] {b : ι → Bool} {i : ι} (hb : b i = true) :
    boolToBinary (R := R) b i = 1 := by
  simp [boolToBinary, hb]

/-- Evaluation of `boolToBinary` at `false`. -/
@[simp]
theorem boolToBinary_false [Zero R] [One R] {b : ι → Bool} {i : ι} (hb : b i = false) :
    boolToBinary (R := R) b i = 0 := by
  simp [boolToBinary, hb]

/-- Indicator characterization of `boolToBinary`. -/
theorem boolToBinary_eq_ite [Zero R] [One R] (b : ι → Bool) (i : ι) :
    boolToBinary (R := R) b i = if b i = true then 1 else 0 := by
  cases h : b i <;> simp [boolToBinary, h]

/-- Every Boolean assignment yields a binary vector. -/
theorem isBinaryVector_boolToBinary [Zero R] [One R] (b : ι → Bool) :
    IsBinaryVector (boolToBinary (R := R) b) := by
  intro i
  cases h : b i
  · left; exact boolToBinary_false h
  · right; exact boolToBinary_true h

/-- Every binary vector over `ℝ` arises from a Boolean assignment. -/
theorem exists_boolToBinary_eq {x : ι → ℝ} (hx : IsBinaryVector x) :
    ∃ b : ι → Bool, boolToBinary (R := ℝ) b = x := by
  classical
  refine ⟨fun i ↦ decide (x i = 1), funext fun i ↦ ?_⟩
  rcases hx i with h0 | h1
  · simp [boolToBinary, h0]
  · simp [boolToBinary, h1]

/-- Affine spin-to-binary transformation `b_i = (s_i + 1) / 2` (`arXiv:2311.05196`, §II.A). -/
noncomputable def spinToBinary (s : ι → ℝ) (i : ι) : ℝ :=
  (s i + 1) / 2

/-- Inverse binary-to-spin transformation `s_i = 2 b_i - 1`. -/
def binaryToSpin (b : ι → ℝ) (i : ι) : ℝ :=
  2 * b i - 1

/-- Coordinate evaluation of `spinToBinary`. -/
theorem spinToBinary_apply (s : ι → ℝ) (i : ι) :
    spinToBinary s i = (s i + 1) / 2 := by
  rw [spinToBinary]

/-- Coordinate evaluation of `binaryToSpin`. -/
theorem binaryToSpin_apply (b : ι → ℝ) (i : ι) :
    binaryToSpin b i = 2 * b i - 1 := by
  rw [binaryToSpin]

/-- `binaryToSpin` is a left inverse to `spinToBinary`. -/
@[simp]
theorem binaryToSpin_spinToBinary (s : ι → ℝ) :
    binaryToSpin (spinToBinary s) = s := by
  funext i
  rw [binaryToSpin_apply, spinToBinary_apply]
  ring

/-- `spinToBinary` is a left inverse to `binaryToSpin`. -/
@[simp]
theorem spinToBinary_binaryToSpin (b : ι → ℝ) :
    spinToBinary (binaryToSpin b) = b := by
  funext i
  rw [spinToBinary_apply, binaryToSpin_apply]
  ring

/-- `spinToBinary` maps spin vectors in `{-1, 1}^ι` to binary vectors in `{0, 1}^ι`. -/
theorem IsSpinVector.spinToBinary {s : ι → ℝ} (hs : IsSpinVector s) :
    IsBinaryVector (spinToBinary s) := by
  intro i
  rw [spinToBinary_apply]
  rcases hs i with h | h <;> [left; right] <;> linarith

/-- `binaryToSpin` maps binary vectors in `{0, 1}^ι` to spin vectors in `{-1, 1}^ι`. -/
theorem IsBinaryVector.binaryToSpin {b : ι → ℝ} (hb : IsBinaryVector b) :
    IsSpinVector (binaryToSpin b) := by
  intro i
  rw [binaryToSpin_apply]
  rcases hb i with h | h <;> [left; right] <;> linarith

/-- Membership characterization: `s` is a spin vector iff `spinToBinary s` is binary. -/
theorem isSpinVector_iff_isBinaryVector_spinToBinary (s : ι → ℝ) :
    IsSpinVector s ↔ IsBinaryVector (spinToBinary s) :=
  ⟨IsSpinVector.spinToBinary, fun h ↦ binaryToSpin_spinToBinary s ▸ h.binaryToSpin⟩

/-- Membership characterization: `b` is binary iff `binaryToSpin b` is a spin vector. -/
theorem isBinaryVector_iff_isSpinVector_binaryToSpin (b : ι → ℝ) :
    IsBinaryVector b ↔ IsSpinVector (binaryToSpin b) :=
  ⟨IsBinaryVector.binaryToSpin, fun h ↦ spinToBinary_binaryToSpin b ▸ h.spinToBinary⟩

end Configs

/-! ### 2. Ising Hamiltonian (Eq. (1)) and QUBO Quadratic Form -/

section Energies

variable {ι R : Type*} [Fintype ι]

/-- The Ising Hamiltonian $E(S) = -\sum_{i,j} w_{i,j} s_i s_j - \sum_i h_i s_i$
(`arXiv:2311.05196`, Equation (1)). -/
def isingEnergy [CommRing R] (w : Matrix ι ι R) (h : ι → R) (s : ι → R) : R :=
  -(∑ i : ι, ∑ j : ι, w i j * s i * s j) - ∑ i : ι, h i * s i

/-- The QUBO quadratic form $X^T Q X = \sum_{i,j} Q_{ij} x_i x_j$. -/
def quboEnergy [CommRing R] (Q : Matrix ι ι R) (x : ι → R) : R :=
  dotProduct x (Q *ᵥ x)

/-- Matrix-vector expression `-(s ⬝ᵥ (w *ᵥ s)) - h ⬝ᵥ s` for the Ising Hamiltonian. -/
theorem isingEnergy_eq_dotProduct [CommRing R] (w : Matrix ι ι R) (h s : ι → R) :
    isingEnergy w h s = -dotProduct s (w *ᵥ s) - dotProduct h s := by
  rw [isingEnergy]
  congr 1
  · congr 1
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Explicit double-sum expansion of the QUBO quadratic form `quboEnergy`. -/
theorem quboEnergy_eq_sum [CommRing R] (Q : Matrix ι ι R) (x : ι → R) :
    quboEnergy Q x = ∑ i : ι, ∑ j : ι, Q i j * x i * x j := by
  simp only [quboEnergy, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Zero-field Ising energy equals the negated QUBO energy of the coupling matrix. -/
theorem isingEnergy_zero_field [CommRing R] (w : Matrix ι ι R) (s : ι → R) :
    isingEnergy w 0 s = -quboEnergy w s := by
  rw [isingEnergy_eq_dotProduct, quboEnergy]
  simp [dotProduct]

/-- Zero-field Ising energy expressed as the negated double interaction sum. -/
theorem isingEnergy_zero_field_eq_neg_sum [CommRing R] (w : Matrix ι ι R) (s : ι → R) :
    isingEnergy w 0 s = -∑ i : ι, ∑ j : ι, w i j * s i * s j := by
  rw [isingEnergy_zero_field, quboEnergy_eq_sum]

/-- Scaling a QUBO matrix scales the QUBO energy linearly. -/
theorem quboEnergy_smul [CommRing R] (c : R) (Q : Matrix ι ι R) (x : ι → R) :
    quboEnergy (c • Q) x = c * quboEnergy Q x := by
  simp only [quboEnergy_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Adding two QUBO matrices adds their QUBO energies. -/
theorem quboEnergy_add [CommRing R] (Q₁ Q₂ : Matrix ι ι R) (x : ι → R) :
    quboEnergy (Q₁ + Q₂) x = quboEnergy Q₁ x + quboEnergy Q₂ x := by
  simp only [quboEnergy_eq_sum, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Reindexing a QUBO matrix along a bijection `e : ι' ≃ ι` preserves QUBO energy. -/
theorem quboEnergy_reindex [CommRing R] {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (Q : Matrix ι ι R) (x : ι → R) :
    quboEnergy (Q.submatrix e e) (x ∘ e) = quboEnergy Q x := by
  simp only [quboEnergy_eq_sum, Matrix.submatrix_apply, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun i ↦ Fintype.sum_equiv e _ _ fun _ ↦ rfl

end Energies

/-! ### 3. Bidirectional Ising ↔ QUBO Equivalence -/

section IsingQuboEquiv

variable {ι : Type*} [Fintype ι]

/-- The QUBO matrix representing the Ising Hamiltonian `(w, h)` under `s_i = 2 b_i - 1`. -/
def isingToQuboMatrix [DecidableEq ι] (w : Matrix ι ι ℝ) (h : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    -4 * w i j + if i = j then 2 * ∑ k : ι, (w i k + w k i) - 2 * h i else 0

/-- The constant energy offset in the Ising-to-QUBO conversion `E(2b - 1) = bᵀ Q b + C₀`. -/
def isingToQuboConst (w : Matrix ι ι ℝ) (h : ι → ℝ) : ℝ :=
  (∑ i : ι, h i) - ∑ i : ι, ∑ j : ι, w i j

/-- Entry formula for `isingToQuboMatrix`. -/
theorem isingToQuboMatrix_apply [DecidableEq ι] (w : Matrix ι ι ℝ) (h : ι → ℝ) (i j : ι) :
    isingToQuboMatrix w h i j =
      -4 * w i j + if i = j then 2 * ∑ k : ι, (w i k + w k i) - 2 * h i else 0 := by
  rw [isingToQuboMatrix, Matrix.of_apply]

/-- If the Ising interaction matrix `w` is symmetric, then `isingToQuboMatrix w h` is symmetric. -/
theorem isSymm_isingToQuboMatrix [DecidableEq ι] {w : Matrix ι ι ℝ} (hw : w.IsSymm) (h : ι → ℝ) :
    (isingToQuboMatrix w h).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, isingToQuboMatrix_apply]
  have hwij : w j i = w i j := congrFun (congrFun hw i) j
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji, hwij]

/-- **Ising-to-QUBO identity** (`arXiv:2311.05196`, §II.A, Eq. (1)):
for every binary vector `b ∈ {0, 1}^ι`, the Ising energy of `s = 2b - 1` equals
`bᵀ (isingToQuboMatrix w h) b + isingToQuboConst w h`. -/
theorem isingEnergy_binaryToSpin [DecidableEq ι] (w : Matrix ι ι ℝ) (h : ι → ℝ)
    {b : ι → ℝ} (hb : IsBinaryVector b) :
    isingEnergy w h (binaryToSpin b) =
      quboEnergy (isingToQuboMatrix w h) b + isingToQuboConst w h := by
  have hq : quboEnergy (isingToQuboMatrix w h) b =
      (∑ i : ι, ∑ j : ι, -4 * w i j * b i * b j) +
      ∑ i : ι, (2 * (∑ k : ι, (w i k + w k i)) - 2 * h i) * b i := by
    rw [quboEnergy_eq_sum]
    have hsplit : ∀ i j : ι,
        isingToQuboMatrix w h i j * b i * b j =
          -4 * w i j * b i * b j +
          (if i = j then 2 * ∑ k : ι, (w i k + w k i) - 2 * h i else 0) * b i * b j := by
      intro i j
      rw [isingToQuboMatrix_apply, add_mul, add_mul]
    simp_rw [hsplit]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag :
        (∑ j : ι,
          (if i = j then 2 * ∑ k : ι, (w i k + w k i) - 2 * h i else 0) * b i * b j) =
        (2 * ∑ k : ι, (w i k + w k i) - 2 * h i) * (b i * b i) := by
      simp [mul_assoc]
    rw [hdiag, hb.mul_self i]
  rw [hq, isingEnergy, isingToQuboConst]
  have h1 : (∑ i : ι, ∑ j : ι, w i j * binaryToSpin b i * binaryToSpin b j) =
      (∑ i : ι, ∑ j : ι, 4 * w i j * b i * b j) -
      (∑ i : ι, ∑ j : ι, 2 * w i j * b i) -
      (∑ i : ι, ∑ j : ι, 2 * w i j * b j) +
      (∑ i : ι, ∑ j : ι, w i j) := by
    have hterm : ∀ i j : ι,
        w i j * binaryToSpin b i * binaryToSpin b j =
          4 * w i j * b i * b j - 2 * w i j * b i - 2 * w i j * b j + w i j := by
      intro i j
      rw [binaryToSpin_apply, binaryToSpin_apply]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h2 : (∑ i : ι, h i * binaryToSpin b i) =
      (∑ i : ι, 2 * h i * b i) - ∑ i : ι, h i := by
    have hterm : ∀ i : ι, h i * binaryToSpin b i = 2 * h i * b i - h i := by
      intro i
      rw [binaryToSpin_apply]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib]
  have hlin : (∑ i : ι, (2 * (∑ k : ι, (w i k + w k i)) - 2 * h i) * b i) =
      (∑ i : ι, ∑ j : ι, 2 * w i j * b i) + (∑ i : ι, ∑ j : ι, 2 * w i j * b j) -
      ∑ i : ι, 2 * h i * b i := by
    have hsplit : ∀ i : ι,
        (2 * (∑ k : ι, (w i k + w k i)) - 2 * h i) * b i =
          (∑ k : ι, 2 * w i k * b i) + (∑ k : ι, 2 * w k i * b i) - 2 * h i * b i := by
      intro i
      rw [sub_mul, Finset.sum_add_distrib, mul_add, add_mul, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_mul, Finset.sum_mul]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    congr 1
    exact Finset.sum_comm
  have hquad : (∑ i : ι, ∑ j : ι, -4 * w i j * b i * b j) =
      -(∑ i : ι, ∑ j : ι, 4 * w i j * b i * b j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2, hlin, hquad]
  ring

/-- **Ising-to-QUBO identity on spin vectors**:
for every spin vector `s ∈ {-1, 1}^ι`, `E(s)` equals the QUBO energy of `b = (s + 1) / 2`
plus `isingToQuboConst w h`. -/
theorem isingEnergy_eq_quboEnergy_spinToBinary [DecidableEq ι] (w : Matrix ι ι ℝ) (h : ι → ℝ)
    {s : ι → ℝ} (hs : IsSpinVector s) :
    isingEnergy w h s =
      quboEnergy (isingToQuboMatrix w h) (spinToBinary s) + isingToQuboConst w h := by
  have hEq := isingEnergy_binaryToSpin w h hs.spinToBinary
  rwa [binaryToSpin_spinToBinary] at hEq

/-- Order preservation between Ising energies and QUBO energies. -/
theorem isingEnergy_le_iff_quboEnergy_le [DecidableEq ι] (w : Matrix ι ι ℝ) (h : ι → ℝ)
    {s₁ s₂ : ι → ℝ} (hs₁ : IsSpinVector s₁) (hs₂ : IsSpinVector s₂) :
    isingEnergy w h s₁ ≤ isingEnergy w h s₂ ↔
      quboEnergy (isingToQuboMatrix w h) (spinToBinary s₁) ≤
        quboEnergy (isingToQuboMatrix w h) (spinToBinary s₂) := by
  rw [isingEnergy_eq_quboEnergy_spinToBinary w h hs₁,
    isingEnergy_eq_quboEnergy_spinToBinary w h hs₂]
  constructor <;> intro hineq <;> linarith

/-- **Exact Ising / QUBO minimizer equivalence**:
a spin vector `s` minimizes the Ising Hamiltonian `(w, h)` over `{-1, 1}^ι` if and only if
`spinToBinary s` minimizes `quboEnergy (isingToQuboMatrix w h)` over `{0, 1}^ι`. -/
theorem ising_min_iff_qubo_min [DecidableEq ι] (w : Matrix ι ι ℝ) (h : ι → ℝ)
    {s : ι → ℝ} (hs : IsSpinVector s) :
    (∀ s' : ι → ℝ, IsSpinVector s' → isingEnergy w h s ≤ isingEnergy w h s') ↔
      (∀ b' : ι → ℝ, IsBinaryVector b' →
        quboEnergy (isingToQuboMatrix w h) (spinToBinary s) ≤
          quboEnergy (isingToQuboMatrix w h) b') := by
  constructor
  · intro hmin b' hb'
    have hle := hmin (binaryToSpin b') hb'.binaryToSpin
    rw [isingEnergy_le_iff_quboEnergy_le w h hs hb'.binaryToSpin, spinToBinary_binaryToSpin] at hle
    exact hle
  · intro hmin s' hs'
    rw [isingEnergy_le_iff_quboEnergy_le w h hs hs']
    exact hmin (spinToBinary s') hs'.spinToBinary

/-- Ising interaction matrix obtained from a QUBO matrix `Q` under `b_i = (s_i + 1) / 2`. -/
noncomputable def quboToIsingWeight (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ -Q i j / 4

/-- Ising local magnetic field obtained from a QUBO matrix `Q` under `b_i = (s_i + 1) / 2`. -/
noncomputable def quboToIsingField (Q : Matrix ι ι ℝ) (i : ι) : ℝ :=
  -(∑ j : ι, (Q i j + Q j i)) / 4

/-- Constant offset in the converse QUBO-to-Ising conversion. -/
noncomputable def quboToIsingConst (Q : Matrix ι ι ℝ) : ℝ :=
  (∑ i : ι, ∑ j : ι, Q i j) / 4

/-- **Converse QUBO-to-Ising identity**:
for any QUBO matrix `Q` and any real vector `s : ι → ℝ`,
`((s + 1)/2)ᵀ Q ((s + 1)/2) =
  E(quboToIsingWeight Q, quboToIsingField Q; s) + quboToIsingConst Q`. -/
theorem quboEnergy_spinToBinary (Q : Matrix ι ι ℝ) (s : ι → ℝ) :
    quboEnergy Q (spinToBinary s) =
      isingEnergy (quboToIsingWeight Q) (quboToIsingField Q) s + quboToIsingConst Q := by
  rw [quboEnergy_eq_sum, isingEnergy, quboToIsingConst]
  have h1 : (∑ i : ι, ∑ j : ι, Q i j * spinToBinary s i * spinToBinary s j) =
      (∑ i : ι, ∑ j : ι, Q i j * s i * s j / 4) +
      (∑ i : ι, ∑ j : ι, Q i j * s i / 4) +
      (∑ i : ι, ∑ j : ι, Q i j * s j / 4) +
      (∑ i : ι, ∑ j : ι, Q i j / 4) := by
    have hterm : ∀ i j : ι,
        Q i j * spinToBinary s i * spinToBinary s j =
          Q i j * s i * s j / 4 + Q i j * s i / 4 + Q i j * s j / 4 + Q i j / 4 := by
      intro i j
      rw [spinToBinary_apply, spinToBinary_apply]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
  have h2 : -(∑ i : ι, ∑ j : ι, quboToIsingWeight Q i j * s i * s j) =
      ∑ i : ι, ∑ j : ι, Q i j * s i * s j / 4 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [quboToIsingWeight, Matrix.of_apply]
    ring
  have h3 : -(∑ i : ι, quboToIsingField Q i * s i) =
      (∑ i : ι, ∑ j : ι, Q i j * s i / 4) + ∑ i : ι, ∑ j : ι, Q i j * s j / 4 := by
    have hstep : -(∑ i : ι, quboToIsingField Q i * s i) =
        (∑ i : ι, ∑ j : ι, Q i j * s i / 4) + ∑ i : ι, ∑ j : ι, Q j i * s i / 4 := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [quboToIsingField]
      rw [neg_div, neg_mul, neg_neg, Finset.sum_add_distrib, add_div, add_mul, Finset.sum_div,
        Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hstep]
    congr 1
    rw [Finset.sum_comm]
  have h4 : (∑ i : ι, ∑ j : ι, Q i j / 4) = (∑ i : ι, ∑ j : ι, Q i j) / 4 := by
    simp_rw [← Finset.sum_div]
  rw [h1, h2, h4]
  linarith [h3]

/-- **Converse QUBO / Ising minimizer equivalence**:
a vector `b` minimizes `quboEnergy Q` over `{0, 1}^ι` if and only if `binaryToSpin b`
minimizes the induced Ising Hamiltonian over `{-1, 1}^ι`. -/
theorem qubo_min_iff_ising_min (Q : Matrix ι ι ℝ) (b : ι → ℝ) :
    (∀ b' : ι → ℝ, IsBinaryVector b' → quboEnergy Q b ≤ quboEnergy Q b') ↔
      (∀ s' : ι → ℝ, IsSpinVector s' →
        isingEnergy (quboToIsingWeight Q) (quboToIsingField Q) (binaryToSpin b) ≤
          isingEnergy (quboToIsingWeight Q) (quboToIsingField Q) s') := by
  have hb_eq : quboEnergy Q b =
      isingEnergy (quboToIsingWeight Q) (quboToIsingField Q) (binaryToSpin b) +
        quboToIsingConst Q := by
    simpa [spinToBinary_binaryToSpin] using quboEnergy_spinToBinary Q (binaryToSpin b)
  constructor
  · intro hmin s' hs'
    have hle := hmin (spinToBinary s') hs'.spinToBinary
    rw [hb_eq, quboEnergy_spinToBinary Q s'] at hle
    linarith
  · intro hmin b' hb'
    have hle := hmin (binaryToSpin b') hb'.binaryToSpin
    have hb'_eq : quboEnergy Q b' =
        isingEnergy (quboToIsingWeight Q) (quboToIsingField Q) (binaryToSpin b') +
          quboToIsingConst Q := by
      simpa [spinToBinary_binaryToSpin] using quboEnergy_spinToBinary Q (binaryToSpin b')
    linarith

/-- Every QUBO problem on a finite index type `ι` attains a global minimum on `{0, 1}^ι`. -/
theorem exists_qubo_minimizer (Q : Matrix ι ι ℝ) :
    ∃ x : ι → ℝ, IsBinaryVector x ∧ ∀ y : ι → ℝ, IsBinaryVector y →
      quboEnergy Q x ≤ quboEnergy Q y := by
  classical
  have hne : (Finset.univ : Finset (ι → Bool)).Nonempty := ⟨fun _ ↦ false, Finset.mem_univ _⟩
  obtain ⟨b₀, _, hb₀⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (ι → Bool))
      (fun b ↦ quboEnergy Q (boolToBinary (R := ℝ) b)) hne
  refine ⟨boolToBinary (R := ℝ) b₀, isBinaryVector_boolToBinary b₀, fun y hy ↦ ?_⟩
  obtain ⟨b, rfl⟩ := exists_boolToBinary_eq hy
  exact hb₀ b (Finset.mem_univ b)

/-- Every Ising Hamiltonian on a finite index type `ι` attains a global minimum on `{-1, 1}^ι`. -/
theorem exists_ising_minimizer (w : Matrix ι ι ℝ) (h : ι → ℝ) :
    ∃ s : ι → ℝ, IsSpinVector s ∧ ∀ s' : ι → ℝ, IsSpinVector s' →
      isingEnergy w h s ≤ isingEnergy w h s' := by
  classical
  obtain ⟨b₀, hb₀, hmin⟩ := exists_qubo_minimizer (isingToQuboMatrix w h)
  refine ⟨binaryToSpin b₀, hb₀.binaryToSpin, ?_⟩
  rw [ising_min_iff_qubo_min w h hb₀.binaryToSpin, spinToBinary_binaryToSpin]
  exact hmin

/-! ### 4. Concrete Non-Degenerate Witness -/

/-- Non-degenerate 2-spin ferromagnetic Ising witness (`w = [[0, 1], [1, 0]]`, `h = (1/2, 0)`):
the spin configuration `(1, 1)` minimizes the Ising energy at `-5/2`, and its binary image `(1, 1)`
minimizes the converted QUBO energy. -/
theorem witness_ising_qubo_fin_two :
    let w : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let h : Fin 2 → ℝ := ![1 / 2, 0]
    let s₀ : Fin 2 → ℝ := ![1, 1]
    w.IsSymm ∧ IsSpinVector s₀ ∧ isingEnergy w h s₀ = -(5 / 2) ∧
      (∀ s' : Fin 2 → ℝ, IsSpinVector s' → isingEnergy w h s₀ ≤ isingEnergy w h s') ∧
      (∀ b' : Fin 2 → ℝ, IsBinaryVector b' →
        quboEnergy (isingToQuboMatrix w h) (spinToBinary s₀) ≤
          quboEnergy (isingToQuboMatrix w h) b') := by
  intro w h s₀
  have hw : w.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w]
  have hs₀ : IsSpinVector s₀ := by
    intro i
    fin_cases i <;> right <;> rfl
  have hval : isingEnergy w h s₀ = -(5 / 2) := by
    simp only [isingEnergy, w, h, s₀, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue]
    norm_num
  have hmin : ∀ s' : Fin 2 → ℝ, IsSpinVector s' → isingEnergy w h s₀ ≤ isingEnergy w h s' := by
    intro s' hs'
    rw [hval]
    simp only [isingEnergy, w, h, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue]
    rcases hs' 0 with h0 | h0 <;> rcases hs' 1 with h1 | h1 <;>
      simp only [h0, h1] <;> norm_num
  exact ⟨hw, hs₀, hval, hmin, (ising_min_iff_qubo_min w h hs₀).mp hmin⟩

end IsingQuboEquiv

end Papers.arxiv_2311_05196
