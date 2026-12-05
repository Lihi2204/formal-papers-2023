module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Goldwurm, Marco Vignati,
   "Large deviation properties for pattern statistics in primitive rational models",
   arXiv:2306.07877, https://arxiv.org/abs/2306.07877, DOI:
   https://doi.org/10.1016/j.tcs.2024.115055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Binary Rational Stochastic Models and Exponential Tilting

This module formalizes Section 3 and the exponential tilting setup of Section 5 of
Massimiliano Goldwurm and Marco Vignati, *Large deviation properties for pattern statistics
in primitive rational models* (`arXiv:2306.07877`):

1. **Linear representations of rational formal series** (`RationalLinearRep`):
   a nonnegative tuple `(ξ, A, B, η)` of dimension `m` over the binary alphabet `{a, b}`
   (modeled by `Bool`, with `true` for `a` and `false` for `b`), defining the monoid morphism
   `wordMatrix : List Bool → Matrix (Fin m) (Fin m) ℝ`, the formal series weight
   `seriesWeight w = ξ ⬝ᵥ (wordMatrix w *ᵥ η)`, and total length-`n` weight
   `totalWeight n = ξ ⬝ᵥ ((A + B)^n *ᵥ η)`.
2. **Admissibility and symbol statistics** (`RationalLinearRep.IsAdmissible`,
   `RationalLinearRep.symbolProb`, `RationalLinearRep.symbolMeasure`):
   standing nondegeneracy (`A ≠ 0`, `B ≠ 0`, and existence of a positive-weight word of every
   positive length `n ≥ 1`), the probability distribution of `Y_n = |w|_a`, its exact
   polynomial coefficient formula `p_n(k) = [x^k] ξ'(Ax + B)^n η / ξ'(A + B)^n η`
   (`symbolProb_eq_weightPoly_coeff_div`), and the moment generating function
   `Ψ_n(z) = h_n(z) / h_n(0)` (`mgf_eq_sum`), together with the exact derivative formulas
   for the mean and variance (`mean_eq_deriv_hFunReal_div`,
   `variance_eq_deriv_deriv_hFunReal_div`).
3. **Exponential tilting** (`RationalLinearRep.tilt`):
   for `t ∈ ℝ`, the tilted representation `(ξ, e^t A, B, η)` preserves admissibility and
   satisfies the exact Esscher tilting identity
   `p_n(k) = (R.tilt t).symbolProb n k * (h_n(t) / h_n(0)) / exp (t * k)`
   (`symbolProb_eq_tilt`).
4. **Concrete intended-domain witnesses**:
   `finTwoFibonacciRep` (primitive Fibonacci transition model) and `finTwoMarkovRep`
   (primitive Markov transition model where both `A` and `B` have positive eigenvalues).

## Main declarations

* `RationalLinearRep`, `RationalLinearRep.wordMatrix`, `RationalLinearRep.seriesWeight`,
  `RationalLinearRep.totalMatrix`, `RationalLinearRep.totalWeight`,
  `RationalLinearRep.sum_seriesWeight_eq_totalWeight`, `RationalLinearRep.IsAdmissible`
* `RationalLinearRep.wordProb`, `RationalLinearRep.symbolProb`, `RationalLinearRep.symbolMeasure`,
  `RationalLinearRep.isProbabilityMeasure_symbolMeasure`, `RationalLinearRep.weightPoly`,
  `RationalLinearRep.symbolProb_eq_weightPoly_coeff_div`
* `RationalLinearRep.complexWeightedMatrix`, `RationalLinearRep.realWeightedMatrix`,
  `RationalLinearRep.hFun`, `RationalLinearRep.hFunReal`, `RationalLinearRep.mgf`,
  `RationalLinearRep.mgf_eq_sum`, `RationalLinearRep.mean_eq_deriv_hFunReal_div`,
  `RationalLinearRep.variance_eq_deriv_deriv_hFunReal_div`
* `RationalLinearRep.tilt`, `RationalLinearRep.IsAdmissible.tilt`,
  `RationalLinearRep.symbolProb_eq_tilt`
* `finTwoFibonacciRep`, `finTwoMarkovRep`

## Source correspondence

Corresponds to Section 3 (lines 317–389) and Section 5 tilting setup (lines 474–477, 600–608)
of `main.tex`:
* Linear representation & formal series (lines 319–355): `RationalLinearRep`, `wordMatrix`,
  `seriesWeight`, `totalWeight`, `sum_seriesWeight_eq_totalWeight`, `IsAdmissible`, `wordProb`.
* Equation `\label{probipsilon}` (lines 367–373): `weightPoly`, `weightPoly_coeff`,
  `symbolProb_eq_weightPoly_coeff_div`.
* Equation `\label{fgenmom}` & mean/variance formulas (lines 377–388): `hFun`, `hFunReal`,
  `mgf`, `mgf_eq_sum`, `mean_eq_deriv_hFunReal_div`, `variance_eq_deriv_deriv_hFunReal_div`.
* Tilted model `Y_n(t)` and equation `\label{probycontau}` (lines 474–477, 604–607):
  `tilt`, `IsAdmissible.tilt`, `symbolProb_eq_tilt`, `tilt_hFun`, `tilt_mgf`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial ProbabilityTheory Real Set Topology
open scoped Matrix BigOperators

namespace Papers.arxiv_2306_07877

/-! ### 1. Linear Representations of Binary Rational Formal Series -/

/-- A nonnegative linear representation `(ξ, A, B, η)` of dimension `m` over the binary alphabet
`{a, b}` (represented by `Bool`, with `true` for `a` and `false` for `b`), defining the rational
formal series `(r, w) = ξ' μ(w) η`. -/
@[ext]
structure RationalLinearRep (m : ℕ) where
  /-- Initial state weight vector `ξ ∈ ℝ₊^m`. -/
  init : Fin m → ℝ
  /-- Transition weight matrix `A ∈ ℝ₊^{m × m}` for symbol `a = true`. -/
  matA : Matrix (Fin m) (Fin m) ℝ
  /-- Transition weight matrix `B ∈ ℝ₊^{m × m}` for symbol `b = false`. -/
  matB : Matrix (Fin m) (Fin m) ℝ
  /-- Final state weight vector `η ∈ ℝ₊^m`. -/
  final : Fin m → ℝ
  /-- Entrywise nonnegativity of `ξ`. -/
  init_nonneg : ∀ i, 0 ≤ init i
  /-- Entrywise nonnegativity of `A`. -/
  matA_nonneg : ∀ i j, 0 ≤ matA i j
  /-- Entrywise nonnegativity of `B`. -/
  matB_nonneg : ∀ i j, 0 ≤ matB i j
  /-- Entrywise nonnegativity of `η`. -/
  final_nonneg : ∀ i, 0 ≤ final i

namespace RationalLinearRep

variable {m : ℕ} (R : RationalLinearRep m)

/-- The matrix morphism `μ : {a, b}^* → ℝ₊^{m × m}` generated by `μ(a) = A` and `μ(b) = B`. -/
def wordMatrix : List Bool → Matrix (Fin m) (Fin m) ℝ
  | [] => 1
  | true :: w => R.matA * wordMatrix w
  | false :: w => R.matB * wordMatrix w

@[simp, grind =]
theorem wordMatrix_nil : R.wordMatrix [] = 1 := rfl

@[simp, grind =]
theorem wordMatrix_cons_true (w : List Bool) : R.wordMatrix (true :: w) = R.matA * R.wordMatrix w :=
  rfl

@[simp, grind =]
theorem wordMatrix_cons_false (w : List Bool) :
    R.wordMatrix (false :: w) = R.matB * R.wordMatrix w := rfl

/-- `wordMatrix` is a monoid homomorphism from `List Bool` (under `++`) to matrices. -/
theorem wordMatrix_append (u v : List Bool) :
    R.wordMatrix (u ++ v) = R.wordMatrix u * R.wordMatrix v := by
  induction u with
  | nil => simp
  | cons c u ih =>
    cases c <;> simp [ih, Matrix.mul_assoc]

/-- Every entry of `R.wordMatrix w` is nonnegative. -/
theorem wordMatrix_nonneg (w : List Bool) (i j : Fin m) : 0 ≤ R.wordMatrix w i j := by
  induction w generalizing i j with
  | nil =>
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  | cons c w ih =>
    cases c
    · rw [wordMatrix_cons_false, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (R.matB_nonneg i k) (ih k j)
    · rw [wordMatrix_cons_true, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (R.matA_nonneg i k) (ih k j)

/-- The rational formal series value `(r, w) = ξ' μ(w) η`. -/
def seriesWeight (w : List Bool) : ℝ :=
  R.init ⬝ᵥ (R.wordMatrix w *ᵥ R.final)

/-- Definitional unfolding of `seriesWeight`. -/
theorem seriesWeight_def (w : List Bool) :
    R.seriesWeight w = R.init ⬝ᵥ (R.wordMatrix w *ᵥ R.final) := rfl

/-- The series weight `(r, w)` is nonnegative for every word `w`. -/
theorem seriesWeight_nonneg (w : List Bool) : 0 ≤ R.seriesWeight w := by
  rw [seriesWeight_def, dotProduct]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (R.init_nonneg i) ?_
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (R.wordMatrix_nonneg w i j) (R.final_nonneg j)

/-- The total transition matrix `A + B`. -/
def totalMatrix : Matrix (Fin m) (Fin m) ℝ :=
  R.matA + R.matB

/-- Definitional unfolding of `totalMatrix`. -/
theorem totalMatrix_def : R.totalMatrix = R.matA + R.matB := rfl

/-- Every entry of `R.totalMatrix` is nonnegative. -/
theorem totalMatrix_nonneg (i j : Fin m) : 0 ≤ R.totalMatrix i j :=
  add_nonneg (R.matA_nonneg i j) (R.matB_nonneg i j)

/-- The total weight `ξ' (A + B)^n η` of all words of length `n`. -/
def totalWeight (n : ℕ) : ℝ :=
  R.init ⬝ᵥ ((R.totalMatrix ^ n) *ᵥ R.final)

/-- Definitional unfolding of `totalWeight`. -/
theorem totalWeight_def (n : ℕ) :
    R.totalWeight n = R.init ⬝ᵥ ((R.totalMatrix ^ n) *ᵥ R.final) := rfl

/-- Matrix-level sum identity: `∑_{w ∈ {a, b}^n} μ(w) = (A + B)^n`. -/
theorem sum_wordMatrix_eq_totalMatrix_pow (n : ℕ) :
    ∑ w : Fin n → Bool, R.wordMatrix (List.ofFn w) = R.totalMatrix ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext w; simp [funext_iff]
    rw [huniv, Finset.sum_singleton]
    simp
  | succ n ih =>
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun w ↦ (w 0, fun i ↦ w i.succ)
        left_inv := fun ⟨b, w⟩ ↦ by ext <;> simp
        right_inv := fun w ↦ by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Fintype.sum_equiv e (fun p ↦ R.wordMatrix (List.ofFn (e p)))
      (fun w ↦ R.wordMatrix (List.ofFn w)) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hcons (b : Bool) (w : Fin n → Bool) :
        List.ofFn (e (b, w)) = b :: List.ofFn w := by
      simp [e, List.ofFn_succ]
    simp_rw [hcons, wordMatrix_cons_true, wordMatrix_cons_false, ← Matrix.mul_sum, ih]
    rw [pow_succ', totalMatrix_def, Matrix.add_mul]

/-- Scalar-level sum identity: `∑_{w ∈ {a, b}^n} (r, w) = ξ' (A + B)^n η`. -/
theorem sum_seriesWeight_eq_totalWeight (n : ℕ) :
    ∑ w : Fin n → Bool, R.seriesWeight (List.ofFn w) = R.totalWeight n := by
  simp only [seriesWeight_def, totalWeight_def, ← R.sum_wordMatrix_eq_totalMatrix_pow n]
  simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]

/-- `R.totalWeight n` is nonnegative for every `n`. -/
theorem totalWeight_nonneg (n : ℕ) : 0 ≤ R.totalWeight n := by
  rw [← R.sum_seriesWeight_eq_totalWeight n]
  exact Finset.sum_nonneg fun w _ ↦ R.seriesWeight_nonneg _

/-- Existence of a positive-weight word of length `n` is equivalent to `0 < R.totalWeight n`. -/
theorem exists_pos_seriesWeight_iff_totalWeight_pos (n : ℕ) :
    (∃ w : List Bool, w.length = n ∧ 0 < R.seriesWeight w) ↔ 0 < R.totalWeight n := by
  rw [← R.sum_seriesWeight_eq_totalWeight n]
  constructor
  · rintro ⟨w, hlen, hw⟩
    let f : Fin n → Bool := fun i ↦ w[i.1]'(by omega)
    have hof : List.ofFn f = w := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        simp [f]
    refine Finset.sum_pos' (fun g _ ↦ R.seriesWeight_nonneg _) ⟨f, Finset.mem_univ f, ?_⟩
    rwa [hof]
  · intro hsum
    by_contra hnone
    push Not at hnone
    have hzero : ∑ w : Fin n → Bool, R.seriesWeight (List.ofFn w) = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ le_antisymm ?_ (R.seriesWeight_nonneg _)
      exact hnone (List.ofFn w) (List.length_ofFn)
    linarith

/-- Standing nondegeneracy assumptions (Section 3, lines 339–342) on a linear representation
`R = (ξ, A, B, η)`: both `A` and `B` are nonzero matrices, and for every positive length `n ≥ 1`
there is a word of length `n` with strictly positive series weight. -/
structure IsAdmissible (R : RationalLinearRep m) : Prop where
  /-- The transition matrix `A` for symbol `a` is nonzero. -/
  matA_ne_zero : R.matA ≠ 0
  /-- The transition matrix `B` for symbol `b` is nonzero. -/
  matB_ne_zero : R.matB ≠ 0
  /-- For every positive length `n ≥ 1`, some word of length `n` has strictly positive weight. -/
  exists_pos_word : ∀ n : ℕ, 0 < n → ∃ w : List Bool, w.length = n ∧ 0 < R.seriesWeight w

theorem IsAdmissible.totalWeight_pos {R : RationalLinearRep m} (hR : R.IsAdmissible) {n : ℕ}
    (hn : 0 < n) : 0 < R.totalWeight n :=
  (R.exists_pos_seriesWeight_iff_totalWeight_pos n).mp (hR.exists_pos_word n hn)

theorem IsAdmissible.init_ne_zero {R : RationalLinearRep m} (hR : R.IsAdmissible) :
    R.init ≠ 0 := by
  intro h0
  have h1 := hR.totalWeight_pos zero_lt_one
  rw [totalWeight_def, h0, zero_dotProduct] at h1
  exact lt_irrefl 0 h1

theorem IsAdmissible.final_ne_zero {R : RationalLinearRep m} (hR : R.IsAdmissible) :
    R.final ≠ 0 := by
  intro h0
  have h1 := hR.totalWeight_pos zero_lt_one
  rw [totalWeight_def, h0, Matrix.mulVec_zero, dotProduct_zero] at h1
  exact lt_irrefl 0 h1

theorem IsAdmissible.nonempty_fin {R : RationalLinearRep m} (hR : R.IsAdmissible) :
    Nonempty (Fin m) := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have h0 : R.init = 0 := funext fun i ↦ isEmptyElim i
  exact hR.init_ne_zero h0

theorem IsAdmissible.dim_pos {R : RationalLinearRep m} (hR : R.IsAdmissible) : 0 < m :=
  Fin.pos hR.nonempty_fin.some

/-! ### 2. Word Probabilities, Symbol Statistics `Y_n`, and Polynomial Coefficient Formula -/

/-- Probability of generating the length-`n` word `w` under the rational stochastic model `R`. -/
noncomputable def wordProb (n : ℕ) (w : Fin n → Bool) : ℝ :=
  R.seriesWeight (List.ofFn w) / R.totalWeight n

theorem wordProb_def (n : ℕ) (w : Fin n → Bool) :
    R.wordProb n w = R.seriesWeight (List.ofFn w) / R.totalWeight n := rfl

theorem wordProb_nonneg (n : ℕ) (w : Fin n → Bool) : 0 ≤ R.wordProb n w :=
  div_nonneg (R.seriesWeight_nonneg _) (R.totalWeight_nonneg n)

theorem sum_wordProb_eq_one {n : ℕ} (hn : 0 < R.totalWeight n) :
    ∑ w : Fin n → Bool, R.wordProb n w = 1 := by
  simp only [wordProb_def, ← Finset.sum_div, R.sum_seriesWeight_eq_totalWeight n]
  exact div_self hn.ne'

/-- Probability `p_n(k) = Pr(Y_n = k)` that a random length-`n` word contains `k` occurrences
of symbol `a = true`. -/
noncomputable def symbolProb (n k : ℕ) : ℝ :=
  (∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ (List.ofFn w).count true = k),
    R.seriesWeight (List.ofFn w)) / R.totalWeight n

theorem symbolProb_def (n k : ℕ) :
    R.symbolProb n k =
      (∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ (List.ofFn w).count true = k),
        R.seriesWeight (List.ofFn w)) / R.totalWeight n := rfl

theorem symbolProb_nonneg (n k : ℕ) : 0 ≤ R.symbolProb n k :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ R.seriesWeight_nonneg _) (R.totalWeight_nonneg n)

theorem symbolProb_eq_zero_of_lt {n k : ℕ} (hk : n < k) : R.symbolProb n k = 0 := by
  rw [symbolProb_def]
  have hempty : Finset.univ.filter (fun w : Fin n → Bool ↦ (List.ofFn w).count true = k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro w _ heq
    have hle : (List.ofFn w).count true ≤ (List.ofFn w).length := List.count_le_length
    rw [List.length_ofFn] at hle
    omega
  rw [hempty, Finset.sum_empty, zero_div]

theorem sum_symbolProb_eq_one {n : ℕ} (hn : 0 < R.totalWeight n) :
    ∑ k ∈ Finset.range (n + 1), R.symbolProb n k = 1 := by
  simp only [symbolProb_def, ← Finset.sum_div]
  have hpart : ∑ k ∈ Finset.range (n + 1),
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ (List.ofFn w).count true = k),
        R.seriesWeight (List.ofFn w) = ∑ w : Fin n → Bool, R.seriesWeight (List.ofFn w) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : Fin n → Bool ↦ (List.ofFn w).count true)
      (t := Finset.range (n + 1))]
    intro w _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hle := List.count_le_length (a := true) (l := List.ofFn w)
    rwa [List.length_ofFn] at hle
  rw [hpart, R.sum_seriesWeight_eq_totalWeight n, div_self hn.ne']

/-- The canonical discrete probability measure on `ℕ` representing the law of `Y_n`. -/
noncomputable def symbolMeasure (n : ℕ) : Measure ℕ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (R.symbolProb n k) • Measure.dirac k

theorem symbolMeasure_def (n : ℕ) :
    R.symbolMeasure n =
      Measure.sum fun k : ℕ ↦ ENNReal.ofReal (R.symbolProb n k) • Measure.dirac k := rfl

@[simp]
theorem symbolMeasure_apply_singleton (n k : ℕ) :
    R.symbolMeasure n {k} = ENNReal.ofReal (R.symbolProb n k) := by
  rw [symbolMeasure_def, Measure.sum_apply _ (measurableSet_singleton k)]
  rw [tsum_eq_single k]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton k)]
  · intro j hjk
    simp [Measure.dirac_apply' _ (measurableSet_singleton k), Ne.symm hjk]

@[simp]
theorem symbolMeasure_real_singleton (n k : ℕ) :
    (R.symbolMeasure n).real {k} = R.symbolProb n k := by
  rw [Measure.real, symbolMeasure_apply_singleton, ENNReal.toReal_ofReal (R.symbolProb_nonneg n k)]

theorem symbolMeasure_univ {n : ℕ} (hn : 0 < R.totalWeight n) :
    R.symbolMeasure n Set.univ = 1 := by
  rw [symbolMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hzero : ∀ k ∉ Finset.range (n + 1),
      (ENNReal.ofReal (R.symbolProb n k) • Measure.dirac k) Set.univ = 0 := fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    simp [R.symbolProb_eq_zero_of_lt (Nat.lt_of_succ_le hk)]
  rw [tsum_eq_sum hzero]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ R.symbolProb_nonneg n k),
    R.sum_symbolProb_eq_one hn, ENNReal.ofReal_one]

/-- When `0 < R.totalWeight n`, `R.symbolMeasure n` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_symbolMeasure {n : ℕ} (hn : 0 < R.totalWeight n) :
    IsProbabilityMeasure (R.symbolMeasure n) :=
  ⟨R.symbolMeasure_univ hn⟩

theorem symbolMeasure_apply_set (n : ℕ) (S : Set ℕ) [DecidablePred (· ∈ S)] :
    R.symbolMeasure n S =
      ∑ k ∈ (Finset.range (n + 1)).filter (· ∈ S), ENNReal.ofReal (R.symbolProb n k) := by
  rw [symbolMeasure_def, Measure.sum_apply _ MeasurableSet.of_discrete]
  have hzero : ∀ k ∉ Finset.range (n + 1),
      (ENNReal.ofReal (R.symbolProb n k) • Measure.dirac k) S = 0 := fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    simp [R.symbolProb_eq_zero_of_lt (Nat.lt_of_succ_le hk)]
  rw [tsum_eq_sum hzero]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_filter]

theorem symbolMeasure_real_set (n : ℕ) (S : Set ℕ) [DecidablePred (· ∈ S)] :
    (R.symbolMeasure n).real S =
      ∑ k ∈ (Finset.range (n + 1)).filter (· ∈ S), R.symbolProb n k := by
  rw [Measure.real, symbolMeasure_apply_set,
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ R.symbolProb_nonneg n k),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ R.symbolProb_nonneg n k)]

theorem symbolMeasure_map_natCast_real_Iic (n : ℕ) (y : ℝ) :
    ((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real (Iic y) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) ≤ y), R.symbolProb n k := by
  rw [Measure.real, Measure.map_apply (by fun_prop) measurableSet_Iic]
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Iic y = {k : ℕ | (k : ℝ) ≤ y} := rfl
  rw [hpre]
  simpa only [Measure.real, Set.mem_ofPred_eq] using
    R.symbolMeasure_real_set n {k : ℕ | (k : ℝ) ≤ y}

theorem symbolMeasure_map_natCast_real_Ici (n : ℕ) (y : ℝ) :
    ((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real (Ici y) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ y ≤ (k : ℝ)), R.symbolProb n k := by
  rw [Measure.real, Measure.map_apply (by fun_prop) measurableSet_Ici]
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Ici y = {k : ℕ | y ≤ (k : ℝ)} := rfl
  rw [hpre]
  simpa only [Measure.real, Set.mem_ofPred_eq] using
    R.symbolMeasure_real_set n {k : ℕ | y ≤ (k : ℝ)}

theorem symbolMeasure_map_natCast_real_Icc (n : ℕ) (a b : ℝ) :
    ((R.symbolMeasure n).map (Nat.cast : ℕ → ℝ)).real (Icc a b) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b),
        R.symbolProb n k := by
  rw [Measure.real, Measure.map_apply (by fun_prop) measurableSet_Icc]
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Icc a b = {k : ℕ | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b} := rfl
  rw [hpre]
  simpa only [Measure.real, Set.mem_ofPred_eq] using
    R.symbolMeasure_real_set n {k : ℕ | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b}

/-- Every function `f : ℕ → E` is integrable against `R.symbolMeasure n` (finitely supported). -/
theorem integrable_symbolMeasure {E : Type*} [NormedAddCommGroup E] (n : ℕ) (f : ℕ → E) :
    Integrable f (R.symbolMeasure n) := by
  rw [symbolMeasure_def]
  refine integrable_sum_measure ?_ ?_
  · intro k
    refine (integrable_dirac (a := k) (f := f) (by simp)).smul_measure ?_
    simp
  · have hzero : ∀ k ∉ Finset.range (n + 1),
        ∫ x, ‖f x‖ ∂(ENNReal.ofReal (R.symbolProb n k) • Measure.dirac k) = 0 := fun k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      simp [R.symbolProb_eq_zero_of_lt (Nat.lt_of_succ_le hk)]
    exact summable_of_ne_finset_zero hzero

/-- Integral of any function `f : ℕ → E` against `R.symbolMeasure n` as a finite sum. -/
theorem integral_symbolMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n : ℕ) (f : ℕ → E) :
    ∫ k : ℕ, f k ∂(R.symbolMeasure n) =
      ∑ k ∈ Finset.range (n + 1), R.symbolProb n k • f k := by
  have hint := R.integrable_symbolMeasure n f
  rw [symbolMeasure_def] at hint ⊢
  rw [integral_sum_measure hint]
  have hzero : ∀ k ∉ Finset.range (n + 1),
      ∫ x, f x ∂(ENNReal.ofReal (R.symbolProb n k) • Measure.dirac k) = 0 := fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    simp [R.symbolProb_eq_zero_of_lt (Nat.lt_of_succ_le hk)]
  rw [tsum_eq_sum hzero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (R.symbolProb_nonneg n k)]

/-- The polynomial matrix `(A x + B)^n` over `Polynomial ℝ`. -/
noncomputable def polyMatrix (n : ℕ) : Matrix (Fin m) (Fin m) (Polynomial ℝ) :=
  ((Polynomial.X : Polynomial ℝ) • R.matA.map Polynomial.C + R.matB.map Polynomial.C) ^ n

/-- The generating polynomial `ξ' (A x + B)^n η ∈ ℝ[x]`. -/
noncomputable def weightPoly (n : ℕ) : Polynomial ℝ :=
  (Polynomial.C ∘ R.init) ⬝ᵥ (R.polyMatrix n *ᵥ (Polynomial.C ∘ R.final))

theorem weightPoly_def (n : ℕ) :
    R.weightPoly n =
      (Polynomial.C ∘ R.init) ⬝ᵥ (R.polyMatrix n *ᵥ (Polynomial.C ∘ R.final)) := rfl

private lemma polyMatrix_eq_sum (n : ℕ) :
    R.polyMatrix n =
      ∑ w : Fin n → Bool,
        (Polynomial.X : Polynomial ℝ) ^ ((List.ofFn w).count true) •
          (R.wordMatrix (List.ofFn w)).map Polynomial.C := by
  induction n with
  | zero =>
    rw [polyMatrix, pow_zero]
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext w; simp [funext_iff]
    rw [huniv, Finset.sum_singleton]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.one_apply_ne hij]
  | succ n ih =>
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun w ↦ (w 0, fun i ↦ w i.succ)
        left_inv := fun ⟨b, w⟩ ↦ by ext <;> simp
        right_inv := fun w ↦ by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp }
    rw [polyMatrix, pow_succ', ← polyMatrix, ih, Matrix.add_mul]
    rw [← Fintype.sum_equiv e
      (fun p ↦ (Polynomial.X : Polynomial ℝ) ^ ((List.ofFn (e p)).count true) •
        (R.wordMatrix (List.ofFn (e p))).map Polynomial.C)
      (fun w ↦ (Polynomial.X : Polynomial ℝ) ^ ((List.ofFn w).count true) •
        (R.wordMatrix (List.ofFn w)).map Polynomial.C)
      (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hcons (b : Bool) (w : Fin n → Bool) :
        List.ofFn (e (b, w)) = b :: List.ofFn w := by simp [e, List.ofFn_succ]
    have hcount_t (w : Fin n → Bool) :
        (List.ofFn (e (true, w))).count true = (List.ofFn w).count true + 1 := by
      rw [hcons, List.count_cons]; simp
    have hcount_f (w : Fin n → Bool) :
        (List.ofFn (e (false, w))).count true = (List.ofFn w).count true := by
      rw [hcons, List.count_cons]; simp
    simp_rw [hcount_t, hcount_f, hcons, wordMatrix_cons_true, wordMatrix_cons_false]
    rw [Matrix.mul_sum, Matrix.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ',
        Matrix.map_mul (f := Polynomial.C)]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.map_mul (f := Polynomial.C)]

/-- The `k`-th coefficient of `ξ' (A x + B)^n η` equals the total weight of length-`n` words
with `k` occurrences of `a`. -/
theorem weightPoly_coeff (n k : ℕ) :
    (R.weightPoly n).coeff k =
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ (List.ofFn w).count true = k),
        R.seriesWeight (List.ofFn w) := by
  have hpoly : R.weightPoly n =
      ∑ w : Fin n → Bool,
        Polynomial.C (R.seriesWeight (List.ofFn w)) *
          Polynomial.X ^ ((List.ofFn w).count true) := by
    rw [weightPoly_def, R.polyMatrix_eq_sum n]
    simp only [dotProduct, Matrix.mulVec, Function.comp_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    calc ∑ i : Fin m, Polynomial.C (R.init i) *
            ∑ j : Fin m, (∑ x : Fin n → Bool,
              Polynomial.X ^ (List.ofFn x).count true *
                Polynomial.C (R.wordMatrix (List.ofFn x) i j)) * Polynomial.C (R.final j)
        = ∑ i : Fin m, ∑ j : Fin m, ∑ x : Fin n → Bool,
            Polynomial.C (R.init i) *
              (Polynomial.X ^ (List.ofFn x).count true *
                Polynomial.C (R.wordMatrix (List.ofFn x) i j) * Polynomial.C (R.final j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ i : Fin m, ∑ x : Fin n → Bool, ∑ j : Fin m,
            Polynomial.C (R.init i) *
              (Polynomial.X ^ (List.ofFn x).count true *
                Polynomial.C (R.wordMatrix (List.ofFn x) i j) * Polynomial.C (R.final j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ x : Fin n → Bool, ∑ i : Fin m, ∑ j : Fin m,
            Polynomial.C (R.init i) *
              (Polynomial.X ^ (List.ofFn x).count true *
                Polynomial.C (R.wordMatrix (List.ofFn x) i j) * Polynomial.C (R.final j)) :=
          Finset.sum_comm
      _ = ∑ x : Fin n → Bool,
            Polynomial.C (R.seriesWeight (List.ofFn x)) *
              Polynomial.X ^ (List.ofFn x).count true := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [seriesWeight_def, dotProduct, Matrix.mulVec, map_sum, map_mul,
            Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpoly]
  change (Polynomial.lcoeff ℝ k) (∑ w : Fin n → Bool,
      Polynomial.C (R.seriesWeight (List.ofFn w)) * Polynomial.X ^ ((List.ofFn w).count true)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [eq_comm]

/-- Equation `\label{probipsilon}`: `p_n(k) = [x^k] ξ' (A x + B)^n η / ξ' (A + B)^n η`. -/
theorem symbolProb_eq_weightPoly_coeff_div (n k : ℕ) :
    R.symbolProb n k = (R.weightPoly n).coeff k / R.totalWeight n := by
  rw [symbolProb_def, weightPoly_coeff]

/-! ### 3. Moment Generating Function `Ψ_n(z)` and Mean / Variance Derivative Formulas -/

/-- The complex weighted transition matrix `A e^z + B`. -/
noncomputable def complexWeightedMatrix (z : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Complex.exp z • R.matA.map Complex.ofReal + R.matB.map Complex.ofReal

theorem complexWeightedMatrix_def (z : ℂ) :
    R.complexWeightedMatrix z =
      Complex.exp z • R.matA.map Complex.ofReal + R.matB.map Complex.ofReal := rfl

/-- The real weighted transition matrix `A e^t + B`. -/
noncomputable def realWeightedMatrix (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Real.exp t • R.matA + R.matB

theorem realWeightedMatrix_def (t : ℝ) :
    R.realWeightedMatrix t = Real.exp t • R.matA + R.matB := rfl

@[simp]
theorem realWeightedMatrix_zero : R.realWeightedMatrix 0 = R.totalMatrix := by
  simp [realWeightedMatrix_def, totalMatrix_def]

theorem realWeightedMatrix_nonneg (t : ℝ) (i j : Fin m) : 0 ≤ R.realWeightedMatrix t i j :=
  add_nonneg (mul_nonneg (Real.exp_pos t).le (R.matA_nonneg i j)) (R.matB_nonneg i j)

@[simp]
theorem complexWeightedMatrix_ofReal (t : ℝ) :
    R.complexWeightedMatrix (t : ℂ) = (R.realWeightedMatrix t).map Complex.ofReal := by
  ext i j
  simp [complexWeightedMatrix_def, realWeightedMatrix_def, Complex.ofReal_exp]

/-- The unnormalized complex moment generating function `h_n(z) = ξ' (A e^z + B)^n η`. -/
noncomputable def hFun (n : ℕ) (z : ℂ) : ℂ :=
  (Complex.ofReal ∘ R.init) ⬝ᵥ ((R.complexWeightedMatrix z ^ n) *ᵥ (Complex.ofReal ∘ R.final))

theorem hFun_def (n : ℕ) (z : ℂ) :
    R.hFun n z =
      (Complex.ofReal ∘ R.init) ⬝ᵥ
        ((R.complexWeightedMatrix z ^ n) *ᵥ (Complex.ofReal ∘ R.final)) := rfl

/-- The unnormalized real moment generating function `h_n(t) = ξ' (A e^t + B)^n η`. -/
noncomputable def hFunReal (n : ℕ) (t : ℝ) : ℝ :=
  R.init ⬝ᵥ ((R.realWeightedMatrix t ^ n) *ᵥ R.final)

theorem hFunReal_def (n : ℕ) (t : ℝ) :
    R.hFunReal n t = R.init ⬝ᵥ ((R.realWeightedMatrix t ^ n) *ᵥ R.final) := rfl

@[simp]
theorem hFunReal_zero (n : ℕ) : R.hFunReal n 0 = R.totalWeight n := by
  simp [hFunReal_def, totalWeight_def]

@[simp]
theorem hFun_ofReal (n : ℕ) (t : ℝ) : R.hFun n (t : ℂ) = (R.hFunReal n t : ℂ) := by
  rw [hFun_def, hFunReal_def, complexWeightedMatrix_ofReal]
  have hpow : ((R.realWeightedMatrix t).map Complex.ofReal) ^ n =
      (R.realWeightedMatrix t ^ n).map Complex.ofReal := by
    rw [← funext Complex.ofRealHom_eq_coe]
    exact (Matrix.map_pow (R.realWeightedMatrix t) Complex.ofRealHom n).symm
  rw [hpow]
  simp [dotProduct, Matrix.mulVec]

@[simp]
theorem hFun_zero (n : ℕ) : R.hFun n 0 = (R.totalWeight n : ℂ) := by
  simpa using R.hFun_ofReal n 0

/-- The complex moment generating function `Ψ_n(z) = h_n(z) / h_n(0)`. -/
noncomputable def mgf (n : ℕ) (z : ℂ) : ℂ :=
  R.hFun n z / R.hFun n 0

theorem mgf_def (n : ℕ) (z : ℂ) : R.mgf n z = R.hFun n z / R.hFun n 0 := rfl

/-- Complex evaluation of `weightPoly n` at `Complex.exp z` equals `hFun n z`. -/
theorem aeval_weightPoly_exp (n : ℕ) (z : ℂ) :
    Polynomial.aeval (Complex.exp z) (R.weightPoly n) = R.hFun n z := by
  have hmat : (R.polyMatrix n).map (Polynomial.aeval (Complex.exp z)) =
      R.complexWeightedMatrix z ^ n := by
    rw [polyMatrix]
    have hpow := Matrix.map_pow
      ((Polynomial.X : Polynomial ℝ) • R.matA.map Polynomial.C + R.matB.map Polynomial.C)
      (Polynomial.aeval (Complex.exp z)).toRingHom n
    have hbase : ((Polynomial.X : Polynomial ℝ) • R.matA.map Polynomial.C +
        R.matB.map Polynomial.C).map (Polynomial.aeval (Complex.exp z)) =
        R.complexWeightedMatrix z := by
      ext i j
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        complexWeightedMatrix_def, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
        Complex.coe_algebraMap]
    simpa [hbase] using hpow
  rw [weightPoly_def, hFun_def, ← hmat]
  simp [dotProduct, Matrix.mulVec, map_sum, map_mul]

/-- Exact finite-sum expansion of `h_n(z)`:
`h_n(z) = ∑_{k=0}^n ([x^k] ξ'(Ax + B)^n η) e^{z k}`. -/
theorem hFun_eq_sum_weightPoly_coeff (n : ℕ) (z : ℂ) :
    R.hFun n z =
      ∑ k ∈ Finset.range (n + 1), ((R.weightPoly n).coeff k : ℂ) * Complex.exp (z * (k : ℂ)) := by
  rw [← R.aeval_weightPoly_exp n z]
  have hdeg : (R.weightPoly n).natDegree ≤ n := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [R.weightPoly_coeff n k]
    have hempty : Finset.univ.filter (fun w : Fin n → Bool ↦ (List.ofFn w).count true = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _ heq
      have hle := List.count_le_length (a := true) (l := List.ofFn w)
      rw [List.length_ofFn] at hle
      omega
    rw [hempty, Finset.sum_empty]
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.smul_def, Complex.coe_algebraMap, ← Complex.exp_nat_mul]
  congr 2; ring

/-- Exact finite-sum expansion of `hFunReal n t`. -/
theorem hFunReal_eq_sum_weightPoly_coeff (n : ℕ) (t : ℝ) :
    R.hFunReal n t =
      ∑ k ∈ Finset.range (n + 1), (R.weightPoly n).coeff k * Real.exp (t * (k : ℝ)) := by
  have hC := R.hFun_eq_sum_weightPoly_coeff n (t : ℂ)
  rw [R.hFun_ofReal n t] at hC
  have hC' : (R.hFunReal n t : ℂ) =
      ((∑ k ∈ Finset.range (n + 1),
        (R.weightPoly n).coeff k * Real.exp (t * (k : ℝ)) : ℝ) : ℂ) := by
    rw [hC]
    push_cast
    rfl
  exact Complex.ofReal_injective hC'

/-- Equation `\label{fgenmom}`: `Ψ_n(z) = ∑_{k=0}^n p_n(k) e^{z k}`. -/
theorem mgf_eq_sum (n : ℕ) (z : ℂ) :
    R.mgf n z = ∑ k ∈ Finset.range (n + 1), (R.symbolProb n k : ℂ) * Complex.exp (z * (k : ℂ)) := by
  rw [mgf_def, hFun_eq_sum_weightPoly_coeff, hFun_zero, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [symbolProb_eq_weightPoly_coeff_div]
  push_cast
  ring

/-- Real MGF equals the expectation `∫ k, exp (t * k) ∂(R.symbolMeasure n)`. -/
theorem integral_exp_mul_symbolMeasure (n : ℕ) (t : ℝ) :
    ∫ k : ℕ, Real.exp (t * (k : ℝ)) ∂(R.symbolMeasure n) = R.hFunReal n t / R.totalWeight n := by
  rw [R.integral_symbolMeasure n, hFunReal_eq_sum_weightPoly_coeff, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, symbolProb_eq_weightPoly_coeff_div]
  ring

private lemma hasDerivAt_exp_mul_nat (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (s * (k : ℝ))) (Real.exp (t * (k : ℝ)) * (k : ℝ)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).mul_const (k : ℝ)).exp

private lemma hasDerivAt_hFunReal (n : ℕ) (t : ℝ) :
    HasDerivAt (R.hFunReal n)
      (∑ k ∈ Finset.range (n + 1), (R.weightPoly n).coeff k * (k : ℝ) * Real.exp (t * (k : ℝ)))
      t := by
  have heq : R.hFunReal n =
      fun s ↦ ∑ k ∈ Finset.range (n + 1), (R.weightPoly n).coeff k * Real.exp (s * (k : ℝ)) :=
    funext (R.hFunReal_eq_sum_weightPoly_coeff n)
  rw [heq]
  have hd : HasDerivAt
      (fun s ↦ ∑ k ∈ Finset.range (n + 1), (R.weightPoly n).coeff k * Real.exp (s * (k : ℝ)))
      (∑ k ∈ Finset.range (n + 1), (R.weightPoly n).coeff k * (Real.exp (t * (k : ℝ)) * (k : ℝ)))
      t :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_exp_mul_nat k t).const_mul _
  refine hd.congr_deriv ?_
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma hasDerivAt_deriv_hFunReal (n : ℕ) (t : ℝ) :
    HasDerivAt (deriv (R.hFunReal n))
      (∑ k ∈ Finset.range (n + 1),
        (R.weightPoly n).coeff k * (k : ℝ) ^ 2 * Real.exp (t * (k : ℝ)))
      t := by
  have heq : deriv (R.hFunReal n) =
      fun s ↦ ∑ k ∈ Finset.range (n + 1),
        (R.weightPoly n).coeff k * (k : ℝ) * Real.exp (s * (k : ℝ)) :=
    funext fun s ↦ (R.hasDerivAt_hFunReal n s).deriv
  rw [heq]
  have hd : HasDerivAt
      (fun s ↦ ∑ k ∈ Finset.range (n + 1),
        (R.weightPoly n).coeff k * (k : ℝ) * Real.exp (s * (k : ℝ)))
      (∑ k ∈ Finset.range (n + 1),
        (R.weightPoly n).coeff k * (k : ℝ) * (Real.exp (t * (k : ℝ)) * (k : ℝ)))
      t :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_exp_mul_nat k t).const_mul _
  refine hd.congr_deriv ?_
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact mean formula (Section 3, line 386): `E(Y_n) = h_n'(0) / h_n(0)`. -/
theorem mean_eq_deriv_hFunReal_div (n : ℕ) :
    ∫ k : ℕ, (k : ℝ) ∂(R.symbolMeasure n) = deriv (R.hFunReal n) 0 / R.hFunReal n 0 := by
  rw [R.integral_symbolMeasure n, (R.hasDerivAt_hFunReal n 0).deriv, hFunReal_zero, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, symbolProb_eq_weightPoly_coeff_div]
  simp [div_mul_eq_mul_div]

/-- Exact variance formula (Section 3, line 387):
`Var(Y_n) = h_n''(0) / h_n(0) - (h_n'(0) / h_n(0))^2`. -/
theorem variance_eq_deriv_deriv_hFunReal_div {n : ℕ} (hn : 0 < R.totalWeight n) :
    variance (Nat.cast : ℕ → ℝ) (R.symbolMeasure n) =
      deriv (deriv (R.hFunReal n)) 0 / R.hFunReal n 0 -
        (deriv (R.hFunReal n) 0 / R.hFunReal n 0) ^ 2 := by
  have : IsProbabilityMeasure (R.symbolMeasure n) := R.isProbabilityMeasure_symbolMeasure hn
  have hmem : MemLp (Nat.cast : ℕ → ℝ) 2 (R.symbolMeasure n) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    exact R.integrable_symbolMeasure n (fun k : ℕ ↦ (k : ℝ) ^ 2)
  rw [variance_eq_sub hmem, ← R.mean_eq_deriv_hFunReal_div n]
  congr 1
  change ∫ k : ℕ, (k : ℝ) ^ 2 ∂(R.symbolMeasure n) =
    deriv (deriv (R.hFunReal n)) 0 / R.hFunReal n 0
  rw [R.integral_symbolMeasure n, (R.hasDerivAt_deriv_hFunReal n 0).deriv, hFunReal_zero,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, symbolProb_eq_weightPoly_coeff_div]
  simp [div_mul_eq_mul_div]

/-! ### 4. Exponentially Tilted Linear Representation `R.tilt t` -/

/-- The exponentially tilted linear representation `(ξ, e^t A, B, η)` defining `Y_n(t)`. -/
noncomputable def tilt (t : ℝ) : RationalLinearRep m where
  init := R.init
  matA := Real.exp t • R.matA
  matB := R.matB
  final := R.final
  init_nonneg := R.init_nonneg
  matA_nonneg := fun i j ↦ mul_nonneg (Real.exp_pos t).le (R.matA_nonneg i j)
  matB_nonneg := R.matB_nonneg
  final_nonneg := R.final_nonneg

@[simp]
theorem tilt_init (t : ℝ) : (R.tilt t).init = R.init := rfl

@[simp]
theorem tilt_matA (t : ℝ) : (R.tilt t).matA = Real.exp t • R.matA := rfl

@[simp]
theorem tilt_matB (t : ℝ) : (R.tilt t).matB = R.matB := rfl

@[simp]
theorem tilt_final (t : ℝ) : (R.tilt t).final = R.final := rfl

@[simp]
theorem tilt_totalMatrix (t : ℝ) : (R.tilt t).totalMatrix = R.realWeightedMatrix t := rfl

@[simp]
theorem tilt_totalWeight (t : ℝ) (n : ℕ) : (R.tilt t).totalWeight n = R.hFunReal n t := rfl

theorem tilt_wordMatrix (t : ℝ) (w : List Bool) :
    (R.tilt t).wordMatrix w = Real.exp (t * (w.count true : ℝ)) • R.wordMatrix w := by
  induction w with
  | nil => simp
  | cons c w ih =>
    cases c
    · rw [wordMatrix_cons_false, wordMatrix_cons_false, tilt_matB, ih, Matrix.mul_smul]
      simp
    · rw [wordMatrix_cons_true, wordMatrix_cons_true, tilt_matA, ih, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_one,
        mul_add, mul_one, Real.exp_add, mul_comm (Real.exp t)]

theorem tilt_seriesWeight (t : ℝ) (w : List Bool) :
    (R.tilt t).seriesWeight w = Real.exp (t * (w.count true : ℝ)) * R.seriesWeight w := by
  rw [seriesWeight_def, seriesWeight_def, tilt_init, tilt_final, R.tilt_wordMatrix t w,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Admissibility is preserved under exponential tilting `R.tilt t`. -/
theorem IsAdmissible.tilt {R : RationalLinearRep m} (hR : R.IsAdmissible) (t : ℝ) :
    (R.tilt t).IsAdmissible where
  matA_ne_zero := by
    intro h0
    apply hR.matA_ne_zero
    have : Real.exp t • R.matA = 0 := h0
    exact (smul_eq_zero.mp this).resolve_left (Real.exp_pos t).ne'
  matB_ne_zero := hR.matB_ne_zero
  exists_pos_word := fun n hn ↦ by
    obtain ⟨w, hlen, hw⟩ := hR.exists_pos_word n hn
    exact ⟨w, hlen, by rw [R.tilt_seriesWeight t w]; exact mul_pos (Real.exp_pos _) hw⟩

/-- Equation `\label{probycontau}`: exact tilting identity
`Pr(Y_n = k) = Pr(Y_n(t) = k) * (h_n(t) / h_n(0)) / exp (t * k)`. -/
theorem symbolProb_eq_tilt {n : ℕ} (t : ℝ) (k : ℕ) (hn : 0 < R.totalWeight n)
    (ht : 0 < R.hFunReal n t) :
    R.symbolProb n k =
      (R.tilt t).symbolProb n k * (R.hFunReal n t / R.totalWeight n) /
        Real.exp (t * (k : ℝ)) := by
  have hsum :
      ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ (List.ofFn w).count true = k),
        (R.tilt t).seriesWeight (List.ofFn w) =
      Real.exp (t * (k : ℝ)) *
        ∑ w ∈ Finset.univ.filter (fun w : Fin n → Bool ↦ (List.ofFn w).count true = k),
          R.seriesWeight (List.ofFn w) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [R.tilt_seriesWeight t, (Finset.mem_filter.mp hw).2]
  rw [symbolProb_def, symbolProb_def, tilt_totalWeight, hsum]
  have hexp : Real.exp (t * (k : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hn.ne', ht.ne', hexp]

theorem tilt_complexWeightedMatrix (t : ℝ) (z : ℂ) :
    (R.tilt t).complexWeightedMatrix z = R.complexWeightedMatrix ((t : ℂ) + z) := by
  ext i j
  simp only [complexWeightedMatrix_def, tilt_matA, tilt_matB, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_exp]
  ring

theorem tilt_hFun (t : ℝ) (n : ℕ) (z : ℂ) :
    (R.tilt t).hFun n z = R.hFun n ((t : ℂ) + z) := by
  rw [hFun_def, hFun_def, tilt_init, tilt_final, tilt_complexWeightedMatrix]

theorem tilt_mgf (t : ℝ) (n : ℕ) (z : ℂ) :
    (R.tilt t).mgf n z = R.hFun n ((t : ℂ) + z) / R.hFun n (t : ℂ) := by
  simp [mgf_def, tilt_hFun]

end RationalLinearRep

/-! ### 5. Concrete Intended-Domain Non-Degenerate Witnesses -/

/-- A concrete `2 × 2` primitive linear representation with Fibonacci total matrix
`A + B = [[1, 1], [1, 0]]`, `A = [[1, 1], [0, 0]]`, `B = [[0, 0], [1, 0]]`. -/
def finTwoFibonacciRep : RationalLinearRep 2 where
  init := ![1, 1]
  matA := Matrix.of ![![(1 : ℝ), 1], ![0, 0]]
  matB := Matrix.of ![![(0 : ℝ), 0], ![1, 0]]
  final := ![1, 1]
  init_nonneg := fun i ↦ by fin_cases i <;> norm_num
  matA_nonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num
  matB_nonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num
  final_nonneg := fun i ↦ by fin_cases i <;> norm_num

private lemma finTwoFibonacciRep_wordMatrix_replicate_zero_zero (n : ℕ) :
    finTwoFibonacciRep.wordMatrix (List.replicate n true) 0 0 = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, RationalLinearRep.wordMatrix_cons_true, Matrix.mul_apply,
      Fin.sum_univ_two]
    have h01 : finTwoFibonacciRep.wordMatrix (List.replicate k true) 1 0 = 0 := by
      cases k with
      | zero => simp
      | succ j =>
        rw [List.replicate_succ, RationalLinearRep.wordMatrix_cons_true, Matrix.mul_apply,
          Fin.sum_univ_two]
        have ha10 : finTwoFibonacciRep.matA 1 0 = 0 := by norm_num [finTwoFibonacciRep]
        have ha11 : finTwoFibonacciRep.matA 1 1 = 0 := by norm_num [finTwoFibonacciRep]
        rw [ha10, ha11]; ring
    have ha00 : finTwoFibonacciRep.matA 0 0 = 1 := by norm_num [finTwoFibonacciRep]
    have ha01 : finTwoFibonacciRep.matA 0 1 = 1 := by norm_num [finTwoFibonacciRep]
    rw [ha00, ha01, ih, h01]; ring

theorem isAdmissible_finTwoFibonacciRep : finTwoFibonacciRep.IsAdmissible where
  matA_ne_zero := fun h ↦ by
    have := congrFun (congrFun h 0) 0
    simp [finTwoFibonacciRep] at this
  matB_ne_zero := fun h ↦ by
    have := congrFun (congrFun h 1) 0
    simp [finTwoFibonacciRep] at this
  exists_pos_word := fun n _ ↦ by
    refine ⟨List.replicate n true, List.length_replicate, ?_⟩
    have hpow := finTwoFibonacciRep_wordMatrix_replicate_zero_zero n
    have hnn := finTwoFibonacciRep.wordMatrix_nonneg (List.replicate n true) 0 1
    have h0 : 0 < (finTwoFibonacciRep.wordMatrix (List.replicate n true) *ᵥ
        finTwoFibonacciRep.final) 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hf0 : finTwoFibonacciRep.final 0 = 1 := rfl
      have hf1 : finTwoFibonacciRep.final 1 = 1 := rfl
      rw [hpow, hf0, hf1]; linarith
    have h1 : 0 ≤ (finTwoFibonacciRep.wordMatrix (List.replicate n true) *ᵥ
        finTwoFibonacciRep.final) 1 := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun j _ ↦
        mul_nonneg (finTwoFibonacciRep.wordMatrix_nonneg _ 1 j) (finTwoFibonacciRep.final_nonneg j)
    rw [RationalLinearRep.seriesWeight_def, dotProduct, Fin.sum_univ_two]
    have hi0 : finTwoFibonacciRep.init 0 = 1 := rfl
    have hi1 : finTwoFibonacciRep.init 1 = 1 := rfl
    rw [hi0, hi1]; linarith

/-- A concrete `2 × 2` primitive Markov linear representation with `A = [[1/3, 1/3], [1/2, 0]]`,
`B = [[1/6, 1/6], [0, 1/2]]`, `A + B = [[1/2, 1/2], [1/2, 1/2]]`, where both `A` and `B` have
strictly positive eigenvalues. -/
noncomputable def finTwoMarkovRep : RationalLinearRep 2 where
  init := ![1 / 2, 1 / 2]
  matA := Matrix.of ![![(1 / 3 : ℝ), 1 / 3], ![1 / 2, 0]]
  matB := Matrix.of ![![(1 / 6 : ℝ), 1 / 6], ![0, 1 / 2]]
  final := ![1, 1]
  init_nonneg := fun i ↦ by fin_cases i <;> norm_num
  matA_nonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num
  matB_nonneg := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num
  final_nonneg := fun i ↦ by fin_cases i <;> norm_num

@[simp]
theorem finTwoMarkovRep_init : finTwoMarkovRep.init = ![1 / 2, 1 / 2] := rfl

@[simp]
theorem finTwoMarkovRep_matA :
    finTwoMarkovRep.matA = Matrix.of ![![(1 / 3 : ℝ), 1 / 3], ![1 / 2, 0]] := rfl

@[simp]
theorem finTwoMarkovRep_matB :
    finTwoMarkovRep.matB = Matrix.of ![![(1 / 6 : ℝ), 1 / 6], ![0, 1 / 2]] := rfl

@[simp]
theorem finTwoMarkovRep_final : finTwoMarkovRep.final = ![1, 1] := rfl

theorem isAdmissible_finTwoMarkovRep : finTwoMarkovRep.IsAdmissible where
  matA_ne_zero := fun h ↦ by
    have := congrFun (congrFun h 0) 0
    norm_num [finTwoMarkovRep] at this
  matB_ne_zero := fun h ↦ by
    have := congrFun (congrFun h 1) 1
    norm_num [finTwoMarkovRep] at this
  exists_pos_word := fun n _ ↦ by
    rw [RationalLinearRep.exists_pos_seriesWeight_iff_totalWeight_pos]
    have hsum : finTwoMarkovRep.totalMatrix *ᵥ finTwoMarkovRep.final = finTwoMarkovRep.final := by
      ext i; fin_cases i <;> norm_num [finTwoMarkovRep, RationalLinearRep.totalMatrix_def,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hpow : ∀ k : ℕ, (finTwoMarkovRep.totalMatrix ^ k) *ᵥ finTwoMarkovRep.final =
        finTwoMarkovRep.final := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hsum]
    rw [RationalLinearRep.totalWeight_def, hpow n]
    norm_num [finTwoMarkovRep, dotProduct, Fin.sum_univ_two]

end Papers.arxiv_2306_07877
