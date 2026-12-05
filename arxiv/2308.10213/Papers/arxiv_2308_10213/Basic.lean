module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woojin Choi, Hyosang Kang, Jeonghoon Rhee,
   Youchan Oh, "The boundary of Rauzy fractal and discrete tilings", arXiv:2308.10213 (v1),
   https://arxiv.org/abs/2308.10213v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Morphic
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.NumberTheory.AlgebraicIntegers.PisotMatrix
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pisot Substitutions, Perron Limits, Contracting Planes, and Pisot Domains

Formalization of Section 2 ("Pisot substitutions and their domains") of Choi–Kang–Rhee–Oh,
*The boundary of Rauzy fractal and discrete tilings* (`arXiv:2308.10213v1`).

## Main declarations

* `Papers.arxiv_2308_10213.wordVec`, `Papers.arxiv_2308_10213.wordVecReal`,
  `Papers.arxiv_2308_10213.substMatrix`: integer and Euclidean word (Parikh) vectors,
  substitution matrices, and linearity under word morphism expansion and iteration.
* `Papers.arxiv_2308_10213.IsPisotSubst`, `Papers.arxiv_2308_10213.sigma0`,
  `Papers.arxiv_2308_10213.sigma1`, `Papers.arxiv_2308_10213.sigma2`,
  `Papers.arxiv_2308_10213.sigma3`, `Papers.arxiv_2308_10213.tribonacciWord`,
  `Papers.arxiv_2308_10213.rauzyPisot`: Pisot substitution predicate, the Rauzy substitution and
  companion three-letter substitutions, characteristic polynomials, primitivity, Pisot verification,
  and the tribonacci Pisot constant.
* `Papers.arxiv_2308_10213.tendsto_normalized_wordVecReal_of_isPrimitive`: Perron eigenvector
  convergence of normalized iterated word vectors for primitive substitutions.
* `Papers.arxiv_2308_10213.contractingPlane`, `Papers.arxiv_2308_10213.contractingProj`,
  `Papers.arxiv_2308_10213.pisotDomainAt`, `Papers.arxiv_2308_10213.pisotDomain`,
  `Papers.arxiv_2308_10213.gramSchmidtBasis3`, `Papers.arxiv_2308_10213.planeCoords`,
  `Papers.arxiv_2308_10213.uVecOf`: contracting hyperplane, orthogonal projection, Pisot
  domains, 2D Gram–Schmidt coordinates, and projected standard basis vectors `u_c`.

## Source correspondence

* `\label{sec:rauzy-fractal}`: `wordVec`, `wordVecReal`, `substMatrix`,
  `wordVec_expand`, `wordVec_iterWord_succ`, `wordVecReal_iterWord_succ`, `IsPisotSubst`.
* `\label{eqn:an-1}`–`\label{eqn:an}`, `\label{eqn:an-recursive}`: `tribonacciWord`,
  `tribonacciWord_succ_succ_succ`, `wordVec_tribonacciWord_zero`–`wordVec_tribonacciWord_four`.
* `\label{eqn:pisot-examples-1}`–`\label{eqn:pisot-examples-4}`, `\label{tab:pisot-mat}`:
  `sigma0`–`sigma3`, `substMatrix_sigma0`–`substMatrix_sigma3`,
  `table1Matrix1`–`table1Matrix3`,
  `table1Matrix1_eq_transpose`–`table1Matrix3_eq_transpose`,
  `table1Matrix1_mulVec_ne`–`table1Matrix3_mulVec_ne`,
  `charpoly_substMatrix_sigma0`–`charpoly_substMatrix_sigma3`,
  `isPisotSubst_sigma0`–`isPisotSubst_sigma3`, `rauzyPisot`, `rauzyPisot_isPisot`,
  `eq_rauzyPisot_of_isPisotEigenvalue`, `perronRoot_substMatrix_sigma0`.
* Perron eigenvector limit (Section 2): `tendsto_normalized_wordVecReal_of_isPrimitive`.
* Contracting plane,
  `\label{eqn:ui-self}`: `contractingPlane`, `contractingProj`, `pisotDomainAt`, `pisotDomain`,
  `linearIndependent_gramSchmidtInput3`, `gramSchmidtBasis3`, `gramSchmidtBasis3_apply`,
  `gramSchmidtBasis3_zero`, `gramSchmidtBasis3_mem_contractingPlane`, `planeCoords`,
  `planeCoords_eq_zero_iff_mem_span`, `planeCoords_injOn_contractingPlane`,
  `norm_planeCoords_eq_norm_contractingProj`, `uVecOf`, `uVecOf_def`.

## Formalization Notes

* In Equations (7)–(8) of the source (`\label{eqn:pisot-examples-3}` and
  `\label{eqn:pisot-examples-4}`), the second and third columns print `\sigma_1` and `\sigma_2`
  respectively where `\sigma_2` and `\sigma_3` are intended; `sigma2` and `sigma3` follow the
  intended definitions matching Table 1.
* In Table 1, the `3 × 3` matrices `table1Matrix1`–`table1Matrix3`
  shown for `\sigma_1`, `\sigma_2`, and `\sigma_3` are the transposes of the column-action
  substitution matrices satisfying `v_{n+1} = M v_n` (`substMatrix`), whereas `\sigma_0` uses
  column-action convention (`table1Matrix1_eq_transpose`–`table1Matrix3_eq_transpose`).
  Accordingly, `table1Matrix1`–`table1Matrix3` fail the word-vector recurrence on `[0]`
  (`table1Matrix1_mulVec_ne`–`table1Matrix3_mulVec_ne`), though transposition preserves the
  characteristic polynomials and Pisot numbers.
-/

@[expose] public section

open Filter Matrix Polynomial
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2308_10213

/-! ### 1. Word vectors and substitution matrices -/

section WordVectors

/-- The integral word vector of `w : List (Fin d)`, whose `i`-th entry is the count of letter `i`
in `w`. -/
def wordVec {d : ℕ} (w : List (Fin d)) : Fin d → ℤ :=
  fun i ↦ (w.count i : ℤ)

/-- Definitional expansion of `wordVec`. -/
theorem wordVec_def {d : ℕ} (w : List (Fin d)) :
    wordVec w = fun i ↦ (w.count i : ℤ) := rfl

@[simp, grind =]
theorem wordVec_apply {d : ℕ} (w : List (Fin d)) (i : Fin d) :
    wordVec w i = (w.count i : ℤ) := rfl

@[simp, grind =]
theorem wordVec_nil {d : ℕ} : wordVec ([] : List (Fin d)) = 0 := by
  ext i
  simp

@[simp, grind =]
theorem wordVec_singleton {d : ℕ} (a : Fin d) : wordVec [a] = Pi.single a 1 := by
  ext i
  rcases eq_or_ne i a with rfl | h
  · simp [wordVec_apply]
  · simp [wordVec_apply, h, h.symm]

@[simp, grind =]
theorem wordVec_append {d : ℕ} (u v : List (Fin d)) :
    wordVec (u ++ v) = wordVec u + wordVec v := by
  ext i
  simp [wordVec_apply, List.count_append]

/-- Splitting `wordVec (a :: w)` as the singleton basis vector plus `wordVec w`. -/
theorem wordVec_cons {d : ℕ} (a : Fin d) (w : List (Fin d)) :
    wordVec (a :: w) = Pi.single a 1 + wordVec w := by
  rw [← List.singleton_append, wordVec_append, wordVec_singleton]

/-- The real Euclidean word vector of `w : List (Fin d)` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def wordVecReal {d : ℕ} (w : List (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (w.count i : ℝ))

/-- Definitional expansion of `wordVecReal`. -/
theorem wordVecReal_def {d : ℕ} (w : List (Fin d)) :
    wordVecReal w = WithLp.toLp 2 (fun i ↦ (w.count i : ℝ)) := rfl

@[simp, grind =]
theorem wordVecReal_apply {d : ℕ} (w : List (Fin d)) (i : Fin d) :
    wordVecReal w i = (w.count i : ℝ) := rfl

/-- Real word vector expressed via casting the integer word vector `wordVec w`. -/
theorem wordVecReal_eq_toLp {d : ℕ} (w : List (Fin d)) :
    wordVecReal w = WithLp.toLp 2 (fun i ↦ (wordVec w i : ℝ)) := by
  ext i
  simp

@[simp, grind =]
theorem wordVecReal_nil {d : ℕ} : wordVecReal ([] : List (Fin d)) = 0 := by
  ext i
  simp

@[simp, grind =]
theorem wordVecReal_singleton {d : ℕ} (a : Fin d) :
    wordVecReal [a] = EuclideanSpace.single a 1 := by
  ext i
  rcases eq_or_ne i a with rfl | h
  · simp [wordVecReal_apply]
  · simp [wordVecReal_apply, h, h.symm]

@[simp, grind =]
theorem wordVecReal_append {d : ℕ} (u v : List (Fin d)) :
    wordVecReal (u ++ v) = wordVecReal u + wordVecReal v := by
  ext i
  simp [List.count_append]

/-- The integral substitution matrix of `σ : WordMorphism (Fin d)`, with `(i, j)` entry equal to
the number of occurrences of letter `i` in `σ.mapLetter j`. -/
def substMatrix {d : ℕ} (σ : WordMorphism (Fin d)) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j ↦ ((σ.mapLetter j).count i : ℤ)

/-- Definitional expansion of `substMatrix`. -/
theorem substMatrix_def {d : ℕ} (σ : WordMorphism (Fin d)) :
    substMatrix σ = Matrix.of fun i j ↦ ((σ.mapLetter j).count i : ℤ) := rfl

@[simp, grind =]
theorem substMatrix_apply {d : ℕ} (σ : WordMorphism (Fin d)) (i j : Fin d) :
    substMatrix σ i j = ((σ.mapLetter j).count i : ℤ) := rfl

/-- Every entry of `substMatrix σ` is nonnegative. -/
theorem substMatrix_nonneg {d : ℕ} (σ : WordMorphism (Fin d)) (i j : Fin d) :
    0 ≤ substMatrix σ i j := by
  simp

/-- Action of a word morphism `σ` on word vectors is left-multiplication by `substMatrix σ`. -/
theorem wordVec_expand {d : ℕ} (σ : WordMorphism (Fin d)) (w : List (Fin d)) :
    wordVec (σ.expand w) = substMatrix σ *ᵥ wordVec w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [WordMorphism.expand_cons, wordVec_append, ih, wordVec_cons, mulVec_add, mulVec_single]
    congr 1
    ext i
    simp [substMatrix_apply]

/-- Iterating `σ` multiplies the word vector on the left by `substMatrix σ`. -/
theorem wordVec_iterWord_succ {d : ℕ} (σ : WordMorphism (Fin d)) (a : Fin d) (n : ℕ) :
    wordVec (σ.iterWord a (n + 1)) = substMatrix σ *ᵥ wordVec (σ.iterWord a n) := by
  rw [WordMorphism.iterWord_succ, wordVec_expand]

/-- Word vector of the `n`-th iterated word expressed via `(substMatrix σ) ^ n`. -/
theorem wordVec_iterWord {d : ℕ} (σ : WordMorphism (Fin d)) (a : Fin d) (n : ℕ) :
    wordVec (σ.iterWord a n) = (substMatrix σ ^ n) *ᵥ Pi.single a 1 := by
  induction n with
  | zero => simp only [WordMorphism.iterWord_zero, wordVec_singleton, pow_zero, one_mulVec]
  | succ n ih =>
    rw [wordVec_iterWord_succ, ih, pow_succ', mulVec_mulVec]

/-- Real matrix-vector action of `substMatrix σ` on `wordVecReal`. -/
theorem wordVecReal_expand {d : ℕ} (σ : WordMorphism (Fin d)) (w : List (Fin d)) :
    ((substMatrix σ).map (Int.cast : ℤ → ℝ)) *ᵥ (wordVecReal w : Fin d → ℝ) =
      wordVecReal (σ.expand w) := by
  ext i
  have h := congr_arg (Int.cast : ℤ → ℝ) (congr_fun (wordVec_expand σ w) i)
  simpa [mulVec, dotProduct, wordVecReal_apply, wordVec_apply] using h.symm

/-- Real matrix-vector recurrence for iterated words. -/
theorem wordVecReal_iterWord_succ {d : ℕ} (σ : WordMorphism (Fin d)) (a : Fin d) (n : ℕ) :
    ((substMatrix σ).map (Int.cast : ℤ → ℝ)) *ᵥ (wordVecReal (σ.iterWord a n) : Fin d → ℝ) =
      wordVecReal (σ.iterWord a (n + 1)) := by
  rw [WordMorphism.iterWord_succ, wordVecReal_expand]

/-- Real word vector of the `n`-th iterated word expressed via matrix powers. -/
theorem wordVecReal_iterWord {d : ℕ} (σ : WordMorphism (Fin d)) (a : Fin d) (n : ℕ) :
    (wordVecReal (σ.iterWord a n) : Fin d → ℝ) =
      (((substMatrix σ).map (Int.cast : ℤ → ℝ)) ^ n) *ᵥ Pi.single a (1 : ℝ) := by
  have hmap : (((substMatrix σ).map (Int.cast : ℤ → ℝ)) ^ n) =
      ((substMatrix σ ^ n).map (Int.cast : ℤ → ℝ)) :=
    (map_pow (Int.castRingHom ℝ).mapMatrix (substMatrix σ) n).symm
  ext i
  have h := congr_arg (Int.cast : ℤ → ℝ) (congr_fun (wordVec_iterWord σ a n) i)
  rw [hmap]
  simpa [mulVec, dotProduct, wordVecReal_apply, wordVec_apply, Pi.single_apply] using h

end WordVectors

/-! ### 2. Pisot substitutions and concrete examples -/

section PisotSubstitutions

/-- A word morphism `σ` on `Fin d` is a *Pisot substitution* if `substMatrix σ` is a Pisot
matrix (`Matrix.IsPisotMatrix`). -/
def IsPisotSubst {d : ℕ} (σ : WordMorphism (Fin d)) : Prop :=
  (substMatrix σ).IsPisotMatrix

/-- Definitional expansion of `IsPisotSubst`. -/
theorem isPisotSubst_def {d : ℕ} (σ : WordMorphism (Fin d)) :
    IsPisotSubst σ = (substMatrix σ).IsPisotMatrix := rfl

@[simp, grind =]
theorem isPisotSubst_iff {d : ℕ} {σ : WordMorphism (Fin d)} :
    IsPisotSubst σ ↔ (substMatrix σ).IsPisotMatrix := Iff.rfl

/-- The Rauzy substitution `σ₀` on `Fin 3`: `0 ↦ [0, 1]`, `1 ↦ [0, 2]`, `2 ↦ [0]`. -/
def sigma0 : WordMorphism (Fin 3) :=
  ⟨fun | 0 => [0, 1] | 1 => [0, 2] | 2 => [0]⟩

/-- The substitution `σ₁` on `Fin 3`: `0 ↦ [1, 2]`, `1 ↦ [2]`, `2 ↦ [0]`. -/
def sigma1 : WordMorphism (Fin 3) :=
  ⟨fun | 0 => [1, 2] | 1 => [2] | 2 => [0]⟩

/-- The substitution `σ₂` on `Fin 3`: `0 ↦ [0, 1, 0, 2]`, `1 ↦ [2]`, `2 ↦ [0]`. -/
def sigma2 : WordMorphism (Fin 3) :=
  ⟨fun | 0 => [0, 1, 0, 2] | 1 => [2] | 2 => [0]⟩

/-- The substitution `σ₃` on `Fin 3`: `0 ↦ [0, 1]`, `1 ↦ [2]`, `2 ↦ [0]`. -/
def sigma3 : WordMorphism (Fin 3) :=
  ⟨fun | 0 => [0, 1] | 1 => [2] | 2 => [0]⟩

@[simp] theorem sigma0_mapLetter_zero : sigma0.mapLetter 0 = [0, 1] := rfl
@[simp] theorem sigma0_mapLetter_one : sigma0.mapLetter 1 = [0, 2] := rfl
@[simp] theorem sigma0_mapLetter_two : sigma0.mapLetter 2 = [0] := rfl

@[simp] theorem sigma1_mapLetter_zero : sigma1.mapLetter 0 = [1, 2] := rfl
@[simp] theorem sigma1_mapLetter_one : sigma1.mapLetter 1 = [2] := rfl
@[simp] theorem sigma1_mapLetter_two : sigma1.mapLetter 2 = [0] := rfl

@[simp] theorem sigma2_mapLetter_zero : sigma2.mapLetter 0 = [0, 1, 0, 2] := rfl
@[simp] theorem sigma2_mapLetter_one : sigma2.mapLetter 1 = [2] := rfl
@[simp] theorem sigma2_mapLetter_two : sigma2.mapLetter 2 = [0] := rfl

@[simp] theorem sigma3_mapLetter_zero : sigma3.mapLetter 0 = [0, 1] := rfl
@[simp] theorem sigma3_mapLetter_one : sigma3.mapLetter 1 = [2] := rfl
@[simp] theorem sigma3_mapLetter_two : sigma3.mapLetter 2 = [0] := rfl

/-- The `n`-th tribonacci word `sigma0.iterWord 0 n`. -/
def tribonacciWord (n : ℕ) : List (Fin 3) :=
  sigma0.iterWord 0 n

/-- Definitional expansion of `tribonacciWord`. -/
theorem tribonacciWord_def (n : ℕ) : tribonacciWord n = sigma0.iterWord 0 n := rfl

/-- Explicit value of `tribonacciWord 0`. -/
theorem tribonacciWord_zero : tribonacciWord 0 = [0] := by decide
/-- Explicit value of `tribonacciWord 1`. -/
theorem tribonacciWord_one : tribonacciWord 1 = [0, 1] := by decide
/-- Explicit value of `tribonacciWord 2`. -/
theorem tribonacciWord_two : tribonacciWord 2 = [0, 1, 0, 2] := by decide
/-- Explicit value of `tribonacciWord 3`. -/
theorem tribonacciWord_three : tribonacciWord 3 = [0, 1, 0, 2, 0, 1, 0] := by decide
/-- Explicit value of `tribonacciWord 4`. -/
theorem tribonacciWord_four :
    tribonacciWord 4 = [0, 1, 0, 2, 0, 1, 0, 0, 1, 0, 2, 0, 1] := by decide

/-- Word vector of `tribonacciWord 0`. -/
theorem wordVec_tribonacciWord_zero : wordVec (tribonacciWord 0) = ![1, 0, 0] := by
  ext i; fin_cases i <;> decide

/-- Word vector of `tribonacciWord 1`. -/
theorem wordVec_tribonacciWord_one : wordVec (tribonacciWord 1) = ![1, 1, 0] := by
  ext i; fin_cases i <;> decide

/-- Word vector of `tribonacciWord 2`. -/
theorem wordVec_tribonacciWord_two : wordVec (tribonacciWord 2) = ![2, 1, 1] := by
  ext i; fin_cases i <;> decide

/-- Word vector of `tribonacciWord 3`. -/
theorem wordVec_tribonacciWord_three : wordVec (tribonacciWord 3) = ![4, 2, 1] := by
  ext i; fin_cases i <;> decide

/-- Word vector of `tribonacciWord 4`. -/
theorem wordVec_tribonacciWord_four : wordVec (tribonacciWord 4) = ![7, 4, 2] := by
  ext i; fin_cases i <;> decide

/-- Recursive concatenation identity `[a_{n+3}] = [a_{n+2}][a_{n+1}][a_n]` for tribonacci words.
-/
theorem tribonacciWord_succ_succ_succ (n : ℕ) :
    tribonacciWord (n + 3) =
      tribonacciWord (n + 2) ++ tribonacciWord (n + 1) ++ tribonacciWord n := by
  induction n with
  | zero =>
    rw [tribonacciWord_three, tribonacciWord_two, tribonacciWord_one, tribonacciWord_zero]
    rfl
  | succ n ih =>
    simp only [tribonacciWord_def] at ih ⊢
    conv_lhs =>
      rw [WordMorphism.iterWord_succ, ih, WordMorphism.expand_append,
        WordMorphism.expand_append, ← WordMorphism.iterWord_succ,
        ← WordMorphism.iterWord_succ, ← WordMorphism.iterWord_succ]

private lemma length_le_length_expand_sigma0 (u : List (Fin 3)) :
    u.length ≤ (sigma0.expand u).length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [WordMorphism.expand_cons, List.length_cons, List.length_append]
    have hpos : 1 ≤ (sigma0.mapLetter a).length := by
      fin_cases a <;> decide
    omega

private lemma exists_cons_tribonacciWord (n : ℕ) :
    ∃ t : List (Fin 3), tribonacciWord n = 0 :: t := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨1 :: sigma0.expand t, ?_⟩
    rw [tribonacciWord_def, WordMorphism.iterWord_succ, ← tribonacciWord_def, ht,
      WordMorphism.expand_cons, sigma0_mapLetter_zero]
    rfl

/-- The Rauzy substitution `sigma0` is prolongable on `0`. -/
theorem isProlongable_sigma0 : sigma0.IsProlongable 0 := by
  refine ⟨⟨[1], rfl⟩, fun n ↦ ⟨n + 1, ?_⟩⟩
  have hstep : ∀ m : ℕ, (tribonacciWord m).length + 1 ≤ (tribonacciWord (m + 1)).length := by
    intro m
    obtain ⟨t, ht⟩ := exists_cons_tribonacciWord m
    have hlexp := length_le_length_expand_sigma0 t
    simp only [tribonacciWord_def] at ht ⊢
    rw [WordMorphism.iterWord_succ, ht, WordMorphism.expand_cons, sigma0_mapLetter_zero,
      List.length_cons, List.length_append]
    simp only [List.length_cons, List.length_nil]
    omega
  have hlen : ∀ m : ℕ, m + 1 ≤ (tribonacciWord m).length := by
    intro m
    induction m with
    | zero => decide
    | succ m ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hstep m))
  change n < (tribonacciWord (n + 1)).length
  have h := hlen (n + 1)
  omega

/-- Explicit `3 × 3` substitution matrix of `sigma0`. -/
theorem substMatrix_sigma0 :
    substMatrix sigma0 = Matrix.of ![![1, 1, 1], ![1, 0, 0], ![0, 1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit `3 × 3` substitution matrix of `sigma1`. -/
theorem substMatrix_sigma1 :
    substMatrix sigma1 = Matrix.of ![![0, 0, 1], ![1, 0, 0], ![1, 1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit `3 × 3` substitution matrix of `sigma2`. -/
theorem substMatrix_sigma2 :
    substMatrix sigma2 = Matrix.of ![![2, 0, 1], ![1, 0, 0], ![1, 1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit `3 × 3` substitution matrix of `sigma3`. -/
theorem substMatrix_sigma3 :
    substMatrix sigma3 = Matrix.of ![![1, 0, 1], ![1, 0, 0], ![0, 1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The printed `3 × 3` matrix for `sigma1` in the source table of Pisot substitutions. -/
def table1Matrix1 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![0, 1, 1], ![0, 0, 1], ![1, 0, 0]]

/-- Definitional expansion of `table1Matrix1`. -/
theorem table1Matrix1_def :
    table1Matrix1 = Matrix.of ![![0, 1, 1], ![0, 0, 1], ![1, 0, 0]] := rfl

/-- The printed `3 × 3` matrix for `sigma2` in the source table of Pisot substitutions. -/
def table1Matrix2 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![2, 1, 1], ![0, 0, 1], ![1, 0, 0]]

/-- Definitional expansion of `table1Matrix2`. -/
theorem table1Matrix2_def :
    table1Matrix2 = Matrix.of ![![2, 1, 1], ![0, 0, 1], ![1, 0, 0]] := rfl

/-- The printed `3 × 3` matrix for `sigma3` in the source table of Pisot substitutions. -/
def table1Matrix3 : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![1, 1, 0], ![0, 0, 1], ![1, 0, 0]]

/-- Definitional expansion of `table1Matrix3`. -/
theorem table1Matrix3_def :
    table1Matrix3 = Matrix.of ![![1, 1, 0], ![0, 0, 1], ![1, 0, 0]] := rfl

/-- The printed matrix `table1Matrix1` equals the transpose of `substMatrix sigma1`. -/
theorem table1Matrix1_eq_transpose : table1Matrix1 = (substMatrix sigma1)ᵀ := by
  rw [table1Matrix1_def, substMatrix_sigma1]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The printed matrix `table1Matrix2` equals the transpose of `substMatrix sigma2`. -/
theorem table1Matrix2_eq_transpose : table1Matrix2 = (substMatrix sigma2)ᵀ := by
  rw [table1Matrix2_def, substMatrix_sigma2]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The printed matrix `table1Matrix3` equals the transpose of `substMatrix sigma3`. -/
theorem table1Matrix3_eq_transpose : table1Matrix3 = (substMatrix sigma3)ᵀ := by
  rw [table1Matrix3_def, substMatrix_sigma3]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Left-multiplication by `table1Matrix1` disagrees with `sigma1.expand [0]` on `wordVec [0]`. -/
theorem table1Matrix1_mulVec_ne :
    table1Matrix1 *ᵥ wordVec [0] ≠ wordVec (sigma1.expand [0]) := by
  intro h
  have h1 := congr_fun h 1
  revert h1
  decide

/-- Left-multiplication by `table1Matrix2` disagrees with `sigma2.expand [0]` on `wordVec [0]`. -/
theorem table1Matrix2_mulVec_ne :
    table1Matrix2 *ᵥ wordVec [0] ≠ wordVec (sigma2.expand [0]) := by
  intro h
  have h1 := congr_fun h 1
  revert h1
  decide

/-- Left-multiplication by `table1Matrix3` disagrees with `sigma3.expand [0]` on `wordVec [0]`. -/
theorem table1Matrix3_mulVec_ne :
    table1Matrix3 *ᵥ wordVec [0] ≠ wordVec (sigma3.expand [0]) := by
  intro h
  have h1 := congr_fun h 1
  revert h1
  decide

/-- Characteristic polynomial of `substMatrix sigma0` is `X ^ 3 - X ^ 2 - X - 1`. -/
theorem charpoly_substMatrix_sigma0 :
    (substMatrix sigma0).charpoly = X ^ 3 - X ^ 2 - X - 1 := by
  rw [substMatrix_sigma0, Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply]
  norm_num
  ring

/-- Characteristic polynomial of `substMatrix sigma1` is `X ^ 3 - X - 1`. -/
theorem charpoly_substMatrix_sigma1 :
    (substMatrix sigma1).charpoly = X ^ 3 - X - 1 := by
  rw [substMatrix_sigma1, Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply]
  norm_num
  ring

/-- Characteristic polynomial of `substMatrix sigma2` is `X ^ 3 - 2 * X ^ 2 - X - 1`. -/
theorem charpoly_substMatrix_sigma2 :
    (substMatrix sigma2).charpoly = X ^ 3 - 2 * X ^ 2 - X - 1 := by
  rw [substMatrix_sigma2, Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply]
  norm_num
  ring

/-- Characteristic polynomial of `substMatrix sigma3` is `X ^ 3 - X ^ 2 - 1`. -/
theorem charpoly_substMatrix_sigma3 :
    (substMatrix sigma3).charpoly = X ^ 3 - X ^ 2 - 1 := by
  rw [substMatrix_sigma3, Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.of_apply]
  norm_num
  ring

/-- The cube `(substMatrix sigma0) ^ 3` has all entries strictly positive. -/
theorem isStrictlyPositive_substMatrix_sigma0_cube :
    (substMatrix sigma0 ^ 3).IsStrictlyPositive := by
  intro i j
  rw [substMatrix_sigma0]
  fin_cases i <;> fin_cases j <;> decide

/-- The integral substitution matrix of `sigma0` is primitive. -/
theorem isPrimitive_substMatrix_sigma0 : (substMatrix sigma0).IsPrimitive :=
  ⟨substMatrix_nonneg sigma0, 3, by decide, isStrictlyPositive_substMatrix_sigma0_cube⟩

/-- The real substitution matrix of `sigma0` is primitive. -/
theorem isPrimitive_substMatrix_sigma0_real :
    ((substMatrix sigma0).map (Int.cast : ℤ → ℝ)).IsPrimitive :=
  Matrix.isPrimitive_map_intCast_iff.mpr isPrimitive_substMatrix_sigma0

private lemma charpoly_map_intCast {d : ℕ} (R : Type*) [CommRing R]
    (M : Matrix (Fin d) (Fin d) ℤ) :
    (M.map (Int.cast : ℤ → R)).charpoly = M.charpoly.map (algebraMap ℤ R) := by
  simpa using M.charpoly_map (algebraMap ℤ R)

private lemma norm_lt_one_of_quadratic_neg_disc {p q : ℝ} (hq : q < 1) (hdisc : p ^ 2 < 4 * q)
    {z : ℂ} (hz : z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0) : ‖z‖ < 1 := by
  have him := congr_arg Complex.im hz
  have hre := congr_arg Complex.re hz
  simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    zero_mul, add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero,
    Complex.zero_re] at him hre
  have him_factor : (2 * z.re + p) * z.im = 0 := by linarith
  have hy_ne : z.im ≠ 0 := by
    intro hy
    rw [hy] at hre
    have hsq : (2 * z.re + p) ^ 2 = p ^ 2 - 4 * q := by nlinarith
    nlinarith [sq_nonneg (2 * z.re + p)]
  have hx : 2 * z.re + p = 0 := (mul_eq_zero.mp him_factor).resolve_right hy_ne
  have hnormSq : Complex.normSq z = q := by
    rw [Complex.normSq_apply]
    linear_combination z.re * hx - hre
  have hnorm_sq : ‖z‖ ^ 2 = q := by
    rw [← Complex.normSq_eq_norm_sq, hnormSq]
  nlinarith [norm_nonneg z]

private lemma cubic_factor_eq {K : Type*} [Field K] (a b l : K) (hl0 : l ≠ 0)
    (hroot : l ^ 3 - a * l ^ 2 - b * l - 1 = 0) :
    (X ^ 3 - C a * X ^ 2 - C b * X - 1 : K[X]) =
      (X - C l) * (X ^ 2 + C (l - a) * X + C l⁻¹) := by
  have h1 : l * l⁻¹ = 1 := mul_inv_cancel₀ hl0
  have hlin : l⁻¹ - l * (l - a) = -b := by
    apply mul_left_cancel₀ hl0
    linear_combination h1 - hroot
  have hC1 : C l * C l⁻¹ = (1 : K[X]) := by rw [← C_mul, h1, map_one]
  have hC2 : C (l - a) - C l = -C a := by rw [← C_sub, sub_sub_cancel_left, C_neg]
  have hC3 : C l⁻¹ - C l * C (l - a) = -C b := by rw [← C_mul, ← C_sub, hlin, C_neg]
  calc
    (X ^ 3 - C a * X ^ 2 - C b * X - 1 : K[X])
        = X ^ 3 + (-C a) * X ^ 2 + (-C b) * X - 1 := by ring
    _ = X ^ 3 + (C (l - a) - C l) * X ^ 2 + (C l⁻¹ - C l * C (l - a)) * X - C l * C l⁻¹ := by
        rw [hC1, hC2, hC3]
    _ = (X - C l) * (X ^ 2 + C (l - a) * X + C l⁻¹) := by ring

private lemma isPisotEigenvalue_of_charpoly_cubic (M : Matrix (Fin 3) (Fin 3) ℤ) (a b : ℕ)
    (hchar : M.charpoly = X ^ 3 - (a : ℤ[X]) * X ^ 2 - (b : ℤ[X]) * X - 1)
    {l : ℝ} (hl1 : 1 < l) (hroot : l ^ 3 - (a : ℝ) * l ^ 2 - (b : ℝ) * l - 1 = 0)
    (hdisc : (l - (a : ℝ)) ^ 2 < 4 / l) : M.IsPisotEigenvalue l := by
  have hl0 : l ≠ 0 := (zero_lt_one.trans hl1).ne'
  let qR : ℝ[X] := X ^ 2 + C (l - (a : ℝ)) * X + C l⁻¹
  have hfacR : (M.map (Int.cast : ℤ → ℝ)).charpoly = (X - C l) * qR := by
    rw [charpoly_map_intCast, hchar]
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_mul,
      Polynomial.map_natCast, Polynomial.map_one]
    simpa only [C_eq_natCast] using cubic_factor_eq (a : ℝ) (b : ℝ) l hl0 hroot
  have hqR_pos : ∀ x : ℝ, 0 < qR.eval x := fun x ↦ by
    simp only [qR, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    have h4 : (l - (a : ℝ)) ^ 2 < 4 * l⁻¹ := by
      simpa [div_eq_mul_inv] using hdisc
    nlinarith [sq_nonneg (x + (l - (a : ℝ)) / 2)]
  have hnot : ¬ IsRoot qR l := by
    rw [IsRoot.def]
    exact (hqR_pos l).ne'
  have hqR_ne : qR ≠ 0 := fun h ↦ hnot (by simp [h])
  have hmult : (M.map (Int.cast : ℤ → ℝ)).charpoly.rootMultiplicity l = 1 := by
    rw [hfacR, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero l) hqR_ne),
      rootMultiplicity_X_sub_C_self, rootMultiplicity_eq_zero hnot, add_zero]
  let qC : ℂ[X] := X ^ 2 + C ((l : ℂ) - (a : ℂ)) * X + C ((l : ℂ)⁻¹)
  have hfacC : (M.map (Int.cast : ℤ → ℂ)).charpoly = (X - C (l : ℂ)) * qC := by
    rw [charpoly_map_intCast, hchar]
    simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_mul,
      Polynomial.map_natCast, Polynomial.map_one]
    simpa only [C_eq_natCast] using
      cubic_factor_eq (a : ℂ) (b : ℂ) (l : ℂ) (Complex.ofReal_ne_zero.mpr hl0)
        (by exact_mod_cast hroot)
  have hqC_ne : qC ≠ 0 := by
    intro h
    have h0 := congr_arg (fun p : ℂ[X] ↦ p.coeff 2) h
    simp [qC] at h0
  refine ⟨hl1, hmult, fun z hz hne ↦ ?_⟩
  rw [hfacC, roots_mul (mul_ne_zero (X_sub_C_ne_zero (l : ℂ)) hqC_ne), Multiset.mem_add,
    roots_X_sub_C, Multiset.mem_singleton] at hz
  rcases hz with rfl | hz_q
  · exact (hne rfl).elim
  · rw [mem_roots hqC_ne, IsRoot.def] at hz_q
    simp only [qC, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hz_q
    have hz_q' : z ^ 2 + (((l - (a : ℝ) : ℝ) : ℂ)) * z + ((l⁻¹ : ℝ) : ℂ) = 0 := by
      simpa [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_inv] using hz_q
    have hlt1 : l⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl1
    have hdisc' : (l - (a : ℝ)) ^ 2 < 4 * l⁻¹ := by
      simpa [div_eq_mul_inv] using hdisc
    exact norm_lt_one_of_quadratic_neg_disc hlt1 hdisc' hz_q'

private lemma exists_root_Ioo_cubic (a b : ℕ) {lo hi : ℝ} (hlo : lo < hi)
    (hneg : lo ^ 3 - (a : ℝ) * lo ^ 2 - (b : ℝ) * lo - 1 < 0)
    (hpos : 0 < hi ^ 3 - (a : ℝ) * hi ^ 2 - (b : ℝ) * hi - 1) :
    ∃ l ∈ Set.Ioo lo hi, l ^ 3 - (a : ℝ) * l ^ 2 - (b : ℝ) * l - 1 = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - (a : ℝ) * x ^ 2 - (b : ℝ) * x - 1
  have hcont : ContinuousOn f (Set.Icc lo hi) := by
    dsimp [f]
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Ioo (f lo) (f hi) := ⟨hneg, hpos⟩
  obtain ⟨l, hl_mem, hl_eq⟩ := intermediate_value_Ioo hlo.le hcont hmem
  exact ⟨l, hl_mem, hl_eq⟩

/-- The Rauzy substitution `sigma0` is a Pisot substitution. -/
theorem isPisotSubst_sigma0 : IsPisotSubst sigma0 := by
  obtain ⟨l, ⟨hl1, hl2⟩, hroot⟩ :=
    exists_root_Ioo_cubic 1 1 (lo := 1) (hi := 2) (by norm_num) (by norm_num) (by norm_num)
  have hdisc : (l - (1 : ℕ)) ^ 2 < 4 / l := by
    have hsq : (l - 1) ^ 2 < 1 := by nlinarith
    have hdiv : (2 : ℝ) < 4 / l := by
      rw [lt_div_iff₀ (zero_lt_one.trans hl1)]
      linarith
    norm_num
    linarith
  exact ⟨l, isPisotEigenvalue_of_charpoly_cubic (substMatrix sigma0) 1 1
    (by simpa using charpoly_substMatrix_sigma0) hl1 (by simpa using hroot) hdisc⟩

/-- The substitution `sigma1` is a Pisot substitution. -/
theorem isPisotSubst_sigma1 : IsPisotSubst sigma1 := by
  obtain ⟨l, ⟨hl1, hl2⟩, hroot⟩ :=
    exists_root_Ioo_cubic 0 1 (lo := 1) (hi := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hdisc : (l - (0 : ℕ)) ^ 2 < 4 / l := by
    have hsq : l ^ 2 < 9 / 4 := by nlinarith
    have hdiv : (8 / 3 : ℝ) < 4 / l := by
      rw [lt_div_iff₀ (zero_lt_one.trans hl1)]
      linarith
    norm_num
    linarith
  exact ⟨l, isPisotEigenvalue_of_charpoly_cubic (substMatrix sigma1) 0 1
    (by simpa using charpoly_substMatrix_sigma1) hl1 (by simpa using hroot) hdisc⟩

/-- The substitution `sigma2` is a Pisot substitution. -/
theorem isPisotSubst_sigma2 : IsPisotSubst sigma2 := by
  obtain ⟨l, ⟨hl1, hl2⟩, hroot⟩ :=
    exists_root_Ioo_cubic 2 1 (lo := 2) (hi := 3) (by norm_num) (by norm_num) (by norm_num)
  have hdisc : (l - (2 : ℕ)) ^ 2 < 4 / l := by
    have hsq : (l - 2) ^ 2 < 1 := by nlinarith
    have hdiv : (4 / 3 : ℝ) < 4 / l := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    norm_num
    linarith
  exact ⟨l, isPisotEigenvalue_of_charpoly_cubic (substMatrix sigma2) 2 1
    (by simpa using charpoly_substMatrix_sigma2) (by linarith) (by simpa using hroot) hdisc⟩

/-- The substitution `sigma3` is a Pisot substitution. -/
theorem isPisotSubst_sigma3 : IsPisotSubst sigma3 := by
  obtain ⟨l, ⟨hl1, hl2⟩, hroot⟩ :=
    exists_root_Ioo_cubic 1 0 (lo := 1) (hi := 2) (by norm_num) (by norm_num) (by norm_num)
  have hdisc : (l - (1 : ℕ)) ^ 2 < 4 / l := by
    have hsq : (l - 1) ^ 2 < 1 := by nlinarith
    have hdiv : (2 : ℝ) < 4 / l := by
      rw [lt_div_iff₀ (zero_lt_one.trans hl1)]
      linarith
    norm_num
    linarith
  exact ⟨l, isPisotEigenvalue_of_charpoly_cubic (substMatrix sigma3) 1 0
    (by simpa using charpoly_substMatrix_sigma3) hl1 (by simpa using hroot) hdisc⟩

/-- The tribonacci Pisot constant `λ ≈ 1.8393`, defined as the unique Pisot eigenvalue of
`substMatrix sigma0`. -/
noncomputable def rauzyPisot : ℝ :=
  Classical.choose isPisotSubst_sigma0

/-- Definitional expansion of `rauzyPisot`. -/
theorem rauzyPisot_def : rauzyPisot = Classical.choose isPisotSubst_sigma0 := rfl

/-- `rauzyPisot` is a Pisot eigenvalue of `substMatrix sigma0`. -/
theorem isPisotEigenvalue_rauzyPisot : (substMatrix sigma0).IsPisotEigenvalue rauzyPisot :=
  Classical.choose_spec isPisotSubst_sigma0

/-- Uniqueness of the Pisot eigenvalue of `substMatrix sigma0`. -/
theorem eq_rauzyPisot_of_isPisotEigenvalue {β : ℝ}
    (hβ : (substMatrix sigma0).IsPisotEigenvalue β) : β = rauzyPisot :=
  hβ.unique isPisotEigenvalue_rauzyPisot

/-- `1 < rauzyPisot`. -/
theorem one_lt_rauzyPisot : 1 < rauzyPisot :=
  isPisotEigenvalue_rauzyPisot.1

/-- `rauzyPisot` satisfies `rauzyPisot ^ 3 = rauzyPisot ^ 2 + rauzyPisot + 1`. -/
theorem rauzyPisot_cube_eq : rauzyPisot ^ 3 = rauzyPisot ^ 2 + rauzyPisot + 1 := by
  have hmult : ((substMatrix sigma0).map (Int.cast : ℤ → ℝ)).charpoly.rootMultiplicity
      rauzyPisot = 1 :=
    isPisotEigenvalue_rauzyPisot.2.1
  have hroot : IsRoot ((substMatrix sigma0).map (Int.cast : ℤ → ℝ)).charpoly rauzyPisot :=
    (rootMultiplicity_pos
      ((substMatrix sigma0).map (Int.cast : ℤ → ℝ)).charpoly_monic.ne_zero).mp
      (hmult ▸ zero_lt_one)
  rw [charpoly_map_intCast, charpoly_substMatrix_sigma0, IsRoot.def, eval_map_algebraMap] at hroot
  simp only [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at hroot
  linarith

/-- `rauzyPisot < 2`. -/
theorem rauzyPisot_lt_two : rauzyPisot < 2 := by
  have h1 := one_lt_rauzyPisot
  have hcube := rauzyPisot_cube_eq
  by_contra hle
  push Not at hle
  have hfac : rauzyPisot ^ 3 - rauzyPisot ^ 2 - rauzyPisot - 1 =
      (rauzyPisot - 2) * (rauzyPisot ^ 2 + rauzyPisot + 1) + 1 := by ring
  nlinarith

/-- `rauzyPisot` is a Pisot number (`TauCeti.IsPisot`). -/
theorem rauzyPisot_isPisot : TauCeti.IsPisot rauzyPisot :=
  isPisotEigenvalue_rauzyPisot.isPisot

/-- The Perron root of the real substitution matrix of `sigma0` equals `rauzyPisot`. -/
theorem perronRoot_substMatrix_sigma0 :
    ((substMatrix sigma0).map (Int.cast : ℤ → ℝ)).perronRoot = rauzyPisot := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := (substMatrix sigma0).map (Int.cast : ℤ → ℝ)
  have hprim : M.IsPrimitive := isPrimitive_substMatrix_sigma0_real
  obtain ⟨r, hr, v, hv, hMv⟩ := hprim.isIrreducible.exists_mulVec_eq_smul
  have hr_eq : M.perronRoot = r :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hprim.isIrreducible hr.le hv hMv
  have hmult : M.charpoly.rootMultiplicity r = 1 :=
    hprim.isIrreducible.rootMultiplicity_charpoly_eq_one hv hMv
  have hr_root : IsRoot M.charpoly r :=
    (rootMultiplicity_pos M.charpoly_monic.ne_zero).mp (hmult ▸ zero_lt_one)
  have hr_char : (r : ℂ) ∈ ((substMatrix sigma0).map (Int.cast : ℤ → ℂ)).charpoly.roots := by
    rw [mem_roots ((substMatrix sigma0).map (Int.cast : ℤ → ℂ)).charpoly_monic.ne_zero,
      charpoly_map_intCast, IsRoot.def, eval_map_algebraMap]
    have h1 := hr_root
    rw [charpoly_map_intCast, IsRoot.def, eval_map_algebraMap] at h1
    simpa [h1] using aeval_algebraMap_apply ℂ r (substMatrix sigma0).charpoly
  have hM3_nonneg : ∀ i j, 0 ≤ (M ^ 3) i j :=
    Matrix.pow_apply_nonneg hprim.nonneg 3
  have hM3_v : (M ^ 3) *ᵥ v ≤ r ^ 3 • v :=
    (Matrix.pow_mulVec_eq_pow_smul hMv 3).le
  have h3_ones : (3 : ℝ) • (fun _ : Fin 3 ↦ (1 : ℝ)) ≤ (M ^ 3) *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) := by
    have hM3_eq : M ^ 3 = ((substMatrix sigma0 ^ 3).map (Int.cast : ℤ → ℝ)) :=
      (map_pow (Int.castRingHom ℝ).mapMatrix (substMatrix sigma0) 3).symm
    rw [hM3_eq]
    intro i
    rw [substMatrix_sigma0]
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_three, pow_three, Matrix.mul_apply]
  have h3_le : (3 : ℝ) ≤ r ^ 3 :=
    Matrix.le_of_smul_le_mulVec hM3_nonneg hv hM3_v (fun _ ↦ zero_le_one)
      (fun h ↦ one_ne_zero (congr_fun h 0)) h3_ones
  have hr_gt1 : 1 < r := by
    by_contra hle
    push Not at hle
    have hle1 : r ^ 3 ≤ 1 := pow_le_one₀ hr.le hle
    linarith
  by_contra hne
  have hne_r : r ≠ rauzyPisot := hr_eq ▸ hne
  have hlt1 : ‖(r : ℂ)‖ < 1 :=
    isPisotEigenvalue_rauzyPisot.2.2 (r : ℂ) hr_char (by exact_mod_cast hne_r)
  rw [Complex.norm_real, Real.norm_of_nonneg hr.le] at hlt1
  linarith

end PisotSubstitutions

/-! ### 3. Perron eigenvector limit for primitive substitutions -/

section PerronLimit

/-- For a primitive substitution matrix on `Fin d` and any starting letter `a : Fin d`, the
normalized real word vectors `‖wordVecReal (σ.iterWord a n)‖⁻¹ • wordVecReal (σ.iterWord a n)`
converge to a strictly positive unit Perron eigenvector `vInf` of `(substMatrix σ).map Int.cast`.
-/
theorem tendsto_normalized_wordVecReal_of_isPrimitive_at {d : ℕ} (σ : WordMorphism (Fin d))
    (a : Fin d) (hprim : ((substMatrix σ).map (Int.cast : ℤ → ℝ)).IsPrimitive) :
    ∃ vInf : EuclideanSpace ℝ (Fin d), ‖vInf‖ = 1 ∧ (∀ i, 0 < vInf i) ∧
      ((substMatrix σ).map (Int.cast : ℤ → ℝ)) *ᵥ (vInf : Fin d → ℝ) =
        (((substMatrix σ).map (Int.cast : ℤ → ℝ)).perronRoot) • (vInf : Fin d → ℝ) ∧
      Tendsto (fun n ↦ (‖wordVecReal (σ.iterWord a n)‖)⁻¹ • wordVecReal (σ.iterWord a n))
        atTop (𝓝 vInf) := by
  let _ : Nonempty (Fin d) := ⟨a⟩
  let M : Matrix (Fin d) (Fin d) ℝ := (substMatrix σ).map (Int.cast : ℤ → ℝ)
  obtain ⟨hirr, hper⟩ :=
    Matrix.isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one.mp hprim
  obtain ⟨u, v, hr_pos, hu_pos, hv_pos, _, hMu, _, hPow⟩ :=
    Matrix.exists_perronProjection_of_isIrreducible_of_matrixPeriod_eq_one hirr hper
  let r : ℝ := M.perronRoot
  let P : Matrix (Fin d) (Fin d) ℝ := Matrix.vecMulVec u v
  let pCol : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ P i a)
  have hpCol_pos : ∀ i, 0 < pCol i := fun i ↦ mul_pos (hu_pos i) (hv_pos a)
  have hpCol_ne : pCol ≠ 0 :=
    fun h ↦ (hpCol_pos a).ne' (by simpa using congr_arg (fun x ↦ x a) h)
  let vInf : EuclideanSpace ℝ (Fin d) := (‖pCol‖)⁻¹ • pCol
  have hvInf_norm : ‖vInf‖ = 1 := norm_smul_inv_norm hpCol_ne
  have hvInf_pos : ∀ i, 0 < vInf i := fun i ↦
    mul_pos (inv_pos.mpr (norm_pos_iff.mpr hpCol_ne)) (hpCol_pos i)
  have hMp : M *ᵥ (fun i ↦ P i a) = r • fun i ↦ P i a := by
    have hPcol : (fun i ↦ P i a) = v a • u := by
      ext i
      simp [P, Matrix.vecMulVec_apply, mul_comm]
    rw [hPcol, mulVec_smul, hMu, smul_comm]
  have hvInf_eig : M *ᵥ (vInf : Fin d → ℝ) = r • (vInf : Fin d → ℝ) := by
    ext i
    have hi := congr_fun hMp i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi ⊢
    change ∑ j : Fin d, M i j * (‖pCol‖⁻¹ * P j a) = r * (‖pCol‖⁻¹ * P i a)
    calc
      ∑ j : Fin d, M i j * (‖pCol‖⁻¹ * P j a)
          = ‖pCol‖⁻¹ * ∑ j : Fin d, M i j * P j a := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      _ = ‖pCol‖⁻¹ * (r * P i a) := by rw [hi]
      _ = r * (‖pCol‖⁻¹ * P i a) := by ring
  let colMap : Matrix (Fin d) (Fin d) ℝ → EuclideanSpace ℝ (Fin d) :=
    fun A ↦ WithLp.toLp 2 (fun i ↦ A i a)
  have hcolMap_cont : Continuous colMap :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ (continuous_apply a).comp (continuous_apply i))
  let w : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ colMap ((r⁻¹ ^ n) • M ^ n)
  have hw_tendsto : Tendsto w atTop (𝓝 pCol) :=
    (hcolMap_cont.tendsto P).comp hPow
  have hnorm_inv_cont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖y‖)⁻¹ • y) pCol :=
    (ContinuousAt.inv₀ continuous_norm.continuousAt (norm_ne_zero_iff.mpr hpCol_ne)).smul
      continuous_id.continuousAt
  have hw_norm_tendsto : Tendsto (fun n ↦ (‖w n‖)⁻¹ • w n) atTop (𝓝 vInf) :=
    (hnorm_inv_cont.tendsto).comp hw_tendsto
  have hw_eq : ∀ n : ℕ,
      (‖w n‖)⁻¹ • w n =
        (‖wordVecReal (σ.iterWord a n)‖)⁻¹ • wordVecReal (σ.iterWord a n) := fun n ↦ by
    have hvec : w n = (r⁻¹ ^ n) • wordVecReal (σ.iterWord a n) := by
      ext i
      have hw := congr_fun (wordVecReal_iterWord σ a n) i
      simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hw
      change r⁻¹ ^ n * (M ^ n) i a = r⁻¹ ^ n * (wordVecReal (σ.iterWord a n) : Fin d → ℝ) i
      rw [hw]
    have hc : 0 < r⁻¹ ^ n := pow_pos (inv_pos.mpr hr_pos) n
    rw [hvec, norm_smul, Real.norm_of_nonneg hc.le, mul_inv, smul_smul, mul_assoc,
      mul_comm ‖wordVecReal (σ.iterWord a n)‖⁻¹ _, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  exact ⟨vInf, hvInf_norm, hvInf_pos, hvInf_eig, hw_norm_tendsto.congr hw_eq⟩

/-- For a primitive substitution matrix on `Fin d` (`0 < d`), the normalized iterated word vectors
`‖wordVecReal (σ.iterWord 0 n)‖⁻¹ • wordVecReal (σ.iterWord 0 n)` converge to a strictly positive
unit Perron eigenvector `vInf` of `(substMatrix σ).map Int.cast`. -/
theorem tendsto_normalized_wordVecReal_of_isPrimitive {d : ℕ} [NeZero d]
    (σ : WordMorphism (Fin d))
    (hprim : ((substMatrix σ).map (Int.cast : ℤ → ℝ)).IsPrimitive) :
    ∃ vInf : EuclideanSpace ℝ (Fin d), ‖vInf‖ = 1 ∧ (∀ i, 0 < vInf i) ∧
      ((substMatrix σ).map (Int.cast : ℤ → ℝ)) *ᵥ (vInf : Fin d → ℝ) =
        (((substMatrix σ).map (Int.cast : ℤ → ℝ)).perronRoot) • (vInf : Fin d → ℝ) ∧
      Tendsto (fun n ↦ (‖wordVecReal (σ.iterWord 0 n)‖)⁻¹ • wordVecReal (σ.iterWord 0 n))
        atTop (𝓝 vInf) :=
  tendsto_normalized_wordVecReal_of_isPrimitive_at σ 0 hprim

end PerronLimit

/-! ### 4. Contracting plane, Pisot domain, and Gram–Schmidt 2D coordinates -/

section ContractingPlaneAndDomains

/-- The contracting hyperplane orthogonal to `vInf` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def contractingPlane {d : ℕ} (vInf : EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (Submodule.span ℝ {vInf})ᗮ

/-- Definitional expansion of `contractingPlane`. -/
theorem contractingPlane_def {d : ℕ} (vInf : EuclideanSpace ℝ (Fin d)) :
    contractingPlane vInf = (Submodule.span ℝ {vInf})ᗮ := rfl

@[simp, grind =]
theorem mem_contractingPlane_iff {d : ℕ} {vInf x : EuclideanSpace ℝ (Fin d)} :
    x ∈ contractingPlane vInf ↔ ⟪vInf, x⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right

/-- The orthogonal projection onto `contractingPlane vInf`. -/
noncomputable def contractingProj {d : ℕ} (vInf : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (contractingPlane vInf).starProjection

/-- Definitional expansion of `contractingProj`. -/
theorem contractingProj_def {d : ℕ} (vInf : EuclideanSpace ℝ (Fin d)) :
    contractingProj vInf = (contractingPlane vInf).starProjection := rfl

/-- Every point projected by `contractingProj vInf` lies in `contractingPlane vInf`. -/
theorem contractingProj_mem {d : ℕ} (vInf x : EuclideanSpace ℝ (Fin d)) :
    contractingProj vInf x ∈ contractingPlane vInf :=
  (contractingPlane vInf).starProjection_apply_mem x

@[simp]
theorem contractingProj_eq_self_iff {d : ℕ} {vInf x : EuclideanSpace ℝ (Fin d)} :
    contractingProj vInf x = x ↔ x ∈ contractingPlane vInf :=
  Submodule.starProjection_eq_self_iff

/-- Elements of `contractingPlane vInf` are fixed by `contractingProj vInf`. -/
theorem contractingProj_of_mem {d : ℕ} {vInf x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ contractingPlane vInf) : contractingProj vInf x = x :=
  contractingProj_eq_self_iff.mpr hx

/-- The kernel of `contractingProj vInf` is `Submodule.span ℝ {vInf}`. -/
theorem contractingProj_eq_zero_iff {d : ℕ} {vInf x : EuclideanSpace ℝ (Fin d)} :
    contractingProj vInf x = 0 ↔ x ∈ Submodule.span ℝ {vInf} := by
  change x ∈ (contractingPlane vInf).starProjection.ker ↔ x ∈ Submodule.span ℝ {vInf}
  rw [Submodule.ker_starProjection, contractingPlane_def, Submodule.orthogonal_orthogonal]

/-- Inner product with any vector `r ∈ contractingPlane vInf` ignores `contractingProj vInf`. -/
theorem inner_contractingProj_eq {d : ℕ} {vInf r p : EuclideanSpace ℝ (Fin d)}
    (hr : r ∈ contractingPlane vInf) :
    ⟪r, contractingProj vInf p⟫_ℝ = ⟪r, p⟫_ℝ := by
  have hsub : p - contractingProj vInf p ∈ (contractingPlane vInf)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal p
  have h0 : ⟪r, p - contractingProj vInf p⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal (contractingPlane vInf) _).mp hsub r hr
  rw [inner_sub_right, sub_eq_zero] at h0
  exact h0.symm

/-- The `n`-th finite Pisot domain `R_n` for `σ` and `vInf`. -/
def pisotDomainAt {d : ℕ} [NeZero d] (σ : WordMorphism (Fin d))
    (vInf : EuclideanSpace ℝ (Fin d)) (n : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {0} ∪ { x | ∃ p : List (Fin d), p <+: σ.iterWord 0 n ∧ contractingProj vInf (wordVecReal p) = x }

/-- Definitional expansion of `pisotDomainAt`. -/
theorem pisotDomainAt_def {d : ℕ} [NeZero d] (σ : WordMorphism (Fin d))
    (vInf : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    pisotDomainAt σ vInf n =
      {0} ∪ { x | ∃ p : List (Fin d),
        p <+: σ.iterWord 0 n ∧ contractingProj vInf (wordVecReal p) = x } := rfl

@[simp, grind =]
theorem mem_pisotDomainAt_iff {d : ℕ} [NeZero d] {σ : WordMorphism (Fin d)}
    {vInf x : EuclideanSpace ℝ (Fin d)} {n : ℕ} :
    x ∈ pisotDomainAt σ vInf n ↔
      x = 0 ∨ ∃ p : List (Fin d), p <+: σ.iterWord 0 n ∧ contractingProj vInf (wordVecReal p) = x :=
  Iff.rfl

/-- Zero belongs to every finite Pisot domain `pisotDomainAt σ vInf n`. -/
theorem zero_mem_pisotDomainAt {d : ℕ} [NeZero d] (σ : WordMorphism (Fin d))
    (vInf : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    0 ∈ pisotDomainAt σ vInf n := Or.inl rfl

/-- The Pisot domain `R = ⋃ n, R_n` for `σ` and `vInf`. -/
def pisotDomain {d : ℕ} [NeZero d] (σ : WordMorphism (Fin d))
    (vInf : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ n : ℕ, pisotDomainAt σ vInf n

/-- Definitional expansion of `pisotDomain`. -/
theorem pisotDomain_def {d : ℕ} [NeZero d] (σ : WordMorphism (Fin d))
    (vInf : EuclideanSpace ℝ (Fin d)) :
    pisotDomain σ vInf = ⋃ n : ℕ, pisotDomainAt σ vInf n := rfl

@[simp, grind =]
theorem mem_pisotDomain_iff {d : ℕ} [NeZero d] {σ : WordMorphism (Fin d)}
    {vInf x : EuclideanSpace ℝ (Fin d)} :
    x ∈ pisotDomain σ vInf ↔ ∃ n : ℕ, x ∈ pisotDomainAt σ vInf n :=
  Set.mem_iUnion

/-- Every finite Pisot domain `pisotDomainAt σ vInf n` is contained in `pisotDomain σ vInf`. -/
theorem pisotDomainAt_subset_pisotDomain {d : ℕ} [NeZero d] (σ : WordMorphism (Fin d))
    (vInf : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    pisotDomainAt σ vInf n ⊆ pisotDomain σ vInf :=
  Set.subset_iUnion _ n

/-- Zero belongs to `pisotDomain σ vInf`. -/
theorem zero_mem_pisotDomain {d : ℕ} [NeZero d] (σ : WordMorphism (Fin d))
    (vInf : EuclideanSpace ℝ (Fin d)) :
    0 ∈ pisotDomain σ vInf :=
  mem_pisotDomain_iff.mpr ⟨0, zero_mem_pisotDomainAt σ vInf 0⟩

/-- Whenever `vInf 2 ≠ 0`, the three Gram–Schmidt input vectors
`‖vInf‖⁻¹ • vInf`, `e₀`, and `e₁` are linearly independent in `EuclideanSpace ℝ (Fin 3)`. -/
theorem linearIndependent_gramSchmidtInput3 {vInf : EuclideanSpace ℝ (Fin 3)}
    (hv2 : vInf 2 ≠ 0) :
    LinearIndependent ℝ
      ![‖vInf‖⁻¹ • vInf, EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)] := by
  have hv_ne : vInf ≠ 0 := fun h ↦ hv2 (by simp [h])
  have hnorm_ne : ‖vInf‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hsum : c 0 • (‖vInf‖⁻¹ • vInf) + c 1 • EuclideanSpace.single 0 (1 : ℝ) +
      c 2 • EuclideanSpace.single 1 (1 : ℝ) = 0 := by
    simpa [Fin.sum_univ_three, add_assoc] using hc
  have h2 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2) hsum
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
    Fin.reduceEq, ↓reduceIte, mul_zero, add_zero, PiLp.zero_apply] at h2
  have hc0 : c 0 = 0 := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd h (mul_ne_zero (inv_ne_zero hnorm_ne) hv2)
  have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hsum
  simp only [hc0, zero_smul, zero_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, ↓reduceIte, mul_one, Fin.reduceEq, mul_zero, add_zero,
    PiLp.zero_apply] at h0
  have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hsum
  simp only [hc0, zero_smul, zero_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, zero_add,
    PiLp.zero_apply] at h1
  fin_cases i
  · exact hc0
  · exact h0
  · exact h1

/-- Orthonormal basis of `EuclideanSpace ℝ (Fin 3)` produced by applying the Gram–Schmidt process
to `![‖vInf‖⁻¹ • vInf, e₀, e₁]`, valid whenever `vInf 2 ≠ 0`. -/
noncomputable def gramSchmidtBasis3 (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0) :
    OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  have hli := InnerProductSpace.gramSchmidtNormed_linearIndependent
    (linearIndependent_gramSchmidtInput3 hv2)
  OrthonormalBasis.mk
    (InnerProductSpace.gramSchmidtNormed_orthonormal (linearIndependent_gramSchmidtInput3 hv2))
    (by
      refine le_of_eq (Submodule.eq_top_of_finrank_eq ?_).symm
      rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin])

/-- Every basis vector `gramSchmidtBasis3 vInf hv2 i` equals the corresponding normalized
Gram–Schmidt vector. -/
theorem gramSchmidtBasis3_apply (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0)
    (i : Fin 3) :
    gramSchmidtBasis3 vInf hv2 i =
      InnerProductSpace.gramSchmidtNormed ℝ
        ![‖vInf‖⁻¹ • vInf, EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)] i := by
  unfold gramSchmidtBasis3
  rw [OrthonormalBasis.coe_mk]

/-- The `0`-th vector of `gramSchmidtBasis3 vInf hv2` is the unit vector `‖vInf‖⁻¹ • vInf`. -/
theorem gramSchmidtBasis3_zero (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0) :
    gramSchmidtBasis3 vInf hv2 0 = ‖vInf‖⁻¹ • vInf := by
  have hv_ne : vInf ≠ 0 := fun h ↦ hv2 (by simp [h])
  let f : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![‖vInf‖⁻¹ • vInf, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  have hgs0 : InnerProductSpace.gramSchmidt ℝ f 0 = ‖vInf‖⁻¹ • vInf := by
    change InnerProductSpace.gramSchmidt ℝ f (⊥ : Fin 3) = _
    rw [InnerProductSpace.gramSchmidt_bot]
    rfl
  have hnorm : ‖‖vInf‖⁻¹ • vInf‖ = 1 := norm_smul_inv_norm hv_ne
  rw [gramSchmidtBasis3_apply]
  change InnerProductSpace.gramSchmidtNormed ℝ f 0 = ‖vInf‖⁻¹ • vInf
  rw [InnerProductSpace.gramSchmidtNormed, hgs0, hnorm]
  simp

/-- Every basis vector `gramSchmidtBasis3 vInf hv2 i` with `i ≠ 0` lies in
`contractingPlane vInf`. -/
theorem gramSchmidtBasis3_mem_contractingPlane (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) {i : Fin 3} (hi : i ≠ 0) :
    gramSchmidtBasis3 vInf hv2 i ∈ contractingPlane vInf := by
  have hv_ne : vInf ≠ 0 := fun h ↦ hv2 (by simp [h])
  have hnorm_ne : ‖vInf‖ ≠ 0 := norm_ne_zero_iff.mpr hv_ne
  have horth : ⟪gramSchmidtBasis3 vInf hv2 0, gramSchmidtBasis3 vInf hv2 i⟫_ℝ = 0 :=
    (gramSchmidtBasis3 vInf hv2).inner_eq_zero hi.symm
  rw [gramSchmidtBasis3_zero, inner_smul_left, RCLike.conj_to_real, mul_eq_zero] at horth
  rw [mem_contractingPlane_iff]
  exact horth.resolve_left (inv_ne_zero hnorm_ne)

/-- The 2D coordinate projection on `EuclideanSpace ℝ (Fin 3)` into the contracting plane
`contractingPlane vInf`, using the orthonormal pair `gramSchmidtBasis3 vInf hv2 1` and
`gramSchmidtBasis3 vInf hv2 2`. -/
noncomputable def planeCoords (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2
    ![⟪gramSchmidtBasis3 vInf hv2 1, contractingProj vInf p⟫_ℝ,
      ⟪gramSchmidtBasis3 vInf hv2 2, contractingProj vInf p⟫_ℝ]
  map_add' p q := by
    ext i
    fin_cases i <;> simp [map_add, inner_add_right]
  map_smul' c p := by
    ext i
    fin_cases i <;> simp [map_smul, inner_smul_right]

@[simp, grind =]
theorem planeCoords_apply_zero (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0)
    (p : EuclideanSpace ℝ (Fin 3)) :
    planeCoords vInf hv2 p 0 = ⟪gramSchmidtBasis3 vInf hv2 1, contractingProj vInf p⟫_ℝ := rfl

@[simp, grind =]
theorem planeCoords_apply_one (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0)
    (p : EuclideanSpace ℝ (Fin 3)) :
    planeCoords vInf hv2 p 1 = ⟪gramSchmidtBasis3 vInf hv2 2, contractingProj vInf p⟫_ℝ := rfl

/-- The first coordinate of `planeCoords vInf hv2 p` equals `⟪r₀, p⟫_ℝ`. -/
theorem planeCoords_apply_zero_eq_inner (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0)
    (p : EuclideanSpace ℝ (Fin 3)) :
    planeCoords vInf hv2 p 0 = ⟪gramSchmidtBasis3 vInf hv2 1, p⟫_ℝ := by
  rw [planeCoords_apply_zero, inner_contractingProj_eq]
  exact gramSchmidtBasis3_mem_contractingPlane vInf hv2 (by decide)

/-- The second coordinate of `planeCoords vInf hv2 p` equals `⟪r₁, p⟫_ℝ`. -/
theorem planeCoords_apply_one_eq_inner (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0)
    (p : EuclideanSpace ℝ (Fin 3)) :
    planeCoords vInf hv2 p 1 = ⟪gramSchmidtBasis3 vInf hv2 2, p⟫_ℝ := by
  rw [planeCoords_apply_one, inner_contractingProj_eq]
  exact gramSchmidtBasis3_mem_contractingPlane vInf hv2 (by decide)

/-- A vector `p : EuclideanSpace ℝ (Fin 3)` satisfies `planeCoords vInf hv2 p = 0` if and only if
`p ∈ Submodule.span ℝ {vInf}`. -/
theorem planeCoords_eq_zero_iff_mem_span (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0)
    (p : EuclideanSpace ℝ (Fin 3)) :
    planeCoords vInf hv2 p = 0 ↔ p ∈ Submodule.span ℝ {vInf} := by
  let b := gramSchmidtBasis3 vInf hv2
  constructor
  · intro hp
    have hc1 : ⟪b 1, p⟫_ℝ = 0 := by
      have h0 : planeCoords vInf hv2 p 0 = 0 := by
        simpa using congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hp
      rwa [planeCoords_apply_zero_eq_inner] at h0
    have hc2 : ⟪b 2, p⟫_ℝ = 0 := by
      have h1 : planeCoords vInf hv2 p 1 = 0 := by
        simpa using congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hp
      rwa [planeCoords_apply_one_eq_inner] at h1
    have hrepr : p = ⟪b 0, p⟫_ℝ • b 0 := by
      calc
        p = ∑ i : Fin 3, ⟪b i, p⟫_ℝ • b i := (b.sum_repr' p).symm
        _ = ⟪b 0, p⟫_ℝ • b 0 + ⟪b 1, p⟫_ℝ • b 1 + ⟪b 2, p⟫_ℝ • b 2 := by
            rw [Fin.sum_univ_three, add_assoc]
        _ = ⟪b 0, p⟫_ℝ • b 0 := by simp [hc1, hc2]
    rw [hrepr]
    have hb0 : b 0 = ‖vInf‖⁻¹ • vInf := gramSchmidtBasis3_zero vInf hv2
    rw [hb0, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton vInf))
  · intro hp
    rw [← contractingProj_eq_zero_iff] at hp
    ext i
    fin_cases i <;> simp [hp]

/-- `planeCoords vInf hv2` is injective on `contractingPlane vInf`. -/
theorem planeCoords_injOn_contractingPlane (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) :
    Set.InjOn (planeCoords vInf hv2) (contractingPlane vInf) := by
  intro x hx y hy hxy
  have hzero : planeCoords vInf hv2 (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hspan : x - y ∈ Submodule.span ℝ {vInf} :=
    (planeCoords_eq_zero_iff_mem_span vInf hv2 (x - y)).mp hzero
  have hperp : x - y ∈ contractingPlane vInf := (contractingPlane vInf).sub_mem hx hy
  have hbot : x - y ∈ (Submodule.span ℝ {vInf}) ⊓ (Submodule.span ℝ {vInf})ᗮ := ⟨hspan, hperp⟩
  rw [(Submodule.span ℝ {vInf}).orthogonal_disjoint.eq_bot, Submodule.mem_bot] at hbot
  exact sub_eq_zero.mp hbot

/-- On `EuclideanSpace ℝ (Fin 3)`, `‖planeCoords vInf hv2 p‖ = ‖contractingProj vInf p‖`. -/
theorem norm_planeCoords_eq_norm_contractingProj (vInf : EuclideanSpace ℝ (Fin 3))
    (hv2 : vInf 2 ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖planeCoords vInf hv2 p‖ = ‖contractingProj vInf p‖ := by
  let b := gramSchmidtBasis3 vInf hv2
  let q := contractingProj vInf p
  have hq0 : ⟪b 0, q⟫_ℝ = 0 := by
    have hmem : q ∈ contractingPlane vInf := contractingProj_mem vInf p
    rw [mem_contractingPlane_iff] at hmem
    have hb0 : b 0 = ‖vInf‖⁻¹ • vInf := gramSchmidtBasis3_zero vInf hv2
    rw [hb0, inner_smul_left, RCLike.conj_to_real, hmem, mul_zero]
  have hsq : ‖planeCoords vInf hv2 p‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hparseval := b.sum_sq_inner_right q
    rw [Fin.sum_univ_three, hq0, zero_pow two_ne_zero, zero_add] at hparseval
    simpa [q, b] using hparseval
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The 2D projected standard basis vector `u_c = planeCoords vInf hv2 e_c` for letter `c : Fin 3`.
-/
noncomputable def uVecOf (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0) (c : Fin 3) :
    EuclideanSpace ℝ (Fin 2) :=
  planeCoords vInf hv2 (EuclideanSpace.single c 1)

/-- Definitional expansion of `uVecOf`. -/
theorem uVecOf_def (vInf : EuclideanSpace ℝ (Fin 3)) (hv2 : vInf 2 ≠ 0) (c : Fin 3) :
    uVecOf vInf hv2 c = planeCoords vInf hv2 (EuclideanSpace.single c 1) := rfl

end ContractingPlaneAndDomains

end Papers.arxiv_2308_10213
