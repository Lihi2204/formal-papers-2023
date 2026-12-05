module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Baraviera, Pedro Duarte, Longmei
   Shu, Maria Joana Torres, "Isospectral Reductions of Non-negative Matrices", arXiv:2308.00063,
   https://arxiv.org/abs/2308.00063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Probability.MarkovChain.Unichain
public import Mathlib.Analysis.Matrix.MeasurableSpace

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Column-Stochastic Markov Classes, Inner Spectral Radius, and Non-Criticality

This module formalizes Section 3 (lines 224–285: column-stochastic matrices, probability simplex,
communicating and essential classes, inner spectral radius, and the characterization of
non-critical stochastic matrices) of Baraviera, Duarte, Shu, and Torres,
*Isospectral Reductions of Non-negative Matrices* (`arXiv:2308.00063`), in Lean with standard
axioms.

## Main declarations

* **Column-stochastic Markov structure**:
  `Papers.arxiv_2308_00063.probSimplex`, `Papers.arxiv_2308_00063.IsColStationary`,
  `Papers.arxiv_2308_00063.ColLeadsTo`, `Papers.arxiv_2308_00063.ColCommunicates`,
  `Papers.arxiv_2308_00063.IsColClass`, `Papers.arxiv_2308_00063.IsEssentialClass`,
  `Papers.arxiv_2308_00063.IsAperiodicClass`, and bridges to `Matrix.rowStochastic`,
  `Convexity.StdSimplex`, `Matrix.HasAccess`, `Matrix.IsUnichain`, `Matrix.IsPrimitive`,
  and `Matrix.statePeriod`.
* **Inner spectral radius & non-criticality**:
  `Papers.arxiv_2308_00063.IsNonCritical`, `Papers.arxiv_2308_00063.IsCritical`,
  `Papers.arxiv_2308_00063.innerSpectralRadius`, sorted characteristic-root characterizations
  `Papers.arxiv_2308_00063.innerSpectralRadius_eq_max_roots_erase_one` and
  `Papers.arxiv_2308_00063.exists_sorted_charpoly_roots_innerSpectralRadius`,
  primitivity implication `Papers.arxiv_2308_00063.isNonCritical_of_isPrimitive` together with
  counterexample `Papers.arxiv_2308_00063.nonPrimitiveNonCriticalFinTwo_spec`, and the three-way
  characterization `Papers.arxiv_2308_00063.tfae_isNonCritical`.

## Source correspondence

* Section 3, lines 224–285: stochastic matrices, simplex $\Delta^{n-1}$, primitivity vs
  non-criticality, leads-to and essential classes, Definition 3.1 (`innerSpectralRadius`),
  Proposition 3.1 (`\label{non-critical characterization}` -> `tfae_isNonCritical`), and critical
  matrices (`isCritical_iff_innerSpectralRadius_eq_one`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2308_00063

/-! ### 1. Column-Stochastic Matrices, Probability Simplex, Leads-To, and Essential Classes -/

section StochasticAndClasses

/-- The probability simplex `{x : ι → ℝ | ProbabilityTheory.IsProbDist x}` of nonnegative column
vectors whose coordinates sum to `1`. -/
def probSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {x | IsProbDist x}

/-- Definitional equality for `probSimplex`. -/
theorem probSimplex_def (ι : Type*) [Fintype ι] :
    probSimplex ι = {x | IsProbDist x} := rfl

variable {ι : Type*} [Fintype ι]

private lemma mem_colStochastic_iff_entry_and_colSum [DecidableEq ι] (A : Matrix ι ι ℝ) :
    A ∈ Matrix.colStochastic ℝ ι ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ j, ∑ i, A i j = 1 :=
  Matrix.mem_colStochastic_iff_sum

/-- A real matrix `A` is column-stochastic if and only if `Aᵀ` is row-stochastic. -/
theorem mem_colStochastic_iff_transpose_mem_rowStochastic [DecidableEq ι] (A : Matrix ι ι ℝ) :
    A ∈ Matrix.colStochastic ℝ ι ↔ Aᵀ ∈ Matrix.rowStochastic ℝ ι := by
  rw [Matrix.mem_colStochastic_iff_sum, Matrix.mem_rowStochastic_iff_sum]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ h1 j i, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ h1 j i, h2⟩⟩

/-- A real matrix `A` is column-stochastic if and only if `Aᵀ` satisfies
`ProbabilityTheory.IsStochasticMatrix`. -/
theorem mem_colStochastic_iff_isStochasticMatrix_transpose [DecidableEq ι] (A : Matrix ι ι ℝ) :
    A ∈ Matrix.colStochastic ℝ ι ↔ IsStochasticMatrix Aᵀ := by
  rw [Matrix.mem_colStochastic_iff_sum, isStochasticMatrix_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ h1 j i, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i j ↦ h1 j i, h2⟩⟩

/-- Membership in `probSimplex ι` unfolds to `ProbabilityTheory.IsProbDist`. -/
@[simp, grind =]
theorem mem_probSimplex_iff {x : ι → ℝ} :
    x ∈ probSimplex ι ↔ IsProbDist x := Iff.rfl

/-- Coordinatewise characterization of `probSimplex ι`: nonnegative coordinates summing to `1`. -/
theorem mem_probSimplex_iff_nonneg_and_sum {x : ι → ℝ} :
    x ∈ probSimplex ι ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 :=
  isProbDist_iff

/-- Bridge between `probSimplex ι` and weight vectors of `Convexity.StdSimplex ℝ ι`. -/
theorem mem_probSimplex_iff_mem_range_stdSimplex {x : ι → ℝ} :
    x ∈ probSimplex ι ↔ x ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ)) :=
  isProbDist_iff_mem_stdSimplex

/-- Multiplication by a column-stochastic matrix preserves `probSimplex ι`. -/
theorem mulVec_mem_probSimplex [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) {x : ι → ℝ} (hx : x ∈ probSimplex ι) :
    A *ᵥ x ∈ probSimplex ι := by
  have hAT : IsStochasticMatrix Aᵀ := (mem_colStochastic_iff_isStochasticMatrix_transpose A).mp hA
  have hvec : A *ᵥ x = x ᵥ* Aᵀ := by rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  rw [mem_probSimplex_iff, hvec]
  exact hAT.vecMul_isProbDist hx

/-- A column vector `v` is stationary for `A` if `v` is a probability distribution and
`A *ᵥ v = v`. -/
def IsColStationary (A : Matrix ι ι ℝ) (v : ι → ℝ) : Prop :=
  IsProbDist v ∧ A *ᵥ v = v

/-- Definitional equality for `IsColStationary`. -/
theorem isColStationary_def (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    IsColStationary A v = (IsProbDist v ∧ A *ᵥ v = v) := rfl

/-- Unfolding equivalence for `IsColStationary`. -/
@[simp, grind =]
theorem isColStationary_iff {A : Matrix ι ι ℝ} {v : ι → ℝ} :
    IsColStationary A v ↔ IsProbDist v ∧ A *ᵥ v = v := Iff.rfl

/-- `IsColStationary A v` is equivalent to row-stochastic stationarity of `v` for `Aᵀ`. -/
theorem isColStationary_iff_transpose {A : Matrix ι ι ℝ} {v : ι → ℝ} :
    IsColStationary A v ↔ IsProbDist v ∧ IsStationaryMeasure Aᵀ v := by
  rw [isColStationary_iff, isStationaryMeasure_iff, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]

variable [DecidableEq ι]

/-- In a column-stochastic transition convention, vertex `i` leads to vertex `j` if
`0 < (A ^ m) j i` for some `m ≥ 1`. -/
def ColLeadsTo (A : Matrix ι ι ℝ) (i j : ι) : Prop :=
  ∃ m ≥ 1, 0 < (A ^ m) j i

/-- Definitional equality for `ColLeadsTo`. -/
theorem colLeadsTo_def (A : Matrix ι ι ℝ) (i j : ι) :
    ColLeadsTo A i j = (∃ m ≥ 1, 0 < (A ^ m) j i) := rfl

/-- Unfolding equivalence for `ColLeadsTo`. -/
@[simp, grind =]
theorem colLeadsTo_iff {A : Matrix ι ι ℝ} {i j : ι} :
    ColLeadsTo A i j ↔ ∃ m ≥ 1, 0 < (A ^ m) j i := Iff.rfl

/-- `ColLeadsTo A i j` is equivalent to `Matrix.HasAccess Aᵀ i j`. -/
theorem colLeadsTo_iff_hasAccess_transpose (A : Matrix ι ι ℝ) (i j : ι) :
    ColLeadsTo A i j ↔ Aᵀ.HasAccess i j := by
  rw [colLeadsTo_iff, Matrix.hasAccess_transpose_iff, Matrix.hasAccess_def]

/-- Two vertices `i` and `j` communicate under column transitions of `A` if each leads to the
other. -/
def ColCommunicates (A : Matrix ι ι ℝ) (i j : ι) : Prop :=
  ColLeadsTo A i j ∧ ColLeadsTo A j i

/-- Definitional equality for `ColCommunicates`. -/
theorem colCommunicates_def (A : Matrix ι ι ℝ) (i j : ι) :
    ColCommunicates A i j = (ColLeadsTo A i j ∧ ColLeadsTo A j i) := rfl

/-- Unfolding equivalence for `ColCommunicates`. -/
@[simp, grind =]
theorem colCommunicates_iff {A : Matrix ι ι ℝ} {i j : ι} :
    ColCommunicates A i j ↔ ColLeadsTo A i j ∧ ColLeadsTo A j i := Iff.rfl

/-- `ColCommunicates A i j` is equivalent to `Matrix.Communicates Aᵀ i j`. -/
theorem colCommunicates_iff_communicates_transpose (A : Matrix ι ι ℝ) (i j : ι) :
    ColCommunicates A i j ↔ Aᵀ.Communicates i j := by
  rw [colCommunicates_iff, Matrix.communicates_def, colLeadsTo_iff_hasAccess_transpose,
    colLeadsTo_iff_hasAccess_transpose]

/-- A nonempty vertex set `C` is a communicating class of `A` if all pairs in `C` communicate and
`C` is saturated under `ColCommunicates`. -/
def IsColClass (A : Matrix ι ι ℝ) (C : Set ι) : Prop :=
  C.Nonempty ∧ (∀ i ∈ C, ∀ j ∈ C, ColCommunicates A i j) ∧
    (∀ i ∈ C, ∀ j, ColCommunicates A i j → j ∈ C)

/-- Definitional equality for `IsColClass`. -/
theorem isColClass_def (A : Matrix ι ι ℝ) (C : Set ι) :
    IsColClass A C = (C.Nonempty ∧ (∀ i ∈ C, ∀ j ∈ C, ColCommunicates A i j) ∧
      (∀ i ∈ C, ∀ j, ColCommunicates A i j → j ∈ C)) := rfl

/-- Unfolding equivalence for `IsColClass`. -/
@[simp, grind =]
theorem isColClass_iff {A : Matrix ι ι ℝ} {C : Set ι} :
    IsColClass A C ↔ C.Nonempty ∧ (∀ i ∈ C, ∀ j ∈ C, ColCommunicates A i j) ∧
      (∀ i ∈ C, ∀ j, ColCommunicates A i j → j ∈ C) := Iff.rfl

/-- `IsColClass A C` is equivalent to `Matrix.IsCommunicatingClass Aᵀ C`. -/
theorem isColClass_iff_isCommunicatingClass_transpose (A : Matrix ι ι ℝ) (C : Set ι) :
    IsColClass A C ↔ Aᵀ.IsCommunicatingClass C := by
  rw [isColClass_iff, Matrix.isCommunicatingClass_def]
  simp only [colCommunicates_iff_communicates_transpose]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h i hi k hk hcomm ↦ hk (h i hi k hcomm),
    fun h i hi k hcomm ↦ by by_contra hk; exact h i hi k hk hcomm⟩

/-- A communicating class `C` of `A` is essential if no vertex in `C` leads to a vertex outside
`C`. -/
def IsEssentialClass (A : Matrix ι ι ℝ) (C : Set ι) : Prop :=
  IsColClass A C ∧ ∀ i ∈ C, ∀ j, ColLeadsTo A i j → j ∈ C

/-- Definitional equality for `IsEssentialClass`. -/
theorem isEssentialClass_def (A : Matrix ι ι ℝ) (C : Set ι) :
    IsEssentialClass A C = (IsColClass A C ∧ ∀ i ∈ C, ∀ j, ColLeadsTo A i j → j ∈ C) := rfl

/-- Unfolding equivalence for `IsEssentialClass`. -/
@[simp, grind =]
theorem isEssentialClass_iff {A : Matrix ι ι ℝ} {C : Set ι} :
    IsEssentialClass A C ↔ IsColClass A C ∧ ∀ i ∈ C, ∀ j, ColLeadsTo A i j → j ∈ C := Iff.rfl

private lemma pow_transpose_eq_zero_of_closed {P : Matrix ι ι ℝ} {C : Set ι}
    (hclosed : ∀ x ∈ C, ∀ z ∉ C, P x z = 0) (m : ℕ) {x z : ι} (hx : x ∈ C) (hz : z ∉ C) :
    (P ^ m) x z = 0 := by
  induction m generalizing x with
  | zero =>
    have hxz : x ≠ z := fun h ↦ hz (h ▸ hx)
    simp [hxz]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : w ∈ C
    · rw [ih hw, mul_zero]
    · rw [hclosed x hx w hw, zero_mul]

/-- For a column-stochastic matrix `A`, `IsEssentialClass A C` is equivalent to `C` being a closed
communicating class of the row-stochastic transpose `Aᵀ`. -/
theorem isEssentialClass_iff_closedClass_transpose {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) (C : Set ι) :
    IsEssentialClass A C ↔
      (∃ y : ι, C = {z : ι | (∃ m : ℕ, 0 < ((Aᵀ) ^ m) y z) ∧ (∃ n : ℕ, 0 < ((Aᵀ) ^ n) z y)}) ∧
        ∀ x ∈ C, ∀ z ∉ C, Aᵀ x z = 0 := by
  set P := Aᵀ
  have hP : IsStochasticMatrix P := (mem_colStochastic_iff_isStochasticMatrix_transpose A).mp hA
  have hpow (m : ℕ) (x y : ι) : (P ^ m) x y = (A ^ m) y x := by
    rw [← Matrix.transpose_pow, Matrix.transpose_apply]
  constructor
  · rintro ⟨⟨⟨y, hyC⟩, hcomm, hsat⟩, hess⟩
    refine ⟨⟨y, ?_⟩, fun x hx z hz ↦ ?_⟩
    · ext z
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hzC
        obtain ⟨⟨m, _, hm⟩, ⟨n, _, hn⟩⟩ := hcomm y hyC z hzC
        exact ⟨⟨m, by rwa [hpow]⟩, ⟨n, by rwa [hpow]⟩⟩
      · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
        by_cases hzy : z = y
        · exact hzy ▸ hyC
        · have hm1 : 1 ≤ m := by
            by_contra hm0
            have hm_zero : m = 0 := by omega
            subst hm_zero
            simp [Ne.symm hzy] at hm
          have hn1 : 1 ≤ n := by
            by_contra hn0
            have hn_zero : n = 0 := by omega
            subst hn_zero
            simp [hzy] at hn
          exact hsat y hyC z ⟨⟨m, hm1, by rwa [← hpow]⟩, ⟨n, hn1, by rwa [← hpow]⟩⟩
    · refine le_antisymm (le_of_not_gt fun hpos ↦ hz ?_) (hP.nonneg x z)
      exact hess x hx z ⟨1, le_rfl, by simpa [P] using hpos⟩
  · rintro ⟨⟨y, rfl⟩, hclosed⟩
    set S : Set ι := {z : ι | (∃ m : ℕ, 0 < (P ^ m) y z) ∧ (∃ n : ℕ, 0 < (P ^ n) z y)}
    have hyS : y ∈ S := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
    have hex_pos : ∃ w : ι, 0 < P y w := by
      by_contra! hall
      have h0 : ∑ w : ι, P y w = 0 :=
        Finset.sum_eq_zero fun w _ ↦ le_antisymm (hall w) (hP.nonneg y w)
      linarith [hP.row_sum y]
    obtain ⟨w, hyw⟩ := hex_pos
    have hwS : w ∈ S := by
      by_contra hw
      exact hyw.ne' (hclosed y hyS w hw)
    obtain ⟨_, ⟨n₀, hw_to_y⟩⟩ := hwS
    have hy_self : P.HasAccess y y := ⟨1 + n₀, by omega,
      Matrix.pow_apply_add_pos_of_pos hP.nonneg (by simpa using hyw) hw_to_y⟩
    have hhas (a b : ι) (hab : ∃ m : ℕ, 0 < (P ^ m) a b) (hself : P.HasAccess a a) :
        P.HasAccess a b := by
      obtain ⟨m, hm⟩ := hab
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hab_eq : a = b := by
          by_contra hne
          simp [hne] at hm
        exact hab_eq ▸ hself
      · exact ⟨m, hm_pos, hm⟩
    have hcomm_y (z : ι) (hz : z ∈ S) : P.Communicates y z := by
      have hyz : P.HasAccess y z := hhas y z hz.1 hy_self
      obtain ⟨n, hzy0⟩ := hz.2
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hzy_eq : z = y := by
          by_contra hne
          simp [hne] at hzy0
        subst hzy_eq
        exact ⟨hy_self, hy_self⟩
      · exact ⟨hyz, ⟨n, hn_pos, hzy0⟩⟩
    refine ⟨⟨⟨y, hyS⟩, fun a ha b hb ↦ ?_, fun a ha b hab ↦ ?_⟩, fun a ha b hab ↦ ?_⟩
    · rw [colCommunicates_iff_communicates_transpose]
      exact (hcomm_y a ha).symm.trans hP.nonneg (hcomm_y b hb)
    · rw [colCommunicates_iff_communicates_transpose] at hab
      have hyb := (hcomm_y a ha).trans hP.nonneg hab
      obtain ⟨⟨m, _, hm⟩, ⟨n, _, hn⟩⟩ := hyb
      exact ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    · rw [colLeadsTo_iff_hasAccess_transpose] at hab
      obtain ⟨m, _, hm⟩ := hab
      by_contra hb
      exact hm.ne' (pow_transpose_eq_zero_of_closed hclosed m ha hb)

/-- For `A ∈ Matrix.colStochastic ℝ ι`, `A` admits a unique essential class if and only if `Aᵀ`
is unichain (`Matrix.IsUnichain Aᵀ`). -/
theorem existsUnique_isEssentialClass_iff_isUnichain_transpose {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) :
    (∃! C : Set ι, IsEssentialClass A C) ↔ Aᵀ.IsUnichain := by
  have hAT : IsStochasticMatrix Aᵀ := (mem_colStochastic_iff_isStochasticMatrix_transpose A).mp hA
  rw [Matrix.isUnichain_iff, and_iff_right hAT]
  exact existsUnique_congr fun C ↦ isEssentialClass_iff_closedClass_transpose hA C

/-- A vertex subset `C` is an aperiodic class of `A` if for every `i ∈ C`, `(A ^ m) i i > 0` for
all sufficiently large `m`. -/
def IsAperiodicClass (A : Matrix ι ι ℝ) (C : Set ι) : Prop :=
  ∀ i ∈ C, ∃ N : ℕ, ∀ m ≥ N, 0 < (A ^ m) i i

/-- Definitional equality for `IsAperiodicClass`. -/
theorem isAperiodicClass_def (A : Matrix ι ι ℝ) (C : Set ι) :
    IsAperiodicClass A C = ∀ i ∈ C, ∃ N : ℕ, ∀ m ≥ N, 0 < (A ^ m) i i := rfl

/-- Unfolding equivalence for `IsAperiodicClass`. -/
@[simp, grind =]
theorem isAperiodicClass_iff {A : Matrix ι ι ℝ} {C : Set ι} :
    IsAperiodicClass A C ↔ ∀ i ∈ C, ∃ N : ℕ, ∀ m ≥ N, 0 < (A ^ m) i i := Iff.rfl

/-- On an essential class `C` of a nonnegative matrix `A`, `IsAperiodicClass A C` is equivalent to
primitivity of the principal submatrix `A.submatrix Subtype.val Subtype.val` on `C`. -/
theorem isAperiodicClass_iff_submatrix_isPrimitive {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {C : Set ι} [DecidablePred (· ∈ C)] (hC : IsEssentialClass A C) :
    IsAperiodicClass A C ↔ (A.submatrix (Subtype.val : ↥C → ι) Subtype.val).IsPrimitive := by
  have hAT_nn : ∀ i j, 0 ≤ Aᵀ i j := fun i j ↦ hA j i
  have hCommT : Aᵀ.IsCommunicatingClass C :=
    (isColClass_iff_isCommunicatingClass_transpose A C).mp hC.1
  have hCommA : A.IsCommunicatingClass C := by
    obtain ⟨hne, h1, h2⟩ := hCommT
    refine ⟨hne, fun i hi j hj ↦ (Matrix.communicates_transpose_iff A i j).mp (h1 i hi j hj),
      fun i hi k hk hcomm ↦ h2 i hi k hk ((Matrix.communicates_transpose_iff A i k).mpr hcomm)⟩
  have hIrr : (Matrix.submatrixClass A C).IsIrreducible :=
    Matrix.isIrreducible_submatrixClass hA hCommA
  change IsAperiodicClass A C ↔ (Matrix.submatrixClass A C).IsPrimitive
  rw [Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic, and_iff_right hIrr,
    Matrix.isAperiodic_iff, isAperiodicClass_iff]
  refine ⟨fun h x ↦ ?_, fun h i hi ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h x.1 x.2
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Matrix.pow_submatrixClass_eq_of_isCommunicatingClass hA hCommA k x x]
    exact hN k hk
  · obtain ⟨N, hN⟩ := h ⟨i, hi⟩
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [← Matrix.pow_submatrixClass_eq_of_isCommunicatingClass hA hCommA m ⟨i, hi⟩ ⟨i, hi⟩]
    exact hN m hm

/-- On an essential class `C` of a nonnegative matrix `A`, `IsAperiodicClass A C` is equivalent to
`Matrix.statePeriod Aᵀ i = 1` for any `i ∈ C`. -/
theorem isAperiodicClass_iff_statePeriod_transpose_eq_one {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {C : Set ι} (hC : IsEssentialClass A C) {i : ι} (hi : i ∈ C) :
    IsAperiodicClass A C ↔ Matrix.statePeriod Aᵀ i = 1 := by
  have _ : Fintype ↥C := Fintype.ofFinite ↥C
  have hAT_nn : ∀ x y, 0 ≤ Aᵀ x y := fun x y ↦ hA y x
  have hCommT : Aᵀ.IsCommunicatingClass C :=
    (isColClass_iff_isCommunicatingClass_transpose A C).mp hC.1
  have _ : Nonempty ↥C := ⟨⟨i, hi⟩⟩
  have hIrrT : (Matrix.submatrixClass Aᵀ C).IsIrreducible :=
    Matrix.isIrreducible_submatrixClass hAT_nn hCommT
  rw [← Matrix.matrixPeriod_submatrixClass_eq_statePeriod hAT_nn hCommT hi,
    ← Matrix.isAperiodic_iff_matrixPeriod_eq_one hIrrT, Matrix.isAperiodic_iff,
    isAperiodicClass_iff]
  have hdiag (m : ℕ) (x : ι) : ((Aᵀ) ^ m) x x = (A ^ m) x x := by
    rw [← Matrix.transpose_pow, Matrix.transpose_apply]
  refine ⟨fun h x ↦ ?_, fun h j hj ↦ ?_⟩
  · obtain ⟨N, hN⟩ := h x.1 x.2
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Matrix.pow_submatrixClass_eq_of_isCommunicatingClass hAT_nn hCommT k x x, hdiag]
    exact hN k hk
  · obtain ⟨N, hN⟩ := h ⟨j, hj⟩
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [← hdiag, ← Matrix.pow_submatrixClass_eq_of_isCommunicatingClass hAT_nn hCommT m
      ⟨j, hj⟩ ⟨j, hj⟩]
    exact hN m hm

end StochasticAndClasses

/-! ### 2. Inner Spectral Radius, Critical vs Non-Critical Matrices, and Ergodic Equivalence -/

section NonCriticalAndInnerRadius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real square matrix `A` is non-critical if `1` is a simple root of its complex characteristic
polynomial and `1` is the unique complex eigenvalue of `A` on the unit circle. -/
def IsNonCritical (A : Matrix ι ι ℝ) : Prop :=
  (A.map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 ∧
    ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), ‖μ‖ = 1 → μ = 1

/-- Definitional equality for `IsNonCritical`. -/
theorem isNonCritical_def (A : Matrix ι ι ℝ) :
    IsNonCritical A =
      ((A.map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 ∧
        ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), ‖μ‖ = 1 → μ = 1) := rfl

/-- Unfolding equivalence for `IsNonCritical`. -/
@[simp, grind =]
theorem isNonCritical_iff {A : Matrix ι ι ℝ} :
    IsNonCritical A ↔
      (A.map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 ∧
        ∀ μ ∈ spectrum ℂ (A.map Complex.ofReal), ‖μ‖ = 1 → μ = 1 := Iff.rfl

/-- A matrix `A` is critical if it is not non-critical. -/
def IsCritical (A : Matrix ι ι ℝ) : Prop :=
  ¬ IsNonCritical A

/-- Definitional equality for `IsCritical`. -/
theorem isCritical_def (A : Matrix ι ι ℝ) :
    IsCritical A = ¬ IsNonCritical A := rfl

/-- Unfolding equivalence for `IsCritical`. -/
@[simp, grind =]
theorem isCritical_iff {A : Matrix ι ι ℝ} :
    IsCritical A ↔ ¬ IsNonCritical A := Iff.rfl

/-- The inner spectral radius $\rho_i(A)$ of a matrix `A`, equal to `Matrix.secondEigenvalueAbs A`
(the largest modulus among complex eigenvalues other than a single copy of `1`). -/
noncomputable def innerSpectralRadius (A : Matrix ι ι ℝ) : ℝ :=
  A.secondEigenvalueAbs

/-- Definitional equality for `innerSpectralRadius`. -/
theorem innerSpectralRadius_def (A : Matrix ι ι ℝ) :
    innerSpectralRadius A = A.secondEigenvalueAbs := rfl

private lemma charpoly_map_ofReal_transpose (A : Matrix ι ι ℝ) :
    ((Aᵀ).map Complex.ofReal).charpoly = (A.map Complex.ofReal).charpoly := by
  rw [Matrix.transpose_map, Matrix.charpoly_transpose]

private lemma spectrum_map_ofReal_transpose (A : Matrix ι ι ℝ) :
    spectrum ℂ ((Aᵀ).map Complex.ofReal) = spectrum ℂ (A.map Complex.ofReal) := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    charpoly_map_ofReal_transpose]

/-- `innerSpectralRadius` is invariant under matrix transposition. -/
@[simp, grind =]
theorem innerSpectralRadius_transpose (A : Matrix ι ι ℝ) :
    innerSpectralRadius Aᵀ = innerSpectralRadius A := by
  simp only [innerSpectralRadius_def, Matrix.secondEigenvalueAbs_def,
    charpoly_map_ofReal_transpose]

/-- `IsNonCritical` is invariant under matrix transposition. -/
theorem isNonCritical_transpose_iff (A : Matrix ι ι ℝ) :
    IsNonCritical Aᵀ ↔ IsNonCritical A := by
  simp only [isNonCritical_iff, charpoly_map_ofReal_transpose, spectrum_map_ofReal_transpose]

/-- On a nonempty finite index type, `1` is a root of `(A.map Complex.ofReal).charpoly` for every
column-stochastic matrix `A`. -/
theorem isRoot_one_charpoly_of_mem_colStochastic [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) :
    (A.map Complex.ofReal).charpoly.IsRoot 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [← charpoly_map_ofReal_transpose, ← Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  refine ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 i₀), ?_⟩
  ext i
  simp [Matrix.mulVec, dotProduct, ← Complex.ofReal_sum, Matrix.sum_col_of_mem_colStochastic hA i]

/-- Every complex eigenvalue (characteristic root) of a column-stochastic matrix has modulus at
most `1`. -/
theorem norm_le_one_of_mem_roots_charpoly_of_mem_colStochastic {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) {μ : ℂ}
    (hμ : μ ∈ (A.map Complex.ofReal).charpoly.roots) : ‖μ‖ ≤ 1 := by
  have hAT : IsStochasticMatrix Aᵀ := (mem_colStochastic_iff_isStochasticMatrix_transpose A).mp hA
  have hne : (A.map Complex.ofReal).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hspec : μ ∈ spectrum ℂ ((Aᵀ).map Complex.ofReal) := by
    rw [spectrum_map_ofReal_transpose, Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact (Polynomial.mem_roots hne).mp hμ
  exact Matrix.norm_le_one_of_mem_spectrum_of_isStochasticMatrix hAT hspec

/-- For every column-stochastic matrix `A`, `innerSpectralRadius A ≤ 1`. -/
theorem innerSpectralRadius_le_one {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι) :
    innerSpectralRadius A ≤ 1 := by
  rw [← innerSpectralRadius_transpose, innerSpectralRadius_def]
  exact Matrix.secondEigenvalueAbs_le_one
    ((mem_colStochastic_iff_isStochasticMatrix_transpose A).mp hA)

private lemma mem_roots_erase_one_iff {p : ℂ[X]} (hp : p ≠ 0) (μ : ℂ) :
    μ ∈ p.roots.erase 1 ↔
      (μ ≠ 1 ∧ p.IsRoot μ) ∨ (μ = 1 ∧ 2 ≤ p.rootMultiplicity 1) := by
  by_cases hμ : μ = 1
  · subst hμ
    simp only [ne_eq, not_true_eq_false, false_and, true_and, false_or,
      ← Multiset.count_pos, Multiset.count_erase_self, Polynomial.count_roots]
    omega
  · rw [Multiset.mem_erase_of_ne hμ, Polynomial.mem_roots hp]
    simp [hμ]

private lemma fold_max_zero_eq_sSup (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 ≤ x) :
    s.fold max 0 = sSup {r : ℝ | r ∈ s} := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : 0 ≤ a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, 0 ≤ x := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.fold_cons_left, ih hs']
    have hfin : {r : ℝ | r ∈ a ::ₘ s}.Finite :=
      (a ::ₘ s).toFinset.finite_toSet.subset fun x hx ↦ Multiset.mem_toFinset.mpr hx
    have hfin_s : {r : ℝ | r ∈ s}.Finite :=
      s.toFinset.finite_toSet.subset fun x hx ↦ Multiset.mem_toFinset.mpr hx
    refine le_antisymm ?_ ?_
    · refine max_le (le_csSup hfin.bddAbove (Multiset.mem_cons_self a s)) ?_
      exact Real.sSup_le (fun x hx ↦ le_csSup hfin.bddAbove (Multiset.mem_cons_of_mem hx))
        (ha.trans (le_csSup hfin.bddAbove (Multiset.mem_cons_self a s)))
    · refine Real.sSup_le (fun x hx ↦ ?_) (le_max_of_le_left ha)
      rcases Multiset.mem_cons.mp hx with hxa | hxs
      · subst hxa; exact le_max_left x _
      · exact (le_csSup hfin_s.bddAbove hxs).trans (le_max_right a _)

/-- Multiset characteristic-root formula for `innerSpectralRadius`: for `[Nonempty ι]` and
`A ∈ Matrix.colStochastic ℝ ι`, `1` belongs to `(A.map Complex.ofReal).charpoly.roots`, erasing one
copy of `1` leaves `Fintype.card ι - 1` roots, and the maximum modulus of those remaining roots
(with `0` when `Fintype.card ι = 1`) equals `innerSpectralRadius A`. -/
theorem innerSpectralRadius_eq_max_roots_erase_one [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) :
    1 ∈ (A.map Complex.ofReal).charpoly.roots ∧
      ((A.map Complex.ofReal).charpoly.roots.erase 1).card = Fintype.card ι - 1 ∧
      (((A.map Complex.ofReal).charpoly.roots.erase 1).map (fun μ : ℂ ↦ ‖μ‖)).fold max 0 =
        innerSpectralRadius A := by
  set p := (A.map Complex.ofReal).charpoly
  have hp_ne : p ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have h1_mem : (1 : ℂ) ∈ p.roots :=
    (Polynomial.mem_roots hp_ne).mpr (isRoot_one_charpoly_of_mem_colStochastic hA)
  have hcard_roots : p.roots.card = Fintype.card ι :=
    IsAlgClosed.card_roots_eq_natDegree.trans (Matrix.charpoly_natDegree_eq_dim _)
  have hcard_erase : (p.roots.erase 1).card = Fintype.card ι - 1 := by
    rw [Multiset.card_erase_of_mem h1_mem, hcard_roots, Nat.pred_eq_sub_one]
  refine ⟨h1_mem, hcard_erase, ?_⟩
  rw [fold_max_zero_eq_sSup _ (fun r hr ↦ by
    obtain ⟨μ, _, rfl⟩ := Multiset.mem_map.mp hr; exact norm_nonneg μ),
    innerSpectralRadius_def, Matrix.secondEigenvalueAbs_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Multiset.mem_map, mem_roots_erase_one_iff hp_ne]
  exact ⟨fun ⟨μ, h, hr⟩ ↦ ⟨μ, h, hr.symm⟩, fun ⟨μ, h, hr⟩ ↦ ⟨μ, h, hr.symm⟩⟩

/-- Sorted-eigenvalue characterization of `innerSpectralRadius`: for `[Nonempty ι]` and
`A ∈ Matrix.colStochastic ℝ ι`, the complex characteristic roots of `A` can be ordered as
`λ₁ = 1, λ₂, …, λₙ` with `1 = ‖λ₁‖ ≥ ‖λ₂‖ ≥ … ≥ ‖λₙ‖` and `‖λ₂‖ = innerSpectralRadius A`
(defaulting to `0` when `Fintype.card ι = 1`). -/
theorem exists_sorted_charpoly_roots_innerSpectralRadius [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) :
    ∃ l : List ℂ,
      Multiset.ofList l = (A.map Complex.ofReal).charpoly.roots ∧
      l.length = Fintype.card ι ∧
      l.head? = some 1 ∧
      (l.map (fun μ : ℂ ↦ ‖μ‖)).Pairwise (· ≥ ·) ∧
      ((l.drop 1).head?.map (fun μ : ℂ ↦ ‖μ‖)).getD 0 = innerSpectralRadius A := by
  obtain ⟨h1_mem, _, hfold⟩ := innerSpectralRadius_eq_max_roots_erase_one hA
  set rem := (A.map Complex.ofReal).charpoly.roots.erase 1
  set l₀ := rem.toList
  let rel : ℂ → ℂ → Prop := fun a b ↦ ‖b‖ ≤ ‖a‖
  set l_rem := l₀.mergeSort (fun a b ↦ decide (‖b‖ ≤ ‖a‖))
  have hperm : l_rem.Perm l₀ := List.mergeSort_perm l₀ _
  have h_ofList_rem : Multiset.ofList l_rem = rem := by
    rw [Multiset.coe_eq_coe.mpr hperm, Multiset.coe_toList]
  have h_ofList : Multiset.ofList ((1 : ℂ) :: l_rem) = (A.map Complex.ofReal).charpoly.roots := by
    change (1 : ℂ) ::ₘ Multiset.ofList l_rem = (A.map Complex.ofReal).charpoly.roots
    rw [h_ofList_rem, Multiset.cons_erase h1_mem]
  have hlen : ((1 : ℂ) :: l_rem).length = Fintype.card ι := by
    rw [← Multiset.coe_card, h_ofList, IsAlgClosed.card_roots_eq_natDegree,
      Matrix.charpoly_natDegree_eq_dim]
  have hpw_rem : l_rem.Pairwise rel := by
    have htr : ∀ a b c : ℂ, (decide (‖b‖ ≤ ‖a‖)) = true →
        (decide (‖c‖ ≤ ‖b‖)) = true → (decide (‖c‖ ≤ ‖a‖)) = true :=
      fun _ _ _ h1 h2 ↦ decide_eq_true ((of_decide_eq_true h2).trans (of_decide_eq_true h1))
    have htot : ∀ a b : ℂ, (decide (‖b‖ ≤ ‖a‖) || decide (‖a‖ ≤ ‖b‖)) = true := fun a b ↦ by
      cases le_total ‖b‖ ‖a‖ with
      | inl h => simp [decide_eq_true h]
      | inr h => simp [decide_eq_true h]
    exact (List.pairwise_mergeSort htr htot l₀).imp fun h ↦ of_decide_eq_true h
  have hall_le_one : ∀ a ∈ l_rem, ‖a‖ ≤ 1 := fun a ha ↦ by
    have hmem : a ∈ rem := by rw [← h_ofList_rem]; exact ha
    exact norm_le_one_of_mem_roots_charpoly_of_mem_colStochastic hA (Multiset.mem_of_mem_erase hmem)
  have hpw_all : ((1 : ℂ) :: l_rem).Pairwise rel :=
    List.pairwise_cons.mpr ⟨fun a ha ↦ by simpa [rel] using hall_le_one a ha, hpw_rem⟩
  have hpw_map : (((1 : ℂ) :: l_rem).map (fun μ : ℂ ↦ ‖μ‖)).Pairwise (· ≥ ·) :=
    List.Pairwise.map (fun μ : ℂ ↦ ‖μ‖) (fun {_ _} h ↦ h) hpw_all
  refine ⟨(1 : ℂ) :: l_rem, h_ofList, hlen, rfl, hpw_map, ?_⟩
  rw [← hfold, ← h_ofList_rem]
  cases h_l : l_rem with
  | nil => simp
  | cons μ₀ rest =>
    rw [h_l] at hpw_rem
    have hmax_rest : ((Multiset.ofList rest).map (fun μ : ℂ ↦ ‖μ‖)).fold max 0 ≤ ‖μ₀‖ := by
      rw [fold_max_zero_eq_sSup _ (fun r hr ↦ by
        obtain ⟨μ, _, rfl⟩ := Multiset.mem_map.mp hr; exact norm_nonneg μ)]
      refine Real.sSup_le (fun r hr ↦ ?_) (norm_nonneg μ₀)
      have hr' : r ∈ (Multiset.ofList rest).map (fun μ : ℂ ↦ ‖μ‖) := hr
      obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hr'
      exact (List.pairwise_cons.mp hpw_rem).1 μ hμ
    change ‖μ₀‖ =
      Multiset.fold max 0 (Multiset.map (fun μ : ℂ ↦ ‖μ‖) (μ₀ ::ₘ Multiset.ofList rest))
    rw [Multiset.map_cons, Multiset.fold_cons_left]
    exact (max_eq_left hmax_rest).symm

/-- On a nonempty finite index type, a column-stochastic matrix `A` is non-critical if and only if
`innerSpectralRadius A < 1`. -/
theorem isNonCritical_iff_innerSpectralRadius_lt_one [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) :
    IsNonCritical A ↔ innerSpectralRadius A < 1 := by
  obtain ⟨h1_mem, _, hfold⟩ := innerSpectralRadius_eq_max_roots_erase_one hA
  set p := (A.map Complex.ofReal).charpoly
  have hp_ne : p ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hrm_le : p.rootMultiplicity 1 ≤ Fintype.card ι := by
    rw [← Polynomial.count_roots p]
    exact (Multiset.count_le_card 1 p.roots).trans
      ((Polynomial.card_roots' p).trans (Matrix.charpoly_natDegree_eq_dim _).le)
  set rem := p.roots.erase 1
  rw [← hfold, fold_max_zero_eq_sSup _ (fun r hr ↦ by
    obtain ⟨μ, _, rfl⟩ := Multiset.mem_map.mp hr; exact norm_nonneg μ)]
  have hfin : {r : ℝ | r ∈ rem.map (fun μ : ℂ ↦ ‖μ‖)}.Finite :=
    (rem.map (fun μ : ℂ ↦ ‖μ‖)).toFinset.finite_toSet.subset fun x hx ↦
      Multiset.mem_toFinset.mpr hx
  constructor
  · rintro ⟨hmult, hunit⟩
    by_cases hne : {r : ℝ | r ∈ rem.map (fun μ : ℂ ↦ ‖μ‖)}.Nonempty
    · obtain ⟨r₀, hr₀, hmax⟩ := hfin.exists_maximal hne
      have hsSup_le : sSup {r : ℝ | r ∈ rem.map (fun μ : ℂ ↦ ‖μ‖)} ≤ r₀ :=
        Real.sSup_le (fun r hr ↦ by by_contra! h; exact (hmax hr h.le).not_gt h)
          (by obtain ⟨μ, _, rfl⟩ := Multiset.mem_map.mp hr₀; exact norm_nonneg μ)
      refine hsSup_le.trans_lt ?_
      obtain ⟨μ, hμ_rem, rfl⟩ := Multiset.mem_map.mp hr₀
      rcases (mem_roots_erase_one_iff hp_ne μ).mp hμ_rem with ⟨hμ_ne, hroot⟩ | ⟨_, hm⟩
      · have hle : ‖μ‖ ≤ 1 := norm_le_one_of_mem_roots_charpoly_of_mem_colStochastic hA
          ((Polynomial.mem_roots hp_ne).mpr hroot)
        exact hle.lt_of_ne fun heq ↦ hμ_ne (hunit μ
          (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot) heq)
      · dsimp only [p] at hmult hm; omega
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Real.sSup_empty]
      exact zero_lt_one
  · intro hlt
    refine ⟨?_, fun μ hμ hnorm ↦ ?_⟩
    · have h1_le : 1 ≤ p.rootMultiplicity 1 :=
        (Polynomial.rootMultiplicity_pos hp_ne).mpr ((Polynomial.mem_roots hp_ne).mp h1_mem)
      by_contra hne1
      have h2 : 2 ≤ (A.map Complex.ofReal).charpoly.rootMultiplicity 1 := by
        dsimp only [p] at h1_le; omega
      have hmem1 : (1 : ℝ) ∈ {r : ℝ | r ∈ rem.map (fun μ : ℂ ↦ ‖μ‖)} := by
        simpa using Multiset.mem_map_of_mem (fun μ : ℂ ↦ ‖μ‖)
          ((mem_roots_erase_one_iff hp_ne 1).mpr (Or.inr ⟨rfl, h2⟩))
      exact (le_csSup hfin.bddAbove hmem1).not_gt hlt
    · by_contra hμ_ne
      have hmemμ : (1 : ℝ) ∈ {r : ℝ | r ∈ rem.map (fun z : ℂ ↦ ‖z‖)} := by
        rw [← hnorm]
        exact Multiset.mem_map_of_mem (fun z : ℂ ↦ ‖z‖)
          ((mem_roots_erase_one_iff hp_ne μ).mpr
            (Or.inl ⟨hμ_ne, Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ⟩))
      exact (le_csSup hfin.bddAbove hmemμ).not_gt hlt

/-- On a nonempty finite index type, a column-stochastic matrix `A` is critical if and only if
`innerSpectralRadius A = 1`. -/
theorem isCritical_iff_innerSpectralRadius_eq_one [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) :
    IsCritical A ↔ innerSpectralRadius A = 1 := by
  rw [isCritical_iff, isNonCritical_iff_innerSpectralRadius_lt_one hA, not_lt]
  exact ⟨fun h ↦ le_antisymm (innerSpectralRadius_le_one hA) h, fun h ↦ h.ge⟩

/-- Every primitive column-stochastic matrix on a nonempty finite index type is non-critical. -/
theorem isNonCritical_of_isPrimitive [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) (hPrim : A.IsPrimitive) : IsNonCritical A := by
  rw [isNonCritical_iff_innerSpectralRadius_lt_one hA, ← innerSpectralRadius_transpose,
    innerSpectralRadius_def]
  have hAT : IsStochasticMatrix Aᵀ := (mem_colStochastic_iff_isStochasticMatrix_transpose A).mp hA
  obtain ⟨hnn, k, hk0, hk⟩ := hPrim
  have hPrimT : Aᵀ.IsPrimitive := ⟨fun i j ↦ hnn j i, k, hk0, fun i j ↦ by
    rw [← Matrix.transpose_pow, Matrix.transpose_apply]; exact hk j i⟩
  exact Matrix.secondEigenvalueAbs_lt_one_of_isPrimitive hAT hPrimT

/-- Explicit `2 × 2` column-stochastic matrix `[[1, 1/2], [0, 1/2]]` showing that the converse of
`isNonCritical_of_isPrimitive` fails: it is non-critical yet not primitive. -/
noncomputable def nonPrimitiveNonCriticalFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), 1 / 2], ![0, 1 / 2]]

private lemma nonPrimitiveNonCriticalFinTwo_pow_one_zero (m : ℕ) (hm : 1 ≤ m) :
    (nonPrimitiveNonCriticalFinTwo ^ m) 1 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k with
  | zero => norm_num [nonPrimitiveNonCriticalFinTwo]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih]
    norm_num [nonPrimitiveNonCriticalFinTwo]

/-- `nonPrimitiveNonCriticalFinTwo` is column-stochastic and non-critical (`innerSpectralRadius =
1 / 2`), yet is not primitive. -/
theorem nonPrimitiveNonCriticalFinTwo_spec :
    nonPrimitiveNonCriticalFinTwo ∈ Matrix.colStochastic ℝ (Fin 2) ∧
      IsNonCritical nonPrimitiveNonCriticalFinTwo ∧
      ¬ nonPrimitiveNonCriticalFinTwo.IsPrimitive := by
  set M := nonPrimitiveNonCriticalFinTwo
  have hcol : M ∈ Matrix.colStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_colStochastic_iff_sum]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;>
        norm_num [M, nonPrimitiveNonCriticalFinTwo],
      fun j ↦ by fin_cases j <;> norm_num [M, nonPrimitiveNonCriticalFinTwo, Fin.sum_univ_two]⟩
  have hnot_prim : ¬ M.IsPrimitive := by
    rintro ⟨_, k, hk0, hk⟩
    have h0 := nonPrimitiveNonCriticalFinTwo_pow_one_zero k hk0
    linarith [hk 1 0]
  have hcp : (M.map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℂ)) * (Polynomial.X - Polynomial.C (1 / 2 : ℂ)) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply, Matrix.map_apply, M, nonPrimitiveNonCriticalFinTwo,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), zero_sub]
    norm_num
  have hnc : IsNonCritical M := by
    refine ⟨?_, fun μ hμ hnorm ↦ ?_⟩
    · have hmul_ne : (Polynomial.X - Polynomial.C (1 : ℂ)) *
          (Polynomial.X - Polynomial.C (1 / 2 : ℂ)) ≠ 0 :=
        mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero _)
      rw [hcp, Polynomial.rootMultiplicity_mul hmul_ne,
        Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C]
      simp
    · have hroot := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ
      rw [hcp] at hroot
      simp only [Polynomial.IsRoot.def, eval_mul, eval_sub, eval_X, eval_C,
        mul_eq_zero, sub_eq_zero] at hroot
      rcases hroot with rfl | rfl
      · rfl
      · exfalso; norm_num at hnorm
  exact ⟨hcol, hnc, hnot_prim⟩

private lemma exists_stationary_supported_on_essentialClass {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) {C : Set ι} (hC : IsEssentialClass A C) :
    ∃ v : ι → ℝ, IsColStationary A v ∧ ∀ i : ι, 0 < v i ↔ i ∈ C := by
  classical
  set P := Aᵀ
  have hP : IsStochasticMatrix P := (mem_colStochastic_iff_isStochasticMatrix_transpose A).mp hA
  obtain ⟨⟨y₀, _⟩, hclosed⟩ := (isEssentialClass_iff_closedClass_transpose hA C).mp hC
  have hComm : P.IsCommunicatingClass C :=
    (isColClass_iff_isCommunicatingClass_transpose A C).mp hC.1
  obtain ⟨x₀, hx₀⟩ := hC.1.1
  have _ : Nonempty ↥C := ⟨⟨x₀, hx₀⟩⟩
  have hIrrC : (Matrix.submatrixClass P C).IsIrreducible :=
    Matrix.isIrreducible_submatrixClass hP.nonneg hComm
  have hStoC : Matrix.submatrixClass P C ∈ Matrix.rowStochastic ℝ ↥C := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun x z ↦ hP.nonneg x.1 z.1, fun x ↦ ?_⟩
    have hmap : ∑ z : ↥C, Matrix.submatrixClass P C x z =
        ∑ z ∈ (Finset.univ : Finset ↥C).map ⟨Subtype.val, Subtype.coe_injective⟩, P x.1 z := by
      rw [Finset.sum_map]; rfl
    rw [hmap, ← hP.row_sum x.1]
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
    exact hclosed x.1 x.2 z fun hzC ↦ hz (Finset.mem_map.mpr ⟨⟨z, hzC⟩, Finset.mem_univ _, rfl⟩)
  obtain ⟨πC, ⟨hπC_pos, hπC_sum, hπC_stat⟩, _⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hStoC hIrrC
  let v : ι → ℝ := fun i ↦ if hi : i ∈ C then πC ⟨i, hi⟩ else 0
  have hv_nn : ∀ i, 0 ≤ v i := fun i ↦ by
    dsimp only [v]; split_ifs with hi <;> [exact (hπC_pos ⟨i, hi⟩).le; exact le_rfl]
  have hv_sum : ∑ i : ι, v i = 1 := by
    have hsub : ∑ i : ι, v i =
        ∑ i ∈ (Finset.univ : Finset ↥C).map ⟨Subtype.val, Subtype.coe_injective⟩, v i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hiC : i ∉ C := fun h ↦ hi (Finset.mem_map.mpr ⟨⟨i, h⟩, Finset.mem_univ _, rfl⟩)
      simp [v, hiC]
    rw [hsub, Finset.sum_map]
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans hπC_sum
    simp [v, x.2]
  have hv_stat : IsStationaryMeasure P v := by
    rw [isStationaryMeasure_iff]
    ext j
    simp only [Matrix.vecMul, dotProduct]
    have hsub : ∑ i : ι, v i * P i j =
        ∑ i ∈ (Finset.univ : Finset ↥C).map ⟨Subtype.val, Subtype.coe_injective⟩, v i * P i j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hiC : i ∉ C := fun h ↦ hi (Finset.mem_map.mpr ⟨⟨i, h⟩, Finset.mem_univ _, rfl⟩)
      simp [v, hiC]
    rw [hsub, Finset.sum_map]
    by_cases hj : j ∈ C
    · have hj_eq := congrFun hπC_stat ⟨j, hj⟩
      simp only [Matrix.vecMul, dotProduct, Matrix.submatrixClass_apply] at hj_eq
      refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (by simpa [v, hj] using hj_eq)
      simp [v, x.2]
    · simp only [v, hj, ↓reduceDIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      change v x.1 * Aᵀ x.1 j = 0
      rw [hclosed x.1 x.2 j hj, mul_zero]
  refine ⟨v, isColStationary_iff_transpose.mpr ⟨⟨hv_nn, hv_sum⟩, hv_stat⟩, fun i ↦ ?_⟩
  dsimp only [v]
  split_ifs with hi
  · exact ⟨fun _ ↦ hi, fun _ ↦ hπC_pos ⟨i, hi⟩⟩
  · exact ⟨fun h ↦ (lt_irrefl 0 h).elim, fun h ↦ (hi h).elim⟩

private lemma exists_isEssentialClass [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ Matrix.colStochastic ℝ ι) : ∃ C : Set ι, IsEssentialClass A C := by
  classical
  let reachFin (i : ι) : Finset ι := Finset.univ.filter fun j ↦ j = i ∨ ColLeadsTo A i j
  have hsub {i j : ι} (hij : ColLeadsTo A i j) : reachFin j ⊆ reachFin i := by
    intro k hk
    simp only [reachFin, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with rfl | hjk
    · exact Or.inr hij
    · right
      rw [colLeadsTo_iff_hasAccess_transpose] at hij hjk ⊢
      exact hij.trans (fun a b ↦ Matrix.nonneg_of_mem_colStochastic hA) hjk
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i ↦ (reachFin i).card)
    Finset.univ_nonempty
  have hex_step : ∃ i₁ : ι, 0 < A i₁ i₀ := by
    by_contra! hall
    have h0 : ∑ k : ι, A k i₀ = 0 :=
      Finset.sum_eq_zero fun k _ ↦ le_antisymm (hall k) (Matrix.nonneg_of_mem_colStochastic hA)
    linarith [Matrix.sum_col_of_mem_colStochastic hA i₀]
  obtain ⟨i₁, hi₁⟩ := hex_step
  have hi₀_i₁ : ColLeadsTo A i₀ i₁ := ⟨1, le_rfl, by simpa using hi₁⟩
  have hback : ∀ j : ι, ColLeadsTo A i₀ j → ColLeadsTo A j i₀ := fun j hij ↦ by
    have heq : reachFin j = reachFin i₀ :=
      Finset.eq_of_subset_of_card_le (hsub hij) (hmin j (Finset.mem_univ j))
    have hi₀_mem : i₀ ∈ reachFin j := by
      rw [heq]; simp [reachFin]
    simp only [reachFin, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀_mem
    rcases hi₀_mem with rfl | hji₀
    · exact hij
    · exact hji₀
  have hi₀_self : ColLeadsTo A i₀ i₀ := by
    rw [colLeadsTo_iff_hasAccess_transpose]
    exact ((colLeadsTo_iff_hasAccess_transpose A i₀ i₁).mp hi₀_i₁).trans
      (fun a b ↦ Matrix.nonneg_of_mem_colStochastic hA)
      ((colLeadsTo_iff_hasAccess_transpose A i₁ i₀).mp (hback i₁ hi₀_i₁))
  let C : Set ι := {j : ι | ColCommunicates A i₀ j}
  have htrans {a b c : ι} (hab : ColLeadsTo A a b) (hbc : ColLeadsTo A b c) :
      ColLeadsTo A a c := by
    rw [colLeadsTo_iff_hasAccess_transpose] at hab hbc ⊢
    exact hab.trans (fun x y ↦ Matrix.nonneg_of_mem_colStochastic hA) hbc
  refine ⟨C, ⟨⟨i₀, hi₀_self, hi₀_self⟩, fun a ha b hb ↦ ⟨htrans ha.2 hb.1, htrans hb.2 ha.1⟩,
    fun a ha b hab ↦ ⟨htrans ha.1 hab.1, htrans hab.2 ha.2⟩⟩, fun a ha b hab ↦ ?_⟩
  have hi₀b : ColLeadsTo A i₀ b := htrans ha.1 hab
  exact ⟨hi₀b, hback b hi₀b⟩

/-- **Characterization of non-critical column-stochastic matrices.** For `[Nonempty ι]` and
`A ∈ Matrix.colStochastic ℝ ι`, the following are equivalent:
1. `A` is non-critical (`IsNonCritical A`, equivalently `innerSpectralRadius A < 1`);
2. `A` admits a unique essential class, and every essential class of `A` is aperiodic;
3. `A` admits a unique stationary probability vector `v`, and `(A ^ m) *ᵥ v₀ → v` as `m → ∞`
   for every initial vector `v₀ ∈ probSimplex ι`. -/
theorem tfae_isNonCritical [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A ∈ Matrix.colStochastic ℝ ι) :
    List.TFAE [
      IsNonCritical A,
      (∃! C : Set ι, IsEssentialClass A C) ∧
        ∀ C : Set ι, IsEssentialClass A C → IsAperiodicClass A C,
      ∃ v : ι → ℝ, IsColStationary A v ∧ (∀ w : ι → ℝ, IsColStationary A w → w = v) ∧
        ∀ v₀ ∈ probSimplex ι, Filter.Tendsto (fun m : ℕ ↦ (A ^ m) *ᵥ v₀) Filter.atTop (𝓝 v)
    ] := by
  set P := Aᵀ
  have hP : IsStochasticMatrix P := (mem_colStochastic_iff_isStochasticMatrix_transpose A).mp hA
  tfae_have 2 → 3 := by
    rintro ⟨hUniq, hAp⟩
    have hU : P.IsUnichain := (existsUnique_isEssentialClass_iff_isUnichain_transpose hA).mp hUniq
    have hEssU : IsEssentialClass A hU.uniqueClosedClass :=
      (isEssentialClass_iff_closedClass_transpose hA hU.uniqueClosedClass).mpr
        hU.uniqueClosedClass_spec
    have hApP : ∀ x ∈ hU.uniqueClosedClass, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 0 < (P ^ k) x x := by
      intro x hx
      obtain ⟨N, hN⟩ := hAp hU.uniqueClosedClass hEssU x hx
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [show (P ^ k) x x = (A ^ k) x x by rw [← Matrix.transpose_pow, Matrix.transpose_apply]]
      exact hN k hk
    refine ⟨hU.stationary, isColStationary_iff_transpose.mpr
      ⟨hU.isProbDist_stationary, hU.isStationaryMeasure_stationary⟩,
      fun w hw ↦ ?_, fun v₀ hv₀ ↦ ?_⟩
    · obtain ⟨hw_prob, hw_stat⟩ := isColStationary_iff_transpose.mp hw
      exact hU.eq_stationary hw_prob hw_stat
    · rw [tendsto_pi_nhds]
      intro j
      have hmul (m : ℕ) : ((A ^ m) *ᵥ v₀) j = ∑ i : ι, v₀ i * (P ^ m) i j := by
        have hT : (A ^ m)ᵀ = P ^ m := Matrix.transpose_pow A m
        rw [← Matrix.transpose_transpose (A ^ m), Matrix.mulVec_transpose, hT]
        rfl
      simp_rw [hmul]
      have hsum := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) ↦
        (tendsto_const_nhds (x := v₀ i)).mul (hU.tendsto_pow_of_isAperiodic_on_closedClass hApP i j)
      simpa [← Finset.sum_mul, hv₀.sum_eq_one] using hsum
  tfae_have 3 → 2 := by
    rintro ⟨v, hv, hv_uniq, htend⟩
    have hExUniq : ∃! π : ι → ℝ, IsProbDist π ∧ IsStationaryMeasure P π :=
      ⟨v, isColStationary_iff_transpose.mp hv,
        fun w hw ↦ hv_uniq w (isColStationary_iff_transpose.mpr hw)⟩
    have hU : P.IsUnichain := (Matrix.isUnichain_iff_existsUnique_stationary hP).mpr hExUniq
    have hUniqC : ∃! C : Set ι, IsEssentialClass A C :=
      (existsUnique_isEssentialClass_iff_isUnichain_transpose hA).mpr hU
    refine ⟨hUniqC, fun C hC x hx ↦ ?_⟩
    have hCEq : C = hU.uniqueClosedClass :=
      hU.uniqueClosedClass_eq ((isEssentialClass_iff_closedClass_transpose hA C).mp hC)
    have hvEq : v = hU.stationary :=
      (hv_uniq hU.stationary (isColStationary_iff_transpose.mpr
        ⟨hU.isProbDist_stationary, hU.isStationaryMeasure_stationary⟩)).symm
    have hvx_pos : 0 < v x := by
      rw [hvEq, hU.stationary_pos_iff_mem_uniqueClosedClass]
      rwa [← hCEq]
    have hsingle_mem : Pi.single x (1 : ℝ) ∈ probSimplex ι := isProbDist_pi_single x
    have hlim_x := (tendsto_pi_nhds.mp (htend (Pi.single x 1) hsingle_mem)) x
    have heval (m : ℕ) : ((A ^ m) *ᵥ Pi.single x (1 : ℝ)) x = (A ^ m) x x := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    simp_rw [heval] at hlim_x
    exact Filter.eventually_atTop.mp (hlim_x.eventually (Ioi_mem_nhds hvx_pos))
  tfae_have 3 → 1 := by
    rintro ⟨v, ⟨hv_prob, hv_fix⟩, _, htend⟩
    have hentry (i j : ι) : Filter.Tendsto (fun m : ℕ ↦ (A ^ m) i j) Filter.atTop (𝓝 (v i)) := by
      have hlim := (tendsto_pi_nhds.mp (htend (Pi.single j 1) (isProbDist_pi_single j))) i
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hlim
    have hmul_lim (x : ι → ℝ) (i : ι) :
        Filter.Tendsto (fun m : ℕ ↦ ((A ^ m) *ᵥ x) i) Filter.atTop (𝓝 ((∑ j, x j) * v i)) := by
      have hsum := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) ↦
        (hentry i j).mul (tendsto_const_nhds (x := x j))
      simpa [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_comm (v i)] using hsum
    have heig_eq (x : ι → ℝ) (hx : A *ᵥ x = x) : x = (∑ j, x j) • v := by
      have hpow : ∀ m : ℕ, (A ^ m) *ᵥ x = x := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hx]
      ext i
      have hc : Filter.Tendsto (fun m : ℕ ↦ ((A ^ m) *ᵥ x) i) Filter.atTop (𝓝 (x i)) := by
        simpa only [hpow] using tendsto_const_nhds (x := x i)
      simpa [Pi.smul_apply, smul_eq_mul] using tendsto_nhds_unique hc (hmul_lim x i)
    have hrm_real : A.charpoly.rootMultiplicity 1 = 1 := by
      obtain ⟨i₀, hi₀⟩ := hv_prob.exists_pos
      have hv0 : v ≠ 0 := fun h ↦ hi₀.ne' (congrFun h i₀)
      have hsub (x : ι → ℝ) : (Matrix.toLin' A - (1 : ℝ) • 1) x = A *ᵥ x - x := by simp
      have hstep (x : ι → ℝ) (hx : A *ᵥ (A *ᵥ x - x) = A *ᵥ x - x) : A *ᵥ x - x = 0 := by
        have h0sum : ∑ j, (A *ᵥ x - x) j = 0 := by
          rw [Pi.sub_def, Finset.sum_sub_distrib, Matrix.sum_mulVec_of_mem_colStochastic hA,
            sub_self]
        rw [heig_eq (A *ᵥ x - x) hx, h0sum, zero_smul]
      have hgen (k : ℕ) (x : ι → ℝ) (hx : ((Matrix.toLin' A - (1 : ℝ) • 1) ^ k) x = 0) :
          (Matrix.toLin' A - (1 : ℝ) • 1) x = 0 := by
        induction k generalizing x with
        | zero => simp at hx; simp [hx]
        | succ k ih =>
          rw [pow_succ, _root_.mul_apply_eq_comp] at hx
          have h := ih _ hx
          rw [hsub, hsub, sub_eq_zero] at h
          rw [hsub]
          exact hstep x h
      have hspan : Module.End.maxGenEigenspace (Matrix.toLin' A) 1 = ℝ ∙ v := by
        refine le_antisymm (fun x hx ↦ ?_) ?_
        · obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
          have h := hgen k x hk
          rw [hsub, sub_eq_zero] at h
          rw [heig_eq x h]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
        · refine (Submodule.span_singleton_le_iff_mem _ _).mpr
            (Module.End.eigenspace_le_maxGenEigenspace ?_)
          rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul, hv_fix]
      rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq, hspan,
        finrank_span_singleton hv0]
    have hrm_complex : (A.map Complex.ofReal).charpoly.rootMultiplicity 1 = 1 := by
      rw [show (A.map Complex.ofReal).charpoly = A.charpoly.map Complex.ofRealHom from
        Matrix.charpoly_map A Complex.ofRealHom, ← map_one Complex.ofRealHom,
        ← Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective 1, hrm_real]
    refine ⟨hrm_complex, fun μ hμ hnorm ↦ ?_⟩
    obtain ⟨z, hz0, hAz⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    obtain ⟨i₀, hzi₀⟩ := Function.ne_iff.mp hz0
    have hpow_z : ∀ m : ℕ, ((A.map Complex.ofReal) ^ m) *ᵥ z = (μ ^ m) • z := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAz, smul_smul]
        congr 1
    have hentry_C (i j : ι) :
        Filter.Tendsto (fun m : ℕ ↦ ((A.map Complex.ofReal) ^ m) i j) Filter.atTop
          (𝓝 (v i : ℂ)) := by
      have hmap_pow (m : ℕ) : (A.map Complex.ofReal) ^ m = (A ^ m).map Complex.ofReal := by
        rw [← funext Complex.ofRealHom_eq_coe, ← Matrix.map_pow]
      simp_rw [hmap_pow, Matrix.map_apply]
      exact (Complex.continuous_ofReal.continuousAt.tendsto).comp (hentry i j)
    have hlim_z : Filter.Tendsto (fun m : ℕ ↦ (((A.map Complex.ofReal) ^ m) *ᵥ z) i₀)
        Filter.atTop (𝓝 (∑ j : ι, (v i₀ : ℂ) * z j)) := by
      simpa [Matrix.mulVec, dotProduct] using tendsto_finsetSum Finset.univ fun j _ ↦
        (hentry_C i₀ j).mul (tendsto_const_nhds (x := z j))
    have hlim_μz : Filter.Tendsto (fun m : ℕ ↦ μ ^ m * z i₀) Filter.atTop
        (𝓝 (∑ j : ι, (v i₀ : ℂ) * z j)) := by
      refine hlim_z.congr fun m ↦ ?_
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun (hpow_z m) i₀
    have hlim_μ : Filter.Tendsto (fun m : ℕ ↦ μ ^ m) Filter.atTop
        (𝓝 ((∑ j : ι, (v i₀ : ℂ) * z j) * (z i₀)⁻¹)) := by
      simpa [mul_inv_cancel_right₀ hzi₀] using hlim_μz.mul_const (z i₀)⁻¹
    have hdiff : Filter.Tendsto (fun m : ℕ ↦ μ ^ (m + 1) - μ ^ m) Filter.atTop (𝓝 0) := by
      simpa [sub_self] using ((Filter.tendsto_add_atTop_iff_nat 1).mpr hlim_μ).sub hlim_μ
    have hnorm_diff : Filter.Tendsto (fun _ : ℕ ↦ ‖μ - 1‖) Filter.atTop (𝓝 0) := by
      have hnorm0 : Filter.Tendsto (fun m : ℕ ↦ ‖μ ^ (m + 1) - μ ^ m‖) Filter.atTop (𝓝 0) := by
        simpa using hdiff.norm
      refine hnorm0.congr fun m ↦ ?_
      rw [show μ ^ (m + 1) - μ ^ m = μ ^ m * (μ - 1) by ring, norm_mul, norm_pow, hnorm, one_pow,
        one_mul]
    exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_const_nhds_iff.mp hnorm_diff))
  tfae_have 1 → 2 := by
    rintro ⟨hrm_complex, hunit⟩
    have hrm_real : A.charpoly.rootMultiplicity 1 = 1 := by
      rwa [show (A.map Complex.ofReal).charpoly = A.charpoly.map Complex.ofRealHom from
        Matrix.charpoly_map A Complex.ofRealHom, ← map_one Complex.ofRealHom,
        ← Polynomial.eq_rootMultiplicity_map Complex.ofReal_injective 1] at hrm_complex
    obtain ⟨C₁, hC₁⟩ := exists_isEssentialClass hA
    have hUniq : ∃! C : Set ι, IsEssentialClass A C := by
      refine ⟨C₁, hC₁, fun C₂ hC₂ ↦ ?_⟩
      by_contra hne
      have hComm₁ : P.IsCommunicatingClass C₁ :=
        (isColClass_iff_isCommunicatingClass_transpose A C₁).mp hC₁.1
      have hComm₂ : P.IsCommunicatingClass C₂ :=
        (isColClass_iff_isCommunicatingClass_transpose A C₂).mp hC₂.1
      have hdisj : Disjoint C₁ C₂ := hComm₁.disjoint_of_ne hComm₂ (Ne.symm hne)
      obtain ⟨v₁, ⟨hv₁_prob, hv₁_fix⟩, hv₁_supp⟩ :=
        exists_stationary_supported_on_essentialClass hA hC₁
      obtain ⟨v₂, ⟨hv₂_prob, hv₂_fix⟩, hv₂_supp⟩ :=
        exists_stationary_supported_on_essentialClass hA hC₂
      obtain ⟨x₁, hx₁⟩ := hC₁.1.1
      obtain ⟨x₂, hx₂⟩ := hC₂.1.1
      have hv₁_x₁ : 0 < v₁ x₁ := (hv₁_supp x₁).mpr hx₁
      have hv₂_x₂ : 0 < v₂ x₂ := (hv₂_supp x₂).mpr hx₂
      have hv₂_x₁ : v₂ x₁ = 0 :=
        le_antisymm (not_lt.mp fun h ↦ Set.disjoint_left.mp hdisj hx₁ ((hv₂_supp x₁).mp h))
          (hv₂_prob.nonneg x₁)
      have hv₁_x₂ : v₁ x₂ = 0 :=
        le_antisymm (not_lt.mp fun h ↦ Set.disjoint_right.mp hdisj hx₂ ((hv₁_supp x₂).mp h))
          (hv₁_prob.nonneg x₂)
      let E := Module.End.eigenspace (Matrix.toLin' A) 1
      have hv₁E : v₁ ∈ E := by
        rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul, hv₁_fix]
      have hv₂E : v₂ ∈ E := by
        rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul, hv₂_fix]
      have hli : LinearIndependent ℝ ![(⟨v₁, hv₁E⟩ : E), ⟨v₂, hv₂E⟩] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc_val := congrArg Subtype.val hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Submodule.coe_add, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] at hc_val
        have h_at_x₁ := congrFun hc_val x₁
        have h_at_x₂ := congrFun hc_val x₂
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hv₂_x₁, hv₁_x₂,
          mul_zero, add_zero, zero_add] at h_at_x₁ h_at_x₂
        intro k
        fin_cases k
        · exact (mul_eq_zero.mp h_at_x₁).resolve_right hv₁_x₁.ne'
        · exact (mul_eq_zero.mp h_at_x₂).resolve_right hv₂_x₂.ne'
      have hcard_le : 2 ≤ Module.finrank ℝ E := by
        simpa using hli.fintype_card_le_finrank
      have hle_max : Module.finrank ℝ E ≤
          Module.finrank ℝ (Module.End.maxGenEigenspace (Matrix.toLin' A) 1) :=
        Submodule.finrank_mono (Module.End.eigenspace_le_maxGenEigenspace (f := Matrix.toLin' A)
          (μ := 1))
      rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_toLin', hrm_real] at hle_max
      omega
    refine ⟨hUniq, fun C hC ↦ ?_⟩
    have _ : Fintype ↥C := Fintype.ofFinite ↥C
    obtain ⟨x₀_val, hx₀_val⟩ := hC.1.1
    rw [isAperiodicClass_iff_statePeriod_transpose_eq_one
      (fun i j ↦ Matrix.nonneg_of_mem_colStochastic hA) hC hx₀_val]
    have hCommT : P.IsCommunicatingClass C :=
      (isColClass_iff_isCommunicatingClass_transpose A C).mp hC.1
    rw [← Matrix.matrixPeriod_submatrixClass_eq_statePeriod hP.nonneg hCommT hx₀_val]
    set P_CC := Matrix.submatrixClass P C
    let x₀ : ↥C := ⟨x₀_val, hx₀_val⟩
    have _ : Nonempty ↥C := ⟨x₀⟩
    have hIrr : P_CC.IsIrreducible := Matrix.isIrreducible_submatrixClass hP.nonneg hCommT
    obtain ⟨_, hclosed⟩ := (isEssentialClass_iff_closedClass_transpose hA C).mp hC
    have hrow_CC (x : ↥C) : ∑ y : ↥C, P_CC x y = 1 := by
      have hmap : ∑ y : ↥C, P_CC x y =
          ∑ z ∈ (Finset.univ : Finset ↥C).map ⟨Subtype.val, Subtype.coe_injective⟩, P x.1 z := by
        rw [Finset.sum_map]; rfl
      rw [hmap, ← hP.row_sum x.1]
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
      exact hclosed x.1 x.2 z fun hzC ↦ hz (Finset.mem_map.mpr ⟨⟨z, hzC⟩, Finset.mem_univ _, rfl⟩)
    set ϱ := Matrix.matrixPeriod P_CC
    have hϱ_ge : 1 ≤ ϱ := Matrix.one_le_matrixPeriod_of_isIrreducible hIrr
    by_contra hϱ_ne
    have hϱ_ge2 : 2 ≤ ϱ := by omega
    have hϱ_pos : (0 : ℝ) < (ϱ : ℝ) := by positivity
    let θ : ℝ := 2 * Real.pi / (ϱ : ℝ)
    let ω : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hω_ne1 : ω ≠ 1 := by
      intro h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
      have him := congrArg Complex.im hn
      have h2pi_im : (↑n * (2 * ↑Real.pi * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
        have hcast : (↑n : ℂ) = ((n : ℝ) : ℂ) := by norm_cast
        rw [hcast, show ((n : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        simp
      have htheta_im : ((θ : ℂ) * Complex.I).im = θ := by simp
      rw [htheta_im, h2pi_im] at him
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have hdiv : 1 / (ϱ : ℝ) = (n : ℝ) := by
        have hmul : (2 * Real.pi) * (1 / (ϱ : ℝ)) = (2 * Real.pi) * (n : ℝ) := by
          dsimp [θ] at him
          rw [div_eq_mul_one_div, mul_comm (n : ℝ) (2 * Real.pi)] at him
          exact him
        exact mul_left_cancel₀ h2pi_pos.ne' hmul
      have hprod_real : (ϱ : ℝ) * (n : ℝ) = 1 := by
        rw [← hdiv]; field_simp [hϱ_pos.ne']
      have hprod_int : (ϱ : ℤ) * n = 1 := by exact_mod_cast hprod_real
      rcases lt_trichotomy n 1 with hn_lt | rfl | hn_gt <;> nlinarith
    have hω_pow : ω ^ ϱ = 1 := by
      dsimp only [ω, θ]
      rw [← Complex.exp_nat_mul]
      have hexp_arg : (ϱ : ℂ) * (((2 * Real.pi / (ϱ : ℝ) : ℝ) : ℂ) * Complex.I) =
          2 * Real.pi * Complex.I := by
        have hϱC : (ϱ : ℂ) ≠ 0 := by exact_mod_cast (by omega : ϱ ≠ 0)
        push_cast
        field_simp [hϱC]
      rw [hexp_arg, Complex.exp_two_pi_mul_I]
    have hω_dvd {m : ℕ} (hdvd : ϱ ∣ m) : ω ^ m = 1 := by
      obtain ⟨q, rfl⟩ := hdvd
      rw [pow_mul, hω_pow, one_pow]
    let u : ↥C → ℂ := fun x ↦ ω ^ Matrix.firstPassageTime P_CC x₀ x
    have hu0 : u ≠ 0 := fun h ↦
      pow_ne_zero _ (Complex.exp_ne_zero _) (congrFun h x₀)
    have hu_step (x y : ↥C) (hxy : 0 < P_CC x y) : u y = ω * u x := by
      set tx := Matrix.firstPassageTime P_CC x₀ x
      set ty := Matrix.firstPassageTime P_CC x₀ y
      have htx_pos : 0 < (P_CC ^ tx) x₀ x := Matrix.pow_firstPassageTime_pos (hIrr.hasAccess x₀ x)
      have hty_pos : 0 < (P_CC ^ ty) x₀ y := Matrix.pow_firstPassageTime_pos (hIrr.hasAccess x₀ y)
      have htx_ge : 1 ≤ tx := Matrix.one_le_firstPassageTime (hIrr.hasAccess x₀ x)
      have hty_ge : 1 ≤ ty := Matrix.one_le_firstPassageTime (hIrr.hasAccess x₀ y)
      obtain ⟨b, hb1, hb_pos⟩ := hIrr.hasAccess y x₀
      have h1_pos : 0 < (P_CC ^ (tx + 1 + b)) x₀ x₀ :=
        Matrix.pow_apply_add_pos_of_pos hIrr.nonneg
          (Matrix.pow_apply_add_pos_of_pos hIrr.nonneg htx_pos (by simpa using hxy)) hb_pos
      have h2_pos : 0 < (P_CC ^ (ty + b)) x₀ x₀ :=
        Matrix.pow_apply_add_pos_of_pos hIrr.nonneg hty_pos hb_pos
      have hper : ϱ = P_CC.statePeriod x₀ := Matrix.matrixPeriod_eq_statePeriod hIrr x₀
      have hdvd1 : ϱ ∣ tx + 1 + b := by
        rw [hper]
        exact Matrix.statePeriod_dvd_of_pow_pos (by omega) h1_pos
      have hdvd2 : ϱ ∣ ty + b := by
        rw [hper]
        exact Matrix.statePeriod_dvd_of_pow_pos (by omega) h2_pos
      have heq1 : (ω * u x) * ω ^ b = 1 := by
        calc (ω * u x) * ω ^ b = ω ^ (tx + 1 + b) := by
              dsimp only [u]; rw [pow_add, pow_add, pow_one]; ring
          _ = 1 := hω_dvd hdvd1
      have heq2 : u y * ω ^ b = 1 := by
        calc u y * ω ^ b = ω ^ (ty + b) := by dsimp only [u]; rw [pow_add]
          _ = 1 := hω_dvd hdvd2
      exact mul_right_cancel₀ (pow_ne_zero b (Complex.exp_ne_zero _)) (heq2.trans heq1.symm)
    have hP_CC_eig : (P_CC.map Complex.ofReal) *ᵥ u = ω • u := by
      ext x
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
      have hterm (y : ↥C) : (P_CC x y : ℂ) * u y = (P_CC x y : ℂ) * (ω * u x) := by
        rcases (hIrr.nonneg x y).eq_or_lt with h0 | hpos
        · simp [← h0]
        · rw [hu_step x y hpos]
      simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, hrow_CC x, Complex.ofReal_one,
        one_mul]
    have hω_spec_PCC : ω ∈ spectrum ℂ (P_CC.map Complex.ofReal) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨u, hu0, hP_CC_eig⟩
    set A_CC := Matrix.submatrixClass A C
    have hACC_T : A_CCᵀ = P_CC := rfl
    have hω_spec_ACC : ω ∈ spectrum ℂ (A_CC.map Complex.ofReal) := by
      rwa [← spectrum_map_ofReal_transpose, hACC_T]
    obtain ⟨wC, hwC0, hwC_eig⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hω_spec_ACC
    obtain ⟨y₀, hy₀_ne⟩ := Function.ne_iff.mp hwC0
    classical
    let w : ι → ℂ := fun i ↦ if hi : i ∈ C then wC ⟨i, hi⟩ else 0
    have hw0 : w ≠ 0 := fun h ↦ hy₀_ne (by simpa [w, y₀.2] using congrFun h y₀.1)
    have hw_eig : (A.map Complex.ofReal) *ᵥ w = ω • w := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
      have hsub : ∑ j : ι, (A i j : ℂ) * w j =
          ∑ j ∈ (Finset.univ : Finset ↥C).map ⟨Subtype.val, Subtype.coe_injective⟩,
            (A i j : ℂ) * w j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hjC : j ∉ C := fun h ↦ hj (Finset.mem_map.mpr ⟨⟨j, h⟩, Finset.mem_univ _, rfl⟩)
        simp [w, hjC]
      rw [hsub, Finset.sum_map]
      by_cases hi : i ∈ C
      · have hi_eq := congrFun hwC_eig ⟨i, hi⟩
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply,
          Pi.smul_apply, smul_eq_mul] at hi_eq
        refine (Finset.sum_congr rfl fun y _ ↦ ?_).trans (by simpa [w, hi] using hi_eq)
        simp only [Function.Embedding.coeFn_mk, w, y.2, ↓reduceDIte]
        rfl
      · simp only [w, hi, ↓reduceDIte, mul_zero]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hzero : A i y.1 = 0 := hclosed y.1 y.2 i hi
        simp [hzero]
    exact hω_ne1 (hunit ω (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw0, hw_eig⟩)
      hω_norm)
  tfae_finish

end NonCriticalAndInnerRadius

end Papers.arxiv_2308_00063
