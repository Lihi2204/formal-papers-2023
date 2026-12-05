module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Kwan, Lele Wang, "Constructions
   for Nonadaptive Tropical Group Testing", arXiv:2305.05112 (v1),
   https://arxiv.org/abs/2305.05112v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Farkas
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Probabilistic Row-Distribution Linear System and Binomial Ratio Bounds

This module formalizes the probabilistic row-distribution construction of Section IV-B, the
weight-symmetric reduction to a $2 \times n$ nonnegative linear system, the Farkas-lemma
feasibility proof of Lemma 1 (together with an explicit two-weight solution), and the exact
binomial-ratio and asymptotic threshold inequalities of Section IV-C and Section V from
Nicholas Kwan and Lele Wang, *Constructions for Nonadaptive Tropical Group Testing*
(`arXiv:2305.05112v1`).

All definitions and theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_05112.hammingWeight`: Hamming weight of a binary row vector
  `v : Fin n → Fin 2`.
- `Papers.arxiv_2305_05112.isolatesRow`: row isolation event `v i₁ = 1 ∧ ∀ j ∈ I, v j = 0`.
- `Papers.arxiv_2305_05112.IsValidRowDistribution`,
  `Papers.arxiv_2305_05112.IsDoublyDisjunctRowDistribution`,
  `Papers.arxiv_2305_05112.IsDisjunctRowDistribution`: row probability distribution conditions
  for general target marginal `q`, doubly disjunct target `(2 + Δ) / t`, and disjunct target
  `(1 + Δ) / t`.
- `Papers.arxiv_2305_05112.card_filter_hammingWeight_eq`,
  `Papers.arxiv_2305_05112.card_filter_hammingWeight_and_isolatesRow`: exact combinatorial counts
  $\binom{n}{w}$ and $\binom{n-d}{w-1}$ for weight-$w$ binary rows and weight-$w$ isolating rows.
- `Papers.arxiv_2305_05112.designSystemMatrix`, `Papers.arxiv_2305_05112.designSystemRhs`,
  `Papers.arxiv_2305_05112.weightSymmetricPMF`,
  `Papers.arxiv_2305_05112.isValidRowDistribution_weightSymmetricPMF`: weight-symmetric reduction
  of row-distribution conditions to the $2 \times n$ linear system.
- `Papers.arxiv_2305_05112.farkas_lemma_xor`, `Papers.arxiv_2305_05112.farkas_lemma_iff`:
  Farkas's lemma for nonnegative solutions to linear equality systems.
- `Papers.arxiv_2305_05112.weightIsolationRatio`,
  `Papers.arxiv_2305_05112.weightIsolationRatio_lt_succ_of_lt_div`,
  `Papers.arxiv_2305_05112.weightIsolationRatio_succ_le_of_div_le`,
  `Papers.arxiv_2305_05112.weightIsolationRatio_le_at_div`: unimodality and maximization of
  $f(w) = \binom{n-d}{w-1} / \binom{n}{w}$ at $w = \lfloor n / d \rfloor$.
- `Papers.arxiv_2305_05112.exists_nonneg_solution_designSystem_of_lt`,
  `Papers.arxiv_2305_05112.exists_nonneg_solution_designSystem_of_le`,
  `Papers.arxiv_2305_05112.lemma_construction`,
  `Papers.arxiv_2305_05112.explicitWeightSolution`: Lemma 1 via Farkas's lemma and via an
  explicit two-weight probability vector.
- `Papers.arxiv_2305_05112.sum_choose_sub_mul_pow_eq`,
  `Papers.arxiv_2305_05112.one_div_mul_one_sub_pow_lt_weightIsolationRatio`,
  `Papers.arxiv_2305_05112.one_div_exp_mul_lt_weightIsolationRatio`,
  `Papers.arxiv_2305_05112.choose_div_choose_sub_lt_exp_mul`,
  `Papers.arxiv_2305_05112.choose_le_exp_mul_div_pow`,
  `Papers.arxiv_2305_05112.exists_doublyDisjunctRowDistribution_of_test_bound`,
  `Papers.arxiv_2305_05112.exists_disjunctRowDistribution_of_test_bound`: exact binomial-ratio
  bounds and test-count sufficiency implications for Section IV-C and Section V.

## Source correspondence

- `\label{sec:construction}` (Section IV-B, equations `\label{cond: sum to one}`):
  `hammingWeight`, `isolatesRow`,
  `IsValidRowDistribution`, `IsDoublyDisjunctRowDistribution`.
- `\label{eq: linsystem}` (Section IV-B, lines 355–368): `card_filter_hammingWeight_eq`,
  `card_filter_hammingWeight_and_isolatesRow`, `designSystemMatrix`, `designSystemRhs`,
  `weightSymmetricPMF`, `isValidRowDistribution_weightSymmetricPMF`.
- `\label{thm:construction}` (Section IV-B, Lemma 1 and Lemma 2, lines 372–422):
  `farkas_lemma_xor`, `farkas_lemma_iff`, `weightIsolationRatio`,
  `weightIsolationRatio_lt_succ_of_lt_div`, `weightIsolationRatio_succ_le_of_div_le`,
  `weightIsolationRatio_le_at_div`, `exists_nonneg_solution_designSystem_of_lt`,
  `lemma_construction`, `explicitWeightSolution`.
- `\label{thm:performance}` and `\label{eq:grossbound}` (Section IV-C, lines 468–483, and
  Section V, line 496): `sum_choose_sub_mul_pow_eq`,
  `one_div_mul_one_sub_pow_lt_weightIsolationRatio`,
  `one_div_exp_mul_lt_weightIsolationRatio`, `choose_div_choose_sub_lt_exp_mul`,
  `choose_le_exp_mul_div_pow`, `exists_doublyDisjunctRowDistribution_of_test_bound`,
  `exists_disjunctRowDistribution_of_test_bound`.

## Formalization Notes

Lemma 1 requires $d \ge 2$ when $P(s = 0) = 0$; see
`README.md#formalization-notes` and `Papers.arxiv_2305_05112.Errata`.
-/

@[expose] public section

namespace Papers.arxiv_2305_05112

open scoped BigOperators Matrix

/-! ### Section IV-B: Binary row vectors, Hamming weight, and row distribution conditions -/

/-- The support of a binary vector `v : Fin n → Fin 2`, i.e., the finset of coordinates `j`
where `v j = 1`. -/
def rowSupport {n : ℕ} (v : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ v j = 1

/-- Membership of a coordinate `j : Fin n` in `rowSupport v` is equivalent to `v j = 1`. -/
@[simp, grind =]
theorem mem_rowSupport_iff {n : ℕ} (v : Fin n → Fin 2) (j : Fin n) :
    j ∈ rowSupport v ↔ v j = 1 := by
  simp [rowSupport]

/-- The indicator binary vector `Fin n → Fin 2` of a finset `S : Finset (Fin n)`. -/
def indicatorRow {n : ℕ} (S : Finset (Fin n)) : Fin n → Fin 2 :=
  fun j ↦ if j ∈ S then 1 else 0

/-- Evaluation of `indicatorRow S` at coordinate `j : Fin n`. -/
@[simp, grind =]
theorem indicatorRow_apply {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    indicatorRow S j = if j ∈ S then 1 else 0 :=
  rfl

private theorem fin_two_eq_zero_of_ne_one (x : Fin 2) (h : x ≠ 1) : x = 0 := by
  fin_cases x
  · rfl
  · exact False.elim (h rfl)

/-- The support of `indicatorRow S` is `S`. -/
@[simp]
theorem rowSupport_indicatorRow {n : ℕ} (S : Finset (Fin n)) :
    rowSupport (indicatorRow S) = S := by
  ext j
  simp [rowSupport, indicatorRow]

/-- The indicator vector of `rowSupport v` recovers `v`. -/
@[simp]
theorem indicatorRow_rowSupport {n : ℕ} (v : Fin n → Fin 2) :
    indicatorRow (rowSupport v) = v := by
  funext j
  simp only [indicatorRow, mem_rowSupport_iff]
  split_ifs with h
  · exact h.symm
  · exact (fin_two_eq_zero_of_ne_one (v j) h).symm

/-- The Hamming weight of a binary row vector `v : Fin n → Fin 2`, defined as the number of
coordinates `j : Fin n` with `v j = 1`. -/
def hammingWeight {n : ℕ} (v : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun j ↦ v j = 1).card

/-- Definitional expansion of `hammingWeight v`. -/
theorem hammingWeight_def {n : ℕ} (v : Fin n → Fin 2) :
    hammingWeight v = (Finset.univ.filter fun j ↦ v j = 1).card :=
  rfl

/-- The Hamming weight of `v` equals the cardinality of `rowSupport v`. -/
theorem hammingWeight_eq_card_rowSupport {n : ℕ} (v : Fin n → Fin 2) :
    hammingWeight v = (rowSupport v).card :=
  rfl

/-- The Hamming weight of the zero binary vector is `0`. -/
@[simp]
theorem hammingWeight_zero {n : ℕ} : hammingWeight (0 : Fin n → Fin 2) = 0 := by
  simp [hammingWeight]

/-- The Hamming weight of `indicatorRow S` equals `S.card`. -/
@[simp]
theorem hammingWeight_indicatorRow {n : ℕ} (S : Finset (Fin n)) :
    hammingWeight (indicatorRow S) = S.card := by
  rw [hammingWeight_eq_card_rowSupport, rowSupport_indicatorRow]

/-- The Hamming weight of any binary vector `v : Fin n → Fin 2` is at most `n`. -/
theorem hammingWeight_le {n : ℕ} (v : Fin n → Fin 2) : hammingWeight v ≤ n := by
  simpa [hammingWeight] using Finset.card_le_univ (Finset.univ.filter fun j : Fin n ↦ v j = 1)

/-- If `v : Fin n → Fin 2` has positive Hamming weight, then `hammingWeight v - 1 < n`. -/
theorem hammingWeight_sub_one_lt {n : ℕ} {v : Fin n → Fin 2}
    (h : 0 < hammingWeight v) : hammingWeight v - 1 < n := by
  have hle := hammingWeight_le v
  omega

/-- A binary vector `v : Fin n → Fin 2` has Hamming weight `0` if and only if `v = 0`. -/
theorem hammingWeight_eq_zero_iff {n : ℕ} (v : Fin n → Fin 2) :
    hammingWeight v = 0 ↔ v = 0 := by
  rw [hammingWeight_eq_card_rowSupport, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    funext j
    exact fin_two_eq_zero_of_ne_one (v j) (by simpa using h j)
  · rintro rfl j
    simp

/-- A binary vector `v : Fin n → Fin 2` has positive Hamming weight if and only if `v ≠ 0`. -/
theorem hammingWeight_pos_iff {n : ℕ} (v : Fin n → Fin 2) :
    0 < hammingWeight v ↔ v ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, hammingWeight_eq_zero_iff]

/-- If `v i = 1` for some coordinate `i : Fin n`, then `0 < hammingWeight v`. -/
theorem hammingWeight_pos_of_eq_one {n : ℕ} {v : Fin n → Fin 2} {i : Fin n} (hi : v i = 1) :
    0 < hammingWeight v := by
  rw [hammingWeight_eq_card_rowSupport, Finset.card_pos]
  exact ⟨i, by simpa using hi⟩

/-- The row isolation event for a distinguished coordinate `i₁ : Fin n` against a subset
`I : Finset (Fin n)` of competing coordinates: `v i₁ = 1` and `v j = 0` for all `j ∈ I`. -/
def isolatesRow {n : ℕ} (i₁ : Fin n) (I : Finset (Fin n)) (v : Fin n → Fin 2) : Prop :=
  v i₁ = 1 ∧ ∀ j ∈ I, v j = 0

/-- Definitional equivalence for `isolatesRow i₁ I v`. -/
@[simp, grind =]
theorem isolatesRow_iff {n : ℕ} (i₁ : Fin n) (I : Finset (Fin n)) (v : Fin n → Fin 2) :
    isolatesRow i₁ I v ↔ v i₁ = 1 ∧ ∀ j ∈ I, v j = 0 :=
  Iff.rfl

instance instDecidableIsolatesRow {n : ℕ} (i₁ : Fin n) (I : Finset (Fin n)) (v : Fin n → Fin 2) :
    Decidable (isolatesRow i₁ I v) := by
  unfold isolatesRow
  infer_instance

/-- A probability mass function `p : (Fin n → Fin 2) → ℝ` on binary rows of length `n` is a valid
design row distribution for defect bound `d` and target isolation marginal `q` if it is elementwise
nonnegative, sums to `1`, assigns probability `0` to the all-zero test row, and assigns marginal
probability `q` to every isolation event `v i₁ = 1 ∧ ∀ j ∈ I, v j = 0` with `i₁ ∉ I` and
`|I| = d - 1`. -/
structure IsValidRowDistribution {n : ℕ} (d : ℕ) (q : ℝ)
    (p : (Fin n → Fin 2) → ℝ) : Prop where
  nonneg : ∀ v : Fin n → Fin 2, 0 ≤ p v
  sum_eq_one : ∑ v : Fin n → Fin 2, p v = 1
  zero_eq_zero : p 0 = 0
  marginal_eq : ∀ (i₁ : Fin n) (I : Finset (Fin n)),
    i₁ ∉ I → I.card = d - 1 →
    (∑ v ∈ Finset.univ.filter (fun v : Fin n → Fin 2 ↦ v i₁ = 1 ∧ ∀ j ∈ I, v j = 0), p v) = q

/-- Specialization of `IsValidRowDistribution` to the target isolation marginal
$q = \frac{2 + \Delta}{t}$ required to generate a $(d - 1)$-doubly disjunct matrix with high
probability. -/
def IsDoublyDisjunctRowDistribution (n d : ℕ) (t Δ : ℝ)
    (p : (Fin n → Fin 2) → ℝ) : Prop :=
  IsValidRowDistribution d ((2 + Δ) / t) p

/-- Definitional equivalence for `IsDoublyDisjunctRowDistribution`. -/
@[simp, grind =]
theorem isDoublyDisjunctRowDistribution_iff (n d : ℕ) (t Δ : ℝ)
    (p : (Fin n → Fin 2) → ℝ) :
    IsDoublyDisjunctRowDistribution n d t Δ p ↔ IsValidRowDistribution d ((2 + Δ) / t) p :=
  Iff.rfl

/-- Specialization of `IsValidRowDistribution` to the target isolation marginal
$q = \frac{1 + \Delta}{t}$ required to generate a $(d - 1)$-disjunct matrix with high
probability. -/
def IsDisjunctRowDistribution (n d : ℕ) (t Δ : ℝ)
    (p : (Fin n → Fin 2) → ℝ) : Prop :=
  IsValidRowDistribution d ((1 + Δ) / t) p

/-- Definitional equivalence for `IsDisjunctRowDistribution`. -/
@[simp, grind =]
theorem isDisjunctRowDistribution_iff (n d : ℕ) (t Δ : ℝ)
    (p : (Fin n → Fin 2) → ℝ) :
    IsDisjunctRowDistribution n d t Δ p ↔ IsValidRowDistribution d ((1 + Δ) / t) p :=
  Iff.rfl

/-! ### Combinatorial counting of binary rows by Hamming weight -/

/-- The number of binary vectors `v : Fin n → Fin 2` of Hamming weight `w` is `n.choose w`. -/
theorem card_filter_hammingWeight_eq (n w : ℕ) :
    (Finset.univ.filter (fun v : Fin n → Fin 2 ↦ hammingWeight v = w)).card = n.choose w := by
  have hbij :
      (Finset.univ.filter (fun v : Fin n → Fin 2 ↦ hammingWeight v = w)).card =
        (Finset.powersetCard w (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij (fun v _ ↦ rowSupport v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, hv⟩
    · intro v₁ _ v₂ _ h
      simpa using congrArg indicatorRow h
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      refine ⟨indicatorRow S, ?_, rowSupport_indicatorRow S⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [hammingWeight_indicatorRow, hS.2]⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ d ≤ n`, any coordinate `i₁ : Fin n`, any subset `I : Finset (Fin n)` with `i₁ ∉ I`
and `I.card = d - 1`, and any weight `w ≥ 1`, the number of binary vectors `v : Fin n → Fin 2`
with `hammingWeight v = w`, `v i₁ = 1`, and `∀ j ∈ I, v j = 0` equals `(n - d).choose (w - 1)`. -/
theorem card_filter_hammingWeight_and_isolatesRow {n d : ℕ} (hd1 : 1 ≤ d)
    (i₁ : Fin n) (I : Finset (Fin n)) (hi₁ : i₁ ∉ I) (hI : I.card = d - 1)
    {w : ℕ} (hw1 : 1 ≤ w) :
    (Finset.univ.filter (fun v : Fin n → Fin 2 ↦
      hammingWeight v = w ∧ v i₁ = 1 ∧ ∀ j ∈ I, v j = 0)).card =
        (n - d).choose (w - 1) := by
  let U : Finset (Fin n) := Finset.univ \ insert i₁ I
  have hU_card : U.card = n - d := by
    have hsub : insert i₁ I ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem hi₁, hI, Nat.sub_add_cancel hd1]
  rw [← hU_card, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun v _ ↦ (rowSupport v).erase i₁) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨hw, hvi₁, hvI⟩
    rw [Finset.mem_powersetCard]
    have hi₁_mem : i₁ ∈ rowSupport v := by simpa using hvi₁
    refine ⟨?_, ?_⟩
    · intro j hj
      rw [Finset.mem_erase] at hj
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or]
      refine ⟨Finset.mem_univ j, hj.1, fun hjI ↦ ?_⟩
      have hj1 : v j = 1 := (mem_rowSupport_iff v j).mp hj.2
      have hj0 : v j = 0 := hvI j hjI
      exact absurd (hj0.symm.trans hj1) (by decide)
    · rw [Finset.card_erase_of_mem hi₁_mem, ← hammingWeight_eq_card_rowSupport, hw]
  · intro v₁ hv₁ v₂ hv₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    have hi₁_1 : i₁ ∈ rowSupport v₁ := by simpa using hv₁.2.1
    have hi₁_2 : i₁ ∈ rowSupport v₂ := by simpa using hv₂.2.1
    have hsupp : rowSupport v₁ = rowSupport v₂ := by
      rw [← Finset.insert_erase hi₁_1, ← Finset.insert_erase hi₁_2, h]
    simpa using congrArg indicatorRow hsupp
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    rcases hT with ⟨hTU, hTcard⟩
    have hi₁_notMem : i₁ ∉ T := by
      intro hiT
      have hmem := hTU hiT
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hmem
      exact hmem.2.1 rfl
    refine ⟨indicatorRow (insert i₁ T), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · rw [hammingWeight_indicatorRow, Finset.card_insert_of_notMem hi₁_notMem, hTcard,
          Nat.sub_add_cancel hw1]
      · simp [indicatorRow]
      · intro j hjI
        have hj_notMem : j ∉ insert i₁ T := by
          rw [Finset.mem_insert, not_or]
          refine ⟨fun hji ↦ hi₁ (hji ▸ hjI), fun hjT ↦ ?_⟩
          have hmem := hTU hjT
          rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hmem
          exact hmem.2.2 hjI
        simp [indicatorRow, hj_notMem]
    · rw [rowSupport_indicatorRow, Finset.erase_insert hi₁_notMem]

/-! ### Weight-symmetric reduction to the $2 \times n$ linear system -/

/-- The $2 \times n$ coefficient matrix of the weight-symmetric design linear system, where column
`j : Fin n` corresponds to Hamming weight `w = j.1 + 1 ∈ {1, ..., n}`: row `0` has entry
$\binom{n}{w}$ and row `1` has entry $\binom{n-d}{w-1}$. -/
def designSystemMatrix (n d : ℕ) : Matrix (Fin 2) (Fin n) ℝ :=
  Matrix.of fun r j ↦
    if r = 0 then (n.choose (j.1 + 1) : ℝ)
    else ((n - d).choose j.1 : ℝ)

/-- Row `0`, column `j` entry of `designSystemMatrix n d`. -/
@[simp, grind =]
theorem designSystemMatrix_zero_apply (n d : ℕ) (j : Fin n) :
    designSystemMatrix n d 0 j = (n.choose (j.1 + 1) : ℝ) :=
  rfl

/-- Row `1`, column `j` entry of `designSystemMatrix n d`. -/
@[simp, grind =]
theorem designSystemMatrix_one_apply (n d : ℕ) (j : Fin n) :
    designSystemMatrix n d 1 j = ((n - d).choose j.1 : ℝ) :=
  rfl

/-- The right-hand side vector `![1, q]` of the $2 \times n$ weight-symmetric design linear system,
where $q = \frac{2 + \Delta}{t}$ for double disjunctness (or $q = \frac{1 + \Delta}{t}$ for
disjunctness). -/
def designSystemRhs (q : ℝ) : Fin 2 → ℝ :=
  ![1, q]

/-- First component of `designSystemRhs q`. -/
@[simp, grind =]
theorem designSystemRhs_zero (q : ℝ) : designSystemRhs q 0 = 1 :=
  rfl

/-- Second component of `designSystemRhs q`. -/
@[simp, grind =]
theorem designSystemRhs_one (q : ℝ) : designSystemRhs q 1 = q :=
  rfl

/-- The weight-symmetric row probability mass function associated to a weight-probability vector
`pVec : Fin n → ℝ`: assigns probability `0` to the all-zero row `v = 0` and probability
`pVec ⟨hammingWeight v - 1, _⟩` to every nonzero row `v` of Hamming weight `w = j.1 + 1`. -/
def weightSymmetricPMF {n : ℕ} (pVec : Fin n → ℝ) (v : Fin n → Fin 2) : ℝ :=
  if h : 0 < hammingWeight v then
    pVec ⟨hammingWeight v - 1, hammingWeight_sub_one_lt h⟩
  else 0

/-- The weight-symmetric row probability mass function assigns probability `0` to the zero row. -/
@[simp]
theorem weightSymmetricPMF_zero {n : ℕ} (pVec : Fin n → ℝ) :
    weightSymmetricPMF pVec (0 : Fin n → Fin 2) = 0 := by
  simp [weightSymmetricPMF]

/-- On any binary row `v` of Hamming weight `j.1 + 1`, `weightSymmetricPMF pVec v` equals
`pVec j`. -/
theorem weightSymmetricPMF_of_hammingWeight_eq {n : ℕ} (pVec : Fin n → ℝ)
    {v : Fin n → Fin 2} (j : Fin n) (hv : hammingWeight v = j.1 + 1) :
    weightSymmetricPMF pVec v = pVec j := by
  have hpos : 0 < hammingWeight v := by omega
  unfold weightSymmetricPMF
  split_ifs
  congr 1
  ext
  change hammingWeight v - 1 = j.1
  omega

private theorem sum_filter_weightSymmetricPMF_eq {n : ℕ} (pVec : Fin n → ℝ)
    (P : (Fin n → Fin 2) → Prop) [DecidablePred P]
    (hP : ∀ v : Fin n → Fin 2, P v → 0 < hammingWeight v) :
    (∑ v ∈ Finset.univ.filter P, weightSymmetricPMF pVec v) =
      ∑ j : Fin n,
        ((Finset.univ.filter (fun v : Fin n → Fin 2 ↦ hammingWeight v = j.1 + 1 ∧ P v)).card : ℝ) *
          pVec j := by
  let S := Finset.univ.filter P
  have hmaps : ∀ v ∈ S, hammingWeight v - 1 ∈ Finset.range n := by
    intro v hv
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [Finset.mem_range]
    exact hammingWeight_sub_one_lt (hP v hv)
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := S) (t := Finset.range n) (g := fun v : Fin n → Fin 2 ↦ hammingWeight v - 1)
    hmaps (f := weightSymmetricPMF pVec)
  rw [← hfiber]
  symm
  refine Finset.sum_bij (fun (j : Fin n) _ ↦ j.1) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_range.mpr j.2
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro k hk
    exact ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩
  · intro j _
    have hset :
        S.filter (fun v : Fin n → Fin 2 ↦ hammingWeight v - 1 = j.1) =
          Finset.univ.filter (fun v : Fin n → Fin 2 ↦ hammingWeight v = j.1 + 1 ∧ P v) := by
      ext v
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hPv, hwk⟩
        have hpos := hP v hPv
        exact ⟨by omega, hPv⟩
      · rintro ⟨hw, hPv⟩
        exact ⟨hPv, by omega⟩
    rw [hset]
    have hconst :
        ∀ v ∈ Finset.univ.filter (fun v : Fin n → Fin 2 ↦ hammingWeight v = j.1 + 1 ∧ P v),
          weightSymmetricPMF pVec v = pVec j := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact weightSymmetricPMF_of_hammingWeight_eq pVec j hv.1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- The total sum of `weightSymmetricPMF pVec` over all binary vectors `v : Fin n → Fin 2` equals
the first component `(designSystemMatrix n d *ᵥ pVec) 0` of the linear system. -/
theorem sum_weightSymmetricPMF_eq_mulVec_zero {n : ℕ} (d : ℕ) (pVec : Fin n → ℝ) :
    (∑ v : Fin n → Fin 2, weightSymmetricPMF pVec v) =
      (designSystemMatrix n d *ᵥ pVec) 0 := by
  have hsplit :
      (∑ v : Fin n → Fin 2, weightSymmetricPMF pVec v) =
        ∑ v ∈ Finset.univ.filter (fun v : Fin n → Fin 2 ↦ 0 < hammingWeight v),
          weightSymmetricPMF pVec v := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    unfold weightSymmetricPMF
    split_ifs
    rfl
  rw [hsplit, sum_filter_weightSymmetricPMF_eq pVec (fun v ↦ 0 < hammingWeight v) (fun _ h ↦ h)]
  simp only [Matrix.mulVec, dotProduct, designSystemMatrix_zero_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfilter :
      Finset.univ.filter
          (fun v : Fin n → Fin 2 ↦ hammingWeight v = j.1 + 1 ∧ 0 < hammingWeight v) =
        Finset.univ.filter (fun v : Fin n → Fin 2 ↦ hammingWeight v = j.1 + 1) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    omega
  rw [hfilter, card_filter_hammingWeight_eq]

/-- For `1 ≤ d`, `i₁ ∉ I`, and `I.card = d - 1`, the marginal probability assigned by
`weightSymmetricPMF pVec` to the isolation event `v i₁ = 1 ∧ ∀ j ∈ I, v j = 0` equals the second
component `(designSystemMatrix n d *ᵥ pVec) 1` of the linear system. -/
theorem sum_isolatesRow_weightSymmetricPMF_eq_mulVec_one {n d : ℕ} (hd1 : 1 ≤ d)
    (pVec : Fin n → ℝ) (i₁ : Fin n) (I : Finset (Fin n)) (hi₁ : i₁ ∉ I) (hI : I.card = d - 1) :
    (∑ v ∈ Finset.univ.filter (fun v : Fin n → Fin 2 ↦ v i₁ = 1 ∧ ∀ j ∈ I, v j = 0),
        weightSymmetricPMF pVec v) =
      (designSystemMatrix n d *ᵥ pVec) 1 := by
  rw [sum_filter_weightSymmetricPMF_eq pVec
    (fun v : Fin n → Fin 2 ↦ v i₁ = 1 ∧ ∀ j ∈ I, v j = 0)
    (fun v hv ↦ hammingWeight_pos_of_eq_one hv.1)]
  simp only [Matrix.mulVec, dotProduct, designSystemMatrix_one_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcard := card_filter_hammingWeight_and_isolatesRow hd1 i₁ I hi₁ hI
    (w := j.1 + 1) (by omega)
  simpa using congrArg (fun c : ℕ ↦ (c : ℝ) * pVec j) hcard

/-- **Weight-symmetric linear-system reduction.** If `1 ≤ d`, `0 ≤ pVec`, and
`designSystemMatrix n d *ᵥ pVec = designSystemRhs q`, then `weightSymmetricPMF pVec` satisfies
all conditions of `IsValidRowDistribution d q`. -/
theorem isValidRowDistribution_weightSymmetricPMF {n d : ℕ} (hd1 : 1 ≤ d) {q : ℝ}
    {pVec : Fin n → ℝ} (hp_nonneg : 0 ≤ pVec)
    (hp_eq : designSystemMatrix n d *ᵥ pVec = designSystemRhs q) :
    IsValidRowDistribution d q (weightSymmetricPMF pVec) where
  nonneg v := by
    simp only [weightSymmetricPMF]
    split_ifs with h
    · exact hp_nonneg _
    · exact le_rfl
  sum_eq_one := by
    rw [sum_weightSymmetricPMF_eq_mulVec_zero d pVec, hp_eq, designSystemRhs_zero]
  zero_eq_zero := weightSymmetricPMF_zero pVec
  marginal_eq i₁ I hi₁ hI := by
    rw [sum_isolatesRow_weightSymmetricPMF_eq_mulVec_one hd1 pVec i₁ I hi₁ hI, hp_eq,
      designSystemRhs_one]

/-! ### Farkas's Lemma -/

/-- **Farkas's Lemma (exclusive-or form).** For any matrix `A : Matrix (Fin m) (Fin n) ℝ` and vector
`b : Fin m → ℝ`, either there exists an elementwise nonnegative vector `p : Fin n → ℝ` such that
`A *ᵥ p = b`, or there exists a dual vector `y : Fin m → ℝ` such that `0 ≤ Aᵀ *ᵥ y` and
`b ⬝ᵥ y < 0`, and never both. -/
theorem farkas_lemma_xor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Xor (∃ p : Fin n → ℝ, 0 ≤ p ∧ A *ᵥ p = b)
      (∃ y : Fin m → ℝ, 0 ≤ Aᵀ *ᵥ y ∧ b ⬝ᵥ y < 0) :=
  A.xor_exists_nonneg_mulVec_eq b

/-- **Farkas's Lemma (equivalence form).** For any matrix `A : Matrix (Fin m) (Fin n) ℝ` and vector
`b : Fin m → ℝ`, there exists an elementwise nonnegative vector `p : Fin n → ℝ` with `A *ᵥ p = b`
if and only if every vector `y : Fin m → ℝ` satisfying `0 ≤ Aᵀ *ᵥ y` also satisfies
`0 ≤ b ⬝ᵥ y`. -/
theorem farkas_lemma_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (∃ p : Fin n → ℝ, 0 ≤ p ∧ A *ᵥ p = b) ↔
      ∀ y : Fin m → ℝ, 0 ≤ Aᵀ *ᵥ y → 0 ≤ b ⬝ᵥ y :=
  A.exists_nonneg_mulVec_eq_iff b

/-! ### Unimodality of $f(w) = \binom{n-d}{w-1} / \binom{n}{w}$ and feasibility of the system -/

/-- The ratio $f(w) = \frac{\binom{n-d}{w-1}}{\binom{n}{w}}$ comparing the number of weight-$w$
isolating rows to the total number of weight-$w$ rows. -/
noncomputable def weightIsolationRatio (n d w : ℕ) : ℝ :=
  ((n - d).choose (w - 1) : ℝ) / (n.choose w : ℝ)

/-- Definitional expansion of `weightIsolationRatio n d w`. -/
@[simp, grind =]
theorem weightIsolationRatio_def (n d w : ℕ) :
    weightIsolationRatio n d w = ((n - d).choose (w - 1) : ℝ) / (n.choose w : ℝ) :=
  rfl

/-- `weightIsolationRatio n d w` is always nonnegative. -/
theorem weightIsolationRatio_nonneg (n d w : ℕ) : 0 ≤ weightIsolationRatio n d w := by
  unfold weightIsolationRatio
  positivity

/-- When `n - d < w - 1`, `weightIsolationRatio n d w = 0`. -/
theorem weightIsolationRatio_eq_zero_of_lt {n d w : ℕ} (h : n - d < w - 1) :
    weightIsolationRatio n d w = 0 := by
  simp [weightIsolationRatio, Nat.choose_eq_zero_of_lt h]

/-- For `2 ≤ d ≤ n`, `weightIsolationRatio n d n = 0`. -/
theorem weightIsolationRatio_self_eq_zero {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n) :
    weightIsolationRatio n d n = 0 :=
  weightIsolationRatio_eq_zero_of_lt (by omega)

/-- For `1 ≤ d ≤ n`, `n / d - 1 ≤ n - d`. -/
theorem div_sub_one_le_sub {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    n / d - 1 ≤ n - d := by
  have hpos : 1 ≤ n / d := Nat.div_pos hdn hd1
  have hmul : d + (n / d - 1) ≤ n := by
    calc
      d + (n / d - 1) ≤ d + d * (n / d - 1) :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hd1) d
      _ = d * (n / d) := by
        zify [hpos]
        ring
      _ ≤ n := Nat.mul_div_le n d
  omega

/-- For `1 ≤ d ≤ n`, `weightIsolationRatio n d (n / d)` is strictly positive. -/
theorem weightIsolationRatio_pos_at_div {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    0 < weightIsolationRatio n d (n / d) := by
  unfold weightIsolationRatio
  have h1 : 0 < (n - d).choose (n / d - 1) :=
    Nat.choose_pos (div_sub_one_le_sub hd1 hdn)
  have h2 : 0 < n.choose (n / d) :=
    Nat.choose_pos (Nat.div_le_self n d)
  positivity

/-- Exact cross-multiplied recurrence relation between `weightIsolationRatio n d (w + 1)` and
`weightIsolationRatio n d w` for `1 ≤ w` and `w + 1 ≤ n`. -/
theorem weightIsolationRatio_succ_mul_eq {n d w : ℕ} (hw1 : 1 ≤ w) (hwn : w + 1 ≤ n) :
    weightIsolationRatio n d (w + 1) * ((w * (n - w) : ℕ) : ℝ) =
      weightIsolationRatio n d w * (((w + 1) * (n - d - (w - 1)) : ℕ) : ℝ) := by
  unfold weightIsolationRatio
  have hchoose_n : (n.choose (w + 1) : ℝ) * ((w + 1 : ℕ) : ℝ) =
      (n.choose w : ℝ) * ((n - w : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n w
  have hchoose_nd : ((n - d).choose w : ℝ) * (w : ℝ) =
      ((n - d).choose (w - 1) : ℝ) * ((n - d - (w - 1) : ℕ) : ℝ) := by
    have h := Nat.choose_succ_right_eq (n - d) (w - 1)
    rw [Nat.sub_add_cancel hw1] at h
    exact_mod_cast h
  have hnw_ne : (n.choose w : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : w ≤ n)).ne'
  have hnw1_ne : (n.choose (w + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hwn).ne'
  rw [Nat.add_sub_cancel]
  push_cast
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hnw1_ne hnw_ne]
  calc
    ((n - d).choose w : ℝ) * ((w : ℝ) * ((n - w : ℕ) : ℝ)) * (n.choose w : ℝ)
      = (((n - d).choose w : ℝ) * (w : ℝ)) * ((n.choose w : ℝ) * ((n - w : ℕ) : ℝ)) := by ring
    _ = (((n - d).choose (w - 1) : ℝ) * ((n - d - (w - 1) : ℕ) : ℝ)) *
          ((n.choose (w + 1) : ℝ) * ((w + 1 : ℕ) : ℝ)) := by
        rw [hchoose_nd, hchoose_n]
    _ = ((n - d).choose (w - 1) : ℝ) * (((w : ℝ) + 1) * ((n - d - (w - 1) : ℕ) : ℝ)) *
          (n.choose (w + 1) : ℝ) := by
        push_cast
        ring

/-- For `1 ≤ w < n / d`, the ratio $f(w) = \binom{n-d}{w-1} / \binom{n}{w}$ strictly increases:
`weightIsolationRatio n d w < weightIsolationRatio n d (w + 1)`. -/
theorem weightIsolationRatio_lt_succ_of_lt_div {n d w : ℕ} (hd1 : 1 ≤ d)
    (hw1 : 1 ≤ w) (hw_lt : w < n / d) :
    weightIsolationRatio n d w < weightIsolationRatio n d (w + 1) := by
  have hdw : (w + 1) * d ≤ n :=
    (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp (by omega : w + 1 ≤ n / d)
  have hwn : w + 1 ≤ n := by
    calc
      w + 1 ≤ (w + 1) * d := Nat.le_mul_of_pos_right _ hd1
      _ ≤ n := hdw
  have hdn : d ≤ n := by
    calc
      d ≤ (w + 1) * d := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ n := hdw
  have hsub : w - 1 ≤ n - d := by
    have : w + d ≤ (w + 1) * d := by nlinarith
    omega
  have hnat_lt : w * (n - w) < (w + 1) * (n - d - (w - 1)) := by
    zify [hsub, hdn, (by omega : w ≤ n), hw1]
    nlinarith
  have hpos_factor : (0 : ℝ) < ((w * (n - w) : ℕ) : ℝ) := by
    have : 0 < w * (n - w) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hpos_ratio : 0 < weightIsolationRatio n d w := by
    unfold weightIsolationRatio
    have h1 : 0 < (n - d).choose (w - 1) := Nat.choose_pos hsub
    have h2 : 0 < n.choose w := Nat.choose_pos (by omega)
    positivity
  have hrel := weightIsolationRatio_succ_mul_eq (d := d) hw1 hwn
  have hlt_mul :
      weightIsolationRatio n d w * ((w * (n - w) : ℕ) : ℝ) <
        weightIsolationRatio n d (w + 1) * ((w * (n - w) : ℕ) : ℝ) := by
    rw [hrel]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hnat_lt) hpos_ratio
  exact lt_of_mul_lt_mul_right hlt_mul hpos_factor.le

/-- For `w ≥ n / d` with `1 ≤ d`, `1 ≤ w`, and `w + 1 ≤ n`, the ratio
$f(w) = \binom{n-d}{w-1} / \binom{n}{w}$ is nonincreasing:
`weightIsolationRatio n d (w + 1) ≤ weightIsolationRatio n d w`. -/
theorem weightIsolationRatio_succ_le_of_div_le {n d w : ℕ} (hd1 : 1 ≤ d)
    (hw1 : 1 ≤ w) (hw_ge : n / d ≤ w) (hwn : w + 1 ≤ n) :
    weightIsolationRatio n d (w + 1) ≤ weightIsolationRatio n d w := by
  have hdw : n < (w + 1) * d :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp (by omega : n / d < w + 1)
  have hnat_le : (w + 1) * (n - d - (w - 1)) ≤ w * (n - w) := by
    by_cases hsub : w - 1 ≤ n - d
    · by_cases hdn : d ≤ n
      · zify [hsub, hdn, (by omega : w ≤ n), hw1]
        nlinarith
      · have hzero : n - d = 0 := Nat.sub_eq_zero_of_le (by omega)
        simp [hzero]
    · have hzero : n - d - (w - 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
      simp [hzero]
  have hpos_factor : (0 : ℝ) < ((w * (n - w) : ℕ) : ℝ) := by
    have : 0 < w * (n - w) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  have hrel := weightIsolationRatio_succ_mul_eq (d := d) hw1 hwn
  have hle_mul :
      weightIsolationRatio n d (w + 1) * ((w * (n - w) : ℕ) : ℝ) ≤
        weightIsolationRatio n d w * ((w * (n - w) : ℕ) : ℝ) := by
    rw [hrel]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hnat_le) (weightIsolationRatio_nonneg n d w)
  exact le_of_mul_le_mul_right hle_mul hpos_factor

/-- Monotone increasing behavior of `weightIsolationRatio n d` on `{1, ..., n / d}`. -/
theorem weightIsolationRatio_mono_le_div {n d w₁ w₂ : ℕ} (hd1 : 1 ≤ d)
    (hw1 : 1 ≤ w₁) (h12 : w₁ ≤ w₂) (hw2 : w₂ ≤ n / d) :
    weightIsolationRatio n d w₁ ≤ weightIsolationRatio n d w₂ := by
  revert hw2
  refine Nat.le_induction (fun _ ↦ le_rfl) (fun m h1m ih hm2 ↦ ?_) w₂ h12
  exact (ih (by omega)).trans
    (weightIsolationRatio_lt_succ_of_lt_div hd1 (by omega) (by omega)).le

/-- Antitone decreasing behavior of `weightIsolationRatio n d` on `{n / d, ..., n}`. -/
theorem weightIsolationRatio_anti_div_le {n d w₁ w₂ : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hw1 : n / d ≤ w₁) (h12 : w₁ ≤ w₂) (hw2 : w₂ ≤ n) :
    weightIsolationRatio n d w₂ ≤ weightIsolationRatio n d w₁ := by
  have hdiv_pos : 1 ≤ n / d := Nat.div_pos hdn hd1
  revert hw2
  refine Nat.le_induction (fun _ ↦ le_rfl) (fun m h1m ih hm2 ↦ ?_) w₂ h12
  exact (weightIsolationRatio_succ_le_of_div_le hd1 (by omega) (by omega) hm2).trans
    (ih (by omega))

/-- **Maximization of $f(w) = \binom{n-d}{w-1} / \binom{n}{w}$ at $w = \lfloor n / d \rfloor$.**
For all `1 ≤ d ≤ n` and `1 ≤ w ≤ n`,
`weightIsolationRatio n d w ≤ weightIsolationRatio n d (n / d)`. -/
theorem weightIsolationRatio_le_at_div {n d w : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hw1 : 1 ≤ w) (hwn : w ≤ n) :
    weightIsolationRatio n d w ≤ weightIsolationRatio n d (n / d) := by
  rcases le_total w (n / d) with hle | hge
  · exact weightIsolationRatio_mono_le_div hd1 hw1 hle le_rfl
  · exact weightIsolationRatio_anti_div_le hd1 hdn le_rfl hge hwn

/-- Pointwise upper bound $\binom{n-d}{w-1} \le f(\lfloor n / d \rfloor) \binom{n}{w}$ for all
`1 ≤ d ≤ n` and `1 ≤ w ≤ n`. -/
theorem choose_sub_le_weightIsolationRatio_mul_choose {n d w : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    (hw1 : 1 ≤ w) (hwn : w ≤ n) :
    ((n - d).choose (w - 1) : ℝ) ≤ weightIsolationRatio n d (n / d) * (n.choose w : ℝ) := by
  have hpos : (0 : ℝ) < (n.choose w : ℝ) := by
    exact_mod_cast Nat.choose_pos hwn
  have hle := weightIsolationRatio_le_at_div hd1 hdn hw1 hwn
  rw [weightIsolationRatio_def, div_le_iff₀ hpos] at hle
  exact hle

/-- An explicit two-weight solution to `designSystemMatrix n d *ᵥ p = designSystemRhs q` for
`2 ≤ d ≤ n` and `0 ≤ q ≤ weightIsolationRatio n d (n / d)`, supported on weights
`w₀ = n / d` and `w₁ = n`. -/
noncomputable def explicitWeightSolution (n d : ℕ) (q : ℝ) : Fin n → ℝ :=
  let α : ℝ := q / weightIsolationRatio n d (n / d)
  fun j ↦
    if j.1 + 1 = n / d then α / (n.choose (n / d) : ℝ)
    else if j.1 + 1 = n then (1 - α) / (n.choose n : ℝ)
    else 0

/-- The explicit two-weight vector `explicitWeightSolution n d q` is elementwise nonnegative and
satisfies `designSystemMatrix n d *ᵥ explicitWeightSolution n d q = designSystemRhs q` whenever
`2 ≤ d ≤ n` and `0 ≤ q ≤ weightIsolationRatio n d (n / d)`. -/
theorem explicitWeightSolution_spec {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n) {q : ℝ}
    (hq0 : 0 ≤ q) (hq_le : q ≤ weightIsolationRatio n d (n / d)) :
    0 ≤ explicitWeightSolution n d q ∧
      designSystemMatrix n d *ᵥ explicitWeightSolution n d q = designSystemRhs q := by
  have hd1 : 1 ≤ d := by omega
  have hratio_pos : 0 < weightIsolationRatio n d (n / d) :=
    weightIsolationRatio_pos_at_div hd1 hdn
  let α : ℝ := q / weightIsolationRatio n d (n / d)
  have hα0 : 0 ≤ α := div_nonneg hq0 hratio_pos.le
  have hα1 : α ≤ 1 := (div_le_one hratio_pos).mpr hq_le
  have hdiv_pos : 1 ≤ n / d := Nat.div_pos hdn hd1
  have hdiv_lt : n / d < n := Nat.div_lt_self (by omega) hd2
  let j₀ : Fin n := ⟨n / d - 1, by omega⟩
  let j₁ : Fin n := ⟨n - 1, by omega⟩
  have hj₀_ne : j₀ ≠ j₁ := by
    intro h
    have := congrArg Fin.val h
    dsimp [j₀, j₁] at this
    omega
  have hnonneg : 0 ≤ explicitWeightSolution n d q := by
    intro j
    dsimp [explicitWeightSolution, α]
    split_ifs with h1 h2
    · have : (0 : ℝ) ≤ (n.choose (n / d) : ℝ) := by positivity
      exact div_nonneg hα0 this
    · have : (0 : ℝ) ≤ (n.choose n : ℝ) := by positivity
      exact div_nonneg (sub_nonneg.mpr hα1) this
    · exact le_rfl
  refine ⟨hnonneg, ?_⟩
  have hexp (j : Fin n) :
      explicitWeightSolution n d q j =
        if j = j₀ then α / (n.choose (n / d) : ℝ)
        else if j = j₁ then (1 - α) / (n.choose n : ℝ)
        else 0 := by
    dsimp [explicitWeightSolution, α, j₀, j₁]
    have h_iff0 : j.1 + 1 = n / d ↔ j = ⟨n / d - 1, by omega⟩ := by
      rw [Fin.ext_iff]
      dsimp
      omega
    have h_iff1 : j.1 + 1 = n ↔ j = ⟨n - 1, by omega⟩ := by
      rw [Fin.ext_iff]
      dsimp
      omega
    simp only [h_iff0, h_iff1]
  have heval₀ : explicitWeightSolution n d q j₀ = α / (n.choose (n / d) : ℝ) := by
    simp [hexp]
  have heval₁ : explicitWeightSolution n d q j₁ = (1 - α) / (n.choose n : ℝ) := by
    simp [hexp, hj₀_ne.symm]
  ext r
  fin_cases r
  · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, designSystemMatrix_zero_apply,
      designSystemRhs_zero]
    have hsum :
        (∑ j : Fin n, (n.choose (j.1 + 1) : ℝ) * explicitWeightSolution n d q j) =
          (n.choose (j₀.1 + 1) : ℝ) * explicitWeightSolution n d q j₀ +
            (n.choose (j₁.1 + 1) : ℝ) * explicitWeightSolution n d q j₁ := by
      rw [← Finset.sum_pair hj₀_ne
        (f := fun j : Fin n ↦ (n.choose (j.1 + 1) : ℝ) * explicitWeightSolution n d q j)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hexp j, hj.1, hj.2]
    rw [hsum, heval₀, heval₁]
    have hj₀_val : j₀.1 + 1 = n / d := Nat.sub_add_cancel hdiv_pos
    have hj₁_val : j₁.1 + 1 = n := Nat.sub_add_cancel (by omega)
    rw [hj₀_val, hj₁_val]
    have hcn0 : (n.choose (n / d) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.div_le_self n d)).ne'
    have hcn1 : (n.choose n : ℝ) ≠ 0 := by
      simp [Nat.choose_self]
    rw [mul_div_cancel₀ _ hcn0, mul_div_cancel₀ _ hcn1]
    ring
  · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, designSystemMatrix_one_apply,
      designSystemRhs_one]
    have hsum :
        (∑ j : Fin n, ((n - d).choose j.1 : ℝ) * explicitWeightSolution n d q j) =
          ((n - d).choose j₀.1 : ℝ) * explicitWeightSolution n d q j₀ +
            ((n - d).choose j₁.1 : ℝ) * explicitWeightSolution n d q j₁ := by
      rw [← Finset.sum_pair hj₀_ne
        (f := fun j : Fin n ↦ ((n - d).choose j.1 : ℝ) * explicitWeightSolution n d q j)]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [hexp j, hj.1, hj.2]
    rw [hsum, heval₀, heval₁]
    have hj₁_choose : (n - d).choose j₁.1 = 0 :=
      Nat.choose_eq_zero_of_lt (by dsimp [j₁]; omega)
    rw [hj₁_choose, Nat.cast_zero, zero_mul, add_zero]
    have hcn0 : (n.choose (n / d) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.div_le_self n d)).ne'
    have hcnd0 : ((n - d).choose (n / d - 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (div_sub_one_le_sub hd1 hdn)).ne'
    dsimp [j₀, α, weightIsolationRatio]
    rw [div_div, div_mul_cancel₀ _ hcn0, mul_div_cancel₀ _ hcnd0]

/-- **Farkas-lemma proof of non-negative solvability of the design linear system**:
if `2 ≤ d ≤ n` and `0 ≤ q ≤ weightIsolationRatio n d (n / d)`, then the linear system
`designSystemMatrix n d *ᵥ p = designSystemRhs q` admits an elementwise nonnegative solution
`p : Fin n → ℝ`. -/
theorem exists_nonneg_solution_designSystem_of_le {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n)
    {q : ℝ} (hq0 : 0 ≤ q) (hq_le : q ≤ weightIsolationRatio n d (n / d)) :
    ∃ p : Fin n → ℝ, 0 ≤ p ∧ designSystemMatrix n d *ᵥ p = designSystemRhs q := by
  by_contra hno
  have hdual :
      ∃ y : Fin 2 → ℝ,
        0 ≤ (designSystemMatrix n d)ᵀ *ᵥ y ∧ designSystemRhs q ⬝ᵥ y < 0 := by
    rcases farkas_lemma_xor (designSystemMatrix n d) (designSystemRhs q) with
      ⟨hprimal, _⟩ | ⟨hcert, _⟩
    · exact False.elim (hno hprimal)
    · exact hcert
  rcases hdual with ⟨y, hAy, hby⟩
  have hby' : y 0 + q * y 1 < 0 := by
    simpa [designSystemRhs, dotProduct, Fin.sum_univ_two] using hby
  let j₁ : Fin n := ⟨n - 1, by omega⟩
  have hy0 : 0 ≤ y 0 := by
    have hj₁ := hAy j₁
    simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
      designSystemMatrix_zero_apply, designSystemMatrix_one_apply] at hj₁
    have hval : j₁.1 + 1 = n := Nat.sub_add_cancel (by omega)
    have hzero : (n - d).choose j₁.1 = 0 :=
      Nat.choose_eq_zero_of_lt (by dsimp [j₁]; omega)
    rw [hval, Nat.choose_self, hzero] at hj₁
    norm_num at hj₁
    exact hj₁
  have hy1 : y 1 < 0 := by
    by_contra hy1_nonneg
    push Not at hy1_nonneg
    have hq_y1 : 0 ≤ q * y 1 := mul_nonneg hq0 hy1_nonneg
    linarith
  have hd1 : 1 ≤ d := by omega
  have hdiv_pos : 1 ≤ n / d := Nat.div_pos hdn hd1
  have hdiv_le : n / d ≤ n := Nat.div_le_self n d
  let j₀ : Fin n := ⟨n / d - 1, by omega⟩
  have hj₀ := hAy j₀
  simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two,
    designSystemMatrix_zero_apply, designSystemMatrix_one_apply] at hj₀
  have hj₀_val : j₀.1 + 1 = n / d := Nat.sub_add_cancel hdiv_pos
  have hj₀_sub : j₀.1 = n / d - 1 := rfl
  rw [hj₀_val, hj₀_sub] at hj₀
  have hchoose_pos : (0 : ℝ) < (n.choose (n / d) : ℝ) := by
    exact_mod_cast Nat.choose_pos hdiv_le
  have hdiv_ineq : 0 ≤ y 0 + weightIsolationRatio n d (n / d) * y 1 := by
    have hdiv := div_nonneg hj₀ hchoose_pos.le
    have hrew :
        ((n.choose (n / d) : ℝ) * y 0 + ((n - d).choose (n / d - 1) : ℝ) * y 1) /
            (n.choose (n / d) : ℝ) =
          y 0 + weightIsolationRatio n d (n / d) * y 1 := by
      rw [weightIsolationRatio_def, add_div, mul_div_cancel_left₀ _ hchoose_pos.ne',
        mul_div_right_comm]
    rwa [hrew] at hdiv
  have hcontra : weightIsolationRatio n d (n / d) * (-y 1) < q * (-y 1) := by
    linarith
  have hq_gt : weightIsolationRatio n d (n / d) < q :=
    lt_of_mul_lt_mul_right hcontra (by linarith : (0 : ℝ) ≤ -y 1)
  exact not_le_of_gt hq_gt hq_le

/-- Strict-inequality solvability criterion for general nonnegative target marginal `q`:
if `2 ≤ d ≤ n`, `0 ≤ q`, and `q < weightIsolationRatio n d (n / d)`, then the linear system
`designSystemMatrix n d *ᵥ p = designSystemRhs q` has an elementwise nonnegative solution. -/
theorem exists_nonneg_solution_designSystem_of_lt {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n)
    {q : ℝ} (hq0 : 0 ≤ q) (hq_lt : q < weightIsolationRatio n d (n / d)) :
    ∃ p : Fin n → ℝ, 0 ≤ p ∧ designSystemMatrix n d *ᵥ p = designSystemRhs q :=
  exists_nonneg_solution_designSystem_of_le hd2 hdn hq0 hq_lt.le

/-- **Sufficient condition for a doubly disjunct row probability distribution.** For a pool of `n`
individuals with at most `d` defective (`2 ≤ d ≤ n`), number of tests `t > 0`, and parameter
`Δ > 0`, if
$$\frac{\binom{n-d}{\lfloor n / d \rfloor - 1}}{\binom{n}{\lfloor n / d \rfloor}}
  > \frac{2 + \Delta}{t},$$
then the weight-symmetric design linear system has an elementwise nonnegative solution
`pVec : Fin n → ℝ`, and consequently there exists a valid row probability distribution
`p : (Fin n → Fin 2) → ℝ` satisfying `IsDoublyDisjunctRowDistribution n d t Δ p`. -/
theorem lemma_construction {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n) {t Δ : ℝ}
    (ht : 0 < t) (hΔ : 0 < Δ)
    (hbound : (2 + Δ) / t < weightIsolationRatio n d (n / d)) :
    (∃ pVec : Fin n → ℝ,
      0 ≤ pVec ∧ designSystemMatrix n d *ᵥ pVec = designSystemRhs ((2 + Δ) / t)) ∧
    (∃ p : (Fin n → Fin 2) → ℝ, IsDoublyDisjunctRowDistribution n d t Δ p) := by
  have hq0 : 0 ≤ (2 + Δ) / t := by positivity
  have hsol := exists_nonneg_solution_designSystem_of_lt hd2 hdn hq0 hbound
  refine ⟨hsol, ?_⟩
  rcases hsol with ⟨pVec, hp0, hpeq⟩
  exact ⟨weightSymmetricPMF pVec,
    isValidRowDistribution_weightSymmetricPMF (by omega) hp0 hpeq⟩

/-- **General row-distribution existence from the binomial-ratio bound.** For `2 ≤ d ≤ n` and
`0 ≤ q ≤ weightIsolationRatio n d (n / d)`, there exists a row probability mass function
`p : (Fin n → Fin 2) → ℝ` satisfying `IsValidRowDistribution d q p`. -/
theorem exists_isValidRowDistribution_of_le {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n)
    {q : ℝ} (hq0 : 0 ≤ q) (hq_le : q ≤ weightIsolationRatio n d (n / d)) :
    ∃ p : (Fin n → Fin 2) → ℝ, IsValidRowDistribution d q p := by
  rcases exists_nonneg_solution_designSystem_of_le hd2 hdn hq0 hq_le with ⟨pVec, hp0, hpeq⟩
  exact ⟨weightSymmetricPMF pVec,
    isValidRowDistribution_weightSymmetricPMF (by omega) hp0 hpeq⟩

/-! ### Exact binomial ratio bounds and asymptotic threshold implications -/

/-- Exact binomial-theorem identity for the second row of `designSystemMatrix n d`:
for `1 ≤ d ≤ n` and any `p : ℝ`,
$$\sum_{w=1}^{n} \binom{n-d}{w-1} p^w (1-p)^{n-w} = p (1-p)^{d-1}.$$ -/
theorem sum_choose_sub_mul_pow_eq {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (p : ℝ) :
    (∑ j : Fin n, ((n - d).choose j.1 : ℝ) * p ^ (j.1 + 1) * (1 - p) ^ (n - (j.1 + 1))) =
      p * (1 - p) ^ (d - 1) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ ((n - d).choose k : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1)))]
  have hsub : Finset.range (n - d + 1) ⊆ Finset.range n := by
    intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  have hsum_sub :
      (∑ k ∈ Finset.range n,
          ((n - d).choose k : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1))) =
        ∑ k ∈ Finset.range (n - d + 1),
          ((n - d).choose k : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1)) := by
    symm
    refine Finset.sum_subset hsub fun k _ hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    have hzero : (n - d).choose k = 0 := Nat.choose_eq_zero_of_lt hk
    simp [hzero]
  rw [hsum_sub]
  have hfactor :
      (∑ k ∈ Finset.range (n - d + 1),
          ((n - d).choose k : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1))) =
        p * (1 - p) ^ (d - 1) *
          ∑ k ∈ Finset.range (n - d + 1),
            p ^ k * (1 - p) ^ (n - d - k) * ((n - d).choose k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hexp : n - (k + 1) = (n - d - k) + (d - 1) := by
      have := hd1
      have := hdn
      omega
    rw [pow_succ, hexp, pow_add]
    ring
  rw [hfactor, ← add_pow, add_sub_cancel, one_pow, mul_one]

/-- Exact binomial sum over nonzero weights `w ∈ {1, ..., n}`:
$$\sum_{w=1}^{n} \binom{n}{w} p^w (1-p)^{n-w} = 1 - (1-p)^n.$$ -/
theorem sum_choose_mul_pow_eq_one_sub {n : ℕ} (p : ℝ) :
    (∑ j : Fin n, (n.choose (j.1 + 1) : ℝ) * p ^ (j.1 + 1) * (1 - p) ^ (n - (j.1 + 1))) =
      1 - (1 - p) ^ n := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ (n.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1)))]
  have hbinom := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at hbinom
  rw [Finset.sum_range_succ'] at hbinom
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    one_mul, mul_one] at hbinom
  have hcongr :
      (∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n - (k + 1))) =
        ∑ k ∈ Finset.range n, p ^ (k + 1) * (1 - p) ^ (n - (k + 1)) * (n.choose (k + 1) : ℝ) := by
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcongr]
  linarith

/-- For `1 ≤ d ≤ n` and any `p ∈ (0, 1)`, the isolation marginal `p * (1 - p) ^ (d - 1)` of an
independent $\mathrm{Bern}(p)$ row is strictly bounded above by the optimal single-weight isolation
ratio `weightIsolationRatio n d (n / d)`. -/
theorem mul_one_sub_pow_lt_weightIsolationRatio {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * (1 - p) ^ (d - 1) < weightIsolationRatio n d (n / d) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [← sum_choose_sub_mul_pow_eq hd1 hdn p]
  have hle_sum :
      (∑ j : Fin n, ((n - d).choose j.1 : ℝ) * p ^ (j.1 + 1) * (1 - p) ^ (n - (j.1 + 1))) ≤
        ∑ j : Fin n,
          (weightIsolationRatio n d (n / d) * (n.choose (j.1 + 1) : ℝ)) *
            p ^ (j.1 + 1) * (1 - p) ^ (n - (j.1 + 1)) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hchoose := choose_sub_le_weightIsolationRatio_mul_choose hd1 hdn
      (w := j.1 + 1) (by omega) (by omega)
    have hpow_nonneg : 0 ≤ p ^ (j.1 + 1) * (1 - p) ^ (n - (j.1 + 1)) := by positivity
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hchoose hpow_nonneg
  have hfactor :
      (∑ j : Fin n,
          (weightIsolationRatio n d (n / d) * (n.choose (j.1 + 1) : ℝ)) *
            p ^ (j.1 + 1) * (1 - p) ^ (n - (j.1 + 1))) =
        weightIsolationRatio n d (n / d) * (1 - (1 - p) ^ n) := by
    rw [← sum_choose_mul_pow_eq_one_sub p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfactor] at hle_sum
  have hratio_pos : 0 < weightIsolationRatio n d (n / d) :=
    weightIsolationRatio_pos_at_div hd1 hdn
  have hpow_pos : 0 < (1 - p) ^ n := pow_pos h1p n
  have hlt :
      weightIsolationRatio n d (n / d) * (1 - (1 - p) ^ n) <
        weightIsolationRatio n d (n / d) * 1 :=
    mul_lt_mul_of_pos_left (by linarith) hratio_pos
  linarith

/-- Specializing `mul_one_sub_pow_lt_weightIsolationRatio` to $p = 1 / d$ for `2 ≤ d ≤ n` yields
$$\frac{1}{d}\left(1 - \frac{1}{d}\right)^{d-1} <
  \frac{\binom{n-d}{\lfloor n / d \rfloor - 1}}{\binom{n}{\lfloor n / d \rfloor}}.$$ -/
theorem one_div_mul_one_sub_pow_lt_weightIsolationRatio {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n) :
    (1 / (d : ℝ)) * (1 - 1 / (d : ℝ)) ^ (d - 1) < weightIsolationRatio n d (n / d) := by
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  exact mul_one_sub_pow_lt_weightIsolationRatio (by omega) hdn
    (by positivity) (div_lt_one (by positivity) |>.mpr hd_gt1)

/-- For `2 ≤ d`, $(1 - 1 / d)^{d - 1} > e^{-1}$. -/
theorem inv_exp_one_lt_one_sub_one_div_pow {d : ℕ} (hd2 : 2 ≤ d) :
    (Real.exp 1)⁻¹ < (1 - 1 / (d : ℝ)) ^ (d - 1) := by
  let m : ℕ := d - 1
  have hm1 : 1 ≤ m := by omega
  have hm_ne : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hd_eq : (d : ℝ) = (m : ℝ) + 1 := by
    have hdm : d = m + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ d)).symm
    exact_mod_cast hdm
  have hbase_pos : 0 < 1 - 1 / (d : ℝ) := by
    rw [hd_eq]
    have hlt1 : 1 / ((m : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hinv_eq : (1 - 1 / (d : ℝ))⁻¹ = 1 / (m : ℝ) + 1 := by
    have hsub_eq : 1 - 1 / (d : ℝ) = (m : ℝ) / ((m : ℝ) + 1) := by
      rw [hd_eq, one_sub_div (by positivity)]
      ring
    rw [hsub_eq, inv_div, add_div, div_self hm_pos.ne', add_comm]
  have hstep1 : 1 / (m : ℝ) + 1 < Real.exp (1 / (m : ℝ)) :=
    Real.add_one_lt_exp (by positivity)
  have hstep2 : (1 / (m : ℝ) + 1) ^ m < (Real.exp (1 / (m : ℝ))) ^ m :=
    pow_lt_pow_left₀ hstep1 (by positivity) hm_ne
  have hexp_m : (Real.exp (1 / (m : ℝ))) ^ m = Real.exp 1 := by
    rw [← Real.exp_nat_mul, mul_one_div_cancel hm_pos.ne']
  rw [hexp_m] at hstep2
  have hpow_inv : ((1 - 1 / (d : ℝ)) ^ m)⁻¹ < Real.exp 1 := by
    rwa [← inv_pow, hinv_eq]
  exact (inv_lt_comm₀ (pow_pos hbase_pos m) (Real.exp_pos 1)).mp hpow_inv

/-- For `2 ≤ d ≤ n`,
$$\frac{1}{e d} <
  \frac{\binom{n-d}{\lfloor n / d \rfloor - 1}}{\binom{n}{\lfloor n / d \rfloor}}.$$ -/
theorem one_div_exp_mul_lt_weightIsolationRatio {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n) :
    1 / (Real.exp 1 * (d : ℝ)) < weightIsolationRatio n d (n / d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h1 : 1 / (Real.exp 1 * (d : ℝ)) = (1 / (d : ℝ)) * (Real.exp 1)⁻¹ := by
    rw [one_div, mul_inv, mul_comm, ← one_div]
  rw [h1]
  have h2 :
      (1 / (d : ℝ)) * (Real.exp 1)⁻¹ < (1 / (d : ℝ)) * (1 - 1 / (d : ℝ)) ^ (d - 1) :=
    mul_lt_mul_of_pos_left (inv_exp_one_lt_one_sub_one_div_pow hd2) (by positivity)
  exact h2.trans (one_div_mul_one_sub_pow_lt_weightIsolationRatio hd2 hdn)

/-- Reciprocal form of `one_div_exp_mul_lt_weightIsolationRatio`:
for `2 ≤ d ≤ n`,
$$\frac{\binom{n}{\lfloor n / d \rfloor}}{\binom{n-d}{\lfloor n / d \rfloor - 1}} < e d.$$ -/
theorem choose_div_choose_sub_lt_exp_mul {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n) :
    (n.choose (n / d) : ℝ) / ((n - d).choose (n / d - 1) : ℝ) < Real.exp 1 * (d : ℝ) := by
  have hlt := one_div_exp_mul_lt_weightIsolationRatio hd2 hdn
  have hexp_d_pos : 0 < Real.exp 1 * (d : ℝ) := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hratio_pos : 0 < weightIsolationRatio n d (n / d) :=
    weightIsolationRatio_pos_at_div (by omega) hdn
  have hinv := (inv_lt_comm₀ hexp_d_pos hratio_pos).mp (by simpa [one_div] using hlt)
  simpa [weightIsolationRatio, inv_div] using hinv

/-- Upper bound $\binom{n}{d} \le \left(\frac{e n}{d}\right)^d$ for all `1 ≤ d ≤ n`. -/
theorem choose_le_exp_mul_div_pow {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    (n.choose d : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let x : ℝ := (d : ℝ) / (n : ℝ)
  have hx_pos : 0 < x := div_pos hd_pos hn_pos
  have hsingle :
      x ^ d * 1 ^ (n - d) * (n.choose d : ℝ) ≤
        ∑ k ∈ Finset.range (n + 1), x ^ k * 1 ^ (n - k) * (n.choose k : ℝ) := by
    refine Finset.single_le_sum
      (f := fun k ↦ x ^ k * 1 ^ (n - k) * (n.choose k : ℝ))
      (fun k _ ↦ by positivity) ?_
    rw [Finset.mem_range]
    omega
  rw [← add_pow, one_pow, mul_one] at hsingle
  have hexp_le : (x + 1) ^ n ≤ (Real.exp 1) ^ d := by
    calc
      (x + 1) ^ n ≤ (Real.exp x) ^ n :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) n
      _ = Real.exp ((n : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (d : ℝ) := by
        congr 1
        dsimp [x]
        exact mul_div_cancel₀ (d : ℝ) hn_pos.ne'
      _ = (Real.exp 1) ^ d := by
        rw [← Real.exp_nat_mul, mul_one]
  have hmul_le : (n.choose d : ℝ) * x ^ d ≤ (Real.exp 1) ^ d := by
    linarith
  have hdiv_le : (n.choose d : ℝ) ≤ (Real.exp 1) ^ d / x ^ d :=
    (le_div_iff₀ (pow_pos hx_pos d)).mpr hmul_le
  have hrew : (Real.exp 1) ^ d / x ^ d = (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
    rw [← div_pow]
    congr 1
    dsimp [x]
    rw [div_div_eq_mul_div]
  rwa [hrew] at hdiv_le

/-- Logarithm bound deduced from `choose_le_exp_mul_div_pow`: for `1 ≤ d ≤ n` and `0 < ε`,
$$\log\left(\frac{d}{\varepsilon}\binom{n}{d}\right)
  \le \log\left(\frac{d}{\varepsilon}\right) + d \log\left(\frac{n e}{d}\right).$$ -/
theorem log_div_mul_choose_le {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d ≤ n) {ε : ℝ} (hε : 0 < ε) :
    Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)) ≤
      Real.log ((d : ℝ) / ε) + (d : ℝ) * Real.log ((n : ℝ) * Real.exp 1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hchoose_pos : (0 : ℝ) < (n.choose d : ℝ) := by
    exact_mod_cast Nat.choose_pos hdn
  have hbase_pos : 0 < (n : ℝ) * Real.exp 1 / (d : ℝ) := by positivity
  rw [Real.log_mul (by positivity) hchoose_pos.ne', ← Real.log_pow]
  have hle : (n.choose d : ℝ) ≤ ((n : ℝ) * Real.exp 1 / (d : ℝ)) ^ d := by
    simpa [mul_comm (Real.exp 1) (n : ℝ)] using choose_le_exp_mul_div_pow hd1 hdn
  have hlog_le := Real.log_le_log hchoose_pos hle
  linarith

/-- **Existence of a doubly disjunct row distribution under the unrelaxed binomial-logarithm test
bound.** For `2 ≤ d ≤ n`, `0 < ε < 1`, and
$$t > e d \left(4 + 2 \log\left(\frac{d}{\varepsilon}\binom{n}{d}\right)\right),$$
setting $\Delta = 2 + 2 \log\left(\frac{d}{\varepsilon}\binom{n}{d}\right)$ yields `0 < Δ`,
`(2 + Δ) / t < weightIsolationRatio n d (n / d)`, and a valid doubly disjunct row distribution
`p : (Fin n → Fin 2) → ℝ`. -/
theorem exists_doublyDisjunctRowDistribution_of_gross_bound {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n)
    {t ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht : Real.exp 1 * (d : ℝ) * (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) < t) :
    let Δ : ℝ := 2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))
    0 < Δ ∧
      (2 + Δ) / t < weightIsolationRatio n d (n / d) ∧
      ∃ p : (Fin n → Fin 2) → ℝ, IsDoublyDisjunctRowDistribution n d t Δ p := by
  dsimp only
  let Δ : ℝ := 2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hchoose_ge1 : (1 : ℝ) ≤ (n.choose d : ℝ) := by
    exact_mod_cast Nat.choose_pos hdn
  have harg_gt1 : 1 < ((d : ℝ) / ε) * (n.choose d : ℝ) := by
    have hdiv_gt1 : 1 < (d : ℝ) / ε := by
      rw [lt_div_iff₀ hε0]
      linarith
    nlinarith
  have hlog_pos : 0 < Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)) :=
    Real.log_pos harg_gt1
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; linarith
  have hexp_d_pos : 0 < Real.exp 1 * (d : ℝ) := by positivity
  have ht_pos : 0 < t := lt_trans (by positivity) ht
  have h2Δ : 2 + Δ = 4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)) := by
    dsimp [Δ]; ring
  have hlt_inv : (2 + Δ) / t < 1 / (Real.exp 1 * (d : ℝ)) := by
    rw [div_lt_div_iff₀ ht_pos hexp_d_pos, one_mul, h2Δ]
    linarith
  have hbound : (2 + Δ) / t < weightIsolationRatio n d (n / d) :=
    hlt_inv.trans (one_div_exp_mul_lt_weightIsolationRatio hd2 hdn)
  exact ⟨hΔ_pos, hbound, (lemma_construction hd2 hdn ht_pos hΔ_pos hbound).2⟩

/-- **Existence of a doubly disjunct row distribution under the explicit test-count bound.**
For `2 ≤ d ≤ n`, `0 < ε < 1`, and
$$t > 2 e \left(d^2 \log\left(\frac{n e}{d}\right)
  + d \log\left(\frac{d}{\varepsilon}\right) + 2 d\right),$$
setting $\Delta = 2 + 2 \log\left(\frac{d}{\varepsilon}\binom{n}{d}\right)$ yields `0 < Δ`,
`(2 + Δ) / t < weightIsolationRatio n d (n / d)`, and a valid doubly disjunct row distribution
`p : (Fin n → Fin 2) → ℝ`. -/
theorem exists_doublyDisjunctRowDistribution_of_test_bound {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n)
    {t ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht : 2 * Real.exp 1 *
      ((d : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d : ℝ)) +
        (d : ℝ) * Real.log ((d : ℝ) / ε) + 2 * (d : ℝ)) < t) :
    let Δ : ℝ := 2 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))
    0 < Δ ∧
      (2 + Δ) / t < weightIsolationRatio n d (n / d) ∧
      ∃ p : (Fin n → Fin 2) → ℝ, IsDoublyDisjunctRowDistribution n d t Δ p := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlog := log_div_mul_choose_le (by omega) hdn hε0
  have hinner :
      (d : ℝ) * (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) ≤
        2 * ((d : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d : ℝ)) +
          (d : ℝ) * Real.log ((d : ℝ) / ε) + 2 * (d : ℝ)) := by
    nlinarith
  have hgross :
      Real.exp 1 * (d : ℝ) * (4 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))) ≤
        2 * Real.exp 1 *
          ((d : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d : ℝ)) +
            (d : ℝ) * Real.log ((d : ℝ) / ε) + 2 * (d : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hinner (Real.exp_pos 1).le
    linarith
  exact exists_doublyDisjunctRowDistribution_of_gross_bound hd2 hdn hε0 hε1
    (lt_of_le_of_lt hgross ht)

/-- **Existence of a $(d - 1)$-disjunct row distribution under the single-disjunct test-count
bound.** For `2 ≤ d ≤ n`, `0 < ε < 1`, and
$$t > e \left(2 d^2 \log\left(\frac{n e}{d}\right)
  + 2 d \log\left(\frac{d}{\varepsilon}\right) + 3 d\right),$$
setting $\Delta = 1 + 2 \log\left(\frac{d}{\varepsilon}\binom{n}{d}\right)$ yields `0 < Δ`,
`(1 + Δ) / t < weightIsolationRatio n d (n / d)`, and a valid disjunct row distribution
`p : (Fin n → Fin 2) → ℝ` satisfying `IsDisjunctRowDistribution n d t Δ p`. -/
theorem exists_disjunctRowDistribution_of_test_bound {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ≤ n)
    {t ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht : Real.exp 1 *
      (2 * (d : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d : ℝ)) +
        2 * (d : ℝ) * Real.log ((d : ℝ) / ε) + 3 * (d : ℝ)) < t) :
    let Δ : ℝ := 1 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))
    0 < Δ ∧
      (1 + Δ) / t < weightIsolationRatio n d (n / d) ∧
      ∃ p : (Fin n → Fin 2) → ℝ, IsDisjunctRowDistribution n d t Δ p := by
  dsimp only
  let Δ : ℝ := 1 + 2 * Real.log (((d : ℝ) / ε) * (n.choose d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hchoose_ge1 : (1 : ℝ) ≤ (n.choose d : ℝ) := by
    exact_mod_cast Nat.choose_pos hdn
  have harg_gt1 : 1 < ((d : ℝ) / ε) * (n.choose d : ℝ) := by
    have hdiv_gt1 : 1 < (d : ℝ) / ε := by
      rw [lt_div_iff₀ hε0]
      linarith
    nlinarith
  have hlog_pos : 0 < Real.log (((d : ℝ) / ε) * (n.choose d : ℝ)) :=
    Real.log_pos harg_gt1
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; linarith
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_d_pos : 0 < Real.exp 1 * (d : ℝ) := by positivity
  have hlog := log_div_mul_choose_le (by omega) hdn hε0
  have hinner :
      (d : ℝ) * (1 + Δ) ≤
        2 * (d : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d : ℝ)) +
          2 * (d : ℝ) * Real.log ((d : ℝ) / ε) + 3 * (d : ℝ) := by
    dsimp [Δ]
    nlinarith
  have hgross :
      Real.exp 1 * (d : ℝ) * (1 + Δ) ≤
        Real.exp 1 *
          (2 * (d : ℝ) ^ 2 * Real.log ((n : ℝ) * Real.exp 1 / (d : ℝ)) +
            2 * (d : ℝ) * Real.log ((d : ℝ) / ε) + 3 * (d : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hinner hexp_pos.le
    linarith
  have ht_gross : Real.exp 1 * (d : ℝ) * (1 + Δ) < t := lt_of_le_of_lt hgross ht
  have ht_pos : 0 < t := lt_trans (by positivity) ht_gross
  have hlt_inv : (1 + Δ) / t < 1 / (Real.exp 1 * (d : ℝ)) := by
    rw [div_lt_div_iff₀ ht_pos hexp_d_pos, one_mul]
    linarith
  have hbound : (1 + Δ) / t < weightIsolationRatio n d (n / d) :=
    hlt_inv.trans (one_div_exp_mul_lt_weightIsolationRatio hd2 hdn)
  have hq0 : 0 ≤ (1 + Δ) / t := by positivity
  exact ⟨hΔ_pos, hbound, exists_isValidRowDistribution_of_le hd2 hdn hq0 hbound.le⟩

end Papers.arxiv_2305_05112
