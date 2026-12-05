module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Seth Ireland, "A Bijection Between Strongly Stable and Totally Symmetric Partitions",
arXiv:2302.02505 (v1), https://arxiv.org/abs/2302.02505v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2302_02505.Partitions
public import Papers.arxiv_2302_02505.Bijection

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Worked Ideal and Bijection Examples (Sections 3–5)

Formalization of all concrete monomial-ideal and bijection examples in Sections 3–5 of Seth
Ireland's paper *A Bijection Between Strongly Stable and Totally Symmetric Partitions*
(`arXiv:2302.02505v1`), complementing the partition examples in
`Papers.arxiv_2302_02505.Partitions`.

## Main declarations

- **Examples 3.4 and 3.10 (strongly stable ideal and Borel generators)**:
  - `Papers.arxiv_2302_02505.borelSevenWitnessIdeal`,
    `Papers.arxiv_2302_02505.borelSevenWitnessIdeal_mem`,
    `Papers.arxiv_2302_02505.minimalBorelExponents_borelSevenWitnessIdeal`.
- **Examples 4.3 and 4.4 (complement correspondence on 2D and 3D ideals)**:
  - `Papers.arxiv_2302_02505.ferrersSevenIdeal`,
    `Papers.arxiv_2302_02505.ferrersSevenIdeal_mem`,
    `Papers.arxiv_2302_02505.artinianIdealEquivPartition_ferrersSevenIdeal`.
  - `Papers.arxiv_2302_02505.planeTenIdeal`,
    `Papers.arxiv_2302_02505.planeTenIdeal_mem`,
    `Papers.arxiv_2302_02505.artinianIdealEquivPartition_planeTenIdeal`.
- **Example 5.7 (2D bijection $\Lambda$ and partition correspondence)**:
  - `Papers.arxiv_2302_02505.lambdaMap_borelSevenWitnessIdeal`,
    `Papers.arxiv_2302_02505.artinianIdealEquivPartition_borelSevenWitnessIdeal`,
    `Papers.arxiv_2302_02505.stronglyStablePartitionBoxEquiv_strictFifteenPartition`,
    `Papers.arxiv_2302_02505.orbitCount_selfConjTwentySixPartition`.
- **Example 5.9 (also realizing Examples 2.7 and 2.10 in dimension 3)**:
  - `Papers.arxiv_2302_02505.threeDimFourIdeal`,
    `Papers.arxiv_2302_02505.threeDimFourIdeal_mem`,
    `Papers.arxiv_2302_02505.minimalBorelExponents_threeDimFourIdeal`,
    `Papers.arxiv_2302_02505.lambdaMap_threeDimFourIdeal`,
    `Papers.arxiv_2302_02505.threeDimFourPartition`,
    `Papers.arxiv_2302_02505.stronglyStablePartitionBoxEquiv_threeDimFour`,
    `Papers.arxiv_2302_02505.volume_threeDimFourPartition`,
    `Papers.arxiv_2302_02505.orbitCount_threeDimFourTSPartition`.

## Source correspondence

Corresponds to the worked ideal and bijection examples in `main.tex`
(`arXiv:2302.02505v1`):
- **Examples 3.4 & 3.10 (lines 268–270, 296–301)**: `borelSevenWitnessIdeal`,
  `borelSevenWitnessIdeal_mem`, `minimalBorelExponents_borelSevenWitnessIdeal`.
- **Example 4.3 (lines 388–398)**: `ferrersSevenIdeal`, `ferrersSevenIdeal_mem`,
  `artinianIdealEquivPartition_ferrersSevenIdeal`.
- **Example 4.4 (lines 400–405)**: `planeTenIdeal`, `planeTenIdeal_mem`,
  `artinianIdealEquivPartition_planeTenIdeal`.
- **Example 5.7 (lines 571–577)**: `lambdaMap_borelSevenWitnessIdeal`,
  `artinianIdealEquivPartition_borelSevenWitnessIdeal`,
  `stronglyStablePartitionBoxEquiv_strictFifteenPartition`,
  `orbitCount_selfConjTwentySixPartition`.
- **Example 5.9 (lines 620–635, also realizing Examples 2.7 & 2.10, lines 194–199, 225–230)**:
  `threeDimFourIdeal`, `threeDimFourIdeal_mem`, `minimalBorelExponents_threeDimFourIdeal`,
  `lambdaMap_threeDimFourIdeal`, `threeDimFourPartition`,
  `stronglyStablePartitionBoxEquiv_threeDimFour`, `volume_threeDimFourPartition`,
  `orbitCount_threeDimFourTSPartition`.
-/

public section

namespace Papers.arxiv_2302_02505

/-! ### 1. Worked ideal examples (Examples 3.4, 3.10, 4.3, 4.4, 5.7, and 5.9) -/

section IdealExamples

open PaperLib MvPolynomial PaperLib.MvPolynomial

private lemma mem_span_monomial_image_iff {σ R : Type*} [CommSemiring R] [Nontrivial R]
    {S : Set (σ →₀ ℕ)} {α : σ →₀ ℕ} :
    monomial α (1 : R) ∈ Ideal.span ((fun β : σ →₀ ℕ ↦ monomial β (1 : R)) '' S) ↔
      ∃ β ∈ S, β ≤ α := by
  classical
  rw [mem_ideal_span_monomial_image, support_monomial, ite_eq_right one_ne_zero]
  simp

private lemma fin2_pair_le_iff (a b : ℕ) (α : Fin 2 →₀ ℕ) :
    Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b ≤ α ↔ a ≤ α 0 ∧ b ≤ α 1 := by
  refine ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩, fun ⟨h0, h1⟩ k ↦ ?_⟩
  fin_cases k <;> simpa

/-- **Example 3.4** (`arXiv:2302.02505v1`, Section 3): the strongly stable ideal
`(X 0 ^ 4, X 0 ^ 3 * X 1, X 0 ^ 2 * X 1 ^ 3, X 0 * X 1 ^ 4, X 1 ^ 7)` in `ℚ[X 0, X 1]`,
coinciding with `MvPolynomial.borelGenWitnessIdeal`. -/
noncomputable abbrev borelSevenWitnessIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  MvPolynomial.borelGenWitnessIdeal

private lemma borelSevenWitnessIdeal_eq_span_monomial :
    borelSevenWitnessIdeal =
      Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {Finsupp.single 0 4,
         Finsupp.single 0 3 + Finsupp.single 1 1,
         Finsupp.single 0 2 + Finsupp.single 1 3,
         Finsupp.single 0 1 + Finsupp.single 1 4,
         Finsupp.single 1 7}) := by
  change borelGenWitnessIdeal = _
  rw [borelGenWitnessIdeal_def]
  congr 1
  have h31 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 3 * X 1 =
      monomial (Finsupp.single 0 3 + Finsupp.single 1 1) 1 := by
    rw [X_pow_eq_monomial, X, monomial_mul_monomial, mul_one]
  have h23 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 * X 1 ^ 3 =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 3) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  have h14 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1 ^ 4 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 4) 1 := by
    rw [X, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  rw [h31, h23, h14, X_pow_eq_monomial, X_pow_eq_monomial]
  simp only [Set.image_insert_eq, Set.image_singleton]

private lemma monomial_mem_borelSevenWitnessIdeal_iff {α : Fin 2 →₀ ℕ} :
    monomial α (1 : ℚ) ∈ borelSevenWitnessIdeal ↔
      4 ≤ α 0 ∨ (3 ≤ α 0 ∧ 1 ≤ α 1) ∨ (2 ≤ α 0 ∧ 3 ≤ α 1) ∨
        (1 ≤ α 0 ∧ 4 ≤ α 1) ∨ 7 ≤ α 1 := by
  rw [borelSevenWitnessIdeal_eq_span_monomial, mem_span_monomial_image_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    Finsupp.single_le_iff, fin2_pair_le_iff]

/-- **Example 3.4** (`arXiv:2302.02505v1`, Section 3): `borelSevenWitnessIdeal` belongs to
$\mathcal{B}_2(7)$. -/
theorem borelSevenWitnessIdeal_mem : borelSevenWitnessIdeal ∈ stronglyStableIdealSet ℚ 2 7 := by
  rw [mem_stronglyStableIdealSet_iff, mem_artinianMonomialIdealSet_iff (by decide : 0 < 7)]
  refine ⟨⟨isDescStronglyStable_borelGenWitnessIdeal.isMonomialIdeal, fun j ↦ ?_,
    ⟨1, ?_⟩⟩, isDescStronglyStable_borelGenWitnessIdeal⟩
  · fin_cases j <;> (rw [X_pow_eq_monomial, monomial_mem_borelSevenWitnessIdeal_iff]; simp)
  · rw [mem_minimalMonomialExponents_iff]
    refine ⟨?_, fun β hβ hle ↦ ?_⟩
    · dsimp only
      rw [mem_monomialUpperSet_iff, monomial_mem_borelSevenWitnessIdeal_iff]
      simp
    · dsimp only at hβ
      rw [mem_monomialUpperSet_iff, monomial_mem_borelSevenWitnessIdeal_iff] at hβ
      have h0 : β 0 = 0 := Nat.eq_zero_of_le_zero (by simpa using hle 0)
      have h1 : 7 ≤ β 1 := by omega
      intro k
      fin_cases k
      · simp
      · simpa using h1

/-- **Example 3.10** (`arXiv:2302.02505v1`, Section 3): the minimal Borel exponents of
`borelSevenWitnessIdeal` are `{(3, 1), (1, 4), (0, 7)}`. -/
theorem minimalBorelExponents_borelSevenWitnessIdeal :
    minimalBorelExponents borelSevenWitnessIdeal =
      {Finsupp.single (0 : Fin 2) 3 + Finsupp.single (1 : Fin 2) 1,
       Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 4,
       Finsupp.single (1 : Fin 2) 7} :=
  minimalBorelExponents_borelGenWitnessIdeal

/-- **Example 4.3** (`arXiv:2302.02505v1`, Section 4): the ideal
`(X 0 ^ 4, X 0 ^ 2 * X 1, X 0 * X 1 ^ 2, X 1 ^ 3)` in `ℚ[X 0, X 1]` corresponding to
`ferrersSevenPartition`. -/
noncomputable def ferrersSevenIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span ({X (0 : Fin 2) ^ 4, X 0 ^ 2 * X 1, X 0 * X 1 ^ 2, X 1 ^ 3} :
    Set (MvPolynomial (Fin 2) ℚ))

private lemma ferrersSevenIdeal_eq_span_monomial :
    ferrersSevenIdeal =
      Ideal.span ((fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {Finsupp.single 0 4,
         Finsupp.single 0 2 + Finsupp.single 1 1,
         Finsupp.single 0 1 + Finsupp.single 1 2,
         Finsupp.single 1 3}) := by
  rw [ferrersSevenIdeal]
  congr 1
  have h21 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 * X 1 =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 := by
    rw [X_pow_eq_monomial, X, monomial_mul_monomial, mul_one]
  have h12 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1 ^ 2 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
    rw [X, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  rw [h21, h12, X_pow_eq_monomial, X_pow_eq_monomial]
  simp only [Set.image_insert_eq, Set.image_singleton]

private lemma monomial_mem_ferrersSevenIdeal_iff {α : Fin 2 →₀ ℕ} :
    monomial α (1 : ℚ) ∈ ferrersSevenIdeal ↔
      4 ≤ α 0 ∨ (2 ≤ α 0 ∧ 1 ≤ α 1) ∨ (1 ≤ α 0 ∧ 2 ≤ α 1) ∨ 3 ≤ α 1 := by
  rw [ferrersSevenIdeal_eq_span_monomial, mem_span_monomial_image_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    Finsupp.single_le_iff, fin2_pair_le_iff]

/-- **Example 4.3** (`arXiv:2302.02505v1`, Section 4): `ferrersSevenIdeal` belongs to
$\mathcal{A}_2(4)$. -/
theorem ferrersSevenIdeal_mem : ferrersSevenIdeal ∈ artinianMonomialIdealSet ℚ 2 4 := by
  rw [mem_artinianMonomialIdealSet_iff (by decide : 0 < 4)]
  refine ⟨ferrersSevenIdeal_eq_span_monomial ▸ isMonomialIdeal_span_monomial_image _,
    fun j ↦ ?_, ⟨0, ?_⟩⟩
  · fin_cases j <;> (rw [X_pow_eq_monomial, monomial_mem_ferrersSevenIdeal_iff]; simp)
  · rw [mem_minimalMonomialExponents_iff]
    refine ⟨?_, fun β hβ hle ↦ ?_⟩
    · dsimp only
      rw [mem_monomialUpperSet_iff, monomial_mem_ferrersSevenIdeal_iff]
      simp
    · dsimp only at hβ
      rw [mem_monomialUpperSet_iff, monomial_mem_ferrersSevenIdeal_iff] at hβ
      have h1 : β 1 = 0 := Nat.eq_zero_of_le_zero (by simpa using hle 1)
      have h0 : 4 ≤ β 0 := by omega
      intro k
      fin_cases k
      · simpa using h0
      · simp

/-- **Example 4.3** (`arXiv:2302.02505v1`, Section 4): under `artinianIdealEquivPartition`,
`ferrersSevenIdeal` maps to `ferrersSevenPartition`. -/
theorem artinianIdealEquivPartition_ferrersSevenIdeal :
    (artinianIdealEquivPartition ℚ (by decide : 0 < 4)
        ⟨ferrersSevenIdeal, ferrersSevenIdeal_mem⟩).1 =
      ferrersSevenPartition := by
  ext α
  rw [MultidimYoungDiagram.mem_cells, MultidimYoungDiagram.mem_cells,
    artinianIdealEquivPartition_apply, mem_idealToPartition_iff,
    monomial_mem_ferrersSevenIdeal_iff, mem_ferrersSevenPartition_iff]
  have hsymm : ∀ k : Fin 2, Finsupp.equivFunOnFinite.symm α k = α k := fun _ ↦ rfl
  simp only [hsymm, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hnot
    have hα : α = ![α 0, α 1] := funext fun k ↦ by fin_cases k <;> rfl
    rw [hα]
    have h0 : α 0 < 4 := by omega
    have h1 : α 1 < 3 := by omega
    interval_cases h0' : α 0 <;> interval_cases h1' : α 1 <;> simp_all
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- **Example 4.4** (`arXiv:2302.02505v1`, Section 4): the ideal
`(X 0 ^ 3, X 0 ^ 2 * X 1, X 1 ^ 3, X 0 ^ 2 * X 2, X 0 * X 1 * X 2, X 1 ^ 2 * X 2, X 2 ^ 2)` in
`ℚ[X 0, X 1, X 2]` corresponding to `planeTenRepairedPartition`. -/
noncomputable def planeTenIdeal : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span ({X (0 : Fin 3) ^ 3, X 0 ^ 2 * X 1, X 1 ^ 3, X 0 ^ 2 * X 2,
    X 0 * X 1 * X 2, X 1 ^ 2 * X 2, X 2 ^ 2} : Set (MvPolynomial (Fin 3) ℚ))

private lemma fin3_pair_le_iff {i j : Fin 3} (hij : i ≠ j) (a b : ℕ) (α : Fin 3 →₀ ℕ) :
    Finsupp.single i a + Finsupp.single j b ≤ α ↔ a ≤ α i ∧ b ≤ α j := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ k ↦ ?_⟩
  · simpa [Finsupp.single_eq_of_ne hij] using h i
  · simpa [Finsupp.single_eq_of_ne hij.symm] using h j
  · by_cases hki : k = i
    · subst hki; simpa [Finsupp.single_eq_of_ne hij] using ha
    · by_cases hkj : k = j
      · subst hkj; simpa [Finsupp.single_eq_of_ne hij.symm] using hb
      · simp [Finsupp.single_eq_of_ne hki, Finsupp.single_eq_of_ne hkj]

private lemma fin3_111_le_iff (α : Fin 3 →₀ ℕ) :
    Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 + Finsupp.single 2 1 ≤ α ↔
      1 ≤ α 0 ∧ 1 ≤ α 1 ∧ 1 ≤ α 2 := by
  refine ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩,
    fun ⟨h0, h1, h2⟩ k ↦ ?_⟩
  fin_cases k <;> simpa

private lemma planeTenIdeal_eq_span_monomial :
    planeTenIdeal =
      Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {Finsupp.single 0 3,
         Finsupp.single 0 2 + Finsupp.single 1 1,
         Finsupp.single 1 3,
         Finsupp.single 0 2 + Finsupp.single 2 1,
         Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1,
         Finsupp.single 1 2 + Finsupp.single 2 1,
         Finsupp.single 2 2}) := by
  rw [planeTenIdeal]
  congr 1
  have h210 : (X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ 2 * X 1 =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 := by
    rw [X_pow_eq_monomial, X, monomial_mul_monomial, mul_one]
  have h201 : (X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ 2 * X 2 =
      monomial (Finsupp.single 0 2 + Finsupp.single 2 1) 1 := by
    rw [X_pow_eq_monomial, X, monomial_mul_monomial, mul_one]
  have h111 : (X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) * X 1 * X 2 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
    rw [X, X, X, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one]
  have h021 : (X (1 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ 2 * X 2 =
      monomial (Finsupp.single 1 2 + Finsupp.single 2 1) 1 := by
    rw [X_pow_eq_monomial, X, monomial_mul_monomial, mul_one]
  rw [h210, h201, h111, h021, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial]
  simp only [Set.image_insert_eq, Set.image_singleton]

private lemma monomial_mem_planeTenIdeal_iff {α : Fin 3 →₀ ℕ} :
    monomial α (1 : ℚ) ∈ planeTenIdeal ↔
      3 ≤ α 0 ∨ (2 ≤ α 0 ∧ 1 ≤ α 1) ∨ 3 ≤ α 1 ∨ (2 ≤ α 0 ∧ 1 ≤ α 2) ∨
        (1 ≤ α 0 ∧ 1 ≤ α 1 ∧ 1 ≤ α 2) ∨ (2 ≤ α 1 ∧ 1 ≤ α 2) ∨ 2 ≤ α 2 := by
  rw [planeTenIdeal_eq_span_monomial, mem_span_monomial_image_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    Finsupp.single_le_iff, fin3_111_le_iff,
    fin3_pair_le_iff (by decide : (0 : Fin 3) ≠ 1),
    fin3_pair_le_iff (by decide : (1 : Fin 3) ≠ 2),
    fin3_pair_le_iff (by decide : (0 : Fin 3) ≠ 2)]

/-- **Example 4.4** (`arXiv:2302.02505v1`, Section 4): `planeTenIdeal` belongs to
$\mathcal{A}_3(3)$. -/
theorem planeTenIdeal_mem : planeTenIdeal ∈ artinianMonomialIdealSet ℚ 3 3 := by
  rw [mem_artinianMonomialIdealSet_iff (by decide : 0 < 3)]
  refine ⟨planeTenIdeal_eq_span_monomial ▸ isMonomialIdeal_span_monomial_image _,
    fun j ↦ ?_, ⟨0, ?_⟩⟩
  · fin_cases j <;> (rw [X_pow_eq_monomial, monomial_mem_planeTenIdeal_iff]; simp)
  · rw [mem_minimalMonomialExponents_iff]
    refine ⟨?_, fun β hβ hle ↦ ?_⟩
    · dsimp only
      rw [mem_monomialUpperSet_iff, monomial_mem_planeTenIdeal_iff]
      simp
    · dsimp only at hβ
      rw [mem_monomialUpperSet_iff, monomial_mem_planeTenIdeal_iff] at hβ
      have h1 : β 1 = 0 := Nat.eq_zero_of_le_zero (by simpa using hle 1)
      have h2 : β 2 = 0 := Nat.eq_zero_of_le_zero (by simpa using hle 2)
      have h0 : 3 ≤ β 0 := by omega
      intro k
      fin_cases k
      · simpa using h0
      · simp
      · simp

/-- **Example 4.4** (`arXiv:2302.02505v1`, Section 4): under `artinianIdealEquivPartition`,
`planeTenIdeal` maps to `planeTenRepairedPartition`. -/
theorem artinianIdealEquivPartition_planeTenIdeal :
    (artinianIdealEquivPartition ℚ (by decide : 0 < 3)
        ⟨planeTenIdeal, planeTenIdeal_mem⟩).1 =
      planeTenRepairedPartition := by
  ext α
  rw [MultidimYoungDiagram.mem_cells, MultidimYoungDiagram.mem_cells,
    artinianIdealEquivPartition_apply, mem_idealToPartition_iff,
    monomial_mem_planeTenIdeal_iff, mem_planeTenRepairedPartition_iff,
    planeTenLiteralCells_def]
  have hsymm : ∀ k : Fin 3, Finsupp.equivFunOnFinite.symm α k = α k := fun _ ↦ rfl
  simp only [hsymm, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hnot
    have hα : α = ![α 0, α 1, α 2] := funext fun k ↦ by fin_cases k <;> rfl
    rw [hα]
    have h0 : α 0 < 3 := by omega
    have h1 : α 1 < 3 := by omega
    have h2 : α 2 < 2 := by omega
    interval_cases h0' : α 0 <;> interval_cases h1' : α 1 <;> interval_cases h2' : α 2 <;>
      simp_all
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- **Example 5.7** (`arXiv:2302.02505v1`, Section 5): evaluation of `lambdaMap` on
`borelSevenWitnessIdeal`, giving `Λ(borelSevenWitnessIdeal) = {(3, 4), (1, 5), (0, 7)}`. -/
theorem lambdaMap_borelSevenWitnessIdeal :
    (lambdaMap (by decide : 0 < 2) (by decide : 0 < 7)
        ⟨borelSevenWitnessIdeal, borelSevenWitnessIdeal_mem⟩).1 =
      {Finsupp.single (0 : Fin 2) 3 + Finsupp.single 1 4,
       Finsupp.single 0 1 + Finsupp.single 1 5,
       Finsupp.single 1 7} := by
  rw [← Finset.coe_inj, coe_set_lambdaMap, minimalBorelExponents_borelSevenWitnessIdeal]
  simp only [Set.image_insert_eq, Set.image_singleton, Finset.coe_insert, Finset.coe_singleton]
  have h1 : prefixSum (Finsupp.single (0 : Fin 2) 3 + Finsupp.single 1 1) =
      Finsupp.single 0 3 + Finsupp.single 1 4 := by
    ext k; rw [prefixSum_add, Finsupp.add_apply, prefixSum_single, prefixSum_single]
    fin_cases k <;> simp
  have h2 : prefixSum (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 4) =
      Finsupp.single 0 1 + Finsupp.single 1 5 := by
    ext k; rw [prefixSum_add, Finsupp.add_apply, prefixSum_single, prefixSum_single]
    fin_cases k <;> simp
  have h3 : prefixSum (Finsupp.single (1 : Fin 2) 7) = Finsupp.single 1 7 :=
    prefixSum_single_last (by decide : 0 < 2) 7
  rw [h1, h2, h3]

/-- **Example 5.7** (`arXiv:2302.02505v1`, Section 5): under `artinianIdealEquivPartition`,
`borelSevenWitnessIdeal` corresponds to `strictFifteenPartition`. -/
theorem artinianIdealEquivPartition_borelSevenWitnessIdeal :
    (artinianIdealEquivPartition ℚ (by decide : 0 < 7)
        ⟨borelSevenWitnessIdeal, borelSevenWitnessIdeal_mem.1⟩).1 =
      strictFifteenPartition := by
  ext α
  rw [MultidimYoungDiagram.mem_cells, MultidimYoungDiagram.mem_cells,
    artinianIdealEquivPartition_apply, mem_idealToPartition_iff,
    monomial_mem_borelSevenWitnessIdeal_iff, mem_strictFifteenPartition_iff]
  have hsymm : ∀ k : Fin 2, Finsupp.equivFunOnFinite.symm α k = α k := fun _ ↦ rfl
  simp only [hsymm]
  omega

/-- **Example 5.9** (`arXiv:2302.02505v1`, Section 5; also realizing **Example 2.7**): the
strongly stable Artinian ideal
`(X 0 ^ 2, X 0 * X 1 ^ 2, X 1 ^ 3, X 0 * X 1 * X 2, X 1 ^ 2 * X 2, X 0 * X 2 ^ 2, X 1 * X 2 ^ 3,
X 2 ^ 4)` in `ℚ[X 0, X 1, X 2]`. -/
noncomputable def threeDimFourIdeal : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span ({X (0 : Fin 3) ^ 2, X 0 * X 1 ^ 2, X 1 ^ 3, X 0 * X 1 * X 2,
    X 1 ^ 2 * X 2, X 0 * X 2 ^ 2, X 1 * X 2 ^ 3, X 2 ^ 4} : Set (MvPolynomial (Fin 3) ℚ))

private lemma threeDimFourIdeal_eq_span_monomial :
    threeDimFourIdeal =
      Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {Finsupp.single 0 2,
         Finsupp.single 0 1 + Finsupp.single 1 2,
         Finsupp.single 1 3,
         Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1,
         Finsupp.single 1 2 + Finsupp.single 2 1,
         Finsupp.single 0 1 + Finsupp.single 2 2,
         Finsupp.single 1 1 + Finsupp.single 2 3,
         Finsupp.single 2 4}) := by
  rw [threeDimFourIdeal]
  congr 1
  have h120 : (X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) * X 1 ^ 2 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
    rw [X, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  have h111 : (X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) * X 1 * X 2 =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
    rw [X, X, X, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one]
  have h021 : (X (1 : Fin 3) : MvPolynomial (Fin 3) ℚ) ^ 2 * X 2 =
      monomial (Finsupp.single 1 2 + Finsupp.single 2 1) 1 := by
    rw [X_pow_eq_monomial, X, monomial_mul_monomial, mul_one]
  have h102 : (X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) * X 2 ^ 2 =
      monomial (Finsupp.single 0 1 + Finsupp.single 2 2) 1 := by
    rw [X, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  have h013 : (X (1 : Fin 3) : MvPolynomial (Fin 3) ℚ) * X 2 ^ 3 =
      monomial (Finsupp.single 1 1 + Finsupp.single 2 3) 1 := by
    rw [X, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  rw [h120, h111, h021, h102, h013, X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial]
  simp only [Set.image_insert_eq, Set.image_singleton]

private lemma monomial_mem_threeDimFourIdeal_iff {α : Fin 3 →₀ ℕ} :
    monomial α (1 : ℚ) ∈ threeDimFourIdeal ↔
      2 ≤ α 0 ∨ (1 ≤ α 0 ∧ 2 ≤ α 1) ∨ 3 ≤ α 1 ∨ (1 ≤ α 0 ∧ 1 ≤ α 1 ∧ 1 ≤ α 2) ∨
        (2 ≤ α 1 ∧ 1 ≤ α 2) ∨ (1 ≤ α 0 ∧ 2 ≤ α 2) ∨ (1 ≤ α 1 ∧ 3 ≤ α 2) ∨ 4 ≤ α 2 := by
  rw [threeDimFourIdeal_eq_span_monomial, mem_span_monomial_image_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    Finsupp.single_le_iff, fin3_111_le_iff,
    fin3_pair_le_iff (by decide : (0 : Fin 3) ≠ 1),
    fin3_pair_le_iff (by decide : (1 : Fin 3) ≠ 2),
    fin3_pair_le_iff (by decide : (0 : Fin 3) ≠ 2)]

private lemma fin3_lt_cases {i j : Fin 3} (hij : i < j) :
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by
  fin_cases i <;> fin_cases j <;> simp_all

/-- **Example 5.9** (`arXiv:2302.02505v1`, Section 5): `threeDimFourIdeal` belongs to
$\mathcal{B}_3(4)$. -/
theorem threeDimFourIdeal_mem : threeDimFourIdeal ∈ stronglyStableIdealSet ℚ 3 4 := by
  have hM : IsMonomialIdeal threeDimFourIdeal :=
    threeDimFourIdeal_eq_span_monomial ▸ isMonomialIdeal_span_monomial_image _
  have hArt : threeDimFourIdeal ∈ artinianMonomialIdealSet ℚ 3 4 := by
    rw [mem_artinianMonomialIdealSet_iff (by decide : 0 < 4)]
    refine ⟨hM, fun j ↦ ?_, ⟨2, mem_minimalMonomialExponents_iff.mpr ⟨?_, fun β hβ hle ↦ ?_⟩⟩⟩
    · fin_cases j <;> (rw [X_pow_eq_monomial, monomial_mem_threeDimFourIdeal_iff]; simp)
    · dsimp only
      rw [mem_monomialUpperSet_iff, monomial_mem_threeDimFourIdeal_iff]
      simp
    · dsimp only at hβ
      rw [mem_monomialUpperSet_iff, monomial_mem_threeDimFourIdeal_iff] at hβ
      have h0 : β 0 = 0 := Nat.eq_zero_of_le_zero (by simpa using hle 0)
      have h1 : β 1 = 0 := Nat.eq_zero_of_le_zero (by simpa using hle 1)
      have h2 : 4 ≤ β 2 := by omega
      intro k
      fin_cases k
      · simp
      · simp
      · simpa using h2
  have hss : IsDescStronglyStable threeDimFourIdeal := by
    refine ⟨hM, fun α i j hij hαj hmem ↦ ?_⟩
    rw [monomial_mem_threeDimFourIdeal_iff] at hmem ⊢
    rcases fin3_lt_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, Nat.sub_zero] <;>
      omega
  exact ⟨hArt, hss⟩

private lemma monomial_mem_borelClosure_of_borelMove {d : ℕ} {R : Type*} [CommSemiring R]
    {B : Set (Fin d →₀ ℕ)} {α β : Fin d →₀ ℕ} (hα : α ∈ B) (hdeg : α.degree = β.degree)
    (hle : prefixSum α ≤ prefixSum β) :
    monomial β (1 : R) ∈ borelClosure R B :=
  (borelMove_iff_degree_eq_and_prefixSum_le.mpr ⟨hdeg, hle⟩).monomial_mem
    (isDescStronglyStable_borelClosure R B) (monomial_mem_borelClosure_of_mem hα)

/-- **Example 5.9** (`arXiv:2302.02505v1`, Section 5): exact minimal Borel exponents of
`threeDimFourIdeal`, `{(2, 0, 0), (1, 0, 2), (0, 2, 1), (0, 0, 4)}`. -/
theorem minimalBorelExponents_threeDimFourIdeal :
    minimalBorelExponents threeDimFourIdeal =
      {Finsupp.single (0 : Fin 3) 2,
       Finsupp.single 0 1 + Finsupp.single 2 2,
       Finsupp.single 1 2 + Finsupp.single 2 1,
       Finsupp.single 2 4} := by
  let B : Set (Fin 3 →₀ ℕ) :=
    {Finsupp.single (0 : Fin 3) 2,
     Finsupp.single 0 1 + Finsupp.single 2 2,
     Finsupp.single 1 2 + Finsupp.single 2 1,
     Finsupp.single 2 4}
  have hcl : borelClosure ℚ B = threeDimFourIdeal := by
    refine le_antisymm ?_ ?_
    · refine (borelClosure_le_iff threeDimFourIdeal_mem.2).mpr fun α hα ↦ ?_
      rw [← mem_monomialUpperSet_iff, mem_monomialUpperSet_iff,
        monomial_mem_threeDimFourIdeal_iff]
      rcases hα with rfl | rfl | rfl | rfl <;> simp
    · rw [threeDimFourIdeal_eq_span_monomial, Ideal.span_le]
      rintro _ ⟨α, hα, rfl⟩
      rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact monomial_mem_borelClosure_of_mem (Or.inl rfl)
      · exact monomial_mem_borelClosure_of_borelMove (Or.inr (Or.inl rfl))
          (by simp only [map_add, Finsupp.degree_single]) fun k ↦ by
            simp only [prefixSum_add, Finsupp.add_apply, prefixSum_single]
            fin_cases k <;> simp
      · exact monomial_mem_borelClosure_of_borelMove (Or.inr (Or.inr (Or.inl rfl)))
          (by simp only [map_add, Finsupp.degree_single]) fun k ↦ by
            simp only [prefixSum_add, Finsupp.add_apply, prefixSum_single]
            fin_cases k <;> simp
      · exact monomial_mem_borelClosure_of_borelMove (Or.inr (Or.inl rfl))
          (by simp only [map_add, Finsupp.degree_single]) fun k ↦ by
            simp only [prefixSum_add, Finsupp.add_apply, prefixSum_single]
            fin_cases k <;> simp
      · exact monomial_mem_borelClosure_of_mem (Or.inr (Or.inr (Or.inl rfl)))
      · exact monomial_mem_borelClosure_of_mem (Or.inr (Or.inl rfl))
      · exact monomial_mem_borelClosure_of_borelMove (Or.inr (Or.inr (Or.inr rfl)))
          (by simp only [map_add, Finsupp.degree_single]) fun k ↦ by
            simp only [prefixSum_add, Finsupp.add_apply, prefixSum_single]
            fin_cases k <;> simp
      · exact monomial_mem_borelClosure_of_mem (Or.inr (Or.inr (Or.inr rfl)))
  refine Set.Subset.antisymm
    (threeDimFourIdeal_mem.2.minimalBorelExponents_subset_of_borelClosure_eq hcl) fun α hα ↦ ?_
  have hαU : α ∈ monomialUpperSet threeDimFourIdeal := by
    rw [mem_monomialUpperSet_iff, monomial_mem_threeDimFourIdeal_iff]
    rcases hα with rfl | rfl | rfl | rfl <;> simp
  refine (threeDimFourIdeal_mem.2.mem_minimalBorelExponents_iff hαU).mpr fun q hq0 ↦ ?_
  rcases hα with rfl | rfl | rfl | rfl
  · fin_cases q
    · refine ⟨?_, fun _ ↦ ?_⟩ <;>
        (rw [mem_monomialUpperSet_iff, monomial_mem_threeDimFourIdeal_iff]; simp)
    · simp at hq0
    · simp at hq0
  · fin_cases q
    · refine ⟨?_, fun _ ↦ ?_⟩ <;>
        (rw [mem_monomialUpperSet_iff, monomial_mem_threeDimFourIdeal_iff]; simp)
    · simp at hq0
    · refine ⟨?_, fun hlt ↦ absurd hlt (by decide)⟩
      rw [mem_monomialUpperSet_iff, monomial_mem_threeDimFourIdeal_iff]
      simp
  · fin_cases q
    · simp at hq0
    · refine ⟨?_, fun _ ↦ ?_⟩ <;>
        (rw [mem_monomialUpperSet_iff, monomial_mem_threeDimFourIdeal_iff]; simp)
    · refine ⟨?_, fun hlt ↦ absurd hlt (by decide)⟩
      rw [mem_monomialUpperSet_iff, monomial_mem_threeDimFourIdeal_iff]
      simp
  · fin_cases q
    · simp at hq0
    · simp at hq0
    · refine ⟨?_, fun hlt ↦ absurd hlt (by decide)⟩
      rw [mem_monomialUpperSet_iff, monomial_mem_threeDimFourIdeal_iff]
      simp

/-- **Example 5.9** (`arXiv:2302.02505v1`, Section 5): evaluation of `lambdaMap` on
`threeDimFourIdeal`, giving `Λ(threeDimFourIdeal) = {(2, 2, 2), (1, 1, 3), (0, 2, 3), (0, 0, 4)}`.
-/
theorem lambdaMap_threeDimFourIdeal :
    (lambdaMap (by decide : 0 < 3) (by decide : 0 < 4)
        ⟨threeDimFourIdeal, threeDimFourIdeal_mem⟩).1 =
      {Finsupp.single (0 : Fin 3) 2 + Finsupp.single 1 2 + Finsupp.single 2 2,
       Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 3,
       Finsupp.single 1 2 + Finsupp.single 2 3,
       Finsupp.single 2 4} := by
  rw [← Finset.coe_inj, coe_set_lambdaMap, minimalBorelExponents_threeDimFourIdeal]
  simp only [Set.image_insert_eq, Set.image_singleton, Finset.coe_insert, Finset.coe_singleton]
  have h1 : prefixSum (Finsupp.single (0 : Fin 3) 2) =
      Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 2 := by
    ext k; rw [prefixSum_single]
    fin_cases k <;> simp
  have h2 : prefixSum (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 2) =
      Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 3 := by
    ext k; rw [prefixSum_add, Finsupp.add_apply, prefixSum_single, prefixSum_single]
    fin_cases k <;> simp
  have h3 : prefixSum (Finsupp.single (1 : Fin 3) 2 + Finsupp.single 2 1) =
      Finsupp.single 1 2 + Finsupp.single 2 3 := by
    ext k; rw [prefixSum_add, Finsupp.add_apply, prefixSum_single, prefixSum_single]
    fin_cases k <;> simp
  have h4 : prefixSum (Finsupp.single (2 : Fin 3) 4) = Finsupp.single 2 4 :=
    prefixSum_single_last (by decide : 0 < 3) 4
  rw [h1, h2, h3, h4]

end IdealExamples

/-! ### 2. Worked partition-bijection examples (Examples 5.7 and 5.9 / 2.7 / 2.10) -/

section PartitionExamples

open PaperLib MultidimYoungDiagram

private lemma prefixSum_prefixDiff_fun_of_monotone {d : ℕ} {γ : Fin d → ℕ} (hγ : Monotone γ) :
    (MvPolynomial.prefixSum (MvPolynomial.prefixDiff
      (Finsupp.equivFunOnFinite.symm γ)) : Fin d → ℕ) = γ := by
  have h := MvPolynomial.prefixSum_prefixDiff_of_monotone
    (β := Finsupp.equivFunOnFinite.symm γ) hγ
  exact funext fun k ↦ DFunLike.congr_fun h k

private lemma mem_iff_sort_of_isTotallySymmetric {d : ℕ} {D : MultidimYoungDiagram d}
    (hD : D.IsTotallySymmetric) (β : Fin d → ℕ) :
    β ∈ D ↔ (β ∘ ⇑(Tuple.sort β)) ∈ D := by
  have hts := isTotallySymmetric_iff.mp hD
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · simpa [Function.comp] using hts (Tuple.sort β)⁻¹ β hmem
  · have hid : (β ∘ ⇑(Tuple.sort β)) ∘ ⇑(Tuple.sort β)⁻¹ = β := funext fun k ↦ by simp
    exact hid ▸ hts (Tuple.sort β) (β ∘ ⇑(Tuple.sort β)) hmem

/-- **Example 5.7** (`arXiv:2302.02505v1`, Section 5): under `stronglyStablePartitionBoxEquiv`,
`strictFifteenPartition` maps to `selfConjTwentySixPartition`. -/
theorem stronglyStablePartitionBoxEquiv_strictFifteenPartition :
    stronglyStablePartitionBoxEquiv (by decide : 0 < 2)
        ⟨strictFifteenPartition, strictFifteenPartition_mem⟩ =
      ⟨selfConjTwentySixPartition, selfConjTwentySixPartition_mem⟩ := by
  refine Subtype.ext (MultidimYoungDiagram.ext (Finset.ext fun β ↦ ?_))
  rw [mem_cells, mem_cells]
  let Q := stronglyStablePartitionBoxEquiv (by decide : 0 < 2)
    ⟨strictFifteenPartition, strictFifteenPartition_mem⟩
  rw [mem_iff_sort_of_isTotallySymmetric Q.2.2 β,
    mem_iff_sort_of_isTotallySymmetric selfConjTwentySixPartition_mem.2 β]
  let γ : Fin 2 → ℕ := β ∘ ⇑(Tuple.sort β)
  have hγ_mono : Monotone γ := Tuple.monotone_sort β
  have h01 : γ 0 ≤ γ 1 := hγ_mono (by decide : (0 : Fin 2) ≤ 1)
  let α : Fin 2 →₀ ℕ := MvPolynomial.prefixDiff (Finsupp.equivFunOnFinite.symm γ)
  have hps : (MvPolynomial.prefixSum α : Fin 2 → ℕ) = γ :=
    prefixSum_prefixDiff_fun_of_monotone hγ_mono
  change γ ∈ Q.1 ↔ γ ∈ selfConjTwentySixPartition
  rw [← hps, mem_stronglyStablePartitionBoxEquiv_prefixSum_iff (by decide : 0 < 2)
    (by decide : 0 < 7), hps, mem_strictFifteenPartition_iff,
    mem_selfConjTwentySixPartition_iff]
  have hα0 : (α : Fin 2 → ℕ) 0 = γ 0 := by simp [α, MvPolynomial.prefixDiff_apply]
  have hα1 : (α : Fin 2 → ℕ) 1 = γ 1 - γ 0 := by simp [α, MvPolynomial.prefixDiff_apply]
  rw [hα0, hα1]
  omega

/-- **Example 5.7** (`arXiv:2302.02505v1`, Section 5): the $S_2$-orbit count of
`selfConjTwentySixPartition` equals `15` (the volume of `strictFifteenPartition`). -/
theorem orbitCount_selfConjTwentySixPartition :
    selfConjTwentySixPartition.orbitCount = 15 := by
  have heq := congrArg (fun P : TotallySymmetricPartitionBox 2 7 ↦ P.1)
    stronglyStablePartitionBoxEquiv_strictFifteenPartition
  dsimp only at heq
  rw [← heq, orbitCount_stronglyStablePartitionBoxEquiv, volume_strictFifteenPartition]

/-- **Example 5.9** (`arXiv:2302.02505v1`, Section 5; also realizing **Example 2.7**): the
strongly stable partition `φ(threeDimFourIdeal)` in `StronglyStablePartitionBox 3 4`. -/
noncomputable def threeDimFourPartition : StronglyStablePartitionBox 3 4 :=
  stronglyStableIdealEquivPartition ℚ (by decide : 0 < 4)
    ⟨threeDimFourIdeal, threeDimFourIdeal_mem⟩

/-- **Example 5.9** (`arXiv:2302.02505v1`, Section 5; also realizing **Example 2.10**): under
`stronglyStablePartitionBoxEquiv`, `threeDimFourPartition` maps to
`φ(Ω(Λ(threeDimFourIdeal)))` in `TotallySymmetricPartitionBox 3 4`. -/
theorem stronglyStablePartitionBoxEquiv_threeDimFour :
    stronglyStablePartitionBoxEquiv (by decide : 0 < 3) threeDimFourPartition =
      symmetricIdealEquivPartition ℚ (by decide : 0 < 4)
        (omegaMap ℚ (by decide : 0 < 3) (by decide : 0 < 4)
          (lambdaMap (by decide : 0 < 3) (by decide : 0 < 4)
            ⟨threeDimFourIdeal, threeDimFourIdeal_mem⟩)) := by
  rw [stronglyStablePartitionBoxEquiv_of_pos (by decide : 0 < 3) (by decide : 0 < 4),
    stronglyStablePartitionBoxEquivPos_def]
  dsimp only [Equiv.trans_apply, threeDimFourPartition]
  rw [Equiv.symm_apply_apply, stronglyStableIdealEquivSymmetricIdeal_apply]

/-- **Example 5.9** (`arXiv:2302.02505v1`, Section 5; also realizing **Example 2.7**): the volume
of `threeDimFourPartition` is `11`. -/
theorem volume_threeDimFourPartition : threeDimFourPartition.1.volume = 11 := by
  classical
  let S : Finset (Fin 3 → ℕ) :=
    {![0, 0, 0], ![0, 0, 1], ![0, 0, 2], ![0, 0, 3],
     ![0, 1, 0], ![0, 1, 1], ![0, 1, 2],
     ![0, 2, 0],
     ![1, 0, 0], ![1, 0, 1], ![1, 1, 0]}
  have hS_iff : ∀ α : Fin 3 → ℕ, α ∈ S ↔
      (α 0 = 0 ∧ α 1 = 0 ∧ α 2 < 4) ∨ (α 0 = 0 ∧ α 1 = 1 ∧ α 2 < 3) ∨
        (α 0 = 0 ∧ α 1 = 2 ∧ α 2 = 0) ∨ (α 0 = 1 ∧ α 1 = 0 ∧ α 2 < 2) ∨
        (α 0 = 1 ∧ α 1 = 1 ∧ α 2 = 0) := fun α ↦ by
    have hα : α = ![α 0, α 1, α 2] := funext fun k ↦ by fin_cases k <;> rfl
    constructor
    · intro hmem
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    · intro hcond
      rw [hα]
      rcases hcond with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · rw [h0, h1]; interval_cases α 2 <;> decide
      · rw [h0, h1]; interval_cases α 2 <;> decide
      · rw [h0, h1, h2]; decide
      · rw [h0, h1]; interval_cases α 2 <;> decide
      · rw [h0, h1, h2]; decide
  have hcells : threeDimFourPartition.1.cells = S := by
    ext α
    rw [mem_cells]
    dsimp only [threeDimFourPartition]
    rw [stronglyStableIdealEquivPartition_coe_apply, mem_idealToPartition_iff,
      monomial_mem_threeDimFourIdeal_iff, hS_iff]
    have hsymm : ∀ k : Fin 3, Finsupp.equivFunOnFinite.symm α k = α k := fun _ ↦ rfl
    simp only [hsymm]
    omega
  rw [volume_def, hcells]
  decide

/-- **Example 5.9** (`arXiv:2302.02505v1`, Section 5; also realizing **Example 2.10**): the
$S_3$-orbit count of `stronglyStablePartitionBoxEquiv (by decide : 0 < 3) threeDimFourPartition`
equals the volume `11` of `threeDimFourPartition`. -/
theorem orbitCount_threeDimFourTSPartition :
    (stronglyStablePartitionBoxEquiv (by decide : 0 < 3) threeDimFourPartition).1.orbitCount =
        threeDimFourPartition.1.volume ∧
      threeDimFourPartition.1.volume = 11 :=
  ⟨orbitCount_stronglyStablePartitionBoxEquiv (by decide : 0 < 3) threeDimFourPartition,
    volume_threeDimFourPartition⟩

end PartitionExamples

end Papers.arxiv_2302_02505
