module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Seth Ireland, "A Bijection Between Strongly Stable and Totally Symmetric Partitions",
arXiv:2302.02505 (v1), https://arxiv.org/abs/2302.02505v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Young.DoubledPartition
public import Papers.arxiv_2302_02505.Defs

/-!
# Section 2: Multidimensional Partitions, Concrete Examples, and 2D Characterizations

Formalization of Section 2 of Seth Ireland's paper *A Bijection Between Strongly Stable and
Totally Symmetric Partitions* (`arXiv:2302.02505v1`), covering multidimensional partitions,
bounding boxes $\mathcal{P}_d(n)$, hook vectors and strongly stable partitions
$\tilde{\mathcal{B}}_d(n)$, totally symmetric partitions $\tilde{\mathcal{T}}_d(n)$, all 2D
and 3D concrete examples, the two-dimensional characterizations via `YoungDiagram.IsStrictPartition`
and `YoungDiagram.transpose`, and an explicit witness for the Example 2.3 cell-list erratum.

## Main declarations

- **One-step partition characterization**:
  - `Papers.arxiv_2302_02505.isPartition_iff_forall_sub_mem`.
- **Example 2.2 (2D partition of 7)**:
  - `Papers.arxiv_2302_02505.ferrersSevenPartition`,
    `Papers.arxiv_2302_02505.mem_ferrersSevenPartition_iff`,
    `Papers.arxiv_2302_02505.ferrersSevenPartition_mem`,
    `Papers.arxiv_2302_02505.volume_ferrersSevenPartition`.
- **Example 2.3 (3D plane partition of 10 and erratum witness)**:
  - `Papers.arxiv_2302_02505.planeTenLiteralCells`,
    `Papers.arxiv_2302_02505.planeTenLiteralCells_card`,
    `Papers.arxiv_2302_02505.planeTenLiteralCells_not_isLowerSet`,
    `Papers.arxiv_2302_02505.planeTenRepairedPartition`,
    `Papers.arxiv_2302_02505.mem_planeTenRepairedPartition_iff`,
    `Papers.arxiv_2302_02505.planeTenRepairedPartition_mem`,
    `Papers.arxiv_2302_02505.volume_planeTenRepairedPartition`.
- **Example 2.6 and 2D strict partition characterization**:
  - `Papers.arxiv_2302_02505.strictFifteenPartition`,
    `Papers.arxiv_2302_02505.mem_strictFifteenPartition_iff`,
    `Papers.arxiv_2302_02505.strictFifteenPartition_mem`,
    `Papers.arxiv_2302_02505.volume_strictFifteenPartition`,
    `Papers.arxiv_2302_02505.isStronglyStable_two_iff_isStrictPartition`.
- **Example 2.9 and 2D self-conjugate characterization**:
  - `Papers.arxiv_2302_02505.isTotallySymmetric_two_iff_transpose`,
    `Papers.arxiv_2302_02505.selfConjTwentySixPartition`,
    `Papers.arxiv_2302_02505.mem_selfConjTwentySixPartition_iff`,
    `Papers.arxiv_2302_02505.selfConjTwentySixPartition_mem`,
    `Papers.arxiv_2302_02505.volume_selfConjTwentySixPartition`.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2302.02505v1`,
lines 115–231):
- **Def 2.1 (lines 119–125)**: `Papers.arxiv_2302_02505.isPartition_iff_forall_sub_mem`.
- **Ex 2.2 (lines 129–143)**: `Papers.arxiv_2302_02505.ferrersSevenPartition`,
  `Papers.arxiv_2302_02505.mem_ferrersSevenPartition_iff`,
  `Papers.arxiv_2302_02505.ferrersSevenPartition_mem`,
  `Papers.arxiv_2302_02505.volume_ferrersSevenPartition`.
- **Ex 2.3 (lines 145–162)**: `Papers.arxiv_2302_02505.planeTenLiteralCells`,
  `Papers.arxiv_2302_02505.planeTenLiteralCells_card`,
  `Papers.arxiv_2302_02505.planeTenLiteralCells_not_isLowerSet`,
  `Papers.arxiv_2302_02505.planeTenRepairedPartition`,
  `Papers.arxiv_2302_02505.mem_planeTenRepairedPartition_iff`,
  `Papers.arxiv_2302_02505.planeTenRepairedPartition_mem`,
  `Papers.arxiv_2302_02505.volume_planeTenRepairedPartition`.
- **Def 2.4–2.5 (lines 164–175)**: `MultidimYoungDiagram.hookVector`,
  `MultidimYoungDiagram.IsStronglyStable`,
  `Papers.arxiv_2302_02505.stronglyStablePartitionSet`.
- **Ex 2.6 (lines 178–192)**: `Papers.arxiv_2302_02505.strictFifteenPartition`,
  `Papers.arxiv_2302_02505.mem_strictFifteenPartition_iff`,
  `Papers.arxiv_2302_02505.strictFifteenPartition_mem`,
  `Papers.arxiv_2302_02505.volume_strictFifteenPartition`,
  `Papers.arxiv_2302_02505.isStronglyStable_two_iff_isStrictPartition`.
- **Def 2.8 (lines 201–207)**: `MultidimYoungDiagram.IsTotallySymmetric`,
  `Papers.arxiv_2302_02505.totallySymmetricPartitionSet`.
- **Ex 2.9 (lines 209–223)**: `Papers.arxiv_2302_02505.isTotallySymmetric_two_iff_transpose`,
  `Papers.arxiv_2302_02505.selfConjTwentySixPartition`,
  `Papers.arxiv_2302_02505.mem_selfConjTwentySixPartition_iff`,
  `Papers.arxiv_2302_02505.selfConjTwentySixPartition_mem`,
  `Papers.arxiv_2302_02505.volume_selfConjTwentySixPartition`.

## Formalization Notes

1. **Example 2.3 (line 148)**: the explicit cell list omits `(1, 0, 0)`, leaving 9 cells that fail
   to form a lower set because `(1, 0, 1)` is listed (`planeTenLiteralCells_card`,
   `planeTenLiteralCells_not_isLowerSet`). Inserting `(1, 0, 0)` yields the intended 10-cell
   plane partition (`planeTenRepairedPartition`), matching the matrix display and Example 4.4.
-/

public section

namespace Papers.arxiv_2302_02505

section Section2

open MultidimYoungDiagram

/-- Definition 2.1 one-step downward-closure characterization: a finite subset
$S \subset \mathbb{N}^d$ is a $d$-dimensional partition (lower set) if and only if decrementing
any positive coordinate by $1$ stays in $S$. -/
theorem isPartition_iff_forall_sub_mem {d : ℕ} {S : Finset (Fin d → ℕ)} :
    IsLowerSet (S : Set (Fin d → ℕ)) ↔
      ∀ α ∈ S, ∀ j : Fin d, 0 < α j → Function.update α j (α j - 1) ∈ S :=
  MultidimYoungDiagram.isLowerSet_iff_forall_sub_mem

/-- The 2-dimensional partition of 7 given by
`{(0,0), (0,1), (0,2), (1,0), (1,1), (2,0), (3,0)}` in $\mathcal{P}_2(4)$ (Example 2.2). -/
def ferrersSevenPartition : MultidimYoungDiagram 2 :=
  ofOneStepLower {![0, 0], ![0, 1], ![0, 2], ![1, 0], ![1, 1], ![2, 0], ![3, 0]} fun α hα j hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα ⊢
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases j <;> simp at hj <;> decide

/-- Membership characterization of `ferrersSevenPartition`. -/
theorem mem_ferrersSevenPartition_iff {α : Fin 2 → ℕ} :
    α ∈ ferrersSevenPartition ↔
      α ∈ ({![0, 0], ![0, 1], ![0, 2], ![1, 0], ![1, 1], ![2, 0], ![3, 0]} :
        Finset (Fin 2 → ℕ)) :=
  mem_ofOneStepLower

/-- `ferrersSevenPartition` belongs to $\mathcal{P}_2(4)$ (Example 2.2). -/
theorem ferrersSevenPartition_mem : ferrersSevenPartition ∈ partitionSet 2 4 := by
  rw [mem_partitionSet_iff, hasMinBoxSide_iff, fitsInBox_iff]
  refine ⟨fun α hα j ↦ ?_, fun _ ↦ ⟨![3, 0], mem_ferrersSevenPartition_iff.mpr (by decide),
    0, rfl⟩⟩
  rw [mem_ferrersSevenPartition_iff] at hα
  simp only [Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;> decide

/-- The volume of `ferrersSevenPartition` is `7` (Example 2.2). -/
@[simp]
theorem volume_ferrersSevenPartition : ferrersSevenPartition.volume = 7 := by
  rw [volume_def]
  have hcells : ferrersSevenPartition.cells =
      {![0, 0], ![0, 1], ![0, 2], ![1, 0], ![1, 1], ![2, 0], ![3, 0]} :=
    Finset.ext fun _ ↦ mem_cells.trans mem_ferrersSevenPartition_iff
  rw [hcells]
  decide

/-- Literal 9-element cell set printed in Example 2.3, omitting `(1, 0, 0)`. -/
def planeTenLiteralCells : Finset (Fin 3 → ℕ) :=
  {![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1],
   ![1, 1, 0], ![1, 0, 1], ![1, 2, 0], ![0, 2, 0], ![2, 0, 0]}

/-- Definitional unfolding of `planeTenLiteralCells`. -/
theorem planeTenLiteralCells_def :
    planeTenLiteralCells =
      {![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1],
       ![1, 1, 0], ![1, 0, 1], ![1, 2, 0], ![0, 2, 0], ![2, 0, 0]} := by
  rfl

/-- The literal cell list in Example 2.3 has cardinality `9` (rather than `10`). -/
theorem planeTenLiteralCells_card : planeTenLiteralCells.card = 9 := by
  rw [planeTenLiteralCells_def]
  decide

/-- The literal cell list in Example 2.3 fails to be a lower set because `![1, 0, 1]` is listed
while `![1, 0, 0] ≤ ![1, 0, 1]` is omitted. -/
theorem planeTenLiteralCells_not_isLowerSet :
    ¬ IsLowerSet (planeTenLiteralCells : Set (Fin 3 → ℕ)) := by
  intro hlow
  have h101 : (![1, 0, 1] : Fin 3 → ℕ) ∈ (planeTenLiteralCells : Set (Fin 3 → ℕ)) := by
    rw [Finset.mem_coe, planeTenLiteralCells_def]
    decide
  have hle : (![1, 0, 0] : Fin 3 → ℕ) ≤ ![1, 0, 1] := fun k ↦ by
    fin_cases k <;> decide
  have h100 : (![1, 0, 0] : Fin 3 → ℕ) ∈ planeTenLiteralCells := Finset.mem_coe.mp (hlow hle h101)
  rw [planeTenLiteralCells_def] at h100
  exact absurd h100 (by decide)

/-- The repaired 10-cell plane partition in $\mathcal{P}_3(3)$ obtained by adjoining `(1, 0, 0)`
to `planeTenLiteralCells`, matching the matrix display in Example 2.3 and Example 4.4. -/
def planeTenRepairedPartition : MultidimYoungDiagram 3 :=
  ofOneStepLower (insert ![1, 0, 0] planeTenLiteralCells) fun α hα j hj ↦ by
    simp only [planeTenLiteralCells_def, Finset.mem_insert, Finset.mem_singleton] at hα ⊢
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases j <;> simp at hj <;> decide

/-- Membership characterization of `planeTenRepairedPartition`. -/
theorem mem_planeTenRepairedPartition_iff {α : Fin 3 → ℕ} :
    α ∈ planeTenRepairedPartition ↔ α ∈ insert ![1, 0, 0] planeTenLiteralCells :=
  mem_ofOneStepLower

/-- `planeTenRepairedPartition` belongs to $\mathcal{P}_3(3)$ (Example 2.3). -/
theorem planeTenRepairedPartition_mem : planeTenRepairedPartition ∈ partitionSet 3 3 := by
  rw [mem_partitionSet_iff, hasMinBoxSide_iff, fitsInBox_iff]
  refine ⟨fun α hα j ↦ ?_, fun _ ↦ ⟨![2, 0, 0], ?_, 0, rfl⟩⟩
  · rw [mem_planeTenRepairedPartition_iff, planeTenLiteralCells_def] at hα
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases j <;> decide
  · rw [mem_planeTenRepairedPartition_iff, planeTenLiteralCells_def]
    decide

/-- The volume of `planeTenRepairedPartition` is `10` (Example 2.3). -/
@[simp]
theorem volume_planeTenRepairedPartition : planeTenRepairedPartition.volume = 10 := by
  rw [volume_def]
  have hcells : planeTenRepairedPartition.cells = insert ![1, 0, 0] planeTenLiteralCells :=
    Finset.ext fun _ ↦ mem_cells.trans mem_planeTenRepairedPartition_iff
  rw [hcells, planeTenLiteralCells_def]
  decide

private def strictFifteenCells : Finset (Fin 2 → ℕ) :=
  (volumeBoundBox 2 7).filter fun α ↦
    (α 0 = 0 ∧ α 1 < 7) ∨ (α 0 = 1 ∧ α 1 < 4) ∨ (α 0 = 2 ∧ α 1 < 3) ∨ (α 0 = 3 ∧ α 1 < 1)

/-- The 2-dimensional strongly stable (strict) partition in $\tilde{\mathcal{B}}_2(7)$ with row
lengths `[7, 4, 3, 1]` and volume `15` (Example 2.6). -/
def strictFifteenPartition : MultidimYoungDiagram 2 :=
  ofOneStepLower strictFifteenCells fun α hα j hj ↦ by
    simp only [strictFifteenCells, Finset.mem_filter, mem_volumeBoundBox] at hα ⊢
    refine ⟨fun k ↦ ?_, ?_⟩
    · by_cases hkj : k = j
      · subst hkj
        simp only [Function.update_self]
        exact (Nat.sub_le _ 1).trans_lt (hα.1 k)
      · rw [Function.update_of_ne hkj]
        exact hα.1 k
    · fin_cases j <;> simp at hj ⊢ <;> omega

/-- Membership characterization of `strictFifteenPartition`. -/
theorem mem_strictFifteenPartition_iff {α : Fin 2 → ℕ} :
    α ∈ strictFifteenPartition ↔
      (α 0 = 0 ∧ α 1 < 7) ∨ (α 0 = 1 ∧ α 1 < 4) ∨ (α 0 = 2 ∧ α 1 < 3) ∨ (α 0 = 3 ∧ α 1 < 1) := by
  rw [strictFifteenPartition, mem_ofOneStepLower, strictFifteenCells, Finset.mem_filter,
    mem_volumeBoundBox, and_iff_right_iff_imp]
  intro h k
  fin_cases k
  · change α 0 < 7; omega
  · change α 1 < 7; omega

/-- `strictFifteenPartition` belongs to $\tilde{\mathcal{B}}_2(7)$ (Example 2.6). -/
theorem strictFifteenPartition_mem : strictFifteenPartition ∈ stronglyStablePartitionSet 2 7 := by
  rw [mem_stronglyStablePartitionSet_iff, hasMinBoxSide_iff, fitsInBox_iff,
    isStronglyStable_iff_notMem_exchange]
  refine ⟨⟨fun α hα j ↦ ?_, fun _ ↦ ⟨![0, 6], mem_strictFifteenPartition_iff.mpr (by decide),
      1, rfl⟩⟩, fun β hβ i j hij hβj hmem ↦ ?_⟩
  · have h := mem_strictFifteenPartition_iff.mp hα
    fin_cases j
    · change α 0 < 7; omega
    · change α 1 < 7; omega
  · have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst hi hj
    rw [mem_strictFifteenPartition_iff] at hβ hmem
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hmem
    omega

/-- The volume of `strictFifteenPartition` is `15` (Example 2.6). -/
@[simp]
theorem volume_strictFifteenPartition : strictFifteenPartition.volume = 15 := by
  rw [volume_def]
  let S : Finset (ℕ × ℕ) :=
    (Finset.range 7 ×ˢ Finset.range 7).filter fun p ↦
      (p.1 = 0 ∧ p.2 < 7) ∨ (p.1 = 1 ∧ p.2 < 4) ∨ (p.1 = 2 ∧ p.2 < 3) ∨ (p.1 = 3 ∧ p.2 < 1)
  have hcells : strictFifteenPartition.cells = S.image fun p : ℕ × ℕ ↦ ![p.1, p.2] := by
    ext α
    rw [mem_cells, mem_strictFifteenPartition_iff, Finset.mem_image]
    constructor
    · intro h
      refine ⟨(α 0, α 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, h⟩, ?_⟩
      ext k; fin_cases k <;> rfl
    · rintro ⟨⟨a, b⟩, hmem, rfl⟩
      exact (Finset.mem_filter.mp hmem).2
  rw [hcells, Finset.card_image_of_injective _ fun p q h ↦
    Prod.ext (congrFun h 0) (congrFun h 1)]
  decide

private lemma armLength_two_zero_eq {P : MultidimYoungDiagram 2} {r c : ℕ}
    (hmem : (r, c) ∈ orderIsoYoungDiagram P) :
    P.armLength ![r, c] 0 = (orderIsoYoungDiagram P).colLen c - 1 - r := by
  have hrc : ![r, c] ∈ P := mem_orderIsoYoungDiagram.mp hmem
  have hrlt : r < (orderIsoYoungDiagram P).colLen c := YoungDiagram.mem_iff_lt_colLen.mp hmem
  rw [armLength_eq_iff hrc 0]
  refine ⟨?_, fun hcontra ↦ ?_⟩
  · have heq :
        Function.update ![r, c] 0 (![r, c] 0 + ((orderIsoYoungDiagram P).colLen c - 1 - r)) =
          ![(orderIsoYoungDiagram P).colLen c - 1, c] := by
      ext k; fin_cases k <;> simp; omega
    rw [heq]; exact mem_orderIsoYoungDiagram.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
  · have heq : Function.update ![r, c] 0
        (![r, c] 0 + ((orderIsoYoungDiagram P).colLen c - 1 - r) + 1) =
        ![(orderIsoYoungDiagram P).colLen c, c] := by
      ext k; fin_cases k <;> simp; omega
    rw [heq] at hcontra
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp (mem_orderIsoYoungDiagram.mpr hcontra))

private lemma armLength_two_one_eq {P : MultidimYoungDiagram 2} {r c : ℕ}
    (hmem : (r, c) ∈ orderIsoYoungDiagram P) :
    P.armLength ![r, c] 1 = (orderIsoYoungDiagram P).rowLen r - 1 - c := by
  have hrc : ![r, c] ∈ P := mem_orderIsoYoungDiagram.mp hmem
  have hclt : c < (orderIsoYoungDiagram P).rowLen r := YoungDiagram.mem_iff_lt_rowLen.mp hmem
  rw [armLength_eq_iff hrc 1]
  refine ⟨?_, fun hcontra ↦ ?_⟩
  · have heq :
        Function.update ![r, c] 1 (![r, c] 1 + ((orderIsoYoungDiagram P).rowLen r - 1 - c)) =
          ![r, (orderIsoYoungDiagram P).rowLen r - 1] := by
      ext k; fin_cases k <;> simp; omega
    rw [heq]; exact mem_orderIsoYoungDiagram.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
  · have heq : Function.update ![r, c] 1
        (![r, c] 1 + ((orderIsoYoungDiagram P).rowLen r - 1 - c) + 1) =
        ![r, (orderIsoYoungDiagram P).rowLen r] := by
      ext k; fin_cases k <;> simp; omega
    rw [heq] at hcontra
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp (mem_orderIsoYoungDiagram.mpr hcontra))

/-- A 2-dimensional partition is strongly stable if and only if its associated `YoungDiagram` is a
strict partition (has strictly decreasing nonzero row lengths; Example 2.6 remark). -/
theorem isStronglyStable_two_iff_isStrictPartition {P : MultidimYoungDiagram 2} :
    P.IsStronglyStable ↔ (orderIsoYoungDiagram P).IsStrictPartition := by
  rw [isStronglyStable_iff]
  refine ⟨fun hP ↦ YoungDiagram.isStrictPartition_iff_rowLen_succ_lt.mpr fun r hr ↦ ?_,
    fun hstrict α hα i j hij ↦ ?_⟩
  · by_contra hle
    have hle' : (orderIsoYoungDiagram P).rowLen r ≤ (orderIsoYoungDiagram P).rowLen (r + 1) :=
      not_lt.mp hle
    let c := (orderIsoYoungDiagram P).rowLen r - 1
    have hmem0 : (r, c) ∈ orderIsoYoungDiagram P :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (by dsimp [c]; omega)
    have hmem1 : (r + 1, c) ∈ orderIsoYoungDiagram P :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (by dsimp [c]; omega)
    have hcol : r + 2 ≤ (orderIsoYoungDiagram P).colLen c :=
      YoungDiagram.mem_iff_lt_colLen.mp hmem1
    have hmono := hP ![r, c] (mem_orderIsoYoungDiagram.mp hmem0) (show (0 : Fin 2) ≤ 1 by decide)
    rw [hookVector_apply, hookVector_apply, armLength_two_zero_eq hmem0,
      armLength_two_one_eq hmem0] at hmono
    dsimp [c] at hcol hmono; omega
  · rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hi0 : i = 0 := by fin_cases i <;> fin_cases j <;> simp_all
      have hj1 : j = 1 := by fin_cases i <;> fin_cases j <;> simp_all
      subst hi0 hj1
      have hα_eq : ![α 0, α 1] = α := funext fun k ↦ by fin_cases k <;> rfl
      have hmem : (α 0, α 1) ∈ orderIsoYoungDiagram P := mem_orderIsoYoungDiagram.mpr (hα_eq ▸ hα)
      rw [hookVector_apply, hookVector_apply, ← hα_eq, armLength_two_zero_eq hmem,
        armLength_two_one_eq hmem]
      let h := (orderIsoYoungDiagram P).colLen (α 1) - 1 - α 0
      have hclt : α 0 < (orderIsoYoungDiagram P).colLen (α 1) :=
        YoungDiagram.mem_iff_lt_colLen.mp hmem
      have hmem_bot : (α 0 + h, α 1) ∈ orderIsoYoungDiagram P :=
        YoungDiagram.mem_iff_lt_colLen.mpr (by dsimp [h]; omega)
      have hrow_pos : 0 < (orderIsoYoungDiagram P).rowLen (α 0 + h) :=
        Nat.zero_lt_of_lt (YoungDiagram.mem_iff_lt_rowLen.mp hmem_bot)
      have hadd := hstrict.add_rowLen_le_of_le (Nat.le_add_right (α 0) h) hrow_pos
      have hcol_le := YoungDiagram.mem_iff_lt_rowLen.mp hmem_bot
      dsimp [h] at hadd hcol_le; omega

private lemma perm_fin2_eq_one_or_swap (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  have h0 : (σ 0).val = 0 ∨ (σ 0).val = 1 := by omega
  have h1 : (σ 1).val = 0 ∨ (σ 1).val = 1 := by omega
  have hne : (σ 0).val ≠ (σ 1).val := fun hv ↦
    σ.injective.ne (by decide : (0 : Fin 2) ≠ 1) (Fin.ext hv)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; ext i; fin_cases i <;> simp [h0, h1]
  · exact absurd (h0.trans h1.symm) hne

/-- A 2-dimensional partition is totally symmetric if and only if its associated `YoungDiagram` is
self-conjugate (equal to its transpose; Example 2.9 remark). -/
theorem isTotallySymmetric_two_iff_transpose {P : MultidimYoungDiagram 2} :
    P.IsTotallySymmetric ↔ (orderIsoYoungDiagram P).transpose = orderIsoYoungDiagram P := by
  rw [isTotallySymmetric_iff]
  refine ⟨fun h ↦ YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ ↦ ?_), fun h σ α hα ↦ ?_⟩
  · simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap,
      mem_orderIsoYoungDiagram]
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
    · simpa [Function.comp] using h (Equiv.swap 0 1) ![j, i] hmem
    · simpa [Function.comp] using h (Equiv.swap 0 1) ![i, j] hmem
  · rcases perm_fin2_eq_one_or_swap σ⁻¹ with h1 | hswap
    · rw [h1]; simpa using hα
    · have heq : α ∘ ⇑σ⁻¹ = ![α 1, α 0] := funext fun k ↦ by fin_cases k <;> simp [hswap]
      have hmem : (α 1, α 0) ∈ (orderIsoYoungDiagram P).transpose := by
        rw [YoungDiagram.mem_transpose, Prod.swap, mem_orderIsoYoungDiagram]
        simpa [show ![α 0, α 1] = α from funext fun k ↦ by fin_cases k <;> rfl] using hα
      rw [h, mem_orderIsoYoungDiagram] at hmem
      exact heq ▸ hmem

private def selfConjTwentySixCells : Finset (Fin 2 → ℕ) :=
  (volumeBoundBox 2 7).filter fun α ↦
    (α 0 = 0 ∧ α 1 < 7) ∨ (α 0 = 1 ∧ α 1 < 5) ∨ (α 0 = 2 ∧ α 1 < 5) ∨
      (α 0 = 3 ∧ α 1 < 4) ∨ (α 0 = 4 ∧ α 1 < 3) ∨ (α 0 = 5 ∧ α 1 < 1) ∨
      (α 0 = 6 ∧ α 1 < 1)

/-- The 2-dimensional totally symmetric (self-conjugate) partition in $\tilde{\mathcal{T}}_2(7)$
with row lengths `[7, 5, 5, 4, 3, 1, 1]` and volume `26` (Example 2.9). -/
def selfConjTwentySixPartition : MultidimYoungDiagram 2 :=
  ofOneStepLower selfConjTwentySixCells fun α hα j hj ↦ by
    simp only [selfConjTwentySixCells, Finset.mem_filter, mem_volumeBoundBox] at hα ⊢
    refine ⟨fun k ↦ ?_, ?_⟩
    · by_cases hkj : k = j
      · subst hkj
        simp only [Function.update_self]
        exact (Nat.sub_le _ 1).trans_lt (hα.1 k)
      · rw [Function.update_of_ne hkj]
        exact hα.1 k
    · fin_cases j <;> simp at hj ⊢ <;> omega

/-- Membership characterization of `selfConjTwentySixPartition`. -/
theorem mem_selfConjTwentySixPartition_iff {α : Fin 2 → ℕ} :
    α ∈ selfConjTwentySixPartition ↔
      (α 0 = 0 ∧ α 1 < 7) ∨ (α 0 = 1 ∧ α 1 < 5) ∨ (α 0 = 2 ∧ α 1 < 5) ∨
        (α 0 = 3 ∧ α 1 < 4) ∨ (α 0 = 4 ∧ α 1 < 3) ∨ (α 0 = 5 ∧ α 1 < 1) ∨
        (α 0 = 6 ∧ α 1 < 1) := by
  rw [selfConjTwentySixPartition, mem_ofOneStepLower, selfConjTwentySixCells, Finset.mem_filter,
    mem_volumeBoundBox, and_iff_right_iff_imp]
  intro h k
  fin_cases k
  · change α 0 < 7; omega
  · change α 1 < 7; omega

/-- `selfConjTwentySixPartition` belongs to $\tilde{\mathcal{T}}_2(7)$ (Example 2.9). -/
theorem selfConjTwentySixPartition_mem :
    selfConjTwentySixPartition ∈ totallySymmetricPartitionSet 2 7 := by
  rw [mem_totallySymmetricPartitionSet_iff, hasMinBoxSide_iff, fitsInBox_iff,
    isTotallySymmetric_iff]
  refine ⟨⟨fun α hα j ↦ ?_, fun _ ↦ ⟨![0, 6], mem_selfConjTwentySixPartition_iff.mpr (by decide),
      1, rfl⟩⟩, fun σ α hα ↦ ?_⟩
  · have h := mem_selfConjTwentySixPartition_iff.mp hα
    fin_cases j
    · change α 0 < 7; omega
    · change α 1 < 7; omega
  · rcases perm_fin2_eq_one_or_swap σ⁻¹ with h1 | hswap
    · rw [h1]; simpa using hα
    · rw [mem_selfConjTwentySixPartition_iff] at hα ⊢
      have h0 : (α ∘ ⇑σ⁻¹) 0 = α 1 := by simp [hswap]
      have h1' : (α ∘ ⇑σ⁻¹) 1 = α 0 := by simp [hswap]
      rw [h0, h1']
      omega

/-- The volume of `selfConjTwentySixPartition` is `26` (Example 2.9). -/
@[simp]
theorem volume_selfConjTwentySixPartition : selfConjTwentySixPartition.volume = 26 := by
  rw [volume_def]
  let S : Finset (ℕ × ℕ) :=
    (Finset.range 7 ×ˢ Finset.range 7).filter fun p ↦
      (p.1 = 0 ∧ p.2 < 7) ∨ (p.1 = 1 ∧ p.2 < 5) ∨ (p.1 = 2 ∧ p.2 < 5) ∨
        (p.1 = 3 ∧ p.2 < 4) ∨ (p.1 = 4 ∧ p.2 < 3) ∨ (p.1 = 5 ∧ p.2 < 1) ∨
        (p.1 = 6 ∧ p.2 < 1)
  have hcells : selfConjTwentySixPartition.cells = S.image fun p : ℕ × ℕ ↦ ![p.1, p.2] := by
    ext α
    rw [mem_cells, mem_selfConjTwentySixPartition_iff, Finset.mem_image]
    constructor
    · intro h
      refine ⟨(α 0, α 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, h⟩, ?_⟩
      ext k; fin_cases k <;> rfl
    · rintro ⟨⟨a, b⟩, hmem, rfl⟩
      exact (Finset.mem_filter.mp hmem).2
  rw [hcells, Finset.card_image_of_injective _ fun p q h ↦
    Prod.ext (congrFun h 0) (congrFun h 1)]
  decide

end Section2

end Papers.arxiv_2302_02505
