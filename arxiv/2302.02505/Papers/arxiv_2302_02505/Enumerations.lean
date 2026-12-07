module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Seth Ireland, "A Bijection Between Strongly Stable and Totally Symmetric Partitions",
arXiv:2302.02505 (v2), https://arxiv.org/abs/2302.02505v2. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SymmetricFunction.BoxPartition.SymmetricPlanePartition
public import Papers.arxiv_2302_02505.Bijection

/-!
# Section 6: Enumerations, Hawkes' Duality, Stembridge Formulas, and $q$-TSPP / $q$-SSPP Identities

Formalization of Section 6 of Seth Ireland's paper
*A Bijection Between Strongly Stable and Totally Symmetric Partitions* (`arXiv:2302.02505v2`),
covering box counts $B_d(n)$ and $T_d(n)$, the identity $B_d(n) = T_d(n)$, Hawkes' duality
$T_d(n) = T_{n-1}(d+1)$ and $B_d(n) = B_{n-1}(d+1)$, the low-dimensional formulas for
$d = 1, 2$, the orbit-to-volume generating-function bridge, Stembridge's $d = 3$ product formulas,
the $q$-TSPP and cell-counting $q$-SSPP generating functions (on the repaired full-box/graded
index set), unconditional $n \le 2$ base cases, a non-vacuity witness at $q = 2$ for the
denominator non-vanishing condition, and an explicit counterexample to the minimal-side-length
index set printed in line 681 of Section 6.

## Main declarations

- **Box-count identities and Hawkes' duality**:
  - `Papers.arxiv_2302_02505.stronglyStableCount_zero`,
    `Papers.arxiv_2302_02505.totallySymmetricCount_zero`,
    `Papers.arxiv_2302_02505.stronglyStableCount_box_one`,
    `Papers.arxiv_2302_02505.totallySymmetricCount_box_one`.
  - `Papers.arxiv_2302_02505.stronglyStableCount_eq_totallySymmetricCount`.
  - `Papers.arxiv_2302_02505.totallySymmetricCount_eq_swap`,
    `Papers.arxiv_2302_02505.stronglyStableCount_eq_swap`.
- **Fixed-dimension formulas for $d = 1, 2$**:
  - `Papers.arxiv_2302_02505.totallySymmetricCount_one`,
    `Papers.arxiv_2302_02505.stronglyStableCount_one`,
    `Papers.arxiv_2302_02505.totallySymmetricCount_two`,
    `Papers.arxiv_2302_02505.stronglyStableCount_two`.
- **Graded-sum to box-sum identities and orbit-to-volume bridge**:
  - `Papers.arxiv_2302_02505.sum_boxTotallySymmetric_eq_sum_range`,
    `Papers.arxiv_2302_02505.sum_boxStronglyStable_eq_sum_range`,
    `Papers.arxiv_2302_02505.sum_pow_volume_boxStronglyStable_eq_sum_pow_orbitCount`.
- **Unconditional base cases ($n = 0, 1, 2$), non-vacuity witness, and Section 6 counterexample**:
  - `Papers.arxiv_2302_02505.qSSPP_stronglyStable_base_zero`,
    `Papers.arxiv_2302_02505.qSSPP_stronglyStable_base_one`,
    `Papers.arxiv_2302_02505.qSSPP_stronglyStable_base_two`,
    `Papers.arxiv_2302_02505.stembridge_stronglyStable_base_two`.
  - `Papers.arxiv_2302_02505.sec6_qTSPP_minSide_counterexample_poly`,
    `Papers.arxiv_2302_02505.sec6_qTSPP_minSide_counterexample_rat`,
    `Papers.arxiv_2302_02505.tsppTriples_two_pow_ne_one`.
- **General-$n$ Stembridge and $q$-TSPP / cell-counting $q$-SSPP formulas**:
  - `Papers.arxiv_2302_02505.stembridge_totallySymmetricCount_nat`,
    `Papers.arxiv_2302_02505.stembridge_totallySymmetricCount_rat`,
    `Papers.arxiv_2302_02505.stembridge_stronglyStableCount_nat`,
    `Papers.arxiv_2302_02505.stembridge_stronglyStableCount_rat`.
  - `Papers.arxiv_2302_02505.qTSPP_totallySymmetric_graded_one_sub`,
    `Papers.arxiv_2302_02505.qTSPP_totallySymmetric_graded_div`,
    `Papers.arxiv_2302_02505.qSSPP_stronglyStable_poly`,
    `Papers.arxiv_2302_02505.qSSPP_stronglyStable_one_sub`,
    `Papers.arxiv_2302_02505.qSSPP_stronglyStable_div`,
    `Papers.arxiv_2302_02505.qSSPP_stronglyStable_graded_div`.

## Source correspondence

Corresponds to Section 6 (lines 641–685) of `main.tex`
(`arXiv:2302.02505v2`):
- Lines 642–654 ($B_d(0) = T_d(0) = 1$, $B_d(n) = T_d(n)$):
  `stronglyStableCount_zero`, `totallySymmetricCount_zero`,
  `stronglyStableCount_box_one`, `totallySymmetricCount_box_one`,
  `stronglyStableCount_eq_totallySymmetricCount`.
- Lines 656–660 (Hawkes' duality):
  `totallySymmetricCount_eq_swap`, `stronglyStableCount_eq_swap`.
- Lines 662–671 ($d = 1, 2$ formulas):
  `totallySymmetricCount_one`, `stronglyStableCount_one`,
  `totallySymmetricCount_two`, `stronglyStableCount_two`.
- Lines 673–677 (Stembridge $d = 3$ formulas):
  `stembridge_totallySymmetricCount_nat`, `stembridge_totallySymmetricCount_rat`,
  `stembridge_stronglyStableCount_nat`, `stembridge_stronglyStableCount_rat`,
  and base case (under standard Lean axioms) `stembridge_stronglyStable_base_two`.
- Lines 679–684 ($q$-TSPP and cell-counting $q$-SSPP generating functions):
  `sum_boxTotallySymmetric_eq_sum_range`, `sum_boxStronglyStable_eq_sum_range`,
  `sum_pow_volume_boxStronglyStable_eq_sum_pow_orbitCount`,
  `qTSPP_totallySymmetric_graded_one_sub`, `qTSPP_totallySymmetric_graded_div`,
  `qSSPP_stronglyStable_poly`, `qSSPP_stronglyStable_one_sub`,
  `qSSPP_stronglyStable_div`, `qSSPP_stronglyStable_graded_div`,
  non-vacuity witness `tsppTriples_two_pow_ne_one`, and base cases (under standard Lean axioms)
  `qSSPP_stronglyStable_base_zero`, `qSSPP_stronglyStable_base_one`,
  `qSSPP_stronglyStable_base_two`.
- Line 681 counterexample:
  `sec6_qTSPP_minSide_counterexample_poly`, `sec6_qTSPP_minSide_counterexample_rat`.

## Formalization Notes

One index-set discrepancy in Section 6 of `arXiv:2302.02505v2` is witnessed explicitly:
- **Line 681 ($q$-TSPP display)**: the sum is indexed over $\tilde{\mathcal{T}}_3(n)$ (totally
  symmetric plane partitions of *minimal* bounding-box side length $n$), whereas the product on the
  right is the $q$-TSPP generating function for all totally symmetric plane partitions fitting
  inside the $n \times n \times n$ box ($\bigcup_{k=0}^n \tilde{\mathcal{T}}_3(k)$, as stated
  in the prose at line 683). At $n = 1$, $\tilde{\mathcal{T}}_3(1)$ consists only of the
  single-cell diagram, yielding $X \neq 1 + X$ in $\mathbb{Z}[X]$ and $2 \neq 3$ at $q = 2$
  (`sec6_qTSPP_minSide_counterexample_poly`, `sec6_qTSPP_minSide_counterexample_rat`).
-/

public section

namespace Papers.arxiv_2302_02505

/-! ### 1. Basic box counts, equality $B_d(n) = T_d(n)$, and Hawkes' duality -/

section BoxCountsAndDuality

open PaperLib MultidimYoungDiagram PaperLib.MultidimYoungDiagram

/-- In positive dimension `0 < d`, there is a unique strongly stable partition fitting inside the
`0`-box: `stronglyStableCount d 0 = 1` (`arXiv:2302.02505v2`, Section 6). -/
theorem stronglyStableCount_zero {d : ℕ} (hd : 0 < d) :
    stronglyStableCount d 0 = 1 := by
  rw [stronglyStableCount_eq_card_box, card_boxStronglyStable_zero hd]

/-- In positive dimension `0 < d`, there is a unique totally symmetric partition fitting inside
the `0`-box: `totallySymmetricCount d 0 = 1` (`arXiv:2302.02505v2`, Section 6). -/
theorem totallySymmetricCount_zero {d : ℕ} (hd : 0 < d) :
    totallySymmetricCount d 0 = 1 := by
  rw [totallySymmetricCount_eq_card_box, card_boxTotallySymmetric_zero hd]

/-- In every dimension `d : ℕ`, there are exactly `2` strongly stable partitions inside the
`1`-box: `stronglyStableCount d 1 = 2` (`arXiv:2302.02505v2`, Section 6). -/
theorem stronglyStableCount_box_one (d : ℕ) :
    stronglyStableCount d 1 = 2 := by
  rw [stronglyStableCount_eq_card_box, card_boxStronglyStable_box_one d]

/-- In every dimension `d : ℕ`, there are exactly `2` totally symmetric partitions inside the
`1`-box: `totallySymmetricCount d 1 = 2` (`arXiv:2302.02505v2`, Section 6). -/
theorem totallySymmetricCount_box_one (d : ℕ) :
    totallySymmetricCount d 1 = 2 := by
  rw [totallySymmetricCount_eq_card_box, card_boxTotallySymmetric_box_one d]

/-- Equality of box-partition counts $B_d(n) = T_d(n)$ for all positive dimensions `0 < d` and
box side lengths `n : ℕ` (`arXiv:2302.02505v2`, Section 6). -/
theorem stronglyStableCount_eq_totallySymmetricCount {d : ℕ} (hd : 0 < d) (n : ℕ) :
    stronglyStableCount d n = totallySymmetricCount d n := by
  rw [stronglyStableCount_eq_card_box, totallySymmetricCount_eq_card_box]
  exact Fintype.card_congr (boxStronglyStableEquivBoxTotallySymmetric hd)

/-- Hawkes' duality for totally symmetric box-partition counts: $T_d(n) = T_{n-1}(d+1)$ for all
`d : ℕ` and `2 ≤ n` (`arXiv:2302.02505v2`, Section 6). -/
theorem totallySymmetricCount_eq_swap (d : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    totallySymmetricCount d n = totallySymmetricCount (n - 1) (d + 1) := by
  rw [totallySymmetricCount_eq_card_box, totallySymmetricCount_eq_card_box]
  exact card_boxTotallySymmetric_eq_swap d n (by omega)

private lemma stronglyStableCount_zero_dim (m : ℕ) : stronglyStableCount 0 m = 2 := by
  rw [stronglyStableCount_eq_card_box]
  have hf : (unitBox 0).FitsInBox m := fitsInBox_iff.mpr fun _ _ j ↦ Fin.elim0 j
  have heqv : {D : BoxMultidimDiagram 0 m // D.1.IsStronglyStable} ≃ Bool :=
    ⟨fun D ↦ decide ((0 : Fin 0 → ℕ) ∈ D.1.1),
      fun b ↦ if b then ⟨⟨unitBox 0, hf⟩, isStronglyStable_unitBox⟩
        else ⟨⟨⊥, fitsInBox_bot m⟩, isStronglyStable_bot⟩,
      fun D ↦ by
        dsimp only
        by_cases h0 : (0 : Fin 0 → ℕ) ∈ D.1.1
        · simp only [h0, decide_true, ↓reduceIte]
          refine Subtype.ext (Subtype.ext (MultidimYoungDiagram.ext (Finset.ext fun α ↦ ?_)))
          rw [mem_cells, mem_cells]
          change α ∈ unitBox 0 ↔ α ∈ D.1.1
          rw [mem_unitBox]
          exact ⟨fun h ↦ h ▸ h0, fun _ ↦ Subsingleton.elim α 0⟩
        · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine Subtype.ext (Subtype.ext (MultidimYoungDiagram.ext (Finset.ext fun α ↦ ?_)))
          rw [mem_cells, mem_cells]
          change α ∈ (⊥ : MultidimYoungDiagram 0) ↔ α ∈ D.1.1
          simp only [notMem_bot, false_iff]
          exact fun hα ↦ h0 (Subsingleton.elim (0 : Fin 0 → ℕ) α ▸ hα),
      fun b ↦ by cases b <;> simp⟩
  rw [Fintype.card_congr heqv, Fintype.card_bool]

/-- Hawkes' duality for strongly stable box-partition counts: $B_d(n) = B_{n-1}(d+1)$ for all
`0 < d` and `0 < n` (`arXiv:2302.02505v2`, Section 6). -/
theorem stronglyStableCount_eq_swap {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    stronglyStableCount d n = stronglyStableCount (n - 1) (d + 1) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · rw [stronglyStableCount_box_one d, Nat.sub_self, stronglyStableCount_zero_dim]
  · rw [stronglyStableCount_eq_totallySymmetricCount hd n,
      totallySymmetricCount_eq_swap d hn2,
      ← stronglyStableCount_eq_totallySymmetricCount (by omega : 0 < n - 1) (d + 1)]

end BoxCountsAndDuality

/-! ### 2. Fixed-dimension formulas for $d = 1$ and $d = 2$ -/

section FixedDimension

open PaperLib MultidimYoungDiagram PaperLib.MultidimYoungDiagram

/-- Exact $1$-dimensional totally symmetric box count: `totallySymmetricCount 1 n = n + 1`
(`arXiv:2302.02505v2`, Section 6). -/
theorem totallySymmetricCount_one (n : ℕ) : totallySymmetricCount 1 n = n + 1 := by
  rw [totallySymmetricCount_eq_card_box, card_boxTotallySymmetric_one n]

/-- Exact $1$-dimensional strongly stable box count: `stronglyStableCount 1 n = n + 1`
(`arXiv:2302.02505v2`, Section 6). -/
theorem stronglyStableCount_one (n : ℕ) : stronglyStableCount 1 n = n + 1 := by
  rw [stronglyStableCount_eq_card_box, card_boxStronglyStable_one n]

/-- Exact $2$-dimensional totally symmetric box count: `totallySymmetricCount 2 n = 2 ^ n`
(`arXiv:2302.02505v2`, Section 6). -/
theorem totallySymmetricCount_two (n : ℕ) : totallySymmetricCount 2 n = 2 ^ n := by
  rw [totallySymmetricCount_eq_card_box, card_boxTotallySymmetric_two n]

/-- Exact $2$-dimensional strongly stable box count: `stronglyStableCount 2 n = 2 ^ n`
(`arXiv:2302.02505v2`, Section 6). -/
theorem stronglyStableCount_two (n : ℕ) : stronglyStableCount 2 n = 2 ^ n := by
  rw [stronglyStableCount_eq_card_box, card_boxStronglyStable_two n]

end FixedDimension

/-! ### 3. Graded-sum decompositions and orbit-to-volume generating-function bridge -/

section GradedSumAndBridge

open PaperLib MultidimYoungDiagram PaperLib.MultidimYoungDiagram

private lemma sum_boxFilter_eq_sum_range {M : Type*} [AddCommMonoid M]
    {d : ℕ} (P : MultidimYoungDiagram d → Prop) [DecidablePred P] (n : ℕ)
    (f : MultidimYoungDiagram d → M) :
    (∑ D : {D : BoxMultidimDiagram d n // P D.1}, f D.1.1) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ D : {D : MultidimYoungDiagram d // D.HasMinBoxSide k ∧ P D}, f D.1 := by
  let eqv : {D : BoxMultidimDiagram d n // P D.1} ≃
      Σ k : Fin (n + 1), {D : MultidimYoungDiagram d // D.HasMinBoxSide k.val ∧ P D} :=
    { toFun := fun D ↦
        ⟨⟨D.1.1.minBoxSide, Nat.lt_succ_of_le (fitsInBox_iff_minBoxSide_le.mp D.1.2)⟩,
          ⟨D.1.1, hasMinBoxSide_minBoxSide D.1.1, D.2⟩⟩
      invFun := fun ⟨k, D⟩ ↦
        ⟨⟨D.1, fitsInBox_mono (Nat.lt_succ_iff.mp k.isLt) (hasMinBoxSide_iff.mp D.2.1).1⟩, D.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨k, ⟨D, hmin, _⟩⟩ ↦ by
        have hk : (⟨D.minBoxSide, Nat.lt_succ_of_le
            (fitsInBox_iff_minBoxSide_le.mp (fitsInBox_mono (Nat.lt_succ_iff.mp k.isLt)
              (hasMinBoxSide_iff.mp hmin).1))⟩ : Fin (n + 1)) = k :=
          Fin.ext (hasMinBoxSide_iff_minBoxSide_eq.mp hmin)
        exact Sigma.subtype_ext hk rfl }
  rw [← Equiv.sum_comp eqv.symm (fun D ↦ f D.1.1)]
  change (∑ x : Σ k : Fin (n + 1), {D : MultidimYoungDiagram d // D.HasMinBoxSide k.val ∧ P D},
      f x.2.1) = _
  rw [Fintype.sum_sigma, Fin.sum_univ_eq_sum_range
    (fun k ↦ ∑ D : {D : MultidimYoungDiagram d // D.HasMinBoxSide k ∧ P D}, f D.1) (n + 1)]

/-- Graded decomposition of a sum over totally symmetric $d$-dimensional partitions inside the
$n$-box into sums over minimal bounding-box side lengths `0 ≤ k ≤ n`. -/
theorem sum_boxTotallySymmetric_eq_sum_range {M : Type*} [AddCommMonoid M]
    (d n : ℕ) (f : MultidimYoungDiagram d → M) :
    (∑ D : {D : BoxMultidimDiagram d n // D.1.IsTotallySymmetric}, f D.1.1) =
      ∑ k ∈ Finset.range (n + 1), ∑ P : TotallySymmetricPartitionBox d k, f P.1 := by
  rw [sum_boxFilter_eq_sum_range IsTotallySymmetric n f]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let eqv : TotallySymmetricPartitionBox d k ≃
      {D : MultidimYoungDiagram d // D.HasMinBoxSide k ∧ D.IsTotallySymmetric} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_totallySymmetricPartitionSet_iff
  exact (Equiv.sum_comp eqv (fun D ↦ f D.1)).symm

/-- Graded decomposition of a sum over strongly stable $d$-dimensional partitions inside the
$n$-box into sums over minimal bounding-box side lengths `0 ≤ k ≤ n`. -/
theorem sum_boxStronglyStable_eq_sum_range {M : Type*} [AddCommMonoid M]
    (d n : ℕ) (f : MultidimYoungDiagram d → M) :
    (∑ D : {D : BoxMultidimDiagram d n // D.1.IsStronglyStable}, f D.1.1) =
      ∑ k ∈ Finset.range (n + 1), ∑ P : StronglyStablePartitionBox d k, f P.1 := by
  rw [sum_boxFilter_eq_sum_range IsStronglyStable n f]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let eqv : StronglyStablePartitionBox d k ≃
      {D : MultidimYoungDiagram d // D.HasMinBoxSide k ∧ D.IsStronglyStable} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_stronglyStablePartitionSet_iff
  exact (Equiv.sum_comp eqv (fun D ↦ f D.1)).symm

/-- Orbit-to-volume generating-function identity (for `0 < d`): summing `q ^ D.1.1.volume` over
strongly stable partitions in the $n$-box equals summing `q ^ D.1.1.orbitCount` over totally
symmetric partitions in the $n$-box (`arXiv:2302.02505v2`, Section 6). -/
theorem sum_pow_volume_boxStronglyStable_eq_sum_pow_orbitCount
    {R : Type*} [AddCommMonoid R] [Monoid R] (d n : ℕ) (hd : 0 < d) (q : R) :
    (∑ D : {D : BoxMultidimDiagram d n // D.1.IsStronglyStable}, q ^ D.1.1.volume) =
      ∑ D : {D : BoxMultidimDiagram d n // D.1.IsTotallySymmetric}, q ^ D.1.1.orbitCount := by
  rw [← Equiv.sum_comp (boxStronglyStableEquivBoxTotallySymmetric hd)]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [orbitCount_boxStronglyStableEquivBoxTotallySymmetric hd D]

end GradedSumAndBridge

/-! ### 4. Unconditional base cases ($n = 0, 1, 2$), non-vacuity, and counterexample -/

section BaseCasesAndCounterexample

open PaperLib MultidimYoungDiagram PaperLib.MultidimYoungDiagram

/-- Unconditional $n = 0$ base case of the cell-counting $q$-SSPP polynomial identity in
$\mathbb{Z}[X]$, proved from standard Lean axioms via the orbit-to-volume bridge. -/
theorem qSSPP_stronglyStable_base_zero :
    (∑ D : {D : BoxMultidimDiagram 3 0 // D.1.IsStronglyStable},
        (Polynomial.X : Polynomial ℤ) ^ D.1.1.volume) *
      (∏ t ∈ tsppTriples 0, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2)) =
    ∏ t ∈ tsppTriples 0, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1) := by
  rw [sum_pow_volume_boxStronglyStable_eq_sum_pow_orbitCount 3 0 (by decide : 0 < 3)
    (Polynomial.X : Polynomial ℤ)]
  exact qTSPP_base_zero

/-- Unconditional $n = 1$ base case of the cell-counting $q$-SSPP polynomial identity in
$\mathbb{Z}[X]$, proved from standard Lean axioms via the orbit-to-volume bridge. -/
theorem qSSPP_stronglyStable_base_one :
    (∑ D : {D : BoxMultidimDiagram 3 1 // D.1.IsStronglyStable},
        (Polynomial.X : Polynomial ℤ) ^ D.1.1.volume) *
      (∏ t ∈ tsppTriples 1, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2)) =
    ∏ t ∈ tsppTriples 1, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1) := by
  rw [sum_pow_volume_boxStronglyStable_eq_sum_pow_orbitCount 3 1 (by decide : 0 < 3)
    (Polynomial.X : Polynomial ℤ)]
  exact qTSPP_base_one

/-- Unconditional $n = 2$ base case of the cell-counting $q$-SSPP polynomial identity in
$\mathbb{Z}[X]$, proved from standard Lean axioms via the orbit-to-volume bridge. -/
theorem qSSPP_stronglyStable_base_two :
    (∑ D : {D : BoxMultidimDiagram 3 2 // D.1.IsStronglyStable},
        (Polynomial.X : Polynomial ℤ) ^ D.1.1.volume) *
      (∏ t ∈ tsppTriples 2, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2)) =
    ∏ t ∈ tsppTriples 2, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1) := by
  rw [sum_pow_volume_boxStronglyStable_eq_sum_pow_orbitCount 3 2 (by decide : 0 < 3)
    (Polynomial.X : Polynomial ℤ)]
  exact qTSPP_base_two

/-- Unconditional $n = 2$ base case of Stembridge's count formula for strongly stable plane
partitions: $B_3(2) \cdot 24 = 120$. -/
theorem stembridge_stronglyStable_base_two :
    stronglyStableCount 3 2 * (∏ t ∈ tsppTriples 2, (t.1 + t.2.1 + t.2.2 - 2)) =
      ∏ t ∈ tsppTriples 2, (t.1 + t.2.1 + t.2.2 - 1) := by
  rw [stronglyStableCount_eq_totallySymmetricCount (by decide : 0 < 3) 2,
    totallySymmetricCount_eq_card_box, card_boxTotallySymmetric_three_two, tsppTriples_two]
  decide

private lemma unitBox_mem_totallySymmetricPartitionSet_one {d : ℕ} (hd : 0 < d) :
    unitBox d ∈ totallySymmetricPartitionSet d 1 := by
  rw [mem_totallySymmetricPartitionSet_iff, hasMinBoxSide_iff, fitsInBox_iff]
  exact ⟨⟨fun _ hα _ ↦ by rw [mem_unitBox] at hα; subst hα; simp,
    fun _ ↦ ⟨0, mem_unitBox.mpr rfl, ⟨0, hd⟩, rfl⟩⟩, isTotallySymmetric_unitBox⟩

private lemma eq_unitBox_of_totallySymmetricPartitionBox_one {d : ℕ}
    (P : TotallySymmetricPartitionBox d 1) : P.1 = unitBox d := by
  have hmin := (mem_totallySymmetricPartitionSet_iff.mp P.2).1
  obtain ⟨hfit, hmax⟩ := hasMinBoxSide_iff.mp hmin
  obtain ⟨α, hα, _⟩ := hmax (by decide : 0 < 1)
  have h0 : (0 : Fin d → ℕ) ∈ P.1 := P.1.mem_of_le (fun _ ↦ Nat.zero_le _) hα
  ext β
  rw [mem_cells, mem_cells, mem_unitBox]
  exact ⟨fun hβ ↦ funext fun k ↦ Nat.lt_one_iff.mp ((fitsInBox_iff.mp hfit) β hβ k),
    fun hβ ↦ hβ ▸ h0⟩

private lemma sum_totallySymmetricPartitionBox_three_one {M : Type*} [AddCommMonoid M]
    (f : MultidimYoungDiagram 3 → M) :
    (∑ P : TotallySymmetricPartitionBox 3 1, f P.1) = f (unitBox 3) := by
  let P₀ : TotallySymmetricPartitionBox 3 1 :=
    ⟨unitBox 3, unitBox_mem_totallySymmetricPartitionSet_one (by decide : 0 < 3)⟩
  have huniv : (Finset.univ : Finset (TotallySymmetricPartitionBox 3 1)) = {P₀} := by
    ext P
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (eq_unitBox_of_totallySymmetricPartitionBox_one P)
  rw [huniv, Finset.sum_singleton]

/-- Counterexample in $\mathbb{Z}[X]$ showing that indexing the $q$-TSPP sum solely over
`TotallySymmetricPartitionBox 3 1` (minimal bounding-box side length equal to `1`) fails the
$n = 1$ polynomial identity, yielding $X \cdot 1 \ne 1 + X$ (`arXiv:2302.02505v2`, Section 6,
line 681). -/
theorem sec6_qTSPP_minSide_counterexample_poly :
    (∑ P : TotallySymmetricPartitionBox 3 1, (Polynomial.X : Polynomial ℤ) ^ P.1.orbitCount) *
        (∏ t ∈ tsppTriples 1, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2)) ≠
      ∏ t ∈ tsppTriples 1, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1) := by
  rw [sum_totallySymmetricPartitionBox_three_one
      (fun D ↦ (Polynomial.X : Polynomial ℤ) ^ D.orbitCount),
    orbitCount_unitBox, pow_one, tsppTriples_one, Finset.prod_singleton, Finset.prod_singleton]
  intro h
  have heval := congrArg (Polynomial.eval (0 : ℤ)) h
  simp only [Polynomial.eval_mul, Polynomial.eval_X, QAnalogue.eval_polyQInt,
    QAnalogue.qInt_succ] at heval
  norm_num at heval

/-- Rational counterexample at $q = 2 \in \mathbb{Q}$ showing that indexing the $q$-TSPP sum
solely over `TotallySymmetricPartitionBox 3 1` (minimal bounding-box side length equal to `1`)
satisfies the denominator non-vanishing condition yet evaluates to $2 \ne 3$
(`arXiv:2302.02505v2`, Section 6, line 681). -/
theorem sec6_qTSPP_minSide_counterexample_rat :
    (∀ t ∈ tsppTriples 1, (2 : ℚ) ^ (t.1 + t.2.1 + t.2.2 - 2) ≠ 1) ∧
      (∑ P : TotallySymmetricPartitionBox 3 1, (2 : ℚ) ^ P.1.orbitCount) ≠
        ∏ t ∈ tsppTriples 1,
          (1 - (2 : ℚ) ^ (t.1 + t.2.1 + t.2.2 - 1)) /
            (1 - (2 : ℚ) ^ (t.1 + t.2.1 + t.2.2 - 2)) := by
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [tsppTriples_one, Finset.mem_singleton] at ht
    subst ht
    norm_num
  · rw [sum_totallySymmetricPartitionBox_three_one (fun D ↦ (2 : ℚ) ^ D.orbitCount),
      orbitCount_unitBox, pow_one, tsppTriples_one, Finset.prod_singleton]
    norm_num

/-- Unconditional non-vacuity witness at $q = 2 \in \mathbb{Q}$ for the denominator non-vanishing
hypothesis `hq` of `qTSPP_totallySymmetric_graded_div`, `qSSPP_stronglyStable_div`, and
`qSSPP_stronglyStable_graded_div` for all $n \in \mathbb{N}$. -/
theorem tsppTriples_two_pow_ne_one (n : ℕ) :
    ∀ t ∈ tsppTriples n, (2 : ℚ) ^ (t.1 + t.2.1 + t.2.2 - 2) ≠ 1 := by
  intro t ht hpow
  have hpos : 1 ≤ t.1 + t.2.1 + t.2.2 - 2 := one_le_sum_sub_two_of_mem_tsppTriples ht
  have hlt : (1 : ℚ) < (2 : ℚ) ^ (t.1 + t.2.1 + t.2.2 - 2) :=
    one_lt_pow₀ (by norm_num) (by omega)
  exact hlt.ne' hpow

end BaseCasesAndCounterexample

/-! ### 5. General-$n$ Stembridge and $q$-TSPP / cell-counting $q$-SSPP formulas -/

section GeneralFormulas

open PaperLib MultidimYoungDiagram PaperLib.MultidimYoungDiagram

/-- Stembridge's enumeration formula for `totallySymmetricCount 3 n` in denominator-cleared
natural-number form (`arXiv:2302.02505v2`, Section 6). -/
theorem stembridge_totallySymmetricCount_nat (n : ℕ) :
    totallySymmetricCount 3 n * (∏ t ∈ tsppTriples n, (t.1 + t.2.1 + t.2.2 - 2)) =
      ∏ t ∈ tsppTriples n, (t.1 + t.2.1 + t.2.2 - 1) := by
  rw [totallySymmetricCount_eq_card_box]
  exact stembridge_tspp_nat n

/-- Stembridge's enumeration formula for `totallySymmetricCount 3 n` as a rational product over
$\mathbb{Q}$ (`arXiv:2302.02505v2`, Section 6). -/
theorem stembridge_totallySymmetricCount_rat (n : ℕ) :
    (totallySymmetricCount 3 n : ℚ) =
      ∏ t ∈ tsppTriples n,
        ((t.1 + t.2.1 + t.2.2 - 1 : ℕ) : ℚ) / ((t.1 + t.2.1 + t.2.2 - 2 : ℕ) : ℚ) := by
  rw [totallySymmetricCount_eq_card_box]
  exact stembridge_tspp_rat n

/-- Stembridge's enumeration formula for `stronglyStableCount 3 n` in denominator-cleared
natural-number form (`arXiv:2302.02505v2`, Section 6). -/
theorem stembridge_stronglyStableCount_nat (n : ℕ) :
    stronglyStableCount 3 n * (∏ t ∈ tsppTriples n, (t.1 + t.2.1 + t.2.2 - 2)) =
      ∏ t ∈ tsppTriples n, (t.1 + t.2.1 + t.2.2 - 1) := by
  rw [stronglyStableCount_eq_totallySymmetricCount (by decide : 0 < 3) n]
  exact stembridge_totallySymmetricCount_nat n

/-- Stembridge's enumeration formula for `stronglyStableCount 3 n` as a rational product over
$\mathbb{Q}$ (`arXiv:2302.02505v2`, Section 6). -/
theorem stembridge_stronglyStableCount_rat (n : ℕ) :
    (stronglyStableCount 3 n : ℚ) =
      ∏ t ∈ tsppTriples n,
        ((t.1 + t.2.1 + t.2.2 - 1 : ℕ) : ℚ) / ((t.1 + t.2.1 + t.2.2 - 2 : ℕ) : ℚ) := by
  rw [stronglyStableCount_eq_totallySymmetricCount (by decide : 0 < 3) n]
  exact stembridge_totallySymmetricCount_rat n

/-- Graded $(1 - q^m)$-product form of the $3$-dimensional $q$-TSPP orbit-counting identity over
any commutative ring `R`, summed over minimal bounding-box side lengths `0 ≤ k ≤ n`
(`arXiv:2302.02505v2`, Section 6). -/
theorem qTSPP_totallySymmetric_graded_one_sub {R : Type*} [CommRing R] (n : ℕ) (q : R) :
    (∑ k ∈ Finset.range (n + 1),
        ∑ P : TotallySymmetricPartitionBox 3 k, q ^ P.1.orbitCount) *
      (∏ t ∈ tsppTriples n, (1 - q ^ (t.1 + t.2.1 + t.2.2 - 2))) =
    ∏ t ∈ tsppTriples n, (1 - q ^ (t.1 + t.2.1 + t.2.2 - 1)) := by
  rw [← sum_boxTotallySymmetric_eq_sum_range 3 n fun D ↦ q ^ D.orbitCount]
  exact koutschanKauersZeilberger_qTSPP_one_sub n q

/-- Graded rational-function form of the $3$-dimensional $q$-TSPP orbit-counting identity over a
field `F` whenever $q^{t_1 + t_2 + t_3 - 2} \ne 1$ for every $t \in \mathrm{tsppTriples}(n)$,
summed over minimal bounding-box side lengths `0 ≤ k ≤ n` (`arXiv:2302.02505v2`, Section 6). -/
theorem qTSPP_totallySymmetric_graded_div {F : Type*} [Field F] {n : ℕ} {q : F}
    (hq : ∀ t ∈ tsppTriples n, q ^ (t.1 + t.2.1 + t.2.2 - 2) ≠ 1) :
    (∑ k ∈ Finset.range (n + 1),
        ∑ P : TotallySymmetricPartitionBox 3 k, q ^ P.1.orbitCount) =
      ∏ t ∈ tsppTriples n,
        (1 - q ^ (t.1 + t.2.1 + t.2.2 - 1)) / (1 - q ^ (t.1 + t.2.1 + t.2.2 - 2)) := by
  rw [← sum_boxTotallySymmetric_eq_sum_range 3 n fun D ↦ q ^ D.orbitCount]
  exact koutschanKauersZeilberger_qTSPP_div hq

/-- Polynomial cell-counting $q$-SSPP identity in $\mathbb{Z}[X]$ for strongly stable plane
partitions inside the $n \times n \times n$ box (`arXiv:2302.02505v2`, Section 6). -/
theorem qSSPP_stronglyStable_poly (n : ℕ) :
    (∑ D : {D : BoxMultidimDiagram 3 n // D.1.IsStronglyStable},
        (Polynomial.X : Polynomial ℤ) ^ D.1.1.volume) *
      (∏ t ∈ tsppTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 2)) =
    ∏ t ∈ tsppTriples n, QAnalogue.polyQInt ℤ (t.1 + t.2.1 + t.2.2 - 1) := by
  rw [sum_pow_volume_boxStronglyStable_eq_sum_pow_orbitCount 3 n (by decide : 0 < 3)
    (Polynomial.X : Polynomial ℤ)]
  exact koutschanKauersZeilberger_qTSPP n

/-- Cyclotomic $(1 - q^m)$-product form of the cell-counting $q$-SSPP identity for strongly stable
plane partitions in the $n \times n \times n$ box over any commutative ring `R`
(`arXiv:2302.02505v2`, Section 6). -/
theorem qSSPP_stronglyStable_one_sub {R : Type*} [CommRing R] (n : ℕ) (q : R) :
    (∑ D : {D : BoxMultidimDiagram 3 n // D.1.IsStronglyStable}, q ^ D.1.1.volume) *
      (∏ t ∈ tsppTriples n, (1 - q ^ (t.1 + t.2.1 + t.2.2 - 2))) =
    ∏ t ∈ tsppTriples n, (1 - q ^ (t.1 + t.2.1 + t.2.2 - 1)) := by
  rw [sum_pow_volume_boxStronglyStable_eq_sum_pow_orbitCount 3 n (by decide : 0 < 3) q]
  exact koutschanKauersZeilberger_qTSPP_one_sub n q

/-- Divided rational-function form of the cell-counting $q$-SSPP identity for strongly stable
plane partitions in the $n \times n \times n$ box over a field `F` whenever
$q^{t_1 + t_2 + t_3 - 2} \ne 1$ for every $t \in \mathrm{tsppTriples}(n)$
(`arXiv:2302.02505v2`, Section 6). -/
theorem qSSPP_stronglyStable_div {F : Type*} [Field F] {n : ℕ} {q : F}
    (hq : ∀ t ∈ tsppTriples n, q ^ (t.1 + t.2.1 + t.2.2 - 2) ≠ 1) :
    (∑ D : {D : BoxMultidimDiagram 3 n // D.1.IsStronglyStable}, q ^ D.1.1.volume) =
      ∏ t ∈ tsppTriples n,
        (1 - q ^ (t.1 + t.2.1 + t.2.2 - 1)) / (1 - q ^ (t.1 + t.2.1 + t.2.2 - 2)) := by
  rw [sum_pow_volume_boxStronglyStable_eq_sum_pow_orbitCount 3 n (by decide : 0 < 3) q]
  exact koutschanKauersZeilberger_qTSPP_div hq

/-- Graded rational-function form of the cell-counting $q$-SSPP identity over a field `F` whenever
$q^{t_1 + t_2 + t_3 - 2} \ne 1$ for every $t \in \mathrm{tsppTriples}(n)$, summed over minimal
bounding-box side lengths `0 ≤ k ≤ n` (`arXiv:2302.02505v2`, Section 6). -/
theorem qSSPP_stronglyStable_graded_div {F : Type*} [Field F] {n : ℕ} {q : F}
    (hq : ∀ t ∈ tsppTriples n, q ^ (t.1 + t.2.1 + t.2.2 - 2) ≠ 1) :
    (∑ k ∈ Finset.range (n + 1),
        ∑ P : StronglyStablePartitionBox 3 k, q ^ P.1.volume) =
      ∏ t ∈ tsppTriples n,
        (1 - q ^ (t.1 + t.2.1 + t.2.2 - 1)) / (1 - q ^ (t.1 + t.2.1 + t.2.2 - 2)) := by
  rw [← sum_boxStronglyStable_eq_sum_range 3 n fun D ↦ q ^ D.volume]
  exact qSSPP_stronglyStable_div hq

end GeneralFormulas

end Papers.arxiv_2302_02505
