module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen,
   "The lower bound of weighted representation function", arXiv:2306.16025 (v1),
   https://arxiv.org/abs/2306.16025. Original paper copyright (c) 2023 Shi-Qiang Chen,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.AdditiveComplement

/-!
# Representation Functions and Weighted Representation Functions

This module formalizes the unweighted representation functions $R_1(A, n)$, $R_2(A, n)$, and
$R_3(A, n)$, the weighted representation function $R_{k_1, k_2}(A, n)$ with its finite solution
lattice, and the $\mathbb{N}$-valued characteristic function $\chi_A(t)$ together with its bridge
to the prefix counting function `Set.natCount` for subsets $A \subseteq \mathbb{N}$:

1. **Unweighted representation functions (`Papers.arxiv_2306_16025.repCountOne`,
   `Papers.arxiv_2306_16025.repCountTwo`, `Papers.arxiv_2306_16025.repCountThree`)**: ordered
   ($a + a' = n$), strictly ordered ($a < a'$), and weakly ordered ($a \le a'$) pair counts in
   $A \times A$, bridged to `Set.sumRepCount`, `Finset.filter`, and the exact identities
   $R_1(A, n) = R_2(A, n) + R_3(A, n)$,
   $R_3(A, n) = R_2(A, n) + \mathbf{1}_{2 \mid n \land n / 2 \in A}$, and
   $R_1(A, n) = 2 R_2(A, n) + \mathbf{1}_{2 \mid n \land n / 2 \in A}$.
2. **Weighted representation function and solution lattice
   (`Papers.arxiv_2306_16025.weightedRepCount`, `Papers.arxiv_2306_16025.weightedSolFinset`)**:
   solution counts for $k_1 a_1 + k_2 a_2 = n$ with $a_1, a_2 \in A$, positivity characterizations
   via dilated sumsets $k_1 A + k_2 A$ and $A + k A$, and the $k_1 = 1$ parameterization
   $a_2 \mapsto (n - k a_2, a_2)$ over `Finset.Iic (n / k)`.
3. **Natural-valued characteristic function and prefix counting (`Papers.arxiv_2306_16025.charNat`,
   `Papers.arxiv_2306_16025.sum_Iic_charNat_eq_natCount`)**: indicator
   $\chi_A : \mathbb{N} \to \mathbb{N}$, complement identities $\chi_{A^c}(t) + \chi_A(t) = 1$,
   sum-of-products representation formulas for `Papers.arxiv_2306_16025.weightedRepCount`, and the
   prefix-sum identity $\sum_{t \le x} \chi_C(t) = |C \cap [0, x]|$.

## Main declarations

- `Papers.arxiv_2306_16025.repCountOne`, `Papers.arxiv_2306_16025.repCountOne_def`,
  `Papers.arxiv_2306_16025.repCountOne_eq_sumRepCount`, `Papers.arxiv_2306_16025.repCountOne_empty`,
  `Papers.arxiv_2306_16025.repCountOne_pos_iff`,
  `Papers.arxiv_2306_16025.repCountOne_eq_card_filter`: ordered unweighted representation function
  $R_1(A, n)$.
- `Papers.arxiv_2306_16025.repCountTwo`, `Papers.arxiv_2306_16025.repCountTwo_def`,
  `Papers.arxiv_2306_16025.repCountTwo_empty`, `Papers.arxiv_2306_16025.repCountTwo_pos_iff`,
  `Papers.arxiv_2306_16025.repCountTwo_eq_card_filter`: strictly ordered unweighted representation
  function $R_2(A, n)$.
- `Papers.arxiv_2306_16025.repCountThree`, `Papers.arxiv_2306_16025.repCountThree_def`,
  `Papers.arxiv_2306_16025.repCountThree_empty`, `Papers.arxiv_2306_16025.repCountThree_pos_iff`,
  `Papers.arxiv_2306_16025.repCountThree_eq_card_filter`: weakly ordered unweighted representation
  function $R_3(A, n)$.
- `Papers.arxiv_2306_16025.repCountTwo_le_repCountThree`,
  `Papers.arxiv_2306_16025.repCountThree_le_repCountOne`,
  `Papers.arxiv_2306_16025.repCountOne_eq_repCountTwo_add_repCountThree`,
  `Papers.arxiv_2306_16025.repCountThree_eq_repCountTwo_add`,
  `Papers.arxiv_2306_16025.repCountOne_eq_two_mul_repCountTwo_add`: order bounds and identities
  relating $R_1$, $R_2$, and $R_3$.
- `Papers.arxiv_2306_16025.weightedRepCount`, `Papers.arxiv_2306_16025.weightedRepCount_def`,
  `Papers.arxiv_2306_16025.weightedRepCount_empty`,
  `Papers.arxiv_2306_16025.weightedRepCount_one_one`,
  `Papers.arxiv_2306_16025.weightedRepCount_comm`,
  `Papers.arxiv_2306_16025.weightedRepCount_mono`,
  `Papers.arxiv_2306_16025.weightedRepCount_pos_iff_exists`,
  `Papers.arxiv_2306_16025.weightedRepCount_pos_iff`,
  `Papers.arxiv_2306_16025.weightedRepCount_one_pos_iff`: weighted representation function
  $R_{k_1, k_2}(A, n)$ and dilated-sumset positivity criteria.
- `Papers.arxiv_2306_16025.weightedSolFinset`, `Papers.arxiv_2306_16025.weightedSolFinset_def`,
  `Papers.arxiv_2306_16025.mem_weightedSolFinset`,
  `Papers.arxiv_2306_16025.weightedRepCount_eq_card_filter`,
  `Papers.arxiv_2306_16025.weightedSolFinset_one_eq_image`,
  `Papers.arxiv_2306_16025.sum_weightedSolFinset_one`,
  `Papers.arxiv_2306_16025.card_weightedSolFinset_one`,
  `Papers.arxiv_2306_16025.weightedRepCount_one_eq_card_filter_Iic`,
  `Papers.arxiv_2306_16025.card_le_weightedRepCount`,
  `Papers.arxiv_2306_16025.card_le_weightedRepCount_one`: finite solution lattice and $k_1 = 1$
  parameterization.
- `Papers.arxiv_2306_16025.charNat`, `Papers.arxiv_2306_16025.charNat_def`,
  `Papers.arxiv_2306_16025.charNat_of_mem`, `Papers.arxiv_2306_16025.charNat_of_notMem`,
  `Papers.arxiv_2306_16025.charNat_empty`, `Papers.arxiv_2306_16025.charNat_univ`,
  `Papers.arxiv_2306_16025.charNat_le_one`, `Papers.arxiv_2306_16025.charNat_eq_one_iff`,
  `Papers.arxiv_2306_16025.charNat_eq_zero_iff`, `Papers.arxiv_2306_16025.charNat_compl_add`,
  `Papers.arxiv_2306_16025.charNat_add_charNat_compl`,
  `Papers.arxiv_2306_16025.charNat_mul_charNat`,
  `Papers.arxiv_2306_16025.charNat_compl_mul_charNat_compl_add`,
  `Papers.arxiv_2306_16025.weightedRepCount_eq_sum_charNat`,
  `Papers.arxiv_2306_16025.weightedRepCount_one_eq_sum_charNat`,
  `Papers.arxiv_2306_16025.sum_Iic_charNat_eq_natCount`,
  `Papers.arxiv_2306_16025.natCount_pos_iff`: $\mathbb{N}$-valued characteristic function,
  representation sums, and prefix-counting bridge.

## Source correspondence

Corresponds to the definitions and standing notation in the Abstract and Section 1 of
`main.tex` (`arXiv:2306.16025v1`):

- Section 1 (`lines 58–62`, $R_1(A, n), R_2(A, n), R_3(A, n)$):
  `Papers.arxiv_2306_16025.repCountOne`, `Papers.arxiv_2306_16025.repCountTwo`,
  `Papers.arxiv_2306_16025.repCountThree`,
  `Papers.arxiv_2306_16025.repCountThree_eq_repCountTwo_add`,
  `Papers.arxiv_2306_16025.repCountOne_eq_two_mul_repCountTwo_add`
- Abstract and Section 1 (`lines 43–44, 68`, $R_{k_1, k_2}(A, n)$):
  `Papers.arxiv_2306_16025.weightedRepCount`, `Papers.arxiv_2306_16025.weightedSolFinset`,
  `Papers.arxiv_2306_16025.weightedRepCount_eq_card_filter`,
  `Papers.arxiv_2306_16025.weightedRepCount_one_eq_card_filter_Iic`
- Section 1 (`lines 82–89`, $\chi(t)$): `Papers.arxiv_2306_16025.charNat`,
  `Papers.arxiv_2306_16025.charNat_compl_add`,
  `Papers.arxiv_2306_16025.weightedRepCount_eq_sum_charNat`
- Section 1 (`line 90`, $C(x)$, $k A$, and $A + B$):
  `Papers.arxiv_2306_16025.sum_Iic_charNat_eq_natCount`,
  `Papers.arxiv_2306_16025.natCount_pos_iff`, `Papers.arxiv_2306_16025.weightedRepCount_pos_iff`,
  `Papers.arxiv_2306_16025.weightedRepCount_one_pos_iff`
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2306_16025

open Set

/-! ### 1. Unweighted representation functions $R_1$, $R_2$, and $R_3$ -/

section UnweightedRepCount

/-- Ordered representation function `repCountOne A n = #{(a, a') ∈ A × A | a + a' = n}`
($R_1(A, n)$). -/
noncomputable def repCountOne (A : Set ℕ) (n : ℕ) : ℕ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n}.ncard

/-- Definitional unfolding of `repCountOne`. -/
theorem repCountOne_def (A : Set ℕ) (n : ℕ) :
    repCountOne A n = {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n}.ncard := rfl

private lemma finite_repCountOneSet (A : Set ℕ) (n : ℕ) :
    {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n}.Finite :=
  ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset fun ⟨_, _⟩ ⟨_, _, hab⟩ ↦
    ⟨Set.mem_Iic.mpr (by omega), Set.mem_Iic.mpr (by omega)⟩

/-- `repCountOne A n` coincides with the diagonal sum-representation count `sumRepCount A A n`. -/
theorem repCountOne_eq_sumRepCount (A : Set ℕ) (n : ℕ) :
    repCountOne A n = sumRepCount A A n := by
  rw [repCountOne_def, sumRepCount_def]

@[simp, grind =]
theorem repCountOne_empty (n : ℕ) : repCountOne (∅ : Set ℕ) n = 0 := by
  simp [repCountOne_def]

/-- `0 < repCountOne A n` holds if and only if `n` belongs to the pointwise sumset `A + A`. -/
theorem repCountOne_pos_iff {A : Set ℕ} {n : ℕ} :
    0 < repCountOne A n ↔ n ∈ A + A := by
  rw [repCountOne_eq_sumRepCount, sumRepCount_pos_iff, Set.mem_add]

/-- Finset-filter formula for `repCountOne` over `Finset.Iic n ×ˢ Finset.Iic n`. -/
theorem repCountOne_eq_card_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    repCountOne A n =
      ((Finset.Iic n ×ˢ Finset.Iic n).filter fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n).card := by
  rw [repCountOne_def, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Iic]
  exact ⟨fun ⟨ha, hb, hab⟩ ↦ ⟨⟨by omega, by omega⟩, ha, hb, hab⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Strictly ordered representation function
`repCountTwo A n = #{(a, a') ∈ A × A | a < a' ∧ a + a' = n}` ($R_2(A, n)$). -/
noncomputable def repCountTwo (A : Set ℕ) (n : ℕ) : ℕ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.1 + p.2 = n}.ncard

/-- Definitional unfolding of `repCountTwo`. -/
theorem repCountTwo_def (A : Set ℕ) (n : ℕ) :
    repCountTwo A n = {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.1 + p.2 = n}.ncard := rfl

private lemma finite_repCountTwoSet (A : Set ℕ) (n : ℕ) :
    {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.1 + p.2 = n}.Finite :=
  (finite_repCountOneSet A n).subset fun _ ⟨ha, hb, _, hab⟩ ↦ ⟨ha, hb, hab⟩

@[simp, grind =]
theorem repCountTwo_empty (n : ℕ) : repCountTwo (∅ : Set ℕ) n = 0 := by
  simp [repCountTwo_def]

/-- Positivity characterization of `repCountTwo`. -/
theorem repCountTwo_pos_iff {A : Set ℕ} {n : ℕ} :
    0 < repCountTwo A n ↔ ∃ a ∈ A, ∃ a' ∈ A, a < a' ∧ a + a' = n := by
  rw [repCountTwo_def, Set.ncard_pos (finite_repCountTwoSet A n)]
  exact ⟨fun ⟨⟨a, a'⟩, ha, ha', hlt, hab⟩ ↦ ⟨a, ha, a', ha', hlt, hab⟩,
    fun ⟨a, ha, a', ha', hlt, hab⟩ ↦ ⟨(a, a'), ha, ha', hlt, hab⟩⟩

/-- Finset-filter formula for `repCountTwo` over `Finset.Iic n ×ˢ Finset.Iic n`. -/
theorem repCountTwo_eq_card_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    repCountTwo A n =
      ((Finset.Iic n ×ˢ Finset.Iic n).filter
        fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.1 + p.2 = n).card := by
  rw [repCountTwo_def, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Iic]
  exact ⟨fun ⟨ha, hb, hlt, hab⟩ ↦ ⟨⟨by omega, by omega⟩, ha, hb, hlt, hab⟩, fun ⟨_, h⟩ ↦ h⟩

/-- Weakly ordered representation function
`repCountThree A n = #{(a, a') ∈ A × A | a ≤ a' ∧ a + a' = n}` ($R_3(A, n)$). -/
noncomputable def repCountThree (A : Set ℕ) (n : ℕ) : ℕ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = n}.ncard

/-- Definitional unfolding of `repCountThree`. -/
theorem repCountThree_def (A : Set ℕ) (n : ℕ) :
    repCountThree A n = {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = n}.ncard := rfl

private lemma finite_repCountThreeSet (A : Set ℕ) (n : ℕ) :
    {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = n}.Finite :=
  (finite_repCountOneSet A n).subset fun _ ⟨ha, hb, _, hab⟩ ↦ ⟨ha, hb, hab⟩

@[simp, grind =]
theorem repCountThree_empty (n : ℕ) : repCountThree (∅ : Set ℕ) n = 0 := by
  simp [repCountThree_def]

/-- Positivity characterization of `repCountThree`. -/
theorem repCountThree_pos_iff {A : Set ℕ} {n : ℕ} :
    0 < repCountThree A n ↔ ∃ a ∈ A, ∃ a' ∈ A, a ≤ a' ∧ a + a' = n := by
  rw [repCountThree_def, Set.ncard_pos (finite_repCountThreeSet A n)]
  exact ⟨fun ⟨⟨a, a'⟩, ha, ha', hle, hab⟩ ↦ ⟨a, ha, a', ha', hle, hab⟩,
    fun ⟨a, ha, a', ha', hle, hab⟩ ↦ ⟨(a, a'), ha, ha', hle, hab⟩⟩

/-- Finset-filter formula for `repCountThree` over `Finset.Iic n ×ˢ Finset.Iic n`. -/
theorem repCountThree_eq_card_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    repCountThree A n =
      ((Finset.Iic n ×ˢ Finset.Iic n).filter
        fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = n).card := by
  rw [repCountThree_def, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
    Finset.mem_Iic]
  exact ⟨fun ⟨ha, hb, hle, hab⟩ ↦ ⟨⟨by omega, by omega⟩, ha, hb, hle, hab⟩, fun ⟨_, h⟩ ↦ h⟩

/-- `repCountTwo A n ≤ repCountThree A n` for every `A ⊆ ℕ` and `n : ℕ`. -/
theorem repCountTwo_le_repCountThree (A : Set ℕ) (n : ℕ) :
    repCountTwo A n ≤ repCountThree A n :=
  Set.ncard_le_ncard (fun _ ⟨ha, hb, hlt, hab⟩ ↦ ⟨ha, hb, hlt.le, hab⟩)
    (finite_repCountThreeSet A n)

/-- `repCountThree A n ≤ repCountOne A n` for every `A ⊆ ℕ` and `n : ℕ`. -/
theorem repCountThree_le_repCountOne (A : Set ℕ) (n : ℕ) :
    repCountThree A n ≤ repCountOne A n :=
  Set.ncard_le_ncard (fun _ ⟨ha, hb, _, hab⟩ ↦ ⟨ha, hb, hab⟩) (finite_repCountOneSet A n)

/-- Partition identity `repCountOne A n = repCountTwo A n + repCountThree A n` splitting ordered
representations into `a > a'` and `a ≤ a'`. -/
theorem repCountOne_eq_repCountTwo_add_repCountThree (A : Set ℕ) (n : ℕ) :
    repCountOne A n = repCountTwo A n + repCountThree A n := by
  let Sgt : Set (ℕ × ℕ) := {p | p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 < p.1 ∧ p.1 + p.2 = n}
  let Sle : Set (ℕ × ℕ) := {p | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = n}
  have hpart : {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n} = Sgt ∪ Sle := by
    ext ⟨a, b⟩
    simp only [Sgt, Sle, Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨fun ⟨ha, hb, hab⟩ ↦ (lt_or_ge b a).elim (fun h ↦ Or.inl ⟨ha, hb, h, hab⟩)
        fun h ↦ Or.inr ⟨ha, hb, h, hab⟩,
      fun h ↦ h.elim (fun ⟨ha, hb, _, hab⟩ ↦ ⟨ha, hb, hab⟩) fun ⟨ha, hb, _, hab⟩ ↦ ⟨ha, hb, hab⟩⟩
  have hdisj : Disjoint Sgt Sle :=
    Set.disjoint_left.mpr fun _ ⟨_, _, hgt, _⟩ ⟨_, _, hle, _⟩ ↦ (not_le_of_gt hgt) hle
  have hfin_gt : Sgt.Finite :=
    (finite_repCountOneSet A n).subset fun _ ⟨ha, hb, _, hab⟩ ↦ ⟨ha, hb, hab⟩
  have hswap : Sgt.ncard = repCountTwo A n := by
    rw [repCountTwo_def]
    refine Set.ncard_congr (fun p _ ↦ (p.2, p.1))
      (fun ⟨_, _⟩ ⟨ha, hb, hgt, hab⟩ ↦ ⟨hb, ha, hgt, by omega⟩)
      (fun ⟨_, _⟩ ⟨_, _⟩ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun ⟨b, a⟩ ⟨hb, ha, hlt, hba⟩ ↦ ⟨(a, b), ⟨ha, hb, hlt, by omega⟩, rfl⟩)
  rw [repCountOne_def, hpart, Set.ncard_union_eq hdisj hfin_gt (finite_repCountThreeSet A n),
    hswap, repCountThree_def]

/-- Diagonal-splitting identity
`repCountThree A n = repCountTwo A n + if 2 ∣ n ∧ n / 2 ∈ A then 1 else 0`. -/
theorem repCountThree_eq_repCountTwo_add (A : Set ℕ) (n : ℕ) [Decidable (n / 2 ∈ A)] :
    repCountThree A n = repCountTwo A n + if 2 ∣ n ∧ n / 2 ∈ A then 1 else 0 := by
  let Slt : Set (ℕ × ℕ) := {p | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.1 + p.2 = n}
  let Seq : Set (ℕ × ℕ) := {p | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 = p.2 ∧ p.1 + p.2 = n}
  have hpart : {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = n} = Slt ∪ Seq := by
    ext ⟨a, b⟩
    simp only [Slt, Seq, Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨fun ⟨ha, hb, hle, hab⟩ ↦ (lt_or_eq_of_le hle).elim (fun h ↦ Or.inl ⟨ha, hb, h, hab⟩)
        fun h ↦ Or.inr ⟨ha, hb, h, hab⟩,
      fun h ↦ h.elim (fun ⟨ha, hb, hlt, hab⟩ ↦ ⟨ha, hb, hlt.le, hab⟩)
        fun ⟨ha, hb, heq, hab⟩ ↦ ⟨ha, hb, heq.le, hab⟩⟩
  have hdisj : Disjoint Slt Seq :=
    Set.disjoint_left.mpr fun _ ⟨_, _, hlt, _⟩ ⟨_, _, heq, _⟩ ↦ hlt.ne heq
  have hfin_eq : Seq.Finite :=
    (finite_repCountOneSet A n).subset fun _ ⟨ha, hb, _, hab⟩ ↦ ⟨ha, hb, hab⟩
  rw [repCountThree_def, hpart, Set.ncard_union_eq hdisj (finite_repCountTwoSet A n) hfin_eq,
    repCountTwo_def]
  congr 1
  by_cases hdiag : 2 ∣ n ∧ n / 2 ∈ A
  · have hSeq : Seq = {(n / 2, n / 2)} := by
      ext ⟨a, b⟩
      simp only [Seq, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
      rcases hdiag with ⟨⟨m, rfl⟩, hmA⟩
      have hm2 : 2 * m / 2 = m := by omega
      rw [hm2] at hmA ⊢
      exact ⟨fun ⟨_, _, hab_eq, hsum⟩ ↦ ⟨by omega, by omega⟩,
        fun ⟨ha, hb⟩ ↦ ⟨ha ▸ hmA, hb ▸ hmA, by omega, by omega⟩⟩
    simp [hSeq, hdiag]
  · have hSeq : Seq = ∅ := by
      ext ⟨a, b⟩
      simp only [Seq, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨ha, _, rfl, hsum⟩
      apply hdiag
      refine ⟨⟨a, by omega⟩, ?_⟩
      rwa [show n / 2 = a by omega]
    simp [hSeq, hdiag]

/-- Doubling identity
`repCountOne A n = 2 * repCountTwo A n + if 2 ∣ n ∧ n / 2 ∈ A then 1 else 0`. -/
theorem repCountOne_eq_two_mul_repCountTwo_add (A : Set ℕ) (n : ℕ) [Decidable (n / 2 ∈ A)] :
    repCountOne A n = 2 * repCountTwo A n + if 2 ∣ n ∧ n / 2 ∈ A then 1 else 0 := by
  rw [repCountOne_eq_repCountTwo_add_repCountThree, repCountThree_eq_repCountTwo_add]
  omega

end UnweightedRepCount

/-! ### 2. Weighted representation function $R_{k_1, k_2}$ and solution lattice -/

section WeightedRepCount

/-- Weighted representation function
`weightedRepCount A k₁ k₂ n = #{(a₁, a₂) ∈ A × A | k₁ * a₁ + k₂ * a₂ = n}`
($R_{k_1, k_2}(A, n)$). -/
noncomputable def weightedRepCount (A : Set ℕ) (k₁ k₂ n : ℕ) : ℕ :=
  {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ k₁ * p.1 + k₂ * p.2 = n}.ncard

/-- Definitional unfolding of `weightedRepCount`. -/
theorem weightedRepCount_def (A : Set ℕ) (k₁ k₂ n : ℕ) :
    weightedRepCount A k₁ k₂ n =
      {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ k₁ * p.1 + k₂ * p.2 = n}.ncard := rfl

private lemma finite_weightedRepSet (A : Set ℕ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (n : ℕ) :
    {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ k₁ * p.1 + k₂ * p.2 = n}.Finite := by
  refine ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset fun p ⟨_, _, heq⟩ ↦ ?_
  have hp₁ : p.1 ≤ k₁ * p.1 := Nat.le_mul_of_pos_left p.1 hk₁
  have hp₂ : p.2 ≤ k₂ * p.2 := Nat.le_mul_of_pos_left p.2 hk₂
  exact ⟨Set.mem_Iic.mpr (by omega), Set.mem_Iic.mpr (by omega)⟩

@[simp, grind =]
theorem weightedRepCount_empty (k₁ k₂ n : ℕ) : weightedRepCount (∅ : Set ℕ) k₁ k₂ n = 0 := by
  simp [weightedRepCount_def]

@[simp, grind =]
theorem weightedRepCount_one_one (A : Set ℕ) (n : ℕ) :
    weightedRepCount A 1 1 n = repCountOne A n := by
  simp [weightedRepCount_def, repCountOne_def]

/-- Symmetry `weightedRepCount A k₁ k₂ n = weightedRepCount A k₂ k₁ n` in the weights. -/
theorem weightedRepCount_comm (A : Set ℕ) (k₁ k₂ n : ℕ) :
    weightedRepCount A k₁ k₂ n = weightedRepCount A k₂ k₁ n := by
  rw [weightedRepCount_def, weightedRepCount_def]
  refine Set.ncard_congr (fun p _ ↦ (p.2, p.1))
    (fun p ⟨ha₁, ha₂, heq⟩ ↦ ⟨ha₂, ha₁, by dsimp only; omega⟩)
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun p ⟨ha₂, ha₁, heq⟩ ↦ ⟨(p.2, p.1), ⟨ha₁, ha₂, by dsimp only; omega⟩, Prod.eta p⟩)

/-- Monotonicity of `weightedRepCount` with respect to subset inclusion for positive
weights `1 ≤ k₁` and `1 ≤ k₂`. -/
theorem weightedRepCount_mono {A B : Set ℕ} (hAB : A ⊆ B) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (n : ℕ) :
    weightedRepCount A k₁ k₂ n ≤ weightedRepCount B k₁ k₂ n :=
  Set.ncard_le_ncard (fun _ ⟨ha₁, ha₂, heq⟩ ↦ ⟨hAB ha₁, hAB ha₂, heq⟩)
    (finite_weightedRepSet B hk₁ hk₂ n)

/-- Existential positivity characterization of `weightedRepCount` for positive weights. -/
theorem weightedRepCount_pos_iff_exists {A : Set ℕ} {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {n : ℕ} :
    0 < weightedRepCount A k₁ k₂ n ↔ ∃ a₁ ∈ A, ∃ a₂ ∈ A, k₁ * a₁ + k₂ * a₂ = n := by
  rw [weightedRepCount_def, Set.ncard_pos (finite_weightedRepSet A hk₁ hk₂ n)]
  exact ⟨fun ⟨⟨a₁, a₂⟩, ha₁, ha₂, heq⟩ ↦ ⟨a₁, ha₁, a₂, ha₂, heq⟩,
    fun ⟨a₁, ha₁, a₂, ha₂, heq⟩ ↦ ⟨(a₁, a₂), ha₁, ha₂, heq⟩⟩

/-- For positive weights `1 ≤ k₁` and `1 ≤ k₂`, `0 < weightedRepCount A k₁ k₂ n` holds if and
only if `n` belongs to the dilated sumset `(k₁ * ·) '' A + (k₂ * ·) '' A`. -/
theorem weightedRepCount_pos_iff {A : Set ℕ} {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {n : ℕ} :
    0 < weightedRepCount A k₁ k₂ n ↔ n ∈ (k₁ * ·) '' A + (k₂ * ·) '' A := by
  rw [weightedRepCount_pos_iff_exists hk₁ hk₂, Set.mem_add]
  constructor
  · rintro ⟨a₁, ha₁, a₂, ha₂, heq⟩
    exact ⟨k₁ * a₁, ⟨a₁, ha₁, rfl⟩, k₂ * a₂, ⟨a₂, ha₂, rfl⟩, heq⟩
  · rintro ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, heq⟩
    exact ⟨a₁, ha₁, a₂, ha₂, heq⟩

/-- For `1 ≤ k`, `0 < weightedRepCount A 1 k n` holds if and only if `n ∈ A + (k * ·) '' A`. -/
theorem weightedRepCount_one_pos_iff {A : Set ℕ} {k : ℕ} (hk : 1 ≤ k) {n : ℕ} :
    0 < weightedRepCount A 1 k n ↔ n ∈ A + (k * ·) '' A := by
  simpa using weightedRepCount_pos_iff (A := A) le_rfl hk (n := n)

/-- Finite set of ordered nonnegative integer solutions `(a₁, a₂) ∈ [0, n] × [0, n]` to
`k₁ * a₁ + k₂ * a₂ = n`. -/
def weightedSolFinset (k₁ k₂ n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Iic n ×ˢ Finset.Iic n).filter fun p ↦ k₁ * p.1 + k₂ * p.2 = n

/-- Definitional unfolding of `weightedSolFinset`. -/
theorem weightedSolFinset_def (k₁ k₂ n : ℕ) :
    weightedSolFinset k₁ k₂ n =
      (Finset.Iic n ×ˢ Finset.Iic n).filter (fun p ↦ k₁ * p.1 + k₂ * p.2 = n) := rfl

@[simp, grind =]
theorem mem_weightedSolFinset {k₁ k₂ n : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {p : ℕ × ℕ} :
    p ∈ weightedSolFinset k₁ k₂ n ↔ k₁ * p.1 + k₂ * p.2 = n := by
  rw [weightedSolFinset_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic]
  refine ⟨fun h ↦ h.2, fun heq ↦ ⟨?_, heq⟩⟩
  have hp₁ : p.1 ≤ k₁ * p.1 := Nat.le_mul_of_pos_left p.1 hk₁
  have hp₂ : p.2 ≤ k₂ * p.2 := Nat.le_mul_of_pos_left p.2 hk₂
  omega

/-- Finset-filter formula for `weightedRepCount` over `weightedSolFinset` when
`1 ≤ k₁` and `1 ≤ k₂`. -/
theorem weightedRepCount_eq_card_filter {A : Set ℕ} [DecidablePred (· ∈ A)] {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (n : ℕ) :
    weightedRepCount A k₁ k₂ n =
      ((weightedSolFinset k₁ k₂ n).filter fun p ↦ p.1 ∈ A ∧ p.2 ∈ A).card := by
  rw [weightedRepCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
    mem_weightedSolFinset hk₁ hk₂]
  tauto

/-- Lower bound on `weightedRepCount A k₁ k₂ n` from any finite set of valid solution pairs
for positive weights `1 ≤ k₁` and `1 ≤ k₂`. -/
theorem card_le_weightedRepCount {A : Set ℕ} {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {n : ℕ}
    {T : Finset (ℕ × ℕ)} (hT : ∀ p ∈ T, p.1 ∈ A ∧ p.2 ∈ A ∧ k₁ * p.1 + k₂ * p.2 = n) :
    T.card ≤ weightedRepCount A k₁ k₂ n := by
  classical
  rw [weightedRepCount_eq_card_filter hk₁ hk₂]
  refine Finset.card_le_card fun p hp ↦ ?_
  obtain ⟨h1, h2, heq⟩ := hT p hp
  exact Finset.mem_filter.mpr ⟨(mem_weightedSolFinset hk₁ hk₂).mpr heq, h1, h2⟩

/-- For `1 ≤ k`, `weightedSolFinset 1 k n` is the injective image of `Finset.Iic (n / k)` under
`a₂ ↦ (n - k * a₂, a₂)`. -/
theorem weightedSolFinset_one_eq_image {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    weightedSolFinset 1 k n = (Finset.Iic (n / k)).image fun a₂ ↦ (n - k * a₂, a₂) := by
  ext ⟨a₁, a₂⟩
  simp only [mem_weightedSolFinset le_rfl hk, Finset.mem_image, Finset.mem_Iic, Prod.mk.injEq,
    one_mul]
  constructor
  · intro heq
    refine ⟨a₂, (Nat.le_div_iff_mul_le hk).mpr ?_, by omega, rfl⟩
    rw [mul_comm]
    omega
  · rintro ⟨b, hb, rfl, rfl⟩
    have hbk : k * b ≤ n := by
      have hmul := (Nat.le_div_iff_mul_le hk).mp hb
      rwa [mul_comm] at hmul
    omega

/-- Reindexing a sum over `weightedSolFinset 1 k n` to `a₂ ∈ Finset.Iic (n / k)` for `1 ≤ k`. -/
theorem sum_weightedSolFinset_one {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : 1 ≤ k) (n : ℕ)
    (f : ℕ × ℕ → M) :
    ∑ p ∈ weightedSolFinset 1 k n, f p =
      ∑ a₂ ∈ Finset.Iic (n / k), f (n - k * a₂, a₂) := by
  rw [weightedSolFinset_one_eq_image hk, Finset.sum_image]
  intro _ _ _ _ h
  exact congrArg Prod.snd h

/-- For `1 ≤ k`, the solution lattice `weightedSolFinset 1 k n` has cardinality `n / k + 1`. -/
theorem card_weightedSolFinset_one {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (weightedSolFinset 1 k n).card = n / k + 1 := by
  rw [weightedSolFinset_one_eq_image hk,
    Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.snd h, Nat.card_Iic]

/-- Single-variable filter formula for `weightedRepCount A 1 k n` over `Finset.Iic (n / k)` when
`1 ≤ k`. -/
theorem weightedRepCount_one_eq_card_filter_Iic {A : Set ℕ} [DecidablePred (· ∈ A)] {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) :
    weightedRepCount A 1 k n =
      ((Finset.Iic (n / k)).filter fun a₂ ↦ n - k * a₂ ∈ A ∧ a₂ ∈ A).card := by
  rw [weightedRepCount_eq_card_filter le_rfl hk, weightedSolFinset_one_eq_image hk,
    Finset.filter_image,
    Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.snd h]

/-- Lower bound on `weightedRepCount A 1 k n` from any finite set `S` of second coordinates
`a₂ ∈ A` with `k * a₂ ≤ n` and `n - k * a₂ ∈ A`, for `1 ≤ k`. -/
theorem card_le_weightedRepCount_one {A : Set ℕ} {k : ℕ} (hk : 1 ≤ k) {n : ℕ} {S : Finset ℕ}
    (hS : ∀ a₂ ∈ S, k * a₂ ≤ n ∧ n - k * a₂ ∈ A ∧ a₂ ∈ A) :
    S.card ≤ weightedRepCount A 1 k n := by
  classical
  rw [weightedRepCount_one_eq_card_filter_Iic hk]
  refine Finset.card_le_card fun a₂ ha₂ ↦ ?_
  obtain ⟨hle, h1, h2⟩ := hS a₂ ha₂
  refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ((Nat.le_div_iff_mul_le hk).mpr ?_), h1, h2⟩
  rwa [mul_comm]

end WeightedRepCount

/-! ### 3. Characteristic function $\chi_A$ and prefix counting bridge -/

section CharNat

/-- Natural-valued characteristic function `charNat A t = A.indicator 1 t` taking value `1` on `A`
and `0` on `Aᶜ`. -/
noncomputable def charNat (A : Set ℕ) (t : ℕ) : ℕ :=
  A.indicator 1 t

/-- Definitional unfolding of `charNat`. -/
theorem charNat_def (A : Set ℕ) (t : ℕ) :
    charNat A t = A.indicator 1 t := rfl

@[simp, grind =]
theorem charNat_of_mem {A : Set ℕ} {t : ℕ} (ht : t ∈ A) :
    charNat A t = 1 := by
  simp [charNat_def, ht]

@[simp, grind =]
theorem charNat_of_notMem {A : Set ℕ} {t : ℕ} (ht : t ∉ A) :
    charNat A t = 0 := by
  simp [charNat_def, ht]

/-- The characteristic function of `∅` is identically `0`. -/
theorem charNat_empty (t : ℕ) : charNat (∅ : Set ℕ) t = 0 := by
  simp

/-- The characteristic function of `Set.univ` is identically `1`. -/
theorem charNat_univ (t : ℕ) : charNat (Set.univ : Set ℕ) t = 1 := by
  simp

/-- Universal upper bound `charNat A t ≤ 1`. -/
theorem charNat_le_one (A : Set ℕ) (t : ℕ) :
    charNat A t ≤ 1 := by
  by_cases ht : t ∈ A <;> simp [ht]

/-- `charNat A t = 1` holds if and only if `t ∈ A`. -/
theorem charNat_eq_one_iff {A : Set ℕ} {t : ℕ} :
    charNat A t = 1 ↔ t ∈ A := by
  by_cases ht : t ∈ A <;> simp [ht]

/-- `charNat A t = 0` holds if and only if `t ∉ A`. -/
theorem charNat_eq_zero_iff {A : Set ℕ} {t : ℕ} :
    charNat A t = 0 ↔ t ∉ A := by
  by_cases ht : t ∈ A <;> simp [ht]

@[simp, grind =]
theorem charNat_compl_add (A : Set ℕ) (t : ℕ) :
    charNat Aᶜ t + charNat A t = 1 := by
  by_cases ht : t ∈ A <;> simp [ht]

/-- Complement partition identity `charNat A t + charNat Aᶜ t = 1`. -/
theorem charNat_add_charNat_compl (A : Set ℕ) (t : ℕ) :
    charNat A t + charNat Aᶜ t = 1 := by
  by_cases ht : t ∈ A <;> simp [ht]

/-- Product of characteristic values `charNat A a * charNat A b` as an `if`-expression. -/
theorem charNat_mul_charNat (A : Set ℕ) (a b : ℕ) [Decidable (a ∈ A ∧ b ∈ A)] :
    charNat A a * charNat A b = if a ∈ A ∧ b ∈ A then 1 else 0 := by
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha, hb]

/-- Subtraction-free complement-product identity in `ℕ`:
`charNat Aᶜ a * charNat Aᶜ b + charNat A a + charNat A b = 1 + charNat A a * charNat A b`. -/
theorem charNat_compl_mul_charNat_compl_add (A : Set ℕ) (a b : ℕ) :
    charNat Aᶜ a * charNat Aᶜ b + charNat A a + charNat A b =
      1 + charNat A a * charNat A b := by
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha, hb]

/-- Sum-of-products formula for `weightedRepCount` over `weightedSolFinset` when
`1 ≤ k₁` and `1 ≤ k₂`. -/
theorem weightedRepCount_eq_sum_charNat {A : Set ℕ} {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (n : ℕ) :
    weightedRepCount A k₁ k₂ n =
      ∑ p ∈ weightedSolFinset k₁ k₂ n, charNat A p.1 * charNat A p.2 := by
  classical
  rw [weightedRepCount_eq_card_filter hk₁ hk₂, Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [charNat_mul_charNat]

/-- Single-variable sum-of-products formula for `weightedRepCount A 1 k n` over
`Finset.Iic (n / k)` when `1 ≤ k`. -/
theorem weightedRepCount_one_eq_sum_charNat {A : Set ℕ} {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    weightedRepCount A 1 k n =
      ∑ a₂ ∈ Finset.Iic (n / k), charNat A (n - k * a₂) * charNat A a₂ := by
  rw [weightedRepCount_eq_sum_charNat le_rfl hk, sum_weightedSolFinset_one hk]

/-- Prefix sum of `charNat C` over `Finset.Iic x` equals the prefix counting function
`C.natCount x = #(C ∩ [0, x])`. -/
theorem sum_Iic_charNat_eq_natCount (C : Set ℕ) (x : ℕ) :
    ∑ t ∈ Finset.Iic x, charNat C t = C.natCount x := by
  classical
  rw [natCount_eq_sum_indicator]
  have hrange : Finset.Iic x = Finset.range (x + 1) := by
    ext t
    simp
  rw [hrange]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ht : t ∈ C <;> simp [ht]

/-- Positivity characterization `0 < C.natCount x ↔ ∃ a ∈ C, a ≤ x`. -/
theorem natCount_pos_iff {C : Set ℕ} {x : ℕ} :
    0 < C.natCount x ↔ ∃ a ∈ C, a ≤ x := by
  constructor
  · intro hpos
    rw [← sum_Iic_charNat_eq_natCount, Nat.pos_iff_ne_zero] at hpos
    obtain ⟨a, haIic, hchar⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
    exact ⟨a, by_contra fun haC ↦ hchar (charNat_of_notMem haC), Finset.mem_Iic.mp haIic⟩
  · rintro ⟨a, haC, hax⟩
    exact natCount_pos_of_mem_le haC hax

end CharNat

end Papers.arxiv_2306_16025
