module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananthan Nambiar, Chao Pan, Vishal Rana,
   Mahdi Cheraghchi, João Ribeiro, Sergei Maslov, Olgica Milenkovic, "Semi-Quantitative Group
   Testing for Efficient and Accurate qPCR Screening of Pathogens with a Wide Range of Loads",
   arXiv:2307.16352 (v2), https://arxiv.org/abs/2307.16352v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16352.Defs
public import PaperLib.Combinatorics.BooleanFunction.SpreadThreshold

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum

/-!
# Probabilistic Expected-Test and Cost Analysis for Semi-Quantitative Group Testing

Probabilistic expected-test counts, correlation bounds, zero-error nonadaptive binary decoding,
variable-load counterexamples, and Hwang-type dilution limits and conditional expectations for
`arXiv:2307.16352v2`.

## Main declarations

- **Dorfman and binary double-pooling expectations**: `dorfman_expectedTests`,
  `doublePool_expectedTests_of_orthogonal`, `exists_isOrthogonalPartitionPair_square`,
  `doublePool_expectedTests_ge`, `doublePool_perm_counterexample`,
  `doublePool_expectedTests_perm_avg_gt`.
- **Binary-index nonadaptive group testing**: `binaryIndexScheme`, `binaryIndexScheme_pools`,
  `binaryIndexScheme_decode`, `binaryIndexScheme_unique_decode`,
  `binaryIndexScheme_notMem_errorSet`.
- **Variable viral-load normalization witness**: `variableLoad_eq_counterexample`.
- **Hwang-type dilution limits, conditional expectations, and expected cost**: `tendsto_hwangTPR1`,
  `tendsto_hwangTPR2`, `hwangTPR2Dilute_zero_dilute`, `sum_choose_mul_eq`,
  `sum_choose_ge_two_eq`, `sum_choose_ge_two_pos`, `hwangCondInfectionsGeTwo_eq_ratio`,
  `hwangSQGTExpectedCost_eq_binom_sum`, `hwangSQGTExpectedCost_zero_dilution`.

## Source correspondence

- Supplementary Information (`Analysis of GT models`): exact Dorfman expected test count, exact
  double-pooling expected test count for orthogonal partition pairs, explicit square-grid
  orthogonal partition construction, Harris correlation lower bound for arbitrary partition pairs,
  and strict excess of independent uniform random permutations over the orthogonal formula.
- Supplementary Information (`Probabilistic SQGT with variable viral load`): explicit zero-error
  `⌈log₂ g⌉`-test binary-index nonadaptive scheme for single-infection pools, and witness
  separating the normalized per-individual expectation from the unnormalized displayed formula.
- Supplementary Information (`Extension of Hwang's model to SQGT`): asymptotic limits of `TPR₁`
  and `TPR₂`, undiluted limit of `TPR₂`, binomial tail identity, and conditional expected
  infections given at least two infections.

## Formalization Notes

- In Supplementary Information (`Analysis of GT models`), the closed-form double-pooling formula
  `2 / g + p + (1 - p) * (1 - (1 - p) ^ (g - 1)) ^ 2` holds with equality for orthogonal
  partition pairs (`doublePool_expectedTests_of_orthogonal`, realized on square grids by
  `exists_isOrthogonalPartitionPair_square`) and serves as a universal lower bound via Harris's
  correlation inequality (`doublePool_expectedTests_ge`), whereas averaging over two independent
  uniform random permutations yields a strictly larger expectation whenever `1 ≤ m`, `2 ≤ g`,
  and `p ∈ (0, 1)` (`doublePool_perm_counterexample`, `doublePool_expectedTests_perm_avg_gt`).
- In Supplementary Information (`Probabilistic SQGT with variable viral load`), the displayed
  formula omits the `1 / g` normalization on the score-`1` pool test term `⌈log₂ g⌉`, giving
  `5 / 4` instead of `1` at `g = 2`, `p₁ = 1 / 2`, `p₂ = 0` (`variableLoad_eq_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2307_16352

/-! ### Dorfman Single-Pooling Expected Test Count -/

section DorfmanExpectedTests

private lemma nonempty_inter_iff_mem_hittingFamily {X : Type*} [DecidableEq X]
    (S A : Finset X) :
    (S ∩ A).Nonempty ↔ A ∈ BooleanFunction.hittingFamily S := by
  rw [BooleanFunction.mem_hittingFamily_iff]
  constructor
  · rintro ⟨x, hx⟩
    rw [Finset.mem_inter] at hx
    exact ⟨x, hx.1, hx.2⟩
  · rintro ⟨x, hxS, hxA⟩
    exact ⟨x, Finset.mem_inter.mpr ⟨hxS, hxA⟩⟩

/-- Expected total number of tests performed by noiseless Dorfman single-pooling on `m` groups of
size `g > 0` under i.i.d. infection probability `p`. -/
theorem dorfman_expectedTests (m g : ℕ) (hg : 0 < g) (π : Equiv.Perm (Fin (m * g))) (p : ℝ) :
    ∑ A : Finset (Fin (m * g)),
        BooleanFunction.pBiasedWeight p A * (dorfmanTestCount m g hg π A : ℝ) =
      (m : ℝ) * (g : ℝ) * (1 / (g : ℝ) + 1 - (1 - p) ^ g) := by
  classical
  have hCount : ∀ A : Finset (Fin (m * g)),
      BooleanFunction.pBiasedWeight p A * (dorfmanTestCount m g hg π A : ℝ) =
        BooleanFunction.pBiasedWeight p A * (m : ℝ) +
          (g : ℝ) * ∑ i : Fin m,
            if (permGroup m g π i ∩ A).Nonempty then BooleanFunction.pBiasedWeight p A else 0 := by
    intro A
    rw [dorfmanTestCount_eq m g hg π A, Finset.card_filter]
    push_cast
    rw [mul_add, ← mul_assoc, Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
    split_ifs <;> ring
  simp_rw [hCount, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    BooleanFunction.sum_pBiasedWeight_eq_one, one_mul]
  rw [Finset.sum_comm]
  have hHit : ∀ i : Fin m,
      (∑ A : Finset (Fin (m * g)),
        if (permGroup m g π i ∩ A).Nonempty then BooleanFunction.pBiasedWeight p A else 0) =
        1 - (1 - p) ^ g := by
    intro i
    have hCongr : (∑ A : Finset (Fin (m * g)),
        if (permGroup m g π i ∩ A).Nonempty then BooleanFunction.pBiasedWeight p A else 0) =
        ∑ A : Finset (Fin (m * g)),
          if A ∈ BooleanFunction.hittingFamily (permGroup m g π i) then
            BooleanFunction.pBiasedWeight p A
          else 0 :=
      Finset.sum_congr rfl fun A _ ↦
        if_congr (nonempty_inter_iff_mem_hittingFamily (permGroup m g π i) A) rfl rfl
    have hMeas := BooleanFunction.pBiasedMeasure_def p
      (BooleanFunction.hittingFamily (permGroup m g π i))
    rw [hCongr, ← hMeas, BooleanFunction.pBiasedMeasure_hittingFamily, card_permGroup]
  simp_rw [hHit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hgNe : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  field_simp
  ring

end DorfmanExpectedTests

/-! ### Double-Pooling Expected Tests, Orthogonal Grids, and Harris Lower Bound -/

section DoublePoolExpectedTests

private def doublePoolEvent (m g : ℕ) (hg : 0 < g) (π₁ π₂ : Equiv.Perm (Fin (m * g)))
    (u : Fin (m * g)) : Set (Finset (Fin (m * g))) :=
  BooleanFunction.hittingFamily (permGroup m g π₁ (permGroupIndex m g hg π₁ u)) ∩
    BooleanFunction.hittingFamily (permGroup m g π₂ (permGroupIndex m g hg π₂ u))

private lemma doublePoolEvent_def (m g : ℕ) (hg : 0 < g) (π₁ π₂ : Equiv.Perm (Fin (m * g)))
    (u : Fin (m * g)) :
    doublePoolEvent m g hg π₁ π₂ u =
      BooleanFunction.hittingFamily (permGroup m g π₁ (permGroupIndex m g hg π₁ u)) ∩
        BooleanFunction.hittingFamily (permGroup m g π₂ (permGroupIndex m g hg π₂ u)) := rfl

private lemma doublePool_expectedTests_eq_sum_measure (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) (p : ℝ) :
    ∑ A : Finset (Fin (m * g)),
        BooleanFunction.pBiasedWeight p A * (doublePoolTestCount m g hg π₁ π₂ A : ℝ) =
      2 * (m : ℝ) + ∑ u : Fin (m * g),
        BooleanFunction.pBiasedMeasure p (doublePoolEvent m g hg π₁ π₂ u) := by
  classical
  have hCount : ∀ A : Finset (Fin (m * g)),
      BooleanFunction.pBiasedWeight p A * (doublePoolTestCount m g hg π₁ π₂ A : ℝ) =
        BooleanFunction.pBiasedWeight p A * (2 * (m : ℝ)) +
          ∑ u : Fin (m * g),
            if A ∈ doublePoolEvent m g hg π₁ π₂ u then
              BooleanFunction.pBiasedWeight p A
            else 0 := by
    intro A
    rw [doublePoolTestCount_def, doublePoolTotalTests_def, Finset.card_filter]
    push_cast
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hMem : (doublePoolIndividualTest m g hg π₁ π₂
        (fun i ↦ decide (permGroup m g π₁ i ∩ A).Nonempty)
        (fun j ↦ decide (permGroup m g π₂ j ∩ A).Nonempty) u = true) ↔
        A ∈ doublePoolEvent m g hg π₁ π₂ u := by
      rw [doublePoolIndividualTest_iff, doublePoolEvent_def, Set.mem_inter_iff,
        decide_eq_true_eq, decide_eq_true_eq,
        nonempty_inter_iff_mem_hittingFamily, nonempty_inter_iff_mem_hittingFamily]
    by_cases hU : A ∈ doublePoolEvent m g hg π₁ π₂ u
    · simp [hMem.mpr hU, hU]
    · have hFalse : doublePoolIndividualTest m g hg π₁ π₂
          (fun i ↦ decide (permGroup m g π₁ i ∩ A).Nonempty)
          (fun j ↦ decide (permGroup m g π₂ j ∩ A).Nonempty) u = false :=
        Bool.eq_false_iff.mpr (fun ht ↦ hU (hMem.mp ht))
      simp [hFalse, hU]
  have hMeas : (∑ u : Fin (m * g),
      BooleanFunction.pBiasedMeasure p (doublePoolEvent m g hg π₁ π₂ u)) =
      ∑ u : Fin (m * g), ∑ A : Finset (Fin (m * g)),
        if A ∈ doublePoolEvent m g hg π₁ π₂ u then BooleanFunction.pBiasedWeight p A else 0 :=
    Finset.sum_congr rfl fun u _ ↦ BooleanFunction.pBiasedMeasure_def p _
  simp_rw [hCount, Finset.sum_add_distrib, ← Finset.sum_mul,
    BooleanFunction.sum_pBiasedWeight_eq_one, one_mul]
  rw [hMeas, Finset.sum_comm]

private lemma pBiasedMeasure_hittingFamily_inter_eq {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℝ) (T₁ T₂ : Finset X) :
    BooleanFunction.pBiasedMeasure p
        (BooleanFunction.hittingFamily T₁ ∩ BooleanFunction.hittingFamily T₂) =
      1 - ((1 - p) ^ T₁.card + (1 - p) ^ T₂.card - (1 - p) ^ (T₁ ∪ T₂).card) := by
  have hCompl : (BooleanFunction.hittingFamily T₁ ∩ BooleanFunction.hittingFamily T₂)ᶜ =
      {A : Finset X | Disjoint A T₁} ∪ {A : Finset X | Disjoint A T₂} := by
    ext A
    simp only [Set.mem_compl_iff, Set.mem_inter_iff, BooleanFunction.mem_hittingFamily_iff,
      Set.mem_union, Set.mem_ofPred_eq, Finset.disjoint_right]
    constructor
    · intro h
      by_cases h1 : ∃ x ∈ T₁, x ∈ A
      · exact Or.inr fun x hx hxA ↦ h ⟨h1, ⟨x, hx, hxA⟩⟩
      · exact Or.inl fun x hx hxA ↦ h1 ⟨x, hx, hxA⟩
    · rintro (h1 | h2) ⟨⟨x₁, hx₁, hx₁A⟩, ⟨x₂, hx₂, hx₂A⟩⟩
      · exact h1 hx₁ hx₁A
      · exact h2 hx₂ hx₂A
  have hInter : {A : Finset X | Disjoint A T₁} ∩ {A : Finset X | Disjoint A T₂} =
      {A : Finset X | Disjoint A (T₁ ∪ T₂)} := by
    ext A
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.disjoint_union_right]
  have hC := BooleanFunction.pBiasedMeasure_compl p
    (BooleanFunction.hittingFamily T₁ ∩ BooleanFunction.hittingFamily T₂)
  rw [hCompl] at hC
  have hUnion := BooleanFunction.pBiasedMeasure_union_add_inter p
    {A : Finset X | Disjoint A T₁} {A : Finset X | Disjoint A T₂}
  rw [hInter, BooleanFunction.pBiasedMeasure_disjoint_from,
    BooleanFunction.pBiasedMeasure_disjoint_from,
    BooleanFunction.pBiasedMeasure_disjoint_from] at hUnion
  linarith

private lemma doublePoolEvent_measure_eq (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) (p : ℝ) (u : Fin (m * g)) :
    BooleanFunction.pBiasedMeasure p (doublePoolEvent m g hg π₁ π₂ u) =
      p + (1 - p) * (1 - 2 * (1 - p) ^ (g - 1) +
        (1 - p) ^ (2 * (g - 1) -
          ((permGroup m g π₁ (permGroupIndex m g hg π₁ u)).erase u ∩
            (permGroup m g π₂ (permGroupIndex m g hg π₂ u)).erase u).card)) := by
  let T₁ := permGroup m g π₁ (permGroupIndex m g hg π₁ u)
  let T₂ := permGroup m g π₂ (permGroupIndex m g hg π₂ u)
  let S₁ := T₁.erase u
  let S₂ := T₂.erase u
  have hu₁ : u ∈ T₁ := mem_permGroup_self hg π₁ u
  have hu₂ : u ∈ T₂ := mem_permGroup_self hg π₂ u
  have hCard₁ : T₁.card = g := card_permGroup m g π₁ _
  have hCard₂ : T₂.card = g := card_permGroup m g π₂ _
  have hS₁ : S₁.card = g - 1 := by
    rw [Finset.card_erase_of_mem hu₁, hCard₁]
  have hS₂ : S₂.card = g - 1 := by
    rw [Finset.card_erase_of_mem hu₂, hCard₂]
  have hInterT : T₁ ∩ T₂ = insert u (S₁ ∩ S₂) := by
    ext x
    simp only [S₁, S₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hx₁, hx₂⟩
      by_cases hxu : x = u
      · exact Or.inl hxu
      · exact Or.inr ⟨⟨hxu, hx₁⟩, ⟨hxu, hx₂⟩⟩
    · rintro (rfl | ⟨⟨_, hx₁⟩, ⟨_, hx₂⟩⟩)
      · exact ⟨hu₁, hu₂⟩
      · exact ⟨hx₁, hx₂⟩
  have huNotInter : u ∉ S₁ ∩ S₂ := by
    simp [S₁]
  have hCardInter : (T₁ ∩ T₂).card = (S₁ ∩ S₂).card + 1 := by
    rw [hInterT, Finset.card_insert_of_notMem huNotInter]
  have hInterLe : (S₁ ∩ S₂).card ≤ g - 1 := by
    calc (S₁ ∩ S₂).card
        ≤ S₁.card := Finset.card_le_card Finset.inter_subset_left
      _ = g - 1 := hS₁
  have hUnionCard : (T₁ ∪ T₂).card = (2 * (g - 1) - (S₁ ∩ S₂).card) + 1 := by
    have hUI := Finset.card_union_add_card_inter T₁ T₂
    rw [hCard₁, hCard₂, hCardInter] at hUI
    omega
  rw [doublePoolEvent_def, pBiasedMeasure_hittingFamily_inter_eq, hCard₁, hCard₂, hUnionCard]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hg
  have hkPred : g - 1 = k := by omega
  have hPowG : (1 - p) ^ g = (1 - p) * (1 - p) ^ k := by
    rw [hk, pow_succ']
  rw [hkPred, hPowG, pow_succ']
  dsimp only [S₁, S₂, T₁, T₂]
  ring

/-- Expected total number of tests performed by noiseless binary double-pooling on an orthogonal
partition pair `(π₁, π₂)`. -/
theorem doublePool_expectedTests_of_orthogonal (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) (hOrth : IsOrthogonalPartitionPair π₁ π₂) (p : ℝ) :
    ∑ A : Finset (Fin (m * g)),
        BooleanFunction.pBiasedWeight p A * (doublePoolTestCount m g hg π₁ π₂ A : ℝ) =
      (m : ℝ) * (g : ℝ) * (2 / (g : ℝ) + p + (1 - p) * (1 - (1 - p) ^ (g - 1)) ^ 2) := by
  rw [doublePool_expectedTests_eq_sum_measure]
  have hTerm : ∀ u : Fin (m * g),
      BooleanFunction.pBiasedMeasure p (doublePoolEvent m g hg π₁ π₂ u) =
        p + (1 - p) * (1 - (1 - p) ^ (g - 1)) ^ 2 := by
    intro u
    rw [doublePoolEvent_measure_eq]
    have hLe : ((permGroup m g π₁ (permGroupIndex m g hg π₁ u)).erase u ∩
        (permGroup m g π₂ (permGroupIndex m g hg π₂ u)).erase u).card = 0 := by
      have hT := (isOrthogonalPartitionPair_iff π₁ π₂).mp hOrth
        (permGroupIndex m g hg π₁ u) (permGroupIndex m g hg π₂ u)
      have hSub : insert u ((permGroup m g π₁ (permGroupIndex m g hg π₁ u)).erase u ∩
          (permGroup m g π₂ (permGroupIndex m g hg π₂ u)).erase u) ⊆
          permGroup m g π₁ (permGroupIndex m g hg π₁ u) ∩
            permGroup m g π₂ (permGroupIndex m g hg π₂ u) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_erase] at hx ⊢
        rcases hx with rfl | ⟨⟨_, hx₁⟩, ⟨_, hx₂⟩⟩
        · exact ⟨mem_permGroup_self hg π₁ _, mem_permGroup_self hg π₂ _⟩
        · exact ⟨hx₁, hx₂⟩
      have hNot : u ∉ (permGroup m g π₁ (permGroupIndex m g hg π₁ u)).erase u ∩
          (permGroup m g π₂ (permGroupIndex m g hg π₂ u)).erase u := by
        simp
      have hCard := (Finset.card_le_card hSub).trans hT
      rw [Finset.card_insert_of_notMem hNot] at hCard
      omega
    rw [hLe, Nat.sub_zero, show 2 * (g - 1) = (g - 1) + (g - 1) by omega, pow_add]
    ring
  simp_rw [hTerm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hgNe : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  push_cast
  field_simp
  ring

private def squareTransposeFun (g : ℕ) (x : Fin (g * g)) : Fin (g * g) :=
  ⟨(x.val % g) * g + x.val / g, by
    have hgPos : 0 < g := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 x
    have hMod : x.val % g < g := Nat.mod_lt _ hgPos
    have hDiv : x.val / g < g := (Nat.div_lt_iff_lt_mul hgPos).mpr x.isLt
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hDiv ((x.val % g) * g))
      ((Nat.succ_mul (x.val % g) g).symm ▸ Nat.mul_le_mul_right g hMod)⟩

private lemma squareTransposeFun_involutive (g : ℕ) (x : Fin (g * g)) :
    squareTransposeFun g (squareTransposeFun g x) = x := by
  have hgPos : 0 < g := Nat.pos_of_ne_zero fun h ↦ by subst h; exact Fin.elim0 x
  have hDivLt : x.val / g < g := (Nat.div_lt_iff_lt_mul hgPos).mpr x.isLt
  ext
  simp only [squareTransposeFun]
  have hMod : ((x.val % g) * g + x.val / g) % g = x.val / g := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hDivLt]
  have hDiv : ((x.val % g) * g + x.val / g) / g = x.val % g := by
    rw [Nat.mul_comm, Nat.mul_add_div hgPos, Nat.div_eq_of_lt hDivLt, add_zero]
  rw [hMod, hDiv, Nat.div_add_mod']

private def squareTransposePerm (g : ℕ) : Equiv.Perm (Fin (g * g)) where
  toFun := squareTransposeFun g
  invFun := squareTransposeFun g
  left_inv := squareTransposeFun_involutive g
  right_inv := squareTransposeFun_involutive g

/-- For every `g : ℕ`, explicit row and column permutations on `Fin (g * g)` form an orthogonal
partition pair. -/
theorem exists_isOrthogonalPartitionPair_square (g : ℕ) :
    ∃ π₁ π₂ : Equiv.Perm (Fin (g * g)), IsOrthogonalPartitionPair π₁ π₂ := by
  refine ⟨Equiv.refl (Fin (g * g)), squareTransposePerm g, ?_⟩
  rw [isOrthogonalPartitionPair_iff]
  intro i j
  rw [Finset.card_le_one]
  intro u hu v hv
  rw [Finset.mem_inter, mem_permGroup_iff, mem_permGroup_iff] at hu hv
  rcases hu with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩
  rcases hv with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩
  have hgPos : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦ by
    subst hg0
    exact Fin.elim0 u
  have hRowU : u.val = i.val * g + a₁.val := by
    simpa using ha₁
  have hRowV : v.val = i.val * g + a₂.val := by
    simpa using ha₂
  have hTrans : ∀ (k : Fin g) (x : Fin (g * g)),
      ((squareTransposePerm g).symm x).val = j.val * g + k.val →
      x.val = k.val * g + j.val := by
    intro k x hx
    have hx' : x = squareTransposePerm g ((squareTransposePerm g).symm x) :=
      (Equiv.apply_symm_apply (squareTransposePerm g) x).symm
    rw [hx']
    change (squareTransposeFun g ((squareTransposePerm g).symm x)).val = k.val * g + j.val
    simp only [squareTransposeFun, hx]
    have hMod : (j.val * g + k.val) % g = k.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
    have hDiv : (j.val * g + k.val) / g = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hgPos, Nat.div_eq_of_lt k.isLt, add_zero]
    rw [hMod, hDiv]
  have hColU : u.val = b₁.val * g + j.val := hTrans b₁ u hb₁
  have hColV : v.val = b₂.val * g + j.val := hTrans b₂ v hb₂
  have ha₁Eq : a₁.val = j.val := by
    have hMod1 : u.val % g = a₁.val := by
      rw [hRowU, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a₁.isLt]
    have hMod2 : u.val % g = j.val := by
      rw [hColU, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    exact hMod1.symm.trans hMod2
  have ha₂Eq : a₂.val = j.val := by
    have hMod1 : v.val % g = a₂.val := by
      rw [hRowV, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a₂.isLt]
    have hMod2 : v.val % g = j.val := by
      rw [hColV, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    exact hMod1.symm.trans hMod2
  exact Fin.ext (by rw [hRowU, hRowV, ha₁Eq, ha₂Eq])

private lemma pBiasedMeasure_principalUpper_singleton_union {X : Type*} [Fintype X] [DecidableEq X]
    (p : ℝ) (u : X) (ℱ : Set (Finset X)) (hIndep : ∀ A : Finset X, insert u A ∈ ℱ ↔ A ∈ ℱ) :
    BooleanFunction.pBiasedMeasure p (BooleanFunction.principalUpper {u} ∪ ℱ) =
      p + (1 - p) * BooleanFunction.pBiasedMeasure p ℱ := by
  have hCond : BooleanFunction.pBiasedCondMeasure p ℱ {u} = BooleanFunction.pBiasedMeasure p ℱ := by
    rw [BooleanFunction.pBiasedCondMeasure_def]
    congr 1
    ext A
    simp only [Set.mem_ofPred_eq, Finset.union_singleton]
    exact hIndep A
  have hMulPow := BooleanFunction.pBiasedCondMeasure_mul_pow p ℱ {u}
  rw [hCond, Finset.card_singleton, pow_one] at hMulPow
  have hInter : {A : Finset X | A ∈ ℱ ∧ {u} ⊆ A} = BooleanFunction.principalUpper {u} ∩ ℱ := by
    ext A
    simp [and_comm]
  rw [hInter] at hMulPow
  have hUnion := BooleanFunction.pBiasedMeasure_union_add_inter p
    (BooleanFunction.principalUpper {u}) ℱ
  rw [BooleanFunction.pBiasedMeasure_principalUpper, Finset.card_singleton, pow_one,
    ← hMulPow] at hUnion
  linarith

/-- For any partition pair `(π₁, π₂)` and `p ∈ [0, 1]`, the expected number of tests in binary
double-pooling is bounded below by the orthogonal-partition expectation via Harris's correlation
inequality. -/
theorem doublePool_expectedTests_ge (m g : ℕ) (hg : 0 < g)
    (π₁ π₂ : Equiv.Perm (Fin (m * g))) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (m : ℝ) * (g : ℝ) * (2 / (g : ℝ) + p + (1 - p) * (1 - (1 - p) ^ (g - 1)) ^ 2) ≤
      ∑ A : Finset (Fin (m * g)),
        BooleanFunction.pBiasedWeight p A * (doublePoolTestCount m g hg π₁ π₂ A : ℝ) := by
  rw [doublePool_expectedTests_eq_sum_measure]
  have hTerm : ∀ u : Fin (m * g),
      p + (1 - p) * (1 - (1 - p) ^ (g - 1)) ^ 2 ≤
        BooleanFunction.pBiasedMeasure p (doublePoolEvent m g hg π₁ π₂ u) := by
    intro u
    let T₁ := permGroup m g π₁ (permGroupIndex m g hg π₁ u)
    let T₂ := permGroup m g π₂ (permGroupIndex m g hg π₂ u)
    let S₁ := T₁.erase u
    let S₂ := T₂.erase u
    have hu₁ : u ∈ T₁ := mem_permGroup_self hg π₁ u
    have hu₂ : u ∈ T₂ := mem_permGroup_self hg π₂ u
    have hEventEq : doublePoolEvent m g hg π₁ π₂ u =
        BooleanFunction.principalUpper {u} ∪
          (BooleanFunction.hittingFamily S₁ ∩ BooleanFunction.hittingFamily S₂) := by
      ext A
      simp only [doublePoolEvent_def, Set.mem_inter_iff, Set.mem_union,
        BooleanFunction.mem_principalUpper_iff, Finset.singleton_subset_iff,
        BooleanFunction.mem_hittingFamily_iff, S₁, S₂, Finset.mem_erase]
      constructor
      · rintro ⟨⟨x₁, hx₁T, hx₁A⟩, ⟨x₂, hx₂T, hx₂A⟩⟩
        by_cases hMem : u ∈ A
        · exact Or.inl hMem
        · refine Or.inr ⟨⟨x₁, ⟨fun hEq ↦ hMem (hEq ▸ hx₁A), hx₁T⟩, hx₁A⟩,
            ⟨x₂, ⟨fun hEq ↦ hMem (hEq ▸ hx₂A), hx₂T⟩, hx₂A⟩⟩
      · rintro (hMem | ⟨⟨x₁, ⟨_, hx₁T⟩, hx₁A⟩, ⟨x₂, ⟨_, hx₂T⟩, hx₂A⟩⟩)
        · exact ⟨⟨u, hu₁, hMem⟩, ⟨u, hu₂, hMem⟩⟩
        · exact ⟨⟨x₁, hx₁T, hx₁A⟩, ⟨x₂, hx₂T, hx₂A⟩⟩
    have hIndep : ∀ A : Finset (Fin (m * g)),
        insert u A ∈ (BooleanFunction.hittingFamily S₁ ∩ BooleanFunction.hittingFamily S₂) ↔
          A ∈ (BooleanFunction.hittingFamily S₁ ∩ BooleanFunction.hittingFamily S₂) := by
      intro A
      simp only [Set.mem_inter_iff, BooleanFunction.mem_hittingFamily_iff, Finset.mem_insert,
        S₁, S₂, Finset.mem_erase]
      constructor
      · rintro ⟨⟨x₁, ⟨hx₁u, hx₁T⟩, rfl | hx₁A⟩, ⟨x₂, ⟨hx₂u, hx₂T⟩, rfl | hx₂A⟩⟩
        · exact absurd rfl hx₁u
        · exact absurd rfl hx₁u
        · exact absurd rfl hx₂u
        · exact ⟨⟨x₁, ⟨hx₁u, hx₁T⟩, hx₁A⟩, ⟨x₂, ⟨hx₂u, hx₂T⟩, hx₂A⟩⟩
      · rintro ⟨⟨x₁, hx₁, hx₁A⟩, ⟨x₂, hx₂, hx₂A⟩⟩
        exact ⟨⟨x₁, hx₁, Or.inr hx₁A⟩, ⟨x₂, hx₂, Or.inr hx₂A⟩⟩
    rw [hEventEq, pBiasedMeasure_principalUpper_singleton_union p u _ hIndep]
    have hHarris := BooleanFunction.pBiasedMeasure_mul_le_pBiasedMeasure_inter
      (BooleanFunction.isUpperSet_hittingFamily S₁)
      (BooleanFunction.isUpperSet_hittingFamily S₂) hp
    rw [BooleanFunction.pBiasedMeasure_hittingFamily,
      BooleanFunction.pBiasedMeasure_hittingFamily,
      Finset.card_erase_of_mem hu₁, Finset.card_erase_of_mem hu₂,
      card_permGroup, card_permGroup, ← sq] at hHarris
    have hOneSub : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
    linarith [mul_le_mul_of_nonneg_left hHarris hOneSub]
  have hSumLe : (m * g : ℕ) * (p + (1 - p) * (1 - (1 - p) ^ (g - 1)) ^ 2) ≤
      ∑ u : Fin (m * g), BooleanFunction.pBiasedMeasure p (doublePoolEvent m g hg π₁ π₂ u) := by
    have hConst : (∑ _u : Fin (m * g), (p + (1 - p) * (1 - (1 - p) ^ (g - 1)) ^ 2)) =
        (m * g : ℕ) * (p + (1 - p) * (1 - (1 - p) ^ (g - 1)) ^ 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hConst]
    exact Finset.sum_le_sum fun u _ ↦ hTerm u
  have hgNe : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hEq : (m : ℝ) * (g : ℝ) * (2 / (g : ℝ) + p + (1 - p) * (1 - (1 - p) ^ (g - 1)) ^ 2) =
      2 * (m : ℝ) + (m * g : ℕ) * (p + (1 - p) * (1 - (1 - p) ^ (g - 1)) ^ 2) := by
    push_cast
    field_simp
    ring
  linarith

/-- For `1 ≤ m`, `2 ≤ g`, and `p ∈ (0, 1)`, the uniform average over `Equiv.Perm (Fin (m * g)) ×
Equiv.Perm (Fin (m * g))` of the double-pooling expected test count is strictly greater than the
orthogonal-partition expectation. -/
theorem doublePool_expectedTests_perm_avg_gt {m g : ℕ} (hm : 1 ≤ m) (hg : 2 ≤ g)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (m : ℝ) * (g : ℝ) * (2 / (g : ℝ) + p + (1 - p) * (1 - (1 - p) ^ (g - 1)) ^ 2) <
      (∑ π : Equiv.Perm (Fin (m * g)) × Equiv.Perm (Fin (m * g)),
        ∑ A : Finset (Fin (m * g)),
          BooleanFunction.pBiasedWeight p A *
            (doublePoolTestCount m g (Nat.lt_of_lt_of_le Nat.zero_lt_two hg)
              π.1 π.2 A : ℝ)) /
        (Fintype.card (Equiv.Perm (Fin (m * g)) × Equiv.Perm (Fin (m * g))) : ℝ) := by
  let hgPos : 0 < g := Nat.lt_of_lt_of_le Nat.zero_lt_two hg
  let f : Equiv.Perm (Fin (m * g)) × Equiv.Perm (Fin (m * g)) → ℝ := fun π ↦
    ∑ A : Finset (Fin (m * g)),
      BooleanFunction.pBiasedWeight p A * (doublePoolTestCount m g hgPos π.1 π.2 A : ℝ)
  let C : ℝ :=
    (m : ℝ) * (g : ℝ) * (2 / (g : ℝ) + p + (1 - p) * (1 - (1 - p) ^ (g - 1)) ^ 2)
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have hGe : ∀ π, C ≤ f π := fun π ↦ doublePool_expectedTests_ge m g hgPos π.1 π.2 hpIcc
  let π₀ : Equiv.Perm (Fin (m * g)) × Equiv.Perm (Fin (m * g)) := (1, 1)
  have hStrict : C < f π₀ := by
    dsimp [f, C, π₀]
    rw [doublePool_expectedTests_eq_sum_measure]
    have hmgPos : 0 < m * g := Nat.mul_pos hm hgPos
    let u₀ : Fin (m * g) := ⟨0, hmgPos⟩
    have hTermGe : ∀ u : Fin (m * g),
        p + (1 - p) * (1 - (1 - p) ^ (g - 1)) ^ 2 ≤
          BooleanFunction.pBiasedMeasure p (doublePoolEvent m g hgPos 1 1 u) := by
      intro u
      rw [doublePoolEvent_measure_eq]
      have hOneSub0 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
      have hOneSub1 : 1 - p ≤ 1 := by linarith [hp.1]
      have hPowLe : (1 - p) ^ (2 * (g - 1)) ≤
          (1 - p) ^ (2 * (g - 1) -
            ((permGroup m g 1 (permGroupIndex m g hgPos 1 u)).erase u ∩
              (permGroup m g 1 (permGroupIndex m g hgPos 1 u)).erase u).card) :=
        pow_le_pow_of_le_one hOneSub0 hOneSub1 (Nat.sub_le _ _)
      have hSq : (1 - (1 - p) ^ (g - 1)) ^ 2 =
          1 - 2 * (1 - p) ^ (g - 1) + (1 - p) ^ (2 * (g - 1)) := by
        rw [show 2 * (g - 1) = (g - 1) + (g - 1) by omega, pow_add]
        ring
      rw [hSq]
      linarith [mul_le_mul_of_nonneg_left hPowLe hOneSub0]
    have hU₀ : p + (1 - p) * (1 - (1 - p) ^ (g - 1)) ^ 2 <
        BooleanFunction.pBiasedMeasure p (doublePoolEvent m g hgPos 1 1 u₀) := by
      rw [doublePoolEvent_measure_eq, Finset.inter_self,
        Finset.card_erase_of_mem (mem_permGroup_self hgPos 1 u₀), card_permGroup]
      have hSub : 2 * (g - 1) - (g - 1) = g - 1 := by omega
      rw [hSub]
      have hOneSubPos : 0 < 1 - p := sub_pos.mpr hp.2
      have hOneSubLt : 1 - p < 1 := by linarith [hp.1]
      have hg1Pos : 0 < g - 1 := Nat.sub_pos_of_lt hg
      have hPowLt : (1 - p) ^ (2 * (g - 1)) < (1 - p) ^ (g - 1) := by
        have hLt : g - 1 < 2 * (g - 1) := by omega
        exact pow_lt_pow_right_of_lt_one₀ hOneSubPos hOneSubLt hLt
      have hSq : (1 - (1 - p) ^ (g - 1)) ^ 2 =
          1 - 2 * (1 - p) ^ (g - 1) + (1 - p) ^ (2 * (g - 1)) := by
        rw [show 2 * (g - 1) = (g - 1) + (g - 1) by omega, pow_add]
        ring
      rw [hSq]
      linarith [mul_lt_mul_of_pos_left hPowLt hOneSubPos]
    have hSumGt : (m * g : ℕ) * (p + (1 - p) * (1 - (1 - p) ^ (g - 1)) ^ 2) <
        ∑ u : Fin (m * g), BooleanFunction.pBiasedMeasure p (doublePoolEvent m g hgPos 1 1 u) := by
      have hRest : ∑ u ∈ Finset.univ.erase u₀, (p + (1 - p) * (1 - (1 - p) ^ (g - 1)) ^ 2) ≤
          ∑ u ∈ Finset.univ.erase u₀,
            BooleanFunction.pBiasedMeasure p (doublePoolEvent m g hgPos 1 1 u) :=
        Finset.sum_le_sum fun u _ ↦ hTermGe u
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₀)]
      have hConst : (∑ _u ∈ Finset.univ.erase u₀,
          (p + (1 - p) * (1 - (1 - p) ^ (g - 1)) ^ 2)) =
          ((m * g : ℕ) - 1 : ℕ) * (p + (1 - p) * (1 - (1 - p) ^ (g - 1)) ^ 2) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hConst] at hRest
      have hCast : (((m * g : ℕ) - 1 : ℕ) : ℝ) = ((m * g : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub hmgPos, Nat.cast_one]
      rw [hCast] at hRest
      linarith
    have hgNe : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hgPos.ne'
    have hEq : (m : ℝ) * (g : ℝ) * (2 / (g : ℝ) + p + (1 - p) * (1 - (1 - p) ^ (g - 1)) ^ 2) =
        2 * (m : ℝ) + (m * g : ℕ) * (p + (1 - p) * (1 - (1 - p) ^ (g - 1)) ^ 2) := by
      push_cast
      field_simp
      ring
    linarith
  have hSumStrict : (Fintype.card (Equiv.Perm (Fin (m * g)) × Equiv.Perm (Fin (m * g))) : ℝ) * C <
      ∑ π : Equiv.Perm (Fin (m * g)) × Equiv.Perm (Fin (m * g)), f π := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ π₀)]
    have hRest : ∑ π ∈ Finset.univ.erase π₀, C ≤ ∑ π ∈ Finset.univ.erase π₀, f π :=
      Finset.sum_le_sum fun π _ ↦ hGe π
    have hCardPos : 0 < Fintype.card (Equiv.Perm (Fin (m * g)) × Equiv.Perm (Fin (m * g))) :=
      Fintype.card_pos
    have hConst : ∑ _π ∈ Finset.univ.erase π₀, C =
        ((Fintype.card (Equiv.Perm (Fin (m * g)) × Equiv.Perm (Fin (m * g))) - 1 : ℕ) : ℝ) * C := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ π₀), Finset.card_univ,
        nsmul_eq_mul]
    rw [hConst, Nat.cast_sub hCardPos, Nat.cast_one] at hRest
    linarith
  have hCardPos : (0 : ℝ) <
      (Fintype.card (Equiv.Perm (Fin (m * g)) × Equiv.Perm (Fin (m * g))) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  exact (lt_div_iff₀ hCardPos).mpr (by simpa [mul_comm] using hSumStrict)

private def flipPairBit (k : Fin 4) : Fin 4 :=
  ⟨if k.val % 2 = 0 then k.val + 1 else k.val - 1, by
    have hk : k.val < 4 := k.isLt
    split_ifs <;> omega⟩

private lemma flipPairBit_ne (k : Fin 4) : flipPairBit k ≠ k := by
  fin_cases k <;> decide

private def pairPartner (π : Equiv.Perm (Fin 4)) (u : Fin 4) : Fin 4 :=
  π (flipPairBit (π.symm u))

private lemma pairPartner_ne (π : Equiv.Perm (Fin 4)) (u : Fin 4) : pairPartner π u ≠ u := by
  intro hEq
  have h1 : flipPairBit (π.symm u) = π.symm u := (Equiv.eq_symm_apply π).mpr hEq
  exact flipPairBit_ne (π.symm u) h1

private lemma pairPartner_mul_left (τ π : Equiv.Perm (Fin 4)) (u : Fin 4) :
    pairPartner (τ * π) (τ u) = τ (pairPartner π u) := by
  change τ (π (flipPairBit ((τ * π).symm (τ u)))) = τ (π (flipPairBit (π.symm u)))
  exact congrArg (fun x ↦ τ (π (flipPairBit x)))
    ((Equiv.symm_apply_eq (τ * π)).mpr (by simp [Equiv.Perm.mul_apply]))

private lemma permGroup_erase_eq_singleton_pairPartner (π : Equiv.Perm (Fin 4)) (u : Fin 4) :
    (permGroup 2 2 π (permGroupIndex 2 2 (by decide) π u)).erase u = {pairPartner π u} := by
  have hCases : ∀ k : Fin 4,
      (flipPairBit k).val = (k.val / 2) * 2 + (1 - k.val % 2) ∧
      k.val = (k.val / 2) * 2 + k.val % 2 := by
    intro k
    fin_cases k <;> decide
  obtain ⟨hFlipVal, hSelfVal⟩ := hCases (π.symm u)
  have hModLt : (π.symm u).val % 2 < 2 := Nat.mod_lt _ (by decide)
  ext v
  rw [Finset.mem_erase, mem_permGroup_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hvu, ⟨j, hj⟩⟩
    have hjLt : j.val < 2 := j.isLt
    have hjVal : j.val = 1 - (π.symm u).val % 2 := by
      by_contra hNe
      have hEqMod : j.val = (π.symm u).val % 2 := by omega
      have hSymm : π.symm v = π.symm u := by
        ext
        rw [hj, hEqMod]
        simp only [val_permGroupIndex]
        exact hSelfVal.symm
      exact hvu (π.symm.injective hSymm)
    have hSymmV : π.symm v = flipPairBit (π.symm u) := by
      ext
      rw [hj, hjVal]
      simp only [val_permGroupIndex]
      exact hFlipVal.symm
    exact (Equiv.symm_apply_eq π).mp hSymmV
  · rintro rfl
    refine ⟨pairPartner_ne π u, ⟨⟨1 - (π.symm u).val % 2, by omega⟩, ?_⟩⟩
    simp only [pairPartner, Equiv.symm_apply_apply, val_permGroupIndex]
    exact hFlipVal

/-- Concrete counterexample on `n = 4` (`m = 2, g = 2`) with `p = 1 / 2`: the uniform average over
`Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)` of the double-pooling expected tests per individual
equals `5 / 3`, differing from the orthogonal-partition formula value `13 / 8`. -/
theorem doublePool_perm_counterexample :
    (∑ π : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4),
      (∑ A : Finset (Fin (2 * 2)),
        BooleanFunction.pBiasedWeight (1 / 2) A *
          (doublePoolTestCount 2 2 (by decide) π.1 π.2 A : ℝ)) / 4) /
      (Fintype.card (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)) : ℝ) = 5 / 3 ∧
    (2 : ℝ) / 2 + 1 / 2 + (1 - 1 / 2) * (1 - (1 - 1 / 2) ^ (2 - 1)) ^ 2 = 13 / 8 ∧
    (5 / 3 : ℝ) ≠ 13 / 8 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  let N : ℝ := (Fintype.card (Equiv.Perm (Fin 4)) : ℝ)
  have hCountConst : ∀ (u : Fin 4) (v₁ v₂ : Fin 4), v₁ ≠ u → v₂ ≠ u →
      (Finset.univ.filter fun π : Equiv.Perm (Fin 4) ↦ pairPartner π u = v₁).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin 4) ↦ pairPartner π u = v₂).card := by
    intro u v₁ v₂ hv₁ hv₂
    let τ : Equiv.Perm (Fin 4) := Equiv.swap v₁ v₂
    have hTauU : τ u = u := Equiv.swap_apply_of_ne_of_ne hv₁.symm hv₂.symm
    refine Finset.card_bij (fun π _ ↦ τ * π) ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      have hMul := pairPartner_mul_left τ π u
      rw [hTauU, hπ] at hMul
      exact hMul.trans (Equiv.swap_apply_left v₁ v₂)
    · intro π₁ _ π₂ _ hEq
      exact mul_left_cancel hEq
    · intro π' hπ'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
      refine ⟨τ⁻¹ * π', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_left τ π'⟩
      have hInvU : τ.symm u = u := (Equiv.symm_apply_eq τ).mpr hTauU.symm
      have hMul := pairPartner_mul_left τ⁻¹ π' u
      change pairPartner (τ⁻¹ * π') (τ.symm u) = τ.symm (pairPartner π' u) at hMul
      rw [hInvU, hπ'] at hMul
      have hSwapInv : τ.symm v₂ = v₁ := by
        simp [τ]
      exact hMul.trans hSwapInv
  have hCountVal : ∀ u v : Fin 4, v ≠ u →
      ((Finset.univ.filter fun π : Equiv.Perm (Fin 4) ↦ pairPartner π u = v).card : ℝ) = N / 3 := by
    intro u v hvu
    have hPart : (∑ w ∈ Finset.univ.erase u,
        (Finset.univ.filter fun π : Equiv.Perm (Fin 4) ↦ pairPartner π u = w).card) =
        Fintype.card (Equiv.Perm (Fin 4)) := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext π
        simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
          true_and, and_true, iff_true]
        exact ⟨pairPartner π u, pairPartner_ne π u, rfl⟩
      · intro w₁ _ w₂ _ hNe
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro π h₁ h₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact hNe (h₁.symm.trans h₂)
    have hAllEq : ∀ w ∈ Finset.univ.erase u,
        (Finset.univ.filter fun π : Equiv.Perm (Fin 4) ↦ pairPartner π u = w).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin 4) ↦ pairPartner π u = v).card := by
      intro w hw
      exact hCountConst u w v (Finset.mem_erase.mp hw).1 hvu
    have hEraseCard : (Finset.univ.erase u).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin]
    rw [Finset.sum_congr rfl hAllEq, Finset.sum_const, hEraseCard, nsmul_eq_mul] at hPart
    have hCast : (3 : ℝ) *
        ((Finset.univ.filter fun π : Equiv.Perm (Fin 4) ↦ pairPartner π u = v).card : ℝ) =
        (Fintype.card (Equiv.Perm (Fin 4)) : ℝ) := by
      exact_mod_cast hPart
    change (3 : ℝ) *
        ((Finset.univ.filter fun π : Equiv.Perm (Fin 4) ↦ pairPartner π u = v).card : ℝ) = N
      at hCast
    linarith
  have hPairSum : ∀ u : Fin 4,
      (∑ π₁ : Equiv.Perm (Fin 4), ∑ π₂ : Equiv.Perm (Fin 4),
        BooleanFunction.pBiasedMeasure (1 / 2) (doublePoolEvent 2 2 (by decide) π₁ π₂ u)) =
      (2 / 3 : ℝ) * N ^ 2 := by
    intro u
    have hTerm : ∀ π₁ π₂ : Equiv.Perm (Fin 4),
        BooleanFunction.pBiasedMeasure (1 / 2) (doublePoolEvent 2 2 (by decide) π₁ π₂ u) =
        (5 / 8 : ℝ) + if pairPartner π₁ u = pairPartner π₂ u then (1 / 8 : ℝ) else 0 := by
      intro π₁ π₂
      rw [doublePoolEvent_measure_eq, permGroup_erase_eq_singleton_pairPartner π₁ u,
        permGroup_erase_eq_singleton_pairPartner π₂ u]
      by_cases hEq : pairPartner π₁ u = pairPartner π₂ u
      · rw [hEq, Finset.inter_self, Finset.card_singleton]
        norm_num
      · have hDisj : ({pairPartner π₁ u} ∩ {pairPartner π₂ u} : Finset (Fin 4)) = ∅ := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
            not_and]
          rintro rfl h2
          exact hEq h2
        rw [hDisj, Finset.card_empty]
        simp [hEq]
        norm_num
    simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hMatch : (∑ π₁ : Equiv.Perm (Fin 4), ∑ π₂ : Equiv.Perm (Fin 4),
        if pairPartner π₁ u = pairPartner π₂ u then (1 / 8 : ℝ) else 0) = (1 / 24 : ℝ) * N ^ 2 := by
      have hDecomp : ∀ π₁ π₂ : Equiv.Perm (Fin 4),
          (if pairPartner π₁ u = pairPartner π₂ u then (1 / 8 : ℝ) else 0) =
          ∑ v ∈ Finset.univ.erase u,
            if pairPartner π₁ u = v ∧ pairPartner π₂ u = v then (1 / 8 : ℝ) else 0 := by
        intro π₁ π₂
        rw [Finset.sum_eq_single (pairPartner π₁ u)]
        · by_cases h12 : pairPartner π₁ u = pairPartner π₂ u
          · simp [h12]
          · simp [h12, Ne.symm h12]
        · intro v _ hNe
          simp [hNe.symm]
        · intro hNot
          exact absurd (Finset.mem_erase.mpr ⟨pairPartner_ne π₁ u, Finset.mem_univ _⟩) hNot
      simp_rw [hDecomp]
      have hSwap1 : ∀ π₁ : Equiv.Perm (Fin 4),
          (∑ π₂ : Equiv.Perm (Fin 4), ∑ v ∈ Finset.univ.erase u,
            if pairPartner π₁ u = v ∧ pairPartner π₂ u = v then (1 / 8 : ℝ) else 0) =
          ∑ v ∈ Finset.univ.erase u, ∑ π₂ : Equiv.Perm (Fin 4),
            if pairPartner π₁ u = v ∧ pairPartner π₂ u = v then (1 / 8 : ℝ) else 0 :=
        fun _ ↦ Finset.sum_comm
      simp_rw [hSwap1]
      rw [Finset.sum_comm]
      have hSwap : (∑ v ∈ Finset.univ.erase u, ∑ π₁ : Equiv.Perm (Fin 4),
          ∑ π₂ : Equiv.Perm (Fin 4),
            if pairPartner π₁ u = v ∧ pairPartner π₂ u = v then (1 / 8 : ℝ) else 0) =
          ∑ v ∈ Finset.univ.erase u,
            ((Finset.univ.filter fun π₁ : Equiv.Perm (Fin 4) ↦ pairPartner π₁ u = v).card : ℝ) *
            ((Finset.univ.filter fun π₂ : Equiv.Perm (Fin 4) ↦ pairPartner π₂ u = v).card : ℝ) *
            (1 / 8 : ℝ) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hInner : ∀ π₁ : Equiv.Perm (Fin 4),
            (∑ π₂ : Equiv.Perm (Fin 4),
              if pairPartner π₁ u = v ∧ pairPartner π₂ u = v then (1 / 8 : ℝ) else 0) =
            (if pairPartner π₁ u = v then (1 : ℝ) else 0) *
              ((Finset.univ.filter fun π₂ : Equiv.Perm (Fin 4) ↦
                pairPartner π₂ u = v).card : ℝ) * (1 / 8 : ℝ) := by
          intro π₁
          by_cases h1 : pairPartner π₁ u = v
          · simp only [h1, true_and, ↓reduceIte, one_mul]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          · simp [h1]
        simp_rw [hInner, ← Finset.sum_mul]
        congr 2
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hSwap]
      have hTermV : ∀ v ∈ Finset.univ.erase u,
          ((Finset.univ.filter fun π₁ : Equiv.Perm (Fin 4) ↦ pairPartner π₁ u = v).card : ℝ) *
          ((Finset.univ.filter fun π₂ : Equiv.Perm (Fin 4) ↦ pairPartner π₂ u = v).card : ℝ) *
          (1 / 8 : ℝ) = (N / 3) * (N / 3) * (1 / 8 : ℝ) := by
        intro v hv
        rw [hCountVal u v (Finset.mem_erase.mp hv).1]
      rw [Finset.sum_congr rfl hTermV, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_fin, nsmul_eq_mul]
      ring
    rw [hMatch]
    change N * (N * (5 / 8 : ℝ)) + (1 / 24 : ℝ) * N ^ 2 = (2 / 3 : ℝ) * N ^ 2
    ring
  have hTotalSum : (∑ π : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4),
      (∑ A : Finset (Fin (2 * 2)),
        BooleanFunction.pBiasedWeight (1 / 2) A *
          (doublePoolTestCount 2 2 (by decide) π.1 π.2 A : ℝ)) / 4) = (5 / 3 : ℝ) * N ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hPi : ∀ π₁ π₂ : Equiv.Perm (Fin 4),
        (∑ A : Finset (Fin (2 * 2)),
          BooleanFunction.pBiasedWeight (1 / 2) A *
            (doublePoolTestCount 2 2 (by decide) π₁ π₂ A : ℝ)) / 4 =
        (1 : ℝ) + (1 / 4 : ℝ) * ∑ u : Fin 4,
          BooleanFunction.pBiasedMeasure (1 / 2) (doublePoolEvent 2 2 (by decide) π₁ π₂ u) := by
      intro π₁ π₂
      rw [doublePool_expectedTests_eq_sum_measure]
      ring
    simp_rw [hPi, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hSwap1 : ∀ π₁ : Equiv.Perm (Fin 4),
        (∑ π₂ : Equiv.Perm (Fin 4), ∑ u : Fin 4,
          BooleanFunction.pBiasedMeasure (1 / 2) (doublePoolEvent 2 2 (by decide) π₁ π₂ u)) =
        ∑ u : Fin 4, ∑ π₂ : Equiv.Perm (Fin 4),
          BooleanFunction.pBiasedMeasure (1 / 2) (doublePoolEvent 2 2 (by decide) π₁ π₂ u) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hSwap1]
    have hSwap2 : (∑ π₁ : Equiv.Perm (Fin 4), ∑ u : Fin 4, ∑ π₂ : Equiv.Perm (Fin 4),
        BooleanFunction.pBiasedMeasure (1 / 2) (doublePoolEvent 2 2 (by decide) π₁ π₂ u)) =
        ∑ u : Fin 4, ∑ π₁ : Equiv.Perm (Fin 4), ∑ π₂ : Equiv.Perm (Fin 4),
          BooleanFunction.pBiasedMeasure (1 / 2) (doublePoolEvent 2 2 (by decide) π₁ π₂ u) :=
      Finset.sum_comm
    have hSwapU : (∑ u : Fin 4, ∑ π₁ : Equiv.Perm (Fin 4), ∑ π₂ : Equiv.Perm (Fin 4),
        BooleanFunction.pBiasedMeasure (1 / 2) (doublePoolEvent 2 2 (by decide) π₁ π₂ u)) =
        (8 / 3 : ℝ) * N ^ 2 := by
      simp_rw [hPairSum]
      simp [Finset.sum_const]
      ring
    rw [hSwap2, hSwapU]
    have hOnes : (∑ _π₁ : Equiv.Perm (Fin 4), ∑ _π₂ : Equiv.Perm (Fin 4), (1 : ℝ)) = N ^ 2 := by
      simp [N, sq]
    rw [hOnes]
    ring
  rw [hTotalSum, Fintype.card_prod, Nat.cast_mul, ← sq]
  have hNNe : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change ((5 / 3 : ℝ) * N ^ 2) / N ^ 2 = 5 / 3
  field_simp

end DoublePoolExpectedTests

/-! ### Binary-Index Nonadaptive Group Testing Scheme -/

section BinaryIndexScheme

/-- Explicit binary-index nonadaptive group testing scheme on `g` individuals using
`⌈log₂ g⌉` pools, where test `t` includes all individuals whose `t`-th binary bit is `1`. -/
def binaryIndexScheme (g : ℕ) : NonadaptiveSQGTScheme g 1 (Nat.clog 2 g) where
  pools t := Finset.univ.filter fun i : Fin g ↦ Nat.testBit i.val t.val
  decode y i := decide (∀ t : Fin (Nat.clog 2 g), Nat.testBit i.val t.val = (y t == 1))

/-- Pool `t` of `binaryIndexScheme g`. -/
@[simp] lemma binaryIndexScheme_pools (g : ℕ) (t : Fin (Nat.clog 2 g)) :
    (binaryIndexScheme g).pools t =
      Finset.univ.filter fun i : Fin g ↦ Nat.testBit i.val t.val := rfl

/-- Decoder of `binaryIndexScheme g`. -/
@[simp] lemma binaryIndexScheme_decode (g : ℕ) (y : Fin (Nat.clog 2 g) → Fin 2) (i : Fin g) :
    (binaryIndexScheme g).decode y i =
      decide (∀ t : Fin (Nat.clog 2 g), Nat.testBit i.val t.val = (y t == 1)) := rfl

/-- For every `g ≥ 1` and every `i₀ : Fin g`, `binaryIndexScheme g` uniquely identifies `{i₀}`
with zero error. -/
theorem binaryIndexScheme_unique_decode {g : ℕ} (hg : 1 ≤ g) (i₀ : Fin g) :
    (binaryIndexScheme g).decode (schemeOutcome (binaryIndexScheme g) {i₀}) =
      fun i ↦ decide (i ∈ ({i₀} : Finset (Fin g))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hg
  funext i
  rw [binaryIndexScheme_decode, decide_eq_decide]
  have hBit : ∀ t : Fin (Nat.clog 2 (k + 1)),
      (schemeOutcome (binaryIndexScheme (k + 1)) {i₀} t == 1) = Nat.testBit i₀.val t.val := by
    intro t
    rw [schemeOutcome_apply, saturatedOutcome_def, binaryIndexScheme_pools]
    by_cases hT : Nat.testBit i₀.val t.val = true
    · have hInter : (Finset.univ.filter fun j : Fin (k + 1) ↦ Nat.testBit j.val t.val) ∩ {i₀} =
          {i₀} := by
        ext j
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hT, h⟩⟩
      rw [hInter]
      simp [hT]
    · have hFalse : Nat.testBit i₀.val t.val = false := Bool.eq_false_iff.mpr hT
      have hInter : (Finset.univ.filter fun j : Fin (k + 1) ↦ Nat.testBit j.val t.val) ∩ {i₀} =
          ∅ := by
        ext j
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        intro hj hji
        rw [hji, hFalse] at hj
        exact Bool.false_ne_true hj
      rw [hInter]
      simp [hFalse]
  simp_rw [hBit, Finset.mem_singleton]
  constructor
  · intro hAll
    ext
    refine Nat.eq_of_testBit_eq fun t ↦ ?_
    by_cases ht : t < Nat.clog 2 (k + 1)
    · exact hAll ⟨t, ht⟩
    · have hPow : k + 1 ≤ 2 ^ t :=
        (Nat.le_pow_clog (by decide) (k + 1)).trans
          (Nat.pow_le_pow_right (by decide) (not_lt.mp ht))
      rw [Nat.testBit_eq_false_of_lt (i.isLt.trans_le hPow),
        Nat.testBit_eq_false_of_lt (i₀.isLt.trans_le hPow)]
  · rintro rfl t
    rfl

/-- No single-infection instance `{i₀}` lies in the error event of `binaryIndexScheme g` for
`g ≥ 1`. -/
lemma binaryIndexScheme_notMem_errorSet {g : ℕ} (hg : 1 ≤ g) (i₀ : Fin g) :
    ({i₀} : Finset (Fin g)) ∉
      {infected : Finset (Fin g) | (fun i ↦ decide (i ∈ infected)) ≠
        (binaryIndexScheme g).decode (schemeOutcome (binaryIndexScheme g) infected)} := by
  simp [binaryIndexScheme_unique_decode hg i₀]

end BinaryIndexScheme

/-! ### Variable Viral-Load Normalization Counterexample -/

section VariableLoadCounterexample

/-- Concrete witness at `g = 2`, `p₁ = 1 / 2`, `p₂ = 0` showing that
`variableLoadExpectedTestsPerIndiv 2 (1 / 2) 0 = 1`, whereas the unnormalized formula omitting
the `1 / g` factor on the score-`1` term evaluates to `5 / 4 ≠ 1`. -/
theorem variableLoad_eq_counterexample :
    variableLoadExpectedTestsPerIndiv 2 (1 / 2) 0 = 1 ∧
      (1 / (2 : ℝ) + (2 : ℝ) * (1 / 2) * (1 - 1 / 2 - 0) ^ (2 - 1) * (Nat.clog 2 2 : ℝ) +
        1 - (2 : ℝ) * (1 / 2) * (1 - 1 / 2 - 0) ^ (2 - 1) - (1 - 1 / 2 - 0) ^ 2 = 5 / 4) ∧
      (5 / 4 : ℝ) ≠ 1 := by
  rw [variableLoadExpectedTestsPerIndiv_eq]
  have hClog : Nat.clog 2 2 = 1 := by decide
  rw [hClog]
  norm_num

end VariableLoadCounterexample

/-! ### Hwang Dilution Limits and Conditional Infection Expectations -/

section HwangLimitsAndExpectations

/-- For `0 < p < 1 / 2`, the undiluted Hwang score-`1` true positive rate `hwangTPR1 p g`
converges to `0` as the group size `g → ∞`. -/
theorem tendsto_hwangTPR1 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    Filter.Tendsto (hwangTPR1 p) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat ?_ ?_
  · refine Filter.Eventually.of_forall fun g ↦ ?_
    rw [hwangTPR1_def]
    have hOneSub : 0 ≤ 1 - p := by linarith
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with g hg
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hg
    rw [hwangTPR1_def, Nat.add_sub_cancel, pow_succ']
    have hOneSubPos : 0 < 1 - p := by linarith
    have hkPos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hEq : p * p ^ k / (((k + 1 : ℕ) : ℝ) * p * (1 - p) ^ k) =
        (1 / ((k + 1 : ℕ) : ℝ)) * (p / (1 - p)) ^ k := by
      rw [div_pow]
      field_simp
    rw [hEq]
    have hRatioLe : p / (1 - p) ≤ 1 := div_le_one_of_le₀ (by linarith) hOneSubPos.le
    have hPowLe : (p / (1 - p)) ^ k ≤ 1 :=
      pow_le_one₀ (div_nonneg hp0.le hOneSubPos.le) hRatioLe
    simpa using mul_le_mul_of_nonneg_left hPowLe (by positivity)

/-- For `0 < p < 1`, the undiluted Hwang score-`1` or `2` true positive rate `hwangTPR2 p g`
converges to `p` as the group size `g → ∞`. -/
theorem tendsto_hwangTPR2 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto (hwangTPR2 p) Filter.atTop (nhds p) := by
  rw [show hwangTPR2 p = fun g : ℕ ↦
      p ^ (1 + 2 / (g : ℝ)) / (1 - (1 - p) ^ g - (g : ℝ) * p * (1 - p) ^ (g - 1)) from
    funext (hwangTPR2_def p)]
  have hExp : Filter.Tendsto (fun g : ℕ ↦ (1 : ℝ) + 2 / (g : ℝ)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hNum : Filter.Tendsto (fun g : ℕ ↦ p ^ ((1 : ℝ) + 2 / (g : ℝ))) Filter.atTop (nhds p) := by
    have hCont : Continuous (fun x : ℝ ↦ p ^ x) :=
      continuous_const.rpow continuous_id fun _ ↦ Or.inl hp0.ne'
    simpa [Function.comp_def, Real.rpow_one] using hCont.continuousAt.tendsto.comp hExp
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have hqPos : 0 < 1 - p := sub_pos.mpr hp1
  have hq1 : 1 - p < 1 := sub_lt_self 1 hp0
  have hPow : Filter.Tendsto (fun g : ℕ ↦ (1 - p) ^ g) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hSelfPow : Filter.Tendsto (fun g : ℕ ↦ (g : ℝ) * (1 - p) ^ g) Filter.atTop (nhds 0) :=
    tendsto_self_mul_const_pow_of_lt_one hq0 hq1
  have hLinPow : Filter.Tendsto (fun g : ℕ ↦ (g : ℝ) * p * (1 - p) ^ (g - 1))
      Filter.atTop (nhds 0) := by
    have hScaled : Filter.Tendsto
        (fun g : ℕ ↦ (p / (1 - p)) * ((g : ℝ) * (1 - p) ^ g)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := p / (1 - p))).mul hSelfPow
    refine hScaled.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with g hg
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hg
    rw [Nat.add_sub_cancel, pow_succ']
    field_simp
  have hDen : Filter.Tendsto
      (fun g : ℕ ↦ 1 - (1 - p) ^ g - (g : ℝ) * p * (1 - p) ^ (g - 1))
      Filter.atTop (nhds 1) := by
    have hSub := ((tendsto_const_nhds (x := (1 : ℝ))).sub hPow).sub hLinPow
    rw [show (1 : ℝ) - 0 - 0 = 1 by norm_num] at hSub
    exact hSub
  simpa [Pi.div_def] using hNum.div hDen one_ne_zero

/-- Without dilution (`d = 0`), `hwangTPR2Dilute p g 0 = 1` for `0 < p`, `p ≠ 1`, `0 < g`. -/
theorem hwangTPR2Dilute_zero_dilute {p : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1)
    {g : ℕ} (hg : 0 < g) :
    hwangTPR2Dilute p g 0 = 1 := by
  rw [hwangTPR2Dilute_def]
  have hgPos : (0 : ℝ) < (g : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hg) two_pos
  have hBaseZero : ((g : ℝ) / 2) ^ (0 : ℝ) = 1 := Real.rpow_zero _
  have hBaseNegZero : ((g : ℝ) / 2) ^ (-(0 : ℝ)) = 1 := by
    rw [Real.rpow_neg hgPos.le, hBaseZero, inv_one]
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  have hNum : p ^ ((1 : ℝ) + ((g : ℝ) / 2) ^ (-(0 : ℝ))) = p ^ 2 := by
    rw [hBaseNegZero, show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hPow2 : (1 - p) ^ (2 * ((g : ℝ) / 2) ^ (0 : ℝ)) = (1 - p) ^ 2 := by
    rw [hBaseZero, show 2 * (1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hPow1 : (1 - p) ^ (2 * ((g : ℝ) / 2) ^ (0 : ℝ) - 1) = (1 - p) ^ 2 / (1 - p) := by
    rw [hBaseZero, show 2 * (1 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, sq,
      mul_div_cancel_right₀ _ h1p]
  rw [hNum, hPow2, hPow1, hBaseZero]
  have hDen : 1 - (1 - p) ^ 2 - 2 * 1 * p * ((1 - p) ^ 2 / (1 - p)) = p ^ 2 := by
    field_simp
    ring
  rw [hDen, div_self (pow_ne_zero 2 hp0.ne')]

/-- Binomial first-moment tail identity for `2 ≤ i ≤ g` (and `0 = 0` at `g = 1`):
`∑ i ∈ Finset.Icc 2 g, i * C(g, i) * p^i * (1 - p)^(g - i) = p * g * (1 - (1 - p)^(g - 1))`. -/
theorem sum_choose_mul_eq {g : ℕ} (hg : 1 ≤ g) (p : ℝ) :
    ∑ i ∈ Finset.Icc 2 g, (i : ℝ) * (g.choose i : ℝ) * p ^ i * (1 - p) ^ (g - i) =
      p * (g : ℝ) * (1 - (1 - p) ^ (g - 1)) := by
  cases g with
  | zero => omega
  | succ k =>
    rw [Nat.add_sub_cancel]
    let f : ℕ → ℝ := fun i ↦
      (i : ℝ) * ((k + 1).choose i : ℝ) * p ^ i * (1 - p) ^ (k + 1 - i)
    have hFull : (∑ i ∈ Finset.range (k + 2), f i) = p * ((k + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ']
      have hf0 : f 0 = 0 := by simp [f]
      rw [hf0, add_zero]
      have hTerm : ∀ j ∈ Finset.range (k + 1),
          f (j + 1) = p * ((k + 1 : ℕ) : ℝ) * ((k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j)) := by
        intro j _
        dsimp only [f]
        have hChoose : ((j + 1 : ℕ) : ℝ) * ((k + 1).choose (j + 1) : ℝ) =
            ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) := by
          exact_mod_cast (mul_comm (j + 1) ((k + 1).choose (j + 1))).trans
            (Nat.add_one_mul_choose_eq k j).symm
        rw [Nat.succ_sub_succ, pow_succ']
        calc ((j + 1 : ℕ) : ℝ) * ((k + 1).choose (j + 1) : ℝ) * (p * p ^ j) * (1 - p) ^ (k - j)
            = (((j + 1 : ℕ) : ℝ) * ((k + 1).choose (j + 1) : ℝ)) *
                (p * p ^ j * (1 - p) ^ (k - j)) := by ring
          _ = (((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ)) * (p * p ^ j * (1 - p) ^ (k - j)) := by
              rw [hChoose]
          _ = p * ((k + 1 : ℕ) : ℝ) * ((k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j)) := by ring
      rw [Finset.sum_congr rfl hTerm, ← Finset.mul_sum]
      have hBinom : (∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j)) = 1 := by
        have hAdd := add_pow p (1 - p) k
        have hSum : (∑ m ∈ Finset.range (k + 1), p ^ m * (1 - p) ^ (k - m) * (k.choose m : ℝ)) =
            ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hSum] at hAdd
        simpa using hAdd.symm
      rw [hBinom, mul_one]
    have hSplit : (∑ i ∈ Finset.range (k + 2), f i) =
        (∑ i ∈ Finset.Icc 2 (k + 1), f i) + f 1 + f 0 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hIcc : (∑ x ∈ Finset.range k, f (x + 1 + 1)) = ∑ i ∈ Finset.Icc 2 (k + 1), f i := by
        rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
        have hSub : Order.succ (k + 1) - 2 = k := by
          rw [Order.succ_eq_add_one]
          omega
        rw [hSub]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [show x + 1 + 1 = 2 + x by omega]
      rw [hIcc]
    have hf0 : f 0 = 0 := by simp [f]
    have hf1 : f 1 = p * ((k + 1 : ℕ) : ℝ) * (1 - p) ^ k := by
      simp only [f, Nat.cast_one, one_mul, Nat.choose_one_right, pow_one, Nat.add_sub_cancel]
      ring
    rw [hSplit, hf0, hf1] at hFull
    change (∑ i ∈ Finset.Icc 2 (k + 1), f i) =
      p * ((k + 1 : ℕ) : ℝ) * (1 - (1 - p) ^ k)
    linarith

/-- Binomial tail probability for at least two infections in a group of size `g ≥ 1`:
`∑ i ∈ Finset.Icc 2 g, C(g, i) * p^i * (1 - p)^(g - i)` equals
`1 - (1 - p)^g - p * g * (1 - p)^(g - 1)`. -/
theorem sum_choose_ge_two_eq {g : ℕ} (hg : 1 ≤ g) (p : ℝ) :
    ∑ i ∈ Finset.Icc 2 g, (g.choose i : ℝ) * p ^ i * (1 - p) ^ (g - i) =
      1 - (1 - p) ^ g - p * (g : ℝ) * (1 - p) ^ (g - 1) := by
  cases g with
  | zero => omega
  | succ k =>
    rw [Nat.add_sub_cancel]
    let f : ℕ → ℝ := fun i ↦ ((k + 1).choose i : ℝ) * p ^ i * (1 - p) ^ (k + 1 - i)
    have hFull : (∑ i ∈ Finset.range (k + 2), f i) = 1 := by
      have hAdd := add_pow p (1 - p) (k + 1)
      have hSum : (∑ m ∈ Finset.range (k + 2),
          p ^ m * (1 - p) ^ (k + 1 - m) * ((k + 1).choose m : ℝ)) =
          ∑ i ∈ Finset.range (k + 2), f i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [f]
        ring
      rw [hSum] at hAdd
      simpa using hAdd.symm
    have hSplit : (∑ i ∈ Finset.range (k + 2), f i) =
        (∑ i ∈ Finset.Icc 2 (k + 1), f i) + f 1 + f 0 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hIcc : (∑ x ∈ Finset.range k, f (x + 1 + 1)) = ∑ i ∈ Finset.Icc 2 (k + 1), f i := by
        rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
        have hSub : Order.succ (k + 1) - 2 = k := by
          rw [Order.succ_eq_add_one]
          omega
        rw [hSub]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [show x + 1 + 1 = 2 + x by omega]
      rw [hIcc]
    have hf0 : f 0 = (1 - p) ^ (k + 1) := by simp [f]
    have hf1 : f 1 = p * ((k + 1 : ℕ) : ℝ) * (1 - p) ^ k := by
      simp only [f, Nat.choose_one_right, pow_one, Nat.add_sub_cancel]
      ring
    rw [hSplit, hf0, hf1] at hFull
    change (∑ i ∈ Finset.Icc 2 (k + 1), f i) =
      1 - (1 - p) ^ (k + 1) - p * ((k + 1 : ℕ) : ℝ) * (1 - p) ^ k
    linarith

/-- For `g ≥ 2` and `p ∈ (0, 1]`, the probability of at least two infections in a group of
size `g` is strictly positive. -/
theorem sum_choose_ge_two_pos {g : ℕ} (hg : 2 ≤ g) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 < 1 - (1 - p) ^ g - p * (g : ℝ) * (1 - p) ^ (g - 1) := by
  rw [← sum_choose_ge_two_eq (by omega) p]
  have hNonneg : ∀ i ∈ Finset.Icc 2 g,
      0 ≤ (g.choose i : ℝ) * p ^ i * (1 - p) ^ (g - i) := fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le i))
      (pow_nonneg (sub_nonneg.mpr hp1) (g - i))
  have hgMem : g ∈ Finset.Icc 2 g := Finset.mem_Icc.mpr ⟨hg, le_rfl⟩
  have hgPos : 0 < (g.choose g : ℝ) * p ^ g * (1 - p) ^ (g - g) := by
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
    exact pow_pos hp0 g
  exact lt_of_lt_of_le hgPos (Finset.single_le_sum hNonneg hgMem)

/-- Conditional expected number of infections in a group of size `g ≥ 2` given at least two
infections equals `hwangCondInfectionsGeTwo p g`. -/
theorem hwangCondInfectionsGeTwo_eq_ratio {g : ℕ} (hg : 2 ≤ g) (p : ℝ) :
    (∑ i ∈ Finset.Icc 2 g, (i : ℝ) * (g.choose i : ℝ) * p ^ i * (1 - p) ^ (g - i)) /
        (∑ i ∈ Finset.Icc 2 g, (g.choose i : ℝ) * p ^ i * (1 - p) ^ (g - i)) =
      hwangCondInfectionsGeTwo p g := by
  rw [sum_choose_mul_eq (by omega) p, sum_choose_ge_two_eq (by omega) p,
    hwangCondInfectionsGeTwo_def]

/-- Derivation of `hwangSQGTExpectedCost n g p d c` from the binomial expected per-group cost over
`i ∈ Finset.range (g + 1)` infected individuals in a group of size `g ≥ 2`. -/
theorem hwangSQGTExpectedCost_eq_binom_sum (n : ℕ) {g : ℕ} (hg : 2 ≤ g)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (d c : ℝ) :
    (n : ℝ) / (g : ℝ) * ∑ i ∈ Finset.range (g + 1),
        ((g.choose i : ℝ) * p ^ i * (1 - p) ^ (g - i)) *
          (1 + if i = 0 then 0
            else if i = 1 then
              hwangTPR1Dilute p g d * (g : ℝ) + (1 - hwangTPR1Dilute p g d) * c
            else
              hwangTPR2Dilute p g d * (g : ℝ) +
                (1 - hwangTPR2Dilute p g d) * c * (i : ℝ)) =
      hwangSQGTExpectedCost n g p d c := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
  rw [hwangSQGTExpectedCost_def, show k + 2 - 1 = k + 1 by omega]
  congr 1
  let b : ℕ → ℝ := fun i ↦ ((k + 2).choose i : ℝ) * p ^ i * (1 - p) ^ (k + 2 - i)
  let cost : ℕ → ℝ := fun i ↦
    if i = 0 then 0
    else if i = 1 then
      hwangTPR1Dilute p (k + 2) d * ((k + 2 : ℕ) : ℝ) + (1 - hwangTPR1Dilute p (k + 2) d) * c
    else
      hwangTPR2Dilute p (k + 2) d * ((k + 2 : ℕ) : ℝ) +
        (1 - hwangTPR2Dilute p (k + 2) d) * c * (i : ℝ)
  have hLinear : (∑ i ∈ Finset.range (k + 3), b i * (1 + cost i)) =
      (∑ i ∈ Finset.range (k + 3), b i) + ∑ i ∈ Finset.range (k + 3), b i * cost i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hBinomOne : (∑ i ∈ Finset.range (k + 3), b i) = 1 := by
    have hAdd := add_pow p (1 - p) (k + 2)
    have hSum : (∑ m ∈ Finset.range (k + 3),
        p ^ m * (1 - p) ^ (k + 2 - m) * ((k + 2).choose m : ℝ)) =
        ∑ i ∈ Finset.range (k + 3), b i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [b]
      ring
    rw [hSum] at hAdd
    simpa using hAdd.symm
  have hCostSplit : (∑ i ∈ Finset.range (k + 3), b i * cost i) =
      (∑ i ∈ Finset.Icc 2 (k + 2), b i * cost i) + b 1 * cost 1 + b 0 * cost 0 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hIcc : (∑ x ∈ Finset.range (k + 1), b (x + 1 + 1) * cost (x + 1 + 1)) =
        ∑ i ∈ Finset.Icc 2 (k + 2), b i * cost i := by
      rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      have hSub : Order.succ (k + 2) - 2 = k + 1 := by
        rw [Order.succ_eq_add_one]
        omega
      rw [hSub]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [show x + 1 + 1 = 2 + x by omega]
    rw [hIcc]
  have hCost0 : cost 0 = 0 := by simp [cost]
  have hb1 : b 1 = p * ((k + 2 : ℕ) : ℝ) * (1 - p) ^ (k + 1) := by
    simp only [b, Nat.choose_one_right, pow_one]
    rw [show k + 2 - 1 = k + 1 by omega]
    ring
  have hCost1 : cost 1 =
      hwangTPR1Dilute p (k + 2) d * ((k + 2 : ℕ) : ℝ) + (1 - hwangTPR1Dilute p (k + 2) d) * c := by
    simp [cost]
  have hTailCost : (∑ i ∈ Finset.Icc 2 (k + 2), b i * cost i) =
      hwangTPR2Dilute p (k + 2) d * ((k + 2 : ℕ) : ℝ) *
          (∑ i ∈ Finset.Icc 2 (k + 2), b i) +
        (1 - hwangTPR2Dilute p (k + 2) d) * c *
          (∑ i ∈ Finset.Icc 2 (k + 2), (i : ℝ) * b i) := by
    have hTerm : ∀ i ∈ Finset.Icc 2 (k + 2),
        b i * cost i =
          hwangTPR2Dilute p (k + 2) d * ((k + 2 : ℕ) : ℝ) * b i +
            (1 - hwangTPR2Dilute p (k + 2) d) * c * ((i : ℝ) * b i) := by
      intro i hi
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      have hne0 : i ≠ 0 := by omega
      have hne1 : i ≠ 1 := by omega
      simp only [cost, hne0, hne1, ↓reduceIte]
      ring
    rw [Finset.sum_congr rfl hTerm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hbSum : (∑ i ∈ Finset.Icc 2 (k + 2), b i) =
      1 - (1 - p) ^ (k + 2) - p * ((k + 2 : ℕ) : ℝ) * (1 - p) ^ (k + 1) := by
    simpa [b] using sum_choose_ge_two_eq (g := k + 2) (by omega) p
  have hibSum : (∑ i ∈ Finset.Icc 2 (k + 2), (i : ℝ) * b i) =
      p * ((k + 2 : ℕ) : ℝ) * (1 - (1 - p) ^ (k + 1)) := by
    have hEq : (∑ i ∈ Finset.Icc 2 (k + 2), (i : ℝ) * b i) =
        ∑ i ∈ Finset.Icc 2 (k + 2),
          (i : ℝ) * ((k + 2).choose i : ℝ) * p ^ i * (1 - p) ^ (k + 2 - i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [b]
      ring
    rw [hEq]
    simpa using sum_choose_mul_eq (g := k + 2) (by omega) p
  have hDenNe : 1 - (1 - p) ^ (k + 2) - p * ((k + 2 : ℕ) : ℝ) * (1 - p) ^ (k + 1) ≠ 0 := by
    have hPos := sum_choose_ge_two_pos (g := k + 2) (by omega) hp0 hp1
    simpa using hPos.ne'
  rw [hLinear, hBinomOne, hCostSplit, hCost0, mul_zero, add_zero, hb1, hCost1, hTailCost,
    hbSum, hibSum, hwangCondInfectionsGeTwo_def, show k + 2 - 1 = k + 1 by omega]
  set D : ℝ := 1 - (1 - p) ^ (k + 2) - p * ((k + 2 : ℕ) : ℝ) * (1 - p) ^ (k + 1)
  have hD : D ≠ 0 := hDenNe
  field_simp [hD]
  ring

/-- At zero dilution (`d = 0`), `hwangSQGTExpectedCost` reduces to `n` times Dorfman's
single-pooling per-individual expected test count for every `g ≥ 1` and `p ∈ (0, 1)`. -/
theorem hwangSQGTExpectedCost_zero_dilution (n : ℕ) {g : ℕ} (hg : 1 ≤ g)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (c : ℝ) :
    hwangSQGTExpectedCost n g p 0 c = (n : ℝ) * (1 / (g : ℝ) + 1 - (1 - p) ^ g) := by
  have hgPos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  rw [hwangSQGTExpectedCost_def, hwangTPR1Dilute_zero_dilute hp0.ne' g,
    hwangTPR2Dilute_zero_dilute hp0 hp1.ne (by omega)]
  have hCancel : 1 - (1 : ℝ) = 0 := sub_self 1
  rw [hCancel]
  field_simp [hgPos.ne']
  ring

end HwangLimitsAndExpectations

end Papers.arxiv_2307_16352
