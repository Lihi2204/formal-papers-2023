module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev, "Scaling entropy growth
   gap", arXiv:2311.17580, https://arxiv.org/abs/2311.17580v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Georgii Veprev,
"Scaling entropy growth gap", arXiv:2311.17580 (v1), https://arxiv.org/abs/2311.17580v1.
Original paper copyright (c) 2023 Georgii Veprev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Algebra.Group.GroupAction.FinitarySign
public import Papers.arxiv_2311_17580.FiniteIndexClosure
public import Papers.arxiv_2311_17580.HoughtonAmenability

/-!
# Houghton Group $\mathcal{H}_2$, Infinite Alternating Group $A_\infty$, and Non-Vacuity

This module derives the main group-theoretic applications of the scaling entropy growth gap:
1. **Theorem 3**: every Houghton group $\mathcal{H}_n$ with $n \ge 2$
   — and in particular the finitely generated amenable Houghton group $\mathcal{H}_2$ — has a
   scaling entropy growth gap, yielding an explicit finitely generated amenable group with a
   scaling entropy growth gap.
2. **Corollary 12**: the infinite finitary alternating group $A_\infty = \mathrm{Alt}_0(\mathbb{Z})$
   (and $\mathrm{Alt}_0(\iota)$ for every countably infinite set $\iota$) has a scaling entropy
   growth gap, obtained from Theorem 1 for $S_\infty$ via finite-index subgroup inheritance
   (Proposition 11).
3. **Joint non-vacuity benchmarks**: the left Bernoulli shifts of $S_\infty(\mathbb{Z})$ and
   $\mathcal{H}_2$ on $(G \to [0, 1], \lambda^{\otimes G})$ simultaneously satisfy every
   hypothesis of the main theorems (`StandardBorelSpace`, `IsProbabilityMeasure`,
   `MeasurableConstSMul`, `SMulInvariantMeasure`, `MulAction.IsEssentiallyFree`,
   `MeasureTheory.ErgodicSMul`) and witness unbounded scaling entropy (non-compactness).

## Main declarations

- `Papers.arxiv_2311_17580.hasScalingEntropyGapGroup_houghtonGroup`: scaling entropy growth
  gap for `HoughtonGroup n` whenever `2 ≤ n`.
- `Papers.arxiv_2311_17580.hasScalingEntropyGapGroup_houghtonGroup_two`,
  `Papers.arxiv_2311_17580.hasScalingEntropyGapGroup_houghtonGroupTwoPermInt`: Theorem 3 for
  $\mathcal{H}_2$ and its explicit permutation realization on $\mathbb{Z}$.
- `Papers.arxiv_2311_17580.exists_fg_amenable_hasScalingEntropyGapGroup`: existence of a finitely
  generated countable amenable group (`HoughtonGroup 2`) with a scaling entropy growth gap.
- `Papers.arxiv_2311_17580.hasScalingEntropyGapGroup_finitaryAlternating`,
  `Papers.arxiv_2311_17580.hasScalingEntropyGapGroup_finitaryAlternating_int`: Corollary 12 for
  the infinite finitary alternating group $A_\infty$.
- `Papers.arxiv_2311_17580.bernoulliUnit_finitary_int_unbounded_scalingEntropy`,
  `Papers.arxiv_2311_17580.bernoulliUnit_houghton_two_unbounded_scalingEntropy`: non-vacuity
  witnesses for essentially free ergodic actions of $S_\infty(\mathbb{Z})$ and $\mathcal{H}_2$.

## Source correspondence

Coverage of `main.tex` (`arXiv:2311.17580v1`):
- Section 1 (`lines 183–200`, `266`):
  - Theorem 3 (lines 198–200) and existence of a finitely generated
    amenable group with a scaling entropy growth gap:
    `Papers.arxiv_2311_17580.hasScalingEntropyGapGroup_houghtonGroup_two`,
    `Papers.arxiv_2311_17580.hasScalingEntropyGapGroup_houghtonGroup`,
    `Papers.arxiv_2311_17580.hasScalingEntropyGapGroup_houghtonGroupTwoPermInt`,
    `Papers.arxiv_2311_17580.exists_fg_amenable_hasScalingEntropyGapGroup`.
- Section 3 (`lines 433–435`):
  - Corollary 12 (`lines 433–435`):
    `Papers.arxiv_2311_17580.hasScalingEntropyGapGroup_finitaryAlternating_int`,
    `Papers.arxiv_2311_17580.hasScalingEntropyGapGroup_finitaryAlternating`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory PaperLib Set
open scoped ENNReal

namespace Papers.arxiv_2311_17580

/-! ### 1. Scaling entropy growth gap for Houghton's groups $\mathcal{H}_n$ ($n \ge 2$) -/

section HoughtonGap

/-- For every `n ≥ 2`, Houghton's group `HoughtonGroup n` has a scaling entropy growth gap,
because it is countable and amenable and contains the finitary symmetric group
`Equiv.Perm.finitary (HoughtonRaySet n)` (Proposition 2 + Theorem 1). -/
theorem hasScalingEntropyGapGroup_houghtonGroup {n : ℕ} (hn : 2 ≤ n) :
    HasScalingEntropyGapGroup (HoughtonGroup n) := by
  have _ : NeZero n := ⟨by omega⟩
  have _ : Countable (HoughtonGroup n) := countable_houghtonGroup n
  exact hasScalingEntropyGapGroup_of_injective
    (finitaryToHoughtonHom_injective n)
    (hasFoelnerSets_houghtonGroup n) hasScalingEntropyGapGroup_finitary_raySet

/-- **Theorem 3 (lines 198–200)**: the Houghton group
$\mathcal{H}_2 = \mathrm{HoughtonGroup}\ 2$ has a scaling entropy growth gap. -/
theorem hasScalingEntropyGapGroup_houghtonGroup_two :
    HasScalingEntropyGapGroup (HoughtonGroup 2) :=
  hasScalingEntropyGapGroup_houghtonGroup (by omega)

/-- The concrete permutation realization of $\mathcal{H}_2$ inside `Equiv.Perm ℤ` (generated by the
shift $k \mapsto k + 1$ and the transposition $\mathrm{swap}(0, 1)$) has a scaling entropy growth
gap. -/
theorem hasScalingEntropyGapGroup_houghtonGroupTwoPermInt :
    HasScalingEntropyGapGroup
      ((HoughtonGroup 2).map
        (Equiv.permCongrHom houghtonRaySetTwoEquivInt :
          Equiv.Perm (HoughtonRaySet 2) →* Equiv.Perm ℤ)) :=
  (hasScalingEntropyGapGroup_iff_of_mulEquiv houghtonGroupTwoPermIntEquiv).mp
    hasScalingEntropyGapGroup_houghtonGroup_two

/-- Existence of a **finitely generated** countable amenable group (`HoughtonGroup 2`) possessing a
scaling entropy growth gap (Abstract & Section 1, lines 172, 183, 196–200). -/
theorem exists_fg_amenable_hasScalingEntropyGapGroup :
    ∃ (G : Type) (_ : Group G),
      Group.FG G ∧ Countable G ∧ TauCeti.HasFoelnerSets G ∧ HasScalingEntropyGapGroup G :=
  ⟨HoughtonGroup 2, inferInstance,
    HoughtonGroup.fg_houghtonGroup (by omega : 2 ≤ 2),
    countable_houghtonGroup 2,
    hasFoelnerSets_houghtonGroup 2,
    hasScalingEntropyGapGroup_houghtonGroup_two⟩

end HoughtonGap

/-! ### 2. Scaling entropy growth gap for the infinite alternating group $A_\infty$ -/

section AlternatingGap

/-- For every countably infinite type `ι`, the finitary alternating group
`Equiv.Perm.finitaryAlternating ι` has a scaling entropy growth gap (via index-2 subgroup
inheritance from `Equiv.Perm.finitary ι`). -/
theorem hasScalingEntropyGapGroup_finitaryAlternating {ι : Type*} [Countable ι] [Infinite ι] :
    HasScalingEntropyGapGroup (Equiv.Perm.finitaryAlternating ι) := by
  have _ : Nontrivial ι := inferInstance
  have hidx : (Equiv.Perm.finitaryAlternating ι).index = 2 :=
    Equiv.Perm.index_finitaryAlternating ι
  have _ : (Equiv.Perm.finitaryAlternating ι).FiniteIndex := ⟨by omega⟩
  obtain ⟨F, hF⟩ := hasScalingEntropyGapGroup_iff.mp (hasScalingEntropyGapGroup_finitary (ι := ι))
  have hfoel : TauCeti.HasFoelnerSets (Equiv.Perm.finitary ι) :=
    ((hasScalingEntropyGap_def _ F).mp hF).1.hasFoelnerSets
  exact hasScalingEntropyGapGroup_of_finiteIndex hfoel
    (Equiv.Perm.finitaryAlternating ι) (hasScalingEntropyGapGroup_iff.mpr ⟨F, hF⟩)

/-- **Corollary 12 (`lines 433–435`)**: the infinite alternating group
$A_\infty = \mathrm{Equiv.Perm.finitaryAlternating}\ \mathbb{Z}$ of all even finitary
permutations of the integers has a scaling entropy growth gap. -/
theorem hasScalingEntropyGapGroup_finitaryAlternating_int :
    HasScalingEntropyGapGroup (Equiv.Perm.finitaryAlternating ℤ) :=
  hasScalingEntropyGapGroup_finitaryAlternating

end AlternatingGap

/-! ### 3. Joint non-vacuity benchmarks on Bernoulli shifts -/

section NonVacuityBenchmarks

attribute [local instance] MulAction.leftShiftMulAction

private lemma infinite_finitary_int : Infinite (Equiv.Perm.finitary ℤ) := by
  refine Infinite.of_injective (fun n : ℕ ↦
    (⟨Equiv.swap (0 : ℤ) ((n : ℤ) + 1), ?_⟩ : Equiv.Perm.finitary ℤ)) fun a b hab ↦ ?_
  · rw [Equiv.Perm.mem_finitary]
    refine ((Set.finite_singleton (0 : ℤ)).union
      (Set.finite_singleton ((n : ℤ) + 1))).subset fun x hx ↦ ?_
    simp only [MulAction.mem_fixedBy, Equiv.Perm.smul_def, Set.mem_compl_iff] at hx
    by_contra hnot
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hnot
    exact hx (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)
  · have h0 := congrArg (fun σ : Equiv.Perm.finitary ℤ ↦ (σ : Equiv.Perm ℤ) 0) hab
    simp only [Equiv.swap_apply_left] at h0
    omega

private lemma unbounded_scalingEntropy_of_hasScalingEntropyGapGroup {G : Type} [Group G]
    [Countable G] (hgap : HasScalingEntropyGapGroup G) {F : ℕ → Finset G}
    (hF : Group.IsFoelnerSeq F) (C : ℝ) :
    ¬ (scalingEntropy G (MulAction.bernoulliUnitMeasure G) F ≤
        scalingClassOf (fun _ _ ↦ C)) := by
  obtain ⟨ψ, _, hψ_tendsto, hbound⟩ :=
    hasScalingEntropyGap_of_isFoelnerSeq_tendsto
      ((hasScalingEntropyGapGroup_iff_of_isFoelnerSeq hF).mp hgap) hF
  have hle_bernoulli : scalingClassOf (fun n _ ↦ ψ n) ≤
      scalingEntropy G (MulAction.bernoulliUnitMeasure G) F :=
    hbound (G → unitInterval) (MulAction.bernoulliUnitMeasure G)
  intro hC
  have hdom : scalingDominates (fun n _ ↦ ψ n) (fun _ _ ↦ C) :=
    (scalingClassOf_le_scalingClassOf_iff).mp (hle_bernoulli.trans hC)
  rw [scalingDominates_iff] at hdom
  obtain ⟨_, _, M, hM0, hev⟩ := by
    simpa only [seqDominates_iff] using hdom 1 zero_lt_one
  obtain ⟨n, hn1, hn2⟩ :=
    ((hψ_tendsto.eventually (eventually_gt_atTop (M * C))).and hev).exists
  linarith

/-- **Joint non-vacuity witness for $S_\infty(\mathbb{Z})$**: the left Bernoulli shift of
`Equiv.Perm.finitary ℤ` on
`(Equiv.Perm.finitary ℤ → unitInterval, MulAction.bernoulliUnitMeasure _)` is an ergodic,
essentially free, probability-measure-preserving action on a standard Borel probability space
whose scaling entropy along every Følner sequence is unbounded (hence non-compact). -/
theorem bernoulliUnit_finitary_int_unbounded_scalingEntropy
    {F : ℕ → Finset (Equiv.Perm.finitary ℤ)} (hF : Group.IsFoelnerSeq F) :
    MulAction.IsEssentiallyFree (Equiv.Perm.finitary ℤ)
      (Equiv.Perm.finitary ℤ → unitInterval)
      (MulAction.bernoulliUnitMeasure (Equiv.Perm.finitary ℤ)) ∧
    ErgodicSMul (Equiv.Perm.finitary ℤ)
      (Equiv.Perm.finitary ℤ → unitInterval)
      (MulAction.bernoulliUnitMeasure (Equiv.Perm.finitary ℤ)) ∧
    ∀ C : ℝ, ¬ (scalingEntropy (Equiv.Perm.finitary ℤ)
        (MulAction.bernoulliUnitMeasure (Equiv.Perm.finitary ℤ)) F ≤
      scalingClassOf (fun _ _ ↦ C)) := by
  have _ : Infinite (Equiv.Perm.finitary ℤ) := infinite_finitary_int
  exact ⟨MulAction.isEssentiallyFree_bernoulliUnitMeasure _,
   MulAction.ergodicSMul_bernoulliUnitMeasure _,
   fun C ↦ unbounded_scalingEntropy_of_hasScalingEntropyGapGroup
     hasScalingEntropyGapGroup_finitary_int hF C⟩

/-- **Joint non-vacuity witness for $\mathcal{H}_2$**: the left Bernoulli shift of
`HoughtonGroup 2` on `(HoughtonGroup 2 → unitInterval, MulAction.bernoulliUnitMeasure _)` is an
ergodic, essentially free, probability-measure-preserving action on a standard Borel probability
space whose scaling entropy along every Følner sequence is unbounded (hence non-compact). -/
theorem bernoulliUnit_houghton_two_unbounded_scalingEntropy
    {F : ℕ → Finset (HoughtonGroup 2)} (hF : Group.IsFoelnerSeq F) :
    have _ : Countable (HoughtonGroup 2) := countable_houghtonGroup 2
    MulAction.IsEssentiallyFree (HoughtonGroup 2)
      (HoughtonGroup 2 → unitInterval)
      (MulAction.bernoulliUnitMeasure (HoughtonGroup 2)) ∧
    ErgodicSMul (HoughtonGroup 2)
      (HoughtonGroup 2 → unitInterval)
      (MulAction.bernoulliUnitMeasure (HoughtonGroup 2)) ∧
    ∀ C : ℝ, ¬ (scalingEntropy (HoughtonGroup 2)
        (MulAction.bernoulliUnitMeasure (HoughtonGroup 2)) F ≤
      scalingClassOf (fun _ _ ↦ C)) := by
  have _ : Countable (HoughtonGroup 2) := countable_houghtonGroup 2
  exact ⟨MulAction.isEssentiallyFree_bernoulliUnitMeasure _,
   MulAction.ergodicSMul_bernoulliUnitMeasure _,
   fun C ↦ unbounded_scalingEntropy_of_hasScalingEntropyGapGroup
     hasScalingEntropyGapGroup_houghtonGroup_two hF C⟩

end NonVacuityBenchmarks

end Papers.arxiv_2311_17580
