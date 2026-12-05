module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Roland, Alexandre Forel, Thibaut
   Vidal, "Adaptive Partitioning for Chance-Constrained Problems with Finite Support",
   arXiv:2312.13180, https://arxiv.org/abs/2312.13180. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13180.Merging
public import Papers.arxiv_2312_13180.StrongPartition

/-!
# Counterexamples for Repair Hypotheses in Adaptive Scenario-Partitioned Chance Constraints

Self-contained counterexamples (under standard Lean axioms) certifying the mathematical necessity of
every repair hypothesis added when formalizing `arxiv-2312.13180`, while satisfying all remaining
original assumptions of the corresponding source claims:

1. **Non-attainment on non-closed decision domains**:
   `erratum_strict_lower_bound_without_attainment`.
2. **Omitted partition-cardinality threshold `⌊τ * Fintype.card S⌋₊ < #P.parts` on mergers**:
   `erratum_merger_without_card_parts_gt_floor`.
3. **Refinements of target cardinality `#P.parts + refinementExtraSize Xs τ P x₀` that fail to
   exclude `x₀`**:
   `erratum_merger_of_arbitrary_refinement_card_eq`.
4. **Literal `⌊τ |P|⌋` versus `⌊τ |S|⌋` typo in the `δ`-feasible region**:
   `erratum_paper_literal_delta_feasible_region`.
5. **Literal indicator equality `1 - π = 1(η = 0)` versus inequality in single-level split LP
   duality**:
   `erratum_single_level_split_indicator_equality_infeasible`.
6. **Omitted lower-level primal feasibility in single-level split LP duality**:
   `erratum_single_level_split_without_primal_feasibility`.

## Main declarations

In namespace `Papers.arxiv_2312_13180.ChanceConstrained`:
- `erratum_strict_lower_bound_without_attainment`
- `erratum_merger_without_card_parts_gt_floor`
- `erratum_merger_of_arbitrary_refinement_card_eq`
- `erratum_paper_literal_delta_feasible_region`
- `erratum_single_level_split_indicator_equality_infeasible`
- `erratum_single_level_split_without_primal_feasibility`

## Source correspondence

- `chapters/3-splits.tex`: `\label{thm:strictly-incr-lower}`.
- `chapters/4-merging.tex`: `\label{coro:lbsol-feasible-part}`,
  `\label{prop:merger-construction}`, `\label{thm:strict-increase-merge}`,
  `\label{sec:suff-part-thro}`, `\label{prop:union-inter}`, `\label{cor:less-hard}`.
- `algorithms/merge.tex`: `\label{alg:merge}`.
- `chapters/5-strong-part.tex`: `\label{prop:single_level_acc_obj}`.
-/

@[expose] public section

open scoped Finset Matrix
open ChanceConstrained

namespace Papers.arxiv_2312_13180

namespace ChanceConstrained

/-! ### 1. Non-attainment counterexample for refinement and merger strict improvement -/

section AttainmentCounterexample

private def attFiveZero : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 else 0

private def attXset : Set (Fin 2 → ℝ) :=
  {0, attFiveZero} ∪ {x | 0 < x 0 ∧ x 1 = 1}

private def attObj (x : Fin 2 → ℝ) : ℝ := x 0

private def attScen : Fin 5 → Set (Fin 2 → ℝ)
  | 0 => Set.univ
  | 1 => Set.univ
  | 2 => {x | 5 ≤ x 0 + 5 * x 1}
  | 3 => {x | 5 ≤ x 0}
  | 4 => {x | 5 ≤ x 0}

private def mkExplicitPartition {S : Type*} [DecidableEq S] {A : Finset S}
    (parts : Finset (Finset S))
    (hdisj : ∀ B₁ ∈ parts, ∀ B₂ ∈ parts, B₁ ≠ B₂ → Disjoint B₁ B₂)
    (hsup : parts.sup id = A) (hbot : ⊥ ∉ parts) : Finpartition A where
  parts := parts
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ h₁ _ h₂ hne ↦ hdisj _ h₁ _ h₂ hne
  sup_parts := hsup
  bot_notMem := hbot

private def attPart : Finpartition (Finset.univ : Finset (Fin 5)) :=
  mkExplicitPartition {{0}, {1}, {2}, {3, 4}} (by decide) (by decide) (by decide)

private lemma floor_two_fifths_five : ⌊(2 / 5 : ℝ) * Fintype.card (Fin 5)⌋₊ = 2 := by
  rw [show (2 / 5 : ℝ) * Fintype.card (Fin 5) = (2 : ℕ) by norm_num [Fintype.card_fin],
    Nat.floor_natCast]

private lemma attObj_nonneg {x : Fin 2 → ℝ} (hx : x ∈ attXset) : 0 ≤ attObj x := by
  rcases hx with (rfl | rfl) | ⟨hx0, -⟩
  · simp [attObj]
  · simp [attObj, attFiveZero]
  · exact hx0.le

private lemma attObj_pos_of_ne_zero {x : Fin 2 → ℝ} (hx : x ∈ attXset) (hne : x ≠ 0) :
    0 < attObj x := by
  rcases hx with (rfl | rfl) | ⟨hx0, -⟩
  · exact (hne rfl).elim
  · simp [attObj, attFiveZero]
  · exact hx0

private lemma isLowerPartitionFeasible_attPart_iff {x : Fin 2 → ℝ} :
    IsLowerPartitionFeasible attXset attScen (uniformScenarioWeight (Fin 5)) (2 / 5) attPart x ↔
      x ∈ attXset := by
  rw [isLowerPartitionFeasible_uniform_iff_sub_le_card_feasibleParts (by norm_num),
    floor_two_fifths_five]
  refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
  have hsub : ({{0}, {1}} : Finset (Finset (Fin 5))) ⊆ feasibleParts attScen attPart x := by
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB1
    · exact mem_feasibleParts_iff.mpr ⟨by decide, by simp [attScen]⟩
    · obtain rfl := Finset.mem_singleton.mp hB1
      exact mem_feasibleParts_iff.mpr ⟨by decide, by simp [attScen]⟩
  have hcardP : #attPart.parts = 4 := by decide
  have hcard01 : #({{0}, {1}} : Finset (Finset (Fin 5))) = 2 := by decide
  have hle := Finset.card_le_card hsub
  omega

private lemma isUniqueLowerPartitionOptimal_attPart_zero :
    IsUniqueLowerPartitionOptimal attXset attObj attScen (uniformScenarioWeight (Fin 5)) (2 / 5)
      attPart 0 := by
  refine isUniqueLowerPartitionOptimal_iff.mpr
    ⟨isLowerPartitionOptimal_iff.mpr
      ⟨isLowerPartitionFeasible_attPart_iff.mpr (Or.inl (Or.inl rfl)),
        fun y hy ↦ by
          simpa [attObj] using attObj_nonneg (isLowerPartitionFeasible_attPart_iff.mp hy)⟩,
      fun y hy hle ↦ ?_⟩
  by_contra hne
  have hpos := attObj_pos_of_ne_zero (isLowerPartitionFeasible_attPart_iff.mp hy) hne
  simp [attObj] at hle hpos
  linarith

private lemma infeasibleParts_attPart_zero :
    infeasibleParts attScen attPart 0 = {{2}, {3, 4}} := by
  ext B
  rw [mem_infeasibleParts_iff]
  change (B ∈ ({{0}, {1}, {2}, {3, 4}} : Finset (Finset (Fin 5))) ∧
    0 ∉ partFeasibleSet attScen B) ↔ B ∈ ({{2}, {3, 4}} : Finset (Finset (Fin 5)))
  constructor
  · rintro ⟨hB, hnot⟩
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact (hnot (by simp [attScen])).elim
    · rcases Finset.mem_insert.mp hB with rfl | hB
      · exact (hnot (by simp [attScen])).elim
      · exact hB
  · intro hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact ⟨by decide, fun h ↦ by
        have h2 := mem_partFeasibleSet_iff.mp h 2 (by decide)
        norm_num [attScen] at h2⟩
    · obtain rfl := Finset.mem_singleton.mp hB
      exact ⟨by decide, fun h ↦ by
        have h3 := mem_partFeasibleSet_iff.mp h 3 (by decide)
        norm_num [attScen] at h3⟩

private lemma isWeightedJCCFeasible_attEps {ε : ℝ} (hε : 0 < ε) :
    IsWeightedJCCFeasible attXset attScen (uniformScenarioWeight (Fin 5)) (2 / 5)
      (fun i ↦ if i = 0 then ε else 1) := by
  rw [isWeightedJCCFeasible_uniform_iff (by norm_num), floor_two_fifths_five]
  refine ⟨Or.inr ⟨by simp [hε], by simp⟩, ?_⟩
  have hsub : infeasibleScenarios attScen (fun i ↦ if i = 0 then ε else 1) ⊆ {3, 4} := by
    intro s hs
    have hnot := mem_infeasibleScenarios_iff.mp hs
    fin_cases s
    · exact (hnot (Set.mem_univ _)).elim
    · exact (hnot (Set.mem_univ _)).elim
    · exact (hnot (by dsimp [attScen]; norm_num; linarith)).elim
    · decide
    · decide
  exact (Finset.card_le_card hsub).trans (by decide)

private lemma lowerPartitionVal_att_eq_zero
    (Q : Finpartition (Finset.univ : Finset (Fin 5))) :
    lowerPartitionVal attXset attObj attScen (uniformScenarioWeight (Fin 5)) (2 / 5) Q =
      ((0 : ℝ) : WithTop ℝ) := by
  have hbddQ : BddBelow (attObj ''
      {x | IsLowerPartitionFeasible attXset attScen (uniformScenarioWeight (Fin 5)) (2 / 5) Q x}) :=
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact attObj_nonneg (isLowerPartitionFeasible_iff.mp hx).1⟩
  have hfeasQ : ∀ {ε : ℝ}, 0 < ε → IsLowerPartitionFeasible attXset attScen
      (uniformScenarioWeight (Fin 5)) (2 / 5) Q (fun i ↦ if i = 0 then ε else 1) :=
    fun hε ↦ isLowerPartitionFeasible_of_isWeightedJCCFeasible uniformScenarioWeight_nonneg
      sum_uniformScenarioWeight Q (isWeightedJCCFeasible_attEps hε)
  refine le_antisymm ?_ (le_lowerPartitionVal fun x hx ↦
    WithTop.coe_le_coe.mpr (attObj_nonneg (isLowerPartitionFeasible_iff.mp hx).1))
  generalize hv :
    lowerPartitionVal attXset attObj attScen (uniformScenarioWeight (Fin 5)) (2 / 5) Q = v
  cases v with
  | top =>
    have h1 := lowerPartitionVal_le_of_feasible hbddQ (hfeasQ zero_lt_one)
    rw [hv] at h1
    exact (WithTop.coe_ne_top (WithTop.top_le_iff.mp h1)).elim
  | coe c =>
    rw [WithTop.coe_le_coe]
    by_contra hc
    push Not at hc
    have hc2 := lowerPartitionVal_le_of_feasible hbddQ (hfeasQ (half_pos hc))
    rw [hv] at hc2
    have hle : c ≤ c / 2 := by simpa [attObj] using WithTop.coe_le_coe.mp hc2
    linarith

/-- On `Fin 5` equiprobable scenarios and `Fin 2 → ℝ` decisions with risk threshold `τ = 2 / 5`,
continuous linear objective `f x = x 0`, closed halfspace scenario sets `Xs`, and a non-closed
decision set `Xset` on which `f` is bounded below, `x₀ = 0` is the unique lower-partition optimal
solution on `P` (`⌊τ * Fintype.card (Fin 5)⌋₊ < #P.parts`) and is weighted-JCC infeasible, both
`R = algRefinement Xs τ P x₀` and `M = algMerge Xs τ P R x₀` exclude `x₀` with
`lowerPartitionVal ... P < (newParts P R).inf (subsetMinCost Xset f Xs)`, yet neither `R` nor `M`
strictly increases `lowerPartitionVal` because the refined and merged problems fail to attain their
infimum `0`. -/
theorem erratum_strict_lower_bound_without_attainment :
    ∃ (Xset : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℝ) (Xs : Fin 5 → Set (Fin 2 → ℝ))
      (τ : ℝ) (P : Finpartition (Finset.univ : Finset (Fin 5))) (x₀ : Fin 2 → ℝ),
      let R := algRefinement Xs τ P x₀
      let M := algMerge Xs τ P R x₀
      0 < τ ∧ τ < 1 ∧ ⌊τ * Fintype.card (Fin 5)⌋₊ < #P.parts ∧
      Continuous f ∧ (∀ s, IsClosed (Xs s)) ∧ BddBelow (f '' Xset) ∧
      IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight (Fin 5)) τ P x₀ ∧
      ¬ IsWeightedJCCFeasible Xset Xs (uniformScenarioWeight (Fin 5)) τ x₀ ∧
      IsAlgRefinementOutput Xs τ P x₀ R ∧
      ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight (Fin 5)) τ R x₀ ∧
      lowerPartitionVal Xset f Xs (uniformScenarioWeight (Fin 5)) τ P <
        (newParts P R).inf (subsetMinCost Xset f Xs) ∧
      IsAlgMergeOutput Xs τ P R M x₀ ∧
      ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight (Fin 5)) τ M x₀ ∧
      lowerPartitionVal Xset f Xs (uniformScenarioWeight (Fin 5)) τ R =
        lowerPartitionVal Xset f Xs (uniformScenarioWeight (Fin 5)) τ P ∧
      lowerPartitionVal Xset f Xs (uniformScenarioWeight (Fin 5)) τ M =
        lowerPartitionVal Xset f Xs (uniformScenarioWeight (Fin 5)) τ P := by
  let R := algRefinement attScen (2 / 5) attPart 0
  let M := algMerge attScen (2 / 5) attPart R 0
  have hgt : ⌊(2 / 5 : ℝ) * Fintype.card (Fin 5)⌋₊ < #attPart.parts := by
    rw [floor_two_fifths_five]; decide
  have hx0P : IsLowerPartitionFeasible attXset attScen (uniformScenarioWeight (Fin 5)) (2 / 5)
      attPart 0 := isLowerPartitionFeasible_attPart_iff.mpr (Or.inl (Or.inl rfl))
  have hx0JCC : ¬ IsWeightedJCCFeasible attXset attScen (uniformScenarioWeight (Fin 5)) (2 / 5)
      0 := by
    rw [isWeightedJCCFeasible_uniform_iff (by norm_num), floor_two_fifths_five]
    rintro ⟨-, hcard⟩
    have hsub : ({2, 3, 4} : Finset (Fin 5)) ⊆ infeasibleScenarios attScen 0 := by
      intro s hs
      fin_cases s <;> simp at hs <;> rw [mem_infeasibleScenarios_iff] <;> norm_num [attScen]
    have h3 : (3 : ℕ) ≤ #(infeasibleScenarios attScen 0) :=
      (by decide : 3 = #({2, 3, 4} : Finset (Fin 5))).trans_le (Finset.card_le_card hsub)
    omega
  have hR : IsAlgRefinementOutput attScen (2 / 5) attPart 0 R :=
    isAlgRefinementOutput_algRefinement (by norm_num) hx0P hx0JCC
  have hnotR : ¬ IsLowerPartitionFeasible attXset attScen (uniformScenarioWeight (Fin 5)) (2 / 5)
      R 0 := hR.not_isLowerPartitionFeasible (by norm_num) hx0P
  obtain ⟨hRP, hcardR_eq, -⟩ := isAlgRefinementOutput_iff.mp hR
  have hM : IsAlgMergeOutput attScen (2 / 5) attPart R M 0 :=
    isAlgMergeOutput_algMerge (by norm_num) hgt hx0P hRP hcardR_eq hnotR
  have hnotM : ¬ IsLowerPartitionFeasible attXset attScen (uniformScenarioWeight (Fin 5)) (2 / 5)
      M 0 := hM.not_isLowerPartitionFeasible (by norm_num) hx0P
  have hR_bot : R = ⊥ := by
    refine eq_bot_of_card_parts_eq_card ?_
    rw [hcardR_eq, refinementExtraSize_apply, floor_two_fifths_five, infeasibleParts_attPart_zero,
      Fintype.card_fin]
    decide
  have hnew_lt : lowerPartitionVal attXset attObj attScen (uniformScenarioWeight (Fin 5)) (2 / 5)
      attPart < (newParts attPart R).inf (subsetMinCost attXset attObj attScen) := by
    rw [lowerPartitionVal_att_eq_zero attPart, hR_bot]
    refine lt_of_lt_of_le (b := ((5 : ℝ) : WithTop ℝ)) (WithTop.coe_lt_coe.mpr (by norm_num))
      (Finset.le_inf fun C hC ↦ le_subsetMinCost fun x _ hxC ↦ WithTop.coe_le_coe.mpr ?_)
    obtain ⟨hCbot, hCnot⟩ := mem_newParts_iff.mp hC
    obtain ⟨s, -, rfl⟩ := Finpartition.mem_bot_iff.mp hCbot
    have hxs := mem_partFeasibleSet_iff.mp hxC s (Finset.mem_singleton_self s)
    fin_cases s
    · exact (hCnot (by decide)).elim
    · exact (hCnot (by decide)).elim
    · exact (hCnot (by decide)).elim
    · exact hxs
    · exact hxs
  refine ⟨attXset, attObj, attScen, 2 / 5, attPart, 0, by norm_num, by norm_num, hgt,
    continuous_apply 0, fun s ↦ ?_, ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact attObj_nonneg hx⟩,
    isUniqueLowerPartitionOptimal_attPart_zero, hx0JCC, hR, hnotR, hnew_lt, hM, hnotM,
    (lowerPartitionVal_att_eq_zero R).trans (lowerPartitionVal_att_eq_zero attPart).symm,
    (lowerPartitionVal_att_eq_zero M).trans (lowerPartitionVal_att_eq_zero attPart).symm⟩
  fin_cases s
  · exact isClosed_univ
  · exact isClosed_univ
  · exact isClosed_le continuous_const
      ((continuous_apply 0).add (continuous_const.mul (continuous_apply 1)))
  · exact isClosed_le continuous_const (continuous_apply 0)
  · exact isClosed_le continuous_const (continuous_apply 0)

end AttainmentCounterexample

/-! ### 2. Omitted `#P.parts > ⌊τ * Fintype.card S⌋₊` threshold counterexample -/

section MergerThresholdCounterexample

private def threshXset : Set (Fin 2 → ℝ) := {0, fun _ ↦ 4}

private def threshObj (x : Fin 2 → ℝ) : ℝ := x 0 + x 1

private def threshScen (_ : Fin 4) : Set (Fin 2 → ℝ) := {x | 4 ≤ x 0 ∧ 4 ≤ x 1}

private lemma floor_half_four : ⌊(1 / 2 : ℝ) * Fintype.card (Fin 4)⌋₊ = 2 := by
  rw [show (1 / 2 : ℝ) * Fintype.card (Fin 4) = (2 : ℕ) by norm_num [Fintype.card_fin],
    Nat.floor_natCast]

/-- On `Fin 4` equiprobable scenarios and a two-point finite decision set `Xset` with `τ = 1 / 2`
and `P = ⊤` (`#P.parts = 1 ≤ 2 = ⌊τ * Fintype.card (Fin 4)⌋₊`), `x₀ = 0` is the unique
lower-partition optimal solution on `P` and is weighted-JCC infeasible, and
`R = algRefinement Xs τ P x₀` excludes `x₀` with
`lowerPartitionVal ... P < (newParts P R).inf (subsetMinCost Xset f Xs)`, yet every partition `M`
with `#M.parts = #P.parts` keeps `x₀` feasible with unchanged optimal value and
`#(algMerge Xs τ P R x₀).parts ≠ #P.parts`. -/
theorem erratum_merger_without_card_parts_gt_floor :
    ∃ (Xset : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℝ) (Xs : Fin 4 → Set (Fin 2 → ℝ))
      (τ : ℝ) (P : Finpartition (Finset.univ : Finset (Fin 4))) (x₀ : Fin 2 → ℝ),
      let R := algRefinement Xs τ P x₀
      Xset.Finite ∧ 0 < τ ∧ τ < 1 ∧
      IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight (Fin 4)) τ P x₀ ∧
      ¬ IsWeightedJCCFeasible Xset Xs (uniformScenarioWeight (Fin 4)) τ x₀ ∧
      IsAlgRefinementOutput Xs τ P x₀ R ∧
      ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight (Fin 4)) τ R x₀ ∧
      lowerPartitionVal Xset f Xs (uniformScenarioWeight (Fin 4)) τ P <
        (newParts P R).inf (subsetMinCost Xset f Xs) ∧
      (∀ M : Finpartition (Finset.univ : Finset (Fin 4)), #M.parts = #P.parts →
        IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight (Fin 4)) τ M x₀ ∧
        lowerPartitionVal Xset f Xs (uniformScenarioWeight (Fin 4)) τ M =
          lowerPartitionVal Xset f Xs (uniformScenarioWeight (Fin 4)) τ P) ∧
      #(algMerge Xs τ P R x₀).parts ≠ #P.parts := by
  let P : Finpartition (Finset.univ : Finset (Fin 4)) := ⊤
  let R := algRefinement threshScen (1 / 2) P 0
  have hpartsP : P.parts = {Finset.univ} := Finpartition.parts_top Finset.univ_nonempty.ne_empty
  have hcardP : #P.parts = 1 := by rw [hpartsP, Finset.card_singleton]
  have hcardP_le : #P.parts ≤ ⌊(1 / 2 : ℝ) * Fintype.card (Fin 4)⌋₊ := by
    rw [hcardP, floor_half_four]; omega
  have hx0P : IsLowerPartitionFeasible threshXset threshScen (uniformScenarioWeight (Fin 4))
      (1 / 2) P 0 :=
    isLowerPartitionFeasible_uniform_of_card_parts_le (by norm_num) hcardP_le (Or.inl rfl)
  have hx0_opt : IsUniqueLowerPartitionOptimal threshXset threshObj threshScen
      (uniformScenarioWeight (Fin 4)) (1 / 2) P 0 := by
    refine isUniqueLowerPartitionOptimal_iff.mpr
      ⟨isLowerPartitionOptimal_iff.mpr ⟨hx0P, fun y hy ↦ ?_⟩, fun y hy hle ↦ ?_⟩
    · rcases (isLowerPartitionFeasible_iff.mp hy).1 with rfl | rfl <;> norm_num [threshObj]
    · rcases (isLowerPartitionFeasible_iff.mp hy).1 with rfl | rfl
      · rfl
      · norm_num [threshObj] at hle
  have hx0JCC : ¬ IsWeightedJCCFeasible threshXset threshScen (uniformScenarioWeight (Fin 4))
      (1 / 2) 0 := by
    rw [isWeightedJCCFeasible_uniform_iff (by norm_num), floor_half_four]
    rintro ⟨-, hle⟩
    have huniv : infeasibleScenarios threshScen 0 = Finset.univ := by
      ext s; simp [mem_infeasibleScenarios_iff, threshScen]
    rw [huniv, Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hR : IsAlgRefinementOutput threshScen (1 / 2) P 0 R :=
    isAlgRefinementOutput_algRefinement (by norm_num) hx0P hx0JCC
  have hnotR : ¬ IsLowerPartitionFeasible threshXset threshScen (uniformScenarioWeight (Fin 4))
      (1 / 2) R 0 := hR.not_isLowerPartitionFeasible (by norm_num) hx0P
  have hval_lt : lowerPartitionVal threshXset threshObj threshScen (uniformScenarioWeight (Fin 4))
      (1 / 2) P < (newParts P R).inf (subsetMinCost threshXset threshObj threshScen) := by
    rw [(isUniqueLowerPartitionOptimal_iff.mp hx0_opt).1.lowerPartitionVal_eq_coe]
    refine lt_of_lt_of_le (b := ((8 : ℝ) : WithTop ℝ))
      (WithTop.coe_lt_coe.mpr (by norm_num [threshObj]))
      (Finset.le_inf fun C hC ↦ le_subsetMinCost fun x _ hxC ↦ WithTop.coe_le_coe.mpr ?_)
    obtain ⟨s, hs⟩ := R.nonempty_of_mem_parts (mem_newParts_iff.mp hC).1
    obtain ⟨hx0, hx1⟩ := mem_partFeasibleSet_iff.mp hxC s hs
    dsimp [threshObj]
    linarith
  have hinfP : infeasibleParts threshScen P 0 = {Finset.univ} := by
    ext B
    rw [mem_infeasibleParts_iff, hpartsP, Finset.mem_singleton]
    refine ⟨fun h ↦ h.1, ?_⟩
    rintro rfl
    exact ⟨rfl, fun h ↦ by
      have h0 := (mem_partFeasibleSet_iff.mp h 0 (Finset.mem_univ 0)).1
      norm_num at h0⟩
  have hcardR : #R.parts = 3 := by
    rw [(isAlgRefinementOutput_iff.mp hR).2.1, hcardP, refinementExtraSize_apply, floor_half_four,
      hinfP, Finset.card_singleton]
  have halgM_eq : algMerge threshScen (1 / 2) P R 0 = R := by
    rw [algMerge_def]
    split_ifs with h0 _ h2
    · rw [hcardP, floor_half_four] at h0; omega
    · rfl
    · have h2l := h2.1
      rw [hcardP, floor_half_four] at h2l; omega
    · rfl
  exact ⟨threshXset, threshObj, threshScen, 1 / 2, P, 0,
    (Set.finite_singleton _).insert _, by norm_num, by norm_num, hx0_opt, hx0JCC, hR, hnotR,
    hval_lt, fun M hMcard ↦
      ⟨isLowerPartitionFeasible_uniform_of_card_parts_le (by norm_num) (hMcard ▸ hcardP_le)
          (Or.inl rfl),
        (lowerPartitionVal_uniform_eq_sInf_Xset_of_card_parts_le threshXset threshObj threshScen
          (by norm_num) (hMcard ▸ hcardP_le)).trans
          (lowerPartitionVal_uniform_eq_sInf_Xset_of_card_parts_le threshXset threshObj threshScen
            (by norm_num) hcardP_le).symm⟩,
    by rw [halgM_eq, hcardR, hcardP]; omega⟩

end MergerThresholdCounterexample

/-! ### 3. Arbitrary target-size refinement counterexample for merger exclusion -/

section ArbitraryRefinementMergerCounterexample

private def arbScen (s : Fin 4) : Set (Fin 2 → ℝ) :=
  if s = 0 ∨ s = 1 then Set.univ else {x | 4 ≤ x 0 ∧ 4 ≤ x 1}

private def arbCoarsePart : Finpartition (Finset.univ : Finset (Fin 4)) :=
  mkExplicitPartition {{0, 1}, {2, 3}} (by decide) (by decide) (by decide)

private def arbBadRef : Finpartition (Finset.univ : Finset (Fin 4)) :=
  mkExplicitPartition {{0}, {1}, {2, 3}} (by decide) (by decide) (by decide)

private lemma floor_quarter_four : ⌊(1 / 4 : ℝ) * Fintype.card (Fin 4)⌋₊ = 1 := by
  rw [show (1 / 4 : ℝ) * Fintype.card (Fin 4) = (1 : ℕ) by norm_num [Fintype.card_fin],
    Nat.floor_natCast]

private lemma infeasibleParts_arbCoarsePart_zero :
    infeasibleParts arbScen arbCoarsePart 0 = {{2, 3}} := by
  ext B
  rw [mem_infeasibleParts_iff]
  change (B ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) ∧
    0 ∉ partFeasibleSet arbScen B) ↔ B ∈ ({{2, 3}} : Finset (Finset (Fin 4)))
  constructor
  · rintro ⟨hB, hnot⟩
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exfalso
      refine hnot (mem_partFeasibleSet_iff.mpr fun s hs ↦ ?_)
      rcases Finset.mem_insert.mp hs with rfl | hs1
      · simp [arbScen]
      · obtain rfl := Finset.mem_singleton.mp hs1
        simp [arbScen]
    · exact hB
  · intro hB
    obtain rfl := Finset.mem_singleton.mp hB
    exact ⟨by decide, fun h ↦ by
      have h2 := mem_partFeasibleSet_iff.mp h 2 (by decide)
      norm_num [arbScen] at h2⟩

/-- On `Fin 4` equiprobable scenarios and a two-point finite decision set `Xset` with `τ = 1 / 4`
and `P` having parts `{{0, 1}, {2, 3}}` (`⌊τ * Fintype.card (Fin 4)⌋₊ = 1 < 2 = #P.parts`),
`x₀ = 0` is the unique lower-partition optimal solution on `P` and is weighted-JCC infeasible, and
splitting the satisfied block `{0, 1}` yields `R ≤ P` (`R.parts = {{0}, {1}, {2, 3}}`) of exact
target cardinality `#R.parts = #P.parts + refinementExtraSize Xs τ P x₀`, yet every merger `M` of
`R` with `#M.parts = #P.parts` keeps `x₀` lower-partition feasible. -/
theorem erratum_merger_of_arbitrary_refinement_card_eq :
    ∃ (Xset : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℝ) (Xs : Fin 4 → Set (Fin 2 → ℝ))
      (τ : ℝ) (P R : Finpartition (Finset.univ : Finset (Fin 4))) (x₀ : Fin 2 → ℝ),
      Xset.Finite ∧ 0 < τ ∧ τ < 1 ∧ ⌊τ * Fintype.card (Fin 4)⌋₊ < #P.parts ∧
      IsUniqueLowerPartitionOptimal Xset f Xs (uniformScenarioWeight (Fin 4)) τ P x₀ ∧
      ¬ IsWeightedJCCFeasible Xset Xs (uniformScenarioWeight (Fin 4)) τ x₀ ∧
      R ≤ P ∧ #R.parts = #P.parts + refinementExtraSize Xs τ P x₀ ∧
      ∀ M : Finpartition (Finset.univ : Finset (Fin 4)), R ≤ M → #M.parts = #P.parts →
        IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight (Fin 4)) τ M x₀ := by
  let Xset : Set (Fin 2 → ℝ) := {0, fun _ ↦ 4}
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1
  have hx0P : IsLowerPartitionFeasible Xset arbScen (uniformScenarioWeight (Fin 4)) (1 / 4)
      arbCoarsePart 0 := by
    rw [isLowerPartitionFeasible_uniform_iff (by norm_num), floor_quarter_four,
      infeasibleParts_arbCoarsePart_zero, Finset.card_singleton]
    exact ⟨Or.inl rfl, le_rfl⟩
  have hx0_opt : IsUniqueLowerPartitionOptimal Xset f arbScen (uniformScenarioWeight (Fin 4))
      (1 / 4) arbCoarsePart 0 := by
    refine isUniqueLowerPartitionOptimal_iff.mpr
      ⟨isLowerPartitionOptimal_iff.mpr ⟨hx0P, fun y hy ↦ ?_⟩, fun y hy hle ↦ ?_⟩
    · rcases (isLowerPartitionFeasible_iff.mp hy).1 with rfl | rfl <;> norm_num [f]
    · rcases (isLowerPartitionFeasible_iff.mp hy).1 with rfl | rfl
      · rfl
      · norm_num [f] at hle
  have hx0JCC : ¬ IsWeightedJCCFeasible Xset arbScen (uniformScenarioWeight (Fin 4)) (1 / 4)
      0 := by
    rw [isWeightedJCCFeasible_uniform_iff (by norm_num), floor_quarter_four]
    rintro ⟨-, hle⟩
    have h2 : (2 : Fin 4) ∈ infeasibleScenarios arbScen 0 := by
      rw [mem_infeasibleScenarios_iff]; norm_num [arbScen]
    have h3 : (3 : Fin 4) ∈ infeasibleScenarios arbScen 0 := by
      rw [mem_infeasibleScenarios_iff]; norm_num [arbScen]
    exact absurd (Finset.one_lt_card.mpr ⟨2, h2, 3, h3, by decide⟩) (by omega)
  have hRP : arbBadRef ≤ arbCoarsePart := by
    intro B hB
    change B ∈ ({{0}, {1}, {2, 3}} : Finset (Finset (Fin 4))) at hB
    rcases Finset.mem_insert.mp hB with rfl | hB
    · exact ⟨{0, 1}, by decide, by decide⟩
    · rcases Finset.mem_insert.mp hB with rfl | hB
      · exact ⟨{0, 1}, by decide, by decide⟩
      · obtain rfl := Finset.mem_singleton.mp hB
        exact ⟨{2, 3}, by decide, le_rfl⟩
  have hcardR : #arbBadRef.parts =
      #arbCoarsePart.parts + refinementExtraSize arbScen (1 / 4) arbCoarsePart 0 := by
    rw [refinementExtraSize_apply, floor_quarter_four, infeasibleParts_arbCoarsePart_zero,
      Finset.card_singleton]
    decide
  refine ⟨Xset, f, arbScen, 1 / 4, arbCoarsePart, arbBadRef, 0,
    (Set.finite_singleton _).insert _, by norm_num, by norm_num,
    by rw [floor_quarter_four]; decide, hx0_opt, hx0JCC, hRP, hcardR, fun M hRM hMcard ↦ ?_⟩
  have hM2 : #M.parts = 2 := hMcard.trans (by decide)
  obtain ⟨K, hKM, h23K⟩ := hRM (by decide : ({2, 3} : Finset (Fin 4)) ∈ arbBadRef.parts)
  have hcard_er := Finset.card_erase_add_one hKM
  obtain ⟨B, hBe⟩ := Finset.card_pos.mp (by omega : 0 < #(M.parts.erase K))
  obtain ⟨hBK, hBM⟩ := Finset.mem_erase.mp hBe
  have hdisj : Disjoint B {2, 3} := (M.disjoint hBM hKM hBK).mono_right h23K
  have hB_feas : B ∈ feasibleParts arbScen M 0 := by
    refine mem_feasibleParts_iff.mpr ⟨hBM, mem_partFeasibleSet_iff.mpr fun s hsB ↦ ?_⟩
    have hs23 : s ∉ ({2, 3} : Finset (Fin 4)) := Finset.disjoint_left.mp hdisj hsB
    fin_cases s
    · simp [arbScen]
    · simp [arbScen]
    · exact (hs23 (by decide)).elim
    · exact (hs23 (by decide)).elim
  rw [isLowerPartitionFeasible_uniform_iff_sub_le_card_feasibleParts (by norm_num),
    floor_quarter_four, hM2]
  have hpos : 1 ≤ #(feasibleParts arbScen M 0) := Finset.card_pos.mpr ⟨B, hB_feas⟩
  exact ⟨Or.inl rfl, by omega⟩

end ArbitraryRefinementMergerCounterexample

/-! ### 4. Paper-literal `δ`-feasible region counterexample -/

section PaperLiteralDeltaRegionCounterexample

private def litXset : Set (Fin 2 → ℝ) := {0, fun _ ↦ 1}

private def litObj (x : Fin 2 → ℝ) : ℝ := x 0 + x 1

private def litScen (_ : Fin 4) : Set (Fin 2 → ℝ) := {x | 1 ≤ x 0 ∧ 1 ≤ x 1}

private def litPart : Finpartition (Finset.univ : Finset (Fin 4)) :=
  mkExplicitPartition {{0}, {1}, {2, 3}} (by decide) (by decide) (by decide)

private lemma feasibleParts_litPart_zero : feasibleParts litScen litPart 0 = ∅ := by
  ext B
  simp only [mem_feasibleParts_iff, Finset.notMem_empty, iff_false, not_and]
  intro hBP hxB
  obtain ⟨s, hs⟩ := litPart.nonempty_of_mem_parts hBP
  have h0 := (mem_partFeasibleSet_iff.mp hxB s hs).1
  norm_num at h0

private lemma eq_ones_of_mem_paperLiteralDeltaFeasibleRegion {x : Fin 2 → ℝ}
    (hx : x ∈ paperLiteralDeltaFeasibleRegion litXset litObj litScen (1 / 2) litPart 1) :
    x = fun _ ↦ 1 := by
  obtain ⟨hx_sub, hineq⟩ := mem_paperLiteralDeltaFeasibleRegion_iff.mp hx
  have hcardP : #litPart.parts = 3 := by decide
  have hfl : ⌊(1 / 2 : ℝ) * (#litPart.parts : ℝ)⌋ = 1 := by
    rw [hcardP]; exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rcases (mem_objSublevelRegion_iff.mp hx_sub).1 with rfl | rfl
  · rw [hfl, hcardP, feasibleParts_litPart_zero, Finset.card_empty] at hineq
    omega
  · rfl

/-- On `Fin 4` equiprobable scenarios and a two-point finite decision set `Xset` with `τ = 1 / 2`
and `P` having parts `{{0}, {1}, {2, 3}}` (`#P.parts = 3`, so `⌊τ * (#P.parts : ℝ)⌋ = 1` whereas
`⌊τ * Fintype.card (Fin 4)⌋ = 2`), both the disjoint pair `P₁ = {{0}}`, `P₂ = {{1}}` (`δ = 1`) and
the two-block family `ℬ = {{0}, {1}}` (`δ = 2`) cover `paperLiteralDeltaFeasibleRegion`, yet every
partition `M` of size `#P.parts - 1` has strictly smaller `lowerPartitionVal` than `P`. -/
theorem erratum_paper_literal_delta_feasible_region :
    ∃ (Xset : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℝ) (Xs : Fin 4 → Set (Fin 2 → ℝ))
      (τ : ℝ) (P : Finpartition (Finset.univ : Finset (Fin 4)))
      (P₁ P₂ ℬ : Finset (Finset (Fin 4))),
      Xset.Finite ∧ 0 < τ ∧ τ < 1 ∧ BddBelow (f '' Xset) ∧
      P₁ ⊆ P.parts ∧ P₂ ⊆ P.parts ∧ #P₁ = 1 ∧ #P₂ = 1 ∧ Disjoint P₁ P₂ ∧
      paperLiteralDeltaFeasibleRegion Xset f Xs τ P 1 ⊆
        (⋂ B ∈ P₁, partFeasibleSet Xs B) ∪ (⋂ B ∈ P₂, partFeasibleSet Xs B) ∧
      ℬ ⊆ P.parts ∧ #ℬ = 2 ∧
      paperLiteralDeltaFeasibleRegion Xset f Xs τ P (2 - 1) ⊆
        ⋂ B ∈ ℬ, partFeasibleSet Xs B ∧
      ∀ M : Finpartition (Finset.univ : Finset (Fin 4)), #M.parts = #P.parts - 1 →
        lowerPartitionVal Xset f Xs (uniformScenarioWeight (Fin 4)) τ M <
          lowerPartitionVal Xset f Xs (uniformScenarioWeight (Fin 4)) τ P := by
  let P₁ : Finset (Finset (Fin 4)) := {{0}}
  let P₂ : Finset (Finset (Fin 4)) := {{1}}
  let ℬ : Finset (Finset (Fin 4)) := {{0}, {1}}
  have hfin : litXset.Finite := (Set.finite_singleton _).insert _
  have hfloor4 : ⌊(1 / 2 : ℝ) * Fintype.card (Fin 4)⌋₊ = 2 := by
    rw [show (1 / 2 : ℝ) * Fintype.card (Fin 4) = (2 : ℕ) by norm_num [Fintype.card_fin],
      Nat.floor_natCast]
  have hcardP : #litPart.parts = 3 := by decide
  have h1P : IsLowerPartitionFeasible litXset litScen (uniformScenarioWeight (Fin 4)) (1 / 2)
      litPart (fun _ ↦ 1) := by
    rw [isLowerPartitionFeasible_uniform_iff_sub_le_card_feasibleParts (by norm_num), hfloor4,
      hcardP]
    have h0mem : ({0} : Finset (Fin 4)) ∈ feasibleParts litScen litPart (fun _ ↦ 1) :=
      mem_feasibleParts_iff.mpr ⟨by decide, mem_partFeasibleSet_iff.mpr fun _ _ ↦ ⟨le_rfl, le_rfl⟩⟩
    have hpos : 1 ≤ #(feasibleParts litScen litPart (fun _ ↦ 1)) :=
      Finset.card_pos.mpr ⟨{0}, h0mem⟩
    exact ⟨Or.inr rfl, by omega⟩
  have hnot0P : ¬ IsLowerPartitionFeasible litXset litScen (uniformScenarioWeight (Fin 4)) (1 / 2)
      litPart 0 := by
    rw [isLowerPartitionFeasible_uniform_iff_sub_le_card_feasibleParts (by norm_num), hfloor4,
      hcardP, feasibleParts_litPart_zero, Finset.card_empty]
    rintro ⟨-, hle⟩
    omega
  have hvalP : lowerPartitionVal litXset litObj litScen (uniformScenarioWeight (Fin 4)) (1 / 2)
      litPart = ((2 : ℝ) : WithTop ℝ) := by
    refine (lowerPartitionVal_eq_coe_of_isMin h1P fun y hy ↦ ?_).trans
      (WithTop.coe_eq_coe.mpr (by norm_num [litObj]))
    rcases (isLowerPartitionFeasible_iff.mp hy).1 with rfl | rfl
    · exact (hnot0P hy).elim
    · exact le_rfl
  refine ⟨litXset, litObj, litScen, 1 / 2, litPart, P₁, P₂, ℬ, hfin, by norm_num, by norm_num,
    (hfin.image litObj).bddBelow, by decide, by decide, by decide, by decide, by decide,
    fun x hx ↦ Or.inl (Set.mem_iInter₂.mpr fun B _ ↦ by
      rw [eq_ones_of_mem_paperLiteralDeltaFeasibleRegion hx]
      exact mem_partFeasibleSet_iff.mpr fun _ _ ↦ ⟨le_rfl, le_rfl⟩),
    by decide, by decide, fun x hx ↦ Set.mem_iInter₂.mpr fun B _ ↦ by
      rw [eq_ones_of_mem_paperLiteralDeltaFeasibleRegion hx]
      exact mem_partFeasibleSet_iff.mpr fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
    fun M hMcard ↦ ?_⟩
  have hMle : #M.parts ≤ ⌊(1 / 2 : ℝ) * Fintype.card (Fin 4)⌋₊ := by
    rw [hMcard, hcardP, hfloor4]
  have h0M : IsLowerPartitionFeasible litXset litScen (uniformScenarioWeight (Fin 4)) (1 / 2) M 0 :=
    isLowerPartitionFeasible_uniform_of_card_parts_le (by norm_num) hMle (Or.inl rfl)
  have hvalM : lowerPartitionVal litXset litObj litScen (uniformScenarioWeight (Fin 4)) (1 / 2) M =
      ((0 : ℝ) : WithTop ℝ) := by
    refine (lowerPartitionVal_eq_coe_of_isMin h0M fun y hy ↦ ?_).trans
      (WithTop.coe_eq_coe.mpr (by norm_num [litObj]))
    rcases (isLowerPartitionFeasible_iff.mp hy).1 with rfl | rfl <;> norm_num [litObj]
  rw [hvalM, hvalP]
  exact WithTop.coe_lt_coe.mpr (by norm_num)

end PaperLiteralDeltaRegionCounterexample

/-! ### 5 & 6. Single-level split LP-duality counterexamples -/

section SingleLevelSplitCounterexamples

private def errSplitPi : Fin 3 → Bool → ℝ
  | 0, false => 1
  | 0, true => 0
  | 1, false => 1
  | 1, true => 0
  | 2, false => 0
  | 2, true => 1

private lemma isSplitAssignment_errSplitPi :
    IsSplitAssignment (Finset.univ : Finset (Fin 3)) {1, 2} errSplitPi := by
  rw [isSplitAssignment_iff]
  refine ⟨fun s _ b ↦ by fin_cases s <;> cases b <;> simp [errSplitPi, Optimization.isBinary_iff],
    fun s _ ↦ by fin_cases s <;> simp [errSplitPi], fun b ↦ ?_⟩
  rw [Finset.univ_inter]
  cases b <;> norm_num [errSplitPi]

private lemma sum_univ_subtype_fin_three (g : ↥(Finset.univ : Finset (Fin 3)) → ℝ) :
    ∑ s : ↥(Finset.univ : Finset (Fin 3)), g s =
      g ⟨0, Finset.mem_univ 0⟩ + g ⟨1, Finset.mem_univ 1⟩ + g ⟨2, Finset.mem_univ 2⟩ := by
  rw [Finset.univ_eq_attach,
    Finset.sum_attach (Finset.univ : Finset (Fin 3)) (fun x ↦ g ⟨x, Finset.mem_univ x⟩),
    Fin.sum_univ_three]

private def indBS (s : Fin 3) (i : Fin 2) : ℝ := if i = 0 then (s.val + 1 : ℝ) else 0

private def indCost (i : Fin 2) : ℝ := if i = 0 then 1 else 0

private def indEtaS : Bool → ↥(Finset.univ : Finset (Fin 3)) → Fin 2 → ℝ
  | false, ⟨0, _⟩ => 0
  | false, ⟨1, _⟩ => fun i ↦ if i = 0 then 1 else 0
  | false, ⟨2, _⟩ => 0
  | true, ⟨0, _⟩ => 0
  | true, ⟨1, _⟩ => 0
  | true, ⟨2, _⟩ => fun i ↦ if i = 0 then 1 else 0

private lemma isRepairedSingleLevelSplitFeasible_ind :
    IsRepairedSingleLevelSplitFeasible (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) indBS indCost (Finset.univ : Finset (Fin 3))
      {1, 2} errSplitPi 0 indEtaS 2 := by
  rw [isRepairedSingleLevelSplitFeasible_iff]
  refine ⟨isSplitAssignment_errSplitPi, fun b ↦ ?_⟩
  cases b <;> refine ⟨?_, ?_, fun _ ↦ le_rfl,
    fun ⟨s, _⟩ i ↦ by fin_cases s <;> fin_cases i <;> norm_num [indEtaS],
    fun ⟨s, _⟩ i ↦ by fin_cases s <;> fin_cases i <;> norm_num [errSplitPi, indEtaS]⟩
  · rw [sum_univ_subtype_fin_three]
    simp [dotProduct, indBS, indEtaS]
    norm_num
  · ext j
    simp only [Matrix.transpose_one, Matrix.one_mulVec, Pi.zero_apply, zero_add, Finset.sum_apply]
    rw [sum_univ_subtype_fin_three]
    fin_cases j <;> norm_num [indEtaS, indCost]
  · rw [sum_univ_subtype_fin_three]
    simp [dotProduct, indBS, indEtaS]
  · ext j
    simp only [Matrix.transpose_one, Matrix.one_mulVec, Pi.zero_apply, zero_add, Finset.sum_apply]
    rw [sum_univ_subtype_fin_three]
    fin_cases j <;> norm_num [indEtaS, indCost]

/-- On `Fin 3` scenarios and `Fin 2 → ℝ` decisions with two-row scenario blocks (`κ s = Fin 2`) and
objective `c = (1, 0)`, valid split assignments exist, every valid split assignment has
primal-feasible and bounded-below lower-level branch LPs, and `IsRepairedSingleLevelSplitFeasible`
attains the bilevel optimum `2`, yet no `(π, ηX, ηS, α)` satisfies
`IsPaperLiteralSingleLevelSplitFeasible` because the literal indicator equality
`1 - π s.1 b = (if ηS b s i = 0 then 1 else 0)` forces positive dual multipliers on the inactive
second coordinate where `c 1 = 0`. -/
theorem erratum_single_level_split_indicator_equality_infeasible :
    ∃ (AX : Matrix (Fin 2) (Fin 2) ℝ) (bX : Fin 2 → ℝ) (AS : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
      (bS : Fin 3 → Fin 2 → ℝ) (c : Fin 2 → ℝ) (R₁ infS : Finset (Fin 3)),
      (∃ π : Fin 3 → Bool → ℝ, IsSplitAssignment R₁ infS π) ∧
      (∀ (π : Fin 3 → Bool → ℝ), IsSplitAssignment R₁ infS π → ∀ b : Bool,
        (∃ x, IsSplitLowerLPFeasible AX bX AS bS R₁ π b x) ∧
          BddBelow ((c ⬝ᵥ ·) '' {x | IsSplitLowerLPFeasible AX bX AS bS R₁ π b x})) ∧
      (∃ (π : Fin 3 → Bool → ℝ) (ηX : Bool → Fin 2 → ℝ) (ηS : Bool → ↥R₁ → Fin 2 → ℝ),
        IsRepairedSingleLevelSplitFeasible AX bX AS bS c R₁ infS π ηX ηS 2 ∧
          min (splitLowerLPVal AX bX AS bS c R₁ π false)
            (splitLowerLPVal AX bX AS bS c R₁ π true) = (2 : WithTop ℝ)) ∧
      ¬ ∃ (π : Fin 3 → Bool → ℝ) (ηX : Bool → Fin 2 → ℝ) (ηS : Bool → ↥R₁ → Fin 2 → ℝ) (α : ℝ),
        IsPaperLiteralSingleLevelSplitFeasible AX bX AS bS c R₁ infS π ηX ηS α := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let R₁ : Finset (Fin 3) := Finset.univ
  let infS : Finset (Fin 3) := {1, 2}
  refine ⟨I₂, 0, fun _ ↦ I₂, indBS, indCost, R₁, infS, ⟨errSplitPi, isSplitAssignment_errSplitPi⟩,
    fun π hπ b ↦ ⟨⟨fun _ ↦ 3, ?_⟩, ⟨0, ?_⟩⟩,
    ⟨errSplitPi, 0, indEtaS, isRepairedSingleLevelSplitFeasible_ind, ?_⟩, ?_⟩
  · rw [isSplitLowerLPFeasible_iff, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
    refine ⟨fun i ↦ by simp [I₂], fun s hs i ↦ mul_le_mul_of_nonneg_left ?_ ?_⟩
    · fin_cases s <;> fin_cases i <;> norm_num [indBS, I₂]
    · exact ((isSplitAssignment_iff.mp hπ).1 s hs b).nonneg
  · rintro _ ⟨x, hx, rfl⟩
    have hx0 := LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff.mp
      (isSplitLowerLPFeasible_iff.mp hx).1 0
    simp [I₂] at hx0
    simpa [dotProduct, Fin.sum_univ_two, indCost] using hx0
  · refine le_antisymm ((min_le_left _ _).trans ?_)
      (le_min (isRepairedSingleLevelSplitFeasible_ind.coe_le_splitLowerLPVal false)
        (isRepairedSingleLevelSplitFeasible_ind.coe_le_splitLowerLPVal true))
    rw [splitLowerLPVal_def]
    let x₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 0
    have hx₂ : IsSplitLowerLPFeasible I₂ 0 (fun _ ↦ I₂) indBS R₁ errSplitPi false x₂ := by
      rw [isSplitLowerLPFeasible_iff, LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
      exact ⟨fun i ↦ by fin_cases i <;> norm_num [I₂, x₂],
        fun s _ i ↦ by fin_cases s <;> fin_cases i <;> norm_num [errSplitPi, indBS, I₂, x₂]⟩
    have hlow : ((2 : ℝ) : WithTop ℝ) ∈ lowerBounds
        ((fun x ↦ ((indCost ⬝ᵥ x : ℝ) : WithTop ℝ)) ''
          {x | IsSplitLowerLPFeasible I₂ 0 (fun _ ↦ I₂) indBS R₁ errSplitPi false x}) := by
      rintro _ ⟨x, hx, rfl⟩
      exact WithTop.coe_le_coe.mpr
        (isRepairedSingleLevelSplitFeasible_ind.le_dotProduct_of_isSplitLowerLPFeasible false hx)
    exact ((WithTop.isGLB_sInf' ⟨((2 : ℝ) : WithTop ℝ), hlow⟩).1 ⟨x₂, hx₂, rfl⟩).trans_eq
      (WithTop.coe_eq_coe.mpr (by simp [dotProduct, indCost, x₂]))
  · rintro ⟨π, ηX, ηS, α, hlit⟩
    obtain ⟨hπ, hdual⟩ := isPaperLiteralSingleLevelSplitFeasible_iff.mp hlit
    obtain ⟨s₀, hs₀_inter⟩ := hπ.assignedSplitSubset_inter_nonempty false
    obtain ⟨hs₀R, hπ1⟩ := mem_assignedSplitSubset_iff.mp (Finset.mem_inter.mp hs₀_inter).1
    obtain ⟨-, heq, hnX, hnS, hind⟩ := hdual false
    let u₀ : ↥R₁ := ⟨s₀, hs₀R⟩
    have hind0 := hind u₀ 1
    change 1 - π s₀ false = if ηS false u₀ 1 = 0 then (1 : ℝ) else 0 at hind0
    rw [hπ1, sub_self] at hind0
    have hne0 : ηS false u₀ 1 ≠ 0 := fun h0 ↦ by simp [h0] at hind0
    have hpos : 0 < ηS false u₀ 1 := lt_of_le_of_ne (hnS u₀ 1) hne0.symm
    have hcoord := congrFun heq 1
    simp only [I₂, Matrix.transpose_one, Matrix.one_mulVec, Pi.add_apply, Finset.sum_apply,
      indCost, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte] at hcoord
    have hle_sum : ηS false u₀ 1 ≤ ∑ s : ↥R₁, ηS false s 1 :=
      Finset.single_le_sum (fun s _ ↦ hnS s 1) (Finset.mem_univ u₀)
    linarith [hnX 1]

/-- On `Fin 3` scenarios and `Fin 2 → ℝ` decisions where the base inequalities `1 ≤ x 0` and
`0 ≤ -x 0` are contradictory (`AX = Matrix.of ...`, `bX = (1, 0)`) and `c = (0, 1)`, a valid split
assignment `π₀` exists whose lower-level branch LPs have empty (`BddBelow`) objective images and
extended-real optimal value `splitLowerLPVal = ⊤` (so `(α : WithTop ℝ) ≤ min ...` holds for every
`α : ℝ`), yet no `(π, ηX, ηS, α)` satisfies `IsRepairedSingleLevelSplitFeasible` because the dual
system is simultaneously infeasible. -/
theorem erratum_single_level_split_without_primal_feasibility :
    ∃ (AX : Matrix (Fin 2) (Fin 2) ℝ) (bX : Fin 2 → ℝ) (AS : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
      (bS : Fin 3 → Fin 2 → ℝ) (c : Fin 2 → ℝ) (R₁ infS : Finset (Fin 3))
      (π₀ : Fin 3 → Bool → ℝ),
      IsSplitAssignment R₁ infS π₀ ∧
      (∀ b : Bool,
        BddBelow ((c ⬝ᵥ ·) '' {x | IsSplitLowerLPFeasible AX bX AS bS R₁ π₀ b x}) ∧
          splitLowerLPVal AX bX AS bS c R₁ π₀ b = ⊤) ∧
      (∀ α : ℝ, (α : WithTop ℝ) ≤ min (splitLowerLPVal AX bX AS bS c R₁ π₀ false)
        (splitLowerLPVal AX bX AS bS c R₁ π₀ true)) ∧
      ¬ ∃ (π : Fin 3 → Bool → ℝ) (ηX : Bool → Fin 2 → ℝ) (ηS : Bool → ↥R₁ → Fin 2 → ℝ) (α : ℝ),
        IsRepairedSingleLevelSplitFeasible AX bX AS bS c R₁ infS π ηX ηS α := by
  let AX : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 else -1) else 0
  let bX : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let AS : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  let bS : Fin 3 → Fin 2 → ℝ := fun _ _ ↦ 0
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let R₁ : Finset (Fin 3) := Finset.univ
  let infS : Finset (Fin 3) := {1, 2}
  have hempty : ∀ b : Bool, {x | IsSplitLowerLPFeasible AX bX AS bS R₁ errSplitPi b x} = ∅ := by
    intro b
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hprim := LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff.mp
      (isSplitLowerLPFeasible_iff.mp hx).1
    have h0 := hprim 0
    have h1 := hprim 1
    simp [AX, bX, Matrix.mulVec, dotProduct] at h0 h1
    linarith
  have hval_top : ∀ b : Bool, splitLowerLPVal AX bX AS bS c R₁ errSplitPi b = ⊤ := fun b ↦ by
    rw [splitLowerLPVal_def, hempty b, Set.image_empty, WithTop.sInf_empty]
  refine ⟨AX, bX, AS, bS, c, R₁, infS, errSplitPi, isSplitAssignment_errSplitPi,
    fun b ↦ ⟨by rw [hempty b, Set.image_empty]; exact bddBelow_empty, hval_top b⟩,
    fun α ↦ by rw [hval_top false, hval_top true, min_self]; exact le_top, ?_⟩
  rintro ⟨π, ηX, ηS, α, hrep⟩
  have heq := congrFun ((isRepairedSingleLevelSplitFeasible_iff.mp hrep).2 false).2.1 1
  simp [AX, AS, c, Matrix.mulVec, dotProduct] at heq

end SingleLevelSplitCounterexamples

end ChanceConstrained

end Papers.arxiv_2312_13180
