module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Borges, Otto Sahlgrens, Sami
   Koivunen, Kostas Stefanidis, Thomas Olsson, Arto Laitinen, "Computational Team Assembly with
   Fairness Constraints", arXiv:2306.07023, https://arxiv.org/abs/2306.07023. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Defs.Unbundled
public import Papers.arxiv_2306_07023.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Minimal
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith

/-!
# Multi-Objective Pareto Dominance and Two-Stage Team Assembly (Algorithm 1)

This module formalizes finite multi-objective Pareto optimization via Mathlib's `MinimalFor` and
pointwise `Pi` ordering, together with the two-stage team-assembly algorithm from Section 4.1
(`sec:mobj`, Algorithm 1 `alg:mobj`) and the single-objective selection variants from Section 6 of
*Computational Team Assembly with Fairness Constraints* (`arXiv:2306.07023`). It also formalizes
the paper's literal prose dominance wording (`main.tex:234, 246`) and raw-cost Stage 1 filtering
for exact comparison in `ExamplesAndNotes`.

## Main definitions

* `Papers.arxiv_2306_07023.ParetoDominates`, `paretoFront`: standard minimization Pareto
  dominance and finite Pareto front (`MinimalFor`).
* `Papers.arxiv_2306_07023.LiteralDominates`, `literalNonDominated`: literal dominance predicate
  from `main.tex:234, 246` (requiring only strict improvement in at least one coordinate).
* `Papers.arxiv_2306_07023.CandidatePool.filterCandidatesWithProjectSkills`: Stage 1 candidate
  skill filter $U_p$ (`main.tex:200, 231-233`).
* `Papers.arxiv_2306_07023.CandidatePool.paretoCandidates`, `rawCostParetoCandidates`: Stage 1
  Pareto candidate sets under extended costs in `WithTop ℝ` and raw costs in `ℝ`.
* `Papers.arxiv_2306_07023.CandidatePool.coveringTeams`, `paretoTeams`, `selectTopSumTeam`,
  `selectTopObjectiveTeam`: Stage 2 coverage filtering, Pareto team filtering, `Top-Sum` overall
  unfairness minimization, and single-objective selection configurations.

## Main results

* Strict partial order laws, nonemptiness (`paretoFront_nonempty`), external stability
  (`exists_le_mem_paretoFront`), and idempotence (`paretoFront_idem`) of finite Pareto fronts.
* Positive weighted-sum scalarization (`mem_paretoFront_of_weightedSum_min`) via
  `MinimalFor.of_strictMonoOn_comp` and exactness of restricting `Top-Sum` and single-objective
  minimization to the Pareto front.
* Utopia characterization of `literalNonDominated` (`mem_literalNonDominated_iff_forall_le`).
* Stage 1 coverage and minimum skill-cost preservation (`coveredSkills_paretoCandidates_eq`,
  `exists_mem_paretoCandidates_le_cost`).
* Full correctness and global optimality of Stage 2 selection (`selectTopSumTeam_spec`,
  `selectTopObjectiveTeam_spec`, `selectTopSumTeam_of_subset_powersetCard`).
-/

public section

namespace Papers.arxiv_2306_07023

universe u v w z

/-! ### Finite Multi-Objective Pareto Dominance and Pareto Fronts -/

section GeneralPareto

variable {X : Type u} {ι : Type w} {α : Type z}

/-- Standard minimization Pareto dominance: `x` Pareto-dominates `y` under objective vector `f`
iff `f x i ≤ f y i` for all coordinates `i` and `f x i < f y i` for at least one coordinate. -/
def ParetoDominates [Preorder α] (f : X → ι → α) (x y : X) : Prop :=
  (∀ i, f x i ≤ f y i) ∧ ∃ i, f x i < f y i

/-- Coordinatewise characterization of `ParetoDominates`. -/
theorem paretoDominates_iff [Preorder α] {f : X → ι → α} {x y : X} :
    ParetoDominates f x y ↔ (∀ i, f x i ≤ f y i) ∧ ∃ i, f x i < f y i := by
  rfl

/-- Standard Pareto dominance coincides with strict inequality in Mathlib's pointwise `Pi`
preorder. -/
theorem paretoDominates_iff_lt [Preorder α] {f : X → ι → α} {x y : X} :
    ParetoDominates f x y ↔ f x < f y := by
  rw [ParetoDominates, lt_iff_le_not_ge]
  constructor
  · rintro ⟨hle, i, hlt⟩
    refine ⟨hle, fun hge ↦ hlt.not_ge (hge i)⟩
  · rintro ⟨hle, hnot⟩
    refine ⟨hle, ?_⟩
    by_contra hall
    push Not at hall
    apply hnot
    intro i
    by_contra hni
    exact hall i (lt_iff_le_not_ge.mpr ⟨hle i, hni⟩)

/-- Standard Pareto dominance is irreflexive. -/
theorem paretoDominates_irrefl [Preorder α] (f : X → ι → α) (x : X) :
    ¬ ParetoDominates f x x := by
  rw [paretoDominates_iff_lt]
  exact lt_irrefl _

/-- Standard Pareto dominance is asymmetric. -/
theorem paretoDominates_asymm [Preorder α] {f : X → ι → α} {x y : X}
    (h : ParetoDominates f x y) : ¬ ParetoDominates f y x := by
  rw [paretoDominates_iff_lt] at h ⊢
  exact lt_asymm h

/-- Standard Pareto dominance is transitive. -/
theorem paretoDominates_trans [Preorder α] {f : X → ι → α} {x y z : X}
    (hxy : ParetoDominates f x y) (hyz : ParetoDominates f y z) : ParetoDominates f x z := by
  rw [paretoDominates_iff_lt] at hxy hyz ⊢
  exact lt_trans hxy hyz

/-- The finite Pareto front `MultiObjective(S, min)` consisting of all elements of `S` that are
minimal with respect to `f` in the pointwise `Pi` preorder. -/
noncomputable def paretoFront [Preorder α] (S : Finset X) (f : X → ι → α) : Finset X := by
  classical
  exact S.filter (fun x ↦ MinimalFor (· ∈ S) f x)

/-- Membership in `paretoFront S f` is equivalent to Mathlib's `MinimalFor (· ∈ S) f`. -/
theorem mem_paretoFront_iff_minimalFor [Preorder α] {S : Finset X} {f : X → ι → α} {x : X} :
    x ∈ paretoFront S f ↔ MinimalFor (· ∈ S) f x := by
  classical
  simp only [paretoFront, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.prop, h⟩⟩

/-- An element `x` belongs to `paretoFront S f` iff `x ∈ S` and no `y ∈ S` Pareto-dominates
`x`. -/
theorem mem_paretoFront_iff [Preorder α] {S : Finset X} {f : X → ι → α} {x : X} :
    x ∈ paretoFront S f ↔ x ∈ S ∧ ∀ y ∈ S, ¬ ParetoDominates f y x := by
  rw [mem_paretoFront_iff_minimalFor, minimalFor_iff_forall_lt]
  constructor
  · rintro ⟨hx, hmin⟩
    exact ⟨hx, fun y hy hdom ↦ hmin (paretoDominates_iff_lt.mp hdom) hy⟩
  · rintro ⟨hx, hmin⟩
    exact ⟨hx, fun y hlt hy ↦ hmin y hy (paretoDominates_iff_lt.mpr hlt)⟩

/-- The Pareto front is a subset of the original finite set. -/
theorem paretoFront_subset [Preorder α] (S : Finset X) (f : X → ι → α) :
    paretoFront S f ⊆ S := by
  intro x hx
  exact (mem_paretoFront_iff.mp hx).1

/-- No two elements of `paretoFront S f` Pareto-dominate one another. -/
theorem paretoFront_antichain [Preorder α] {S : Finset X} {f : X → ι → α} {x y : X}
    (hx : x ∈ paretoFront S f) (hy : y ∈ paretoFront S f) : ¬ ParetoDominates f x y :=
  (mem_paretoFront_iff.mp hy).2 x (paretoFront_subset S f hx)

/-- Every nonempty finite set has a nonempty Pareto front. -/
theorem paretoFront_nonempty [Preorder α] {S : Finset X} (f : X → ι → α) (hS : S.Nonempty) :
    (paretoFront S f).Nonempty := by
  obtain ⟨x, hx⟩ := Finset.exists_maximalFor (OrderDual.toDual ∘ f) S hS
  refine ⟨x, mem_paretoFront_iff_minimalFor.mpr ?_⟩
  rw [minimalFor_iff_forall_lt]
  refine ⟨hx.prop, fun y hlt hy ↦ ?_⟩
  exact hx.not_gt hy hlt

/-- External stability of the finite Pareto front: every element `x ∈ S` is weakly dominated by
some element `y ∈ paretoFront S f`. -/
theorem exists_le_mem_paretoFront [Preorder α] {S : Finset X} {f : X → ι → α} {x : X}
    (hx : x ∈ S) : ∃ y ∈ paretoFront S f, f y ≤ f x := by
  classical
  let below : Finset X := S.filter (fun z ↦ f z ≤ f x)
  have hx_below : x ∈ below := Finset.mem_filter.mpr ⟨hx, le_rfl⟩
  obtain ⟨y, hy⟩ := paretoFront_nonempty f ⟨x, hx_below⟩
  have hy_mem : y ∈ below := paretoFront_subset below f hy
  have hyS : y ∈ S := (Finset.mem_filter.mp hy_mem).1
  have hy_le : f y ≤ f x := (Finset.mem_filter.mp hy_mem).2
  refine ⟨y, mem_paretoFront_iff.mpr ⟨hyS, ?_⟩, hy_le⟩
  intro z hz hdom
  have hz_lt : f z < f y := paretoDominates_iff_lt.mp hdom
  have hz_below : z ∈ below := Finset.mem_filter.mpr ⟨hz, hz_lt.le.trans hy_le⟩
  exact (mem_paretoFront_iff.mp hy).2 z hz_below hdom

/-- Applying `paretoFront` twice yields the same Pareto front. -/
theorem paretoFront_idem [Preorder α] (S : Finset X) (f : X → ι → α) :
    paretoFront (paretoFront S f) f = paretoFront S f := by
  ext x
  rw [mem_paretoFront_iff]
  constructor
  · intro h; exact h.1
  · intro hx
    exact ⟨hx, fun y hy ↦ paretoFront_antichain hy hx⟩

/-- Positive weighted-sum scalarization theorem: if `w i > 0` for all `i`, then any global
minimizer of `∑ i, w i * f x i` over `S` belongs to `paretoFront S f`. -/
theorem mem_paretoFront_of_weightedSum_min [Fintype ι] {S : Finset X} {f : X → ι → ℝ}
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) {x : X} (hx : x ∈ S)
    (hmin : ∀ y ∈ S, ∑ i, w i * f x i ≤ ∑ i, w i * f y i) :
    x ∈ paretoFront S f := by
  let g : (ι → ℝ) → ℝ := fun v ↦ ∑ i, w i * v i
  have hg_mono : StrictMono g := by
    intro a b hab
    obtain ⟨hle, i, hlt⟩ := (paretoDominates_iff_lt (f := id)).mpr hab
    exact Finset.sum_lt_sum
      (fun j _ ↦ mul_le_mul_of_nonneg_left (hle j) (hw j).le)
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hlt (hw i)⟩
  have hmin_comp : MinimalFor (· ∈ S) (g ∘ f) x := by
    rw [minimalFor_iff_forall_lt]
    exact ⟨hx, fun y hlt hy ↦ hlt.not_ge (hmin y hy)⟩
  exact mem_paretoFront_iff_minimalFor.mpr
    (hmin_comp.of_strictMonoOn_comp (hg_mono.strictMonoOn _))

/-- Exactness of positive weighted-sum minimization over `paretoFront`: an element `x ∈ S`
globally minimizes `∑ i, w i * f · i` over `S` iff `x ∈ paretoFront S f` and `x` minimizes the
weighted sum over `paretoFront S f`. -/
theorem isMin_weightedSum_iff_paretoFront [Fintype ι] {S : Finset X} {f : X → ι → ℝ}
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) {x : X} :
    (x ∈ S ∧ ∀ y ∈ S, ∑ i, w i * f x i ≤ ∑ i, w i * f y i) ↔
      (x ∈ paretoFront S f ∧ ∀ y ∈ paretoFront S f, ∑ i, w i * f x i ≤ ∑ i, w i * f y i) := by
  constructor
  · rintro ⟨hx, hmin⟩
    exact ⟨mem_paretoFront_of_weightedSum_min hw hx hmin,
      fun y hy ↦ hmin y (paretoFront_subset S f hy)⟩
  · rintro ⟨hx, hmin⟩
    refine ⟨paretoFront_subset S f hx, fun y hy ↦ ?_⟩
    obtain ⟨z, hz, hzy⟩ := exists_le_mem_paretoFront (f := f) hy
    have hsum_le : ∑ i, w i * f z i ≤ ∑ i, w i * f y i :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hzy i) (hw i).le
    exact (hmin z hz).trans hsum_le

/-- Single-objective exactness on the Pareto front: for every nonempty finite set `S` and every
objective coordinate `i`, there exists a Pareto-optimal element `x ∈ paretoFront S f` that
attains the global minimum of coordinate `i` over all of `S`. -/
theorem exists_mem_paretoFront_coord_min [LinearOrder α] {S : Finset X} (f : X → ι → α)
    (hS : S.Nonempty) (i : ι) :
    ∃ x ∈ paretoFront S f, ∀ y ∈ S, f x i ≤ f y i := by
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image S (fun z ↦ f z i) hS
  obtain ⟨x, hx, hxx₀⟩ := exists_le_mem_paretoFront (f := f) hx₀
  exact ⟨x, hx, fun y hy ↦ (hxx₀ i).trans (hmin y hy)⟩

/-! ### Paper's Literal Prose Dominance Wording (`main.tex:234, 246`) -/

/-- Literal dominance predicate from `main.tex:234, 246` ("dominates another if it has at least
one objective with a lower value"), omitting the weak coordinatewise dominance condition
`∀ j, f x j ≤ f y j`. -/
def LiteralDominates [Preorder α] (f : X → ι → α) (x y : X) : Prop :=
  ∃ i, f x i < f y i

/-- Coordinatewise characterization of `LiteralDominates`. -/
theorem literalDominates_iff [Preorder α] {f : X → ι → α} {x y : X} :
    LiteralDominates f x y ↔ ∃ i, f x i < f y i := by
  rfl

/-- Elements of `S` not dominated by any element of `S` under `LiteralDominates`. -/
noncomputable def literalNonDominated [Preorder α] (S : Finset X) (f : X → ι → α) : Finset X := by
  classical
  exact S.filter (fun x ↦ ∀ y ∈ S, ¬ LiteralDominates f y x)

/-- Exact characterization of `literalNonDominated` in linear orders: an element survives the
paper's literal dominance criterion iff it is a componentwise (utopia) minimum across all
objectives simultaneously. -/
theorem mem_literalNonDominated_iff_forall_le [LinearOrder α] {S : Finset X} {f : X → ι → α}
    {x : X} :
    x ∈ literalNonDominated S f ↔ x ∈ S ∧ ∀ y ∈ S, ∀ i, f x i ≤ f y i := by
  classical
  simp only [literalNonDominated, Finset.mem_filter, LiteralDominates, not_exists, not_lt]

end GeneralPareto

/-! ### Two-Stage Team Assembly Algorithm (Algorithm 1, `main.tex:191-249`) -/

namespace CandidatePool

section AlgorithmOne

variable {Skill : Type u} {Candidate : Type v} [DecidableEq Skill]
  (I : CandidatePool Skill Candidate)

/-- Stage 1a (`FilterCandidatesWithProjectSkills(U, P)`, `main.tex:200, 231-233`):
the subset `U_p ⊆ U` of candidates possessing at least one required skill in `S ∩ P`. -/
noncomputable def filterCandidatesWithProjectSkills (P : Finset Skill) : Finset Candidate := by
  classical
  exact I.pool.filter (fun u ↦ ∃ s ∈ I.skills ∩ P, I.HasSkill u s)

/-- Membership characterization of `U_p`: `u ∈ U_p` iff `u ∈ U` and `u` has at least one skill
in `S ∩ P`. -/
theorem mem_filterCandidatesWithProjectSkills_iff {P : Finset Skill} {u : Candidate} :
    u ∈ I.filterCandidatesWithProjectSkills P ↔
      u ∈ I.pool ∧ ∃ s ∈ I.skills ∩ P, I.HasSkill u s := by
  classical
  simp [filterCandidatesWithProjectSkills]

/-- Equivalent characterization of `U_p`: `u ∈ U_p` iff `u ∈ U` and `memberCost u P > 0`. -/
theorem mem_filterCandidatesWithProjectSkills_iff_memberCost_pos {P : Finset Skill}
    {u : Candidate} :
    u ∈ I.filterCandidatesWithProjectSkills P ↔ u ∈ I.pool ∧ 0 < I.memberCost u P := by
  rw [I.mem_filterCandidatesWithProjectSkills_iff, I.memberCost_pos_iff]

/-- Equivalent characterization of `U_p` matching `|u ∩ P| > 0` (`main.tex:233`). -/
theorem mem_filterCandidatesWithProjectSkills_iff_skills_nonempty {P : Finset Skill}
    {u : Candidate} :
    u ∈ I.filterCandidatesWithProjectSkills P ↔
      u ∈ I.pool ∧ (I.candidateSkills u ∩ P).Nonempty := by
  rw [I.mem_filterCandidatesWithProjectSkills_iff]
  constructor
  · rintro ⟨hu, s, hs, hhas⟩
    rcases Finset.mem_inter.mp hs with ⟨hsS, hsP⟩
    exact ⟨hu, s, Finset.mem_inter.mpr ⟨I.mem_candidateSkills_iff.mpr ⟨hsS, hhas⟩, hsP⟩⟩
  · rintro ⟨hu, s, hs⟩
    rcases Finset.mem_inter.mp hs with ⟨hcs, hsP⟩
    rcases I.mem_candidateSkills_iff.mp hcs with ⟨hsS, hhas⟩
    exact ⟨hu, s, Finset.mem_inter.mpr ⟨hsS, hsP⟩, hhas⟩

/-- `U_p` is always a subset of the candidate pool `U`. -/
theorem filterCandidatesWithProjectSkills_subset_pool (P : Finset Skill) :
    I.filterCandidatesWithProjectSkills P ⊆ I.pool := by
  intro u hu
  exact (I.mem_filterCandidatesWithProjectSkills_iff.mp hu).1

/-- Restricting any team `T ⊆ U` to candidates in `U_p` leaves covered project skills unchanged. -/
theorem coveredSkills_inter_filterCandidates [DecidableEq Candidate] {T : Finset Candidate}
    (hT : T ⊆ I.pool) (P : Finset Skill) :
    I.coveredSkills (T ∩ I.filterCandidatesWithProjectSkills P) P = I.coveredSkills T P := by
  ext s
  simp only [mem_coveredSkills_iff, Finset.mem_inter]
  constructor
  · rintro ⟨hsS, hsP, u, ⟨huT, _⟩, hhas⟩
    exact ⟨hsS, hsP, u, huT, hhas⟩
  · rintro ⟨hsS, hsP, u, huT, hhas⟩
    refine ⟨hsS, hsP, u, ⟨huT, ?_⟩, hhas⟩
    exact I.mem_filterCandidatesWithProjectSkills_iff.mpr
      ⟨hT huT, s, Finset.mem_inter.mpr ⟨hsS, hsP⟩, hhas⟩

/-- Restricting any team `T ⊆ U` to candidates in `U_p` leaves `teamCost` unchanged. -/
theorem teamCost_inter_filterCandidates [DecidableEq Candidate] {T : Finset Candidate}
    (hT : T ⊆ I.pool) (P : Finset Skill) :
    I.teamCost (T ∩ I.filterCandidatesWithProjectSkills P) P = I.teamCost T P := by
  rw [teamCost_eq_sum_memberCost, teamCost_eq_sum_memberCost]
  refine Finset.sum_subset Finset.inter_subset_left fun u huT huNot ↦ ?_
  have hnot : ¬ (0 < I.memberCost u P) := by
    intro hpos
    apply huNot
    exact Finset.mem_inter.mpr
      ⟨huT, I.mem_filterCandidatesWithProjectSkills_iff_memberCost_pos.mpr ⟨hT huT, hpos⟩⟩
  exact le_antisymm (not_lt.mp hnot) (I.memberCost_nonneg u P)

/-- Restricting any team `T ⊆ U` to candidates in `U_p` leaves `costAttribute` unchanged for
each sensitive attribute class. -/
theorem costAttribute_inter_filterCandidates [DecidableEq Candidate] {T : Finset Candidate}
    (hT : T ⊆ I.pool) (P : Finset Skill) (a : SensitiveAttr) :
    I.costAttribute (T ∩ I.filterCandidatesWithProjectSkills P) P a =
      I.costAttribute T P a := by
  rw [costAttribute_eq_sum_memberCost, costAttribute_eq_sum_memberCost]
  have hsub : I.membersWithAttr (T ∩ I.filterCandidatesWithProjectSkills P) a ⊆
      I.membersWithAttr T a := by
    intro u hu
    rw [mem_membersWithAttr_iff] at hu ⊢
    exact ⟨(Finset.mem_inter.mp hu.1).1, hu.2⟩
  refine Finset.sum_subset hsub fun u hu huNot ↦ ?_
  rw [mem_membersWithAttr_iff] at hu
  have hnot : ¬ (0 < I.memberCost u P) := by
    intro hpos
    apply huNot
    rw [mem_membersWithAttr_iff]
    exact ⟨Finset.mem_inter.mpr
      ⟨hu.1, I.mem_filterCandidatesWithProjectSkills_iff_memberCost_pos.mpr ⟨hT hu.1, hpos⟩⟩,
      hu.2⟩
  exact le_antisymm (not_lt.mp hnot) (I.memberCost_nonneg u P)

/-- Restricting any team `T ⊆ U` to candidates in `U_p` leaves `costDiff` unchanged. -/
theorem costDiff_inter_filterCandidates [DecidableEq Candidate] {T : Finset Candidate}
    (hT : T ⊆ I.pool) (P : Finset Skill) :
    I.costDiff (T ∩ I.filterCandidatesWithProjectSkills P) P = I.costDiff T P := by
  rw [costDiff_eq_abs_div, costDiff_eq_abs_div,
    I.costAttribute_inter_filterCandidates hT P .a0,
    I.costAttribute_inter_filterCandidates hT P .a1,
    I.teamCost_inter_filterCandidates hT P]

/-- Stage 1b (`paretoCandidates = MultiObjective(U_p, min)`, `main.tex:201, 234`):
non-dominated candidates in `U_p` with respect to extended skill costs in `WithTop ℝ` on
`S ∩ P` (missing skills have cost `⊤`). -/
noncomputable def paretoCandidates (P : Finset Skill) : Finset Candidate :=
  paretoFront (I.filterCandidatesWithProjectSkills P)
    (fun u (s : { s : Skill // s ∈ I.skills ∩ P }) ↦ I.skillCostOrTop u s.1)

/-- Alternative Stage 1b filtering minimizing raw real costs `θ(s, u) ∈ ℝ` directly on `S ∩ P`
(where missing skills have cost `0`). Formalized to compare with `paretoCandidates` in
`ExamplesAndNotes`. -/
noncomputable def rawCostParetoCandidates (P : Finset Skill) : Finset Candidate :=
  paretoFront (I.filterCandidatesWithProjectSkills P)
    (fun u (s : { s : Skill // s ∈ I.skills ∩ P }) ↦ I.cost s.1 u)

/-- `paretoCandidates P` is a subset of `U_p`. -/
theorem paretoCandidates_subset_filterCandidates (P : Finset Skill) :
    I.paretoCandidates P ⊆ I.filterCandidatesWithProjectSkills P :=
  paretoFront_subset _ _

/-- Membership characterization of `paretoCandidates`. -/
theorem mem_paretoCandidates_iff {P : Finset Skill} {u : Candidate} :
    u ∈ I.paretoCandidates P ↔
      u ∈ I.filterCandidatesWithProjectSkills P ∧
        ∀ v ∈ I.filterCandidatesWithProjectSkills P,
          ¬ ParetoDominates
            (fun c (s : { s : Skill // s ∈ I.skills ∩ P }) ↦ I.skillCostOrTop c s.1) v u :=
  mem_paretoFront_iff

/-- Membership characterization of `rawCostParetoCandidates`. -/
theorem mem_rawCostParetoCandidates_iff {P : Finset Skill} {u : Candidate} :
    u ∈ I.rawCostParetoCandidates P ↔
      u ∈ I.filterCandidatesWithProjectSkills P ∧
        ∀ v ∈ I.filterCandidatesWithProjectSkills P,
          ¬ ParetoDominates
            (fun c (s : { s : Skill // s ∈ I.skills ∩ P }) ↦ I.cost s.1 c) v u :=
  mem_paretoFront_iff

/-- `paretoCandidates P` is a subset of the candidate pool `U`. -/
theorem paretoCandidates_subset_pool (P : Finset Skill) :
    I.paretoCandidates P ⊆ I.pool :=
  (I.paretoCandidates_subset_filterCandidates P).trans
    (I.filterCandidatesWithProjectSkills_subset_pool P)

/-- Whenever `U_p` is nonempty, `paretoCandidates P` is nonempty. -/
theorem paretoCandidates_nonempty {P : Finset Skill}
    (hne : (I.filterCandidatesWithProjectSkills P).Nonempty) :
    (I.paretoCandidates P).Nonempty :=
  paretoFront_nonempty _ hne

/-- Stage 1 skill-cost preservation: for every candidate `u ∈ U` possessing a required skill
`s ∈ S ∩ P`, there exists a Stage 1 Pareto candidate `v ∈ paretoCandidates P` who also possesses
skill `s` at cost at most `θ(s, u)`. -/
theorem exists_mem_paretoCandidates_le_cost {P : Finset Skill} {u : Candidate} {s : Skill}
    (hu : u ∈ I.pool) (hs : s ∈ I.skills ∩ P) (hhas : I.HasSkill u s) :
    ∃ v ∈ I.paretoCandidates P, I.HasSkill v s ∧ I.cost s v ≤ I.cost s u := by
  have hu_up : u ∈ I.filterCandidatesWithProjectSkills P :=
    I.mem_filterCandidatesWithProjectSkills_iff.mpr ⟨hu, s, hs, hhas⟩
  obtain ⟨v, hv, hle⟩ := exists_le_mem_paretoFront
    (f := fun c (t : { t : Skill // t ∈ I.skills ∩ P }) ↦ I.skillCostOrTop c t.1) hu_up
  have hvs := (I.skillCostOrTop_le_iff.mp (hle ⟨s, hs⟩)) hhas
  exact ⟨v, hv, hvs.1, hvs.2⟩

/-- Stage 1 coverage preservation: the set of project skills covered by `paretoCandidates P`
equals the set of project skills covered by the entire candidate pool `U`. -/
theorem coveredSkills_paretoCandidates_eq (P : Finset Skill) :
    I.coveredSkills (I.paretoCandidates P) P = I.coveredSkills I.pool P := by
  ext s
  simp only [mem_coveredSkills_iff]
  constructor
  · rintro ⟨hsS, hsP, v, hv, hhas⟩
    exact ⟨hsS, hsP, v, I.paretoCandidates_subset_pool P hv, hhas⟩
  · rintro ⟨hsS, hsP, u, hu, hhas⟩
    obtain ⟨v, hv, hvs, _⟩ := I.exists_mem_paretoCandidates_le_cost hu
      (Finset.mem_inter.mpr ⟨hsS, hsP⟩) hhas
    exact ⟨hsS, hsP, v, hv, hvs⟩

/-- If the full candidate pool `U` covers project `P`, then `paretoCandidates P` also covers
`P`. -/
theorem coversProject_paretoCandidates_of_pool {P : Finset Skill}
    (hcov : I.CoversProject I.pool P) :
    I.CoversProject (I.paretoCandidates P) P := by
  rw [coversProject_eq_iff, coverage_eq_card] at hcov ⊢
  rw [I.coveredSkills_paretoCandidates_eq]
  exact hcov

/-- Stage 2a (`main.tex:209`): filter a finite family of sampled candidate teams to those whose
coverage equals `|P|`. -/
noncomputable def coveringTeams (sampledTeams : Finset (Finset Candidate)) (P : Finset Skill) :
    Finset (Finset Candidate) := by
  classical
  exact sampledTeams.filter (fun T ↦ I.CoversProject T P)

/-- Membership characterization of `coveringTeams`. -/
theorem mem_coveringTeams_iff {sampledTeams : Finset (Finset Candidate)} {P : Finset Skill}
    {T : Finset Candidate} :
    T ∈ I.coveringTeams sampledTeams P ↔ T ∈ sampledTeams ∧ I.CoversProject T P := by
  classical
  simp [coveringTeams]

/-- `coveringTeams` is a subset of `sampledTeams`. -/
theorem coveringTeams_subset (sampledTeams : Finset (Finset Candidate)) (P : Finset Skill) :
    I.coveringTeams sampledTeams P ⊆ sampledTeams := by
  intro T hT
  exact (I.mem_coveringTeams_iff.mp hT).1

/-- Stage 2b (`paretoTeams = MultiObjective(candTeams, min)`, `main.tex:223, 246`):
the Pareto front of `coveringTeams` under the 5-objective fairness vector `objectiveVec`. -/
noncomputable def paretoTeams (sampledTeams : Finset (Finset Candidate)) (P : Finset Skill) :
    Finset (Finset Candidate) :=
  paretoFront (I.coveringTeams sampledTeams P) (fun T ↦ I.objectiveVec T P)

/-- `paretoTeams` is a subset of `coveringTeams`. -/
theorem paretoTeams_subset_coveringTeams (sampledTeams : Finset (Finset Candidate))
    (P : Finset Skill) :
    I.paretoTeams sampledTeams P ⊆ I.coveringTeams sampledTeams P :=
  paretoFront_subset _ _

/-- Membership characterization of `paretoTeams`. -/
theorem mem_paretoTeams_iff {sampledTeams : Finset (Finset Candidate)} {P : Finset Skill}
    {T : Finset Candidate} :
    T ∈ I.paretoTeams sampledTeams P ↔
      T ∈ I.coveringTeams sampledTeams P ∧
        ∀ T' ∈ I.coveringTeams sampledTeams P,
          ¬ ParetoDominates (fun t ↦ I.objectiveVec t P) T' T :=
  mem_paretoFront_iff

/-- `paretoTeams` is nonempty iff `coveringTeams` is nonempty. -/
theorem paretoTeams_nonempty_iff (sampledTeams : Finset (Finset Candidate)) (P : Finset Skill) :
    (I.paretoTeams sampledTeams P).Nonempty ↔ (I.coveringTeams sampledTeams P).Nonempty := by
  constructor
  · intro h
    exact h.mono (I.paretoTeams_subset_coveringTeams sampledTeams P)
  · intro h
    exact paretoFront_nonempty _ h

/-- Stage 2c (`Top-Sum`, `main.tex:248`): select a team from `paretoTeams` minimizing
`overallUnfairness`, returning `none` iff no sampled team covers `P`. -/
noncomputable def selectTopSumTeam (sampledTeams : Finset (Finset Candidate)) (P : Finset Skill) :
    Option (Finset Candidate) := by
  classical
  exact
    if h : (I.paretoTeams sampledTeams P).Nonempty then
      some (Finset.exists_min_image (I.paretoTeams sampledTeams P)
        (fun T ↦ I.overallUnfairness T P) h).choose
    else
      none

/-- Single-objective Stage 2c configuration (`Top-Cost`, `Top-Workload`, `Top-Expertise`,
`Top-Repres.`, `Top-Cost Diff.`, `main.tex:267, 296-300`): select a team from `paretoTeams`
minimizing objective `obj`, returning `none` iff no sampled team covers `P`. -/
noncomputable def selectTopObjectiveTeam (sampledTeams : Finset (Finset Candidate))
    (P : Finset Skill) (obj : Objective) : Option (Finset Candidate) := by
  classical
  exact
    if h : (I.paretoTeams sampledTeams P).Nonempty then
      some (Finset.exists_min_image (I.paretoTeams sampledTeams P)
        (fun T ↦ I.objectiveVec T P obj) h).choose
    else
      none

/-- `selectTopSumTeam` returns `none` iff no sampled team covers `P`. -/
theorem selectTopSumTeam_eq_none_iff (sampledTeams : Finset (Finset Candidate)) (P : Finset Skill) :
    I.selectTopSumTeam sampledTeams P = none ↔ I.coveringTeams sampledTeams P = ∅ := by
  classical
  unfold selectTopSumTeam
  split_ifs with h
  · simp only [false_iff]
    exact ((I.paretoTeams_nonempty_iff sampledTeams P).mp h).ne_empty
  · simp only [true_iff]
    rw [Finset.not_nonempty_iff_eq_empty] at h
    by_contra hne
    have hpt := (I.paretoTeams_nonempty_iff sampledTeams P).mpr
      (Finset.nonempty_iff_ne_empty.mpr hne)
    exact hpt.ne_empty h

/-- Main Stage 2 correctness and global optimality theorem for Algorithm 1 (`Top-Sum`,
`main.tex:223-224, 246-248`): whenever at least one sampled team covers `P`, `selectTopSumTeam`
returns `some T` where `T` belongs to `paretoTeams`, covers `P`, is Pareto-optimal among all
covering teams, and globally minimizes `overallUnfairness` over ALL covering teams. -/
theorem selectTopSumTeam_spec {sampledTeams : Finset (Finset Candidate)} {P : Finset Skill}
    (hne : (I.coveringTeams sampledTeams P).Nonempty) :
    ∃ T, I.selectTopSumTeam sampledTeams P = some T ∧
      T ∈ I.paretoTeams sampledTeams P ∧
      T ∈ sampledTeams ∧
      I.CoversProject T P ∧
      MinimalFor (· ∈ I.coveringTeams sampledTeams P) (fun t ↦ I.objectiveVec t P) T ∧
      ∀ T' ∈ I.coveringTeams sampledTeams P,
        I.overallUnfairness T P ≤ I.overallUnfairness T' P := by
  classical
  have hpt : (I.paretoTeams sampledTeams P).Nonempty :=
    (I.paretoTeams_nonempty_iff sampledTeams P).mpr hne
  let hmin := Finset.exists_min_image (I.paretoTeams sampledTeams P)
    (fun T ↦ I.overallUnfairness T P) hpt
  let T := hmin.choose
  have hT_pt : T ∈ I.paretoTeams sampledTeams P := hmin.choose_spec.1
  have hT_min_pt : ∀ T' ∈ I.paretoTeams sampledTeams P,
      I.overallUnfairness T P ≤ I.overallUnfairness T' P := hmin.choose_spec.2
  have hT_cov_mem : T ∈ I.coveringTeams sampledTeams P :=
    I.paretoTeams_subset_coveringTeams sampledTeams P hT_pt
  have hT_sampled : T ∈ sampledTeams ∧ I.CoversProject T P :=
    I.mem_coveringTeams_iff.mp hT_cov_mem
  have hT_minimal : MinimalFor (· ∈ I.coveringTeams sampledTeams P)
      (fun t ↦ I.objectiveVec t P) T :=
    mem_paretoFront_iff_minimalFor.mp hT_pt
  -- Lift optimality from `paretoTeams` to all of `coveringTeams` via positive weighted sum `w ≡ 1`.
  have hT_global : ∀ T' ∈ I.coveringTeams sampledTeams P,
      I.overallUnfairness T P ≤ I.overallUnfairness T' P := by
    have hsum_eq : ∀ t, I.overallUnfairness t P =
        ∑ obj : Objective, (1 : ℝ) * I.objectiveVec t P obj := fun t ↦ by
      simp [I.overallUnfairness_eq_sum]
    have hiff := (isMin_weightedSum_iff_paretoFront
      (S := I.coveringTeams sampledTeams P) (f := fun t ↦ I.objectiveVec t P)
      (w := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) (x := T)).mpr
      ⟨hT_pt, fun T' hT' ↦ by simpa only [← hsum_eq] using hT_min_pt T' hT'⟩
    intro T' hT'
    simpa only [← hsum_eq] using hiff.2 T' hT'
  refine ⟨T, ?_, hT_pt, hT_sampled.1, hT_sampled.2, hT_minimal, hT_global⟩
  simp [selectTopSumTeam, hpt, T]

/-- Single-objective exactness theorem for Algorithm 1 (`Top-Cost`, `Top-Workload`,
`Top-Expertise`, `Top-Repres.`, `Top-Cost Diff.`, `main.tex:267, 296-300`): whenever at least one
sampled team covers `P`, `selectTopObjectiveTeam` returns `some T ∈ paretoTeams` that attains
the global minimum of `obj` across ALL covering teams. -/
theorem selectTopObjectiveTeam_spec {sampledTeams : Finset (Finset Candidate)} {P : Finset Skill}
    (hne : (I.coveringTeams sampledTeams P).Nonempty) (obj : Objective) :
    ∃ T, I.selectTopObjectiveTeam sampledTeams P obj = some T ∧
      T ∈ I.paretoTeams sampledTeams P ∧
      T ∈ sampledTeams ∧
      I.CoversProject T P ∧
      ∀ T' ∈ I.coveringTeams sampledTeams P,
        I.objectiveVec T P obj ≤ I.objectiveVec T' P obj := by
  classical
  have hpt : (I.paretoTeams sampledTeams P).Nonempty :=
    (I.paretoTeams_nonempty_iff sampledTeams P).mpr hne
  let hmin := Finset.exists_min_image (I.paretoTeams sampledTeams P)
    (fun T ↦ I.objectiveVec T P obj) hpt
  let T := hmin.choose
  have hT_pt : T ∈ I.paretoTeams sampledTeams P := hmin.choose_spec.1
  have hT_min_pt : ∀ T' ∈ I.paretoTeams sampledTeams P,
      I.objectiveVec T P obj ≤ I.objectiveVec T' P obj := hmin.choose_spec.2
  have hT_sampled : T ∈ sampledTeams ∧ I.CoversProject T P :=
    I.mem_coveringTeams_iff.mp (I.paretoTeams_subset_coveringTeams sampledTeams P hT_pt)
  have hT_global : ∀ T' ∈ I.coveringTeams sampledTeams P,
      I.objectiveVec T P obj ≤ I.objectiveVec T' P obj := by
    intro T' hT'
    obtain ⟨Tstar, hTstar_pt, hle⟩ := exists_le_mem_paretoFront
      (f := fun t ↦ I.objectiveVec t P) hT'
    exact (hT_min_pt Tstar hTstar_pt).trans (hle obj)
  refine ⟨T, ?_, hT_pt, hT_sampled.1, hT_sampled.2, hT_global⟩
  simp [selectTopObjectiveTeam, hpt, T]

/-- End-to-end two-stage soundness of Algorithm 1 (`alg:mobj`, `main.tex:191-227`): when
`sampledTeams` consists of `M`-element subsets of `paretoCandidates P` with `2 < M < |U|` and at
least one sampled team covers `P`, `selectTopSumTeam` returns an admissible team `T` (`IsTeam T`)
of size `M` drawn from `paretoCandidates P` that covers `P`, is Pareto-optimal, and globally
minimizes `overallUnfairness` over all covering sampled teams. -/
theorem selectTopSumTeam_of_subset_powersetCard {sampledTeams : Finset (Finset Candidate)}
    {P : Finset Skill} {M : ℕ}
    (hsamp : sampledTeams ⊆ (I.paretoCandidates P).powersetCard M)
    (hM_gt : 2 < M) (hM_lt : M < I.pool.card)
    (hne : (I.coveringTeams sampledTeams P).Nonempty) :
    ∃ T, I.selectTopSumTeam sampledTeams P = some T ∧
      I.IsTeam T ∧
      T ⊆ I.paretoCandidates P ∧
      T.card = M ∧
      I.CoversProject T P ∧
      MinimalFor (· ∈ I.coveringTeams sampledTeams P) (fun t ↦ I.objectiveVec t P) T ∧
      ∀ T' ∈ I.coveringTeams sampledTeams P,
        I.overallUnfairness T P ≤ I.overallUnfairness T' P := by
  obtain ⟨T, hsel, _, hTsamp, hTcov, hTmin, hTglob⟩ := I.selectTopSumTeam_spec hne
  have hpow := Finset.mem_powersetCard.mp (hsamp hTsamp)
  have hTpool : T ⊆ I.pool := hpow.1.trans (I.paretoCandidates_subset_pool P)
  have hTeam : I.IsTeam T := (I.isTeam_iff T).mpr ⟨hTpool, by omega, by omega⟩
  exact ⟨T, hsel, hTeam, hpow.1, hpow.2, hTcov, hTmin, hTglob⟩

end AlgorithmOne

end CandidatePool

end Papers.arxiv_2306_07023
