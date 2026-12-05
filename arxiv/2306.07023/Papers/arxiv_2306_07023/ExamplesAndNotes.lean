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

public import Papers.arxiv_2306_07023.Defs
public import Papers.arxiv_2306_07023.FairnessMetrics
public import Papers.arxiv_2306_07023.ParetoAlgorithm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Table 1 Verification, Joint Non-Vacuity Witnesses, and Formalization Notes

This module provides:

1. Exact verification of the Table 1 team example (`tab:team_example`, `main.tex:110-122`) and
   every qualitative comparison stated in Section 3 (`main.tex:110`).
2. Sharpness witness for the Workload–Representation–CostDiff coupling inequality
   (`abs_costDiff_sub_representation_le`).
3. Concrete non-degenerate witnesses and counterexamples supporting `## Formalization Notes` in
   `Papers/arxiv_2306_07023/README.md`:
   * Non-asymmetry and empty non-dominated set under the paper's literal prose dominance wording
     (`main.tex:234, 246`) contrasted with standard Pareto dominance.
   * Disagreement between `argmax` (`main.tex:224`) and `argmin` (`main.tex:248`) of overall
     unfairness on Pareto-optimal covering teams.
   * Loss of project coverage under Stage 1 raw-cost (`ℝ`) Pareto filtering contrasted with
     coverage preservation under extended-cost (`WithTop ℝ`) filtering.
   * Fairness blindness of Stage 1 Pareto candidate filtering (eliminating an entire protected
     class even when the candidate pool admits a balanced covering team).
   * End-to-end non-degenerate execution of Algorithm 1 showing genuine conflict between `Cost`
     and fairness objectives (`Representation`, `CostDiff`).
-/

public section

namespace Papers.arxiv_2306_07023

/-! ### Section 3 Table 1 Verification (`tab:team_example`, `main.tex:110-122`) -/

section TableOne

/-- Skill-cost matrix for Table 1 (`main.tex:116-121`), with an extra pool candidate (`u = 3`)
so that the 3-member example team `{0, 1, 2}` satisfies `2 < |T| < |U|` (`main.tex:135`).
Skills `0, 1, 2, 3` correspond to Req 1–Req 4; candidates `0, 1, 2` correspond to Members 1–3. -/
noncomputable def tableExampleCost (s u : Fin 4) : ℝ :=
  match u.1, s.1 with
  | 0, 1 => 35 / 1000
  | 1, 0 => 100 / 1000
  | 1, 3 => 22 / 1000
  | 2, 2 => 90 / 1000
  | 2, 3 => 81 / 1000
  | 3, _ => 50 / 1000
  | _, _ => 0

/-- Sensitive attribute assignment for Table 1 (`main.tex:118-120`): Member 1 (`0`) has Class `0`,
Members 2 and 3 (`1, 2`) have Class `1`, and extra pool member `3` has Class `0`. -/
def tableExampleAttr (u : Fin 4) : SensitiveAttr :=
  match u.1 with
  | 0 => .a0
  | 1 => .a1
  | 2 => .a1
  | _ => .a0

/-- Concrete `CandidatePool` encoding Table 1 (`tab:team_example`, `main.tex:111-122`). -/
noncomputable def tableExamplePool : CandidatePool (Fin 4) (Fin 4) where
  skills := Finset.univ
  pool := Finset.univ
  cost := tableExampleCost
  cost_nonneg s u := by
    fin_cases u <;> fin_cases s <;> norm_num [tableExampleCost]
  attr := tableExampleAttr

/-- The 3-member example team `{Member 1, Member 2, Member 3}` from Table 1. -/
def tableExampleTeam : Finset (Fin 4) := {0, 1, 2}

/-- The 4-requirement project `{Req 1, Req 2, Req 3, Req 4}` from Table 1. -/
def tableExampleProject : Finset (Fin 4) := Finset.univ

/-- The Table 1 team satisfies the paper's team-size condition `2 < |T| < |U|`. -/
theorem tableExample_isTeam : tableExamplePool.IsTeam tableExampleTeam := by
  rw [CandidatePool.isTeam_iff]
  refine ⟨Finset.subset_univ _, ?_, ?_⟩ <;> decide

/-- The Table 1 team fulfills all four project requirements (`coverage = 4`). -/
theorem tableExample_coversProject :
    tableExamplePool.CoversProject tableExampleTeam tableExampleProject := by
  rw [tableExamplePool.coversProject_iff (Finset.subset_univ _)]
  intro s _
  fin_cases s
  · refine ⟨1, by decide, ?_⟩
    norm_num [CandidatePool.hasSkill_iff, tableExamplePool, tableExampleCost]
  · refine ⟨0, by decide, ?_⟩
    norm_num [CandidatePool.hasSkill_iff, tableExamplePool, tableExampleCost]
  · refine ⟨2, by decide, ?_⟩
    norm_num [CandidatePool.hasSkill_iff, tableExamplePool, tableExampleCost]
  · refine ⟨1, by decide, ?_⟩
    norm_num [CandidatePool.hasSkill_iff, tableExamplePool, tableExampleCost]

/-- Exact member costs in Table 1: Member 1 costs `0.035`, Member 2 costs `0.122`, and Member 3
costs `0.171`, verifying that Member 1 has strictly lower cost than both other members
(`main.tex:110`). -/
theorem tableExample_memberCosts :
    tableExamplePool.memberCost 0 tableExampleProject = 35 / 1000 ∧
      tableExamplePool.memberCost 1 tableExampleProject = 122 / 1000 ∧
      tableExamplePool.memberCost 2 tableExampleProject = 171 / 1000 ∧
      tableExamplePool.memberCost 0 tableExampleProject <
        tableExamplePool.memberCost 1 tableExampleProject ∧
      tableExamplePool.memberCost 0 tableExampleProject <
        tableExamplePool.memberCost 2 tableExampleProject := by
  have h0 : tableExamplePool.memberCost 0 tableExampleProject = 35 / 1000 := by
    rw [CandidatePool.memberCost_eq_sum]
    simp [tableExamplePool, tableExampleProject, Fin.sum_univ_four, tableExampleCost]
  have h1 : tableExamplePool.memberCost 1 tableExampleProject = 122 / 1000 := by
    rw [CandidatePool.memberCost_eq_sum]
    simp only [tableExamplePool, tableExampleProject, Finset.inter_self, Fin.sum_univ_four]
    norm_num [tableExampleCost]
  have h2 : tableExamplePool.memberCost 2 tableExampleProject = 171 / 1000 := by
    rw [CandidatePool.memberCost_eq_sum]
    simp only [tableExamplePool, tableExampleProject, Finset.inter_self, Fin.sum_univ_four]
    norm_num [tableExampleCost]
  exact ⟨h0, h1, h2, by linarith, by linarith⟩

/-- Exact requirement costs in Table 1: Req 1 sums to `0.100`, Req 2 to `0.035`, Req 3 to `0.090`,
and Req 4 to `0.103`, verifying that Req 2 has strictly lower total cost than all other
requirements (`main.tex:110`). -/
theorem tableExample_reqCosts :
    tableExamplePool.reqCost 0 tableExampleTeam = 100 / 1000 ∧
      tableExamplePool.reqCost 1 tableExampleTeam = 35 / 1000 ∧
      tableExamplePool.reqCost 2 tableExampleTeam = 90 / 1000 ∧
      tableExamplePool.reqCost 3 tableExampleTeam = 103 / 1000 ∧
      tableExamplePool.reqCost 1 tableExampleTeam <
        tableExamplePool.reqCost 0 tableExampleTeam ∧
      tableExamplePool.reqCost 1 tableExampleTeam <
        tableExamplePool.reqCost 2 tableExampleTeam ∧
      tableExamplePool.reqCost 1 tableExampleTeam <
        tableExamplePool.reqCost 3 tableExampleTeam := by
  have hr0 : tableExamplePool.reqCost 0 tableExampleTeam = 100 / 1000 := by
    rw [CandidatePool.reqCost_eq_sum]
    simp only [tableExampleTeam, tableExamplePool, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
    norm_num [tableExampleCost]
  have hr1 : tableExamplePool.reqCost 1 tableExampleTeam = 35 / 1000 := by
    rw [CandidatePool.reqCost_eq_sum]
    simp only [tableExampleTeam, tableExamplePool, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
    norm_num [tableExampleCost]
  have hr2 : tableExamplePool.reqCost 2 tableExampleTeam = 90 / 1000 := by
    rw [CandidatePool.reqCost_eq_sum]
    simp only [tableExampleTeam, tableExamplePool, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
    norm_num [tableExampleCost]
  have hr3 : tableExamplePool.reqCost 3 tableExampleTeam = 103 / 1000 := by
    rw [CandidatePool.reqCost_eq_sum]
    simp only [tableExampleTeam, tableExamplePool, Finset.sum_insert, Finset.mem_insert,
      Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
    norm_num [tableExampleCost]
  exact ⟨hr0, hr1, hr2, hr3, by linarith, by linarith, by linarith⟩

/-- Exact total cost of the Table 1 team: `Cost(T, P) = 0.328 = 41 / 125`. -/
theorem tableExample_teamCost :
    tableExamplePool.teamCost tableExampleTeam tableExampleProject = 41 / 125 := by
  obtain ⟨h0, h1, h2, _, _⟩ := tableExample_memberCosts
  rw [CandidatePool.teamCost_eq_sum_memberCost]
  simp only [tableExampleTeam, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
  linarith

/-- Exact sensitive-attribute cost totals in Table 1: Class 0 incurs `0.035 = 7 / 200` and Class 1
incurs `0.293 = 293 / 1000`, verifying that Class 1 concentrates strictly higher cost than Class 0
(`main.tex:110`). -/
theorem tableExample_costAttributes :
    tableExamplePool.costAttribute tableExampleTeam tableExampleProject .a0 = 7 / 200 ∧
      tableExamplePool.costAttribute tableExampleTeam tableExampleProject .a1 = 293 / 1000 ∧
      tableExamplePool.costAttribute tableExampleTeam tableExampleProject .a0 <
        tableExamplePool.costAttribute tableExampleTeam tableExampleProject .a1 := by
  obtain ⟨h0, h1, h2, _, _⟩ := tableExample_memberCosts
  have hm0 : tableExamplePool.membersWithAttr tableExampleTeam .a0 = {0} := by
    ext u
    rw [CandidatePool.mem_membersWithAttr_iff]
    fin_cases u <;> decide
  have hm1 : tableExamplePool.membersWithAttr tableExampleTeam .a1 = {1, 2} := by
    ext u
    rw [CandidatePool.mem_membersWithAttr_iff]
    fin_cases u <;> decide
  have hca0 :
      tableExamplePool.costAttribute tableExampleTeam tableExampleProject .a0 = 7 / 200 := by
    rw [CandidatePool.costAttribute_eq_sum_memberCost, hm0, Finset.sum_singleton, h0]
    norm_num
  have hca1 :
      tableExamplePool.costAttribute tableExampleTeam tableExampleProject .a1 = 293 / 1000 := by
    rw [CandidatePool.costAttribute_eq_sum_memberCost, hm1]
    simp only [Finset.sum_insert, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
      Finset.sum_singleton]
    linarith
  exact ⟨hca0, hca1, by linarith⟩

/-- Exact Representation Parity, Cost Difference, squared Workload, and squared Expertise of the
Table 1 team. -/
theorem tableExample_objectives :
    tableExamplePool.representation tableExampleTeam = 1 / 3 ∧
      tableExamplePool.costDiff tableExampleTeam tableExampleProject = 129 / 164 ∧
      tableExamplePool.workload tableExampleTeam tableExampleProject ^ 2 = 14233 / 4500000 ∧
      tableExamplePool.expertise tableExampleTeam tableExampleProject ^ 2 = 1519 / 2000000 := by
  obtain ⟨hm0, hm1, hm2, _, _⟩ := tableExample_memberCosts
  obtain ⟨hr0, hr1, hr2, hr3, _, _, _⟩ := tableExample_reqCosts
  have htc := tableExample_teamCost
  obtain ⟨hca0, hca1, _⟩ := tableExample_costAttributes
  have hcard : tableExampleTeam.card = 3 := by decide
  have hrep : tableExamplePool.representation tableExampleTeam = 1 / 3 := by
    have ha0 : (tableExamplePool.membersWithAttr tableExampleTeam .a0).card = 1 := by
      have hset : tableExamplePool.membersWithAttr tableExampleTeam .a0 = {0} := by
        ext u; rw [CandidatePool.mem_membersWithAttr_iff]; fin_cases u <;> decide
      rw [hset]; decide
    have ha1 : (tableExamplePool.membersWithAttr tableExampleTeam .a1).card = 2 := by
      have hset : tableExamplePool.membersWithAttr tableExampleTeam .a1 = {1, 2} := by
        ext u; rw [CandidatePool.mem_membersWithAttr_iff]; fin_cases u <;> decide
      rw [hset]; decide
    rw [CandidatePool.representation_eq_abs_div, ha0, ha1, hcard]
    norm_num
  have hcd : tableExamplePool.costDiff tableExampleTeam tableExampleProject = 129 / 164 := by
    rw [CandidatePool.costDiff_eq_abs_div, hca0, hca1, htc]
    norm_num
  have hw : tableExamplePool.workload tableExampleTeam tableExampleProject ^ 2 =
      14233 / 4500000 := by
    rw [CandidatePool.workload_sq, hcard, htc]
    simp only [tableExampleTeam, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [hm0, hm1, hm2]
    norm_num
  have he : tableExamplePool.expertise tableExampleTeam tableExampleProject ^ 2 =
      1519 / 2000000 := by
    rw [CandidatePool.expertise_sq, htc]
    have hpcard : tableExampleProject.card = 4 := by decide
    have hinter : tableExamplePool.skills ∩ tableExampleProject = Finset.univ := by decide
    rw [hpcard, hinter, Fin.sum_univ_four, hr0, hr1, hr2, hr3]
    norm_num
  exact ⟨hrep, hcd, hw, he⟩

end TableOne

/-! ### Sharpness Witness for the Workload–Representation–CostDiff Coupling Inequality -/

section CouplingSharpness

/-- A 5-candidate pool with 4 skills where a balanced 4-member team achieves exact equality in
`CandidatePool.abs_costDiff_sub_representation_le`. -/
def sharpnessPool : CandidatePool (Fin 4) (Fin 5) where
  skills := Finset.univ
  pool := Finset.univ
  cost s u :=
    if u.1 < 2 then (if s.1 = u.1 then 1 else 0)
    else if u.1 < 4 then (if s.1 = u.1 then 3 else 0)
    else 2
  cost_nonneg s u := by
    split_ifs <;> norm_num
  attr u := if u.1 < 2 then .a0 else .a1

/-- Balanced 4-member team `{0, 1, 2, 3}` (two `A₀` members of cost `1`, two `A₁` members of
cost `3`). -/
def sharpnessTeam : Finset (Fin 5) := {0, 1, 2, 3}

/-- Sharpness and joint non-vacuity witness for `abs_costDiff_sub_representation_le`: on an
admissible covering 4-member team (`2 < 4 < 5`), equality holds with both sides equal to `1 / 2`. -/
theorem abs_costDiff_sub_representation_le_sharp :
    sharpnessPool.IsTeam sharpnessTeam ∧
      sharpnessPool.CoversProject sharpnessTeam Finset.univ ∧
      |sharpnessPool.costDiff sharpnessTeam Finset.univ -
        sharpnessPool.representation sharpnessTeam| =
        ((sharpnessTeam.card : ℝ) * sharpnessPool.workload sharpnessTeam Finset.univ) /
          sharpnessPool.teamCost sharpnessTeam Finset.univ ∧
      |sharpnessPool.costDiff sharpnessTeam Finset.univ -
        sharpnessPool.representation sharpnessTeam| = 1 / 2 := by
  have hisTeam : sharpnessPool.IsTeam sharpnessTeam := by
    rw [CandidatePool.isTeam_iff]
    refine ⟨Finset.subset_univ _, ?_, ?_⟩ <;> decide
  have hcov : sharpnessPool.CoversProject sharpnessTeam Finset.univ := by
    rw [sharpnessPool.coversProject_iff (Finset.subset_univ _)]
    intro s _
    fin_cases s
    · exact ⟨0, by decide, by norm_num [CandidatePool.hasSkill_iff, sharpnessPool]⟩
    · exact ⟨1, by decide, by norm_num [CandidatePool.hasSkill_iff, sharpnessPool]⟩
    · exact ⟨2, by decide, by norm_num [CandidatePool.hasSkill_iff, sharpnessPool]⟩
    · exact ⟨3, by decide, by norm_num [CandidatePool.hasSkill_iff, sharpnessPool]⟩
  have hm0 : sharpnessPool.memberCost 0 Finset.univ = 1 := by
    rw [CandidatePool.memberCost_eq_sum]
    simp only [sharpnessPool, Finset.inter_self, Fin.sum_univ_four]
    norm_num
  have hm1 : sharpnessPool.memberCost 1 Finset.univ = 1 := by
    rw [CandidatePool.memberCost_eq_sum]
    simp only [sharpnessPool, Finset.inter_self, Fin.sum_univ_four]
    norm_num
  have hm2 : sharpnessPool.memberCost 2 Finset.univ = 3 := by
    rw [CandidatePool.memberCost_eq_sum]
    simp only [sharpnessPool, Finset.inter_self, Fin.sum_univ_four]
    norm_num
  have hm3 : sharpnessPool.memberCost 3 Finset.univ = 3 := by
    rw [CandidatePool.memberCost_eq_sum]
    simp only [sharpnessPool, Finset.inter_self, Fin.sum_univ_four]
    norm_num
  have htc : sharpnessPool.teamCost sharpnessTeam Finset.univ = 8 := by
    rw [CandidatePool.teamCost_eq_sum_memberCost]
    simp only [sharpnessTeam, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
    linarith
  have hcard : sharpnessTeam.card = 4 := by decide
  have hma0 : sharpnessPool.membersWithAttr sharpnessTeam .a0 = {0, 1} := by
    ext u; rw [CandidatePool.mem_membersWithAttr_iff]; fin_cases u <;> decide
  have hma1 : sharpnessPool.membersWithAttr sharpnessTeam .a1 = {2, 3} := by
    ext u; rw [CandidatePool.mem_membersWithAttr_iff]; fin_cases u <;> decide
  have hrep : sharpnessPool.representation sharpnessTeam = 0 := by
    rw [CandidatePool.representation_eq_abs_div, hma0, hma1, hcard]
    norm_num
  have hca0 : sharpnessPool.costAttribute sharpnessTeam Finset.univ .a0 = 2 := by
    rw [CandidatePool.costAttribute_eq_sum_memberCost, hma0]
    simp only [Finset.sum_insert, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
      Finset.sum_singleton]
    linarith
  have hca1 : sharpnessPool.costAttribute sharpnessTeam Finset.univ .a1 = 6 := by
    rw [CandidatePool.costAttribute_eq_sum_memberCost, hma1]
    simp only [Finset.sum_insert, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
      Finset.sum_singleton]
    linarith
  have hcd : sharpnessPool.costDiff sharpnessTeam Finset.univ = 1 / 2 := by
    rw [CandidatePool.costDiff_eq_abs_div, hca0, hca1, htc]
    norm_num
  have hwsq : sharpnessPool.workload sharpnessTeam Finset.univ ^ 2 = 1 := by
    rw [CandidatePool.workload_sq, hcard, htc]
    simp only [sharpnessTeam, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [hm0, hm1, hm2, hm3]
    norm_num
  have hw : sharpnessPool.workload sharpnessTeam Finset.univ = 1 := by
    have hnonneg := sharpnessPool.workload_nonneg sharpnessTeam Finset.univ
    nlinarith
  refine ⟨hisTeam, hcov, ?_, ?_⟩
  · rw [hcd, hrep, hcard, hw, htc]; norm_num
  · rw [hcd, hrep]; norm_num

end CouplingSharpness

/-! ### Conflict Pool: Algorithm 1 Non-Vacuity & Formalization Notes 1–2 -/

section ConflictWitnesses

/-- A 5-candidate pool over 2 project skills illustrating objective conflict, strict Pareto
reduction, non-asymmetry of `LiteralDominates`, and `argmax` vs `argmin` disagreement:
* Candidates `0, 1, 2` (Class `A₁`): cost `(1, 1)` (member cost `2`).
* Candidate `3` (Class `A₀`): cost `(2, 2)` (member cost `4`).
* Candidate `4` (Class `A₁`): cost `(5, 5)` (member cost `10`). -/
def conflictPool : CandidatePool (Fin 2) (Fin 5) where
  skills := Finset.univ
  pool := Finset.univ
  cost _ u :=
    if u.1 < 3 then 1
    else if u.1 = 3 then 2
    else 5
  cost_nonneg _ u := by
    split_ifs <;> norm_num
  attr u := if u.1 = 3 then .a0 else .a1

/-- Low-cost monochromatic team `{0, 1, 2}`: `Cost = 6, Workload = 0, Expertise = 0,
Representation = 1, CostDiff = 1, overallUnfairness = 8`. -/
def cheapTeam : Finset (Fin 5) := {0, 1, 2}

/-- Fairer mixed-class team `{0, 1, 3}`: `Cost = 8, Workload = √(8/9), Expertise = 0,
Representation = 1/3, CostDiff = 0, overallUnfairness = 25/3 + √(8/9) > 8`. -/
def fairTeam : Finset (Fin 5) := {0, 1, 3}

/-- Strictly Pareto-dominated team `{0, 1, 4}`: `Cost = 14, Workload > 0, Expertise = 0,
Representation = 1, CostDiff = 1`. -/
def dominatedTeam : Finset (Fin 5) := {0, 1, 4}

private lemma conflictPool_memberCosts :
    conflictPool.memberCost 0 Finset.univ = 2 ∧
      conflictPool.memberCost 1 Finset.univ = 2 ∧
      conflictPool.memberCost 2 Finset.univ = 2 ∧
      conflictPool.memberCost 3 Finset.univ = 4 ∧
      conflictPool.memberCost 4 Finset.univ = 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [CandidatePool.memberCost_eq_sum]
     simp only [conflictPool, Finset.inter_self, Fin.sum_univ_two]
     norm_num)

private lemma cheapTeam_eval :
    conflictPool.IsTeam cheapTeam ∧
      conflictPool.CoversProject cheapTeam Finset.univ ∧
      conflictPool.teamCost cheapTeam Finset.univ = 6 ∧
      conflictPool.workload cheapTeam Finset.univ = 0 ∧
      conflictPool.expertise cheapTeam Finset.univ = 0 ∧
      conflictPool.representation cheapTeam = 1 ∧
      conflictPool.costDiff cheapTeam Finset.univ = 1 ∧
      conflictPool.overallUnfairness cheapTeam Finset.univ = 8 := by
  obtain ⟨h0, h1, h2, _, _⟩ := conflictPool_memberCosts
  have his : conflictPool.IsTeam cheapTeam := by
    rw [CandidatePool.isTeam_iff]; refine ⟨Finset.subset_univ _, ?_, ?_⟩ <;> decide
  have hcov : conflictPool.CoversProject cheapTeam Finset.univ := by
    rw [conflictPool.coversProject_iff (Finset.subset_univ _)]
    intro s _; exact ⟨0, by decide, by norm_num [CandidatePool.hasSkill_iff, conflictPool]⟩
  have htc : conflictPool.teamCost cheapTeam Finset.univ = 6 := by
    rw [CandidatePool.teamCost_eq_sum_memberCost]
    simp only [cheapTeam, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
    linarith
  have hcard : cheapTeam.card = 3 := by decide
  have hw : conflictPool.workload cheapTeam Finset.univ = 0 := by
    rw [conflictPool.workload_eq_zero_iff (by decide : cheapTeam.Nonempty)]
    intro u hu
    rw [hcard, htc]
    fin_cases u <;> simp_all [cheapTeam] <;> norm_num
  have he : conflictPool.expertise cheapTeam Finset.univ = 0 := by
    rw [conflictPool.expertise_eq_zero_iff cheapTeam (Finset.subset_univ _) Finset.univ_nonempty]
    intro s _
    have hreq : conflictPool.reqCost s cheapTeam = 3 := by
      rw [CandidatePool.reqCost_eq_sum]
      simp only [cheapTeam, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
      norm_num [conflictPool]
    rw [hreq, htc]
    norm_num
  have hm0 : conflictPool.membersWithAttr cheapTeam .a0 = ∅ := by
    ext u; rw [CandidatePool.mem_membersWithAttr_iff]; fin_cases u <;> decide
  have hrep : conflictPool.representation cheapTeam = 1 :=
    (conflictPool.representation_eq_one_iff (by decide : cheapTeam.Nonempty)).mpr (Or.inl hm0)
  have hcd : conflictPool.costDiff cheapTeam Finset.univ = 1 :=
    conflictPool.costDiff_eq_one_of_representation_eq_one
      (by decide : cheapTeam.Nonempty) (by linarith) hrep
  have hou : conflictPool.overallUnfairness cheapTeam Finset.univ = 8 := by
    rw [CandidatePool.overallUnfairness_eq, htc, hw, he, hrep, hcd]
    norm_num
  exact ⟨his, hcov, htc, hw, he, hrep, hcd, hou⟩

private lemma fairTeam_eval :
    conflictPool.IsTeam fairTeam ∧
      conflictPool.CoversProject fairTeam Finset.univ ∧
      conflictPool.teamCost fairTeam Finset.univ = 8 ∧
      0 < conflictPool.workload fairTeam Finset.univ ∧
      conflictPool.expertise fairTeam Finset.univ = 0 ∧
      conflictPool.representation fairTeam = 1 / 3 ∧
      conflictPool.costDiff fairTeam Finset.univ = 0 ∧
      8 < conflictPool.overallUnfairness fairTeam Finset.univ := by
  obtain ⟨h0, h1, _, h3, _⟩ := conflictPool_memberCosts
  have his : conflictPool.IsTeam fairTeam := by
    rw [CandidatePool.isTeam_iff]; refine ⟨Finset.subset_univ _, ?_, ?_⟩ <;> decide
  have hcov : conflictPool.CoversProject fairTeam Finset.univ := by
    rw [conflictPool.coversProject_iff (Finset.subset_univ _)]
    intro s _; exact ⟨0, by decide, by norm_num [CandidatePool.hasSkill_iff, conflictPool]⟩
  have htc : conflictPool.teamCost fairTeam Finset.univ = 8 := by
    rw [CandidatePool.teamCost_eq_sum_memberCost]
    simp only [fairTeam, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
    linarith
  have hcard : fairTeam.card = 3 := by decide
  have hw_pos : 0 < conflictPool.workload fairTeam Finset.univ := by
    have hne : conflictPool.workload fairTeam Finset.univ ≠ 0 := by
      intro hzero
      have h0eq := (conflictPool.workload_eq_zero_iff (by decide : fairTeam.Nonempty) _).mp
        hzero 0 (by decide)
      rw [h0, htc, hcard] at h0eq
      norm_num at h0eq
    exact lt_of_le_of_ne (conflictPool.workload_nonneg _ _) hne.symm
  have he : conflictPool.expertise fairTeam Finset.univ = 0 := by
    rw [conflictPool.expertise_eq_zero_iff fairTeam (Finset.subset_univ _) Finset.univ_nonempty]
    intro s _
    have hreq : conflictPool.reqCost s fairTeam = 4 := by
      rw [CandidatePool.reqCost_eq_sum]
      simp only [fairTeam, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
      norm_num [conflictPool]
    rw [hreq, htc]
    norm_num
  have hm0 : conflictPool.membersWithAttr fairTeam .a0 = {3} := by
    ext u; rw [CandidatePool.mem_membersWithAttr_iff]; fin_cases u <;> decide
  have hm1 : conflictPool.membersWithAttr fairTeam .a1 = {0, 1} := by
    ext u; rw [CandidatePool.mem_membersWithAttr_iff]; fin_cases u <;> decide
  have hrep : conflictPool.representation fairTeam = 1 / 3 := by
    rw [CandidatePool.representation_eq_abs_div, hm0, hm1, hcard]
    norm_num
  have hca0 : conflictPool.costAttribute fairTeam Finset.univ .a0 = 4 := by
    rw [CandidatePool.costAttribute_eq_sum_memberCost, hm0, Finset.sum_singleton, h3]
  have hca1 : conflictPool.costAttribute fairTeam Finset.univ .a1 = 4 := by
    rw [CandidatePool.costAttribute_eq_sum_memberCost, hm1]
    simp only [Finset.sum_insert, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
      Finset.sum_singleton]
    linarith
  have hcd : conflictPool.costDiff fairTeam Finset.univ = 0 := by
    rw [CandidatePool.costDiff_eq_abs_div, hca0, hca1, htc]
    norm_num
  have hou : 8 < conflictPool.overallUnfairness fairTeam Finset.univ := by
    rw [CandidatePool.overallUnfairness_eq, htc, he, hrep, hcd]
    linarith
  exact ⟨his, hcov, htc, hw_pos, he, hrep, hcd, hou⟩

private lemma dominatedTeam_eval :
    conflictPool.IsTeam dominatedTeam ∧
      conflictPool.CoversProject dominatedTeam Finset.univ ∧
      conflictPool.teamCost dominatedTeam Finset.univ = 14 ∧
      0 ≤ conflictPool.workload dominatedTeam Finset.univ ∧
      conflictPool.expertise dominatedTeam Finset.univ = 0 ∧
      conflictPool.representation dominatedTeam = 1 ∧
      conflictPool.costDiff dominatedTeam Finset.univ = 1 := by
  obtain ⟨h0, h1, _, _, h4⟩ := conflictPool_memberCosts
  have his : conflictPool.IsTeam dominatedTeam := by
    rw [CandidatePool.isTeam_iff]; refine ⟨Finset.subset_univ _, ?_, ?_⟩ <;> decide
  have hcov : conflictPool.CoversProject dominatedTeam Finset.univ := by
    rw [conflictPool.coversProject_iff (Finset.subset_univ _)]
    intro s _; exact ⟨0, by decide, by norm_num [CandidatePool.hasSkill_iff, conflictPool]⟩
  have htc : conflictPool.teamCost dominatedTeam Finset.univ = 14 := by
    rw [CandidatePool.teamCost_eq_sum_memberCost]
    simp only [dominatedTeam, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
    linarith
  have he : conflictPool.expertise dominatedTeam Finset.univ = 0 := by
    rw [conflictPool.expertise_eq_zero_iff dominatedTeam (Finset.subset_univ _)
      Finset.univ_nonempty]
    intro s _
    have hreq : conflictPool.reqCost s dominatedTeam = 7 := by
      rw [CandidatePool.reqCost_eq_sum]
      simp only [dominatedTeam, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Fin.reduceEq, or_self, not_false_eq_true, Finset.sum_singleton]
      norm_num [conflictPool]
    rw [hreq, htc]
    norm_num
  have hm0 : conflictPool.membersWithAttr dominatedTeam .a0 = ∅ := by
    ext u; rw [CandidatePool.mem_membersWithAttr_iff]; fin_cases u <;> decide
  have hrep : conflictPool.representation dominatedTeam = 1 :=
    (conflictPool.representation_eq_one_iff (by decide : dominatedTeam.Nonempty)).mpr (Or.inl hm0)
  have hcd : conflictPool.costDiff dominatedTeam Finset.univ = 1 :=
    conflictPool.costDiff_eq_one_of_representation_eq_one
      (by decide : dominatedTeam.Nonempty) (by linarith) hrep
  exact ⟨his, hcov, htc, conflictPool.workload_nonneg _ _, he, hrep, hcd⟩

/-- Formalization Note 1a (`main.tex:234, 246`): under the paper's literal prose dominance
condition (`∃ i, f x i < f y i`), two admissible covering teams can mutually dominate each other,
refuting asymmetry and the two-case dichotomy stated in `main.tex:246`. -/
theorem literalDominates_not_asymmetric_on_teams :
    conflictPool.IsTeam cheapTeam ∧
      conflictPool.IsTeam fairTeam ∧
      conflictPool.CoversProject cheapTeam Finset.univ ∧
      conflictPool.CoversProject fairTeam Finset.univ ∧
      LiteralDominates (fun T ↦ conflictPool.objectiveVec T Finset.univ) cheapTeam fairTeam ∧
      LiteralDominates (fun T ↦ conflictPool.objectiveVec T Finset.univ) fairTeam cheapTeam := by
  obtain ⟨hc_is, hc_cov, hc_tc, _, _, hc_rep, _, _⟩ := cheapTeam_eval
  obtain ⟨hf_is, hf_cov, hf_tc, _, _, hf_rep, _, _⟩ := fairTeam_eval
  refine ⟨hc_is, hf_is, hc_cov, hf_cov, ?_, ?_⟩
  · exact literalDominates_iff.mpr ⟨.cost, by simp [hc_tc, hf_tc]; norm_num⟩
  · exact literalDominates_iff.mpr ⟨.representation, by simp [hc_rep, hf_rep]; norm_num⟩

/-- Formalization Note 1b (`main.tex:234, 246`): on a nonempty family of admissible covering teams,
the literal non-dominated set `literalNonDominated` is empty, whereas standard Pareto filtering
retains both trade-off teams. -/
theorem literalNonDominated_empty_on_teams :
    literalNonDominated ({cheapTeam, fairTeam} : Finset (Finset (Fin 5)))
        (fun T ↦ conflictPool.objectiveVec T Finset.univ) = ∅ ∧
      conflictPool.paretoTeams {cheapTeam, fairTeam} Finset.univ = {cheapTeam, fairTeam} := by
  obtain ⟨_, _, _, _, hcf, hfc⟩ := literalDominates_not_asymmetric_on_teams
  obtain ⟨_, hc_cov, hc_tc, _, _, hc_rep, _, _⟩ := cheapTeam_eval
  obtain ⟨_, hf_cov, hf_tc, _, _, hf_rep, _, _⟩ := fairTeam_eval
  constructor
  · ext T
    rw [mem_literalNonDominated_iff_forall_le]
    simp only [Finset.notMem_empty, iff_false, not_and]
    intro hmem hall
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · rcases literalDominates_iff.mp hfc with ⟨obj, hlt⟩
      exact hlt.not_ge (hall fairTeam (by simp) obj)
    · rcases literalDominates_iff.mp hcf with ⟨obj, hlt⟩
      exact hlt.not_ge (hall cheapTeam (by simp) obj)
  · have hcov_eq : conflictPool.coveringTeams {cheapTeam, fairTeam} Finset.univ =
        {cheapTeam, fairTeam} := by
      ext T
      rw [CandidatePool.mem_coveringTeams_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro (rfl | rfl)
      · exact hc_cov
      · exact hf_cov
    ext T
    rw [CandidatePool.mem_paretoTeams_iff, hcov_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro (rfl | rfl)
    · intro T' hT' hdom
      rcases hT' with rfl | rfl
      · exact paretoDominates_irrefl _ _ hdom
      · have hle := (paretoDominates_iff.mp hdom).1 .cost
        simp only [CandidatePool.objectiveVec_cost, hc_tc, hf_tc] at hle
        linarith
    · intro T' hT' hdom
      rcases hT' with rfl | rfl
      · have hle := (paretoDominates_iff.mp hdom).1 .representation
        simp only [CandidatePool.objectiveVec_representation, hc_rep, hf_rep] at hle
        norm_num at hle
      · exact paretoDominates_irrefl _ _ hdom

/-- Formalization Note 2 (`main.tex:224` vs `main.tex:248`): on Pareto-optimal covering teams,
minimizing `overallUnfairness` (`main.tex:248`) and maximizing `overallUnfairness` (`\argmax` in
Algorithm 1 line 224) select strictly different teams. -/
theorem argmax_unfairness_ne_argmin_on_paretoTeams :
    cheapTeam ∈ conflictPool.paretoTeams {cheapTeam, fairTeam} Finset.univ ∧
      fairTeam ∈ conflictPool.paretoTeams {cheapTeam, fairTeam} Finset.univ ∧
      conflictPool.overallUnfairness cheapTeam Finset.univ <
        conflictPool.overallUnfairness fairTeam Finset.univ := by
  have hpt := literalNonDominated_empty_on_teams.2
  obtain ⟨_, _, _, _, _, _, _, hcu⟩ := cheapTeam_eval
  obtain ⟨_, _, _, _, _, _, _, hfu⟩ := fairTeam_eval
  refine ⟨?_, ?_, by linarith⟩
  · rw [hpt]; simp
  · rw [hpt]; simp

/-- Non-degenerate end-to-end Algorithm 1 witness and objective-conflict theorem: on the 3-team
sampled family `{cheapTeam, fairTeam, dominatedTeam}`, Stage 2 Pareto filtering strictly discards
`dominatedTeam`, retains `{cheapTeam, fairTeam}`, `Top-Sum` selects `cheapTeam` (unique global
unfairness minimizer), while `Top-Cost Diff.` and `Top-Repres.` select `fairTeam`. -/
theorem algorithm1_conflict_and_reduction_witness :
    let sampled : Finset (Finset (Fin 5)) := {cheapTeam, fairTeam, dominatedTeam}
    ParetoDominates (fun T ↦ conflictPool.objectiveVec T Finset.univ) cheapTeam dominatedTeam ∧
      conflictPool.paretoTeams sampled Finset.univ = {cheapTeam, fairTeam} ∧
      conflictPool.selectTopSumTeam sampled Finset.univ = some cheapTeam ∧
      conflictPool.selectTopObjectiveTeam sampled Finset.univ .costDiff = some fairTeam ∧
      conflictPool.selectTopObjectiveTeam sampled Finset.univ .representation = some fairTeam := by
  intro sampled
  obtain ⟨_, hc_cov, hc_tc, hc_w, hc_e, hc_rep, hc_cd, hc_u⟩ := cheapTeam_eval
  obtain ⟨_, hf_cov, hf_tc, _, _, hf_rep, hf_cd, hf_u⟩ := fairTeam_eval
  obtain ⟨_, hd_cov, hd_tc, hd_w, hd_e, hd_rep, hd_cd⟩ := dominatedTeam_eval
  have hdom_cd :
      ParetoDominates (fun T ↦ conflictPool.objectiveVec T Finset.univ)
        cheapTeam dominatedTeam := by
    rw [paretoDominates_iff]
    refine ⟨fun obj ↦ ?_, .cost, by simp [hc_tc, hd_tc]; norm_num⟩
    cases obj <;> simp [hc_tc, hd_tc, hc_w, hd_w, hc_e, hd_e, hc_rep, hd_rep, hc_cd, hd_cd]
    norm_num
  have hcov_eq : conflictPool.coveringTeams sampled Finset.univ = sampled := by
    ext T
    rw [CandidatePool.mem_coveringTeams_iff]
    simp only [sampled, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro (rfl | rfl | rfl)
    · exact hc_cov
    · exact hf_cov
    · exact hd_cov
  have hpt : conflictPool.paretoTeams sampled Finset.univ = {cheapTeam, fairTeam} := by
    ext T
    rw [CandidatePool.mem_paretoTeams_iff, hcov_eq]
    simp only [sampled, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hmin⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        exact hmin cheapTeam (Or.inl rfl) hdom_cd
    · rintro (rfl | rfl)
      · refine ⟨Or.inl rfl, fun T' hT' hdom ↦ ?_⟩
        rcases hT' with rfl | rfl | rfl
        · exact paretoDominates_irrefl _ _ hdom
        · have hle := (paretoDominates_iff.mp hdom).1 .cost
          simp only [CandidatePool.objectiveVec_cost, hc_tc, hf_tc] at hle
          linarith
        · have hle := (paretoDominates_iff.mp hdom).1 .cost
          simp only [CandidatePool.objectiveVec_cost, hc_tc, hd_tc] at hle
          linarith
      · refine ⟨Or.inr (Or.inl rfl), fun T' hT' hdom ↦ ?_⟩
        rcases hT' with rfl | rfl | rfl
        · have hle := (paretoDominates_iff.mp hdom).1 .representation
          simp only [CandidatePool.objectiveVec_representation, hc_rep, hf_rep] at hle
          norm_num at hle
        · exact paretoDominates_irrefl _ _ hdom
        · have hle := (paretoDominates_iff.mp hdom).1 .representation
          simp only [CandidatePool.objectiveVec_representation, hd_rep, hf_rep] at hle
          norm_num at hle
  have hcov_ne : (conflictPool.coveringTeams sampled Finset.univ).Nonempty := by
    rw [hcov_eq]; exact ⟨cheapTeam, by simp [sampled]⟩
  have hsel_sum : conflictPool.selectTopSumTeam sampled Finset.univ = some cheapTeam := by
    obtain ⟨T, hT_eq, hT_pt, _, _, _, hT_glob⟩ := conflictPool.selectTopSumTeam_spec hcov_ne
    rw [hpt, Finset.mem_insert, Finset.mem_singleton] at hT_pt
    rcases hT_pt with rfl | rfl
    · exact hT_eq
    · exfalso
      have hle := hT_glob cheapTeam (by rw [hcov_eq]; simp [sampled])
      linarith
  have hsel_cd :
      conflictPool.selectTopObjectiveTeam sampled Finset.univ .costDiff = some fairTeam := by
    obtain ⟨T, hT_eq, hT_pt, _, _, hT_glob⟩ :=
      conflictPool.selectTopObjectiveTeam_spec hcov_ne .costDiff
    rw [hpt, Finset.mem_insert, Finset.mem_singleton] at hT_pt
    rcases hT_pt with rfl | rfl
    · exfalso
      have hle := hT_glob fairTeam (by rw [hcov_eq]; simp [sampled])
      simp only [CandidatePool.objectiveVec_costDiff, hc_cd, hf_cd] at hle
      linarith
    · exact hT_eq
  have hsel_rep :
      conflictPool.selectTopObjectiveTeam sampled Finset.univ .representation = some fairTeam := by
    obtain ⟨T, hT_eq, hT_pt, _, _, hT_glob⟩ :=
      conflictPool.selectTopObjectiveTeam_spec hcov_ne .representation
    rw [hpt, Finset.mem_insert, Finset.mem_singleton] at hT_pt
    rcases hT_pt with rfl | rfl
    · exfalso
      have hle := hT_glob fairTeam (by rw [hcov_eq]; simp [sampled])
      simp only [CandidatePool.objectiveVec_representation, hc_rep, hf_rep] at hle
      norm_num at hle
    · exact hT_eq
  exact ⟨hdom_cd, hpt, hsel_sum, hsel_cd, hsel_rep⟩

end ConflictWitnesses

/-! ### Formalization Note 3: Raw-Cost vs Extended-Cost (`WithTop ℝ`) Stage 1 Filtering -/

section StageOneRawVsExtended

/-- A 4-candidate pool over 2 skills where only candidate `1` covers skill `1`:
* Candidate `0`: `(1, 0)` (specialist in skill `0`).
* Candidate `1`: `(2, 1)` (generalist covering skills `0` and `1`).
* Candidates `2, 3`: `(3, 0)` (more expensive skill-`0` specialists). -/
def rawCostHazardPool : CandidatePool (Fin 2) (Fin 4) where
  skills := Finset.univ
  pool := Finset.univ
  cost s u :=
    match u.1, s.1 with
    | 0, 0 => 1
    | 1, 0 => 2
    | 1, 1 => 1
    | 2, 0 => 3
    | 3, 0 => 3
    | _, _ => 0
  cost_nonneg s u := by
    fin_cases u <;> fin_cases s <;> norm_num
  attr u := if u.1 < 2 then .a0 else .a1

/-- Formalization Note 3 (`main.tex:130, 201, 234`): minimizing raw skill costs `θ(s, u) ∈ ℝ`
treats missing skills (`θ = 0`) as strictly preferable to possessed skills (`θ > 0`), eliminating
the unique provider of skill `1` and breaking project coverage, whereas extended-cost `WithTop ℝ`
Pareto filtering (`paretoCandidates`) preserves full coverage. -/
theorem rawCostPareto_loses_project_coverage :
    rawCostHazardPool.CoversProject rawCostHazardPool.pool Finset.univ ∧
      ¬ rawCostHazardPool.CoversProject
        (rawCostHazardPool.rawCostParetoCandidates Finset.univ) Finset.univ ∧
      rawCostHazardPool.CoversProject
        (rawCostHazardPool.paretoCandidates Finset.univ) Finset.univ := by
  have hpool : rawCostHazardPool.CoversProject rawCostHazardPool.pool Finset.univ := by
    rw [rawCostHazardPool.coversProject_iff (Finset.subset_univ _)]
    intro s _
    fin_cases s
    · exact ⟨0, Finset.mem_univ _, by norm_num [CandidatePool.hasSkill_iff, rawCostHazardPool]⟩
    · exact ⟨1, Finset.mem_univ _, by norm_num [CandidatePool.hasSkill_iff, rawCostHazardPool]⟩
  have hu0 : (0 : Fin 4) ∈ rawCostHazardPool.filterCandidatesWithProjectSkills Finset.univ := by
    rw [CandidatePool.mem_filterCandidatesWithProjectSkills_iff]
    exact ⟨Finset.mem_univ _, 0, Finset.mem_univ _,
      by norm_num [CandidatePool.hasSkill_iff, rawCostHazardPool]⟩
  have hraw_not :
      ¬ rawCostHazardPool.CoversProject
        (rawCostHazardPool.rawCostParetoCandidates Finset.univ) Finset.univ := by
    intro hcov
    obtain ⟨u, hu_mem, hu_s1⟩ :=
      (rawCostHazardPool.coversProject_iff (Finset.subset_univ _)).mp hcov 1 (Finset.mem_univ _)
    have hu_eq : u = 1 := by
      fin_cases u
      · exfalso; norm_num [CandidatePool.hasSkill_iff, rawCostHazardPool] at hu_s1
      · rfl
      · exfalso; norm_num [CandidatePool.hasSkill_iff, rawCostHazardPool] at hu_s1
      · exfalso; norm_num [CandidatePool.hasSkill_iff, rawCostHazardPool] at hu_s1
    subst hu_eq
    have hnotdom := (rawCostHazardPool.mem_rawCostParetoCandidates_iff.mp hu_mem).2 0 hu0
    apply hnotdom
    rw [paretoDominates_iff]
    refine ⟨fun s ↦ ?_, ⟨0, by simp [rawCostHazardPool]⟩, by norm_num [rawCostHazardPool]⟩
    rcases s with ⟨s, hs⟩
    fin_cases s <;> norm_num [rawCostHazardPool]
  exact ⟨hpool, hraw_not, rawCostHazardPool.coversProject_paretoCandidates_of_pool hpool⟩

end StageOneRawVsExtended

/-! ### Formalization Note 4: Fairness Blindness of Stage 1 Candidate Filtering -/

section StageOneFairnessBlindness

/-- A 6-candidate pool over 3 skills (`2` candidates in class `A₀` at cost `2` per skill, `4`
candidates in class `A₁` at cost `1` per skill). -/
def blindnessPool : CandidatePool (Fin 3) (Fin 6) where
  skills := Finset.univ
  pool := Finset.univ
  cost _ u := if u.1 < 2 then 2 else 1
  cost_nonneg _ u := by split_ifs <;> norm_num
  attr u := if u.1 < 2 then .a0 else .a1

/-- Balanced 4-member team `{0, 1, 2, 3}` (two `A₀`, two `A₁`) in `blindnessPool`. -/
def blindnessBalancedTeam : Finset (Fin 6) := {0, 1, 2, 3}

/-- Formalization Note 4 (`main.tex:201, 234`): even under coverage-preserving `WithTop ℝ`
Stage 1 Pareto filtering, ignoring sensitive attributes in Stage 1 can eliminate every member of
protected class `A₀`—even though the candidate pool admits an admissible covering team with
perfect Representation Parity (`0`)—forcing every Stage 2 team built from `paretoCandidates` to
have maximal disparity (`Representation = 1` and `CostDiff = 1`). -/
theorem stage1_paretoCandidates_eliminates_protected_class :
    blindnessPool.IsTeam blindnessBalancedTeam ∧
      blindnessPool.CoversProject blindnessBalancedTeam Finset.univ ∧
      blindnessPool.representation blindnessBalancedTeam = 0 ∧
      ∀ T ⊆ blindnessPool.paretoCandidates Finset.univ,
        blindnessPool.CoversProject T Finset.univ →
          blindnessPool.representation T = 1 ∧
            blindnessPool.costDiff T Finset.univ = 1 := by
  have his : blindnessPool.IsTeam blindnessBalancedTeam := by
    rw [CandidatePool.isTeam_iff]; refine ⟨Finset.subset_univ _, ?_, ?_⟩ <;> decide
  have hcov_bal : blindnessPool.CoversProject blindnessBalancedTeam Finset.univ := by
    rw [blindnessPool.coversProject_iff (Finset.subset_univ _)]
    intro s _
    exact ⟨0, by decide, by norm_num [CandidatePool.hasSkill_iff, blindnessPool]⟩
  have hrep_bal : blindnessPool.representation blindnessBalancedTeam = 0 := by
    have hm0 : blindnessPool.membersWithAttr blindnessBalancedTeam .a0 = {0, 1} := by
      ext u; rw [CandidatePool.mem_membersWithAttr_iff]; fin_cases u <;> decide
    have hm1 : blindnessPool.membersWithAttr blindnessBalancedTeam .a1 = {2, 3} := by
      ext u; rw [CandidatePool.mem_membersWithAttr_iff]; fin_cases u <;> decide
    rw [blindnessPool.representation_eq_zero_iff (by decide : blindnessBalancedTeam.Nonempty),
      hm0, hm1]
    decide
  have hu2_up : (2 : Fin 6) ∈ blindnessPool.filterCandidatesWithProjectSkills Finset.univ := by
    rw [CandidatePool.mem_filterCandidatesWithProjectSkills_iff]
    exact ⟨Finset.mem_univ _, 0, Finset.mem_univ _,
      by norm_num [CandidatePool.hasSkill_iff, blindnessPool]⟩
  have hno_a0 : ∀ u ∈ blindnessPool.paretoCandidates Finset.univ, blindnessPool.attr u ≠ .a0 := by
    intro u hu ha0
    have hnotdom := (blindnessPool.mem_paretoCandidates_iff.mp hu).2 2 hu2_up
    apply hnotdom
    rw [paretoDominates_iff]
    have hu_le : u.1 ≤ 1 := by
      fin_cases u <;> simp_all [blindnessPool]
    have hdom_le : ∀ s : { s : Fin 3 // s ∈ blindnessPool.skills ∩ Finset.univ },
        blindnessPool.skillCostOrTop 2 s.1 ≤ blindnessPool.skillCostOrTop u s.1 := by
      intro s
      rw [CandidatePool.skillCostOrTop_le_iff]
      intro _
      refine ⟨by norm_num [CandidatePool.hasSkill_iff, blindnessPool], ?_⟩
      simp [blindnessPool, hu_le]
    refine ⟨hdom_le, ⟨0, by simp [blindnessPool]⟩, ?_⟩
    have h2 : blindnessPool.HasSkill 2 0 := by
      norm_num [CandidatePool.hasSkill_iff, blindnessPool]
    have hu_has : blindnessPool.HasSkill u 0 := by
      rw [CandidatePool.hasSkill_iff]
      simp [blindnessPool, hu_le]
    rw [blindnessPool.skillCostOrTop_of_hasSkill h2,
      blindnessPool.skillCostOrTop_of_hasSkill hu_has, WithTop.coe_lt_coe]
    simp [blindnessPool, hu_le]
  refine ⟨his, hcov_bal, hrep_bal, fun T hTsub hTcov ↦ ?_⟩
  have hTne : T.Nonempty :=
    blindnessPool.nonempty_of_coversProject (Finset.subset_univ _) Finset.univ_nonempty hTcov
  have hcost_pos : 0 < blindnessPool.teamCost T Finset.univ :=
    blindnessPool.teamCost_pos_of_coversProject (Finset.subset_univ _) Finset.univ_nonempty hTcov
  have hma0_empty : blindnessPool.membersWithAttr T .a0 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rcases blindnessPool.mem_membersWithAttr_iff.mp hu with ⟨huT, hua0⟩
    exact hno_a0 u (hTsub huT) hua0
  have hrep_one : blindnessPool.representation T = 1 :=
    (blindnessPool.representation_eq_one_iff hTne).mpr (Or.inl hma0_empty)
  exact ⟨hrep_one, blindnessPool.costDiff_eq_one_of_representation_eq_one hTne hcost_pos hrep_one⟩

end StageOneFairnessBlindness

end Papers.arxiv_2306_07023
