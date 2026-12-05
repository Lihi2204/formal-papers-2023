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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.WithBot

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Problem Formulation and Core Definitions for Fair Multi-Objective Team Assembly

This module formalizes the mathematical setting and five optimization objectives from Section 4
(`sec:prob`, Equations 1–7) and the uniform-skill-cost Freelancer specialization from Section 5 of
*Computational Team Assembly with Fairness Constraints* (`arXiv:2306.07023`).

## Main definitions

* `Papers.arxiv_2306_07023.SensitiveAttr`: binary sensitive attribute taking values `a0` ($A_0$)
  or `a1` ($A_1$).
* `Papers.arxiv_2306_07023.Objective`: index type for the five team-assembly objectives.
* `Papers.arxiv_2306_07023.CandidatePool`: skill set $S$, candidate pool $U$, nonnegative cost
  profile $\theta : S \times U \to \mathbb{R}_{\ge 0}$, and sensitive attribute map $u \mapsto u^A$.
* `Papers.arxiv_2306_07023.CandidatePool.IsTeam`, `coverage`, `CoversProject`: admissible teams
  ($2 < |T| < |U|$) and project-requirement coverage.
* `Papers.arxiv_2306_07023.CandidatePool.teamCost`, `workload`, `expertise`, `representation`,
  `costAttribute`, `costDiff`, `objectiveVec`, `overallUnfairness`: Equations 1–7 and the overall
  unfairness sum (Section 4.1).
* `Papers.arxiv_2306_07023.CandidatePool.ofUniformSkillCost`: Section 5 Freelancer cost model.

## Main results

* Fubini identities relating `teamCost` to member costs, requirement costs, and sensitive-attribute
  cost partitions (`teamCost_eq_sum_memberCost`, `teamCost_eq_sum_reqCost`,
  `teamCost_eq_costAttribute_add`).
* Exact squared-variance formulas (`workload_sq`, `expertise_sq`), absolute-value forms
  (`representation_eq_abs_div`, `costDiff_eq_abs_div`), coverage characterizations, and strict
  positivity under full project coverage.
-/

public section

namespace Papers.arxiv_2306_07023

universe u v

/-- Binary sensitive attribute `A` taking values `A₀` (`a0`) or `A₁` (`a1`)
(`main.tex:128`). -/
inductive SensitiveAttr : Type
  /-- Protected group `A₀`. -/
  | a0
  /-- Protected group `A₁`. -/
  | a1
  deriving DecidableEq, Repr

namespace SensitiveAttr

/-- Swap the two binary sensitive attribute classes `A₀ ↔ A₁`. -/
def flip : SensitiveAttr → SensitiveAttr
  | .a0 => .a1
  | .a1 => .a0

@[simp]
theorem flip_a0 : flip .a0 = .a1 := by rfl

@[simp]
theorem flip_a1 : flip .a1 = .a0 := by rfl

@[simp]
theorem flip_flip (a : SensitiveAttr) : a.flip.flip = a := by
  cases a <;> rfl

theorem eq_a0_or_eq_a1 (a : SensitiveAttr) : a = .a0 ∨ a = .a1 := by
  cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem ne_a0_iff (a : SensitiveAttr) : a ≠ .a0 ↔ a = .a1 := by
  cases a <;> simp

theorem ne_a1_iff (a : SensitiveAttr) : a ≠ .a1 ↔ a = .a0 := by
  cases a <;> simp

instance instFintype : Fintype SensitiveAttr where
  elems := {.a0, .a1}
  complete a := by cases a <;> simp

@[simp]
theorem card_eq_two : Fintype.card SensitiveAttr = 2 := by rfl

end SensitiveAttr

/-- Index type for the five team-assembly minimization objectives (`main.tex:137, 180-185`):
`Cost`, `Workload`, `Expertise`, `Representation`, and `CostDiff`. -/
inductive Objective : Type
  /-- Total team hiring cost (Equation 1). -/
  | cost
  /-- Workload uneven distribution (Equation 2). -/
  | workload
  /-- Expertise uneven distribution (Equation 3). -/
  | expertise
  /-- Representation parity (Equation 4). -/
  | representation
  /-- Cost difference between sensitive attribute groups (Equation 6). -/
  | costDiff
  deriving DecidableEq, Repr

namespace Objective

instance instFintype : Fintype Objective where
  elems := {.cost, .workload, .expertise, .representation, .costDiff}
  complete o := by cases o <;> simp

@[simp]
theorem card_eq_five : Fintype.card Objective = 5 := by rfl

end Objective

/-- A team-assembly instance consisting of a finite skill set `S`, candidate pool `U`, nonnegative
skill-cost profile `θ : Skill → Candidate → ℝ`, and binary sensitive attribute `u ↦ uᴬ`
(`main.tex:128-130`). -/
@[ext]
structure CandidatePool (Skill : Type u) (Candidate : Type v) where
  /-- The set of skills `S = {s₁, …, sₘ}`. -/
  skills : Finset Skill
  /-- The candidate pool `U = {u₁, …, uₖ}`. -/
  pool : Finset Candidate
  /-- Skill hiring cost `θ(s, u)`; a candidate has skill `s` iff `0 < cost s u`. -/
  cost : Skill → Candidate → ℝ
  /-- Hiring costs are nonnegative. -/
  cost_nonneg : ∀ s u, 0 ≤ cost s u
  /-- Binary sensitive attribute `uᴬ ∈ {A₀, A₁}` of each candidate. -/
  attr : Candidate → SensitiveAttr

namespace CandidatePool

section BasicDefs

variable {Skill : Type u} {Candidate : Type v} (I : CandidatePool Skill Candidate)

/-- Candidate `u` possesses skill `s` iff the associated hiring cost is strictly positive
(`main.tex:130`). -/
def HasSkill (u : Candidate) (s : Skill) : Prop :=
  0 < I.cost s u

theorem hasSkill_iff (u : Candidate) (s : Skill) : I.HasSkill u s ↔ 0 < I.cost s u := by
  rfl

/-- The set of skills in `S` possessed by candidate `u` (`main.tex:130`). -/
noncomputable def candidateSkills (u : Candidate) : Finset Skill := by
  classical
  exact I.skills.filter (fun s ↦ 0 < I.cost s u)

theorem mem_candidateSkills_iff {u : Candidate} {s : Skill} :
    s ∈ I.candidateSkills u ↔ s ∈ I.skills ∧ I.HasSkill u s := by
  classical
  simp [candidateSkills, HasSkill]

/-- Admissible team predicate (`main.tex:135`): a subset `T ⊆ U` of strictly more than `2` and
strictly fewer than `|U|` candidates. -/
def IsTeam (T : Finset Candidate) : Prop :=
  T ⊆ I.pool ∧ 2 < T.card ∧ T.card < I.pool.card

theorem isTeam_iff (T : Finset Candidate) :
    I.IsTeam T ↔ T ⊆ I.pool ∧ 2 < T.card ∧ T.card < I.pool.card := by
  rfl

theorem isTeam_nonempty {T : Finset Candidate} (hT : I.IsTeam T) : T.Nonempty :=
  Finset.card_pos.mp (by have := hT.2.1; omega)

/-- Total cost allocated across team `T` to project requirement `s`. -/
def reqCost (s : Skill) (T : Finset Candidate) : ℝ :=
  ∑ u ∈ T, I.cost s u

theorem reqCost_eq_sum (s : Skill) (T : Finset Candidate) :
    I.reqCost s T = ∑ u ∈ T, I.cost s u := by
  rfl

theorem reqCost_nonneg (s : Skill) (T : Finset Candidate) : 0 ≤ I.reqCost s T :=
  Finset.sum_nonneg fun u _ ↦ I.cost_nonneg s u

theorem reqCost_pos_iff (s : Skill) (T : Finset Candidate) :
    0 < I.reqCost s T ↔ ∃ u ∈ T, I.HasSkill u s := by
  unfold reqCost HasSkill
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : ∑ u ∈ T, I.cost s u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ le_antisymm (hnone u hu) (I.cost_nonneg s u)
    linarith
  · rintro ⟨u, hu, hsu⟩
    exact Finset.sum_pos' (fun v _ ↦ I.cost_nonneg s v) ⟨u, hu, hsu⟩

/-- The subset of `T` consisting of members with sensitive attribute `a`, denoted `f(T, Aᵢ)` in
`main.tex:166-168`. -/
def membersWithAttr (T : Finset Candidate) (a : SensitiveAttr) : Finset Candidate :=
  T.filter (fun u ↦ I.attr u = a)

theorem mem_membersWithAttr_iff {T : Finset Candidate} {a : SensitiveAttr} {u : Candidate} :
    u ∈ I.membersWithAttr T a ↔ u ∈ T ∧ I.attr u = a := by
  simp [membersWithAttr]

theorem membersWithAttr_subset (T : Finset Candidate) (a : SensitiveAttr) :
    I.membersWithAttr T a ⊆ T :=
  Finset.filter_subset _ _

theorem disjoint_membersWithAttr (T : Finset Candidate) :
    Disjoint (I.membersWithAttr T .a0) (I.membersWithAttr T .a1) := by
  rw [Finset.disjoint_left]
  intro u h0 h1
  rw [mem_membersWithAttr_iff] at h0 h1
  exact SensitiveAttr.noConfusion (h0.2.symm.trans h1.2)

theorem membersWithAttr_union (T : Finset Candidate) [DecidableEq Candidate] :
    I.membersWithAttr T .a0 ∪ I.membersWithAttr T .a1 = T := by
  ext u
  simp only [Finset.mem_union, mem_membersWithAttr_iff]
  constructor
  · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
  · intro hu
    rcases (I.attr u).eq_a0_or_eq_a1 with h0 | h1
    · exact Or.inl ⟨hu, h0⟩
    · exact Or.inr ⟨hu, h1⟩

theorem card_membersWithAttr_add (T : Finset Candidate) :
    (I.membersWithAttr T .a0).card + (I.membersWithAttr T .a1).card = T.card := by
  classical
  rw [← Finset.card_union_of_disjoint (I.disjoint_membersWithAttr T), I.membersWithAttr_union]

/-- Representation Parity objective (`main.tex:166`, Equation 4):
`Representation(T, A) = √((|f(T, A₀)| - |f(T, A₁)|)²) / |T|`. -/
noncomputable def representation (T : Finset Candidate) : ℝ :=
  Real.sqrt
    ((((I.membersWithAttr T .a0).card : ℝ) - ((I.membersWithAttr T .a1).card : ℝ)) ^ 2) /
    (T.card : ℝ)

theorem representation_eq_abs_div (T : Finset Candidate) :
    I.representation T =
      |(((I.membersWithAttr T .a0).card : ℝ) - ((I.membersWithAttr T .a1).card : ℝ))| /
      (T.card : ℝ) := by
  simp [representation, Real.sqrt_sq_eq_abs]

theorem representation_nonneg (T : Finset Candidate) : 0 ≤ I.representation T := by
  rw [representation_eq_abs_div]
  positivity

/-- Flip the sensitive attributes `A₀ ↔ A₁` across all candidates. -/
def flipAttr : CandidatePool Skill Candidate where
  skills := I.skills
  pool := I.pool
  cost := I.cost
  cost_nonneg := I.cost_nonneg
  attr u := (I.attr u).flip

@[simp]
theorem flipAttr_skills : I.flipAttr.skills = I.skills := by rfl

@[simp]
theorem flipAttr_pool : I.flipAttr.pool = I.pool := by rfl

@[simp]
theorem flipAttr_cost (s : Skill) (u : Candidate) : I.flipAttr.cost s u = I.cost s u := by rfl

@[simp]
theorem flipAttr_attr (u : Candidate) : I.flipAttr.attr u = (I.attr u).flip := by rfl

theorem membersWithAttr_flipAttr (T : Finset Candidate) (a : SensitiveAttr) :
    I.flipAttr.membersWithAttr T a = I.membersWithAttr T a.flip := by
  ext u
  simp only [mem_membersWithAttr_iff, flipAttr_attr]
  constructor
  · rintro ⟨hu, h⟩
    refine ⟨hu, ?_⟩
    simpa using congrArg SensitiveAttr.flip h
  · rintro ⟨hu, h⟩
    exact ⟨hu, by rw [h, SensitiveAttr.flip_flip]⟩

/-- Scale all skill costs by a nonnegative factor `c ≥ 0`. -/
def scaleCost (c : ℝ) (hc : 0 ≤ c) : CandidatePool Skill Candidate where
  skills := I.skills
  pool := I.pool
  cost s u := c * I.cost s u
  cost_nonneg s u := mul_nonneg hc (I.cost_nonneg s u)
  attr := I.attr

@[simp]
theorem scaleCost_skills (c : ℝ) (hc : 0 ≤ c) : (I.scaleCost c hc).skills = I.skills := by rfl

@[simp]
theorem scaleCost_pool (c : ℝ) (hc : 0 ≤ c) : (I.scaleCost c hc).pool = I.pool := by rfl

@[simp]
theorem scaleCost_cost (c : ℝ) (hc : 0 ≤ c) (s : Skill) (u : Candidate) :
    (I.scaleCost c hc).cost s u = c * I.cost s u := by rfl

@[simp]
theorem scaleCost_attr (c : ℝ) (hc : 0 ≤ c) (u : Candidate) :
    (I.scaleCost c hc).attr u = I.attr u := by rfl

/-- Construct a `CandidatePool` in the Section 5 Freelancer uniform-cost model (`main.tex:253-256`),
where each candidate `u` has a single nonnegative base cost `baseCost u` and a binary skill set
`skillSet u`, so `θ(s, u) = baseCost u` if `s ∈ skillSet u` and `0` otherwise. -/
def ofUniformSkillCost [DecidableEq Skill]
    (skills : Finset Skill) (pool : Finset Candidate)
    (skillSet : Candidate → Finset Skill) (baseCost : Candidate → ℝ)
    (baseCost_nonneg : ∀ u, 0 ≤ baseCost u)
    (attr : Candidate → SensitiveAttr) : CandidatePool Skill Candidate where
  skills := skills
  pool := pool
  cost s u := if s ∈ skillSet u then baseCost u else 0
  cost_nonneg s u := by
    split_ifs
    · exact baseCost_nonneg u
    · exact le_rfl
  attr := attr

@[simp]
theorem ofUniformSkillCost_skills [DecidableEq Skill]
    (skills : Finset Skill) (pool : Finset Candidate)
    (skillSet : Candidate → Finset Skill) (baseCost : Candidate → ℝ)
    (baseCost_nonneg : ∀ u, 0 ≤ baseCost u) (attr : Candidate → SensitiveAttr) :
    (ofUniformSkillCost skills pool skillSet baseCost baseCost_nonneg attr).skills = skills := by
  rfl

@[simp]
theorem ofUniformSkillCost_pool [DecidableEq Skill]
    (skills : Finset Skill) (pool : Finset Candidate)
    (skillSet : Candidate → Finset Skill) (baseCost : Candidate → ℝ)
    (baseCost_nonneg : ∀ u, 0 ≤ baseCost u) (attr : Candidate → SensitiveAttr) :
    (ofUniformSkillCost skills pool skillSet baseCost baseCost_nonneg attr).pool = pool := by
  rfl

@[simp]
theorem ofUniformSkillCost_cost [DecidableEq Skill]
    (skills : Finset Skill) (pool : Finset Candidate)
    (skillSet : Candidate → Finset Skill) (baseCost : Candidate → ℝ)
    (baseCost_nonneg : ∀ u, 0 ≤ baseCost u) (attr : Candidate → SensitiveAttr)
    (s : Skill) (u : Candidate) :
    (ofUniformSkillCost skills pool skillSet baseCost baseCost_nonneg attr).cost s u =
      if s ∈ skillSet u then baseCost u else 0 := by
  rfl

@[simp]
theorem ofUniformSkillCost_attr [DecidableEq Skill]
    (skills : Finset Skill) (pool : Finset Candidate)
    (skillSet : Candidate → Finset Skill) (baseCost : Candidate → ℝ)
    (baseCost_nonneg : ∀ u, 0 ≤ baseCost u) (attr : Candidate → SensitiveAttr)
    (u : Candidate) :
    (ofUniformSkillCost skills pool skillSet baseCost baseCost_nonneg attr).attr u = attr u := by
  rfl

/-- Extended skill cost in `WithTop ℝ` for Stage 1 candidate comparison: a possessed skill
(`0 < θ(s, u)`) keeps its real cost, whereas an absent skill (`θ(s, u) = 0`) is mapped to `⊤`. -/
noncomputable def skillCostOrTop (u : Candidate) (s : Skill) : WithTop ℝ := by
  classical
  exact if I.HasSkill u s then (I.cost s u : WithTop ℝ) else ⊤

theorem skillCostOrTop_of_hasSkill {u : Candidate} {s : Skill} (h : I.HasSkill u s) :
    I.skillCostOrTop u s = (I.cost s u : WithTop ℝ) := by
  classical
  simp [skillCostOrTop, h]

theorem skillCostOrTop_of_not_hasSkill {u : Candidate} {s : Skill} (h : ¬ I.HasSkill u s) :
    I.skillCostOrTop u s = ⊤ := by
  classical
  simp [skillCostOrTop, h]

theorem skillCostOrTop_le_iff {u v : Candidate} {s : Skill} :
    I.skillCostOrTop u s ≤ I.skillCostOrTop v s ↔
      (I.HasSkill v s → I.HasSkill u s ∧ I.cost s u ≤ I.cost s v) := by
  classical
  by_cases hv : I.HasSkill v s
  · by_cases hu : I.HasSkill u s
    · simp [skillCostOrTop, hu, hv]
    · simp [skillCostOrTop, hu, hv]
  · simp [skillCostOrTop, hv]

end BasicDefs

section ProjectObjectives

variable {Skill : Type u} {Candidate : Type v} [DecidableEq Skill]
  (I : CandidatePool Skill Candidate)

/-- The project requirements in `S ∩ P` fulfilled by at least one member of `T`
(`main.tex:135`). -/
noncomputable def coveredSkills (T : Finset Candidate) (P : Finset Skill) : Finset Skill := by
  classical
  exact (I.skills ∩ P).filter (fun s ↦ ∃ u ∈ T, I.HasSkill u s)

theorem mem_coveredSkills_iff {T : Finset Candidate} {P : Finset Skill} {s : Skill} :
    s ∈ I.coveredSkills T P ↔ s ∈ I.skills ∧ s ∈ P ∧ ∃ u ∈ T, I.HasSkill u s := by
  classical
  simp [coveredSkills, and_assoc]

/-- Number of project requirements fulfilled by team `T` (`main.tex:135`). -/
noncomputable def coverage (T : Finset Candidate) (P : Finset Skill) : ℕ :=
  (I.coveredSkills T P).card

theorem coverage_eq_card (T : Finset Candidate) (P : Finset Skill) :
    I.coverage T P = (I.coveredSkills T P).card := by
  rfl

theorem coverage_le_card_inter (T : Finset Candidate) (P : Finset Skill) :
    I.coverage T P ≤ (I.skills ∩ P).card := by
  classical
  exact Finset.card_filter_le _ _

theorem coverage_le_card (T : Finset Candidate) (P : Finset Skill) :
    I.coverage T P ≤ P.card :=
  (I.coverage_le_card_inter T P).trans (Finset.card_le_card Finset.inter_subset_right)

/-- Team `T` covers project `P` (`CalcTeamCoverage(team) == |P|`, `main.tex:209`). -/
def CoversProject (T : Finset Candidate) (P : Finset Skill) : Prop :=
  I.coverage T P = P.card

theorem coversProject_eq_iff (T : Finset Candidate) (P : Finset Skill) :
    I.CoversProject T P ↔ I.coverage T P = P.card := by
  rfl

theorem coversProject_iff {T : Finset Candidate} {P : Finset Skill} (hP : P ⊆ I.skills) :
    I.CoversProject T P ↔ ∀ s ∈ P, ∃ u ∈ T, I.HasSkill u s := by
  have hsub : I.coveredSkills T P ⊆ P := by
    intro s hs
    exact (I.mem_coveredSkills_iff.mp hs).2.1
  constructor
  · intro hcov s hs
    have heq : I.coveredSkills T P = P := Finset.eq_of_subset_of_card_le hsub hcov.ge
    rw [← heq] at hs
    exact (I.mem_coveredSkills_iff.mp hs).2.2
  · intro hall
    have heq : I.coveredSkills T P = P := by
      ext s
      rw [I.mem_coveredSkills_iff]
      constructor
      · intro h; exact h.2.1
      · intro hs; exact ⟨hP hs, hs, hall s hs⟩
    simpa [CoversProject, coverage] using congrArg Finset.card heq

theorem nonempty_of_coversProject {T : Finset Candidate} {P : Finset Skill}
    (hP : P ⊆ I.skills) (hPne : P.Nonempty) (hcov : I.CoversProject T P) : T.Nonempty := by
  rcases hPne with ⟨s, hs⟩
  rcases (I.coversProject_iff hP).mp hcov s hs with ⟨u, hu, _⟩
  exact ⟨u, hu⟩

/-- Total cost contributed by candidate `u` towards project requirements `S ∩ P`. -/
def memberCost (u : Candidate) (P : Finset Skill) : ℝ :=
  ∑ s ∈ I.skills ∩ P, I.cost s u

theorem memberCost_eq_sum (u : Candidate) (P : Finset Skill) :
    I.memberCost u P = ∑ s ∈ I.skills ∩ P, I.cost s u := by
  rfl

theorem memberCost_nonneg (u : Candidate) (P : Finset Skill) : 0 ≤ I.memberCost u P :=
  Finset.sum_nonneg fun s _ ↦ I.cost_nonneg s u

theorem memberCost_pos_iff (u : Candidate) (P : Finset Skill) :
    0 < I.memberCost u P ↔ ∃ s ∈ I.skills ∩ P, I.HasSkill u s := by
  unfold memberCost HasSkill
  constructor
  · intro hpos
    by_contra hnone
    push Not at hnone
    have hzero : ∑ s ∈ I.skills ∩ P, I.cost s u = 0 :=
      Finset.sum_eq_zero fun s hs ↦ le_antisymm (hnone s hs) (I.cost_nonneg s u)
    linarith
  · rintro ⟨s, hs, hsu⟩
    exact Finset.sum_pos' (fun t _ ↦ I.cost_nonneg t u) ⟨s, hs, hsu⟩

/-- Team Cost objective (`main.tex:141`, Equation 1):
`Cost(T, P) = ∑_{u ∈ T} ∑_{s ∈ S ∩ P} θ(s, u)`. -/
def teamCost (T : Finset Candidate) (P : Finset Skill) : ℝ :=
  ∑ u ∈ T, ∑ s ∈ I.skills ∩ P, I.cost s u

theorem teamCost_eq_sum_memberCost (T : Finset Candidate) (P : Finset Skill) :
    I.teamCost T P = ∑ u ∈ T, I.memberCost u P := by
  rfl

theorem teamCost_eq_sum_reqCost (T : Finset Candidate) (P : Finset Skill) :
    I.teamCost T P = ∑ s ∈ I.skills ∩ P, I.reqCost s T := by
  unfold teamCost reqCost
  exact Finset.sum_comm

theorem teamCost_nonneg (T : Finset Candidate) (P : Finset Skill) : 0 ≤ I.teamCost T P :=
  Finset.sum_nonneg fun u _ ↦ I.memberCost_nonneg u P

theorem teamCost_pos_of_coversProject {T : Finset Candidate} {P : Finset Skill}
    (hP : P ⊆ I.skills) (hPne : P.Nonempty) (hcov : I.CoversProject T P) :
    0 < I.teamCost T P := by
  rcases hPne with ⟨s, hs⟩
  rcases (I.coversProject_iff hP).mp hcov s hs with ⟨u, hu, hsu⟩
  rw [teamCost_eq_sum_memberCost]
  refine Finset.sum_pos' (fun v _ ↦ I.memberCost_nonneg v P) ⟨u, hu, ?_⟩
  exact (I.memberCost_pos_iff u P).mpr ⟨s, Finset.mem_inter.mpr ⟨hP hs, hs⟩, hsu⟩

theorem teamCost_mono_team {T₁ T₂ : Finset Candidate} (hsub : T₁ ⊆ T₂) (P : Finset Skill) :
    I.teamCost T₁ P ≤ I.teamCost T₂ P :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ I.memberCost_nonneg u P

theorem teamCost_mono_project (T : Finset Candidate) {P₁ P₂ : Finset Skill} (hsub : P₁ ⊆ P₂) :
    I.teamCost T P₁ ≤ I.teamCost T P₂ := by
  rw [teamCost_eq_sum_reqCost, teamCost_eq_sum_reqCost]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.inter_subset_inter_left hsub) fun s _ _ ↦ I.reqCost_nonneg s T

/-- Cost Attribute (`main.tex:172`, Equation 5): total project cost attributable to team members
with sensitive attribute `a`. -/
def costAttribute (T : Finset Candidate) (P : Finset Skill) (a : SensitiveAttr) : ℝ :=
  ∑ u ∈ I.membersWithAttr T a, ∑ s ∈ I.skills ∩ P, I.cost s u

theorem costAttribute_eq_sum_memberCost (T : Finset Candidate) (P : Finset Skill)
    (a : SensitiveAttr) :
    I.costAttribute T P a = ∑ u ∈ I.membersWithAttr T a, I.memberCost u P := by
  rfl

theorem costAttribute_nonneg (T : Finset Candidate) (P : Finset Skill) (a : SensitiveAttr) :
    0 ≤ I.costAttribute T P a :=
  Finset.sum_nonneg fun u _ ↦ I.memberCost_nonneg u P

theorem teamCost_eq_costAttribute_add (T : Finset Candidate) (P : Finset Skill) :
    I.teamCost T P = I.costAttribute T P .a0 + I.costAttribute T P .a1 := by
  classical
  rw [costAttribute_eq_sum_memberCost, costAttribute_eq_sum_memberCost,
    ← Finset.sum_union (I.disjoint_membersWithAttr T), I.membersWithAttr_union,
    teamCost_eq_sum_memberCost]

/-- Workload Uneven Distribution objective (`main.tex:150`, Equation 2):
standard deviation of member costs across team `T`. -/
noncomputable def workload (T : Finset Candidate) (P : Finset Skill) : ℝ :=
  Real.sqrt
    ((1 / (T.card : ℝ)) *
      ∑ u ∈ T, (I.memberCost u P - I.teamCost T P / (T.card : ℝ)) ^ 2)

theorem workload_nonneg (T : Finset Candidate) (P : Finset Skill) : 0 ≤ I.workload T P :=
  Real.sqrt_nonneg _

theorem workload_sq (T : Finset Candidate) (P : Finset Skill) :
    I.workload T P ^ 2 =
      (1 / (T.card : ℝ)) *
        ∑ u ∈ T, (I.memberCost u P - I.teamCost T P / (T.card : ℝ)) ^ 2 := by
  unfold workload
  apply Real.sq_sqrt
  positivity

/-- Expertise Uneven Distribution objective (`main.tex:159`, Equation 3):
standard deviation of requirement costs across `P`. -/
noncomputable def expertise (T : Finset Candidate) (P : Finset Skill) : ℝ :=
  Real.sqrt
    ((1 / (P.card : ℝ)) *
      ∑ s ∈ I.skills ∩ P, (I.reqCost s T - I.teamCost T P / (P.card : ℝ)) ^ 2)

theorem expertise_nonneg (T : Finset Candidate) (P : Finset Skill) : 0 ≤ I.expertise T P :=
  Real.sqrt_nonneg _

theorem expertise_sq (T : Finset Candidate) (P : Finset Skill) :
    I.expertise T P ^ 2 =
      (1 / (P.card : ℝ)) *
        ∑ s ∈ I.skills ∩ P, (I.reqCost s T - I.teamCost T P / (P.card : ℝ)) ^ 2 := by
  unfold expertise
  apply Real.sq_sqrt
  positivity

/-- Cost Difference objective (`main.tex:176`, Equation 6):
`CostDiff(T, A, P) = √((CA(T, P, A₀) - CA(T, P, A₁))²) / Cost(T, P)`. -/
noncomputable def costDiff (T : Finset Candidate) (P : Finset Skill) : ℝ :=
  Real.sqrt ((I.costAttribute T P .a0 - I.costAttribute T P .a1) ^ 2) / I.teamCost T P

theorem costDiff_eq_abs_div (T : Finset Candidate) (P : Finset Skill) :
    I.costDiff T P =
      |I.costAttribute T P .a0 - I.costAttribute T P .a1| / I.teamCost T P := by
  simp [costDiff, Real.sqrt_sq_eq_abs]

theorem costDiff_nonneg (T : Finset Candidate) (P : Finset Skill) : 0 ≤ I.costDiff T P := by
  rw [costDiff_eq_abs_div]
  exact div_nonneg (abs_nonneg _) (I.teamCost_nonneg T P)

/-- The 5-objective minimization vector `(Cost, Workload, Expertise, Representation, CostDiff)`
from `main.tex:180-185` (Equation 7). -/
noncomputable def objectiveVec (T : Finset Candidate) (P : Finset Skill) : Objective → ℝ
  | .cost => I.teamCost T P
  | .workload => I.workload T P
  | .expertise => I.expertise T P
  | .representation => I.representation T
  | .costDiff => I.costDiff T P

@[simp]
theorem objectiveVec_cost (T : Finset Candidate) (P : Finset Skill) :
    I.objectiveVec T P .cost = I.teamCost T P := by rfl

@[simp]
theorem objectiveVec_workload (T : Finset Candidate) (P : Finset Skill) :
    I.objectiveVec T P .workload = I.workload T P := by rfl

@[simp]
theorem objectiveVec_expertise (T : Finset Candidate) (P : Finset Skill) :
    I.objectiveVec T P .expertise = I.expertise T P := by rfl

@[simp]
theorem objectiveVec_representation (T : Finset Candidate) (P : Finset Skill) :
    I.objectiveVec T P .representation = I.representation T := by rfl

@[simp]
theorem objectiveVec_costDiff (T : Finset Candidate) (P : Finset Skill) :
    I.objectiveVec T P .costDiff = I.costDiff T P := by rfl

theorem objectiveVec_nonneg (T : Finset Candidate) (P : Finset Skill) (obj : Objective) :
    0 ≤ I.objectiveVec T P obj := by
  cases obj
  · exact I.teamCost_nonneg T P
  · exact I.workload_nonneg T P
  · exact I.expertise_nonneg T P
  · exact I.representation_nonneg T
  · exact I.costDiff_nonneg T P

/-- Overall unfairness scalarization (`Top-Sum`, `main.tex:248`): the sum of all five objectives
measured on team `T` for project `P`. -/
noncomputable def overallUnfairness (T : Finset Candidate) (P : Finset Skill) : ℝ :=
  ∑ obj : Objective, I.objectiveVec T P obj

/-- Sum characterization of `overallUnfairness` over the five objectives. -/
theorem overallUnfairness_eq_sum (T : Finset Candidate) (P : Finset Skill) :
    I.overallUnfairness T P = ∑ obj : Objective, I.objectiveVec T P obj := by
  rfl

theorem overallUnfairness_eq (T : Finset Candidate) (P : Finset Skill) :
    I.overallUnfairness T P =
      I.teamCost T P + I.workload T P + I.expertise T P +
        I.representation T + I.costDiff T P := by
  unfold overallUnfairness
  change ∑ obj ∈ ({.cost, .workload, .expertise, .representation, .costDiff} : Finset Objective),
    I.objectiveVec T P obj = _
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
    not_false_eq_true, Finset.sum_singleton, objectiveVec_cost, objectiveVec_workload,
    objectiveVec_expertise, objectiveVec_representation, objectiveVec_costDiff]
  ring

theorem overallUnfairness_nonneg (T : Finset Candidate) (P : Finset Skill) :
    0 ≤ I.overallUnfairness T P :=
  Finset.sum_nonneg fun obj _ ↦ I.objectiveVec_nonneg T P obj

end ProjectObjectives

end CandidatePool

end Papers.arxiv_2306_07023
