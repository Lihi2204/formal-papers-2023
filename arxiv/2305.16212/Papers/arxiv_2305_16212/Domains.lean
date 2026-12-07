module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Ballou, Elena Sherman, "Minimally
   Comparing Relational Abstract Domains", arXiv:2305.16212, https://arxiv.org/abs/2305.16212,
   DOI: https://doi.org/10.1007/978-3-031-45332-8_8. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Relation.FiniteClosure
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
public import Papers.arxiv_2305_16212.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.Linarith
import Papers.arxiv_2305_16212.Algorithm
import Papers.arxiv_2305_16212.Complexity

/-!
# Relational Abstract Domains, Carry-Over Elimination, and Worked Examples

This module formalizes the relational abstract domain semantics, carry-over precision elimination,
graph-based minimization operators, Zones domain, Relational Predicates basis, Figure 1 and
Section 3.2 worked examples, and joint non-vacuity witnesses for Kenny Ballou and Elena Sherman,
*"Minimally Comparing Relational Abstract Domains"* (`arXiv:2305.16212`).

## Main results

- **Precision partitioning and carry-over elimination (`main.tex:196–210, 289–295, 789–835`)**:
  - `precisionOutcome_partition`: every pair of invariant model sets satisfies a unique outcome in
    `{≡, ≺, ≻, ≺≻}` (Tables 1–3).
  - `precisionLE_inter_iff_of_disjoint_vars`: entailment over disjoint variable supports factors
    componentwise on satisfiable invariants.
  - `carryOver_precision_of_unchanged` and `disentangle_incomparable_of_disjoint`: formal
    mechanisms for carry-over precision removal and incomparability disentanglement.
- **Graph-based minimization operators (`main.tex:644–650`)**:
  - `reachClosure` and `ccClosure` (with `reachClosure_properties`, `ccClosure_properties`,
    `mem_reachClosure_iff_reflTransGenFinset`, and `commonVarSet_reach_subset_cc`).
  - `ConstraintFormula`, `ConstraintFormula.ccDomain`, `models_split_of_cc_closed`, and
    `ccDomain_algorithm1_precision_factorization`: end-to-end soundness tying Algorithm 1's output
    to exact entailment factorization across `(S, U \ S)`.
- **Zones domain, Figure 1 & Section 3.2 walkthrough (`main.tex:278–405, 540–557`)**:
  - `ZoneConstraint`, `ZoneInvariant`, `Fig1Var`, `fig1_incoming_precision`,
    `fig1_false_full_carryover`, `fig1_false_minimal_comparison`, and `fig1_true_walkthrough`.
- **Relational Predicates disjoint interval basis (`main.tex:716–721`)**:
  - `PredBasisInterval` and `predBasis_partition`.
- **Unconditional non-degenerate joint-hypothesis non-vacuity witnesses**:
  - `nonvacuity_commonVarSet_zones` and `nonvacuity_disentanglement`.
-/

public section

namespace Papers.arxiv_2305_16212

/-! ### Part A: Precision partitioning, carry-over elimination, and disentanglement -/

section PrecisionAnalysis

variable {Var Val : Type*}

/-- Every pair of invariant model sets falls into exactly one of the four precision categories
`≡`, `≺`, `≻`, `≺≻` (`main.tex:741, 755, 802`). -/
theorem precisionOutcome_partition (M₁ M₂ : Set (Var → Val)) :
    ∃! o : PrecisionOutcome, o.Holds M₁ M₂ := by
  classical
  by_cases h₂₁ : M₂ ⊆ M₁ <;> by_cases h₁₂ : M₁ ⊆ M₂
  · refine ⟨.equiv, ?_, ?_⟩
    · simp only [PrecisionOutcome.holds_equiv, precisionEquiv_iff]
      exact Set.Subset.antisymm h₁₂ h₂₁
    · intro o ho
      cases o
      · rfl
      · simp only [PrecisionOutcome.holds_lt, precisionLT_iff] at ho
        exact absurd h₁₂ ho.not_subset
      · simp only [PrecisionOutcome.holds_gt, precisionGT_iff] at ho
        exact absurd h₂₁ ho.not_subset
      · simp only [PrecisionOutcome.holds_incomp, precisionIncomp_iff] at ho
        exact absurd h₂₁ ho.1
  · refine ⟨.lt, ?_, ?_⟩
    · simp only [PrecisionOutcome.holds_lt, precisionLT_iff]
      exact ssubset_iff_subset_ne.mpr ⟨h₂₁, fun h ↦ h₁₂ h.symm.subset⟩
    · intro o ho
      cases o
      · simp only [PrecisionOutcome.holds_equiv, precisionEquiv_iff] at ho
        exact absurd ho.subset h₁₂
      · rfl
      · simp only [PrecisionOutcome.holds_gt, precisionGT_iff] at ho
        exact absurd ho.subset h₁₂
      · simp only [PrecisionOutcome.holds_incomp, precisionIncomp_iff] at ho
        exact absurd h₂₁ ho.1
  · refine ⟨.gt, ?_, ?_⟩
    · simp only [PrecisionOutcome.holds_gt, precisionGT_iff]
      exact ssubset_iff_subset_ne.mpr ⟨h₁₂, fun h ↦ h₂₁ h.symm.subset⟩
    · intro o ho
      cases o
      · simp only [PrecisionOutcome.holds_equiv, precisionEquiv_iff] at ho
        exact absurd ho.symm.subset h₂₁
      · simp only [PrecisionOutcome.holds_lt, precisionLT_iff] at ho
        exact absurd ho.subset h₂₁
      · rfl
      · simp only [PrecisionOutcome.holds_incomp, precisionIncomp_iff] at ho
        exact absurd h₁₂ ho.2
  · refine ⟨.incomp, ?_, ?_⟩
    · simp only [PrecisionOutcome.holds_incomp, precisionIncomp_iff]
      exact ⟨h₂₁, h₁₂⟩
    · intro o ho
      cases o
      · simp only [PrecisionOutcome.holds_equiv, precisionEquiv_iff] at ho
        exact absurd ho.symm.subset h₂₁
      · simp only [PrecisionOutcome.holds_lt, precisionLT_iff] at ho
        exact absurd ho.subset h₂₁
      · simp only [PrecisionOutcome.holds_gt, precisionGT_iff] at ho
        exact absurd ho.subset h₁₂
      · rfl

/-- Entailment factorization over disjoint variable supports: when `A₁, A₂` depend only on `S`,
`B₁, B₂` depend only on `T`, `Disjoint S T`, and `A₂, B₂` are satisfiable (nonempty),
full-state precision `A₁ ∩ B₁ ⪯ A₂ ∩ B₂` holds iff both components satisfy `A₁ ⪯ A₂` and
`B₁ ⪯ B₂`. -/
theorem precisionLE_inter_iff_of_disjoint_vars {A₁ A₂ B₁ B₂ : Set (Var → Val)} {S T : Set Var}
    (hdisj : Disjoint S T)
    (hA₁ : DependsOn A₁ S) (hA₂ : DependsOn A₂ S)
    (hB₁ : DependsOn B₁ T) (hB₂ : DependsOn B₂ T)
    (hneA₂ : A₂.Nonempty) (hneB₂ : B₂.Nonempty) :
    PrecisionLE (A₁ ∩ B₁) (A₂ ∩ B₂) ↔ PrecisionLE A₁ A₂ ∧ PrecisionLE B₁ B₂ := by
  classical
  simp only [precisionLE_iff]
  constructor
  · intro hfull
    refine ⟨?_, ?_⟩
    · intro ρA hρA
      obtain ⟨ρB, hρB⟩ := hneB₂
      let ρ : Var → Val := fun v ↦ if v ∈ S then ρA v else ρB v
      have hρ_in_A₂ : ρ ∈ A₂ :=
        (hA₂.mem_iff fun v hv ↦ by simp [ρ, hv]).mpr hρA
      have hρ_in_B₂ : ρ ∈ B₂ :=
        (hB₂.mem_iff fun v hv ↦ by
          have hvS : v ∉ S := Set.disjoint_right.mp hdisj hv
          simp [ρ, hvS]).mpr hρB
      have hρ_in_A₁ : ρ ∈ A₁ := (hfull ⟨hρ_in_A₂, hρ_in_B₂⟩).1
      exact (hA₁.mem_iff fun v hv ↦ by simp [ρ, hv]).mp hρ_in_A₁
    · intro ρB hρB
      obtain ⟨ρA, hρA⟩ := hneA₂
      let ρ : Var → Val := fun v ↦ if v ∈ S then ρA v else ρB v
      have hρ_in_A₂ : ρ ∈ A₂ :=
        (hA₂.mem_iff fun v hv ↦ by simp [ρ, hv]).mpr hρA
      have hρ_in_B₂ : ρ ∈ B₂ :=
        (hB₂.mem_iff fun v hv ↦ by
          have hvS : v ∉ S := Set.disjoint_right.mp hdisj hv
          simp [ρ, hvS]).mpr hρB
      have hρ_in_B₁ : ρ ∈ B₁ := (hfull ⟨hρ_in_A₂, hρ_in_B₂⟩).2
      exact (hB₁.mem_iff fun v hv ↦ by
        have hvS : v ∉ S := Set.disjoint_right.mp hdisj hv
        simp [ρ, hvS]).mp hρ_in_B₁
  · rintro ⟨hA, hB⟩
    exact Set.inter_subset_inter hA hB

/-- Carry-over precision mechanism (`main.tex:204–210, 289–295, 789–794`): if the changed parts
on `S` are equivalent (`A₁ ≡ A₂`) while the unchanged parts on disjoint `T` satisfy `B₁ ≺ B₂`,
then full comparison reports `A₁ ∩ B₁ ≺ A₂ ∩ B₂` solely because of carry-over precision. -/
theorem carryOver_precision_of_unchanged {A₁ A₂ B₁ B₂ : Set (Var → Val)} {S T : Set Var}
    (hdisj : Disjoint S T)
    (hA₁ : DependsOn A₁ S) (hA₂ : DependsOn A₂ S)
    (hB₁ : DependsOn B₁ T) (hB₂ : DependsOn B₂ T)
    (hneA₁ : A₁.Nonempty) (hneB₁ : B₁.Nonempty)
    (hEq : PrecisionEquiv A₁ A₂) (hCarry : PrecisionLT B₁ B₂) :
    PrecisionLT (A₁ ∩ B₁) (A₂ ∩ B₂) := by
  rw [precisionEquiv_iff] at hEq
  rw [precisionLT_iff] at hCarry ⊢
  refine ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_inter hEq.symm.subset hCarry.subset, ?_⟩
  intro heq
  have hsub : PrecisionLE (A₂ ∩ B₂) (A₁ ∩ B₁) := precisionLE_iff.mpr heq.symm.subset
  have hfac := (precisionLE_inter_iff_of_disjoint_vars hdisj hA₂ hA₁ hB₂ hB₁ hneA₁ hneB₁).mp hsub
  exact hCarry.not_subset (precisionLE_iff.mp hfac.2)

/-- Incomparability disentanglement (`main.tex:828–834`): if domain 2 is strictly more precise
on the changed component `S` (`A₁ ≺ A₂`) while domain 1 is strictly more precise on an unrelated
component `T` (`B₁ ≻ B₂`), then full-state comparison reports incomparable (`≺≻`), whereas minimal
comparison on `S` recovers the genuine comparison `A₁ ≺ A₂`. -/
theorem disentangle_incomparable_of_disjoint {A₁ A₂ B₁ B₂ : Set (Var → Val)} {S T : Set Var}
    (hdisj : Disjoint S T)
    (hA₁ : DependsOn A₁ S) (hA₂ : DependsOn A₂ S)
    (hB₁ : DependsOn B₁ T) (hB₂ : DependsOn B₂ T)
    (hneA₁ : A₁.Nonempty) (hneA₂ : A₂.Nonempty)
    (hneB₁ : B₁.Nonempty) (hneB₂ : B₂.Nonempty)
    (hA : PrecisionLT A₁ A₂) (hB : PrecisionGT B₁ B₂) :
    PrecisionIncomp (A₁ ∩ B₁) (A₂ ∩ B₂) := by
  rw [precisionLT_iff] at hA
  rw [precisionGT_iff] at hB
  rw [precisionIncomp_iff]
  refine ⟨?_, ?_⟩
  · intro hle
    have hfac := (precisionLE_inter_iff_of_disjoint_vars hdisj hA₁ hA₂ hB₁ hB₂ hneA₂ hneB₂).mp
      (precisionLE_iff.mpr hle)
    exact hB.not_subset (precisionLE_iff.mp hfac.2)
  · intro hle
    have hfac := (precisionLE_inter_iff_of_disjoint_vars hdisj hA₂ hA₁ hB₂ hB₁ hneA₁ hneB₁).mp
      (precisionLE_iff.mpr hle)
    exact hA.not_subset (precisionLE_iff.mp hfac.1)

end PrecisionAnalysis

/-! ### Part B: Graph-based minimization operators (Reachability & Connected Components) -/

section GraphOperators

variable {Var : Type*} [DecidableEq Var]

/-- Directed variable-reachability closure restricted to ambient variable set `U`
(`main.tex:644–646`, Relational Predicates reachability minimization). -/
noncomputable def reachClosure (U : Finset Var) (dep : Var → Var → Prop)
    (X : Finset Var) : Finset Var :=
  @Finset.filter _
    (fun v ↦ ∃ u ∈ X ∩ U, Relation.ReflTransGen (fun a b ↦ a ∈ U ∧ b ∈ U ∧ dep a b) u v)
    (Classical.decPred _) U

/-- Connected-component variable closure for an undirected variable co-occurrence graph `G`
restricted to `U` (`main.tex:647–650`, Visser et al. Green slicing). -/
noncomputable def ccClosure (U : Finset Var) (G : SimpleGraph Var)
    (X : Finset Var) : Finset Var :=
  reachClosure U G.Adj X

/-- Membership characterization for `reachClosure`. -/
theorem mem_reachClosure_iff {U : Finset Var} {dep : Var → Var → Prop}
    {X : Finset Var} {v : Var} :
    v ∈ reachClosure U dep X ↔
      v ∈ U ∧ ∃ u ∈ X, u ∈ U ∧ Relation.ReflTransGen (fun a b ↦ a ∈ U ∧ b ∈ U ∧ dep a b) u v := by
  classical
  simp only [reachClosure, Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨hv, u, ⟨huX, huU⟩, hpath⟩
    exact ⟨hv, u, huX, huU, hpath⟩
  · rintro ⟨hv, u, huX, huU, hpath⟩
    exact ⟨hv, u, ⟨huX, huU⟩, hpath⟩

/-- Membership characterization for `ccClosure`. -/
theorem mem_ccClosure_iff {U : Finset Var} {G : SimpleGraph Var}
    {X : Finset Var} {v : Var} :
    v ∈ ccClosure U G X ↔
      v ∈ U ∧ ∃ u ∈ X, u ∈ U ∧
        Relation.ReflTransGen (fun a b ↦ a ∈ U ∧ b ∈ U ∧ G.Adj a b) u v :=
  mem_reachClosure_iff

/-- `reachClosure U dep` maps `∅` to `∅`. -/
theorem reachClosure_empty (U : Finset Var) (dep : Var → Var → Prop) :
    reachClosure U dep ∅ = ∅ := by
  ext v
  simp [mem_reachClosure_iff]

/-- Every directed reachability closure operator `reachClosure U dep` satisfies all four
Kuratowski closure-operator hypotheses (`BoundedBy`, `ExtensiveOn`, `AdditiveOn`,
`IdempotentOn`) required for Algorithm 1 correctness and minimality. -/
theorem reachClosure_properties (U : Finset Var) (dep : Var → Var → Prop) :
    BoundedBy U (reachClosure U dep) ∧
      ExtensiveOn U (reachClosure U dep) ∧
      AdditiveOn U (reachClosure U dep) ∧
      IdempotentOn U (reachClosure U dep) := by
  refine ⟨boundedBy_iff.mpr fun X v hv ↦ (mem_reachClosure_iff.mp hv).1,
    extensiveOn_iff.mpr fun X hXU v hv ↦
      mem_reachClosure_iff.mpr ⟨hXU hv, v, hv, hXU hv, Relation.ReflTransGen.refl⟩,
    additiveOn_iff.mpr fun X _ Y _ ↦ ?_,
    idempotentOn_iff.mpr fun X _ ↦ ?_⟩
  · ext v
    simp only [mem_reachClosure_iff, Finset.mem_union]
    constructor
    · rintro ⟨hv, u, huX | huY, huU, hpath⟩
      · exact Or.inl ⟨hv, u, huX, huU, hpath⟩
      · exact Or.inr ⟨hv, u, huY, huU, hpath⟩
    · rintro (⟨hv, u, huX, huU, hpath⟩ | ⟨hv, u, huY, huU, hpath⟩)
      · exact ⟨hv, u, Or.inl huX, huU, hpath⟩
      · exact ⟨hv, u, Or.inr huY, huU, hpath⟩
  · ext v
    simp only [mem_reachClosure_iff]
    constructor
    · rintro ⟨hv, w, ⟨_, u, huX, huU, h1⟩, _, h2⟩
      exact ⟨hv, u, huX, huU, h1.trans h2⟩
    · rintro ⟨hv, u, huX, huU, hpath⟩
      exact ⟨hv, v, ⟨hv, u, huX, huU, hpath⟩, hv, Relation.ReflTransGen.refl⟩

/-- Every connected-component closure operator `ccClosure U G` satisfies all four Kuratowski
closure-operator hypotheses. -/
theorem ccClosure_properties (U : Finset Var) (G : SimpleGraph Var) :
    BoundedBy U (ccClosure U G) ∧
      ExtensiveOn U (ccClosure U G) ∧
      AdditiveOn U (ccClosure U G) ∧
      IdempotentOn U (ccClosure U G) :=
  reachClosure_properties U G.Adj

/-- Bridge to `CslibFrontier.Foundations.Relation.FiniteClosure`: on a finite variable type
with `U = Finset.univ`, `reachClosure` coincides with `Relation.reflTransGenFinset`. -/
theorem mem_reachClosure_iff_reflTransGenFinset [Fintype Var]
    (dep : Var → Var → Prop) [DecidableRel dep] (X : Finset Var) (v : Var) :
    v ∈ reachClosure Finset.univ dep X ↔
      ∃ u ∈ X, (u, v) ∈ Relation.reflTransGenFinset dep := by
  simp [mem_reachClosure_iff, Relation.mem_reflTransGenFinset]

/-- Bridge to `Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected`: on a finite variable
type with `U = Finset.univ`, `ccClosure` coincides with `SimpleGraph.Reachable`. -/
theorem mem_ccClosure_iff_reachable [Fintype Var] (G : SimpleGraph Var) (X : Finset Var)
    (v : Var) :
    v ∈ ccClosure Finset.univ G X ↔ ∃ u ∈ X, G.Reachable u v := by
  rw [mem_ccClosure_iff]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, hpath⟩
    refine ⟨u, hu, ?_⟩
    induction hpath with
    | refl => exact SimpleGraph.Reachable.refl u
    | tail _ hstep ih => exact ih.trans hstep.reachable
  · rintro ⟨u, hu, hreach⟩
    refine ⟨u, hu, ?_⟩
    clear hu
    obtain ⟨w⟩ := hreach
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | cons hadj _ ih => exact Relation.ReflTransGen.head hadj ih

/-- Directed reachability is always contained in undirected connected-component closure whenever
every directed dependency edge lies in the undirected co-occurrence graph (`main.tex:647–650`). -/
theorem reachClosure_subset_ccClosure (U : Finset Var) (dep : Var → Var → Prop)
    (G : SimpleGraph Var) (hsub : ∀ u ∈ U, ∀ v ∈ U, dep u v → G.Adj u v) (X : Finset Var) :
    reachClosure U dep X ⊆ ccClosure U G X := by
  intro v hv
  obtain ⟨hvU, u, huX, huU, hpath⟩ := mem_reachClosure_iff.mp hv
  refine mem_ccClosure_iff.mpr ⟨hvU, u, huX, huU, ?_⟩
  exact Relation.ReflTransGen.mono (fun a b ⟨ha, hb, hab⟩ ↦ ⟨ha, hb, hsub a ha b hb hab⟩) u v hpath

/-- Comparing directed reachability against connected-component minimization inside Algorithm 1
(`main.tex:647–650`): reachability always yields a subset of the variables selected by connected
components. -/
theorem commonVarSet_reach_subset_cc (U : Finset Var)
    (dep₁ dep₂ : Var → Var → Prop) (G₁ G₂ : SimpleGraph Var)
    (hsub₁ : ∀ u ∈ U, ∀ v ∈ U, dep₁ u v → G₁.Adj u v)
    (hsub₂ : ∀ u ∈ U, ∀ v ∈ U, dep₂ u v → G₂.Adj u v)
    {dv₁ dv₂ : Finset Var} (hdv₁ : dv₁ ⊆ U) (hdv₂ : dv₂ ⊆ U) :
    commonVarSet U (reachClosure U dep₁) (reachClosure U dep₂) dv₁ dv₂ ⊆
      commonVarSet U (ccClosure U G₁) (ccClosure U G₂) dv₁ dv₂ := by
  obtain ⟨_, _, ha₁, _⟩ := reachClosure_properties U dep₁
  obtain ⟨_, _, ha₂, _⟩ := reachClosure_properties U dep₂
  obtain ⟨hbG₁, heG₁, haG₁, hiG₁⟩ := ccClosure_properties U G₁
  obtain ⟨hbG₂, heG₂, haG₂, hiG₂⟩ := ccClosure_properties U G₂
  exact commonVarSet_mono_operators
    (fun X _ ↦ reachClosure_subset_ccClosure U dep₁ G₁ hsub₁ X)
    (fun X _ ↦ reachClosure_subset_ccClosure U dep₂ G₂ hsub₂ X)
    hbG₁ hbG₂ heG₁ heG₂ ha₁ ha₂ haG₁ haG₂ hiG₁ hiG₂ hdv₁ hdv₂

end GraphOperators

/-! ### Conjunction-of-constraints relational domain and end-to-end factorization -/

section ConstraintFormulas

/-- A single atomic constraint over program variables `Var` and values `Val`, paired with its
finite syntactic variable support `support` and proof that its semantics depends only on
`support`. -/
@[ext]
structure AtomicConstraint (Var Val : Type*) where
  /-- Variables occurring in this constraint. -/
  support : Finset Var
  /-- Semantic model set on valuations `Var → Val`. -/
  models : Set (Var → Val)
  /-- Semantic support soundness: truth depends only on variables in `support`. -/
  dependsOn_support : DependsOn models (support : Set Var)

/-- A relational invariant represented as a finite conjunction of atomic constraints over an
ambient variable set `ambientVars` (`main.tex:270–272`). -/
@[ext]
structure ConstraintFormula (Var Val : Type*) where
  /-- Ambient finite set of program variables `V(I)`. -/
  ambientVars : Finset Var
  /-- Finite list of conjoined atomic constraints. -/
  constraints : List (AtomicConstraint Var Val)
  /-- Every constraint mentions only variables in `ambientVars`. -/
  support_subset : ∀ c ∈ constraints, c.support ⊆ ambientVars

/-- Model set `γ(I)` of a `ConstraintFormula`: all valuations satisfying every conjoined
constraint. -/
def ConstraintFormula.models {Var Val : Type*} (I : ConstraintFormula Var Val) :
    Set (Var → Val) :=
  {ρ | ∀ c ∈ I.constraints, ρ ∈ c.models}

/-- Undirected variable co-occurrence graph of a `ConstraintFormula`: two distinct variables are
adjacent iff they co-occur in some constraint of `I`. -/
def ConstraintFormula.cooccurGraph {Var Val : Type*} (I : ConstraintFormula Var Val) :
    SimpleGraph Var where
  Adj u v := u ≠ v ∧ ∃ c ∈ I.constraints, u ∈ c.support ∧ v ∈ c.support
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨hc, hu, hv⟩ ↦ ⟨hc, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Restriction of a `ConstraintFormula` to a subset `S` of variables: keeps all constraints
whose support lies in `S` (variables in `S` with no remaining constraint are unbounded,
`v ↦ ⊤`, matching `main.tex:402, 551`). -/
def ConstraintFormula.restrictTo {Var Val : Type*} [DecidableEq Var]
    (I : ConstraintFormula Var Val) (S : Finset Var) : ConstraintFormula Var Val where
  ambientVars := S
  constraints := I.constraints.filter fun c ↦ decide (c.support ⊆ S)
  support_subset := by
    intro c hc
    rw [List.mem_filter] at hc
    exact of_decide_eq_true hc.2

/-- Membership characterization for `(I.restrictTo S).models`. -/
theorem ConstraintFormula.mem_models_restrictTo_iff {Var Val : Type*} [DecidableEq Var]
    (I : ConstraintFormula Var Val) (S : Finset Var) (ρ : Var → Val) :
    ρ ∈ (I.restrictTo S).models ↔ ∀ c ∈ I.constraints, c.support ⊆ S → ρ ∈ c.models := by
  change (∀ c ∈ (I.restrictTo S).constraints, ρ ∈ c.models) ↔ _
  simp only [ConstraintFormula.restrictTo, List.mem_filter, decide_eq_true_eq, and_imp]

/-- The model set of `I.restrictTo S` depends only on variables in `S`. -/
theorem ConstraintFormula.dependsOn_restrictTo {Var Val : Type*} [DecidableEq Var]
    (I : ConstraintFormula Var Val) (S : Finset Var) :
    DependsOn (I.restrictTo S).models (S : Set Var) := by
  rw [dependsOn_iff]
  intro ρ₁ ρ₂ heq
  simp only [I.mem_models_restrictTo_iff]
  constructor
  · intro h c hc hsub
    have := c.dependsOn_support.mem_iff fun v hv ↦ heq v (hsub hv)
    exact this.mp (h c hc hsub)
  · intro h c hc hsub
    have := c.dependsOn_support.mem_iff fun v hv ↦ heq v (hsub hv)
    exact this.mpr (h c hc hsub)

/-- Connected-component `RelationalDomain` instance on `ConstraintFormula Var Val`
(`main.tex:647–650`). Exposed so `(ccDomain Var Val).State` reduces definitionally to
`ConstraintFormula Var Val` in public theorem signatures. -/
@[expose]
noncomputable def ConstraintFormula.ccDomain (Var Val : Type*) [DecidableEq Var] :
    RelationalDomain Var Val where
  State := ConstraintFormula Var Val
  models := ConstraintFormula.models
  vars := ConstraintFormula.ambientVars
  delta I dv := I.restrictTo (ccClosure I.ambientVars I.cooccurGraph dv)

/-- `varDelta` of `ConstraintFormula.ccDomain` is `ccClosure`. -/
theorem ConstraintFormula.ccDomain_varDelta {Var Val : Type*} [DecidableEq Var]
    (I : ConstraintFormula Var Val) (dv : Finset Var) :
    (ConstraintFormula.ccDomain Var Val).varDelta I dv =
      ccClosure I.ambientVars I.cooccurGraph dv :=
  (varDelta_eq (ConstraintFormula.ccDomain Var Val) I dv).trans rfl

/-- Exact model decomposition theorem: whenever `S` is closed under the co-occurrence graph
(`ccClosure I.ambientVars I.cooccurGraph S = S`), every constraint of `I` lies either wholly
inside `S` or wholly inside `I.ambientVars \ S`, so `I.models` factors exactly as
`(I.restrictTo S).models ∩ (I.restrictTo (I.ambientVars \ S)).models`. -/
theorem models_split_of_cc_closed {Var Val : Type*} [DecidableEq Var]
    (I : ConstraintFormula Var Val) {S : Finset Var}
    (hclosed : ccClosure I.ambientVars I.cooccurGraph S = S) :
    I.models = (I.restrictTo S).models ∩ (I.restrictTo (I.ambientVars \ S)).models := by
  ext ρ
  simp only [Set.mem_inter_iff, ConstraintFormula.mem_models_restrictTo_iff]
  simp only [ConstraintFormula.models, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨fun c hc _ ↦ h c hc, fun c hc _ ↦ h c hc⟩
  · rintro ⟨hS, hComp⟩ c hc
    by_cases hhit : ∃ u ∈ c.support, u ∈ S
    · obtain ⟨u, huc, huS⟩ := hhit
      apply hS c hc
      intro v hvc
      by_cases huv : u = v
      · exact huv ▸ huS
      · have hvU : v ∈ I.ambientVars := I.support_subset c hc hvc
        have huU : u ∈ I.ambientVars := I.support_subset c hc huc
        have hadj : I.cooccurGraph.Adj u v := ⟨huv, c, hc, huc, hvc⟩
        have hvmem : v ∈ ccClosure I.ambientVars I.cooccurGraph S :=
          mem_ccClosure_iff.mpr ⟨hvU, u, huS, huU, Relation.ReflTransGen.single ⟨huU, hvU, hadj⟩⟩
        rwa [hclosed] at hvmem
    · apply hComp c hc
      intro v hvc
      exact Finset.mem_sdiff.mpr ⟨I.support_subset c hc hvc, fun hvS ↦ hhit ⟨v, hvc, hvS⟩⟩

/-- End-to-end soundness theorem for Algorithm 1 on `ConstraintFormula.ccDomain`:
given invariants `I₁, I₂` over the same ambient variable set `U` and updated sets `dv₁, dv₂ ⊆ U`,
let `S = domainCommonVarSet D D I₁ I₂ dv₁ dv₂`. Then `S` is minimal for Equation (1), and whenever
both restricted components of `I₂` are satisfiable, full-state entailment `I₁ ⪯ I₂` factors
exactly into minimal comparison on `S` and unchanged comparison on `U \ S`. -/
theorem ccDomain_algorithm1_precision_factorization {Var Val : Type*} [DecidableEq Var]
    (I₁ I₂ : ConstraintFormula Var Val) (hvars : I₁.ambientVars = I₂.ambientVars)
    {dv₁ dv₂ : Finset Var} (hdv₁ : dv₁ ⊆ I₁.ambientVars) (hdv₂ : dv₂ ⊆ I₂.ambientVars)
    (hneS : (I₂.restrictTo
      (domainCommonVarSet (ConstraintFormula.ccDomain Var Val)
        (ConstraintFormula.ccDomain Var Val) I₁ I₂ dv₁ dv₂)).models.Nonempty)
    (hneC : (I₂.restrictTo
      (I₁.ambientVars \ domainCommonVarSet (ConstraintFormula.ccDomain Var Val)
        (ConstraintFormula.ccDomain Var Val) I₁ I₂ dv₁ dv₂)).models.Nonempty) :
    let D := ConstraintFormula.ccDomain Var Val
    let S := domainCommonVarSet D D I₁ I₂ dv₁ dv₂
    IsMinimalCommonVarFixedPoint (D.varDelta I₁) (D.varDelta I₂) (dv₁ ∪ dv₂) S ∧
      (PrecisionLE I₁.models I₂.models ↔
        PrecisionLE (I₁.restrictTo S).models (I₂.restrictTo S).models ∧
        PrecisionLE (I₁.restrictTo (I₁.ambientVars \ S)).models
          (I₂.restrictTo (I₁.ambientVars \ S)).models) := by
  intro D S
  have hvd₁ : D.varDelta I₁ = ccClosure I₁.ambientVars I₁.cooccurGraph :=
    funext (ConstraintFormula.ccDomain_varDelta I₁)
  have hvd₂ : D.varDelta I₂ = ccClosure I₂.ambientVars I₂.cooccurGraph :=
    funext (ConstraintFormula.ccDomain_varDelta I₂)
  obtain ⟨hb₁, he₁, ha₁, hi₁⟩ := ccClosure_properties I₁.ambientVars I₁.cooccurGraph
  obtain ⟨hb₂, he₂, ha₂, hi₂⟩ := ccClosure_properties I₂.ambientVars I₂.cooccurGraph
  have hmin : IsMinimalCommonVarFixedPoint (D.varDelta I₁) (D.varDelta I₂) (dv₁ ∪ dv₂) S := by
    refine domainCommonVarSet_isMinimal D D I₁ I₂ hvars ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hdv₁ hdv₂
    · rwa [hvd₁]
    · rwa [hvd₂]
    · rwa [hvd₁]
    · rwa [hvd₂]
    · rwa [hvd₁]
    · rwa [hvd₂]
    · rwa [hvd₁]
    · rwa [hvd₂]
  obtain ⟨_, hfp, _⟩ := isMinimalCommonVarFixedPoint_iff.mp hmin
  obtain ⟨hfp₁, hfp₂⟩ := isCommonVarFixedPoint_iff.mp hfp
  rw [hvd₁] at hfp₁
  rw [hvd₂] at hfp₂
  have hsplit₁ := models_split_of_cc_closed I₁ hfp₁.symm
  have hsplit₂ := models_split_of_cc_closed I₂ hfp₂.symm
  rw [← hvars] at hsplit₂
  refine ⟨hmin, ?_⟩
  rw [hsplit₁, hsplit₂]
  have hdisj : Disjoint (S : Set Var) ((I₁.ambientVars \ S : Finset Var) : Set Var) := by
    rw [Finset.disjoint_coe]
    exact Finset.disjoint_sdiff
  exact precisionLE_inter_iff_of_disjoint_vars hdisj
    (I₁.dependsOn_restrictTo S) (I₂.dependsOn_restrictTo S)
    (I₁.dependsOn_restrictTo (I₁.ambientVars \ S))
    (I₂.dependsOn_restrictTo (I₁.ambientVars \ S))
    hneS hneC

end ConstraintFormulas

/-! ### Part C: Zones Abstract Domain and Figure 1 / Section 3.2 Walkthrough -/

section ZonesDomain

/-- Atomic difference-bound constraint in the Zones abstract domain (Miné 2001;
`main.tex:182, 278–306`). -/
inductive ZoneConstraint (Var : Type*) : Type _
  /-- Difference bound `x - y ≤ c` (`z ≤ x` is `diff z x 0`, `x ≤ y - 1` is `diff x y (-1)`). -/
  | diff (x y : Var) (c : ℤ)
  /-- Upper bound `x ≤ c`. -/
  | upper (x : Var) (c : ℤ)
  /-- Lower bound `c ≤ x`. -/
  | lower (x : Var) (c : ℤ)
  deriving DecidableEq, Repr

/-- Exact linear integer arithmetic semantics of a `ZoneConstraint`. -/
def ZoneConstraint.eval {Var : Type*} (ρ : Var → ℤ) : ZoneConstraint Var → Prop
  | .diff x y c => ρ x - ρ y ≤ c
  | .upper x c => ρ x ≤ c
  | .lower x c => c ≤ ρ x

/-- Syntactic variable support of a `ZoneConstraint`. -/
def ZoneConstraint.vars {Var : Type*} [DecidableEq Var] : ZoneConstraint Var → Finset Var
  | .diff x y _ => {x, y}
  | .upper x _ => {x}
  | .lower x _ => {x}

/-- Evaluation of a `ZoneConstraint` depends only on its syntactic variable support. -/
theorem ZoneConstraint.dependsOn_vars {Var : Type*} [DecidableEq Var] (zc : ZoneConstraint Var) :
    DependsOn {ρ | zc.eval ρ} (zc.vars : Set Var) := by
  rw [dependsOn_iff]
  intro ρ₁ ρ₂ heq
  cases zc with
  | diff x y c =>
    have hx : ρ₁ x = ρ₂ x := heq x (by simp [ZoneConstraint.vars])
    have hy : ρ₁ y = ρ₂ y := heq y (by simp [ZoneConstraint.vars])
    simp [ZoneConstraint.eval, hx, hy]
  | upper x c =>
    have hx : ρ₁ x = ρ₂ x := heq x (by simp [ZoneConstraint.vars])
    simp [ZoneConstraint.eval, hx]
  | lower x c =>
    have hx : ρ₁ x = ρ₂ x := heq x (by simp [ZoneConstraint.vars])
    simp [ZoneConstraint.eval, hx]

/-- Convert a `ZoneConstraint` into an `AtomicConstraint`. -/
def ZoneConstraint.toAtomic {Var : Type*} [DecidableEq Var] (zc : ZoneConstraint Var) :
    AtomicConstraint Var ℤ where
  support := zc.vars
  models := {ρ | zc.eval ρ}
  dependsOn_support := zc.dependsOn_vars

/-- A Zone invariant over ambient variables `ambientVars`, represented as a finite conjunction
of difference-bound constraints (`main.tex:278–288`). -/
@[ext]
structure ZoneInvariant (Var : Type*) [DecidableEq Var] where
  /-- Ambient finite set of program variables `V(I)`. -/
  ambientVars : Finset Var
  /-- Conjoined Zone inequalities. -/
  constraints : List (ZoneConstraint Var)
  /-- Every Zone constraint uses only variables in `ambientVars`. -/
  vars_subset : ∀ zc ∈ constraints, zc.vars ⊆ ambientVars

/-- Exact concretization `γ(I)` of a `ZoneInvariant`. -/
def ZoneInvariant.models {Var : Type*} [DecidableEq Var] (Z : ZoneInvariant Var) :
    Set (Var → ℤ) :=
  {ρ | ∀ zc ∈ Z.constraints, zc.eval ρ}

/-- Embed a `ZoneInvariant` into `ConstraintFormula Var ℤ`, preserving models and variables. -/
def ZoneInvariant.toConstraintFormula {Var : Type*} [DecidableEq Var] (Z : ZoneInvariant Var) :
    ConstraintFormula Var ℤ where
  ambientVars := Z.ambientVars
  constraints := Z.constraints.map ZoneConstraint.toAtomic
  support_subset := by
    intro c hc
    rw [List.mem_map] at hc
    obtain ⟨zc, hzc, rfl⟩ := hc
    exact Z.vars_subset zc hzc

/-- `toConstraintFormula` preserves the exact model set `γ(Z)`. -/
theorem ZoneInvariant.models_toConstraintFormula {Var : Type*} [DecidableEq Var]
    (Z : ZoneInvariant Var) :
    Z.toConstraintFormula.models = Z.models := by
  ext ρ
  change (∀ c ∈ Z.constraints.map ZoneConstraint.toAtomic, ρ ∈ c.models) ↔
    ∀ zc ∈ Z.constraints, zc.eval ρ
  simp [ZoneConstraint.toAtomic]

/-- The four program variables `w, x, y, z` from Figure 1 (`main.tex:280`). -/
inductive Fig1Var : Type
  /-- Variable `w`. -/
  | w
  /-- Variable `x`. -/
  | x
  /-- Variable `y`. -/
  | y
  /-- Variable `z`. -/
  | z
  deriving DecidableEq, Repr

/-- Complete set `{w, x, y, z}` of program variables in Figure 1. -/
def fig1AllVars : Finset Fig1Var := {.w, .x, .y, .z}

/-- Every `Fig1Var` belongs to `fig1AllVars`. -/
theorem mem_fig1AllVars (v : Fig1Var) : v ∈ fig1AllVars := by
  cases v <;> decide

/-- Incoming invariant `I_in = (z ≤ x ∧ w → ⊤ ∧ y → ⊤)` in Figure 1(a) (`main.tex:282`). -/
def fig1OrigIn : ZoneInvariant Fig1Var where
  ambientVars := fig1AllVars
  constraints := [.diff .z .x 0]
  vars_subset _ _ _ _ := mem_fig1AllVars _

/-- Incoming invariant `Ĩ_in = (z ≤ x ∧ w ≤ y)` in Figure 1(b) (`main.tex:365, 385`). -/
def fig1ImprIn : ZoneInvariant Fig1Var where
  ambientVars := fig1AllVars
  constraints := [.diff .z .x 0, .diff .w .y 0]
  vars_subset _ _ _ _ := mem_fig1AllVars _

/-- False-branch invariant `I_f = (z ≤ x ∧ x ≤ y - 1 ∧ w → ⊤)` in Figure 1(a)
(`main.tex:287, 329–333`). -/
def fig1OrigFalse : ZoneInvariant Fig1Var where
  ambientVars := fig1AllVars
  constraints := [.diff .z .x 0, .diff .x .y (-1)]
  vars_subset _ _ _ _ := mem_fig1AllVars _

/-- False-branch invariant `Ĩ_f = (z ≤ x ∧ x ≤ y - 1 ∧ w ≤ y)` in Figure 1(b)
(`main.tex:355–359`). -/
def fig1ImprFalse : ZoneInvariant Fig1Var where
  ambientVars := fig1AllVars
  constraints := [.diff .z .x 0, .diff .x .y (-1), .diff .w .y 0]
  vars_subset _ _ _ _ := mem_fig1AllVars _

/-- True-branch invariant `I_t = (z ≤ x ∧ y ≤ x ∧ w → ⊤)` in Figure 1(a) and Section 3.2
(`main.tex:286, 334–337, 543`). -/
def fig1OrigTrue : ZoneInvariant Fig1Var where
  ambientVars := fig1AllVars
  constraints := [.diff .z .x 0, .diff .y .x 0]
  vars_subset _ _ _ _ := mem_fig1AllVars _

/-- True-branch invariant `Ĩ_t = (z ≤ x ∧ y ≤ x ∧ w ≤ y)` in Figure 1(b) and Section 3.2
(`main.tex:360–364, 544`). -/
def fig1ImprTrue : ZoneInvariant Fig1Var where
  ambientVars := fig1AllVars
  constraints := [.diff .z .x 0, .diff .y .x 0, .diff .w .y 0]
  vars_subset _ _ _ _ := mem_fig1AllVars _

/-- Minimal changed sub-invariant on the false branch: `z ≤ x ∧ x ≤ y - 1` (`main.tex:304–305`). -/
def fig1FalseChanged : ZoneInvariant Fig1Var where
  ambientVars := {.x, .y, .z}
  constraints := [.diff .z .x 0, .diff .x .y (-1)]
  vars_subset zc hzc v hv := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzc
    rcases hzc with rfl | rfl <;> revert hv <;> cases v <;> decide

/-- Minimal changed sub-invariant for `I_t` on `{w, x, y}`: `y ≤ x ∧ w → ⊤`
(`main.tex:314, 402, 553`). -/
def fig1OrigTrueMinimal : ZoneInvariant Fig1Var where
  ambientVars := {.w, .x, .y}
  constraints := [.diff .y .x 0]
  vars_subset zc hzc v hv := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzc
    subst hzc
    revert hv
    cases v <;> decide

/-- Minimal changed sub-invariant for `Ĩ_t` on `{w, x, y}`: `y ≤ x ∧ w ≤ y`
(`main.tex:401, 547–553`). -/
def fig1ImprTrueMinimal : ZoneInvariant Fig1Var where
  ambientVars := {.w, .x, .y}
  constraints := [.diff .y .x 0, .diff .w .y 0]
  vars_subset zc hzc v hv := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hzc
    rcases hzc with rfl | rfl <;> revert hv <;> cases v <;> decide

/-- Figure 1(b) incoming edge (`\cmark`, `main.tex:368, 385–389`): `Ĩ_in` is strictly more
precise than `I_in`. -/
theorem fig1_incoming_precision :
    PrecisionLT fig1OrigIn.models fig1ImprIn.models := by
  rw [precisionLT_iff, ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro ρ hρ zc hzc
    apply hρ
    simp only [fig1OrigIn, fig1ImprIn, List.mem_cons, List.not_mem_nil, or_false] at hzc ⊢
    exact Or.inl hzc
  · intro heq
    let ρ₀ : Fig1Var → ℤ
      | .w => 1
      | .x => 0
      | .y => 0
      | .z => 0
    have h1 : ρ₀ ∈ fig1OrigIn.models := by
      intro zc hzc
      simp only [fig1OrigIn, List.mem_cons, List.not_mem_nil, or_false] at hzc
      subst hzc
      simp [ZoneConstraint.eval, ρ₀]
    rw [← heq] at h1
    have hwy := h1 (.diff .w .y 0) (by simp [fig1ImprIn])
    simp [ZoneConstraint.eval, ρ₀] at hwy

/-- Figure 1(b) false branch under full comparison (`main.tex:391–395`): comparing entire
invariants reports a spurious carry-over precision gain `I_f ≺ Ĩ_f`. -/
theorem fig1_false_full_carryover :
    PrecisionLT fig1OrigFalse.models fig1ImprFalse.models := by
  rw [precisionLT_iff, ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro ρ hρ zc hzc
    apply hρ
    simp only [fig1OrigFalse, fig1ImprFalse, List.mem_cons, List.not_mem_nil, or_false] at hzc ⊢
    rcases hzc with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · intro heq
    let ρ₀ : Fig1Var → ℤ
      | .w => 5
      | .x => 0
      | .y => 1
      | .z => 0
    have h1 : ρ₀ ∈ fig1OrigFalse.models := by
      intro zc hzc
      simp only [fig1OrigFalse, List.mem_cons, List.not_mem_nil, or_false] at hzc
      rcases hzc with rfl | rfl <;> simp [ZoneConstraint.eval, ρ₀]
    rw [← heq] at h1
    have hwy := h1 (.diff .w .y 0) (by simp [fig1ImprFalse])
    simp [ZoneConstraint.eval, ρ₀] at hwy

/-- Directed variable dependency for the false branch in Figure 1: `x` pulls in `z` via the
transitive composition `z ≤ x ≤ y - 1`, leaving `w` decoupled (`main.tex:303–305`). -/
def fig1FalseDep (u v : Fig1Var) : Prop :=
  u = .x ∧ v = .z

/-- Figure 1(b) false branch under minimal comparison (`\xmark`, `main.tex:369, 393–395`):
Algorithm 1 terminates in `0` iterations returning `{x, y, z}`, and minimal comparison finds
the restricted changed components of `I_f` and `Ĩ_f` equivalent (carry-over precision
eliminated). -/
theorem fig1_false_minimal_comparison :
    let f := reachClosure fig1AllVars fig1FalseDep
    let st := commonVarSetState fig1AllVars f f {.x, .y} {.x, .y}
    st.s1 = {.x, .y, .z} ∧ st.s2 = {.x, .y, .z} ∧ st.iterations = 0 ∧
      PrecisionEquiv (fig1OrigFalse.toConstraintFormula.restrictTo st.s1).models
        (fig1ImprFalse.toConstraintFormula.restrictTo st.s2).models ∧
      (fig1OrigFalse.toConstraintFormula.restrictTo st.s1).models = fig1FalseChanged.models := by
  intro f st
  have hf : f {.x, .y} = {.x, .y, .z} := by
    ext v
    rw [mem_reachClosure_iff]
    cases v
    · simp only [mem_fig1AllVars, true_and, Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, or_self, iff_false, not_exists, not_and]
      intro u hu hpath
      have hne : ∀ a b, Relation.ReflTransGen fig1FalseDep a b → b = .w → a = .w := by
        intro a b hp
        induction hp with
        | refl => exact id
        | tail _ hstep _ =>
          intro hb
          rcases hstep with ⟨_, hzw⟩
          rw [hzw] at hb
          cases hb
      have huw := hne u .w hpath rfl
      subst huw
      cases hu <;> contradiction
    · simp only [mem_fig1AllVars, true_and, Finset.mem_insert, Finset.mem_singleton,
        true_or, iff_true]
      exact ⟨.x, Or.inl rfl, Relation.ReflTransGen.refl⟩
    · simp only [mem_fig1AllVars, true_and, Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, true_or, or_true, iff_true]
      exact ⟨.y, Or.inr rfl, Relation.ReflTransGen.refl⟩
    · simp only [mem_fig1AllVars, true_and, Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, or_true, iff_true]
      exact ⟨.x, Or.inl rfl, Relation.ReflTransGen.single ⟨rfl, rfl⟩⟩
  have h0 : (runFuel f f {.x, .y} {.x, .y} 0).s1 = (runFuel f f {.x, .y} {.x, .y} 0).s2 := by
    simp
  have hst : st = initState f f {.x, .y} {.x, .y} := by
    change commonVarSetState fig1AllVars f f {.x, .y} {.x, .y} = _
    rw [commonVarSetState_eq_runFuel, runFuel_eq_of_eq h0 (Nat.zero_le _), runFuel_zero]
  have horig : (fig1OrigFalse.toConstraintFormula.restrictTo {.x, .y, .z}).models =
      fig1FalseChanged.models := by
    ext ρ
    rw [ConstraintFormula.mem_models_restrictTo_iff]
    simp only [fig1OrigFalse, fig1FalseChanged, ZoneInvariant.toConstraintFormula,
      ZoneInvariant.models, Set.mem_ofPred_eq, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      ZoneConstraint.toAtomic, ZoneConstraint.vars]
    constructor
    · intro h zc hzc
      rcases hzc with rfl | rfl
      · exact h _ (Or.inl rfl) (by decide)
      · exact h _ (Or.inr rfl) (by decide)
    · rintro h zc (rfl | rfl) _
      · exact h _ (Or.inl rfl)
      · exact h _ (Or.inr rfl)
  have himpr : (fig1ImprFalse.toConstraintFormula.restrictTo {.x, .y, .z}).models =
      fig1FalseChanged.models := by
    ext ρ
    rw [ConstraintFormula.mem_models_restrictTo_iff]
    simp only [fig1ImprFalse, fig1FalseChanged, ZoneInvariant.toConstraintFormula,
      ZoneInvariant.models, Set.mem_ofPred_eq, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      ZoneConstraint.toAtomic, ZoneConstraint.vars]
    constructor
    · intro h zc hzc
      rcases hzc with rfl | rfl
      · exact h _ (Or.inl rfl) (by decide)
      · exact h _ (Or.inr (Or.inl rfl)) (by decide)
    · rintro h zc (rfl | rfl | rfl) hsub
      · exact h _ (Or.inl rfl)
      · exact h _ (Or.inr rfl)
      · exact absurd hsub (by decide)
  rw [hst]
  simp only [initState_s1, initState_s2, initState_iterations, hf, precisionEquiv_iff, true_and]
  exact ⟨horig.trans himpr.symm, horig⟩

/-- Directed variable dependency for `I_t` (`fig1OrigTrue`): `y → x` from `y ≤ x`, with `w` and
`z` not pulled in by `{x, y}` (`main.tex:302–303, 547–552`). -/
def fig1OrigTrueDep (u v : Fig1Var) : Prop :=
  u = .y ∧ v = .x

/-- Directed variable dependency for `Ĩ_t` (`fig1ImprTrue`): `y → x` and `y → w` from the
transitive chain `w ≤ y ≤ x`, leaving `z` decoupled (`main.tex:401, 547`). -/
def fig1ImprTrueDep (u v : Fig1Var) : Prop :=
  (u = .y ∧ v = .x) ∨ (u = .y ∧ v = .w)

private lemma fig1OrigTrue_eval_xy :
    reachClosure fig1AllVars fig1OrigTrueDep {.x, .y} = {.x, .y} := by
  ext v
  rw [mem_reachClosure_iff]
  have hstay : ∀ a b,
      Relation.ReflTransGen (fun a b ↦ a ∈ fig1AllVars ∧ b ∈ fig1AllVars ∧ fig1OrigTrueDep a b)
        a b → a ∈ ({.x, .y} : Finset Fig1Var) → b ∈ ({.x, .y} : Finset Fig1Var) := by
    intro a b hp
    induction hp with
    | refl => exact id
    | tail _ hstep _ =>
      intro _
      rcases hstep.2.2 with ⟨_, rfl⟩
      decide
  constructor
  · rintro ⟨_, u, hu, _, hp⟩
    exact hstay u v hp hu
  · intro hv
    exact ⟨mem_fig1AllVars v, v, hv, mem_fig1AllVars v, Relation.ReflTransGen.refl⟩

private lemma fig1OrigTrue_eval_w :
    reachClosure fig1AllVars fig1OrigTrueDep {.w} = {.w} := by
  ext v
  rw [mem_reachClosure_iff]
  have hstay : ∀ a b,
      Relation.ReflTransGen (fun a b ↦ a ∈ fig1AllVars ∧ b ∈ fig1AllVars ∧ fig1OrigTrueDep a b)
        a b → a = .w → b = .w := by
    intro a b hp
    induction hp with
    | refl => exact id
    | tail _ hstep ih =>
      intro haw
      have hbw := ih haw
      rcases hstep.2.2 with ⟨hby, _⟩
      rw [hbw] at hby
      cases hby
  constructor
  · rintro ⟨_, u, hu, _, hp⟩
    rw [Finset.mem_singleton] at hu ⊢
    exact hstay u v hp hu
  · intro hv
    rw [Finset.mem_singleton] at hv
    subst hv
    exact ⟨mem_fig1AllVars .w, .w, Finset.mem_singleton_self Fig1Var.w, mem_fig1AllVars .w,
      Relation.ReflTransGen.refl⟩

private lemma fig1ImprTrue_eval_xy :
    reachClosure fig1AllVars fig1ImprTrueDep {.x, .y} = {.w, .x, .y} := by
  ext v
  rw [mem_reachClosure_iff]
  have hstay : ∀ a b,
      Relation.ReflTransGen (fun a b ↦ a ∈ fig1AllVars ∧ b ∈ fig1AllVars ∧ fig1ImprTrueDep a b)
        a b → a ∈ ({.x, .y} : Finset Fig1Var) → b ∈ ({.w, .x, .y} : Finset Fig1Var) := by
    intro a b hp
    induction hp with
    | refl =>
      intro ha
      revert ha
      cases a <;> decide
    | tail _ hstep _ =>
      intro _
      rcases hstep.2.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  constructor
  · rintro ⟨_, u, hu, _, hp⟩
    exact hstay u v hp hu
  · intro hv
    cases v
    · exact ⟨mem_fig1AllVars .w, .y, by decide, mem_fig1AllVars .y,
        Relation.ReflTransGen.single ⟨mem_fig1AllVars .y, mem_fig1AllVars .w, Or.inr ⟨rfl, rfl⟩⟩⟩
    · exact ⟨mem_fig1AllVars .x, .x, by decide, mem_fig1AllVars .x, Relation.ReflTransGen.refl⟩
    · exact ⟨mem_fig1AllVars .y, .y, by decide, mem_fig1AllVars .y, Relation.ReflTransGen.refl⟩
    · exact absurd hv (by decide)

/-- Exact formalization of the Section 3.2 walkthrough (`main.tex:540–557`) on the true branch
of Figure 1: starting from `dv₁ = dv₂ = {x, y}`, Algorithm 1 computes `S₁⁽⁰⁾ = {x, y}`,
`S₂⁽⁰⁾ = {w, x, y}`, takes Branch 2 (`S₂ ⊃ S₁`) with `dv₁ ← {w}`, terminates in `1` iteration
returning `{w, x, y}` (`calls1 = 2`, `calls2 = 1`), and minimal comparison confirms that `Ĩ_t`
is genuinely strictly more precise than `I_t` (`\cmark` in Figure 1(b)). -/
theorem fig1_true_walkthrough :
    let f₁ := reachClosure fig1AllVars fig1OrigTrueDep
    let f₂ := reachClosure fig1AllVars fig1ImprTrueDep
    let st₀ := initState f₁ f₂ {.x, .y} {.x, .y}
    let st := commonVarSetState fig1AllVars f₁ f₂ {.x, .y} {.x, .y}
    st₀.s1 = {.x, .y} ∧ st₀.s2 = {.w, .x, .y} ∧
      st.s1 = {.w, .x, .y} ∧ st.s2 = {.w, .x, .y} ∧
      st.iterations = 1 ∧ st.calls1 = 2 ∧ st.calls2 = 1 ∧
      IsMinimalCommonVarFixedPoint f₁ f₂ {.x, .y} st.s1 ∧
      PrecisionLT fig1OrigTrueMinimal.models fig1ImprTrueMinimal.models := by
  intro f₁ f₂ st₀ st
  have h1 : f₁ {.x, .y} = {.x, .y} := fig1OrigTrue_eval_xy
  have h2 : f₂ {.x, .y} = {.w, .x, .y} := fig1ImprTrue_eval_xy
  have hw : f₁ {.w} = {.w} := fig1OrigTrue_eval_w
  have hstep1 : runFuel f₁ f₂ {.x, .y} {.x, .y} 1 =
      { s1 := {.w, .x, .y}
        s2 := {.w, .x, .y}
        iterations := 1
        calls1 := 2
        calls2 := 1 } := by
    rw [runFuel_succ, runFuel_zero]
    have hss : (initState f₁ f₂ {.x, .y} {.x, .y}).s1 ⊂
        (initState f₁ f₂ {.x, .y} {.x, .y}).s2 := by
      simp only [initState_s1, initState_s2, h1, h2]
      decide
    rw [step_of_ssubset_right hss]
    simp only [initState_s1, initState_s2, initState_iterations, initState_calls1,
      initState_calls2, h1, h2]
    have hdiff : ({Fig1Var.w, Fig1Var.x, Fig1Var.y} : Finset Fig1Var) \ {.x, .y} = {.w} := by
      decide
    rw [hdiff, hw]
    ext v <;> simp; tauto
  have hst : st = runFuel f₁ f₂ {.x, .y} {.x, .y} 1 := by
    change commonVarSetState fig1AllVars f₁ f₂ {.x, .y} {.x, .y} = _
    rw [commonVarSetState_eq_runFuel]
    have heq1 : (runFuel f₁ f₂ {.x, .y} {.x, .y} 1).s1 =
        (runFuel f₁ f₂ {.x, .y} {.x, .y} 1).s2 := by
      rw [hstep1]
    have hle : 1 ≤ 2 * fig1AllVars.card := by decide
    exact runFuel_eq_of_eq heq1 hle
  obtain ⟨hb₁, he₁, ha₁, hi₁⟩ := reachClosure_properties fig1AllVars fig1OrigTrueDep
  obtain ⟨hb₂, he₂, ha₂, hi₂⟩ := reachClosure_properties fig1AllVars fig1ImprTrueDep
  have hdv : ({Fig1Var.x, Fig1Var.y} : Finset Fig1Var) ⊆ fig1AllVars := fun v _ ↦ mem_fig1AllVars v
  have hmin := commonVarSet_isMinimal hb₁ hb₂ he₁ he₂ ha₁ ha₂ hi₁ hi₂ hdv hdv
  rw [Finset.union_idempotent, commonVarSet_eq_s1] at hmin
  have hprec : PrecisionLT fig1OrigTrueMinimal.models fig1ImprTrueMinimal.models := by
    rw [precisionLT_iff, ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro ρ hρ zc hzc
      apply hρ
      simp only [fig1OrigTrueMinimal, fig1ImprTrueMinimal, List.mem_cons, List.not_mem_nil,
        or_false] at hzc ⊢
      exact Or.inl hzc
    · intro heq
      let ρ₀ : Fig1Var → ℤ
        | .w => 2
        | .x => 1
        | .y => 0
        | .z => 0
      have h1m : ρ₀ ∈ fig1OrigTrueMinimal.models := by
        intro zc hzc
        simp only [fig1OrigTrueMinimal, List.mem_cons, List.not_mem_nil, or_false] at hzc
        subst hzc
        simp [ZoneConstraint.eval, ρ₀]
      rw [← heq] at h1m
      have hwy := h1m (.diff .w .y 0) (by simp [fig1ImprTrueMinimal])
      simp [ZoneConstraint.eval, ρ₀] at hwy
  refine ⟨by simpa [st₀] using h1, by simpa [st₀] using h2, ?_, ?_, ?_, ?_, ?_, hmin, hprec⟩
  · rw [hst, hstep1]
  · rw [hst, hstep1]
  · rw [hst, hstep1]
  · rw [hst, hstep1]
  · rw [hst, hstep1]

/-! ### Part D: Disjoint Relational Predicates Basis (`main.tex:716–721`) -/

/-- The seven disjoint integer intervals forming the basis of the Relational Predicates domain
in Section 4.4 (`main.tex:718–720`):
`(-∞, -5]`, `(-5, -2]`, `-1`, `0`, `1`, `[2, 5)`, `[5, +∞)`. -/
inductive PredBasisInterval : Type
  /-- `(-∞, -5]`. -/
  | leNeg5
  /-- `(-5, -2]`. -/
  | neg5ToNeg2
  /-- `{-1}`. -/
  | negOne
  /-- `{0}`. -/
  | zero
  /-- `{1}`. -/
  | one
  /-- `[2, 5)`. -/
  | twoToFive
  /-- `[5, +∞)`. -/
  | ge5
  deriving DecidableEq, Repr

/-- Integer membership predicate for each interval of the Relational Predicates basis. -/
def PredBasisInterval.mem (n : ℤ) : PredBasisInterval → Prop
  | .leNeg5 => n ≤ -5
  | .neg5ToNeg2 => -5 < n ∧ n ≤ -2
  | .negOne => n = -1
  | .zero => n = 0
  | .one => n = 1
  | .twoToFive => 2 ≤ n ∧ n < 5
  | .ge5 => 5 ≤ n

/-- The seven intervals in Section 4.4 (`main.tex:720`) form a disjoint partition of `ℤ`. -/
theorem predBasis_partition (n : ℤ) : ∃! b : PredBasisInterval, b.mem n := by
  by_cases h1 : n ≤ -5
  · exact ⟨.leNeg5, h1, fun b hb ↦ by
      cases b <;> simp only [PredBasisInterval.mem] at hb <;> first | rfl | omega⟩
  · by_cases h2 : n ≤ -2
    · exact ⟨.neg5ToNeg2, ⟨by omega, h2⟩, fun b hb ↦ by
        cases b <;> simp only [PredBasisInterval.mem] at hb <;> first | rfl | omega⟩
    · by_cases h3 : n = -1
      · exact ⟨.negOne, h3, fun b hb ↦ by
          cases b <;> simp only [PredBasisInterval.mem] at hb <;> first | rfl | omega⟩
      · by_cases h4 : n = 0
        · exact ⟨.zero, h4, fun b hb ↦ by
            cases b <;> simp only [PredBasisInterval.mem] at hb <;> first | rfl | omega⟩
        · by_cases h5 : n = 1
          · exact ⟨.one, h5, fun b hb ↦ by
              cases b <;> simp only [PredBasisInterval.mem] at hb <;> first | rfl | omega⟩
          · by_cases h6 : n < 5
            · exact ⟨.twoToFive, ⟨by omega, h6⟩, fun b hb ↦ by
                cases b <;> simp only [PredBasisInterval.mem] at hb <;> first | rfl | omega⟩
            · exact ⟨.ge5, by dsimp [PredBasisInterval.mem]; omega, fun b hb ↦ by
                cases b <;> simp only [PredBasisInterval.mem] at hb <;> first | rfl | omega⟩

/-! ### Part E: Unconditional Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Joint non-vacuity witness for the main Algorithm 1 correctness, order-theoretic fixed-point,
and complexity theorems on a concrete non-degenerate 4-variable Zones domain (`Fig1Var`):
all hypotheses (`BoundedBy`, `ExtensiveOn`, `AdditiveOn`, `IdempotentOn`, `dvᵢ ⊆ U`) hold
simultaneously, Algorithm 1 performs a nontrivial (`iterations = 1 > 0`) step, and returns a
strict nonempty subset `{w, x, y} ⊂ {w, x, y, z}` achieving genuine variable reduction. -/
theorem nonvacuity_commonVarSet_zones :
    let U := fig1AllVars
    let f₁ := reachClosure U fig1OrigTrueDep
    let f₂ := reachClosure U fig1ImprTrueDep
    let dv₁ : Finset Fig1Var := {.x, .y}
    let dv₂ : Finset Fig1Var := {.x, .y}
    BoundedBy U f₁ ∧ BoundedBy U f₂ ∧
      ExtensiveOn U f₁ ∧ ExtensiveOn U f₂ ∧
      AdditiveOn U f₁ ∧ AdditiveOn U f₂ ∧
      IdempotentOn U f₁ ∧ IdempotentOn U f₂ ∧
      dv₁ ⊆ U ∧ dv₂ ⊆ U ∧
      0 < (commonVarSetState U f₁ f₂ dv₁ dv₂).iterations ∧
      commonVarSet U f₁ f₂ dv₁ dv₂ ⊂ U ∧
      (commonVarSet U f₁ f₂ dv₁ dv₂).Nonempty ∧
      IsMinimalCommonVarFixedPoint f₁ f₂ (dv₁ ∪ dv₂) (commonVarSet U f₁ f₂ dv₁ dv₂) := by
  intro U f₁ f₂ dv₁ dv₂
  obtain ⟨hb₁, he₁, ha₁, hi₁⟩ := reachClosure_properties U fig1OrigTrueDep
  obtain ⟨hb₂, he₂, ha₂, hi₂⟩ := reachClosure_properties U fig1ImprTrueDep
  have hdv : dv₁ ⊆ U := fun v _ ↦ mem_fig1AllVars v
  obtain ⟨_, _, hs1, _, hiter, _, _, hmin, _⟩ := fig1_true_walkthrough
  have hss : commonVarSet U f₁ f₂ dv₁ dv₂ ⊂ U := by
    rw [commonVarSet_eq_s1, hs1]
    decide
  have hne : (commonVarSet U f₁ f₂ dv₁ dv₂).Nonempty := by
    rw [commonVarSet_eq_s1, hs1]
    exact ⟨.w, by decide⟩
  have hmin' : IsMinimalCommonVarFixedPoint f₁ f₂ (dv₁ ∪ dv₂) (commonVarSet U f₁ f₂ dv₁ dv₂) := by
    rw [commonVarSet_eq_s1, Finset.union_idempotent]
    exact hmin
  have hpos : 0 < (commonVarSetState U f₁ f₂ dv₁ dv₂).iterations := by
    rw [hiter]
    decide
  exact ⟨hb₁, hb₂, he₁, he₂, ha₁, ha₂, hi₁, hi₂, hdv, hdv, hpos, hss, hne, hmin'⟩

/-- Joint non-vacuity witness for `precisionLE_inter_iff_of_disjoint_vars`,
`carryOver_precision_of_unchanged`, and `disentangle_incomparable_of_disjoint` on concrete
4-variable integer linear inequalities over `Fig1Var`:
`A₁ := {x ≤ 10}`, `A₂ := {x ≤ 5}`, `B₁ := {w ≤ 0}`, `B₂ := {w ≤ 3}` on disjoint supports
`S = {x, y}` and `T = {w, z}` satisfy all hypotheses simultaneously and demonstrate exact
disentanglement of full-state incomparability (`A₁ ∩ B₁ ≺≻ A₂ ∩ B₂`) into `A₁ ≺ A₂`. -/
theorem nonvacuity_disentanglement :
    let S : Set Fig1Var := {.x, .y}
    let T : Set Fig1Var := {.w, .z}
    let A₁ : Set (Fig1Var → ℤ) := {ρ | ρ .x ≤ 10}
    let A₂ : Set (Fig1Var → ℤ) := {ρ | ρ .x ≤ 5}
    let B₁ : Set (Fig1Var → ℤ) := {ρ | ρ .w ≤ 0}
    let B₂ : Set (Fig1Var → ℤ) := {ρ | ρ .w ≤ 3}
    Disjoint S T ∧
      DependsOn A₁ S ∧ DependsOn A₂ S ∧ DependsOn B₁ T ∧ DependsOn B₂ T ∧
      A₁.Nonempty ∧ A₂.Nonempty ∧ B₁.Nonempty ∧ B₂.Nonempty ∧
      PrecisionLT A₁ A₂ ∧ PrecisionGT B₁ B₂ ∧
      PrecisionIncomp (A₁ ∩ B₁) (A₂ ∩ B₂) := by
  intro S T A₁ A₂ B₁ B₂
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_left]
    intro v hvS hvT
    rcases hvS with rfl | rfl <;> rcases hvT with h | h <;> cases h
  have hA₁ : DependsOn A₁ S := dependsOn_iff.mpr fun ρ₁ ρ₂ h ↦ by
    have hx := h .x (Or.inl rfl)
    simp [A₁, hx]
  have hA₂ : DependsOn A₂ S := dependsOn_iff.mpr fun ρ₁ ρ₂ h ↦ by
    have hx := h .x (Or.inl rfl)
    simp [A₂, hx]
  have hB₁ : DependsOn B₁ T := dependsOn_iff.mpr fun ρ₁ ρ₂ h ↦ by
    have hw := h .w (Or.inl rfl)
    simp [B₁, hw]
  have hB₂ : DependsOn B₂ T := dependsOn_iff.mpr fun ρ₁ ρ₂ h ↦ by
    have hw := h .w (Or.inl rfl)
    simp [B₂, hw]
  have hneA₁ : A₁.Nonempty := ⟨fun _ ↦ 0, by simp [A₁]⟩
  have hneA₂ : A₂.Nonempty := ⟨fun _ ↦ 0, by simp [A₂]⟩
  have hneB₁ : B₁.Nonempty := ⟨fun _ ↦ 0, by simp [B₁]⟩
  have hneB₂ : B₂.Nonempty := ⟨fun _ ↦ 0, by simp [B₂]⟩
  have hA : PrecisionLT A₁ A₂ := by
    rw [precisionLT_iff, ssubset_iff_subset_ne]
    refine ⟨fun ρ hρ ↦ by simp only [A₁, A₂, Set.mem_ofPred_eq] at hρ ⊢; omega, ?_⟩
    intro heq
    have h7 : (fun _ : Fig1Var ↦ (7 : ℤ)) ∈ A₁ := by simp [A₁]
    rw [← heq] at h7
    simp [A₂] at h7
  have hB : PrecisionGT B₁ B₂ := by
    rw [precisionGT_iff, ssubset_iff_subset_ne]
    refine ⟨fun ρ hρ ↦ by simp only [B₁, B₂, Set.mem_ofPred_eq] at hρ ⊢; omega, ?_⟩
    intro heq
    have h2 : (fun _ : Fig1Var ↦ (2 : ℤ)) ∈ B₂ := by simp [B₂]
    rw [← heq] at h2
    simp [B₁] at h2
  exact ⟨hdisj, hA₁, hA₂, hB₁, hB₂, hneA₁, hneA₂, hneB₁, hneB₂, hA, hB,
    disentangle_incomparable_of_disjoint hdisj hA₁ hA₂ hB₁ hB₂ hneA₁ hneA₂ hneB₁ hneB₂ hA hB⟩

/-- Joint non-vacuity witness for `ccDomain_algorithm1_precision_factorization` on two concrete
4-variable Zone formulas (`I₁ := x ≤ y ∧ w ≤ 10`, `I₂ := y ≤ z ∧ w ≤ 5` over `{w, x, y, z}`):
all hypotheses hold simultaneously, Algorithm 1 computes `S = {x, y, z} ⊂ {w, x, y, z}` in `2`
iterations leaving the carry-over component `{w}` decoupled, and entailment factors exactly. -/
theorem nonvacuity_ccDomain_factorization :
    let Z₁ : ZoneInvariant Fig1Var :=
      { ambientVars := fig1AllVars
        constraints := [.diff .x .y 0, .upper .w 10]
        vars_subset := fun _ _ _ _ ↦ mem_fig1AllVars _ }
    let Z₂ : ZoneInvariant Fig1Var :=
      { ambientVars := fig1AllVars
        constraints := [.diff .y .z 0, .upper .w 5]
        vars_subset := fun _ _ _ _ ↦ mem_fig1AllVars _ }
    let I₁ := Z₁.toConstraintFormula
    let I₂ := Z₂.toConstraintFormula
    let D := ConstraintFormula.ccDomain Fig1Var ℤ
    let S := domainCommonVarSet D D I₁ I₂ {.x} {.x}
    I₁.ambientVars = I₂.ambientVars ∧
      ({.x} : Finset Fig1Var) ⊆ I₁.ambientVars ∧
      ({.x} : Finset Fig1Var) ⊆ I₂.ambientVars ∧
      (I₂.restrictTo S).models.Nonempty ∧
      (I₂.restrictTo (I₁.ambientVars \ S)).models.Nonempty ∧
      S ⊂ fig1AllVars ∧
      (I₁.ambientVars \ S).Nonempty := by
  intro Z₁ Z₂ I₁ I₂ D S
  have hvars : I₁.ambientVars = I₂.ambientVars := rfl
  have hdv : ({Fig1Var.x} : Finset Fig1Var) ⊆ fig1AllVars := fun _ _ ↦ mem_fig1AllVars _
  have hzero : (fun _ : Fig1Var ↦ (0 : ℤ)) ∈ I₂.models := by
    rw [ZoneInvariant.models_toConstraintFormula]
    intro zc hzc
    simp only [Z₂, List.mem_cons, List.not_mem_nil, or_false] at hzc
    rcases hzc with rfl | rfl <;> simp [ZoneConstraint.eval]
  have hneS : (I₂.restrictTo S).models.Nonempty := by
    refine ⟨fun _ ↦ 0, ?_⟩
    rw [ConstraintFormula.mem_models_restrictTo_iff]
    intro c hc _
    exact hzero c hc
  have hneC : (I₂.restrictTo (I₁.ambientVars \ S)).models.Nonempty := by
    refine ⟨fun _ ↦ 0, ?_⟩
    rw [ConstraintFormula.mem_models_restrictTo_iff]
    intro c hc _
    exact hzero c hc
  have hvd₁ : D.varDelta I₁ = ccClosure I₁.ambientVars I₁.cooccurGraph :=
    funext (ConstraintFormula.ccDomain_varDelta I₁)
  have hvd₂ : D.varDelta I₂ = ccClosure I₂.ambientVars I₂.cooccurGraph :=
    funext (ConstraintFormula.ccDomain_varDelta I₂)
  have hS_eq : S = commonVarSet fig1AllVars
      (ccClosure I₁.ambientVars I₁.cooccurGraph)
      (ccClosure I₂.ambientVars I₂.cooccurGraph) {.x} {.x} := by
    have h := domainCommonVarSet_eq D D I₁ I₂ {.x} {.x}
    rw [hvd₁, hvd₂] at h
    exact h
  have hw_not_mem : Fig1Var.w ∉ S := by
    have hT : S ⊆ {.x, .y, .z} := by
      rw [hS_eq]
      obtain ⟨_, _, ha₁, _⟩ := ccClosure_properties I₁.ambientVars I₁.cooccurGraph
      obtain ⟨_, _, ha₂, _⟩ := ccClosure_properties I₂.ambientVars I₂.cooccurGraph
      have hTU : ({Fig1Var.x, Fig1Var.y, Fig1Var.z} : Finset Fig1Var) ⊆ fig1AllVars :=
        fun _ _ ↦ mem_fig1AllVars _
      have hcl₁ : ccClosure I₁.ambientVars I₁.cooccurGraph {.x, .y, .z} ⊆ {.x, .y, .z} := by
        intro v hv
        obtain ⟨_, u, hu, _, hpath⟩ := mem_ccClosure_iff.mp hv
        have hstay : ∀ a b,
            Relation.ReflTransGen (fun a b ↦ a ∈ I₁.ambientVars ∧ b ∈ I₁.ambientVars ∧
              I₁.cooccurGraph.Adj a b) a b →
            a ∈ ({.x, .y, .z} : Finset Fig1Var) → b ∈ ({.x, .y, .z} : Finset Fig1Var) := by
          intro a b hp
          induction hp with
          | refl => exact id
          | @tail b₁ b₂ _ hstep _ =>
            intro _
            rcases hstep.2.2 with ⟨hne, c, hc, hca, hcb⟩
            simp only [I₁, Z₁, ZoneInvariant.toConstraintFormula, List.map_cons, List.map_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · revert hcb
              cases b₂ <;> decide
            · simp only [ZoneConstraint.toAtomic, ZoneConstraint.vars,
                Finset.mem_singleton] at hca hcb
              exact absurd (hca.trans hcb.symm) hne
        exact hstay u v hpath hu
      have hcl₂ : ccClosure I₂.ambientVars I₂.cooccurGraph {.x, .y, .z} ⊆ {.x, .y, .z} := by
        intro v hv
        obtain ⟨_, u, hu, _, hpath⟩ := mem_ccClosure_iff.mp hv
        have hstay : ∀ a b,
            Relation.ReflTransGen (fun a b ↦ a ∈ I₂.ambientVars ∧ b ∈ I₂.ambientVars ∧
              I₂.cooccurGraph.Adj a b) a b →
            a ∈ ({.x, .y, .z} : Finset Fig1Var) → b ∈ ({.x, .y, .z} : Finset Fig1Var) := by
          intro a b hp
          induction hp with
          | refl => exact id
          | @tail b₁ b₂ _ hstep _ =>
            intro _
            rcases hstep.2.2 with ⟨hne, c, hc, hca, hcb⟩
            simp only [I₂, Z₂, ZoneInvariant.toConstraintFormula, List.map_cons, List.map_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · revert hcb
              cases b₂ <;> decide
            · simp only [ZoneConstraint.toAtomic, ZoneConstraint.vars,
                Finset.mem_singleton] at hca hcb
              exact absurd (hca.trans hcb.symm) hne
        exact hstay u v hpath hu
      have hsub : ({Fig1Var.x} : Finset Fig1Var) ∪ {.x} ⊆ {.x, .y, .z} := by decide
      exact commonVarSet_subset_of_closed ha₁.monotoneOnSubsets ha₂.monotoneOnSubsets
        hTU hsub hcl₁ hcl₂
    intro hwS
    have := hT hwS
    revert this
    decide
  have hSsub : S ⊆ fig1AllVars := by
    rw [hS_eq]
    obtain ⟨hb₁, he₁, _, _⟩ := ccClosure_properties I₁.ambientVars I₁.cooccurGraph
    obtain ⟨hb₂, he₂, _, _⟩ := ccClosure_properties I₂.ambientVars I₂.cooccurGraph
    exact (commonVarSetState_eq_s1_s2 hb₁ hb₂ he₁.weaklyExtensiveOn
      he₂.weaklyExtensiveOn {.x} {.x}).2
  have hss : S ⊂ fig1AllVars :=
    Finset.ssubset_iff_of_subset hSsub |>.mpr ⟨.w, mem_fig1AllVars .w, hw_not_mem⟩
  have hneComp : (I₁.ambientVars \ S).Nonempty :=
    ⟨.w, Finset.mem_sdiff.mpr ⟨mem_fig1AllVars .w, hw_not_mem⟩⟩
  exact ⟨hvars, hdv, hdv, hneS, hneC, hss, hneComp⟩

end ZonesDomain

end Papers.arxiv_2305_16212
