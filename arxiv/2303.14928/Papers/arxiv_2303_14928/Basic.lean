module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugene Goldberg, "Verification Of Partial
   Quantifier Elimination", arXiv:2303.14928, https://arxiv.org/abs/2303.14928. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Logics.Propositional.ClauseSet.Basic
public import CslibFrontier.Logics.Propositional.QBF
public import CslibFrontier.Logics.Propositional.Resolution.Proof

/-!
# Basic Definitions for Partial Quantifier Elimination

Formalization of Section 2 (`sec:basic`, Definitions 1–9) of Eugene Goldberg,
*"Verification Of Partial Quantifier Elimination"* (`arXiv:2303.14928`).

We reuse the canonical `CslibFrontier` propositional carriers:
* `Cslib.Logic.PL.Literal V` (`Std.Sat.Literal V`) for Boolean literals,
* `Cslib.Logic.PL.ClauseSet V` (`Finset (Finset (Literal V))`) for CNF formulas viewed as finite
  sets of clauses,
* `Cslib.BitString.PartialAssignment V` (`V → Option Bool`) for partial assignments and the
  extension order (`PartialAssignment.Extends`),
* `Cslib.Logic.PL.QBF V` for quantified Boolean formulas, bridged to our existentially quantified
  CNF formulas (`PEFormula.toQBF`).

## Main definitions

* `Papers.arxiv_2303_14928.clauseVars`, `Papers.arxiv_2303_14928.formulaVars`: sets of
  variables occurring in a clause or CNF formula (Definition 2, `def:vars`).
* `Papers.arxiv_2303_14928.IsAssignmentOn`, `Papers.arxiv_2303_14928.IsFullAssignmentOn`,
  `Papers.arxiv_2303_14928.restrictAssignment`: partial and full assignments on a variable set
  (Definition 3).
* `Papers.arxiv_2303_14928.LiteralSat`, `Papers.arxiv_2303_14928.LiteralFalsified`,
  `Papers.arxiv_2303_14928.ClauseSat`, `Papers.arxiv_2303_14928.ClauseFalsified`,
  `Papers.arxiv_2303_14928.FormulaSat`, `Papers.arxiv_2303_14928.FormulaFalsified`:
  satisfaction and falsification by partial assignments (Definition 4).
* `Papers.arxiv_2303_14928.clauseCofactor`, `Papers.arxiv_2303_14928.formulaCofactor`:
  cofactors of clauses and CNF formulas (Definition 5, `def:cofactor`).
* `Papers.arxiv_2303_14928.IsQuantifiedClause`: clauses mentioning at least one quantified
  variable (Definition 6, `def:Xcls`).
* `Papers.arxiv_2303_14928.PEFormula`, `Papers.arxiv_2303_14928.PEFormula.Equiv`:
  formulas with existential quantifiers and their equivalence via full-assignment cofactors
  (Definition 7, `def:formula-equiv`).
* `Papers.arxiv_2303_14928.IsRedundant`, `Papers.arxiv_2303_14928.IsRedundantWith`:
  redundancy of a clause subset in an existentially quantified formula (Definition 8,
  `def:red_cls`).
* `Papers.arxiv_2303_14928.IsPQESolution`, `Papers.arxiv_2303_14928.IsQESolution`:
  solutions to Partial Quantifier Elimination and Quantifier Elimination (Definition 9,
  `def:pqe_prob`).

## Main results

* `Papers.arxiv_2303_14928.sat_formulaCofactor_iff`: cofactoring a CNF by `q` corresponds
  semantically to filling assignments with `q`.
* `Papers.arxiv_2303_14928.toClauseSet_restrictBy_eq_formulaCofactor`: exact agreement between
  `formulaCofactor` and `Cslib.Logic.PL.CNF.restrictBy`.
* `Papers.arxiv_2303_14928.PEFormula.equiv_iff_eval`: equivalence via cofactors on all full
  assignments to free variables coincides with pointwise semantic equivalence.
* `Papers.arxiv_2303_14928.PEFormula.eval_toQBF_eq_true_iff`: semantic agreement with
  `Cslib.Logic.PL.QBF`.
-/

public section

namespace Papers.arxiv_2303_14928

open Cslib.Logic.PL Cslib.BitString

variable {V : Type*}

/-! ### CNF formulas, clauses, and basic semantics (Definition 1) -/

/-- A clause represented as a finite set of Boolean literals (Definition 1, `def:cnf`). -/
public abbrev SetClause (V : Type*) : Type _ := Finset (Literal V)

/-- A CNF formula viewed as a finite set of clauses (Definition 1, `def:cnf`). -/
public abbrev Formula (V : Type*) : Type _ := ClauseSet V

/-- A CNF formula is satisfiable if some total Boolean assignment satisfies every clause. -/
def Satisfiable (F : Formula V) : Prop :=
  ∃ σ : V → Bool, F.Sat σ

/-- Semantic implication `F ⇒ H` between quantifier-free CNF formulas: every total assignment
satisfying `F` also satisfies `H`. -/
def Implies (F H : Formula V) : Prop :=
  ∀ σ : V → Bool, F.Sat σ → H.Sat σ

/-- Semantic evaluation of an existentially quantified CNF formula `∃ X [F]` under a total
assignment `σ`: some assignment agreeing with `σ` outside `X` satisfies `F`. -/
def ExSat (X : Finset V) (F : Formula V) (σ : V → Bool) : Prop :=
  ∃ τ : V → Bool, (∀ v, v ∉ X → τ v = σ v) ∧ F.Sat τ

/-- Semantic characterization of `Satisfiable`. -/
theorem satisfiable_iff {F : Formula V} :
    Satisfiable F ↔ ∃ σ : V → Bool, F.Sat σ :=
  Iff.rfl

/-- Semantic characterization of `Implies`. -/
theorem implies_iff {F H : Formula V} :
    Implies F H ↔ ∀ σ : V → Bool, F.Sat σ → H.Sat σ :=
  Iff.rfl

/-- Apply `Implies F H` to an assignment satisfying `F`. -/
theorem Implies.apply {F H : Formula V} (h : Implies F H) {σ : V → Bool} (hF : F.Sat σ) :
    H.Sat σ :=
  h σ hF

/-- Semantic characterization of `ExSat`. -/
theorem exSat_iff {X : Finset V} {F : Formula V} {σ : V → Bool} :
    ExSat X F σ ↔ ∃ τ : V → Bool, (∀ v, v ∉ X → τ v = σ v) ∧ F.Sat τ :=
  Iff.rfl

/-- Monotonicity of `ClauseSet.Sat`: a sub-formula is satisfied whenever the full formula is. -/
theorem sat_of_subset {G F : Formula V} (hGF : G ⊆ F) {σ : V → Bool} (hF : F.Sat σ) :
    G.Sat σ :=
  fun C hC ↦ hF C (hGF hC)

/-- The empty formula is satisfied by every assignment. -/
@[simp]
theorem sat_empty (σ : V → Bool) : (∅ : Formula V).Sat σ :=
  fun _ hC ↦ absurd hC (Finset.notMem_empty _)

/-- A formula containing the empty clause is unsatisfiable. -/
theorem not_sat_of_empty_mem {F : Formula V} (h : ∅ ∈ F) (σ : V → Bool) : ¬ F.Sat σ := by
  intro hsat
  obtain ⟨l, hl, -⟩ := hsat ∅ h
  exact Finset.notMem_empty l hl

/-- Satisfiability of a clause set agrees with satisfiability of its `Cslib.Logic.PL.CNF` form. -/
theorem satisfiable_iff_toCNF (F : Formula V) :
    Satisfiable F ↔ F.toCNF.Satisfiable :=
  exists_congr fun σ ↦ (ClauseSet.eval_toCNF_eq_true_iff F σ).symm

/-- `Implies` is reflexive. -/
theorem implies_refl (F : Formula V) : Implies F F :=
  fun _ h ↦ h

/-- `Implies` is transitive. -/
theorem implies_trans {F G H : Formula V} (hFG : Implies F G) (hGH : Implies G H) :
    Implies F H :=
  fun σ hF ↦ hGH σ (hFG σ hF)

/-- A formula implies every subset of its clauses. -/
theorem implies_of_subset {F G : Formula V} (hGF : G ⊆ F) : Implies F G :=
  fun _ hF ↦ sat_of_subset hGF hF

/-- `ExSat` is monotone in dropping clauses. -/
theorem exSat_of_subset {X : Finset V} {G F : Formula V} (hGF : G ⊆ F) {σ : V → Bool}
    (hF : ExSat X F σ) : ExSat X G σ := by
  obtain ⟨τ, hτ, hsat⟩ := hF
  exact ⟨τ, hτ, sat_of_subset hGF hsat⟩

/-- Any total assignment satisfying `F` also satisfies `∃ X [F]`. -/
theorem exSat_of_sat {X : Finset V} {F : Formula V} {σ : V → Bool} (hF : F.Sat σ) :
    ExSat X F σ :=
  ⟨σ, fun _ _ ↦ rfl, hF⟩

/-! ### Variable sets and congruence (Definition 2) -/

section Vars

variable [DecidableEq V]

/-- The finite set of variables occurring in a clause (Definition 2, `def:vars`). -/
@[expose]
def clauseVars (C : SetClause V) : Finset V :=
  C.image Prod.fst

/-- The finite set of variables occurring in a CNF formula (Definition 2, `def:vars`). -/
@[expose]
def formulaVars (F : Formula V) : Finset V :=
  F.biUnion clauseVars

/-- A variable occurs in `clauseVars C` iff some literal of `C` mentions it. -/
theorem mem_clauseVars {C : SetClause V} {v : V} :
    v ∈ clauseVars C ↔ ∃ b : Bool, (v, b) ∈ C := by
  simp only [clauseVars, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨_, b, hmem, rfl⟩
    exact ⟨b, hmem⟩
  · rintro ⟨b, hmem⟩
    exact ⟨v, b, hmem, rfl⟩

/-- A variable occurs in `formulaVars F` iff it occurs in some clause of `F`. -/
theorem mem_formulaVars {F : Formula V} {v : V} :
    v ∈ formulaVars F ↔ ∃ C ∈ F, ∃ b : Bool, (v, b) ∈ C := by
  simp only [formulaVars, Finset.mem_biUnion, mem_clauseVars]

/-- Every literal of a clause in `F` has its variable in `formulaVars F`. -/
theorem fst_mem_formulaVars {F : Formula V} {C : SetClause V} (hC : C ∈ F)
    {l : Literal V} (hl : l ∈ C) : l.1 ∈ formulaVars F :=
  mem_formulaVars.2 ⟨C, hC, l.2, hl⟩

/-- The empty formula has no variables. -/
@[simp]
theorem formulaVars_empty : formulaVars (∅ : Formula V) = ∅ := by
  simp [formulaVars]

/-- The variables of a union of CNF formulas are the union of their variable sets. -/
@[simp]
theorem formulaVars_union (F H : Formula V) :
    formulaVars (F ∪ H) = formulaVars F ∪ formulaVars H := by
  ext v
  simp only [mem_formulaVars, Finset.mem_union]
  constructor
  · rintro ⟨C, hCF | hCH, b, hb⟩
    · exact Or.inl ⟨C, hCF, b, hb⟩
    · exact Or.inr ⟨C, hCH, b, hb⟩
  · rintro (⟨C, hCF, b, hb⟩ | ⟨C, hCH, b, hb⟩)
    · exact ⟨C, Or.inl hCF, b, hb⟩
    · exact ⟨C, Or.inr hCH, b, hb⟩

/-- The variables of `insert C F` are `clauseVars C ∪ formulaVars F`. -/
@[simp]
theorem formulaVars_insert (C : SetClause V) (F : Formula V) :
    formulaVars (insert C F) = clauseVars C ∪ formulaVars F := by
  simp [formulaVars, Finset.biUnion_insert]

/-- The variables of a singleton formula `{C}` are `clauseVars C`. -/
@[simp]
theorem formulaVars_singleton (C : SetClause V) :
    formulaVars ({C} : Formula V) = clauseVars C := by
  simp [formulaVars]

/-- Subset monotonicity of `formulaVars`. -/
theorem formulaVars_subset_of_subset {G F : Formula V} (hGF : G ⊆ F) :
    formulaVars G ⊆ formulaVars F :=
  Finset.biUnion_subset_biUnion_of_subset_left clauseVars hGF

/-- Removing clauses can only shrink the set of variables. -/
theorem formulaVars_sdiff_subset (F G : Formula V) :
    formulaVars (F \ G) ⊆ formulaVars F :=
  formulaVars_subset_of_subset Finset.sdiff_subset

/-- Satisfaction of a CNF formula depends only on the values of its variables. -/
theorem sat_congr {F : Formula V} {σ τ : V → Bool}
    (h : ∀ v ∈ formulaVars F, σ v = τ v) : F.Sat σ ↔ F.Sat τ := by
  refine forall₂_congr fun C hC ↦ exists_congr fun l ↦ and_congr_right fun hl ↦ ?_
  rw [h l.1 (fst_mem_formulaVars hC hl)]

/-- Satisfaction of `∃ X [F]` depends only on the values of the free variables `formulaVars F \ X`.
-/
theorem exSat_congr {X : Finset V} {F : Formula V} {σ₁ σ₂ : V → Bool}
    (h : ∀ v ∈ formulaVars F \ X, σ₁ v = σ₂ v) : ExSat X F σ₁ ↔ ExSat X F σ₂ := by
  have forward : ∀ {a b : V → Bool}, (∀ v ∈ formulaVars F \ X, a v = b v) →
      ExSat X F a → ExSat X F b := by
    intro a b hab ⟨τ, hτ, hF⟩
    refine ⟨fun v ↦ if v ∈ X then τ v else b v, fun v hv ↦ by simp [hv], ?_⟩
    refine (sat_congr fun v hv ↦ ?_).1 hF
    by_cases hvX : v ∈ X
    · simp [hvX]
    · simp only [hvX, ↓reduceIte]
      rw [hτ v hvX, hab v (Finset.mem_sdiff.2 ⟨hv, hvX⟩)]
  exact ⟨forward h, forward fun v hv ↦ (h v hv).symm⟩

/-- Satisfaction of a union of CNF formulas is the conjunction of satisfactions. -/
theorem sat_union_iff (F H : Formula V) (σ : V → Bool) :
    (F ∪ H).Sat σ ↔ F.Sat σ ∧ H.Sat σ := by
  constructor
  · intro h
    exact ⟨sat_of_subset Finset.subset_union_left h, sat_of_subset Finset.subset_union_right h⟩
  · rintro ⟨hF, hH⟩ C hC
    rcases Finset.mem_union.1 hC with hCF | hCH
    · exact hF C hCF
    · exact hH C hCH

/-- Satisfaction of `insert C F` is satisfaction of `C` and of `F`. -/
theorem sat_insert_iff (C : SetClause V) (F : Formula V) (σ : V → Bool) :
    (insert C F).Sat σ ↔ (∃ l ∈ C, σ l.1 = l.2) ∧ F.Sat σ := by
  simp only [ClauseSet.Sat, Finset.mem_insert, forall_eq_or_imp]

/-- When `H` mentions no variables of `X`, `H ∧ ∃ X [F]` is equivalent to `∃ X [F ∧ H]`. -/
theorem and_exSat_iff_exSat_union {X : Finset V} {F H : Formula V}
    (hH : Disjoint (formulaVars H) X) (σ : V → Bool) :
    (H.Sat σ ∧ ExSat X F σ) ↔ ExSat X (F ∪ H) σ := by
  constructor
  · rintro ⟨hHsat, τ, hτ, hFsat⟩
    refine ⟨τ, hτ, (sat_union_iff F H τ).2 ⟨hFsat, ?_⟩⟩
    refine (sat_congr fun v hv ↦ ?_).1 hHsat
    exact (hτ v (Finset.disjoint_left.1 hH hv)).symm
  · rintro ⟨τ, hτ, hFH⟩
    obtain ⟨hFsat, hHsat⟩ := (sat_union_iff F H τ).1 hFH
    refine ⟨?_, τ, hτ, hFsat⟩
    refine (sat_congr fun v hv ↦ ?_).1 hHsat
    exact hτ v (Finset.disjoint_left.1 hH hv)

end Vars

/-! ### Assignments on variable sets (Definition 3) -/

/-- A partial assignment `q` is an assignment to `S` if every variable assigned by `q` lies in `S`
(Definition 3). -/
def IsAssignmentOn (S : Finset V) (q : PartialAssignment V) : Prop :=
  ∀ v : V, (q v).isSome → v ∈ S

/-- A partial assignment `q` is a full assignment to `S` if its assigned variables are exactly `S`
(Definition 3). -/
def IsFullAssignmentOn (S : Finset V) (q : PartialAssignment V) : Prop :=
  ∀ v : V, (q v).isSome ↔ v ∈ S

/-- The finite set of variables in `S` assigned by `q` (corresponding to `Vars(q)` in
Definition 3). -/
@[expose]
def assignedVars (S : Finset V) (q : PartialAssignment V) : Finset V :=
  S.filter fun v ↦ (q v).isSome

/-- Every full assignment on `S` is an assignment on `S`. -/
theorem IsFullAssignmentOn.isAssignmentOn {S : Finset V} {q : PartialAssignment V}
    (hq : IsFullAssignmentOn S q) : IsAssignmentOn S q :=
  fun v hv ↦ (hq v).1 hv

/-- Semantic characterization of `IsAssignmentOn`. -/
theorem isAssignmentOn_iff {S : Finset V} {q : PartialAssignment V} :
    IsAssignmentOn S q ↔ ∀ v : V, (q v).isSome → v ∈ S :=
  Iff.rfl

/-- Every variable assigned by an assignment on `S` belongs to `S`. -/
theorem IsAssignmentOn.mem_of_isSome {S : Finset V} {q : PartialAssignment V}
    (hq : IsAssignmentOn S q) {v : V} (hv : (q v).isSome) : v ∈ S :=
  hq v hv

/-- Semantic characterization of `IsFullAssignmentOn`. -/
theorem isFullAssignmentOn_iff {S : Finset V} {q : PartialAssignment V} :
    IsFullAssignmentOn S q ↔ ∀ v : V, (q v).isSome ↔ v ∈ S :=
  Iff.rfl

/-- A full assignment on `S` assigns every variable in `S`. -/
theorem IsFullAssignmentOn.isSome_of_mem {S : Finset V} {q : PartialAssignment V}
    (hq : IsFullAssignmentOn S q) {v : V} (hv : v ∈ S) : (q v).isSome :=
  (hq v).2 hv

/-- Every variable assigned by a full assignment on `S` belongs to `S`. -/
theorem IsFullAssignmentOn.mem_of_isSome {S : Finset V} {q : PartialAssignment V}
    (hq : IsFullAssignmentOn S q) {v : V} (hv : (q v).isSome) : v ∈ S :=
  (hq v).1 hv

/-- A variable lies in `assignedVars S q` iff it lies in `S` and is assigned by `q`. -/
theorem mem_assignedVars {S : Finset V} {q : PartialAssignment V} {v : V} :
    v ∈ assignedVars S q ↔ v ∈ S ∧ (q v).isSome := by
  simp [assignedVars]

/-- For an assignment `q` on `S`, `assignedVars S q = S` iff `q` is a full assignment on `S`. -/
theorem assignedVars_eq_self_iff {S : Finset V} {q : PartialAssignment V}
    (hq : IsAssignmentOn S q) : assignedVars S q = S ↔ IsFullAssignmentOn S q := by
  constructor
  · intro h v
    constructor
    · exact hq v
    · intro hv
      have hv' : v ∈ assignedVars S q := h.symm ▸ hv
      exact (mem_assignedVars.1 hv').2
  · intro h
    ext v
    simp only [mem_assignedVars, and_iff_left_iff_imp]
    exact (h v).2

/-- The extension order `PartialAssignment.Extends r q` matches Definition 3's `q ⊆ r`:
`assignedVars S q ⊆ assignedVars S r` and every variable assigned in `q` has the same value in
`q` and `r`. -/
theorem extends_iff_assignedVars {S : Finset V} {q r : PartialAssignment V}
    (hq : IsAssignmentOn S q) :
    r.Extends q ↔
      assignedVars S q ⊆ assignedVars S r ∧ ∀ v ∈ assignedVars S q, r v = q v := by
  constructor
  · intro hex
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · obtain ⟨hvS, hqs⟩ := mem_assignedVars.1 hv
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hqs
      exact mem_assignedVars.2 ⟨hvS, by simp [hex v b hb]⟩
    · obtain ⟨_, hqs⟩ := mem_assignedVars.1 hv
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hqs
      rw [hb, hex v b hb]
  · rintro ⟨_, heq⟩ v b hb
    have hv : v ∈ assignedVars S q := mem_assignedVars.2 ⟨hq v (by simp [hb]), by simp [hb]⟩
    rw [heq v hv, hb]

/-- Two total assignments agreeing with a full assignment `q` on `S` agree on all of `S`. -/
theorem eq_on_of_agrees_isFullAssignmentOn {S : Finset V} {q : PartialAssignment V}
    (hq : IsFullAssignmentOn S q) {σ τ : V → Bool} (hσ : q.Agrees σ) (hτ : q.Agrees τ)
    {v : V} (hv : v ∈ S) : σ v = τ v := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 ((hq v).2 hv)
  rw [hσ v b hb, hτ v b hb]

section AssignmentsDecidable

variable [DecidableEq V]

/-- Restrict a total Boolean assignment `σ` to a finite set of variables `S`, producing a full
assignment on `S`. -/
@[expose]
def restrictAssignment (S : Finset V) (σ : V → Bool) : PartialAssignment V :=
  PartialAssignment.empty.assign S σ

/-- Evaluation of `restrictAssignment S σ` on variables in `S`. -/
@[simp]
theorem restrictAssignment_of_mem {S : Finset V} {σ : V → Bool} {v : V} (hv : v ∈ S) :
    restrictAssignment S σ v = some (σ v) :=
  PartialAssignment.assign_of_mem hv σ

/-- Evaluation of `restrictAssignment S σ` on variables outside `S`. -/
@[simp]
theorem restrictAssignment_of_notMem {S : Finset V} {σ : V → Bool} {v : V} (hv : v ∉ S) :
    restrictAssignment S σ v = none := by
  simp [restrictAssignment, hv]

/-- `restrictAssignment S σ` is a full assignment on `S`. -/
theorem isFullAssignmentOn_restrictAssignment (S : Finset V) (σ : V → Bool) :
    IsFullAssignmentOn S (restrictAssignment S σ) := by
  intro v
  by_cases hv : v ∈ S <;> simp [hv]

/-- Every total assignment `σ` agrees with its restriction `restrictAssignment S σ`. -/
theorem agrees_restrictAssignment (S : Finset V) (σ : V → Bool) :
    (restrictAssignment S σ).Agrees σ := by
  intro v b hv
  by_cases hvS : v ∈ S
  · simp only [restrictAssignment_of_mem hvS, Option.some.injEq] at hv
    exact hv
  · simp [hvS] at hv

/-- A total assignment `τ` agrees with `restrictAssignment S σ` iff `τ` agrees with `σ` on `S`. -/
theorem agrees_restrictAssignment_iff {S : Finset V} {σ τ : V → Bool} :
    (restrictAssignment S σ).Agrees τ ↔ ∀ v ∈ S, τ v = σ v := by
  constructor
  · intro h v hv
    exact h v (σ v) (restrictAssignment_of_mem hv)
  · intro h v b hv
    by_cases hvS : v ∈ S
    · simp only [restrictAssignment_of_mem hvS, Option.some.injEq] at hv
      rw [h v hvS, hv]
    · simp [hvS] at hv

/-- Restricting a full assignment on `X ∪ Y` by unassigning `X` yields a full assignment on `Y`
when `X` and `Y` are disjoint. -/
theorem isFullAssignmentOn_unassign {X Y : Finset V} (hXY : Disjoint X Y)
    {p : PartialAssignment V} (hp : IsFullAssignmentOn (X ∪ Y) p) :
    IsFullAssignmentOn Y (p.unassign X) := by
  intro v
  by_cases hvX : v ∈ X
  · have hvY : v ∉ Y := Finset.disjoint_left.1 hXY hvX
    simp [hvX, hvY]
  · simp only [PartialAssignment.unassign_of_notMem hvX, hp v, Finset.mem_union, hvX, false_or]

/-- Filling `q` after unassigning `X` agrees with `q` outside `X`. -/
theorem unassign_extends_left (q : PartialAssignment V) (X : Finset V) :
    q.Extends (q.unassign X) := by
  intro v b hv
  by_cases hvX : v ∈ X
  · simp [hvX] at hv
  · simpa [hvX] using hv

/-- Unassigning `X` from `restrictAssignment S σ` yields `restrictAssignment (S \ X) σ`. -/
theorem unassign_restrictAssignment (S X : Finset V) (σ : V → Bool) :
    (restrictAssignment S σ).unassign X = restrictAssignment (S \ X) σ := by
  funext v
  by_cases hvX : v ∈ X
  · simp [hvX]
  · by_cases hvS : v ∈ S <;> simp [hvX, hvS]

end AssignmentsDecidable

/-! ### Satisfaction, falsification, and cofactors (Definitions 4–6) -/

/-- A literal `(v, b)` is satisfied by partial assignment `q` if `q v = some b` (Definition 4). -/
@[expose]
def LiteralSat (q : PartialAssignment V) (l : Literal V) : Prop :=
  q l.1 = some l.2

/-- A literal `(v, b)` is falsified by partial assignment `q` if `q v = some !b` (Definition 4). -/
@[expose]
def LiteralFalsified (q : PartialAssignment V) (l : Literal V) : Prop :=
  q l.1 = some !l.2

/-- A clause is satisfied by partial assignment `q` if some literal of it is satisfied by `q`
(Definition 4). -/
@[expose]
def ClauseSat (q : PartialAssignment V) (C : SetClause V) : Prop :=
  ∃ l ∈ C, LiteralSat q l

/-- A clause is falsified by partial assignment `q` if every literal of it is falsified by `q`
(Definition 4). -/
@[expose]
def ClauseFalsified (q : PartialAssignment V) (C : SetClause V) : Prop :=
  ∀ l ∈ C, LiteralFalsified q l

/-- A CNF formula is satisfied by partial assignment `q` if every clause of it is satisfied by `q`
(Definition 4). -/
@[expose]
def FormulaSat (q : PartialAssignment V) (F : Formula V) : Prop :=
  ∀ C ∈ F, ClauseSat q C

/-- A CNF formula is falsified by partial assignment `q` if some clause of it is falsified by `q`
(Definition 4). -/
@[expose]
def FormulaFalsified (q : PartialAssignment V) (F : Formula V) : Prop :=
  ∃ C ∈ F, ClauseFalsified q C

/-- Semantic characterization of `LiteralSat`. -/
theorem literalSat_iff {q : PartialAssignment V} {l : Literal V} :
    LiteralSat q l ↔ q l.1 = some l.2 :=
  Iff.rfl

/-- Semantic characterization of `LiteralFalsified`. -/
theorem literalFalsified_iff {q : PartialAssignment V} {l : Literal V} :
    LiteralFalsified q l ↔ q l.1 = some !l.2 :=
  Iff.rfl

/-- Semantic characterization of `ClauseSat`. -/
theorem clauseSat_iff {q : PartialAssignment V} {C : SetClause V} :
    ClauseSat q C ↔ ∃ l ∈ C, LiteralSat q l :=
  Iff.rfl

/-- Semantic characterization of `ClauseFalsified`. -/
theorem clauseFalsified_iff {q : PartialAssignment V} {C : SetClause V} :
    ClauseFalsified q C ↔ ∀ l ∈ C, LiteralFalsified q l :=
  Iff.rfl

/-- Semantic characterization of `FormulaSat`. -/
theorem formulaSat_iff {q : PartialAssignment V} {F : Formula V} :
    FormulaSat q F ↔ ∀ C ∈ F, ClauseSat q C :=
  Iff.rfl

/-- Semantic characterization of `FormulaFalsified`. -/
theorem formulaFalsified_iff {q : PartialAssignment V} {F : Formula V} :
    FormulaFalsified q F ↔ ∃ C ∈ F, ClauseFalsified q C :=
  Iff.rfl

/-- `LiteralSat` is decidable. -/
instance instDecidableLiteralSat (q : PartialAssignment V) (l : Literal V) :
    Decidable (LiteralSat q l) :=
  inferInstanceAs (Decidable (q l.1 = some l.2))

/-- `LiteralFalsified` is decidable. -/
instance instDecidableLiteralFalsified (q : PartialAssignment V) (l : Literal V) :
    Decidable (LiteralFalsified q l) :=
  inferInstanceAs (Decidable (q l.1 = some !l.2))

/-- `ClauseSat` is decidable. -/
instance instDecidableClauseSat (q : PartialAssignment V) (C : SetClause V) :
    Decidable (ClauseSat q C) :=
  inferInstanceAs (Decidable (∃ l ∈ C, LiteralSat q l))

/-- `ClauseFalsified` is decidable. -/
instance instDecidableClauseFalsified (q : PartialAssignment V) (C : SetClause V) :
    Decidable (ClauseFalsified q C) :=
  inferInstanceAs (Decidable (∀ l ∈ C, LiteralFalsified q l))

/-- `FormulaSat` is decidable. -/
instance instDecidableFormulaSat (q : PartialAssignment V) (F : Formula V) :
    Decidable (FormulaSat q F) :=
  inferInstanceAs (Decidable (∀ C ∈ F, ClauseSat q C))

/-- `FormulaFalsified` is decidable. -/
instance instDecidableFormulaFalsified (q : PartialAssignment V) (F : Formula V) :
    Decidable (FormulaFalsified q F) :=
  inferInstanceAs (Decidable (∃ C ∈ F, ClauseFalsified q C))

/-- A literal cannot be simultaneously satisfied and falsified by the same partial assignment. -/
theorem not_literalSat_and_literalFalsified {q : PartialAssignment V} {l : Literal V}
    (hs : LiteralSat q l) (hf : LiteralFalsified q l) : False := by
  have h : l.2 = !l.2 := Option.some.inj (hs.symm.trans hf)
  cases hl : l.2 <;> simp [hl] at h

/-- A clause cannot be simultaneously satisfied and falsified by the same partial assignment. -/
theorem not_clauseSat_and_clauseFalsified {q : PartialAssignment V} {C : SetClause V}
    (hs : ClauseSat q C) (hf : ClauseFalsified q C) : False := by
  obtain ⟨l, hl, hls⟩ := hs
  exact not_literalSat_and_literalFalsified hls (hf l hl)

/-- Clause satisfaction is preserved under partial-assignment extension. -/
theorem ClauseSat.of_extends {q r : PartialAssignment V} (hrq : r.Extends q) {C : SetClause V}
    (h : ClauseSat q C) : ClauseSat r C := by
  obtain ⟨l, hl, hls⟩ := h
  exact ⟨l, hl, hrq l.1 l.2 hls⟩

/-- Clause falsification is preserved under partial-assignment extension. -/
theorem ClauseFalsified.of_extends {q r : PartialAssignment V} (hrq : r.Extends q)
    {C : SetClause V} (h : ClauseFalsified q C) : ClauseFalsified r C :=
  fun l hl ↦ hrq l.1 (!l.2) (h l hl)

/-- Formula satisfaction is preserved under partial-assignment extension. -/
theorem FormulaSat.of_extends {q r : PartialAssignment V} (hrq : r.Extends q) {F : Formula V}
    (h : FormulaSat q F) : FormulaSat r F :=
  fun C hC ↦ (h C hC).of_extends hrq

/-- Formula falsification is preserved under partial-assignment extension. -/
theorem FormulaFalsified.of_extends {q r : PartialAssignment V} (hrq : r.Extends q)
    {F : Formula V} (h : FormulaFalsified q F) : FormulaFalsified r F := by
  obtain ⟨C, hC, hCf⟩ := h
  exact ⟨C, hC, hCf.of_extends hrq⟩

/-- Cofactor of an unsatisfied clause `C` by partial assignment `q`: remove all literals falsified
by `q` (Definition 5, `def:cofactor`). -/
@[expose]
def clauseCofactor (C : SetClause V) (q : PartialAssignment V) : SetClause V :=
  C.filter fun l ↦ ¬ LiteralFalsified q l

/-- Membership in `clauseCofactor C q`. -/
theorem mem_clauseCofactor {C : SetClause V} {q : PartialAssignment V} {l : Literal V} :
    l ∈ clauseCofactor C q ↔ l ∈ C ∧ ¬ LiteralFalsified q l := by
  simp [clauseCofactor]

section CofactorDecidable

variable [DecidableEq V]

/-- On an assignment covering all variables of `C`, `ClauseFalsified q C ↔ ¬ ClauseSat q C`. -/
theorem clauseFalsified_iff_not_clauseSat {q : PartialAssignment V} {C : SetClause V}
    (hC : ∀ v ∈ clauseVars C, (q v).isSome) :
    ClauseFalsified q C ↔ ¬ ClauseSat q C := by
  constructor
  · exact fun hf hs ↦ not_clauseSat_and_clauseFalsified hs hf
  · intro hns l hl
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hC l.1 (mem_clauseVars.2 ⟨l.2, hl⟩))
    have hne : b ≠ l.2 := fun heq ↦ hns ⟨l, hl, show q l.1 = some l.2 by rw [hb, heq]⟩
    have hb' : b = !l.2 := by cases b <;> cases hl2 : l.2 <;> simp_all
    change q l.1 = some !l.2
    rw [hb, hb']

/-- On an assignment covering all variables of `F`, `FormulaFalsified q F ↔ ¬ FormulaSat q F`. -/
theorem formulaFalsified_iff_not_formulaSat {q : PartialAssignment V} {F : Formula V}
    (hF : ∀ v ∈ formulaVars F, (q v).isSome) :
    FormulaFalsified q F ↔ ¬ FormulaSat q F := by
  constructor
  · rintro ⟨C, hC, hCf⟩ hFs
    exact not_clauseSat_and_clauseFalsified (hFs C hC) hCf
  · intro hns
    simp only [FormulaSat, not_forall] at hns
    obtain ⟨C, hC, hCns⟩ := hns
    refine ⟨C, hC, (clauseFalsified_iff_not_clauseSat fun v hv ↦ ?_).2 hCns⟩
    obtain ⟨b, hb⟩ := mem_clauseVars.1 hv
    exact hF v (mem_formulaVars.2 ⟨C, hC, b, hb⟩)

/-- Satisfaction of `F` by a partial assignment `q` covering `formulaVars F` coincides with
`ClauseSet.Sat` on any total extension of `q`. -/
theorem formulaSat_iff_sat {q : PartialAssignment V} {F : Formula V}
    (hF : ∀ v ∈ formulaVars F, (q v).isSome) {σ : V → Bool} (hσ : q.Agrees σ) :
    FormulaSat q F ↔ F.Sat σ := by
  refine forall₂_congr fun C hC ↦ exists_congr fun l ↦ and_congr_right fun hl ↦ ?_
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hF l.1 (fst_mem_formulaVars hC hl))
  have hσv : σ l.1 = b := hσ l.1 b hb
  simp [LiteralSat, hb, hσv]

/-- Falsification of `F` by a partial assignment `q` covering `formulaVars F` coincides with
`¬ F.Sat σ` on any total extension of `q`. -/
theorem formulaFalsified_iff_not_sat {q : PartialAssignment V} {F : Formula V}
    (hF : ∀ v ∈ formulaVars F, (q v).isSome) {σ : V → Bool} (hσ : q.Agrees σ) :
    FormulaFalsified q F ↔ ¬ F.Sat σ := by
  rw [formulaFalsified_iff_not_formulaSat hF, formulaSat_iff_sat hF hσ]

/-- Satisfaction of a union of CNF formulas by a partial assignment. -/
theorem formulaSat_union_iff (q : PartialAssignment V) (F H : Formula V) :
    FormulaSat q (F ∪ H) ↔ FormulaSat q F ∧ FormulaSat q H := by
  simp only [FormulaSat, Finset.mem_union]
  exact ⟨fun h ↦ ⟨fun C hC ↦ h C (Or.inl hC), fun C hC ↦ h C (Or.inr hC)⟩,
    fun ⟨hF, hH⟩ C hC ↦ hC.elim (hF C) (hH C)⟩

/-- Cofactor `F_q` of a CNF formula `F` by partial assignment `q`: remove clauses satisfied by `q`,
and replace each remaining clause `C` with `clauseCofactor C q` (Definition 5, `def:cofactor`). -/
@[expose]
def formulaCofactor (F : Formula V) (q : PartialAssignment V) : Formula V :=
  (F.filter fun C ↦ ¬ ClauseSat q C).image fun C ↦ clauseCofactor C q

/-- Membership in `formulaCofactor F q`. -/
theorem mem_formulaCofactor {F : Formula V} {q : PartialAssignment V} {C' : SetClause V} :
    C' ∈ formulaCofactor F q ↔ ∃ C ∈ F, ¬ ClauseSat q C ∧ clauseCofactor C q = C' := by
  simp [formulaCofactor, and_assoc]

/-- The empty clause belongs to `formulaCofactor F q` iff `q` falsifies `F`. -/
theorem empty_mem_formulaCofactor_iff {F : Formula V} {q : PartialAssignment V} :
    ∅ ∈ formulaCofactor F q ↔ FormulaFalsified q F := by
  rw [mem_formulaCofactor]
  constructor
  · rintro ⟨C, hC, -, hce⟩
    refine ⟨C, hC, fun l hl ↦ ?_⟩
    by_contra hnf
    have hmem : l ∈ clauseCofactor C q := mem_clauseCofactor.2 ⟨hl, hnf⟩
    rw [hce] at hmem
    exact Finset.notMem_empty l hmem
  · rintro ⟨C, hC, hCf⟩
    refine ⟨C, hC, fun hs ↦ not_clauseSat_and_clauseFalsified hs hCf, ?_⟩
    ext l
    simp only [mem_clauseCofactor, Finset.notMem_empty, iff_false, not_and, not_not]
    exact hCf l

/-- `formulaCofactor F q = ∅` iff `q` satisfies `F`. -/
theorem formulaCofactor_eq_empty_iff {F : Formula V} {q : PartialAssignment V} :
    formulaCofactor F q = ∅ ↔ FormulaSat q F := by
  simp only [formulaCofactor, Finset.image_eq_empty, Finset.filter_eq_empty_iff, not_not,
    FormulaSat]

/-- Cofactoring distributes over union of CNF formulas. -/
theorem formulaCofactor_union (F H : Formula V) (q : PartialAssignment V) :
    formulaCofactor (F ∪ H) q = formulaCofactor F q ∪ formulaCofactor H q := by
  simp [formulaCofactor, Finset.filter_union, Finset.image_union]

/-- Cofactoring the empty formula yields the empty formula. -/
@[simp]
theorem formulaCofactor_empty (q : PartialAssignment V) :
    formulaCofactor (∅ : Formula V) q = ∅ := by
  simp [formulaCofactor]

/-- Cofactoring by the empty partial assignment leaves `F` unchanged. -/
theorem formulaCofactor_empty_assignment (F : Formula V) :
    formulaCofactor F PartialAssignment.empty = F := by
  ext C
  rw [mem_formulaCofactor]
  have hns : ∀ D : SetClause V, ¬ ClauseSat (PartialAssignment.empty : PartialAssignment V) D := by
    rintro D ⟨l, -, h⟩
    simp [LiteralSat] at h
  have hcf : ∀ D : SetClause V,
      clauseCofactor D (PartialAssignment.empty : PartialAssignment V) = D := by
    intro D
    ext l
    simp [mem_clauseCofactor, LiteralFalsified]
  simp [hns, hcf]

/-- Every variable appearing in `formulaCofactor F q` occurs in `F` and is unassigned by `q`. -/
theorem mem_formulaVars_cofactor {F : Formula V} {q : PartialAssignment V} {v : V}
    (hv : v ∈ formulaVars (formulaCofactor F q)) : v ∈ formulaVars F ∧ q v = none := by
  obtain ⟨C', hC', b, hb⟩ := mem_formulaVars.1 hv
  obtain ⟨C, hC, hns, rfl⟩ := mem_formulaCofactor.1 hC'
  obtain ⟨hmem, hnf⟩ := mem_clauseCofactor.1 hb
  refine ⟨mem_formulaVars.2 ⟨C, hC, b, hmem⟩, ?_⟩
  cases hqv : q v with
  | none => rfl
  | some c =>
    exfalso
    by_cases hcb : c = b
    · exact hns ⟨(v, b), hmem, show q v = some b by rw [hqv, hcb]⟩
    · have hcb' : c = !b := by cases c <;> cases b <;> simp_all
      exact hnf (show q v = some !b by rw [hqv, hcb'])

/-- **Fundamental cofactor semantics**: `σ` satisfies `formulaCofactor F q` iff `q.fill σ`
satisfies `F`. -/
theorem sat_formulaCofactor_iff (F : Formula V) (q : PartialAssignment V) (σ : V → Bool) :
    (formulaCofactor F q).Sat σ ↔ F.Sat (q.fill σ) := by
  constructor
  · intro hsat C hC
    by_cases hCs : ClauseSat q C
    · obtain ⟨l, hl, hls⟩ := hCs
      exact ⟨l, hl, PartialAssignment.fill_of_eq_some hls σ⟩
    · have hmem : clauseCofactor C q ∈ formulaCofactor F q :=
        mem_formulaCofactor.2 ⟨C, hC, hCs, rfl⟩
      obtain ⟨l, hl, hlσ⟩ := hsat _ hmem
      obtain ⟨hlC, hnf⟩ := mem_clauseCofactor.1 hl
      have hnone : q l.1 = none := by
        cases hql : q l.1 with
        | none => rfl
        | some b =>
          exfalso
          by_cases hbl : b = l.2
          · exact hCs ⟨l, hlC, show q l.1 = some l.2 by rw [hql, hbl]⟩
          · have hbl' : b = !l.2 := by cases b <;> cases hl2 : l.2 <;> simp_all
            exact hnf (show q l.1 = some !l.2 by rw [hql, hbl'])
      exact ⟨l, hlC, by rw [PartialAssignment.fill_of_eq_none hnone, hlσ]⟩
  · intro hsat C' hC'
    obtain ⟨C, hC, hCs, rfl⟩ := mem_formulaCofactor.1 hC'
    obtain ⟨l, hlC, hlfill⟩ := hsat C hC
    have hnf : ¬ LiteralFalsified q l := by
      intro hf
      have hval := PartialAssignment.fill_of_eq_some hf σ
      rw [hval] at hlfill
      cases hl2 : l.2 <;> simp [hl2] at hlfill
    have hnone : q l.1 = none := by
      cases hql : q l.1 with
      | none => rfl
      | some b =>
        exfalso
        by_cases hbl : b = l.2
        · exact hCs ⟨l, hlC, show q l.1 = some l.2 by rw [hql, hbl]⟩
        · have hbl' : b = !l.2 := by cases b <;> cases hl2 : l.2 <;> simp_all
          exact hnf (show q l.1 = some !l.2 by rw [hql, hbl'])
    refine ⟨l, mem_clauseCofactor.2 ⟨hlC, hnf⟩, ?_⟩
    simpa [PartialAssignment.fill_of_eq_none hnone] using hlfill

/-- `formulaCofactor F q` is satisfiable iff some total assignment agreeing with `q` satisfies
`F`. -/
theorem satisfiable_formulaCofactor_iff (F : Formula V) (q : PartialAssignment V) :
    Satisfiable (formulaCofactor F q) ↔ ∃ τ : V → Bool, q.Agrees τ ∧ F.Sat τ := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨q.fill σ, PartialAssignment.agrees_fill q σ, (sat_formulaCofactor_iff F q σ).1 hσ⟩
  · rintro ⟨τ, hτ, hF⟩
    refine ⟨τ, (sat_formulaCofactor_iff F q τ).2 ?_⟩
    rwa [PartialAssignment.agrees_iff_fill_eq.1 hτ]

/-- Exact bridge to `Cslib.Logic.PL.CNF.restrictBy`: converting `CNF.restrictBy φ q` to a
`ClauseSet` gives `formulaCofactor φ.toClauseSet q`. -/
theorem toClauseSet_restrictBy_eq_formulaCofactor (φ : CNF V) (q : PartialAssignment V) :
    (CNF.restrictBy φ q).toClauseSet = formulaCofactor φ.toClauseSet q := by
  ext C'
  simp only [CNF.toClauseSet, List.mem_toFinset, List.mem_map, CNF.mem_restrictBy,
    mem_formulaCofactor]
  constructor
  · rintro ⟨c, ⟨d, hd, hns, rfl⟩, rfl⟩
    refine ⟨d.toFinset, ⟨d, hd, rfl⟩, ?_, ?_⟩
    · rintro ⟨l, hl, hsat⟩
      exact hns l (List.mem_toFinset.1 hl) hsat
    · ext l
      simp only [mem_clauseCofactor, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      refine and_congr_right fun hl ↦ ?_
      have hne : q l.1 ≠ some l.2 := hns l hl
      cases hql : q l.1 with
      | none => simp [LiteralFalsified, hql]
      | some b =>
        have hbl : b ≠ l.2 := fun h ↦ hne (h ▸ hql)
        have hbl' : b = !l.2 := by cases b <;> cases hl2 : l.2 <;> simp_all
        simp [LiteralFalsified, hql, hbl']
  · rintro ⟨D, ⟨d, hd, rfl⟩, hns, rfl⟩
    have hns' : ∀ l ∈ d, q l.1 ≠ some l.2 := fun l hl hsat ↦
      hns ⟨l, List.mem_toFinset.2 hl, hsat⟩
    refine ⟨d.filter (fun l ↦ decide (q l.1 = none)), ⟨d, hd, hns', rfl⟩, ?_⟩
    ext l
    simp only [mem_clauseCofactor, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine and_congr_right fun hl ↦ ?_
    have hne : q l.1 ≠ some l.2 := hns' l hl
    cases hql : q l.1 with
    | none => simp [LiteralFalsified, hql]
    | some b =>
      have hbl : b ≠ l.2 := fun h ↦ hne (h ▸ hql)
      have hbl' : b = !l.2 := by cases b <;> cases hl2 : l.2 <;> simp_all
      simp [LiteralFalsified, hql, hbl']

/-- Cofactoring by two assignments that agree on `formulaVars F` produces the same formula. -/
theorem formulaCofactor_congr {F : Formula V} {q₁ q₂ : PartialAssignment V}
    (h : ∀ v ∈ formulaVars F, q₁ v = q₂ v) :
    formulaCofactor F q₁ = formulaCofactor F q₂ := by
  have hcs : ∀ C ∈ F, ClauseSat q₁ C ↔ ClauseSat q₂ C := fun C hC ↦
    exists_congr fun l ↦ and_congr_right fun hl ↦ by
      simp [LiteralSat, h l.1 (fst_mem_formulaVars hC hl)]
  have hcf : ∀ C ∈ F, clauseCofactor C q₁ = clauseCofactor C q₂ := fun C hC ↦ by
    ext l
    simp only [mem_clauseCofactor]
    exact and_congr_right fun hl ↦ by simp [LiteralFalsified, h l.1 (fst_mem_formulaVars hC hl)]
  ext C'
  simp only [mem_formulaCofactor]
  exact exists_congr fun C ↦ and_congr_right fun hC ↦ by rw [hcs C hC, hcf C hC]

/-- A clause `C` is **quantified** with respect to `X` if `clauseVars C ∩ X ≠ ∅`
(Definition 6, `def:Xcls`). -/
def IsQuantifiedClause (X : Finset V) (C : SetClause V) : Prop :=
  (clauseVars C ∩ X).Nonempty

/-- `IsQuantifiedClause` is decidable. -/
instance instDecidableIsQuantifiedClause (X : Finset V) (C : SetClause V) :
    Decidable (IsQuantifiedClause X C) :=
  inferInstanceAs (Decidable (clauseVars C ∩ X).Nonempty)

/-- Characterization of quantified clauses: `C` is quantified iff some literal of `C` has its
variable in `X`. -/
theorem isQuantifiedClause_iff {X : Finset V} {C : SetClause V} :
    IsQuantifiedClause X C ↔ ∃ l ∈ C, l.1 ∈ X := by
  simp only [IsQuantifiedClause, Finset.Nonempty, Finset.mem_inter, mem_clauseVars]
  constructor
  · rintro ⟨v, ⟨b, hb⟩, hvX⟩
    exact ⟨(v, b), hb, hvX⟩
  · rintro ⟨⟨v, b⟩, hl, hvX⟩
    exact ⟨v, ⟨b, hl⟩, hvX⟩

/-- A quantified clause cannot belong to a formula `H` whose variables are disjoint from `X`. -/
theorem notMem_of_isQuantifiedClause {X : Finset V} {H : Formula V}
    (hH : Disjoint (formulaVars H) X) {C : SetClause V} (hC : IsQuantifiedClause X C) :
    C ∉ H := by
  intro hCH
  obtain ⟨l, hl, hlX⟩ := isQuantifiedClause_iff.1 hC
  exact Finset.disjoint_left.1 hH (fst_mem_formulaVars hCH hl) hlX

/-- If every clause of `G` is quantified and `formulaVars H` is disjoint from `X`, then `G` and
`H` are disjoint clause sets. -/
theorem disjoint_of_forall_isQuantifiedClause {X : Finset V} {G H : Formula V}
    (hG : ∀ C ∈ G, IsQuantifiedClause X C) (hH : Disjoint (formulaVars H) X) :
    Disjoint G H :=
  Finset.disjoint_left.2 fun C hCG ↦ notMem_of_isQuantifiedClause hH (hG C hCG)

end CofactorDecidable

/-! ### Formulas with existential quantifiers, equivalence, redundancy, and PQE (Defs 7–9) -/

/-- Formulas that may have existential quantifiers, covering quantifier-free CNF formulas `F`,
existentially quantified CNF formulas `∃ X [F]`, and conjunctions `φ ∧ ψ` (such as
`H ∧ ∃ X [F \ G]`). -/
inductive PEFormula (V : Type*) where
  /-- A quantifier-free CNF formula. -/
  | cnf (F : Formula V)
  /-- An existentially quantified CNF formula `∃ X [F]`. -/
  | ex (X : Finset V) (F : Formula V)
  /-- A conjunction of two formulas. -/
  | and (φ ψ : PEFormula V)

namespace PEFormula

/-- Semantic evaluation of a `PEFormula` under a total assignment `σ`. -/
def Eval : PEFormula V → (V → Bool) → Prop
  | .cnf F, σ => F.Sat σ
  | .ex X F, σ => ExSat X F σ
  | .and φ ψ, σ => φ.Eval σ ∧ ψ.Eval σ

/-- Boolean truth value of a closed (or cofactored) `PEFormula`: evaluates to `1` iff each CNF
component is satisfiable. -/
def IsTrue : PEFormula V → Prop
  | .cnf F => Satisfiable F
  | .ex _ F => Satisfiable F
  | .and φ ψ => φ.IsTrue ∧ ψ.IsTrue

/-- Evaluation of `.cnf F`. -/
@[simp]
theorem eval_cnf (F : Formula V) (σ : V → Bool) : (PEFormula.cnf F).Eval σ ↔ F.Sat σ := Iff.rfl

/-- Evaluation of `.ex X F`. -/
@[simp]
theorem eval_ex (X : Finset V) (F : Formula V) (σ : V → Bool) :
    (PEFormula.ex X F).Eval σ ↔ ExSat X F σ := Iff.rfl

/-- Evaluation of `.and φ ψ`. -/
@[simp]
theorem eval_and (φ ψ : PEFormula V) (σ : V → Bool) :
    (PEFormula.and φ ψ).Eval σ ↔ φ.Eval σ ∧ ψ.Eval σ := Iff.rfl

section Decidable

variable [DecidableEq V]

/-- The set of free variables of a `PEFormula` (Definition 2, `def:vars`). -/
@[expose]
def freeVars : PEFormula V → Finset V
  | .cnf F => formulaVars F
  | .ex X F => formulaVars F \ X
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars

/-- Cofactor `φ_q` of a `PEFormula` by partial assignment `q` (Definition 5, `def:cofactor`). -/
@[expose]
def cofactor (q : PartialAssignment V) : PEFormula V → PEFormula V
  | .cnf F => .cnf (formulaCofactor F q)
  | .ex X F => .ex X (formulaCofactor F (q.unassign X))
  | .and φ ψ => .and (φ.cofactor q) (ψ.cofactor q)

/-- Free variables of `.cnf F`. -/
@[simp]
theorem freeVars_cnf (F : Formula V) : (PEFormula.cnf F).freeVars = formulaVars F := rfl

/-- Free variables of `.ex X F`: `Vars(∃ X [F]) = Vars(F) \ X`. -/
@[simp]
theorem freeVars_ex (X : Finset V) (F : Formula V) :
    (PEFormula.ex X F).freeVars = formulaVars F \ X := rfl

/-- Free variables of `.and φ ψ`. -/
@[simp]
theorem freeVars_and (φ ψ : PEFormula V) :
    (PEFormula.and φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl

/-- Cofactoring a `PEFormula` by a partial assignment covering its free variables yields truth
value equal to evaluating the formula on any total extension `σ` of `q`. -/
theorem isTrue_cofactor_iff {φ : PEFormula V} {q : PartialAssignment V} {σ : V → Bool}
    (hq : ∀ v ∈ φ.freeVars, (q v).isSome) (hσ : q.Agrees σ) :
    (φ.cofactor q).IsTrue ↔ φ.Eval σ := by
  induction φ with
  | cnf F =>
    simp only [cofactor, IsTrue, Eval, satisfiable_formulaCofactor_iff]
    constructor
    · rintro ⟨τ, hτ, hF⟩
      refine (sat_congr fun v hv ↦ ?_).1 hF
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hq v hv)
      rw [hτ v b hb, hσ v b hb]
    · intro hF
      exact ⟨σ, hσ, hF⟩
  | ex X F =>
    simp only [cofactor, IsTrue, Eval, satisfiable_formulaCofactor_iff]
    constructor
    · rintro ⟨τ, hτ, hF⟩
      refine ⟨fun v ↦ if v ∈ X then τ v else σ v, fun v hv ↦ by simp [hv], ?_⟩
      refine (sat_congr fun v hv ↦ ?_).1 hF
      by_cases hvX : v ∈ X
      · simp [hvX]
      · simp only [hvX, ↓reduceIte]
        have hmem : v ∈ formulaVars F \ X := Finset.mem_sdiff.2 ⟨hv, hvX⟩
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (hq v hmem)
        have hqu : q.unassign X v = some b := by simpa [hvX] using hb
        rw [hτ v b hqu, hσ v b hb]
    · rintro ⟨τ, hτ, hF⟩
      refine ⟨τ, ?_, hF⟩
      intro v b hv
      by_cases hvX : v ∈ X
      · simp [hvX] at hv
      · simp only [PartialAssignment.unassign_of_notMem hvX] at hv
        rw [hτ v hvX, hσ v b hv]
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [cofactor, IsTrue, Eval]
    rw [ih₁ (fun v hv ↦ hq v (Finset.mem_union_left _ hv)),
      ih₂ (fun v hv ↦ hq v (Finset.mem_union_right _ hv))]

/-- Two formulas `φ, ψ` are **equivalent** (`φ ≡ ψ`) if `φ_q = ψ_q` (as closed truth values) for
every full assignment `q` to `φ.freeVars ∪ ψ.freeVars` (Definition 7, `def:formula-equiv`). -/
def Equiv (φ ψ : PEFormula V) : Prop :=
  ∀ q : PartialAssignment V, IsFullAssignmentOn (φ.freeVars ∪ ψ.freeVars) q →
    ((φ.cofactor q).IsTrue ↔ (ψ.cofactor q).IsTrue)

/-- **Characterization of formula equivalence**: `φ.Equiv ψ` holds iff `φ` and `ψ` have the same
truth value under every total Boolean assignment `σ : V → Bool`. -/
theorem equiv_iff_eval {φ ψ : PEFormula V} :
    φ.Equiv ψ ↔ ∀ σ : V → Bool, φ.Eval σ ↔ ψ.Eval σ := by
  constructor
  · intro heq σ
    let S := φ.freeVars ∪ ψ.freeVars
    let q := restrictAssignment S σ
    have hfull : IsFullAssignmentOn S q := isFullAssignmentOn_restrictAssignment S σ
    have hag : q.Agrees σ := agrees_restrictAssignment S σ
    have hφ := isTrue_cofactor_iff (φ := φ)
      (fun v hv ↦ (hfull v).2 (Finset.mem_union_left _ hv)) hag
    have hψ := isTrue_cofactor_iff (φ := ψ)
      (fun v hv ↦ (hfull v).2 (Finset.mem_union_right _ hv)) hag
    exact hφ.symm.trans ((heq q hfull).trans hψ)
  · intro heval q hfull
    let σ : V → Bool := q.fill (fun _ ↦ false)
    have hag : q.Agrees σ := PartialAssignment.agrees_fill q _
    have hφ := isTrue_cofactor_iff (φ := φ)
      (fun v hv ↦ (hfull v).2 (Finset.mem_union_left _ hv)) hag
    have hψ := isTrue_cofactor_iff (φ := ψ)
      (fun v hv ↦ (hfull v).2 (Finset.mem_union_right _ hv)) hag
    exact hφ.trans ((heval σ).trans hψ.symm)

/-- Formula equivalence is reflexive. -/
theorem Equiv.refl (φ : PEFormula V) : φ.Equiv φ :=
  fun _ _ ↦ Iff.rfl

/-- Formula equivalence is symmetric. -/
theorem Equiv.symm {φ ψ : PEFormula V} (h : φ.Equiv ψ) : ψ.Equiv φ :=
  equiv_iff_eval.2 fun σ ↦ (equiv_iff_eval.1 h σ).symm

/-- Formula equivalence is transitive. -/
theorem Equiv.trans {φ ψ χ : PEFormula V} (h₁ : φ.Equiv ψ) (h₂ : ψ.Equiv χ) : φ.Equiv χ :=
  equiv_iff_eval.2 fun σ ↦ (equiv_iff_eval.1 h₁ σ).trans (equiv_iff_eval.1 h₂ σ)

/-- Translation of a `PEFormula` into `CslibFrontier`'s canonical `Cslib.Logic.PL.QBF`. -/
noncomputable def toQBF : PEFormula V → QBF V
  | .cnf F => QBF.ofCNF F.toCNF
  | .ex X F => QBF.exs X.toList (QBF.ofCNF F.toCNF)
  | .and φ ψ => QBF.and φ.toQBF ψ.toQBF

/-- Semantic agreement between `PEFormula.Eval` and `Cslib.Logic.PL.QBF.eval`. -/
theorem eval_toQBF_eq_true_iff (φ : PEFormula V) (σ : V → Bool) :
    φ.toQBF.eval σ = true ↔ φ.Eval σ := by
  induction φ with
  | cnf F =>
    simp [toQBF, ClauseSet.eval_toCNF_eq_true_iff]
  | ex X F =>
    simp only [toQBF, QBF.eval_exs_eq_true_iff, QBF.eval_ofCNF, ClauseSet.eval_toCNF_eq_true_iff,
      Finset.mem_toList, Eval, ExSat]
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp [toQBF, ih₁, ih₂]

/-- Free-variable agreement between `PEFormula.freeVars` and `Cslib.Logic.PL.QBF.freeVars`. -/
theorem freeVars_toQBF (φ : PEFormula V) : φ.toQBF.freeVars = φ.freeVars := by
  have hcnf : ∀ F : Formula V, (QBF.ofCNF F.toCNF).freeVars = formulaVars F := by
    intro F
    ext v
    simp only [QBF.mem_freeVars_ofCNF, CNF.mem_vars, mem_formulaVars, ClauseSet.toCNF,
      List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨c, ⟨C, hC, rfl⟩, b, hb⟩
      exact ⟨C, hC, b, Finset.mem_toList.1 hb⟩
    · rintro ⟨C, hC, b, hb⟩
      exact ⟨C.toList, ⟨C, hC, rfl⟩, b, Finset.mem_toList.2 hb⟩
  induction φ with
  | cnf F => exact hcnf F
  | ex X F =>
    simp only [toQBF, QBF.freeVars_exs, hcnf, Finset.toList_toFinset, freeVars_ex]
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp [toQBF, ih₁, ih₂]

end Decidable

end PEFormula

section RedundancyAndPQE

variable [DecidableEq V]

/-- The clauses `G` are **redundant** in `∃ X [F]` if `∃ X [F] ≡ ∃ X [F \ G]`
(Definition 8, `def:red_cls`). -/
def IsRedundant (X : Finset V) (F G : Formula V) : Prop :=
  (PEFormula.ex X F).Equiv (PEFormula.ex X (F \ G))

/-- The clauses `G` are redundant in `H ∧ ∃ X [F]`, i.e., `H ∧ ∃ X [F] ≡ H ∧ ∃ X [F \ G]`
(Proposition 2(b), `prop:main`). -/
def IsRedundantWith (X : Finset V) (F G H : Formula V) : Prop :=
  (PEFormula.and (.cnf H) (.ex X F)).Equiv (PEFormula.and (.cnf H) (.ex X (F \ G)))

/-- A formula `H` is a **solution to the PQE problem** of taking `G` out of `∃ X [F]` if
`∃ X [F] ≡ H ∧ ∃ X [F \ G]` (Definition 9, `def:pqe_prob`). -/
def IsPQESolution (X : Finset V) (F G H : Formula V) : Prop :=
  (PEFormula.ex X F).Equiv (PEFormula.and (.cnf H) (.ex X (F \ G)))

/-- Quantifier Elimination (QE) is the special case of PQE with `G = F`
(Definition 9, `def:pqe_prob`). -/
def IsQESolution (X : Finset V) (F H : Formula V) : Prop :=
  IsPQESolution X F F H

/-- Pointwise semantic characterization of `IsRedundant`. -/
theorem isRedundant_iff_eval {X : Finset V} {F G : Formula V} :
    IsRedundant X F G ↔ ∀ σ : V → Bool, ExSat X F σ ↔ ExSat X (F \ G) σ :=
  PEFormula.equiv_iff_eval

/-- Pointwise semantic characterization of `IsRedundantWith`. -/
theorem isRedundantWith_iff_eval {X : Finset V} {F G H : Formula V} :
    IsRedundantWith X F G H ↔
      ∀ σ : V → Bool, (H.Sat σ ∧ ExSat X F σ) ↔ (H.Sat σ ∧ ExSat X (F \ G) σ) :=
  PEFormula.equiv_iff_eval

/-- Pointwise semantic characterization of `IsPQESolution`. -/
theorem isPQESolution_iff_eval {X : Finset V} {F G H : Formula V} :
    IsPQESolution X F G H ↔ ∀ σ : V → Bool, ExSat X F σ ↔ H.Sat σ ∧ ExSat X (F \ G) σ :=
  PEFormula.equiv_iff_eval

/-- In the QE special case (`G = F`), `H` is a QE solution iff `∃ X [F] ≡ H`. -/
theorem isQESolution_iff {X : Finset V} {F H : Formula V} :
    IsQESolution X F H ↔ (PEFormula.ex X F).Equiv (.cnf H) := by
  rw [IsQESolution, isPQESolution_iff_eval, PEFormula.equiv_iff_eval]
  refine forall_congr' fun σ ↦ ?_
  have hemp : ExSat X (∅ : Formula V) σ := exSat_of_sat (sat_empty σ)
  simp [hemp]

/-- When `H` mentions no variables of `X` and `G` is disjoint from `H` (e.g. every clause of `G`
is quantified per Remark 1), redundancy of `G` in `H ∧ ∃ X [F]` coincides with redundancy of `G`
in `∃ X [F ∧ H]`. -/
theorem isRedundantWith_iff_isRedundant_union {X : Finset V} {F G H : Formula V}
    (hH : Disjoint (formulaVars H) X) (hGH : Disjoint G H) :
    IsRedundantWith X F G H ↔ IsRedundant X (F ∪ H) G := by
  rw [isRedundantWith_iff_eval, isRedundant_iff_eval]
  have hsdiff : (F ∪ H) \ G = (F \ G) ∪ H := by
    ext C
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hCF | hCH, hCG⟩
      · exact Or.inl ⟨hCF, hCG⟩
      · exact Or.inr hCH
    · rintro (⟨hCF, hCG⟩ | hCH)
      · exact ⟨Or.inl hCF, hCG⟩
      · exact ⟨Or.inr hCH, fun hCG ↦ Finset.disjoint_left.1 hGH hCG hCH⟩
  rw [hsdiff]
  refine forall_congr' fun σ ↦ ?_
  rw [and_exSat_iff_exSat_union hH, and_exSat_iff_exSat_union hH]

end RedundancyAndPQE

end Papers.arxiv_2303_14928

end
