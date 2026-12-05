module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu and Marijn J. H. Heule,
   "Exponential Separations Using Guarded Extension Variables", lipics-itcs-2023-101, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.101. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod

/-!
# Propositional Logic Preliminaries (Set-Based Clauses and CNFs)

Set-based propositional logic, subsumption, literal projection, partial assignments, restrictions,
and a semantic bridge to `Cslib.Logic.PL.CNF`, following Section 2.1 and Definition 34 of Yolcu
and Heule (*Exponential Separations Using Guarded Extension Variables*, LIPIcs ITCS 2023).

## Main definitions

* `LitSet`, `Clause`, `CNF`: finite literal sets, nontautological clauses, and finite CNFs built
  over `Cslib.Logic.PL.Literal`.
* `SubsumesClause`, `SubsumesCNF`, `CNF.disjClause`, `CNF.proj`: subsumption, clause-CNF
  disjunction, and projection onto a literal (Definition 34).
* `PartialAssign`, `Clause.negAssign`, `CNF.restrict`, `CNF.Satisfiable`, `CNF.Equisatisfiable`:
  partial truth assignments, restrictions, satisfiability, and redundancy.

## Main results

* `CNF.eval_restrict_iff`, `CNF.satisfiable_of_restrict_satisfiable`: semantics of restrictions.
* `CNF.satisfiable_toCslib_iff`: equivalence with `Cslib.Logic.PL.CNF.Satisfiable`.
-/

public section

namespace Papers.lipics_itcs_2023_101

open Cslib.Logic.PL

/-! ### Literals and Literal Sets -/

/-- A finite set of literals over variable type `V`. -/
public abbrev LitSet (V : Type*) : Type _ := Finset (Literal V)

/-- Negate a single literal. -/
@[expose] def litNeg {V : Type*} (l : Literal V) : Literal V :=
  Std.Sat.Literal.negate l

@[simp] theorem litNeg_mk {V : Type*} (v : V) (b : Bool) : litNeg (v, b) = (v, !b) := rfl

@[simp] theorem litNeg_fst {V : Type*} (l : Literal V) : (litNeg l).1 = l.1 := rfl

@[simp] theorem litNeg_snd {V : Type*} (l : Literal V) : (litNeg l).2 = !l.2 := rfl

@[simp] theorem litNeg_litNeg {V : Type*} (l : Literal V) : litNeg (litNeg l) = l := by
  obtain ⟨v, b⟩ := l
  simp [litNeg, Std.Sat.Literal.negate]

theorem litNeg_inj {V : Type*} : Function.Injective (@litNeg V) :=
  Function.LeftInverse.injective litNeg_litNeg

theorem litNeg_ne_self {V : Type*} (l : Literal V) : litNeg l ≠ l := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [litNeg, Std.Sat.Literal.negate]

theorem litNeg_eq_iff {V : Type*} {l m : Literal V} : litNeg l = m ↔ l = litNeg m := by
  constructor <;> rintro rfl <;> simp

/-- The set of variables appearing in a finite set of literals. -/
def LitSet.vars {V : Type*} [DecidableEq V] (L : LitSet V) : Finset V :=
  L.image Prod.fst

@[simp] theorem LitSet.mem_vars {V : Type*} [DecidableEq V] {L : LitSet V} {v : V} :
    v ∈ L.vars ↔ ∃ b : Bool, (v, b) ∈ L := by
  simp only [LitSet.vars, Finset.mem_image, Prod.exists]
  exact ⟨fun ⟨_, b, h, hv⟩ => hv ▸ ⟨b, h⟩, fun ⟨b, h⟩ => ⟨v, b, h, rfl⟩⟩

theorem LitSet.vars_mono {V : Type*} [DecidableEq V] {L₁ L₂ : LitSet V} (h : L₁ ⊆ L₂) :
    L₁.vars ⊆ L₂.vars :=
  Finset.image_subset_image h

@[simp] theorem LitSet.vars_empty {V : Type*} [DecidableEq V] :
    (∅ : LitSet V).vars = ∅ := by
  simp [LitSet.vars]

@[simp] theorem LitSet.vars_union {V : Type*} [DecidableEq V] (L₁ L₂ : LitSet V) :
    (L₁ ∪ L₂).vars = L₁.vars ∪ L₂.vars := by
  simp [LitSet.vars, Finset.image_union]

/-- The set of negated literals `L̄ = { l̄ | l ∈ L }`. -/
def LitSet.neg {V : Type*} [DecidableEq V] (L : LitSet V) : LitSet V :=
  L.image litNeg

@[simp] theorem LitSet.mem_neg {V : Type*} [DecidableEq V] {L : LitSet V} {l : Literal V} :
    l ∈ L.neg ↔ litNeg l ∈ L := by
  simp only [LitSet.neg, Finset.mem_image]
  exact ⟨fun ⟨m, hm, h⟩ => h ▸ by simpa using hm, fun h => ⟨litNeg l, h, litNeg_litNeg l⟩⟩

@[simp] theorem LitSet.neg_empty {V : Type*} [DecidableEq V] : (∅ : LitSet V).neg = ∅ := by
  simp [LitSet.neg]

@[simp] theorem LitSet.neg_neg {V : Type*} [DecidableEq V] (L : LitSet V) : L.neg.neg = L := by
  ext l; simp

theorem LitSet.neg_mono {V : Type*} [DecidableEq V] {L₁ L₂ : LitSet V} (h : L₁ ⊆ L₂) :
    L₁.neg ⊆ L₂.neg :=
  Finset.image_subset_image h

@[simp] theorem LitSet.vars_neg {V : Type*} [DecidableEq V] (L : LitSet V) :
    L.neg.vars = L.vars := by
  ext v
  simp only [LitSet.mem_vars, LitSet.mem_neg, litNeg_mk]
  exact ⟨fun ⟨b, hb⟩ => ⟨!b, hb⟩, fun ⟨b, hb⟩ => ⟨!b, by simpa using hb⟩⟩

/-- A finite set of literals is tautological if it contains a complementary pair `l` and `l̄`. -/
@[expose] def IsTautological {V : Type*} (L : LitSet V) : Prop :=
  ∃ l ∈ L, litNeg l ∈ L

instance instDecidableIsTautological {V : Type*} [DecidableEq V] (L : LitSet V) :
    Decidable (IsTautological L) :=
  inferInstanceAs (Decidable (∃ l ∈ L, litNeg l ∈ L))

theorem isTautological_mono {V : Type*} {L₁ L₂ : LitSet V} (hsub : L₁ ⊆ L₂)
    (ht : IsTautological L₁) : IsTautological L₂ := by
  obtain ⟨l, hl, hnl⟩ := ht
  exact ⟨l, hsub hl, hsub hnl⟩

theorem not_isTautological_subset {V : Type*} {L₁ L₂ : LitSet V} (hsub : L₁ ⊆ L₂)
    (hnt : ¬ IsTautological L₂) : ¬ IsTautological L₁ :=
  fun ht => hnt (isTautological_mono hsub ht)

theorem isTautological_union_of_nontaut {V : Type*} [DecidableEq V] {L₁ L₂ : LitSet V}
    (h₁ : ¬ IsTautological L₁) (h₂ : ¬ IsTautological L₂) :
    IsTautological (L₁ ∪ L₂) ↔ ∃ l ∈ L₁, litNeg l ∈ L₂ := by
  constructor
  · rintro ⟨l, hl, hnl⟩
    rcases Finset.mem_union.1 hl with h1 | h1 <;> rcases Finset.mem_union.1 hnl with h2 | h2
    · exact absurd ⟨l, h1, h2⟩ h₁
    · exact ⟨l, h1, h2⟩
    · exact ⟨litNeg l, h2, by simpa using h1⟩
    · exact absurd ⟨l, h1, h2⟩ h₂
  · rintro ⟨l, h1, h2⟩
    exact ⟨l, Finset.mem_union_left _ h1, Finset.mem_union_right _ h2⟩

theorem not_isTautological_union_of_disjoint_vars {V : Type*} [DecidableEq V] {L₁ L₂ : LitSet V}
    (h₁ : ¬ IsTautological L₁) (h₂ : ¬ IsTautological L₂)
    (hdisj : Disjoint L₁.vars L₂.vars) : ¬ IsTautological (L₁ ∪ L₂) := by
  rw [isTautological_union_of_nontaut h₁ h₂]
  rintro ⟨⟨v, b⟩, hv1, hv2⟩
  exact Finset.disjoint_left.1 hdisj (LitSet.mem_vars.2 ⟨b, hv1⟩) (LitSet.mem_vars.2 ⟨!b, hv2⟩)

/-! ### Clauses and CNFs -/

/-- A **clause** is a finite nontautological set of literals (Section 2.1). -/
@[ext]
structure Clause (V : Type*) where
  /-- The underlying finite set of literals. -/
  lits : LitSet V
  /-- No complementary pair of literals occurs in the clause. -/
  nontaut : ¬ IsTautological lits

/-- A **CNF formula** is a finite set of clauses (Section 2.1). -/
public abbrev CNF (V : Type*) : Type _ := Finset (Clause V)

instance instDecidableEqClause {V : Type*} [DecidableEq V] : DecidableEq (Clause V) :=
  fun c d => decidable_of_iff (c.lits = d.lits) Clause.ext_iff.symm

/-- The empty clause `⊥`. -/
def Clause.empty {V : Type*} : Clause V :=
  ⟨∅, fun ⟨_, hl, _⟩ => by simp at hl⟩

@[simp] theorem Clause.lits_empty {V : Type*} : (Clause.empty : Clause V).lits = ∅ := by
  simp [Clause.empty]

theorem Clause.eq_empty_iff {V : Type*} {C : Clause V} : C = Clause.empty ↔ C.lits = ∅ := by
  rw [Clause.ext_iff, Clause.lits_empty]

/-- A singleton unit clause `{l}`. -/
def Clause.unit {V : Type*} (l : Literal V) : Clause V :=
  ⟨{l}, fun ⟨m, hm, hnm⟩ => by
    simp only [Finset.mem_singleton] at hm hnm
    subst hm
    exact litNeg_ne_self m hnm⟩

@[simp] theorem Clause.lits_unit {V : Type*} (l : Literal V) :
    (Clause.unit l).lits = {l} := by
  simp [Clause.unit]

theorem Clause.unit_inj {V : Type*} : Function.Injective (@Clause.unit V) := by
  intro l₁ l₂ h
  have := congrArg Clause.lits h
  simpa using this

/-- A binary clause `{l₁, l₂}` when `l₁ ≠ litNeg l₂`. -/
def Clause.pair {V : Type*} [DecidableEq V] (l₁ l₂ : Literal V) (h : l₁ ≠ litNeg l₂) : Clause V :=
  ⟨{l₁, l₂}, by
    rintro ⟨m, hm, hnm⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm hnm
    rcases hm with rfl | rfl <;> rcases hnm with h1 | h1
    · exact litNeg_ne_self _ h1
    · exact h (litNeg_eq_iff.1 h1)
    · exact h h1.symm
    · exact litNeg_ne_self _ h1⟩

@[simp] theorem Clause.lits_pair {V : Type*} [DecidableEq V] (l₁ l₂ : Literal V)
    (h : l₁ ≠ litNeg l₂) : (Clause.pair l₁ l₂ h).lits = {l₁, l₂} := by
  simp [Clause.pair]

/-- A subset of a clause's literals is again a clause. -/
def Clause.subclause {V : Type*} (C : Clause V) (L : LitSet V) (h : L ⊆ C.lits) : Clause V :=
  ⟨L, not_isTautological_subset h C.nontaut⟩

@[simp] theorem Clause.lits_subclause {V : Type*} (C : Clause V) (L : LitSet V)
    (h : L ⊆ C.lits) : (C.subclause L h).lits = L := by
  simp [Clause.subclause]

/-- Remove a literal from a clause. -/
def Clause.erase {V : Type*} [DecidableEq V] (C : Clause V) (l : Literal V) : Clause V :=
  C.subclause (C.lits.erase l) (Finset.erase_subset l C.lits)

@[simp] theorem Clause.lits_erase {V : Type*} [DecidableEq V] (C : Clause V) (l : Literal V) :
    (C.erase l).lits = C.lits.erase l := by
  simp [Clause.erase]

/-- Remove a set of literals from a clause. -/
def Clause.sdiff {V : Type*} [DecidableEq V] (C : Clause V) (L : LitSet V) : Clause V :=
  C.subclause (C.lits \ L) Finset.sdiff_subset

@[simp] theorem Clause.lits_sdiff {V : Type*} [DecidableEq V] (C : Clause V) (L : LitSet V) :
    (C.sdiff L).lits = C.lits \ L := by
  simp [Clause.sdiff]

/-- Disjoin two clauses whose union of literals is nontautological. -/
def Clause.disj {V : Type*} [DecidableEq V] (C D : Clause V)
    (h : ¬ IsTautological (C.lits ∪ D.lits)) : Clause V :=
  ⟨C.lits ∪ D.lits, h⟩

@[simp] theorem Clause.lits_disj {V : Type*} [DecidableEq V] (C D : Clause V)
    (h : ¬ IsTautological (C.lits ∪ D.lits)) : (C.disj D h).lits = C.lits ∪ D.lits := by
  simp [Clause.disj]

/-- Insert a literal whose negation is not in `C`. -/
def Clause.cons {V : Type*} [DecidableEq V] (l : Literal V) (C : Clause V)
    (h : litNeg l ∉ C.lits) : Clause V :=
  ⟨insert l C.lits, by
    rintro ⟨m, hm, hnm⟩
    rcases Finset.mem_insert.1 hm with rfl | hm <;> rcases Finset.mem_insert.1 hnm with h1 | h1
    · exact litNeg_ne_self _ h1
    · exact h h1
    · exact h (by simpa [litNeg_eq_iff.1 h1] using hm)
    · exact C.nontaut ⟨m, hm, h1⟩⟩

@[simp] theorem Clause.lits_cons {V : Type*} [DecidableEq V] (l : Literal V) (C : Clause V)
    (h : litNeg l ∉ C.lits) : (C.cons l h).lits = insert l C.lits := by
  simp [Clause.cons]

/-- Variables occurring in a clause. -/
def Clause.vars {V : Type*} [DecidableEq V] (C : Clause V) : Finset V :=
  C.lits.vars

@[simp] theorem Clause.mem_vars {V : Type*} [DecidableEq V] {C : Clause V} {v : V} :
    v ∈ C.vars ↔ ∃ b : Bool, (v, b) ∈ C.lits :=
  LitSet.mem_vars

@[simp] theorem Clause.vars_empty {V : Type*} [DecidableEq V] :
    (Clause.empty : Clause V).vars = ∅ := by
  ext v; simp

@[simp] theorem Clause.vars_unit {V : Type*} [DecidableEq V] (l : Literal V) :
    (Clause.unit l).vars = {l.1} := by
  ext v
  obtain ⟨u, b⟩ := l
  simp only [Clause.mem_vars, Clause.lits_unit, Finset.mem_singleton, Prod.mk.injEq]
  exact ⟨fun ⟨_, hv, _⟩ => hv, fun hv => hv ▸ ⟨b, rfl, rfl⟩⟩

theorem Clause.vars_mono {V : Type*} [DecidableEq V] {C D : Clause V} (h : C.lits ⊆ D.lits) :
    C.vars ⊆ D.vars :=
  LitSet.vars_mono h

/-- Variables occurring in a CNF formula `var(Γ)`. -/
def CNF.vars {V : Type*} [DecidableEq V] (Γ : CNF V) : Finset V :=
  Γ.biUnion Clause.vars

@[simp] theorem CNF.mem_vars {V : Type*} [DecidableEq V] {Γ : CNF V} {v : V} :
    v ∈ Γ.vars ↔ ∃ C ∈ Γ, v ∈ C.vars := by
  simp [CNF.vars]

theorem CNF.vars_mono {V : Type*} [DecidableEq V] {Γ Δ : CNF V} (h : Γ ⊆ Δ) :
    Γ.vars ⊆ Δ.vars :=
  Finset.biUnion_subset_biUnion_of_subset_left Clause.vars h

@[simp] theorem CNF.vars_empty {V : Type*} [DecidableEq V] : (∅ : CNF V).vars = ∅ := by
  simp [CNF.vars]

@[simp] theorem CNF.vars_singleton {V : Type*} [DecidableEq V] (C : Clause V) :
    ({C} : CNF V).vars = C.vars := by
  simp [CNF.vars]

@[simp] theorem CNF.vars_union {V : Type*} [DecidableEq V] (Γ Δ : CNF V) :
    (Γ ∪ Δ).vars = Γ.vars ∪ Δ.vars := by
  ext v; simp [CNF.mem_vars, or_and_right, exists_or]

@[simp] theorem CNF.vars_insert {V : Type*} [DecidableEq V] (C : Clause V) (Γ : CNF V) :
    (insert C Γ).vars = C.vars ∪ Γ.vars := by
  ext v; simp [CNF.mem_vars]

/-- Clause `C` subsumes clause `D` (`C ⊒ D`) if `C ⊆ D` (Section 2.1). -/
def SubsumesClause {V : Type*} (C D : Clause V) : Prop :=
  C.lits ⊆ D.lits

theorem subsumesClause_iff {V : Type*} {C D : Clause V} :
    SubsumesClause C D ↔ C.lits ⊆ D.lits := Iff.rfl

/-- CNF `Γ` subsumes CNF `Δ` (`Γ ⊒ Δ`) if every clause in `Δ` is subsumed by some clause in `Γ`
(Section 2.1). -/
def SubsumesCNF {V : Type*} (Γ Δ : CNF V) : Prop :=
  ∀ D ∈ Δ, ∃ C ∈ Γ, SubsumesClause C D

theorem subsumesCNF_iff {V : Type*} {Γ Δ : CNF V} :
    SubsumesCNF Γ Δ ↔ ∀ D ∈ Δ, ∃ C ∈ Γ, SubsumesClause C D := Iff.rfl

theorem subsumesCNF_refl {V : Type*} (Γ : CNF V) : SubsumesCNF Γ Γ :=
  fun D hD => ⟨D, hD, Finset.Subset.rfl⟩

theorem subsumesCNF_trans {V : Type*} {Γ Δ Θ : CNF V}
    (h1 : SubsumesCNF Γ Δ) (h2 : SubsumesCNF Δ Θ) : SubsumesCNF Γ Θ := by
  intro E hE
  obtain ⟨D, hD, hDE⟩ := h2 E hE
  obtain ⟨C, hC, hCD⟩ := h1 D hD
  exact ⟨C, hC, hCD.trans hDE⟩

theorem subsumesCNF_of_subset {V : Type*} {Γ Δ : CNF V} (h : Δ ⊆ Γ) : SubsumesCNF Γ Δ :=
  fun D hD => ⟨D, h hD, Finset.Subset.rfl⟩

theorem subsumesCNF_union_right {V : Type*} [DecidableEq V] {Γ Δ₁ Δ₂ : CNF V}
    (h1 : SubsumesCNF Γ Δ₁) (h2 : SubsumesCNF Γ Δ₂) : SubsumesCNF Γ (Δ₁ ∪ Δ₂) := by
  intro D hD
  rcases Finset.mem_union.1 hD with h | h
  · exact h1 D h
  · exact h2 D h

theorem subsumesCNF_mono_left {V : Type*} {Γ₁ Γ₂ Δ : CNF V} (hsub : Γ₁ ⊆ Γ₂)
    (h : SubsumesCNF Γ₁ Δ) : SubsumesCNF Γ₂ Δ := by
  intro D hD
  obtain ⟨C, hC, hCD⟩ := h D hD
  exact ⟨C, hsub hC, hCD⟩

/-- Disjunction of a clause `C` and a CNF `Δ`:
`C ∨ Δ = { C ∪ D | D ∈ Δ and C ∪ D is nontautological }` (Section 2.1). -/
def CNF.disjClause {V : Type*} [DecidableEq V] (C : Clause V) (Δ : CNF V) : CNF V :=
  Δ.biUnion fun D =>
    if h : ¬ IsTautological (C.lits ∪ D.lits) then {⟨C.lits ∪ D.lits, h⟩} else ∅

theorem CNF.mem_disjClause {V : Type*} [DecidableEq V] {C E : Clause V} {Δ : CNF V} :
    E ∈ CNF.disjClause C Δ ↔ ∃ D ∈ Δ, E.lits = C.lits ∪ D.lits := by
  simp only [CNF.disjClause, Finset.mem_biUnion]
  constructor
  · rintro ⟨D, hD, hE⟩
    by_cases hnt : ¬ IsTautological (C.lits ∪ D.lits)
    · rw [dite_eq_left hnt] at hE
      rw [Finset.mem_singleton] at hE
      exact ⟨D, hD, by rw [hE]⟩
    · rw [dite_eq_right hnt] at hE
      simp at hE
  · rintro ⟨D, hD, hE⟩
    refine ⟨D, hD, ?_⟩
    have hnt : ¬ IsTautological (C.lits ∪ D.lits) := hE ▸ E.nontaut
    rw [dite_eq_left hnt, Finset.mem_singleton]
    exact Clause.ext hE

/-- Projection of a CNF `Γ` onto a literal `p`:
`proj_p(Γ) = { C \ {p} | C ∈ Γ and p ∈ C }` (Definition 34). -/
def CNF.proj {V : Type*} [DecidableEq V] (p : Literal V) (Γ : CNF V) : CNF V :=
  (Γ.filter fun C => p ∈ C.lits).image fun C => C.erase p

theorem CNF.mem_proj {V : Type*} [DecidableEq V] {p : Literal V} {Γ : CNF V} {D : Clause V} :
    D ∈ CNF.proj p Γ ↔ ∃ C ∈ Γ, p ∈ C.lits ∧ C.erase p = D := by
  simp only [CNF.proj, Finset.mem_image, Finset.mem_filter, and_assoc]

theorem CNF.vars_proj_subset {V : Type*} [DecidableEq V] (p : Literal V) (Γ : CNF V) :
    (CNF.proj p Γ).vars ⊆ Γ.vars := by
  intro v hv
  obtain ⟨D, hD, hvD⟩ := CNF.mem_vars.1 hv
  obtain ⟨C, hC, -, rfl⟩ := CNF.mem_proj.1 hD
  exact CNF.mem_vars.2 ⟨C, hC, Clause.vars_mono (Finset.erase_subset p C.lits) hvD⟩

/-- Relabel variables of a clause along an injection. -/
def Clause.relabel {V W : Type*} [DecidableEq W] (f : V → W) (hf : Function.Injective f)
    (C : Clause V) : Clause W :=
  ⟨C.lits.image (Prod.map f id), by
    rintro ⟨⟨w, b⟩, h1, h2⟩
    simp only [Finset.mem_image, litNeg_mk, Prod.exists, Prod.map_apply, id_eq,
      Prod.mk.injEq] at h1 h2
    obtain ⟨v₁, b₁, hv1, rfl, rfl⟩ := h1
    obtain ⟨v₂, b₂, hv2, hfv, hb⟩ := h2
    have hveq : v₂ = v₁ := hf hfv
    subst hveq
    exact C.nontaut ⟨(v₂, b₁), hv1, by simpa [litNeg, Std.Sat.Literal.negate, hb] using hv2⟩⟩

@[simp] theorem Clause.lits_relabel {V W : Type*} [DecidableEq W] (f : V → W)
    (hf : Function.Injective f) (C : Clause V) :
    (C.relabel f hf).lits = C.lits.image (Prod.map f id) := by
  simp [Clause.relabel]

/-- Relabel variables of a CNF along an injection. -/
def CNF.relabel {V W : Type*} [DecidableEq W] (f : V → W) (hf : Function.Injective f)
    (Γ : CNF V) : CNF W :=
  Γ.image (Clause.relabel f hf)

theorem CNF.mem_relabel {V W : Type*} [DecidableEq W] {f : V → W} {hf : Function.Injective f}
    {Γ : CNF V} {D : Clause W} :
    D ∈ CNF.relabel f hf Γ ↔ ∃ C ∈ Γ, C.relabel f hf = D := by
  simp [CNF.relabel]

@[simp] theorem CNF.relabel_empty {V W : Type*} [DecidableEq W] (f : V → W)
    (hf : Function.Injective f) : CNF.relabel f hf ∅ = ∅ := by
  simp [CNF.relabel]

@[simp] theorem CNF.relabel_insert {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V → W)
    (hf : Function.Injective f) (C : Clause V) (Γ : CNF V) :
    CNF.relabel f hf (insert C Γ) = insert (C.relabel f hf) (CNF.relabel f hf Γ) := by
  simp [CNF.relabel]

@[simp] theorem CNF.relabel_union {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V → W)
    (hf : Function.Injective f) (Γ Δ : CNF V) :
    CNF.relabel f hf (Γ ∪ Δ) = CNF.relabel f hf Γ ∪ CNF.relabel f hf Δ := by
  simp [CNF.relabel, Finset.image_union]

/-! ### Partial and Total Assignments, Satisfaction, and Restrictions -/

/-- A partial assignment `α : V → Option Bool` (Section 2.1). -/
public abbrev PartialAssign (V : Type*) : Type _ := V → Option Bool

/-- The empty partial assignment. -/
def PartialAssign.empty {V : Type*} : PartialAssign V := fun _ => none

@[simp] theorem PartialAssign.empty_apply {V : Type*} (v : V) :
    (PartialAssign.empty : PartialAssign V) v = none := by
  simp [PartialAssign.empty]

/-- Convert a total assignment `σ : V → Bool` to a partial assignment. -/
def PartialAssign.ofTotal {V : Type*} (σ : V → Bool) : PartialAssign V :=
  fun v => some (σ v)

@[simp] theorem PartialAssign.ofTotal_apply {V : Type*} (σ : V → Bool) (v : V) :
    PartialAssign.ofTotal σ v = some (σ v) := by
  simp [PartialAssign.ofTotal]

/-- `α` satisfies literal `l` (`α(l) = 1`). -/
def PartialAssign.SatisfiesLit {V : Type*} (α : PartialAssign V) (l : Literal V) : Prop :=
  α l.1 = some l.2

theorem PartialAssign.satisfiesLit_iff {V : Type*} {α : PartialAssign V} {l : Literal V} :
    α.SatisfiesLit l ↔ α l.1 = some l.2 := Iff.rfl

/-- `α` falsifies literal `l` (`α(l) = 0`). -/
def PartialAssign.FalsifiesLit {V : Type*} (α : PartialAssign V) (l : Literal V) : Prop :=
  α l.1 = some (!l.2)

theorem PartialAssign.falsifiesLit_iff {V : Type*} {α : PartialAssign V} {l : Literal V} :
    α.FalsifiesLit l ↔ α l.1 = some (!l.2) := Iff.rfl

theorem PartialAssign.satisfiesLit_litNeg {V : Type*} {α : PartialAssign V} {l : Literal V} :
    α.SatisfiesLit (litNeg l) ↔ α.FalsifiesLit l := Iff.rfl

theorem PartialAssign.falsifiesLit_litNeg {V : Type*} {α : PartialAssign V} {l : Literal V} :
    α.FalsifiesLit (litNeg l) ↔ α.SatisfiesLit l := by
  simp [PartialAssign.FalsifiesLit, PartialAssign.SatisfiesLit]

/-- `α` satisfies a literal set `L` if it satisfies some literal `l ∈ L`. -/
def PartialAssign.SatisfiesLitSet {V : Type*} (α : PartialAssign V) (L : LitSet V) : Prop :=
  ∃ l ∈ L, α.SatisfiesLit l

theorem PartialAssign.satisfiesLitSet_iff {V : Type*} {α : PartialAssign V} {L : LitSet V} :
    α.SatisfiesLitSet L ↔ ∃ l ∈ L, α.SatisfiesLit l := Iff.rfl

/-- `α` satisfies a clause `C` if it satisfies some literal `l ∈ C`. -/
def PartialAssign.SatisfiesClause {V : Type*} (α : PartialAssign V) (C : Clause V) : Prop :=
  α.SatisfiesLitSet C.lits

theorem PartialAssign.satisfiesClause_iff {V : Type*} {α : PartialAssign V} {C : Clause V} :
    α.SatisfiesClause C ↔ ∃ l ∈ C.lits, α.SatisfiesLit l := Iff.rfl

@[simp] theorem PartialAssign.not_satisfiesClause_empty {V : Type*} (α : PartialAssign V) :
    ¬ α.SatisfiesClause Clause.empty := by
  rw [PartialAssign.satisfiesClause_iff]
  rintro ⟨_, hl, _⟩
  simp at hl

/-- `α` satisfies a CNF `Γ` if it satisfies every clause `C ∈ Γ`. -/
def PartialAssign.SatisfiesCNF {V : Type*} (α : PartialAssign V) (Γ : CNF V) : Prop :=
  ∀ C ∈ Γ, α.SatisfiesClause C

theorem PartialAssign.satisfiesCNF_iff {V : Type*} {α : PartialAssign V} {Γ : CNF V} :
    α.SatisfiesCNF Γ ↔ ∀ C ∈ Γ, α.SatisfiesClause C := Iff.rfl

/-- `α` extends `β` as a partial assignment (`β ⊆ α`). -/
def PartialAssign.Extends {V : Type*} (α β : PartialAssign V) : Prop :=
  ∀ v b, β v = some b → α v = some b

theorem PartialAssign.extends_iff {V : Type*} {α β : PartialAssign V} :
    α.Extends β ↔ ∀ v b, β v = some b → α v = some b := Iff.rfl

theorem PartialAssign.extends_refl {V : Type*} (α : PartialAssign V) : α.Extends α :=
  fun _ _ h => h

theorem PartialAssign.extends_trans {V : Type*} {α β γ : PartialAssign V}
    (h1 : α.Extends β) (h2 : β.Extends γ) : α.Extends γ :=
  fun v b h => h1 v b (h2 v b h)

theorem PartialAssign.satisfiesLitSet_mono {V : Type*} {α β : PartialAssign V} {L : LitSet V}
    (h : α.Extends β) (hβ : β.SatisfiesLitSet L) : α.SatisfiesLitSet L := by
  obtain ⟨l, hl, hsat⟩ := hβ
  exact ⟨l, hl, h l.1 l.2 hsat⟩

theorem PartialAssign.satisfiesCNF_mono {V : Type*} {α β : PartialAssign V} {Γ : CNF V}
    (h : α.Extends β) (hβ : β.SatisfiesCNF Γ) : α.SatisfiesCNF Γ :=
  fun C hC => PartialAssign.satisfiesLitSet_mono h (hβ C hC)

/-- A total assignment `σ` satisfies a literal set `L`. -/
def TotalSatisfiesLitSet {V : Type*} (σ : V → Bool) (L : LitSet V) : Prop :=
  (PartialAssign.ofTotal σ).SatisfiesLitSet L

theorem totalSatisfiesLitSet_iff {V : Type*} {σ : V → Bool} {L : LitSet V} :
    TotalSatisfiesLitSet σ L ↔ ∃ l ∈ L, σ l.1 = l.2 := by
  simp [TotalSatisfiesLitSet, PartialAssign.SatisfiesLitSet, PartialAssign.SatisfiesLit]

/-- A total assignment `σ` satisfies a clause `C`. -/
def TotalSatisfiesClause {V : Type*} (σ : V → Bool) (C : Clause V) : Prop :=
  (PartialAssign.ofTotal σ).SatisfiesClause C

theorem totalSatisfiesClause_iff {V : Type*} {σ : V → Bool} {C : Clause V} :
    TotalSatisfiesClause σ C ↔ ∃ l ∈ C.lits, σ l.1 = l.2 := by
  simp [TotalSatisfiesClause, PartialAssign.SatisfiesClause, PartialAssign.SatisfiesLitSet,
    PartialAssign.SatisfiesLit]

/-- A total assignment `σ` satisfies a CNF `Γ`. -/
def TotalSatisfiesCNF {V : Type*} (σ : V → Bool) (Γ : CNF V) : Prop :=
  (PartialAssign.ofTotal σ).SatisfiesCNF Γ

theorem totalSatisfiesCNF_iff {V : Type*} {σ : V → Bool} {Γ : CNF V} :
    TotalSatisfiesCNF σ Γ ↔ ∀ C ∈ Γ, TotalSatisfiesClause σ C := Iff.rfl

/-- A CNF `Γ` is satisfiable if some total assignment satisfies it. -/
def CNF.Satisfiable {V : Type*} (Γ : CNF V) : Prop :=
  ∃ σ : V → Bool, TotalSatisfiesCNF σ Γ

theorem CNF.satisfiable_iff {V : Type*} {Γ : CNF V} :
    CNF.Satisfiable Γ ↔ ∃ σ : V → Bool, TotalSatisfiesCNF σ Γ := Iff.rfl

/-- Logical implication `Γ ⊨ L` for a literal set `L`. -/
def CNF.EntailsLitSet {V : Type*} (Γ : CNF V) (L : LitSet V) : Prop :=
  ∀ σ : V → Bool, TotalSatisfiesCNF σ Γ → TotalSatisfiesLitSet σ L

theorem CNF.entailsLitSet_iff {V : Type*} {Γ : CNF V} {L : LitSet V} :
    CNF.EntailsLitSet Γ L ↔ ∀ σ : V → Bool, TotalSatisfiesCNF σ Γ → TotalSatisfiesLitSet σ L :=
  Iff.rfl

/-- Logical implication `Γ ⊨ Δ` for a CNF `Δ`. -/
def CNF.EntailsCNF {V : Type*} (Γ Δ : CNF V) : Prop :=
  ∀ D ∈ Δ, CNF.EntailsLitSet Γ D.lits

theorem CNF.entailsCNF_iff {V : Type*} {Γ Δ : CNF V} :
    CNF.EntailsCNF Γ Δ ↔ ∀ D ∈ Δ, CNF.EntailsLitSet Γ D.lits := Iff.rfl

/-- Equisatisfiability `Γ ≡_sat Δ` (Section 2.1). -/
def CNF.Equisatisfiable {V : Type*} (Γ Δ : CNF V) : Prop :=
  CNF.Satisfiable Γ ↔ CNF.Satisfiable Δ

theorem CNF.equisatisfiable_iff {V : Type*} {Γ Δ : CNF V} :
    CNF.Equisatisfiable Γ Δ ↔ (CNF.Satisfiable Γ ↔ CNF.Satisfiable Δ) := Iff.rfl

/-- A clause `C` is redundant w.r.t. `Γ` if `Γ \ {C} ≡_sat Γ ≡_sat Γ ∪ {C}` (Section 2.1). -/
def CNF.Redundant {V : Type*} [DecidableEq V] (Γ : CNF V) (C : Clause V) : Prop :=
  CNF.Equisatisfiable (Γ.erase C) Γ ∧ CNF.Equisatisfiable Γ (insert C Γ)

theorem CNF.redundant_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {C : Clause V} :
    CNF.Redundant Γ C ↔
      CNF.Equisatisfiable (Γ.erase C) Γ ∧ CNF.Equisatisfiable Γ (insert C Γ) := Iff.rfl

theorem CNF.satisfiable_mono {V : Type*} {Γ Δ : CNF V} (h : Γ ⊆ Δ) (hΔ : CNF.Satisfiable Δ) :
    CNF.Satisfiable Γ := by
  obtain ⟨σ, hσ⟩ := hΔ
  exact ⟨σ, fun C hC => hσ C (h hC)⟩

theorem CNF.not_satisfiable_of_empty_mem {V : Type*} {Γ : CNF V} (h : Clause.empty ∈ Γ) :
    ¬ CNF.Satisfiable Γ := by
  rintro ⟨σ, hσ⟩
  obtain ⟨l, hl, _⟩ := hσ Clause.empty h
  simp at hl

/-- Extend any partial assignment `α` to a total assignment (defaulting unassigned vars to
`false`). -/
def PartialAssign.toTotal {V : Type*} (α : PartialAssign V) : V → Bool :=
  fun v => (α v).getD false

theorem PartialAssign.ofTotal_toTotal_extends {V : Type*} (α : PartialAssign V) :
    (PartialAssign.ofTotal α.toTotal).Extends α := by
  intro v b h
  simp [PartialAssign.ofTotal, PartialAssign.toTotal, h]

theorem CNF.satisfiable_of_partialAssign {V : Type*} {Γ : CNF V} {α : PartialAssign V}
    (h : α.SatisfiesCNF Γ) : CNF.Satisfiable Γ :=
  ⟨α.toTotal, PartialAssign.satisfiesCNF_mono α.ofTotal_toTotal_extends h⟩

/-- The minimal partial assignment `C̄` falsifying all literals of a clause `C` (Section 2.1). -/
def Clause.negAssign {V : Type*} [DecidableEq V] (C : Clause V) : PartialAssign V :=
  fun v =>
    if (v, true) ∈ C.lits then some false
    else if (v, false) ∈ C.lits then some true
    else none

theorem Clause.negAssign_apply_eq_some_iff {V : Type*} [DecidableEq V] (C : Clause V)
    (v : V) (b : Bool) : C.negAssign v = some b ↔ (v, !b) ∈ C.lits := by
  unfold Clause.negAssign
  cases b
  · split_ifs with h1 h2 <;> simp [h1]
  · split_ifs with h1 h2
    · simp only [Option.some.injEq, Bool.false_eq_true, Bool.not_true, false_iff]
      intro hfalse
      exact C.nontaut ⟨(v, true), h1, hfalse⟩
    · simp [h2]
    · simp [h2]

theorem Clause.negAssign_satisfiesLit_iff {V : Type*} [DecidableEq V] (C : Clause V)
    (l : Literal V) : C.negAssign.SatisfiesLit l ↔ litNeg l ∈ C.lits := by
  obtain ⟨v, b⟩ := l
  exact C.negAssign_apply_eq_some_iff v b

theorem Clause.negAssign_falsifiesLit_iff {V : Type*} [DecidableEq V] (C : Clause V)
    (l : Literal V) : C.negAssign.FalsifiesLit l ↔ l ∈ C.lits := by
  obtain ⟨v, b⟩ := l
  simpa [PartialAssign.FalsifiesLit] using C.negAssign_apply_eq_some_iff v (!b)

/-- Restriction of a literal set `L` under partial assignment `α`: drop falsified literals. -/
def LitSet.restrict {V : Type*} (α : PartialAssign V) (L : LitSet V) : LitSet V :=
  L.filter fun l => decide (α l.1 ≠ some (!l.2))

@[simp] theorem LitSet.mem_restrict {V : Type*} {α : PartialAssign V} {L : LitSet V}
    {l : Literal V} : l ∈ LitSet.restrict α L ↔ l ∈ L ∧ ¬ α.FalsifiesLit l := by
  simp [LitSet.restrict, PartialAssign.FalsifiesLit]

/-- Restriction of a clause `C` under `α` (intended when `¬ α.SatisfiesClause C`). -/
def Clause.restrict {V : Type*} (α : PartialAssign V) (C : Clause V) : Clause V :=
  C.subclause (LitSet.restrict α C.lits) (Finset.filter_subset _ _)

@[simp] theorem Clause.lits_restrict {V : Type*} (α : PartialAssign V) (C : Clause V) :
    (C.restrict α).lits = LitSet.restrict α C.lits :=
  Clause.lits_subclause C (LitSet.restrict α C.lits) (Finset.filter_subset _ _)

theorem Clause.mem_restrict {V : Type*} {α : PartialAssign V} {C : Clause V} {l : Literal V} :
    l ∈ (C.restrict α).lits ↔ l ∈ C.lits ∧ ¬ α.FalsifiesLit l := by
  rw [Clause.lits_restrict, LitSet.mem_restrict]

@[simp] theorem Clause.restrict_empty {V : Type*} (α : PartialAssign V) :
    (Clause.empty : Clause V).restrict α = Clause.empty := by
  ext l; simp

/-- Restriction of a CNF `Γ` under `α`:
`Γ|_α = { C|_α | C ∈ Γ and α ⊭ C }` (Section 2.1). -/
noncomputable def CNF.restrict {V : Type*} [DecidableEq V] (α : PartialAssign V) (Γ : CNF V) :
    CNF V := by
  classical
  exact (Γ.filter fun C => ¬ α.SatisfiesClause C).image (Clause.restrict α)

theorem CNF.mem_restrict {V : Type*} [DecidableEq V] {α : PartialAssign V} {Γ : CNF V}
    {D : Clause V} :
    D ∈ CNF.restrict α Γ ↔ ∃ C ∈ Γ, ¬ α.SatisfiesClause C ∧ C.restrict α = D := by
  classical
  simp only [CNF.restrict, Finset.mem_image, Finset.mem_filter, and_assoc]

theorem CNF.restrict_mono {V : Type*} [DecidableEq V] (α : PartialAssign V) {Γ Δ : CNF V}
    (h : Γ ⊆ Δ) : CNF.restrict α Γ ⊆ CNF.restrict α Δ := by
  intro D hD
  obtain ⟨C, hC, hsat, rfl⟩ := CNF.mem_restrict.1 hD
  exact CNF.mem_restrict.2 ⟨C, h hC, hsat, rfl⟩

theorem CNF.restrict_union {V : Type*} [DecidableEq V] (α : PartialAssign V) (Γ Δ : CNF V) :
    CNF.restrict α (Γ ∪ Δ) = CNF.restrict α Γ ∪ CNF.restrict α Δ := by
  ext D
  simp only [CNF.mem_restrict, Finset.mem_union]
  constructor
  · rintro ⟨C, hC | hC, hsat, rfl⟩
    · exact Or.inl ⟨C, hC, hsat, rfl⟩
    · exact Or.inr ⟨C, hC, hsat, rfl⟩
  · rintro (⟨C, hC, hsat, rfl⟩ | ⟨C, hC, hsat, rfl⟩)
    · exact ⟨C, Or.inl hC, hsat, rfl⟩
    · exact ⟨C, Or.inr hC, hsat, rfl⟩

theorem CNF.restrict_insert_of_satisfies {V : Type*} [DecidableEq V] {α : PartialAssign V}
    {C : Clause V} {Γ : CNF V} (h : α.SatisfiesClause C) :
    CNF.restrict α (insert C Γ) = CNF.restrict α Γ := by
  ext D
  simp only [CNF.mem_restrict, Finset.mem_insert]
  constructor
  · rintro ⟨E, rfl | hE, hsat, rfl⟩
    · exact absurd h hsat
    · exact ⟨E, hE, hsat, rfl⟩
  · rintro ⟨E, hE, hsat, rfl⟩
    exact ⟨E, Or.inr hE, hsat, rfl⟩

theorem CNF.restrict_insert_of_not_satisfies {V : Type*} [DecidableEq V] {α : PartialAssign V}
    {C : Clause V} {Γ : CNF V} (h : ¬ α.SatisfiesClause C) :
    CNF.restrict α (insert C Γ) = insert (C.restrict α) (CNF.restrict α Γ) := by
  ext D
  simp only [CNF.mem_restrict, Finset.mem_insert]
  constructor
  · rintro ⟨E, rfl | hE, hsat, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨E, hE, hsat, rfl⟩
  · rintro (rfl | ⟨E, hE, hsat, rfl⟩)
    · exact ⟨C, Or.inl rfl, h, rfl⟩
    · exact ⟨E, Or.inr hE, hsat, rfl⟩

theorem CNF.vars_restrict_subset {V : Type*} [DecidableEq V] (α : PartialAssign V) (Γ : CNF V) :
    (CNF.restrict α Γ).vars ⊆ Γ.vars := by
  intro v hv
  obtain ⟨D, hD, hvD⟩ := CNF.mem_vars.1 hv
  obtain ⟨C, hC, -, rfl⟩ := CNF.mem_restrict.1 hD
  exact CNF.mem_vars.2 ⟨C, hC, Clause.vars_mono (Finset.filter_subset _ _) hvD⟩

theorem Clause.mem_restrict_eq_none {V : Type*} {α : PartialAssign V} {C : Clause V}
    (hsat : ¬ α.SatisfiesClause C) {l : Literal V} (hl : l ∈ (C.restrict α).lits) :
    α l.1 = none := by
  obtain ⟨hlC, hnf⟩ := LitSet.mem_restrict.1 hl
  cases hα : α l.1 with
  | none => rfl
  | some b =>
    by_cases hb : b = l.2
    · exact absurd ⟨l, hlC, by simp [PartialAssign.SatisfiesLit, hα, hb]⟩ hsat
    · exfalso
      apply hnf
      simp only [PartialAssign.FalsifiesLit, hα, Option.some.injEq]
      cases b <;> cases h2 : l.2 <;> simp_all

theorem CNF.restrict_eq_self_of_eq_none {V : Type*} [DecidableEq V] {α : PartialAssign V}
    {Γ : CNF V} (h : ∀ v ∈ Γ.vars, α v = none) : CNF.restrict α Γ = Γ := by
  ext C
  simp only [CNF.mem_restrict]
  constructor
  · rintro ⟨D, hD, -, rfl⟩
    have hEq : D.restrict α = D := by
      ext l
      simp only [Clause.lits_restrict, LitSet.mem_restrict, and_iff_left_iff_imp]
      intro hl hfl
      have hnone := h l.1 (CNF.mem_vars.2 ⟨D, hD, Clause.mem_vars.2 ⟨l.2, hl⟩⟩)
      simp [PartialAssign.FalsifiesLit, hnone] at hfl
    exact hEq.symm ▸ hD
  · intro hC
    refine ⟨C, hC, ?_, ?_⟩
    · rintro ⟨l, hl, hs⟩
      have hnone := h l.1 (CNF.mem_vars.2 ⟨C, hC, Clause.mem_vars.2 ⟨l.2, hl⟩⟩)
      simp [PartialAssign.SatisfiesLit, hnone] at hs
    · ext l
      simp only [Clause.lits_restrict, LitSet.mem_restrict, and_iff_left_iff_imp]
      intro hl hfl
      have hnone := h l.1 (CNF.mem_vars.2 ⟨C, hC, Clause.mem_vars.2 ⟨l.2, hl⟩⟩)
      simp [PartialAssign.FalsifiesLit, hnone] at hfl

theorem CNF.eval_restrict_iff {V : Type*} [DecidableEq V] {α : PartialAssign V}
    {σ : V → Bool} (hσ : (PartialAssign.ofTotal σ).Extends α) (Γ : CNF V) :
    TotalSatisfiesCNF σ (CNF.restrict α Γ) ↔ TotalSatisfiesCNF σ Γ := by
  constructor
  · intro h C hC
    by_cases hsat : α.SatisfiesClause C
    · exact PartialAssign.satisfiesLitSet_mono hσ hsat
    · obtain ⟨l, hl, hls⟩ := h (C.restrict α) (CNF.mem_restrict.2 ⟨C, hC, hsat, rfl⟩)
      exact ⟨l, (LitSet.mem_restrict.1 hl).1, hls⟩
  · intro h D hD
    obtain ⟨C, hC, _, rfl⟩ := CNF.mem_restrict.1 hD
    obtain ⟨l, hl, hls⟩ := h C hC
    refine ⟨l, LitSet.mem_restrict.2 ⟨hl, fun hfl => ?_⟩, hls⟩
    have h1 := hσ l.1 (!l.2) hfl
    simp only [PartialAssign.ofTotal, Option.some.injEq] at h1
    simp only [PartialAssign.SatisfiesLit, PartialAssign.ofTotal, Option.some.injEq] at hls
    rw [h1] at hls
    cases l.2 <;> simp at hls

/-- Combine a total assignment with a partial assignment, letting `α` take precedence. -/
def PartialAssign.overrideTotal {V : Type*} (α : PartialAssign V) (σ : V → Bool) : V → Bool :=
  fun v => (α v).getD (σ v)

theorem PartialAssign.ofTotal_overrideTotal_extends {V : Type*} (α : PartialAssign V)
    (σ : V → Bool) : (PartialAssign.ofTotal (α.overrideTotal σ)).Extends α := by
  intro v b h
  simp [PartialAssign.ofTotal, PartialAssign.overrideTotal, h]

theorem CNF.satisfiable_of_restrict_satisfiable {V : Type*} [DecidableEq V]
    {α : PartialAssign V} {Γ : CNF V} (h : CNF.Satisfiable (CNF.restrict α Γ)) :
    CNF.Satisfiable Γ := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨α.overrideTotal σ, (CNF.eval_restrict_iff (α.ofTotal_overrideTotal_extends σ) Γ).1 ?_⟩
  intro D hD
  obtain ⟨C, _, hsat, rfl⟩ := CNF.mem_restrict.1 hD
  obtain ⟨l, hl, hls⟩ := hσ (C.restrict α) hD
  have hnone := Clause.mem_restrict_eq_none hsat hl
  refine ⟨l, hl, ?_⟩
  simpa [PartialAssign.SatisfiesLit, PartialAssign.ofTotal, PartialAssign.overrideTotal, hnone]
    using hls

/-! ### Bridge to `Cslib.Logic.PL.CNF` -/

/-- Convert a list-based `Cslib.Logic.PL.Clause` (when nontautological) to our set-based
`Clause`. -/
def Clause.ofCslib {V : Type*} [DecidableEq V] (c : Cslib.Logic.PL.Clause V)
    (h : ¬ IsTautological c.toFinset) : Clause V :=
  ⟨c.toFinset, h⟩

/-- Convert a set-based `CNF` to a list-based `Cslib.Logic.PL.CNF`. -/
noncomputable def CNF.toCslib {V : Type*} (Γ : CNF V) : Cslib.Logic.PL.CNF V :=
  Γ.toList.map fun C => C.lits.toList

theorem CNF.eval_toCslib_iff {V : Type*} (Γ : CNF V) (σ : V → Bool) :
    Γ.toCslib.eval σ = true ↔ TotalSatisfiesCNF σ Γ := by
  rw [Cslib.Logic.PL.CNF.eval_eq_true_iff]
  constructor
  · intro h C hC
    have hmem : C.lits.toList ∈ Γ.toCslib :=
      List.mem_map.2 ⟨C, Finset.mem_toList.2 hC, rfl⟩
    obtain ⟨l, hl, hev⟩ := (Cslib.Logic.PL.Clause.eval_eq_true_iff σ _).1 (h _ hmem)
    exact ⟨l, Finset.mem_toList.1 hl, by
      simpa [PartialAssign.SatisfiesLit, PartialAssign.ofTotal] using hev⟩
  · intro h c hc
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hc
    obtain ⟨l, hl, hev⟩ := h C (Finset.mem_toList.1 hC)
    exact (Cslib.Logic.PL.Clause.eval_eq_true_iff σ _).2
      ⟨l, Finset.mem_toList.2 hl, by
        simpa [PartialAssign.SatisfiesLit, PartialAssign.ofTotal] using hev⟩

theorem CNF.satisfiable_toCslib_iff {V : Type*} (Γ : CNF V) :
    Γ.toCslib.Satisfiable ↔ CNF.Satisfiable Γ :=
  exists_congr fun σ => CNF.eval_toCslib_iff Γ σ

end Papers.lipics_itcs_2023_101
