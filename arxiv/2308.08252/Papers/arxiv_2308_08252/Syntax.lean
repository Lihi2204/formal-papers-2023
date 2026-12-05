module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Hirschbrunn, Yevgeny Kazakov,
   "Description Logics Go Second-Order -- Extending EL with Universally Quantified Concepts",
   arXiv:2308.08252, https://arxiv.org/abs/2308.08252. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.SetNotation
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Syntax of `ELX`, `ALCX`, and the Fragments `ELX_F1` and `ELX_F2`

Formalizes the syntax, subconcept polarities, variable occurrences, concept variable substitutions,
ground instance sets, safe concepts, and the fragments `ELX_F1` and `ELX_F2` from
`arXiv:2308.08252` (Definition 1, Definition 2 syntax, Definition 4, Definition 5, and
Definition 11).

## Main definitions

* `Papers.arxiv_2308_08252.ELXConcept`, `ELXAxiom`, `ELXOntology`: concepts, concept inclusion
  axioms, and ontologies of `ELX`.
* `Papers.arxiv_2308_08252.ELXConcept.subconcepts`, `ELXConcept.vars`, `ELXConcept.subst`:
  subconcepts, occurring variables, and substitutions.
* `Papers.arxiv_2308_08252.ELXConcept.instances`, `ELXAxiom.instances`,
  `ELXOntology.instances`: `H`-ground instances `D_{↓ H}`, `α_{↓ H}`, and `K_{↓ H}`.
* `Papers.arxiv_2308_08252.ELXConcept.IsSafe`, `ELXConcept.IsLinear`, `ELXAxiom.IsELXF1`,
  `ELXAxiom.IsELXF2`: safe concepts, linear concepts, and the fragments `ELX_F1` and `ELX_F2`.
* `Papers.arxiv_2308_08252.ALCXConcept`, `ALCXAxiom`: `ALCX` concepts and axioms used in
  Examples 1 and 2 of `arXiv:2308.08252`.
-/

public section

namespace Papers.arxiv_2308_08252

universe u v w

/-- An `ELX` concept over concept names `NC`, role names `NR`, and concept variables `NX`
(Definition 1 of `arXiv:2308.08252`). -/
inductive ELXConcept (NC : Type u) (NR : Type v) (NX : Type w) : Type (max u v w) where
  /-- The top concept `⊤`. -/
  | top : ELXConcept NC NR NX
  /-- An atomic concept name `A ∈ N_C`. -/
  | atom (name : NC) : ELXConcept NC NR NX
  /-- A concept variable `X ∈ N_X`. -/
  | var (name : NX) : ELXConcept NC NR NX
  /-- Conjunction `C ⊓ D`. -/
  | and (left right : ELXConcept NC NR NX) : ELXConcept NC NR NX
  /-- Existential restriction `∃r.C`. -/
  | existsR (role : NR) (filler : ELXConcept NC NR NX) : ELXConcept NC NR NX
deriving DecidableEq

/-- An `ELX` concept inclusion axiom `C ⊑ D` (Definition 1 of `arXiv:2308.08252`). -/
@[ext]
structure ELXAxiom (NC : Type u) (NR : Type v) (NX : Type w) : Type (max u v w) where
  /-- The left-hand side concept `C` of `C ⊑ D`. -/
  lhs : ELXConcept NC NR NX
  /-- The right-hand side concept `D` of `C ⊑ D`. -/
  rhs : ELXConcept NC NR NX
deriving DecidableEq

/-- An `ELX` ontology is a (possibly infinite) set of `ELX` axioms
(Definition 1 of `arXiv:2308.08252`). -/
abbrev ELXOntology (NC : Type u) (NR : Type v) (NX : Type w) : Type (max u v w) :=
  Set (ELXAxiom NC NR NX)

namespace ELXConcept

variable {NC : Type u} {NR : Type v} {NX : Type w}

/-- The set of all subconcepts `sub(C)` of an `ELX` concept `C`
(Definition 1 of `arXiv:2308.08252`). -/
def subconcepts : ELXConcept NC NR NX → Set (ELXConcept NC NR NX)
  | .top => {.top}
  | .atom A => {.atom A}
  | .var X => {.var X}
  | .and C D => insert (.and C D) (C.subconcepts ∪ D.subconcepts)
  | .existsR r C => insert (.existsR r C) C.subconcepts

@[simp] theorem subconcepts_top :
    (top : ELXConcept NC NR NX).subconcepts = {top} := by rfl

@[simp] theorem subconcepts_atom (A : NC) :
    (atom A : ELXConcept NC NR NX).subconcepts = {atom A} := by rfl

@[simp] theorem subconcepts_var (X : NX) :
    (var X : ELXConcept NC NR NX).subconcepts = {var X} := by rfl

@[simp] theorem subconcepts_and (C D : ELXConcept NC NR NX) :
    (and C D).subconcepts = insert (and C D) (C.subconcepts ∪ D.subconcepts) := by rfl

@[simp] theorem subconcepts_existsR (r : NR) (C : ELXConcept NC NR NX) :
    (existsR r C).subconcepts = insert (existsR r C) C.subconcepts := by rfl

/-- Every concept is a subconcept of itself. -/
theorem self_mem_subconcepts (C : ELXConcept NC NR NX) : C ∈ C.subconcepts := by
  cases C <;> simp

/-- Subconcept membership is transitive. -/
theorem subconcepts_trans {C D E : ELXConcept NC NR NX}
    (hCD : C ∈ D.subconcepts) (hDE : D ∈ E.subconcepts) : C ∈ E.subconcepts := by
  induction E with
  | top | atom _ | var _ =>
    simp only [subconcepts, Set.mem_singleton_iff] at hDE
    subst hDE
    exact hCD
  | and E₁ E₂ ih₁ ih₂ =>
    simp only [subconcepts_and, Set.mem_insert_iff, Set.mem_union] at hDE ⊢
    rcases hDE with rfl | h | h
    · simpa only [subconcepts_and, Set.mem_insert_iff, Set.mem_union] using hCD
    · exact Or.inr (Or.inl (ih₁ h))
    · exact Or.inr (Or.inr (ih₂ h))
  | existsR r E ih =>
    simp only [subconcepts_existsR, Set.mem_insert_iff] at hDE ⊢
    rcases hDE with rfl | h
    · simpa only [subconcepts_existsR, Set.mem_insert_iff] using hCD
    · exact Or.inr (ih h)

/-- Every `ELX` concept has finitely many subconcepts. -/
theorem subconcepts_finite (C : ELXConcept NC NR NX) : C.subconcepts.Finite := by
  induction C with
  | top | atom _ | var _ => exact Set.finite_singleton _
  | and C D ihC ihD => exact (ihC.union ihD).insert _
  | existsR r C ih => exact ih.insert _

/-- The set of concept variables `vars(C)` occurring in an `ELX` concept `C`
(Definition 1 of `arXiv:2308.08252`). -/
def vars : ELXConcept NC NR NX → Set NX
  | .top => ∅
  | .atom _ => ∅
  | .var X => {X}
  | .and C D => C.vars ∪ D.vars
  | .existsR _ C => C.vars

@[simp] theorem vars_top : (top : ELXConcept NC NR NX).vars = ∅ := by rfl
@[simp] theorem vars_atom (A : NC) : (atom A : ELXConcept NC NR NX).vars = ∅ := by rfl
@[simp] theorem vars_var (X : NX) : (var X : ELXConcept NC NR NX).vars = {X} := by rfl
@[simp] theorem vars_and (C D : ELXConcept NC NR NX) :
    (and C D).vars = C.vars ∪ D.vars := by rfl
@[simp] theorem vars_existsR (r : NR) (C : ELXConcept NC NR NX) :
    (existsR r C).vars = C.vars := by rfl

/-- `vars(C)` coincides with `{X | .var X ∈ sub(C)}`, matching `vars(ex) = sub(ex) ∩ N_X`
in Definition 1 of `arXiv:2308.08252`. -/
theorem mem_vars_iff_var_mem_subconcepts (C : ELXConcept NC NR NX) (X : NX) :
    X ∈ C.vars ↔ var X ∈ C.subconcepts := by
  induction C with
  | top | atom _ => simp
  | var Y => simp
  | and C D ihC ihD => simp [ihC, ihD]
  | existsR r C ih => simp [ih]

/-- If `D` is a subconcept of `C`, then `vars(D) ⊆ vars(C)`. -/
theorem vars_subset_of_mem_subconcepts {C D : ELXConcept NC NR NX}
    (h : D ∈ C.subconcepts) : D.vars ⊆ C.vars := by
  intro X hX
  rw [mem_vars_iff_var_mem_subconcepts] at hX ⊢
  exact subconcepts_trans hX h

/-- Every `ELX` concept contains only finitely many concept variables. -/
theorem vars_finite (C : ELXConcept NC NR NX) : C.vars.Finite := by
  induction C with
  | top | atom _ => exact Set.finite_empty
  | var X => exact Set.finite_singleton X
  | and C D ihC ihD => exact ihC.union ihD
  | existsR _ _ ih => exact ih

/-- The ordered list of concept variable occurrences in `C` (with multiplicity). -/
@[expose] def varList : ELXConcept NC NR NX → List NX
  | .top => []
  | .atom _ => []
  | .var X => [X]
  | .and C D => C.varList ++ D.varList
  | .existsR _ C => C.varList

@[simp] theorem varList_top : (top : ELXConcept NC NR NX).varList = [] := rfl
@[simp] theorem varList_atom (A : NC) : (atom A : ELXConcept NC NR NX).varList = [] := rfl
@[simp] theorem varList_var (X : NX) : (var X : ELXConcept NC NR NX).varList = [X] := rfl
@[simp] theorem varList_and (C D : ELXConcept NC NR NX) :
    (and C D).varList = C.varList ++ D.varList := rfl
@[simp] theorem varList_existsR (r : NR) (C : ELXConcept NC NR NX) :
    (existsR r C).varList = C.varList := rfl

/-- Membership in `varList` matches membership in `vars`. -/
theorem mem_varList_iff_mem_vars (C : ELXConcept NC NR NX) (X : NX) :
    X ∈ C.varList ↔ X ∈ C.vars := by
  induction C with
  | top | atom _ => simp
  | var Y => simp
  | and C D ihC ihD => simp [ihC, ihD]
  | existsR _ _ ih => exact ih

/-- An `ELX` concept is ground (a classical `EL` concept) if it contains no concept variables
(Definition 1 of `arXiv:2308.08252`). -/
def IsGround (C : ELXConcept NC NR NX) : Prop :=
  C.vars = ∅

theorem isGround_iff_forall_not_mem_vars (C : ELXConcept NC NR NX) :
    C.IsGround ↔ ∀ X, X ∉ C.vars :=
  Set.eq_empty_iff_forall_notMem

@[simp] theorem isGround_top : (top : ELXConcept NC NR NX).IsGround := by rfl
@[simp] theorem isGround_atom (A : NC) : (atom A : ELXConcept NC NR NX).IsGround := by rfl
@[simp] theorem not_isGround_var (X : NX) : ¬ (var X : ELXConcept NC NR NX).IsGround := by
  intro h
  have hmem : X ∈ (var X : ELXConcept NC NR NX).vars := Set.mem_singleton X
  rw [h] at hmem
  exact hmem

theorem isGround_and_iff (C D : ELXConcept NC NR NX) :
    (and C D).IsGround ↔ C.IsGround ∧ D.IsGround := by
  simp only [IsGround, vars_and, Set.union_empty_iff]

@[simp] theorem isGround_existsR_iff (r : NR) (C : ELXConcept NC NR NX) :
    (existsR r C).IsGround ↔ C.IsGround := by rfl

/-- Every subconcept of a ground concept is ground. -/
theorem isGround_of_mem_subconcepts {C D : ELXConcept NC NR NX}
    (hC : C.IsGround) (hD : D ∈ C.subconcepts) : D.IsGround :=
  Set.eq_empty_of_subset (vars_subset_of_mem_subconcepts hD) hC

/-- The set of all ground `EL` concepts. -/
def elConcepts (NC : Type u) (NR : Type v) (NX : Type w) : Set (ELXConcept NC NR NX) :=
  {C | C.IsGround}

@[simp] theorem mem_elConcepts {C : ELXConcept NC NR NX} :
    C ∈ elConcepts NC NR NX ↔ C.IsGround := by rfl

/-- Apply a concept variable substitution `θ : NX → ELXConcept NC NR NX` to an `ELX` concept
(Definition 1 of `arXiv:2308.08252`). -/
@[expose] def subst (θ : NX → ELXConcept NC NR NX) :
    ELXConcept NC NR NX → ELXConcept NC NR NX
  | .top => .top
  | .atom A => .atom A
  | .var X => θ X
  | .and C D => .and (C.subst θ) (D.subst θ)
  | .existsR r C => .existsR r (C.subst θ)

@[simp] theorem subst_top (θ : NX → ELXConcept NC NR NX) : top.subst θ = top := rfl
@[simp] theorem subst_atom (θ : NX → ELXConcept NC NR NX) (A : NC) :
    (atom A).subst θ = atom A := rfl
@[simp] theorem subst_var (θ : NX → ELXConcept NC NR NX) (X : NX) :
    (var X).subst θ = θ X := rfl
@[simp] theorem subst_and (θ : NX → ELXConcept NC NR NX) (C D : ELXConcept NC NR NX) :
    (and C D).subst θ = and (C.subst θ) (D.subst θ) := rfl
@[simp] theorem subst_existsR (θ : NX → ELXConcept NC NR NX) (r : NR)
    (C : ELXConcept NC NR NX) : (existsR r C).subst θ = existsR r (C.subst θ) := rfl

/-- Substitutions agreeing on `vars(C)` produce the same concept. -/
theorem subst_congr {θ₁ θ₂ : NX → ELXConcept NC NR NX} {C : ELXConcept NC NR NX}
    (h : ∀ X ∈ C.vars, θ₁ X = θ₂ X) : C.subst θ₁ = C.subst θ₂ := by
  induction C with
  | top | atom _ => rfl
  | var X => exact h X (Set.mem_singleton X)
  | and C D ihC ihD =>
    simp only [subst_and]
    rw [ihC fun X hX => h X (Or.inl hX), ihD fun X hX => h X (Or.inr hX)]
  | existsR r C ih =>
    simp only [subst_existsR]
    rw [ih h]

/-- Substituting the identity variable map leaves every concept unchanged. -/
@[simp] theorem subst_var_id (C : ELXConcept NC NR NX) : C.subst var = C := by
  induction C with
  | top | atom _ | var _ => rfl
  | and C D ihC ihD => simp only [subst_and, ihC, ihD]
  | existsR r C ih => simp only [subst_existsR, ih]

/-- Substituting into a ground concept leaves it unchanged. -/
theorem subst_of_isGround {C : ELXConcept NC NR NX} (hC : C.IsGround)
    (θ : NX → ELXConcept NC NR NX) : C.subst θ = C := by
  calc C.subst θ = C.subst var :=
        subst_congr fun X hX => False.elim (by rw [IsGround] at hC; rw [hC] at hX; exact hX)
    _ = C := subst_var_id C

/-- Variables of a substituted concept. -/
theorem vars_subst (θ : NX → ELXConcept NC NR NX) (C : ELXConcept NC NR NX) :
    (C.subst θ).vars = ⋃ X ∈ C.vars, (θ X).vars := by
  induction C with
  | top | atom _ =>
    ext Y
    simp
  | var X => simp
  | and C D ihC ihD =>
    ext Y
    simp [ihC, ihD, or_and_right, exists_or]
  | existsR r C ih =>
    simp only [subst_existsR, vars_existsR, ih]

/-- Substituting ground concepts for all occurring variables yields a ground concept. -/
theorem isGround_subst {θ : NX → ELXConcept NC NR NX} {C : ELXConcept NC NR NX}
    (h : ∀ X ∈ C.vars, (θ X).IsGround) : (C.subst θ).IsGround := by
  rw [IsGround, vars_subst]
  ext Y
  simp only [Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro X hX hY
  have hG : (θ X).vars = ∅ := h X hX
  rw [hG] at hY
  exact hY

/-- Composition of concept variable substitutions. -/
theorem subst_subst (θ₁ θ₂ : NX → ELXConcept NC NR NX) (C : ELXConcept NC NR NX) :
    (C.subst θ₁).subst θ₂ = C.subst (fun X => (θ₁ X).subst θ₂) := by
  induction C with
  | top | atom _ | var _ => rfl
  | and C D ihC ihD => simp only [subst_and, ihC, ihD]
  | existsR r C ih => simp only [subst_existsR, ih]

/-- The set `D_{↓ H}` of `H`-ground instances of an `ELX` concept `D`
(Definition 2 and Corollary 2 of `arXiv:2308.08252`). -/
def instances (H : Set (ELXConcept NC NR NX)) (D : ELXConcept NC NR NX) :
    Set (ELXConcept NC NR NX) :=
  {E | ∃ θ : NX → ELXConcept NC NR NX, (∀ X ∈ D.vars, θ X ∈ H) ∧ E = D.subst θ}

theorem mem_instances {H : Set (ELXConcept NC NR NX)} {D E : ELXConcept NC NR NX} :
    E ∈ D.instances H ↔
      ∃ θ : NX → ELXConcept NC NR NX, (∀ X ∈ D.vars, θ X ∈ H) ∧ E = D.subst θ := by rfl

/-- Applying a substitution into `H` yields an element of `D_{↓ H}`. -/
theorem subst_mem_instances {H : Set (ELXConcept NC NR NX)} {D : ELXConcept NC NR NX}
    {θ : NX → ELXConcept NC NR NX} (hθ : ∀ X ∈ D.vars, θ X ∈ H) :
    D.subst θ ∈ D.instances H :=
  ⟨θ, hθ, rfl⟩

/-- `instances` is monotone in the concept base `H`. -/
theorem instances_mono {H₁ H₂ : Set (ELXConcept NC NR NX)} (h : H₁ ⊆ H₂)
    (D : ELXConcept NC NR NX) : D.instances H₁ ⊆ D.instances H₂ := by
  rintro E ⟨θ, hθ, rfl⟩
  exact ⟨θ, fun X hX => h (hθ X hX), rfl⟩

/-- The `H`-instances of a single concept variable `X` equal `H`. -/
@[simp] theorem instances_var (H : Set (ELXConcept NC NR NX)) (X : NX) :
    (var X).instances H = H := by
  ext E
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact hθ X (Set.mem_singleton X)
  · intro hE
    exact ⟨fun _ => E, fun _ _ => hE, rfl⟩

/-- The `H`-instances of a ground concept `D` equal `{D}`. -/
theorem instances_of_isGround (H : Set (ELXConcept NC NR NX))
    {D : ELXConcept NC NR NX} (hD : D.IsGround) : D.instances H = {D} := by
  ext E
  constructor
  · rintro ⟨θ, -, rfl⟩
    exact subst_of_isGround hD θ
  · rintro rfl
    exact ⟨fun _ => top, fun X hX => by rw [hD] at hX; exact hX.elim,
      (subst_of_isGround hD _).symm⟩

/-- Every element of `D_{↓ H}` is ground when `H` consists of ground concepts. -/
theorem isGround_of_mem_instances {H : Set (ELXConcept NC NR NX)}
    (hH : ∀ C ∈ H, C.IsGround) {D E : ELXConcept NC NR NX} (hE : E ∈ D.instances H) :
    E.IsGround := by
  rcases hE with ⟨θ, hθ, rfl⟩
  exact isGround_subst fun X hX => hH _ (hθ X hX)

/-- Safe `ELX` concepts (Definition 4 / `def:safeConcepts` of `arXiv:2308.08252`):
concept variables occur only directly under an existential restriction `∃r.X`. -/
inductive IsSafe : ELXConcept NC NR NX → Prop where
  /-- `⊤` is safe. -/
  | top : IsSafe .top
  /-- Every atomic concept name `A` is safe. -/
  | atom (A : NC) : IsSafe (.atom A)
  /-- `∃r.X` is safe. -/
  | existsVar (r : NR) (X : NX) : IsSafe (.existsR r (.var X))
  /-- `∃r.C` is safe whenever `C` is safe. -/
  | existsSafe {r : NR} {C : ELXConcept NC NR NX} : IsSafe C → IsSafe (.existsR r C)
  /-- `C₁ ⊓ C₂` is safe whenever both conjuncts are safe. -/
  | and {C₁ C₂ : ELXConcept NC NR NX} : IsSafe C₁ → IsSafe C₂ → IsSafe (.and C₁ C₂)

/-- A bare concept variable `X` is never safe. -/
@[simp] theorem not_isSafe_var (X : NX) : ¬ (var X : ELXConcept NC NR NX).IsSafe := by
  intro h
  cases h

/-- Conjunction safety characterization. -/
theorem isSafe_and_iff {C₁ C₂ : ELXConcept NC NR NX} :
    (and C₁ C₂).IsSafe ↔ C₁.IsSafe ∧ C₂.IsSafe := by
  constructor
  · intro h
    cases h with
    | and h₁ h₂ => exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact .and h₁ h₂

/-- Existential safety characterization. -/
theorem isSafe_existsR_iff {r : NR} {C : ELXConcept NC NR NX} :
    (existsR r C).IsSafe ↔ (∃ X, C = var X) ∨ C.IsSafe := by
  constructor
  · intro h
    cases h with
    | existsVar _ X => exact Or.inl ⟨X, rfl⟩
    | existsSafe hC => exact Or.inr hC
  · rintro (⟨X, rfl⟩ | hC)
    · exact .existsVar r X
    · exact .existsSafe hC

/-- Every ground `EL` concept is safe. -/
theorem isSafe_of_isGround {C : ELXConcept NC NR NX} (hC : C.IsGround) : C.IsSafe := by
  induction C with
  | top => exact .top
  | atom A => exact .atom A
  | var X => exact (not_isGround_var X hC).elim
  | and C D ihC ihD =>
    rw [isGround_and_iff] at hC
    exact .and (ihC hC.1) (ihD hC.2)
  | existsR r C ih =>
    exact .existsSafe (ih hC)

/-- A linear `ELX` concept contains each concept variable at most once
(Section 2 and Definition 5 of `arXiv:2308.08252`). -/
def IsLinear : ELXConcept NC NR NX → Prop
  | .top => True
  | .atom _ => True
  | .var _ => True
  | .and C D => C.IsLinear ∧ D.IsLinear ∧ Disjoint C.vars D.vars
  | .existsR _ C => C.IsLinear

@[simp] theorem isLinear_top : (top : ELXConcept NC NR NX).IsLinear := by trivial
@[simp] theorem isLinear_atom (A : NC) : (atom A : ELXConcept NC NR NX).IsLinear := by trivial
@[simp] theorem isLinear_var (X : NX) : (var X : ELXConcept NC NR NX).IsLinear := by trivial

theorem isLinear_and_iff (C D : ELXConcept NC NR NX) :
    (and C D).IsLinear ↔ C.IsLinear ∧ D.IsLinear ∧ Disjoint C.vars D.vars := by rfl

@[simp] theorem isLinear_existsR_iff (r : NR) (C : ELXConcept NC NR NX) :
    (existsR r C).IsLinear ↔ C.IsLinear := by rfl

/-- Linearity is equivalent to having no duplicate occurrences in `varList`. -/
theorem isLinear_iff_nodup_varList (C : ELXConcept NC NR NX) :
    C.IsLinear ↔ C.varList.Nodup := by
  induction C with
  | top | atom _ | var _ => simp
  | existsR r C ih => exact ih
  | and C D ihC ihD =>
    rw [isLinear_and_iff, varList_and, List.nodup_append, ihC, ihD]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [Set.disjoint_left]
    constructor
    · intro h X hXC Y hYD hXY
      subst hXY
      exact h ((mem_varList_iff_mem_vars C X).mp hXC) ((mem_varList_iff_mem_vars D X).mp hYD)
    · intro h X hXC hXD
      exact h X ((mem_varList_iff_mem_vars C X).mpr hXC)
        X ((mem_varList_iff_mem_vars D X).mpr hXD) rfl

/-- Every ground concept is linear. -/
theorem isLinear_of_isGround {C : ELXConcept NC NR NX} (hC : C.IsGround) : C.IsLinear := by
  induction C with
  | top | atom _ | var _ => trivial
  | existsR _ _ ih => exact ih hC
  | and C D ihC ihD =>
    rw [isGround_and_iff] at hC
    exact ⟨ihC hC.1, ihD hC.2, by rw [hC.1]; exact Set.empty_disjoint _⟩

/-- Nested existential restriction `∃r₁.∃r₂.…∃rₘ.C`. -/
@[expose] def existsChain : List NR → ELXConcept NC NR NX → ELXConcept NC NR NX
  | [], C => C
  | r :: rs, C => .existsR r (existsChain rs C)

@[simp] theorem existsChain_nil (C : ELXConcept NC NR NX) :
    existsChain ([] : List NR) C = C := rfl

@[simp] theorem existsChain_cons (r : NR) (rs : List NR) (C : ELXConcept NC NR NX) :
    existsChain (r :: rs) C = existsR r (existsChain rs C) := rfl

theorem existsChain_append (rs ss : List NR) (C : ELXConcept NC NR NX) :
    existsChain (rs ++ ss) C = existsChain rs (existsChain ss C) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.cons_append, existsChain_cons, ih]

@[simp] theorem vars_existsChain (rs : List NR) (C : ELXConcept NC NR NX) :
    (existsChain rs C).vars = C.vars := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [existsChain_cons, vars_existsR, ih]

@[simp] theorem isLinear_existsChain_iff (rs : List NR) (C : ELXConcept NC NR NX) :
    (existsChain rs C).IsLinear ↔ C.IsLinear := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [existsChain_cons, isLinear_existsR_iff, ih]

/-- A nonempty existential chain over a concept variable is safe. -/
theorem isSafe_existsChain_var {rs : List NR} (hrs : rs ≠ []) (X : NX) :
    (existsChain rs (var X) : ELXConcept NC NR NX).IsSafe := by
  induction rs with
  | nil => exact (hrs rfl).elim
  | cons r rs ih =>
    cases rs with
    | nil => exact .existsVar r X
    | cons r' rs' => exact .existsSafe (ih (List.cons_ne_nil r' rs'))

end ELXConcept

namespace ELXAxiom

variable {NC : Type u} {NR : Type v} {NX : Type w}

/-- Positive subconcepts `sub^+(C ⊑ D) = sub(D)` of an `ELX` axiom
(Definition 1 of `arXiv:2308.08252`; `ELX` has no negation). -/
def subPos (α : ELXAxiom NC NR NX) : Set (ELXConcept NC NR NX) :=
  α.rhs.subconcepts

/-- Negative subconcepts `sub^-(C ⊑ D) = sub(C)` of an `ELX` axiom
(Definition 1 of `arXiv:2308.08252`). -/
def subNeg (α : ELXAxiom NC NR NX) : Set (ELXConcept NC NR NX) :=
  α.lhs.subconcepts

/-- All subconcepts `sub(C ⊑ D) = sub^+(α) ∪ sub^-(α)` of an `ELX` axiom. -/
def subconcepts (α : ELXAxiom NC NR NX) : Set (ELXConcept NC NR NX) :=
  α.subPos ∪ α.subNeg

/-- All concept variables occurring in an `ELX` axiom `C ⊑ D`. -/
def vars (α : ELXAxiom NC NR NX) : Set NX :=
  α.lhs.vars ∪ α.rhs.vars

@[simp] theorem subPos_mk (C D : ELXConcept NC NR NX) :
    (ELXAxiom.mk C D).subPos = D.subconcepts := by rfl

@[simp] theorem subNeg_mk (C D : ELXConcept NC NR NX) :
    (ELXAxiom.mk C D).subNeg = C.subconcepts := by rfl

@[simp] theorem vars_mk (C D : ELXConcept NC NR NX) :
    (ELXAxiom.mk C D).vars = C.vars ∪ D.vars := by rfl

/-- An `ELX` axiom is ground (a classical `EL` axiom) if it contains no concept variables. -/
def IsGround (α : ELXAxiom NC NR NX) : Prop :=
  α.vars = ∅

theorem isGround_iff (α : ELXAxiom NC NR NX) :
    α.IsGround ↔ α.lhs.IsGround ∧ α.rhs.IsGround := by
  simp only [IsGround, vars, ELXConcept.IsGround, Set.union_empty_iff]

/-- Apply a concept variable substitution `θ` to an `ELX` axiom. -/
@[expose] def subst (θ : NX → ELXConcept NC NR NX) (α : ELXAxiom NC NR NX) :
    ELXAxiom NC NR NX :=
  ⟨α.lhs.subst θ, α.rhs.subst θ⟩

@[simp] theorem subst_lhs (θ : NX → ELXConcept NC NR NX) (α : ELXAxiom NC NR NX) :
    (α.subst θ).lhs = α.lhs.subst θ := rfl

@[simp] theorem subst_rhs (θ : NX → ELXConcept NC NR NX) (α : ELXAxiom NC NR NX) :
    (α.subst θ).rhs = α.rhs.subst θ := rfl

theorem subst_congr {θ₁ θ₂ : NX → ELXConcept NC NR NX} {α : ELXAxiom NC NR NX}
    (h : ∀ X ∈ α.vars, θ₁ X = θ₂ X) : α.subst θ₁ = α.subst θ₂ := by
  ext
  · exact ELXConcept.subst_congr fun X hX => h X (Or.inl hX)
  · exact ELXConcept.subst_congr fun X hX => h X (Or.inr hX)

theorem subst_of_isGround {α : ELXAxiom NC NR NX} (hα : α.IsGround)
    (θ : NX → ELXConcept NC NR NX) : α.subst θ = α := by
  rw [isGround_iff] at hα
  ext
  · exact ELXConcept.subst_of_isGround hα.1 θ
  · exact ELXConcept.subst_of_isGround hα.2 θ

/-- The set `α_{↓ H}` of `H`-ground instances of an `ELX` axiom `α`
(Definition 2 of `arXiv:2308.08252`). -/
def instances (H : Set (ELXConcept NC NR NX)) (α : ELXAxiom NC NR NX) :
    ELXOntology NC NR NX :=
  {β | ∃ θ : NX → ELXConcept NC NR NX, (∀ X ∈ α.vars, θ X ∈ H) ∧ β = α.subst θ}

theorem mem_instances {H : Set (ELXConcept NC NR NX)} {α β : ELXAxiom NC NR NX} :
    β ∈ α.instances H ↔
      ∃ θ : NX → ELXConcept NC NR NX, (∀ X ∈ α.vars, θ X ∈ H) ∧ β = α.subst θ := by rfl

theorem subst_mem_instances {H : Set (ELXConcept NC NR NX)} {α : ELXAxiom NC NR NX}
    {θ : NX → ELXConcept NC NR NX} (hθ : ∀ X ∈ α.vars, θ X ∈ H) :
    α.subst θ ∈ α.instances H :=
  ⟨θ, hθ, rfl⟩

theorem instances_mono {H₁ H₂ : Set (ELXConcept NC NR NX)} (h : H₁ ⊆ H₂)
    (α : ELXAxiom NC NR NX) : α.instances H₁ ⊆ α.instances H₂ := by
  rintro β ⟨θ, hθ, rfl⟩
  exact ⟨θ, fun X hX => h (hθ X hX), rfl⟩

theorem instances_of_isGround (H : Set (ELXConcept NC NR NX))
    {α : ELXAxiom NC NR NX} (hα : α.IsGround) : α.instances H = {α} := by
  ext β
  constructor
  · rintro ⟨θ, -, rfl⟩
    exact subst_of_isGround hα θ
  · rintro rfl
    exact ⟨fun _ => .top, fun X hX => by rw [hα] at hX; exact hX.elim,
      (subst_of_isGround hα _).symm⟩

/-- An `ELX` axiom `C ⊑ D` is range restricted if `vars(D) ⊆ vars(C)`
(Section 2 and Definition 5 of `arXiv:2308.08252`). -/
def IsRangeRestricted (α : ELXAxiom NC NR NX) : Prop :=
  α.rhs.vars ⊆ α.lhs.vars

theorem isRangeRestricted_iff {α : ELXAxiom NC NR NX} :
    α.IsRangeRestricted ↔ α.rhs.vars ⊆ α.lhs.vars := by rfl

/-- An `ELX` axiom `C ⊑ D` belongs to the fragment `ELX_F1` if it is range restricted,
`C` is linear, and `D` is safe (Definition 5 / `def:sensibleGel` of `arXiv:2308.08252`). -/
def IsELXF1 (α : ELXAxiom NC NR NX) : Prop :=
  α.IsRangeRestricted ∧ α.lhs.IsLinear ∧ α.rhs.IsSafe

theorem isELXF1_iff {α : ELXAxiom NC NR NX} :
    α.IsELXF1 ↔ α.IsRangeRestricted ∧ α.lhs.IsLinear ∧ α.rhs.IsSafe := by rfl

/-- Every ground `EL` axiom belongs to `ELX_F1`. -/
theorem isELXF1_of_isGround {α : ELXAxiom NC NR NX} (hα : α.IsGround) : α.IsELXF1 := by
  rw [isGround_iff] at hα
  exact ⟨by rw [IsRangeRestricted, hα.2]; exact Set.empty_subset _,
    ELXConcept.isLinear_of_isGround hα.1, ELXConcept.isSafe_of_isGround hα.2⟩

/-- An `ELX` axiom belongs to the fragment `ELX_F2` if it is in `ELX_F1` and for every
`∃r.D ∈ sub^+(α)`, either `D = X ∈ N_X` or `vars(D) = ∅`
(Definition 11 / `def:restriction:decidability` of `arXiv:2308.08252`). -/
def IsELXF2 (α : ELXAxiom NC NR NX) : Prop :=
  α.IsELXF1 ∧
    ∀ r D, ELXConcept.existsR r D ∈ α.subPos → (∃ X, D = .var X) ∨ D.IsGround

theorem isELXF2_iff {α : ELXAxiom NC NR NX} :
    α.IsELXF2 ↔ α.IsELXF1 ∧
      ∀ r D, ELXConcept.existsR r D ∈ α.subPos → (∃ X, D = .var X) ∨ D.IsGround := by rfl

/-- Every `ELX_F2` axiom is an `ELX_F1` axiom. -/
theorem IsELXF2.isELXF1 {α : ELXAxiom NC NR NX} (h : α.IsELXF2) : α.IsELXF1 := h.1

/-- Every ground `EL` axiom belongs to `ELX_F2`. -/
theorem isELXF2_of_isGround {α : ELXAxiom NC NR NX} (hα : α.IsGround) : α.IsELXF2 := by
  refine ⟨isELXF1_of_isGround hα, fun r D hsub => Or.inr ?_⟩
  rw [isGround_iff] at hα
  exact (ELXConcept.isGround_existsR_iff r D).mp (ELXConcept.isGround_of_mem_subconcepts hα.2 hsub)

end ELXAxiom

namespace ELXOntology

variable {NC : Type u} {NR : Type v} {NX : Type w}

/-- Positive subconcepts `sub^+(K)` of an `ELX` ontology `K`. -/
def subPos (K : ELXOntology NC NR NX) : Set (ELXConcept NC NR NX) :=
  ⋃ β ∈ K, β.subPos

theorem mem_subPos_iff {K : ELXOntology NC NR NX} {C : ELXConcept NC NR NX} :
    C ∈ K.subPos ↔ ∃ β ∈ K, C ∈ β.subPos := by
  simp only [subPos, Set.mem_iUnion, exists_prop]

/-- The set `K_{↓ H} = ⋃_{α ∈ K} α_{↓ H}` of `H`-ground instances of an ontology `K`
(Definition 2 of `arXiv:2308.08252`). -/
def instances (H : Set (ELXConcept NC NR NX)) (K : ELXOntology NC NR NX) :
    ELXOntology NC NR NX :=
  ⋃ β ∈ K, β.instances H

theorem mem_instances {H : Set (ELXConcept NC NR NX)} {K : ELXOntology NC NR NX}
    {γ : ELXAxiom NC NR NX} :
    γ ∈ instances H K ↔ ∃ β ∈ K, γ ∈ β.instances H := by
  simp only [instances, Set.mem_iUnion, exists_prop]

theorem instances_mono_base {H₁ H₂ : Set (ELXConcept NC NR NX)} (h : H₁ ⊆ H₂)
    (K : ELXOntology NC NR NX) : instances H₁ K ⊆ instances H₂ K := by
  intro γ hγ
  rw [mem_instances] at hγ ⊢
  rcases hγ with ⟨β, hβ, hinst⟩
  exact ⟨β, hβ, ELXAxiom.instances_mono h β hinst⟩

theorem instances_mono_ontology {H : Set (ELXConcept NC NR NX)}
    {K₁ K₂ : ELXOntology NC NR NX} (h : K₁ ⊆ K₂) : instances H K₁ ⊆ instances H K₂ := by
  intro γ hγ
  rw [mem_instances] at hγ ⊢
  rcases hγ with ⟨β, hβ, hinst⟩
  exact ⟨β, h hβ, hinst⟩

/-- An ontology is ground (a classical `EL` ontology) if all its axioms are ground. -/
def IsGround (K : ELXOntology NC NR NX) : Prop :=
  ∀ β ∈ K, β.IsGround

theorem isGround_iff {K : ELXOntology NC NR NX} :
    IsGround K ↔ ∀ β ∈ K, β.IsGround := by rfl

/-- Every `H`-ground instance of an ontology is ground when `H` consists of ground concepts. -/
theorem isGround_instances {H : Set (ELXConcept NC NR NX)}
    (hH : ∀ C ∈ H, C.IsGround) (K : ELXOntology NC NR NX) :
    IsGround (instances H K) := by
  intro γ hγ
  rw [mem_instances] at hγ
  rcases hγ with ⟨β, -, θ, hθ, rfl⟩
  rw [ELXAxiom.isGround_iff]
  exact ⟨ELXConcept.isGround_subst fun X hX => hH _ (hθ X (Or.inl hX)),
    ELXConcept.isGround_subst fun X hX => hH _ (hθ X (Or.inr hX))⟩

/-- An ontology is an `ELX_F1` ontology if every axiom in it belongs to `ELX_F1`. -/
def IsELXF1 (K : ELXOntology NC NR NX) : Prop :=
  ∀ β ∈ K, β.IsELXF1

theorem isELXF1_iff {K : ELXOntology NC NR NX} :
    IsELXF1 K ↔ ∀ β ∈ K, β.IsELXF1 := by rfl

/-- An ontology is an `ELX_F2` ontology if every axiom in it belongs to `ELX_F2`. -/
def IsELXF2 (K : ELXOntology NC NR NX) : Prop :=
  ∀ β ∈ K, β.IsELXF2

theorem isELXF2_iff {K : ELXOntology NC NR NX} :
    IsELXF2 K ↔ ∀ β ∈ K, β.IsELXF2 := by rfl

/-- Every `ELX_F2` ontology is an `ELX_F1` ontology. -/
theorem IsELXF2.isELXF1 {K : ELXOntology NC NR NX} (h : IsELXF2 K) : IsELXF1 K :=
  fun β hβ => (h β hβ).isELXF1

end ELXOntology

/-! ### `ALCX` Syntax (for Examples 1 and 2 of `arXiv:2308.08252`) -/

/-- An `ALCX` concept over concept names `NC`, role names `NR`, and concept variables `NX`
(Definition 1 and Examples 1–2 of `arXiv:2308.08252`). -/
inductive ALCXConcept (NC : Type u) (NR : Type v) (NX : Type w) : Type (max u v w) where
  /-- The top concept `⊤`. -/
  | top : ALCXConcept NC NR NX
  /-- The bottom concept `⊥`. -/
  | bot : ALCXConcept NC NR NX
  /-- An atomic concept name `A ∈ N_C`. -/
  | atom (name : NC) : ALCXConcept NC NR NX
  /-- A concept variable `X ∈ N_X`. -/
  | var (name : NX) : ALCXConcept NC NR NX
  /-- Concept negation `¬C`. -/
  | neg (body : ALCXConcept NC NR NX) : ALCXConcept NC NR NX
  /-- Concept conjunction `C ⊓ D`. -/
  | and (left right : ALCXConcept NC NR NX) : ALCXConcept NC NR NX
  /-- Concept disjunction `C ⊔ D`. -/
  | or (left right : ALCXConcept NC NR NX) : ALCXConcept NC NR NX
  /-- Existential restriction `∃r.C`. -/
  | existsR (role : NR) (filler : ALCXConcept NC NR NX) : ALCXConcept NC NR NX
  /-- Value restriction `∀r.C`. -/
  | forallR (role : NR) (filler : ALCXConcept NC NR NX) : ALCXConcept NC NR NX
deriving DecidableEq

/-- An `ALCX` concept inclusion axiom `C ⊑ D`. -/
@[ext]
structure ALCXAxiom (NC : Type u) (NR : Type v) (NX : Type w) : Type (max u v w) where
  /-- The left-hand side concept `C` of `C ⊑ D`. -/
  lhs : ALCXConcept NC NR NX
  /-- The right-hand side concept `D` of `C ⊑ D`. -/
  rhs : ALCXConcept NC NR NX
deriving DecidableEq

/-- An `ALCX` ontology is a (possibly infinite) set of `ALCX` axioms. -/
abbrev ALCXOntology (NC : Type u) (NR : Type v) (NX : Type w) : Type (max u v w) :=
  Set (ALCXAxiom NC NR NX)

/-- Canonical embedding of `ELX` concepts into `ALCX` concepts. -/
@[expose] def ELXConcept.toALCX {NC : Type u} {NR : Type v} {NX : Type w} :
    ELXConcept NC NR NX → ALCXConcept NC NR NX
  | .top => .top
  | .atom A => .atom A
  | .var X => .var X
  | .and C D => .and C.toALCX D.toALCX
  | .existsR r C => .existsR r C.toALCX

@[simp] theorem ELXConcept.toALCX_top {NC : Type u} {NR : Type v} {NX : Type w} :
    (ELXConcept.top : ELXConcept NC NR NX).toALCX = .top := rfl
@[simp] theorem ELXConcept.toALCX_atom {NC : Type u} {NR : Type v} {NX : Type w} (A : NC) :
    (ELXConcept.atom A : ELXConcept NC NR NX).toALCX = .atom A := rfl
@[simp] theorem ELXConcept.toALCX_var {NC : Type u} {NR : Type v} {NX : Type w} (X : NX) :
    (ELXConcept.var X : ELXConcept NC NR NX).toALCX = .var X := rfl
@[simp] theorem ELXConcept.toALCX_and {NC : Type u} {NR : Type v} {NX : Type w}
    (C D : ELXConcept NC NR NX) : (ELXConcept.and C D).toALCX = .and C.toALCX D.toALCX := rfl
@[simp] theorem ELXConcept.toALCX_existsR {NC : Type u} {NR : Type v} {NX : Type w}
    (r : NR) (C : ELXConcept NC NR NX) :
    (ELXConcept.existsR r C).toALCX = .existsR r C.toALCX := rfl

/-- Canonical embedding of `ELX` axioms into `ALCX` axioms. -/
@[expose] def ELXAxiom.toALCX {NC : Type u} {NR : Type v} {NX : Type w}
    (α : ELXAxiom NC NR NX) : ALCXAxiom NC NR NX :=
  ⟨α.lhs.toALCX, α.rhs.toALCX⟩

namespace ALCXConcept

variable {NC : Type u} {NR : Type v} {NX : Type w}

/-- Subconcepts occurring with a given polarity (`true` = positive, `false` = negative)
in an `ALCX` concept (Definition 1, footnote 3 of `arXiv:2308.08252`). -/
def subPol (pol : Bool) : ALCXConcept NC NR NX → Set (ALCXConcept NC NR NX)
  | .top => if pol then {.top} else ∅
  | .bot => if pol then {.bot} else ∅
  | .atom A => if pol then {.atom A} else ∅
  | .var X => if pol then {.var X} else ∅
  | .neg C => (if pol then {.neg C} else ∅) ∪ C.subPol (!pol)
  | .and C D => (if pol then {.and C D} else ∅) ∪ C.subPol pol ∪ D.subPol pol
  | .or C D => (if pol then {.or C D} else ∅) ∪ C.subPol pol ∪ D.subPol pol
  | .existsR r C => (if pol then {.existsR r C} else ∅) ∪ C.subPol pol
  | .forallR r C => (if pol then {.forallR r C} else ∅) ∪ C.subPol pol

@[simp] theorem subPol_top (pol : Bool) :
    (top : ALCXConcept NC NR NX).subPol pol = if pol then {top} else ∅ := by rfl
@[simp] theorem subPol_bot (pol : Bool) :
    (bot : ALCXConcept NC NR NX).subPol pol = if pol then {bot} else ∅ := by rfl
@[simp] theorem subPol_atom (pol : Bool) (A : NC) :
    (atom A : ALCXConcept NC NR NX).subPol pol = if pol then {atom A} else ∅ := by rfl
@[simp] theorem subPol_var (pol : Bool) (X : NX) :
    (var X : ALCXConcept NC NR NX).subPol pol = if pol then {var X} else ∅ := by rfl
@[simp] theorem subPol_neg (pol : Bool) (C : ALCXConcept NC NR NX) :
    (neg C).subPol pol = (if pol then {neg C} else ∅) ∪ C.subPol (!pol) := by rfl
@[simp] theorem subPol_and (pol : Bool) (C D : ALCXConcept NC NR NX) :
    (and C D).subPol pol = (if pol then {and C D} else ∅) ∪ C.subPol pol ∪ D.subPol pol := by rfl
@[simp] theorem subPol_or (pol : Bool) (C D : ALCXConcept NC NR NX) :
    (or C D).subPol pol = (if pol then {or C D} else ∅) ∪ C.subPol pol ∪ D.subPol pol := by rfl
@[simp] theorem subPol_existsR (pol : Bool) (r : NR) (C : ALCXConcept NC NR NX) :
    (existsR r C).subPol pol = (if pol then {existsR r C} else ∅) ∪ C.subPol pol := by rfl
@[simp] theorem subPol_forallR (pol : Bool) (r : NR) (C : ALCXConcept NC NR NX) :
    (forallR r C).subPol pol = (if pol then {forallR r C} else ∅) ∪ C.subPol pol := by rfl

/-- All subconcepts of an `ALCX` concept. -/
def subconcepts : ALCXConcept NC NR NX → Set (ALCXConcept NC NR NX)
  | .top => {.top}
  | .bot => {.bot}
  | .atom A => {.atom A}
  | .var X => {.var X}
  | .neg C => insert (.neg C) C.subconcepts
  | .and C D => insert (.and C D) (C.subconcepts ∪ D.subconcepts)
  | .or C D => insert (.or C D) (C.subconcepts ∪ D.subconcepts)
  | .existsR r C => insert (.existsR r C) C.subconcepts
  | .forallR r C => insert (.forallR r C) C.subconcepts

/-- The set of concept variables occurring in an `ALCX` concept. -/
def vars : ALCXConcept NC NR NX → Set NX
  | .top | .bot | .atom _ => ∅
  | .var X => {X}
  | .neg C | .existsR _ C | .forallR _ C => C.vars
  | .and C D | .or C D => C.vars ∪ D.vars

@[simp] theorem vars_top : (top : ALCXConcept NC NR NX).vars = ∅ := by rfl
@[simp] theorem vars_bot : (bot : ALCXConcept NC NR NX).vars = ∅ := by rfl
@[simp] theorem vars_atom (A : NC) : (atom A : ALCXConcept NC NR NX).vars = ∅ := by rfl
@[simp] theorem vars_var (X : NX) : (var X : ALCXConcept NC NR NX).vars = {X} := by rfl
@[simp] theorem vars_neg (C : ALCXConcept NC NR NX) : (neg C).vars = C.vars := by rfl
@[simp] theorem vars_and (C D : ALCXConcept NC NR NX) :
    (and C D).vars = C.vars ∪ D.vars := by rfl
@[simp] theorem vars_or (C D : ALCXConcept NC NR NX) :
    (or C D).vars = C.vars ∪ D.vars := by rfl
@[simp] theorem vars_existsR (r : NR) (C : ALCXConcept NC NR NX) :
    (existsR r C).vars = C.vars := by rfl
@[simp] theorem vars_forallR (r : NR) (C : ALCXConcept NC NR NX) :
    (forallR r C).vars = C.vars := by rfl

/-- An `ALCX` concept is ground (`ALC`) if it contains no concept variables. -/
def IsGround (C : ALCXConcept NC NR NX) : Prop :=
  C.vars = ∅

/-- The set of all ground `ALC` concepts. -/
def alcConcepts (NC : Type u) (NR : Type v) (NX : Type w) : Set (ALCXConcept NC NR NX) :=
  {C | C.IsGround}

/-- The set of all ground `EL` concepts viewed inside `ALCX`. -/
def elConceptsInALCX (NC : Type u) (NR : Type v) (NX : Type w) : Set (ALCXConcept NC NR NX) :=
  {C | ∃ E : ELXConcept NC NR NX, E.IsGround ∧ C = E.toALCX}

theorem mem_elConceptsInALCX {C : ALCXConcept NC NR NX} :
    C ∈ elConceptsInALCX NC NR NX ↔ ∃ E : ELXConcept NC NR NX, E.IsGround ∧ C = E.toALCX := by
  rfl

/-- Apply a concept variable substitution to an `ALCX` concept. -/
@[expose] def subst (θ : NX → ALCXConcept NC NR NX) :
    ALCXConcept NC NR NX → ALCXConcept NC NR NX
  | .top => .top
  | .bot => .bot
  | .atom A => .atom A
  | .var X => θ X
  | .neg C => .neg (C.subst θ)
  | .and C D => .and (C.subst θ) (D.subst θ)
  | .or C D => .or (C.subst θ) (D.subst θ)
  | .existsR r C => .existsR r (C.subst θ)
  | .forallR r C => .forallR r (C.subst θ)

@[simp] theorem subst_top (θ : NX → ALCXConcept NC NR NX) : top.subst θ = top := rfl
@[simp] theorem subst_bot (θ : NX → ALCXConcept NC NR NX) : bot.subst θ = bot := rfl
@[simp] theorem subst_atom (θ : NX → ALCXConcept NC NR NX) (A : NC) :
    (atom A).subst θ = atom A := rfl
@[simp] theorem subst_var (θ : NX → ALCXConcept NC NR NX) (X : NX) :
    (var X).subst θ = θ X := rfl
@[simp] theorem subst_neg (θ : NX → ALCXConcept NC NR NX) (C : ALCXConcept NC NR NX) :
    (neg C).subst θ = neg (C.subst θ) := rfl
@[simp] theorem subst_and (θ : NX → ALCXConcept NC NR NX) (C D : ALCXConcept NC NR NX) :
    (and C D).subst θ = and (C.subst θ) (D.subst θ) := rfl
@[simp] theorem subst_or (θ : NX → ALCXConcept NC NR NX) (C D : ALCXConcept NC NR NX) :
    (or C D).subst θ = or (C.subst θ) (D.subst θ) := rfl
@[simp] theorem subst_existsR (θ : NX → ALCXConcept NC NR NX) (r : NR)
    (C : ALCXConcept NC NR NX) : (existsR r C).subst θ = existsR r (C.subst θ) := rfl
@[simp] theorem subst_forallR (θ : NX → ALCXConcept NC NR NX) (r : NR)
    (C : ALCXConcept NC NR NX) : (forallR r C).subst θ = forallR r (C.subst θ) := rfl

@[simp] theorem vars_toALCX (C : ELXConcept NC NR NX) : C.toALCX.vars = C.vars := by
  induction C with
  | top | atom _ | var _ => rfl
  | and C D ihC ihD => simp only [ELXConcept.toALCX, vars, ELXConcept.vars_and, ihC, ihD]
  | existsR r C ih => simp only [ELXConcept.toALCX, vars, ELXConcept.vars_existsR, ih]

theorem subst_toALCX (θ : NX → ELXConcept NC NR NX) (C : ELXConcept NC NR NX) :
    C.toALCX.subst (fun X => (θ X).toALCX) = (C.subst θ).toALCX := by
  induction C with
  | top | atom _ | var _ => rfl
  | and C D ihC ihD => simp only [ELXConcept.toALCX, subst, ELXConcept.subst_and, ihC, ihD]
  | existsR r C ih => simp only [ELXConcept.toALCX, subst, ELXConcept.subst_existsR, ih]

end ALCXConcept

namespace ALCXAxiom

variable {NC : Type u} {NR : Type v} {NX : Type w}

/-- Positive subconcepts `sub^+(C ⊑ D)` of an `ALCX` axiom
(Definition 1, footnote 3 of `arXiv:2308.08252`). -/
def subPos (α : ALCXAxiom NC NR NX) : Set (ALCXConcept NC NR NX) :=
  α.rhs.subPol true ∪ α.lhs.subPol false

/-- Negative subconcepts `sub^-(C ⊑ D)` of an `ALCX` axiom
(Definition 1, footnote 3 of `arXiv:2308.08252`). -/
def subNeg (α : ALCXAxiom NC NR NX) : Set (ALCXConcept NC NR NX) :=
  α.rhs.subPol false ∪ α.lhs.subPol true

/-- Concept variables occurring in an `ALCX` axiom. -/
def vars (α : ALCXAxiom NC NR NX) : Set NX :=
  α.lhs.vars ∪ α.rhs.vars

@[simp] theorem subPos_mk (C D : ALCXConcept NC NR NX) :
    (ALCXAxiom.mk C D).subPos = D.subPol true ∪ C.subPol false := by rfl

@[simp] theorem subNeg_mk (C D : ALCXConcept NC NR NX) :
    (ALCXAxiom.mk C D).subNeg = D.subPol false ∪ C.subPol true := by rfl

@[simp] theorem vars_mk (C D : ALCXConcept NC NR NX) :
    (ALCXAxiom.mk C D).vars = C.vars ∪ D.vars := by rfl

/-- An `ALCX` axiom is ground if it contains no concept variables. -/
def IsGround (α : ALCXAxiom NC NR NX) : Prop :=
  α.vars = ∅

/-- Apply a substitution to an `ALCX` axiom. -/
@[expose] def subst (θ : NX → ALCXConcept NC NR NX) (α : ALCXAxiom NC NR NX) :
    ALCXAxiom NC NR NX :=
  ⟨α.lhs.subst θ, α.rhs.subst θ⟩

@[simp] theorem subst_lhs (θ : NX → ALCXConcept NC NR NX) (α : ALCXAxiom NC NR NX) :
    (α.subst θ).lhs = α.lhs.subst θ := rfl
@[simp] theorem subst_rhs (θ : NX → ALCXConcept NC NR NX) (α : ALCXAxiom NC NR NX) :
    (α.subst θ).rhs = α.rhs.subst θ := rfl

/-- The `H`-ground instances `α_{↓ H}` of an `ALCX` axiom `α`. -/
def instances (H : Set (ALCXConcept NC NR NX)) (α : ALCXAxiom NC NR NX) :
    ALCXOntology NC NR NX :=
  {β | ∃ θ : NX → ALCXConcept NC NR NX, (∀ X ∈ α.vars, θ X ∈ H) ∧ β = α.subst θ}

theorem mem_instances {H : Set (ALCXConcept NC NR NX)} {α β : ALCXAxiom NC NR NX} :
    β ∈ α.instances H ↔
      ∃ θ : NX → ALCXConcept NC NR NX, (∀ X ∈ α.vars, θ X ∈ H) ∧ β = α.subst θ := by rfl

end ALCXAxiom

/-- The `H`-ground instances `K_{↓ H}` of an `ALCX` ontology `K`. -/
def ALCXOntology.instances {NC : Type u} {NR : Type v} {NX : Type w}
    (H : Set (ALCXConcept NC NR NX)) (K : ALCXOntology NC NR NX) : ALCXOntology NC NR NX :=
  ⋃ β ∈ K, β.instances H

theorem ALCXOntology.mem_instances {NC : Type u} {NR : Type v} {NX : Type w}
    {H : Set (ALCXConcept NC NR NX)} {K : ALCXOntology NC NR NX} {γ : ALCXAxiom NC NR NX} :
    γ ∈ ALCXOntology.instances H K ↔ ∃ β ∈ K, γ ∈ β.instances H := by
  simp only [ALCXOntology.instances, Set.mem_iUnion, exists_prop]

end Papers.arxiv_2308_08252
