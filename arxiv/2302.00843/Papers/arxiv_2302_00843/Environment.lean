module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Timothy Bennett, "Computational Dualism and Objective Superintelligence",
arXiv:2302.00843 (v1), https://arxiv.org/abs/2302.00843 (DOI: 10.1007/978-3-031-65572-2_3).
Original paper copyright (c) 2023 Michael Timothy Bennett, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Lattice.Order

import Mathlib.Data.Set.Finite.Powerset

/-!
# Environment and Abstraction Layers (`arXiv:2302.00843`)

Formalization of the pancomputational environment model and abstraction layers from Section 2 of
Michael Timothy Bennett, *Computational Dualism and Objective Superintelligence*
(`arXiv:2302.00843v1`, <https://arxiv.org/abs/2302.00843>).

Given a type of states `Φ : Type u`, declarative programs are subsets `f : Set Φ` (truth
conditions). A declarative program `f` is a fact about `φ : Φ` when `φ ∈ f`, a set of programs
`l : Set (Set Φ)` is an aspect of `φ` when every program in `l` is a fact about `φ` (equivalently
`φ ∈ ⋂₀ l`), and `l` is an aspect of the environment (realised by `φ`) when `(⋂₀ l).Nonempty`
(resp. `φ ∈ ⋂₀ l`). Selecting a vocabulary `v : Set (Set Φ)` defines an abstraction layer whose
formal language `language v` consists of all environmental aspects `l ⊆ v`, with truth at `φ`
(`IsTrueAt v φ l`), statement completion (`IsCompletion v x y`), statement and set extensions
(`stmtExt v x` and `setExt v X`), and extensional equivalence (`StmtEquiv v x y`).

## Main declarations

* `Papers.arxiv_2302_00843.IsFactAbout`, `Papers.arxiv_2302_00843.IsStateAspect`,
  `Papers.arxiv_2302_00843.IsEnvAspect`, `Papers.arxiv_2302_00843.IsRealisedBy`:
  facts about states, aspects of states, aspects of the environment, and state realisation.
* `Papers.arxiv_2302_00843.HasNoAbstraction`, `Papers.arxiv_2302_00843.language`,
  `Papers.arxiv_2302_00843.IsTrueAt`, `Papers.arxiv_2302_00843.IsCompletion`:
  abstraction-layer vocabularies, formal languages `L_v`, truth given a state, completion, and
  contravariant truth propagation (`Papers.arxiv_2302_00843.isTrueAt_of_isCompletion`).
* `Papers.arxiv_2302_00843.stmtExt`, `Papers.arxiv_2302_00843.setExt`,
  `Papers.arxiv_2302_00843.StmtEquiv`: extensions `E_x` and `E_X`, extensional equivalence of
  statements, and injectivity of `stmtExt v` on `language v`
  (`Papers.arxiv_2302_00843.stmtEquiv_iff_eq_of_mem_language`).
* `Papers.arxiv_2302_00843.language_finite`, `Papers.arxiv_2302_00843.stmtExt_finite`,
  `Papers.arxiv_2302_00843.setExt_finite`,
  `Papers.arxiv_2302_00843.ncard_stmtExt_le_of_subset`,
  `Papers.arxiv_2302_00843.ncard_stmtExt_lt_of_isCompletion`: finiteness and cardinality bounds
  under finite vocabularies.
* `Papers.arxiv_2302_00843.exampleEnvLayer_witness`: non-degenerate concrete witness on
  `Φ = Fin 3`.

## Source correspondence

* Section 2, Definition 1 (`\label{environment}`, `main.tex` lines 163–171):
  `Papers.arxiv_2302_00843.IsFactAbout`, `Papers.arxiv_2302_00843.IsStateAspect`,
  `Papers.arxiv_2302_00843.IsEnvAspect`, `Papers.arxiv_2302_00843.IsRealisedBy`,
  `Papers.arxiv_2302_00843.isEnvAspect_of_isRealisedBy`,
  `Papers.arxiv_2302_00843.isRealisedBy_mono`, `Papers.arxiv_2302_00843.isEnvAspect_mono`,
  `Papers.arxiv_2302_00843.isRealisedBy_empty`.
* Section 2, Definition 2 (`\label{abstractionlayer}`, `main.tex` lines 179–193):
  `Papers.arxiv_2302_00843.HasNoAbstraction`, `Papers.arxiv_2302_00843.language`,
  `Papers.arxiv_2302_00843.IsTrueAt`, `Papers.arxiv_2302_00843.IsCompletion`,
  `Papers.arxiv_2302_00843.isTrueAt_of_isCompletion`, `Papers.arxiv_2302_00843.stmtExt`,
  `Papers.arxiv_2302_00843.setExt`, `Papers.arxiv_2302_00843.StmtEquiv`,
  `Papers.arxiv_2302_00843.stmtEquiv_iff_eq_of_mem_language`.
-/

@[expose] public section

namespace Papers.arxiv_2302_00843

universe u

section Environment

variable {Φ : Type u}

/-- A declarative program `f : Set Φ` is a *truth* or *fact* about state `φ : Φ` iff `φ ∈ f`. -/
def IsFactAbout (φ : Φ) (f : Set Φ) : Prop :=
  φ ∈ f

/-- Definitional unfolding of `IsFactAbout`. -/
theorem isFactAbout_def (φ : Φ) (f : Set Φ) :
    IsFactAbout φ f = (φ ∈ f) := rfl

/-- Membership characterization of `IsFactAbout`. -/
@[simp, grind =]
theorem isFactAbout_iff {φ : Φ} {f : Set Φ} :
    IsFactAbout φ f ↔ φ ∈ f := Iff.rfl

/-- A set `l : Set (Set Φ)` of declarative programs is an *aspect of state* `φ` iff every
`f ∈ l` is a fact about `φ` and `φ ∈ ⋂₀ l`. -/
def IsStateAspect (φ : Φ) (l : Set (Set Φ)) : Prop :=
  (∀ f ∈ l, IsFactAbout φ f) ∧ φ ∈ ⋂₀ l

/-- Definitional unfolding of `IsStateAspect`. -/
theorem isStateAspect_def (φ : Φ) (l : Set (Set Φ)) :
    IsStateAspect φ l = ((∀ f ∈ l, IsFactAbout φ f) ∧ φ ∈ ⋂₀ l) := rfl

/-- Characterization of `IsStateAspect φ l` as membership in the intersection `⋂₀ l`. -/
@[simp, grind =]
theorem isStateAspect_iff {φ : Φ} {l : Set (Set Φ)} :
    IsStateAspect φ l ↔ φ ∈ ⋂₀ l := by
  simp [IsStateAspect, Set.mem_sInter]

/-- A set `l : Set (Set Φ)` of declarative programs is an *aspect of the environment* iff it is
an aspect of some state `φ` and `(⋂₀ l).Nonempty`. -/
def IsEnvAspect (l : Set (Set Φ)) : Prop :=
  (∃ φ : Φ, IsStateAspect φ l) ∧ (⋂₀ l).Nonempty

/-- Definitional unfolding of `IsEnvAspect`. -/
theorem isEnvAspect_def (l : Set (Set Φ)) :
    IsEnvAspect l = ((∃ φ : Φ, IsStateAspect φ l) ∧ (⋂₀ l).Nonempty) := rfl

/-- Characterization of `IsEnvAspect l` as nonemptiness of `⋂₀ l`. -/
@[simp, grind =]
theorem isEnvAspect_iff {l : Set (Set Φ)} :
    IsEnvAspect l ↔ (⋂₀ l).Nonempty := by
  simp [IsEnvAspect, Set.Nonempty]

/-- An aspect `l : Set (Set Φ)` is *realised* by state `φ` iff `l` is an aspect of the
environment and an aspect of `φ`. -/
def IsRealisedBy (φ : Φ) (l : Set (Set Φ)) : Prop :=
  IsEnvAspect l ∧ IsStateAspect φ l

/-- Definitional unfolding of `IsRealisedBy`. -/
theorem isRealisedBy_def (φ : Φ) (l : Set (Set Φ)) :
    IsRealisedBy φ l = (IsEnvAspect l ∧ IsStateAspect φ l) := rfl

/-- Characterization of `IsRealisedBy φ l` as `φ ∈ ⋂₀ l`. -/
@[simp, grind =]
theorem isRealisedBy_iff {φ : Φ} {l : Set (Set Φ)} :
    IsRealisedBy φ l ↔ φ ∈ ⋂₀ l :=
  ⟨fun h ↦ isStateAspect_iff.mp h.2,
    fun h ↦ ⟨isEnvAspect_iff.mpr ⟨φ, h⟩, isStateAspect_iff.mpr h⟩⟩

/-- Every aspect realised by a state is an aspect of the environment. -/
theorem isEnvAspect_of_isRealisedBy {φ : Φ} {l : Set (Set Φ)} (h : IsRealisedBy φ l) :
    IsEnvAspect l :=
  h.1

/-- State realisation is antitone in the set of declarative programs: any subset of a realised
aspect is also realised by the same state. -/
theorem isRealisedBy_mono {φ : Φ} {l₁ l₂ : Set (Set Φ)} (hsub : l₁ ⊆ l₂)
    (h : IsRealisedBy φ l₂) : IsRealisedBy φ l₁ :=
  isRealisedBy_iff.mpr (Set.sInter_subset_sInter hsub (isRealisedBy_iff.mp h))

/-- Environmental aspecthood is antitone in the set of declarative programs. -/
theorem isEnvAspect_mono {l₁ l₂ : Set (Set Φ)} (hsub : l₁ ⊆ l₂) (h : IsEnvAspect l₂) :
    IsEnvAspect l₁ :=
  isEnvAspect_iff.mpr ((isEnvAspect_iff.mp h).mono (Set.sInter_subset_sInter hsub))

/-- The empty set of declarative programs is an aspect of the environment when `Φ` is nonempty. -/
theorem isEnvAspect_empty [Nonempty Φ] :
    IsEnvAspect (∅ : Set (Set Φ)) := by
  rw [isEnvAspect_iff]
  simp

/-- The empty set of declarative programs is realised by every state `φ : Φ`. -/
theorem isRealisedBy_empty (φ : Φ) :
    IsRealisedBy φ (∅ : Set (Set Φ)) := by
  rw [isRealisedBy_iff]
  simp

end Environment

section AbstractionLayer

variable {Φ : Type u}

/-- There is *no abstraction* when the vocabulary `v` equals the full powerset `Set.univ` of
declarative programs on `Φ`. -/
def HasNoAbstraction (v : Set (Set Φ)) : Prop :=
  v = Set.univ

/-- Definitional unfolding of `HasNoAbstraction`. -/
theorem hasNoAbstraction_def (v : Set (Set Φ)) :
    HasNoAbstraction v = (v = Set.univ) := rfl

/-- Characterization of `HasNoAbstraction v` as `v = Set.univ`. -/
@[simp, grind =]
theorem hasNoAbstraction_iff {v : Set (Set Φ)} :
    HasNoAbstraction v ↔ v = Set.univ := Iff.rfl

/-- The *formal language* `L_v` of an abstraction layer with vocabulary `v : Set (Set Φ)` is the
set of all environmental aspects `l ⊆ v`. Elements of `language v` are called *statements*. -/
def language (v : Set (Set Φ)) : Set (Set (Set Φ)) :=
  {l | l ⊆ v ∧ (⋂₀ l).Nonempty}

/-- Definitional unfolding of `language`. -/
theorem language_def (v : Set (Set Φ)) :
    language v = {l | l ⊆ v ∧ (⋂₀ l).Nonempty} := rfl

/-- Membership characterization for `language v`. -/
@[simp, grind =]
theorem mem_language_iff {v : Set (Set Φ)} {l : Set (Set Φ)} :
    l ∈ language v ↔ l ⊆ v ∧ (⋂₀ l).Nonempty := Iff.rfl

/-- A set of declarative programs belongs to `language v` iff it is a subset of `v` and an
aspect of the environment. -/
theorem mem_language_iff_subset_isEnvAspect {v : Set (Set Φ)} {l : Set (Set Φ)} :
    l ∈ language v ↔ l ⊆ v ∧ IsEnvAspect l := by
  simp

/-- Enlarging the vocabulary enlarges the formal language. -/
theorem language_mono {v₁ v₂ : Set (Set Φ)} (h : v₁ ⊆ v₂) :
    language v₁ ⊆ language v₂ :=
  fun _ hl ↦ ⟨hl.1.trans h, hl.2⟩

/-- When `Φ` is nonempty, the empty statement `∅` belongs to `language v` for every vocabulary. -/
theorem empty_mem_language [Nonempty Φ] (v : Set (Set Φ)) :
    (∅ : Set (Set Φ)) ∈ language v :=
  ⟨Set.empty_subset v, by simp⟩

/-- Under no abstraction (`v = Set.univ`), the formal language consists of all aspects of the
environment. -/
theorem language_univ :
    language (Set.univ : Set (Set Φ)) = {l | IsEnvAspect l} := by
  ext l
  simp

/-- A statement `l` in vocabulary `v` is *true* given state `φ` iff `l ∈ language v` and `l` is
realised by `φ`. -/
def IsTrueAt (v : Set (Set Φ)) (φ : Φ) (l : Set (Set Φ)) : Prop :=
  l ∈ language v ∧ IsRealisedBy φ l

/-- Definitional unfolding of `IsTrueAt`. -/
theorem isTrueAt_def (v : Set (Set Φ)) (φ : Φ) (l : Set (Set Φ)) :
    IsTrueAt v φ l = (l ∈ language v ∧ IsRealisedBy φ l) := rfl

/-- Characterization of truth at a state `φ` in vocabulary `v`. -/
@[simp, grind =]
theorem isTrueAt_iff {v : Set (Set Φ)} {φ : Φ} {l : Set (Set Φ)} :
    IsTrueAt v φ l ↔ l ∈ language v ∧ IsRealisedBy φ l := Iff.rfl

/-- Expanded characterization of `IsTrueAt v φ l` in terms of vocabulary inclusion and `⋂₀ l`. -/
theorem isTrueAt_iff_subset_mem_sInter {v : Set (Set Φ)} {φ : Φ} {l : Set (Set Φ)} :
    IsTrueAt v φ l ↔ l ⊆ v ∧ φ ∈ ⋂₀ l :=
  ⟨fun ⟨hl, hφ⟩ ↦ ⟨hl.1, isRealisedBy_iff.mp hφ⟩,
    fun ⟨hsub, hmem⟩ ↦ ⟨⟨hsub, ⟨φ, hmem⟩⟩, isRealisedBy_iff.mpr hmem⟩⟩

/-- In vocabulary `v`, statement `y` is a *completion* of statement `x` iff both `x` and `y` are
statements in `language v` and `x ⊆ y`. -/
def IsCompletion (v : Set (Set Φ)) (x y : Set (Set Φ)) : Prop :=
  x ∈ language v ∧ y ∈ language v ∧ x ⊆ y

/-- Definitional unfolding of `IsCompletion`. -/
theorem isCompletion_def (v : Set (Set Φ)) (x y : Set (Set Φ)) :
    IsCompletion v x y = (x ∈ language v ∧ y ∈ language v ∧ x ⊆ y) := rfl

/-- Characterization of `IsCompletion v x y`. -/
@[simp, grind =]
theorem isCompletion_iff {v : Set (Set Φ)} {x y : Set (Set Φ)} :
    IsCompletion v x y ↔ x ∈ language v ∧ y ∈ language v ∧ x ⊆ y := Iff.rfl

/-- Truth is contravariant along statement completion: if `y` is a completion of `x` and `y` is
true at state `φ`, then `x` is true at `φ`. -/
theorem isTrueAt_of_isCompletion {v : Set (Set Φ)} {φ : Φ} {x y : Set (Set Φ)}
    (hcomp : IsCompletion v x y) (hy : IsTrueAt v φ y) : IsTrueAt v φ x :=
  ⟨hcomp.1, isRealisedBy_mono hcomp.2.2 hy.2⟩

/-- Every statement in `language v` is a completion of itself. -/
theorem isCompletion_refl {v : Set (Set Φ)} {x : Set (Set Φ)} (hx : x ∈ language v) :
    IsCompletion v x x :=
  ⟨hx, hx, Set.Subset.rfl⟩

/-- Statement completion is transitive. -/
theorem isCompletion_trans {v : Set (Set Φ)} {x y z : Set (Set Φ)}
    (hxy : IsCompletion v x y) (hyz : IsCompletion v y z) : IsCompletion v x z :=
  ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

/-- Mutual completions in `language v` are equal. -/
theorem isCompletion_antisymm {v : Set (Set Φ)} {x y : Set (Set Φ)}
    (hxy : IsCompletion v x y) (hyx : IsCompletion v y x) : x = y :=
  Set.Subset.antisymm hxy.2.2 hyx.2.2

/-- The *extension* `E_x` of a statement `x` in vocabulary `v` is the set of all statements
`y ∈ language v` extending `x`. -/
def stmtExt (v : Set (Set Φ)) (x : Set (Set Φ)) : Set (Set (Set Φ)) :=
  {y ∈ language v | x ⊆ y}

/-- Definitional unfolding of `stmtExt`. -/
theorem stmtExt_def (v : Set (Set Φ)) (x : Set (Set Φ)) :
    stmtExt v x = {y ∈ language v | x ⊆ y} := rfl

/-- Membership characterization for `stmtExt v x`. -/
@[simp, grind =]
theorem mem_stmtExt_iff {v : Set (Set Φ)} {x y : Set (Set Φ)} :
    y ∈ stmtExt v x ↔ y ∈ language v ∧ x ⊆ y := Iff.rfl

/-- Every statement `x ∈ language v` belongs to its own extension `stmtExt v x`. -/
theorem self_mem_stmtExt {v : Set (Set Φ)} {x : Set (Set Φ)} (hx : x ∈ language v) :
    x ∈ stmtExt v x :=
  ⟨hx, Set.Subset.rfl⟩

/-- Statement extension is antitone in the statement: `x ⊆ y` implies
`stmtExt v y ⊆ stmtExt v x`. -/
theorem stmtExt_anti {v : Set (Set Φ)} {x y : Set (Set Φ)} (h : x ⊆ y) :
    stmtExt v y ⊆ stmtExt v x :=
  fun _ hz ↦ ⟨hz.1, h.trans hz.2⟩

/-- Statement extension is monotone in the vocabulary. -/
theorem stmtExt_mono_vocab {v₁ v₂ : Set (Set Φ)} (h : v₁ ⊆ v₂) (x : Set (Set Φ)) :
    stmtExt v₁ x ⊆ stmtExt v₂ x :=
  fun _ hy ↦ ⟨language_mono h hy.1, hy.2⟩

/-- Every element of `stmtExt v x` belongs to `language v`. -/
theorem stmtExt_subset_language (v : Set (Set Φ)) (x : Set (Set Φ)) :
    stmtExt v x ⊆ language v :=
  fun _ hy ↦ hy.1

/-- The extension of the empty set of programs is the entire formal language `language v`. -/
theorem stmtExt_empty (v : Set (Set Φ)) :
    stmtExt v (∅ : Set (Set Φ)) = language v := by
  ext y
  simp

/-- For `x ∈ language v`, `stmtExt v x` is precisely the set of all completions of `x`. -/
theorem mem_stmtExt_iff_isCompletion {v : Set (Set Φ)} {x : Set (Set Φ)}
    (hx : x ∈ language v) {y : Set (Set Φ)} :
    y ∈ stmtExt v x ↔ IsCompletion v x y :=
  ⟨fun hy ↦ ⟨hx, hy.1, hy.2⟩, fun hcomp ↦ ⟨hcomp.2.1, hcomp.2.2⟩⟩

/-- If `x` is not a valid statement in `language v`, then `stmtExt v x` is empty. -/
theorem stmtExt_eq_empty_of_not_mem_language {v : Set (Set Φ)} {x : Set (Set Φ)}
    (hx : x ∉ language v) : stmtExt v x = ∅ := by
  ext y
  simp only [mem_stmtExt_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hy hsub
  exact hx ⟨hsub.trans hy.1, hy.2.mono (Set.sInter_subset_sInter hsub)⟩

/-- The *extension* `E_X` of a set of statements `X : Set (Set (Set Φ))` in vocabulary `v` is
the union `⋃ x ∈ X, stmtExt v x`. -/
def setExt (v : Set (Set Φ)) (X : Set (Set (Set Φ))) : Set (Set (Set Φ)) :=
  ⋃ x ∈ X, stmtExt v x

/-- Definitional unfolding of `setExt`. -/
theorem setExt_def (v : Set (Set Φ)) (X : Set (Set (Set Φ))) :
    setExt v X = ⋃ x ∈ X, stmtExt v x := rfl

/-- Membership characterization for `setExt v X`. -/
@[simp, grind =]
theorem mem_setExt_iff {v : Set (Set Φ)} {X : Set (Set (Set Φ))} {y : Set (Set Φ)} :
    y ∈ setExt v X ↔ ∃ x ∈ X, y ∈ stmtExt v x := by
  simp only [setExt, Set.mem_iUnion, exists_prop]

/-- Set extension is monotone in `X`. -/
theorem setExt_mono {v : Set (Set Φ)} {X Y : Set (Set (Set Φ))} (h : X ⊆ Y) :
    setExt v X ⊆ setExt v Y := by
  intro y hy
  rcases mem_setExt_iff.mp hy with ⟨x, hx, hyx⟩
  exact mem_setExt_iff.mpr ⟨x, h hx, hyx⟩

/-- Set extension is monotone in the vocabulary. -/
theorem setExt_mono_vocab {v₁ v₂ : Set (Set Φ)} (h : v₁ ⊆ v₂) (X : Set (Set (Set Φ))) :
    setExt v₁ X ⊆ setExt v₂ X := by
  intro y hy
  rcases mem_setExt_iff.mp hy with ⟨x, hx, hyx⟩
  exact mem_setExt_iff.mpr ⟨x, hx, stmtExt_mono_vocab h x hyx⟩

/-- Every element of `setExt v X` belongs to `language v`. -/
theorem setExt_subset_language (v : Set (Set Φ)) (X : Set (Set (Set Φ))) :
    setExt v X ⊆ language v := by
  intro y hy
  rcases mem_setExt_iff.mp hy with ⟨x, _, hyx⟩
  exact stmtExt_subset_language v x hyx

/-- The extension of the empty set of statements is empty. -/
@[simp]
theorem setExt_empty (v : Set (Set Φ)) :
    setExt v (∅ : Set (Set (Set Φ))) = ∅ := by
  ext y
  simp

/-- The extension of a singleton `{x}` equals `stmtExt v x`. -/
@[simp]
theorem setExt_singleton (v : Set (Set Φ)) (x : Set (Set Φ)) :
    setExt v ({x} : Set (Set (Set Φ))) = stmtExt v x := by
  ext y
  simp

/-- Set extension distributes over binary unions. -/
@[simp]
theorem setExt_union (v : Set (Set Φ)) (X Y : Set (Set (Set Φ))) :
    setExt v (X ∪ Y) = setExt v X ∪ setExt v Y := by
  ext y
  simp only [mem_setExt_iff, Set.mem_union]
  constructor
  · rintro ⟨x, hx | hx, hyx⟩
    · exact Or.inl ⟨x, hx, hyx⟩
    · exact Or.inr ⟨x, hx, hyx⟩
  · rintro (⟨x, hx, hyx⟩ | ⟨x, hx, hyx⟩)
    · exact ⟨x, Or.inl hx, hyx⟩
    · exact ⟨x, Or.inr hx, hyx⟩

/-- For any `x ∈ X`, `stmtExt v x` is a subset of `setExt v X`. -/
theorem stmtExt_subset_setExt {v : Set (Set Φ)} {X : Set (Set (Set Φ))} {x : Set (Set Φ)}
    (hx : x ∈ X) : stmtExt v x ⊆ setExt v X :=
  fun _ hy ↦ mem_setExt_iff.mpr ⟨x, hx, hy⟩

/-- If `∅ ∈ X`, then the extension `setExt v X` is the entire formal language `language v`. -/
theorem setExt_eq_language_of_empty_mem {v : Set (Set Φ)} {X : Set (Set (Set Φ))}
    (h : (∅ : Set (Set Φ)) ∈ X) : setExt v X = language v := by
  apply Set.Subset.antisymm (setExt_subset_language v X)
  intro y hy
  exact mem_setExt_iff.mpr ⟨∅, h, hy, Set.empty_subset y⟩

/-- Two sets of declarative programs `x` and `y` are *equivalent* in vocabulary `v` iff they have
the same extension `stmtExt v x = stmtExt v y`. -/
def StmtEquiv (v : Set (Set Φ)) (x y : Set (Set Φ)) : Prop :=
  stmtExt v x = stmtExt v y

/-- Definitional unfolding of `StmtEquiv`. -/
theorem stmtEquiv_def (v : Set (Set Φ)) (x y : Set (Set Φ)) :
    StmtEquiv v x y = (stmtExt v x = stmtExt v y) := rfl

/-- Characterization of `StmtEquiv v x y` as `stmtExt v x = stmtExt v y`. -/
@[simp, grind =]
theorem stmtEquiv_iff {v : Set (Set Φ)} {x y : Set (Set Φ)} :
    StmtEquiv v x y ↔ stmtExt v x = stmtExt v y := Iff.rfl

/-- `StmtEquiv v` is an equivalence relation on `Set (Set Φ)`. -/
theorem stmtEquiv_equivalence (v : Set (Set Φ)) :
    Equivalence (StmtEquiv v) :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- On valid statements in `language v`, extensional equivalence coincides with equality:
two statements `x, y ∈ language v` satisfy `stmtExt v x = stmtExt v y` iff `x = y`. -/
theorem stmtEquiv_iff_eq_of_mem_language {v : Set (Set Φ)} {x y : Set (Set Φ)}
    (hx : x ∈ language v) (hy : y ∈ language v) :
    StmtEquiv v x y ↔ x = y := by
  constructor
  · intro h
    have heq := stmtEquiv_iff.mp h
    have hxy : y ⊆ x := (mem_stmtExt_iff.mp (heq ▸ self_mem_stmtExt hx)).2
    have hyx : x ⊆ y := (mem_stmtExt_iff.mp (heq.symm ▸ self_mem_stmtExt hy)).2
    exact Set.Subset.antisymm hyx hxy
  · rintro rfl
    rfl

end AbstractionLayer

section Finiteness

variable {Φ : Type u}

/-- If the vocabulary `v` is finite, then the formal language `language v` is finite. -/
theorem language_finite {v : Set (Set Φ)} (hv : v.Finite) :
    (language v).Finite :=
  hv.powerset.subset fun _ hl ↦ hl.1

/-- If the vocabulary `v` is finite, then the extension `stmtExt v x` of any `x` is finite. -/
theorem stmtExt_finite {v : Set (Set Φ)} (hv : v.Finite) (x : Set (Set Φ)) :
    (stmtExt v x).Finite :=
  (language_finite hv).subset (stmtExt_subset_language v x)

/-- If the vocabulary `v` is finite, then the extension `setExt v X` of any `X` is finite. -/
theorem setExt_finite {v : Set (Set Φ)} (hv : v.Finite) (X : Set (Set (Set Φ))) :
    (setExt v X).Finite :=
  (language_finite hv).subset (setExt_subset_language v X)

/-- Under a finite vocabulary `v`, `x ⊆ y` implies `(stmtExt v y).ncard ≤ (stmtExt v x).ncard`. -/
theorem ncard_stmtExt_le_of_subset {v : Set (Set Φ)} (hv : v.Finite)
    {x y : Set (Set Φ)} (h : x ⊆ y) :
    (stmtExt v y).ncard ≤ (stmtExt v x).ncard :=
  Set.ncard_le_ncard (stmtExt_anti h) (stmtExt_finite hv x)

/-- Under a finite vocabulary `v`, a strict completion `y` of `x` (`IsCompletion v x y` with
`x ≠ y`) has strictly smaller extension cardinality `(stmtExt v y).ncard < (stmtExt v x).ncard`. -/
theorem ncard_stmtExt_lt_of_isCompletion {v : Set (Set Φ)} (hv : v.Finite)
    {x y : Set (Set Φ)} (hcomp : IsCompletion v x y) (hne : x ≠ y) :
    (stmtExt v y).ncard < (stmtExt v x).ncard := by
  refine Set.ncard_lt_ncard ?_ (stmtExt_finite hv x)
  rw [Set.ssubset_iff_of_subset (stmtExt_anti hcomp.2.2)]
  refine ⟨x, self_mem_stmtExt hcomp.1, ?_⟩
  intro hx
  exact hne (Set.Subset.antisymm hcomp.2.2 (mem_stmtExt_iff.mp hx).2)

end Finiteness

section Witness

/-- Non-degenerate concrete example on `Φ = Fin 3` witnessing a proper finite abstraction layer
(`v ≠ Set.univ`), realised statements, completion truth propagation from `y` to `x`, failure of
converse truth propagation, and distinct non-equivalent statements. -/
theorem exampleEnvLayer_witness :
    ∃ (v : Set (Set (Fin 3))) (x y z : Set (Set (Fin 3))),
      ¬ HasNoAbstraction v ∧
      v.Finite ∧
      x ∈ language v ∧
      y ∈ language v ∧
      z ∈ language v ∧
      IsCompletion v x y ∧
      IsTrueAt v (1 : Fin 3) y ∧
      IsTrueAt v (1 : Fin 3) x ∧
      IsTrueAt v (0 : Fin 3) x ∧
      ¬ IsTrueAt v (0 : Fin 3) y ∧
      x ≠ z ∧
      ¬ StmtEquiv v x z := by
  let f₀ : Set (Fin 3) := {0, 1}
  let f₁ : Set (Fin 3) := {1, 2}
  let f₂ : Set (Fin 3) := {0}
  let v : Set (Set (Fin 3)) := {f₀, f₁}
  let x : Set (Set (Fin 3)) := {f₀}
  let y : Set (Set (Fin 3)) := {f₀, f₁}
  let z : Set (Set (Fin 3)) := {f₁}
  have hf₀_ne_f₂ : f₀ ≠ f₂ := by
    intro h
    have h1 : (1 : Fin 3) ∈ f₀ := by simp [f₀]
    rw [h] at h1
    simp [f₂] at h1
  have hf₁_ne_f₂ : f₁ ≠ f₂ := by
    intro h
    have h1 : (1 : Fin 3) ∈ f₁ := by simp [f₁]
    rw [h] at h1
    simp [f₂] at h1
  have hv_ne : ¬ HasNoAbstraction v := by
    rw [hasNoAbstraction_iff]
    intro h
    have hf₂ : f₂ ∈ v := h ▸ Set.mem_univ f₂
    simp only [v, Set.mem_insert_iff, Set.mem_singleton_iff] at hf₂
    rcases hf₂ with h0 | h1
    · exact hf₀_ne_f₂ h0.symm
    · exact hf₁_ne_f₂ h1.symm
  have hv_fin : v.Finite := (Set.finite_singleton f₁).insert f₀
  have hx_mem : x ∈ language v := by
    refine ⟨Set.singleton_subset_iff.mpr (Set.mem_insert f₀ {f₁}), ⟨0, ?_⟩⟩
    simp [x, f₀]
  have hy_mem : y ∈ language v := by
    refine ⟨Set.Subset.rfl, ⟨1, ?_⟩⟩
    simp [y, f₀, f₁]
  have hz_mem : z ∈ language v := by
    refine ⟨Set.singleton_subset_iff.mpr (Set.mem_insert_of_mem f₀ rfl), ⟨1, ?_⟩⟩
    simp [z, f₁]
  have hcomp : IsCompletion v x y :=
    ⟨hx_mem, hy_mem, Set.singleton_subset_iff.mpr (Set.mem_insert f₀ {f₁})⟩
  have hy_true1 : IsTrueAt v (1 : Fin 3) y :=
    ⟨hy_mem, isRealisedBy_iff.mpr (by simp [y, f₀, f₁])⟩
  have hx_true1 : IsTrueAt v (1 : Fin 3) x :=
    isTrueAt_of_isCompletion hcomp hy_true1
  have hx_true0 : IsTrueAt v (0 : Fin 3) x :=
    ⟨hx_mem, isRealisedBy_iff.mpr (by simp [x, f₀])⟩
  have hy_not_true0 : ¬ IsTrueAt v (0 : Fin 3) y := by
    intro h
    have hmem := isRealisedBy_iff.mp h.2
    simp [y, f₀, f₁] at hmem
  have hx_ne_z : x ≠ z := by
    intro h
    have hf₀_mem : f₀ ∈ z := h ▸ Set.mem_singleton f₀
    rw [Set.mem_singleton_iff] at hf₀_mem
    have h0 : (0 : Fin 3) ∈ f₀ := by simp [f₀]
    rw [hf₀_mem] at h0
    simp [f₁] at h0
  have hx_nequiv_z : ¬ StmtEquiv v x z := by
    rw [stmtEquiv_iff_eq_of_mem_language hx_mem hz_mem]
    exact hx_ne_z
  exact ⟨v, x, y, z, hv_ne, hv_fin, hx_mem, hy_mem, hz_mem, hcomp, hy_true1, hx_true1,
    hx_true0, hy_not_true0, hx_ne_z, hx_nequiv_z⟩

end Witness

end Papers.arxiv_2302_00843

end
