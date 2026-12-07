module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Gu, Alexander V. Gheorghiu, David J.
   Pym, "Proof-theoretic Semantics for the Logic of Bunched Implications", arXiv:2311.16719
   (v2), https://arxiv.org/abs/2311.16719v2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Data.Finset.Union

/-!
# BI Formulas, Bunches, Contextual Bunches, and Coherent Equivalence

Formalization of Section 2 (`sec:bi`) of *Proof-theoretic Semantics for the Logic of Bunched
Implications* (`arXiv:2311.16719v2`): BI propositional formulas `BIFormula`, syntactic bunches
`Bunch`, one-hole contextual bunches `CtxBunch`, coherent equivalence `BunchEquiv`, alternation
hole depth `CtxBunch.holeDepth`, and the worked bunch examples under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_16719.BIFormula`: BI formulas over an arbitrary atom type `At : Type u`,
  with `subformulas`.
- `Papers.arxiv_2311_16719.Bunch`: bunched contexts over `X : Type u` with additive (`aunit`,
  `acomma`) and multiplicative (`munit`, `mcomma`) structure, functorial `map`, and `holeCount`.
- `Papers.arxiv_2311_16719.CtxBunch`: one-hole contextual bunches with `plug`, `comp`, `map`,
  equivalence `toBunchOption` with single-hole bunches in `Bunch (Option X)`, `treeDepth`, and
  alternation `holeDepth`.
- `Papers.arxiv_2311_16719.BunchEquiv`: coherent equivalence `≡` on bunches.

## Source correspondence

- `manuscript.tex` (`def:formulae`, line 339): `BIFormula`.
- `def:bunch` (line 348), `ex:bunch-sub` (line 361): `Bunch`, `example_bunchSub`.
- Contextual Bunch (line 367), `ex:bunch-with-hole` (line 374): `CtxBunch`,
  `CtxBunch.toBunchOption`, `example_bunchWithHole`.
- `def:coherent-equivalence` (line 380), cont'd example (line 397): `BunchEquiv`,
  `example_bunchSub_equiv`.
- `def:nestDepth` (line 505), `def:holeDepth` (line 515), example (line 519):
  `CtxBunch.holeDepth`, `example_holeDepth`.

## Formalization Notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2311_16719

universe u v w

/-! ### BI Formulas -/

/-- Formulas of the logic of bunched implications (BI) over an arbitrary atom type `At`. -/
inductive BIFormula (At : Type u) : Type u
  /-- Atomic proposition `p ∈ At`. -/
  | atom (p : At) : BIFormula At
  /-- Additive truth constant `⊤`. -/
  | top : BIFormula At
  /-- Additive falsity constant `⊥`. -/
  | bot : BIFormula At
  /-- Multiplicative unit constant `⊤*`. -/
  | mtop : BIFormula At
  /-- Additive conjunction `φ ∧ ψ`. -/
  | and (φ ψ : BIFormula At) : BIFormula At
  /-- Additive disjunction `φ ∨ ψ`. -/
  | or (φ ψ : BIFormula At) : BIFormula At
  /-- Intuitionistic (additive) implication `φ → ψ`. -/
  | imp (φ ψ : BIFormula At) : BIFormula At
  /-- Multiplicative conjunction `φ * ψ`. -/
  | mand (φ ψ : BIFormula At) : BIFormula At
  /-- Multiplicative implication (magic wand) `φ -* ψ`. -/
  | wand (φ ψ : BIFormula At) : BIFormula At
  deriving DecidableEq

namespace BIFormula

section Syntax

variable {At : Type u}

/-- `BIFormula At` is inhabited by `⊤`. -/
instance instInhabited : Inhabited (BIFormula At) := ⟨.top⟩

/-- Immediate subformula membership is strict on structural size. -/
def subformulas [DecidableEq At] : BIFormula At → Finset (BIFormula At)
  | .atom p => {.atom p}
  | .top => {.top}
  | .bot => {.bot}
  | .mtop => {.mtop}
  | .and φ ψ => insert (.and φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .or φ ψ => insert (.or φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .imp φ ψ => insert (.imp φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .mand φ ψ => insert (.mand φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .wand φ ψ => insert (.wand φ ψ) (φ.subformulas ∪ ψ.subformulas)

@[simp]
theorem mem_subformulas_atom [DecidableEq At] (p : At) :
    (.atom p : BIFormula At).subformulas = {.atom p} := rfl

@[simp]
theorem mem_subformulas_top [DecidableEq At] :
    (.top : BIFormula At).subformulas = {.top} := rfl

@[simp]
theorem mem_subformulas_bot [DecidableEq At] :
    (.bot : BIFormula At).subformulas = {.bot} := rfl

@[simp]
theorem mem_subformulas_mtop [DecidableEq At] :
    (.mtop : BIFormula At).subformulas = {.mtop} := rfl

@[simp]
theorem subformulas_and [DecidableEq At] (φ ψ : BIFormula At) :
    (φ.and ψ).subformulas = insert (φ.and ψ) (φ.subformulas ∪ ψ.subformulas) := rfl

@[simp]
theorem subformulas_or [DecidableEq At] (φ ψ : BIFormula At) :
    (φ.or ψ).subformulas = insert (φ.or ψ) (φ.subformulas ∪ ψ.subformulas) := rfl

@[simp]
theorem subformulas_imp [DecidableEq At] (φ ψ : BIFormula At) :
    (φ.imp ψ).subformulas = insert (φ.imp ψ) (φ.subformulas ∪ ψ.subformulas) := rfl

@[simp]
theorem subformulas_mand [DecidableEq At] (φ ψ : BIFormula At) :
    (φ.mand ψ).subformulas = insert (φ.mand ψ) (φ.subformulas ∪ ψ.subformulas) := rfl

@[simp]
theorem subformulas_wand [DecidableEq At] (φ ψ : BIFormula At) :
    (φ.wand ψ).subformulas = insert (φ.wand ψ) (φ.subformulas ∪ ψ.subformulas) := rfl

/-- Every formula belongs to its own `subformulas` set. -/
theorem self_mem_subformulas [DecidableEq At] (φ : BIFormula At) : φ ∈ φ.subformulas := by
  cases φ <;> simp

/-- If `χ` is a subformula of `φ`, then all subformulas of `χ` belong to `φ.subformulas`. -/
theorem subformulas_subset_of_mem [DecidableEq At] {χ φ : BIFormula At}
    (h : χ ∈ φ.subformulas) : χ.subformulas ⊆ φ.subformulas := by
  induction φ with
  | atom p =>
    simp only [mem_subformulas_atom, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.rfl
  | top =>
    simp only [mem_subformulas_top, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.rfl
  | bot =>
    simp only [mem_subformulas_bot, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.rfl
  | mtop =>
    simp only [mem_subformulas_mtop, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.rfl
  | and α β ihα ihβ =>
    simp only [subformulas_and, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hα | hβ
    · exact Finset.Subset.rfl
    · exact (ihα hα).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihβ hβ).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | or α β ihα ihβ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hα | hβ
    · exact Finset.Subset.rfl
    · exact (ihα hα).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihβ hβ).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | imp α β ihα ihβ =>
    simp only [subformulas_imp, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hα | hβ
    · exact Finset.Subset.rfl
    · exact (ihα hα).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihβ hβ).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | mand α β ihα ihβ =>
    simp only [subformulas_mand, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hα | hβ
    · exact Finset.Subset.rfl
    · exact (ihα hα).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihβ hβ).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | wand α β ihα ihβ =>
    simp only [subformulas_wand, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | hα | hβ
    · exact Finset.Subset.rfl
    · exact (ihα hα).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihβ hβ).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

end Syntax

end BIFormula

/-! ### Bunches and Contextual Bunches -/

/-- Trees (bunches) over a type `X` of syntactic items, with additive unit `aunit` (`∅_+`),
multiplicative unit `munit` (`∅_×`), additive combination `acomma` (`;`), and multiplicative
combination `mcomma` (`,`). -/
inductive Bunch (X : Type u) : Type u
  /-- Leaf element `x ∈ X`. -/
  | leaf (x : X) : Bunch X
  /-- Additive unit `∅_+`. -/
  | aunit : Bunch X
  /-- Multiplicative unit `∅_×`. -/
  | munit : Bunch X
  /-- Additive context combination `Γ ; Δ`. -/
  | acomma (Γ Δ : Bunch X) : Bunch X
  /-- Multiplicative context combination `Γ , Δ`. -/
  | mcomma (Γ Δ : Bunch X) : Bunch X
  deriving DecidableEq

namespace Bunch

/-- `Bunch X` is inhabited by `aunit`. -/
instance instInhabited {X : Type u} : Inhabited (Bunch X) := ⟨.aunit⟩

/-- Functorial action of `f : X → Y` on the leaves of a bunch. -/
def map {X : Type u} {Y : Type v} (f : X → Y) : Bunch X → Bunch Y
  | .leaf x => .leaf (f x)
  | .aunit => .aunit
  | .munit => .munit
  | .acomma Γ Δ => .acomma (Γ.map f) (Δ.map f)
  | .mcomma Γ Δ => .mcomma (Γ.map f) (Δ.map f)

@[simp] theorem map_leaf {X : Type u} {Y : Type v} (f : X → Y) (x : X) :
    (leaf x).map f = leaf (f x) := rfl

@[simp] theorem map_aunit {X : Type u} {Y : Type v} (f : X → Y) :
    (aunit : Bunch X).map f = aunit := rfl

@[simp] theorem map_munit {X : Type u} {Y : Type v} (f : X → Y) :
    (munit : Bunch X).map f = munit := rfl

@[simp] theorem map_acomma {X : Type u} {Y : Type v} (f : X → Y) (Γ Δ : Bunch X) :
    (acomma Γ Δ).map f = acomma (Γ.map f) (Δ.map f) := rfl

@[simp] theorem map_mcomma {X : Type u} {Y : Type v} (f : X → Y) (Γ Δ : Bunch X) :
    (mcomma Γ Δ).map f = mcomma (Γ.map f) (Δ.map f) := rfl

@[simp]
theorem map_id {X : Type u} (Γ : Bunch X) : Γ.map id = Γ := by
  induction Γ with
  | leaf _ => rfl
  | aunit => rfl
  | munit => rfl
  | acomma _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mcomma _ _ ih₁ ih₂ => simp [ih₁, ih₂]

theorem map_comp {X : Type u} {Y : Type v} {Z : Type w}
    (g : Y → Z) (f : X → Y) (Γ : Bunch X) :
    (Γ.map f).map g = Γ.map (g ∘ f) := by
  induction Γ with
  | leaf _ => rfl
  | aunit => rfl
  | munit => rfl
  | acomma _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mcomma _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Finite set of all formulas occurring at leaves of a formula bunch, together with all of their
subformulas. -/
def subformulas {At : Type u} [DecidableEq At] : Bunch (BIFormula At) → Finset (BIFormula At)
  | .leaf φ => φ.subformulas
  | .aunit => ∅
  | .munit => ∅
  | .acomma Γ Δ => Γ.subformulas ∪ Δ.subformulas
  | .mcomma Γ Δ => Γ.subformulas ∪ Δ.subformulas

@[simp] theorem subformulas_leaf {At : Type u} [DecidableEq At] (φ : BIFormula At) :
    (leaf φ).subformulas = φ.subformulas := rfl

@[simp] theorem subformulas_aunit {At : Type u} [DecidableEq At] :
    (aunit : Bunch (BIFormula At)).subformulas = ∅ := rfl

@[simp] theorem subformulas_munit {At : Type u} [DecidableEq At] :
    (munit : Bunch (BIFormula At)).subformulas = ∅ := rfl

@[simp] theorem subformulas_acomma {At : Type u} [DecidableEq At] (Γ Δ : Bunch (BIFormula At)) :
    (acomma Γ Δ).subformulas = Γ.subformulas ∪ Δ.subformulas := rfl

@[simp] theorem subformulas_mcomma {At : Type u} [DecidableEq At] (Γ Δ : Bunch (BIFormula At)) :
    (mcomma Γ Δ).subformulas = Γ.subformulas ∪ Δ.subformulas := rfl

/-- Predicate expressing that every leaf of a bunch satisfies `P`. -/
def AllLeaves {X : Type u} (P : X → Prop) : Bunch X → Prop
  | .leaf x => P x
  | .aunit => True
  | .munit => True
  | .acomma Γ Δ => Γ.AllLeaves P ∧ Δ.AllLeaves P
  | .mcomma Γ Δ => Γ.AllLeaves P ∧ Δ.AllLeaves P

@[simp] theorem allLeaves_leaf {X : Type u} (P : X → Prop) (x : X) :
    (leaf x).AllLeaves P ↔ P x := Iff.rfl

@[simp] theorem allLeaves_aunit {X : Type u} (P : X → Prop) :
    (aunit : Bunch X).AllLeaves P ↔ True := Iff.rfl

@[simp] theorem allLeaves_munit {X : Type u} (P : X → Prop) :
    (munit : Bunch X).AllLeaves P ↔ True := Iff.rfl

@[simp] theorem allLeaves_acomma {X : Type u} (P : X → Prop) (Γ Δ : Bunch X) :
    (acomma Γ Δ).AllLeaves P ↔ Γ.AllLeaves P ∧ Δ.AllLeaves P := Iff.rfl

@[simp] theorem allLeaves_mcomma {X : Type u} (P : X → Prop) (Γ Δ : Bunch X) :
    (mcomma Γ Δ).AllLeaves P ↔ Γ.AllLeaves P ∧ Δ.AllLeaves P := Iff.rfl

/-- All leaves of `Γ` belong to `Γ.subformulas`. -/
theorem allLeaves_mem_subformulas {At : Type u} [DecidableEq At]
    (Γ : Bunch (BIFormula At)) : Γ.AllLeaves (· ∈ Γ.subformulas) := by
  induction Γ with
  | leaf φ => exact φ.self_mem_subformulas
  | aunit => trivial
  | munit => trivial
  | acomma Γ Δ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · exact allLeaves_mono (fun _ h ↦ Finset.mem_union_left _ h) ih₁
    · exact allLeaves_mono (fun _ h ↦ Finset.mem_union_right _ h) ih₂
  | mcomma Γ Δ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · exact allLeaves_mono (fun _ h ↦ Finset.mem_union_left _ h) ih₁
    · exact allLeaves_mono (fun _ h ↦ Finset.mem_union_right _ h) ih₂
where
  allLeaves_mono {X : Type u} {P Q : X → Prop} (h : ∀ x, P x → Q x) :
      ∀ {B : Bunch X}, B.AllLeaves P → B.AllLeaves Q
    | .leaf _, hp => h _ hp
    | .aunit, _ => trivial
    | .munit, _ => trivial
    | .acomma _ _, ⟨h₁, h₂⟩ => ⟨allLeaves_mono h h₁, allLeaves_mono h h₂⟩
    | .mcomma _ _, ⟨h₁, h₂⟩ => ⟨allLeaves_mono h h₁, allLeaves_mono h h₂⟩

/-- Number of hole occurrences `none` in a bunch over `Option X`. -/
def holeCount {X : Type u} : Bunch (Option X) → ℕ
  | .leaf none => 1
  | .leaf (some _) => 0
  | .aunit => 0
  | .munit => 0
  | .acomma Γ Δ => Γ.holeCount + Δ.holeCount
  | .mcomma Γ Δ => Γ.holeCount + Δ.holeCount

@[simp] theorem holeCount_none {X : Type u} :
    (leaf (none : Option X)).holeCount = 1 := rfl

@[simp] theorem holeCount_some {X : Type u} (x : X) :
    (leaf (some x)).holeCount = 0 := rfl

@[simp] theorem holeCount_aunit {X : Type u} :
    (aunit : Bunch (Option X)).holeCount = 0 := rfl

@[simp] theorem holeCount_munit {X : Type u} :
    (munit : Bunch (Option X)).holeCount = 0 := rfl

@[simp] theorem holeCount_acomma {X : Type u} (Γ Δ : Bunch (Option X)) :
    (acomma Γ Δ).holeCount = Γ.holeCount + Δ.holeCount := rfl

@[simp] theorem holeCount_mcomma {X : Type u} (Γ Δ : Bunch (Option X)) :
    (mcomma Γ Δ).holeCount = Γ.holeCount + Δ.holeCount := rfl

/-- Converting a bunch over `Option X` into `Option (Bunch X)` (succeeding iff no holes occur). -/
def ofOption {X : Type u} : Bunch (Option X) → Option (Bunch X)
  | .leaf none => none
  | .leaf (some x) => some (.leaf x)
  | .aunit => some .aunit
  | .munit => some .munit
  | .acomma Γ Δ =>
      match ofOption Γ, ofOption Δ with
      | some Γ', some Δ' => some (.acomma Γ' Δ')
      | _, _ => none
  | .mcomma Γ Δ =>
      match ofOption Γ, ofOption Δ with
      | some Γ', some Δ' => some (.mcomma Γ' Δ')
      | _, _ => none

@[simp]
theorem holeCount_map_some {X : Type u} (Γ : Bunch X) : (Γ.map some).holeCount = 0 := by
  induction Γ with
  | leaf _ => rfl
  | aunit => rfl
  | munit => rfl
  | acomma _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mcomma _ _ ih₁ ih₂ => simp [ih₁, ih₂]

@[simp]
theorem ofOption_map_some {X : Type u} (Γ : Bunch X) :
    ofOption (Γ.map some) = some Γ := by
  induction Γ with
  | leaf _ => rfl
  | aunit => rfl
  | munit => rfl
  | acomma _ _ ih₁ ih₂ => simp [ofOption, ih₁, ih₂]
  | mcomma _ _ ih₁ ih₂ => simp [ofOption, ih₁, ih₂]

theorem holeCount_eq_zero_iff_isSome_ofOption {X : Type u} (b : Bunch (Option X)) :
    b.holeCount = 0 ↔ (ofOption b).isSome := by
  induction b with
  | leaf x => cases x <;> simp [ofOption]
  | aunit => simp [ofOption]
  | munit => simp [ofOption]
  | acomma Γ Δ ih₁ ih₂ =>
    simp only [holeCount_acomma, Nat.add_eq_zero_iff, ih₁, ih₂, ofOption]
    cases ofOption Γ <;> cases ofOption Δ <;> simp
  | mcomma Γ Δ ih₁ ih₂ =>
    simp only [holeCount_mcomma, Nat.add_eq_zero_iff, ih₁, ih₂, ofOption]
    cases ofOption Γ <;> cases ofOption Δ <;> simp

theorem map_some_ofOption {X : Type u} :
    ∀ {b : Bunch (Option X)} {Γ : Bunch X}, ofOption b = some Γ → Γ.map some = b
  | .leaf none, _, h => by simp only [ofOption] at h; cases h
  | .leaf (some _), _, h => by simp only [ofOption, Option.some.injEq] at h; subst h; rfl
  | .aunit, _, h => by simp only [ofOption, Option.some.injEq] at h; subst h; rfl
  | .munit, _, h => by simp only [ofOption, Option.some.injEq] at h; subst h; rfl
  | .acomma Γ₁ Γ₂, _, h => by
    dsimp only [ofOption] at h
    cases h₁ : ofOption Γ₁ <;> cases h₂ : ofOption Γ₂ <;> rw [h₁, h₂] at h
    · cases h
    · cases h
    · cases h
    · injection h with hΓ
      subst hΓ
      simp [map_some_ofOption h₁, map_some_ofOption h₂]
  | .mcomma Γ₁ Γ₂, _, h => by
    dsimp only [ofOption] at h
    cases h₁ : ofOption Γ₁ <;> cases h₂ : ofOption Γ₂ <;> rw [h₁, h₂] at h
    · cases h
    · cases h
    · cases h
    · injection h with hΓ
      subst hΓ
      simp [map_some_ofOption h₁, map_some_ofOption h₂]

end Bunch

/-- Contextual bunches `Γ(·)` over `X`: bunches with a single distinguished hole occurrence. -/
inductive CtxBunch (X : Type u) : Type u
  /-- The identity context `(·)`. -/
  | hole : CtxBunch X
  /-- Additive context with hole on the left: `C(·) ; Δ`. -/
  | acommaLeft (C : CtxBunch X) (Δ : Bunch X) : CtxBunch X
  /-- Additive context with hole on the right: `Γ ; C(·)`. -/
  | acommaRight (Γ : Bunch X) (C : CtxBunch X) : CtxBunch X
  /-- Multiplicative context with hole on the left: `C(·) , Δ`. -/
  | mcommaLeft (C : CtxBunch X) (Δ : Bunch X) : CtxBunch X
  /-- Multiplicative context with hole on the right: `Γ , C(·)`. -/
  | mcommaRight (Γ : Bunch X) (C : CtxBunch X) : CtxBunch X
  deriving DecidableEq

namespace CtxBunch

/-- `CtxBunch X` is inhabited by `hole`. -/
instance instInhabited {X : Type u} : Inhabited (CtxBunch X) := ⟨.hole⟩

/-- Substitution `C(Δ)` of a bunch `Δ` into the hole of a contextual bunch `C(·)`. -/
def plug {X : Type u} : CtxBunch X → Bunch X → Bunch X
  | .hole, Δ => Δ
  | .acommaLeft C Θ, Δ => .acomma (C.plug Δ) Θ
  | .acommaRight Γ C, Δ => .acomma Γ (C.plug Δ)
  | .mcommaLeft C Θ, Δ => .mcomma (C.plug Δ) Θ
  | .mcommaRight Γ C, Δ => .mcomma Γ (C.plug Δ)

@[simp] theorem plug_hole {X : Type u} (Δ : Bunch X) : (hole : CtxBunch X).plug Δ = Δ := rfl

@[simp] theorem plug_acommaLeft {X : Type u} (C : CtxBunch X) (Θ Δ : Bunch X) :
    (acommaLeft C Θ).plug Δ = .acomma (C.plug Δ) Θ := rfl

@[simp] theorem plug_acommaRight {X : Type u} (Γ : Bunch X) (C : CtxBunch X) (Δ : Bunch X) :
    (acommaRight Γ C).plug Δ = .acomma Γ (C.plug Δ) := rfl

@[simp] theorem plug_mcommaLeft {X : Type u} (C : CtxBunch X) (Θ Δ : Bunch X) :
    (mcommaLeft C Θ).plug Δ = .mcomma (C.plug Δ) Θ := rfl

@[simp] theorem plug_mcommaRight {X : Type u} (Γ : Bunch X) (C : CtxBunch X) (Δ : Bunch X) :
    (mcommaRight Γ C).plug Δ = .mcomma Γ (C.plug Δ) := rfl

/-- Composition `C₁(C₂(·))` of two contextual bunches. -/
def comp {X : Type u} : CtxBunch X → CtxBunch X → CtxBunch X
  | .hole, C₂ => C₂
  | .acommaLeft C₁ Θ, C₂ => .acommaLeft (C₁.comp C₂) Θ
  | .acommaRight Γ C₁, C₂ => .acommaRight Γ (C₁.comp C₂)
  | .mcommaLeft C₁ Θ, C₂ => .mcommaLeft (C₁.comp C₂) Θ
  | .mcommaRight Γ C₁, C₂ => .mcommaRight Γ (C₁.comp C₂)

@[simp] theorem hole_comp {X : Type u} (C : CtxBunch X) : hole.comp C = C := rfl

@[simp] theorem comp_hole {X : Type u} (C : CtxBunch X) : C.comp hole = C := by
  induction C with
  | hole => rfl
  | acommaLeft _ _ ih => simp [comp, ih]
  | acommaRight _ _ ih => simp [comp, ih]
  | mcommaLeft _ _ ih => simp [comp, ih]
  | mcommaRight _ _ ih => simp [comp, ih]

@[simp]
theorem plug_comp {X : Type u} (C₁ C₂ : CtxBunch X) (Δ : Bunch X) :
    (C₁.comp C₂).plug Δ = C₁.plug (C₂.plug Δ) := by
  induction C₁ with
  | hole => rfl
  | acommaLeft _ _ ih => simp [comp, ih]
  | acommaRight _ _ ih => simp [comp, ih]
  | mcommaLeft _ _ ih => simp [comp, ih]
  | mcommaRight _ _ ih => simp [comp, ih]

/-- Functorial action of `f : X → Y` on a contextual bunch. -/
def map {X : Type u} {Y : Type v} (f : X → Y) : CtxBunch X → CtxBunch Y
  | .hole => .hole
  | .acommaLeft C Θ => .acommaLeft (C.map f) (Θ.map f)
  | .acommaRight Γ C => .acommaRight (Γ.map f) (C.map f)
  | .mcommaLeft C Θ => .mcommaLeft (C.map f) (Θ.map f)
  | .mcommaRight Γ C => .mcommaRight (Γ.map f) (C.map f)

@[simp] theorem map_hole {X : Type u} {Y : Type v} (f : X → Y) :
    (hole : CtxBunch X).map f = hole := rfl

@[simp]
theorem plug_map {X : Type u} {Y : Type v} (f : X → Y) (C : CtxBunch X) (Δ : Bunch X) :
    (C.map f).plug (Δ.map f) = (C.plug Δ).map f := by
  induction C with
  | hole => rfl
  | acommaLeft _ _ ih => simp [map, ih]
  | acommaRight _ _ ih => simp [map, ih]
  | mcommaLeft _ _ ih => simp [map, ih]
  | mcommaRight _ _ ih => simp [map, ih]

/-- Structural depth of the hole in a `CtxBunch`. -/
def treeDepth {X : Type u} : CtxBunch X → ℕ
  | .hole => 0
  | .acommaLeft C _ => C.treeDepth + 1
  | .acommaRight _ C => C.treeDepth + 1
  | .mcommaLeft C _ => C.treeDepth + 1
  | .mcommaRight _ C => C.treeDepth + 1

@[simp] theorem treeDepth_hole {X : Type u} : (hole : CtxBunch X).treeDepth = 0 := rfl

/-- Helper computing context-former alternation depth from the hole upward, tracking the kind of
the previously encountered context-former (`some true` for `;`, `some false` for `,`). -/
def holeDepthAux {X : Type u} : CtxBunch X → Option Bool → ℕ
  | .hole, _ => 0
  | .acommaLeft C _, prev =>
      (if prev = some true then 0 else 1) + C.holeDepthAux (some true)
  | .acommaRight _ C, prev =>
      (if prev = some true then 0 else 1) + C.holeDepthAux (some true)
  | .mcommaLeft C _, prev =>
      (if prev = some false then 0 else 1) + C.holeDepthAux (some false)
  | .mcommaRight _ C, prev =>
      (if prev = some false then 0 else 1) + C.holeDepthAux (some false)

/-- Hole depth of a contextual bunch `b`, equal to `0` for `(·)` and otherwise the number of
context-former alternations along the path from the hole to the root. -/
def holeDepth {X : Type u} (C : CtxBunch X) : ℕ := C.holeDepthAux none

@[simp] theorem holeDepth_hole {X : Type u} : (hole : CtxBunch X).holeDepth = 0 := rfl

/-- Viewing `C : CtxBunch X` as an element of `Bunch (Option X)` with a single hole `none`. -/
def toBunchOptionVal {X : Type u} (C : CtxBunch X) : Bunch (Option X) :=
  (C.map some).plug (.leaf none)

@[simp]
theorem holeCount_toBunchOptionVal {X : Type u} (C : CtxBunch X) :
    C.toBunchOptionVal.holeCount = 1 := by
  induction C with
  | hole => rfl
  | acommaLeft C Δ ih =>
    simpa [toBunchOptionVal, map] using ih
  | acommaRight Γ C ih =>
    simpa [toBunchOptionVal, map] using ih
  | mcommaLeft C Δ ih =>
    simpa [toBunchOptionVal, map] using ih
  | mcommaRight Γ C ih =>
    simpa [toBunchOptionVal, map] using ih

/-- Decoding a single-hole bunch over `Option X` into `Option (CtxBunch X)`. -/
def ofBunchOptionVal {X : Type u} : Bunch (Option X) → Option (CtxBunch X)
  | .leaf none => some .hole
  | .leaf (some _) => none
  | .aunit => none
  | .munit => none
  | .acomma Γ Δ =>
      match ofBunchOptionVal Γ, Bunch.ofOption Δ with
      | some C, some Δ' => some (.acommaLeft C Δ')
      | _, _ =>
          match Bunch.ofOption Γ, ofBunchOptionVal Δ with
          | some Γ', some C => some (.acommaRight Γ' C)
          | _, _ => none
  | .mcomma Γ Δ =>
      match ofBunchOptionVal Γ, Bunch.ofOption Δ with
      | some C, some Δ' => some (.mcommaLeft C Δ')
      | _, _ =>
          match Bunch.ofOption Γ, ofBunchOptionVal Δ with
          | some Γ', some C => some (.mcommaRight Γ' C)
          | _, _ => none

theorem holeCount_eq_one_of_ofBunchOptionVal {X : Type u} :
    ∀ {b : Bunch (Option X)} {C : CtxBunch X},
      ofBunchOptionVal b = some C → b.holeCount = 1
  | .leaf none, _, _ => rfl
  | .leaf (some _), _, h => by simp only [ofBunchOptionVal] at h; cases h
  | .aunit, _, h => by simp only [ofBunchOptionVal] at h; cases h
  | .munit, _, h => by simp only [ofBunchOptionVal] at h; cases h
  | .acomma Γ Δ, _, h => by
    dsimp only [ofBunchOptionVal] at h
    cases hC1 : ofBunchOptionVal Γ <;> cases hΔ1 : Bunch.ofOption Δ <;>
      rw [hC1, hΔ1] at h
    · cases hΓ2 : Bunch.ofOption Γ <;> cases hC2 : ofBunchOptionVal Δ <;>
        rw [hΓ2, hC2] at h
      · cases h
      · cases h
      · cases h
      · have h1 := (Bunch.holeCount_eq_zero_iff_isSome_ofOption Γ).mpr (by simp [hΓ2])
        have h2 := holeCount_eq_one_of_ofBunchOptionVal hC2
        simp [h1, h2]
    · cases hΓ2 : Bunch.ofOption Γ <;> cases hC2 : ofBunchOptionVal Δ <;>
        rw [hΓ2, hC2] at h
      · cases h
      · cases h
      · cases h
      · have h1 := (Bunch.holeCount_eq_zero_iff_isSome_ofOption Γ).mpr (by simp [hΓ2])
        have h2 := holeCount_eq_one_of_ofBunchOptionVal hC2
        simp [h1, h2]
    · cases hΓ2 : Bunch.ofOption Γ <;> cases hC2 : ofBunchOptionVal Δ <;>
        rw [hΓ2, hC2] at h
      · cases h
      · cases h
      · cases h
      · have h1 := (Bunch.holeCount_eq_zero_iff_isSome_ofOption Γ).mpr (by simp [hΓ2])
        have h2 := holeCount_eq_one_of_ofBunchOptionVal hC2
        simp [h1, h2]
    · have h1 := holeCount_eq_one_of_ofBunchOptionVal hC1
      have h2 := (Bunch.holeCount_eq_zero_iff_isSome_ofOption Δ).mpr (by simp [hΔ1])
      simp [h1, h2]
  | .mcomma Γ Δ, _, h => by
    dsimp only [ofBunchOptionVal] at h
    cases hC1 : ofBunchOptionVal Γ <;> cases hΔ1 : Bunch.ofOption Δ <;>
      rw [hC1, hΔ1] at h
    · cases hΓ2 : Bunch.ofOption Γ <;> cases hC2 : ofBunchOptionVal Δ <;>
        rw [hΓ2, hC2] at h
      · cases h
      · cases h
      · cases h
      · have h1 := (Bunch.holeCount_eq_zero_iff_isSome_ofOption Γ).mpr (by simp [hΓ2])
        have h2 := holeCount_eq_one_of_ofBunchOptionVal hC2
        simp [h1, h2]
    · cases hΓ2 : Bunch.ofOption Γ <;> cases hC2 : ofBunchOptionVal Δ <;>
        rw [hΓ2, hC2] at h
      · cases h
      · cases h
      · cases h
      · have h1 := (Bunch.holeCount_eq_zero_iff_isSome_ofOption Γ).mpr (by simp [hΓ2])
        have h2 := holeCount_eq_one_of_ofBunchOptionVal hC2
        simp [h1, h2]
    · cases hΓ2 : Bunch.ofOption Γ <;> cases hC2 : ofBunchOptionVal Δ <;>
        rw [hΓ2, hC2] at h
      · cases h
      · cases h
      · cases h
      · have h1 := (Bunch.holeCount_eq_zero_iff_isSome_ofOption Γ).mpr (by simp [hΓ2])
        have h2 := holeCount_eq_one_of_ofBunchOptionVal hC2
        simp [h1, h2]
    · have h1 := holeCount_eq_one_of_ofBunchOptionVal hC1
      have h2 := (Bunch.holeCount_eq_zero_iff_isSome_ofOption Δ).mpr (by simp [hΔ1])
      simp [h1, h2]

theorem isSome_ofBunchOptionVal_of_holeCount_eq_one {X : Type u} :
    ∀ {b : Bunch (Option X)}, b.holeCount = 1 → (ofBunchOptionVal b).isSome
  | .leaf none, _ => rfl
  | .leaf (some _), h => by simp at h
  | .aunit, h => by simp at h
  | .munit, h => by simp at h
  | .acomma Γ Δ, h => by
    simp only [Bunch.holeCount_acomma] at h
    have hcases : (Γ.holeCount = 1 ∧ Δ.holeCount = 0) ∨
        (Γ.holeCount = 0 ∧ Δ.holeCount = 1) := by omega
    rcases hcases with ⟨hΓ, hΔ⟩ | ⟨hΓ, hΔ⟩
    · obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp
        (isSome_ofBunchOptionVal_of_holeCount_eq_one hΓ)
      obtain ⟨Δ', hΔ'⟩ := Option.isSome_iff_exists.mp
        ((Bunch.holeCount_eq_zero_iff_isSome_ofOption Δ).mp hΔ)
      simp [ofBunchOptionVal, hC, hΔ']
    · have hnone : ofBunchOptionVal Γ = none := by
        by_contra hne
        obtain ⟨C', hC'⟩ := Option.ne_none_iff_exists'.mp hne
        have h1 := holeCount_eq_one_of_ofBunchOptionVal hC'
        omega
      obtain ⟨Γ', hΓ'⟩ := Option.isSome_iff_exists.mp
        ((Bunch.holeCount_eq_zero_iff_isSome_ofOption Γ).mp hΓ)
      obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp
        (isSome_ofBunchOptionVal_of_holeCount_eq_one hΔ)
      simp [ofBunchOptionVal, hnone, hΓ', hC]
  | .mcomma Γ Δ, h => by
    simp only [Bunch.holeCount_mcomma] at h
    have hcases : (Γ.holeCount = 1 ∧ Δ.holeCount = 0) ∨
        (Γ.holeCount = 0 ∧ Δ.holeCount = 1) := by omega
    rcases hcases with ⟨hΓ, hΔ⟩ | ⟨hΓ, hΔ⟩
    · obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp
        (isSome_ofBunchOptionVal_of_holeCount_eq_one hΓ)
      obtain ⟨Δ', hΔ'⟩ := Option.isSome_iff_exists.mp
        ((Bunch.holeCount_eq_zero_iff_isSome_ofOption Δ).mp hΔ)
      simp [ofBunchOptionVal, hC, hΔ']
    · have hnone : ofBunchOptionVal Γ = none := by
        by_contra hne
        obtain ⟨C', hC'⟩ := Option.ne_none_iff_exists'.mp hne
        have h1 := holeCount_eq_one_of_ofBunchOptionVal hC'
        omega
      obtain ⟨Γ', hΓ'⟩ := Option.isSome_iff_exists.mp
        ((Bunch.holeCount_eq_zero_iff_isSome_ofOption Γ).mp hΓ)
      obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp
        (isSome_ofBunchOptionVal_of_holeCount_eq_one hΔ)
      simp [ofBunchOptionVal, hnone, hΓ', hC]

@[simp]
theorem ofBunchOptionVal_map_some {X : Type u} (Γ : Bunch X) :
    ofBunchOptionVal (Γ.map some) = none := by
  by_contra h
  obtain ⟨C', hC'⟩ := Option.ne_none_iff_exists'.mp h
  have h1 := holeCount_eq_one_of_ofBunchOptionVal hC'
  simp at h1

@[simp]
theorem ofBunchOptionVal_toBunchOptionVal {X : Type u} (C : CtxBunch X) :
    ofBunchOptionVal C.toBunchOptionVal = some C := by
  induction C with
  | hole => rfl
  | acommaLeft C Δ ih =>
    dsimp only [toBunchOptionVal, map, plug_acommaLeft] at ih ⊢
    simp [ofBunchOptionVal, ih]
  | acommaRight Γ C ih =>
    dsimp only [toBunchOptionVal, map, plug_acommaRight] at ih ⊢
    simp [ofBunchOptionVal, ih]
  | mcommaLeft C Δ ih =>
    dsimp only [toBunchOptionVal, map, plug_mcommaLeft] at ih ⊢
    simp [ofBunchOptionVal, ih]
  | mcommaRight Γ C ih =>
    dsimp only [toBunchOptionVal, map, plug_mcommaRight] at ih ⊢
    simp [ofBunchOptionVal, ih]

theorem toBunchOptionVal_ofBunchOptionVal {X : Type u} :
    ∀ {b : Bunch (Option X)} {C : CtxBunch X},
      ofBunchOptionVal b = some C → C.toBunchOptionVal = b
  | .leaf none, C, h => by simp only [ofBunchOptionVal, Option.some.injEq] at h; subst h; rfl
  | .leaf (some _), _, h => by simp only [ofBunchOptionVal] at h; cases h
  | .aunit, _, h => by simp only [ofBunchOptionVal] at h; cases h
  | .munit, _, h => by simp only [ofBunchOptionVal] at h; cases h
  | .acomma Γ Δ, _, h => by
    dsimp only [ofBunchOptionVal] at h
    cases hC1 : ofBunchOptionVal Γ <;> cases hΔ1 : Bunch.ofOption Δ <;>
      rw [hC1, hΔ1] at h
    · cases hΓ2 : Bunch.ofOption Γ <;> cases hC2 : ofBunchOptionVal Δ <;>
        rw [hΓ2, hC2] at h
      · cases h
      · cases h
      · cases h
      · injection h with hC
        subst hC
        have ih := toBunchOptionVal_ofBunchOptionVal hC2
        dsimp only [toBunchOptionVal] at ih
        simp [toBunchOptionVal, map, Bunch.map_some_ofOption hΓ2, ih]
    · cases hΓ2 : Bunch.ofOption Γ <;> cases hC2 : ofBunchOptionVal Δ <;>
        rw [hΓ2, hC2] at h
      · cases h
      · cases h
      · cases h
      · injection h with hC
        subst hC
        have ih := toBunchOptionVal_ofBunchOptionVal hC2
        dsimp only [toBunchOptionVal] at ih
        simp [toBunchOptionVal, map, Bunch.map_some_ofOption hΓ2, ih]
    · cases hΓ2 : Bunch.ofOption Γ <;> cases hC2 : ofBunchOptionVal Δ <;>
        rw [hΓ2, hC2] at h
      · cases h
      · cases h
      · cases h
      · injection h with hC
        subst hC
        have ih := toBunchOptionVal_ofBunchOptionVal hC2
        dsimp only [toBunchOptionVal] at ih
        simp [toBunchOptionVal, map, Bunch.map_some_ofOption hΓ2, ih]
    · injection h with hC
      subst hC
      have ih := toBunchOptionVal_ofBunchOptionVal hC1
      dsimp only [toBunchOptionVal] at ih
      simp [toBunchOptionVal, map, ih, Bunch.map_some_ofOption hΔ1]
  | .mcomma Γ Δ, _, h => by
    dsimp only [ofBunchOptionVal] at h
    cases hC1 : ofBunchOptionVal Γ <;> cases hΔ1 : Bunch.ofOption Δ <;>
      rw [hC1, hΔ1] at h
    · cases hΓ2 : Bunch.ofOption Γ <;> cases hC2 : ofBunchOptionVal Δ <;>
        rw [hΓ2, hC2] at h
      · cases h
      · cases h
      · cases h
      · injection h with hC
        subst hC
        have ih := toBunchOptionVal_ofBunchOptionVal hC2
        dsimp only [toBunchOptionVal] at ih
        simp [toBunchOptionVal, map, Bunch.map_some_ofOption hΓ2, ih]
    · cases hΓ2 : Bunch.ofOption Γ <;> cases hC2 : ofBunchOptionVal Δ <;>
        rw [hΓ2, hC2] at h
      · cases h
      · cases h
      · cases h
      · injection h with hC
        subst hC
        have ih := toBunchOptionVal_ofBunchOptionVal hC2
        dsimp only [toBunchOptionVal] at ih
        simp [toBunchOptionVal, map, Bunch.map_some_ofOption hΓ2, ih]
    · cases hΓ2 : Bunch.ofOption Γ <;> cases hC2 : ofBunchOptionVal Δ <;>
        rw [hΓ2, hC2] at h
      · cases h
      · cases h
      · cases h
      · injection h with hC
        subst hC
        have ih := toBunchOptionVal_ofBunchOptionVal hC2
        dsimp only [toBunchOptionVal] at ih
        simp [toBunchOptionVal, map, Bunch.map_some_ofOption hΓ2, ih]
    · injection h with hC
      subst hC
      have ih := toBunchOptionVal_ofBunchOptionVal hC1
      dsimp only [toBunchOptionVal] at ih
      simp [toBunchOptionVal, map, ih, Bunch.map_some_ofOption hΔ1]

/-- Equivalence identifying contextual bunches `CtxBunch X` with bunches in `Bunch (Option X)`
containing a single hole `none`. -/
def toBunchOption {X : Type u} :
    CtxBunch X ≃ { b : Bunch (Option X) // b.holeCount = 1 } where
  toFun C := ⟨C.toBunchOptionVal, holeCount_toBunchOptionVal C⟩
  invFun b := (ofBunchOptionVal b.1).get (isSome_ofBunchOptionVal_of_holeCount_eq_one b.2)
  left_inv C := by
    apply Option.some.inj
    exact (Option.some_get _).trans (ofBunchOptionVal_toBunchOptionVal C)
  right_inv b := by
    apply Subtype.ext
    exact toBunchOptionVal_ofBunchOptionVal (Option.some_get _).symm

/-- A function `Bunch X → Bunch X` is a contextual bunch function if it arises by plugging into a
`CtxBunch X`. -/
def IsContextualFun {X : Type u} (f : Bunch X → Bunch X) : Prop :=
  ∃ C : CtxBunch X, ∀ Δ, f Δ = C.plug Δ

end CtxBunch

/-! ### Coherent Equivalence -/

/-- Coherent equivalence `Γ ≡ Δ` on bunches: the least equivalence and congruence containing the
commutative monoid laws for `(;, ∅_+)` and `(,, ∅_×)`. -/
inductive BunchEquiv {X : Type u} : Bunch X → Bunch X → Prop
  | refl (Γ : Bunch X) : BunchEquiv Γ Γ
  | symm {Γ Δ : Bunch X} : BunchEquiv Γ Δ → BunchEquiv Δ Γ
  | trans {Γ Δ Θ : Bunch X} : BunchEquiv Γ Δ → BunchEquiv Δ Θ → BunchEquiv Γ Θ
  | acomma_assoc (Γ₁ Γ₂ Γ₃ : Bunch X) :
      BunchEquiv (.acomma (.acomma Γ₁ Γ₂) Γ₃) (.acomma Γ₁ (.acomma Γ₂ Γ₃))
  | acomma_comm (Γ₁ Γ₂ : Bunch X) :
      BunchEquiv (.acomma Γ₁ Γ₂) (.acomma Γ₂ Γ₁)
  | acomma_aunit (Γ : Bunch X) :
      BunchEquiv (.acomma Γ .aunit) Γ
  | mcomma_assoc (Γ₁ Γ₂ Γ₃ : Bunch X) :
      BunchEquiv (.mcomma (.mcomma Γ₁ Γ₂) Γ₃) (.mcomma Γ₁ (.mcomma Γ₂ Γ₃))
  | mcomma_comm (Γ₁ Γ₂ : Bunch X) :
      BunchEquiv (.mcomma Γ₁ Γ₂) (.mcomma Γ₂ Γ₁)
  | mcomma_munit (Γ : Bunch X) :
      BunchEquiv (.mcomma Γ .munit) Γ
  | cong (C : CtxBunch X) {Δ Δ' : Bunch X} :
      BunchEquiv Δ Δ' → BunchEquiv (C.plug Δ) (C.plug Δ')

/-- Scoped notation `Γ ≡ Δ` for coherent equivalence `BunchEquiv Γ Δ`. -/
scoped infix:50 " ≡ " => BunchEquiv

namespace BunchEquiv

variable {X : Type u}

@[refl] theorem rfl' {Γ : Bunch X} : Γ ≡ Γ := refl Γ

theorem aunit_acomma (Γ : Bunch X) : (.acomma .aunit Γ) ≡ Γ :=
  (acomma_comm .aunit Γ).trans (acomma_aunit Γ)

theorem munit_mcomma (Γ : Bunch X) : (.mcomma .munit Γ) ≡ Γ :=
  (mcomma_comm .munit Γ).trans (mcomma_munit Γ)

theorem acomma_cong {Γ₁ Γ₁' Γ₂ Γ₂' : Bunch X}
    (h₁ : Γ₁ ≡ Γ₁') (h₂ : Γ₂ ≡ Γ₂') : (.acomma Γ₁ Γ₂) ≡ (.acomma Γ₁' Γ₂') :=
  (cong (.acommaLeft .hole Γ₂) h₁).trans (cong (.acommaRight Γ₁' .hole) h₂)

theorem mcomma_cong {Γ₁ Γ₁' Γ₂ Γ₂' : Bunch X}
    (h₁ : Γ₁ ≡ Γ₁') (h₂ : Γ₂ ≡ Γ₂') : (.mcomma Γ₁ Γ₂) ≡ (.mcomma Γ₁' Γ₂') :=
  (cong (.mcommaLeft .hole Γ₂) h₁).trans (cong (.mcommaRight Γ₁' .hole) h₂)

theorem map {Y : Type v} (f : X → Y) {Γ Δ : Bunch X} (h : Γ ≡ Δ) :
    Γ.map f ≡ Δ.map f := by
  induction h with
  | refl => exact refl _
  | symm _ ih => exact symm ih
  | trans _ _ ih₁ ih₂ => exact trans ih₁ ih₂
  | acomma_assoc _ _ _ => exact acomma_assoc _ _ _
  | acomma_comm _ _ => exact acomma_comm _ _
  | acomma_aunit _ => exact acomma_aunit _
  | mcomma_assoc _ _ _ => exact mcomma_assoc _ _ _
  | mcomma_comm _ _ => exact mcomma_comm _ _
  | mcomma_munit _ => exact mcomma_munit _
  | cong C _ ih =>
    rw [← CtxBunch.plug_map, ← CtxBunch.plug_map]
    exact cong (C.map f) ih

end BunchEquiv

/-! ### Examples from Section 2 -/

/-- Substitution example (`ex:bunch-sub`): `Γ(·) := ∅_× , (p ; ·)` satisfies
`Γ(∅_+) = ∅_× , (p ; ∅_+)`. -/
theorem example_bunchSub {X : Type u} (p q : X) :
    let C : CtxBunch X := .mcommaRight .munit (.acommaRight (.leaf p) .hole)
    C.plug (.leaf q) = .mcomma .munit (.acomma (.leaf p) (.leaf q)) ∧
      C.plug .aunit = .mcomma .munit (.acomma (.leaf p) .aunit) :=
  ⟨rfl, rfl⟩

/-- Coherent equivalence continuation of `ex:bunch-sub`:
`∅_× , (p ; ∅_+) ≡ p`. -/
theorem example_bunchSub_equiv {X : Type u} (p : X) :
    let C : CtxBunch X := .mcommaRight .munit (.acommaRight (.leaf p) .hole)
    C.plug .aunit ≡ .leaf p := by
  dsimp only
  refine BunchEquiv.trans ?_ (BunchEquiv.munit_mcomma (.leaf p))
  exact BunchEquiv.cong (.mcommaRight .munit .hole) (BunchEquiv.acomma_aunit (.leaf p))

/-- Contextual bunch example (`ex:bunch-with-hole`): plugging `x` into
`φ₁ ; ((φ₂ ; ∅_× ; (φ₃ , φ₄)) , (φ₅ ; ·))`. -/
theorem example_bunchWithHole {X : Type u} (φ₁ φ₂ φ₃ φ₄ φ₅ x : X) :
    let C : CtxBunch X :=
      .acommaRight (.leaf φ₁)
        (.mcommaRight
          (.acomma (.acomma (.leaf φ₂) .munit) (.mcomma (.leaf φ₃) (.leaf φ₄)))
          (.acommaRight (.leaf φ₅) .hole))
    C.plug (.leaf x) =
      .acomma (.leaf φ₁)
        (.mcomma
          (.acomma (.acomma (.leaf φ₂) .munit) (.mcomma (.leaf φ₃) (.leaf φ₄)))
          (.acomma (.leaf φ₅) (.leaf x))) :=
  rfl

/-- Hole depth example: the contextual bunch `φ₁ ; ((φ₂ ; ∅_× ; (φ₃ , φ₄)) , (φ₅ ; ·))` has
hole depth `3`. -/
theorem example_holeDepth {X : Type u} (φ₁ φ₂ φ₃ φ₄ φ₅ : X) :
    let C : CtxBunch X :=
      .acommaRight (.leaf φ₁)
        (.mcommaRight
          (.acomma (.acomma (.leaf φ₂) .munit) (.mcomma (.leaf φ₃) (.leaf φ₄)))
          (.acommaRight (.leaf φ₅) .hole))
    C.holeDepth = 3 :=
  rfl

end Papers.arxiv_2311_16719
