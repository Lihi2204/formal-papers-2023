module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zanyar A. Ameen, "A note on somewhat fuzzy
   continuity", arXiv:2305.05376 (v1), https://arxiv.org/abs/2305.05376, DOI:
   https://doi.org/10.22105/jfea.2022.356442.1230. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.UnitInterval

/-!
# Definitions for Chang Fuzzy Topologies and Somewhat Fuzzy Continuity (`arXiv:2305.05376v1`)

This module defines the paper-specific predicates and operators of Section 1 of Zanyar A. Ameen,
*A note on somewhat fuzzy continuity* (`arXiv:2305.05376v1`), directly on the canonical carriers
`unitInterval` (`[0, 1]`), `FuzzySet.LFuzzySet`, and `FuzzyTopology.FuzzyTopologicalSpace`
(reusing `FuzzySet.LFuzzySet.compl`, `FuzzySet.LFuzzySet.comap`, `FuzzySet.LFuzzySet.map`,
`FuzzyTopology.FuzzyTopologicalSpace.IsOpen`, `FuzzyTopology.FuzzyTopologicalSpace.IsClosed`,
`FuzzyTopology.FuzzyTopologicalSpace.interior`, and
`FuzzyTopology.FuzzyTopologicalSpace.closure`), using standard Lean axioms:

1. **Fuzzy set support**: `fuzzySupport` (`μ.strictCut 0`), alongside canonical complement
   `FuzzySet.LFuzzySet.compl`, preimage `FuzzySet.LFuzzySet.comap`, and Zadeh pushforward
   `FuzzySet.LFuzzySet.map`.
2. **Semiopenness and semi-operators**: `IsFuzzySemiopen`, `IsFuzzySemiclosed`,
   `fuzzySemiInterior`, and `fuzzySemiClosure` on `FuzzyTopology.FuzzyTopologicalSpace`.
3. **Somewhat fuzzy open and semiopen sets** (Definition 1.3): `IsSomewhatFuzzyOpen` and
   `IsSomewhatFuzzySemiopen`.
4. **Fuzzy continuity and openness notions** (Definitions 1.4 and 1.5): `IsFuzzyContinuous`,
   `IsFuzzySemicontinuous`, `IsSomewhatFuzzyContinuous`, `IsSomewhatFuzzySemicontinuous`,
   `IsFuzzyOpenMap`, `IsFuzzySemiopenMap`, `IsSomewhatFuzzyOpenMap`, and
   `IsSomewhatFuzzySemiopenMap`.

## Main declarations

- `Papers.arxiv_2305_05376.fuzzySupport`: support `{x | 0 < μ x}` of a fuzzy set.
- `Papers.arxiv_2305_05376.IsFuzzySemiopen`,
  `Papers.arxiv_2305_05376.IsFuzzySemiclosed`,
  `Papers.arxiv_2305_05376.fuzzySemiInterior`,
  `Papers.arxiv_2305_05376.fuzzySemiClosure`: semiopen/semiclosed sets and
  semi-interior/semi-closure operators.
- `Papers.arxiv_2305_05376.IsSomewhatFuzzyOpen`,
  `Papers.arxiv_2305_05376.IsSomewhatFuzzySemiopen`: somewhat fuzzy open and somewhat fuzzy
  semiopen sets.
- `Papers.arxiv_2305_05376.IsFuzzyContinuous`,
  `Papers.arxiv_2305_05376.IsFuzzySemicontinuous`,
  `Papers.arxiv_2305_05376.IsSomewhatFuzzyContinuous`,
  `Papers.arxiv_2305_05376.IsSomewhatFuzzySemicontinuous`: continuity notions.
- `Papers.arxiv_2305_05376.IsFuzzyOpenMap`,
  `Papers.arxiv_2305_05376.IsFuzzySemiopenMap`,
  `Papers.arxiv_2305_05376.IsSomewhatFuzzyOpenMap`,
  `Papers.arxiv_2305_05376.IsSomewhatFuzzySemiopenMap`: openness notions.

## Source correspondence

All references point to
`A_note_on_somewhat_continuous_functions_Final.tex`
(`arXiv:2305.05376v1`):

- Section 1 preliminaries (lines 64–65): `fuzzySupport`, alongside canonical
  `FuzzySet.LFuzzySet.compl`, `FuzzySet.LFuzzySet.comap`, and `FuzzySet.LFuzzySet.map`.
- Definition 1.1 (lines 67–74): canonical `FuzzyTopology.FuzzyTopologicalSpace`,
  `FuzzyTopology.FuzzyTopologicalSpace.IsOpen`, and
  `FuzzyTopology.FuzzyTopologicalSpace.IsClosed`.
- Section 1 operators and semi-notions (lines 77–78): canonical
  `FuzzyTopology.FuzzyTopologicalSpace.interior` and
  `FuzzyTopology.FuzzyTopologicalSpace.closure`, together with `IsFuzzySemiopen`,
  `IsFuzzySemiclosed`, `fuzzySemiInterior`, and `fuzzySemiClosure`.
- Definition 1.3 (lines 90–96): `IsSomewhatFuzzyOpen` and `IsSomewhatFuzzySemiopen`.
- Definition 1.4 (lines 97–105): `IsFuzzyContinuous`,
  `IsFuzzySemicontinuous`, `IsSomewhatFuzzyContinuous`, and `IsSomewhatFuzzySemicontinuous`.
- Definition 1.5 (lines 107–115): `IsFuzzyOpenMap`, `IsFuzzySemiopenMap`,
  `IsSomewhatFuzzyOpenMap`, and `IsSomewhatFuzzySemiopenMap`.
-/

public section

noncomputable section

namespace FuzzySet

/-- An `L`-valued fuzzy set on a carrier `X`, represented by its membership grade function
`memGrade : X → L`. -/
@[ext]
structure LFuzzySet (L : Type*) (X : Type*) where
  /-- The membership grade function `X → L`. -/
  memGrade : X → L

namespace LFuzzySet

instance {L X : Type*} : FunLike (LFuzzySet L X) X L where
  coe μ := μ.memGrade
  coe_injective μ₁ μ₂ h := by cases μ₁; cases μ₂; congr

/-- Rewriting raw `memGrade` application to function coercion. -/
@[simp]
lemma memGrade_apply {L X : Type*} (μ : LFuzzySet L X) (x : X) : μ.memGrade x = μ x := rfl

instance {L X : Type*} [CompleteLattice L] : CompleteLattice (LFuzzySet L X) where
  le μ ν := ∀ x, μ x ≤ ν x
  le_refl μ x := le_rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := LFuzzySet.ext (funext fun x ↦ le_antisymm (h₁ x) (h₂ x))
  sup μ ν := ⟨fun x ↦ μ x ⊔ ν x⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ x := sup_le (h₁ x) (h₂ x)
  inf μ ν := ⟨fun x ↦ μ x ⊓ ν x⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ x := le_inf (h₁ x) (h₂ x)
  top := ⟨fun _ ↦ ⊤⟩
  le_top _ _ := le_top
  bot := ⟨fun _ ↦ ⊥⟩
  bot_le _ _ := bot_le
  sSup S := ⟨fun x ↦ ⨆ μ ∈ S, μ x⟩
  isLUB_sSup S :=
    ⟨fun μ hμ x ↦ le_iSup₂_of_le μ hμ le_rfl, fun _ hν x ↦ iSup₂_le fun μ hμ ↦ hν hμ x⟩
  sInf S := ⟨fun x ↦ ⨅ μ ∈ S, μ x⟩
  isGLB_sInf S :=
    ⟨fun μ hμ x ↦ iInf₂_le μ hμ, fun _ hν x ↦ le_iInf₂ fun μ hμ ↦ hν hμ x⟩

/-- Pointwise evaluation of `⊥`. -/
@[simp]
lemma bot_apply {L X : Type*} [CompleteLattice L] (x : X) : (⊥ : LFuzzySet L X) x = ⊥ := rfl

/-- Pointwise evaluation of `⊤`. -/
@[simp]
lemma top_apply {L X : Type*} [CompleteLattice L] (x : X) : (⊤ : LFuzzySet L X) x = ⊤ := rfl

/-- Pointwise evaluation of `⊔`. -/
@[simp]
lemma sup_apply {L X : Type*} [CompleteLattice L] (μ ν : LFuzzySet L X) (x : X) :
    (μ ⊔ ν) x = μ x ⊔ ν x := rfl

/-- Pointwise evaluation of `⊓`. -/
@[simp]
lemma inf_apply {L X : Type*} [CompleteLattice L] (μ ν : LFuzzySet L X) (x : X) :
    (μ ⊓ ν) x = μ x ⊓ ν x := rfl

/-- Strict level cut `{x | t < μ x}` of an `L`-fuzzy set. -/
@[expose] def strictCut {L X : Type*} [LT L] (μ : LFuzzySet L X) (t : L) : Set X :=
  {x | t < μ x}

/-- Standard order-reversing complement `1 - μ` on `[0, 1]`-valued fuzzy sets. -/
@[expose] def compl {X : Type*} (μ : LFuzzySet unitInterval X) : LFuzzySet unitInterval X :=
  ⟨fun x ↦ unitInterval.symm (μ x)⟩

/-- Pointwise evaluation of `LFuzzySet.compl`. -/
@[simp]
lemma compl_apply {X : Type*} (μ : LFuzzySet unitInterval X) (x : X) :
    μ.compl x = unitInterval.symm (μ x) := rfl

/-- Double complementation is the identity on `[0, 1]`-valued fuzzy sets. -/
@[simp]
lemma compl_compl {X : Type*} (μ : LFuzzySet unitInterval X) : μ.compl.compl = μ :=
  LFuzzySet.ext (funext fun x ↦ unitInterval.symm_symm (μ x))

/-- Complement of `⊥` is `⊤`. -/
@[simp]
lemma compl_bot {X : Type*} : (⊥ : LFuzzySet unitInterval X).compl = ⊤ :=
  LFuzzySet.ext (funext fun _ ↦ unitInterval.symm_zero)

/-- Complement of `⊤` is `⊥`. -/
@[simp]
lemma compl_top {X : Type*} : (⊤ : LFuzzySet unitInterval X).compl = ⊥ :=
  LFuzzySet.ext (funext fun _ ↦ unitInterval.symm_one)

/-- Complementation reverses order on `[0, 1]`-valued fuzzy sets. -/
@[simp]
lemma compl_le_compl_iff {X : Type*} {μ ν : LFuzzySet unitInterval X} :
    μ.compl ≤ ν.compl ↔ ν ≤ μ := by
  refine forall_congr' fun x ↦ ?_
  rw [← Subtype.coe_le_coe, ← Subtype.coe_le_coe, compl_apply, compl_apply,
    unitInterval.coe_symm_eq, unitInterval.coe_symm_eq, sub_le_sub_iff_left]

/-- De Morgan law: complement of an infimum is the supremum of complements. -/
lemma compl_sInf {X : Type*} (S : Set (LFuzzySet unitInterval X)) :
    (sInf S).compl = sSup (LFuzzySet.compl '' S) := by
  refine le_antisymm ?_ ?_
  · rw [← compl_le_compl_iff, compl_compl]
    refine le_sInf fun μ hμ ↦ ?_
    rw [← compl_le_compl_iff, compl_compl]
    exact le_sSup ⟨μ, hμ, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact compl_le_compl_iff.mpr (sInf_le hμ)

/-- De Morgan law: complement of a supremum is the infimum of complements. -/
lemma compl_sSup {X : Type*} (S : Set (LFuzzySet unitInterval X)) :
    (sSup S).compl = sInf (LFuzzySet.compl '' S) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact compl_le_compl_iff.mpr (le_sSup hμ)
  · rw [← compl_le_compl_iff, compl_compl]
    refine sSup_le fun μ hμ ↦ ?_
    rw [← compl_le_compl_iff, compl_compl]
    exact sInf_le ⟨μ, hμ, rfl⟩

/-- Preimage (pullback) of an `L`-fuzzy set along `f : X → Y`. -/
@[expose] def comap {L X Y : Type*} (β : LFuzzySet L Y) (f : X → Y) : LFuzzySet L X :=
  ⟨fun x ↦ β (f x)⟩

/-- Zadeh forward image (pushforward) of an `L`-fuzzy set along `f : X → Y`. -/
@[expose] def map {L X Y : Type*} [CompleteLattice L]
    (α : LFuzzySet L X) (f : X → Y) : LFuzzySet L Y :=
  ⟨fun y ↦ ⨆ (x : X) (_ : f x = y), α x⟩

/-- Forward image along the identity function is the identity. -/
lemma map_id {L X : Type*} [CompleteLattice L] (μ : LFuzzySet L X) :
    μ.map id = μ := by
  ext y
  change (⨆ (x : X) (_ : x = y), μ x) = μ y
  simp

end LFuzzySet

end FuzzySet

namespace FuzzyTopology

open FuzzySet

/-- A Chang fuzzy topological space on `X`. -/
structure FuzzyTopologicalSpace (X : Type*) where
  /-- The predicate of fuzzy open sets. -/
  IsOpen : LFuzzySet unitInterval X → Prop
  /-- The zero fuzzy set `⊥` is fuzzy open. -/
  isOpen_bot : IsOpen ⊥
  /-- The constant-one fuzzy set `⊤` is fuzzy open. -/
  isOpen_top : IsOpen ⊤
  /-- Binary meets of fuzzy open sets are fuzzy open. -/
  isOpen_inf : ∀ μ₁ μ₂, IsOpen μ₁ → IsOpen μ₂ → IsOpen (μ₁ ⊓ μ₂)
  /-- Arbitrary joins of fuzzy open sets are fuzzy open. -/
  isOpen_sSup : ∀ S : Set (LFuzzySet unitInterval X), (∀ μ ∈ S, IsOpen μ) → IsOpen (sSup S)

namespace FuzzyTopologicalSpace

variable {X : Type*}

/-- A fuzzy set `μ` is fuzzy closed in `T` if its complement `μ.compl` is fuzzy open. -/
@[expose] def IsClosed (T : FuzzyTopologicalSpace X) (μ : LFuzzySet unitInterval X) : Prop :=
  T.IsOpen μ.compl

/-- Characterization of fuzzy closed sets. -/
lemma isClosed_iff (T : FuzzyTopologicalSpace X) {μ : LFuzzySet unitInterval X} :
    T.IsClosed μ ↔ T.IsOpen μ.compl := Iff.rfl

/-- `μ.compl` is fuzzy closed iff `μ` is fuzzy open. -/
lemma isClosed_compl_iff (T : FuzzyTopologicalSpace X) {μ : LFuzzySet unitInterval X} :
    T.IsClosed μ.compl ↔ T.IsOpen μ := by
  rw [isClosed_iff, LFuzzySet.compl_compl]

/-- The zero fuzzy set `⊥` is fuzzy closed. -/
lemma isClosed_bot (T : FuzzyTopologicalSpace X) : T.IsClosed ⊥ := by
  rw [isClosed_iff, LFuzzySet.compl_bot]
  exact T.isOpen_top

/-- Arbitrary meets of fuzzy closed sets are fuzzy closed. -/
lemma isClosed_sInf (T : FuzzyTopologicalSpace X) {S : Set (LFuzzySet unitInterval X)}
    (hS : ∀ μ ∈ S, T.IsClosed μ) : T.IsClosed (sInf S) := by
  rw [isClosed_iff, LFuzzySet.compl_sInf]
  refine T.isOpen_sSup _ ?_
  rintro _ ⟨μ, hμ, rfl⟩
  exact hS μ hμ

/-- The fuzzy interior `sSup {ν | T.IsOpen ν ∧ ν ≤ μ}`. -/
@[expose] def interior (T : FuzzyTopologicalSpace X) (μ : LFuzzySet unitInterval X) :
    LFuzzySet unitInterval X :=
  sSup {ν : LFuzzySet unitInterval X | T.IsOpen ν ∧ ν ≤ μ}

/-- Definitional unfolding of `FuzzyTopologicalSpace.interior`. -/
lemma interior_def (T : FuzzyTopologicalSpace X) (μ : LFuzzySet unitInterval X) :
    T.interior μ = sSup {ν : LFuzzySet unitInterval X | T.IsOpen ν ∧ ν ≤ μ} := rfl

/-- `T.interior μ ≤ μ`. -/
lemma interior_le (T : FuzzyTopologicalSpace X) (μ : LFuzzySet unitInterval X) :
    T.interior μ ≤ μ :=
  sSup_le fun _ h ↦ h.2

/-- Every fuzzy open set below `μ` lies below `T.interior μ`. -/
lemma le_interior {T : FuzzyTopologicalSpace X} {ν μ : LFuzzySet unitInterval X}
    (hν : T.IsOpen ν) (hνμ : ν ≤ μ) : ν ≤ T.interior μ :=
  le_sSup ⟨hν, hνμ⟩

/-- `T.interior μ` is fuzzy open. -/
lemma isOpen_interior (T : FuzzyTopologicalSpace X) (μ : LFuzzySet unitInterval X) :
    T.IsOpen (T.interior μ) :=
  T.isOpen_sSup _ fun _ h ↦ h.1

/-- Monotonicity of `FuzzyTopologicalSpace.interior`. -/
lemma interior_mono {T : FuzzyTopologicalSpace X} {μ₁ μ₂ : LFuzzySet unitInterval X}
    (h : μ₁ ≤ μ₂) : T.interior μ₁ ≤ T.interior μ₂ :=
  le_interior (T.isOpen_interior μ₁) ((T.interior_le μ₁).trans h)

/-- A fuzzy set equals its interior iff it is fuzzy open. -/
lemma interior_eq_iff_isOpen (T : FuzzyTopologicalSpace X) {μ : LFuzzySet unitInterval X} :
    T.interior μ = μ ↔ T.IsOpen μ :=
  ⟨fun h ↦ h ▸ T.isOpen_interior μ, fun h ↦ le_antisymm (T.interior_le μ) (le_interior h le_rfl)⟩

/-- `T.interior ⊤ = ⊤`. -/
@[simp]
lemma interior_top (T : FuzzyTopologicalSpace X) : T.interior ⊤ = ⊤ :=
  (T.interior_eq_iff_isOpen).mpr T.isOpen_top

/-- The fuzzy closure `sInf {ν | T.IsClosed ν ∧ μ ≤ ν}`. -/
@[expose] def closure (T : FuzzyTopologicalSpace X) (μ : LFuzzySet unitInterval X) :
    LFuzzySet unitInterval X :=
  sInf {ν : LFuzzySet unitInterval X | T.IsClosed ν ∧ μ ≤ ν}

/-- Definitional unfolding of `FuzzyTopologicalSpace.closure`. -/
lemma closure_def (T : FuzzyTopologicalSpace X) (μ : LFuzzySet unitInterval X) :
    T.closure μ = sInf {ν : LFuzzySet unitInterval X | T.IsClosed ν ∧ μ ≤ ν} := rfl

/-- `μ ≤ T.closure μ`. -/
lemma le_closure (T : FuzzyTopologicalSpace X) (μ : LFuzzySet unitInterval X) :
    μ ≤ T.closure μ :=
  le_sInf fun _ h ↦ h.2

/-- Every fuzzy closed set above `μ` lies above `T.closure μ`. -/
lemma closure_le {T : FuzzyTopologicalSpace X} {μ ν : LFuzzySet unitInterval X}
    (hν : T.IsClosed ν) (hμν : μ ≤ ν) : T.closure μ ≤ ν :=
  sInf_le ⟨hν, hμν⟩

/-- `T.closure μ` is fuzzy closed. -/
lemma isClosed_closure (T : FuzzyTopologicalSpace X) (μ : LFuzzySet unitInterval X) :
    T.IsClosed (T.closure μ) :=
  T.isClosed_sInf fun _ h ↦ h.1

/-- Monotonicity of `FuzzyTopologicalSpace.closure`. -/
lemma closure_mono {T : FuzzyTopologicalSpace X} {μ₁ μ₂ : LFuzzySet unitInterval X}
    (h : μ₁ ≤ μ₂) : T.closure μ₁ ≤ T.closure μ₂ :=
  closure_le (T.isClosed_closure μ₂) (h.trans (T.le_closure μ₂))

/-- `T.closure ⊥ = ⊥`. -/
@[simp]
lemma closure_bot (T : FuzzyTopologicalSpace X) : T.closure ⊥ = ⊥ :=
  le_antisymm (closure_le T.isClosed_bot le_rfl) bot_le

/-- Duality between fuzzy interior and fuzzy closure: `T.interior μ.compl = (T.closure μ).compl`. -/
lemma interior_compl (T : FuzzyTopologicalSpace X) (μ : LFuzzySet unitInterval X) :
    T.interior μ.compl = (T.closure μ).compl := by
  refine le_antisymm ?_ ?_
  · rw [← LFuzzySet.compl_le_compl_iff, LFuzzySet.compl_compl]
    refine closure_le ?_ ?_
    · rw [T.isClosed_compl_iff]
      exact T.isOpen_interior μ.compl
    · rw [← LFuzzySet.compl_le_compl_iff, LFuzzySet.compl_compl]
      exact T.interior_le μ.compl
  · refine le_interior ?_ ?_
    · exact T.isClosed_iff.mp (T.isClosed_closure μ)
    · exact LFuzzySet.compl_le_compl_iff.mpr (T.le_closure μ)

/-- Duality between fuzzy closure and fuzzy interior: `T.closure μ.compl = (T.interior μ).compl`. -/
lemma closure_compl (T : FuzzyTopologicalSpace X) (μ : LFuzzySet unitInterval X) :
    T.closure μ.compl = (T.interior μ).compl := by
  have h := T.interior_compl μ.compl
  rw [LFuzzySet.compl_compl] at h
  have h' := congrArg LFuzzySet.compl h.symm
  simpa using h'

end FuzzyTopologicalSpace

end FuzzyTopology

namespace Papers.arxiv_2305_05376

open unitInterval FuzzySet FuzzyTopology

section FuzzySetOps

variable {X : Type*}

/-- The support `{x : X | 0 < μ x}` of a `[0, 1]`-valued fuzzy set `μ` on `X`. -/
def fuzzySupport (μ : LFuzzySet unitInterval X) : Set X := μ.strictCut 0

/-- Definitional unfolding of `fuzzySupport`. -/
lemma fuzzySupport_def (μ : LFuzzySet unitInterval X) : fuzzySupport μ = μ.strictCut 0 := by rfl

/-- Membership characterization for `fuzzySupport`. -/
@[simp, grind =]
lemma mem_fuzzySupport_iff {μ : LFuzzySet unitInterval X} {x : X} :
    x ∈ fuzzySupport μ ↔ (0 : unitInterval) < μ x := Iff.rfl

/-- A fuzzy set has empty support if and only if it is the zero fuzzy set `⊥`. -/
lemma fuzzySupport_eq_empty_iff {μ : LFuzzySet unitInterval X} :
    fuzzySupport μ = ∅ ↔ μ = ⊥ := by
  rw [Set.eq_empty_iff_forall_notMem, LFuzzySet.ext_iff, funext_iff]
  simp only [mem_fuzzySupport_iff, not_lt]
  exact forall_congr' fun x ↦ ⟨fun h ↦ le_antisymm h bot_le, fun h ↦ le_of_eq h⟩

end FuzzySetOps

section OperatorsAndClasses

variable {X : Type*} (T : FuzzyTopologicalSpace X)

/-- A fuzzy set `μ` is fuzzy semiopen in `T` (Azad) if `μ ≤ T.closure (T.interior μ)`. -/
def IsFuzzySemiopen (μ : LFuzzySet unitInterval X) : Prop :=
  μ ≤ T.closure (T.interior μ)

/-- Definitional unfolding of `IsFuzzySemiopen`. -/
lemma isFuzzySemiopen_def (μ : LFuzzySet unitInterval X) :
    IsFuzzySemiopen T μ = (μ ≤ T.closure (T.interior μ)) := by rfl

/-- Characterization of `IsFuzzySemiopen`. -/
@[simp, grind =]
lemma isFuzzySemiopen_iff {μ : LFuzzySet unitInterval X} :
    IsFuzzySemiopen T μ ↔ μ ≤ T.closure (T.interior μ) := Iff.rfl

/-- A fuzzy set `μ` is fuzzy semiclosed in `T` if its complement `μ.compl` is fuzzy semiopen. -/
def IsFuzzySemiclosed (μ : LFuzzySet unitInterval X) : Prop :=
  IsFuzzySemiopen T μ.compl

/-- Definitional unfolding of `IsFuzzySemiclosed`. -/
lemma isFuzzySemiclosed_def (μ : LFuzzySet unitInterval X) :
    IsFuzzySemiclosed T μ = IsFuzzySemiopen T μ.compl := by rfl

/-- Characterization of `IsFuzzySemiclosed`. -/
@[simp, grind =]
lemma isFuzzySemiclosed_iff {μ : LFuzzySet unitInterval X} :
    IsFuzzySemiclosed T μ ↔ IsFuzzySemiopen T μ.compl := Iff.rfl

/-- The fuzzy semi-interior `sSup {ν | ν ≤ μ ∧ IsFuzzySemiopen T ν}` of a fuzzy set `μ`. -/
def fuzzySemiInterior (μ : LFuzzySet unitInterval X) : LFuzzySet unitInterval X :=
  sSup {ν : LFuzzySet unitInterval X | ν ≤ μ ∧ IsFuzzySemiopen T ν}

/-- Definitional unfolding of `fuzzySemiInterior`. -/
lemma fuzzySemiInterior_def (μ : LFuzzySet unitInterval X) :
    fuzzySemiInterior T μ =
      sSup {ν : LFuzzySet unitInterval X | ν ≤ μ ∧ IsFuzzySemiopen T ν} := by rfl

/-- The fuzzy semi-closure `sInf {ν | μ ≤ ν ∧ IsFuzzySemiclosed T ν}` of a fuzzy set `μ`. -/
def fuzzySemiClosure (μ : LFuzzySet unitInterval X) : LFuzzySet unitInterval X :=
  sInf {ν : LFuzzySet unitInterval X | μ ≤ ν ∧ IsFuzzySemiclosed T ν}

/-- Definitional unfolding of `fuzzySemiClosure`. -/
lemma fuzzySemiClosure_def (μ : LFuzzySet unitInterval X) :
    fuzzySemiClosure T μ =
      sInf {ν : LFuzzySet unitInterval X | μ ≤ ν ∧ IsFuzzySemiclosed T ν} := by rfl

/-- A fuzzy set `μ` in `T` is somewhat fuzzy open if `μ = ⊥` or `T.interior μ ≠ ⊥`. -/
def IsSomewhatFuzzyOpen (μ : LFuzzySet unitInterval X) : Prop :=
  μ = ⊥ ∨ T.interior μ ≠ ⊥

/-- Definitional unfolding of `IsSomewhatFuzzyOpen`. -/
lemma isSomewhatFuzzyOpen_def (μ : LFuzzySet unitInterval X) :
    IsSomewhatFuzzyOpen T μ = (μ = ⊥ ∨ T.interior μ ≠ ⊥) := by rfl

/-- Characterization of `IsSomewhatFuzzyOpen`. -/
@[simp, grind =]
lemma isSomewhatFuzzyOpen_iff {μ : LFuzzySet unitInterval X} :
    IsSomewhatFuzzyOpen T μ ↔ μ = ⊥ ∨ T.interior μ ≠ ⊥ := Iff.rfl

/-- A fuzzy set `μ` in `T` is somewhat fuzzy semiopen if `μ = ⊥` or
`fuzzySemiInterior T μ ≠ ⊥`. -/
def IsSomewhatFuzzySemiopen (μ : LFuzzySet unitInterval X) : Prop :=
  μ = ⊥ ∨ fuzzySemiInterior T μ ≠ ⊥

/-- Definitional unfolding of `IsSomewhatFuzzySemiopen`. -/
lemma isSomewhatFuzzySemiopen_def (μ : LFuzzySet unitInterval X) :
    IsSomewhatFuzzySemiopen T μ = (μ = ⊥ ∨ fuzzySemiInterior T μ ≠ ⊥) := by rfl

/-- Characterization of `IsSomewhatFuzzySemiopen`. -/
@[simp, grind =]
lemma isSomewhatFuzzySemiopen_iff {μ : LFuzzySet unitInterval X} :
    IsSomewhatFuzzySemiopen T μ ↔ μ = ⊥ ∨ fuzzySemiInterior T μ ≠ ⊥ := Iff.rfl

end OperatorsAndClasses

section MapDefinitions

variable {X Y : Type*} (T : FuzzyTopologicalSpace X) (U : FuzzyTopologicalSpace Y)

/-- A function `f` from `T` to `U` is fuzzy continuous (Chang) if `β.comap f` is fuzzy open in
`T` for every fuzzy open set `β` in `U`. -/
def IsFuzzyContinuous (f : X → Y) : Prop :=
  ∀ β : LFuzzySet unitInterval Y, U.IsOpen β → T.IsOpen (β.comap f)

/-- Definitional unfolding of `IsFuzzyContinuous`. -/
lemma isFuzzyContinuous_def (f : X → Y) :
    IsFuzzyContinuous T U f =
      ∀ β : LFuzzySet unitInterval Y, U.IsOpen β → T.IsOpen (β.comap f) := by rfl

/-- Characterization of `IsFuzzyContinuous`. -/
@[simp, grind =]
lemma isFuzzyContinuous_iff {f : X → Y} :
    IsFuzzyContinuous T U f ↔
      ∀ β : LFuzzySet unitInterval Y, U.IsOpen β → T.IsOpen (β.comap f) := Iff.rfl

/-- A function `f` from `T` to `U` is fuzzy semicontinuous (Azad) if `β.comap f` is fuzzy
semiopen in `T` for every fuzzy open set `β` in `U`. -/
def IsFuzzySemicontinuous (f : X → Y) : Prop :=
  ∀ β : LFuzzySet unitInterval Y, U.IsOpen β → IsFuzzySemiopen T (β.comap f)

/-- Definitional unfolding of `IsFuzzySemicontinuous`. -/
lemma isFuzzySemicontinuous_def (f : X → Y) :
    IsFuzzySemicontinuous T U f =
      ∀ β : LFuzzySet unitInterval Y, U.IsOpen β → IsFuzzySemiopen T (β.comap f) := by rfl

/-- Characterization of `IsFuzzySemicontinuous`. -/
@[simp, grind =]
lemma isFuzzySemicontinuous_iff {f : X → Y} :
    IsFuzzySemicontinuous T U f ↔
      ∀ β : LFuzzySet unitInterval Y, U.IsOpen β → IsFuzzySemiopen T (β.comap f) := Iff.rfl

/-- A function `f` from `T` to `U` is somewhat fuzzy continuous (Thangaraj–Balasubramanian) if
`β.comap f` is somewhat fuzzy open in `T` for every fuzzy open set `β` in `U`. -/
def IsSomewhatFuzzyContinuous (f : X → Y) : Prop :=
  ∀ β : LFuzzySet unitInterval Y, U.IsOpen β → IsSomewhatFuzzyOpen T (β.comap f)

/-- Definitional unfolding of `IsSomewhatFuzzyContinuous`. -/
lemma isSomewhatFuzzyContinuous_def (f : X → Y) :
    IsSomewhatFuzzyContinuous T U f =
      ∀ β : LFuzzySet unitInterval Y, U.IsOpen β → IsSomewhatFuzzyOpen T (β.comap f) := by rfl

/-- Characterization of `IsSomewhatFuzzyContinuous`. -/
@[simp, grind =]
lemma isSomewhatFuzzyContinuous_iff {f : X → Y} :
    IsSomewhatFuzzyContinuous T U f ↔
      ∀ β : LFuzzySet unitInterval Y, U.IsOpen β → IsSomewhatFuzzyOpen T (β.comap f) := Iff.rfl

/-- A function `f` from `T` to `U` is somewhat fuzzy semicontinuous (Thangaraj–Balasubramanian)
if `β.comap f` is somewhat fuzzy semiopen in `T` for every fuzzy open set `β` in `U`. -/
def IsSomewhatFuzzySemicontinuous (f : X → Y) : Prop :=
  ∀ β : LFuzzySet unitInterval Y, U.IsOpen β → IsSomewhatFuzzySemiopen T (β.comap f)

/-- Definitional unfolding of `IsSomewhatFuzzySemicontinuous`. -/
lemma isSomewhatFuzzySemicontinuous_def (f : X → Y) :
    IsSomewhatFuzzySemicontinuous T U f =
      ∀ β : LFuzzySet unitInterval Y, U.IsOpen β → IsSomewhatFuzzySemiopen T (β.comap f) := by rfl

/-- Characterization of `IsSomewhatFuzzySemicontinuous`. -/
@[simp, grind =]
lemma isSomewhatFuzzySemicontinuous_iff {f : X → Y} :
    IsSomewhatFuzzySemicontinuous T U f ↔
      ∀ β : LFuzzySet unitInterval Y, U.IsOpen β → IsSomewhatFuzzySemiopen T (β.comap f) := Iff.rfl

/-- A function `f` from `T` to `U` is fuzzy open (Wong) if `α.map f` is fuzzy open in `U` for
every fuzzy open set `α` in `T`. -/
def IsFuzzyOpenMap (f : X → Y) : Prop :=
  ∀ α : LFuzzySet unitInterval X, T.IsOpen α → U.IsOpen (α.map f)

/-- Definitional unfolding of `IsFuzzyOpenMap`. -/
lemma isFuzzyOpenMap_def (f : X → Y) :
    IsFuzzyOpenMap T U f =
      ∀ α : LFuzzySet unitInterval X, T.IsOpen α → U.IsOpen (α.map f) := by rfl

/-- Characterization of `IsFuzzyOpenMap`. -/
@[simp, grind =]
lemma isFuzzyOpenMap_iff {f : X → Y} :
    IsFuzzyOpenMap T U f ↔
      ∀ α : LFuzzySet unitInterval X, T.IsOpen α → U.IsOpen (α.map f) := Iff.rfl

/-- A function `f` from `T` to `U` is fuzzy semiopen (Azad) if `α.map f` is fuzzy semiopen in
`U` for every fuzzy open set `α` in `T`. -/
def IsFuzzySemiopenMap (f : X → Y) : Prop :=
  ∀ α : LFuzzySet unitInterval X, T.IsOpen α → IsFuzzySemiopen U (α.map f)

/-- Definitional unfolding of `IsFuzzySemiopenMap`. -/
lemma isFuzzySemiopenMap_def (f : X → Y) :
    IsFuzzySemiopenMap T U f =
      ∀ α : LFuzzySet unitInterval X, T.IsOpen α → IsFuzzySemiopen U (α.map f) := by rfl

/-- Characterization of `IsFuzzySemiopenMap`. -/
@[simp, grind =]
lemma isFuzzySemiopenMap_iff {f : X → Y} :
    IsFuzzySemiopenMap T U f ↔
      ∀ α : LFuzzySet unitInterval X, T.IsOpen α → IsFuzzySemiopen U (α.map f) := Iff.rfl

/-- A function `f` from `T` to `U` is somewhat fuzzy open (Thangaraj–Balasubramanian) if
`α.map f` is somewhat fuzzy open in `U` for every fuzzy open set `α` in `T`. -/
def IsSomewhatFuzzyOpenMap (f : X → Y) : Prop :=
  ∀ α : LFuzzySet unitInterval X, T.IsOpen α → IsSomewhatFuzzyOpen U (α.map f)

/-- Definitional unfolding of `IsSomewhatFuzzyOpenMap`. -/
lemma isSomewhatFuzzyOpenMap_def (f : X → Y) :
    IsSomewhatFuzzyOpenMap T U f =
      ∀ α : LFuzzySet unitInterval X, T.IsOpen α → IsSomewhatFuzzyOpen U (α.map f) := by rfl

/-- Characterization of `IsSomewhatFuzzyOpenMap`. -/
@[simp, grind =]
lemma isSomewhatFuzzyOpenMap_iff {f : X → Y} :
    IsSomewhatFuzzyOpenMap T U f ↔
      ∀ α : LFuzzySet unitInterval X, T.IsOpen α → IsSomewhatFuzzyOpen U (α.map f) := Iff.rfl

/-- A function `f` from `T` to `U` is somewhat fuzzy semiopen (Thangaraj–Balasubramanian) if
`α.map f` is somewhat fuzzy semiopen in `U` for every fuzzy open set `α` in `T`. -/
def IsSomewhatFuzzySemiopenMap (f : X → Y) : Prop :=
  ∀ α : LFuzzySet unitInterval X, T.IsOpen α → IsSomewhatFuzzySemiopen U (α.map f)

/-- Definitional unfolding of `IsSomewhatFuzzySemiopenMap`. -/
lemma isSomewhatFuzzySemiopenMap_def (f : X → Y) :
    IsSomewhatFuzzySemiopenMap T U f =
      ∀ α : LFuzzySet unitInterval X, T.IsOpen α → IsSomewhatFuzzySemiopen U (α.map f) := by rfl

/-- Characterization of `IsSomewhatFuzzySemiopenMap`. -/
@[simp, grind =]
lemma isSomewhatFuzzySemiopenMap_iff {f : X → Y} :
    IsSomewhatFuzzySemiopenMap T U f ↔
      ∀ α : LFuzzySet unitInterval X, T.IsOpen α → IsSomewhatFuzzySemiopen U (α.map f) := Iff.rfl

end MapDefinitions

end Papers.arxiv_2305_05376
